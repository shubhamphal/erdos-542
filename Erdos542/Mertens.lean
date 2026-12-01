module

public import Erdos542.Chebyshev
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Erdős Problem 542 — Layer 1 (Part III): Elementary Explicit Mertens Theorems (Section 4)

Pure Mathlib (`0` `sorry`, `0` `native_decide`, `0` custom axioms). Formalizes:

* Reusable Abel summation wrapper `abel_sum_Ioc` and `abel_psi_Ioc` on `(a, b]`.
* **Lemma 4.1 (`mertens_first_explicit`)**: explicit Mertens first theorem from any two-sided
  Chebyshev bracket `α_- y ≤ ψ(y) ≤ α_+ y` on `[X₁ / R, ∞)`.
* **Lemma 4.2 (`mertens_second_explicit`)**: explicit Mertens second theorem on `X₁ ≤ y ≤ x`.
* **Theorem 4.3(1) (`mertens_third_explicit`)**: explicit Mertens third theorem together with a
  purely real `σ → 1⁺` identification of the Mertens constant `C_M = -γ` via Mathlib's real Euler
  product and `Γ'(1) = -γ` (zero complex `ζ`, zero PNT, zero external citations).
* **Theorem 4.3(2) (`mertens_tiers_and_sieve_of_cert`)**: full soundness of
  `Cert.checkSieveMertens = true` (including Sieve of Eratosthenes soundness), certified Mertens
  Tiers 0, 1, 2 (`E₃ = 44/100, 16/100, 12/100`), and the global sieve inequalities (4.4).
-/

@[expose] public section

open Finset MeasureTheory Filter
open scoped Topology

namespace Erdos542

/-! ### Reusable Abel summation wrappers -/

/-- Abel summation on `(a, b]` (`0 ≤ a ≤ b`) for any sequence `c : ℕ → ℝ` with `c 0 = 0`. -/
lemma abel_sum_Ioc (c : ℕ → ℝ) (hc0 : c 0 = 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc a b)) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k =
      f b * (∑ k ∈ Icc 1 ⌊b⌋₊, c k) - f a * (∑ k ∈ Icc 1 ⌊a⌋₊, c k) -
        ∫ t in Set.Ioc a b, deriv f t * ∑ k ∈ Icc 1 ⌊t⌋₊, c k := by
  have hsum (m : ℕ) : ∑ k ∈ Icc 0 m, c k = ∑ k ∈ Icc 1 m, c k := by
    have : Icc 0 m = insert 0 (Icc 1 m) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    rw [this, sum_insert (by simp), hc0, zero_add]
  have h := _root_.sum_mul_eq_sub_sub_integral_mul c ha hab hf_diff hf_int
  simp_rw [hsum] at h
  exact h

/-- Abel summation for Chebyshev's `ψ(t) = ∑_{1 ≤ n ≤ t} Λ(n)` on `(a, b]` (`0 ≤ a ≤ b`). -/
lemma abel_psi_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc a b)) :
    ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, ArithmeticFunction.vonMangoldt n * f n =
      f b * psiFn b - f a * psiFn a -
        ∫ t in Set.Ioc a b, deriv f t * psiFn t := by
  have h := abel_sum_Ioc (fun n ↦ ArithmeticFunction.vonMangoldt n)
    (by simp) ha hab hf_diff hf_int
  simp only [psiFn]
  rw [← h]
  exact sum_congr rfl fun n _ ↦ mul_comm _ _

/-- `psiFn` is monotone on `ℝ`. -/
lemma psiFn_monotone : Monotone psiFn := fun _ _ h ↦ psiFn_mono h

/-! ### Lemma 4.1: Explicit Mertens first theorem -/

/-- Weighted von Mangoldt sum `L(x) = ∑_{1 ≤ n ≤ x} Λ(n) / n`. -/
noncomputable def vonMangoldtL (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ)

lemma vonMangoldtL_monotone : Monotone vonMangoldtL := by
  intro x y hxy
  unfold vonMangoldtL
  by_cases hx : 0 ≤ x
  · exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono hxy))
      fun _ _ _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  · push Not at hx
    rw [Nat.floor_of_nonpos hx.le, show Icc 1 0 = ∅ by decide, sum_empty]
    exact sum_nonneg fun _ _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)

/-- Exact integral `∫_{a}^{b} (1 / t) dt = log(b / a)` for `0 < a ≤ b`. -/
private lemma setIntegral_inv_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in Set.Ioc a b, (1 : ℝ) / t = Real.log (b / a) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt Real.log ((1 : ℝ) / t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    simpa only [one_div] using Real.hasDerivAt_log ht_pos.ne'
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 : ℝ) / t) volume a b :=
    (ContinuousOn.inv₀ continuousOn_id fun t ht ↦ by
      rw [Set.uIcc_of_le hab] at ht;
      exact (lt_of_lt_of_le ha ht.1).ne').intervalIntegrable.congr
      fun t _ ↦ (one_div t).symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    Real.log_div (lt_of_lt_of_le ha hab).ne' ha.ne']

/-- **Lemma 4.1 (Explicit Mertens first theorem)** (eq. (4.1)). -/
lemma mertens_first_explicit {R : ℕ} (hR : 2 ≤ R) {X₁ αlo αhi : ℝ}
    (hX₁ : 49 ≤ X₁) (hαlt : αlo < αhi)
    (hpsi : ∀ y : ℝ, X₁ / (R : ℝ) ≤ y → αlo * y ≤ psiFn y ∧ psiFn y ≤ αhi * y) :
    let αbar : ℝ := (αlo + αhi) / 2
    let δ : ℝ := (αhi - αlo) / 2
    let C₁ : ℝ := αhi / (2 * (R : ℝ)) +
      αbar * (Real.log (R : ℝ) - (∑ m ∈ Icc 1 (R - 1), (1 : ℝ) / (m : ℝ)) + 1 - 1 / (R : ℝ)) - 1
    let E₁ : ℝ := αhi / (2 * (R : ℝ)) +
      δ * (Real.log (R : ℝ) + ∑ m ∈ Icc 2 R, (1 : ℝ) / (m : ℝ)) +
      (Real.log X₁ / 2 + 1) / X₁
    ∀ x : ℝ, X₁ ≤ x → |vonMangoldtL x - Real.log x - C₁| ≤ E₁ := by
  intro αbar δ C₁ E₁ x hx
  have hx_pos : 0 < x := by linarith
  have hX₁_pos : 0 < X₁ := by linarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hxR_pos : 0 < x / (R : ℝ) := div_pos hx_pos hR_pos
  have hxR_le : x / (R : ℝ) ≤ x :=
    div_le_self hx_pos.le (by exact_mod_cast (show 1 ≤ R by omega))
  have hxR_ge : X₁ / (R : ℝ) ≤ x / (R : ℝ) := div_le_div_of_nonneg_right hx hR_pos.le
  -- Fractional-part decomposition L(x) = T(x)/x + S₁/x + S₂/x
  let fr (n : ℕ) : ℝ := x / (n : ℝ) - (⌊x / (n : ℝ)⌋₊ : ℝ)
  have hfr_bd {n : ℕ} (hn : 1 ≤ n) : 0 ≤ fr n ∧ fr n < 1 := by
    have hnn : 0 ≤ x / (n : ℝ) := div_nonneg hx_pos.le (Nat.cast_nonneg n)
    exact ⟨sub_nonneg.mpr (Nat.floor_le hnn),
      by linarith [Nat.lt_floor_add_one (x / (n : ℝ))]⟩
  let S₁ : ℝ := ∑ n ∈ Icc 1 ⌊x / (R : ℝ)⌋₊, ArithmeticFunction.vonMangoldt n * fr n
  let S₂ : ℝ := ∑ n ∈ Ioc ⌊x / (R : ℝ)⌋₊ ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * fr n
  have hfl_le : ⌊x / (R : ℝ)⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hxR_le
  have hsplit_sum : logFactFn x + S₁ + S₂ = x * vonMangoldtL x := by
    have hun : Icc 1 ⌊x⌋₊ = Icc 1 ⌊x / (R : ℝ)⌋₊ ∪ Ioc ⌊x / (R : ℝ)⌋₊ ⌊x⌋₊ := by
      ext n; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    have hdisj : Disjoint (Icc 1 ⌊x / (R : ℝ)⌋₊) (Ioc ⌊x / (R : ℝ)⌋₊ ⌊x⌋₊) :=
      disjoint_left.mpr fun n h1 h2 ↦ by
        have := (mem_Icc.mp h1).2; have := (mem_Ioc.mp h2).1; omega
    have hS12 : S₁ + S₂ = ∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * fr n := by
      rw [hun, sum_union hdisj]
    rw [add_assoc, hS12, logFactFn_eq_sum_vonMangoldt hx_pos.le, ← sum_add_distrib,
      vonMangoldtL, mul_sum]
    refine sum_congr rfl fun n hn ↦ by
      have hn1 := (mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hfl : ⌊x / (n : ℝ)⌋₊ = ⌊x⌋₊ / n := le_antisymm
        ((Nat.le_div_iff_mul_le hn1).mpr (Nat.le_floor (by
          have := (le_div_iff₀ hn_pos).mp (Nat.floor_le (div_nonneg hx_pos.le hn_pos.le))
          exact_mod_cast this)))
        (Nat.le_floor ((le_div_iff₀ hn_pos).mpr
          ((by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ n :
            ((⌊x⌋₊ / n : ℕ) : ℝ) * (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_pos.le))))
      have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
      dsimp only [fr]; rw [hfl]; field_simp; ring
  have hL_eq : vonMangoldtL x = logFactFn x / x + S₁ / x + S₂ / x := by
    field_simp; linarith
  -- Part 1: Stirling remainder |T(x)/x - (log x - 1)| ≤ (log X₁ / 2 + 1) / X₁
  have hpart1 : |logFactFn x / x - (Real.log x - 1)| ≤ (Real.log X₁ / 2 + 1) / X₁ := by
    obtain ⟨htl, hth⟩ := stirling_logFact_bounds hx_pos
    rw [show logPos x = Real.log x from
      max_eq_right (Real.log_nonneg (by linarith))] at htl hth
    have hlo : Real.log x - 1 - (Real.log x / 2 + 1) / x ≤ logFactFn x / x := by
      rw [le_div_iff₀ hx_pos]
      have : (Real.log x - 1 - (Real.log x / 2 + 1) / x) * x =
          x * Real.log x - x - (1 / 2) * Real.log x - 1 := by field_simp; ring
      linarith
    have hhi : logFactFn x / x ≤ Real.log x - 1 + (Real.log x / 2 + 1) / x := by
      rw [div_le_iff₀ hx_pos]
      have : (Real.log x - 1 + (Real.log x / 2 + 1) / x) * x =
          x * Real.log x - x + (1 / 2) * Real.log x + 1 := by field_simp; ring
      linarith
    have hmono : (Real.log x / 2 + 1) / x ≤ (Real.log X₁ / 2 + 1) / X₁ := by
      rcases eq_or_lt_of_le hx with rfl | hlt
      · exact le_rfl
      · let g (t : ℝ) : ℝ := (Real.log t / 2 + 1) / t
        have hdg : ∀ t ∈ Set.Icc X₁ x,
            HasDerivAt g (-(Real.log t + 1) / (2 * t ^ 2)) t := by
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le hX₁_pos ht.1
          have h1 : HasDerivAt (fun u ↦ Real.log u / 2 + 1) (t⁻¹ / 2) t :=
            ((Real.hasDerivAt_log ht_pos.ne').div_const 2).add_const 1
          refine (h1.div (hasDerivAt_id' t) ht_pos.ne').congr_deriv ?_
          have : t ≠ 0 := ht_pos.ne'; field_simp; ring
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hlt
          (fun t ht ↦ (hdg t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hdg t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
        have hc_pos : 0 < c := lt_of_lt_of_le hX₁_pos hc.1.le
        have hc_log : 0 < Real.log c := Real.log_pos (by linarith [hc.1])
        have hd_eq : (g x - g X₁) / (x - X₁) = -(Real.log c + 1) / (2 * c ^ 2) :=
          hslope.symm.trans ((hdg c (Set.Ioo_subset_Icc_self hc)).deriv)
        have hd_neg : (g x - g X₁) / (x - X₁) ≤ 0 := by
          rw [hd_eq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        have hdiff_le : g x - g X₁ ≤ 0 := by
          have := mul_nonpos_of_nonpos_of_nonneg hd_neg (sub_pos.mpr hlt).le
          rwa [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at this
        dsimp only [g] at hdiff_le; linarith
    have hrem_nn : 0 ≤ (Real.log X₁ / 2 + 1) / X₁ := div_nonneg
      (by linarith [Real.log_pos (show (1 : ℝ) < X₁ by linarith)]) hX₁_pos.le
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  -- Part 2: |S₁ / x - αhi / (2 R)| ≤ αhi / (2 R)
  have hpart2 : |S₁ / x - αhi / (2 * (R : ℝ))| ≤ αhi / (2 * (R : ℝ)) := by
    have hS1_nn : 0 ≤ S₁ := sum_nonneg fun n hn ↦
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hfr_bd (mem_Icc.mp hn).1).1
    have hS1_le : S₁ ≤ αhi * (x / (R : ℝ)) := by
      calc
        S₁ ≤ ∑ n ∈ Icc 1 ⌊x / (R : ℝ)⌋₊, ArithmeticFunction.vonMangoldt n :=
            sum_le_sum fun n hn ↦ mul_le_of_le_one_right
              ArithmeticFunction.vonMangoldt_nonneg (hfr_bd (mem_Icc.mp hn).1).2.le
        _ = psiFn (x / (R : ℝ)) := rfl
        _ ≤ αhi * (x / (R : ℝ)) := (hpsi _ hxR_ge).2
    have h0 : 0 ≤ S₁ / x := div_nonneg hS1_nn hx_pos.le
    have h1 : S₁ / x ≤ αhi / (R : ℝ) := by
      rw [div_le_iff₀ hx_pos]
      have : αhi * (x / (R : ℝ)) = αhi / (R : ℝ) * x := by ring
      linarith
    have hmid : αhi / (2 * (R : ℝ)) = (1 / 2 : ℝ) * (αhi / (R : ℝ)) := by ring
    rw [abs_le]; constructor <;> linarith
  -- Part 3: exact S₂ identity via partition of (x/R, x] + Abel summation + summation by parts
  let rpsi (t : ℝ) : ℝ := psiFn t - αbar * t
  have hrpsi_bd {t : ℝ} (ht : x / (R : ℝ) ≤ t) : |rpsi t| ≤ δ * t := by
    obtain ⟨hl, hh⟩ := hpsi t (hxR_ge.trans ht)
    dsimp only [rpsi, αbar, δ]
    rw [abs_le]; constructor <;> linarith
  have hS2_decomp : S₂ = x * (∑ n ∈ Ioc ⌊x / (R : ℝ)⌋₊ ⌊x⌋₊,
        ArithmeticFunction.vonMangoldt n / (n : ℝ)) -
      ∑ m ∈ Icc 1 (R - 1),
        (m : ℝ) * (psiFn (x / (m : ℝ)) - psiFn (x / ((m + 1 : ℕ) : ℝ))) := by
    have hfloor_sum : ∀ K : ℕ, 1 ≤ K →
        ∑ n ∈ Ioc ⌊x / ((K : ℝ))⌋₊ ⌊x⌋₊,
          ArithmeticFunction.vonMangoldt n * (⌊x / (n : ℝ)⌋₊ : ℝ) =
        ∑ m ∈ Icc 1 (K - 1),
          (m : ℝ) * (psiFn (x / (m : ℝ)) - psiFn (x / ((m + 1 : ℕ) : ℝ))) := by
      intro K hK
      induction K with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have hk1 : 1 ≤ k := hk
          have hfl_step : ⌊x / ((k + 1 : ℕ) : ℝ)⌋₊ ≤ ⌊x / (k : ℝ)⌋₊ :=
            Nat.floor_mono (div_le_div_of_nonneg_left hx_pos.le (by positivity)
              (by exact_mod_cast Nat.le_succ k))
          have hfl_top : ⌊x / (k : ℝ)⌋₊ ≤ ⌊x⌋₊ :=
            Nat.floor_mono (div_le_self hx_pos.le (by exact_mod_cast hk1))
          have hun : Ioc ⌊x / ((k + 1 : ℕ) : ℝ)⌋₊ ⌊x⌋₊ =
              Ioc ⌊x / ((k + 1 : ℕ) : ℝ)⌋₊ ⌊x / (k : ℝ)⌋₊ ∪ Ioc ⌊x / (k : ℝ)⌋₊ ⌊x⌋₊ := by
            ext n; simp only [mem_Ioc, mem_union]; omega
          have hdisj : Disjoint (Ioc ⌊x / ((k + 1 : ℕ) : ℝ)⌋₊ ⌊x / (k : ℝ)⌋₊)
              (Ioc ⌊x / (k : ℝ)⌋₊ ⌊x⌋₊) :=
            disjoint_left.mpr fun n h1 h2 ↦ by
              have := (mem_Ioc.mp h1).2; have := (mem_Ioc.mp h2).1; omega
          rw [hun, sum_union hdisj, ih hk1]
          have hpiece : ∑ n ∈ Ioc ⌊x / ((k + 1 : ℕ) : ℝ)⌋₊ ⌊x / (k : ℝ)⌋₊,
                ArithmeticFunction.vonMangoldt n * (⌊x / (n : ℝ)⌋₊ : ℝ) =
              (k : ℝ) * (psiFn (x / (k : ℝ)) - psiFn (x / ((k + 1 : ℕ) : ℝ))) := by
            have hfl_eq : ∀ n ∈ Ioc ⌊x / ((k + 1 : ℕ) : ℝ)⌋₊ ⌊x / (k : ℝ)⌋₊,
                ⌊x / (n : ℝ)⌋₊ = k := by
              intro n hn
              obtain ⟨hgt, hle⟩ := mem_Ioc.mp hn
              have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
              have h1 : x / ((k + 1 : ℕ) : ℝ) < (n : ℝ) := Nat.lt_of_floor_lt hgt
              have h2 : (n : ℝ) ≤ x / (k : ℝ) :=
                (Nat.le_floor_iff (by positivity)).mp hle
              refine Nat.floor_eq_iff (by positivity) |>.mpr ⟨?_, ?_⟩
              · rw [le_div_iff₀ hn_pos]
                have := (le_div_iff₀ (show (0 : ℝ) < (k : ℝ) by positivity)).mp h2
                linarith
              · rw [div_lt_iff₀ hn_pos]
                have := (div_lt_iff₀ (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity)).mp h1
                push_cast at this; linarith
            calc
              _ = ∑ n ∈ Ioc ⌊x / ((k + 1 : ℕ) : ℝ)⌋₊ ⌊x / (k : ℝ)⌋₊,
                    (k : ℝ) * ArithmeticFunction.vonMangoldt n :=
                  sum_congr rfl fun n hn ↦ by rw [hfl_eq n hn, mul_comm]
              _ = (k : ℝ) * ∑ n ∈ Ioc ⌊x / ((k + 1 : ℕ) : ℝ)⌋₊ ⌊x / (k : ℝ)⌋₊,
                    ArithmeticFunction.vonMangoldt n := by rw [← mul_sum]
              _ = (k : ℝ) * (psiFn (x / (k : ℝ)) - psiFn (x / ((k + 1 : ℕ) : ℝ))) := by
                  congr 1; unfold psiFn
                  have hsub : Icc 1 ⌊x / ((k + 1 : ℕ) : ℝ)⌋₊ ⊆ Icc 1 ⌊x / (k : ℝ)⌋₊ :=
                    Icc_subset_Icc_right hfl_step
                  have hsdiff : Icc 1 ⌊x / (k : ℝ)⌋₊ \ Icc 1 ⌊x / ((k + 1 : ℕ) : ℝ)⌋₊ =
                      Ioc ⌊x / ((k + 1 : ℕ) : ℝ)⌋₊ ⌊x / (k : ℝ)⌋₊ := by
                    ext n; simp only [Finset.mem_sdiff, mem_Icc, mem_Ioc]; omega
                  rw [← sum_sdiff hsub, hsdiff]; ring
          rw [hpiece, Nat.add_sub_cancel]
          have hsp : Icc 1 k = insert k (Icc 1 (k - 1)) := by
            ext m; simp only [mem_Icc, mem_insert]; omega
          rw [hsp, sum_insert (by simp only [mem_Icc]; omega)]
    have hS2_raw : S₂ = x * (∑ n ∈ Ioc ⌊x / (R : ℝ)⌋₊ ⌊x⌋₊,
          ArithmeticFunction.vonMangoldt n / (n : ℝ)) -
        ∑ n ∈ Ioc ⌊x / (R : ℝ)⌋₊ ⌊x⌋₊,
          ArithmeticFunction.vonMangoldt n * (⌊x / (n : ℝ)⌋₊ : ℝ) := by
      simp only [S₂, fr, mul_sub, sum_sub_distrib, mul_sum]
      congr 1; refine sum_congr rfl fun n _ ↦ by ring
    rw [hS2_raw, hfloor_sum R (by omega)]
  -- Abel summation on L(x) - L(x / R)
  have habel_L : ∑ n ∈ Ioc ⌊x / (R : ℝ)⌋₊ ⌊x⌋₊,
        ArithmeticFunction.vonMangoldt n / (n : ℝ) =
      αbar * Real.log (R : ℝ) + rpsi x / x - (R : ℝ) * rpsi (x / (R : ℝ)) / x +
        ∫ t in Set.Ioc (x / (R : ℝ)) x, rpsi t / t ^ 2 := by
    have hderiv_inv : ∀ t ∈ Set.Icc (x / (R : ℝ)) x,
        HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(t ^ 2)⁻¹) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hxR_pos ht.1
      exact hasDerivAt_inv ht_pos.ne'
    have hdiff : ∀ t ∈ Set.Icc (x / (R : ℝ)) x, DifferentiableAt ℝ (fun u : ℝ ↦ u⁻¹) t :=
      fun t ht ↦ (hderiv_inv t ht).differentiableAt
    have hcont_d : ContinuousOn (fun t : ℝ ↦ -(t ^ 2)⁻¹) (Set.Icc (x / (R : ℝ)) x) :=
      (ContinuousOn.inv₀ (continuousOn_pow 2) fun t ht ↦
        pow_ne_zero 2 (lt_of_lt_of_le hxR_pos ht.1).ne').neg
    have hint : IntegrableOn (deriv (fun u : ℝ ↦ u⁻¹)) (Set.Icc (x / (R : ℝ)) x) :=
      hcont_d.integrableOn_Icc.congr_fun
        (fun t ht ↦ ((hderiv_inv t ht).deriv).symm) measurableSet_Icc
    have hab := abel_psi_Ioc hxR_pos.le hxR_le hdiff hint
    have hsum_eq : ∑ n ∈ Ioc ⌊x / (R : ℝ)⌋₊ ⌊x⌋₊,
          ArithmeticFunction.vonMangoldt n / (n : ℝ) =
        ∑ n ∈ Ioc ⌊x / (R : ℝ)⌋₊ ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (n : ℝ)⁻¹ :=
      sum_congr rfl fun n _ ↦ div_eq_mul_inv _ _
    have hint_eq : ∫ t in Set.Ioc (x / (R : ℝ)) x, deriv (fun u : ℝ ↦ u⁻¹) t * psiFn t =
        -(∫ t in Set.Ioc (x / (R : ℝ)) x, psiFn t / t ^ 2) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [(hderiv_inv t (Set.Ioc_subset_Icc_self ht)).deriv]; ring
    have hint_psi : IntegrableOn (fun t : ℝ ↦ psiFn t / t ^ 2) (Set.Ioc (x / (R : ℝ)) x) := by
      have hdom_psi : IntegrableOn (fun t : ℝ ↦ psiFn x / t ^ 2) (Set.Ioc (x / (R : ℝ)) x) :=
        (ContinuousOn.div continuousOn_const (continuousOn_pow 2)
          fun t ht ↦ pow_ne_zero 2 (lt_of_lt_of_le hxR_pos ht.1).ne').integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
      refine Integrable.mono' hdom_psi
        ((psiFn_monotone.measurable.div (continuous_pow 2).measurable).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
      rw [Real.norm_of_nonneg (div_nonneg (psiFn_nonneg t) (sq_nonneg t))]
      exact div_le_div_of_nonneg_right (psiFn_mono ht.2) (sq_nonneg t)
    have hint_main : IntegrableOn (fun t : ℝ ↦ αbar * ((1 : ℝ) / t))
        (Set.Ioc (x / (R : ℝ)) x) :=
      ((ContinuousOn.div continuousOn_const continuousOn_id fun t ht ↦
        (lt_of_lt_of_le hxR_pos ht.1).ne').const_mul αbar).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hint_split : ∫ t in Set.Ioc (x / (R : ℝ)) x, psiFn t / t ^ 2 =
        αbar * Real.log (R : ℝ) + ∫ t in Set.Ioc (x / (R : ℝ)) x, rpsi t / t ^ 2 := by
      have hcongr : ∫ t in Set.Ioc (x / (R : ℝ)) x, rpsi t / t ^ 2 =
          ∫ t in Set.Ioc (x / (R : ℝ)) x, (psiFn t / t ^ 2 - αbar * ((1 : ℝ) / t)) :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
          have ht_pos : 0 < t := lt_trans hxR_pos ht.1
          dsimp only [rpsi]; field_simp
      rw [hcongr, integral_sub hint_psi hint_main, integral_const_mul,
        setIntegral_inv_Ioc hxR_pos hxR_le,
        show x / (x / (R : ℝ)) = (R : ℝ) by field_simp]
      ring
    rw [hsum_eq, hab, hint_eq, sub_neg_eq_add, hint_split]
    have hpx : psiFn x = αbar * x + rpsi x := by dsimp only [rpsi]; ring
    have hpxR : psiFn (x / (R : ℝ)) = αbar * (x / (R : ℝ)) + rpsi (x / (R : ℝ)) := by
      dsimp only [rpsi]; ring
    rw [hpx, hpxR]; field_simp; ring
  -- Summation by parts on ∑_{m=1}^{R-1} m (ψ(x/m) - ψ(x/(m+1)))
  have hsbp : ∑ m ∈ Icc 1 (R - 1),
        (m : ℝ) * (psiFn (x / (m : ℝ)) - psiFn (x / ((m + 1 : ℕ) : ℝ))) =
      αbar * x * ((∑ m ∈ Icc 1 (R - 1), (1 : ℝ) / (m : ℝ)) - 1 + 1 / (R : ℝ)) +
        rpsi x + (∑ m ∈ Icc 2 R, rpsi (x / (m : ℝ))) - (R : ℝ) * rpsi (x / (R : ℝ)) := by
    have hgen : ∀ K : ℕ, 1 ≤ K → ∀ a : ℕ → ℝ,
        ∑ m ∈ Icc 1 K, (m : ℝ) * (a m - a (m + 1)) =
          (∑ m ∈ Icc 1 K, a m) - (K : ℝ) * a (K + 1) := by
      intro K hK a
      induction K with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have hsp : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
            ext m; simp only [mem_Icc, mem_insert]; omega
          rw [hsp, sum_insert (by simp), sum_insert (by simp), ih hk]; push_cast; ring
    have h1 := hgen (R - 1) (by omega) (fun m ↦ psiFn (x / (m : ℝ)))
    have hR1 : R - 1 + 1 = R := by omega
    rw [hR1] at h1
    rw [h1]
    have hsum_psi : ∑ m ∈ Icc 1 (R - 1), psiFn (x / (m : ℝ)) =
        αbar * x * (∑ m ∈ Icc 1 (R - 1), (1 : ℝ) / (m : ℝ)) +
          rpsi x + ∑ m ∈ Icc 2 (R - 1), rpsi (x / (m : ℝ)) := by
      have hdecomp : ∑ m ∈ Icc 1 (R - 1), psiFn (x / (m : ℝ)) =
          (∑ m ∈ Icc 1 (R - 1), αbar * x * ((1 : ℝ) / (m : ℝ))) +
            ∑ m ∈ Icc 1 (R - 1), rpsi (x / (m : ℝ)) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun m _ ↦ by dsimp only [rpsi]; ring
      have hsp1 : Icc 1 (R - 1) = insert 1 (Icc 2 (R - 1)) := by
        ext m; simp only [mem_Icc, mem_insert]; omega
      have h2split : ∑ m ∈ Icc 1 (R - 1), rpsi (x / (m : ℝ)) =
          rpsi x + ∑ m ∈ Icc 2 (R - 1), rpsi (x / (m : ℝ)) := by
        rw [hsp1, sum_insert (by simp), Nat.cast_one, div_one]
      rw [hdecomp, ← mul_sum, h2split, add_assoc]
    have hspR : Icc 2 R = insert R (Icc 2 (R - 1)) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    have hR_psi : psiFn (x / (R : ℝ)) = αbar * (x / (R : ℝ)) + rpsi (x / (R : ℝ)) := by
      dsimp only [rpsi]; ring
    have hR_sub : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsum_psi, hspR, sum_insert (by simp only [mem_Icc]; omega), hR_psi, hR_sub]
    field_simp; ring
  have hS2_err : S₂ / x -
        αbar * (Real.log (R : ℝ) - (∑ m ∈ Icc 1 (R - 1), (1 : ℝ) / (m : ℝ)) +
          1 - 1 / (R : ℝ)) =
      (∫ t in Set.Ioc (x / (R : ℝ)) x, rpsi t / t ^ 2) -
        (1 / x) * ∑ m ∈ Icc 2 R, rpsi (x / (m : ℝ)) := by
    rw [hS2_decomp, habel_L, hsbp]; field_simp; ring
  have hpart3 : |S₂ / x -
        αbar * (Real.log (R : ℝ) - (∑ m ∈ Icc 1 (R - 1), (1 : ℝ) / (m : ℝ)) +
          1 - 1 / (R : ℝ))| ≤
      δ * (Real.log (R : ℝ) + ∑ m ∈ Icc 2 R, (1 : ℝ) / (m : ℝ)) := by
    rw [hS2_err]
    have hint_bd : |∫ t in Set.Ioc (x / (R : ℝ)) x, rpsi t / t ^ 2| ≤
        δ * Real.log (R : ℝ) := by
      have hdom : IntegrableOn (fun t : ℝ ↦ δ * ((1 : ℝ) / t)) (Set.Ioc (x / (R : ℝ)) x) :=
        ((ContinuousOn.div continuousOn_const continuousOn_id fun t ht ↦
          (lt_of_lt_of_le hxR_pos ht.1).ne').const_mul δ).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      have h1 : ‖∫ t in Set.Ioc (x / (R : ℝ)) x, rpsi t / t ^ 2‖ ≤
          ∫ t in Set.Ioc (x / (R : ℝ)) x, δ * ((1 : ℝ) / t) :=
        norm_integral_le_of_norm_le hdom
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
            have ht_pos : 0 < t := lt_trans hxR_pos ht.1
            rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
            calc
              |rpsi t| / t ^ 2 ≤ (δ * t) / t ^ 2 :=
                  div_le_div_of_nonneg_right (hrpsi_bd ht.1.le) (sq_nonneg t)
              _ = δ * ((1 : ℝ) / t) := by field_simp)
      rw [Real.norm_eq_abs, integral_const_mul, setIntegral_inv_Ioc hxR_pos hxR_le,
        show x / (x / (R : ℝ)) = (R : ℝ) by field_simp] at h1
      exact h1
    have hsum_bd : |(1 / x) * ∑ m ∈ Icc 2 R, rpsi (x / (m : ℝ))| ≤
        δ * ∑ m ∈ Icc 2 R, (1 : ℝ) / (m : ℝ) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc
        (1 / x) * |∑ m ∈ Icc 2 R, rpsi (x / (m : ℝ))|
          ≤ (1 / x) * ∑ m ∈ Icc 2 R, |rpsi (x / (m : ℝ))| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / x) * ∑ m ∈ Icc 2 R, δ * (x / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun m hm ↦ hrpsi_bd
              (div_le_div_of_nonneg_left hx_pos.le (by
                have := (mem_Icc.mp hm).1; positivity)
                (by exact_mod_cast (mem_Icc.mp hm).2))) (by positivity)
        _ = δ * ∑ m ∈ Icc 2 R, (1 : ℝ) / (m : ℝ) := by
            rw [mul_sum, mul_sum]
            refine sum_congr rfl fun m _ ↦ by field_simp
    have htri := abs_sub (∫ t in Set.Ioc (x / (R : ℝ)) x, rpsi t / t ^ 2)
      ((1 / x) * ∑ m ∈ Icc 2 R, rpsi (x / (m : ℝ)))
    linarith
  -- Combine Parts 1, 2, 3
  have hcomb : vonMangoldtL x - Real.log x - C₁ =
      (logFactFn x / x - (Real.log x - 1)) +
      (S₁ / x - αhi / (2 * (R : ℝ))) +
      (S₂ / x - αbar * (Real.log (R : ℝ) -
        (∑ m ∈ Icc 1 (R - 1), (1 : ℝ) / (m : ℝ)) + 1 - 1 / (R : ℝ))) := by
    rw [hL_eq]; dsimp only [C₁]; ring
  rw [hcomb]
  have ht1 := abs_add_le
    ((logFactFn x / x - (Real.log x - 1)) + (S₁ / x - αhi / (2 * (R : ℝ))))
    (S₂ / x - αbar * (Real.log (R : ℝ) -
      (∑ m ∈ Icc 1 (R - 1), (1 : ℝ) / (m : ℝ)) + 1 - 1 / (R : ℝ)))
  have ht2 := abs_add_le
    (logFactFn x / x - (Real.log x - 1)) (S₁ / x - αhi / (2 * (R : ℝ)))
  dsimp only [E₁]; linarith

/-! ### Lemma 4.2: Explicit Mertens second theorem -/

/-- Elementary prime-count bound `|{p ≤ N : p prime}| ≤ N / 2` for `N ≥ 8`. -/
private lemma card_primes_le_half {N : ℕ} (hN : 8 ≤ N) :
    (((Icc 2 N).filter Nat.Prime).card : ℝ) ≤ (N : ℝ) / 2 := by
  by_cases hN10 : N ≤ 10
  · have : N = 8 ∨ N = 9 ∨ N = 10 := by omega
    rcases this with rfl | rfl | rfl
    · have : ((Icc 2 8).filter Nat.Prime).card = 4 := by decide
      rw [this]; norm_num
    · have : ((Icc 2 9).filter Nat.Prime).card = 4 := by decide
      rw [this]; norm_num
    · have : ((Icc 2 10).filter Nat.Prime).card = 4 := by decide
      rw [this]; norm_num
  · have hsub : (Icc 2 N).filter Nat.Prime ⊆
        ({2, 3, 5, 7} : Finset ℕ) ∪ (range ((N - 11) / 2 + 1)).image (fun k ↦ 2 * k + 11) := by
      intro p hp
      obtain ⟨hpI, hpr⟩ := mem_filter.mp hp
      obtain ⟨hp2, hpN⟩ := mem_Icc.mp hpI
      by_cases hp10 : p ≤ 10
      · refine mem_union_left _ ?_
        have : p ∈ (Icc 2 10).filter Nat.Prime :=
          mem_filter.mpr ⟨mem_Icc.mpr ⟨hp2, hp10⟩, hpr⟩
        have heq : (Icc 2 10).filter Nat.Prime = {2, 3, 5, 7} := by decide
        rwa [heq] at this
      · refine mem_union_right _ ?_
        have hodd : p % 2 = 1 := by
          rcases hpr.eq_two_or_odd with rfl | h
          · omega
          · exact h
        exact mem_image.mpr ⟨(p - 11) / 2, mem_range.mpr (by omega), by omega⟩
    have hcard_nat : ((Icc 2 N).filter Nat.Prime).card ≤ 4 + ((N - 11) / 2 + 1) :=
      (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add (by decide) (card_image_le.trans (by rw [card_range]))))
    have h2 : 2 * (4 + ((N - 11) / 2 + 1)) ≤ N := by omega
    have h2' : (2 : ℝ) * (((Icc 2 N).filter Nat.Prime).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left 2 hcard_nat).trans h2
    linarith

/-- Prime-power harmonic tail `0 ≤ ∑_{y < n ≤ x} Λ(n)/(n log n) - ∑_{y < p ≤ x} 1/p ≤ 1 / √y`
for `64 ≤ y ≤ x`. -/
private lemma prime_power_harmonic_tail {y x : ℝ} (hy : 64 ≤ y) :
    0 ≤ (∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ))) -
        (∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
    (∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ))) -
        (∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      1 / Real.sqrt y := by
  have hy_pos : 0 < y := by linarith
  have hsq_ge : 8 ≤ Real.sqrt y := by
    have : Real.sqrt 64 = (8 : ℝ) := by
      rw [show (64 : ℝ) = (8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]; exact Real.sqrt_le_sqrt hy
  set S : Finset ℕ := (Ioc ⌊y⌋₊ ⌊x⌋₊).filter (fun n ↦ IsPrimePow n ∧ ¬ n.Prime)
  have hdiff_eq :
      (∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ))) -
        (∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) := by
    have h1 : ∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊,
          ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) =
        (∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime,
          ArithmeticFunction.vonMangoldt p / ((p : ℝ) * Real.log (p : ℝ))) +
        ∑ n ∈ S, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) := by
      have hpp : ∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊,
            ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) =
          ∑ n ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter IsPrimePow,
            ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) := by
        rw [sum_filter]
        refine sum_congr rfl fun n _ ↦ ?_
        split_ifs with h
        · rfl
        · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h, zero_div]
      rw [hpp]
      have hun : (Ioc ⌊y⌋₊ ⌊x⌋₊).filter IsPrimePow =
          (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime ∪ S := by
        ext n; simp only [S, mem_filter, mem_union]
        exact ⟨fun ⟨hI, hp⟩ ↦ by by_cases h : n.Prime; exacts [Or.inl ⟨hI, h⟩, Or.inr ⟨hI, hp, h⟩],
          fun h ↦ h.elim (fun ⟨hI, hpr⟩ ↦ ⟨hI, hpr.isPrimePow⟩) (fun ⟨hI, hp, _⟩ ↦ ⟨hI, hp⟩)⟩
      have hdisj : Disjoint ((Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime) S :=
        disjoint_left.mpr fun n h1 h2 ↦ (mem_filter.mp h2).2.2 (mem_filter.mp h1).2
      rw [hun, sum_union hdisj]
    have hpr_eq : ∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime,
          ArithmeticFunction.vonMangoldt p / ((p : ℝ) * Real.log (p : ℝ)) =
        ∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      refine sum_congr rfl fun p hp ↦ ?_
      have hpr := (mem_filter.mp hp).2
      have hlog_ne : Real.log (p : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]; field_simp
    rw [h1, hpr_eq]; ring
  rw [hdiff_eq]
  refine ⟨sum_nonneg fun n _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg n)), ?_⟩
  -- Embed S into pairs (p, k) ∈ ((Icc 2 ⌊x⌋₊).filter Prime) ×ˢ (Icc 2 ⌊x⌋₊) with y < p^k
  let M : ℕ := ⌊x⌋₊
  let Pset : Finset ℕ := (Icc 2 M).filter Nat.Prime
  let Pairs : Finset (ℕ × ℕ) :=
    (Pset ×ˢ Icc 2 M).filter (fun pk ↦ ⌊y⌋₊ < pk.1 ^ pk.2 ∧ pk.1 ^ pk.2 ≤ M)
  have hsum_pairs : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) ≤
      ∑ pk ∈ Pairs, (1 : ℝ) / ((pk.2 : ℝ) * (pk.1 : ℝ) ^ pk.2) := by
    have himg : S ⊆ Pairs.image (fun pk ↦ pk.1 ^ pk.2) := by
      intro n hn
      obtain ⟨hnI, hpp, hnpr⟩ := mem_filter.mp hn
      obtain ⟨hny, hnx⟩ := mem_Ioc.mp hnI
      rw [isPrimePow_nat_iff] at hpp
      obtain ⟨p, k, hpr, hk0, rfl⟩ := hpp
      have hk2 : 2 ≤ k := by
        by_cases hk1 : k = 1
        · subst hk1; rw [pow_one] at hnpr; exact (hnpr hpr).elim
        · omega
      have hpM : p ≤ M := (Nat.le_self_pow (by omega) p).trans hnx
      have hkM : k ≤ M := by
        have h1 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
        have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hpr.two_le k
        exact (h1.trans h2).trans hnx
      exact mem_image.mpr ⟨(p, k), mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, hpM⟩, hpr⟩,
          mem_Icc.mpr ⟨hk2, hkM⟩⟩, hny, hnx⟩, rfl⟩
    have hinj : ∀ a ∈ Pairs, ∀ b ∈ Pairs, a.1 ^ a.2 = b.1 ^ b.2 → a = b := by
      intro ⟨p₁, k₁⟩ h1 ⟨p₂, k₂⟩ h2 heq
      have hp₁ : p₁.Prime := (mem_filter.mp (mem_product.mp (mem_filter.mp h1).1).1).2
      have hp₂ : p₂.Prime := (mem_filter.mp (mem_product.mp (mem_filter.mp h2).1).1).2
      have hk₁ : 1 ≤ k₁ :=
        le_trans (by decide) (mem_Icc.mp (mem_product.mp (mem_filter.mp h1).1).2).1
      have hk₂ : 1 ≤ k₂ :=
        le_trans (by decide) (mem_Icc.mp (mem_product.mp (mem_filter.mp h2).1).2).1
      have hdvd : p₁ ∣ p₂ ^ k₂ := heq ▸ dvd_pow_self p₁ (by omega)
      have hpeq : p₁ = p₂ := ((hp₂.dvd_iff_eq hp₁.ne_one).mp (hp₁.dvd_of_dvd_pow hdvd)).symm
      subst hpeq
      exact Prod.ext rfl (Nat.pow_right_injective hp₁.two_le heq)
    calc
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ))
        ≤ ∑ n ∈ Pairs.image (fun pk ↦ pk.1 ^ pk.2),
            ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg himg fun n _ _ ↦
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg
              (mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg n))
      _ = ∑ pk ∈ Pairs, (1 : ℝ) / ((pk.2 : ℝ) * (pk.1 : ℝ) ^ pk.2) := by
          rw [sum_image hinj]
          refine sum_congr rfl fun ⟨p, k⟩ hpk ↦ ?_
          have hpr : p.Prime := (mem_filter.mp (mem_product.mp (mem_filter.mp hpk).1).1).2
          have hk2 : 2 ≤ k := (mem_Icc.mp (mem_product.mp (mem_filter.mp hpk).1).2).1
          have hlog_ne : Real.log (p : ℝ) ≠ 0 :=
            (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
            ArithmeticFunction.vonMangoldt_apply_prime hpr, Nat.cast_pow, Real.log_pow]
          field_simp
  -- Geometric series bound ∑_{k=k₀}^M 1 / (k * p^k) ≤ 1 / (k₀ * p^(k₀ - 1) * (p - 1))
  have hgeom_tail {p k₀ : ℕ} (hp : 2 ≤ p) (hk₀ : 1 ≤ k₀) (S' : Finset ℕ)
      (hS' : ∀ k ∈ S', k₀ ≤ k) :
      ∑ k ∈ S', (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) ≤
        1 / ((k₀ : ℝ) * (p : ℝ) ^ (k₀ - 1) * ((p : ℝ) - 1)) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have hinv_lt : (1 : ℝ) / (p : ℝ) < 1 := by
      rw [div_lt_one hp_pos]; exact_mod_cast (show 1 < p by omega)
    have hhs := (hasSum_geometric_of_lt_one (by positivity) hinv_lt).mul_left
      ((1 : ℝ) / ((k₀ : ℝ) * (p : ℝ) ^ k₀))
    calc
      ∑ k ∈ S', (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k)
        ≤ ∑ k ∈ S', ((1 : ℝ) / ((k₀ : ℝ) * (p : ℝ) ^ k₀)) * ((1 : ℝ) / (p : ℝ)) ^ (k - k₀) := by
          refine sum_le_sum fun k hk ↦ ?_
          have hkk : k₀ ≤ k := hS' k hk
          have hpow : (p : ℝ) ^ k = (p : ℝ) ^ k₀ * (p : ℝ) ^ (k - k₀) := by
            rw [← pow_add, show k₀ + (k - k₀) = k by omega]
          rw [hpow, one_div_pow, one_div_mul_one_div]
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hkle : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkk
          have : (k₀ : ℝ) * (p : ℝ) ^ k₀ * (p : ℝ) ^ (k - k₀) ≤
              (k : ℝ) * ((p : ℝ) ^ k₀ * (p : ℝ) ^ (k - k₀)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hkle (by positivity)
          exact this
      _ = ∑ j ∈ S'.image (fun k ↦ k - k₀),
            ((1 : ℝ) / ((k₀ : ℝ) * (p : ℝ) ^ k₀)) * ((1 : ℝ) / (p : ℝ)) ^ j := by
          symm; refine sum_image fun a ha b hb h ↦ ?_
          have := hS' a ha; have := hS' b hb; omega
      _ ≤ (1 : ℝ) / ((k₀ : ℝ) * (p : ℝ) ^ k₀) * (1 - 1 / (p : ℝ))⁻¹ :=
          hhs.summable.sum_le_tsum _ (fun _ _ ↦ by positivity) |>.trans_eq hhs.tsum_eq
      _ = 1 / ((k₀ : ℝ) * (p : ℝ) ^ (k₀ - 1) * ((p : ℝ) - 1)) := by
          have hpk : (p : ℝ) ^ k₀ = (p : ℝ) ^ (k₀ - 1) * (p : ℝ) := by
            conv_lhs => rw [show k₀ = (k₀ - 1) + 1 by omega, pow_succ]
          rw [hpk]; field_simp
  -- Split by p ≤ N := ⌊√y⌋₊ vs p > N
  set N : ℕ := ⌊Real.sqrt y⌋₊
  have hN8 : 8 ≤ N := Nat.le_floor hsq_ge
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_le : (N : ℝ) ≤ Real.sqrt y := Nat.floor_le (Real.sqrt_nonneg y)
  have hN_gt : (7 / 8 : ℝ) * Real.sqrt y ≤ (N : ℝ) := by
    have := Nat.lt_floor_add_one (Real.sqrt y); linarith
  have hgroup : ∑ pk ∈ Pairs, (1 : ℝ) / ((pk.2 : ℝ) * (pk.1 : ℝ) ^ pk.2) =
      ∑ p ∈ Pset,
        ∑ k ∈ (Icc 2 M).filter (fun k ↦ ⌊y⌋₊ < p ^ k ∧ p ^ k ≤ M),
          (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) := by
    simp only [Pairs, sum_filter, sum_product]
  -- Small primes p ≤ N: each inner sum ≤ 2 / (3 y), count ≤ N / 2 ≤ √y / 2
  have hsmall : ∑ p ∈ Pset.filter (fun p ↦ p ≤ N),
        ∑ k ∈ (Icc 2 M).filter (fun k ↦ ⌊y⌋₊ < p ^ k ∧ p ^ k ≤ M),
          (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) ≤
      1 / (3 * Real.sqrt y) := by
    have hinner (p : ℕ) (hp : p ∈ Pset.filter (fun p ↦ p ≤ N)) :
        ∑ k ∈ (Icc 2 M).filter (fun k ↦ ⌊y⌋₊ < p ^ k ∧ p ^ k ≤ M),
          (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) ≤ 2 / (3 * y) := by
      set Ks := (Icc 2 M).filter (fun k ↦ ⌊y⌋₊ < p ^ k ∧ p ^ k ≤ M)
      rcases Ks.eq_empty_or_nonempty with hemp | hne
      · rw [hemp, sum_empty]; positivity
      · have hpr : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
        have hpN : p ≤ N := (mem_filter.mp hp).2
        set k₀ := Ks.min' hne
        have hk₀_mem : k₀ ∈ Ks := min'_mem Ks hne
        have hk₀_gt : y < (p : ℝ) ^ k₀ := by
          have := Nat.lt_of_floor_lt (mem_filter.mp hk₀_mem).2.1
          exact_mod_cast this
        have hk₀_ge3 : 3 ≤ k₀ := by
          have hk2 : 2 ≤ k₀ := (mem_Icc.mp (mem_filter.mp hk₀_mem).1).1
          by_contra! hlt
          have hk_eq : k₀ = 2 := by omega
          rw [hk_eq] at hk₀_gt
          have hple : (p : ℝ) ≤ Real.sqrt y :=
            (show (p : ℝ) ≤ (N : ℝ) by exact_mod_cast hpN).trans hN_le
          have hp2 : (p : ℝ) ^ 2 ≤ y := by
            calc (p : ℝ) ^ 2 ≤ (Real.sqrt y) ^ 2 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg p) hple 2
              _ = y := Real.sq_sqrt hy_pos.le
          linarith
        have hg := hgeom_tail hpr.two_le (show 1 ≤ k₀ by omega) Ks (fun k hk ↦ min'_le Ks k hk)
        refine hg.trans ?_
        have hden : (3 : ℝ) * y ≤ (k₀ : ℝ) * (p : ℝ) ^ (k₀ - 1) * ((p : ℝ) - 1) * 2 := by
          have h2p : (p : ℝ) ≤ 2 * ((p : ℝ) - 1) := by
            have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
            linarith
          have hpk : (p : ℝ) ^ k₀ ≤ (p : ℝ) ^ (k₀ - 1) * (2 * ((p : ℝ) - 1)) := by
            conv_lhs => rw [show k₀ = (k₀ - 1) + 1 by omega, pow_succ]
            exact mul_le_mul_of_nonneg_left h2p (by positivity)
          have hk3 : (3 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_ge3
          have h1 : (3 : ℝ) * y ≤ (k₀ : ℝ) * (p : ℝ) ^ k₀ :=
            mul_le_mul hk3 hk₀_gt.le hy_pos.le (by positivity)
          have h2 : (k₀ : ℝ) * (p : ℝ) ^ k₀ ≤
              (k₀ : ℝ) * ((p : ℝ) ^ (k₀ - 1) * (2 * ((p : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left hpk (by positivity)
          linarith
        have hpos_r : (0 : ℝ) < (k₀ : ℝ) * (p : ℝ) ^ (k₀ - 1) * ((p : ℝ) - 1) := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
          exact mul_pos (by positivity) (by linarith)
        rw [div_le_div_iff₀ hpos_r (by positivity)]; linarith
    have hsub_P : Pset.filter (fun p ↦ p ≤ N) ⊆ (Icc 2 N).filter Nat.Prime := fun p hp ↦ by
      obtain ⟨hpP, hpN⟩ := mem_filter.mp hp
      obtain ⟨hpI, hpr⟩ := mem_filter.mp hpP
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hpI).1, hpN⟩, hpr⟩
    have hcard_le : ((Pset.filter (fun p ↦ p ≤ N)).card : ℝ) ≤ Real.sqrt y / 2 :=
      (show ((Pset.filter (fun p ↦ p ≤ N)).card : ℝ) ≤ (((Icc 2 N).filter Nat.Prime).card : ℝ) by
        exact_mod_cast card_le_card hsub_P).trans
        ((card_primes_le_half hN8).trans (by linarith))
    calc
      _ ≤ ∑ _p ∈ Pset.filter (fun p ↦ p ≤ N), (2 : ℝ) / (3 * y) := sum_le_sum hinner
      _ = ((Pset.filter (fun p ↦ p ≤ N)).card : ℝ) * (2 / (3 * y)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (Real.sqrt y / 2) * (2 / (3 * y)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 1 / (3 * Real.sqrt y) := by
          have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
          have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
          field_simp; linarith
  -- Large primes p > N: each inner sum ≤ 1 / (2 p (p - 1)), telescoping to ≤ 1 / (2 N)
  have hlarge : ∑ p ∈ Pset.filter (fun p ↦ ¬ p ≤ N),
        ∑ k ∈ (Icc 2 M).filter (fun k ↦ ⌊y⌋₊ < p ^ k ∧ p ^ k ≤ M),
          (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) ≤
      1 / (2 * (N : ℝ)) := by
    have hsub_L : Pset.filter (fun p ↦ ¬ p ≤ N) ⊆ Icc (N + 1) M := fun p hp ↦ by
      obtain ⟨hpP, hgt⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨by omega, (mem_Icc.mp (mem_filter.mp hpP).1).2⟩
    have htele : ∀ K : ℕ,
        ∑ n ∈ Icc (N + 1) (N + K), (1 : ℝ) / (2 * (n : ℝ) * ((n : ℝ) - 1)) ≤
          1 / (2 * (N : ℝ)) := by
      intro K
      suffices ∑ n ∈ Icc (N + 1) (N + K), ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
          1 / (N : ℝ) - 1 / ((N + K : ℕ) : ℝ) by
        have heq : ∑ n ∈ Icc (N + 1) (N + K), (1 : ℝ) / (2 * (n : ℝ) * ((n : ℝ) - 1)) =
            (1 / 2 : ℝ) * ∑ n ∈ Icc (N + 1) (N + K), ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
          rw [mul_sum]
          refine sum_congr rfl fun n hn ↦ ?_
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
            have := (mem_Icc.mp hn).1; exact_mod_cast (show 2 ≤ n by omega)
          have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
          field_simp; ring
        rw [heq, this]
        have hnn : (0 : ℝ) ≤ 1 / ((N + K : ℕ) : ℝ) := by positivity
        have hmul : (1 / 2 : ℝ) * (1 / (N : ℝ)) = 1 / (2 * (N : ℝ)) := by ring
        linarith
      induction K with
      | zero =>
        simp only [Nat.add_zero, show Icc (N + 1) N = ∅ from Icc_eq_empty (by omega),
          sum_empty, sub_self]
      | succ j ih =>
        have hsp : Icc (N + 1) (N + (j + 1)) = insert (N + j + 1) (Icc (N + 1) (N + j)) := by
          ext n; simp only [mem_Icc, mem_insert]; omega
        rw [hsp, sum_insert (by simp only [mem_Icc]; omega), ih]
        push_cast; ring
    calc
      _ ≤ ∑ p ∈ Pset.filter (fun p ↦ ¬ p ≤ N), (1 : ℝ) / (2 * (p : ℝ) * ((p : ℝ) - 1)) := by
          refine sum_le_sum fun p hp ↦ ?_
          have hpr : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
          have hg := hgeom_tail hpr.two_le (k₀ := 2) (by decide)
            ((Icc 2 M).filter (fun k ↦ ⌊y⌋₊ < p ^ k ∧ p ^ k ≤ M))
            (fun k hk ↦ (mem_Icc.mp (mem_filter.mp hk).1).1)
          simpa only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one, mul_assoc] using hg
      _ ≤ ∑ n ∈ Icc (N + 1) M, (1 : ℝ) / (2 * (n : ℝ) * ((n : ℝ) - 1)) :=
          sum_le_sum_of_subset_of_nonneg hsub_L fun n hn _ ↦ by
            have : (2 : ℝ) ≤ (n : ℝ) := by
              have := (mem_Icc.mp hn).1; exact_mod_cast (show 2 ≤ n by omega)
            exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith))
      _ ≤ 1 / (2 * (N : ℝ)) := by
          by_cases hNM : N ≤ M
          · obtain ⟨K, hMK⟩ := Nat.exists_eq_add_of_le hNM
            rw [hMK]; exact htele K
          · rw [Icc_eq_empty (by omega), sum_empty]; positivity
  -- Combine small + large: 1/(3 √y) + 1/(2 N) ≤ (1/3 + 4/7)/√y = 19/(21 √y) ≤ 1/√y
  have h12 : 1 / (2 * (N : ℝ)) ≤ 4 / (7 * Real.sqrt y) := by
    have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hsplit_P : ∑ p ∈ Pset,
        ∑ k ∈ (Icc 2 M).filter (fun k ↦ ⌊y⌋₊ < p ^ k ∧ p ^ k ≤ M),
          (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) =
      (∑ p ∈ Pset.filter (fun p ↦ p ≤ N),
        ∑ k ∈ (Icc 2 M).filter (fun k ↦ ⌊y⌋₊ < p ^ k ∧ p ^ k ≤ M),
          (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k)) +
      (∑ p ∈ Pset.filter (fun p ↦ ¬ p ≤ N),
        ∑ k ∈ (Icc 2 M).filter (fun k ↦ ⌊y⌋₊ < p ^ k ∧ p ^ k ≤ M),
          (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k)) :=
    (sum_filter_add_sum_filter_not Pset (fun p ↦ p ≤ N) _).symm
  have hcomb : 1 / (3 * Real.sqrt y) + 4 / (7 * Real.sqrt y) ≤ 1 / Real.sqrt y := by
    have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
    have : 1 / (3 * Real.sqrt y) + 4 / (7 * Real.sqrt y) = (19 / 21 : ℝ) * (1 / Real.sqrt y) := by
      field_simp; ring
    rw [this]; exact mul_le_of_le_one_left (by positivity) (by norm_num)
  linarith

/-- **Lemma 4.2 (Explicit Mertens second theorem)** (eq. (4.2), with the sharper prime-power term
`log X₁ / √X₁`). -/
lemma mertens_second_explicit {X₁ C₁ E₁ : ℝ} (hX₁ : 64 ≤ X₁)
    (hL : ∀ t : ℝ, X₁ ≤ t → |vonMangoldtL t - Real.log t - C₁| ≤ E₁) :
    let E₂ : ℝ := 2 * E₁ + Real.log X₁ / Real.sqrt X₁
    ∀ y x : ℝ, X₁ ≤ y → y ≤ x →
      |(∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log x / Real.log y)| ≤ E₂ / Real.log y := by
  intro E₂ y x hy hyx
  have hlog64 : (4 : ℝ) < Real.log 64 := by
    have : Real.log (64 : ℝ) = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [this]; linarith [log_two_tight.1]
  have hlogX₁ : 4 < Real.log X₁ := lt_of_lt_of_le hlog64 (Real.log_le_log (by norm_num) hX₁)
  have hy_pos : 0 < y := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogy : 4 < Real.log y := lt_of_lt_of_le hlogX₁ (Real.log_le_log (by linarith) hy)
  have hlogx : 4 < Real.log x := lt_of_lt_of_le hlogy (Real.log_le_log hy_pos hyx)
  -- Abel summation on ∑_{y < n ≤ x} Λ(n) / (n log n)
  let c (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n / (n : ℝ)
  have hc0 : c 0 = 0 := by simp [c]
  let f (t : ℝ) : ℝ := (Real.log t)⁻¹
  have hdf : ∀ t ∈ Set.Icc y x, HasDerivAt f (-(t * (Real.log t) ^ 2)⁻¹) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hy_pos ht.1
    have hlt_pos : 0 < Real.log t := by linarith [Real.log_le_log hy_pos ht.1]
    refine ((Real.hasDerivAt_log ht_pos.ne').inv hlt_pos.ne').congr_deriv ?_
    have : t ≠ 0 := ht_pos.ne'; have : Real.log t ≠ 0 := hlt_pos.ne'; field_simp
  have hcont_d : ContinuousOn (fun t : ℝ ↦ -(t * (Real.log t) ^ 2)⁻¹) (Set.Icc y x) := by
    refine (ContinuousOn.inv₀ (continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht ↦
      (lt_of_lt_of_le hy_pos ht.1).ne').pow 2)) fun t ht ↦ ?_).neg
    have ht_pos : 0 < t := lt_of_lt_of_le hy_pos ht.1
    have hlt_pos : 0 < Real.log t := by linarith [Real.log_le_log hy_pos ht.1]
    exact (mul_pos ht_pos (sq_pos_of_pos hlt_pos)).ne'
  have hint_d : IntegrableOn (deriv f) (Set.Icc y x) :=
    hcont_d.integrableOn_Icc.congr_fun (fun t ht ↦ ((hdf t ht).deriv).symm) measurableSet_Icc
  have hab := abel_sum_Ioc c hc0 hy_pos.le hyx (fun t ht ↦ (hdf t ht).differentiableAt) hint_d
  change ∑ k ∈ Ioc ⌊y⌋₊ ⌊x⌋₊, f k * c k =
    f x * vonMangoldtL x - f y * vonMangoldtL y -
      ∫ t in Set.Ioc y x, deriv f t * vonMangoldtL t at hab
  -- Two exact elementary integrals on (y, x]
  have hint1 : ∫ t in Set.Ioc y x, (1 : ℝ) / (t * Real.log t) =
      Real.log (Real.log x / Real.log y) := by
    rw [← intervalIntegral.integral_of_le hyx]
    have hder : ∀ t ∈ Set.uIcc y x,
        HasDerivAt (fun u ↦ Real.log (Real.log u)) ((1 : ℝ) / (t * Real.log t)) t := by
      intro t ht; rw [Set.uIcc_of_le hyx] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hy_pos ht.1
      have hlt_pos : 0 < Real.log t := by linarith [Real.log_le_log hy_pos ht.1]
      refine ((Real.hasDerivAt_log hlt_pos.ne').comp t
        (Real.hasDerivAt_log ht_pos.ne')).congr_deriv ?_
      have : t ≠ 0 := ht_pos.ne'; have : Real.log t ≠ 0 := hlt_pos.ne'; field_simp
    have hci : ContinuousOn (fun t : ℝ ↦ (1 : ℝ) / (t * Real.log t)) (Set.uIcc y x) := by
      rw [Set.uIcc_of_le hyx]
      exact ContinuousOn.div continuousOn_const
        (continuousOn_id.mul (Real.continuousOn_log.mono fun t ht ↦
          (lt_of_lt_of_le hy_pos ht.1).ne'))
        fun t ht ↦ (mul_pos (lt_of_lt_of_le hy_pos ht.1)
          (by linarith [Real.log_le_log hy_pos ht.1])).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hci.intervalIntegrable,
      Real.log_div (by linarith) (by linarith)]
  have hint2 : ∫ t in Set.Ioc y x, (1 : ℝ) / (t * (Real.log t) ^ 2) =
      1 / Real.log y - 1 / Real.log x := by
    rw [← intervalIntegral.integral_of_le hyx]
    have hder : ∀ t ∈ Set.uIcc y x,
        HasDerivAt (fun u ↦ -f u) ((1 : ℝ) / (t * (Real.log t) ^ 2)) t := by
      intro t ht; rw [Set.uIcc_of_le hyx] at ht
      have h := (hdf t ht).neg; rw [neg_neg, ← one_div] at h; exact h
    have hci : ContinuousOn (fun t : ℝ ↦ (1 : ℝ) / (t * (Real.log t) ^ 2)) (Set.uIcc y x) := by
      rw [Set.uIcc_of_le hyx]
      exact hcont_d.neg.congr fun t _ ↦ by simp [one_div]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hci.intervalIntegrable]
    simp only [f, one_div]; ring
  -- Rewrite via L₁(t) = L(t) - log t - C₁
  let L₁ (t : ℝ) : ℝ := vonMangoldtL t - Real.log t - C₁
  have hint_w : IntegrableOn (fun t : ℝ ↦ (1 : ℝ) / (t * (Real.log t) ^ 2)) (Set.Ioc y x) :=
    (hcont_d.neg.congr fun t _ ↦ by simp [one_div]).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hint_L1 : IntegrableOn (fun t : ℝ ↦ L₁ t / (t * (Real.log t) ^ 2)) (Set.Ioc y x) := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ L₁ t / (t * (Real.log t) ^ 2))
        (volume.restrict (Set.Ioc y x)) :=
      (((vonMangoldtL_monotone.measurable.sub Real.measurable_log).sub measurable_const).div
        (measurable_id.mul (Real.measurable_log.pow_const 2))).aestronglyMeasurable
    refine (hint_w.const_mul E₁).mono' hmeas
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    have ht_pos : 0 < t := lt_trans hy_pos ht.1
    have hlt_pos : 0 < Real.log t := by linarith [Real.log_lt_log hy_pos ht.1]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos ht_pos (sq_pos_of_pos hlt_pos)),
      mul_one_div]
    exact div_le_div_of_nonneg_right (hL t (hy.trans ht.1.le)) (by positivity)
  have hint_log : IntegrableOn (fun t : ℝ ↦ (1 : ℝ) / (t * Real.log t)) (Set.Ioc y x) :=
    (ContinuousOn.div continuousOn_const
      (continuousOn_id.mul (Real.continuousOn_log.mono fun t ht ↦
        (lt_of_lt_of_le hy_pos ht.1).ne'))
      fun t ht ↦ (mul_pos (lt_of_lt_of_le hy_pos ht.1)
        (by linarith [Real.log_le_log hy_pos ht.1])).ne').integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hvm_err : |(∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊,
        ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ))) -
      Real.log (Real.log x / Real.log y)| ≤ 2 * E₁ / Real.log y := by
    have hsum_eq : ∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊,
          ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) =
        ∑ k ∈ Ioc ⌊y⌋₊ ⌊x⌋₊, f k * c k :=
      sum_congr rfl fun k _ ↦ by dsimp only [f, c]; ring
    have hint_eq : -(∫ t in Set.Ioc y x, deriv f t * vonMangoldtL t) =
        Real.log (Real.log x / Real.log y) + C₁ * (1 / Real.log y - 1 / Real.log x) +
          ∫ t in Set.Ioc y x, L₁ t / (t * (Real.log t) ^ 2) := by
      rw [← integral_neg]
      have hcg : ∫ t in Set.Ioc y x, -(deriv f t * vonMangoldtL t) =
          ∫ t in Set.Ioc y x,
            ((1 : ℝ) / (t * Real.log t) + C₁ * ((1 : ℝ) / (t * (Real.log t) ^ 2)) +
              L₁ t / (t * (Real.log t) ^ 2)) :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
          have ht_pos : 0 < t := lt_trans hy_pos ht.1
          have hlt_pos : 0 < Real.log t := by linarith [Real.log_lt_log hy_pos ht.1]
          rw [(hdf t (Set.Ioc_subset_Icc_self ht)).deriv]
          dsimp only [L₁]; field_simp; ring
      have h12 : IntegrableOn (fun t : ℝ ↦ (1 : ℝ) / (t * Real.log t) +
          C₁ * ((1 : ℝ) / (t * (Real.log t) ^ 2))) (Set.Ioc y x) :=
        hint_log.add (hint_w.const_mul C₁)
      rw [hcg, integral_add h12 hint_L1,
        integral_add hint_log (hint_w.const_mul C₁), integral_const_mul, hint1, hint2]
    have halg : (∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊,
          ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ))) -
        Real.log (Real.log x / Real.log y) =
        L₁ x / Real.log x - L₁ y / Real.log y +
          ∫ t in Set.Ioc y x, L₁ t / (t * (Real.log t) ^ 2) := by
      rw [hsum_eq, hab, show f x * vonMangoldtL x - f y * vonMangoldtL y -
          (∫ t in Set.Ioc y x, deriv f t * vonMangoldtL t) =
          f x * vonMangoldtL x - f y * vonMangoldtL y +
          -(∫ t in Set.Ioc y x, deriv f t * vonMangoldtL t) by ring, hint_eq]
      have hLx : vonMangoldtL x = L₁ x + Real.log x + C₁ := by dsimp only [L₁]; ring
      have hLy : vonMangoldtL y = L₁ y + Real.log y + C₁ := by dsimp only [L₁]; ring
      rw [hLx, hLy]; dsimp only [f]; field_simp; ring
    have hb1 : |L₁ x / Real.log x| ≤ E₁ / Real.log x := by
      rw [abs_div, abs_of_pos (show 0 < Real.log x by linarith)]
      exact div_le_div_of_nonneg_right (hL x (hy.trans hyx)) (by linarith)
    have hb2 : |L₁ y / Real.log y| ≤ E₁ / Real.log y := by
      rw [abs_div, abs_of_pos (show 0 < Real.log y by linarith)]
      exact div_le_div_of_nonneg_right (hL y hy) (by linarith)
    have hb3 : |∫ t in Set.Ioc y x, L₁ t / (t * (Real.log t) ^ 2)| ≤
        E₁ * (1 / Real.log y - 1 / Real.log x) := by
      have h := norm_integral_le_of_norm_le
        (f := fun t : ℝ ↦ L₁ t / (t * (Real.log t) ^ 2)) (hint_w.const_mul E₁)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
          have ht_pos : 0 < t := lt_trans hy_pos ht.1
          have hlt_pos : 0 < Real.log t := by linarith [Real.log_lt_log hy_pos ht.1]
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos ht_pos (sq_pos_of_pos hlt_pos)),
            mul_one_div]
          exact div_le_div_of_nonneg_right (hL t (hy.trans ht.1.le)) (by positivity))
      rwa [Real.norm_eq_abs, integral_const_mul, hint2] at h
    rw [halg]
    have ht1 := abs_add_le (L₁ x / Real.log x - L₁ y / Real.log y)
      (∫ t in Set.Ioc y x, L₁ t / (t * (Real.log t) ^ 2))
    have ht2 := abs_sub (L₁ x / Real.log x) (L₁ y / Real.log y)
    have hsimp : E₁ / Real.log x + E₁ / Real.log y + E₁ * (1 / Real.log y - 1 / Real.log x) =
        2 * E₁ / Real.log y := by ring
    linarith
  -- Bound prime-power tail 1 / √y ≤ (log X₁ / √X₁) / log y
  obtain ⟨hpp_nn, hpp_le⟩ := prime_power_harmonic_tail (hX₁.trans hy)
  have hpp_mono : 1 / Real.sqrt y ≤ (Real.log X₁ / Real.sqrt X₁) / Real.log y := by
    rw [le_div_iff₀ (by linarith), one_div_mul_eq_div]
    rcases eq_or_lt_of_le hy with rfl | hlt
    · exact le_rfl
    · let g (t : ℝ) : ℝ := Real.log t / Real.sqrt t
      have hdg : ∀ t ∈ Set.Icc X₁ y,
          HasDerivAt g ((1 - Real.log t / 2) / (t * Real.sqrt t)) t := by
        intro t ht
        have ht_pos : 0 < t := by linarith [ht.1]
        have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
        have h := (Real.hasDerivAt_log ht_pos.ne').div (Real.hasDerivAt_sqrt ht_pos.ne') hsq_pos.ne'
        refine h.congr_deriv ?_
        have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
        have : t ≠ 0 := ht_pos.ne'; have : Real.sqrt t ≠ 0 := hsq_pos.ne'
        field_simp; rw [hsq]; ring
      obtain ⟨u, hu, hsl⟩ := exists_deriv_eq_slope g hlt
        (fun t ht ↦ (hdg t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hdg t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      have hu_log : 4 < Real.log u :=
        lt_trans hlogX₁ (Real.log_lt_log (by linarith) hu.1)
      have hu_pos : 0 < u := by linarith [hu.1]
      have hd_eq : (g y - g X₁) / (y - X₁) = (1 - Real.log u / 2) / (u * Real.sqrt u) :=
        hsl.symm.trans (hdg u (Set.Ioo_subset_Icc_self hu)).deriv
      have hd_neg : (g y - g X₁) / (y - X₁) ≤ 0 := by
        rw [hd_eq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have hdiff_le : g y - g X₁ ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg hd_neg (sub_pos.mpr hlt).le
        rwa [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at this
      dsimp only [g] at hdiff_le; linarith
  have hfin : |(∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log x / Real.log y)| ≤
      2 * E₁ / Real.log y + (Real.log X₁ / Real.sqrt X₁) / Real.log y := by
    rw [abs_le] at hvm_err ⊢
    exact ⟨by linarith, by linarith⟩
  have : 2 * E₁ / Real.log y + (Real.log X₁ / Real.sqrt X₁) / Real.log y = E₂ / Real.log y := by
    dsimp only [E₂]; ring
  linarith

/-! ### Theorem 4.3(1): Explicit Mertens third theorem and pure real proof of `C_M = -γ` -/

/-- Elementary logarithm inequality `0 ≤ -log(1 - u) - u ≤ u^2 / (2 * (1 - u))` on `[0, 1)`. -/
private lemma neg_log_one_sub_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 ≤ -Real.log (1 - u) - u ∧ -Real.log (1 - u) - u ≤ u ^ 2 / (2 * (1 - u)) := by
  have h1u : 0 < 1 - u := by linarith
  refine ⟨?_, ?_⟩
  · have := Real.log_le_sub_one_of_pos h1u; linarith
  · rcases eq_or_lt_of_le hu0 with rfl | hpos
    · simp
    · let g (t : ℝ) : ℝ := t ^ 2 / (2 * (1 - t)) - (-Real.log (1 - t) - t)
      have hdg : ∀ t ∈ Set.Icc 0 u, HasDerivAt g (t ^ 2 / (2 * (1 - t) ^ 2)) t := by
        intro t ht
        have h1t : 0 < 1 - t := by linarith [ht.2]
        have h1 : HasDerivAt (fun s ↦ s ^ 2 / (2 * (1 - s)))
            ((2 * t * (2 * (1 - t)) - t ^ 2 * (-2)) / (2 * (1 - t)) ^ 2) t := by
          have hn : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
            simpa using (hasDerivAt_pow 2 t)
          have hd : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s)) (-2) t := by
            simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul 2
          exact hn.div hd (by positivity)
        have h2 : HasDerivAt (fun s ↦ -Real.log (1 - s) - s) ((1 - t)⁻¹ - 1) t := by
          have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
            (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
          have hl := hsub.log h1t.ne'
          refine (hl.neg.sub (hasDerivAt_id' t)).congr_deriv ?_
          have : 1 - t ≠ 0 := h1t.ne'; field_simp; ring
        refine (h1.sub h2).congr_deriv ?_
        have : 1 - t ≠ 0 := h1t.ne'; field_simp; ring
      obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope g hpos
        (fun t ht ↦ (hdg t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hdg t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      have hd_eq : (g u - g 0) / (u - 0) = c ^ 2 / (2 * (1 - c) ^ 2) :=
        hsl.symm.trans (hdg c (Set.Ioo_subset_Icc_self hc)).deriv
      have h1c : 0 < 1 - c := by linarith [hc.2]
      have hnn : 0 ≤ (g u - g 0) / (u - 0) := by rw [hd_eq]; positivity
      have hgu : 0 ≤ g u := by
        have hg0 : g 0 = 0 := by simp [g]
        have := mul_nonneg hnn hpos.le
        rw [sub_zero, div_mul_cancel₀ _ hpos.ne', hg0, sub_zero] at this
        exact this
      dsimp only [g] at hgu; linarith

/-- Monotonicity of `u ↦ -log(1 - u) - u` on `[0, 1)`. -/
private lemma neg_log_one_sub_sub_mono {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v < 1) :
    -Real.log (1 - u) - u ≤ -Real.log (1 - v) - v := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · let g (t : ℝ) : ℝ := -Real.log (1 - t) - t
    have hdg : ∀ t ∈ Set.Icc u v, HasDerivAt g (t / (1 - t)) t := by
      intro t ht
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
      refine ((hsub.log h1t.ne').neg.sub (hasDerivAt_id' t)).congr_deriv ?_
      have : 1 - t ≠ 0 := h1t.ne'; field_simp; ring
    obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope g hlt
      (fun t ht ↦ (hdg t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdg t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    have h1c : 0 < 1 - c := by linarith [hc.2]
    have hc0 : 0 ≤ c := hu0.trans hc.1.le
    have hd_nn : 0 ≤ (g v - g u) / (v - u) := by
      rw [hsl.symm.trans (hdg c (Set.Ioo_subset_Icc_self hc)).deriv]; positivity
    have := mul_nonneg hd_nn (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at this
    dsimp only [g] at this; linarith

/-- Euler's integral `∫_{0}^{∞} log u * exp(-u) du = -γ` from `Γ'(1) = -γ`. -/
private lemma integral_log_mul_exp_neg_Ioi :
    ∫ u : ℝ in Set.Ioi (0 : ℝ), Real.log u * Real.exp (-u) = -Real.eulerMascheroniConstant := by
  have h1 : HasDerivAt Complex.Gamma (-Real.eulerMascheroniConstant : ℂ) 1 :=
    Complex.hasDerivAt_Gamma_one
  have h2 := Complex.hasDerivAt_GammaIntegral (s := 1) (by simp)
  have heq : Complex.Gamma =ᶠ[𝓝 (1 : ℂ)] Complex.GammaIntegral := by
    have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)] with s hs
    exact Complex.Gamma_eq_integral hs
  have huniq : (∫ t : ℝ in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ ((1 : ℂ) - 1) * ((Real.log t * Real.exp (-t) : ℝ) : ℂ)) =
      (-Real.eulerMascheroniConstant : ℂ) := by
    have h2' : HasDerivAt Complex.Gamma _ 1 := h2.congr_of_eventuallyEq heq
    convert h2'.unique h1 using 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by push_cast; rfl
  have hsimp : (∫ t : ℝ in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ ((1 : ℂ) - 1) * ((Real.log t * Real.exp (-t) : ℝ) : ℂ)) =
      ((∫ t : ℝ in Set.Ioi (0 : ℝ), Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
    have hc : (∫ t : ℝ in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ ((1 : ℂ) - 1) * ((Real.log t * Real.exp (-t) : ℝ) : ℂ)) =
        ∫ t : ℝ in Set.Ioi (0 : ℝ), ((Real.log t * Real.exp (-t) : ℝ) : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp
    rw [hc]; exact integral_ofReal
  exact Complex.ofReal_injective (by rw [← hsimp, huniq, ← Complex.ofReal_neg])

/-- `log u * exp(-u)` is integrable on `(0, ∞)`. -/
private lemma integrableOn_log_mul_exp_neg :
    IntegrableOn (fun u : ℝ ↦ Real.log u * Real.exp (-u)) (Set.Ioi (0 : ℝ)) := by
  have hun : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun h ↦ by by_cases h1 : u ≤ 1; exacts [Or.inl ⟨h, h1⟩, Or.inr (by linarith)],
      fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ by linarith)⟩
  rw [hun]
  refine IntegrableOn.union ?_ ?_
  · have hlog : IntegrableOn Real.log (Set.Ioc (0 : ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        intervalIntegral.intervalIntegrable_log'
    refine hlog.norm.mono'
      (Real.measurable_log.aestronglyMeasurable.mul (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [hu.1]))
  · have hdom : IntegrableOn (fun u : ℝ ↦ 2 * Real.exp (-(1 / 2 : ℝ) * u)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 1).const_mul 2
    refine hdom.mono'
      (Real.measurable_log.aestronglyMeasurable.mul (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
    have hu_pos : 0 < u := by linarith [Set.mem_Ioi.mp hu]
    have hlu : 0 ≤ Real.log u := Real.log_nonneg (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlu (Real.exp_pos _).le)]
    have h1 : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
    have h2 : u / 2 ≤ Real.exp (u / 2) := (by linarith [Real.add_one_le_exp (u / 2)])
    have h3 : u * Real.exp (-u) ≤ 2 * Real.exp (-(1 / 2 : ℝ) * u) := by
      have : Real.exp (-u) = Real.exp (-(1 / 2 : ℝ) * u) * Real.exp (-(u / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]
      have h4 : u * Real.exp (-(u / 2)) ≤ 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
      nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * u)]
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h3

/-- Pure real `σ → 1⁺` identification: if `log(D(y) log y) → C_M` as `y → ∞`, then
`C_M = -Real.eulerMascheroniConstant`. -/
private lemma mertens_constant_eq_neg_gamma {C_M : ℝ}
    (hlim : Tendsto (fun y : ℝ ↦ Real.log (mertensD y * Real.log y)) atTop (nhds C_M)) :
    C_M = -Real.eulerMascheroniConstant := by
  -- Convergent prime-square defect series S₂ = ∑_p (-log(1 - 1/p) - 1/p)
  let g₂ (p : Nat.Primes) : ℝ := -Real.log (1 - (p : ℝ)⁻¹) - (p : ℝ)⁻¹
  have hg₂_nn (p : Nat.Primes) : 0 ≤ g₂ p :=
    (neg_log_one_sub_sub_bounds (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt))).1
  have hsum_g₂ : Summable g₂ := by
    have hdom : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
      simp
    refine Summable.of_nonneg_of_le hg₂_nn (fun p ↦ ?_) (hdom.comp_injective Subtype.val_injective)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have hbd := (neg_log_one_sub_sub_bounds (u := (p : ℝ)⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ (by linarith))).2
    refine hbd.trans ?_
    have h1p : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
      have : (p : ℝ)⁻¹ ≤ 1 / 2 := by simpa only [one_div] using one_div_le_one_div_of_le two_pos hp2
      linarith
    have : ((p : ℝ)⁻¹) ^ 2 / (2 * (1 - (p : ℝ)⁻¹)) ≤ ((p : ℝ)⁻¹) ^ 2 / (2 * (1 / 2)) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    norm_num at this
    change ((p : ℝ)⁻¹) ^ 2 / (2 * (1 - (p : ℝ)⁻¹)) ≤ 1 / (p : ℝ) ^ 2
    simpa only [inv_pow, one_div] using this
  set S₂ : ℝ := ∑' p : Nat.Primes, g₂ p
  set B_M : ℝ := -C_M - S₂
  -- Partial prime harmonic sum B(t) = ∑_{p ≤ t} 1/p = log(log t) + B_M + η(t) with η(t) → 0
  let B (t : ℝ) : ℝ := ∑ p ∈ (Icc 2 ⌊t⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
  let η (t : ℝ) : ℝ := B t - Real.log (Real.log t) - B_M
  have hη_lim : Tendsto η atTop (nhds 0) := by
    -- Relate log(D(t) log t) = -∑_{p < t} (1/p + g₂(p)) + log(log t)
    have hS2_partial : Tendsto
        (fun t : ℝ ↦ ∑ p ∈ (range ⌈t⌉₊).filter Nat.Prime,
          (-Real.log (1 - (p : ℝ)⁻¹) - (p : ℝ)⁻¹))
        atTop (nhds S₂) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hts := Metric.tendsto_nhds.mp hsum_g₂.hasSum
      obtain ⟨F, hF⟩ := eventually_atTop.mp (hts ε hε)
      let M : ℕ := F.sup (fun p : Nat.Primes ↦ (p : ℕ)) + 1
      refine ⟨(M : ℝ), fun t ht ↦ ?_⟩
      have hMt : M ≤ ⌈t⌉₊ := by simpa only [Nat.ceil_natCast] using Nat.ceil_mono ht
      let Ft : Finset Nat.Primes :=
        ((range ⌈t⌉₊).filter Nat.Prime).attach.map
          ⟨fun x ↦ ⟨x.1, (mem_filter.mp x.2).2⟩, fun a b h ↦
            Subtype.ext (by simpa using congrArg Subtype.val h)⟩
      have hFsub : F ⊆ Ft := by
        intro p hp
        have hlt : (p : ℕ) < ⌈t⌉₊ :=
          lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f := fun q : Nat.Primes ↦ (q : ℕ)) hp)) hMt
        have hmem : (p : ℕ) ∈ (range ⌈t⌉₊).filter Nat.Prime :=
          mem_filter.mpr ⟨mem_range.mpr hlt, p.prop⟩
        exact mem_map.mpr ⟨⟨p.1, hmem⟩, mem_attach _ _, Subtype.ext rfl⟩
      have heq_sum : ∑ p ∈ Ft, g₂ p =
          ∑ p ∈ (range ⌈t⌉₊).filter Nat.Prime, (-Real.log (1 - (p : ℝ)⁻¹) - (p : ℝ)⁻¹) := by
        simp only [Ft, sum_map, g₂]
        exact sum_attach ((range ⌈t⌉₊).filter Nat.Prime)
          (fun n ↦ -Real.log (1 - (n : ℝ)⁻¹) - (n : ℝ)⁻¹)
      rw [← heq_sum]
      exact hF Ft hFsub
    have hdiff_B : Tendsto
        (fun t : ℝ ↦ B t - ∑ p ∈ (range ⌈t⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
        atTop (nhds 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero' (eventually_ge_atTop (2 : ℝ) |>.mono fun _ _ ↦ norm_nonneg _)
          (eventually_ge_atTop (2 : ℝ) |>.mono fun t ht ↦ show
            ‖B t - ∑ p ∈ (range ⌈t⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)‖ ≤ 1 / t by
            have hsub : (range ⌈t⌉₊).filter Nat.Prime ⊆ (Icc 2 ⌊t⌋₊).filter Nat.Prime := by
              intro p hp
              obtain ⟨hpr, hprime⟩ := mem_filter.mp hp
              have hlt : (p : ℝ) < t := Nat.lt_ceil.mp (mem_range.mp hpr)
              exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.two_le,
                (Nat.le_floor_iff (by linarith)).mpr hlt.le⟩, hprime⟩
            dsimp only [B]
            rw [Real.norm_eq_abs, ← sum_sdiff hsub, add_sub_cancel_right]
            have hsdiff_sub : ((Icc 2 ⌊t⌋₊).filter Nat.Prime) \ ((range ⌈t⌉₊).filter Nat.Prime) ⊆
                {⌊t⌋₊} := by
              intro p hp
              obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hp
              obtain ⟨hpI, hprime⟩ := mem_filter.mp hp1
              have hge : t ≤ (p : ℝ) := by
                by_contra! hlt
                exact hp2 (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hlt), hprime⟩)
              have hle : (p : ℝ) ≤ t := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hpI).2
              have heq : (p : ℝ) = t := le_antisymm hle hge
              have : ⌊t⌋₊ = p := by rw [← heq, Nat.floor_natCast]
              exact mem_singleton.mpr this.symm
            rw [abs_of_nonneg (sum_nonneg fun _ _ ↦ by positivity)]
            by_cases hmem : ⌊t⌋₊ ∈
                ((Icc 2 ⌊t⌋₊).filter Nat.Prime) \ ((range ⌈t⌉₊).filter Nat.Prime)
            · have heq_s : ((Icc 2 ⌊t⌋₊).filter Nat.Prime) \ ((range ⌈t⌉₊).filter Nat.Prime) =
                  {⌊t⌋₊} := Subset.antisymm hsdiff_sub (singleton_subset_iff.mpr hmem)
              obtain ⟨_, hp2⟩ := mem_sdiff.mp hmem
              have hprime := (mem_filter.mp (mem_sdiff.mp hmem).1).2
              have ht_le : t ≤ (⌊t⌋₊ : ℝ) := by
                by_contra! hlt
                exact hp2 (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hlt), hprime⟩)
              rw [heq_s, sum_singleton]
              exact one_div_le_one_div_of_le (by linarith) ht_le
            · have hemp : ((Icc 2 ⌊t⌋₊).filter Nat.Prime) \ ((range ⌈t⌉₊).filter Nat.Prime) = ∅ :=
                eq_empty_iff_forall_notMem.mpr fun p hp ↦
                  hmem ((mem_singleton.mp (hsdiff_sub hp)) ▸ hp)
              rw [hemp, sum_empty]; positivity)
          (tendsto_const_nhds.div_atTop tendsto_id)
    have hcomb := (hdiff_B.sub hlim).sub hS2_partial
    have h0 : (0 : ℝ) - C_M - S₂ - B_M = 0 := by dsimp only [B_M]; ring
    rw [← h0]
    refine (hcomb.sub tendsto_const_nhds).congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have hlogD : Real.log (mertensD t) =
        ∑ p ∈ (range ⌈t⌉₊).filter Nat.Prime, Real.log (1 - (p : ℝ)⁻¹) := by
      unfold mertensD
      rw [Real.log_prod fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
        have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith]
      exact sum_congr rfl fun p _ ↦ by simp [one_div]
    rw [Real.log_mul (mertensD_pos t).ne' hlog_pos.ne', hlogD]
    dsimp only [η]
    have hsum_alg : (∑ p ∈ (range ⌈t⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
          (∑ p ∈ (range ⌈t⌉₊).filter Nat.Prime, Real.log (1 - (p : ℝ)⁻¹)) +
          (∑ p ∈ (range ⌈t⌉₊).filter Nat.Prime, (-Real.log (1 - (p : ℝ)⁻¹) - (p : ℝ)⁻¹)) = 0 := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_eq_zero fun p _ ↦ by simp [one_div]; ring
    linarith
  -- Real Euler product identity (4.5) for σ > 1
  have heuler (σ : ℝ) (hσ : 1 < σ) :
      Real.log (∑' n : ℕ, (n : ℝ) ^ (-σ)) =
        (∑' p : Nat.Primes, (p : ℝ) ^ (-σ)) +
          ∑' p : Nat.Primes, (-Real.log (1 - (p : ℝ) ^ (-σ)) - (p : ℝ) ^ (-σ)) := by
    let f : ℕ →*₀ ℝ :=
      { toFun := fun n ↦ (n : ℝ) ^ (-σ)
        map_zero' := by rw [Nat.cast_zero]; exact Real.zero_rpow (by linarith)
        map_one' := by rw [Nat.cast_one]; exact Real.one_rpow _
        map_mul' := fun a b ↦ by
          rw [Nat.cast_mul]; exact Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b) }
    have hsum_f : Summable (fun n : ℕ ↦ ‖f n‖) := by
      refine (Real.summable_nat_rpow_inv.mpr hσ).congr fun n ↦ ?_
      dsimp only [f, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), Real.rpow_neg
        (Nat.cast_nonneg n)]
    have hprod := EulerProduct.eulerProduct_completely_multiplicative_hasProd hsum_f
    have hzeta_pos : 0 < ∑' n : ℕ, f n := by
      have h1 : f 1 ≤ ∑' n : ℕ, f n :=
        hsum_f.of_norm.le_tsum 1 fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _
      have hf1 : f 1 = 1 := f.map_one
      linarith
    have hlog_hs : HasSum (fun p : Nat.Primes ↦ -Real.log (1 - (p : ℝ) ^ (-σ)))
        (Real.log (∑' n : ℕ, (n : ℝ) ^ (-σ))) := by
      have ht := (Real.continuousAt_log hzeta_pos.ne').tendsto.comp hprod
      refine ht.congr fun F ↦ ?_
      dsimp only [Function.comp_apply, f, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
      have hfac_pos (p : Nat.Primes) : 0 < 1 - (p : ℝ) ^ (-σ) := by
        have : (p : ℝ) ^ (-σ) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
        linarith
      rw [Real.log_prod fun p _ ↦ inv_ne_zero (hfac_pos p).ne']
      exact sum_congr rfl fun p _ ↦ Real.log_inv _
    have hsum_p : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-σ)) :=
      hsum_f.of_norm.comp_injective Subtype.val_injective
    have hsum_g : Summable
        (fun p : Nat.Primes ↦ -Real.log (1 - (p : ℝ) ^ (-σ)) - (p : ℝ) ^ (-σ)) := by
      refine Summable.of_nonneg_of_le
        (fun p ↦ (neg_log_one_sub_sub_bounds (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith))).1)
        (fun p ↦ ?_) hsum_g₂
      have hle : (p : ℝ) ^ (-σ) ≤ (p : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le) (by linarith)
      exact neg_log_one_sub_sub_mono (Real.rpow_nonneg (Nat.cast_nonneg _) _) hle
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt))
    rw [← hlog_hs.tsum_eq, ← hsum_p.tsum_add hsum_g]
    congr 1; ext p; ring
  -- Limit 1: log(∑_{n≥1} n^(-σ)) - log(1 / (σ - 1)) → 0 as σ → 1⁺
  have hlim_lhs : Tendsto
      (fun σ : ℝ ↦ Real.log (∑' n : ℕ, (n : ℝ) ^ (-σ)) - Real.log (1 / (σ - 1)))
      (𝓝[>] (1 : ℝ)) (nhds 0) := by
    have hzeta_bd (σ : ℝ) (hσ : 1 < σ) :
        1 / (σ - 1) ≤ ∑' n : ℕ, (n : ℝ) ^ (-σ) ∧
        ∑' n : ℕ, (n : ℝ) ^ (-σ) ≤ σ / (σ - 1) := by
      have hstep (k : ℕ) (hk : 1 ≤ k) :
          (((k + 1 : ℕ) : ℝ) ^ (-σ)) ≤
            ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ∧
          ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤ (k : ℝ) ^ (-σ) := by
        let φ (t : ℝ) : ℝ := -t ^ (1 - σ) / (σ - 1)
        have hdφ : ∀ t ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt φ (t ^ (-σ)) t := by
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le (Nat.cast_pos.mpr hk) ht.1
          have h := ((Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl ht_pos.ne')).neg).div_const
            (σ - 1)
          refine h.congr_deriv ?_
          have hsub : 1 - σ - 1 = -σ := by ring
          rw [hsub]; have : σ - 1 ≠ 0 := by linarith
          field_simp; ring
        have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
        obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope φ hlt
          (fun t ht ↦ (hdφ t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hdφ t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
        have hdiff : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
        have heq : ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) = c ^ (-σ) := by
          have := hsl.symm.trans (hdφ c (Set.Ioo_subset_Icc_self hc)).deriv
          rw [hdiff, div_one] at this
          rw [← this]; dsimp only [φ]; ring
        rw [heq]
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        have hc_pos : 0 < c := lt_trans hk_pos hc.1
        exact ⟨Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith),
          Real.rpow_le_rpow_of_nonpos hk_pos hc.1.le (by linarith)⟩
      have htele (K : ℕ) :
          ∑ k ∈ Icc 1 K, ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) =
            (1 - ((K + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
        induction K with
        | zero => simp
        | succ j ih =>
          have hsp : Icc 1 (j + 1) = insert (j + 1) (Icc 1 j) := by
            ext k; simp only [mem_Icc, mem_insert]; omega
          rw [hsp, sum_insert (by simp), ih]; ring
      have hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-σ)) :=
        (Real.summable_nat_rpow_inv.mpr hσ).congr fun n ↦
          (Real.rpow_neg (Nat.cast_nonneg n) σ).symm
      have htend0 : Tendsto (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) ^ (1 - σ)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (show 0 < σ - 1 by linarith)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) |>.congr
          fun K ↦ by simp only [Function.comp_apply]; congr 1; ring
      have htend_rhs : Tendsto
          (fun K : ℕ ↦ (1 - ((K + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1))
          atTop (nhds (1 / (σ - 1))) := by
        simpa only [sub_zero] using (tendsto_const_nhds.sub htend0).div_const (σ - 1)
      refine ⟨?_, ?_⟩
      · refine le_of_tendsto htend_rhs (Eventually.of_forall fun K ↦ ?_)
        rw [← htele K]
        calc
          _ ≤ ∑ k ∈ Icc 1 K, (k : ℝ) ^ (-σ) := sum_le_sum fun k hk ↦ (hstep k (mem_Icc.mp hk).1).2
          _ ≤ ∑' n : ℕ, (n : ℝ) ^ (-σ) :=
              hsum.sum_le_tsum _ fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
      · have hpart : ∀ N : ℕ, ∑ n ∈ range (N + 2), (n : ℝ) ^ (-σ) ≤
            1 + (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
          intro N
          have h1 : ∑ n ∈ range (N + 2), (n : ℝ) ^ (-σ) =
              1 + ∑ k ∈ Icc 1 N, ((k + 1 : ℕ) : ℝ) ^ (-σ) := by
            induction N with
            | zero =>
              rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero,
                Real.zero_rpow (by linarith), zero_add, Nat.cast_one, Real.one_rpow,
                show Icc 1 0 = ∅ by decide, sum_empty, add_zero]
            | succ j ih =>
              rw [show j + 1 + 2 = (j + 2) + 1 by omega, sum_range_succ, ih]
              have hsp : Icc 1 (j + 1) = insert (j + 1) (Icc 1 j) := by
                ext k; simp only [mem_Icc, mem_insert]; omega
              rw [hsp, sum_insert (by simp)]; ring
          rw [h1, ← htele N]
          exact add_le_add_right (sum_le_sum fun k hk ↦ (hstep k (mem_Icc.mp hk).1).1) 1
        have hpart_lim : Tendsto (fun N : ℕ ↦ ∑ n ∈ range (N + 2), (n : ℝ) ^ (-σ))
            atTop (nhds (∑' n : ℕ, (n : ℝ) ^ (-σ))) :=
          (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 2)
        have hle := le_of_tendsto_of_tendsto hpart_lim (tendsto_const_nhds.add htend_rhs)
          (Eventually.of_forall hpart)
        have : 1 + 1 / (σ - 1) = σ / (σ - 1) := by
          have : σ - 1 ≠ 0 := by linarith
          field_simp; ring
        linarith
    have hlogσ : Tendsto Real.log (𝓝[>] (1 : ℝ)) (nhds 0) := by
      simpa using (Real.continuousAt_log (one_ne_zero)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero'
      (Filter.Eventually.mono self_mem_nhdsWithin fun σ (hσ : 1 < σ) ↦ by
        have hpos : 0 < 1 / (σ - 1) := div_pos one_pos (by linarith)
        exact sub_nonneg.mpr (Real.log_le_log hpos (hzeta_bd σ hσ).1))
      (Filter.Eventually.mono self_mem_nhdsWithin fun σ (hσ : 1 < σ) ↦ by
        have hpos : 0 < 1 / (σ - 1) := div_pos one_pos (by linarith)
        have hsub : Real.log (σ / (σ - 1)) - Real.log (1 / (σ - 1)) = Real.log σ := by
          rw [← Real.log_div (by positivity) hpos.ne']
          have : σ - 1 ≠ 0 := by linarith
          congr 1; field_simp
        linarith [Real.log_le_log (lt_of_lt_of_le hpos (hzeta_bd σ hσ).1) (hzeta_bd σ hσ).2])
      hlogσ
  -- Limit 2: ∑_p (-log(1 - p^(-σ)) - p^(-σ)) → S₂ as σ → 1⁺
  have hlim_s2 : Tendsto
      (fun σ : ℝ ↦ ∑' p : Nat.Primes, (-Real.log (1 - (p : ℝ) ^ (-σ)) - (p : ℝ) ^ (-σ)))
      (𝓝[>] (1 : ℝ)) (nhds S₂) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨F, hF⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hsum_g₂.hasSum (ε / 2) hε2)
    have htail : ∑' p : Nat.Primes, (if p ∈ F then 0 else g₂ p) ≤ ε / 2 := by
      have h1 : S₂ - ∑ p ∈ F, g₂ p = ∑' p : Nat.Primes, (if p ∈ F then 0 else g₂ p) := by
        have hsF : Summable (fun p : Nat.Primes ↦ if p ∈ F then g₂ p else 0) :=
          Summable.of_nonneg_of_le (fun p ↦ by split_ifs <;> [exact hg₂_nn p; exact le_rfl])
            (fun p ↦ by split_ifs <;> [exact le_rfl; exact hg₂_nn p]) hsum_g₂
        have hsFc : Summable (fun p : Nat.Primes ↦ if p ∈ F then 0 else g₂ p) :=
          Summable.of_nonneg_of_le (fun p ↦ by split_ifs <;> [exact le_rfl; exact hg₂_nn p])
            (fun p ↦ by split_ifs <;> [exact hg₂_nn p; exact le_rfl]) hsum_g₂
        have hadd : S₂ = (∑' p, if p ∈ F then g₂ p else 0) + ∑' p, if p ∈ F then 0 else g₂ p := by
          rw [← hsF.tsum_add hsFc]; refine tsum_congr fun p ↦ by split_ifs <;> ring
        rw [hadd, tsum_eq_sum (s := F) fun p hp ↦ if_neg hp]
        have : ∑ p ∈ F, (if p ∈ F then g₂ p else 0) = ∑ p ∈ F, g₂ p :=
          sum_congr rfl fun p hp ↦ if_pos hp
        rw [this]; ring
      rw [← h1]
      have hd := hF F Subset.rfl
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    have hfin_cont : Tendsto
        (fun σ : ℝ ↦ ∑ p ∈ F, (-Real.log (1 - (p : ℝ) ^ (-σ)) - (p : ℝ) ^ (-σ)))
        (𝓝[>] (1 : ℝ)) (nhds (∑ p ∈ F, g₂ p)) := by
      have h1 : Tendsto
          (fun σ : ℝ ↦ ∑ p ∈ F, (-Real.log (1 - (p : ℝ) ^ (-σ)) - (p : ℝ) ^ (-σ)))
          (nhds 1) (nhds (∑ p ∈ F, g₂ p)) := tendsto_finsetSum F fun p _ ↦ by
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
        have h1p : (1 : ℝ) - (p : ℝ) ^ (-(1 : ℝ)) ≠ 0 := by
          rw [Real.rpow_neg_one]
          have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)
          linarith
        have hc : ContinuousAt
            (fun σ : ℝ ↦ -Real.log (1 - (p : ℝ) ^ (-σ)) - (p : ℝ) ^ (-σ)) 1 := by
          have hr : ContinuousAt (fun σ : ℝ ↦ (p : ℝ) ^ (-σ)) 1 :=
            continuousAt_const.rpow continuousAt_neg (Or.inl hp_pos.ne')
          have hlg : ContinuousAt (fun σ : ℝ ↦ Real.log (1 - (p : ℝ) ^ (-σ))) 1 :=
            ContinuousAt.comp (g := Real.log) (f := fun σ : ℝ ↦ 1 - (p : ℝ) ^ (-σ))
              (Real.continuousAt_log h1p) (continuousAt_const.sub hr)
          exact hlg.neg.sub hr
        simpa only [g₂, Real.rpow_neg_one] using hc.tendsto
      exact h1.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp hfin_cont (ε / 2) hε2]
      with σ (hσ : 1 < σ) hfd
    let hσ_fn (p : Nat.Primes) : ℝ := -Real.log (1 - (p : ℝ) ^ (-σ)) - (p : ℝ) ^ (-σ)
    have hle_p (p : Nat.Primes) : 0 ≤ hσ_fn p ∧ hσ_fn p ≤ g₂ p := by
      have h0 : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hle : (p : ℝ) ^ (-σ) ≤ (p : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le) (by linarith)
      have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)
      exact ⟨(neg_log_one_sub_sub_bounds h0 (lt_of_le_of_lt hle hlt)).1,
        neg_log_one_sub_sub_mono h0 hle hlt⟩
    have hsum_h : Summable hσ_fn :=
      Summable.of_nonneg_of_le (fun p ↦ (hle_p p).1) (fun p ↦ (hle_p p).2) hsum_g₂
    have hdiff_le : (∑' p, hσ_fn p) ≤ S₂ := hsum_h.tsum_le_tsum (fun p ↦ (hle_p p).2) hsum_g₂
    have hdiff_ge : S₂ - (∑' p, hσ_fn p) < ε := by
      have hgeF : ∑ p ∈ F, hσ_fn p ≤ ∑' p, hσ_fn p :=
        hsum_h.sum_le_tsum F fun p _ ↦ (hle_p p).1
      have hS2_le : S₂ ≤ (∑ p ∈ F, g₂ p) + ε / 2 := by
        have hd := hF F Subset.rfl; rw [Real.dist_eq, abs_lt] at hd; linarith
      rw [Real.dist_eq, abs_lt] at hfd
      linarith
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  -- Tonelli identity: ∑_p p^(-σ) = (σ - 1) * ∫_{2}^{∞} B(t) t^(-σ) dt for σ > 1
  have htonelli (σ : ℝ) (hσ : 1 < σ) :
      ∑' p : Nat.Primes, (p : ℝ) ^ (-σ) =
        (σ - 1) * ∫ t in Set.Ioi (2 : ℝ), B t * t ^ (-σ) := by
    have hσ1_pos : 0 < σ - 1 := by linarith
    have hmeas_p (p : Nat.Primes) :
        Measurable (fun t : ℝ ↦
          ENNReal.ofReal ((if (p : ℝ) ≤ t then (1 : ℝ) / (p : ℝ) else 0) * t ^ (-σ))) := by
      refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
      · exact Measurable.ite (measurableSet_Ici) measurable_const measurable_const
      · exact measurable_id.pow_const (-σ)
    have hlint := lintegral_tsum (μ := volume.restrict (Set.Ioi (2 : ℝ)))
      (fun p : Nat.Primes ↦ (hmeas_p p).aemeasurable)
    have hlhs_p (p : Nat.Primes) :
        ∫⁻ t in Set.Ioi (2 : ℝ),
          ENNReal.ofReal ((if (p : ℝ) ≤ t then (1 : ℝ) / (p : ℝ) else 0) * t ^ (-σ)) =
        ENNReal.ofReal ((p : ℝ) ^ (-σ) / (σ - 1)) := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hint_rpow : IntegrableOn (fun t : ℝ ↦ t ^ (-σ)) (Set.Ioi (p : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hp_pos
      have hval : ∫ t in Set.Ioi (p : ℝ), ((1 : ℝ) / (p : ℝ)) * t ^ (-σ) =
          (p : ℝ) ^ (-σ) / (σ - 1) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hp_pos]
        have h1 : (p : ℝ) ^ (-σ + 1) = (p : ℝ) ^ (-σ) * (p : ℝ) := by
          rw [Real.rpow_add hp_pos, Real.rpow_one]
        have : -σ + 1 ≠ 0 := by linarith
        have : σ - 1 ≠ 0 := by linarith
        rw [h1]; field_simp; ring
      have hof := ofReal_integral_eq_lintegral_ofReal
        (hint_rpow.const_mul ((1 : ℝ) / (p : ℝ)))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg (by positivity) (Real.rpow_nonneg (lt_trans hp_pos ht).le _))
      rw [← hval, hof]
      have hset : ∫⁻ t in Set.Ioi (2 : ℝ),
            ENNReal.ofReal ((if (p : ℝ) ≤ t then (1 : ℝ) / (p : ℝ) else 0) * t ^ (-σ)) =
          ∫⁻ t in Set.Ici (p : ℝ), ENNReal.ofReal (((1 : ℝ) / (p : ℝ)) * t ^ (-σ)) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ici]
        refine lintegral_congr_ae ?_
        have hne2 : ∀ᵐ t : ℝ, t ≠ (2 : ℝ) := ae_iff.mpr (by simp)
        filter_upwards [hne2] with t ht2
        by_cases h1 : (2 : ℝ) < t <;> by_cases h2 : (p : ℝ) ≤ t
        · simp [h1, h2]
        · simp [h1, h2]
        · exfalso; exact ht2 (le_antisymm (not_lt.mp h1) (hp2.trans h2))
        · simp [h1, h2]
      rw [hset, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    have hpt_sum : ∀ t ∈ Set.Ioi (2 : ℝ),
        (∑' p : Nat.Primes,
          ENNReal.ofReal ((if (p : ℝ) ≤ t then (1 : ℝ) / (p : ℝ) else 0) * t ^ (-σ))) =
        ENNReal.ofReal (B t * t ^ (-σ)) := by
      intro t ht
      have ht_pos : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      let Ft : Finset Nat.Primes :=
        ((Icc 2 ⌊t⌋₊).filter Nat.Prime).attach.map
          ⟨fun x ↦ ⟨x.1, (mem_filter.mp x.2).2⟩, fun a b h ↦
            Subtype.ext (by simpa using congrArg Subtype.val h)⟩
      rw [tsum_eq_sum (s := Ft) fun p hp ↦ by
        have hnot : ¬ (p : ℝ) ≤ t := fun hle ↦ hp (mem_map.mpr
          ⟨⟨p.1, mem_filter.mpr ⟨mem_Icc.mpr ⟨p.prop.two_le,
            (Nat.le_floor_iff ht_pos.le).mpr hle⟩, p.prop⟩⟩,
           mem_attach _ _, Subtype.ext rfl⟩)
        simp [if_neg hnot]]
      have hsum_eq : ∑ p ∈ Ft,
            ENNReal.ofReal ((if (p : ℝ) ≤ t then (1 : ℝ) / (p : ℝ) else 0) * t ^ (-σ)) =
          ENNReal.ofReal ((∑ p ∈ Ft, (1 : ℝ) / (p : ℝ)) * t ^ (-σ)) := by
        rw [sum_mul, ENNReal.ofReal_sum_of_nonneg fun p _ ↦
          mul_nonneg (by positivity) (Real.rpow_nonneg ht_pos.le _)]
        refine sum_congr rfl fun p hp ↦ ?_
        obtain ⟨⟨n, hn⟩, _, hnp⟩ := mem_map.mp hp
        have hpn : (p : ℕ) = n := congrArg Subtype.val hnp.symm
        have hle : (p : ℝ) ≤ t := by
          rw [hpn]; exact (Nat.le_floor_iff ht_pos.le).mp (mem_Icc.mp (mem_filter.mp hn).1).2
        rw [if_pos hle]
      rw [hsum_eq]; congr 2
      simp only [Ft, sum_map]
      exact sum_attach ((Icc 2 ⌊t⌋₊).filter Nat.Prime) (fun n ↦ (1 : ℝ) / (n : ℝ))
    have hsum_p : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-σ) / (σ - 1)) :=
      (((Real.summable_nat_rpow_inv.mpr hσ).congr fun n ↦
        (Real.rpow_neg (Nat.cast_nonneg n) σ).symm).comp_injective Subtype.val_injective).div_const
        (σ - 1)
    have hrhs : ∑' p : Nat.Primes, ENNReal.ofReal ((p : ℝ) ^ (-σ) / (σ - 1)) =
        ENNReal.ofReal ((∑' p : Nat.Primes, (p : ℝ) ^ (-σ)) / (σ - 1)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun p ↦ div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hσ1_pos.le) hsum_p,
        tsum_div_const]
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt_sum] at hlint
    simp_rw [hlhs_p] at hlint
    rw [hrhs] at hlint
    have hB_meas : AEStronglyMeasurable (fun t : ℝ ↦ B t * t ^ (-σ))
        (volume.restrict (Set.Ioi (2 : ℝ))) := by
      have hBm : Monotone B := fun a b hab ↦ by
        by_cases ha : 0 ≤ a
        · exact sum_le_sum_of_subset_of_nonneg
            (filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono hab)))
            fun _ _ _ ↦ by positivity
        · push Not at ha
          rw [show B a = 0 by simp [B, Nat.floor_of_nonpos ha.le]]
          exact sum_nonneg fun _ _ ↦ by positivity
      exact hBm.measurable.aestronglyMeasurable.mul
        (measurable_id.pow_const (-σ)).aestronglyMeasurable
    have hB_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (2 : ℝ))] fun t : ℝ ↦ B t * t ^ (-σ) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (sum_nonneg fun _ _ ↦ by positivity)
          (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _)
    have hB_int : IntegrableOn (fun t : ℝ ↦ B t * t ^ (-σ)) (Set.Ioi (2 : ℝ)) := by
      refine ⟨hB_meas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hB_nn, hlint]
      exact ENNReal.ofReal_lt_top
    rw [← ofReal_integral_eq_lintegral_ofReal hB_int hB_nn] at hlint
    have heq_real : ∫ t in Set.Ioi (2 : ℝ), B t * t ^ (-σ) =
        (∑' p : Nat.Primes, (p : ℝ) ^ (-σ)) / (σ - 1) :=
      (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hB_nn)
        (div_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hσ1_pos.le)).mp
        hlint
    rw [heq_real, mul_div_cancel₀ _ hσ1_pos.ne']
  -- Limit 3a: (σ - 1) * ∫_{2}^{∞} log(log t) t^(-σ) dt - log(1/(σ - 1)) → -γ as σ → 1⁺
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsub_loglog (σ : ℝ) (hσ : 1 < σ) :
      IntegrableOn (fun t : ℝ ↦ Real.log (Real.log t) * t ^ (-σ)) (Set.Ioi (2 : ℝ)) ∧
      (σ - 1) * (∫ t in Set.Ioi (2 : ℝ), Real.log (Real.log t) * t ^ (-σ)) =
        (∫ u in Set.Ioi ((σ - 1) * Real.log 2), Real.log u * Real.exp (-u)) +
          Real.exp (-((σ - 1) * Real.log 2)) * Real.log (1 / (σ - 1)) := by
    have hσ1 : 0 < σ - 1 := by linarith
    set u₀ : ℝ := (σ - 1) * Real.log 2
    have hu₀ : 0 < u₀ := mul_pos hσ1 hlog2_pos
    have hint_u : IntegrableOn
        (fun u : ℝ ↦ (Real.log u + Real.log (1 / (σ - 1))) * Real.exp (-u)) (Set.Ioi u₀) := by
      have h1 : IntegrableOn (fun u : ℝ ↦ Real.log u * Real.exp (-u)) (Set.Ioi u₀) :=
        integrableOn_log_mul_exp_neg.mono_set (Set.Ioi_subset_Ioi hu₀.le)
      have h2 : IntegrableOn (fun u : ℝ ↦ Real.log (1 / (σ - 1)) * Real.exp (-u)) (Set.Ioi u₀) :=
        IntegrableOn.congr_fun
          ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) u₀).const_mul
          (Real.log (1 / (σ - 1))))
          (fun u _ ↦ by rw [neg_one_mul]) measurableSet_Ioi
      exact IntegrableOn.congr_fun (h1.add h2)
        (fun u _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi
    let g (y : ℝ) : ℝ := Real.log y * Real.exp (-((σ - 1) * y))
    have hfg : ∀ t ∈ Set.Ioi (2 : ℝ),
        Real.log (Real.log t) * t ^ (-σ) = t⁻¹ * g (Real.log t) := by
      intro t ht
      have ht_pos : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      dsimp only [g]
      rw [Real.rpow_def_of_pos ht_pos, show Real.log t * (-σ) =
        -Real.log t + -((σ - 1) * Real.log t) by ring, Real.exp_add, Real.exp_neg,
        Real.exp_log ht_pos]
      ring
    have hint_t :
        IntegrableOn (fun t : ℝ ↦ Real.log (Real.log t) * t ^ (-σ)) (Set.Ioi (2 : ℝ)) := by
      refine (IntegrableOn.congr_fun ?_ (fun t ht ↦ (hfg t ht).symm) measurableSet_Ioi)
      rw [show (fun t : ℝ ↦ t⁻¹ * g (Real.log t)) = (fun t : ℝ ↦ t⁻¹ • g (Real.log t)) from rfl,
        integrableOn_comp_log_Ioi g two_pos]
      -- g(y) = h((σ - 1) * y) where h(u) = (log u + log(1/(σ-1))) * exp(-u)
      let h (u : ℝ) : ℝ := (Real.log u + Real.log (1 / (σ - 1))) * Real.exp (-u)
      have hgh : ∀ y ∈ Set.Ioi (Real.log 2), g y = h ((σ - 1) * y) := by
        intro y hy
        have hy_pos : 0 < y := lt_trans hlog2_pos hy
        dsimp only [g, h]
        rw [Real.log_mul hσ1.ne' hy_pos.ne', one_div, Real.log_inv]; ring_nf
      refine IntegrableOn.congr_fun ?_ (fun y hy ↦ (hgh y hy).symm) measurableSet_Ioi
      have hmap : IntegrableOn (fun y : ℝ ↦ (σ - 1) • h ((σ - 1) * y)) (Set.Ioi (Real.log 2)) := by
        have himg : (fun y : ℝ ↦ (σ - 1) * y) '' Set.Ioi (Real.log 2) = Set.Ioi u₀ := by
          ext u; simp only [Set.mem_image, Set.mem_Ioi, u₀]
          exact ⟨fun ⟨y, hy, hyu⟩ ↦ hyu ▸ mul_lt_mul_of_pos_left hy hσ1,
            fun hu ↦ ⟨u / (σ - 1), (lt_div_iff₀ hσ1).mpr (by linarith),
              mul_div_cancel₀ u hσ1.ne'⟩⟩
        have hder : ∀ y ∈ Set.Ioi (Real.log 2),
            HasDerivWithinAt (fun z : ℝ ↦ (σ - 1) * z) (σ - 1) (Set.Ioi (Real.log 2)) y :=
          fun y _ ↦ by
            simpa only [mul_one] using ((hasDerivAt_id' y).const_mul (σ - 1)).hasDerivWithinAt
        have hinj : Set.InjOn (fun z : ℝ ↦ (σ - 1) * z) (Set.Ioi (Real.log 2)) :=
          fun a _ b _ hab ↦ mul_left_cancel₀ hσ1.ne' hab
        rw [← himg, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
          measurableSet_Ioi hder hinj] at hint_u
        simpa only [abs_of_pos hσ1] using hint_u
      exact IntegrableOn.congr_fun (hmap.const_mul (σ - 1)⁻¹)
        (fun y _ ↦ by simp only [smul_eq_mul, inv_mul_cancel_left₀ hσ1.ne']) measurableSet_Ioi
    refine ⟨hint_t, ?_⟩
    have hval1 : ∫ t in Set.Ioi (2 : ℝ), Real.log (Real.log t) * t ^ (-σ) =
        ∫ y in Set.Ioi (Real.log 2), g y := by
      rw [setIntegral_congr_fun measurableSet_Ioi hfg]
      exact integral_comp_log_Ioi g two_pos
    let h (u : ℝ) : ℝ := (Real.log u + Real.log (1 / (σ - 1))) * Real.exp (-u)
    have hval2 : ∫ y in Set.Ioi (Real.log 2), g y = (σ - 1)⁻¹ * ∫ u in Set.Ioi u₀, h u := by
      have hgh : ∀ y ∈ Set.Ioi (Real.log 2), g y = h ((σ - 1) * y) := by
        intro y hy
        have hy_pos : 0 < y := lt_trans hlog2_pos hy
        dsimp only [g, h]
        rw [Real.log_mul hσ1.ne' hy_pos.ne', one_div, Real.log_inv]; ring_nf
      rw [setIntegral_congr_fun measurableSet_Ioi hgh]
      simpa only [smul_eq_mul, u₀] using integral_comp_mul_left_Ioi h (Real.log 2) hσ1
    rw [hval1, hval2, mul_inv_cancel_left₀ hσ1.ne']
    have h1 : IntegrableOn (fun u : ℝ ↦ Real.log u * Real.exp (-u)) (Set.Ioi u₀) :=
      integrableOn_log_mul_exp_neg.mono_set (Set.Ioi_subset_Ioi hu₀.le)
    have h2 : IntegrableOn (fun u : ℝ ↦ Real.log (1 / (σ - 1)) * Real.exp (-u)) (Set.Ioi u₀) :=
      IntegrableOn.congr_fun
        ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) u₀).const_mul
          (Real.log (1 / (σ - 1))))
        (fun u _ ↦ by rw [neg_one_mul]) measurableSet_Ioi
    have hsp : ∫ u in Set.Ioi u₀, h u =
        (∫ u in Set.Ioi u₀, Real.log u * Real.exp (-u)) +
          Real.log (1 / (σ - 1)) * ∫ u in Set.Ioi u₀, Real.exp (-u) := by
      have : ∫ u in Set.Ioi u₀, h u =
          ∫ u in Set.Ioi u₀,
            (Real.log u * Real.exp (-u) + Real.log (1 / (σ - 1)) * Real.exp (-u)) :=
        setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp only [h]; ring
      rw [this, integral_add h1 h2, integral_const_mul]
    rw [hsp, integral_exp_neg_Ioi, mul_comm (Real.log _)]
  -- Limit 3: ∑_p p^(-σ) - log(1 / (σ - 1)) → B_M - γ as σ → 1⁺
  have hlim_s1 : Tendsto
      (fun σ : ℝ ↦ (∑' p : Nat.Primes, (p : ℝ) ^ (-σ)) - Real.log (1 / (σ - 1)))
      (𝓝[>] (1 : ℝ)) (nhds (B_M - Real.eulerMascheroniConstant)) := by
    -- (a) ∫_{u₀}^∞ log u exp(-u) du → -γ
    have hla : Tendsto
        (fun σ : ℝ ↦ ∫ u in Set.Ioi ((σ - 1) * Real.log 2), Real.log u * Real.exp (-u))
        (𝓝[>] (1 : ℝ)) (nhds (-Real.eulerMascheroniConstant)) := by
      rw [← integral_log_mul_exp_neg_Ioi]
      have hdiff_zero : Tendsto
          (fun σ : ℝ ↦ (∫ u in Set.Ioi ((σ - 1) * Real.log 2), Real.log u * Real.exp (-u)) -
            ∫ u in Set.Ioi (0 : ℝ), Real.log u * Real.exp (-u))
          (𝓝[>] (1 : ℝ)) (nhds 0) := by
        have ht_small : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), 1 < σ ∧ (σ - 1) * Real.log 2 < 1 := by
          refine Filter.Eventually.and self_mem_nhdsWithin ?_
          have hc : Tendsto (fun σ : ℝ ↦ (σ - 1) * Real.log 2) (𝓝[>] (1 : ℝ)) (nhds 0) := by
            rw [show (0 : ℝ) = ((1 : ℝ) - 1) * Real.log 2 by ring]
            exact (((continuous_id.sub continuous_const).mul
              continuous_const).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
          exact hc.eventually (gt_mem_nhds zero_lt_one)
        have hdom_t : Tendsto
            (fun σ : ℝ ↦ ((σ - 1) * Real.log 2) -
              ((σ - 1) * Real.log 2) * Real.log ((σ - 1) * Real.log 2))
            (𝓝[>] (1 : ℝ)) (nhds 0) := by
          have hu : Tendsto (fun σ : ℝ ↦ (σ - 1) * Real.log 2) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) :=
            tendsto_nhdsWithin_iff.mpr
              ⟨by rw [show (0 : ℝ) = ((1 : ℝ) - 1) * Real.log 2 by ring]
                  exact (((continuous_id.sub continuous_const).mul
                    continuous_const).continuousAt).tendsto.mono_left nhdsWithin_le_nhds,
               Filter.Eventually.mono self_mem_nhdsWithin fun σ (hσ : 1 < σ) ↦
                mul_pos (by linarith) hlog2_pos⟩
          have hmul : Tendsto (fun u : ℝ ↦ u - u * Real.log u) (𝓝[>] 0) (nhds 0) := by
            have h1 := (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
            simp only [zero_mul] at h1
            have h2 : Tendsto id (𝓝[>] (0 : ℝ)) (nhds 0) :=
              continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
            simpa using h2.sub h1
          exact hmul.comp hu
        refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
          squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (ht_small.mono fun σ ⟨hσ, hu1⟩ ↦ ?_) hdom_t
        set u₀ := (σ - 1) * Real.log 2
        have hu₀ : 0 < u₀ := mul_pos (by linarith) hlog2_pos
        have hun : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) u₀ ∪ Set.Ioi u₀ := by
          ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
          exact ⟨fun h ↦ by by_cases h' : u ≤ u₀; exacts [Or.inl ⟨h, h'⟩, Or.inr (by linarith)],
            fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ lt_trans hu₀ h)⟩
        have hdisj : Disjoint (Set.Ioc (0 : ℝ) u₀) (Set.Ioi u₀) :=
          Set.disjoint_left.mpr fun u h1 h2 ↦ not_lt.mpr h1.2 h2
        have hsp : ∫ u in Set.Ioi (0 : ℝ), Real.log u * Real.exp (-u) =
            (∫ u in Set.Ioc (0 : ℝ) u₀, Real.log u * Real.exp (-u)) +
              ∫ u in Set.Ioi u₀, Real.log u * Real.exp (-u) := by
          conv_lhs => rw [hun]
          exact setIntegral_union hdisj measurableSet_Ioi
            (integrableOn_log_mul_exp_neg.mono_set Set.Ioc_subset_Ioi_self)
            (integrableOn_log_mul_exp_neg.mono_set (Set.Ioi_subset_Ioi hu₀.le))
        rw [hsp, show ∀ a b : ℝ, b - (a + b) = -a from fun a b ↦ by ring, norm_neg]
        have hlog_int : IntegrableOn (fun u : ℝ ↦ -Real.log u) (Set.Ioc (0 : ℝ) u₀) :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu₀.le).mp
            intervalIntegral.intervalIntegrable_log').neg
        have hbd := norm_integral_le_of_norm_le
          (f := fun u : ℝ ↦ Real.log u * Real.exp (-u)) hlog_int
          (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
            have hlu_neg : Real.log u ≤ 0 := Real.log_nonpos hu.1.le (hu.2.trans hu1.le)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hlu_neg, abs_of_pos (Real.exp_pos _)]
            exact mul_le_of_le_one_right (by linarith)
              (Real.exp_le_one_iff.mpr (by linarith [hu.1])))
        have hlog_val : ∫ u in Set.Ioc (0 : ℝ) u₀, -Real.log u = u₀ - u₀ * Real.log u₀ := by
          rw [integral_neg, ← intervalIntegral.integral_of_le hu₀.le, integral_log]
          simp only [zero_mul]; ring
        rwa [hlog_val] at hbd
      simpa only [zero_add, sub_add_cancel] using hdiff_zero.add
        (tendsto_const_nhds (x := ∫ u in Set.Ioi (0 : ℝ), Real.log u * Real.exp (-u)))
    -- (b) (exp(-u₀) - 1) * log(1 / (σ - 1)) → 0
    have hlb : Tendsto
        (fun σ : ℝ ↦ (Real.exp (-((σ - 1) * Real.log 2)) - 1) * Real.log (1 / (σ - 1)))
        (𝓝[>] (1 : ℝ)) (nhds 0) := by
      have hsmall : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), 1 < σ ∧ σ - 1 < 1 := by
        refine Filter.Eventually.and self_mem_nhdsWithin ?_
        have : Tendsto (fun σ : ℝ ↦ σ - 1) (𝓝[>] (1 : ℝ)) (nhds 0) := by
          rw [show (0 : ℝ) = 1 - 1 by ring]
          exact ((continuous_id.sub continuous_const).continuousAt).tendsto.mono_left
            nhdsWithin_le_nhds
        exact this.eventually (gt_mem_nhds zero_lt_one)
      have hdom : Tendsto (fun σ : ℝ ↦ -Real.log 2 * ((σ - 1) * Real.log (σ - 1)))
          (𝓝[>] (1 : ℝ)) (nhds 0) := by
        have ht : Tendsto (fun σ : ℝ ↦ σ - 1) (𝓝[>] (1 : ℝ)) (nhds 0) := by
          rw [show (0 : ℝ) = 1 - 1 by ring]
          exact ((continuous_id.sub continuous_const).continuousAt).tendsto.mono_left
            nhdsWithin_le_nhds
        have h1 := Real.continuous_mul_log.continuousAt.tendsto.comp ht
        simpa using h1.const_mul (-Real.log 2)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hsmall.mono fun σ ⟨hσ, hlt1⟩ ↦ ?_) hdom
      have hσ1 : 0 < σ - 1 := by linarith
      set u₀ := (σ - 1) * Real.log 2
      have hu₀ : 0 < u₀ := mul_pos hσ1 hlog2_pos
      have hlog_pos : 0 < Real.log (1 / (σ - 1)) :=
        Real.log_pos (one_lt_div hσ1 |>.mpr hlt1)
      have hexp_abs : |Real.exp (-u₀) - 1| ≤ u₀ := by
        rw [abs_le]
        exact ⟨by linarith [Real.add_one_le_exp (-u₀)],
          by linarith [Real.exp_le_one_iff.mpr (show -u₀ ≤ 0 by linarith)]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hlog_pos]
      calc
        |Real.exp (-u₀) - 1| * Real.log (1 / (σ - 1))
          ≤ u₀ * Real.log (1 / (σ - 1)) := mul_le_mul_of_nonneg_right hexp_abs hlog_pos.le
        _ = -Real.log 2 * ((σ - 1) * Real.log (σ - 1)) := by
            dsimp only [u₀]; rw [one_div, Real.log_inv]; ring
    -- (c) (σ - 1) * ∫_{2}^∞ B_M t^(-σ) dt = B_M * 2^(1 - σ) → B_M
    have hlc : Tendsto
        (fun σ : ℝ ↦ (σ - 1) * ∫ t in Set.Ioi (2 : ℝ), B_M * t ^ (-σ))
        (𝓝[>] (1 : ℝ)) (nhds B_M) := by
      have hc : Tendsto (fun σ : ℝ ↦ B_M * (2 : ℝ) ^ (-σ + 1)) (𝓝[>] (1 : ℝ)) (nhds B_M) := by
        have h1 : ContinuousAt (fun σ : ℝ ↦ B_M * (2 : ℝ) ^ (-σ + 1)) 1 :=
          continuousAt_const.mul
            (continuousAt_const.rpow (continuousAt_neg.add continuousAt_const) (Or.inl two_ne_zero))
        simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
      refine hc.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun σ (hσ : 1 < σ) ↦ ?_)
      dsimp only
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) two_pos]
      have : 1 - σ ≠ 0 := by linarith
      rw [show -σ + 1 = 1 - σ by ring]; field_simp; ring
    -- (d) (σ - 1) * ∫_{2}^∞ η(t) t^(-σ) dt → 0
    have hld : Tendsto
        (fun σ : ℝ ↦ (σ - 1) * ∫ t in Set.Ioi (2 : ℝ), η t * t ^ (-σ))
        (𝓝[>] (1 : ℝ)) (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hε2 : 0 < ε / 2 := half_pos hε
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hη_lim (ε / 2) hε2)
      let T : ℝ := max 3 T₀
      have hT2 : 2 < T := by dsimp only [T]; linarith [le_max_left (3 : ℝ) T₀]
      have hT_eps : ∀ t ≥ T, |η t| ≤ ε / 2 := fun t ht ↦ by
        have := hT₀ t ((le_max_right 3 T₀).trans ht)
        rw [Real.dist_eq, sub_zero] at this; exact this.le
      -- Uniform bound K on |η(t)| for t ∈ (2, T]
      let K : ℝ := B T + |Real.log (Real.log 2)| + |Real.log (Real.log T)| + |B_M| + 1
      have hK_pos : 0 < K := by
        have hBT : 0 ≤ B T := sum_nonneg fun _ _ ↦ by positivity
        dsimp only [K]; positivity
      have hη_K : ∀ t ∈ Set.Ioc (2 : ℝ) T, |η t| ≤ K := by
        intro t ht
        have hBt : 0 ≤ B t ∧ B t ≤ B T :=
          ⟨sum_nonneg fun _ _ ↦ by positivity,
           sum_le_sum_of_subset_of_nonneg
            (filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono ht.2)))
            fun _ _ _ ↦ by positivity⟩
        have hll_lo : Real.log (Real.log 2) ≤ Real.log (Real.log t) :=
          Real.log_le_log hlog2_pos (Real.log_le_log two_pos ht.1.le)
        have hll_hi : Real.log (Real.log t) ≤ Real.log (Real.log T) :=
          Real.log_le_log (Real.log_pos (by linarith [ht.1]))
            (Real.log_le_log (by linarith [ht.1]) ht.2)
        have hll_abs : |Real.log (Real.log t)| ≤
            |Real.log (Real.log 2)| + |Real.log (Real.log T)| := by
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le (Real.log (Real.log 2)),
              abs_nonneg (Real.log (Real.log T))],
            by linarith [le_abs_self (Real.log (Real.log T)), abs_nonneg (Real.log (Real.log 2))]⟩
        dsimp only [η, K]
        have h1 := abs_sub (B t - Real.log (Real.log t)) B_M
        have h2 := abs_sub (B t) (Real.log (Real.log t))
        rw [abs_of_nonneg hBt.1] at h2
        linarith
      have hsmall : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), 1 < σ ∧ (σ - 1) * K * (T - 2) < ε / 2 := by
        refine Filter.Eventually.and self_mem_nhdsWithin ?_
        have hc : Tendsto (fun σ : ℝ ↦ (σ - 1) * K * (T - 2)) (𝓝[>] (1 : ℝ)) (nhds 0) := by
          rw [show (0 : ℝ) = (1 - 1) * K * (T - 2) by ring]
          exact ((((continuous_id.sub continuous_const).mul continuous_const).mul
            continuous_const).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
        exact hc.eventually (gt_mem_nhds hε2)
      filter_upwards [hsmall] with σ ⟨hσ, hKT⟩
      have hσ1 : 0 < σ - 1 := by linarith
      have hdom : IntegrableOn
          (fun t : ℝ ↦ (if t ≤ T then K else ε / 2) * t ^ (-σ)) (Set.Ioi (2 : ℝ)) := by
        have hun : Set.Ioi (2 : ℝ) = Set.Ioc (2 : ℝ) T ∪ Set.Ioi T := by
          ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
          exact ⟨fun h ↦ by by_cases h' : t ≤ T; exacts [Or.inl ⟨h, h'⟩, Or.inr (by linarith)],
            fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ lt_trans hT2 h)⟩
        rw [hun]
        refine IntegrableOn.union ?_ ?_
        · have hr : IntegrableOn (fun t : ℝ ↦ K * t ^ (-σ)) (Set.Ioc (2 : ℝ) T) :=
            ((integrableOn_Ioi_rpow_of_lt (show -σ < -1 by linarith) two_pos).mono_set
              Set.Ioc_subset_Ioi_self).const_mul K
          exact hr.congr_fun (fun t ht ↦ by dsimp only; rw [if_pos ht.2]) measurableSet_Ioc
        · have hr : IntegrableOn (fun t : ℝ ↦ (ε / 2) * t ^ (-σ)) (Set.Ioi T) :=
            (integrableOn_Ioi_rpow_of_lt (show -σ < -1 by linarith)
              (show (0 : ℝ) < T by linarith)).const_mul (ε / 2)
          exact hr.congr_fun
            (fun t ht ↦ by dsimp only; rw [if_neg (not_le.mpr ht)]) measurableSet_Ioi
      have hbd := norm_integral_le_of_norm_le
        (f := fun t : ℝ ↦ η t * t ^ (-σ)) hdom
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          have ht_pos : 0 < t := by linarith [Set.mem_Ioi.mp ht]
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht_pos.le _)
          split_ifs with hle
          · exact hη_K t ⟨ht, hle⟩
          · exact hT_eps t (by linarith))
      have hval_dom : (σ - 1) *
            ∫ t in Set.Ioi (2 : ℝ), (if t ≤ T then K else ε / 2) * t ^ (-σ) < ε := by
        have hun : Set.Ioi (2 : ℝ) = Set.Ioc (2 : ℝ) T ∪ Set.Ioi T := by
          ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
          exact ⟨fun h ↦ by by_cases h' : t ≤ T; exacts [Or.inl ⟨h, h'⟩, Or.inr (by linarith)],
            fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ lt_trans hT2 h)⟩
        have hdisj : Disjoint (Set.Ioc (2 : ℝ) T) (Set.Ioi T) :=
          Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt.mpr h1.2 h2
        have hsp : ∫ t in Set.Ioi (2 : ℝ), (if t ≤ T then K else ε / 2) * t ^ (-σ) =
            (∫ t in Set.Ioc (2 : ℝ) T, K * t ^ (-σ)) +
              ∫ t in Set.Ioi T, (ε / 2) * t ^ (-σ) := by
          conv_lhs => rw [hun]
          rw [setIntegral_union hdisj measurableSet_Ioi
            (hdom.mono_set (by rw [hun]; exact Set.subset_union_left))
            (hdom.mono_set (by rw [hun]; exact Set.subset_union_right))]
          congr 1
          · exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [if_pos ht.2]
          · exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
              rw [if_neg (not_le.mpr ht)]
        have hi1 : ∫ t in Set.Ioc (2 : ℝ) T, K * t ^ (-σ) ≤ K * (T - 2) := by
          have hi1_int : IntegrableOn (fun t : ℝ ↦ K * t ^ (-σ)) (Set.Ioc (2 : ℝ) T) :=
            ((integrableOn_Ioi_rpow_of_lt (show -σ < -1 by linarith) two_pos).mono_set
              Set.Ioc_subset_Ioi_self).const_mul K
          have hi1_c : IntegrableOn (fun _ : ℝ ↦ K) (Set.Ioc (2 : ℝ) T) :=
            integrableOn_const (hs := by simp)
          have := setIntegral_mono_on hi1_int hi1_c
            measurableSet_Ioc fun t ht ↦ mul_le_of_le_one_right hK_pos.le
              (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1])
                (show -σ ≤ 0 by linarith))
          simpa [Real.volume_Ioc, max_eq_left (sub_pos.mpr hT2).le, mul_comm] using this
        have hi2 : (σ - 1) * ∫ t in Set.Ioi T, (ε / 2) * t ^ (-σ) ≤ ε / 2 := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith : (0 : ℝ) < T)]
          have heq : (σ - 1) * (ε / 2 * (-T ^ (-σ + 1) / (-σ + 1))) = (ε / 2) * T ^ (1 - σ) := by
            have : 1 - σ ≠ 0 := by linarith
            rw [show -σ + 1 = 1 - σ by ring]; field_simp; ring
          rw [heq]
          exact mul_le_of_le_one_right hε2.le
            (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
        rw [hsp, mul_add]
        have hi1' : (σ - 1) * ∫ t in Set.Ioc (2 : ℝ) T, K * t ^ (-σ) ≤ (σ - 1) * (K * (T - 2)) :=
          mul_le_mul_of_nonneg_left hi1 hσ1.le
        linarith
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hσ1]
      rw [Real.norm_eq_abs] at hbd
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbd hσ1.le) hval_dom
    have hsum4 := ((hla.add hlb).add hlc).add hld
    have htarget : -Real.eulerMascheroniConstant + 0 + B_M + 0 =
        B_M - Real.eulerMascheroniConstant := by ring
    rw [htarget] at hsum4
    refine hsum4.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun σ (hσ : 1 < σ) ↦ ?_)
    obtain ⟨hint_ll, hval_ll⟩ := hsub_loglog σ hσ
    have hint_bm : IntegrableOn (fun t : ℝ ↦ B_M * t ^ (-σ)) (Set.Ioi (2 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) two_pos).const_mul B_M
    have hint_B : IntegrableOn (fun t : ℝ ↦ B t * t ^ (-σ)) (Set.Ioi (2 : ℝ)) := by
      -- Already integrable since B(t) ≤ η(t) + log(log t) + B_M and bounded via Tonelli:
      have hBm : Monotone B := fun a b hab ↦ by
        by_cases ha : 0 ≤ a
        · exact sum_le_sum_of_subset_of_nonneg
            (filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono hab)))
            fun _ _ _ ↦ by positivity
        · push Not at ha
          rw [show B a = 0 by simp [B, Nat.floor_of_nonpos ha.le]]
          exact sum_nonneg fun _ _ ↦ by positivity
      have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ioi (2 : ℝ), |η t| ≤ C := by
        obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hη_lim 1 zero_lt_one)
        let T := max 3 T₀
        let C := B T + |Real.log (Real.log 2)| + |Real.log (Real.log T)| + |B_M| + 1
        have hBT_nn : 0 ≤ B T := sum_nonneg fun _ _ ↦ by positivity
        refine ⟨C, by positivity, fun t ht ↦ ?_⟩
        by_cases hle : t ≤ T
        · have hBt : 0 ≤ B t ∧ B t ≤ B T :=
            ⟨sum_nonneg fun _ _ ↦ by positivity, hBm hle⟩
          have h1 : Real.log (Real.log 2) ≤ Real.log (Real.log t) :=
            Real.log_le_log hlog2_pos (Real.log_le_log two_pos ht.le)
          have h2 : Real.log (Real.log t) ≤ Real.log (Real.log T) :=
            Real.log_le_log (Real.log_pos (by linarith [Set.mem_Ioi.mp ht]))
              (Real.log_le_log (by linarith [Set.mem_Ioi.mp ht]) hle)
          dsimp only [η, C]
          have ha1 := abs_sub (B t - Real.log (Real.log t)) B_M
          have ha2 := abs_sub (B t) (Real.log (Real.log t))
          have ha3 : |Real.log (Real.log t)| ≤
              |Real.log (Real.log 2)| + |Real.log (Real.log T)| := by
            rw [abs_le]
            exact ⟨by linarith [neg_abs_le (Real.log (Real.log 2)),
                abs_nonneg (Real.log (Real.log T))],
              by linarith [le_abs_self (Real.log (Real.log T)),
                abs_nonneg (Real.log (Real.log 2))]⟩
          rw [abs_of_nonneg hBt.1] at ha2; linarith
        · have hd := hT₀ t ((le_max_right 3 T₀).trans (by linarith))
          rw [Real.dist_eq, sub_zero] at hd
          have : 0 ≤ B T := sum_nonneg fun _ _ ↦ by positivity
          dsimp only [C]
          linarith [abs_nonneg (Real.log (Real.log 2)), abs_nonneg (Real.log (Real.log T)),
            abs_nonneg B_M]
      obtain ⟨C, _, hC⟩ := hbound
      have hint_η : IntegrableOn (fun t : ℝ ↦ η t * t ^ (-σ)) (Set.Ioi (2 : ℝ)) :=
        ((integrableOn_Ioi_rpow_of_lt (show -σ < -1 by linarith) two_pos).const_mul C).mono'
          (((hBm.measurable.aestronglyMeasurable.sub
            (Real.measurable_log.comp Real.measurable_log).aestronglyMeasurable).sub
            aestronglyMeasurable_const).mul (measurable_id.pow_const (-σ)).aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
            have ht_pos : 0 < t := by linarith [Set.mem_Ioi.mp ht]
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
            exact mul_le_mul_of_nonneg_right (hC t ht) (Real.rpow_nonneg ht_pos.le _))
      exact IntegrableOn.congr_fun ((hint_ll.add hint_bm).add hint_η)
        (fun t _ ↦ by simp only [Pi.add_apply, η]; ring) measurableSet_Ioi
    have hint_η : IntegrableOn (fun t : ℝ ↦ η t * t ^ (-σ)) (Set.Ioi (2 : ℝ)) :=
      IntegrableOn.congr_fun (hint_B.sub (hint_ll.add hint_bm))
        (fun t _ ↦ by simp only [Pi.sub_apply, Pi.add_apply, η]; ring) measurableSet_Ioi
    have hB_split : ∫ t in Set.Ioi (2 : ℝ), B t * t ^ (-σ) =
        (∫ t in Set.Ioi (2 : ℝ), Real.log (Real.log t) * t ^ (-σ)) +
        (∫ t in Set.Ioi (2 : ℝ), B_M * t ^ (-σ)) +
        (∫ t in Set.Ioi (2 : ℝ), η t * t ^ (-σ)) := by
      have : ∫ t in Set.Ioi (2 : ℝ), B t * t ^ (-σ) =
          ∫ t in Set.Ioi (2 : ℝ),
            (Real.log (Real.log t) * t ^ (-σ) + B_M * t ^ (-σ) + η t * t ^ (-σ)) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only [η]; ring
      have h12 : IntegrableOn (fun t : ℝ ↦ Real.log (Real.log t) * t ^ (-σ) + B_M * t ^ (-σ))
          (Set.Ioi (2 : ℝ)) := hint_ll.add hint_bm
      rw [this, integral_add h12 hint_η, integral_add hint_ll hint_bm]
    dsimp only
    rw [htonelli σ hσ, hB_split, mul_add, mul_add, hval_ll]; ring
  -- Combine (4.5) and let σ → 1⁺: 0 = (B_M - γ) + S₂ = -C_M - γ
  have hrhs_lim : Tendsto
      (fun σ : ℝ ↦ Real.log (∑' n : ℕ, (n : ℝ) ^ (-σ)) - Real.log (1 / (σ - 1)))
      (𝓝[>] (1 : ℝ)) (nhds (B_M - Real.eulerMascheroniConstant + S₂)) :=
    (hlim_s1.add hlim_s2).congr' (Filter.Eventually.mono self_mem_nhdsWithin fun σ (hσ : 1 < σ) ↦ by
      dsimp only; rw [heuler σ hσ]; ring)
  have hne : (𝓝[>] (1 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have heq0 : (0 : ℝ) = B_M - Real.eulerMascheroniConstant + S₂ :=
    tendsto_nhds_unique hlim_lhs hrhs_lim
  dsimp only [B_M] at heq0; linarith

/-- **Theorem 4.3(1) (Explicit Mertens third theorem)** (eq. (4.3)). -/
theorem mertens_third_explicit {X₁ E₂ : ℝ} (hX₁ : 64 ≤ X₁) (hE₂ : 0 ≤ E₂)
    (hm2 : ∀ y x : ℝ, X₁ ≤ y → y ≤ x →
      |(∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log x / Real.log y)| ≤ E₂ / Real.log y) :
    let E₃ : ℝ := E₂ + 3 * Real.log X₁ / (2 * (X₁ - 1))
    (∀ y x : ℝ, X₁ ≤ y → y ≤ x →
      |Real.log ((mertensD x * Real.log x) / (mertensD y * Real.log y))| ≤ E₃ / Real.log y) ∧
    (∀ y : ℝ, X₁ ≤ y →
      |Real.log (mertensD y * Real.log y) + Real.eulerMascheroniConstant| ≤ E₃ / Real.log y) := by
  intro E₃
  have hlog64 : (4 : ℝ) < Real.log 64 := by
    have : Real.log (64 : ℝ) = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [this]; linarith [log_two_tight.1]
  have hlogX₁ : 4 < Real.log X₁ := lt_of_lt_of_le hlog64 (Real.log_le_log (by norm_num) hX₁)
  have hE₃_nn : 0 ≤ E₃ := by
    dsimp only [E₃]; exact add_nonneg hE₂ (div_nonneg (by linarith) (by linarith))
  -- Part A: ratio inequality
  have hratio : ∀ y x : ℝ, X₁ ≤ y → y ≤ x →
      |Real.log ((mertensD x * Real.log x) / (mertensD y * Real.log y))| ≤ E₃ / Real.log y := by
    intro y x hy hyx
    have hy_pos : 0 < y := by linarith
    have hx_pos : 0 < x := by linarith
    have hlogy : 4 < Real.log y := lt_of_lt_of_le hlogX₁ (Real.log_le_log (by linarith) hy)
    have hlogx : 4 < Real.log x := lt_of_lt_of_le hlogy (Real.log_le_log hy_pos hyx)
    rcases eq_or_lt_of_le hyx with rfl | hlt
    · rw [div_self (mul_pos (mertensD_pos y) (by linarith)).ne', Real.log_one, abs_zero]
      exact div_nonneg hE₃_nn (by linarith)
    · -- Express -log(D(x)/D(y)) = ∑_{y ≤ p < x} (-log(1 - 1/p))
      set Pxy : Finset ℕ := (Ico ⌈y⌉₊ ⌈x⌉₊).filter Nat.Prime
      have hlogD : -Real.log (mertensD x / mertensD y) =
          ∑ p ∈ Pxy, (1 : ℝ) / (p : ℝ) +
            ∑ p ∈ Pxy, (-Real.log (1 - (p : ℝ)⁻¹) - (p : ℝ)⁻¹) := by
        have hsub : (range ⌈y⌉₊).filter Nat.Prime ⊆ (range ⌈x⌉₊).filter Nat.Prime :=
          filter_subset_filter _ (range_mono (Nat.ceil_mono hyx))
        have hsdiff : ((range ⌈x⌉₊).filter Nat.Prime) \ ((range ⌈y⌉₊).filter Nat.Prime) = Pxy := by
          ext p; simp only [Pxy, Finset.mem_sdiff, mem_filter, mem_range, mem_Ico]
          exact ⟨fun ⟨⟨h1, hp⟩, h2⟩ ↦ ⟨⟨by by_contra! h; exact h2 ⟨h, hp⟩, h1⟩, hp⟩,
            fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨h2, hp⟩, fun ⟨h3, _⟩ ↦ by omega⟩⟩
        have hDx : mertensD x = mertensD y * ∏ p ∈ Pxy, (1 - (1 : ℝ) / (p : ℝ)) := by
          unfold mertensD
          rw [← prod_sdiff hsub, hsdiff, mul_comm]
        have hfac_pos : ∀ p ∈ Pxy, 0 < 1 - (1 : ℝ) / (p : ℝ) := fun p hp ↦ by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
          have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
          linarith
        rw [hDx, mul_div_cancel_left₀ _ (mertensD_pos y).ne',
          Real.log_prod fun p hp ↦ (hfac_pos p hp).ne', ← sum_neg_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun p _ ↦ by simp [one_div]
      -- Endpoint shift |∑_{y ≤ p < x} 1/p - ∑_{y < p ≤ x} 1/p| ≤ 1 / (y - 1)
      have hshift : |(∑ p ∈ Pxy, (1 : ℝ) / (p : ℝ)) -
          (∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ))| ≤ 1 / (y - 1) := by
        set Qxy : Finset ℕ := (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime
        have hdiff1 : Pxy \ Qxy ⊆ {⌈y⌉₊} := by
          intro p hp
          obtain ⟨hpP, hpQ⟩ := mem_sdiff.mp hp
          obtain ⟨hpI, hpr⟩ := mem_filter.mp hpP
          obtain ⟨hp1, hp2⟩ := mem_Ico.mp hpI
          have hle_y : p ≤ ⌊y⌋₊ := by
            by_contra! hgt
            have hpx : p ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx_pos.le).mpr (Nat.lt_ceil.mp hp2).le
            exact hpQ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hgt, hpx⟩, hpr⟩)
          have hge_y : y ≤ (p : ℝ) := (Nat.le_ceil y).trans (by exact_mod_cast hp1)
          have hle_y' : (p : ℝ) ≤ y := (Nat.le_floor_iff hy_pos.le).mp hle_y
          have : ⌈y⌉₊ ≤ p := Nat.ceil_le.mpr hge_y
          have : p = ⌈y⌉₊ := by
            have hcy : ⌈y⌉₊ = p := by rw [← le_antisymm hle_y' hge_y, Nat.ceil_natCast]
            exact hcy.symm
          exact mem_singleton.mpr this
        have hdiff2 : Qxy \ Pxy ⊆ {⌊x⌋₊} := by
          intro p hp
          obtain ⟨hpQ, hpP⟩ := mem_sdiff.mp hp
          obtain ⟨hpI, hpr⟩ := mem_filter.mp hpQ
          obtain ⟨hp1, hp2⟩ := mem_Ioc.mp hpI
          have hge_x : ⌈x⌉₊ ≤ p := by
            by_contra! hlt_c
            have hpy : ⌈y⌉₊ ≤ p := Nat.ceil_le.mpr (Nat.lt_of_floor_lt hp1).le
            exact hpP (mem_filter.mpr ⟨mem_Ico.mpr ⟨hpy, hlt_c⟩, hpr⟩)
          have hge_x' : x ≤ (p : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast hge_x)
          have hle_x' : (p : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp hp2
          have : ⌊x⌋₊ = p := by rw [← le_antisymm hle_x' hge_x', Nat.floor_natCast]
          exact mem_singleton.mpr this.symm
        have h1 : 0 ≤ ∑ p ∈ Pxy \ Qxy, (1 : ℝ) / (p : ℝ) ∧
            ∑ p ∈ Pxy \ Qxy, (1 : ℝ) / (p : ℝ) ≤ 1 / (y - 1) :=
          ⟨sum_nonneg fun _ _ ↦ by positivity,
           (sum_le_sum_of_subset_of_nonneg hdiff1 fun _ _ _ ↦ by positivity).trans
            (by rw [sum_singleton]
                exact one_div_le_one_div_of_le (by linarith)
                  (by linarith [Nat.le_ceil y]))⟩
        have h2 : 0 ≤ ∑ p ∈ Qxy \ Pxy, (1 : ℝ) / (p : ℝ) ∧
            ∑ p ∈ Qxy \ Pxy, (1 : ℝ) / (p : ℝ) ≤ 1 / (y - 1) :=
          ⟨sum_nonneg fun _ _ ↦ by positivity,
           (sum_le_sum_of_subset_of_nonneg hdiff2 fun _ _ _ ↦ by positivity).trans
            (by rw [sum_singleton]
                exact one_div_le_one_div_of_le (by linarith)
                  (by linarith [Nat.lt_floor_add_one x]))⟩
        have hsd : (∑ p ∈ Pxy, (1 : ℝ) / (p : ℝ)) - (∑ p ∈ Qxy, (1 : ℝ) / (p : ℝ)) =
            (∑ p ∈ Pxy \ Qxy, (1 : ℝ) / (p : ℝ)) - (∑ p ∈ Qxy \ Pxy, (1 : ℝ) / (p : ℝ)) := by
          have hP : ∑ p ∈ Pxy, (1 : ℝ) / (p : ℝ) =
              (∑ p ∈ Pxy \ Qxy, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ Pxy ∩ Qxy, (1 : ℝ) / (p : ℝ) := by
            rw [← sum_union (Finset.disjoint_sdiff_inter Pxy Qxy), sdiff_union_inter]
          have hQ : ∑ p ∈ Qxy, (1 : ℝ) / (p : ℝ) =
              (∑ p ∈ Qxy \ Pxy, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ Qxy ∩ Pxy, (1 : ℝ) / (p : ℝ) := by
            rw [← sum_union (Finset.disjoint_sdiff_inter Qxy Pxy), sdiff_union_inter]
          rw [hP, hQ, inter_comm]; ring
        rw [hsd, abs_le]; constructor <;> linarith
      -- Tail ∑_{y ≤ p < x} (-log(1 - 1/p) - 1/p) ≤ 1 / (2 (y - 1))
      have hsq_tail : 0 ≤ ∑ p ∈ Pxy, (-Real.log (1 - (p : ℝ)⁻¹) - (p : ℝ)⁻¹) ∧
          ∑ p ∈ Pxy, (-Real.log (1 - (p : ℝ)⁻¹) - (p : ℝ)⁻¹) ≤ 1 / (2 * (y - 1)) := by
        refine ⟨sum_nonneg fun p hp ↦
          (neg_log_one_sub_sub_bounds (by positivity)
            (inv_lt_one_of_one_lt₀ (by exact_mod_cast (mem_filter.mp hp).2.one_lt))).1, ?_⟩
        set M₀ : ℕ := ⌈y⌉₊
        have hM₀ : 2 ≤ M₀ := by
          have : (2 : ℝ) ≤ (M₀ : ℝ) := (by linarith : (2 : ℝ) ≤ y).trans (Nat.le_ceil y)
          exact_mod_cast this
        have htele : ∀ K : ℕ,
            ∑ n ∈ Ico M₀ (M₀ + K), (1 : ℝ) / (2 * (n : ℝ) * ((n : ℝ) - 1)) ≤
              1 / (2 * ((M₀ : ℝ) - 1)) := by
          intro K
          have heq : ∑ n ∈ Ico M₀ (M₀ + K), (1 : ℝ) / (2 * (n : ℝ) * ((n : ℝ) - 1)) =
              (1 / 2 : ℝ) * ∑ n ∈ Ico M₀ (M₀ + K), ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
            rw [mul_sum]; refine sum_congr rfl fun n hn ↦ ?_
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast hM₀.trans (mem_Ico.mp hn).1
            have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
            field_simp; ring
          have ht : ∑ n ∈ Ico M₀ (M₀ + K), ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
              1 / ((M₀ : ℝ) - 1) - 1 / (((M₀ + K : ℕ) : ℝ) - 1) := by
            clear heq
            induction K with
            | zero => simp
            | succ j ih =>
              rw [Nat.add_succ, sum_Ico_succ_top (by omega), ih]
              simp only [Nat.cast_succ, Nat.cast_add, add_sub_cancel_right]; ring
          rw [heq, ht]
          have : (0 : ℝ) ≤ 1 / (((M₀ + K : ℕ) : ℝ) - 1) :=
            div_nonneg zero_le_one (by
              have : (2 : ℝ) ≤ ((M₀ + K : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ M₀ + K by omega)
              linarith)
          have hM₀1 : (0 : ℝ) < (M₀ : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀
            linarith
          have : (1 / 2 : ℝ) * (1 / ((M₀ : ℝ) - 1)) = 1 / (2 * ((M₀ : ℝ) - 1)) := by
            rw [one_div_mul_one_div]
          linarith
        calc
          ∑ p ∈ Pxy, (-Real.log (1 - (p : ℝ)⁻¹) - (p : ℝ)⁻¹)
            ≤ ∑ p ∈ Pxy, (1 : ℝ) / (2 * (p : ℝ) * ((p : ℝ) - 1)) := by
              refine sum_le_sum fun p hp ↦ ?_
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
              have hb := (neg_log_one_sub_sub_bounds (u := (p : ℝ)⁻¹) (by positivity)
                (inv_lt_one_of_one_lt₀ (by linarith))).2
              have heq : ((p : ℝ)⁻¹) ^ 2 / (2 * (1 - (p : ℝ)⁻¹)) =
                  1 / (2 * (p : ℝ) * ((p : ℝ) - 1)) := by
                have : (p : ℝ) - 1 ≠ 0 := by linarith
                have : 1 - (p : ℝ)⁻¹ ≠ 0 := by
                  have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
                  linarith
                field_simp
              rwa [heq] at hb
          _ ≤ ∑ n ∈ Ico M₀ ⌈x⌉₊, (1 : ℝ) / (2 * (n : ℝ) * ((n : ℝ) - 1)) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n hn _ ↦ by
                have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hM₀.trans (mem_Ico.mp hn).1
                exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith))
          _ ≤ 1 / (2 * ((M₀ : ℝ) - 1)) := by
              obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le (Nat.ceil_mono hyx)
              rw [hK]; exact htele K
          _ ≤ 1 / (2 * (y - 1)) :=
              one_div_le_one_div_of_le (by linarith) (by linarith [Nat.le_ceil y])
      -- Monotonicity 3 / (2 (y - 1)) ≤ (3 log X₁ / (2 (X₁ - 1))) / log y
      have hrem_mono : 3 / (2 * (y - 1)) ≤ (3 * Real.log X₁ / (2 * (X₁ - 1))) / Real.log y := by
        suffices Real.log y / (y - 1) ≤ Real.log X₁ / (X₁ - 1) by
          rw [le_div_iff₀ (by linarith)]
          have h1 : 3 / (2 * (y - 1)) * Real.log y = (3 / 2 : ℝ) * (Real.log y / (y - 1)) := by
            have : y - 1 ≠ 0 := by linarith
            field_simp
          have h2 : 3 * Real.log X₁ / (2 * (X₁ - 1)) =
              (3 / 2 : ℝ) * (Real.log X₁ / (X₁ - 1)) := by
            have : X₁ - 1 ≠ 0 := by linarith
            field_simp
          linarith
        rcases eq_or_lt_of_le hy with rfl | hlt_y
        · exact le_rfl
        · let g (t : ℝ) : ℝ := Real.log t / (t - 1)
          have hdg : ∀ t ∈ Set.Icc X₁ y,
              HasDerivAt g (((t - 1) / t - Real.log t) / (t - 1) ^ 2) t := by
            intro t ht
            have ht_pos : 0 < t := by linarith [ht.1]
            have ht1 : 0 < t - 1 := by linarith [ht.1]
            refine ((Real.hasDerivAt_log ht_pos.ne').div
              ((hasDerivAt_id' t).sub_const 1) ht1.ne').congr_deriv ?_
            have : t ≠ 0 := ht_pos.ne'; have : t - 1 ≠ 0 := ht1.ne'; field_simp
          obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope g hlt_y
            (fun t ht ↦ (hdg t ht).continuousAt.continuousWithinAt)
            (fun t ht ↦
              (hdg t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
          have hc_pos : 0 < c := by linarith [hc.1]
          have hc_log : 4 < Real.log c := lt_trans hlogX₁ (Real.log_lt_log (by linarith) hc.1)
          have h1 : (c - 1) / c ≤ 1 := by rw [div_le_one hc_pos]; linarith
          have hd_neg : (g y - g X₁) / (y - X₁) ≤ 0 := by
            rw [hsl.symm.trans (hdg c (Set.Ioo_subset_Icc_self hc)).deriv]
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
          have := mul_nonpos_of_nonpos_of_nonneg hd_neg (sub_pos.mpr hlt_y).le
          rw [div_mul_cancel₀ _ (sub_pos.mpr hlt_y).ne'] at this
          dsimp only [g] at this; linarith
      have halg : Real.log ((mertensD x * Real.log x) / (mertensD y * Real.log y)) =
          -((∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
              Real.log (Real.log x / Real.log y)) -
            ((∑ p ∈ Pxy, (1 : ℝ) / (p : ℝ)) -
              (∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ))) -
            (∑ p ∈ Pxy, (-Real.log (1 - (p : ℝ)⁻¹) - (p : ℝ)⁻¹)) := by
        have : (mertensD x * Real.log x) / (mertensD y * Real.log y) =
            (mertensD x / mertensD y) * (Real.log x / Real.log y) := by ring
        rw [this, Real.log_mul (div_pos (mertensD_pos x) (mertensD_pos y)).ne'
          (div_pos (by linarith) (by linarith)).ne']
        linarith [hlogD]
      have hm2_yx := hm2 y x hy hyx
      have h32 : 1 / (y - 1) + 1 / (2 * (y - 1)) = 3 / (2 * (y - 1)) := by field_simp; ring
      have hE3_div : E₂ / Real.log y + (3 * Real.log X₁ / (2 * (X₁ - 1))) / Real.log y =
          E₃ / Real.log y := by dsimp only [E₃]; ring
      rw [halg, abs_le]
      rw [abs_le] at hm2_yx hshift
      constructor <;> linarith [hsq_tail.1, hsq_tail.2]
  -- Part B: Cauchy completeness → C_M, then C_M = -γ
  refine ⟨hratio, ?_⟩
  let f (y : ℝ) : ℝ := Real.log (mertensD y * Real.log y)
  have hf_diff : ∀ y x : ℝ, X₁ ≤ y → y ≤ x → |f x - f y| ≤ E₃ / Real.log y := by
    intro y x hy hyx
    have hy_pos : 0 < y := by linarith
    have hlogy : 0 < Real.log y := lt_trans (by norm_num : (0 : ℝ) < 4)
      (lt_of_lt_of_le hlogX₁ (Real.log_le_log (by linarith) hy))
    have hlogx : 0 < Real.log x := lt_of_lt_of_le hlogy (Real.log_le_log hy_pos hyx)
    simpa only [f, Real.log_div (mul_pos (mertensD_pos x) hlogx).ne'
      (mul_pos (mertensD_pos y) hlogy).ne'] using hratio y x hy hyx
  have hcauchy : CauchySeq (fun n : ℕ ↦ f (X₁ + (n : ℝ))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨Y, hY⟩ := eventually_atTop.mp
      ((tendsto_const_nhds (x := E₃).div_atTop Real.tendsto_log_atTop).eventually
        (gt_mem_nhds (half_pos hε)))
    let N : ℕ := ⌈max 0 (Y - X₁)⌉₊
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hYN : Y ≤ X₁ + (N : ℝ) := by
      have : Y - X₁ ≤ (N : ℝ) := (le_max_right 0 (Y - X₁)).trans (Nat.le_ceil _)
      linarith
    have hbd1 : |f (X₁ + (m : ℝ)) - f (X₁ + (N : ℝ))| ≤ E₃ / Real.log (X₁ + (N : ℝ)) :=
      hf_diff _ _ (by linarith [Nat.cast_nonneg (α := ℝ) N])
        (by linarith [show (N : ℝ) ≤ (m : ℝ) by exact_mod_cast hm])
    have hbd2 : |f (X₁ + (n : ℝ)) - f (X₁ + (N : ℝ))| ≤ E₃ / Real.log (X₁ + (N : ℝ)) :=
      hf_diff _ _ (by linarith [Nat.cast_nonneg (α := ℝ) N])
        (by linarith [show (N : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
    have hlt : E₃ / Real.log (X₁ + (N : ℝ)) < ε / 2 := hY _ hYN
    rw [Real.dist_eq]
    have htri := abs_sub (f (X₁ + (m : ℝ)) - f (X₁ + (N : ℝ)))
      (f (X₁ + (n : ℝ)) - f (X₁ + (N : ℝ)))
    rw [show f (X₁ + (m : ℝ)) - f (X₁ + (N : ℝ)) - (f (X₁ + (n : ℝ)) - f (X₁ + (N : ℝ))) =
      f (X₁ + (m : ℝ)) - f (X₁ + (n : ℝ)) by ring] at htri
    linarith
  obtain ⟨C_M, hCM_seq⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hf_CM : ∀ y : ℝ, X₁ ≤ y → |f y - C_M| ≤ E₃ / Real.log y := by
    intro y hy
    have hlim_abs : Tendsto (fun n : ℕ ↦ |f (X₁ + (n : ℝ)) - f y|) atTop (nhds |C_M - f y|) :=
      (hCM_seq.sub tendsto_const_nhds).abs
    have hle : |C_M - f y| ≤ E₃ / Real.log y := by
      refine le_of_tendsto hlim_abs ?_
      filter_upwards [eventually_ge_atTop ⌈y - X₁⌉₊] with n hn
      have hyn : y ≤ X₁ + (n : ℝ) := by
        have : y - X₁ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
        linarith
      exact hf_diff y (X₁ + (n : ℝ)) hy hyn
    rwa [abs_sub_comm] at hle
  have hf_lim : Tendsto f atTop (nhds C_M) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨Y, hY⟩ := eventually_atTop.mp
      ((tendsto_const_nhds (x := E₃).div_atTop Real.tendsto_log_atTop).eventually
        (gt_mem_nhds hε))
    refine ⟨max X₁ Y, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hf_CM y ((le_max_left X₁ Y).trans hy))
      (hY y ((le_max_right X₁ Y).trans hy))
  have hCM_eq : C_M = -Real.eulerMascheroniConstant := mertens_constant_eq_neg_gamma hf_lim
  intro y hy
  have h := hf_CM y hy
  rw [hCM_eq, sub_neg_eq_add] at h
  exact h

/-! ### Soundness of `Cert.sievePrimes` and `Cert.checkSieveMertens` -/

private lemma markComposites_spec (p : ℕ) (hp : 1 ≤ p) :
    ∀ rem cur : ℕ, ∀ isp : Array Bool,
      (Cert.markComposites p rem cur isp).size = isp.size ∧
      ∀ n < isp.size,
        (Cert.markComposites p rem cur isp).getD n false =
          if ∃ j < rem, n = cur + j * p then false else isp.getD n false
  | 0, _, isp => ⟨rfl, fun _ _ ↦ by simp [Cert.markComposites]⟩
  | rem + 1, cur, isp => by
    simp only [Cert.markComposites]
    set isp' := isp.setIfInBounds cur false
    have hsize' : isp'.size = isp.size := Array.size_setIfInBounds
    obtain ⟨hs, hget⟩ := markComposites_spec p hp rem (cur + p) isp'
    refine ⟨hs.trans hsize', fun n hn ↦ ?_⟩
    rw [hget n (hsize' ▸ hn)]
    have hget' : isp'.getD n false = if n = cur then false else isp.getD n false := by
      have h1 : isp'.getD n false = isp'[n]'(by rwa [hsize']) := by
        rw [Array.getD, dif_pos (by rwa [hsize'])]; rfl
      have h2 : isp.getD n false = isp[n]'hn := by rw [Array.getD, dif_pos hn]; rfl
      rw [h1, h2]; simp only [isp']
      by_cases hnc : n = cur
      · subst hnc; simp
      · rw [Array.getElem_setIfInBounds_ne hn (Ne.symm hnc), if_neg hnc]
    rw [hget']
    by_cases hex : ∃ j < rem, n = cur + p + j * p
    · obtain ⟨j, hj, hnj⟩ := hex
      rw [if_pos ⟨j, hj, hnj⟩, if_pos ⟨j + 1, by omega, by rw [hnj]; ring⟩]
    · rw [if_neg hex]
      by_cases hnc : n = cur
      · rw [if_pos hnc, if_pos ⟨0, by omega, by simp [hnc]⟩]
      · rw [if_neg hnc, if_neg]
        rintro ⟨j, hj, hnj⟩
        rcases j with _ | j'
        · exact hnc (by simpa using hnj)
        · exact hex ⟨j', by omega, by rw [hnj]; ring⟩

private lemma sievePrimesLoop_spec (limit : ℕ) :
    ∀ rem p : ℕ, 2 ≤ p → ∀ isp : Array Bool,
      isp.size = limit + 1 →
      (∀ n ≤ limit, isp.getD n false = true ↔
        (2 ≤ n ∧ ∀ d : ℕ, 2 ≤ d → d < p → d * d ≤ n → ¬ d ∣ n)) →
      (Cert.sievePrimesLoop limit rem p isp).size = limit + 1 ∧
      ∀ n ≤ limit, (Cert.sievePrimesLoop limit rem p isp).getD n false = true ↔
        (2 ≤ n ∧ ∀ d : ℕ, 2 ≤ d → d < p + rem → d * d ≤ n → ¬ d ∣ n)
  | 0, p, _, isp, hsize, hinv => ⟨hsize, fun n hn ↦ by simpa [Cert.sievePrimesLoop] using hinv n hn⟩
  | rem + 1, p, hp2, isp, hsize, hinv => by
    simp only [Cert.sievePrimesLoop]
    set isp' : Array Bool :=
      if isp.getD p false && decide (p * p ≤ limit) then
        Cert.markComposites p ((limit - p * p) / p + 1) (p * p) isp
      else isp
    have hstep : isp'.size = limit + 1 ∧
        ∀ n ≤ limit, isp'.getD n false = true ↔
          (2 ≤ n ∧ ∀ d : ℕ, 2 ≤ d → d < p + 1 → d * d ≤ n → ¬ d ∣ n) := by
      by_cases hcond : (isp.getD p false && decide (p * p ≤ limit)) = true
      · have hisp_p : isp.getD p false = true := (Bool.and_eq_true _ _).mp hcond |>.1
        have hp2_le : p * p ≤ limit := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).2
        have hmc := markComposites_spec p (by omega) ((limit - p * p) / p + 1) (p * p) isp
        have heq_isp' : isp' = Cert.markComposites p ((limit - p * p) / p + 1) (p * p) isp :=
          if_pos hcond
        rw [heq_isp']
        refine ⟨hmc.1.trans hsize, fun n hn ↦ ?_⟩
        rw [hmc.2 n (by omega)]
        by_cases hmark : ∃ j < (limit - p * p) / p + 1, n = p * p + j * p
        · rw [if_pos hmark]
          simp only [Bool.false_eq_true, false_iff, not_and]
          intro _ hall
          obtain ⟨j, _, rfl⟩ := hmark
          exact hall p hp2 (by omega) (by omega) ⟨p + j, by ring⟩
        · rw [if_neg hmark, hinv n hn]
          refine ⟨fun ⟨hn2, hall⟩ ↦ ⟨hn2, fun d hd2 hdp1 hd2n hdn ↦ ?_⟩,
            fun ⟨hn2, hall⟩ ↦ ⟨hn2, fun d hd2 hdp hd2n ↦ hall d hd2 (by omega) hd2n⟩⟩
          by_cases hdp : d < p
          · exact hall d hd2 hdp hd2n hdn
          · have hdeq : d = p := by omega
            subst hdeq
            obtain ⟨k, rfl⟩ := hdn
            have hkp : d ≤ k := by nlinarith
            refine hmark ⟨k - d, ?_, ?_⟩
            · have hsub : d * (k - d) ≤ limit - d * d := by
                rw [Nat.mul_sub_left_distrib]; omega
              have hle_div : k - d ≤ (limit - d * d) / d :=
                (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hsub)
              omega
            · rw [mul_comm (k - d) d, ← Nat.mul_add, Nat.add_sub_of_le hkp]
      · have heq_isp' : isp' = isp := if_neg hcond
        rw [heq_isp']
        refine ⟨hsize, fun n hn ↦ ?_⟩
        rw [hinv n hn]
        refine ⟨fun ⟨hn2, hall⟩ ↦ ⟨hn2, fun d hd2 hdp1 hd2n hdn ↦ ?_⟩,
          fun ⟨hn2, hall⟩ ↦ ⟨hn2, fun d hd2 hdp hd2n ↦ hall d hd2 (by omega) hd2n⟩⟩
        by_cases hdp : d < p
        · exact hall d hd2 hdp hd2n hdn
        · have hdeq : d = p := by omega
          subst hdeq
          have hd2_le : d * d ≤ limit := hd2n.trans hn
          have hisp_f : isp.getD d false = false := by
            cases h : isp.getD d false
            · rfl
            · exfalso; exact hcond (by simp [h, hd2_le])
          have hnot : ¬ (2 ≤ d ∧ ∀ q : ℕ, 2 ≤ q → q < d → q * q ≤ d → ¬ q ∣ d) := by
            rw [← hinv d (by nlinarith)]; simp [hisp_f]
          push Not at hnot
          obtain ⟨q, hq2, hqd, hq2d, hqdvd⟩ := hnot hd2
          exact hall q hq2 hqd (by nlinarith) (hqdvd.trans hdn)
    obtain ⟨hs2, hinv2⟩ := sievePrimesLoop_spec limit rem (p + 1) (by omega) isp' hstep.1 hstep.2
    refine ⟨hs2, fun n hn ↦ ?_⟩
    rw [hinv2 n hn, show p + 1 + rem = p + (rem + 1) by omega]

/-- Soundness of `Cert.sievePrimes`: when `limit ≤ sBound * sBound`, for all `n ≤ limit`,
`(Cert.sievePrimes limit sBound).getD n false = true ↔ n.Prime`. -/
lemma sievePrimes_spec {limit sBound : ℕ} (hsb : limit ≤ sBound * sBound) {n : ℕ}
    (hn : n ≤ limit) :
    (Cert.sievePrimes limit sBound).getD n false = true ↔ n.Prime := by
  unfold Cert.sievePrimes
  set isp0 := ((Array.replicate (limit + 1) true).setIfInBounds 0 false).setIfInBounds 1 false
  have hsize0 : isp0.size = limit + 1 := by
    simp [isp0, Array.size_setIfInBounds, Array.size_replicate]
  have hinv0 : ∀ m ≤ limit, isp0.getD m false = true ↔
      (2 ≤ m ∧ ∀ d : ℕ, 2 ≤ d → d < 2 → d * d ≤ m → ¬ d ∣ m) := by
    intro m hm
    have hlt : m < limit + 1 := by omega
    have hget0 : isp0.getD m false = isp0[m]'(by rwa [hsize0]) := by
      rw [Array.getD, dif_pos (by rwa [hsize0])]; rfl
    rw [hget0]
    rcases m with _ | _ | m'
    · simp [isp0]
    · simp [isp0]
    · simp only [isp0]
      rw [Array.getElem_setIfInBounds_ne
          (by rw [Array.size_setIfInBounds, Array.size_replicate]; omega) (by omega),
        Array.getElem_setIfInBounds_ne (by rw [Array.size_replicate]; omega) (by omega),
        Array.getElem_replicate]
      simp only [true_iff]
      exact ⟨by omega, fun d hd2 hlt2 ↦ by omega⟩
  have hres := (sievePrimesLoop_spec limit sBound 2 le_rfl isp0 hsize0 hinv0).2 n hn
  rw [hres]
  refine ⟨fun ⟨hn2, hall⟩ ↦ ?_, fun hpr ↦ ⟨hpr.two_le, fun d hd2 _ hd2n hdn ↦ ?_⟩⟩
  · by_contra hnp
    have hmf_pr : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_sq : n.minFac * n.minFac ≤ n := by
      rw [← sq]; exact Nat.minFac_sq_le_self (by omega) hnp
    have hmf_lt : n.minFac < 2 + sBound := by nlinarith [hmf_sq.trans hn]
    exact hall n.minFac hmf_pr.two_le hmf_lt hmf_sq hmf_dvd
  · rcases (hpr.dvd_iff_eq (by omega)).mp hdn with rfl
    nlinarith

/-- Loop invariant for `Cert.sieveMertensLoop`. -/
private lemma sieveMertensLoop_spec (isp : Array Bool) (pmax S l2Lo l2Hi : ℕ)
    (hS : 0 < S) (hl2 : (l2Lo : ℝ) / (S : ℝ) < Real.log 2 ∧ Real.log 2 < (l2Hi : ℝ) / (S : ℝ))
    (hl2_pos : 0 < l2Lo) (hl2_34 : 4 * l2Hi ≤ 3 * S) (hl2_ord : l2Lo < l2Hi)
    (hpmax : pmax ≤ 2 ^ 25)
    (hisp : ∀ n, 2 ≤ n → n < pmax → (isp.getD n false = true ↔ n.Prime)) :
    ∀ rem p dLo dHi : ℕ,
      2 ≤ p → p + rem = pmax →
      (dLo : ℝ) / (S : ℝ) ≤ mertensD (p : ℝ) →
      mertensD (p : ℝ) ≤ (dHi : ℝ) / (S : ℝ) →
      Cert.sieveMertensLoop isp S l2Lo l2Hi rem p dLo dHi = true →
      (∀ q : ℕ, q.Prime → p ≤ q → 3 ≤ q → q < pmax → mertensM (q : ℝ) < 1032 / 1000) ∧
      (∀ q : ℕ, q.Prime → p ≤ q → 61 ≤ q → q < pmax →
        385 / 100 < 4 * Real.exp Real.eulerMascheroniConstant *
          (mertensD (q : ℝ) * (1 - 1 / (q : ℝ))) * Real.log (q : ℝ)) ∧
      (∀ q : ℕ, q.Prime → p ≤ q → 5 ≤ q → q ≤ 59 → q < pmax →
        84 / 100 < mertensM ((q + 1 : ℕ) : ℝ))
  | 0, p, _, _, _, hpr, _, _, _ =>
    ⟨fun q _ hpq _ hqm ↦ by omega, fun q _ hpq _ hqm ↦ by omega,
      fun q _ hpq _ _ hqm ↦ by omega⟩
  | rem + 1, p, dLo, dHi, hp2, hpr, hdLo, hdHi, hok => by
    have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have hp_lt : p < pmax := by omega
    unfold Cert.sieveMertensLoop at hok
    by_cases hget : isp.getD p false = true
    · have hprime : p.Prime := (hisp p hp2 hp_lt).mp hget
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hprime.pos
      simp only [hget, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hdHi0 : dHi = 0
      · simp [hdHi0] at hok
      · have hdHi_pos : 0 < dHi := Nat.pos_of_ne_zero hdHi0
        simp only [show (dHi == 0) = false from beq_false_of_ne hdHi0,
          Bool.false_eq_true, ↓reduceIte] at hok
        -- Extract okA
        have hokA : (if 3 ≤ p then
            let xVal := 579423 * S * S / (1000000 * dHi)
            if xVal / l2Hi < 25 then
              decide (p * S < Cert.exp7Lo (xVal % l2Hi) S * (1 <<< (xVal / l2Hi)))
            else true else true) = true := by
          cases h : (if 3 ≤ p then
            let xVal := 579423 * S * S / (1000000 * dHi)
            if xVal / l2Hi < 25 then
              decide (p * S < Cert.exp7Lo (xVal % l2Hi) S * (1 <<< (xVal / l2Hi)))
            else true else true)
          · rw [h] at hok; cases hok
          · rfl
        rw [hokA] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        set daLo := dLo * (p - 1) / p
        set daHi := Cert.ceilDiv (dHi * (p - 1)) p
        by_cases hdaLo0 : daLo = 0
        · simp [daLo, hdaLo0] at hok
        · have hdaLo_pos : 0 < daLo := Nat.pos_of_ne_zero hdaLo0
          have hdaLo_f : (daLo == 0) = false := beq_false_of_ne hdaLo0
          simp only [hdaLo_f, Bool.false_eq_true, ↓reduceIte] at hok
          -- Extract okBC and tail call
          set okBC : Bool :=
            if 61 ≤ p then
              let yVal := Cert.ceilDiv (540408 * S * S) (1000000 * daLo)
              decide (yVal / l2Lo < 25) &&
                decide (Cert.exp7Hi (yVal % l2Lo) S * (1 <<< (yVal / l2Lo)) < p * S)
            else if 5 ≤ p then
              let yVal := Cert.ceilDiv (471629 * S * S) (1000000 * daLo)
              decide (yVal / l2Lo < 25) &&
                decide (Cert.exp7Hi (yVal % l2Lo) S * (1 <<< (yVal / l2Lo)) < (p + 1) * S)
            else true
          have ⟨hokBC, hrec⟩ : okBC = true ∧
              Cert.sieveMertensLoop isp S l2Lo l2Hi rem (p + 1) daLo daHi = true := by
            cases hbc : okBC <;> simp_all
          -- Verify D(p + 1) = D(p) * (1 - 1 / p) and bracket propagation
          have hDp1 : mertensD ((p + 1 : ℕ) : ℝ) = mertensD (p : ℝ) * (1 - 1 / (p : ℝ)) :=
            mertensD_prime_succ hprime
          have h1p_eq : 1 - 1 / (p : ℝ) = ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
            rw [Nat.cast_sub hprime.one_le, Nat.cast_one]; field_simp
          have hdaLo_le : (daLo : ℝ) / (S : ℝ) ≤ mertensD ((p + 1 : ℕ) : ℝ) := by
            rw [hDp1, h1p_eq]
            have h1 : (daLo : ℝ) ≤ (dLo : ℝ) * ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
              simpa [daLo] using nat_div_le_real (dLo * (p - 1)) p
            calc
              (daLo : ℝ) / (S : ℝ)
                ≤ ((dLo : ℝ) / (S : ℝ)) * (((p - 1 : ℕ) : ℝ) / (p : ℝ)) := by
                  rw [div_le_iff₀ hS_pos]
                  have : (dLo : ℝ) / (S : ℝ) * (((p - 1 : ℕ) : ℝ) / (p : ℝ)) * (S : ℝ) =
                      (dLo : ℝ) * ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by field_simp
                  linarith
              _ ≤ mertensD (p : ℝ) * (((p - 1 : ℕ) : ℝ) / (p : ℝ)) :=
                  mul_le_mul_of_nonneg_right hdLo (by positivity)
          have hdaHi_ge : mertensD ((p + 1 : ℕ) : ℝ) ≤ (daHi : ℝ) / (S : ℝ) := by
            rw [hDp1, h1p_eq]
            have h1 : (dHi : ℝ) * ((p - 1 : ℕ) : ℝ) / (p : ℝ) ≤ (daHi : ℝ) := by
              simpa [daHi] using real_le_ceilDiv (dHi * (p - 1)) hprime.pos
            calc
              mertensD (p : ℝ) * (((p - 1 : ℕ) : ℝ) / (p : ℝ))
                ≤ ((dHi : ℝ) / (S : ℝ)) * (((p - 1 : ℕ) : ℝ) / (p : ℝ)) :=
                  mul_le_mul_of_nonneg_right hdHi (by positivity)
              _ ≤ (daHi : ℝ) / (S : ℝ) := by
                  rw [le_div_iff₀ hS_pos]
                  have : (dHi : ℝ) / (S : ℝ) * (((p - 1 : ℕ) : ℝ) / (p : ℝ)) * (S : ℝ) =
                      (dHi : ℝ) * ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by field_simp
                  linarith
          obtain ⟨ihA, ihB, ihC⟩ := sieveMertensLoop_spec isp pmax S l2Lo l2Hi hS hl2
            hl2_pos hl2_34 hl2_ord hpmax hisp rem (p + 1) daLo daHi (by omega) (by omega)
            hdaLo_le hdaHi_ge hrec
          -- Helper for upper bound exp(yVal / S) < m from exp7Hi r S * 2^k < m * S
          have hexp_upper {m num : ℕ} (hcheck :
              let yVal := Cert.ceilDiv (num * S * S) (1000000 * daLo)
              (decide (yVal / l2Lo < 25) &&
                decide (Cert.exp7Hi (yVal % l2Lo) S * (1 <<< (yVal / l2Lo)) < m * S)) = true) :
              (num : ℝ) / (1000000 * mertensD ((p + 1 : ℕ) : ℝ)) < Real.log (m : ℝ) := by
            dsimp only at hcheck
            set yVal := Cert.ceilDiv (num * S * S) (1000000 * daLo)
            set k := yVal / l2Lo
            set r := yVal % l2Lo
            have hlt_exp : Cert.exp7Hi r S * (1 <<< k) < m * S :=
              of_decide_eq_true ((Bool.and_eq_true _ _).mp hcheck).2
            have hr_lt : r < l2Lo := Nat.mod_lt yVal hl2_pos
            have hr_34 : 4 * r ≤ 3 * S := by omega
            have hshift_eq : ((1 <<< k : ℕ) : ℝ) = (2 : ℝ) ^ k := by
              rw [Nat.shiftLeft_eq, one_mul, Nat.cast_pow, Nat.cast_ofNat]
            have hexp_r : (S : ℝ) * Real.exp ((r : ℝ) / (S : ℝ)) ≤ (Cert.exp7Hi r S : ℝ) :=
              le_exp7Hi hS hr_34
            have hy_decomp : (yVal : ℝ) / (S : ℝ) ≤ (k : ℝ) * Real.log 2 + (r : ℝ) / (S : ℝ) := by
              have hdm : (yVal : ℝ) = (k : ℝ) * (l2Lo : ℝ) + (r : ℝ) := by
                have := Nat.div_add_mod yVal l2Lo
                have h' : l2Lo * k + r = yVal := this
                have hc : (l2Lo : ℝ) * (k : ℝ) + (r : ℝ) = (yVal : ℝ) := by exact_mod_cast h'
                linarith
              rw [hdm, add_div, mul_div_assoc]
              linarith [mul_le_mul_of_nonneg_left hl2.1.le (Nat.cast_nonneg k)]
            have hexp_y : (S : ℝ) * Real.exp ((yVal : ℝ) / (S : ℝ)) < (m : ℝ) * (S : ℝ) := by
              calc
                (S : ℝ) * Real.exp ((yVal : ℝ) / (S : ℝ))
                  ≤ (S : ℝ) * Real.exp ((k : ℝ) * Real.log 2 + (r : ℝ) / (S : ℝ)) :=
                    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy_decomp) hS_pos.le
                _ = ((S : ℝ) * Real.exp ((r : ℝ) / (S : ℝ))) * (2 : ℝ) ^ k := by
                    rw [Real.exp_add, ← Real.log_pow,
                      Real.exp_log (by positivity)]; ring
                _ ≤ (Cert.exp7Hi r S : ℝ) * ((1 <<< k : ℕ) : ℝ) := by
                    rw [hshift_eq]; exact mul_le_mul_of_nonneg_right hexp_r (by positivity)
                _ < (m : ℝ) * (S : ℝ) := by exact_mod_cast hlt_exp
            have hexp_lt : Real.exp ((yVal : ℝ) / (S : ℝ)) < (m : ℝ) := by
              nlinarith
            have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans (Real.exp_pos _) hexp_lt
            have hlog_gt : (yVal : ℝ) / (S : ℝ) < Real.log (m : ℝ) := by
              rw [← Real.log_exp ((yVal : ℝ) / (S : ℝ))]
              exact Real.log_lt_log (Real.exp_pos _) hexp_lt
            have hy_ge : (num : ℝ) / (1000000 * ((daLo : ℝ) / (S : ℝ))) ≤ (yVal : ℝ) / (S : ℝ) := by
              have hc := real_le_ceilDiv (num * S * S)
                (Nat.mul_pos (by decide : 0 < 1000000) hdaLo_pos)
              push_cast at hc
              rw [le_div_iff₀ hS_pos]
              have : (num : ℝ) / (1000000 * ((daLo : ℝ) / (S : ℝ))) * (S : ℝ) =
                  (num : ℝ) * (S : ℝ) * (S : ℝ) / (1000000 * (daLo : ℝ)) := by field_simp
              linarith
            have hD_le : (num : ℝ) / (1000000 * mertensD ((p + 1 : ℕ) : ℝ)) ≤
                (num : ℝ) / (1000000 * ((daLo : ℝ) / (S : ℝ))) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg num)
                (mul_pos (by norm_num) (div_pos (Nat.cast_pos.mpr hdaLo_pos) hS_pos))
                (mul_le_mul_of_nonneg_left hdaLo_le (by norm_num))
            exact lt_of_le_of_lt (hD_le.trans hy_ge) hlog_gt
          refine ⟨?_, ?_, ?_⟩
          -- Prove (a) at q ≥ p, 3 ≤ q
          · intro q hq hpq hq3 hqm
            rcases eq_or_lt_of_le hpq with rfl | hgt
            · rw [if_pos hq3] at hokA; dsimp only at hokA
              set xVal := 579423 * S * S / (1000000 * dHi)
              set k := xVal / l2Hi
              set r := xVal % l2Hi
              have hx_decomp : (k : ℝ) * Real.log 2 + (r : ℝ) / (S : ℝ) ≤
                  (xVal : ℝ) / (S : ℝ) := by
                have hdm : (l2Hi : ℝ) * (k : ℝ) + (r : ℝ) = (xVal : ℝ) := by
                  exact_mod_cast Nat.div_add_mod xVal l2Hi
                have : (xVal : ℝ) / (S : ℝ) = (k : ℝ) * ((l2Hi : ℝ) / (S : ℝ)) +
                    (r : ℝ) / (S : ℝ) := by rw [← hdm, add_div]; ring
                rw [this]
                linarith [mul_le_mul_of_nonneg_left hl2.2.le (Nat.cast_nonneg k)]
              have hq_lt_exp : (p : ℝ) < Real.exp ((xVal : ℝ) / (S : ℝ)) := by
                by_cases hk25 : k < 25
                · rw [if_pos hk25] at hokA
                  have hlt_nat : p * S < Cert.exp7Lo r S * (1 <<< k) := of_decide_eq_true hokA
                  have hshift_eq : ((1 <<< k : ℕ) : ℝ) = (2 : ℝ) ^ k := by
                    rw [Nat.shiftLeft_eq, one_mul, Nat.cast_pow, Nat.cast_ofNat]
                  have hmul_lt : (p : ℝ) * (S : ℝ) <
                      (S : ℝ) * Real.exp ((xVal : ℝ) / (S : ℝ)) := by
                    calc
                      (p : ℝ) * (S : ℝ)
                        < (Cert.exp7Lo r S : ℝ) * ((1 <<< k : ℕ) : ℝ) := by
                          exact_mod_cast hlt_nat
                      _ ≤ ((S : ℝ) * Real.exp ((r : ℝ) / (S : ℝ))) * (2 : ℝ) ^ k := by
                          rw [hshift_eq]
                          exact mul_le_mul_of_nonneg_right (exp7Lo_le r hS) (by positivity)
                      _ = (S : ℝ) *
                            Real.exp ((k : ℝ) * Real.log 2 + (r : ℝ) / (S : ℝ)) := by
                          rw [Real.exp_add, ← Real.log_pow,
                            Real.exp_log (by positivity)]; ring
                      _ ≤ (S : ℝ) * Real.exp ((xVal : ℝ) / (S : ℝ)) :=
                          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx_decomp) hS_pos.le
                  nlinarith
                · have hk_ge : 25 ≤ k := by omega
                  have hr_nn : (0 : ℝ) ≤ (r : ℝ) / (S : ℝ) := by positivity
                  have h2_25 : ((2 : ℝ) ^ (25 : ℕ)) ≤ Real.exp ((xVal : ℝ) / (S : ℝ)) := by
                    calc
                      (2 : ℝ) ^ (25 : ℕ) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two hk_ge
                      _ = Real.exp ((k : ℝ) * Real.log 2) := by
                          rw [← Real.log_pow, Real.exp_log (by positivity)]
                      _ ≤ Real.exp ((xVal : ℝ) / (S : ℝ)) :=
                          Real.exp_le_exp.mpr (by linarith)
                  have hq25 : (p : ℝ) < (2 : ℝ) ^ (25 : ℕ) := by
                    exact_mod_cast lt_of_lt_of_le hqm hpmax
                  exact lt_of_lt_of_le hq25 h2_25
              have hlog_lt : Real.log (p : ℝ) < (xVal : ℝ) / (S : ℝ) := by
                rw [← Real.exp_lt_exp, Real.exp_log hp_pos]; exact hq_lt_exp
              have hx_le : (xVal : ℝ) / (S : ℝ) ≤
                  579423 / (1000000 * mertensD (p : ℝ)) := by
                have hd := nat_div_le_real (579423 * S * S) (1000000 * dHi)
                push_cast at hd
                have h1 : (xVal : ℝ) / (S : ℝ) ≤
                    579423 / (1000000 * ((dHi : ℝ) / (S : ℝ))) := by
                  rw [div_le_iff₀ hS_pos]
                  have : 579423 / (1000000 * ((dHi : ℝ) / (S : ℝ))) * (S : ℝ) =
                      579423 * (S : ℝ) * (S : ℝ) / (1000000 * (dHi : ℝ)) := by field_simp
                  linarith
                exact h1.trans (div_le_div_of_nonneg_left (by norm_num)
                  (mul_pos (by norm_num) (mertensD_pos _))
                  (mul_le_mul_of_nonneg_left hdHi (by norm_num)))
              have hprod_lt : mertensD (p : ℝ) * Real.log (p : ℝ) < 579423 / 1000000 := by
                have hDq := mertensD_pos (p : ℝ)
                have := lt_of_lt_of_le hlog_lt hx_le
                rw [lt_div_iff₀ (mul_pos (by norm_num) hDq)] at this
                linarith
              have hegam := exp_eulerMascheroni_bounds.2
              have hpos_dl : 0 < mertensD (p : ℝ) * Real.log (p : ℝ) :=
                mul_pos (mertensD_pos _) (Real.log_pos (by exact_mod_cast hq.one_lt))
              unfold mertensM
              calc
                Real.exp Real.eulerMascheroniConstant * mertensD (p : ℝ) * Real.log (p : ℝ)
                  = Real.exp Real.eulerMascheroniConstant *
                      (mertensD (p : ℝ) * Real.log (p : ℝ)) := by ring
                _ < (178108 / 100000) * (579423 / 1000000) :=
                    mul_lt_mul'' hegam hprod_lt (Real.exp_pos _).le hpos_dl.le
                _ < 1032 / 1000 := by norm_num
            · exact ihA q hq hgt hq3 hqm
          -- Prove (b) at q ≥ p, 61 ≤ q
          · intro q hq hpq hq61 hqm
            rcases eq_or_lt_of_le hpq with rfl | hgt
            · simp only [okBC, if_pos hq61] at hokBC
              have hlog_gt := hexp_upper hokBC
              rw [← hDp1]
              have hDp1_pos := mertensD_pos ((p + 1 : ℕ) : ℝ)
              have hprod_gt : (540408 : ℝ) / 1000000 <
                  mertensD ((p + 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
                rw [div_lt_iff₀ (mul_pos (by norm_num) hDp1_pos), Nat.cast_ofNat] at hlog_gt
                linarith
              have hegam := exp_eulerMascheroni_bounds.1
              calc
                (385 / 100 : ℝ) < 4 * (178107 / 100000) * (540408 / 1000000) := by norm_num
                _ < 4 * Real.exp Real.eulerMascheroniConstant *
                      (mertensD ((p + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) :=
                    mul_lt_mul'' (by linarith) hprod_gt (by norm_num) (by norm_num)
                _ = _ := by ring
            · exact ihB q hq hgt hq61 hqm
          -- Prove (c) at q ≥ p, 5 ≤ q ≤ 59
          · intro q hq hpq hq5 hq59 hqm
            rcases eq_or_lt_of_le hpq with rfl | hgt
            · have hnot61 : ¬ 61 ≤ p := by omega
              have hbc' : (let yVal := Cert.ceilDiv (471629 * S * S) (1000000 * daLo)
                  decide (yVal / l2Lo < 25) && decide
                    (Cert.exp7Hi (yVal % l2Lo) S * (1 <<< (yVal / l2Lo)) < (p + 1) * S)) =
                  true := by
                simpa only [okBC, if_neg hnot61, if_pos hq5] using hokBC
              have hlog_gt := hexp_upper (m := p + 1) (num := 471629) hbc'
              have hDp1_pos := mertensD_pos ((p + 1 : ℕ) : ℝ)
              have hprod_gt : (471629 : ℝ) / 1000000 <
                  mertensD ((p + 1 : ℕ) : ℝ) * Real.log ((p + 1 : ℕ) : ℝ) := by
                rw [div_lt_iff₀ (mul_pos (by norm_num) hDp1_pos), Nat.cast_ofNat] at hlog_gt
                linarith
              have hegam := exp_eulerMascheroni_bounds.1
              unfold mertensM
              calc
                (84 / 100 : ℝ) < (178107 / 100000) * (471629 / 1000000) := by norm_num
                _ < Real.exp Real.eulerMascheroniConstant *
                      (mertensD ((p + 1 : ℕ) : ℝ) * Real.log ((p + 1 : ℕ) : ℝ)) :=
                    mul_lt_mul'' hegam hprod_gt (by norm_num) (by norm_num)
                _ = _ := by ring
            · exact ihC q hq hgt hq5 hq59 hqm
    · have hget_f : isp.getD p false = false := Bool.eq_false_iff.mpr hget
      have hnp : ¬ p.Prime := fun hpr' ↦ hget ((hisp p hp2 hp_lt).mpr hpr')
      simp only [hget_f, Bool.not_false, ↓reduceIte] at hok
      have hDp1 : mertensD ((p + 1 : ℕ) : ℝ) = mertensD (p : ℝ) := by
        unfold mertensD
        rw [Nat.ceil_natCast, Nat.ceil_natCast, range_add_one, filter_insert, if_neg hnp]
      obtain ⟨ihA, ihB, ihC⟩ := sieveMertensLoop_spec isp pmax S l2Lo l2Hi hS hl2
        hl2_pos hl2_34 hl2_ord hpmax hisp rem (p + 1) dLo dHi (by omega) (by omega)
        (hDp1 ▸ hdLo) (hDp1 ▸ hdHi) hok
      refine ⟨fun q hq hpq hq3 hqm ↦ ?_, fun q hq hpq hq61 hqm ↦ ?_,
        fun q hq hpq hq5 hq59 hqm ↦ ?_⟩
      · rcases eq_or_lt_of_le hpq with rfl | hgt
        · exact (hnp hq).elim
        · exact ihA q hq hgt hq3 hqm
      · rcases eq_or_lt_of_le hpq with rfl | hgt
        · exact (hnp hq).elim
        · exact ihB q hq hgt hq61 hqm
      · rcases eq_or_lt_of_le hpq with rfl | hgt
        · exact (hnp hq).elim
        · exact ihC q hq hgt hq5 hq59 hqm

/-- Soundness of `Cert.checkSieveMertens = true` on `(0, 2_500_000)`. -/
lemma checkSieveMertens_sound (hSM : Cert.checkSieveMertens = true) :
    (∀ p : ℕ, p.Prime → 3 ≤ p → p < 2500000 → mertensM (p : ℝ) < 1032 / 1000) ∧
    (∀ w : ℝ, 61 < w → w < 2500000 → 385 / 100 < 4 * mertensM w) ∧
    (∀ z : ℕ, 6 ≤ z → z ≤ 61 → 84 / 100 < mertensM (z : ℝ)) := by
  unfold Cert.checkSieveMertens at hSM
  have hguard : (decide (2500000 ≤ 1600 * 1600) && decide (4 * 762123384787 ≤ 3 * (1 <<< 40)) &&
      decide (762123384785 < 762123384787)) = true := by decide
  simp only [ge_iff_le, hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hSM
  set S : ℕ := 1 <<< 40
  have hS_eq : (S : ℝ) = (2 : ℝ) ^ (40 : ℕ) := by
    have : S = 2 ^ 40 := by decide
    exact_mod_cast this
  have hS_pos : 0 < S := by decide
  have hl2_34 : 4 * 762123384787 ≤ 3 * S := by decide
  clear_value S
  clear hguard
  have hl2 : (762123384785 : ℝ) / (S : ℝ) < Real.log 2 ∧
      Real.log 2 < (762123384787 : ℝ) / (S : ℝ) := by
    rw [hS_eq]; exact log_two_tight
  have hisp : ∀ n, 2 ≤ n → n < 2500000 →
      ((Cert.sievePrimes 2500000 1600).getD n false = true ↔ n.Prime) :=
    fun n _ hn ↦ sievePrimes_spec (by decide) (by omega)
  have hD2 : mertensD (2 : ℝ) = 1 := mertensD_eq_one_of_le_two le_rfl
  have hd2_eq : (S : ℝ) / (S : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hS_pos.ne')
  obtain ⟨hA, hB, hC⟩ := sieveMertensLoop_spec (Cert.sievePrimes 2500000 1600) 2500000 S
    762123384785 762123384787 hS_pos hl2 (by decide) hl2_34
    (by decide) (by decide) hisp (2500000 - 2) 2 S S le_rfl (by decide)
    (by rw [Nat.cast_ofNat, hD2, hd2_eq]) (by rw [Nat.cast_ofNat, hD2, hd2_eq]) hSM
  clear hSM hisp
  refine ⟨fun p hp hp3 hlt ↦ hA p hp hp.two_le hp3 hlt, ?_, ?_⟩
  · -- For 61 < w < 2_500_000, let p = max {q prime : q < w}; then D(w) = D(p)(1 - 1/p)
    intro w hw61 hw_hi
    set P : Finset ℕ := (range ⌈w⌉₊).filter Nat.Prime
    have h61_mem : 61 ∈ P :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (by exact_mod_cast hw61)), by decide⟩
    set p : ℕ := P.max' ⟨61, h61_mem⟩
    have hp_mem : p ∈ P := max'_mem P ⟨61, h61_mem⟩
    have hp_pr : p.Prime := (mem_filter.mp hp_mem).2
    have hp61 : 61 ≤ p := le_max' P 61 h61_mem
    have hpw : (p : ℝ) < w := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp_mem).1)
    have hp_lt : p < 2500000 := by
      have : (p : ℝ) < (2500000 : ℝ) := hpw.trans hw_hi
      exact_mod_cast this
    have hP_eq : P = insert p ((range p).filter Nat.Prime) := by
      ext q; simp only [P, mem_filter, mem_range, mem_insert]
      refine ⟨fun ⟨hqw, hqpr⟩ ↦ ?_, fun h ↦ h.elim
        (fun hqp ↦ hqp ▸ ⟨mem_range.mp (mem_filter.mp hp_mem).1, hp_pr⟩)
        (fun ⟨hqp, hqpr⟩ ↦ ⟨lt_trans hqp (mem_range.mp (mem_filter.mp hp_mem).1), hqpr⟩)⟩
      have hle : q ≤ p := le_max' P q (mem_filter.mpr ⟨mem_range.mpr hqw, hqpr⟩)
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, hqpr⟩
    have hDw : mertensD w = mertensD (p : ℝ) * (1 - 1 / (p : ℝ)) := by
      unfold mertensD
      change ∏ q ∈ P, (1 - (1 : ℝ) / (q : ℝ)) = _
      rw [hP_eq, prod_insert (by simp), Nat.ceil_natCast, mul_comm]
    have hBp := hB p hp_pr hp_pr.two_le hp61 hp_lt
    have hlog_lt : Real.log (p : ℝ) < Real.log w :=
      Real.log_lt_log (by positivity) hpw
    unfold mertensM
    rw [hDw]
    have hfac_pos : 0 < 4 * Real.exp Real.eulerMascheroniConstant *
        (mertensD (p : ℝ) * (1 - 1 / (p : ℝ))) := by
      rw [← hDw]; exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (mertensD_pos w)
    calc
      (385 / 100 : ℝ)
        < (4 * Real.exp Real.eulerMascheroniConstant *
            (mertensD (p : ℝ) * (1 - 1 / (p : ℝ)))) * Real.log (p : ℝ) := by linarith
      _ < (4 * Real.exp Real.eulerMascheroniConstant *
            (mertensD (p : ℝ) * (1 - 1 / (p : ℝ)))) * Real.log w :=
          mul_lt_mul_of_pos_left hlog_lt hfac_pos
      _ = _ := by ring
  · -- For 6 ≤ z ≤ 61, let p = max {q prime : q < z}; then 5 ≤ p ≤ 59 and D(z) = D(p + 1)
    intro z hz6 hz61
    set P : Finset ℕ := (range z).filter Nat.Prime
    have h5_mem : 5 ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), by decide⟩
    set p : ℕ := P.max' ⟨5, h5_mem⟩
    have hp_mem : p ∈ P := max'_mem P ⟨5, h5_mem⟩
    have hp_pr : p.Prime := (mem_filter.mp hp_mem).2
    have hp5 : 5 ≤ p := le_max' P 5 h5_mem
    have hpz : p < z := mem_range.mp (mem_filter.mp hp_mem).1
    have hp59 : p ≤ 59 := by
      by_cases h60 : p = 60
      · rw [h60] at hp_pr; exact absurd hp_pr (by decide)
      · omega
    have hDz : mertensD (z : ℝ) = mertensD ((p + 1 : ℕ) : ℝ) := by
      unfold mertensD
      rw [Nat.ceil_natCast, Nat.ceil_natCast]
      congr 1; ext q; simp only [mem_filter, mem_range]
      refine ⟨fun ⟨hqz, hqpr⟩ ↦ ⟨Nat.lt_succ_of_le (le_max' P q (mem_filter.mpr
        ⟨mem_range.mpr hqz, hqpr⟩)), hqpr⟩,
        fun ⟨hqp, hqpr⟩ ↦ ⟨by omega, hqpr⟩⟩
    have hCp := hC p hp_pr hp_pr.two_le hp5 hp59 (by omega)
    have hlog_le : Real.log ((p + 1 : ℕ) : ℝ) ≤ Real.log (z : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (show p + 1 ≤ z by omega))
    unfold mertensM at hCp ⊢
    rw [hDz]
    exact lt_of_lt_of_le hCp (mul_le_mul_of_nonneg_left hlog_le
      (mul_nonneg (Real.exp_pos _).le (mertensD_pos _).le))

/-! ### Theorem 4.3(2): Certified Mertens tiers 0, 1, 2 and global sieve inequalities (4.4) -/

/-- Package of certified Mertens third-theorem tiers and global sieve bounds (Theorem 4.3(2)). -/
structure MertensCertBounds : Prop where
  /-- Mertens Tier 0 (`y ≥ 2_500_000`, `E₃ = 44/100`), ratio form. -/
  tier0_ratio : ∀ y x : ℝ, 2500000 ≤ y → y ≤ x →
    |Real.log ((mertensD x * Real.log x) / (mertensD y * Real.log y))| ≤
      (44 / 100 : ℝ) / Real.log y
  /-- Mertens Tier 0 (`y ≥ 2_500_000`, `E₃ = 44/100`), absolute form. -/
  tier0 : ∀ y : ℝ, 2500000 ≤ y →
    |Real.log (mertensD y * Real.log y) + Real.eulerMascheroniConstant| ≤
      (44 / 100 : ℝ) / Real.log y
  /-- Mertens Tier 1 (`y ≥ 500_000_000`, `E₃ = 16/100`), ratio form. -/
  tier1_ratio : ∀ y x : ℝ, 500000000 ≤ y → y ≤ x →
    |Real.log ((mertensD x * Real.log x) / (mertensD y * Real.log y))| ≤
      (16 / 100 : ℝ) / Real.log y
  /-- Mertens Tier 1 (`y ≥ 500_000_000`, `E₃ = 16/100`), absolute form. -/
  tier1 : ∀ y : ℝ, 500000000 ≤ y →
    |Real.log (mertensD y * Real.log y) + Real.eulerMascheroniConstant| ≤
      (16 / 100 : ℝ) / Real.log y
  /-- Mertens Tier 2 (`y ≥ 4 × 10^15`, `E₃ = 12/100`), ratio form. -/
  tier2_ratio : ∀ y x : ℝ, 4000000000000000 ≤ y → y ≤ x →
    |Real.log ((mertensD x * Real.log x) / (mertensD y * Real.log y))| ≤
      (12 / 100 : ℝ) / Real.log y
  /-- Mertens Tier 2 (`y ≥ 4 × 10^15`, `E₃ = 12/100`), absolute form. -/
  tier2 : ∀ y : ℝ, 4000000000000000 ≤ y →
    |Real.log (mertensD y * Real.log y) + Real.eulerMascheroniConstant| ≤
      (12 / 100 : ℝ) / Real.log y
  /-- `4 × 10^15 < exp 36 < exp 40`. -/
  exp36_gt : (4000000000000000 : ℝ) < Real.exp 36
  /-- Global sieve bound `M(p) < 1032 / 1000` for every prime `p ≥ 3` (eq. (4.4)). -/
  sieve_kappa : ∀ p : ℕ, p.Prime → 3 ≤ p → mertensM (p : ℝ) < 1032 / 1000
  /-- Global sieve bound `385 / 100 < 4 * M(w)` for every real `w > 61` (eq. (4.4)). -/
  sieve_mu0 : ∀ w : ℝ, 61 < w → 385 / 100 < 4 * mertensM w
  /-- Global sieve bound `84 / 100 < M(z)` for every integer `z ≥ 6` (eq. (4.4)). -/
  sieve_z84 : ∀ z : ℕ, 6 ≤ z → 84 / 100 < mertensM (z : ℝ)

/-- Helper combining Lemmas 4.1, 4.2, and Theorem 4.3(1) into a single certified `E₃` bound. -/
private lemma mertens_tier_of_psi {R : ℕ} (hR : 2 ≤ R) {X₁ αlo αhi E₃cap : ℝ}
    (hX₁ : 64 ≤ X₁) (hαlo : 0 < αlo) (hαlt : αlo < αhi)
    (hpsi : ∀ y : ℝ, X₁ / (R : ℝ) ≤ y → αlo * y ≤ psiFn y ∧ psiFn y ≤ αhi * y)
    (hE₃ : let E₁ := αhi / (2 * (R : ℝ)) +
        ((αhi - αlo) / 2) * (Real.log (R : ℝ) + ∑ m ∈ Icc 2 R, (1 : ℝ) / (m : ℝ)) +
        (Real.log X₁ / 2 + 1) / X₁
      let E₂ := 2 * E₁ + Real.log X₁ / Real.sqrt X₁
      E₂ + 3 * Real.log X₁ / (2 * (X₁ - 1)) ≤ E₃cap) :
    (∀ y x : ℝ, X₁ ≤ y → y ≤ x →
      |Real.log ((mertensD x * Real.log x) / (mertensD y * Real.log y))| ≤ E₃cap / Real.log y) ∧
    (∀ y : ℝ, X₁ ≤ y →
      |Real.log (mertensD y * Real.log y) + Real.eulerMascheroniConstant| ≤
        E₃cap / Real.log y) := by
  have hL := mertens_first_explicit hR (by linarith) hαlt hpsi
  have hX₁_pos : 0 < X₁ := by linarith
  have hlogX₁ : 0 < Real.log X₁ := Real.log_pos (by linarith)
  have hlogR : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))
  have hE₁_nn : 0 ≤ αhi / (2 * (R : ℝ)) +
      ((αhi - αlo) / 2) * (Real.log (R : ℝ) + ∑ m ∈ Icc 2 R, (1 : ℝ) / (m : ℝ)) +
      (Real.log X₁ / 2 + 1) / X₁ :=
    add_nonneg (add_nonneg (div_nonneg (by linarith) (by positivity))
      (mul_nonneg (by linarith) (add_nonneg hlogR
        (sum_nonneg fun _ _ ↦ by positivity)))) (by positivity)
  have hm2 := mertens_second_explicit hX₁ hL
  have hE₂_nn : 0 ≤ 2 * (αhi / (2 * (R : ℝ)) +
      ((αhi - αlo) / 2) * (Real.log (R : ℝ) + ∑ m ∈ Icc 2 R, (1 : ℝ) / (m : ℝ)) +
      (Real.log X₁ / 2 + 1) / X₁) + Real.log X₁ / Real.sqrt X₁ :=
    add_nonneg (by linarith) (by positivity)
  obtain ⟨hr, ha⟩ := mertens_third_explicit hX₁ hE₂_nn hm2
  dsimp only at hE₃ hr ha
  refine ⟨fun y x hy hyx ↦ (hr y x hy hyx).trans
      (div_le_div_of_nonneg_right hE₃ (Real.log_pos (by linarith)).le),
    fun y hy ↦ (ha y hy).trans
      (div_le_div_of_nonneg_right hE₃ (Real.log_pos (by linarith)).le)⟩

/-- **Theorem 4.3(2)**: certified Mertens tiers 0, 1, 2 and global sieve inequalities (4.4). -/
theorem mertens_tiers_and_sieve_of_cert
    (hDE : Cert.checkDiamondErdos = true) (hSM : Cert.checkSieveMertens = true) :
    MertensCertBounds := by
  obtain ⟨hψ0, hψ1, _, hψ3⟩ := psi_tiers_of_cert hDE
  obtain ⟨h2l, h2h⟩ := log_two_tight
  obtain ⟨h5l, h5h⟩ := log_five_tight
  obtain ⟨h10l, h10h⟩ := log_ten_tight
  -- Log bounds for 2_500_000 = 2^5 * 5^7, 8 = 2^3, 16 = 2^4, 40 = 2^3 * 5, 4e15 = 2^2 * 10^15
  have hlog25 : (14731 : ℝ) / 1000 < Real.log 2500000 ∧ Real.log 2500000 < (14732 : ℝ) / 1000 := by
    have : Real.log (2500000 : ℝ) = 5 * Real.log 2 + 7 * Real.log 5 := by
      rw [show (2500000 : ℝ) = (2 : ℝ) ^ (5 : ℕ) * (5 : ℝ) ^ (7 : ℕ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
    rw [this]; exact ⟨by linarith, by linarith⟩
  have hlog8 : Real.log (8 : ℝ) < 2080 / 1000 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
  have hlog16 : Real.log (16 : ℝ) < 2773 / 1000 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
  have hlog40 : Real.log (40 : ℝ) < 3689 / 1000 := by
    rw [show (40 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; linarith
  have hlogP1 : Real.log (500000000 : ℝ) < 20031 / 1000 := by linarith [log_P1_bounds.2]
  have hlog4e15 : Real.log (4000000000000000 : ℝ) < 35926 / 1000 := by
    rw [show (4000000000000000 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * (10 : ℝ) ^ (15 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; linarith
  have hexp36 : (4000000000000000 : ℝ) < Real.exp 36 := by
    rw [← Real.log_lt_iff_lt_exp (by norm_num)]; linarith
  -- Mertens Tier 0: R = 8, X₁ = 2_500_000, [960/1000, 1036/1000], E₃ ≤ 44/100
  have ht0 := mertens_tier_of_psi (R := 8) (by decide)
    (X₁ := 2500000) (αlo := 960 / 1000) (αhi := 1036 / 1000) (E₃cap := 44 / 100)
    (by norm_num) (by norm_num) (by norm_num)
    (fun y hy ↦ hψ0 y (by norm_num at hy; exact hy))
    (by
      dsimp only; push_cast
      have hsq : (1581 : ℝ) ≤ Real.sqrt 2500000 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1581)]; exact Real.sqrt_le_sqrt (by norm_num)
      have hdiv : Real.log 2500000 / Real.sqrt 2500000 ≤ (14732 / 1000) / 1581 :=
        div_le_div₀ (by norm_num) hlog25.2.le (by norm_num) hsq
      have hH : ∑ m ∈ Icc (2 : ℕ) 8, (1 : ℝ) / (m : ℝ) = 481 / 280 := by
        rw [show Icc (2 : ℕ) 8 = {2, 3, 4, 5, 6, 7, 8} by decide]; norm_num
      rw [hH]; linarith [hlog25.2])
  -- Mertens Tier 1: R = 16, X₁ = 500_000_000, [991/1000, 10094/10000], E₃ ≤ 16/100
  have ht1 := mertens_tier_of_psi (R := 16) (by decide)
    (X₁ := 500000000) (αlo := 991 / 1000) (αhi := 10094 / 10000) (E₃cap := 16 / 100)
    (by norm_num) (by norm_num) (by norm_num)
    (fun y hy ↦ hψ1 y (by norm_num at hy; exact hy))
    (by
      dsimp only; push_cast
      have hsq : (22360 : ℝ) ≤ Real.sqrt 500000000 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 22360)]; exact Real.sqrt_le_sqrt (by norm_num)
      have hdiv : Real.log 500000000 / Real.sqrt 500000000 ≤ (20031 / 1000) / 22360 :=
        div_le_div₀ (by norm_num) hlogP1.le (by norm_num) hsq
      have hH : ∑ m ∈ Icc (2 : ℕ) 16, (1 : ℝ) / (m : ℝ) < 2381 / 1000 := by
        have : Icc (2 : ℕ) 16 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16} := by decide
        rw [this]; norm_num
      linarith)
  -- Mertens Tier 2: R = 40, X₁ = 4 × 10^15, [994/1000, 10064/10000], E₃ ≤ 12/100
  have ht2 := mertens_tier_of_psi (R := 40) (by decide)
    (X₁ := 4000000000000000) (αlo := 994 / 1000) (αhi := 10064 / 10000) (E₃cap := 12 / 100)
    (by norm_num) (by norm_num) (by norm_num)
    (fun y hy ↦ hψ3 y (by linarith))
    (by
      dsimp only; push_cast
      have hsq : (63245553 : ℝ) ≤ Real.sqrt 4000000000000000 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 63245553)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hdiv : Real.log 4000000000000000 / Real.sqrt 4000000000000000 ≤
          (35926 / 1000) / 63245553 :=
        div_le_div₀ (by norm_num) hlog4e15.le (by norm_num) hsq
      -- Bound ∑_{m=2}^{40} 1/m ≤ H(40) - 1 ≤ log(40.5) + γ + 1/(24*40*41) - 1 < 3.279
      have hH40 : ∑ m ∈ Icc (2 : ℕ) 40, (1 : ℝ) / (m : ℝ) < 3280 / 1000 := by
        have heq : ∑ m ∈ Icc (2 : ℕ) 40, (1 : ℝ) / (m : ℝ) = (harmonic 40 : ℝ) - 1 := by
          have hhar : ∀ K : ℕ, (harmonic K : ℝ) = ∑ m ∈ Icc 1 K, (1 : ℝ) / (m : ℝ) := fun K ↦ by
            induction K with
            | zero => simp
            | succ k ih =>
              rw [harmonic_succ, Rat.cast_add, ih,
                show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
                  ext m; simp only [mem_Icc, mem_insert]; omega,
                sum_insert (by rw [mem_Icc]; omega)]
              push_cast; rw [one_div, add_comm]
          rw [hhar 40, show Icc (1 : ℕ) 40 = insert 1 (Icc 2 40) by
            ext m; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp)]
          norm_num
        have hhb := (harmonic_eulerMascheroni_bounds (N := 40) (by decide)).2
        have hlog405 : Real.log ((40 : ℝ) + 1 / 2) = 4 * Real.log 3 - Real.log 2 := by
          rw [show (40 : ℝ) + 1 / 2 = (3 : ℝ) ^ (4 : ℕ) / 2 by norm_num,
            Real.log_div (by norm_num) (by norm_num), Real.log_pow]; norm_num
        rw [Nat.cast_ofNat, hlog405] at hhb
        rw [heq]; linarith [log_three_tight.2, h2l, eulerMascheroni_bounds.2]
      linarith)
  -- Tail w ≥ 2_500_000 gives exp(-3/100) < M(w) < exp(3/100), so M(w) < 1.032 and 4 M(w) > 3.85
  have hM_tail {w : ℝ} (hw : 2500000 ≤ w) :
      385 / 100 < 4 * mertensM w ∧ mertensM w < 1032 / 1000 := by
    have hlogw : (14731 : ℝ) / 1000 < Real.log w :=
      lt_of_lt_of_le hlog25.1 (Real.log_le_log (by norm_num) hw)
    have herr : (44 / 100 : ℝ) / Real.log w < 3 / 100 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hlogM : Real.log (mertensM w) =
        Real.log (mertensD w * Real.log w) + Real.eulerMascheroniConstant := by
      unfold mertensM
      rw [mul_assoc, Real.log_mul (Real.exp_pos _).ne'
        (mul_pos (mertensD_pos w) (by linarith)).ne', Real.log_exp, add_comm]
    have habs : |Real.log (mertensM w)| < 3 / 100 := by
      rw [hlogM]; exact lt_of_le_of_lt (ht0.2 w hw) herr
    have hMw_pos : 0 < mertensM w := by
      unfold mertensM; exact mul_pos (mul_pos (Real.exp_pos _) (mertensD_pos w)) (by linarith)
    rw [abs_lt] at habs
    have hlo : Real.exp (-(3 / 100 : ℝ)) < mertensM w := by
      rw [← Real.exp_log hMw_pos]; exact Real.exp_lt_exp.mpr habs.1
    have hhi : mertensM w < Real.exp (3 / 100 : ℝ) := by
      rw [← Real.exp_log hMw_pos]; exact Real.exp_lt_exp.mpr habs.2
    have he_lo : (97 / 100 : ℝ) ≤ Real.exp (-(3 / 100 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(3 / 100 : ℝ))]
    have he_hi : Real.exp (3 / 100 : ℝ) ≤ 10309 / 10000 := by
      have := exp_le_sum_add_two (r := 3 / 100) (by norm_num) (by norm_num) 1
      rw [sum_range_succ, sum_range_one] at this
      simp only [Nat.factorial] at this; norm_num at this; linarith
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hsmA, hsmB, hsmC⟩ := checkSieveMertens_sound hSM
  refine ⟨ht0.1, ht0.2, ht1.1, ht1.2, ht2.1, ht2.2, hexp36, ?_, ?_, ?_⟩
  · intro p hp hp3
    by_cases hlt : p < 2500000
    · exact hsmA p hp hp3 hlt
    · exact (hM_tail (by exact_mod_cast (show 2500000 ≤ p by omega))).2
  · intro w hw
    by_cases hlt : w < 2500000
    · exact hsmB w hw hlt
    · exact (hM_tail (by linarith)).1
  · intro z hz
    by_cases hle : z ≤ 61
    · exact hsmC z hz hle
    · have : (385 / 100 : ℝ) < 4 * mertensM (z : ℝ) := by
        have hw : (61 : ℝ) < (z : ℝ) := by exact_mod_cast (show 61 < z by omega)
        by_cases hlt : (z : ℝ) < 2500000
        · exact hsmB (z : ℝ) hw hlt
        · exact (hM_tail (by linarith)).1
      linarith

/-- Convenience corollary of the Mertens ratio inequality: if
`|log((D(x) log x) / (D(y) log y))| ≤ E₃ / log y` on `X₁ ≤ y ≤ x`, then
`D(y) / D(x) ≤ exp(E₃ / log y) * (log x / log y)` and
`exp(-E₃ / log y) * (log x / log y) ≤ D(y) / D(x)`. -/
lemma mertensD_ratio_bounds {y x E₃ : ℝ} (hy : 1 < y) (hyx : y ≤ x)
    (hr : |Real.log ((mertensD x * Real.log x) / (mertensD y * Real.log y))| ≤ E₃ / Real.log y) :
    Real.exp (-E₃ / Real.log y) * (Real.log x / Real.log y) ≤ mertensD y / mertensD x ∧
    mertensD y / mertensD x ≤ Real.exp (E₃ / Real.log y) * (Real.log x / Real.log y) := by
  have hly : 0 < Real.log y := Real.log_pos hy
  have hlx : 0 < Real.log x := lt_of_lt_of_le hly (Real.log_le_log (by linarith) hyx)
  have hDy : 0 < mertensD y := mertensD_pos y
  have hDx : 0 < mertensD x := mertensD_pos x
  have hinv : Real.log ((mertensD y * Real.log y) / (mertensD x * Real.log x)) =
      -Real.log ((mertensD x * Real.log x) / (mertensD y * Real.log y)) := by
    rw [← Real.log_inv, inv_div]
  have h1 := abs_le.mp hr
  have hlo : Real.exp (-(E₃ / Real.log y)) ≤
      (mertensD y * Real.log y) / (mertensD x * Real.log x) := by
    rw [← Real.exp_log (div_pos (mul_pos hDy hly) (mul_pos hDx hlx)), hinv]
    exact Real.exp_le_exp.mpr (by linarith [h1.2])
  have hhi : (mertensD y * Real.log y) / (mertensD x * Real.log x) ≤
      Real.exp (E₃ / Real.log y) := by
    rw [← Real.exp_log (div_pos (mul_pos hDy hly) (mul_pos hDx hlx)), hinv]
    exact Real.exp_le_exp.mpr (by linarith [h1.1])
  have halg : (mertensD y * Real.log y) / (mertensD x * Real.log x) * (Real.log x / Real.log y) =
      mertensD y / mertensD x := by field_simp
  rw [neg_div]
  exact ⟨(mul_le_mul_of_nonneg_right hlo (by positivity)).trans_eq halg,
    halg ▸ mul_le_mul_of_nonneg_right hhi (by positivity)⟩

end Erdos542

end
