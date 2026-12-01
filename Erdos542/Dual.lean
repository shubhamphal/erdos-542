module

public import Erdos542.Cert
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient

/-!
# Erdős Problem 542 — Layer 1 (Part I): Exact Enclosures, LCM-Free Dual, and Mod-210 Tail Drive

This module belongs to **Layer 1** (pure Mathlib, zero `sorry`, zero `native_decide`, zero custom
axioms) and formalizes:

* `Erdos542.IsLcmFree`: the exact Formal Conjectures definition (`542.lean:44–45`).
* **Section 0 (Lemma 0.1)**: positive-term Taylor enclosures for `log((1 + u)/(1 - u))` and `exp r`,
  soundness of the integer primitives `Cert.ceilDiv`, `Cert.intFloorDiv`, `Cert.intCeilDiv`,
  `Cert.logStepLo`, `Cert.logStepHi`, `Cert.exp7Lo`, `Cert.exp7Hi`, the sharpened Euler–Mascheroni
  harmonic bracket `1 / (12 * (2N^2 + 2N + 1)) < H(N) - log(N + 1/2) - γ < 1 / (24 * N * (N + 1))`,
  and exact rational enclosures of `log 2` (to `2⁻⁴⁰`), `log 3`, `log 4`, `log 5`, `log 6`,
  `log 10`, `log 2_500_000`, `R₁ = log 500_000_000`, `γ`, `e^γ`, and `e^{-γ}`.
* **Section 1 (Lemmas 1.1–1.2 & Proposition 1.3)**: harmonic sum in an arithmetic progression and
  the general divisibility-chain weighted dual inequality for LCM-free sets.
* **Section 2 (Theorem 2.1 & Lemma 2.2)**: the mod-210 six-bin (`K = 4`, `c₄ = 31/2048`) tail-drive
  reduction with two-step exponent `β(t) = 117/100` (`t ≤ 290`) and `13/10` (`t ≥ 291`), together
  with submultiplicativity and integral envelopes for the step weights `y_ℓ`.
-/

@[expose] public section

open Finset

namespace Erdos542

/-- A subset `A ⊆ {1, …, n}` is LCM-free if `lcm(a, b) > n` for all distinct `a, b ∈ A`
(matching `FormalConjectures/ErdosProblems/542.lean:44–45` byte-for-byte). -/
def IsLcmFree (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ (A : Set ℕ).Pairwise fun a b ↦ n < Nat.lcm a b

/-! ### Section 0: Exact Rounding Primitives and Transcendental Enclosures (Lemma 0.1) -/

lemma nat_div_le_real (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
    exact_mod_cast Nat.div_mul_le_self a b

lemma real_le_ceilDiv (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (Cert.ceilDiv a b : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  unfold Cert.ceilDiv
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
  have hnat : a ≤ (a + b - 1) / b * b := by rw [mul_comm]; omega
  exact_mod_cast hnat

lemma intFloorDiv_le_real (a : ℤ) {b : ℕ} (hb : 0 < b) :
    (Cert.intFloorDiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  unfold Cert.intFloorDiv
  have hb' : (0 : ℤ) < (b : ℤ) := Nat.cast_pos.mpr hb
  have hdiv : (b : ℤ) * a.fdiv (b : ℤ) + a.fmod (b : ℤ) = a := Int.mul_fdiv_add_fmod a (b : ℤ)
  have hmod : 0 ≤ a.fmod (b : ℤ) := Int.fmod_nonneg_of_pos a hb'
  have hint : a.fdiv (b : ℤ) * (b : ℤ) ≤ a := by linarith
  exact_mod_cast hint

lemma real_le_intCeilDiv (a : ℤ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (Cert.intCeilDiv a b : ℝ) := by
  unfold Cert.intCeilDiv
  have h := intFloorDiv_le_real (-a) hb
  unfold Cert.intFloorDiv at h
  push_cast at h ⊢
  linarith [show -(a : ℝ) / (b : ℝ) = -((a : ℝ) / (b : ℝ)) by ring]

/-- **Lemma 0.1(1)**: positive-term Taylor bracket for `log((1 + u) / (1 - u))` on `[0, 1)`. -/
lemma atanh_series_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (m : ℕ) :
    let S := 2 * ∑ t ∈ range (m + 1), u ^ (2 * t + 1) / (2 * (t : ℝ) + 1)
    S ≤ Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤ S + 2 * u ^ (2 * m + 3) / ((2 * (m : ℝ) + 3) * (1 - u ^ 2)) := by
  intro S
  have habs : |u| < 1 := by rw [abs_of_nonneg hu0]; exact hu1
  have h1u_pos : 0 < 1 - u := by linarith
  have h1pu_pos : 0 < 1 + u := by linarith
  have h1u2_pos : 0 < 1 - u ^ 2 := by nlinarith
  let f : ℕ → ℝ := fun k ↦ 2 * (1 / (2 * (k : ℝ) + 1)) * u ^ (2 * k + 1)
  have hf_nn (k : ℕ) : 0 ≤ f k := by positivity
  have hsum : HasSum f (Real.log ((1 + u) / (1 - u))) := by
    rw [Real.log_div h1pu_pos.ne' h1u_pos.ne']
    exact Real.hasSum_log_sub_log_of_abs_lt_one habs
  have hS_eq : ∑ k ∈ range (m + 1), f k = S := by
    simp only [S, f, mul_sum]
    refine sum_congr rfl fun k _ ↦ by ring
  refine ⟨?_, ?_⟩
  · rw [← hS_eq]
    exact hsum.summable.sum_le_tsum (range (m + 1)) (fun k _ ↦ hf_nn k) |>
      fun h ↦ h.trans_eq hsum.tsum_eq
  · have hshift : HasSum (fun j ↦ f (j + (m + 1)))
        (Real.log ((1 + u) / (1 - u)) - S) := by
      rw [← hS_eq]
      exact (hasSum_nat_add_iff' (m + 1)).mpr hsum
    have hu2_lt : u ^ 2 < 1 := by nlinarith
    have hgeom : HasSum (fun j : ℕ ↦ (2 * u ^ (2 * m + 3) / (2 * (m : ℝ) + 3)) * (u ^ 2) ^ j)
        (2 * u ^ (2 * m + 3) / ((2 * (m : ℝ) + 3) * (1 - u ^ 2))) := by
      have hg := (hasSum_geometric_of_lt_one (sq_nonneg u) hu2_lt).mul_left
        (2 * u ^ (2 * m + 3) / (2 * (m : ℝ) + 3))
      have heq : 2 * u ^ (2 * m + 3) / (2 * (m : ℝ) + 3) * (1 - u ^ 2)⁻¹ =
          2 * u ^ (2 * m + 3) / ((2 * (m : ℝ) + 3) * (1 - u ^ 2)) := by
        rw [div_mul_eq_div_div, ← div_eq_mul_inv]
      rwa [heq] at hg
    have hdom (j : ℕ) : f (j + (m + 1)) ≤
        (2 * u ^ (2 * m + 3) / (2 * (m : ℝ) + 3)) * (u ^ 2) ^ j := by
      have hpow : u ^ (2 * (j + (m + 1)) + 1) = u ^ (2 * m + 3) * (u ^ 2) ^ j := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have hden : (2 * (m : ℝ) + 3) ≤ 2 * ((j + (m + 1) : ℕ) : ℝ) + 1 := by push_cast; linarith
      have hinv : 1 / (2 * ((j + (m + 1) : ℕ) : ℝ) + 1) ≤ 1 / (2 * (m : ℝ) + 3) :=
        one_div_le_one_div_of_le (by positivity) hden
      dsimp only [f]
      rw [hpow]
      calc
        2 * (1 / (2 * ((j + (m + 1) : ℕ) : ℝ) + 1)) * (u ^ (2 * m + 3) * (u ^ 2) ^ j)
          ≤ 2 * (1 / (2 * (m : ℝ) + 3)) * (u ^ (2 * m + 3) * (u ^ 2) ^ j) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by norm_num))
              (by positivity)
        _ = 2 * u ^ (2 * m + 3) / (2 * (m : ℝ) + 3) * (u ^ 2) ^ j := by ring
    have hle : Real.log ((1 + u) / (1 - u)) - S ≤
        2 * u ^ (2 * m + 3) / ((2 * (m : ℝ) + 3) * (1 - u ^ 2)) := by
      rw [← hshift.tsum_eq, ← hgeom.tsum_eq]
      exact hshift.summable.tsum_le_tsum hdom hgeom.summable
    linarith

/-- Specialization of `atanh_series_bounds` to `u = 1 / (2q + 1)` giving `(1 + u)/(1 - u) = (q+1)/q`
(equation (0.2)). -/
lemma log_succ_div_bounds {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    let z : ℕ := 2 * q + 1
    let S : ℝ := ∑ t ∈ range (m + 1), 2 / (((2 * t + 1) * z ^ (2 * t + 1) : ℕ) : ℝ)
    S ≤ Real.log (((q + 1 : ℕ) : ℝ) / (q : ℝ)) ∧
    Real.log (((q + 1 : ℕ) : ℝ) / (q : ℝ)) ≤
      S + 2 / (((2 * m + 3) * z ^ (2 * m + 1) * (z ^ 2 - 1) : ℕ) : ℝ) := by
  intro z S
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hu0 : (0 : ℝ) ≤ 1 / (z : ℝ) := by positivity
  have hu1 : (1 : ℝ) / (z : ℝ) < 1 := by
    rw [div_lt_one hz_pos]; exact_mod_cast (show 1 < z by omega)
  obtain ⟨hlo, hhi⟩ := atanh_series_bounds hu0 hu1 m
  have hrat : (1 + 1 / (z : ℝ)) / (1 - 1 / (z : ℝ)) = ((q + 1 : ℕ) : ℝ) / (q : ℝ) := by
    have hz_eq : (z : ℝ) = 2 * (q : ℝ) + 1 := by simp [z]
    have h1 : (z : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    rw [hz_eq]; push_cast; ring
  have hS : 2 * ∑ t ∈ range (m + 1), (1 / (z : ℝ)) ^ (2 * t + 1) / (2 * (t : ℝ) + 1) = S := by
    simp only [S, mul_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [one_div_pow]; push_cast; field_simp
  have hrem : 2 * (1 / (z : ℝ)) ^ (2 * m + 3) /
      ((2 * (m : ℝ) + 3) * (1 - (1 / (z : ℝ)) ^ 2)) =
      2 / (((2 * m + 3) * z ^ (2 * m + 1) * (z ^ 2 - 1) : ℕ) : ℝ) := by
    have hz2 : 1 ≤ z ^ 2 := by dsimp only [z]; nlinarith
    rw [one_div_pow, one_div_pow]
    have hcast : (((2 * m + 3) * z ^ (2 * m + 1) * (z ^ 2 - 1) : ℕ) : ℝ) =
        (2 * (m : ℝ) + 3) * (z : ℝ) ^ (2 * m + 1) * ((z : ℝ) ^ 2 - 1) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hz2]; push_cast; ring
    rw [hcast]
    have hz2_pos : (0 : ℝ) < (z : ℝ) ^ 2 - 1 := by
      have : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 3 ≤ z by omega)
      nlinarith
    have hpow_eq : (z : ℝ) ^ (2 * m + 3) = (z : ℝ) ^ (2 * m + 1) * (z : ℝ) ^ 2 := by
      rw [← pow_add]
    field_simp
    rw [hpow_eq]; ring
  rw [hrat, hS] at hlo hhi
  rw [hrem] at hhi
  exact ⟨hlo, hhi⟩

private lemma logStepLoLoop_le (num z : ℕ) :
    ∀ rem idx acc : ℕ,
      (Cert.logStepLoLoop num (z * z) rem idx (z ^ (2 * idx + 1)) acc : ℝ) ≤
        (acc : ℝ) + ∑ j ∈ range (rem + 1),
          (num : ℝ) / (((2 * (idx + j) + 1) * z ^ (2 * (idx + j) + 1) : ℕ) : ℝ)
  | 0, idx, acc => by
    simp only [Cert.logStepLoLoop, Nat.zero_add, range_one, sum_singleton, add_zero, Nat.cast_add]
    linarith [nat_div_le_real num ((2 * idx + 1) * z ^ (2 * idx + 1))]
  | rem + 1, idx, acc => by
    simp only [Cert.logStepLoLoop]
    have hzp : z ^ (2 * idx + 1) * (z * z) = z ^ (2 * (idx + 1) + 1) := by
      rw [← sq, ← pow_add]; ring_nf
    rw [hzp]
    have ih := logStepLoLoop_le num z rem (idx + 1)
      (acc + num / ((2 * idx + 1) * z ^ (2 * idx + 1)))
    have hsplit : ∑ j ∈ range (rem + 1 + 1),
          (num : ℝ) / (((2 * (idx + j) + 1) * z ^ (2 * (idx + j) + 1) : ℕ) : ℝ) =
        (num : ℝ) / (((2 * idx + 1) * z ^ (2 * idx + 1) : ℕ) : ℝ) +
        ∑ j ∈ range (rem + 1),
          (num : ℝ) / (((2 * (idx + 1 + j) + 1) * z ^ (2 * (idx + 1 + j) + 1) : ℕ) : ℝ) := by
      rw [sum_range_succ', add_zero, add_comm]
      congr 1; refine sum_congr rfl fun j _ ↦ by congr 4; all_goals omega
    have hstep := nat_div_le_real num ((2 * idx + 1) * z ^ (2 * idx + 1))
    rw [Nat.cast_add] at ih
    linarith

/-- Soundness of `Cert.logStepLo`: `logStepLo q S ≤ S * log((q + 1) / q)` for all `q ≥ 1`. -/
lemma logStepLo_le {q : ℕ} (hq : 1 ≤ q) (S : ℕ) :
    (Cert.logStepLo q S : ℝ) ≤ (S : ℝ) * Real.log (((q + 1 : ℕ) : ℝ) / (q : ℝ)) := by
  unfold Cert.logStepLo
  set z := 2 * q + 1
  set m := Cert.tmaxOf q
  have h1 := logStepLoLoop_le (2 * S) z m 0 0
  simp only [Nat.mul_zero, zero_add, pow_one, Nat.cast_zero] at h1
  have h2 := (log_succ_div_bounds hq m).1
  have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg S)
  rw [mul_sum] at hmul
  have heq : ∑ j ∈ range (m + 1),
        ((2 * S : ℕ) : ℝ) / (((2 * j + 1) * z ^ (2 * j + 1) : ℕ) : ℝ) =
      ∑ j ∈ range (m + 1),
        (S : ℝ) * (2 / (((2 * j + 1) * z ^ (2 * j + 1) : ℕ) : ℝ)) :=
    sum_congr rfl fun j _ ↦ by push_cast; ring
  exact h1.trans (heq.trans_le hmul)

private lemma le_logStepHiLoop (num : ℕ) {z : ℕ} (hz : 3 ≤ z) :
    ∀ rem idx acc : ℕ,
      (acc : ℝ) +
        (∑ j ∈ range (rem + 1),
          (num : ℝ) / (((2 * (idx + j) + 1) * z ^ (2 * (idx + j) + 1) : ℕ) : ℝ)) +
        (num : ℝ) /
          (((2 * (idx + rem) + 3) * z ^ (2 * (idx + rem) + 1) * (z ^ 2 - 1) : ℕ) : ℝ) ≤
        (Cert.logStepHiLoop num (z * z) rem idx (z ^ (2 * idx + 1)) acc : ℝ)
  | 0, idx, acc => by
    simp only [Cert.logStepHiLoop, Nat.zero_add, range_one, sum_singleton, add_zero, Nat.cast_add,
      ← sq]
    have hd1 : 0 < (2 * idx + 1) * z ^ (2 * idx + 1) :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hz2 : 0 < z ^ 2 - 1 := by
      have : 9 ≤ z ^ 2 := by nlinarith
      omega
    have hd2 : 0 < (2 * idx + 3) * z ^ (2 * idx + 1) * (z ^ 2 - 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hz2
    linarith [real_le_ceilDiv num hd1, real_le_ceilDiv num hd2]
  | rem + 1, idx, acc => by
    simp only [Cert.logStepHiLoop]
    have hzp : z ^ (2 * idx + 1) * (z * z) = z ^ (2 * (idx + 1) + 1) := by
      rw [← sq, ← pow_add]; ring_nf
    rw [hzp]
    have hd1 : 0 < (2 * idx + 1) * z ^ (2 * idx + 1) :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have ih := le_logStepHiLoop num hz rem (idx + 1)
      (acc + Cert.ceilDiv num ((2 * idx + 1) * z ^ (2 * idx + 1)))
    have hsplit : ∑ j ∈ range (rem + 1 + 1),
          (num : ℝ) / (((2 * (idx + j) + 1) * z ^ (2 * (idx + j) + 1) : ℕ) : ℝ) =
        (num : ℝ) / (((2 * idx + 1) * z ^ (2 * idx + 1) : ℕ) : ℝ) +
        ∑ j ∈ range (rem + 1),
          (num : ℝ) / (((2 * (idx + 1 + j) + 1) * z ^ (2 * (idx + 1 + j) + 1) : ℕ) : ℝ) := by
      rw [sum_range_succ', add_zero, add_comm]
      congr 1; refine sum_congr rfl fun j _ ↦ by congr 4; all_goals omega
    have hidx : idx + (rem + 1) = idx + 1 + rem := by omega
    rw [hsplit, hidx]; rw [Nat.cast_add] at ih
    linarith [ih, real_le_ceilDiv num hd1]

/-- Soundness of `Cert.logStepHi`: `S * log((q + 1) / q) ≤ logStepHi q S` for all `q ≥ 1`. -/
lemma le_logStepHi {q : ℕ} (hq : 1 ≤ q) (S : ℕ) :
    (S : ℝ) * Real.log (((q + 1 : ℕ) : ℝ) / (q : ℝ)) ≤ (Cert.logStepHi q S : ℝ) := by
  unfold Cert.logStepHi
  set z := 2 * q + 1
  set m := Cert.tmaxOf q
  have hz : 3 ≤ z := by omega
  have h1 := le_logStepHiLoop (2 * S) hz m 0 0
  simp only [Nat.mul_zero, zero_add, pow_one, Nat.cast_zero] at h1
  have h2 := (log_succ_div_bounds hq m).2
  have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg S)
  rw [mul_add, mul_sum] at hmul
  refine hmul.trans (le_trans ?_ h1)
  have heq1 : ∑ j ∈ range (m + 1),
        (S : ℝ) * (2 / (((2 * j + 1) * z ^ (2 * j + 1) : ℕ) : ℝ)) =
      ∑ j ∈ range (m + 1),
        ((2 * S : ℕ) : ℝ) / (((2 * j + 1) * z ^ (2 * j + 1) : ℕ) : ℝ) :=
    sum_congr rfl fun j _ ↦ by push_cast; ring
  have heq2 : (S : ℝ) * (2 / (((2 * m + 3) * z ^ (2 * m + 1) * (z ^ 2 - 1) : ℕ) : ℝ)) =
      ((2 * S : ℕ) : ℝ) / (((2 * m + 3) * z ^ (2 * m + 1) * (z ^ 2 - 1) : ℕ) : ℝ) := by
    push_cast; ring
  rw [heq1, heq2]

/-- **Lemma 0.1(2a)**: `∑_{k=0}^m r^k / k! ≤ exp r` for every `r ≥ 0` and `m : ℕ`. -/
lemma sum_le_exp_of_nonneg {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    ∑ k ∈ range (m + 1), r ^ k / (Nat.factorial k : ℝ) ≤ Real.exp r :=
  Real.sum_le_exp_of_nonneg hr (m + 1)

/-- **Lemma 0.1(2b)**: `exp r ≤ ∑_{k=0}^m r^k / k! + 2 * r^(m+1) / (m+1)!` for `0 ≤ r ≤ 1`. -/
lemma exp_le_sum_add_two {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (m : ℕ) :
    Real.exp r ≤ ∑ k ∈ range (m + 1), r ^ k / (Nat.factorial k : ℝ) +
      2 * (r ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by
  have h1 := Real.exp_bound' hr hr1 (show 0 < m + 1 by omega)
  have h2 : ((m + 1 : ℕ) + 1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  have hfac : 0 ≤ r ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by positivity
  have h3 : r ^ (m + 1) * ((m + 1 : ℕ) + 1) / ((Nat.factorial (m + 1) : ℝ) * (m + 1 : ℕ)) ≤
      2 * (r ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by
    have : r ^ (m + 1) * ((m + 1 : ℕ) + 1) / ((Nat.factorial (m + 1) : ℝ) * (m + 1 : ℕ)) =
        (((m + 1 : ℕ) + 1 : ℝ) / (m + 1 : ℕ)) * (r ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by
      ring
    rw [this]; exact mul_le_mul_of_nonneg_right h2 hfac
  linarith

private lemma exp7LoLoop_le (r : ℕ) {S : ℕ} (hS : 0 < S) :
    ∀ rem k term acc : ℕ,
      (term : ℝ) ≤ (S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ) →
      1 ≤ k →
      (Cert.exp7LoLoop r S rem k term acc : ℝ) ≤
        (acc : ℝ) + ∑ j ∈ range rem,
          (S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ (k + j) / (Nat.factorial (k + j) : ℝ)
  | 0, _, _, acc, _, _ => by simp [Cert.exp7LoLoop]
  | rem + 1, k, term, acc, hterm, hk => by
    simp only [Cert.exp7LoLoop]
    set term' := (term * r) / (S * k)
    have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have ht' : (term' : ℝ) ≤ (S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ k / (Nat.factorial k : ℝ) := by
      have hd := nat_div_le_real (term * r) (S * k)
      push_cast at hd
      have hstep : (term : ℝ) * (r : ℝ) / ((S : ℝ) * (k : ℝ)) ≤
          ((S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)) *
            ((r : ℝ) / ((S : ℝ) * (k : ℝ))) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hterm (by positivity)
      have hfac_eq : k = (k - 1) + 1 := by omega
      have halg : ((S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)) *
            ((r : ℝ) / ((S : ℝ) * (k : ℝ))) =
          (S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ k / (Nat.factorial k : ℝ) := by
        conv_rhs => rw [hfac_eq, pow_succ, Nat.factorial_succ, Nat.cast_mul, ← hfac_eq]
        field_simp
      exact hd.trans (hstep.trans_eq halg)
    have ih := exp7LoLoop_le r hS rem (k + 1) term' (acc + term') (by simpa using ht') (by omega)
    have hsplit : ∑ j ∈ range (rem + 1),
          (S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ (k + j) / (Nat.factorial (k + j) : ℝ) =
        (S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ k / (Nat.factorial k : ℝ) +
        ∑ j ∈ range rem,
          (S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ (k + 1 + j) / (Nat.factorial (k + 1 + j) : ℝ) := by
      rw [sum_range_succ', add_zero, add_comm]
      congr 1; refine sum_congr rfl fun j _ ↦ by congr 3 <;> omega
    rw [hsplit]; push_cast at ih; linarith

/-- Soundness of `Cert.exp7Lo`: `exp7Lo r S ≤ S * exp(r / S)` for all `S ≥ 1`. -/
lemma exp7Lo_le (r : ℕ) {S : ℕ} (hS : 0 < S) :
    (Cert.exp7Lo r S : ℝ) ≤ (S : ℝ) * Real.exp ((r : ℝ) / (S : ℝ)) := by
  unfold Cert.exp7Lo
  have h1 := exp7LoLoop_le r hS 7 1 S S (by simp) le_rfl
  have h2 := mul_le_mul_of_nonneg_left
    (sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (r : ℝ) / S by positivity) 7) (Nat.cast_nonneg S)
  rw [mul_sum, sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
    add_comm] at h2
  have heq : (S : ℝ) + ∑ j ∈ range 7,
        (S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ (1 + j) / (Nat.factorial (1 + j) : ℝ) =
      (S : ℝ) + ∑ k ∈ range 7,
        (S : ℝ) * (((r : ℝ) / (S : ℝ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by
    congr 1; refine sum_congr rfl fun j _ ↦ by rw [add_comm 1 j, mul_div_assoc]
  exact h1.trans (heq.trans_le h2)

private lemma le_exp7HiLoop (r : ℕ) {S : ℕ} (hS : 0 < S) :
    ∀ rem k term acc : ℕ,
      (S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ) ≤ (term : ℝ) →
      1 ≤ k → k + rem = 8 →
      (acc : ℝ) +
        (∑ j ∈ range rem,
          (S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ (k + j) / (Nat.factorial (k + j) : ℝ)) +
        2 * ((S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ 8 / (Nat.factorial 8 : ℝ)) ≤
        (Cert.exp7HiLoop r S rem k term acc : ℝ)
  | 0, k, term, acc, hterm, _, hkr => by
    have hk8 : k = 8 := by omega
    subst hk8
    simp only [Cert.exp7HiLoop, range_zero, sum_empty, add_zero, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    have hd := real_le_ceilDiv (term * r) (Nat.mul_pos hS (by decide : 0 < 8))
    push_cast at hd
    have hstep : (S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ 8 / (Nat.factorial 8 : ℝ) ≤
        (term : ℝ) * (r : ℝ) / ((S : ℝ) * 8) := by
      have halg : (S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ 8 / (Nat.factorial 8 : ℝ) =
          ((S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ 7 / (Nat.factorial 7 : ℝ)) *
            ((r : ℝ) / ((S : ℝ) * 8)) := by
        rw [show (8 : ℕ) = 7 + 1 from rfl, pow_succ, Nat.factorial_succ, Nat.cast_mul]
        push_cast; field_simp
      rw [halg]
      have hnn_r : (0 : ℝ) ≤ (r : ℝ) / ((S : ℝ) * 8) :=
        div_nonneg (Nat.cast_nonneg r) (mul_nonneg (Nat.cast_nonneg S) (by norm_num))
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right hterm hnn_r
    linarith
  | rem + 1, k, term, acc, hterm, hk, hkr => by
    simp only [Cert.exp7HiLoop]
    set term' := Cert.ceilDiv (term * r) (S * k)
    have ht' : (S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ k / (Nat.factorial k : ℝ) ≤ (term' : ℝ) := by
      have hd := real_le_ceilDiv (term * r) (Nat.mul_pos hS hk)
      push_cast at hd
      have hfac_eq : k = (k - 1) + 1 := by omega
      have halg : (S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ k / (Nat.factorial k : ℝ) =
          ((S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)) *
            ((r : ℝ) / ((S : ℝ) * (k : ℝ))) := by
        conv_lhs => rw [hfac_eq, pow_succ, Nat.factorial_succ, Nat.cast_mul, ← hfac_eq]
        field_simp
      rw [halg]
      exact (mul_le_mul_of_nonneg_right hterm (by positivity)).trans
        (by rw [← mul_div_assoc]; exact hd)
    have ih := le_exp7HiLoop r hS rem (k + 1) term' (acc + term')
      (by simpa using ht') (by omega) (by omega)
    have hsplit : ∑ j ∈ range (rem + 1),
          (S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ (k + j) / (Nat.factorial (k + j) : ℝ) =
        (S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ k / (Nat.factorial k : ℝ) +
        ∑ j ∈ range rem,
          (S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ (k + 1 + j) / (Nat.factorial (k + 1 + j) : ℝ) := by
      rw [sum_range_succ', add_zero, add_comm]
      congr 1; refine sum_congr rfl fun j _ ↦ by congr 3 <;> omega
    rw [hsplit]; push_cast at ih; linarith

/-- Soundness of `Cert.exp7Hi`: `S * exp(r / S) ≤ exp7Hi r S` for `S ≥ 1` and `4 * r ≤ 3 * S`. -/
lemma le_exp7Hi {r S : ℕ} (hS : 0 < S) (hr : 4 * r ≤ 3 * S) :
    (S : ℝ) * Real.exp ((r : ℝ) / (S : ℝ)) ≤ (Cert.exp7Hi r S : ℝ) := by
  unfold Cert.exp7Hi
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hr_le : (r : ℝ) / (S : ℝ) ≤ 3 / 4 := by
    rw [div_le_div_iff₀ hS_pos (by norm_num)]
    have : (4 : ℝ) * r ≤ 3 * S := by exact_mod_cast hr
    linarith
  have h1 := le_exp7HiLoop r hS 7 1 S S (by simp) le_rfl rfl
  have h2 := mul_le_mul_of_nonneg_left
    (exp_le_sum_add_two (show (0 : ℝ) ≤ (r : ℝ) / S by positivity) (by linarith) 7)
    (Nat.cast_nonneg S)
  rw [mul_add, mul_sum, sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    mul_one] at h2
  refine h2.trans (le_trans ?_ h1)
  have heq : ∑ k ∈ range 7,
        (S : ℝ) * (((r : ℝ) / (S : ℝ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) =
      ∑ j ∈ range 7,
        (S : ℝ) * ((r : ℝ) / (S : ℝ)) ^ (1 + j) / (Nat.factorial (1 + j) : ℝ) :=
    sum_congr rfl fun j _ ↦ by rw [add_comm j 1, mul_div_assoc]
  rw [heq]; linarith

/-- **Lemma 0.1(3)** (with sharpened positive lower bound): for every integer `N ≥ 1`,
`1 / (12 * (2N² + 2N + 1)) < H(N) - log(N + 1/2) - γ < 1 / (24 * N * (N + 1))`. -/
lemma harmonic_eulerMascheroni_bounds {N : ℕ} (hN : 1 ≤ N) :
    1 / (12 * (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1)) <
      (harmonic N : ℝ) - Real.log ((N : ℝ) + 1 / 2) - Real.eulerMascheroniConstant ∧
    (harmonic N : ℝ) - Real.log ((N : ℝ) + 1 / 2) - Real.eulerMascheroniConstant <
      1 / (24 * (N : ℝ) * ((N : ℝ) + 1)) := by
  let δ : ℕ → ℝ := fun n ↦ (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2)
  let lo : ℕ → ℝ := fun n ↦ 1 / (12 * (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1))
  let hi : ℕ → ℝ := fun n ↦ 1 / (24 * (n : ℝ) * ((n : ℝ) + 1))
  have hstep (m : ℕ) (hm : 1 ≤ m) :
      lo m - lo (m + 1) < δ m - δ (m + 1) ∧ δ m - δ (m + 1) < hi m - hi (m + 1) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    let u : ℝ := 1 / (2 * ((m : ℝ) + 1))
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hdiff : δ m - δ (m + 1) =
        Real.log ((1 + u) / (1 - u)) - 1 / ((m : ℝ) + 1) := by
      simp only [δ, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add,
        Nat.cast_one]
      have hrat : (1 + u) / (1 - u) = ((m : ℝ) + 1 + 1 / 2) / ((m : ℝ) + 1 / 2) := by
        have h1u : 1 - u ≠ 0 := by linarith
        rw [div_eq_div_iff h1u (by positivity)]
        dsimp only [u]; field_simp; ring
      rw [hrat, Real.log_div (by positivity) (by positivity)]; ring
    obtain ⟨hat_lo, hat_hi⟩ := atanh_series_bounds hu0 hu1 1
    have hS1 : 2 * ∑ t ∈ range 2, u ^ (2 * t + 1) / (2 * (t : ℝ) + 1) =
        1 / ((m : ℝ) + 1) + 1 / (12 * ((m : ℝ) + 1) ^ 3) := by
      rw [sum_range_succ, sum_range_one]; dsimp only [u]; push_cast; field_simp; ring
    rw [hS1] at hat_lo hat_hi
    refine ⟨?_, ?_⟩
    · have hlo_diff : lo m - lo (m + 1) < 1 / (12 * ((m : ℝ) + 1) ^ 3) := by
        have h1 : 0 < 2 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 1 := by positivity
        have h2 : 0 < 2 * ((m : ℝ) + 1) ^ 2 + 2 * ((m : ℝ) + 1) + 1 := by positivity
        have heq : lo m - lo (m + 1) = ((m : ℝ) + 1) / (12 * (((m : ℝ) + 1) ^ 4 + 1 / 4)) := by
          simp only [lo, Nat.cast_add, Nat.cast_one]; field_simp; ring
        rw [heq, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ((m : ℝ) + 1)]
      linarith
    · have hat_sub : Real.log ((1 + u) / (1 - u)) - 1 / ((m : ℝ) + 1) <
          1 / (12 * (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
        set t : ℝ := (m : ℝ) + 1
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have ht : 2 ≤ t := by linarith
        have ht_pos : 0 < t := by linarith
        have h4t : 0 < 4 * t ^ 2 - 1 := by nlinarith
        have hu_eq : u = 1 / (2 * t) := rfl
        have h1u_eq : 1 - u ^ 2 = (4 * t ^ 2 - 1) / (4 * t ^ 2) := by
          rw [hu_eq]; field_simp; ring
        have h1 : 1 / (12 * t ^ 3) +
            2 * u ^ 5 / ((2 * (1 : ℝ) + 3) * (1 - u ^ 2)) =
            (10 * t ^ 2 - 1) / (30 * t ^ 3 * (4 * t ^ 2 - 1)) := by
          have h4t_ne : 4 * t ^ 2 - 1 ≠ 0 := h4t.ne'
          have hsub : 2 * u ^ 5 / ((2 * (1 : ℝ) + 3) * (1 - u ^ 2)) =
              1 / (20 * t ^ 3 * (4 * t ^ 2 - 1)) := by
            rw [h1u_eq, hu_eq, mul_div_assoc', div_div_eq_mul_div]; field_simp; ring
          rw [hsub, one_div_add_one_div (by positivity) (by positivity),
            div_eq_div_iff (by positivity) (by positivity)]
          ring
        have h2 : (10 * t ^ 2 - 1) / (30 * t ^ 3 * (4 * t ^ 2 - 1)) <
            1 / (12 * (m : ℝ) * t * ((m : ℝ) + 2)) := by
          have hd1 : 0 < 30 * t ^ 3 * (4 * t ^ 2 - 1) := mul_pos (by positivity) h4t
          have hd2 : 0 < 12 * (m : ℝ) * t * ((m : ℝ) + 2) := by positivity
          rw [div_lt_div_iff₀ hd1 hd2]
          have hmt : (m : ℝ) = t - 1 := by linarith
          have hm2 : (m : ℝ) + 2 = t + 1 := by linarith
          nlinarith [sq_nonneg (t - 2), sq_nonneg t]
        linarith
      have hhi_eq : hi m - hi (m + 1) = 1 / (12 * (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
        simp only [hi, Nat.cast_add, Nat.cast_one]; field_simp; ring
      linarith
  have hδ_lim : Filter.Tendsto δ Filter.atTop (nhds Real.eulerMascheroniConstant) := by
    have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1 / 2) - Real.log (n : ℝ))
        Filter.atTop (nhds 0) :=
      (Real.tendsto_log_comp_add_sub_log (1 / 2 : ℝ)).comp tendsto_natCast_atTop_atTop
    have hsub := Real.tendsto_harmonic_sub_log.sub hlog
    rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ by dsimp only [δ, Function.comp_apply]; ring
  have hlo_zero : Filter.Tendsto (fun k : ℕ ↦ lo (N + 2 + k)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun k ↦ by dsimp only [lo]; positivity)
      (fun k ↦ show lo (N + 2 + k) ≤ 1 / ((k : ℝ) + 1) by
        dsimp only [lo]
        refine one_div_le_one_div_of_le (by positivity) ?_
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) k])
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hhi_zero : Filter.Tendsto (fun k : ℕ ↦ hi (N + 2 + k)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun k ↦ by dsimp only [hi]; positivity)
      (fun k ↦ show hi (N + 2 + k) ≤ 1 / ((k : ℝ) + 1) by
        dsimp only [hi]
        refine one_div_le_one_div_of_le (by positivity) ?_
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) k])
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨hl1, hr1⟩ := hstep N hN
  have hδ_tail : Filter.Tendsto (fun k : ℕ ↦ δ (N + 1) - δ (N + 2 + k))
      Filter.atTop (nhds (δ (N + 1) - Real.eulerMascheroniConstant)) := by
    have hsh : Filter.Tendsto (fun k : ℕ ↦ δ (N + 2 + k))
        Filter.atTop (nhds Real.eulerMascheroniConstant) :=
      (hδ_lim.comp (Filter.tendsto_add_atTop_nat (N + 2))).congr
        fun k ↦ by dsimp only [Function.comp_apply]; congr 1; omega
    exact tendsto_const_nhds.sub hsh
  have hge1 : lo (N + 1) ≤ δ (N + 1) - Real.eulerMascheroniConstant := by
    have hlim1 : Filter.Tendsto (fun k : ℕ ↦ lo (N + 1) - lo (N + 2 + k))
        Filter.atTop (nhds (lo (N + 1))) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := lo (N + 1))).sub hlo_zero
    refine le_of_tendsto_of_tendsto hlim1 hδ_tail (Filter.Eventually.of_forall fun k ↦ ?_)
    induction k with
    | zero => simpa only [Nat.add_zero] using (hstep (N + 1) (by omega)).1.le
    | succ i ihi =>
      dsimp only at ihi ⊢
      rw [show N + 2 + (i + 1) = N + 2 + i + 1 by omega]
      linarith [(hstep (N + 2 + i) (by omega)).1]
  have hle1 : δ (N + 1) - Real.eulerMascheroniConstant ≤ hi (N + 1) := by
    have hlim2 : Filter.Tendsto (fun k : ℕ ↦ hi (N + 1) - hi (N + 2 + k))
        Filter.atTop (nhds (hi (N + 1))) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := hi (N + 1))).sub hhi_zero
    refine le_of_tendsto_of_tendsto hδ_tail hlim2 (Filter.Eventually.of_forall fun k ↦ ?_)
    induction k with
    | zero => simpa only [Nat.add_zero] using (hstep (N + 1) (by omega)).2.le
    | succ i ihi =>
      dsimp only at ihi ⊢
      rw [show N + 2 + (i + 1) = N + 2 + i + 1 by omega]
      linarith [(hstep (N + 2 + i) (by omega)).2]
  exact ⟨by linarith, by linarith⟩

/-- Computable rational lower bound on `log((1 + u) / (1 - u))` for `0 ≤ u < 1`. -/
def ratAtanhLo (u : ℚ) (m : ℕ) : ℚ :=
  2 * ∑ t ∈ range (m + 1), u ^ (2 * t + 1) / (2 * (t : ℚ) + 1)

/-- Computable rational upper bound on `log((1 + u) / (1 - u))` for `0 ≤ u < 1`. -/
def ratAtanhHi (u : ℚ) (m : ℕ) : ℚ :=
  ratAtanhLo u m + 2 * u ^ (2 * m + 3) / ((2 * (m : ℚ) + 3) * (1 - u ^ 2))

lemma ratAtanh_bounds {u : ℚ} (hu0 : 0 ≤ u) (hu1 : u < 1) (m : ℕ) :
    (ratAtanhLo u m : ℝ) ≤ Real.log ((1 + (u : ℝ)) / (1 - (u : ℝ))) ∧
    Real.log ((1 + (u : ℝ)) / (1 - (u : ℝ))) ≤ (ratAtanhHi u m : ℝ) := by
  obtain ⟨hl, hr⟩ := atanh_series_bounds (u := (u : ℝ)) (by exact_mod_cast hu0)
    (by exact_mod_cast hu1) m
  refine ⟨le_trans (by unfold ratAtanhLo; push_cast; rfl) hl,
    hr.trans (by unfold ratAtanhHi ratAtanhLo; push_cast; rfl)⟩

/-- Computable rational lower bound on `exp r` for `r ≥ 0`. -/
def ratExpLo (r : ℚ) (m : ℕ) : ℚ :=
  ∑ k ∈ range (m + 1), r ^ k / (Nat.factorial k : ℚ)

/-- Computable rational upper bound on `exp r` for `0 ≤ r ≤ 1`. -/
def ratExpHi (r : ℚ) (m : ℕ) : ℚ :=
  ratExpLo r m + 2 * (r ^ (m + 1) / (Nat.factorial (m + 1) : ℚ))

lemma ratExp_bounds {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (m : ℕ) :
    (ratExpLo r m : ℝ) ≤ Real.exp (r : ℝ) ∧ Real.exp (r : ℝ) ≤ (ratExpHi r m : ℝ) := by
  have hr0' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
  have hr1' : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
  refine ⟨le_trans (by unfold ratExpLo; push_cast; rfl) (sum_le_exp_of_nonneg hr0' m),
    (exp_le_sum_add_two hr0' hr1' m).trans (by unfold ratExpHi ratExpLo; push_cast; rfl)⟩

/-- Tight `2⁻⁴⁰` rational enclosure of `log 2` via `2 = (4/3)² * (9/8)` (equation (0.4)). -/
lemma log_two_tight :
    (762123384785 : ℝ) / (2 : ℝ) ^ 40 < Real.log 2 ∧
    Real.log 2 < (762123384787 : ℝ) / (2 : ℝ) ^ 40 := by
  obtain ⟨h7l, h7h⟩ := ratAtanh_bounds (u := 1 / 7) (by norm_num) (by norm_num) 7
  obtain ⟨h17l, h17h⟩ := ratAtanh_bounds (u := 1 / 17) (by norm_num) (by norm_num) 5
  have h43 : (1 + ((1 / 7 : ℚ) : ℝ)) / (1 - ((1 / 7 : ℚ) : ℝ)) = 4 / 3 := by norm_num
  have h98 : (1 + ((1 / 17 : ℚ) : ℝ)) / (1 - ((1 / 17 : ℚ) : ℝ)) = 9 / 8 := by norm_num
  rw [h43] at h7l h7h; rw [h98] at h17l h17h
  have hdecomp : Real.log 2 = 2 * Real.log (4 / 3) + Real.log (9 / 8) := by
    rw [show (2 : ℝ) * Real.log (4 / 3) = Real.log ((4 / 3 : ℝ) ^ 2) by
      rw [Real.log_pow]; push_cast; rfl,
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlo : (762123384785 : ℚ) / 2 ^ 40 < 2 * ratAtanhLo (1 / 7) 7 + ratAtanhLo (1 / 17) 5 := by
    unfold ratAtanhLo; norm_num [Finset.sum_range_succ]
  have hhi : 2 * ratAtanhHi (1 / 7) 7 + ratAtanhHi (1 / 17) 5 < (762123384787 : ℚ) / 2 ^ 40 := by
    unfold ratAtanhHi ratAtanhLo; norm_num [Finset.sum_range_succ]
  have hlo' : (762123384785 : ℝ) / 2 ^ 40 <
      2 * (ratAtanhLo (1 / 7) 7 : ℝ) + (ratAtanhLo (1 / 17) 5 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr hlo
  have hhi' : 2 * (ratAtanhHi (1 / 7) 7 : ℝ) + (ratAtanhHi (1 / 17) 5 : ℝ) <
      (762123384787 : ℝ) / 2 ^ 40 := by
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr hhi
  exact ⟨by linarith, by linarith⟩

/-- Rational enclosure of `log 4 = 2 * log 2` (equation (0.4)). -/
lemma log_four_bounds :
    (1386294361 : ℝ) / 1000000000 < Real.log 4 ∧
    Real.log 4 < (1386294362 : ℝ) / 1000000000 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  obtain ⟨hl, hr⟩ := log_two_tight
  exact ⟨by linarith, by linarith⟩

/-- Tight `10⁻⁹` rational enclosure of `log 3` via `3 = (4/3)³ * (9/8)²`. -/
lemma log_three_tight :
    (1098612288 : ℝ) / 1000000000 < Real.log 3 ∧
    Real.log 3 < (1098612289 : ℝ) / 1000000000 := by
  obtain ⟨h7l, h7h⟩ := ratAtanh_bounds (u := 1 / 7) (by norm_num) (by norm_num) 6
  obtain ⟨h17l, h17h⟩ := ratAtanh_bounds (u := 1 / 17) (by norm_num) (by norm_num) 4
  have h43 : (1 + ((1 / 7 : ℚ) : ℝ)) / (1 - ((1 / 7 : ℚ) : ℝ)) = 4 / 3 := by norm_num
  have h98 : (1 + ((1 / 17 : ℚ) : ℝ)) / (1 - ((1 / 17 : ℚ) : ℝ)) = 9 / 8 := by norm_num
  rw [h43] at h7l h7h; rw [h98] at h17l h17h
  have hdecomp : Real.log 3 = 3 * Real.log (4 / 3) + 2 * Real.log (9 / 8) := by
    rw [show (3 : ℝ) * Real.log (4 / 3) = Real.log ((4 / 3 : ℝ) ^ 3) by
          rw [Real.log_pow]; norm_num,
        show (2 : ℝ) * Real.log (9 / 8) = Real.log ((9 / 8 : ℝ) ^ 2) by
          rw [Real.log_pow]; norm_num,
        ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlo : (1098612288 : ℚ) / 1000000000 <
      3 * ratAtanhLo (1 / 7) 6 + 2 * ratAtanhLo (1 / 17) 4 := by
    unfold ratAtanhLo; norm_num [Finset.sum_range_succ]
  have hhi : 3 * ratAtanhHi (1 / 7) 6 + 2 * ratAtanhHi (1 / 17) 4 <
      (1098612289 : ℚ) / 1000000000 := by
    unfold ratAtanhHi ratAtanhLo; norm_num [Finset.sum_range_succ]
  have hlo' : (1098612288 : ℝ) / 1000000000 <
      3 * (ratAtanhLo (1 / 7) 6 : ℝ) + 2 * (ratAtanhLo (1 / 17) 4 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr hlo
  have hhi' : 3 * (ratAtanhHi (1 / 7) 6 : ℝ) + 2 * (ratAtanhHi (1 / 17) 4 : ℝ) <
      (1098612289 : ℝ) / 1000000000 := by
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr hhi
  exact ⟨by linarith, by linarith⟩

/-- Tight `10⁻⁹` rational enclosure of `log 5` via `5 = 4 * (5/4)`. -/
lemma log_five_tight :
    (1609437912 : ℝ) / 1000000000 < Real.log 5 ∧
    Real.log 5 < (1609437913 : ℝ) / 1000000000 := by
  obtain ⟨h9l, h9h⟩ := ratAtanh_bounds (u := 1 / 9) (by norm_num) (by norm_num) 5
  have h54 : (1 + ((1 / 9 : ℚ) : ℝ)) / (1 - ((1 / 9 : ℚ) : ℝ)) = 5 / 4 := by norm_num
  rw [h54] at h9l h9h
  have hdecomp : Real.log 5 = Real.log 4 + Real.log (5 / 4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlo : (223143551 : ℚ) / 1000000000 < ratAtanhLo (1 / 9) 5 := by
    unfold ratAtanhLo; norm_num [Finset.sum_range_succ]
  have hhi : ratAtanhHi (1 / 9) 5 < (2231435514 : ℚ) / 10000000000 := by
    unfold ratAtanhHi ratAtanhLo; norm_num [Finset.sum_range_succ]
  have hlo' : (223143551 : ℝ) / 1000000000 < (ratAtanhLo (1 / 9) 5 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hlo
  have hhi' : (ratAtanhHi (1 / 9) 5 : ℝ) < (2231435514 : ℝ) / 10000000000 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hhi
  obtain ⟨h2l, h2h⟩ := log_two_tight
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  exact ⟨by linarith, by linarith⟩

/-- Tight `10⁻⁸` rational enclosure of `log 10 = log 2 + log 5`. -/
lemma log_ten_tight :
    (2302585092 : ℝ) / 1000000000 < Real.log 10 ∧
    Real.log 10 < (2302585094 : ℝ) / 1000000000 := by
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  obtain ⟨h2l, h2h⟩ := log_two_tight
  obtain ⟨h5l, h5h⟩ := log_five_tight
  exact ⟨by linarith, by linarith⟩

/-- Rational enclosure of `γ` (equation (0.4)) via `harmonic_eulerMascheroni_bounds` at `N = 13`
(where `N + 1/2 = 27 / 2 = 3³ / 2`). -/
lemma eulerMascheroni_bounds :
    (577215 : ℝ) / 1000000 < Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant < (577216 : ℝ) / 1000000 := by
  obtain ⟨hlo, hhi⟩ := harmonic_eulerMascheroni_bounds (N := 13) (by decide)
  have hlog : Real.log ((13 : ℝ) + 1 / 2) = 3 * Real.log 3 - Real.log 2 := by
    rw [show (13 : ℝ) + 1 / 2 = (3 : ℝ) ^ (3 : ℕ) / 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hH13 : (harmonic 13 : ℝ) = (1145993 : ℝ) / 360360 := by
    have hq : harmonic 13 = (1145993 : ℚ) / 360360 := by
      simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    rw [hq]; push_cast; norm_num
  rw [Nat.cast_ofNat, hlog, hH13] at hlo hhi
  obtain ⟨h2l, h2h⟩ := log_two_tight
  obtain ⟨h3l, h3h⟩ := log_three_tight
  exact ⟨by linarith, by linarith⟩

/-- Rational enclosure of `exp γ` (equation (0.4)). -/
lemma exp_eulerMascheroni_bounds :
    (178107 : ℝ) / 100000 < Real.exp Real.eulerMascheroniConstant ∧
    Real.exp Real.eulerMascheroniConstant < (178108 : ℝ) / 100000 := by
  obtain ⟨hgl, hgh⟩ := eulerMascheroni_bounds
  have hl1 : (ratExpLo (577215 / 1000000) 7 : ℝ) < Real.exp Real.eulerMascheroniConstant :=
    lt_of_le_of_lt (ratExp_bounds (by norm_num) (by norm_num) 7).1
      (Real.exp_lt_exp.mpr (by simpa using hgl))
  have hh1 : Real.exp Real.eulerMascheroniConstant < (ratExpHi (577216 / 1000000) 6 : ℝ) :=
    lt_of_lt_of_le (Real.exp_lt_exp.mpr (by simpa using hgh))
      (ratExp_bounds (by norm_num) (by norm_num) 6).2
  have hq1 : (178107 : ℚ) / 100000 < ratExpLo (577215 / 1000000) 7 := by
    unfold ratExpLo; norm_num [Finset.sum_range_succ, Nat.factorial]
  have hq2 : ratExpHi (577216 / 1000000) 6 < (178108 : ℚ) / 100000 := by
    unfold ratExpHi ratExpLo; norm_num [Finset.sum_range_succ, Nat.factorial]
  have hq1' : (178107 : ℝ) / 100000 < (ratExpLo (577215 / 1000000) 7 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hq1
  have hq2' : (ratExpHi (577216 / 1000000) 6 : ℝ) < (178108 : ℝ) / 100000 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hq2
  exact ⟨lt_trans hq1' hl1, lt_trans hh1 hq2'⟩

/-- Rational enclosure of `exp (-γ)` (equation (0.4)). -/
lemma exp_neg_eulerMascheroni_bounds :
    (561457 : ℝ) / 1000000 < Real.exp (-Real.eulerMascheroniConstant) ∧
    Real.exp (-Real.eulerMascheroniConstant) < (561462 : ℝ) / 1000000 := by
  rw [Real.exp_neg]
  obtain ⟨hl, hh⟩ := exp_eulerMascheroni_bounds
  have hpos := Real.exp_pos Real.eulerMascheroniConstant
  refine ⟨?_, ?_⟩
  · rw [lt_inv_comm₀ (by norm_num) hpos]; linarith
  · rw [inv_lt_comm₀ hpos (by norm_num)]; linarith

/-- Tight enclosure of `R₁ = log 500_000_000 = 8 * log 2 + 9 * log 5`. -/
lemma log_P1_bounds :
    (200301186 : ℝ) / 10000000 < Real.log 500000000 ∧
    Real.log 500000000 < (200301187 : ℝ) / 10000000 := by
  have heq : Real.log (500000000 : ℝ) = 8 * Real.log 2 + 9 * Real.log 5 := by
    rw [show (500000000 : ℝ) = (2 : ℝ) ^ (8 : ℕ) * (5 : ℝ) ^ (9 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  obtain ⟨h2l, h2h⟩ := log_two_tight
  obtain ⟨h5l, h5h⟩ := log_five_tight
  exact ⟨by linarith, by linarith⟩

/-! ### Section 1: Divisibility-Chain Dual Inequality for LCM-Free Sets -/

/-- **Lemma 1.1 (Harmonic sum in an arithmetic progression)**:
`∑_{x/(q+1) < m ≤ x/q, m ≡ r (mod M)} 1/m ≤ (1/M) log((q+1)/q) + (q+1)/x`. -/
lemma ap_harmonic_le {x : ℝ} (hx : 0 < x) {M : ℕ} (hM : 1 ≤ M) (r : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ∑ m ∈ (Icc 1 ⌊x / (q : ℝ)⌋₊).filter (fun m : ℕ ↦ x / ((q : ℝ) + 1) < (m : ℝ) ∧ m % M = r % M),
      (1 : ℝ) / (m : ℝ) ≤
      (1 / (M : ℝ)) * Real.log (((q : ℝ) + 1) / (q : ℝ)) + ((q : ℝ) + 1) / x := by
  set L : ℝ := x / ((q : ℝ) + 1)
  set U : ℝ := x / (q : ℝ)
  set S : Finset ℕ := (Icc 1 ⌊U⌋₊).filter (fun m : ℕ ↦ L < (m : ℝ) ∧ m % M = r % M)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hL_pos : 0 < L := by positivity
  have hLU : L < U := div_lt_div_of_pos_left hx hq_pos (by linarith)
  have hlog_pos : 0 < Real.log (((q : ℝ) + 1) / (q : ℝ)) :=
    Real.log_pos (by rw [one_lt_div hq_pos]; linarith)
  rcases S.eq_empty_or_nonempty with hempty | hne
  · rw [hempty, sum_empty]; positivity
  · let m₁ : ℕ := S.min' hne
    let mₜ : ℕ := S.max' hne
    have hm₁_mem : m₁ ∈ S := min'_mem S hne
    have hmₜ_mem : mₜ ∈ S := max'_mem S hne
    have hm₁_L : L < (m₁ : ℝ) := (mem_filter.mp hm₁_mem).2.1
    have hmₜ_U : (mₜ : ℝ) ≤ U :=
      (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp (mem_filter.mp hmₜ_mem).1).2
    have hm₁_pos : 0 < (m₁ : ℝ) := lt_trans hL_pos hm₁_L
    have hm₁_first : (1 : ℝ) / (m₁ : ℝ) ≤ ((q : ℝ) + 1) / x := by
      have : (1 : ℝ) / (m₁ : ℝ) ≤ 1 / L := one_div_le_one_div_of_le hL_pos hm₁_L.le
      simpa only [L, one_div_div] using this
    rw [← add_sum_erase S _ hm₁_mem]
    have hstep_int : ∀ k : ℕ, 1 ≤ k →
        (1 : ℝ) / ((m₁ : ℝ) + (k : ℝ) * (M : ℝ)) ≤
          (1 / (M : ℝ)) * (Real.log ((m₁ : ℝ) + (k : ℝ) * (M : ℝ)) -
            Real.log ((m₁ : ℝ) + ((k - 1 : ℕ) : ℝ) * (M : ℝ))) := by
      intro k hk
      set a : ℝ := (m₁ : ℝ) + ((k - 1 : ℕ) : ℝ) * (M : ℝ)
      set b : ℝ := (m₁ : ℝ) + (k : ℝ) * (M : ℝ)
      have ha_pos : 0 < a := by positivity
      have hb_pos : 0 < b := by positivity
      have hba : b - a = (M : ℝ) := by
        simp only [a, b, Nat.cast_sub hk]; ring
      have h1 : (M : ℝ) / b ≤ Real.log (b / a) := by
        have hsub := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
        rw [Real.log_div ha_pos.ne' hb_pos.ne'] at hsub
        rw [Real.log_div hb_pos.ne' ha_pos.ne']
        have : 1 - a / b = (M : ℝ) / b := by field_simp; linarith
        linarith
      rw [Real.log_div hb_pos.ne' ha_pos.ne'] at h1
      rw [one_div_mul_eq_div, le_div_iff₀ hM_pos]
      have : (1 : ℝ) / b * (M : ℝ) = (M : ℝ) / b := one_div_mul_eq_div b (M : ℝ)
      linarith
    let K : ℕ := (mₜ - m₁) / M
    have hsub_erase : S.erase m₁ ⊆ (Icc 1 K).image (fun k ↦ m₁ + k * M) := by
      intro m hm
      obtain ⟨hne1, hmS⟩ := mem_erase.mp hm
      have hgt : m₁ < m := lt_of_le_of_ne (min'_le S m hmS) hne1.symm
      have hle : m ≤ mₜ := le_max' S m hmS
      have hmod : m % M = m₁ % M :=
        (mem_filter.mp hmS).2.2.trans (mem_filter.mp hm₁_mem).2.2.symm
      have hdvd : M ∣ m - m₁ := by
        have h1 := Nat.div_add_mod m M
        have h2 := Nat.div_add_mod m₁ M
        refine ⟨m / M - m₁ / M, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      obtain ⟨k, hk_eq⟩ := hdvd
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hp
        · simp at hk_eq; omega
        · exact hp
      have hkK : k ≤ K := by
        have : k * M ≤ mₜ - m₁ := by rw [mul_comm, ← hk_eq]; omega
        exact (Nat.le_div_iff_mul_le hM).mpr this
      exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk1, hkK⟩, by rw [mul_comm]; omega⟩
    have hinj : Function.Injective (fun k : ℕ ↦ m₁ + k * M) := fun k₁ k₂ h ↦
      Nat.eq_of_mul_eq_mul_right hM (Nat.add_left_cancel h)
    have htele : ∀ n : ℕ, ∑ k ∈ Icc 1 n,
        (Real.log ((m₁ : ℝ) + (k : ℝ) * (M : ℝ)) -
          Real.log ((m₁ : ℝ) + ((k - 1 : ℕ) : ℝ) * (M : ℝ))) =
        Real.log ((m₁ : ℝ) + (n : ℝ) * (M : ℝ)) - Real.log (m₁ : ℝ) := by
      intro n; induction n with
      | zero => simp
      | succ j ih =>
        have hsp : Icc 1 (j + 1) = insert (j + 1) (Icc 1 j) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [hsp, sum_insert (by simp), ih, Nat.add_sub_cancel]; push_cast; ring
    have htail : ∑ m ∈ S.erase m₁, (1 : ℝ) / (m : ℝ) ≤
        (1 / (M : ℝ)) * Real.log (((q : ℝ) + 1) / (q : ℝ)) := by
      calc
        ∑ m ∈ S.erase m₁, (1 : ℝ) / (m : ℝ)
          ≤ ∑ m ∈ (Icc 1 K).image (fun k ↦ m₁ + k * M), (1 : ℝ) / (m : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hsub_erase fun _ _ _ ↦ by positivity
        _ = ∑ k ∈ Icc 1 K, (1 : ℝ) / ((m₁ : ℝ) + (k : ℝ) * (M : ℝ)) := by
            rw [sum_image fun a _ b _ h ↦ hinj h]
            refine sum_congr rfl fun k _ ↦ by push_cast; rfl
        _ ≤ ∑ k ∈ Icc 1 K, (1 / (M : ℝ)) *
              (Real.log ((m₁ : ℝ) + (k : ℝ) * (M : ℝ)) -
                Real.log ((m₁ : ℝ) + ((k - 1 : ℕ) : ℝ) * (M : ℝ))) :=
            sum_le_sum fun k hk ↦ hstep_int k (mem_Icc.mp hk).1
        _ = (1 / (M : ℝ)) * (Real.log ((m₁ : ℝ) + (K : ℝ) * (M : ℝ)) - Real.log (m₁ : ℝ)) := by
            rw [← mul_sum, htele K]
        _ ≤ (1 / (M : ℝ)) * (Real.log U - Real.log L) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have htop : (m₁ : ℝ) + (K : ℝ) * (M : ℝ) ≤ (mₜ : ℝ) := by
              have hle_m : m₁ ≤ mₜ := min'_le S mₜ hmₜ_mem
              have hnat : m₁ + K * M ≤ mₜ := by
                have := Nat.div_mul_le_self (mₜ - m₁) M
                dsimp only [K]; omega
              exact_mod_cast hnat
            have hl1 : Real.log ((m₁ : ℝ) + (K : ℝ) * (M : ℝ)) ≤ Real.log U :=
              Real.log_le_log (by positivity) (htop.trans hmₜ_U)
            have hl2 : Real.log L ≤ Real.log (m₁ : ℝ) := Real.log_le_log hL_pos hm₁_L.le
            linarith
        _ = (1 / (M : ℝ)) * Real.log (((q : ℝ) + 1) / (q : ℝ)) := by
            congr 1
            rw [← Real.log_div (lt_trans hL_pos hLU).ne' hL_pos.ne']
            congr 1; simp only [L, U]; field_simp
    linarith

/-- Divisibility-chain level `β_L(m) = max {k ∈ {0..L} : gcd(m, piC_k) = 1}` (for `piC_0 = 1`). -/
def chainBeta (L : ℕ) (piC : ℕ → ℕ) (m : ℕ) : ℕ :=
  ((Icc 0 L).filter fun k ↦ Nat.Coprime m (piC k)).sup id

lemma chainBeta_spec {L : ℕ} {piC : ℕ → ℕ} (hpiC0 : piC 0 = 1)
    (hdvd : ∀ k < L, piC k ∣ piC (k + 1)) (m : ℕ) :
    chainBeta L piC m ≤ L ∧
    ∀ k ≤ L, k ≤ chainBeta L piC m ↔ Nat.Coprime m (piC k) := by
  have hdvd_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L) : piC i ∣ piC j := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    clear hij
    induction d with
    | zero => exact dvd_rfl
    | succ t ih => exact (ih (by omega)).trans (hdvd (i + t) (by omega))
  set F := (Icc 0 L).filter fun k ↦ Nat.Coprime m (piC k)
  have h0F : 0 ∈ F := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.zero_le L⟩, by simp [hpiC0]⟩
  have hle : F.sup id ≤ L := Finset.sup_le fun k hk ↦ (mem_Icc.mp (mem_filter.mp hk).1).2
  have hmem : F.sup id ∈ F := by
    obtain ⟨b, hb, hsup⟩ := exists_mem_eq_sup F ⟨0, h0F⟩ id
    simpa only [id] using hsup.symm ▸ hb
  have hcop_top : Nat.Coprime m (piC (F.sup id)) := (mem_filter.mp hmem).2
  refine ⟨hle, fun k hk ↦ ⟨fun hkb ↦ ?_, fun hck ↦ le_sup (f := id)
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le k, hk⟩, hck⟩)⟩⟩
  exact hcop_top.coprime_dvd_right (hdvd_le hkb hle)

lemma chainBeta_mul {L : ℕ} {piC : ℕ → ℕ} (hpiC0 : piC 0 = 1)
    (hdvd : ∀ k < L, piC k ∣ piC (k + 1)) (a u : ℕ) :
    chainBeta L piC (a * u) = Nat.min (chainBeta L piC a) (chainBeta L piC u) := by
  obtain ⟨haL, ha⟩ := chainBeta_spec hpiC0 hdvd a
  obtain ⟨huL, hu⟩ := chainBeta_spec hpiC0 hdvd u
  obtain ⟨hauL, hau⟩ := chainBeta_spec hpiC0 hdvd (a * u)
  refine le_antisymm ?_ ?_
  · exact le_min ((ha _ hauL).mpr ((Nat.coprime_mul_iff_left.mp ((hau _ hauL).mp le_rfl)).1))
      ((hu _ hauL).mpr ((Nat.coprime_mul_iff_left.mp ((hau _ hauL).mp le_rfl)).2))
  · have hmL : Nat.min (chainBeta L piC a) (chainBeta L piC u) ≤ L := (min_le_left _ _).trans haL
    exact (hau _ hmL).mpr (Nat.coprime_mul_iff_left.mpr
      ⟨(ha _ hmL).mp (min_le_left _ _), (hu _ hmL).mp (min_le_right _ _)⟩)

lemma chainBeta_mod {L : ℕ} {piC : ℕ → ℕ} (_hpiC0 : piC 0 = 1)
    (hdvd : ∀ k < L, piC k ∣ piC (k + 1)) (m : ℕ) :
    chainBeta L piC m = chainBeta L piC (m % piC L) := by
  have hdvd_L : ∀ {k j : ℕ}, k ≤ j → j ≤ L → piC k ∣ piC j := by
    intro k j hkj hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    clear hkj
    induction d with
    | zero => exact dvd_rfl
    | succ t ih => exact (ih (by omega)).trans (hdvd (k + t) (by omega))
  unfold chainBeta
  congr 1; ext k
  simp only [mem_filter, mem_Icc, and_congr_right_iff]
  rintro ⟨_, hk⟩
  have hmod : m % piC L % piC k = m % piC k := Nat.mod_mod_of_dvd m (hdvd_L hk le_rfl)
  simp only [Nat.Coprime]
  rw [Nat.gcd_comm m (piC k), Nat.gcd_comm (m % piC L) (piC k),
    Nat.gcd_rec (piC k) m, Nat.gcd_rec (piC k) (m % piC L), hmod]

/-- Exact-level density `α_j = (1 / piC_L) * |{r ∈ {1, …, piC_L} : β_L(r) = j}|`. -/
noncomputable def chainAlpha (L : ℕ) (piC : ℕ → ℕ) (j : ℕ) : ℝ :=
  (((Icc 1 (piC L)).filter fun r ↦ chainBeta L piC r = j).card : ℝ) / (piC L : ℝ)

/-- **Proposition 1.3 (Divisibility-chain weighted dual bound for LCM-free sets)**. -/
theorem divisibility_chain_dual {L : ℕ} {piC : ℕ → ℕ} (hpiC0 : piC 0 = 1)
    (hpiC_pos : 1 ≤ piC L) (hdvd : ∀ k < L, piC k ∣ piC (k + 1))
    {B₀ : ℕ} (W : ℕ → ℕ → ℝ)
    (hW_nn : ∀ j ≤ L, ∀ q : ℕ, 0 ≤ W j q)
    (hW_supp : ∀ j ≤ L, ∀ q : ℕ, q < 2 ∨ B₀ < q → W j q = 0)
    (hdual : ∀ k ≤ L, ∀ b : ℕ, 2 ≤ b →
      1 ≤ W k b + ∑ u ∈ Icc 2 (b / 2), W (Nat.min k (chainBeta L piC u)) (b / u) / (u : ℝ))
    {n : ℕ} (hn : 1 ≤ n) {A : Finset ℕ} (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤
      (∑ j ∈ Icc 0 L, chainAlpha L piC j *
        ∑ q ∈ Icc 2 B₀, W j q * Real.log (((q : ℝ) + 1) / (q : ℝ))) +
      ((piC L : ℝ) / (2 * (n : ℝ))) *
        ∑ j ∈ Icc 0 L, chainAlpha L piC j *
          ∑ q ∈ Icc 2 B₀, ((q : ℝ) + 1) * W j q := by
  let M : ℕ := piC L
  let β : ℕ → ℕ := chainBeta L piC
  let ω : ℕ → ℝ := fun m ↦ W (β m) (2 * n / m) / (m : ℝ)
  have hβ_le (m : ℕ) : β m ≤ L := (chainBeta_spec hpiC0 hdvd m).1
  have hω_nn (m : ℕ) : 0 ≤ ω m := div_nonneg (hW_nn (β m) (hβ_le m) _) (Nat.cast_nonneg m)
  -- Step 1: pairwise disjoint multiple sets M(a) ⊆ Icc 1 n
  let multSet (a : ℕ) : Finset ℕ := (Icc 1 (n / a)).image (a * ·)
  have hsub (a : ℕ) (ha : a ∈ A) : multSet a ⊆ Icc 1 n := by
    obtain ⟨ha1, _⟩ := mem_Icc.mp (hA.1 ha)
    intro m hm
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hm
    obtain ⟨hu1, hun⟩ := mem_Icc.mp hu
    exact mem_Icc.mpr ⟨Nat.mul_pos ha1 hu1,
      (Nat.mul_le_mul_left a hun).trans (Nat.mul_div_le n a)⟩
  have hdisj : (A : Set ℕ).PairwiseDisjoint multSet := by
    intro a₁ ha₁ a₂ ha₂ hne
    refine disjoint_left.mpr fun m hm₁ hm₂ ↦ ?_
    have hm_le : m ≤ n := (mem_Icc.mp (hsub a₁ (mem_coe.mp ha₁) hm₁)).2
    have hm_pos : 1 ≤ m := (mem_Icc.mp (hsub a₁ (mem_coe.mp ha₁) hm₁)).1
    obtain ⟨u₁, _, he₁⟩ := mem_image.mp hm₁
    obtain ⟨u₂, _, he₂⟩ := mem_image.mp hm₂
    have hlcm_dvd : Nat.lcm a₁ a₂ ∣ m := Nat.lcm_dvd ⟨u₁, he₁.symm⟩ ⟨u₂, he₂.symm⟩
    have hlcm_le : Nat.lcm a₁ a₂ ≤ n := (Nat.le_of_dvd hm_pos hlcm_dvd).trans hm_le
    exact absurd (hA.2 ha₁ ha₂ hne) (not_lt.mpr hlcm_le)
  -- Step 2: per-element lower bound 1/a ≤ ∑_{m ∈ multSet a} ω m
  have hper_a (a : ℕ) (ha : a ∈ A) : (1 : ℝ) / (a : ℝ) ≤ ∑ m ∈ multSet a, ω m := by
    obtain ⟨ha1, han⟩ := mem_Icc.mp (hA.1 ha)
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
    let b : ℕ := 2 * n / a
    have hb2 : 2 ≤ b := (Nat.le_div_iff_mul_le ha1).mpr (by omega)
    have hb2_le : b / 2 ≤ n / a := by
      rw [Nat.div_div_eq_div_mul]
      have : 2 * n / (a * 2) = n / a := by
        rw [mul_comm a 2]; exact Nat.mul_div_mul_left n a (by decide)
      rw [this]
    let subU : Finset ℕ := Icc 1 (b / 2)
    have himg_sub : subU.image (a * ·) ⊆ multSet a :=
      image_subset_image (Icc_subset_Icc_right hb2_le)
    have hsum_ge : ∑ m ∈ subU.image (a * ·), ω m ≤ ∑ m ∈ multSet a, ω m :=
      sum_le_sum_of_subset_of_nonneg himg_sub fun m _ _ ↦ hω_nn m
    have hsum_eq : ∑ m ∈ subU.image (a * ·), ω m =
        (1 / (a : ℝ)) *
          (W (β a) b + ∑ u ∈ Icc 2 (b / 2), W (Nat.min (β a) (β u)) (b / u) / (u : ℝ)) := by
      rw [sum_image fun u₁ _ u₂ _ h ↦ Nat.eq_of_mul_eq_mul_left ha1 h]
      have hsp : subU = insert 1 (Icc 2 (b / 2)) := by
        ext u; simp only [subU, mem_Icc, mem_insert]; omega
      rw [hsp, sum_insert (by simp), mul_add, mul_sum]
      congr 1
      · simp only [ω, mul_one, b]; ring
      · refine sum_congr rfl fun u _ ↦ ?_
        have hdiv : 2 * n / (a * u) = b / u := (Nat.div_div_eq_div_mul (2 * n) a u).symm
        have hβm : β (a * u) = Nat.min (β a) (β u) := chainBeta_mul hpiC0 hdvd a u
        simp only [ω, hdiv, hβm, Nat.cast_mul]; ring
    have hd := hdual (β a) (hβ_le a) b hb2
    have h1 : (1 : ℝ) / (a : ℝ) ≤ ∑ m ∈ subU.image (a * ·), ω m := by
      rw [hsum_eq]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 1 / a)
    exact h1.trans hsum_ge
  have hA_le : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ ∑ m ∈ Icc 1 n, ω m := by
    calc
      ∑ a ∈ A, (1 : ℝ) / (a : ℝ)
        ≤ ∑ a ∈ A, ∑ m ∈ multSet a, ω m := sum_le_sum hper_a
      _ = ∑ m ∈ A.biUnion multSet, ω m := (sum_biUnion hdisj).symm
      _ ≤ ∑ m ∈ Icc 1 n, ω m :=
          sum_le_sum_of_subset_of_nonneg
            (biUnion_subset.mpr hsub) (fun m _ _ ↦ hω_nn m)
  -- Step 3: group ∑_{m=1}^n ω m by (j, q, r) and apply Lemma 1.1
  let Sqr (q r : ℕ) : Finset ℕ :=
    (Icc 1 ⌊(2 * (n : ℝ)) / (q : ℝ)⌋₊).filter
      fun m ↦ (2 * (n : ℝ)) / ((q : ℝ) + 1) < (m : ℝ) ∧ m % M = r % M
  have hmem_Sqr {m : ℕ} (hm : m ∈ Icc 1 n) (q r : ℕ) (hq : 2 * n / m = q)
      (hr : r ∈ Icc 1 M) (hmod : m % M = r % M) : m ∈ Sqr q r := by
    obtain ⟨hm1, _⟩ := mem_Icc.mp hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hq_pos : 0 < q := by
      have : 2 ≤ 2 * n / m := (Nat.le_div_iff_mul_le hm1).mpr (by omega)
      omega
    have hqm : q * m ≤ 2 * n := hq ▸ Nat.div_mul_le_self (2 * n) m
    have hq1m : 2 * n < (q + 1) * m := by
      rw [← hq]; have := Nat.lt_div_mul_add (a := 2 * n) hm1; linarith
    have hm_fl : m ≤ ⌊(2 * (n : ℝ)) / (q : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ (Nat.cast_pos.mpr hq_pos)]
      have : (m : ℝ) * (q : ℝ) ≤ 2 * (n : ℝ) := by rw [mul_comm]; exact_mod_cast hqm
      exact this
    have hm_gt : (2 * (n : ℝ)) / ((q : ℝ) + 1) < (m : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      have : 2 * (n : ℝ) < ((q : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hq1m
      linarith
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hm_fl⟩, hm_gt, hmod⟩
  have hres_unique (m : ℕ) : ∃! r : ℕ, r ∈ Icc 1 M ∧ m % M = r % M := by
    let r₀ : ℕ := if m % M = 0 then M else m % M
    have hr₀_mem : r₀ ∈ Icc 1 M := by
      dsimp only [r₀]
      split_ifs with h0
      · exact mem_Icc.mpr ⟨hpiC_pos, le_rfl⟩
      · exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, (Nat.mod_lt m hpiC_pos).le⟩
    have hr₀_mod : m % M = r₀ % M := by
      dsimp only [r₀]
      split_ifs with h0
      · rw [h0, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (Nat.mod_lt m hpiC_pos)]
    refine ⟨r₀, ⟨hr₀_mem, hr₀_mod⟩, fun r ⟨hrI, hrm⟩ ↦ ?_⟩
    obtain ⟨hr1, hrM⟩ := mem_Icc.mp hrI
    obtain ⟨hr01, hr0M⟩ := mem_Icc.mp hr₀_mem
    have heq : r % M = r₀ % M := hrm.symm.trans hr₀_mod
    by_cases h1 : r = M <;> by_cases h2 : r₀ = M
    · omega
    · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
    · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
    · rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
  have hβ_res {m r : ℕ} (hrm : m % M = r % M) : β m = β r := by
    dsimp only [β]
    rw [chainBeta_mod hpiC0 hdvd m, chainBeta_mod hpiC0 hdvd r]
    exact congrArg (chainBeta L piC) hrm
  have hgroup : ∑ m ∈ Icc 1 n, ω m ≤
      ∑ j ∈ Icc 0 L, ∑ q ∈ Icc 2 B₀, W j q *
        ∑ r ∈ (Icc 1 M).filter (fun r ↦ β r = j),
          ∑ m ∈ Sqr q r, (1 : ℝ) / (m : ℝ) := by
    have h1 : ∑ m ∈ Icc 1 n, ω m =
        ∑ j ∈ Icc 0 L, ∑ q ∈ Icc 2 B₀, W j q *
          ∑ r ∈ (Icc 1 M).filter (fun r ↦ β r = j),
            ∑ m ∈ (Icc 1 n).filter (fun m ↦ 2 * n / m = q ∧ m % M = r % M),
              (1 : ℝ) / (m : ℝ) := by
      calc
        ∑ m ∈ Icc 1 n, ω m
          = ∑ m ∈ Icc 1 n, ∑ j ∈ Icc 0 L, ∑ q ∈ Icc 2 B₀,
              ∑ r ∈ (Icc 1 M).filter (fun r ↦ β r = j),
                if 2 * n / m = q ∧ m % M = r % M then W j q / (m : ℝ) else 0 := by
            refine sum_congr rfl fun m hm ↦ ?_
            obtain ⟨r₀, ⟨hr₀I, hr₀m⟩, hr₀_uniq⟩ := hres_unique m
            have hβeq : β m = β r₀ := hβ_res hr₀m
            by_cases hqI : 2 * n / m ∈ Icc 2 B₀
            · rw [sum_eq_single_of_mem (β m) (mem_Icc.mpr ⟨Nat.zero_le _, hβ_le m⟩)
                (fun j _ hne ↦ sum_eq_zero fun q _ ↦ sum_eq_zero fun r hr ↦ if_neg fun h ↦
                  hne ((hβ_res h.2).trans (mem_filter.mp hr).2).symm)]
              rw [sum_eq_single_of_mem (2 * n / m) hqI
                (fun q _ hne ↦ sum_eq_zero fun r _ ↦ if_neg fun h ↦ hne h.1.symm)]
              rw [sum_eq_single_of_mem r₀ (mem_filter.mpr ⟨hr₀I, hβeq.symm⟩)
                (fun r hr hne ↦ if_neg fun h ↦ hne (hr₀_uniq r ⟨(mem_filter.mp hr).1, h.2⟩)),
                if_pos ⟨rfl, hr₀m⟩]
            · have hW0 : W (β m) (2 * n / m) = 0 :=
                hW_supp (β m) (hβ_le m) _ (by simp only [mem_Icc, not_and_or, not_le] at hqI; omega)
              simp only [ω, hW0, zero_div]
              symm
              exact sum_eq_zero fun j _ ↦ sum_eq_zero fun q hq ↦ sum_eq_zero fun r _ ↦
                if_neg fun h : 2 * n / m = q ∧ m % M = r % M ↦ hqI (h.1.symm ▸ hq)
        _ = _ := by
            rw [sum_comm]
            refine sum_congr rfl fun j _ ↦ ?_
            rw [sum_comm]
            refine sum_congr rfl fun q _ ↦ ?_
            rw [mul_sum, sum_comm]
            refine sum_congr rfl fun r _ ↦ ?_
            rw [mul_sum, sum_filter]
            refine sum_congr rfl fun m _ ↦ by split_ifs <;> ring
    rw [h1]
    refine sum_le_sum fun j hj ↦ sum_le_sum fun q hq ↦
      mul_le_mul_of_nonneg_left (sum_le_sum fun r hr ↦
        sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ by
            obtain ⟨hmI, hqm, hrm⟩ := mem_filter.mp hm
            exact hmem_Sqr hmI q r hqm (mem_filter.mp hr).1 hrm)
          (fun _ _ _ ↦ by positivity))
        (hW_nn j (mem_Icc.mp hj).2 q)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hpiC_pos
  have hap_bound : ∑ j ∈ Icc 0 L, ∑ q ∈ Icc 2 B₀, W j q *
        ∑ r ∈ (Icc 1 M).filter (fun r ↦ β r = j), ∑ m ∈ Sqr q r, (1 : ℝ) / (m : ℝ) ≤
      (∑ j ∈ Icc 0 L, chainAlpha L piC j *
        ∑ q ∈ Icc 2 B₀, W j q * Real.log (((q : ℝ) + 1) / (q : ℝ))) +
      ((M : ℝ) / (2 * (n : ℝ))) *
        ∑ j ∈ Icc 0 L, chainAlpha L piC j *
          ∑ q ∈ Icc 2 B₀, ((q : ℝ) + 1) * W j q := by
    calc
      _ ≤ ∑ j ∈ Icc 0 L, ∑ q ∈ Icc 2 B₀, W j q *
            ((((Icc 1 M).filter (fun r ↦ β r = j)).card : ℝ) *
              ((1 / (M : ℝ)) * Real.log (((q : ℝ) + 1) / (q : ℝ)) +
                ((q : ℝ) + 1) / (2 * (n : ℝ)))) := by
          refine sum_le_sum fun j hj ↦ sum_le_sum fun q hq ↦
            mul_le_mul_of_nonneg_left ?_ (hW_nn j (mem_Icc.mp hj).2 q)
          have hq1 : 1 ≤ q := le_trans (by decide) (mem_Icc.mp hq).1
          calc
            ∑ r ∈ (Icc 1 M).filter (fun r ↦ β r = j), ∑ m ∈ Sqr q r, (1 : ℝ) / (m : ℝ)
              ≤ ∑ _r ∈ (Icc 1 M).filter (fun r ↦ β r = j),
                  ((1 / (M : ℝ)) * Real.log (((q : ℝ) + 1) / (q : ℝ)) +
                    ((q : ℝ) + 1) / (2 * (n : ℝ))) :=
                sum_le_sum fun r _ ↦ ap_harmonic_le h2n_pos hpiC_pos r hq1
            _ = _ := by rw [sum_const, nsmul_eq_mul]
      _ = _ := by
          simp only [chainAlpha, M, β]
          rw [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun q _ ↦ by field_simp
  exact hA_le.trans (hgroup.trans hap_bound)

/-! ### Section 2: Mod-210 Six-Bin Tail Drive with Two-Step Exponent (Theorem 2.1 & Lemma 2.2) -/

/-- Strict-inequality Mertens product `D(x) = ∏_{p < x} (1 - 1 / p)` for any `x : ℝ`
(note `p < ⌈x⌉₊ ↔ (p : ℝ) < x` for `x > 0`, and `D(x) = 1` for `x ≤ 2`). -/
noncomputable def mertensD (x : ℝ) : ℝ :=
  ∏ p ∈ (range ⌈x⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))

/-- Normalized Mertens product `M(x) = e^γ * D(x) * log x`. -/
noncomputable def mertensM (x : ℝ) : ℝ :=
  Real.exp Real.eulerMascheroniConstant * mertensD x * Real.log x

lemma mem_primes_lt_iff {x : ℝ} {p : ℕ} :
    p ∈ (range ⌈x⌉₊).filter Nat.Prime ↔ p.Prime ∧ (p : ℝ) < x := by
  simp only [mem_filter, mem_range]
  refine ⟨fun ⟨h1, hp⟩ ↦ ⟨hp, Nat.lt_ceil.mp h1⟩, fun ⟨hp, h1⟩ ↦ ⟨Nat.lt_ceil.mpr h1, hp⟩⟩

lemma mertensD_pos (x : ℝ) : 0 < mertensD x :=
  prod_pos fun p hp ↦ by
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
    rw [sub_pos, div_lt_one (by linarith)]; linarith

lemma mertensD_le_one (x : ℝ) : mertensD x ≤ 1 :=
  prod_le_one₀ (fun p hp ↦ by
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith)
    (fun p _ ↦ by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity])

lemma mertensD_anti {x y : ℝ} (hxy : x ≤ y) : mertensD y ≤ mertensD x := by
  unfold mertensD
  have hsub : (range ⌈x⌉₊).filter Nat.Prime ⊆ (range ⌈y⌉₊).filter Nat.Prime :=
    filter_subset_filter _ (range_mono (Nat.ceil_mono hxy))
  have hfac : ∀ p ∈ (range ⌈y⌉₊).filter Nat.Prime,
      0 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := fun p hp ↦ by
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have hle : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]⟩
  rw [← prod_sdiff hsub]
  exact mul_le_of_le_one_left (prod_nonneg fun p hp ↦ (hfac p (hsub hp)).1)
    (prod_le_one₀ (fun p hp ↦ (hfac p (sdiff_subset hp)).1)
      (fun p hp ↦ (hfac p (sdiff_subset hp)).2))

lemma mertensD_eq_one_of_le_two {x : ℝ} (hx : x ≤ 2) : mertensD x = 1 := by
  unfold mertensD
  refine prod_eq_one fun p hp ↦ ?_
  obtain ⟨hpr, hlt⟩ := mem_primes_lt_iff.mp hp
  have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
  linarith

lemma mertensD_prime_succ {p : ℕ} (hp : p.Prime) :
    mertensD ((p + 1 : ℕ) : ℝ) = mertensD (p : ℝ) * (1 - 1 / (p : ℝ)) := by
  unfold mertensD
  rw [Nat.ceil_natCast, Nat.ceil_natCast, range_add_one, filter_insert, if_pos hp,
    prod_insert (by simp), mul_comm]

/-- Smooth-free harmonic window `U_P^{(4)}(x) = ∑_{2 ≤ u ≤ x, x/4 < u, P ≤ u.minFac} 1/u`
(eq. (2.4); note `2 ≤ u` ensures `U_P^{(4)}(b/2) = 0` for `2 ≤ b ≤ 7` and is redundant when
`x ≥ 4`). -/
noncomputable def windowU (P : ℕ) (x : ℝ) : ℝ :=
  ∑ u ∈ (Icc 2 ⌊x⌋₊).filter (fun u : ℕ ↦ x / 4 < (u : ℝ) ∧ P ≤ u.minFac), (1 : ℝ) / (u : ℝ)

lemma windowU_nonneg (P : ℕ) (x : ℝ) : 0 ≤ windowU P x :=
  sum_nonneg fun _ _ ↦ by positivity

lemma windowU_eq_zero_of_lt {P : ℕ} {x : ℝ} (hx : x < (P : ℝ)) : windowU P x = 0 := by
  unfold windowU
  refine sum_eq_zero fun u hu ↦ ?_
  obtain ⟨huI, _, hP⟩ := mem_filter.mp hu
  obtain ⟨hu2, hux⟩ := mem_Icc.mp huI
  have hx_pos : 0 ≤ x := by
    by_contra! hneg; rw [Nat.floor_of_nonpos hneg.le] at hux; omega
  have hmf : u.minFac ≤ u := Nat.minFac_le (by omega)
  have hle : (P : ℝ) ≤ (u : ℝ) := by exact_mod_cast hP.trans hmf
  have hux' : (u : ℝ) ≤ x := (Nat.le_floor_iff hx_pos).mp hux
  linarith

/-- Base dual sum `A_k^base(b) = ∑_{2 ≤ u ≤ b/2} W_{min(k, β_4(u))}(⌊b/u⌋) / u`. -/
noncomputable def baseDualA (W : ℕ → ℕ → ℝ) (k b : ℕ) : ℝ :=
  ∑ u ∈ Icc 2 (b / 2), W (min k (Cert.beta4 u)) (b / u) / (u : ℝ)

/-- Base exact-level density `α_j^base = alphaBaseNum j / 210`. -/
noncomputable def alphaBase (j : ℕ) : ℝ :=
  (Cert.alphaBaseNum j : ℝ) / 210

/-- Base objective `Λ_4 = ∑_{j=0}^4 α_j^base ∑_{q=2}^{B₀} W_j(q) log((q+1)/q)`. -/
noncomputable def baseLambda4 (W : ℕ → ℕ → ℝ) (B₀ : ℕ) : ℝ :=
  ∑ j ∈ range 5, alphaBase j *
    ∑ q ∈ Icc 2 B₀, W j q * Real.log (((q : ℝ) + 1) / (q : ℝ))

/-- Base finite-`n` remainder constant `C_W = ∑_{j=0}^4 α_j^base ∑_{q=2}^{B₀} (q+1) W_j(q)`. -/
noncomputable def baseCW (W : ℕ → ℕ → ℝ) (B₀ : ℕ) : ℝ :=
  ∑ j ∈ range 5, alphaBase j *
    ∑ q ∈ Icc 2 B₀, ((q : ℝ) + 1) * W j q

/-- Tail schedule initial prime threshold `P₁ = 500_000_000`. -/
def tailP1 : ℕ := 500000000

/-- `R₁ = log P₁ = log 500_000_000`. -/
noncomputable def tailR1 : ℝ := Real.log (tailP1 : ℝ)

/-- Geometric log-scale step `h = 1 / 100`. -/
noncomputable def tailH : ℝ := 1 / 100

/-- Six-bin headroom `c₄ = 31 / 2048`. -/
noncomputable def tailC4 : ℝ := 31 / 2048

/-- Log-thresholds `r_ℓ = R₁ * exp((ℓ - 1) * h)` for `ℓ ≥ 1` (eq. (2.1)). -/
noncomputable def tailR (ℓ : ℕ) : ℝ :=
  tailR1 * Real.exp (((ℓ - 1 : ℕ) : ℝ) * tailH)

/-- Integer thresholds `P_ℓ = ⌈exp(r_ℓ)⌉₊` for `ℓ ≥ 1` (eq. (2.1)). -/
noncomputable def tailP (ℓ : ℕ) : ℕ :=
  ⌈Real.exp (tailR ℓ)⌉₊

/-- Two-step exponent `β(t) = 117/100` for `t ≤ 290`, `13/10` for `t ≥ 291` (eq. (2.2)). -/
noncomputable def tailBeta (t : ℕ) : ℝ :=
  if t ≤ 290 then 117 / 100 else 13 / 10

/-- Cumulative exponent `B(m) = h * ∑_{t=1}^m β(t)` for `m ≥ 0` (eq. (2.2)). -/
noncomputable def tailBigB (m : ℕ) : ℝ :=
  tailH * ∑ t ∈ Icc 1 m, tailBeta t

/-- Decay envelope `Z_m = exp(-B(m))` for `m ≥ 0` (eq. (2.2)). -/
noncomputable def tailZ (m : ℕ) : ℝ :=
  Real.exp (-tailBigB m)

/-- Tail step weight `y_ℓ = ε₀ * (Z_{ℓ-1} - Z_ℓ)` (eq. (2.3)). -/
noncomputable def tailY (ε₀ : ℝ) (ℓ : ℕ) : ℝ :=
  ε₀ * (tailZ (ℓ - 1) - tailZ ℓ)

/-- Six-bin decrement `Δ_ℓ = y_ℓ / (D(P_ℓ) * log 4)` (eq. (2.3)). -/
noncomputable def tailDelta (ε₀ : ℝ) (ℓ : ℕ) : ℝ :=
  tailY ε₀ ℓ / (mertensD (tailP ℓ : ℝ) * Real.log 4)

/-- Normalized window excess `g_ℓ(x) = U_{P_ℓ}^{(4)}(x) / (D(P_ℓ) * log 4) - 1` (eq. (2.4)). -/
noncomputable def tailG (ℓ : ℕ) (x : ℝ) : ℝ :=
  windowU (tailP ℓ) x / (mertensD (tailP ℓ : ℝ) * Real.log 4) - 1

/-- Extended primorial `piC_{4+j} = ∏_{p < P_j} p` for `j ≥ 1`. -/
def primorialLt (P : ℕ) : ℕ :=
  ∏ p ∈ (range P).filter Nat.Prime, p

lemma tailP_one : tailP 1 = tailP1 := by
  simp only [tailP, tailR, Nat.sub_self, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one, tailR1,
    Real.exp_log (show (0 : ℝ) < (tailP1 : ℝ) by unfold tailP1; norm_num), Nat.ceil_natCast]

lemma tailR_strictMono {ℓ₁ ℓ₂ : ℕ} (h1 : 1 ≤ ℓ₁) (hlt : ℓ₁ < ℓ₂) :
    tailR ℓ₁ < tailR ℓ₂ := by
  have hR1 : 0 < tailR1 := by unfold tailR1 tailP1; exact Real.log_pos (by norm_num)
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hR1
  unfold tailH
  have hlt' : ℓ₁ - 1 < ℓ₂ - 1 := by omega
  have : ((ℓ₁ - 1 : ℕ) : ℝ) < ((ℓ₂ - 1 : ℕ) : ℝ) := by exact_mod_cast hlt'
  linarith

lemma tailP_strictMono {ℓ₁ ℓ₂ : ℕ} (h1 : 1 ≤ ℓ₁) (hlt : ℓ₁ < ℓ₂) :
    tailP ℓ₁ < tailP ℓ₂ := by
  have hstep : ∀ ℓ ≥ 1, tailP ℓ < tailP (ℓ + 1) := by
    intro ℓ hℓ
    have hR1 : (20 : ℝ) < tailR1 := by
      unfold tailR1 tailP1; push_cast; linarith [log_P1_bounds.1]
    have hrℓ_ge : tailR1 ≤ tailR ℓ := by
      unfold tailR
      exact le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by unfold tailH; positivity))
    have hexp_ge : (500000000 : ℝ) ≤ Real.exp (tailR ℓ) := by
      calc
        (500000000 : ℝ) = Real.exp tailR1 := by
          unfold tailR1 tailP1; push_cast; rw [Real.exp_log (by norm_num)]
        _ ≤ Real.exp (tailR ℓ) := Real.exp_le_exp.mpr hrℓ_ge
    have hr_succ : tailR (ℓ + 1) = tailR ℓ * Real.exp tailH := by
      simp only [tailR, Nat.add_sub_cancel]
      have : (ℓ : ℝ) * tailH = ((ℓ - 1 : ℕ) : ℝ) * tailH + tailH := by
        rw [Nat.cast_sub hℓ]; ring
      rw [this, Real.exp_add, mul_assoc]
    have heh : 1 + tailH ≤ Real.exp tailH := by linarith [Real.add_one_le_exp tailH]
    have hr_diff : tailR ℓ + 1 / 5 ≤ tailR (ℓ + 1) := by
      rw [hr_succ]
      have h1 : tailR ℓ * (1 + tailH) ≤ tailR ℓ * Real.exp tailH :=
        mul_le_mul_of_nonneg_left heh (by linarith)
      have h2 : tailR ℓ + 1 / 5 ≤ tailR ℓ * (1 + tailH) := by unfold tailH; linarith
      linarith
    have he15 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5 : ℝ) := by linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
    have hexp_gap : Real.exp (tailR ℓ) + 1 < Real.exp (tailR (ℓ + 1)) := by
      have h1 : Real.exp (tailR ℓ + 1 / 5) ≤ Real.exp (tailR (ℓ + 1)) :=
        Real.exp_le_exp.mpr hr_diff
      rw [Real.exp_add] at h1
      have h2 : Real.exp (tailR ℓ) * (6 / 5) ≤ Real.exp (tailR ℓ) * Real.exp (1 / 5) :=
        mul_le_mul_of_nonneg_left he15 (by positivity)
      linarith
    have hceil_lt : (tailP ℓ : ℝ) < Real.exp (tailR ℓ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hle_ceil : Real.exp (tailR (ℓ + 1)) ≤ (tailP (ℓ + 1) : ℝ) := Nat.le_ceil _
    exact_mod_cast lt_of_lt_of_le (lt_trans hceil_lt hexp_gap) hle_ceil
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  clear hlt
  induction d with
  | zero => exact hstep ℓ₁ h1
  | succ k ih => exact lt_trans ih (hstep (ℓ₁ + 1 + k) (by omega))

lemma tailP_ge_self (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : ℓ ≤ tailP ℓ := by
  induction ℓ with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [tailP_one]; unfold tailP1; decide
    · have h1 := ih hk
      have h2 := tailP_strictMono hk (show k < k + 1 by omega)
      omega

/-- Largest level `L(b) = max {ℓ ≥ 1 : P_ℓ ≤ b / 2}` for `b ≥ 2 P₁`. -/
noncomputable def tailL (b : ℕ) : ℕ :=
  open scoped Classical in
  ((Icc 1 (b / 2)).filter fun ℓ ↦ tailP ℓ ≤ b / 2).sup id

lemma tailL_spec {b : ℕ} (hb : 2 * tailP1 ≤ b) :
    1 ≤ tailL b ∧ tailP (tailL b) ≤ b / 2 ∧ b / 2 < tailP (tailL b + 1) := by
  classical
  set F := (Icc 1 (b / 2)).filter fun ℓ ↦ tailP ℓ ≤ b / 2
  have h1F : 1 ∈ F := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by omega, by unfold tailP1 at hb; omega⟩, by rw [tailP_one]; omega⟩
  have h1le : 1 ≤ F.sup id := le_sup (f := id) h1F
  obtain ⟨m, hm, hsup⟩ := exists_mem_eq_sup F ⟨1, h1F⟩ id
  have hmem : tailL b ∈ F := by simpa only [tailL, F, id] using hsup.symm ▸ hm
  have hPle : tailP (tailL b) ≤ b / 2 := (mem_filter.mp hmem).2
  have hPlt : b / 2 < tailP (tailL b + 1) := by
    by_contra! hle
    have hself : tailL b + 1 ≤ b / 2 := (tailP_ge_self _ (by omega)).trans hle
    have hin : tailL b + 1 ∈ F := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hself⟩, hle⟩
    have : tailL b + 1 ≤ tailL b := le_sup (f := id) hin
    omega
  exact ⟨h1le, hPle, hPlt⟩

lemma tailZ_pos (m : ℕ) : 0 < tailZ m := Real.exp_pos _

lemma tailBigB_succ (m : ℕ) : tailBigB (m + 1) = tailBigB m + tailH * tailBeta (m + 1) := by
  unfold tailBigB
  have hsp : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
    ext t; simp only [mem_Icc, mem_insert]; omega
  rw [hsp, sum_insert (by simp), mul_add, add_comm]

lemma tailZ_anti : Antitone tailZ := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  unfold tailZ
  refine Real.exp_le_exp.mpr ?_
  rw [tailBigB_succ]
  have hb : 0 < tailBeta (m + 1) := by unfold tailBeta; split_ifs <;> norm_num
  have hh : 0 < tailH := by unfold tailH; norm_num
  linarith [mul_pos hh hb]

lemma tailZ_zero : tailZ 0 = 1 := by simp [tailZ, tailBigB]

lemma tailY_pos {ε₀ : ℝ} (hε : 0 < ε₀) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 0 < tailY ε₀ ℓ := by
  refine mul_pos hε (sub_pos.mpr ?_)
  unfold tailZ
  refine Real.exp_lt_exp.mpr ?_
  have : ℓ = (ℓ - 1) + 1 := by omega
  conv_lhs => rw [this, tailBigB_succ]
  have hb : 0 < tailBeta ℓ := by unfold tailBeta; split_ifs <;> norm_num
  have hh : 0 < tailH := by unfold tailH; norm_num
  rw [← this]; linarith [mul_pos hh hb]

lemma tailDelta_pos {ε₀ : ℝ} (hε : 0 < ε₀) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 0 < tailDelta ε₀ ℓ :=
  div_pos (tailY_pos hε hℓ) (mul_pos (mertensD_pos _) (Real.log_pos (by norm_num)))

private lemma sum_tailY (ε₀ : ℝ) (N : ℕ) :
    ∑ ℓ ∈ Icc 1 N, tailY ε₀ ℓ = ε₀ * (1 - tailZ N) := by
  induction N with
  | zero => simp [tailZ_zero]
  | succ k ih =>
    have hsp : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext ℓ; simp only [mem_Icc, mem_insert]; omega
    rw [hsp, sum_insert (by simp), ih, tailY, Nat.add_sub_cancel]; ring

private lemma primorialLt_pos (P : ℕ) : 1 ≤ primorialLt P :=
  Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun _ hp ↦ (mem_filter.mp hp).2.ne_zero)

private lemma primorialLt_dvd {P Q : ℕ} (h : P ≤ Q) : primorialLt P ∣ primorialLt Q :=
  prod_dvd_prod_of_subset _ _ _ (filter_subset_filter _ (range_mono h))

private lemma coprime_primorialLt_iff {u P : ℕ} (hu : 2 ≤ u) :
    Nat.Coprime u (primorialLt P) ↔ P ≤ u.minFac := by
  constructor
  · intro hcop
    by_contra! hlt
    have hpr : u.minFac.Prime := Nat.minFac_prime (by omega)
    have hd1 : u.minFac ∣ u := Nat.minFac_dvd u
    have hd2 : u.minFac ∣ primorialLt P :=
      dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hlt, hpr⟩)
    exact hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
  · intro hge
    refine Nat.coprime_of_dvd' fun p hp hpu hpP ↦ ?_
    have h1 : P ≤ p := hge.trans (Nat.minFac_le_of_dvd hp.two_le hpu)
    have hmem : ∃ q ∈ (range P).filter Nat.Prime, p ∣ q := by
      have : ∀ S : Finset ℕ, p ∣ ∏ q ∈ S, q → ∃ q ∈ S, p ∣ q := by
        intro S; induction S using Finset.induction_on with
        | empty => intro hd; exact (hp.not_dvd_one hd).elim
        | @insert a s has ih =>
          intro hd; rw [prod_insert has] at hd
          rcases hp.dvd_mul.mp hd with h | h
          · exact ⟨a, mem_insert_self a s, h⟩
          · obtain ⟨q, hq, hqp⟩ := ih h
            exact ⟨q, mem_insert_of_mem hq, hqp⟩
      exact this _ hpP
    obtain ⟨q, hq, hpq⟩ := hmem
    obtain ⟨hqP, hqpr⟩ := mem_filter.mp hq
    have heq := (hqpr.dvd_iff_eq hp.ne_one).mp hpq
    have := mem_range.mp hqP; omega

private lemma card_coprime_eq_totient {M : ℕ} (hM : 1 ≤ M) :
    ((Icc 1 M).filter (fun r ↦ Nat.Coprime r M)).card = Nat.totient M := by
  have h1 : Nat.totient M = ((range M).filter (Nat.Coprime M)).card := rfl
  rw [h1]
  rcases eq_or_lt_of_le hM with rfl | hM2
  · decide
  · have heq : (Icc 1 M).filter (fun r ↦ Nat.Coprime r M) =
        (range M).filter (Nat.Coprime M) := by
      ext r; simp only [mem_filter, mem_Icc, mem_range, Nat.coprime_comm]
      refine ⟨fun ⟨⟨hr1, hrM⟩, hc⟩ ↦ ⟨?_, hc⟩, fun ⟨hrM, hc⟩ ↦ ⟨⟨?_, hrM.le⟩, hc⟩⟩
      · by_contra! h; have hr : r = M := by omega
        subst hr; rw [Nat.coprime_self] at hc; omega
      · rcases Nat.eq_zero_or_pos r with rfl | hp
        · rw [Nat.coprime_zero_right] at hc; omega
        · exact hp
    rw [heq]

private lemma totient_div_primorialLt (P : ℕ) :
    (Nat.totient (primorialLt P) : ℝ) / (primorialLt P : ℝ) = mertensD (P : ℝ) := by
  unfold primorialLt mertensD
  rw [Nat.ceil_natCast]
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (Nat.totient (∏ p ∈ S, p) : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) =
        ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
    intro S; induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hps ih =>
      intro hpr
      have hp := hpr p (mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hpr q (mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
        refine Nat.coprime_of_dvd' fun r hr hrp hrs ↦ ?_
        have hrp_eq := (hp.dvd_iff_eq hr.ne_one).mp hrp
        subst hrp_eq
        have : ∀ T : Finset ℕ, p ∣ ∏ q ∈ T, q → ∃ q ∈ T, p ∣ q := by
          intro T; induction T using Finset.induction_on with
          | empty => intro hd; exact (hp.not_dvd_one hd).elim
          | @insert a t hat iht =>
            intro hd; rw [prod_insert hat] at hd
            rcases hp.dvd_mul.mp hd with h | h
            · exact ⟨a, mem_insert_self a t, h⟩
            · obtain ⟨q, hq, hqr⟩ := iht h; exact ⟨q, mem_insert_of_mem hq, hqr⟩
        obtain ⟨q, hq, hrq⟩ := this s hrs
        exact absurd (((hs q hq).dvd_iff_eq hp.ne_one).mp hrq ▸ hq) hps
      rw [prod_insert hps, prod_insert hps, Nat.totient_mul hcop, Nat.totient_prime hp,
        Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, ih hs]
      congr 1
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]; field_simp
  exact hgen _ fun p hp ↦ (mem_filter.mp hp).2

private lemma card_coprime_div_eq_mertensD {P M : ℕ}
    (hdvd : primorialLt P ∣ M) (hM : 1 ≤ M) :
    (((Icc 1 M).filter (fun r ↦ Nat.Coprime r (primorialLt P))).card : ℝ) / (M : ℝ) =
      mertensD (P : ℝ) := by
  set Q := primorialLt P
  have hQ : 1 ≤ Q := primorialLt_pos P
  obtain ⟨K, rfl⟩ := hdvd
  have hK : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with rfl | h
    · simp at hM
    · exact h
  have hcount : ((Icc 1 (Q * K)).filter (fun r ↦ Nat.Coprime r Q)).card =
      K * ((Icc 1 Q).filter (fun r ↦ Nat.Coprime r Q)).card := by
    have hbij : ((Icc 1 (Q * K)).filter (fun r ↦ Nat.Coprime r Q)).card =
        (range K ×ˢ ((Icc 1 Q).filter (fun r ↦ Nat.Coprime r Q))).card := by
      refine card_nbij' (fun x ↦ ((x - 1) / Q, (x - 1) % Q + 1))
        (fun p ↦ p.1 * Q + p.2) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxI, hxc⟩ := mem_filter.mp (mem_coe.mp hx)
        obtain ⟨hx1, hxQK⟩ := mem_Icc.mp hxI
        have hltK : (x - 1) / Q < K := (Nat.div_lt_iff_lt_mul hQ).mpr (by rw [mul_comm]; omega)
        have hmodQ : (x - 1) % Q < Q := Nat.mod_lt _ hQ
        have hxeq : x = Q * ((x - 1) / Q) + ((x - 1) % Q + 1) := by
          have := Nat.div_add_mod (x - 1) Q; omega
        have hcop' : Nat.Coprime ((x - 1) % Q + 1) Q := by
          rw [hxeq, Nat.coprime_mul_left_add_left] at hxc; exact hxc
        refine mem_coe.mpr (mem_product.mpr ⟨mem_range.mpr hltK,
          mem_filter.mpr ⟨mem_Icc.mpr ?_, hcop'⟩⟩)
        dsimp only; omega
      · intro p hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp (mem_coe.mp hp)
        have hkK : p.1 < K := mem_range.mp hp1
        obtain ⟨hrI, hrc⟩ := mem_filter.mp hp2
        obtain ⟨hr1, hrQ⟩ := mem_Icc.mp hrI
        have hle : p.1 * Q + p.2 ≤ Q * K := by
          have : (p.1 + 1) * Q ≤ K * Q := Nat.mul_le_mul_right Q (Nat.succ_le_of_lt hkK)
          nlinarith
        have hcop' : Nat.Coprime (p.1 * Q + p.2) Q := by
          rw [mul_comm p.1 Q, Nat.coprime_mul_left_add_left]; exact hrc
        have hge1 : 1 ≤ p.1 * Q + p.2 := Nat.le_add_left_of_le hr1
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨hge1, hle⟩, hcop'⟩)
      · intro x hx
        have hx1 : 1 ≤ x := (mem_Icc.mp (mem_filter.mp (mem_coe.mp hx)).1).1
        dsimp only
        have hdm := Nat.div_add_mod (x - 1) Q
        rw [mul_comm ((x - 1) / Q) Q]; omega
      · intro p hp
        obtain ⟨_, hp2⟩ := mem_product.mp (mem_coe.mp hp)
        obtain ⟨hr1, hrQ⟩ := mem_Icc.mp (mem_filter.mp hp2).1
        have hsub : p.1 * Q + p.2 - 1 = p.2 - 1 + p.1 * Q := by omega
        have hlt : p.2 - 1 < Q := by omega
        ext
        · dsimp only; rw [hsub, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt hlt, zero_add]
        · dsimp only; rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]; omega
    rw [hbij, card_product, card_range]
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [hcount, card_coprime_eq_totient hQ, Nat.cast_mul, Nat.cast_mul,
    mul_comm (Q : ℝ) (K : ℝ), mul_div_mul_left _ _ hK_pos.ne']
  exact totient_div_primorialLt P

private lemma beta4_card_div {M k : ℕ} (hk : k ≤ 3) (hdvd : 210 ∣ M) (hM : 1 ≤ M) :
    (((Icc 1 M).filter (fun r ↦ Cert.beta4 r = k)).card : ℝ) / (M : ℝ) = alphaBase k := by
  unfold alphaBase
  obtain ⟨K, rfl⟩ := hdvd
  have hK : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with rfl | h
    · simp at hM
    · exact h
  have hmod_b4 (x : ℕ) : Cert.beta4 x = Cert.beta4 (x % 210) := by
    unfold Cert.beta4
    have hg (d : ℕ) (hd : d ∣ 210) : Nat.gcd (x % 210) d = Nat.gcd x d := by
      rw [Nat.gcd_comm (x % 210) d, Nat.gcd_comm x d,
        Nat.gcd_rec d (x % 210), Nat.gcd_rec d x, Nat.mod_mod_of_dvd x hd]
    rw [hg 2 (by decide), hg 6 (by decide), hg 30 (by decide), hg 210 dvd_rfl]
  have hper : ((Icc 1 (210 * K)).filter (fun r ↦ Cert.beta4 r = k)).card =
      K * ((range 210).filter (fun r ↦ Cert.beta4 r = k)).card := by
    suffices ((Icc 1 (210 * K)).filter (fun r ↦ Cert.beta4 r = k)).card =
        (range K ×ˢ ((range 210).filter (fun r ↦ Cert.beta4 r = k))).card by
      rw [this, card_product, card_range]
    refine card_nbij' (fun x ↦ ((x - 1) / 210, x % 210))
      (fun p ↦ p.1 * 210 + (if p.2 = 0 then 210 else p.2)) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxI, hxb⟩ := mem_filter.mp (mem_coe.mp hx)
      obtain ⟨hx1, hxM⟩ := mem_Icc.mp hxI
      have hltK : (x - 1) / 210 < K :=
        (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
      exact mem_coe.mpr (mem_product.mpr
        ⟨mem_range.mpr hltK,
         mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt x (by decide)), (hmod_b4 x).symm.trans hxb⟩⟩)
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp (mem_coe.mp hp)
      have hkK := mem_range.mp hp1
      obtain ⟨hr210, hrb⟩ := mem_filter.mp hp2
      have hr_lt := mem_range.mp hr210
      set r' := if p.2 = 0 then 210 else p.2
      have hr'_bd : 1 ≤ r' ∧ r' ≤ 210 := by dsimp only [r']; split_ifs <;> omega
      have hmod : (p.1 * 210 + r') % 210 = p.2 := by
        rw [Nat.mul_add_mod', show r' % 210 = p.2 by
          dsimp only [r']; split_ifs with h0
          · rw [h0]
          · exact Nat.mod_eq_of_lt hr_lt]
      have hge1 : 1 ≤ p.1 * 210 + r' := Nat.le_add_left_of_le hr'_bd.1
      have hleM : p.1 * 210 + r' ≤ 210 * K := by
        have : (p.1 + 1) * 210 ≤ K * 210 := Nat.mul_le_mul_right 210 (Nat.succ_le_of_lt hkK)
        omega
      exact mem_coe.mpr (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hge1, hleM⟩, by rw [hmod_b4, hmod, hrb]⟩)
    · intro x hx
      obtain ⟨hx1, _⟩ := mem_Icc.mp (mem_filter.mp (mem_coe.mp hx)).1
      dsimp only
      have hdm := Nat.div_add_mod (x - 1) 210
      by_cases h0 : x % 210 = 0
      · rw [if_pos h0]; omega
      · rw [if_neg h0]; omega
    · intro p hp
      obtain ⟨_, hp2⟩ := mem_product.mp (mem_coe.mp hp)
      have hr_lt := mem_range.mp (mem_filter.mp hp2).1
      ext <;> dsimp only
      · split_ifs with h0 <;> omega
      · split_ifs with h0 <;> omega
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hper, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, mul_comm (210 : ℝ) (K : ℝ),
    mul_div_mul_left _ _ hK_ne]
  congr 1
  have hcard : ((range 210).filter (fun r ↦ Cert.beta4 r = k)).card = Cert.alphaBaseNum k := by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  exact_mod_cast hcard

/-- **Theorem 2.1 (Mod-210 six-bin tail-drive reduction)**. -/
theorem mod210_tail_drive {B₀ : ℕ} (hB₀ : 7 ≤ B₀) (W : ℕ → ℕ → ℝ)
    (hW_nn : ∀ j < 5, ∀ q : ℕ, 0 ≤ W j q)
    (hW_supp : ∀ j < 5, ∀ q : ℕ, q < 2 ∨ B₀ < q → W j q = 0)
    (hε : 0 < baseLambda4 W B₀ - 1)
    (hB1 : ∀ k < 5, ∀ b : ℕ, 2 ≤ b → 1 ≤ W k b + baseDualA W k b)
    (hB2 : ∀ q ∈ Icc 2 7, tailC4 ≤ W 4 q ∧ 1 + tailC4 ≤ W 4 q + baseDualA W 4 q)
    (hA_bud : ∀ N : ℕ, 1 ≤ N → ∑ ℓ ∈ Icc 1 N, tailDelta (baseLambda4 W B₀ - 1) ℓ ≤ tailC4)
    (hD' : ∀ b : ℕ, 2 * tailP1 ≤ b →
      max 0 (baseLambda4 W B₀ - baseDualA W 4 b) +
        ∑ ℓ ∈ Icc 1 (tailL b),
          tailY (baseLambda4 W B₀ - 1) ℓ * max 0 (tailG ℓ ((b : ℝ) / 2)) ≤
        (baseLambda4 W B₀ - 1) * tailZ (tailL b))
    {N : ℕ} (hN : 1 ≤ N) {n : ℕ} (hn : 1 ≤ n) {A : Finset ℕ} (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤
      1 + (baseLambda4 W B₀ - 1) * tailZ N +
        (primorialLt (tailP N) : ℝ) / (2 * (n : ℝ)) * baseCW W B₀ := by
  set Λ₄ := baseLambda4 W B₀
  set ε₀ := Λ₄ - 1
  let piC : ℕ → ℕ := fun m ↦ if m ≤ 4 then Cert.basePi m else primorialLt (tailP (m - 4))
  have hpiC0 : piC 0 = 1 := rfl
  have hpiC_last : piC (4 + N) = primorialLt (tailP N) := by
    simp only [piC, show ¬ 4 + N ≤ 4 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have hpiC_pos : 1 ≤ piC (4 + N) := hpiC_last ▸ primorialLt_pos _
  have h210_eq : primorialLt 8 = 210 := by
    have : (range 8).filter Nat.Prime = {2, 3, 5, 7} := by decide
    simp [primorialLt, this]
  have hP1_ge8 : 8 ≤ tailP 1 := by rw [tailP_one]; unfold tailP1; decide
  have hdvd : ∀ k < 4 + N, piC k ∣ piC (k + 1) := by
    intro k hk
    by_cases hk3 : k ≤ 3
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    · by_cases hk4 : k = 4
      · subst hk4
        simp only [piC, le_rfl, ↓reduceIte, show ¬ (5 ≤ 4) by decide, show 5 - 4 = 1 from rfl]
        change 210 ∣ primorialLt (tailP 1)
        rw [← h210_eq]; exact primorialLt_dvd hP1_ge8
      · have h1 : ¬ k ≤ 4 := by omega
        have h2 : ¬ k + 1 ≤ 4 := by omega
        simp only [piC, h1, h2, ↓reduceIte]
        exact primorialLt_dvd (tailP_strictMono (by omega) (show k - 4 < k + 1 - 4 by omega)).le
  -- Relation between chainBeta (4 + N) piC and Cert.beta4 / minFac
  have hβ_min4 (u : ℕ) : min 4 (chainBeta (4 + N) piC u) = Cert.beta4 u := by
    obtain ⟨_, hsp⟩ := chainBeta_spec hpiC0 hdvd u
    have hiff (k : ℕ) (hk : k ≤ 4) :
        k ≤ chainBeta (4 + N) piC u ↔ Nat.gcd u (Cert.basePi k) = 1 := by
      have := hsp k (by omega)
      simpa only [piC, if_pos hk, Nat.Coprime] using this
    unfold Cert.beta4
    by_cases c4 : Nat.gcd u 210 == 1
    · simp only [c4, ↓reduceIte]
      exact min_eq_left ((hiff 4 le_rfl).mpr (beq_iff_eq.mp c4))
    · have nc4 : ¬ 4 ≤ chainBeta (4 + N) piC u := fun h ↦ c4 (beq_iff_eq.mpr ((hiff 4 le_rfl).mp h))
      rw [min_eq_right (by omega)]
      by_cases c3 : Nat.gcd u 30 == 1
      · rw [if_neg c4, if_pos c3]
        have := (hiff 3 (by decide)).mpr (beq_iff_eq.mp c3); omega
      · have nc3 : ¬ 3 ≤ chainBeta (4 + N) piC u := fun h ↦
          c3 (beq_iff_eq.mpr ((hiff 3 (by decide)).mp h))
        by_cases c2 : Nat.gcd u 6 == 1
        · rw [if_neg c4, if_neg c3, if_pos c2]
          have := (hiff 2 (by decide)).mpr (beq_iff_eq.mp c2); omega
        · have nc2 : ¬ 2 ≤ chainBeta (4 + N) piC u := fun h ↦
            c2 (beq_iff_eq.mpr ((hiff 2 (by decide)).mp h))
          by_cases c1 : Nat.gcd u 2 == 1
          · rw [if_neg c4, if_neg c3, if_neg c2, if_pos c1]
            have := (hiff 1 (by decide)).mpr (beq_iff_eq.mp c1); omega
          · have nc1 : ¬ 1 ≤ chainBeta (4 + N) piC u := fun h ↦
              c1 (beq_iff_eq.mpr ((hiff 1 (by decide)).mp h))
            rw [if_neg c4, if_neg c3, if_neg c2, if_neg c1]; omega
  have hβ_ge_tail {u ℓ : ℕ} (hu : 2 ≤ u) (hℓ1 : 1 ≤ ℓ) (hℓN : ℓ ≤ N) :
      4 + ℓ ≤ chainBeta (4 + N) piC u ↔ tailP ℓ ≤ u.minFac := by
    rw [(chainBeta_spec hpiC0 hdvd u).2 (4 + ℓ) (by omega)]
    simp only [piC, show ¬ 4 + ℓ ≤ 4 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    exact coprime_primorialLt_iff hu
  -- Define extended weights Wext m q
  let Wext (m q : ℕ) : ℝ :=
    if m ≤ 4 then W m q
    else if q ∈ Icc 2 7 then W 4 q - ∑ ℓ ∈ Icc 1 (m - 4), tailDelta ε₀ ℓ
    else W 4 q
  have hsum_le_c4 {j : ℕ} (hj : j ≤ N) : ∑ ℓ ∈ Icc 1 j, tailDelta ε₀ ℓ ≤ tailC4 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simp [tailC4]; norm_num
    · exact hA_bud j hj1
  have hWext_nn : ∀ m ≤ 4 + N, ∀ q : ℕ, 0 ≤ Wext m q := by
    intro m hm q; dsimp only [Wext]
    split_ifs with hm4 hq7
    · exact hW_nn m (by omega) q
    · linarith [(hB2 q hq7).1, hsum_le_c4 (show m - 4 ≤ N by omega)]
    · exact hW_nn 4 (by decide) q
  have hWext_le : ∀ m ≤ 4 + N, ∀ q : ℕ, Wext m q ≤ W (min 4 m) q := by
    intro m _ q; dsimp only [Wext]
    split_ifs with hm4 hq7
    · rw [min_eq_right hm4]
    · rw [min_eq_left (by omega)]
      have hnn : 0 ≤ ∑ ℓ ∈ Icc 1 (m - 4), tailDelta ε₀ ℓ :=
        sum_nonneg fun ℓ hℓ ↦ (tailDelta_pos hε (mem_Icc.mp hℓ).1).le
      linarith
    · rw [min_eq_left (by omega)]
  have hWext_supp : ∀ m ≤ 4 + N, ∀ q : ℕ, q < 2 ∨ B₀ < q → Wext m q = 0 := by
    intro m _ q hq; dsimp only [Wext]
    split_ifs with hm4 hq7
    · exact hW_supp m (by omega) q hq
    · obtain ⟨h1, h2⟩ := mem_Icc.mp hq7; omega
    · exact hW_supp 4 (by decide) q hq
  -- Dual feasibility of Wext for all m ≤ 4 + N and b ≥ 2
  have hWext_dual : ∀ m ≤ 4 + N, ∀ b : ℕ, 2 ≤ b →
      1 ≤ Wext m b +
        ∑ u ∈ Icc 2 (b / 2), Wext (min m (chainBeta (4 + N) piC u)) (b / u) / (u : ℝ) := by
    intro m hm b hb
    by_cases hm4 : m ≤ 4
    · have hw : Wext m b = W m b := if_pos hm4
      have hs : ∑ u ∈ Icc 2 (b / 2),
            Wext (min m (chainBeta (4 + N) piC u)) (b / u) / (u : ℝ) =
          baseDualA W m b := by
        refine sum_congr rfl fun u _ ↦ ?_
        have hle4 : min m (chainBeta (4 + N) piC u) ≤ 4 := (min_le_left _ _).trans hm4
        have hmeq : min m (chainBeta (4 + N) piC u) = min m (Cert.beta4 u) := by
          rw [← hβ_min4 u, ← min_assoc, min_eq_left hm4]
        dsimp only [Wext]
        rw [if_pos hle4, hmeq]
      rw [hw, hs]; exact hB1 m (by omega) b hb
    · set j := m - 4
      have hm_eq : m = 4 + j := by omega
      have hj1 : 1 ≤ j := by omega
      have hjN : j ≤ N := by omega
      -- Establish eq. (2.8)
      have hA_eq : ∑ u ∈ Icc 2 (b / 2),
            Wext (min m (chainBeta (4 + N) piC u)) (b / u) / (u : ℝ) =
          baseDualA W 4 b - ∑ ℓ ∈ Icc 1 j, tailDelta ε₀ ℓ * windowU (tailP ℓ) ((b : ℝ) / 2) := by
        have hpt (u : ℕ) (hu : u ∈ Icc 2 (b / 2)) :
            Wext (min m (chainBeta (4 + N) piC u)) (b / u) =
              W (Cert.beta4 u) (b / u) -
                ∑ ℓ ∈ Icc 1 j,
                  if b / u ∈ Icc 2 7 ∧ tailP ℓ ≤ u.minFac then tailDelta ε₀ ℓ else 0 := by
          have hu2 : 2 ≤ u := (mem_Icc.mp hu).1
          by_cases h4u : 4 < chainBeta (4 + N) piC u
          · have hmin_gt : ¬ min m (chainBeta (4 + N) piC u) ≤ 4 := by
              rw [le_iff_lt_or_eq, not_or]; simp only [min_lt_iff, min_eq_iff]; omega
            have hbeta4 : Cert.beta4 u = 4 := by rw [← hβ_min4 u]; exact min_eq_left h4u.le
            by_cases hq7 : b / u ∈ Icc 2 7
            · dsimp only [Wext]
              rw [if_neg hmin_gt, if_pos hq7, hbeta4]
              congr 1
              have hflt : ∑ ℓ ∈ Icc 1 j,
                    (if b / u ∈ Icc 2 7 ∧ tailP ℓ ≤ u.minFac then tailDelta ε₀ ℓ else 0) =
                  ∑ ℓ ∈ (Icc 1 j).filter (fun ℓ ↦ tailP ℓ ≤ u.minFac), tailDelta ε₀ ℓ := by
                rw [sum_filter]
                exact sum_congr rfl fun ℓ _ ↦ by simp only [hq7, true_and]
              rw [hflt]
              congr 1; ext ℓ
              simp only [mem_filter, mem_Icc]
              refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨⟨h1, h2⟩, hmf⟩ ↦ ⟨h1, ?_⟩⟩
              · have h2' : ℓ ≤ j ∧ 4 + ℓ ≤ chainBeta (4 + N) piC u := by
                  have hml := le_min_iff.mp (show 4 + ℓ ≤ min m (chainBeta (4 + N) piC u) by omega)
                  exact ⟨by omega, hml.2⟩
                exact ⟨⟨h1, h2'.1⟩, (hβ_ge_tail hu2 h1 (h2'.1.trans hjN)).mp h2'.2⟩
              · have hc := (hβ_ge_tail hu2 h1 (h2.trans hjN)).mpr hmf
                have hml : 4 + ℓ ≤ min m (chainBeta (4 + N) piC u) := le_min (by omega) hc
                omega
            · dsimp only [Wext]
              rw [if_neg hmin_gt, if_neg hq7, hbeta4]
              have h0 : ∑ ℓ ∈ Icc 1 j,
                  (if b / u ∈ Icc 2 7 ∧ tailP ℓ ≤ u.minFac then tailDelta ε₀ ℓ else 0) = 0 :=
                sum_eq_zero fun ℓ _ ↦ if_neg fun h ↦ hq7 h.1
              rw [h0, sub_zero]
          · have hmin_le : min m (chainBeta (4 + N) piC u) ≤ 4 :=
              (min_le_right _ _).trans (by omega)
            have hmeq : min m (chainBeta (4 + N) piC u) = Cert.beta4 u := by
              rw [← hβ_min4 u, min_eq_right (by omega), min_eq_right (by omega)]
            dsimp only [Wext]
            rw [if_pos hmin_le, hmeq]
            have h0 : ∑ ℓ ∈ Icc 1 j,
                (if b / u ∈ Icc 2 7 ∧ tailP ℓ ≤ u.minFac then tailDelta ε₀ ℓ else 0) = 0 :=
              sum_eq_zero fun ℓ hℓ ↦ if_neg fun ⟨_, hmf⟩ ↦ by
                have hℓ1 := (mem_Icc.mp hℓ).1
                have := (hβ_ge_tail hu2 hℓ1 ((mem_Icc.mp hℓ).2.trans hjN)).mpr hmf
                omega
            rw [h0, sub_zero]
        have h1 : ∑ u ∈ Icc 2 (b / 2),
              Wext (min m (chainBeta (4 + N) piC u)) (b / u) / (u : ℝ) =
            baseDualA W 4 b -
              ∑ ℓ ∈ Icc 1 j, tailDelta ε₀ ℓ *
                ∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ b / u ∈ Icc 2 7 ∧ tailP ℓ ≤ u.minFac),
                  (1 : ℝ) / (u : ℝ) := by
          calc
            _ = ∑ u ∈ Icc 2 (b / 2),
                  (W (Cert.beta4 u) (b / u) / (u : ℝ) -
                    ∑ ℓ ∈ Icc 1 j,
                      (if b / u ∈ Icc 2 7 ∧ tailP ℓ ≤ u.minFac then tailDelta ε₀ ℓ else 0) /
                        (u : ℝ)) :=
                sum_congr rfl fun u hu ↦ by rw [hpt u hu, sub_div, sum_div]
            _ = _ := by
                rw [sum_sub_distrib]
                have hb4_eq : baseDualA W 4 b =
                    ∑ u ∈ Icc 2 (b / 2), W (Cert.beta4 u) (b / u) / (u : ℝ) := by
                  unfold baseDualA
                  refine sum_congr rfl fun u _ ↦ ?_
                  have : Cert.beta4 u ≤ 4 := by unfold Cert.beta4; split_ifs <;> decide
                  rw [min_eq_right this]
                rw [hb4_eq]
                congr 1
                rw [sum_comm]
                refine sum_congr rfl fun ℓ _ ↦ ?_
                rw [mul_sum, sum_filter]
                refine sum_congr rfl fun u _ ↦ by split_ifs <;> ring
        rw [h1]; congr 1
        refine sum_congr rfl fun ℓ _ ↦ ?_
        congr 1
        unfold windowU
        have hfl : ⌊(b : ℝ) / 2⌋₊ = b / 2 := by
          refine le_antisymm ?_ ?_
          · have h := Nat.floor_le (show (0 : ℝ) ≤ (b : ℝ) / 2 by positivity)
            rw [le_div_iff₀ (by norm_num)] at h
            have hnat : ⌊(b : ℝ) / 2⌋₊ * 2 ≤ b := by exact_mod_cast h
            omega
          · exact Nat.le_floor (by
              rw [le_div_iff₀ (by norm_num)]
              exact_mod_cast Nat.div_mul_le_self b 2)
        rw [hfl]; congr 1; ext u
        simp only [mem_filter, mem_Icc]
        refine ⟨fun ⟨⟨hu2, hub⟩, ⟨hq2, hq7⟩, hmf⟩ ↦ ⟨⟨hu2, hub⟩, ?_, hmf⟩,
          fun ⟨⟨hu2, hub⟩, hgt, hmf⟩ ↦ ⟨⟨hu2, hub⟩, ⟨?_, ?_⟩, hmf⟩⟩
        · have : b < 8 * u := by
            by_contra! h; have : 8 ≤ b / u := (Nat.le_div_iff_mul_le (by omega)).mpr h; omega
          have hreal : (b : ℝ) < 8 * (u : ℝ) := by exact_mod_cast this
          linarith
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        · have hreal : (b : ℝ) < 8 * (u : ℝ) := by linarith
          have hnat : b < 8 * u := by exact_mod_cast hreal
          by_contra! h8
          have : 8 * u ≤ b := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
          omega
      rw [hA_eq]
      have hP_ge1 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : tailP1 ≤ tailP ℓ := by
        rw [← tailP_one]
        rcases eq_or_lt_of_le hℓ with rfl | hlt
        · exact le_rfl
        · exact (tailP_strictMono le_rfl hlt).le
      by_cases hb7 : b ≤ 7
      · -- Subcase 2a: 2 ≤ b ≤ 7
        have hzero : ∑ ℓ ∈ Icc 1 j, tailDelta ε₀ ℓ * windowU (tailP ℓ) ((b : ℝ) / 2) = 0 :=
          sum_eq_zero fun ℓ hℓ ↦ by
            rw [windowU_eq_zero_of_lt (by
              have : (500000000 : ℝ) ≤ (tailP ℓ : ℝ) := by
                exact_mod_cast hP_ge1 (mem_Icc.mp hℓ).1
              have : (b : ℝ) ≤ 7 := by exact_mod_cast hb7
              linarith), mul_zero]
        have hw : Wext m b = W 4 b - ∑ ℓ ∈ Icc 1 j, tailDelta ε₀ ℓ := by
          simp only [Wext, if_neg hm4, if_pos (mem_Icc.mpr ⟨hb, hb7⟩), j]
        rw [hzero, sub_zero, hw]
        linarith [(hB2 b (mem_Icc.mpr ⟨hb, hb7⟩)).2, hsum_le_c4 hjN]
      · by_cases hb2P : b < 2 * tailP1
        · -- Subcase 2b: 8 ≤ b < 2 P₁
          have hzero : ∑ ℓ ∈ Icc 1 j, tailDelta ε₀ ℓ * windowU (tailP ℓ) ((b : ℝ) / 2) = 0 :=
            sum_eq_zero fun ℓ hℓ ↦ by
              rw [windowU_eq_zero_of_lt (by
                have h1 : (tailP1 : ℝ) ≤ (tailP ℓ : ℝ) := by
                  exact_mod_cast hP_ge1 (mem_Icc.mp hℓ).1
                have h2 : (b : ℝ) < 2 * (tailP1 : ℝ) := by exact_mod_cast hb2P
                linarith), mul_zero]
          have hw : Wext m b = W 4 b := by
            simp only [Wext, if_neg hm4, if_neg (show b ∉ Icc 2 7 by simp [mem_Icc]; omega)]
          rw [hzero, sub_zero, hw]; exact hB1 4 (by decide) b hb
        · -- Subcase 2c: b ≥ 2 P₁
          have hb_ge : 2 * tailP1 ≤ b := by omega
          obtain ⟨hL1, _, hLgt⟩ := tailL_spec hb_ge
          set L := tailL b
          set J := Nat.min j L
          have htrunc : ∑ ℓ ∈ Icc 1 j, tailDelta ε₀ ℓ * windowU (tailP ℓ) ((b : ℝ) / 2) =
              ∑ ℓ ∈ Icc 1 J, (tailY ε₀ ℓ + tailY ε₀ ℓ * tailG ℓ ((b : ℝ) / 2)) := by
            have hsubJ : Icc 1 J ⊆ Icc 1 j := Icc_subset_Icc_right (min_le_left j L)
            rw [← sum_subset hsubJ (fun ℓ hℓ hnot ↦ by
              have hgtL : L + 1 ≤ ℓ := by
                have h1 := mem_Icc.mp hℓ
                have h2 : ¬ ℓ ≤ min j L := fun h ↦ hnot (mem_Icc.mpr ⟨h1.1, h⟩)
                rw [le_min_iff, not_and_or] at h2
                omega
              have hPge : tailP (L + 1) ≤ tailP ℓ := by
                rcases eq_or_lt_of_le hgtL with rfl | hlt
                · exact le_rfl
                · exact (tailP_strictMono (by omega) hlt).le
              have hltP : (b : ℝ) / 2 < (tailP ℓ : ℝ) := by
                have hnat : b < 2 * tailP ℓ := by have := hLgt.trans_le hPge; omega
                have hreal : (b : ℝ) < 2 * (tailP ℓ : ℝ) := by exact_mod_cast hnat
                linarith
              rw [windowU_eq_zero_of_lt hltP, mul_zero])]
            refine sum_congr rfl fun ℓ _ ↦ ?_
            have hden : 0 < mertensD (tailP ℓ : ℝ) * Real.log 4 :=
              mul_pos (mertensD_pos _) (Real.log_pos (by norm_num))
            simp only [tailDelta, tailG]
            field_simp; ring
          have hw_nn : 0 ≤ Wext m b := hWext_nn m hm b
          rw [htrunc, sum_add_distrib, sum_tailY]
          have hg_le : ∑ ℓ ∈ Icc 1 J, tailY ε₀ ℓ * tailG ℓ ((b : ℝ) / 2) ≤
              ∑ ℓ ∈ Icc 1 L, tailY ε₀ ℓ * max 0 (tailG ℓ ((b : ℝ) / 2)) :=
            (sum_le_sum fun ℓ hℓ ↦ mul_le_mul_of_nonneg_left (le_max_right _ _)
              (tailY_pos hε (mem_Icc.mp hℓ).1).le).trans
              (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (min_le_right j L))
                fun ℓ hℓ _ ↦ mul_nonneg (tailY_pos hε (mem_Icc.mp hℓ).1).le (le_max_left _ _))
          have hbase_le : Λ₄ - baseDualA W 4 b ≤ max 0 (Λ₄ - baseDualA W 4 b) := le_max_right _ _
          have hZ_ge : tailZ L ≤ tailZ J := tailZ_anti (min_le_right j L)
          have hD_b := hD' b hb_ge
          have hε_eq : ε₀ = Λ₄ - 1 := rfl
          nlinarith
  -- Apply Proposition 1.3 and compute the exact objective + C_W upper bound
  have hmain :=
    divisibility_chain_dual hpiC0 hpiC_pos hdvd Wext hWext_nn hWext_supp hWext_dual hn hA
  -- Density identities for α_m = chainAlpha (4 + N) piC m
  have h210_dvd : 210 ∣ piC (4 + N) := by
    rw [hpiC_last, ← h210_eq]
    exact primorialLt_dvd (hP1_ge8.trans (by
      rcases eq_or_lt_of_le hN with rfl | hlt
      · exact le_rfl
      · exact (tailP_strictMono le_rfl hlt).le))
  have hα_base (k : ℕ) (hk : k ≤ 3) : chainAlpha (4 + N) piC k = alphaBase k := by
    unfold chainAlpha
    have hflt : (Icc 1 (piC (4 + N))).filter (fun r ↦ chainBeta (4 + N) piC r = k) =
        (Icc 1 (piC (4 + N))).filter (fun r ↦ Cert.beta4 r = k) := by
      ext r; simp only [mem_filter, and_congr_right_iff]; intro _
      rw [← hβ_min4 r, min_def]; split_ifs <;> omega
    rw [hflt]
    exact beta4_card_div hk h210_dvd hpiC_pos
  have hα_tail_sum : ∑ m ∈ Icc 4 (4 + N), chainAlpha (4 + N) piC m = alphaBase 4 := by
    unfold chainAlpha
    rw [← sum_div, ← Nat.cast_sum]
    have hdisj_f : (Icc 4 (4 + N) : Set ℕ).PairwiseDisjoint
        (fun m ↦ (Icc 1 (piC (4 + N))).filter (fun r ↦ chainBeta (4 + N) piC r = m)) :=
      fun m₁ _ m₂ _ hne ↦ disjoint_left.mpr fun r h1 h2 ↦
        hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← card_biUnion hdisj_f]
    have hbiU : (Icc 4 (4 + N)).biUnion
          (fun m ↦ (Icc 1 (piC (4 + N))).filter (fun r ↦ chainBeta (4 + N) piC r = m)) =
        (Icc 1 (piC (4 + N))).filter (fun r ↦ Nat.Coprime r (primorialLt 8)) := by
      ext r; simp only [mem_biUnion, mem_Icc, mem_filter]
      obtain ⟨hble, hbsp⟩ := chainBeta_spec hpiC0 hdvd r
      have h4iff : 4 ≤ chainBeta (4 + N) piC r ↔ Nat.Coprime r (primorialLt 8) := by
        rw [hbsp 4 (by omega), h210_eq]; rfl
      exact ⟨fun ⟨m, ⟨hm4, _⟩, hrI, hrm⟩ ↦ ⟨hrI, h4iff.mp (by omega)⟩,
        fun ⟨hrI, hc⟩ ↦ ⟨chainBeta (4 + N) piC r, ⟨h4iff.mpr hc, hble⟩, hrI, rfl⟩⟩
    rw [hbiU, card_coprime_div_eq_mertensD (h210_eq.symm ▸ h210_dvd) hpiC_pos]
    unfold mertensD alphaBase Cert.alphaBaseNum
    rw [Nat.ceil_natCast]
    have : (range 8).filter Nat.Prime = {2, 3, 5, 7} := by decide
    rw [this]; norm_num
  have hα_ge_ell (ℓ : ℕ) (hℓ : ℓ ∈ Icc 1 N) :
      ∑ j ∈ Icc ℓ N, chainAlpha (4 + N) piC (4 + j) = mertensD (tailP ℓ : ℝ) := by
    obtain ⟨hℓ1, hℓN⟩ := mem_Icc.mp hℓ
    unfold chainAlpha
    rw [← sum_div, ← Nat.cast_sum]
    have hdisj_f : (Icc ℓ N : Set ℕ).PairwiseDisjoint
        (fun j ↦ (Icc 1 (piC (4 + N))).filter (fun r ↦ chainBeta (4 + N) piC r = 4 + j)) :=
      fun j₁ _ j₂ _ hne ↦ disjoint_left.mpr fun r h1 h2 ↦
        hne (Nat.add_left_cancel ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
    rw [← card_biUnion hdisj_f]
    have hbiU : (Icc ℓ N).biUnion
          (fun j ↦ (Icc 1 (piC (4 + N))).filter (fun r ↦ chainBeta (4 + N) piC r = 4 + j)) =
        (Icc 1 (piC (4 + N))).filter (fun r ↦ Nat.Coprime r (primorialLt (tailP ℓ))) := by
      ext r; simp only [mem_biUnion, mem_Icc, mem_filter]
      obtain ⟨hble, hbsp⟩ := chainBeta_spec hpiC0 hdvd r
      have hiff : 4 + ℓ ≤ chainBeta (4 + N) piC r ↔ Nat.Coprime r (primorialLt (tailP ℓ)) := by
        rw [hbsp (4 + ℓ) (by omega)]
        simp only [piC, show ¬ 4 + ℓ ≤ 4 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      exact ⟨fun ⟨j, ⟨hjℓ, _⟩, hrI, hrj⟩ ↦ ⟨hrI, hiff.mp (by omega)⟩,
        fun ⟨hrI, hc⟩ ↦ ⟨chainBeta (4 + N) piC r - 4,
          ⟨by have := hiff.mpr hc; omega, by omega⟩, hrI, by have := hiff.mpr hc; omega⟩⟩
    have hPℓ_dvd : primorialLt (tailP ℓ) ∣ piC (4 + N) := by
      rw [hpiC_last]
      rcases eq_or_lt_of_le hℓN with rfl | hlt
      · exact dvd_rfl
      · exact primorialLt_dvd (tailP_strictMono hℓ1 hlt).le
    have hPℓ2 : 2 ≤ tailP ℓ := le_trans (by decide) (hP1_ge8.trans (by
      rcases eq_or_lt_of_le hℓ1 with rfl | hlt
      · exact le_rfl
      · exact (tailP_strictMono le_rfl hlt).le))
    rw [hbiU, card_coprime_div_eq_mertensD hPℓ_dvd hpiC_pos]
  -- Telescoping sum ∑_{q=2}^7 log((q+1)/q) = log 4
  have hlog4_sum : ∑ q ∈ Icc (2 : ℕ) 7, Real.log (((q : ℝ) + 1) / (q : ℝ)) = Real.log 4 := by
    have : Icc (2 : ℕ) 7 = {2, 3, 4, 5, 6, 7} := by decide
    rw [this]
    simp only [sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5, 6, 7} : Finset ℕ)),
      sum_insert (by decide : (3 : ℕ) ∉ ({4, 5, 6, 7} : Finset ℕ)),
      sum_insert (by decide : (4 : ℕ) ∉ ({5, 6, 7} : Finset ℕ)),
      sum_insert (by decide : (5 : ℕ) ∉ ({6, 7} : Finset ℕ)),
      sum_insert (by decide : (6 : ℕ) ∉ ({7} : Finset ℕ)),
      sum_singleton]
    push_cast
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  -- Split Icc 0 (4 + N) into Icc 0 3 and Icc 4 (4 + N)
  have hsplit_Icc (f : ℕ → ℝ) :
      ∑ m ∈ Icc 0 (4 + N), f m = (∑ k ∈ Icc 0 3, f k) + ∑ m ∈ Icc 4 (4 + N), f m := by
    have hun : Icc 0 (4 + N) = Icc 0 3 ∪ Icc 4 (4 + N) := by
      ext m; simp only [mem_Icc, mem_union]; omega
    rw [hun, sum_union (disjoint_left.mpr fun m h1 h2 ↦ by
      have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega)]
  have hsplit_tail (f : ℕ → ℝ) :
      ∑ m ∈ Icc 4 (4 + N), f m = f 4 + ∑ j ∈ Icc 1 N, f (4 + j) := by
    have h1 : Icc 4 (4 + N) = insert 4 (Icc 5 (4 + N)) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    rw [h1, sum_insert (by simp)]
    congr 1
    refine sum_nbij' (fun m ↦ m - 4) (fun j ↦ 4 + j)
      (fun m hm ↦ by
        have := mem_Icc.mp (mem_coe.mp hm); exact mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩))
      (fun j hj ↦ by
        have := mem_Icc.mp (mem_coe.mp hj); exact mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩))
      (fun m hm ↦ by have := (mem_Icc.mp (mem_coe.mp hm)).1; omega)
      (fun j _ ↦ by omega)
      (fun m hm ↦ by
        have := (mem_Icc.mp (mem_coe.mp hm)).1
        exact congrArg f (by omega))
  -- Exact objective identity: ∑_{m=0}^{4+N} α_m I_m = 1 + ε₀ * Z_N
  let Ibase (k : ℕ) : ℝ := ∑ q ∈ Icc 2 B₀, W k q * Real.log (((q : ℝ) + 1) / (q : ℝ))
  have hI_ext (j : ℕ) (hj : j ∈ Icc 1 N) :
      ∑ q ∈ Icc 2 B₀, Wext (4 + j) q * Real.log (((q : ℝ) + 1) / (q : ℝ)) =
        Ibase 4 - Real.log 4 * ∑ ℓ ∈ Icc 1 j, tailDelta ε₀ ℓ := by
    have hsub7 : Icc 2 7 ⊆ Icc 2 B₀ := Icc_subset_Icc_right hB₀
    have hpt : ∀ q ∈ Icc 2 B₀,
        Wext (4 + j) q * Real.log (((q : ℝ) + 1) / (q : ℝ)) =
          W 4 q * Real.log (((q : ℝ) + 1) / (q : ℝ)) -
            (if q ∈ Icc 2 7 then (∑ ℓ ∈ Icc 1 j, tailDelta ε₀ ℓ) *
              Real.log (((q : ℝ) + 1) / (q : ℝ)) else 0) := by
      intro q _
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      simp only [Wext, show ¬ 4 + j ≤ 4 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      split_ifs <;> ring
    rw [sum_congr rfl hpt, sum_sub_distrib]
    congr 1
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub7, ← mul_sum, hlog4_sum,
      mul_comm]
  have hobj : ∑ m ∈ Icc 0 (4 + N), chainAlpha (4 + N) piC m *
        ∑ q ∈ Icc 2 B₀, Wext m q * Real.log (((q : ℝ) + 1) / (q : ℝ)) =
      1 + ε₀ * tailZ N := by
    rw [hsplit_Icc]
    have hhead : ∑ k ∈ Icc 0 3, chainAlpha (4 + N) piC k *
          ∑ q ∈ Icc 2 B₀, Wext k q * Real.log (((q : ℝ) + 1) / (q : ℝ)) =
        ∑ k ∈ range 4, alphaBase k * Ibase k := by
      have : Icc 0 3 = range 4 := by decide
      rw [this]
      refine sum_congr rfl fun k hk ↦ ?_
      have hk3 : k ≤ 3 := by have := mem_range.mp hk; omega
      rw [hα_base k hk3]
      congr 1; refine sum_congr rfl fun q _ ↦ by simp only [Wext, show k ≤ 4 by omega, ↓reduceIte]
    have htail : ∑ m ∈ Icc 4 (4 + N), chainAlpha (4 + N) piC m *
          ∑ q ∈ Icc 2 B₀, Wext m q * Real.log (((q : ℝ) + 1) / (q : ℝ)) =
        alphaBase 4 * Ibase 4 - ∑ ℓ ∈ Icc 1 N, tailY ε₀ ℓ := by
      have h1 : ∑ m ∈ Icc 4 (4 + N), chainAlpha (4 + N) piC m *
            ∑ q ∈ Icc 2 B₀, Wext m q * Real.log (((q : ℝ) + 1) / (q : ℝ)) =
          (∑ m ∈ Icc 4 (4 + N), chainAlpha (4 + N) piC m) * Ibase 4 -
            Real.log 4 * ∑ j ∈ Icc 1 N, chainAlpha (4 + N) piC (4 + j) *
              ∑ ℓ ∈ Icc 1 j, tailDelta ε₀ ℓ := by
        rw [hsplit_tail, hsplit_tail (chainAlpha (4 + N) piC)]
        have h4 : ∑ q ∈ Icc 2 B₀, Wext 4 q * Real.log (((q : ℝ) + 1) / (q : ℝ)) = Ibase 4 :=
          sum_congr rfl fun q _ ↦ by simp only [Wext, le_rfl, ↓reduceIte]
        rw [h4, sum_congr rfl fun j hj ↦ by rw [hI_ext j hj]]
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, mul_sum]
        have : ∑ x ∈ Icc 1 N, chainAlpha (4 + N) piC (4 + x) *
              (Real.log 4 * ∑ ℓ ∈ Icc 1 x, tailDelta ε₀ ℓ) =
            ∑ x ∈ Icc 1 N, Real.log 4 * (chainAlpha (4 + N) piC (4 + x) *
              ∑ ℓ ∈ Icc 1 x, tailDelta ε₀ ℓ) :=
          sum_congr rfl fun x _ ↦ by ring
        simp_rw [← mul_sum] at this ⊢
        linarith
      rw [h1, hα_tail_sum]
      congr 1
      have habel : ∑ j ∈ Icc 1 N, chainAlpha (4 + N) piC (4 + j) *
            ∑ ℓ ∈ Icc 1 j, tailDelta ε₀ ℓ =
          ∑ ℓ ∈ Icc 1 N, tailDelta ε₀ ℓ *
            ∑ j ∈ Icc ℓ N, chainAlpha (4 + N) piC (4 + j) := by
        calc
          _ = ∑ j ∈ Icc 1 N, ∑ ℓ ∈ Icc 1 N,
                if ℓ ≤ j then chainAlpha (4 + N) piC (4 + j) * tailDelta ε₀ ℓ else 0 := by
              refine sum_congr rfl fun j hj ↦ ?_
              rw [mul_sum, ← sum_filter]
              congr 1; ext ℓ; simp only [mem_filter, mem_Icc]
              have := (mem_Icc.mp hj).2; omega
          _ = _ := by
              rw [sum_comm]
              refine sum_congr rfl fun ℓ hℓ ↦ ?_
              rw [mul_sum, ← sum_filter]
              have hfeq : (Icc 1 N).filter (fun j ↦ ℓ ≤ j) = Icc ℓ N := by
                ext j; simp only [mem_filter, mem_Icc]; have := (mem_Icc.mp hℓ).1; omega
              rw [hfeq]
              exact sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [habel, mul_sum]
      refine sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [hα_ge_ell ℓ hℓ, tailDelta]
      have hDne : mertensD (tailP ℓ : ℝ) ≠ 0 := (mertensD_pos _).ne'
      have hl4ne : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp
    have hΛ_eq : (∑ k ∈ range 4, alphaBase k * Ibase k) + alphaBase 4 * Ibase 4 = Λ₄ := by
      simp only [Λ₄, baseLambda4, sum_range_succ]; rfl
    rw [hhead, htail, sum_tailY]
    have : ε₀ = Λ₄ - 1 := rfl
    linarith
  -- Remainder constant bound: ≤ baseCW W B₀
  have hcw : ∑ m ∈ Icc 0 (4 + N), chainAlpha (4 + N) piC m *
        ∑ q ∈ Icc 2 B₀, ((q : ℝ) + 1) * Wext m q ≤ baseCW W B₀ := by
    let Cbase (k : ℕ) : ℝ := ∑ q ∈ Icc 2 B₀, ((q : ℝ) + 1) * W k q
    have hle1 : ∑ m ∈ Icc 0 (4 + N), chainAlpha (4 + N) piC m *
          ∑ q ∈ Icc 2 B₀, ((q : ℝ) + 1) * Wext m q ≤
        ∑ m ∈ Icc 0 (4 + N), chainAlpha (4 + N) piC m * Cbase (min 4 m) :=
      sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
        (sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
          (hWext_le m (mem_Icc.mp hm).2 q) (by positivity))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have heq1 : ∑ m ∈ Icc 0 (4 + N), chainAlpha (4 + N) piC m * Cbase (min 4 m) =
        baseCW W B₀ := by
      rw [hsplit_Icc]
      have hh : ∑ k ∈ Icc 0 3, chainAlpha (4 + N) piC k * Cbase (min 4 k) =
          ∑ k ∈ range 4, alphaBase k * Cbase k := by
        rw [show Icc 0 3 = range 4 by decide]
        refine sum_congr rfl fun k hk ↦ by
          have hk3 : k ≤ 3 := by have := mem_range.mp hk; omega
          rw [hα_base k hk3, min_eq_right (by omega)]
      have ht : ∑ m ∈ Icc 4 (4 + N), chainAlpha (4 + N) piC m * Cbase (min 4 m) =
          alphaBase 4 * Cbase 4 := by
        have : ∑ m ∈ Icc 4 (4 + N), chainAlpha (4 + N) piC m * Cbase (min 4 m) =
            (∑ m ∈ Icc 4 (4 + N), chainAlpha (4 + N) piC m) * Cbase 4 := by
          rw [sum_mul]
          exact sum_congr rfl fun m hm ↦ by rw [min_eq_left (mem_Icc.mp hm).1]
        rw [this, hα_tail_sum]
      rw [hh, ht]; simp only [baseCW, sum_range_succ]; rfl
    exact hle1.trans_eq heq1
  rw [hobj, hpiC_last] at hmain
  have hcoef_nn : (0 : ℝ) ≤ (primorialLt (tailP N) : ℝ) / (2 * (n : ℝ)) :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  linarith [mul_le_mul_of_nonneg_left hcw hcoef_nn]

/-- **Lemma 2.2(1)**: submultiplicative envelope of `y_ℓ / (ε₀ Z_L)` for `1 ≤ ℓ < L`. -/
lemma tailY_ratio_le {ε₀ : ℝ} (hε : 0 < ε₀) {L ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓL : ℓ < L)
    {w : ℝ} (hw : tailR L ≤ w) :
    let βs := tailBeta L
    let sℓ := w / tailR ℓ
    let sℓ1 := w / tailR (ℓ + 1)
    tailY ε₀ ℓ / (ε₀ * tailZ L) ≤ Real.exp (βs * tailH) * (sℓ ^ βs - sℓ1 ^ βs) := by
  intro βs sℓ sℓ1
  have hβ_mono {t : ℕ} (ht : t ≤ L) : tailBeta t ≤ βs := by
    simp only [βs, tailBeta]; split_ifs <;> first | omega | norm_num
  have hβ_pos : 0 < βs := by simp only [βs, tailBeta]; split_ifs <;> norm_num
  have hh_pos : 0 < tailH := by unfold tailH; norm_num
  have hR_pos (m : ℕ) : 0 < tailR m :=
    mul_pos (by unfold tailR1 tailP1; exact Real.log_pos (by norm_num)) (Real.exp_pos _)
  have hw_pos : 0 < w := lt_of_lt_of_le (hR_pos L) hw
  have hBL : tailBigB L - tailBigB ℓ ≤ ((L - ℓ : ℕ) : ℝ) * (βs * tailH) := by
    unfold tailBigB
    rw [← mul_sub]
    have hsub : Icc 1 ℓ ⊆ Icc 1 L := Icc_subset_Icc_right hℓL.le
    have hsdiff : Icc 1 L \ Icc 1 ℓ = Icc (ℓ + 1) L := by
      ext t; simp only [mem_sdiff, mem_Icc]; omega
    rw [← sum_sdiff hsub, add_sub_cancel_right, hsdiff]
    calc
      tailH * ∑ t ∈ Icc (ℓ + 1) L, tailBeta t
        ≤ tailH * ∑ _t ∈ Icc (ℓ + 1) L, βs :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun t ht ↦ hβ_mono (mem_Icc.mp ht).2) hh_pos.le
      _ = ((L - ℓ : ℕ) : ℝ) * (βs * tailH) := by
          rw [sum_const, Nat.card_Icc, show L + 1 - (ℓ + 1) = L - ℓ by omega, nsmul_eq_mul]; ring
  have hBℓ : tailBigB ℓ - tailBigB (ℓ - 1) ≤ βs * tailH := by
    have heq : ℓ = (ℓ - 1) + 1 := by omega
    conv_lhs => rw [heq, tailBigB_succ, ← heq]
    have := hβ_mono hℓL.le
    nlinarith
  have hrat : tailY ε₀ ℓ / (ε₀ * tailZ L) =
      Real.exp (tailBigB L - tailBigB ℓ) *
        (Real.exp (tailBigB ℓ - tailBigB (ℓ - 1)) - 1) := by
    unfold tailY tailZ
    rw [mul_div_mul_left _ _ hε.ne', sub_div, ← Real.exp_sub, ← Real.exp_sub, mul_sub, mul_one,
      ← Real.exp_add]
    congr 2 <;> ring
  have hstep1 : tailY ε₀ ℓ / (ε₀ * tailZ L) ≤
      Real.exp (βs * tailH) *
        (Real.exp (((L - ℓ : ℕ) : ℝ) * (βs * tailH)) -
          Real.exp (((L - ℓ - 1 : ℕ) : ℝ) * (βs * tailH))) := by
    rw [hrat]
    have hnn : 0 ≤ Real.exp (tailBigB ℓ - tailBigB (ℓ - 1)) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by
        have heq : ℓ = (ℓ - 1) + 1 := by omega
        conv_rhs => rw [heq, tailBigB_succ, ← heq]
        have : 0 < tailBeta ℓ := by unfold tailBeta; split_ifs <;> norm_num
        nlinarith))
    have hm := mul_le_mul (Real.exp_le_exp.mpr hBL)
      (sub_le_sub_right (Real.exp_le_exp.mpr hBℓ) 1) hnn (Real.exp_pos _).le
    refine hm.trans_eq ?_
    have hd : ((L - ℓ : ℕ) : ℝ) = ((L - ℓ - 1 : ℕ) : ℝ) + 1 := by
      have : L - ℓ = (L - ℓ - 1) + 1 := by omega
      exact_mod_cast this
    rw [mul_sub, mul_one, ← Real.exp_add, mul_sub, ← Real.exp_add, ← Real.exp_add]
    congr 2
    · ring
    · rw [hd]; ring
  refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  set sL : ℝ := w / tailR L
  have hsL_ge1 : 1 ≤ sL := (one_le_div (hR_pos L)).mpr hw
  have hsL_pow : 1 ≤ sL ^ βs := Real.one_le_rpow hsL_ge1 hβ_pos.le
  have hs_rel (m : ℕ) (hm1 : 1 ≤ m) (hmL : m ≤ L) :
      (w / tailR m) ^ βs = sL ^ βs * Real.exp (((L - m : ℕ) : ℝ) * (βs * tailH)) := by
    have hrm : w / tailR m = sL * Real.exp (((L - m : ℕ) : ℝ) * tailH) := by
      simp only [sL, tailR]
      have h1 : Real.exp (((L - m : ℕ) : ℝ) * tailH) =
          Real.exp (((L - 1 : ℕ) : ℝ) * tailH) / Real.exp (((m - 1 : ℕ) : ℝ) * tailH) := by
        rw [← Real.exp_sub]; congr 1
        rw [Nat.cast_sub hmL, Nat.cast_sub (show 1 ≤ L by omega), Nat.cast_sub hm1]; ring
      rw [h1]; field_simp
    rw [hrm, Real.mul_rpow (by positivity) (by positivity), Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp]
    congr 2; ring
  have hdiff_pos : 0 ≤ Real.exp (((L - ℓ : ℕ) : ℝ) * (βs * tailH)) -
      Real.exp (((L - ℓ - 1 : ℕ) : ℝ) * (βs * tailH)) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show L - ℓ - 1 ≤ L - ℓ by omega))
        (by positivity)))
  have h1 := hs_rel ℓ hℓ1 hℓL.le
  have h2 := hs_rel (ℓ + 1) (by omega) hℓL
  have hsub_eq : L - (ℓ + 1) = L - ℓ - 1 := by omega
  rw [hsub_eq] at h2
  change _ ≤ (w / tailR ℓ) ^ βs - (w / tailR (ℓ + 1)) ^ βs
  rw [h1, h2, ← mul_sub]
  exact le_mul_of_one_le_left hdiff_pos hsL_pow

/-- **Lemma 2.2(2)**: exact top ratio `y_L / (ε₀ Z_L) = exp(β(L) h) * (1 - exp(-β(L) h))`. -/
lemma tailY_top_eq {ε₀ : ℝ} (hε : 0 < ε₀) {L : ℕ} (hL : 1 ≤ L) :
    tailY ε₀ L / (ε₀ * tailZ L) =
      Real.exp (tailBeta L * tailH) * (1 - Real.exp (-(tailBeta L * tailH))) := by
  unfold tailY tailZ
  rw [mul_div_mul_left _ _ hε.ne', sub_div, div_self (Real.exp_pos _).ne', ← Real.exp_sub,
    mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  congr 2
  have heq : L = (L - 1) + 1 := by omega
  conv_lhs => rw [sub_neg_eq_add, heq, tailBigB_succ, ← heq]
  ring

/-- **Lemma 2.2(3)**: `1 / Z_L ≤ exp(β(L) h) * (w / R₁) ^ β(L)` for `w ≥ r_L`. -/
lemma inv_tailZ_le {L : ℕ} (hL : 1 ≤ L) {w : ℝ} (hw : tailR L ≤ w) :
    1 / tailZ L ≤ Real.exp (tailBeta L * tailH) * (w / tailR1) ^ tailBeta L := by
  set βs := tailBeta L
  have hβ_mono {t : ℕ} (ht : t ≤ L) : tailBeta t ≤ βs := by
    simp only [βs, tailBeta]; split_ifs <;> first | omega | norm_num
  have hβ_pos : 0 < βs := by simp only [βs, tailBeta]; split_ifs <;> norm_num
  have hh_pos : 0 < tailH := by unfold tailH; norm_num
  have hR1_pos : 0 < tailR1 := by unfold tailR1 tailP1; exact Real.log_pos (by norm_num)
  have hBL : tailBigB L ≤ βs * tailH + βs * (((L - 1 : ℕ) : ℝ) * tailH) := by
    unfold tailBigB
    calc
      tailH * ∑ t ∈ Icc 1 L, tailBeta t
        ≤ tailH * ∑ _t ∈ Icc 1 L, βs :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun t ht ↦ hβ_mono (mem_Icc.mp ht).2) hh_pos.le
      _ = (L : ℝ) * (βs * tailH) := by
          rw [sum_const, Nat.card_Icc, show L + 1 - 1 = L by omega, nsmul_eq_mul]; ring
      _ = βs * tailH + βs * (((L - 1 : ℕ) : ℝ) * tailH) := by
          rw [Nat.cast_sub hL]; ring
  rw [tailZ, one_div, ← Real.exp_neg, neg_neg]
  calc
    Real.exp (tailBigB L)
      ≤ Real.exp (βs * tailH + βs * (((L - 1 : ℕ) : ℝ) * tailH)) := Real.exp_le_exp.mpr hBL
    _ = Real.exp (βs * tailH) * (tailR L / tailR1) ^ βs := by
        rw [Real.exp_add]; congr 1
        simp only [tailR, mul_div_cancel_left₀ _ hR1_pos.ne']
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
    _ ≤ Real.exp (βs * tailH) * (w / tailR1) ^ βs := by
        have hR_nn : 0 ≤ tailR L / tailR1 :=
          div_nonneg (mul_nonneg hR1_pos.le (Real.exp_pos _).le) hR1_pos.le
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hR_nn (div_le_div_of_nonneg_right hw hR1_pos.le) hβ_pos.le)
          (Real.exp_pos _).le

end Erdos542

end
