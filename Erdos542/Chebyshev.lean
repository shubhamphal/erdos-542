module

public import Erdos542.Dual
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Erdős Problem 542 — Layer 1 (Part II): Elementary Diamond–Erdős Chebyshev Bounds (Section 3)

Pure Mathlib (`0` `sorry`, `0` `native_decide`, `0` custom axioms). Formalizes:

* **Lemma 3.1 (`stirling_logFact_bounds`)**: six-line Stirling bracket for
  `T(y) = ∑_{1 ≤ m ≤ y} log m = log(⌊y⌋₊!)` on `(0, ∞)`.
* **Lemma 3.2 (`psi_cheb30_le`, `psi_le_log4_mul`)**: elementary period-30 Chebyshev bound
  `ψ(x) ≤ (11056/10000) x + (3/4) (log⁺ x)² + 4 log⁺ x + 5` and global `ψ(x) ≤ (log 4) x` for all
  `x > 0`.
* **Proposition 3.3 (`diamond_erdos_running_max`, `psi_tiers_of_cert`)**: exact one-shot
  running-extremum Diamond–Erdős inequalities, full soundness of `Cert.checkDiamondErdos = true`,
  and the four certified Chebyshev tiers:
  - Tier 0 (`x ≥ 312_500`): `(960/1000) x ≤ ψ(x) ≤ (1036/1000) x`,
  - Tier 1 (`x ≥ 31_250_000`): `(991/1000) x ≤ ψ(x) ≤ (10094/10000) x`,
  - Tier 2 (`x ≥ 125_000_000`): `(993/1000) x ≤ ψ(x) ≤ (10074/10000) x`,
  - Tier 3 (`x ≥ 10^14`): `(994/1000) x ≤ ψ(x) ≤ (10064/10000) x`.
-/

@[expose] public section

open Finset

namespace Erdos542

/-- Chebyshev's second function `ψ(x) = ∑_{1 ≤ n ≤ x} Λ(n)`. -/
noncomputable def psiFn (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

/-- Factorial log-sum `T(x) = ∑_{1 ≤ m ≤ x} log m = log(⌊x⌋₊!)`. -/
noncomputable def logFactFn (x : ℝ) : ℝ :=
  ∑ m ∈ Icc 1 ⌊x⌋₊, Real.log (m : ℝ)

/-- Positive part of logarithm `log⁺ x = max 0 (log x)`. -/
noncomputable def logPos (x : ℝ) : ℝ :=
  max 0 (Real.log x)

lemma psiFn_nonneg (x : ℝ) : 0 ≤ psiFn x :=
  sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

lemma psiFn_mono {x y : ℝ} (hxy : x ≤ y) : psiFn x ≤ psiFn y :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono hxy))
    fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

lemma psiFn_eq_zero_of_lt_one {x : ℝ} (hx : x < 1) : psiFn x = 0 := by
  unfold psiFn
  rcases le_or_gt x 0 with hx0 | hx0
  · simp [Nat.floor_eq_zero.mpr (lt_of_le_of_lt hx0 one_pos)]
  · simp [Nat.floor_eq_zero.mpr hx]

lemma logFactFn_eq_log_factorial (x : ℝ) :
    logFactFn x = Real.log (Nat.factorial ⌊x⌋₊ : ℝ) := by
  unfold logFactFn
  generalize ⌊x⌋₊ = N
  induction N with
  | zero => simp
  | succ k ih =>
    have hsp : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    rw [hsp, sum_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

/-- Classical divisor identity `T(y) = ∑_{1 ≤ n ≤ y} Λ(n) * ⌊y / n⌋₊` for `y ≥ 0`. -/
lemma logFactFn_eq_sum_vonMangoldt {y : ℝ} (_hy : 0 ≤ y) :
    logFactFn y = ∑ n ∈ Icc 1 ⌊y⌋₊,
      ArithmeticFunction.vonMangoldt n * ((⌊y⌋₊ / n : ℕ) : ℝ) := by
  unfold logFactFn
  set N := ⌊y⌋₊
  calc
    ∑ m ∈ Icc 1 N, Real.log (m : ℝ)
      = ∑ m ∈ Icc 1 N, ∑ n ∈ Nat.divisors m, ArithmeticFunction.vonMangoldt n :=
        sum_congr rfl fun m _ ↦ ArithmeticFunction.vonMangoldt_sum.symm
    _ = ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
          if n ∣ m then ArithmeticFunction.vonMangoldt n else 0 := by
        refine sum_congr rfl fun m hm ↦ ?_
        obtain ⟨hm1, hmN⟩ := mem_Icc.mp hm
        rw [← sum_filter]
        congr 1; ext n
        simp only [Nat.mem_divisors, mem_filter, mem_Icc]
        exact ⟨fun ⟨hd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd hm1, (Nat.le_of_dvd hm1 hd).trans hmN⟩, hd⟩,
          fun ⟨_, hd⟩ ↦ ⟨hd, by omega⟩⟩
    _ = ∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n * ((N / n : ℕ) : ℝ) := by
        rw [sum_comm]
        refine sum_congr rfl fun n hn ↦ ?_
        obtain ⟨hn1, _⟩ := mem_Icc.mp hn
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        congr 2
        have hbij : ((Icc 1 N).filter (fun m ↦ n ∣ m)).card = (Icc 1 (N / n)).card :=
          card_nbij' (fun m ↦ m / n) (fun k ↦ n * k)
            (fun m hm ↦ by
              obtain ⟨hmI, hd⟩ := mem_filter.mp (mem_coe.mp hm)
              obtain ⟨hm1, hmN⟩ := mem_Icc.mp hmI
              obtain ⟨k, rfl⟩ := hd
              have hk1 : 1 ≤ k := by
                rcases Nat.eq_zero_or_pos k with rfl | h
                · simp at hm1
                · exact h
              refine mem_coe.mpr (mem_Icc.mpr ⟨?_, Nat.div_le_div_right hmN⟩)
              dsimp only; rwa [Nat.mul_div_cancel_left k hn1])
            (fun k hk ↦ by
              obtain ⟨hk1, hkN⟩ := mem_Icc.mp (mem_coe.mp hk)
              exact mem_coe.mpr (mem_filter.mpr
                ⟨mem_Icc.mpr ⟨Nat.mul_pos hn1 hk1,
                  (Nat.mul_le_mul_left n hkN).trans (Nat.mul_div_le N n)⟩, dvd_mul_right n k⟩))
            (fun m hm ↦ Nat.mul_div_cancel' (mem_filter.mp (mem_coe.mp hm)).2)
            (fun k _ ↦ Nat.mul_div_cancel_left k hn1)
        rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]

lemma floor_div_nat_eq {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    ⌊x / (d : ℝ)⌋₊ = ⌊x⌋₊ / d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    refine le_antisymm ?_ ?_
    · refine (Nat.le_div_iff_mul_le hd).mpr ?_
      refine Nat.le_floor ?_
      have h := Nat.floor_le (div_nonneg hx hd_pos.le)
      rw [le_div_iff₀ hd_pos] at h
      exact_mod_cast h
    · refine Nat.le_floor ?_
      rw [le_div_iff₀ hd_pos]
      have h1 : ((⌊x⌋₊ / d : ℕ) : ℝ) * (d : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ d
      exact h1.trans (Nat.floor_le hx)

/-- **Lemma 3.1 (Stirling bracket for `T(y)`)**: for all `y > 0`,
`-(1/2) log⁺ y ≤ T(y) - (y log y - y) ≤ (1/2) log⁺ y + 1`. -/
lemma stirling_logFact_bounds {y : ℝ} (hy : 0 < y) :
    -(1 / 2 : ℝ) * logPos y ≤ logFactFn y - (y * Real.log y - y) ∧
    logFactFn y - (y * Real.log y - y) ≤ (1 / 2 : ℝ) * logPos y + 1 := by
  by_cases hy1 : y < 1
  · have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy1
    have hT : logFactFn y = 0 := by simp [logFactFn, hfl]
    have hlog : Real.log y < 0 := Real.log_neg hy hy1
    have hlp : logPos y = 0 := max_eq_left hlog.le
    rw [hT, hlp, mul_zero, mul_zero, zero_add, zero_sub]
    refine ⟨by nlinarith, ?_⟩
    have hexp := Real.add_one_le_exp (-Real.log y)
    rw [Real.exp_neg, Real.exp_log hy] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp hy.le
    rw [mul_inv_cancel₀ hy.ne'] at hmul
    nlinarith
  · push Not at hy1
    have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
    have hlp : logPos y = Real.log y := max_eq_right hlog_nn
    rw [hlp, logFactFn_eq_log_factorial]
    set N := ⌊y⌋₊
    have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hy1)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hNy : (N : ℝ) ≤ y := Nat.floor_le hy.le
    have hyN1 : y < (N : ℝ) + 1 := Nat.lt_floor_add_one y
    have hf_inc {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
        a * Real.log a - a ≤ b * Real.log b - b ∧
        (b * Real.log b - b) - (a * Real.log a - a) ≤ (b - a) * Real.log b := by
      have ha_pos : 0 < a := lt_of_lt_of_le one_pos ha
      have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
      have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
      rw [Real.log_div ha_pos.ne' hb_pos.ne'] at h1
      have hmb := mul_le_mul_of_nonneg_left h1 hb_pos.le
      have heb : b * (a / b - 1) = a - b := by field_simp
      rw [heb] at hmb
      have hdiff_ab : (0 : ℝ) ≤ (b - a) * Real.log a :=
        mul_nonneg (by linarith) (Real.log_nonneg ha)
      refine ⟨by linarith, ?_⟩
      have h2 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
      rw [Real.log_div hb_pos.ne' ha_pos.ne'] at h2
      have hma := mul_le_mul_of_nonneg_left h2 ha_pos.le
      have hea : a * (b / a - 1) = b - a := by field_simp
      rw [hea] at hma
      nlinarith
    refine ⟨?_, ?_⟩
    · -- Lower bound from Stirling.le_factorial_stirling
      have hst := Stirling.le_factorial_stirling N
      have hpi : (2 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
      have hlog_st := Real.log_le_log (by positivity) hst
      rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
        Real.log_pow, Real.log_div hN_pos.ne' (Real.exp_pos 1).ne', Real.log_exp,
        Real.log_mul (by positivity) hN_pos.ne'] at hlog_st
      have hgap : (y * Real.log y - y) - ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ)) ≤ Real.log y :=
        (hf_inc (by exact_mod_cast hN1) hNy).2.trans
          (mul_le_of_le_one_left hlog_nn (by linarith))
      have hyN_le : y / (N : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hN_pos]
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        linarith
      have hlog_yn : Real.log y - Real.log (N : ℝ) ≤ Real.log (2 * Real.pi) := by
        rw [← Real.log_div hy.ne' hN_pos.ne']
        exact Real.log_le_log (div_pos hy hN_pos) (hyN_le.trans hpi.le)
      linarith
    · -- Upper bound by induction on N using log_succ_div_bounds m 0
      have hN_ub : ∀ m : ℕ, 1 ≤ m →
          Real.log (Nat.factorial m : ℝ) ≤
            (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + (1 / 2 : ℝ) * Real.log (m : ℝ) + 1 := by
        intro m hm
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
        clear hm
        induction k with
        | zero => simp
        | succ j ih =>
          set n := 1 + j
          have hn1 : 1 ≤ n := by omega
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          have hstep := (log_succ_div_bounds hn1 0).1
          simp only [range_one, sum_singleton, Nat.mul_zero, zero_add, pow_one, one_mul] at hstep
          have hz_pos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
          have hmul :=
            mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ (n : ℝ) + 1 / 2 by positivity)
          have hlhs : ((n : ℝ) + 1 / 2) * (2 / ((2 * n + 1 : ℕ) : ℝ)) = 1 := by
            push_cast; field_simp
          rw [hlhs, Real.log_div (by positivity) hn_pos.ne'] at hmul
          have hfac : Real.log (Nat.factorial (n + 1) : ℝ) =
              Real.log (Nat.factorial n : ℝ) + Real.log ((n + 1 : ℕ) : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul,
              Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
              add_comm]
          change Real.log (Nat.factorial (n + 1) : ℝ) ≤
            ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) +
              (1 / 2 : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) + 1
          rw [hfac]
          have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
          have hmul' : 1 ≤ ((n : ℝ) + 1 / 2) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
            rwa [hcast] at hmul
          rw [hcast]; linarith
      have h1 := hN_ub N hN1
      have h2 := (hf_inc (by exact_mod_cast hN1) hNy).1
      have h3 : Real.log (N : ℝ) ≤ Real.log y := Real.log_le_log hN_pos hNy
      linarith

/-- **Lemma 3.2(a) (Elementary Chebyshev period-30 upper bound)**:
`ψ(x) ≤ (11056/10000) x + (3/4) (log⁺ x)² + 4 log⁺ x + 5` for all `x > 0`. -/
lemma psi_cheb30_le {x : ℝ} (hx : 0 < x) :
    psiFn x ≤ (11056 / 10000 : ℝ) * x + (3 / 4 : ℝ) * (logPos x) ^ 2 + 4 * logPos x + 5 := by
  by_cases hx1 : x < 1
  · rw [psiFn_eq_zero_of_lt_one hx1]
    have : 0 ≤ logPos x := le_max_left _ _
    positivity
  · push Not at hx1
    let g30 (m : ℕ) : ℤ := (m : ℤ) - (m / 2 : ℕ) - (m / 3 : ℕ) - (m / 5 : ℕ) + (m / 30 : ℕ)
    have hg30_per (m : ℕ) : g30 (m + 30) = g30 m := by
      simp only [g30]
      have h2 : (m + 30) / 2 = m / 2 + 15 := by omega
      have h3 : (m + 30) / 3 = m / 3 + 10 := by omega
      have h5 : (m + 30) / 5 = m / 5 + 6 := by omega
      have h30 : (m + 30) / 30 = m / 30 + 1 := by omega
      rw [h2, h3, h5, h30]; push_cast; ring
    have hg30_mod (m : ℕ) : g30 m = g30 (m % 30) := by
      have hrec : ∀ q r : ℕ, g30 (r + 30 * q) = g30 r := by
        intro q r; induction q with
        | zero => simp
        | succ k ih => rw [show r + 30 * (k + 1) = (r + 30 * k) + 30 by omega, hg30_per, ih]
      conv_lhs => rw [← Nat.div_add_mod m 30, add_comm]
      exact hrec (m / 30) (m % 30)
    have hg30_nn (m : ℕ) : 0 ≤ g30 m := by
      rw [hg30_mod]
      have hlt : m % 30 < 30 := Nat.mod_lt m (by decide)
      have hchk : ∀ r : Fin 30, 0 ≤ g30 r.1 := by decide
      exact hchk ⟨m % 30, hlt⟩
    have hg30_one {m : ℕ} (h1 : 1 ≤ m) (h5 : m ≤ 5) : g30 m = 1 := by
      have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    -- Single-step inequality: ψ(y) - ψ(y/6) ≤ (9213/10000) y + (5/2) log y + 2 for y ≥ 1
    have hstep {y : ℝ} (hy : 1 ≤ y) :
        psiFn y - psiFn (y / 6) ≤ (9213 / 10000 : ℝ) * y + (5 / 2 : ℝ) * Real.log y + 2 := by
      have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
      let U : ℝ := logFactFn y - logFactFn (y / 2) - logFactFn (y / 3) -
        logFactFn (y / 5) + logFactFn (y / 30)
      have hsum_d (d : ℕ) (hd : 1 ≤ d) :
          logFactFn (y / (d : ℝ)) =
            ∑ n ∈ Icc 1 ⌊y⌋₊,
              ArithmeticFunction.vonMangoldt n * ((⌊y⌋₊ / n / d : ℕ) : ℝ) := by
        rw [logFactFn_eq_sum_vonMangoldt (by positivity), floor_div_nat_eq hy0.le d]
        have hsub : Icc 1 (⌊y⌋₊ / d) ⊆ Icc 1 ⌊y⌋₊ := Icc_subset_Icc_right (Nat.div_le_self _ d)
        rw [sum_subset hsub (fun n hn hnot ↦ by
          have hgt : ⌊y⌋₊ / d < n := by
            simp only [mem_Icc] at hn hnot; omega
          have h0 : ⌊y⌋₊ / d / n = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hgt)
          rw [h0, Nat.cast_zero, mul_zero])]
        refine sum_congr rfl fun n _ ↦ by
          rw [Nat.div_div_eq_div_mul, mul_comm d n, ← Nat.div_div_eq_div_mul]
      have hU_eq : U = ∑ n ∈ Icc 1 ⌊y⌋₊,
          ArithmeticFunction.vonMangoldt n * (g30 (⌊y⌋₊ / n) : ℝ) := by
        simp only [U]
        rw [logFactFn_eq_sum_vonMangoldt hy0.le,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, hsum_d 2 (by decide),
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, hsum_d 3 (by decide),
          show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, hsum_d 5 (by decide),
          show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, hsum_d 30 (by decide)]
        simp only [← sum_sub_distrib, ← sum_add_distrib, g30]
        refine sum_congr rfl fun n _ ↦ by
          simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]; ring
      have hpsi_le_U : psiFn y - psiFn (y / 6) ≤ U := by
        rw [hU_eq]; unfold psiFn
        have hsub6 : Icc 1 ⌊y / 6⌋₊ ⊆ Icc 1 ⌊y⌋₊ :=
          Icc_subset_Icc_right (Nat.floor_mono (by linarith))
        rw [← sum_sdiff hsub6, add_sub_cancel_right]
        calc
          ∑ n ∈ Icc 1 ⌊y⌋₊ \ Icc 1 ⌊y / 6⌋₊, ArithmeticFunction.vonMangoldt n
            = ∑ n ∈ Icc 1 ⌊y⌋₊ \ Icc 1 ⌊y / 6⌋₊,
                ArithmeticFunction.vonMangoldt n * (g30 (⌊y⌋₊ / n) : ℝ) := by
              refine sum_congr rfl fun n hn ↦ ?_
              obtain ⟨hn1, hn2⟩ := mem_sdiff.mp hn
              obtain ⟨h1n, hny⟩ := mem_Icc.mp hn1
              have hgt6 : ⌊y⌋₊ / 6 < n := by
                have hfl6 : ⌊y / 6⌋₊ = ⌊y⌋₊ / 6 := by
                  simpa using floor_div_nat_eq hy0.le 6
                rw [hfl6, mem_Icc] at hn2; omega
              have hq1 : 1 ≤ ⌊y⌋₊ / n := (Nat.le_div_iff_mul_le h1n).mpr (by omega)
              have hq5 : ⌊y⌋₊ / n ≤ 5 := by
                by_contra! h6
                have : 6 * n ≤ ⌊y⌋₊ := (Nat.le_div_iff_mul_le h1n).mp h6
                have : n ≤ ⌊y⌋₊ / 6 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
                omega
              rw [hg30_one hq1 hq5, Int.cast_one, mul_one]
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset fun n _ _ ↦
              mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
                (by exact_mod_cast hg30_nn (⌊y⌋₊ / n))
      -- Bound U from above using Lemma 3.1
      have hlp_le (d : ℝ) (hd : 1 ≤ d) : logPos (y / d) ≤ Real.log y :=
        max_le (Real.log_nonneg hy)
          (Real.log_le_log (div_pos hy0 (by linarith)) (div_le_self hy0.le hd))
      have h1 := (stirling_logFact_bounds hy0).2
      have h2 := (stirling_logFact_bounds (show 0 < y / 2 by positivity)).1
      have h3 := (stirling_logFact_bounds (show 0 < y / 3 by positivity)).1
      have h5 := (stirling_logFact_bounds (show 0 < y / 5 by positivity)).1
      have h30 := (stirling_logFact_bounds (show 0 < y / 30 by positivity)).2
      let c30 : ℝ := (1 / 2) * Real.log 2 + (1 / 3) * Real.log 3 +
        (1 / 5) * Real.log 5 - (1 / 30) * Real.log 30
      have hmain_id : (y * Real.log y - y) -
          (y / 2 * Real.log (y / 2) - y / 2) -
          (y / 3 * Real.log (y / 3) - y / 3) -
          (y / 5 * Real.log (y / 5) - y / 5) +
          (y / 30 * Real.log (y / 30) - y / 30) = c30 * y := by
        rw [Real.log_div hy0.ne' (by norm_num), Real.log_div hy0.ne' (by norm_num),
          Real.log_div hy0.ne' (by norm_num), Real.log_div hy0.ne' (by norm_num)]
        simp only [c30]; ring
      have hc30_lt : c30 ≤ 9213 / 10000 := by
        have hlog30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
          rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)]
        simp only [c30, hlog30]
        linarith [log_two_tight.2, log_three_tight.2, log_five_tight.2]
      have hlp1 : logPos y = Real.log y := max_eq_right (Real.log_nonneg hy)
      have hU_ub : U ≤ c30 * y + (5 / 2 : ℝ) * Real.log y + 2 := by
        dsimp only [U]
        linarith [h1, h2, h3, h5, h30, hmain_id, hlp1,
          hlp_le 2 (by norm_num), hlp_le 3 (by norm_num),
          hlp_le 5 (by norm_num), hlp_le 30 (by norm_num)]
      exact hpsi_le_U.trans (hU_ub.trans (by nlinarith))
    -- Telescope ψ(x / 6^r) - ψ(x / 6^(r+1)) for r = 0, …, K
    have hlog6 : (7 / 4 : ℝ) < Real.log 6 ∧ Real.log 6 < 9 / 5 := by
      have : Real.log 6 = Real.log 2 + Real.log 3 := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      rw [this]
      exact ⟨by linarith [log_two_tight.1, log_three_tight.1],
        by linarith [log_two_tight.2, log_three_tight.2]⟩
    have hlog6_pos : 0 < Real.log 6 := by linarith [hlog6.1]
    set L := Real.log x
    have hL_nn : 0 ≤ L := Real.log_nonneg hx1
    have hlp : logPos x = L := max_eq_right hL_nn
    set u := L / Real.log 6
    have hu_nn : 0 ≤ u := div_nonneg hL_nn hlog6_pos.le
    set K := ⌊u⌋₊
    have hK_le : (K : ℝ) ≤ u := Nat.floor_le hu_nn
    have hu_lt : u < (K : ℝ) + 1 := Nat.lt_floor_add_one u
    have hxr_ge1 (r : ℕ) (hr : r ≤ K) : 1 ≤ x / (6 : ℝ) ^ r := by
      rw [one_le_div (by positivity)]
      have hrlog : (r : ℝ) * Real.log 6 ≤ L := by
        have hru : (r : ℝ) ≤ u := (show (r : ℝ) ≤ K by exact_mod_cast hr).trans hK_le
        have := mul_le_mul_of_nonneg_right hru hlog6_pos.le
        rwa [div_mul_cancel₀ _ hlog6_pos.ne'] at this
      calc
        (6 : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log 6) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
        _ ≤ Real.exp L := Real.exp_le_exp.mpr hrlog
        _ = x := Real.exp_log hx
    have hxK1_lt1 : x / (6 : ℝ) ^ (K + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      have hrlog : L < ((K + 1 : ℕ) : ℝ) * Real.log 6 := by
        have := mul_lt_mul_of_pos_right hu_lt hlog6_pos
        rw [div_mul_cancel₀ _ hlog6_pos.ne'] at this
        push_cast; exact this
      calc
        x = Real.exp L := (Real.exp_log hx).symm
        _ < Real.exp (((K + 1 : ℕ) : ℝ) * Real.log 6) := Real.exp_lt_exp.mpr hrlog
        _ = (6 : ℝ) ^ (K + 1) := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    have htele : psiFn x - psiFn (x / (6 : ℝ) ^ (K + 1)) =
        ∑ r ∈ range (K + 1), (psiFn (x / (6 : ℝ) ^ r) - psiFn (x / (6 : ℝ) ^ (r + 1))) := by
      have hgen : ∀ m : ℕ, psiFn x - psiFn (x / (6 : ℝ) ^ (m + 1)) =
          ∑ r ∈ range (m + 1), (psiFn (x / (6 : ℝ) ^ r) - psiFn (x / (6 : ℝ) ^ (r + 1))) := by
        intro m; induction m with
        | zero => simp
        | succ j ih => rw [sum_range_succ, ← ih]; ring
      exact hgen K
    rw [psiFn_eq_zero_of_lt_one hxK1_lt1, sub_zero] at htele
    have hgeom : ∑ r ∈ range (K + 1), ((1 / 6 : ℝ)) ^ r ≤ 6 / 5 := by
      have hid : ∀ m : ℕ, (1 - (1 / 6 : ℝ)) * ∑ r ∈ range (m + 1), ((1 / 6 : ℝ)) ^ r =
          1 - ((1 / 6 : ℝ)) ^ (m + 1) := by
        intro m; induction m with
        | zero => norm_num
        | succ j ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
      have := hid K
      have hnn : (0 : ℝ) ≤ (1 / 6 : ℝ) ^ (K + 1) := by positivity
      linarith
    have harith : ∑ r ∈ range (K + 1), (r : ℝ) = ((K : ℝ) + 1) * (K : ℝ) / 2 := by
      have hgen : ∀ m : ℕ, ∑ r ∈ range (m + 1), (r : ℝ) = ((m : ℝ) + 1) * (m : ℝ) / 2 := by
        intro m; induction m with
        | zero => simp
        | succ j ih => rw [sum_range_succ, ih]; push_cast; ring
      exact hgen K
    have hsum_ub : psiFn x ≤
        (9213 / 10000 : ℝ) * x * (∑ r ∈ range (K + 1), ((1 / 6 : ℝ)) ^ r) +
        (5 / 2 : ℝ) * ((K : ℝ) + 1) * (L - (K : ℝ) / 2 * Real.log 6) +
        2 * ((K : ℝ) + 1) := by
      rw [htele]
      calc
        ∑ r ∈ range (K + 1), (psiFn (x / (6 : ℝ) ^ r) - psiFn (x / (6 : ℝ) ^ (r + 1)))
          ≤ ∑ r ∈ range (K + 1),
              ((9213 / 10000 : ℝ) * (x / (6 : ℝ) ^ r) +
                (5 / 2 : ℝ) * Real.log (x / (6 : ℝ) ^ r) + 2) := by
            refine sum_le_sum fun r hr ↦ ?_
            have h := hstep (hxr_ge1 r (Nat.le_of_lt_succ (mem_range.mp hr)))
            simpa only [div_div, ← pow_succ] using h
        _ = _ := by
            simp only [sum_add_distrib]
            have hA : ∑ r ∈ range (K + 1), (9213 / 10000 : ℝ) * (x / (6 : ℝ) ^ r) =
                (9213 / 10000 : ℝ) * x * ∑ r ∈ range (K + 1), ((1 / 6 : ℝ)) ^ r := by
              rw [mul_sum]; refine sum_congr rfl fun r _ ↦ by rw [one_div_pow]; ring
            have hB : ∑ r ∈ range (K + 1), (5 / 2 : ℝ) * Real.log (x / (6 : ℝ) ^ r) =
                (5 / 2 : ℝ) * ((K : ℝ) + 1) * (L - (K : ℝ) / 2 * Real.log 6) := by
              have hpt : ∀ r ∈ range (K + 1),
                  (5 / 2 : ℝ) * Real.log (x / (6 : ℝ) ^ r) =
                    (5 / 2 : ℝ) * L - ((5 / 2 : ℝ) * Real.log 6) * (r : ℝ) := fun r _ ↦ by
                rw [Real.log_div hx.ne' (by positivity), Real.log_pow]; ring
              rw [sum_congr rfl hpt, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
                ← mul_sum, harith]; push_cast; ring
            have hC : ∑ _r ∈ range (K + 1), (2 : ℝ) = 2 * ((K : ℝ) + 1) := by
              rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
            rw [hA, hB, hC]
    have hquad : ((K : ℝ) + 1) * (L - (K : ℝ) / 2 * Real.log 6) ≤
        L ^ 2 / (2 * Real.log 6) + L + Real.log 6 / 2 := by
      have hLu : L = u * Real.log 6 := (div_mul_cancel₀ L hlog6_pos.ne').symm
      have h1 : L - (K : ℝ) / 2 * Real.log 6 ≤ ((u + 1) / 2) * Real.log 6 := by
        rw [hLu]; nlinarith
      have h2 : ((K : ℝ) + 1) * (L - (K : ℝ) / 2 * Real.log 6) ≤
          (u + 1) * (((u + 1) / 2) * Real.log 6) :=
        mul_le_mul (by linarith) h1 (by rw [hLu]; nlinarith) (by linarith)
      have h3 : (u + 1) * (((u + 1) / 2) * Real.log 6) =
          L ^ 2 / (2 * Real.log 6) + L + Real.log 6 / 2 := by
        simp only [u]; field_simp; ring
      linarith
    have h54 : (5 : ℝ) / (4 * Real.log 6) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [hlog6.1]
    have h2l : (2 : ℝ) / Real.log 6 ≤ 8 / 7 := by
      rw [div_le_div_iff₀ hlog6_pos (by norm_num)]; linarith [hlog6.1]
    have hterm1 : (9213 / 10000 : ℝ) * x * (∑ r ∈ range (K + 1), ((1 / 6 : ℝ)) ^ r) ≤
        (11056 / 10000 : ℝ) * x := by
      have := mul_le_mul_of_nonneg_left hgeom (show (0 : ℝ) ≤ (9213 / 10000) * x by positivity)
      linarith
    have hterm2 : (5 / 2 : ℝ) * (L ^ 2 / (2 * Real.log 6)) ≤ (3 / 4 : ℝ) * L ^ 2 := by
      have : (5 / 2 : ℝ) * (L ^ 2 / (2 * Real.log 6)) = (5 / (4 * Real.log 6)) * L ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h54 (sq_nonneg L)
    have hterm3 : 2 * ((K : ℝ) + 1) ≤ (8 / 7 : ℝ) * L + 2 := by
      have h2u : 2 * u ≤ (8 / 7 : ℝ) * L := by
        have : 2 * u = (2 / Real.log 6) * L := by simp only [u]; ring
        rw [this]; exact mul_le_mul_of_nonneg_right h2l hL_nn
      linarith
    rw [hlp]
    linarith [hlog6.2]

private lemma psiFn_nat_le_log_lcm (n : ℕ) :
    psiFn (n : ℝ) ≤ Real.log (((Icc 1 n).lcm id : ℕ) : ℝ) := by
  classical
  unfold psiFn
  rw [Nat.floor_natCast]
  set M : ℕ := (Icc 1 n).lcm id
  have hM_pos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    obtain ⟨k, hk, hk0⟩ := Finset.lcm_eq_zero_iff.mp h0
    simp only [id, mem_Icc] at hk hk0; omega
  -- Restrict to prime powers k = p^e ∈ Icc 1 n; each divides M, so e ≤ M.factorization p
  have hpp : ∑ k ∈ Icc 1 n, ArithmeticFunction.vonMangoldt k =
      ∑ p ∈ (Icc 1 n).filter Nat.Prime,
        ∑ k ∈ (Icc 1 n).filter (fun k ↦ ∃ e ≥ 1, k = p ^ e), Real.log (p : ℝ) := by
    have hflt : ∑ k ∈ Icc 1 n, ArithmeticFunction.vonMangoldt k =
        ∑ k ∈ (Icc 1 n).filter IsPrimePow, ArithmeticFunction.vonMangoldt k := by
      rw [sum_filter]
      refine sum_congr rfl fun k _ ↦ ?_
      split_ifs with h
      · rfl
      · exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h
    rw [hflt]
    let P := (Icc 1 n).filter Nat.Prime
    let F (p : ℕ) := (Icc 1 n).filter (fun k ↦ ∃ e ≥ 1, k = p ^ e)
    have hdisj : (P : Set ℕ).PairwiseDisjoint F := by
      intro p₁ hp₁ p₂ hp₂ hne
      have hpr1 := (mem_filter.mp (mem_coe.mp hp₁)).2
      have hpr2 := (mem_filter.mp (mem_coe.mp hp₂)).2
      refine disjoint_left.mpr fun k hk₁ hk₂ ↦ hne ?_
      obtain ⟨_, e₁, he₁, rfl⟩ := mem_filter.mp hk₁
      obtain ⟨_, e₂, _, heq⟩ := mem_filter.mp hk₂
      have hd : p₁ ∣ p₂ ^ e₂ := heq ▸ dvd_pow_self p₁ (by omega)
      exact ((hpr2.dvd_iff_eq hpr1.ne_one).mp (hpr1.dvd_of_dvd_pow hd)).symm
    have hbiU : P.biUnion F = (Icc 1 n).filter IsPrimePow := by
      ext k; simp only [P, F, mem_biUnion, mem_filter, mem_Icc]
      refine ⟨fun ⟨p, ⟨_, hpr⟩, hkI, e, he1, hke⟩ ↦
          ⟨hkI, hke ▸ hpr.prime.isPrimePow.pow (by omega)⟩,
        fun ⟨hkI, hppk⟩ ↦ ?_⟩
      obtain ⟨p, e, hp, he, rfl⟩ := hppk
      have hpr := hp.nat_prime
      have hple : p ≤ p ^ e := Nat.le_self_pow (by omega) p
      exact ⟨p, ⟨⟨hpr.one_le, hple.trans hkI.2⟩, hpr⟩, hkI, e, he, rfl⟩
    rw [← hbiU, sum_biUnion hdisj]
    refine sum_congr rfl fun p hp ↦ sum_congr rfl fun k hk ↦ ?_
    have hpr := (mem_filter.mp hp).2
    obtain ⟨_, e, he, rfl⟩ := mem_filter.mp hk
    exact ArithmeticFunction.vonMangoldt_apply_pow (by omega) |>.trans
      (ArithmeticFunction.vonMangoldt_apply_prime hpr)
  rw [hpp]
  have hcard_le (p : ℕ) (hp : p ∈ (Icc 1 n).filter Nat.Prime) :
      ((Icc 1 n).filter (fun k ↦ ∃ e ≥ 1, k = p ^ e)).card ≤ M.factorization p := by
    have hpr := (mem_filter.mp hp).2
    let S := (Icc 1 n).filter (fun k ↦ ∃ e ≥ 1, k = p ^ e)
    have hsub : S ⊆ (Icc 1 (M.factorization p)).image (fun e ↦ p ^ e) := by
      intro k hk
      obtain ⟨hkI, e, he1, rfl⟩ := mem_filter.mp hk
      have hdvd : p ^ e ∣ M := Finset.dvd_lcm hkI
      have hle : e ≤ M.factorization p :=
        hpr.pow_dvd_iff_le_factorization (by omega) |>.mp hdvd
      exact mem_image.mpr ⟨e, mem_Icc.mpr ⟨he1, hle⟩, rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by simp))
  calc
    ∑ p ∈ (Icc 1 n).filter Nat.Prime,
        ∑ _k ∈ (Icc 1 n).filter (fun k ↦ ∃ e ≥ 1, k = p ^ e), Real.log (p : ℝ)
      ≤ ∑ p ∈ (Icc 1 n).filter Nat.Prime, (M.factorization p : ℝ) * Real.log (p : ℝ) := by
        refine sum_le_sum fun p hp ↦ ?_
        have hpr := (mem_filter.mp hp).2
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le p hp)
          (Real.log_nonneg (by exact_mod_cast hpr.one_le))
    _ ≤ ∑ p ∈ M.primeFactors, (M.factorization p : ℝ) * Real.log (p : ℝ) := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun p hp _ ↦
          mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le)))
        obtain ⟨hpI, hpr⟩ := mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨hpr, Finset.dvd_lcm hpI, by omega⟩
    _ = Real.log (M : ℝ) := by
        have hfac : ∏ p ∈ M.primeFactors, p ^ (M.factorization p) = M := by
          simpa only [Finsupp.prod, Nat.support_factorization] using
            Nat.prod_factorization_pow_eq_self (show M ≠ 0 by omega)
        conv_rhs => rw [← hfac]
        rw [Nat.cast_prod, Real.log_prod fun p hp ↦ by
          have hpr := (Nat.mem_primeFactors.mp hp).1
          have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
          rw [Nat.cast_pow]; exact pow_ne_zero _ hp_ne]
        refine sum_congr rfl fun p _ ↦ by rw [Nat.cast_pow, Real.log_pow]

/-- Tail-recursive checker verifying `lcm(1, …, n) ≤ 4^n` in `O(n)` steps. -/
private def checkLcmPow4 : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | rem + 1, n, acc, p4 =>
    let acc' := Nat.lcm acc n
    let p4' := 4 * p4
    decide (acc' ≤ p4') && checkLcmPow4 rem (n + 1) acc' p4'

private lemma checkLcmPow4_spec :
    ∀ rem n acc p4 : ℕ, 1 ≤ n →
      acc = (Icc 1 (n - 1)).lcm id → p4 = 4 ^ (n - 1) →
      checkLcmPow4 rem n acc p4 = true →
      ∀ m ∈ Icc n (n + rem - 1), (Icc 1 m).lcm id ≤ 4 ^ m
  | 0, n, _, _, hn, _, _, _ => fun m hm ↦ by have := mem_Icc.mp hm; omega
  | rem + 1, n, acc, p4, hn, hacc, hp4, hok => by
    simp only [checkLcmPow4, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hacc' : Nat.lcm acc n = (Icc 1 n).lcm id := by
      have hsp : Icc 1 n = insert n (Icc 1 (n - 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hsp, lcm_insert, hacc, Nat.lcm_comm]; rfl
    have hp4' : 4 * p4 = 4 ^ n := by
      rw [hp4, ← pow_succ', show n - 1 + 1 = n by omega]
    have ih := checkLcmPow4_spec rem (n + 1) (Nat.lcm acc n) (4 * p4) (by omega)
      (by simpa using hacc') (by simpa using hp4') hok.2
    intro m hm
    obtain ⟨h1, h2⟩ := mem_Icc.mp hm
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · rw [← hacc', ← hp4']; exact hok.1
    · exact ih m (mem_Icc.mpr ⟨hgt, by omega⟩)

/-- Pure-kernel finite verification that `lcm(1, …, n) ≤ 4^n` for `1 ≤ n ≤ 159`. -/
private lemma lcm_Icc_le_four_pow_small :
    ∀ n : ℕ, 1 ≤ n → n ≤ 159 → (Icc 1 n).lcm id ≤ 4 ^ n := by
  have hdec : checkLcmPow4 159 1 1 1 = true := by decide
  intro n hn1 hn159
  exact checkLcmPow4_spec 159 1 1 1 le_rfl (by decide) rfl hdec n (mem_Icc.mpr ⟨hn1, hn159⟩)

/-- **Lemma 3.2(b)**: global bound `ψ(x) ≤ (log 4) x` (`< (13863/10000) x`) for all `x > 0`. -/
lemma psi_le_log4_mul {x : ℝ} (hx : 0 < x) :
    psiFn x ≤ Real.log 4 * x ∧ psiFn x ≤ (13863 / 10000 : ℝ) * x := by
  suffices h : psiFn x ≤ Real.log 4 * x from
    ⟨h, h.trans (mul_le_mul_of_nonneg_right (by linarith [log_four_bounds.2]) hx.le)⟩
  by_cases hx160 : x < 160
  · set n := ⌊x⌋₊
    rcases Nat.eq_zero_or_pos n with h0 | hn1
    · have : psiFn x = 0 := by simp [psiFn, n, h0]
      rw [this]; exact mul_nonneg (Real.log_nonneg (by norm_num)) hx.le
    · have hn159 : n ≤ 159 := by
        by_contra! h160
        have : (160 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h160
        linarith [Nat.floor_le hx.le]
      have hlcm : ((Icc 1 n).lcm id : ℕ) ≤ 4 ^ n := lcm_Icc_le_four_pow_small n hn1 hn159
      have hpos : 0 < ((Icc 1 n).lcm id : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ by
        obtain ⟨k, hk, hk0⟩ := Finset.lcm_eq_zero_iff.mp h0
        simp only [id, mem_Icc] at hk hk0; omega
      have h1 : psiFn x = psiFn (n : ℝ) := by simp [psiFn, n]
      rw [h1]
      calc
        psiFn (n : ℝ) ≤ Real.log (((Icc 1 n).lcm id : ℕ) : ℝ) := psiFn_nat_le_log_lcm n
        _ ≤ Real.log ((4 : ℝ) ^ n) :=
            Real.log_le_log (Nat.cast_pos.mpr hpos) (by exact_mod_cast hlcm)
        _ = Real.log 4 * (n : ℝ) := by rw [Real.log_pow, mul_comm]
        _ ≤ Real.log 4 * x :=
            mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) (Real.log_nonneg (by norm_num))
  · push Not at hx160
    have hch := psi_cheb30_le hx
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlp : logPos x = Real.log x := max_eq_right hlog_pos.le
    rw [hlp] at hch
    -- Show ((3/4) L² + 4 L + 5) / x ≤ ((3/4) L₀² + 4 L₀ + 5) / 160 for x ≥ 160 (L = log x ≥ 5)
    have hlog160 : (5 : ℝ) < Real.log 160 ∧ Real.log 160 < 51 / 10 := by
      have : Real.log (160 : ℝ) = 5 * Real.log 2 + Real.log 5 := by
        rw [show (160 : ℝ) = (2 : ℝ) ^ (5 : ℕ) * 5 by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        norm_num
      rw [this]
      exact ⟨by linarith [log_two_tight.1, log_five_tight.1],
        by linarith [log_two_tight.2, log_five_tight.2]⟩
    set L₀ := Real.log 160
    set L := Real.log x
    have hLL0 : L₀ ≤ L := Real.log_le_log (by norm_num) hx160
    have hrem_dec : ((3 / 4 : ℝ) * L ^ 2 + 4 * L + 5) / x ≤
        ((3 / 4 : ℝ) * L₀ ^ 2 + 4 * L₀ + 5) / 160 := by
      rw [div_le_div_iff₀ hx (by norm_num)]
      set d := L - L₀
      have hd : 0 ≤ d := sub_nonneg.mpr hLL0
      have hx_eq : x = 160 * Real.exp d := by
        rw [show d = L - L₀ from rfl, Real.exp_sub, Real.exp_log hx,
          Real.exp_log (by norm_num : (0 : ℝ) < 160)]
        ring
      have hexp_ge : 1 + d + d ^ 2 / 2 ≤ Real.exp d := by
        have := sum_le_exp_of_nonneg hd 2
        simp only [sum_range_succ, sum_range_zero, Nat.factorial] at this
        push_cast at this; linarith
      have hLd : L = L₀ + d := by dsimp only [d]; ring
      rw [hx_eq, hLd]
      have hL0_gt : 5 < L₀ := hlog160.1
      have hpoly : ((3 / 4 : ℝ) * (L₀ + d) ^ 2 + 4 * (L₀ + d) + 5) ≤
          ((3 / 4 : ℝ) * L₀ ^ 2 + 4 * L₀ + 5) * (1 + d + d ^ 2 / 2) := by
        have h1 : 0 ≤ d * L₀ ^ 2 := mul_nonneg hd (sq_nonneg L₀)
        have h2 : 0 ≤ d ^ 2 * L₀ ^ 2 := mul_nonneg (sq_nonneg d) (sq_nonneg L₀)
        have h3 : 5 * d ^ 2 ≤ L₀ * d ^ 2 := mul_le_mul_of_nonneg_right hL0_gt.le (sq_nonneg d)
        nlinarith [sq_nonneg d]
      nlinarith
    have hL0_tight : L₀ < 5076 / 1000 := by
      have : Real.log (160 : ℝ) = 5 * Real.log 2 + Real.log 5 := by
        rw [show (160 : ℝ) = (2 : ℝ) ^ (5 : ℕ) * 5 by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
      dsimp only [L₀]; rw [this]; linarith [log_two_tight.2, log_five_tight.2]
    have hrem_val' : ((3 / 4 : ℝ) * L₀ ^ 2 + 4 * L₀ + 5) / 160 ≤ 28 / 100 := by
      have h2 : 0 < L₀ := by linarith [hlog160.1]
      have h3 : L₀ ^ 2 < (5076 / 1000) ^ 2 := sq_lt_sq' (by linarith) hL0_tight
      linarith
    have hmul' := (div_le_iff₀ hx).mp (hrem_dec.trans hrem_val')
    have hl4 : (13862 / 10000 : ℝ) < Real.log 4 := by linarith [log_four_bounds.1]
    nlinarith

/-- Helper: `((3/4) (log x - c)² + 4 (log x - c) + 5) / x` is antitone for `log x ≥ c + 2`. -/
private lemma cheb30_rem_anti {c x₀ x : ℝ} (hx₀ : 1 ≤ x₀) (hxx : x₀ ≤ x)
    (hc : c + 2 ≤ Real.log x₀) :
    let q (u : ℝ) : ℝ := (3 / 4) * u ^ 2 + 4 * u + 5
    q (Real.log x - c) / x ≤ q (Real.log x₀ - c) / x₀ := by
  intro q
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le one_pos hx₀
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀_pos hxx
  rw [div_le_div_iff₀ hx_pos hx₀_pos]
  set u₀ := Real.log x₀ - c
  have hu₀ : 2 ≤ u₀ := by linarith
  set d := Real.log x - Real.log x₀
  have hd : 0 ≤ d := sub_nonneg.mpr (Real.log_le_log hx₀_pos hxx)
  have hx_eq : x = x₀ * Real.exp d := by
    simp only [d, Real.exp_sub, Real.exp_log hx_pos, Real.exp_log hx₀_pos]; field_simp
  have hexp : 1 + d + d ^ 2 / 2 ≤ Real.exp d := by
    have := sum_le_exp_of_nonneg hd 2
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at this
    push_cast at this; linarith
  have hu_eq : Real.log x - c = u₀ + d := by dsimp only [u₀, d]; ring
  rw [hu_eq, hx_eq]
  have hpoly : q (u₀ + d) ≤ q u₀ * (1 + d + d ^ 2 / 2) := by
    dsimp only [q]
    nlinarith [sq_nonneg d, mul_nonneg hd (sq_nonneg (u₀ - 2)),
      mul_nonneg (sq_nonneg d) (sq_nonneg u₀)]
  have hq_nn : 0 ≤ q u₀ := by dsimp only [q]; positivity
  calc
    q (u₀ + d) * x₀ ≤ q u₀ * (1 + d + d ^ 2 / 2) * x₀ :=
      mul_le_mul_of_nonneg_right hpoly hx₀_pos.le
    _ ≤ q u₀ * Real.exp d * x₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hq_nn) hx₀_pos.le
    _ = q u₀ * (x₀ * Real.exp d) := by ring

private lemma log_add_one_div_anti {x₀ x : ℝ} (hx₀ : 1 ≤ x₀) (hxx : x₀ ≤ x) :
    (Real.log x + 1) / x ≤ (Real.log x₀ + 1) / x₀ := by
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le one_pos hx₀
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀_pos hxx
  rw [div_le_div_iff₀ hx_pos hx₀_pos]
  set d := Real.log x - Real.log x₀
  have hd : 0 ≤ d := sub_nonneg.mpr (Real.log_le_log hx₀_pos hxx)
  have hx_eq : x = x₀ * Real.exp d := by
    simp only [d, Real.exp_sub, Real.exp_log hx_pos, Real.exp_log hx₀_pos]; field_simp
  have hexp : 1 + d ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
  have hL : Real.log x = Real.log x₀ + d := by dsimp only [d]; ring
  have hL0 : 0 ≤ Real.log x₀ := Real.log_nonneg hx₀
  rw [hL, hx_eq]
  have h1 : Real.log x₀ + d + 1 ≤ (Real.log x₀ + 1) * (1 + d) := by nlinarith
  have h2 : (Real.log x₀ + 1) * (1 + d) ≤ (Real.log x₀ + 1) * Real.exp d :=
    mul_le_mul_of_nonneg_left hexp (by linarith)
  nlinarith

/-! ### Proposition 3.3(1): Exact Running-Extremum Diamond–Erdős Inequalities -/

/-- **Proposition 3.3(1) (Exact running-extremum Diamond–Erdős inequalities, eqs. (3.3)–(3.4))**. -/
lemma diamond_erdos_running_max {M mcap : ℕ} (hM : 2 ≤ M) (hmcap : M ≤ mcap)
    (a : ℕ → ℝ) (hsum0 : ∑ d ∈ Icc 1 M, a d / (d : ℝ) = 0)
    (hG_small : ∀ m ∈ Icc 1 (M - 1), ∑ d ∈ Icc 1 M, a d * ((m / d : ℕ) : ℝ) = 1)
    (cMin cMax : ℕ → ℝ)
    (hcMin0 : cMin (M - 1) = 0) (hcMax0 : cMax (M - 1) = 0)
    (hG_mid : ∀ m ∈ Icc M mcap,
      cMin m ≤ (∑ d ∈ Icc 1 M, a d * ((m / d : ℕ) : ℝ)) - 1 ∧
      (∑ d ∈ Icc 1 M, a d * ((m / d : ℕ) : ℝ)) - 1 ≤ cMax m)
    (hcMin_tail : cMin (mcap + 1) ≤ -((∑ d ∈ Icc 1 M, max (a d) 0) + 1))
    (hcMax_tail : (∑ d ∈ Icc 1 M, max (-a d) 0) - 1 ≤ cMax (mcap + 1))
    {x : ℝ} (hx : 1 ≤ x) :
    let Apos := ∑ d ∈ Icc 1 M, max (a d) 0
    let Aneg := ∑ d ∈ Icc 1 M, max (-a d) 0
    let c0 := -∑ d ∈ Icc 1 M, a d * Real.log (d : ℝ) / (d : ℝ)
    let δm (j : ℕ) := cMin (j - 1) - cMin j
    let δp (j : ℕ) := cMax j - cMax (j - 1)
    psiFn x ≤ c0 * x + (∑ j ∈ Icc M (mcap + 1), δm j * psiFn (x / (j : ℝ))) +
      ((Apos + Aneg) / 2) * Real.log x + Apos ∧
    c0 * x - (∑ j ∈ Icc M (mcap + 1), δp j * psiFn (x / (j : ℝ))) -
      ((Apos + Aneg) / 2) * Real.log x - Aneg ≤ psiFn x := by
  intro Apos Aneg c0 δm δp
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  let G (m : ℕ) : ℝ := ∑ d ∈ Icc 1 M, a d * ((m / d : ℕ) : ℝ)
  -- Global fractional-part bound -(Apos + 1) ≤ G m - 1 ≤ Aneg - 1
  have hG_glob (m : ℕ) : -(Apos + 1) ≤ G m - 1 ∧ G m - 1 ≤ Aneg - 1 := by
    have hG_eq : G m = -∑ d ∈ Icc 1 M, a d * ((m : ℝ) / (d : ℝ) - ((m / d : ℕ) : ℝ)) := by
      have h0 : ∑ d ∈ Icc 1 M, a d * ((m : ℝ) / (d : ℝ)) = 0 := by
        have : ∑ d ∈ Icc 1 M, a d * ((m : ℝ) / (d : ℝ)) =
            (m : ℝ) * ∑ d ∈ Icc 1 M, a d / (d : ℝ) := by
          rw [mul_sum]; refine sum_congr rfl fun d _ ↦ by ring
        rw [this, hsum0, mul_zero]
      simp only [G, mul_sub, sum_sub_distrib, h0, zero_sub, neg_neg]
    have hfrac (d : ℕ) (hd : d ∈ Icc 1 M) :
        0 ≤ (m : ℝ) / (d : ℝ) - ((m / d : ℕ) : ℝ) ∧
        (m : ℝ) / (d : ℝ) - ((m / d : ℕ) : ℝ) ≤ 1 := by
      have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      refine ⟨sub_nonneg.mpr (nat_div_le_real m d), ?_⟩
      rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
      have : m < (m / d + 1) * d := by
        have hdm := Nat.div_add_mod m d
        have hlt := Nat.mod_lt m hd1
        nlinarith
      have hr : (m : ℝ) ≤ (((m / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast this.le
      linarith
    have hlo : -Apos ≤ G m := by
      rw [hG_eq, neg_le_neg_iff]
      refine sum_le_sum fun d hd ↦ ?_
      obtain ⟨hf0, hf1⟩ := hfrac d hd
      calc
        a d * ((m : ℝ) / d - ((m / d : ℕ) : ℝ))
          ≤ max (a d) 0 * ((m : ℝ) / d - ((m / d : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hf0
        _ ≤ max (a d) 0 * 1 := mul_le_mul_of_nonneg_left hf1 (le_max_right _ _)
        _ = max (a d) 0 := mul_one _
    have hhi : G m ≤ Aneg := by
      rw [hG_eq]
      have : -∑ d ∈ Icc 1 M, a d * ((m : ℝ) / d - ((m / d : ℕ) : ℝ)) =
          ∑ d ∈ Icc 1 M, (-a d) * ((m : ℝ) / d - ((m / d : ℕ) : ℝ)) := by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun d _ ↦ by ring
      rw [this]
      refine sum_le_sum fun d hd ↦ ?_
      obtain ⟨hf0, hf1⟩ := hfrac d hd
      calc
        (-a d) * ((m : ℝ) / d - ((m / d : ℕ) : ℝ))
          ≤ max (-a d) 0 * ((m : ℝ) / d - ((m / d : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hf0
        _ ≤ max (-a d) 0 := mul_le_of_le_one_right (le_max_right _ _) hf1
    exact ⟨by linarith, by linarith⟩
  -- Telescoping identities for δm and δp
  have htele_m (K : ℕ) (hKM : M - 1 ≤ K) :
      ∑ j ∈ Icc M K, δm j = -cMin K := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hKM
    clear hKM
    induction t with
    | zero =>
      rw [Icc_eq_empty (by omega), sum_empty, Nat.add_zero, hcMin0, neg_zero]
    | succ k ih =>
      have hsp : Icc M (M - 1 + (k + 1)) = insert (M - 1 + k + 1) (Icc M (M - 1 + k)) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      rw [hsp, sum_insert (by simp), ih]; simp only [δm, Nat.add_sub_cancel]; ring
  have htele_p (K : ℕ) (hKM : M - 1 ≤ K) :
      ∑ j ∈ Icc M K, δp j = cMax K := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hKM
    clear hKM
    induction t with
    | zero =>
      rw [Icc_eq_empty (by omega), sum_empty, Nat.add_zero, hcMax0]
    | succ k ih =>
      have hsp : Icc M (M - 1 + (k + 1)) = insert (M - 1 + k + 1) (Icc M (M - 1 + k)) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      rw [hsp, sum_insert (by simp), ih]; simp only [δp, Nat.add_sub_cancel]; ring
  -- Pointwise running-extremum bound for all m ≥ 1
  have hG_pw (m : ℕ) (hm : 1 ≤ m) :
      -(∑ j ∈ (Icc M (mcap + 1)).filter (· ≤ m), δm j) ≤ G m - 1 ∧
      G m - 1 ≤ ∑ j ∈ (Icc M (mcap + 1)).filter (· ≤ m), δp j := by
    have hflt : (Icc M (mcap + 1)).filter (· ≤ m) = Icc M (min (mcap + 1) m) := by
      ext j; simp only [mem_filter, mem_Icc, le_min_iff]; omega
    rw [hflt]
    by_cases hmM : m < M
    · have hem : Icc M (min (mcap + 1) m) = ∅ :=
        Icc_eq_empty (by simp only [not_le, min_lt_iff]; exact Or.inr hmM)
      have hGm1 : G m = 1 := hG_small m (mem_Icc.mpr ⟨hm, by omega⟩)
      rw [hem, sum_empty, sum_empty, neg_zero, hGm1, sub_self]
      exact ⟨le_rfl, le_rfl⟩
    · by_cases hmC : m ≤ mcap
      · have hmin : min (mcap + 1) m = m := min_eq_right (by omega)
        rw [hmin, htele_m m (by omega), neg_neg, htele_p m (by omega)]
        exact hG_mid m (mem_Icc.mpr ⟨by omega, hmC⟩)
      · have hmin : min (mcap + 1) m = mcap + 1 := min_eq_left (by omega)
        rw [hmin, htele_m (mcap + 1) (by omega), neg_neg, htele_p (mcap + 1) (by omega)]
        exact ⟨hcMin_tail.trans (hG_glob m).1, (hG_glob m).2.trans hcMax_tail⟩
  -- Identity ∑_{d=1}^M a_d T(x/d) - ψ(x) = ∑_{1 ≤ n ≤ x} Λ(n) (G(⌊x⌋₊/n) - 1)
  have hident : (∑ d ∈ Icc 1 M, a d * logFactFn (x / (d : ℝ))) - psiFn x =
      ∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (G (⌊x⌋₊ / n) - 1) := by
    have hd_eq (d : ℕ) (hd : d ∈ Icc 1 M) :
        logFactFn (x / (d : ℝ)) =
          ∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * ((⌊x⌋₊ / n / d : ℕ) : ℝ) := by
      have hd1 := (mem_Icc.mp hd).1
      rw [logFactFn_eq_sum_vonMangoldt (by positivity), floor_div_nat_eq hx0.le d]
      have hsub : Icc 1 (⌊x⌋₊ / d) ⊆ Icc 1 ⌊x⌋₊ := Icc_subset_Icc_right (Nat.div_le_self _ d)
      rw [sum_subset hsub (fun n hn hnot ↦ by
        have hgt : ⌊x⌋₊ / d < n := by simp only [mem_Icc] at hn hnot; omega
        rw [Nat.div_eq_zero_iff.mpr (Or.inr hgt), Nat.cast_zero, mul_zero])]
      exact sum_congr rfl fun n _ ↦ by
        rw [Nat.div_div_eq_div_mul, mul_comm d n, ← Nat.div_div_eq_div_mul]
    rw [sum_congr rfl fun d hd ↦ by rw [hd_eq d hd, mul_sum], sum_comm]
    unfold psiFn
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    simp only [G, mul_sub, mul_one, mul_sum]
    congr 1; exact sum_congr rfl fun d _ ↦ by ring
  -- Interchange sum over n and j
  have hswap (δ : ℕ → ℝ) :
      ∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n *
        (∑ j ∈ (Icc M (mcap + 1)).filter (· ≤ ⌊x⌋₊ / n), δ j) =
      ∑ j ∈ Icc M (mcap + 1), δ j * psiFn (x / (j : ℝ)) := by
    calc
      _ = ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ j ∈ Icc M (mcap + 1),
            if j ≤ ⌊x⌋₊ / n then ArithmeticFunction.vonMangoldt n * δ j else 0 :=
          sum_congr rfl fun n _ ↦ by rw [mul_sum, sum_filter]
      _ = ∑ j ∈ Icc M (mcap + 1), δ j *
            ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n ↦ j ≤ ⌊x⌋₊ / n),
              ArithmeticFunction.vonMangoldt n := by
          rw [sum_comm]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [mul_sum, sum_filter]
          exact sum_congr rfl fun n _ ↦ by split_ifs <;> ring
      _ = _ := by
          refine sum_congr rfl fun j hj ↦ ?_
          have hj1 : 1 ≤ j := le_trans (by omega) (mem_Icc.mp hj).1
          congr 1; unfold psiFn
          rw [floor_div_nat_eq hx0.le j]
          congr 1; ext n; simp only [mem_filter, mem_Icc]
          refine ⟨fun ⟨⟨hn1, _⟩, hjn⟩ ↦ ⟨hn1, ?_⟩, fun ⟨hn1, hnj⟩ ↦ ⟨⟨hn1, ?_⟩, ?_⟩⟩
          · exact (Nat.le_div_iff_mul_le hj1).mpr
              (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hn1).mp hjn)
          · exact hnj.trans (Nat.div_le_self _ j)
          · exact (Nat.le_div_iff_mul_le hn1).mpr
              (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hj1).mp hnj)
  have hdiff_lo : -(∑ j ∈ Icc M (mcap + 1), δm j * psiFn (x / (j : ℝ))) ≤
      (∑ d ∈ Icc 1 M, a d * logFactFn (x / (d : ℝ))) - psiFn x := by
    rw [hident, ← hswap δm, ← sum_neg_distrib]
    refine sum_le_sum fun n hn ↦ ?_
    obtain ⟨hn1, hnx⟩ := mem_Icc.mp hn
    have hq1 : 1 ≤ ⌊x⌋₊ / n := (Nat.le_div_iff_mul_le hn1).mpr (by omega)
    have := mul_le_mul_of_nonneg_left (hG_pw _ hq1).1
      (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    linarith
  have hdiff_hi : (∑ d ∈ Icc 1 M, a d * logFactFn (x / (d : ℝ))) - psiFn x ≤
      ∑ j ∈ Icc M (mcap + 1), δp j * psiFn (x / (j : ℝ)) := by
    rw [hident, ← hswap δp]
    exact sum_le_sum fun n hn ↦ by
      obtain ⟨hn1, hnx⟩ := mem_Icc.mp hn
      have hq1 : 1 ≤ ⌊x⌋₊ / n := (Nat.le_div_iff_mul_le hn1).mpr (by omega)
      exact mul_le_mul_of_nonneg_left (hG_pw _ hq1).2 ArithmeticFunction.vonMangoldt_nonneg
  -- Stirling approximation of ∑_{d=1}^M a_d T(x/d)
  have hmain_c0 : ∑ d ∈ Icc 1 M, a d * ((x / d) * Real.log (x / d) - x / d) = c0 * x := by
    have hpt : ∀ d ∈ Icc 1 M, a d * ((x / (d : ℝ)) * Real.log (x / (d : ℝ)) - x / (d : ℝ)) =
        (a d / (d : ℝ)) * (x * Real.log x - x) - (a d * Real.log (d : ℝ) / (d : ℝ)) * x := by
      intro d hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hd).1
      rw [Real.log_div hx0.ne' hd_pos.ne']; ring
    rw [sum_congr rfl hpt, sum_sub_distrib, ← sum_mul, hsum0, zero_mul, zero_sub, ← sum_mul]
    simp only [c0, neg_mul]
  have hT_bounds :
      c0 * x - ((Apos + Aneg) / 2) * Real.log x - Aneg ≤
        ∑ d ∈ Icc 1 M, a d * logFactFn (x / (d : ℝ)) ∧
      ∑ d ∈ Icc 1 M, a d * logFactFn (x / (d : ℝ)) ≤
        c0 * x + ((Apos + Aneg) / 2) * Real.log x + Apos := by
    have hper (d : ℕ) (hd : d ∈ Icc 1 M) :
        -((max (a d) 0 + max (-a d) 0) / 2 * Real.log x + max (-a d) 0) ≤
          a d * (logFactFn (x / (d : ℝ)) - ((x / d) * Real.log (x / d) - x / d)) ∧
        a d * (logFactFn (x / (d : ℝ)) - ((x / d) * Real.log (x / d) - x / d)) ≤
          (max (a d) 0 + max (-a d) 0) / 2 * Real.log x + max (a d) 0 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
      obtain ⟨hsl, hsr⟩ := stirling_logFact_bounds (show 0 < x / (d : ℝ) by positivity)
      have hlp : logPos (x / (d : ℝ)) ≤ Real.log x :=
        max_le (Real.log_nonneg hx)
          (Real.log_le_log (by positivity) (div_le_self hx0.le hd1))
      have hlp_nn : 0 ≤ logPos (x / (d : ℝ)) := le_max_left _ _
      rcases le_or_gt 0 (a d) with ha0 | ha0
      · rw [max_eq_left ha0, max_eq_right (by linarith : -a d ≤ 0)]
        refine ⟨?_, ?_⟩
        · have hm := mul_le_mul_of_nonneg_left hsl ha0
          nlinarith [mul_le_mul_of_nonneg_left hlp ha0]
        · have hm := mul_le_mul_of_nonneg_left hsr ha0
          nlinarith [mul_le_mul_of_nonneg_left hlp ha0]
      · rw [max_eq_right ha0.le, max_eq_left (by linarith : 0 ≤ -a d)]
        have hna : 0 ≤ -a d := by linarith
        refine ⟨?_, ?_⟩
        · have hm := mul_le_mul_of_nonneg_left hsr hna
          nlinarith [mul_le_mul_of_nonneg_left hlp hna]
        · have hm := mul_le_mul_of_nonneg_left hsl hna
          nlinarith [mul_le_mul_of_nonneg_left hlp hna]
    have hsub_eq : (∑ d ∈ Icc 1 M, a d * logFactFn (x / (d : ℝ))) - c0 * x =
        ∑ d ∈ Icc 1 M,
          a d * (logFactFn (x / (d : ℝ)) - ((x / d) * Real.log (x / d) - x / d)) := by
      rw [← hmain_c0, ← sum_sub_distrib]
      exact sum_congr rfl fun d _ ↦ (mul_sub _ _ _).symm
    have hsum_lo := sum_le_sum fun d hd ↦ (hper d hd).1
    have hsum_hi := sum_le_sum fun d hd ↦ (hper d hd).2
    have hrhs_hi : ∑ d ∈ Icc 1 M,
          ((max (a d) 0 + max (-a d) 0) / 2 * Real.log x + max (a d) 0) =
        ((Apos + Aneg) / 2) * Real.log x + Apos := by
      simp only [sum_add_distrib, ← sum_mul, ← sum_div, Apos, Aneg]
    have hrhs_lo : ∑ d ∈ Icc 1 M,
          -((max (a d) 0 + max (-a d) 0) / 2 * Real.log x + max (-a d) 0) =
        -(((Apos + Aneg) / 2) * Real.log x + Aneg) := by
      rw [sum_neg_distrib]; simp only [sum_add_distrib, ← sum_mul, ← sum_div, Apos, Aneg]
    rw [hrhs_lo] at hsum_lo; rw [hrhs_hi] at hsum_hi
    exact ⟨by linarith, by linarith⟩
  exact ⟨by linarith [hdiff_lo, hT_bounds.2], by linarith [hdiff_hi, hT_bounds.1]⟩

/-! ### Proposition 3.3(2): Soundness of `Cert.checkDE` and Certified Tiers 0–3 -/

private lemma getD_addAtInt (arr : Array Int) (idx : Nat) (v : Int) (m : Nat) :
    (Cert.addAtInt arr idx v).getD m 0 =
      arr.getD m 0 + if m = idx ∧ idx < arr.size then v else 0 := by
  unfold Cert.addAtInt
  by_cases h : idx < arr.size
  · rw [dif_pos h]
    by_cases hm : m < arr.size
    · have hm' : m < (arr.set idx (arr[idx] + v)).size := by simpa using hm
      have hget1 : (arr.set idx (arr[idx] + v)).getD m 0 = (arr.set idx (arr[idx] + v))[m] := by
        rw [Array.getD, dif_pos hm']; rfl
      have hget2 : arr.getD m 0 = arr[m] := by simp [Array.getD, hm]
      rw [hget1, hget2, Array.getElem_set]
      by_cases hmi : idx = m
      · subst hmi; simp [h]
      · have hne : m ≠ idx := Ne.symm hmi
        rw [if_neg hmi, if_neg (fun hc ↦ hne hc.1), add_zero]
    · simp only [Array.getD, show ¬ m < (arr.set idx (arr[idx] + v)).size by simpa using hm,
        hm, ↓reduceDIte]
      have hne : m ≠ idx := fun e ↦ hm (e ▸ h)
      simp [hne]
  · rw [dif_neg h]; simp [h]

private lemma size_addAtInt (arr : Array Int) (idx : Nat) (v : Int) :
    (Cert.addAtInt arr idx v).size = arr.size := by
  unfold Cert.addAtInt; split_ifs <;> simp

private lemma scatterDivLoop_spec {d : Nat} (hd : 1 ≤ d) (md : Int) :
    ∀ rem k : Nat, ∀ delta : Array Int, 1 ≤ k →
      (Cert.scatterDivLoop d md rem (k * d) delta).size = delta.size ∧
      ∀ m < delta.size,
        (Cert.scatterDivLoop d md rem (k * d) delta).getD m 0 =
          delta.getD m 0 + if d ∣ m ∧ k * d ≤ m ∧ m < (k + rem) * d then md else 0
  | 0, k, delta, _ => by
    simp only [Cert.scatterDivLoop, add_zero, true_and]
    intro m _; have : ¬ (k * d ≤ m ∧ m < k * d) := by omega
    simp [this]
  | rem + 1, k, delta, hk => by
    simp only [Cert.scatterDivLoop, show k * d + d = (k + 1) * d by ring]
    obtain ⟨hsz, hget⟩ := scatterDivLoop_spec hd md rem (k + 1)
      (Cert.addAtInt delta (k * d) md) (by omega)
    rw [size_addAtInt] at hsz
    refine ⟨hsz, fun m hm ↦ ?_⟩
    rw [hget m (by rwa [size_addAtInt]), getD_addAtInt, add_assoc]
    congr 1
    by_cases h1 : m = k * d
    · subst h1
      have hdvd : d ∣ k * d := dvd_mul_left d k
      have hlt1 : ¬ (k + 1) * d ≤ k * d := by nlinarith
      have hlt2 : k * d < (k + (rem + 1)) * d := by nlinarith
      simp [hm, hdvd, hlt1, hlt2]
    · simp only [h1, false_and, ↓reduceIte, zero_add]
      congr 1
      by_cases hdvd : d ∣ m
      · obtain ⟨q, rfl⟩ := hdvd
        have hqk : q ≠ k := fun e ↦ h1 (by rw [e, mul_comm])
        have hiff : ((k + 1) * d ≤ d * q ∧ d * q < (k + 1 + rem) * d) ↔
            (k * d ≤ d * q ∧ d * q < (k + (rem + 1)) * d) := by
          constructor
          · rintro ⟨hge, hlt⟩
            exact ⟨by nlinarith, by nlinarith⟩
          · rintro ⟨hge, hlt⟩
            have hqk1 : k ≤ q := by nlinarith
            have hqgt : k + 1 ≤ q := by omega
            exact ⟨by nlinarith, by nlinarith⟩
        simp only [dvd_mul_right, true_and, hiff]
      · simp [hdvd]

private lemma buildDeltaLoop_spec (mu : Array Int) (mcap : Nat) :
    ∀ rem d0 : Nat, 1 ≤ d0 → ∀ delta : Array Int, delta.size = mcap + 1 →
      (Cert.buildDeltaLoop mu mcap rem d0 delta).size = mcap + 1 ∧
      ∀ m ∈ Icc 1 mcap,
        (Cert.buildDeltaLoop mu mcap rem d0 delta).getD m 0 =
          delta.getD m 0 +
            ∑ d ∈ (Icc d0 (d0 + rem - 1)).filter (· ∣ m), mu.getD d 0
  | 0, d0, hd0, delta, hsz => by
    simp only [Cert.buildDeltaLoop, add_zero, hsz, true_and]
    intro m _
    have hem : Icc d0 (d0 - 1) = ∅ := Icc_eq_empty (by omega)
    simp [hem]
  | rem + 1, d0, hd0, delta, hsz => by
    simp only [Cert.buildDeltaLoop]
    set md := mu.getD d0 0
    set delta' :=
      if md == 0 then delta
      else if d0 ≤ mcap then Cert.scatterDivLoop d0 md ((mcap - d0) / d0 + 1) d0 delta
      else delta
    have hsz' : delta'.size = mcap + 1 := by
      dsimp only [delta']
      split_ifs with h0 hle
      · exact hsz
      · have h := (scatterDivLoop_spec hd0 md ((mcap - d0) / d0 + 1) 1 delta le_rfl).1
        simpa only [one_mul, hsz] using h
      · exact hsz
    have hget' (m : ℕ) (hm : m ∈ Icc 1 mcap) :
        delta'.getD m 0 = delta.getD m 0 + if d0 ∣ m then md else 0 := by
      obtain ⟨hm1, hmC⟩ := mem_Icc.mp hm
      dsimp only [delta']
      by_cases h0 : md == 0
      · rw [if_pos h0, beq_iff_eq.mp h0, ite_self, add_zero]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        by_cases hle : d0 ≤ mcap
        · rw [if_pos hle]
          have h := (scatterDivLoop_spec hd0 md ((mcap - d0) / d0 + 1) 1 delta le_rfl).2 m
            (by omega)
          simp only [one_mul] at h; rw [h]; congr 1
          by_cases hdvd : d0 ∣ m
          · have hge : d0 ≤ m := Nat.le_of_dvd hm1 hdvd
            have hlt : m < (1 + ((mcap - d0) / d0 + 1)) * d0 := by
              have hle_sub : m - d0 < ((mcap - d0) / d0 + 1) * d0 := by
                have h1 := Nat.lt_div_mul_add hd0 (a := mcap - d0)
                rw [Nat.add_mul, one_mul]; omega
              rw [Nat.add_mul, one_mul]; omega
            simp [hdvd, hge, hlt]
          · simp [hdvd]
        · rw [if_neg hle]
          have hnd : ¬ d0 ∣ m := fun hd ↦ hle ((Nat.le_of_dvd hm1 hd).trans hmC)
          simp [hnd]
    obtain ⟨hszF, hgetF⟩ := buildDeltaLoop_spec mu mcap rem (d0 + 1) (by omega) delta' hsz'
    refine ⟨hszF, fun m hm ↦ ?_⟩
    rw [hgetF m hm, hget' m hm, add_assoc]; congr 1
    have hsp : Icc d0 (d0 + (rem + 1) - 1) = insert d0 (Icc (d0 + 1) (d0 + 1 + rem - 1)) := by
      ext d; simp only [mem_Icc, mem_insert]; omega
    rw [hsp, filter_insert]
    split_ifs with hdvd
    · rw [sum_insert (by simp)]
    · simp

private lemma accumMuHarm_spec (mu : Array Int) (s2 : Nat) (hs2 : 0 < s2) :
    ∀ rem d0 : Nat, 1 ≤ d0 → ∀ (sLo sHi : Int) (cp cn : Nat)
      (rLo rHi : Int) (rcp rcn : Nat),
      Cert.accumMuHarm mu s2 rem d0 sLo sHi cp cn = some (rLo, rHi, rcp, rcn) →
      (∀ d ∈ Icc d0 (d0 + rem - 1), mu.getD d 0 = 1 ∨ mu.getD d 0 = -1 ∨ mu.getD d 0 = 0) ∧
      (rLo : ℝ) ≤ (sLo : ℝ) +
        (s2 : ℝ) * ∑ d ∈ Icc d0 (d0 + rem - 1), (mu.getD d 0 : ℝ) / (d : ℝ) ∧
      (sHi : ℝ) +
        (s2 : ℝ) * ∑ d ∈ Icc d0 (d0 + rem - 1), (mu.getD d 0 : ℝ) / (d : ℝ) ≤ (rHi : ℝ) ∧
      rcp = cp + ((Icc d0 (d0 + rem - 1)).filter (fun d ↦ mu.getD d 0 = 1)).card ∧
      rcn = cn + ((Icc d0 (d0 + rem - 1)).filter (fun d ↦ mu.getD d 0 = -1)).card
  | 0, d0, hd0, sLo, sHi, cp, cn, rLo, rHi, rcp, rcn, h => by
    simp only [Cert.accumMuHarm, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hem : Icc d0 (d0 - 1) = ∅ := Icc_eq_empty (by omega)
    simp [hem]
  | rem + 1, d0, hd0, sLo, sHi, cp, cn, rLo, rHi, rcp, rcn, h => by
    simp only [Cert.accumMuHarm] at h
    have hsp : Icc d0 (d0 + (rem + 1) - 1) = insert d0 (Icc (d0 + 1) (d0 + 1 + rem - 1)) := by
      ext d; simp only [mem_Icc, mem_insert]; omega
    have hnot : d0 ∉ Icc (d0 + 1) (d0 + 1 + rem - 1) := by simp
    have hfl := nat_div_le_real s2 d0
    have hcl := real_le_ceilDiv s2 hd0
    by_cases h1 : mu.getD d0 0 == 1
    · simp only [h1, ↓reduceIte] at h
      have hm1 : mu.getD d0 0 = 1 := beq_iff_eq.mp h1
      obtain ⟨htri, hlo, hhi, hcp, hcn⟩ :=
        accumMuHarm_spec mu s2 hs2 rem (d0 + 1) (by omega) _ _ _ _ _ _ _ _ h
      refine ⟨fun d hd ↦ ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsp, mem_insert] at hd
        exact hd.elim (fun e ↦ Or.inl (e ▸ hm1)) (htri d)
      · rw [hsp, sum_insert hnot, hm1, mul_add]
        simp only [Int.ofNat_eq_natCast, Int.cast_add, Int.cast_natCast, Int.cast_one] at hlo ⊢
        rw [mul_one_div]; linarith
      · rw [hsp, sum_insert hnot, hm1, mul_add]
        simp only [Int.ofNat_eq_natCast, Int.cast_add, Int.cast_natCast, Int.cast_one] at hhi ⊢
        rw [mul_one_div]; linarith
      · rw [hsp, filter_insert, if_pos hm1, card_insert_of_notMem (by simp), hcp]; omega
      · rw [hsp, filter_insert, if_neg (by rw [hm1]; decide), hcn]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : mu.getD d0 0 == -1
      · simp only [h2, ↓reduceIte] at h
        have hm2 : mu.getD d0 0 = -1 := beq_iff_eq.mp h2
        obtain ⟨htri, hlo, hhi, hcp, hcn⟩ :=
          accumMuHarm_spec mu s2 hs2 rem (d0 + 1) (by omega) _ _ _ _ _ _ _ _ h
        refine ⟨fun d hd ↦ ?_, ?_, ?_, ?_, ?_⟩
        · rw [hsp, mem_insert] at hd
          exact hd.elim (fun e ↦ Or.inr (Or.inl (e ▸ hm2))) (htri d)
        · rw [hsp, sum_insert hnot, hm2, mul_add]
          simp only [Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_neg,
            Int.cast_one] at hlo ⊢
          have : (s2 : ℝ) * (-1 / (d0 : ℝ)) = -((s2 : ℝ) / (d0 : ℝ)) := by ring
          linarith
        · rw [hsp, sum_insert hnot, hm2, mul_add]
          simp only [Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_neg,
            Int.cast_one] at hhi ⊢
          have : (s2 : ℝ) * (-1 / (d0 : ℝ)) = -((s2 : ℝ) / (d0 : ℝ)) := by ring
          linarith
        · rw [hsp, filter_insert, if_neg (by rw [hm2]; decide), hcp]
        · rw [hsp, filter_insert, if_pos hm2, card_insert_of_notMem (by simp), hcn]; omega
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h3 : mu.getD d0 0 == 0
        · simp only [h3, ↓reduceIte] at h
          have hm3 : mu.getD d0 0 = 0 := beq_iff_eq.mp h3
          obtain ⟨htri, hlo, hhi, hcp, hcn⟩ :=
            accumMuHarm_spec mu s2 hs2 rem (d0 + 1) (by omega) _ _ _ _ _ _ _ _ h
          refine ⟨fun d hd ↦ ?_, ?_, ?_, ?_, ?_⟩
          · rw [hsp, mem_insert] at hd
            exact hd.elim (fun e ↦ Or.inr (Or.inr (e ▸ hm3))) (htri d)
          · rw [hsp, sum_insert hnot, hm3, Int.cast_zero, zero_div, zero_add]; exact hlo
          · rw [hsp, sum_insert hnot, hm3, Int.cast_zero, zero_div, zero_add]; exact hhi
          · rw [hsp, filter_insert, if_neg (by rw [hm3]; decide), hcp]
          · rw [hsp, filter_insert, if_neg (by rw [hm3]; decide), hcn]
        · simp only [h3, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h

private lemma accumC0Loop_spec (mu : Array Int) (S : Nat) :
    ∀ rem d0 : Nat, 2 ≤ d0 →
      (∀ d ∈ Icc d0 (d0 + rem - 1), mu.getD d 0 = 1 ∨ mu.getD d 0 = -1 ∨ mu.getD d 0 = 0) →
      ∀ (llo lhi : Nat) (c0Lo c0Hi : Int),
        (llo : ℝ) ≤ (S : ℝ) * Real.log ((d0 - 1 : ℕ) : ℝ) →
        (S : ℝ) * Real.log ((d0 - 1 : ℕ) : ℝ) ≤ (lhi : ℝ) →
        let res := Cert.accumC0Loop mu S rem d0 llo lhi c0Lo c0Hi
        (res.1 : ℝ) ≤ (c0Lo : ℝ) -
          (S : ℝ) * ∑ d ∈ Icc d0 (d0 + rem - 1),
            (mu.getD d 0 : ℝ) * Real.log (d : ℝ) / (d : ℝ) ∧
        (c0Hi : ℝ) -
          (S : ℝ) * ∑ d ∈ Icc d0 (d0 + rem - 1),
            (mu.getD d 0 : ℝ) * Real.log (d : ℝ) / (d : ℝ) ≤ (res.2.1 : ℝ) ∧
        (res.2.2.1 : ℝ) ≤ (S : ℝ) * Real.log ((d0 + rem - 1 : ℕ) : ℝ) ∧
        (S : ℝ) * Real.log ((d0 + rem - 1 : ℕ) : ℝ) ≤ (res.2.2.2 : ℝ)
  | 0, d0, hd0, _, llo, lhi, c0Lo, c0Hi, hllo, hlhi => by
    have hem : Icc d0 (d0 - 1) = ∅ := Icc_eq_empty (by omega)
    simp [Cert.accumC0Loop, hem, hllo, hlhi]
  | rem + 1, d0, hd0, htri, llo, lhi, c0Lo, c0Hi, hllo, hlhi => by
    simp only [Cert.accumC0Loop]
    have hd1 : 1 ≤ d0 - 1 := by omega
    have hlog_add : Real.log (d0 : ℝ) =
        Real.log ((d0 - 1 : ℕ) : ℝ) + Real.log (((d0 - 1 + 1 : ℕ) : ℝ) / ((d0 - 1 : ℕ) : ℝ)) := by
      have hpos : (0 : ℝ) < ((d0 - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hd1
      rw [show d0 - 1 + 1 = d0 by omega, Real.log_div (by positivity) hpos.ne']; ring
    have hllo' : ((llo + Cert.logStepLo (d0 - 1) S : ℕ) : ℝ) ≤ (S : ℝ) * Real.log (d0 : ℝ) := by
      have hst := logStepLo_le hd1 S
      have hsub_eq : d0 - 1 + 1 = d0 := by omega
      rw [hsub_eq] at hst
      rw [hlog_add, hsub_eq, mul_add, Nat.cast_add]; linarith
    have hlhi' : (S : ℝ) * Real.log (d0 : ℝ) ≤ ((lhi + Cert.logStepHi (d0 - 1) S : ℕ) : ℝ) := by
      have hst := le_logStepHi hd1 S
      have hsub_eq : d0 - 1 + 1 = d0 := by omega
      rw [hsub_eq] at hst
      rw [hlog_add, hsub_eq, mul_add, Nat.cast_add]; linarith
    set llo' := llo + Cert.logStepLo (d0 - 1) S
    set lhi' := lhi + Cert.logStepHi (d0 - 1) S
    have hd_pos : (0 : ℝ) < (d0 : ℝ) := by positivity
    have hsp : Icc d0 (d0 + (rem + 1) - 1) = insert d0 (Icc (d0 + 1) (d0 + 1 + rem - 1)) := by
      ext d; simp only [mem_Icc, mem_insert]; omega
    have hnot : d0 ∉ Icc (d0 + 1) (d0 + 1 + rem - 1) := by simp
    have htri' : ∀ d ∈ Icc (d0 + 1) (d0 + 1 + rem - 1),
        mu.getD d 0 = 1 ∨ mu.getD d 0 = -1 ∨ mu.getD d 0 = 0 :=
      fun d hd ↦ htri d (by rw [hsp]; exact mem_insert_of_mem hd)
    have hfl : ((llo' / d0 : ℕ) : ℝ) ≤ (S : ℝ) * Real.log (d0 : ℝ) / (d0 : ℝ) :=
      (nat_div_le_real llo' d0).trans (div_le_div_of_nonneg_right hllo' hd_pos.le)
    have hcl : (S : ℝ) * Real.log (d0 : ℝ) / (d0 : ℝ) ≤ (Cert.ceilDiv lhi' d0 : ℝ) :=
      (div_le_div_of_nonneg_right hlhi' hd_pos.le).trans (real_le_ceilDiv lhi' (by omega))
    have hsub1 : d0 + 1 - 1 = d0 := by omega
    have hsub2 : d0 + 1 + rem - 1 = d0 + (rem + 1) - 1 := by omega
    rcases htri d0 (mem_Icc.mpr ⟨le_rfl, by omega⟩) with hm | hm | hm
    · simp only [hm, show ((1 : Int) == 1) = true from rfl, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := accumC0Loop_spec mu S rem (d0 + 1) (by omega) htri' llo' lhi'
        _ _ (by rwa [hsub1]) (by rwa [hsub1])
      rw [hsub2] at h3 h4
      refine ⟨?_, ?_, h3, h4⟩
      · rw [hsp, sum_insert hnot, hm, mul_add]
        simp only [Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_one,
          one_mul] at h1 ⊢
        rw [← mul_div_assoc]; linarith
      · rw [hsp, sum_insert hnot, hm, mul_add]
        simp only [Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_one,
          one_mul] at h2 ⊢
        rw [← mul_div_assoc]; linarith
    · simp only [hm, show ((-1 : Int) == 1) = false from rfl,
        show ((-1 : Int) == -1) = true from rfl, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := accumC0Loop_spec mu S rem (d0 + 1) (by omega) htri' llo' lhi'
        _ _ (by rwa [hsub1]) (by rwa [hsub1])
      rw [hsub2] at h3 h4
      refine ⟨?_, ?_, h3, h4⟩
      · rw [hsp, sum_insert hnot, hm, mul_add]
        simp only [Int.ofNat_eq_natCast, Int.cast_add, Int.cast_natCast, Int.cast_neg,
          Int.cast_one] at h1 ⊢
        have : (S : ℝ) * (-1 * Real.log (d0 : ℝ) / (d0 : ℝ)) =
            -((S : ℝ) * Real.log (d0 : ℝ) / (d0 : ℝ)) := by ring
        linarith
      · rw [hsp, sum_insert hnot, hm, mul_add]
        simp only [Int.ofNat_eq_natCast, Int.cast_add, Int.cast_natCast, Int.cast_neg,
          Int.cast_one] at h2 ⊢
        have : (S : ℝ) * (-1 * Real.log (d0 : ℝ) / (d0 : ℝ)) =
            -((S : ℝ) * Real.log (d0 : ℝ) / (d0 : ℝ)) := by ring
        linarith
    · simp only [hm, show ((0 : Int) == 1) = false from rfl,
        show ((0 : Int) == -1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := accumC0Loop_spec mu S rem (d0 + 1) (by omega) htri' llo' lhi'
        _ _ (by rwa [hsub1]) (by rwa [hsub1])
      rw [hsub2] at h3 h4
      refine ⟨?_, ?_, h3, h4⟩
      · rw [hsp, sum_insert hnot, hm, Int.cast_zero, zero_mul, zero_div, zero_add]; exact h1
      · rw [hsp, sum_insert hnot, hm, Int.cast_zero, zero_mul, zero_div, zero_add]; exact h2

private lemma sweepDELoop_spec (delta : Array Int) (M : Nat) (sNat : Nat) (hs : 0 < sNat)
    (aMLo aMHi : Int) :
    ∀ rem m0 : Nat, 1 ≤ m0 → ∀ (hAcc cMin0 cMax0 : Int) (wm0 wp0 : Nat)
      (cMinF cMaxF : Int) (wmF wpF : Nat),
      Cert.sweepDELoop delta M (Int.ofNat sNat) aMLo aMHi rem m0 hAcc cMin0 cMax0 wm0 wp0 =
        some (cMinF, cMaxF, wmF, wpF) →
      ∃ cMinSeq cMaxSeq : ℕ → ℤ,
        cMinSeq (m0 - 1) = cMin0 ∧ cMaxSeq (m0 - 1) = cMax0 ∧
        cMinSeq (m0 + rem - 1) = cMinF ∧ cMaxSeq (m0 + rem - 1) = cMaxF ∧
        (∀ m ∈ Icc m0 (m0 + rem - 1), m < M →
          hAcc + (∑ k ∈ Icc m0 m, delta.getD k 0) = 1 ∧
          cMinSeq m = cMin0 ∧ cMaxSeq m = cMax0) ∧
        (∀ m ∈ Icc m0 (m0 + rem - 1), M ≤ m →
          cMinSeq m ≤ cMinSeq (m - 1) ∧ cMaxSeq (m - 1) ≤ cMaxSeq m ∧
          cMinSeq m ≤ (hAcc + (∑ k ∈ Icc m0 m, delta.getD k 0) - 1) * (sNat : ℤ) +
            (m / M : ℕ) * aMLo ∧
          (hAcc + (∑ k ∈ Icc m0 m, delta.getD k 0) - 1) * (sNat : ℤ) +
            (m / M : ℕ) * aMHi ≤ cMaxSeq m) ∧
        (wm0 : ℝ) + (∑ m ∈ (Icc m0 (m0 + rem - 1)).filter (M ≤ ·),
          ((cMinSeq (m - 1) - cMinSeq m : ℤ) : ℝ) / (m : ℝ)) ≤ (wmF : ℝ) ∧
        (wp0 : ℝ) + (∑ m ∈ (Icc m0 (m0 + rem - 1)).filter (M ≤ ·),
          ((cMaxSeq m - cMaxSeq (m - 1) : ℤ) : ℝ) / (m : ℝ)) ≤ (wpF : ℝ)
  | 0, m0, hm0, _, cMin0, cMax0, wm0, wp0, cMinF, cMaxF, wmF, wpF, h => by
    simp only [Cert.sweepDELoop, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hem : Icc m0 (m0 - 1) = ∅ := Icc_eq_empty (by omega)
    exact ⟨fun _ ↦ cMin0, fun _ ↦ cMax0, rfl, rfl, rfl, rfl,
      by simp [hem], by simp [hem], by simp [hem], by simp [hem]⟩
  | rem + 1, m0, hm0, hAcc, cMin0, cMax0, wm0, wp0, cMinF, cMaxF, wmF, wpF, h => by
    simp only [Cert.sweepDELoop] at h
    set hAcc' := hAcc + delta.getD m0 0
    have hsum_shift (m : ℕ) (hm : m0 + 1 ≤ m) :
        hAcc' + ∑ k ∈ Icc (m0 + 1) m, delta.getD k 0 =
          hAcc + ∑ k ∈ Icc m0 m, delta.getD k 0 := by
      have hsp : Icc m0 m = insert m0 (Icc (m0 + 1) m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hsp, sum_insert (by simp)]; simp only [hAcc']; ring
    have hsp_all : Icc m0 (m0 + (rem + 1) - 1) = insert m0 (Icc (m0 + 1) (m0 + 1 + rem - 1)) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    by_cases hlt : m0 < M
    · simp only [hlt, ↓reduceIte] at h
      by_cases heq1 : hAcc' == 1
      · simp only [heq1, ↓reduceIte] at h
        have hh1 : hAcc' = 1 := beq_iff_eq.mp heq1
        obtain ⟨sMin, sMax, hmn0, hmx0, hmnF, hmxF, hsm, hlg, hwm, hwp⟩ :=
          sweepDELoop_spec delta M sNat hs aMLo aMHi rem (m0 + 1) (by omega)
            hAcc' cMin0 cMax0 wm0 wp0 cMinF cMaxF wmF wpF h
        let sMin' (k : ℕ) : ℤ := if k < m0 then cMin0 else sMin k
        let sMax' (k : ℕ) : ℤ := if k < m0 then cMax0 else sMax k
        have hsub0 : m0 + 1 - 1 = m0 := by omega
        have hlt_sub : m0 - 1 < m0 := by omega
        rw [hsub0] at hmn0 hmx0
        refine ⟨sMin', sMax', by simp [sMin', hlt_sub], by simp [sMax', hlt_sub],
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rcases Nat.eq_zero_or_pos rem with rfl | hr
          · simp only [sMin', Nat.add_sub_cancel, lt_irrefl, ↓reduceIte]
            simpa only [Nat.add_zero, Nat.add_sub_cancel] using hmnF
          · simp only [sMin', show ¬ m0 + (rem + 1) - 1 < m0 by omega, ↓reduceIte]
            convert hmnF using 2; omega
        · rcases Nat.eq_zero_or_pos rem with rfl | hr
          · simp only [sMax', Nat.add_sub_cancel, lt_irrefl, ↓reduceIte]
            simpa only [Nat.add_zero, Nat.add_sub_cancel] using hmxF
          · simp only [sMax', show ¬ m0 + (rem + 1) - 1 < m0 by omega, ↓reduceIte]
            convert hmxF using 2; omega
        · intro m hm hmM
          rw [hsp_all, mem_insert] at hm
          rcases hm with rfl | hm'
          · simp [sMin', sMax', hmn0, hmx0, ← hh1, hAcc']
          · obtain ⟨h1, h2, h3⟩ := hsm m hm' hmM
            have hmge : m0 + 1 ≤ m := (mem_Icc.mp hm').1
            rw [hsum_shift m hmge] at h1
            simp only [sMin', sMax', show ¬ m < m0 by omega, ↓reduceIte]
            exact ⟨h1, h2, h3⟩
        · intro m hm hMm
          rw [hsp_all, mem_insert] at hm
          rcases hm with rfl | hm'
          · omega
          · have hmge : m0 + 1 ≤ m := (mem_Icc.mp hm').1
            obtain ⟨h1, h2, h3, h4⟩ := hlg m hm' hMm
            rw [hsum_shift m hmge] at h3 h4
            simp only [sMin', sMax', show ¬ m < m0 by omega, show ¬ m - 1 < m0 by omega,
              ↓reduceIte]
            exact ⟨h1, h2, h3, h4⟩
        · rw [hsp_all, filter_insert, if_neg (by omega)]
          refine le_of_eq_of_le ?_ hwm
          congr 1; refine sum_congr rfl fun m hm ↦ ?_
          have hmge : m0 + 1 ≤ m := (mem_Icc.mp (mem_filter.mp hm).1).1
          simp [sMin', show ¬ m < m0 by omega, show ¬ m - 1 < m0 by omega]
        · rw [hsp_all, filter_insert, if_neg (by omega)]
          refine le_of_eq_of_le ?_ hwp
          congr 1; refine sum_congr rfl fun m hm ↦ ?_
          have hmge : m0 + 1 ≤ m := (mem_Icc.mp (mem_filter.mp hm).1).1
          simp [sMax', show ¬ m < m0 by omega, show ¬ m - 1 < m0 by omega]
      · simp [heq1] at h
    · simp only [hlt, ↓reduceIte] at h
      have hMm0 : M ≤ m0 := by omega
      set gLo : ℤ := (hAcc' - 1) * (sNat : ℤ) + (m0 / M : ℕ) * aMLo
      set gHi : ℤ := (hAcc' - 1) * (sNat : ℤ) + (m0 / M : ℕ) * aMHi
      set cMin1 : ℤ := if gLo < cMin0 then gLo else cMin0
      set wm1 : ℕ :=
        if gLo < cMin0 then wm0 + Cert.ceilDiv (cMin0 - gLo).toNat m0 else wm0
      set cMax1 : ℤ := if cMax0 < gHi then gHi else cMax0
      set wp1 : ℕ :=
        if cMax0 < gHi then wp0 + Cert.ceilDiv (gHi - cMax0).toNat m0 else wp0
      have hrec : Cert.sweepDELoop delta M (Int.ofNat sNat) aMLo aMHi rem (m0 + 1)
          hAcc' cMin1 cMax1 wm1 wp1 = some (cMinF, cMaxF, wmF, wpF) := by
        have hfst : ∀ (c : Prop) [Decidable c] (a a' : ℤ) (b b' : ℕ),
            (if c then (a, b) else (a', b')).1 = if c then a else a' := by
          intros; split_ifs <;> rfl
        have hsnd : ∀ (c : Prop) [Decidable c] (a a' : ℤ) (b b' : ℕ),
            (if c then (a, b) else (a', b')).2 = if c then b else b' := by
          intros; split_ifs <;> rfl
        dsimp only [hAcc', cMin1, wm1, cMax1, wp1, gLo, gHi] at h ⊢
        simpa only [Int.ofNat_eq_natCast, hfst, hsnd] using h
      obtain ⟨sMin, sMax, hmn0, hmx0, hmnF, hmxF, hsm, hlg, hwm, hwp⟩ :=
        sweepDELoop_spec delta M sNat hs aMLo aMHi rem (m0 + 1) (by omega)
          hAcc' cMin1 cMax1 wm1 wp1 cMinF cMaxF wmF wpF hrec
      have hsub0 : m0 + 1 - 1 = m0 := by omega
      rw [hsub0] at hmn0 hmx0
      let sMin' (k : ℕ) : ℤ := if k < m0 then cMin0 else sMin k
      let sMax' (k : ℕ) : ℤ := if k < m0 then cMax0 else sMax k
      have hwm_step : (wm0 : ℝ) + ((cMin0 - cMin1 : ℤ) : ℝ) / (m0 : ℝ) ≤ (wm1 : ℝ) := by
        dsimp only [cMin1, wm1]
        split_ifs with hc
        · push_cast
          have hcl := real_le_ceilDiv (cMin0 - gLo).toNat hm0
          have hcast : ((cMin0 - gLo).toNat : ℝ) = ((cMin0 - gLo : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (by omega)
          rw [hcast] at hcl; push_cast at hcl; linarith
        · simp
      have hwp_step : (wp0 : ℝ) + ((cMax1 - cMax0 : ℤ) : ℝ) / (m0 : ℝ) ≤ (wp1 : ℝ) := by
        dsimp only [cMax1, wp1]
        split_ifs with hc
        · push_cast
          have hcl := real_le_ceilDiv (gHi - cMax0).toNat hm0
          have hcast : ((gHi - cMax0).toNat : ℝ) = ((gHi - cMax0 : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (by omega)
          rw [hcast] at hcl; push_cast at hcl; linarith
        · simp
      have hlt_sub : m0 - 1 < m0 := by omega
      refine ⟨sMin', sMax', by simp [sMin', hlt_sub], by simp [sMax', hlt_sub],
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [sMin', show ¬ m0 + (rem + 1) - 1 < m0 by omega, ↓reduceIte]
        convert hmnF using 2; omega
      · simp only [sMax', show ¬ m0 + (rem + 1) - 1 < m0 by omega, ↓reduceIte]
        convert hmxF using 2; omega
      · intro m hm hmM
        have := (mem_Icc.mp hm).1; omega
      · intro m hm hMm
        rw [hsp_all, mem_insert] at hm
        rcases hm with rfl | hm'
        · simp only [sMin', sMax', lt_irrefl, ↓reduceIte, hlt_sub,
            hmn0, hmx0, Icc_self, sum_singleton]
          refine ⟨by dsimp [cMin1]; split_ifs <;> omega,
            by dsimp [cMax1]; split_ifs <;> omega,
            by dsimp [cMin1, gLo, hAcc']; split_ifs <;> omega,
            by dsimp [cMax1, gHi, hAcc']; split_ifs <;> omega⟩
        · have hmge : m0 + 1 ≤ m := (mem_Icc.mp hm').1
          obtain ⟨h1, h2, h3, h4⟩ := hlg m hm' hMm
          rw [hsum_shift m hmge] at h3 h4
          simp only [sMin', sMax', show ¬ m < m0 by omega, show ¬ m - 1 < m0 by omega,
            ↓reduceIte]
          exact ⟨h1, h2, h3, h4⟩
      · rw [hsp_all, filter_insert, if_pos hMm0, sum_insert (by simp)]
        have hhead : sMin' (m0 - 1) = cMin0 ∧ sMin' m0 = cMin1 :=
          ⟨by simp [sMin', show m0 - 1 < m0 by omega], by simp [sMin', hmn0]⟩
        have hrest : ∑ m ∈ (Icc (m0 + 1) (m0 + 1 + rem - 1)).filter (M ≤ ·),
              ((sMin' (m - 1) - sMin' m : ℤ) : ℝ) / (m : ℝ) =
            ∑ m ∈ (Icc (m0 + 1) (m0 + 1 + rem - 1)).filter (M ≤ ·),
              ((sMin (m - 1) - sMin m : ℤ) : ℝ) / (m : ℝ) :=
          sum_congr rfl fun m hm ↦ by
            have := (mem_Icc.mp (mem_filter.mp hm).1).1
            simp [sMin', show ¬ m < m0 by omega, show ¬ m - 1 < m0 by omega]
        rw [hhead.1, hhead.2, hrest]; linarith
      · rw [hsp_all, filter_insert, if_pos hMm0, sum_insert (by simp)]
        have hhead : sMax' (m0 - 1) = cMax0 ∧ sMax' m0 = cMax1 :=
          ⟨by simp [sMax', show m0 - 1 < m0 by omega], by simp [sMax', hmx0]⟩
        have hrest : ∑ m ∈ (Icc (m0 + 1) (m0 + 1 + rem - 1)).filter (M ≤ ·),
              ((sMax' m - sMax' (m - 1) : ℤ) : ℝ) / (m : ℝ) =
            ∑ m ∈ (Icc (m0 + 1) (m0 + 1 + rem - 1)).filter (M ≤ ·),
              ((sMax m - sMax (m - 1) : ℤ) : ℝ) / (m : ℝ) :=
          sum_congr rfl fun m hm ↦ by
            have := (mem_Icc.mp (mem_filter.mp hm).1).1
            simp [sMax', show ¬ m < m0 by omega, show ¬ m - 1 < m0 by omega]
        rw [hhead.1, hhead.2, hrest]; linarith

/-- Full soundness of `Cert.checkDE`: if `checkDE M mcap aMax c0Lo c0Hi wm wp cIn = true`,
then there exist running-extremum weights `δm, δp ≥ 0` on `Icc M (mcap + 1)` delivering the
certified inequalities (3.3)–(3.4) for every `x ≥ 1`. -/
private lemma buildDelta_prefix_sum (mu : Array Int) {M mcap m : ℕ} (hM : 2 ≤ M)
    (hm : m ∈ Icc 1 mcap) :
    ∑ k ∈ Icc 1 m,
      (Cert.buildDeltaLoop mu mcap (M - 1) 1 (Array.replicate (mcap + 1) 0)).getD k 0 =
      ∑ d ∈ Icc 1 (M - 1), mu.getD d 0 * (m / d : ℕ) := by
  have hdelta_sp := (buildDeltaLoop_spec mu mcap (M - 1) 1 le_rfl
    (Array.replicate (mcap + 1) 0) (by simp)).2
  have hM1 : 1 + (M - 1) - 1 = M - 1 := by omega
  have hpt : ∀ k ∈ Icc 1 m,
      (Cert.buildDeltaLoop mu mcap (M - 1) 1 (Array.replicate (mcap + 1) 0)).getD k 0 =
        ∑ d ∈ (Icc 1 (M - 1)).filter (· ∣ k), mu.getD d 0 := fun k hk ↦ by
    have hkI : k ∈ Icc 1 mcap :=
      mem_Icc.mpr ⟨(mem_Icc.mp hk).1, (mem_Icc.mp hk).2.trans (mem_Icc.mp hm).2⟩
    have h := hdelta_sp k hkI
    have h0 : (Array.replicate (mcap + 1) (0 : Int)).getD k 0 = 0 := by
      simp [Array.getD, show k < mcap + 1 by have := (mem_Icc.mp hkI).2; omega]
    simpa only [h0, zero_add, hM1] using h
  rw [sum_congr rfl hpt]
  calc
    ∑ k ∈ Icc 1 m, ∑ d ∈ (Icc 1 (M - 1)).filter (· ∣ k), mu.getD d 0
      = ∑ k ∈ Icc 1 m, ∑ d ∈ Icc 1 (M - 1), if d ∣ k then mu.getD d 0 else 0 :=
        sum_congr rfl fun k _ ↦ sum_filter _ _
    _ = ∑ d ∈ Icc 1 (M - 1), mu.getD d 0 * (m / d : ℕ) := by
        rw [sum_comm]
        refine sum_congr rfl fun d hd ↦ ?_
        have hd1 := (mem_Icc.mp hd).1
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        congr 2
        have hbij : ((Icc 1 m).filter (fun k ↦ d ∣ k)).card = (Icc 1 (m / d)).card :=
          card_nbij' (· / d) (d * ·)
            (fun k hk ↦ by
              obtain ⟨hkI, hdk⟩ := mem_filter.mp (mem_coe.mp hk)
              obtain ⟨q, rfl⟩ := hdk
              have hq1 : 1 ≤ q := by
                rcases Nat.eq_zero_or_pos q with rfl | h
                · simp at hkI
                · exact h
              exact mem_coe.mpr (mem_Icc.mpr
                ⟨by dsimp only; rwa [Nat.mul_div_cancel_left q hd1],
                  Nat.div_le_div_right (mem_Icc.mp hkI).2⟩))
            (fun q hq ↦ by
              obtain ⟨hq1, hqm⟩ := mem_Icc.mp (mem_coe.mp hq)
              exact mem_coe.mpr (mem_filter.mpr
                ⟨mem_Icc.mpr ⟨Nat.mul_pos hd1 hq1,
                  (Nat.mul_le_mul_left d hqm).trans (Nat.mul_div_le m d)⟩, dvd_mul_right d q⟩))
            (fun k hk ↦ Nat.mul_div_cancel' (mem_filter.mp (mem_coe.mp hk)).2)
            (fun q _ ↦ Nat.mul_div_cancel_left q hd1)
        exact_mod_cast (show ((Icc 1 m).filter (fun k ↦ d ∣ k)).card = m / d by
          rw [hbij, Nat.card_Icc, Nat.add_sub_cancel_right])

private lemma checkDE_sweep_finish {M mcap aMax c0LoNum c0HiNum wmNum wpNum cInMax sNat : ℕ}
    (hM : 2 ≤ M) (hmcap : M ≤ mcap) (hs_pos : 0 < sNat)
    (mu delta : Array ℤ) (aMLo aMHi aPosHi aNegHi : ℤ) (a : ℕ → ℝ) (aM : ℝ)
    (ha_def : ∀ d, a d = if d = M then aM else (mu.getD d 0 : ℝ))
    (haM_enc : (aMLo : ℝ) ≤ (sNat : ℝ) * aM ∧ (sNat : ℝ) * aM ≤ (aMHi : ℝ))
    (hsum0 : ∑ d ∈ Icc 1 M, a d / (d : ℝ) = 0)
    (hApos_le : (sNat : ℝ) * (∑ d ∈ Icc 1 M, max (a d) 0) ≤ (aPosHi : ℝ))
    (hAneg_le : (sNat : ℝ) * (∑ d ∈ Icc 1 M, max (-a d) 0) ≤ (aNegHi : ℝ))
    (hApos_max : ∑ d ∈ Icc 1 M, max (a d) 0 ≤ (aMax : ℝ))
    (hAneg_max : ∑ d ∈ Icc 1 M, max (-a d) 0 ≤ (aMax : ℝ))
    (hA_ok : aPosHi ≤ (aMax : ℤ) * (sNat : ℤ) ∧ aNegHi ≤ (aMax : ℤ) * (sNat : ℤ))
    (hc0_rat : (c0LoNum : ℝ) / 100000 ≤ -∑ d ∈ Icc 1 M, a d * Real.log (d : ℝ) / (d : ℝ) ∧
      -∑ d ∈ Icc 1 M, a d * Real.log (d : ℝ) / (d : ℝ) ≤ (c0HiNum : ℝ) / 100000)
    (hH_eq : ∀ m ∈ Icc 1 mcap,
      ∑ k ∈ Icc 1 m, delta.getD k 0 = ∑ d ∈ Icc 1 (M - 1), mu.getD d 0 * (m / d : ℕ))
    {cMinF cMaxF : ℤ} {wmHi0 wpHi0 : ℕ}
    (hsw : Cert.sweepDELoop delta M (sNat : ℤ) aMLo aMHi mcap 1 0 0 0 0 0 =
      some (cMinF, cMaxF, wmHi0, wpHi0))
    (hcin1 : -cMinF ≤ (cInMax : ℤ) * (sNat : ℤ))
    (hcin2 : cMaxF ≤ (cInMax : ℤ) * (sNat : ℤ))
    (hwm_ok : (if -(aPosHi + (sNat : ℤ)) < cMinF then
        wmHi0 + Cert.ceilDiv (cMinF - -(aPosHi + (sNat : ℤ))).toNat (mcap + 1)
      else wmHi0) * 100000 ≤ wmNum * sNat)
    (hwp_ok : (if cMaxF < aNegHi - (sNat : ℤ) then
        wpHi0 + Cert.ceilDiv (aNegHi - (sNat : ℤ) - cMaxF).toNat (mcap + 1)
      else wpHi0) * 100000 ≤ wpNum * sNat) :
    2 ≤ M ∧ M ≤ mcap ∧
    ∃ δm δp : ℕ → ℝ,
      (∀ j ∈ Icc M (mcap + 1), 0 ≤ δm j ∧ 0 ≤ δp j) ∧
      (∑ j ∈ Icc M (mcap + 1), δm j / (j : ℝ) ≤ (wmNum : ℝ) / 100000) ∧
      (∑ j ∈ Icc M (mcap + 1), δp j / (j : ℝ) ≤ (wpNum : ℝ) / 100000) ∧
      (∑ j ∈ Icc M mcap, δm j ≤ (cInMax : ℝ)) ∧
      (∑ j ∈ Icc M mcap, δp j ≤ (cInMax : ℝ)) ∧
      δm (mcap + 1) ≤ (aMax : ℝ) + 1 ∧
      δp (mcap + 1) ≤ (aMax : ℝ) + 1 ∧
      ∀ x : ℝ, 1 ≤ x →
        psiFn x ≤ ((c0HiNum : ℝ) / 100000) * x +
          (∑ j ∈ Icc M (mcap + 1), δm j * psiFn (x / (j : ℝ))) +
          (aMax : ℝ) * Real.log x + (aMax : ℝ) ∧
        ((c0LoNum : ℝ) / 100000) * x -
          (∑ j ∈ Icc M (mcap + 1), δp j * psiFn (x / (j : ℝ))) -
          (aMax : ℝ) * Real.log x - (aMax : ℝ) ≤ psiFn x := by
  have hs_rpos : (0 : ℝ) < (sNat : ℝ) := Nat.cast_pos.mpr hs_pos
  have hspM : Icc 1 M = insert M (Icc 1 (M - 1)) := by
    ext d; simp only [mem_Icc, mem_insert]; omega
  have hnotM : M ∉ Icc 1 (M - 1) := by rw [mem_Icc]; omega
  obtain ⟨sMin, sMax, _, _, hmnF, hmxF, hsm, hlg, hwm_le, hwp_le⟩ :=
    sweepDELoop_spec delta M sNat hs_pos aMLo aMHi mcap 1 le_rfl 0 0 0 0 0
      cMinF cMaxF wmHi0 wpHi0 hsw
  have hmcap1 : 1 + mcap - 1 = mcap := by omega
  rw [hmcap1] at hmnF hmxF hsm hlg hwm_le hwp_le
  set tailLo : Int := -(aPosHi + (sNat : Int))
  set tailHi : Int := aNegHi - (sNat : Int)
  let cMinR (k : ℕ) : ℝ :=
    if k ≤ mcap then (sMin k : ℝ) / (sNat : ℝ) else (min cMinF tailLo : Int) / (sNat : ℝ)
  let cMaxR (k : ℕ) : ℝ :=
    if k ≤ mcap then (sMax k : ℝ) / (sNat : ℝ) else (max cMaxF tailHi : Int) / (sNat : ℝ)
  have hcMin_M1 : cMinR (M - 1) = 0 := by
    simp only [cMinR, if_pos (show M - 1 ≤ mcap by omega)]
    rw [(hsm (M - 1) (mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)).2.1]; simp
  have hcMax_M1 : cMaxR (M - 1) = 0 := by
    simp only [cMaxR, if_pos (show M - 1 ≤ mcap by omega)]
    rw [(hsm (M - 1) (mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)).2.2]; simp
  have hcMin_anti : ∀ j ∈ Icc M (mcap + 1), cMinR j ≤ cMinR (j - 1) := fun j hj ↦ by
    obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
    by_cases hjm : j ≤ mcap
    · simp only [cMinR, if_pos hjm, if_pos (show j - 1 ≤ mcap by omega)]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (hlg j (mem_Icc.mpr ⟨by omega, hjm⟩) hj1).1) hs_rpos.le
    · have hjeq : j = mcap + 1 := by omega
      subst hjeq
      simp only [cMinR, if_neg (show ¬ mcap + 1 ≤ mcap by omega), Nat.add_sub_cancel,
        if_pos le_rfl, hmnF]
      exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_left cMinF tailLo) hs_rpos.le
  have hcMax_mono : ∀ j ∈ Icc M (mcap + 1), cMaxR (j - 1) ≤ cMaxR j := fun j hj ↦ by
    obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
    by_cases hjm : j ≤ mcap
    · simp only [cMaxR, if_pos hjm, if_pos (show j - 1 ≤ mcap by omega)]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (hlg j (mem_Icc.mpr ⟨by omega, hjm⟩) hj1).2.1) hs_rpos.le
    · have hjeq : j = mcap + 1 := by omega
      subst hjeq
      simp only [cMaxR, if_neg (show ¬ mcap + 1 ≤ mcap by omega), Nat.add_sub_cancel,
        if_pos le_rfl, hmxF]
      exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_left cMaxF tailHi) hs_rpos.le
  have hG_eq (m : ℕ) (hm : m ∈ Icc 1 mcap) :
      ∑ d ∈ Icc 1 M, a d * ((m / d : ℕ) : ℝ) =
        ((∑ k ∈ Icc 1 m, delta.getD k 0 : ℤ) : ℝ) + aM * ((m / M : ℕ) : ℝ) := by
    rw [hspM, sum_insert hnotM, ha_def M, if_pos rfl, add_comm, hH_eq m hm, Int.cast_sum]
    congr 1
    exact sum_congr rfl fun d hd ↦ by
      rw [ha_def d, if_neg (show d ≠ M by have := (mem_Icc.mp hd).2; omega)]; push_cast; rfl
  have hG_small : ∀ m ∈ Icc 1 (M - 1), ∑ d ∈ Icc 1 M, a d * ((m / d : ℕ) : ℝ) = 1 := fun m hm ↦ by
    have hm1 := mem_Icc.mp hm
    rw [hG_eq m (mem_Icc.mpr ⟨hm1.1, by omega⟩), Nat.div_eq_zero_iff.mpr (Or.inr (by omega)),
      Nat.cast_zero, mul_zero, add_zero]
    have hh := (hsm m (mem_Icc.mpr ⟨hm1.1, by omega⟩) (by omega)).1
    rw [zero_add] at hh; exact_mod_cast hh
  have hG_mid : ∀ m ∈ Icc M mcap,
      cMinR m ≤ (∑ d ∈ Icc 1 M, a d * ((m / d : ℕ) : ℝ)) - 1 ∧
      (∑ d ∈ Icc 1 M, a d * ((m / d : ℕ) : ℝ)) - 1 ≤ cMaxR m := fun m hm ↦ by
    obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
    have hsp := (hlg m (mem_Icc.mpr ⟨by omega, hm2⟩) hm1).2.2
    rw [zero_add] at hsp
    simp only [cMinR, cMaxR, if_pos hm2, hG_eq m (mem_Icc.mpr ⟨by omega, hm2⟩)]
    have hlo := Int.cast_le (R := ℝ).mpr hsp.1
    have hhi := Int.cast_le (R := ℝ).mpr hsp.2
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_natCast] at hlo hhi
    have hq_nn : (0 : ℝ) ≤ ((m / M : ℕ) : ℝ) := Nat.cast_nonneg _
    exact ⟨(div_le_iff₀ hs_rpos).mpr (by nlinarith [mul_le_mul_of_nonneg_left haM_enc.1 hq_nn]),
      (le_div_iff₀ hs_rpos).mpr (by nlinarith [mul_le_mul_of_nonneg_left haM_enc.2 hq_nn])⟩
  have hcMin_tail : cMinR (mcap + 1) ≤ -((∑ d ∈ Icc 1 M, max (a d) 0) + 1) := by
    simp only [cMinR, if_neg (show ¬ mcap + 1 ≤ mcap by omega), div_le_iff₀ hs_rpos]
    have : ((min cMinF tailLo : ℤ) : ℝ) ≤ (tailLo : ℝ) := by exact_mod_cast min_le_right _ _
    simp only [tailLo, Int.cast_neg, Int.cast_add, Int.cast_natCast] at this
    linarith
  have hcMax_tail : (∑ d ∈ Icc 1 M, max (-a d) 0) - 1 ≤ cMaxR (mcap + 1) := by
    simp only [cMaxR, if_neg (show ¬ mcap + 1 ≤ mcap by omega), le_div_iff₀ hs_rpos]
    have : (tailHi : ℝ) ≤ ((max cMaxF tailHi : ℤ) : ℝ) := by exact_mod_cast le_max_right _ _
    simp only [tailHi, Int.cast_sub, Int.cast_natCast] at this
    linarith
  let δm (j : ℕ) : ℝ := cMinR (j - 1) - cMinR j
  let δp (j : ℕ) : ℝ := cMaxR j - cMaxR (j - 1)
  have hδ_nn : ∀ j ∈ Icc M (mcap + 1), 0 ≤ δm j ∧ 0 ≤ δp j := fun j hj ↦
    ⟨sub_nonneg.mpr (hcMin_anti j hj), sub_nonneg.mpr (hcMax_mono j hj)⟩
  have hsp_cap : Icc M (mcap + 1) = insert (mcap + 1) (Icc M mcap) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  have hnot_cap : mcap + 1 ∉ Icc M mcap := by rw [mem_Icc]; omega
  have hwm_bound : ∑ j ∈ Icc M (mcap + 1), δm j / (j : ℝ) ≤ (wmNum : ℝ) / 100000 := by
    rw [hsp_cap, sum_insert hnot_cap, add_comm]
    have hsum_in : ∑ j ∈ Icc M mcap, δm j / (j : ℝ) ≤ (wmHi0 : ℝ) / (sNat : ℝ) := by
      have heq : ∑ j ∈ Icc M mcap, δm j / (j : ℝ) =
          (∑ j ∈ (Icc 1 mcap).filter (M ≤ ·),
            ((sMin (j - 1) - sMin j : ℤ) : ℝ) / (j : ℝ)) / (sNat : ℝ) := by
        have hflt : (Icc 1 mcap).filter (M ≤ ·) = Icc M mcap := by
          ext j; simp only [mem_filter, mem_Icc]; omega
        rw [hflt, sum_div]
        refine sum_congr rfl fun j hj ↦ ?_
        obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
        simp only [δm, cMinR, if_pos hj2, if_pos (show j - 1 ≤ mcap by omega), Int.cast_sub]
        ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by simpa [zero_add] using hwm_le) hs_rpos.le
    set wmTot : ℕ := if tailLo < cMinF then
        wmHi0 + Cert.ceilDiv (cMinF - tailLo).toNat (mcap + 1) else wmHi0
    have htot_le : (wmHi0 : ℝ) / (sNat : ℝ) + δm (mcap + 1) / ((mcap + 1 : ℕ) : ℝ) ≤
        (wmTot : ℝ) / (sNat : ℝ) := by
      simp only [δm, cMinR, Nat.add_sub_cancel, if_pos le_rfl,
        if_neg (show ¬ mcap + 1 ≤ mcap by omega), hmnF, wmTot]
      split_ifs with hlt
      · rw [min_eq_right hlt.le]; push_cast; rw [add_div]
        refine add_le_add le_rfl ?_
        have hcl := real_le_ceilDiv (cMinF - tailLo).toNat (show 0 < mcap + 1 by omega)
        have htc : ((cMinF - tailLo).toNat : ℝ) = (cMinF : ℝ) - (tailLo : ℝ) := by
          rw [← Int.cast_sub]; exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [htc] at hcl; push_cast at hcl
        rw [← sub_div, div_div, mul_comm (sNat : ℝ), ← div_div]
        exact div_le_div_of_nonneg_right hcl hs_rpos.le
      · rw [min_eq_left (not_lt.mp hlt), sub_self, zero_div, add_zero]
    have hok_r : (wmTot : ℝ) * 100000 ≤ (wmNum : ℝ) * (sNat : ℝ) := by exact_mod_cast hwm_ok
    refine (add_le_add hsum_in le_rfl).trans (htot_le.trans ?_)
    exact (div_le_div_iff₀ hs_rpos (by norm_num)).mpr hok_r
  have hwp_bound : ∑ j ∈ Icc M (mcap + 1), δp j / (j : ℝ) ≤ (wpNum : ℝ) / 100000 := by
    rw [hsp_cap, sum_insert hnot_cap, add_comm]
    have hsum_in : ∑ j ∈ Icc M mcap, δp j / (j : ℝ) ≤ (wpHi0 : ℝ) / (sNat : ℝ) := by
      have heq : ∑ j ∈ Icc M mcap, δp j / (j : ℝ) =
          (∑ j ∈ (Icc 1 mcap).filter (M ≤ ·),
            ((sMax j - sMax (j - 1) : ℤ) : ℝ) / (j : ℝ)) / (sNat : ℝ) := by
        have hflt : (Icc 1 mcap).filter (M ≤ ·) = Icc M mcap := by
          ext j; simp only [mem_filter, mem_Icc]; omega
        rw [hflt, sum_div]
        refine sum_congr rfl fun j hj ↦ ?_
        obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
        simp only [δp, cMaxR, if_pos hj2, if_pos (show j - 1 ≤ mcap by omega), Int.cast_sub]
        ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by simpa [zero_add] using hwp_le) hs_rpos.le
    set wpTot : ℕ := if cMaxF < tailHi then
        wpHi0 + Cert.ceilDiv (tailHi - cMaxF).toNat (mcap + 1) else wpHi0
    have htot_le : (wpHi0 : ℝ) / (sNat : ℝ) + δp (mcap + 1) / ((mcap + 1 : ℕ) : ℝ) ≤
        (wpTot : ℝ) / (sNat : ℝ) := by
      simp only [δp, cMaxR, Nat.add_sub_cancel, if_pos le_rfl,
        if_neg (show ¬ mcap + 1 ≤ mcap by omega), hmxF, wpTot]
      split_ifs with hlt
      · rw [max_eq_right hlt.le]; push_cast; rw [add_div]
        refine add_le_add le_rfl ?_
        have hcl := real_le_ceilDiv (tailHi - cMaxF).toNat (show 0 < mcap + 1 by omega)
        have htc : ((tailHi - cMaxF).toNat : ℝ) = (tailHi : ℝ) - (cMaxF : ℝ) := by
          rw [← Int.cast_sub]; exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [htc] at hcl; push_cast at hcl
        rw [← sub_div, div_div, mul_comm (sNat : ℝ), ← div_div]
        exact div_le_div_of_nonneg_right hcl hs_rpos.le
      · rw [max_eq_left (not_lt.mp hlt), sub_self, zero_div, add_zero]
    have hok_r : (wpTot : ℝ) * 100000 ≤ (wpNum : ℝ) * (sNat : ℝ) := by exact_mod_cast hwp_ok
    refine (add_le_add hsum_in le_rfl).trans (htot_le.trans ?_)
    exact (div_le_div_iff₀ hs_rpos (by norm_num)).mpr hok_r
  have htel (f : ℕ → ℝ) : ∀ k, ∑ j ∈ Icc M (M - 1 + k), (f j - f (j - 1)) =
      f (M - 1 + k) - f (M - 1) := fun k ↦ by
    induction k with
    | zero =>
      have : Icc M (M - 1) = ∅ := by ext j; simp only [mem_Icc, notMem_empty, iff_false]; omega
      simp [this]
    | succ i ih =>
      have hsp : Icc M (M - 1 + (i + 1)) = insert (M - 1 + i + 1) (Icc M (M - 1 + i)) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      rw [hsp, sum_insert (by rw [mem_Icc]; omega), ih,
        show M - 1 + i + 1 - 1 = M - 1 + i by omega,
        show M - 1 + (i + 1) = M - 1 + i + 1 by omega]; ring
  have hcin_m : ∑ j ∈ Icc M mcap, δm j ≤ (cInMax : ℝ) := by
    have hg := htel (-cMinR) (mcap - (M - 1))
    rw [show M - 1 + (mcap - (M - 1)) = mcap by omega] at hg
    simp only [Pi.neg_apply, hcMin_M1, neg_zero, sub_zero, sub_neg_eq_add] at hg
    have heq : ∑ j ∈ Icc M mcap, δm j = -cMinR mcap :=
      (sum_congr rfl fun j _ ↦ by simp only [δm]; ring).trans hg
    rw [heq]; simp only [cMinR, le_rfl, ↓reduceIte, hmnF, ← neg_div, div_le_iff₀ hs_rpos]
    exact_mod_cast hcin1
  have hcin_p : ∑ j ∈ Icc M mcap, δp j ≤ (cInMax : ℝ) := by
    have hg := htel cMaxR (mcap - (M - 1))
    rw [show M - 1 + (mcap - (M - 1)) = mcap by omega, hcMax_M1, sub_zero] at hg
    rw [hg]; simp only [cMaxR, le_rfl, ↓reduceIte, hmxF, div_le_iff₀ hs_rpos]
    exact_mod_cast hcin2
  have hcMinF_le0 : cMinF ≤ 0 := by
    have hnn : 0 ≤ ∑ j ∈ Icc M mcap, δm j :=
      sum_nonneg fun j hj ↦ (hδ_nn j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by
        have := (mem_Icc.mp hj).2; omega⟩)).1
    have hg := htel (-cMinR) (mcap - (M - 1))
    rw [show M - 1 + (mcap - (M - 1)) = mcap by omega] at hg
    simp only [Pi.neg_apply, hcMin_M1, neg_zero, sub_zero] at hg
    have heq : ∑ j ∈ Icc M mcap, δm j = -(cMinF : ℝ) / (sNat : ℝ) := by
      refine ((sum_congr rfl fun j _ ↦ by simp only [δm]; ring).trans hg).trans ?_
      simp [cMinR, hmnF, neg_div]
    rw [heq, le_div_iff₀ hs_rpos, zero_mul] at hnn
    exact_mod_cast (show (cMinF : ℝ) ≤ 0 by linarith)
  have hcMaxF_ge0 : 0 ≤ cMaxF := by
    have hnn : 0 ≤ ∑ j ∈ Icc M mcap, δp j :=
      sum_nonneg fun j hj ↦ (hδ_nn j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,
        by have := (mem_Icc.mp hj).2; omega⟩)).2
    have hg := htel cMaxR (mcap - (M - 1))
    rw [show M - 1 + (mcap - (M - 1)) = mcap by omega, hcMax_M1, sub_zero] at hg
    simp only [cMaxR, le_rfl, ↓reduceIte, hmxF] at hg
    rw [hg, le_div_iff₀ hs_rpos, zero_mul] at hnn
    exact_mod_cast hnn
  have htail_m : δm (mcap + 1) ≤ (aMax : ℝ) + 1 := by
    simp only [δm, cMinR, Nat.add_sub_cancel, le_rfl, ↓reduceIte,
      show ¬ mcap + 1 ≤ mcap by omega, hmnF, ← sub_div, div_le_iff₀ hs_rpos]
    have hnn_as : 0 ≤ (aMax : ℤ) * (sNat : ℤ) := by positivity
    have : cMinF - min cMinF tailLo ≤ ((aMax : ℤ) + 1) * (sNat : ℤ) := by
      rw [add_mul, one_mul]; have := hA_ok.1; simp only [tailLo, min_def]; split_ifs <;> linarith
    exact_mod_cast this
  have htail_p : δp (mcap + 1) ≤ (aMax : ℝ) + 1 := by
    simp only [δp, cMaxR, Nat.add_sub_cancel, le_rfl, ↓reduceIte,
      show ¬ mcap + 1 ≤ mcap by omega, hmxF, ← sub_div, div_le_iff₀ hs_rpos]
    have hnn_as : 0 ≤ (aMax : ℤ) * (sNat : ℤ) := by positivity
    have : max cMaxF tailHi - cMaxF ≤ ((aMax : ℤ) + 1) * (sNat : ℤ) := by
      rw [add_mul, one_mul]; have := hA_ok.2; simp only [tailHi, max_def]; split_ifs <;> linarith
    exact_mod_cast this
  refine ⟨hM, hmcap, δm, δp, hδ_nn, hwm_bound, hwp_bound, hcin_m, hcin_p,
    htail_m, htail_p, fun x hx ↦ ?_⟩
  obtain ⟨hub, hlb⟩ := diamond_erdos_running_max hM hmcap a hsum0 hG_small cMinR cMaxR
    hcMin_M1 hcMax_M1 hG_mid hcMin_tail hcMax_tail hx
  have hlog_err : ((∑ d ∈ Icc 1 M, max (a d) 0 + ∑ d ∈ Icc 1 M, max (-a d) 0) / 2) *
      Real.log x ≤ (aMax : ℝ) * Real.log x :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hx)
  have hx_nn : 0 ≤ x := by linarith
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hc0_rat.2 hx_nn],
    by linarith [mul_le_mul_of_nonneg_right hc0_rat.1 hx_nn]⟩

lemma checkDE_sound {M mcap aMax c0LoNum c0HiNum wmNum wpNum cInMax : Nat}
    (hchk : Cert.checkDE M mcap aMax c0LoNum c0HiNum wmNum wpNum cInMax = true) :
    2 ≤ M ∧ M ≤ mcap ∧
    ∃ δm δp : ℕ → ℝ,
      (∀ j ∈ Icc M (mcap + 1), 0 ≤ δm j ∧ 0 ≤ δp j) ∧
      (∑ j ∈ Icc M (mcap + 1), δm j / (j : ℝ) ≤ (wmNum : ℝ) / 100000) ∧
      (∑ j ∈ Icc M (mcap + 1), δp j / (j : ℝ) ≤ (wpNum : ℝ) / 100000) ∧
      (∑ j ∈ Icc M mcap, δm j ≤ (cInMax : ℝ)) ∧
      (∑ j ∈ Icc M mcap, δp j ≤ (cInMax : ℝ)) ∧
      δm (mcap + 1) ≤ (aMax : ℝ) + 1 ∧
      δp (mcap + 1) ≤ (aMax : ℝ) + 1 ∧
      ∀ x : ℝ, 1 ≤ x →
        psiFn x ≤ ((c0HiNum : ℝ) / 100000) * x +
          (∑ j ∈ Icc M (mcap + 1), δm j * psiFn (x / (j : ℝ))) +
          (aMax : ℝ) * Real.log x + (aMax : ℝ) ∧
        ((c0LoNum : ℝ) / 100000) * x -
          (∑ j ∈ Icc M (mcap + 1), δp j * psiFn (x / (j : ℝ))) -
          (aMax : ℝ) * Real.log x - (aMax : ℝ) ≤ psiFn x := by
  unfold Cert.checkDE at hchk
  by_cases hcond : (decide (M < 2) || decide (mcap < M)) = true
  · simp only [hcond, ↓reduceIte, reduceCtorEq] at hchk
  have hcond_f : (decide (M < 2) || decide (mcap < M)) = false := Bool.eq_false_iff.mpr hcond
  simp only [hcond_f, Bool.false_eq_true, ↓reduceIte] at hchk
  have hM : 2 ≤ M := by
    by_contra! hlt; exact hcond (by simp [hlt])
  have hmcap : M ≤ mcap := by
    by_contra! hlt; exact hcond (by simp [hlt])
  set sNat : Nat := 1 <<< 40
  set s2Nat : Nat := 1 <<< 52
  set s12 : Nat := 1 <<< 12
  have hs_pos : 0 < sNat := by decide
  have hs2_pos : 0 < s2Nat := by decide
  have hd12 : 0 < s12 := by decide
  have hs_rpos : (0 : ℝ) < (sNat : ℝ) := Nat.cast_pos.mpr hs_pos
  have hs2_eq : (s2Nat : ℝ) = (sNat : ℝ) * (s12 : ℝ) := by
    have : s2Nat = sNat * s12 := by decide
    exact_mod_cast this
  set mu := Cert.buildMu M
  change (match Cert.accumMuHarm mu s2Nat (M - 1) 1 0 0 0 0 with
    | none => false
    | some (sLo, sHi, cntPos, cntNeg) =>
      let aMLo : Int := Cert.intFloorDiv (-(M : Int) * sHi) s12
      let aMHi : Int := Cert.intCeilDiv (-(M : Int) * sLo) s12
      if !(decide (0 < aMLo) && decide (aMLo ≤ aMHi) && decide (aMHi < Int.ofNat sNat)) then false
      else
        let aPosHi : Int := Int.ofNat cntPos * Int.ofNat sNat + aMHi
        let aNegHi : Int := Int.ofNat cntNeg * Int.ofNat sNat
        if !(decide (aPosHi ≤ Int.ofNat aMax * Int.ofNat sNat) &&
             decide (aNegHi ≤ Int.ofNat aMax * Int.ofNat sNat)) then false
        else
          let resC0 := Cert.accumC0Loop mu sNat (M - 2) 2 0 0 0 0
          let lloM := resC0.2.2.1 + Cert.logStepLo (M - 1) sNat
          let lhiM := resC0.2.2.2 + Cert.logStepHi (M - 1) sNat
          let c0Lo : Int := resC0.1 - Int.ofNat (Cert.ceilDiv (aMHi.toNat * lhiM) (sNat * M))
          let c0Hi : Int := resC0.2.1 - Int.ofNat ((aMLo.toNat * lloM) / (sNat * M))
          if !(decide (Int.ofNat c0LoNum * Int.ofNat sNat ≤ c0Lo * 100000) &&
               decide (c0Hi * 100000 ≤ Int.ofNat c0HiNum * Int.ofNat sNat)) then false
          else
            let delta := Cert.buildDeltaLoop mu mcap (M - 1) 1 (Array.replicate (mcap + 1) 0)
            match Cert.sweepDELoop delta M (Int.ofNat sNat) aMLo aMHi mcap 1 0 0 0 0 0 with
            | none => false
            | some (cMin, cMax, wmHi0, wpHi0) =>
              decide (-cMin ≤ Int.ofNat cInMax * Int.ofNat sNat) &&
              decide (cMax ≤ Int.ofNat cInMax * Int.ofNat sNat) &&
              decide ((if -(aPosHi + Int.ofNat sNat) < cMin then
                  wmHi0 + Cert.ceilDiv (cMin - -(aPosHi + Int.ofNat sNat)).toNat (mcap + 1)
                else wmHi0) * 100000 ≤ wmNum * sNat) &&
              decide ((if cMax < aNegHi - Int.ofNat sNat then
                  wpHi0 + Cert.ceilDiv (aNegHi - Int.ofNat sNat - cMax).toNat (mcap + 1)
                else wpHi0) * 100000 ≤ wpNum * sNat)) = true at hchk
  clear_value sNat s2Nat s12 mu
  revert hchk
  cases hacc : Cert.accumMuHarm mu s2Nat (M - 1) 1 0 0 0 0 with
  | none => intro hchk; cases hchk
  | some val =>
    rcases val with ⟨sLo, sHi, cntPos, cntNeg⟩
    intro hchk
    dsimp only at hchk
    obtain ⟨htri, hsLo, hsHi, hcp, hcn⟩ :=
      accumMuHarm_spec mu s2Nat hs2_pos (M - 1) 1 le_rfl 0 0 0 0
        sLo sHi cntPos cntNeg hacc
    have hM1 : 1 + (M - 1) - 1 = M - 1 := by omega
    rw [hM1] at htri
    rw [hM1, Int.cast_zero, zero_add] at hsLo hsHi
    rw [hM1, zero_add] at hcp hcn
    have hguard {c r : Bool} (h : (if (!c) = true then false else r) = true) :
        c = true ∧ r = true := by cases c <;> simp_all
    set aMLo : Int := Cert.intFloorDiv (-(M : Int) * sHi) s12
    set aMHi : Int := Cert.intCeilDiv (-(M : Int) * sLo) s12
    simp only [Int.ofNat_eq_natCast] at hchk
    replace hchk := hguard hchk
    rcases hchk with ⟨haM_ok, hchk⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at haM_ok
    obtain ⟨⟨haMLo_pos, haM_le⟩, haMHi_lt⟩ := haM_ok
    change 0 < aMLo at haMLo_pos
    change aMLo ≤ aMHi at haM_le
    change aMHi < (sNat : ℤ) at haMHi_lt
    -- Define true sequence a d
    let aM : ℝ := -(M : ℝ) * ∑ d ∈ Icc 1 (M - 1), (mu.getD d 0 : ℝ) / (d : ℝ)
    let a (d : ℕ) : ℝ := if d = M then aM else (mu.getD d 0 : ℝ)
    have haM_enc : (aMLo : ℝ) ≤ (sNat : ℝ) * aM ∧ (sNat : ℝ) * aM ≤ (aMHi : ℝ) := by
      have hd12_r : (0 : ℝ) < (s12 : ℝ) := Nat.cast_pos.mpr hd12
      have hfl := intFloorDiv_le_real (-(M : Int) * sHi) hd12
      have hcl := real_le_intCeilDiv (-(M : Int) * sLo) hd12
      push_cast at hfl hcl
      have h1 : (-(M : ℝ) * (sHi : ℝ)) / (s12 : ℝ) ≤ (sNat : ℝ) * aM := by
        rw [div_le_iff₀ hd12_r]
        have := mul_le_mul_of_nonneg_left hsHi (Nat.cast_nonneg (α := ℝ) M)
        simp only [aM, hs2_eq] at this ⊢; linarith
      have h2 : (sNat : ℝ) * aM ≤ (-(M : ℝ) * (sLo : ℝ)) / (s12 : ℝ) := by
        rw [le_div_iff₀ hd12_r]
        have := mul_le_mul_of_nonneg_left hsLo (Nat.cast_nonneg (α := ℝ) M)
        simp only [aM, hs2_eq] at this ⊢; linarith
      exact ⟨hfl.trans h1, h2.trans hcl⟩
    have haM_01 : 0 < aM ∧ aM < 1 := by
      have h1 : (0 : ℝ) < (aMLo : ℝ) := by exact_mod_cast haMLo_pos
      have h2 : (aMHi : ℝ) < (sNat : ℝ) := by exact_mod_cast haMHi_lt
      exact ⟨by nlinarith, by nlinarith⟩
    set aPosHi : Int := (cntPos : Int) * (sNat : Int) + aMHi
    set aNegHi : Int := (cntNeg : Int) * (sNat : Int)
    replace hchk := hguard hchk
    rcases hchk with ⟨hA_ok, hchk⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hA_ok
    change aPosHi ≤ (aMax : ℤ) * (sNat : ℤ) ∧ aNegHi ≤ (aMax : ℤ) * (sNat : ℤ) at hA_ok
    have hspM : Icc 1 M = insert M (Icc 1 (M - 1)) := by
      ext d; simp only [mem_Icc, mem_insert]; omega
    have hnotM : M ∉ Icc 1 (M - 1) := by rw [mem_Icc]; omega
    have hsum0 : ∑ d ∈ Icc 1 M, a d / (d : ℝ) = 0 := by
      rw [hspM, sum_insert hnotM]
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [a, ↓reduceIte, aM]
      have hrest : ∑ d ∈ Icc 1 (M - 1), (if d = M then aM else (mu.getD d 0 : ℝ)) / (d : ℝ) =
          ∑ d ∈ Icc 1 (M - 1), (mu.getD d 0 : ℝ) / (d : ℝ) :=
        sum_congr rfl fun d hd ↦ by rw [if_neg (by have := (mem_Icc.mp hd).2; omega)]
      rw [hrest]; field_simp; ring
    have hApos_eq : ∑ d ∈ Icc 1 M, max (a d) 0 = (cntPos : ℝ) + aM := by
      rw [hspM, sum_insert hnotM, add_comm]
      congr 1
      · rw [hcp]
        have : ∑ d ∈ Icc 1 (M - 1), max (a d) 0 =
            ∑ d ∈ Icc 1 (M - 1), if mu.getD d 0 = 1 then (1 : ℝ) else 0 :=
          sum_congr rfl fun d hd ↦ by
            simp only [a, if_neg (show d ≠ M by have := (mem_Icc.mp hd).2; omega)]
            rcases htri d hd with h | h | h <;> simp [h]
        rw [this, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      · simp only [a, ↓reduceIte, max_eq_left haM_01.1.le]
    have hAneg_eq : ∑ d ∈ Icc 1 M, max (-a d) 0 = (cntNeg : ℝ) := by
      rw [hspM, sum_insert hnotM]
      have htop : max (-a M) 0 = 0 := by simp [a, max_eq_right (by linarith [haM_01.1] : -aM ≤ 0)]
      rw [htop, zero_add, hcn]
      have : ∑ d ∈ Icc 1 (M - 1), max (-a d) 0 =
          ∑ d ∈ Icc 1 (M - 1), if mu.getD d 0 = -1 then (1 : ℝ) else 0 :=
        sum_congr rfl fun d hd ↦ by
          simp only [a, if_neg (show d ≠ M by have := (mem_Icc.mp hd).2; omega)]
          rcases htri d hd with h | h | h <;> simp [h]
      rw [this, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hApos_le : (sNat : ℝ) * (∑ d ∈ Icc 1 M, max (a d) 0) ≤ (aPosHi : ℝ) := by
      rw [hApos_eq, mul_add]; simp only [aPosHi]; push_cast; linarith [haM_enc.2]
    have hAneg_le : (sNat : ℝ) * (∑ d ∈ Icc 1 M, max (-a d) 0) ≤ (aNegHi : ℝ) := by
      rw [hAneg_eq]; simp only [aNegHi]; push_cast; linarith
    have hApos_max : ∑ d ∈ Icc 1 M, max (a d) 0 ≤ (aMax : ℝ) := by
      have : (aPosHi : ℝ) ≤ (aMax : ℝ) * (sNat : ℝ) := by exact_mod_cast hA_ok.1
      nlinarith
    have hAneg_max : ∑ d ∈ Icc 1 M, max (-a d) 0 ≤ (aMax : ℝ) := by
      have : (aNegHi : ℝ) ≤ (aMax : ℝ) * (sNat : ℝ) := by exact_mod_cast hA_ok.2
      nlinarith
    -- c0 enclosure
    have hc0_sp := accumC0Loop_spec mu sNat (M - 2) 2 le_rfl
      (fun d hd ↦ htri d (mem_Icc.mpr ⟨by have := (mem_Icc.mp hd).1; omega,
        by have := (mem_Icc.mp hd).2; omega⟩))
      0 0 0 0 (by simp) (by simp)
    set resC0 := Cert.accumC0Loop mu sNat (M - 2) 2 0 0 0 0
    have hM2 : 2 + (M - 2) - 1 = M - 1 := by omega
    simp only [hM2, Int.cast_zero, zero_sub] at hc0_sp
    set lloM := resC0.2.2.1 + Cert.logStepLo (M - 1) sNat
    set lhiM := resC0.2.2.2 + Cert.logStepHi (M - 1) sNat
    set c0Lo : Int := resC0.1 - Int.ofNat (Cert.ceilDiv (aMHi.toNat * lhiM) (sNat * M))
    set c0Hi : Int := resC0.2.1 - Int.ofNat ((aMLo.toNat * lloM) / (sNat * M))
    replace hchk := hguard hchk
    rcases hchk with ⟨hC0, hchk⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hC0
    change (c0LoNum : ℤ) * (sNat : ℤ) ≤ c0Lo * 100000 ∧
      c0Hi * 100000 ≤ (c0HiNum : ℤ) * (sNat : ℤ) at hC0
    have hlogM_eq : Real.log (M : ℝ) = Real.log ((M - 1 : ℕ) : ℝ) +
        Real.log ((((M - 1 : ℕ) : ℝ) + 1) / ((M - 1 : ℕ) : ℝ)) := by
      have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
        exact_mod_cast (show M - 1 + 1 = M by omega)
      rw [hcast, Real.log_div (by positivity) (Nat.cast_ne_zero.mpr (by omega))]; ring
    have hlloM : (lloM : ℝ) ≤ (sNat : ℝ) * Real.log (M : ℝ) := by
      have hst := logStepLo_le (show 1 ≤ M - 1 by omega) sNat
      push_cast at hst
      rw [hlogM_eq, mul_add]; simp only [lloM, Nat.cast_add]; linarith [hc0_sp.2.2.1]
    have hlhiM : (sNat : ℝ) * Real.log (M : ℝ) ≤ (lhiM : ℝ) := by
      have hst := le_logStepHi (show 1 ≤ M - 1 by omega) sNat
      push_cast at hst
      rw [hlogM_eq, mul_add]; simp only [lhiM, Nat.cast_add]; linarith [hc0_sp.2.2.2]
    have hc0_enc :
        (c0Lo : ℝ) ≤ (sNat : ℝ) * (-∑ d ∈ Icc 1 M, a d * Real.log (d : ℝ) / (d : ℝ)) ∧
        (sNat : ℝ) * (-∑ d ∈ Icc 1 M, a d * Real.log (d : ℝ) / (d : ℝ)) ≤ (c0Hi : ℝ) := by
      have hdecomp : -∑ d ∈ Icc 1 M, a d * Real.log (d : ℝ) / (d : ℝ) =
          -(∑ d ∈ Icc 2 (M - 1), (mu.getD d 0 : ℝ) * Real.log (d : ℝ) / (d : ℝ)) -
            aM * Real.log (M : ℝ) / (M : ℝ) := by
        rw [hspM, sum_insert hnotM]
        have h1sp : Icc 1 (M - 1) = insert 1 (Icc 2 (M - 1)) := by
          ext d; simp only [mem_Icc, mem_insert]; omega
        rw [h1sp, sum_insert (by simp), Nat.cast_one, Real.log_one, mul_zero, zero_div, zero_add]
        have hr : ∑ d ∈ Icc 2 (M - 1), a d * Real.log (d : ℝ) / (d : ℝ) =
            ∑ d ∈ Icc 2 (M - 1), (mu.getD d 0 : ℝ) * Real.log (d : ℝ) / (d : ℝ) :=
          sum_congr rfl fun d hd ↦ by simp [a, show d ≠ M by have := (mem_Icc.mp hd).2; omega]
        rw [hr]; simp only [a, ↓reduceIte]; ring
      rw [hdecomp, mul_sub, mul_neg]
      have haMHi_cast : (aMHi.toNat : ℝ) = (aMHi : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      have haMLo_cast : (aMLo.toNat : ℝ) = (aMLo : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      have htop_hi : (sNat : ℝ) * (aM * Real.log (M : ℝ) / (M : ℝ)) ≤
          (Cert.ceilDiv (aMHi.toNat * lhiM) (sNat * M) : ℝ) := by
        refine le_trans ?_ (real_le_ceilDiv _ (Nat.mul_pos hs_pos (by omega)))
        rw [Nat.cast_mul, Nat.cast_mul, haMHi_cast]
        have hprod : ((sNat : ℝ) * aM) * ((sNat : ℝ) * Real.log (M : ℝ)) ≤ (aMHi : ℝ) * lhiM :=
          mul_le_mul haM_enc.2 hlhiM (by positivity) (by exact_mod_cast (show 0 ≤ aMHi by omega))
        rw [le_div_iff₀ (by positivity)]
        have : (sNat : ℝ) * (aM * Real.log (M : ℝ) / (M : ℝ)) * ((sNat : ℝ) * (M : ℝ)) =
            ((sNat : ℝ) * aM) * ((sNat : ℝ) * Real.log (M : ℝ)) := by field_simp
        linarith
      have htop_lo : (((aMLo.toNat * lloM) / (sNat * M) : ℕ) : ℝ) ≤
          (sNat : ℝ) * (aM * Real.log (M : ℝ) / (M : ℝ)) := by
        refine (nat_div_le_real _ _).trans ?_
        rw [Nat.cast_mul, Nat.cast_mul, haMLo_cast, div_le_iff₀ (by positivity)]
        have hprod : (aMLo : ℝ) * (lloM : ℝ) ≤
            ((sNat : ℝ) * aM) * ((sNat : ℝ) * Real.log (M : ℝ)) :=
          mul_le_mul haM_enc.1 hlloM (Nat.cast_nonneg _) (mul_nonneg hs_rpos.le haM_01.1.le)
        have : (sNat : ℝ) * (aM * Real.log (M : ℝ) / (M : ℝ)) * ((sNat : ℝ) * (M : ℝ)) =
            ((sNat : ℝ) * aM) * ((sNat : ℝ) * Real.log (M : ℝ)) := by field_simp
        linarith
      simp only [c0Lo, c0Hi, Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_natCast]
      exact ⟨sub_le_sub hc0_sp.1 htop_hi, sub_le_sub hc0_sp.2.1 htop_lo⟩
    have hc0_rat :
        (c0LoNum : ℝ) / 100000 ≤ -∑ d ∈ Icc 1 M, a d * Real.log (d : ℝ) / (d : ℝ) ∧
        -∑ d ∈ Icc 1 M, a d * Real.log (d : ℝ) / (d : ℝ) ≤ (c0HiNum : ℝ) / 100000 := by
      have h1 : (c0LoNum : ℝ) * (sNat : ℝ) ≤ (c0Lo : ℝ) * 100000 := by exact_mod_cast hC0.1
      have h2 : (c0Hi : ℝ) * 100000 ≤ (c0HiNum : ℝ) * (sNat : ℝ) := by exact_mod_cast hC0.2
      have hK : (0 : ℝ) < 100000 := by norm_num
      set c0Val : ℝ := -∑ d ∈ Icc 1 M, a d * Real.log (d : ℝ) / (d : ℝ)
      refine ⟨(div_le_iff₀ hK).mpr ((mul_le_mul_iff_right₀ hs_rpos).mp ?_),
        (le_div_iff₀ hK).mpr ((mul_le_mul_iff_right₀ hs_rpos).mp ?_)⟩
      · calc (sNat : ℝ) * (c0LoNum : ℝ) = (c0LoNum : ℝ) * (sNat : ℝ) := mul_comm _ _
          _ ≤ (c0Lo : ℝ) * 100000 := h1
          _ ≤ ((sNat : ℝ) * c0Val) * 100000 := mul_le_mul_of_nonneg_right hc0_enc.1 hK.le
          _ = (sNat : ℝ) * (c0Val * 100000) := mul_assoc _ _ _
      · calc (sNat : ℝ) * (c0Val * 100000) = ((sNat : ℝ) * c0Val) * 100000 := (mul_assoc _ _ _).symm
          _ ≤ (c0Hi : ℝ) * 100000 := mul_le_mul_of_nonneg_right hc0_enc.2 hK.le
          _ ≤ (c0HiNum : ℝ) * (sNat : ℝ) := h2
          _ = (sNat : ℝ) * (c0HiNum : ℝ) := mul_comm _ _
    -- Delta and sweep soundness
    set delta := Cert.buildDeltaLoop mu mcap (M - 1) 1 (Array.replicate (mcap + 1) 0)
    have hH_eq (m : ℕ) (hm : m ∈ Icc 1 mcap) :
        ∑ k ∈ Icc 1 m, delta.getD k 0 = ∑ d ∈ Icc 1 (M - 1), mu.getD d 0 * (m / d : ℕ) :=
      buildDelta_prefix_sum mu hM hm
    cases hsw : Cert.sweepDELoop delta M (sNat : Int) aMLo aMHi mcap 1 0 0 0 0 0 with
    | none => rw [hsw] at hchk; cases hchk
    | some swv =>
      rcases swv with ⟨cMinF, cMaxF, wmHi0, wpHi0⟩
      rw [hsw] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨hcin1, hcin2⟩, hwm_ok⟩, hwp_ok⟩ := hchk
      exact checkDE_sweep_finish hM hmcap hs_pos mu delta aMLo aMHi aPosHi aNegHi a aM
        (fun _ ↦ rfl) haM_enc hsum0 hApos_le hAneg_le hApos_max hAneg_max hA_ok hc0_rat
        hH_eq hsw hcin1 hcin2 hwm_ok hwp_ok

private noncomputable def chebQRem (u : ℝ) : ℝ := (3 / 4) * u ^ 2 + 4 * u + 5

private lemma psi_tier2_of_de {C : ℕ} (hC : 7800 ≤ C)
    (hlogC : (15 : ℝ) < Real.log ((C + 1 : ℕ) : ℝ))
    (δm δp : ℕ → ℝ) (hδ_nn : ∀ j ∈ Icc 7800 (C + 1), 0 ≤ δm j ∧ 0 ≤ δp j)
    (hwm : ∑ j ∈ Icc 7800 (C + 1), δm j / (j : ℝ) ≤ 582 / 100000)
    (hwp : ∑ j ∈ Icc 7800 (C + 1), δp j / (j : ℝ) ≤ 526 / 100000)
    (hcin_m : ∑ j ∈ Icc 7800 C, δm j ≤ 70)
    (hcin_p : ∑ j ∈ Icc 7800 C, δp j ≤ 70)
    (htail_m : δm (C + 1) ≤ 2374) (htail_p : δp (C + 1) ≤ 2374)
    (hpsi2 : ∀ x : ℝ, 1 ≤ x →
      psiFn x ≤ (99990 / 100000 : ℝ) * x +
        (∑ j ∈ Icc 7800 (C + 1), δm j * psiFn (x / (j : ℝ))) + 2373 * Real.log x + 2373 ∧
      (99989 / 100000 : ℝ) * x -
        (∑ j ∈ Icc 7800 (C + 1), δp j * psiFn (x / (j : ℝ))) - 2373 * Real.log x - 2373 ≤ psiFn x)
    (X₀ lCap lo hi : ℝ) (hX₀ : 31250000 ≤ X₀) (hlCap : Real.log X₀ ≤ lCap)
    (hlo : lo ≤ (99989 / 100000 : ℝ) - (11056 / 10000 : ℝ) * (526 / 100000 : ℝ) -
      (2373 * (lCap + 1) + 70 * chebQRem (lCap - 8) + 2374 * chebQRem (lCap - 15)) / X₀)
    (hhi : (99990 / 100000 : ℝ) + (11056 / 10000 : ℝ) * (582 / 100000 : ℝ) +
      (2373 * (lCap + 1) + 70 * chebQRem (lCap - 8) + 2374 * chebQRem (lCap - 15)) / X₀ ≤ hi)
    (x : ℝ) (hx : X₀ ≤ x) : lo * x ≤ psiFn x ∧ psiFn x ≤ hi * x := by
  have hx_pos : 0 < x := by linarith
  have hlog7800 : (8 : ℝ) < Real.log 7800 := by
    have : Real.log (7800 : ℝ) = 3 * Real.log 2 + Real.log 3 + 2 * Real.log 5 + Real.log 13 := by
      rw [show (7800 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * 3 * (5 : ℝ) ^ (2 : ℕ) * 13 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
    have hl13 : Real.log 10 < Real.log 13 := Real.log_lt_log (by norm_num) (by norm_num)
    rw [this]; linarith [log_two_tight.1, log_three_tight.1, log_five_tight.1, log_ten_tight.1]
  have hlog31 : (17 : ℝ) < Real.log 31250000 := by
    have : Real.log (31250000 : ℝ) = 4 * Real.log 2 + 9 * Real.log 5 := by
      rw [show (31250000 : ℝ) = (2 : ℝ) ^ (4 : ℕ) * (5 : ℝ) ^ (9 : ℕ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; ring
    rw [this]; linarith [log_two_tight.1, log_five_tight.1]
  have hlogX₀ : 17 < Real.log X₀ := lt_of_lt_of_le hlog31 (Real.log_le_log (by norm_num) hX₀)
  have hlogx : 17 < Real.log x := lt_of_lt_of_le hlogX₀ (Real.log_le_log (by linarith) hx)
  have hq_mono {u₁ u₂ : ℝ} (h0 : 0 ≤ u₁) (h12 : u₁ ≤ u₂) : chebQRem u₁ ≤ chebQRem u₂ := by
    unfold chebQRem; nlinarith
  have hsum_cheb (δ : ℕ → ℝ) {wCap : ℝ}
      (hnn : ∀ j ∈ Icc 7800 (C + 1), 0 ≤ δ j)
      (hw : ∑ j ∈ Icc 7800 (C + 1), δ j / (j : ℝ) ≤ wCap)
      (hcin : ∑ j ∈ Icc 7800 C, δ j ≤ 70) (htl : δ (C + 1) ≤ 2374) :
      ∑ j ∈ Icc 7800 (C + 1), δ j * psiFn (x / (j : ℝ)) ≤
        (11056 / 10000 : ℝ) * wCap * x +
          70 * chebQRem (Real.log x - 8) + 2374 * chebQRem (Real.log x - 15) := by
    have hpw (j : ℕ) (hj : j ∈ Icc 7800 (C + 1)) :
        psiFn (x / (j : ℝ)) ≤ (11056 / 10000 : ℝ) * (x / (j : ℝ)) +
          chebQRem (if j ≤ C then Real.log x - 8 else Real.log x - 15) := by
      have hj1 := (mem_Icc.mp hj).1
      have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
      have hch := psi_cheb30_le (div_pos hx_pos hj_pos)
      have hrem : chebQRem (logPos (x / (j : ℝ))) ≤
          chebQRem (if j ≤ C then Real.log x - 8 else Real.log x - 15) := by
        refine hq_mono (le_max_left _ _) ?_
        split_ifs with hjC
        · have hlj : (8 : ℝ) < Real.log (j : ℝ) :=
            lt_of_lt_of_le hlog7800 (Real.log_le_log (by norm_num) (by exact_mod_cast hj1))
          exact max_le (by linarith) (by rw [Real.log_div hx_pos.ne' hj_pos.ne']; linarith)
        · have hjeq : j = C + 1 := by have := (mem_Icc.mp hj).2; omega
          subst hjeq
          exact max_le (by linarith) (by rw [Real.log_div hx_pos.ne' hj_pos.ne']; linarith)
      unfold chebQRem at hrem ⊢; linarith
    have hsp : Icc 7800 (C + 1) = insert (C + 1) (Icc 7800 C) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have hB : ∑ j ∈ Icc 7800 (C + 1),
          δ j * chebQRem (if j ≤ C then Real.log x - 8 else Real.log x - 15) =
        (∑ j ∈ Icc 7800 C, δ j) * chebQRem (Real.log x - 8) +
          δ (C + 1) * chebQRem (Real.log x - 15) := by
      rw [hsp, sum_insert (by rw [mem_Icc]; omega), if_neg (by omega), add_comm]
      have h1 : ∑ j ∈ Icc 7800 C,
            δ j * chebQRem (if j ≤ C then Real.log x - 8 else Real.log x - 15) =
          (∑ j ∈ Icc 7800 C, δ j) * chebQRem (Real.log x - 8) := by
        rw [sum_mul]; exact sum_congr rfl fun j hj ↦ by rw [if_pos (mem_Icc.mp hj).2]
      rw [h1]
    calc
      ∑ j ∈ Icc 7800 (C + 1), δ j * psiFn (x / (j : ℝ))
        ≤ ∑ j ∈ Icc 7800 (C + 1), δ j * ((11056 / 10000 : ℝ) * (x / (j : ℝ)) +
            chebQRem (if j ≤ C then Real.log x - 8 else Real.log x - 15)) :=
          sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hpw j hj) (hnn j hj)
      _ = (11056 / 10000 : ℝ) * x * (∑ j ∈ Icc 7800 (C + 1), δ j / (j : ℝ)) +
            (∑ j ∈ Icc 7800 C, δ j) * chebQRem (Real.log x - 8) +
            δ (C + 1) * chebQRem (Real.log x - 15) := by
          simp only [mul_add, sum_add_distrib]
          have hA : ∑ j ∈ Icc 7800 (C + 1), δ j * ((11056 / 10000 : ℝ) * (x / (j : ℝ))) =
              (11056 / 10000 : ℝ) * x * ∑ j ∈ Icc 7800 (C + 1), δ j / (j : ℝ) := by
            rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
          rw [hA, hB]; ring
      _ ≤ _ := by
          have hq8_nn : 0 ≤ chebQRem (Real.log x - 8) := by
            unfold chebQRem; nlinarith [sq_nonneg (Real.log x - 8)]
          have hq15_nn : 0 ≤ chebQRem (Real.log x - 15) := by
            unfold chebQRem; nlinarith [sq_nonneg (Real.log x - 15)]
          linarith [mul_le_mul_of_nonneg_left hw
            (show (0 : ℝ) ≤ (11056 / 10000) * x by positivity),
            mul_le_mul_of_nonneg_right hcin hq8_nn,
            mul_le_mul_of_nonneg_right htl hq15_nn]
  have hrem_le :
      (2373 * (Real.log x + 1) + 70 * chebQRem (Real.log x - 8) +
        2374 * chebQRem (Real.log x - 15)) / x ≤
      (2373 * (lCap + 1) + 70 * chebQRem (lCap - 8) + 2374 * chebQRem (lCap - 15)) / X₀ := by
    have ha1 := log_add_one_div_anti (by linarith) hx
    have ha2 := cheb30_rem_anti (c := 8) (by linarith) hx (by linarith)
    have ha3 := cheb30_rem_anti (c := 15) (by linarith) hx (by linarith)
    have hc1 : (Real.log X₀ + 1) / X₀ ≤ (lCap + 1) / X₀ :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hc2 : chebQRem (Real.log X₀ - 8) / X₀ ≤ chebQRem (lCap - 8) / X₀ :=
      div_le_div_of_nonneg_right (hq_mono (by linarith) (by linarith)) (by linarith)
    have hc3 : chebQRem (Real.log X₀ - 15) / X₀ ≤ chebQRem (lCap - 15) / X₀ :=
      div_le_div_of_nonneg_right (hq_mono (by linarith) (by linarith)) (by linarith)
    have hs1 : (2373 * (Real.log x + 1) + 70 * chebQRem (Real.log x - 8) +
        2374 * chebQRem (Real.log x - 15)) / x =
        2373 * ((Real.log x + 1) / x) + 70 * (chebQRem (Real.log x - 8) / x) +
        2374 * (chebQRem (Real.log x - 15) / x) := by ring
    have hs2 : (2373 * (lCap + 1) + 70 * chebQRem (lCap - 8) +
        2374 * chebQRem (lCap - 15)) / X₀ =
        2373 * ((lCap + 1) / X₀) + 70 * (chebQRem (lCap - 8) / X₀) +
        2374 * (chebQRem (lCap - 15) / X₀) := by ring
    rw [hs1, hs2]; unfold chebQRem at hc2 hc3 ⊢; linarith
  rw [div_le_iff₀ hx_pos] at hrem_le
  obtain ⟨hub, hlb⟩ := hpsi2 x (by linarith)
  have hsm := hsum_cheb δm (fun j hj ↦ (hδ_nn j hj).1) hwm hcin_m htail_m
  have hsp := hsum_cheb δp (fun j hj ↦ (hδ_nn j hj).2) hwp hcin_p htail_p
  have hlo_x := mul_le_mul_of_nonneg_right hlo hx_pos.le
  have hhi_x := mul_le_mul_of_nonneg_right hhi hx_pos.le
  rw [sub_mul, sub_mul] at hlo_x; rw [add_mul, add_mul] at hhi_x
  exact ⟨by linarith, by linarith⟩

/-- **Proposition 3.3(2) (All four certified Chebyshev tiers from `checkDiamondErdos = true`)**. -/
theorem psi_tiers_of_cert (hDE : Cert.checkDiamondErdos = true) :
    (∀ x : ℝ, 312500 ≤ x →
      (960 / 1000 : ℝ) * x ≤ psiFn x ∧ psiFn x ≤ (1036 / 1000 : ℝ) * x) ∧
    (∀ x : ℝ, 31250000 ≤ x →
      (991 / 1000 : ℝ) * x ≤ psiFn x ∧ psiFn x ≤ (10094 / 10000 : ℝ) * x) ∧
    (∀ x : ℝ, 125000000 ≤ x →
      (993 / 1000 : ℝ) * x ≤ psiFn x ∧ psiFn x ≤ (10074 / 10000 : ℝ) * x) ∧
    (∀ x : ℝ, (10 : ℝ) ^ 14 ≤ x →
      (994 / 1000 : ℝ) * x ≤ psiFn x ∧ psiFn x ≤ (10064 / 10000 : ℝ) * x) := by
  unfold Cert.checkDiamondErdos at hDE
  rw [Bool.and_eq_true] at hDE
  obtain ⟨hDE1, hDE2⟩ := hDE
  -- Tier 0 from checkDE(1500, 180_000) + psi_le_log4_mul
  have hT0 : ∀ x : ℝ, 312500 ≤ x →
      (960 / 1000 : ℝ) * x ≤ psiFn x ∧ psiFn x ≤ (1036 / 1000 : ℝ) * x := by
    obtain ⟨_, _, δm, δp, hδ_nn, hwm, hwp, _, _, _, _, hpsi⟩ := checkDE_sound hDE1
    intro x hx
    have hx_pos : 0 < x := by linarith
    obtain ⟨hub, hlb⟩ := hpsi x (by linarith)
    have hsm : ∑ j ∈ Icc 1500 180001, δm j * psiFn (x / (j : ℝ)) ≤
        ((13863 / 10000 : ℝ) * (1103 / 100000 : ℝ)) * x := by
      calc
        ∑ j ∈ Icc 1500 180001, δm j * psiFn (x / (j : ℝ))
          ≤ ∑ j ∈ Icc 1500 180001, δm j * ((13863 / 10000 : ℝ) * (x / (j : ℝ))) :=
            sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
              (psi_le_log4_mul (div_pos hx_pos (by
                have := (mem_Icc.mp hj).1; positivity))).2 (hδ_nn j hj).1
        _ = (13863 / 10000 : ℝ) * x * ∑ j ∈ Icc 1500 180001, δm j / (j : ℝ) := by
            rw [mul_sum]; refine sum_congr rfl fun j _ ↦ by ring
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left hwm
              (show (0 : ℝ) ≤ (13863 / 10000) * x by positivity)
            linarith
    have hsp : ∑ j ∈ Icc 1500 180001, δp j * psiFn (x / (j : ℝ)) ≤
        ((13863 / 10000 : ℝ) * (1408 / 100000 : ℝ)) * x := by
      calc
        ∑ j ∈ Icc 1500 180001, δp j * psiFn (x / (j : ℝ))
          ≤ ∑ j ∈ Icc 1500 180001, δp j * ((13863 / 10000 : ℝ) * (x / (j : ℝ))) :=
            sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
              (psi_le_log4_mul (div_pos hx_pos (by
                have := (mem_Icc.mp hj).1; positivity))).2 (hδ_nn j hj).2
        _ = (13863 / 10000 : ℝ) * x * ∑ j ∈ Icc 1500 180001, δp j / (j : ℝ) := by
            rw [mul_sum]; refine sum_congr rfl fun j _ ↦ by ring
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left hwp
              (show (0 : ℝ) ≤ (13863 / 10000) * x by positivity)
            linarith
    have hlogX0 : Real.log 312500 < 1266 / 100 := by
      have : Real.log (312500 : ℝ) = 2 * Real.log 2 + 7 * Real.log 5 := by
        rw [show (312500 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * (5 : ℝ) ^ (7 : ℕ) by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
      rw [this]; linarith [log_two_tight.2, log_five_tight.2]
    have herr : 459 * Real.log x + 459 ≤
        (459 * ((1266 / 100 : ℝ) + 1) / 312500) * x := by
      have h1 := log_add_one_div_anti (x₀ := 312500) (by norm_num) hx
      have h2 : (Real.log x + 1) / x ≤ ((1266 / 100 : ℝ) + 1) / 312500 :=
        h1.trans (by linarith)
      rw [div_le_iff₀ hx_pos] at h2
      nlinarith
    push_cast at hub hlb
    exact ⟨by nlinarith, by nlinarith⟩
  -- Common envelope for Tiers 1–3 from checkDE(7800, 3_900_000) + psi_cheb30_le
  obtain ⟨_, _, δm, δp, hδ_nn, hwm, hwp, hcin_m, hcin_p, htail_m, htail_p, hpsi2⟩ :=
    checkDE_sound hDE2
  have hlog39M : (15 : ℝ) < Real.log ((3900000 + 1 : ℕ) : ℝ) := by
    have hgt : Real.log 3900000 < Real.log ((3900000 + 1 : ℕ) : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have : Real.log (3900000 : ℝ) = Real.log 3 + 5 * Real.log 10 + Real.log 13 := by
      rw [show (3900000 : ℝ) = 3 * (10 : ℝ) ^ (5 : ℕ) * 13 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    have hl13 : Real.log (5 / 2) + Real.log 5 < Real.log 13 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    rw [this] at hgt; rw [Real.log_div (by norm_num) (by norm_num)] at hl13
    linarith [log_two_tight.2, log_three_tight.1, log_five_tight.1, log_ten_tight.1]
  have hstep := psi_tier2_of_de (C := 3900000) (by omega) hlog39M δm δp hδ_nn
    (by simpa only [Nat.cast_ofNat] using hwm)
    (by simpa only [Nat.cast_ofNat] using hwp)
    (by simpa only [Nat.cast_ofNat] using hcin_m)
    (by simpa only [Nat.cast_ofNat] using hcin_p)
    (by norm_num at htail_m; exact htail_m)
    (by norm_num at htail_p; exact htail_p)
    (fun x hx ↦ by simpa only [Nat.cast_ofNat] using hpsi2 x hx)
  refine ⟨hT0, ?_, ?_, ?_⟩
  · have h31_l : Real.log (31250000 : ℝ) ≤ 1726 / 100 := by
      rw [show (31250000 : ℝ) = (2 : ℝ) ^ (4 : ℕ) * (5 : ℝ) ^ (9 : ℕ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      push_cast; linarith [log_two_tight.2, log_five_tight.2]
    exact hstep 31250000 (1726 / 100) (991 / 1000) (10094 / 10000) le_rfl h31_l
      (by unfold chebQRem; norm_num) (by unfold chebQRem; norm_num)
  · have h125_l : Real.log (125000000 : ℝ) ≤ 1865 / 100 := by
      rw [show (125000000 : ℝ) = (2 : ℝ) ^ (6 : ℕ) * (5 : ℝ) ^ (9 : ℕ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      push_cast; linarith [log_two_tight.2, log_five_tight.2]
    exact hstep 125000000 (1865 / 100) (993 / 1000) (10074 / 10000) (by norm_num) h125_l
      (by unfold chebQRem; norm_num) (by unfold chebQRem; norm_num)
  · have h14_l : Real.log ((10 : ℝ) ^ 14) ≤ 3224 / 100 := by
      rw [Real.log_pow]; push_cast; linarith [log_ten_tight.2]
    exact hstep ((10 : ℝ) ^ 14) (3224 / 100) (994 / 1000) (10064 / 10000) (by norm_num) h14_l
      (by unfold chebQRem; norm_num) (by unfold chebQRem; norm_num)

end Erdos542

end
