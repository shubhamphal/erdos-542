module

public import Erdos542.Buchstab
public import Erdos542.BaseCert

@[expose] public section

/-!
# Section 8: Closure of Conditions (A) and (D'), Effective Rate, and Main Layer-1 Theorems

Assuming `Cert.allCertsValid = true` (with zero `native_decide`, zero `sorry`, and zero external
number-theoretic citations), this module proves:
1. Condition (A): `∑ ℓ ∈ Icc 1 N, tailDelta ε₀ ℓ ≤ 31 / 2048` for all `N ≥ 1` (two closed-form
   geometric series).
2. Condition (D'): tail dual feasibility for every integer `b ≥ 2 P₁ = 10⁹` (five exhaustive
   23-bin telescoping rational sums plus elementary sieve tail telescoping on `[6, ∞)`).
3. `Erdos542.erdos_542_effective_of_cert`: explicit `(log (log n)) ^ (-13 / 10)` upper bound for
   all `n ≥ 16` (constant `3 / 2`) and for all `n ≥ ⌈exp 1_015_000_000⌉₊` (constant `1 / 100`).
4. `Erdos542.erdos_542_one_add_little_o_of_cert`: exact Layer-1 proof of the open variant
   `Erdos542.erdos_542.variants.one_add_little_o`.
-/

open Finset Filter
open scoped Topology

namespace Erdos542

/-! ### Computable Rational Log/Power Enclosures and Elementary Exponential Inequalities -/

private lemma ceilDiv_ge_div (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (Cert.ceilDiv a b : ℝ) := by
  have hb_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hb_r]
  have hn : a ≤ Cert.ceilDiv a b * b := by
    unfold Cert.ceilDiv
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · have hdm := Nat.div_add_mod (a + b - 1) b
      have hrm := Nat.mod_lt (a + b - 1) hb
      rw [mul_comm]; omega
  exact_mod_cast hn

private def logRatLo (p q S : ℕ) : ℕ :=
  ((List.range (p - q)).map fun i ↦ Cert.logStepLo (q + i) S).sum

private def logRatHi (p q S : ℕ) : ℕ :=
  ((List.range (p - q)).map fun i ↦ Cert.logStepHi (q + i) S).sum

private lemma logRatLo_le {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) (S : ℕ) :
    (logRatLo p q S : ℝ) ≤ (S : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) := by
  unfold logRatLo
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqp
  clear hqp; rw [Nat.add_sub_cancel_left]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  induction d with
  | zero => simp [div_self hq_pos.ne']
  | succ d ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, Nat.cast_add]
    have hst := logStepLo_le (q := q + d) (by omega) S
    have hqd_pos : (0 : ℝ) < ((q + d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have htel : Real.log (((q + d : ℕ) : ℝ) / (q : ℝ)) +
        Real.log ((((q + d : ℕ) : ℝ) + 1) / ((q + d : ℕ) : ℝ)) =
        Real.log (((q + (d + 1) : ℕ) : ℝ) / (q : ℝ)) := by
      rw [← Real.log_mul (div_pos hqd_pos hq_pos).ne' (by positivity)]
      congr 1; push_cast; field_simp; ring
    have h1 : (((q + d + 1 : ℕ) : ℝ)) = ((q + d : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [h1] at hst
    have hmul : (S : ℝ) * Real.log (((q + (d + 1) : ℕ) : ℝ) / (q : ℝ)) =
        (S : ℝ) * Real.log (((q + d : ℕ) : ℝ) / (q : ℝ)) +
        (S : ℝ) * Real.log ((((q + d : ℕ) : ℝ) + 1) / ((q + d : ℕ) : ℝ)) := by
      rw [← htel, mul_add]
    push_cast at ih hst hmul ⊢; linarith

private lemma le_logRatHi {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) (S : ℕ) :
    (S : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) ≤ (logRatHi p q S : ℝ) := by
  unfold logRatHi
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqp
  clear hqp; rw [Nat.add_sub_cancel_left]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  induction d with
  | zero => simp [div_self hq_pos.ne']
  | succ d ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, Nat.cast_add]
    have hst := le_logStepHi (q := q + d) (by omega) S
    have hqd_pos : (0 : ℝ) < ((q + d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have htel : Real.log (((q + d : ℕ) : ℝ) / (q : ℝ)) +
        Real.log ((((q + d : ℕ) : ℝ) + 1) / ((q + d : ℕ) : ℝ)) =
        Real.log (((q + (d + 1) : ℕ) : ℝ) / (q : ℝ)) := by
      rw [← Real.log_mul (div_pos hqd_pos hq_pos).ne' (by positivity)]
      congr 1; push_cast; field_simp; ring
    have h1 : (((q + d + 1 : ℕ) : ℝ)) = ((q + d : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [h1] at hst
    have hmul : (S : ℝ) * Real.log (((q + (d + 1) : ℕ) : ℝ) / (q : ℝ)) =
        (S : ℝ) * Real.log (((q + d : ℕ) : ℝ) / (q : ℝ)) +
        (S : ℝ) * Real.log ((((q + d : ℕ) : ℝ) + 1) / ((q + d : ℕ) : ℝ)) := by
      rw [← htel, mul_add]
    push_cast at ih hst hmul ⊢; linarith

private def rpowRatLo (p q bnum bden : ℕ) : ℕ :=
  let g := Nat.gcd p q
  let p' := p / g
  let q' := q / g
  if p' ≤ q' then fpScale
  else expIntLo ((((logRatLo p' q' 10000000 * bnum) / (10 * bden) : ℕ) : ℤ))

private def rpowRatHi (p q bnum bden : ℕ) : ℕ :=
  let g := Nat.gcd p q
  let p' := p / g
  let q' := q / g
  if p' ≤ q' then fpScale
  else expIntHi ((Cert.ceilDiv (logRatHi p' q' 10000000 * bnum) (10 * bden) : ℕ) : ℤ)

private lemma div_gcd_ratio_eq {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    let g := Nat.gcd p q
    1 ≤ q / g ∧ q / g ≤ p / g ∧ ((p / g : ℕ) : ℝ) / ((q / g : ℕ) : ℝ) = (p : ℝ) / (q : ℝ) := by
  intro g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p (by omega)
  have hgp : p / g * g = p := Nat.div_mul_cancel (Nat.gcd_dvd_left p q)
  have hgq : q / g * g = q := Nat.div_mul_cancel (Nat.gcd_dvd_right p q)
  have hq1 : 1 ≤ q / g := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right p q)) hg_pos
  have hle : q / g ≤ p / g := Nat.div_le_div_right hqp
  refine ⟨hq1, hle, ?_⟩
  have hpr : ((p / g : ℕ) : ℝ) * (g : ℝ) = (p : ℝ) := by exact_mod_cast hgp
  have hqr : ((q / g : ℕ) : ℝ) * (g : ℝ) = (q : ℝ) := by exact_mod_cast hgq
  have hg_ne : (g : ℝ) ≠ 0 := (Nat.cast_pos.mpr hg_pos).ne'
  rw [← hpr, ← hqr, mul_div_mul_right _ _ hg_ne]

private lemma rpowRatLo_le {p q bnum bden : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) (hbd : 0 < bden) :
    (rpowRatLo p q bnum bden : ℝ) ≤
      (fpScale : ℝ) * ((p : ℝ) / (q : ℝ)) ^ ((bnum : ℝ) / (bden : ℝ)) := by
  obtain ⟨hq1, hle, hrat⟩ := div_gcd_ratio_eq hq hqp
  set g := Nat.gcd p q
  set p' := p / g
  set q' := q / g
  have hfp_eq : (fpScale : ℝ) = 1000000 := by unfold fpScale; norm_num
  dsimp only [rpowRatLo, g, p', q']
  split_ifs with h
  · have heq : p' = q' := le_antisymm h hle
    rw [← hrat, heq, div_self (Nat.cast_pos.mpr hq1).ne', Real.one_rpow, mul_one]
  · set m : ℕ := logRatLo p' q' 10000000 * bnum / (10 * bden)
    refine (expIntLo_le (m : ℤ)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← hrat, Real.rpow_def_of_pos (div_pos (Nat.cast_pos.mpr (by omega))
      (Nat.cast_pos.mpr hq1))]
    refine Real.exp_le_exp.mpr ?_
    have hm : (m : ℝ) ≤ ((logRatLo p' q' 10000000 : ℝ) * (bnum : ℝ)) / (10 * (bden : ℝ)) := by
      have h1 : m * (10 * bden) ≤ logRatLo p' q' 10000000 * bnum := Nat.div_mul_le_self _ _
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast h1
    have hl := logRatLo_le hq1 hle 10000000
    have hbd_ne : (bden : ℝ) ≠ 0 := (Nat.cast_pos.mpr hbd).ne'
    rw [Int.cast_natCast, hfp_eq]
    calc
      (m : ℝ) / 1000000
        ≤ ((logRatLo p' q' 10000000 : ℝ) * (bnum : ℝ)) / (10 * (bden : ℝ)) / 1000000 :=
          div_le_div_of_nonneg_right hm (by norm_num)
      _ ≤ ((10000000 : ℝ) * Real.log ((p' : ℝ) / (q' : ℝ)) * (bnum : ℝ)) /
            (10 * (bden : ℝ)) / 1000000 := by
          gcongr; exact_mod_cast hl
      _ = Real.log ((p' : ℝ) / (q' : ℝ)) * ((bnum : ℝ) / (bden : ℝ)) := by field_simp; ring

private lemma le_rpowRatHi {p q bnum bden : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) (hbd : 0 < bden) :
    (fpScale : ℝ) * ((p : ℝ) / (q : ℝ)) ^ ((bnum : ℝ) / (bden : ℝ)) ≤
      (rpowRatHi p q bnum bden : ℝ) := by
  obtain ⟨hq1, hle, hrat⟩ := div_gcd_ratio_eq hq hqp
  set g := Nat.gcd p q
  set p' := p / g
  set q' := q / g
  have hfp_eq : (fpScale : ℝ) = 1000000 := by unfold fpScale; norm_num
  dsimp only [rpowRatHi, g, p', q']
  split_ifs with h
  · have heq : p' = q' := le_antisymm h hle
    rw [← hrat, heq, div_self (Nat.cast_pos.mpr hq1).ne', Real.one_rpow, mul_one]
  · set m : ℕ := Cert.ceilDiv (logRatHi p' q' 10000000 * bnum) (10 * bden)
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (le_expIntHi (m : ℤ))
    rw [← hrat, Real.rpow_def_of_pos (div_pos (Nat.cast_pos.mpr (by omega))
      (Nat.cast_pos.mpr hq1))]
    refine Real.exp_le_exp.mpr ?_
    have hm : ((logRatHi p' q' 10000000 : ℝ) * (bnum : ℝ)) / (10 * (bden : ℝ)) ≤ (m : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        ceilDiv_ge_div (logRatHi p' q' 10000000 * bnum) (10 * bden) (by omega)
    have hl : (10000000 : ℝ) * Real.log ((p' : ℝ) / (q' : ℝ)) ≤ (logRatHi p' q' 10000000 : ℝ) := by
      simpa only [Nat.cast_ofNat] using le_logRatHi hq1 hle 10000000
    have hbd_ne : (bden : ℝ) ≠ 0 := (Nat.cast_pos.mpr hbd).ne'
    rw [Int.cast_natCast, hfp_eq]
    calc
      Real.log ((p' : ℝ) / (q' : ℝ)) * ((bnum : ℝ) / (bden : ℝ))
        = ((10000000 : ℝ) * Real.log ((p' : ℝ) / (q' : ℝ)) * (bnum : ℝ)) /
            (10 * (bden : ℝ)) / 1000000 := by field_simp; ring
      _ ≤ ((logRatHi p' q' 10000000 : ℝ) * (bnum : ℝ)) / (10 * (bden : ℝ)) / 1000000 := by gcongr
      _ ≤ (m : ℝ) / 1000000 := div_le_div_of_nonneg_right hm (by norm_num)

private lemma one_sub_exp_neg_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

private lemma sub_half_sq_le_one_sub_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ 1 - Real.exp (-x) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · norm_num
  · let f (t : ℝ) : ℝ := Real.exp (-t) - (1 - t + t ^ 2 / 2)
    have hdf : ∀ t : ℝ, HasDerivAt f (-Real.exp (-t) + 1 - t) t := fun t ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t :=
        (HasDerivAt.comp (h₂ := Real.exp) (h := Neg.neg) t
          (Real.hasDerivAt_exp (-t)) (hasDerivAt_id' t).neg).congr_deriv (by ring)
      have h2 : HasDerivAt (fun u : ℝ ↦ 1 - u + u ^ 2 / 2) (-1 + t) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring)
    obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope f hpos
      (fun t _ ↦ (hdf t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdf t).differentiableAt.differentiableWithinAt)
    rw [(hdf ξ).deriv, sub_zero] at hsl
    have hle : (f x - f 0) / x ≤ 0 := by rw [← hsl]; linarith [one_sub_exp_neg_le ξ]
    have hmul := mul_nonpos_of_nonpos_of_nonneg hle hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, sub_zero] at hmul; dsimp only [f] at hmul; linarith

/-! ### Tail Schedule Enclosures -/

private lemma tailR1_bounds :
    (200301186 : ℝ) / 10000000 < tailR1 ∧ tailR1 < (200301187 : ℝ) / 10000000 := by
  unfold tailR1 tailP1; push_cast; exact log_P1_bounds

private lemma tailR_ge_R1 (ℓ : ℕ) : tailR1 ≤ tailR ℓ := by
  unfold tailR
  exact le_mul_of_one_le_right (by linarith [tailR1_bounds.1])
    (Real.one_le_exp (by unfold tailH; positivity))

private lemma tailR_succ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : tailR (ℓ + 1) = Real.exp tailH * tailR ℓ := by
  simp only [tailR, Nat.add_sub_cancel]
  have he : (ℓ : ℝ) * tailH = ((ℓ - 1 : ℕ) : ℝ) * tailH + tailH := by
    rw [Nat.cast_sub hℓ]; ring
  rw [he, Real.exp_add]; ring

private lemma tailP_ge_P1 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : tailP1 ≤ tailP ℓ := by
  rw [← tailP_one]
  rcases eq_or_lt_of_le hℓ with rfl | hlt
  · exact le_rfl
  · exact (tailP_strictMono le_rfl hlt).le

private lemma log_tailP_bounds {ℓ : ℕ} (_hℓ : 1 ≤ ℓ) :
    tailR ℓ ≤ Real.log (tailP ℓ : ℝ) ∧ Real.log (tailP ℓ : ℝ) ≤ tailLambda1⁻¹ * tailR ℓ := by
  have hR1 : (20 : ℝ) < tailR1 := by linarith [tailR1_bounds.1]
  have hr_ge : tailR1 ≤ tailR ℓ := tailR_ge_R1 ℓ
  have hr_pos : 0 < tailR ℓ := by linarith
  have hexp_pos : 0 < Real.exp (tailR ℓ) := Real.exp_pos _
  have hlo_P : Real.exp (tailR ℓ) ≤ (tailP ℓ : ℝ) := Nat.le_ceil _
  have hP_pos : (0 : ℝ) < (tailP ℓ : ℝ) := lt_of_lt_of_le hexp_pos hlo_P
  have h1 : tailR ℓ ≤ Real.log (tailP ℓ : ℝ) := by
    rw [← Real.log_exp (tailR ℓ)]; exact Real.log_le_log hexp_pos hlo_P
  have hhi_P : (tailP ℓ : ℝ) < Real.exp (tailR ℓ) * (1 + Real.exp (-tailR ℓ)) := by
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact Nat.ceil_lt_add_one hexp_pos.le
  have hlg : Real.log (tailP ℓ : ℝ) ≤ tailR ℓ + Real.exp (-tailR ℓ) := by
    have ha := (Real.log_lt_log hP_pos hhi_P).le
    rw [Real.log_mul hexp_pos.ne' (by positivity), Real.log_exp] at ha
    have hb : Real.log (1 + Real.exp (-tailR ℓ)) ≤ Real.exp (-tailR ℓ) :=
      (Real.log_le_iff_le_exp (by positivity)).mpr
        (by linarith [Real.add_one_le_exp (Real.exp (-tailR ℓ))])
    linarith
  have hP1_exp : (tailP1 : ℝ) ≤ Real.exp (tailR ℓ) := by
    calc (tailP1 : ℝ) = Real.exp tailR1 := by
          unfold tailR1; rw [Real.exp_log (by unfold tailP1; norm_num)]
      _ ≤ Real.exp (tailR ℓ) := Real.exp_le_exp.mpr hr_ge
  have hinv_le : 1 / (Real.exp (tailR ℓ) * tailR ℓ) ≤ 1 / ((tailP1 : ℝ) * tailR1) :=
    one_div_le_one_div_of_le (mul_pos (by unfold tailP1; norm_num) (by linarith))
      (mul_le_mul hP1_exp hr_ge (by linarith) hexp_pos.le)
  have h2 : tailR ℓ + Real.exp (-tailR ℓ) ≤ tailLambda1⁻¹ * tailR ℓ := by
    unfold tailLambda1; rw [inv_inv]
    have heq : tailR ℓ + Real.exp (-tailR ℓ) =
        (1 + 1 / (Real.exp (tailR ℓ) * tailR ℓ)) * tailR ℓ := by
      rw [Real.exp_neg]; field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
  exact ⟨h1, hlg.trans h2⟩

private lemma tailLambda1_bounds :
    (99999999 : ℝ) / 100000000 < tailLambda1 ∧
    tailLambda1 ≤ 1 ∧
    tailLambda1⁻¹ < (10000000001 : ℝ) / 10000000000 := by
  have hR1 : (20 : ℝ) < tailR1 := by linarith [tailR1_bounds.1]
  have hP1 : (tailP1 : ℝ) = 500000000 := by unfold tailP1; norm_num
  have hinv_lt : 1 / ((tailP1 : ℝ) * tailR1) < 1 / 10000000000 := by
    rw [hP1]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hinv_pos : 0 < 1 / ((tailP1 : ℝ) * tailR1) := by rw [hP1]; positivity
  have h3 : tailLambda1⁻¹ < (10000000001 : ℝ) / 10000000000 := by
    unfold tailLambda1; rw [inv_inv]; linarith
  have h2 : tailLambda1 ≤ 1 := by
    unfold tailLambda1; exact inv_le_one_of_one_le₀ (by linarith)
  have h1 : (99999999 : ℝ) / 100000000 < tailLambda1 := by
    unfold tailLambda1
    rw [lt_inv_comm₀ (by norm_num) (by positivity)]
    linarith
  exact ⟨h1, h2, h3⟩

private lemma exp_tailH_le : Real.exp tailH ≤ (1010057 : ℝ) / 1000000 := by
  have h := le_expIntHi 10000
  have hv : expIntHi 10000 = 1010057 := by decide
  have hf : (fpScale : ℝ) = 1000000 := by unfold fpScale; norm_num
  rw [hv, hf, show ((10000 : ℤ) : ℝ) / 1000000 = tailH by unfold tailH; norm_num] at h
  norm_num at h; linarith

private lemma tailR_291_gt : (364 : ℝ) < tailR 291 := by
  have h := expIntLo_le 2900000
  have hv : expIntLo 2900000 = 18174048 := by decide
  have hf : (fpScale : ℝ) = 1000000 := by unfold fpScale; norm_num
  rw [hv, hf] at h; push_cast at h
  unfold tailR tailH
  have hex : (((291 - 1 : ℕ) : ℝ) * (1 / 100)) = (2900000 : ℝ) / 1000000 := by norm_num
  rw [hex]
  have he : (18174048 : ℝ) / 1000000 ≤ Real.exp ((2900000 : ℝ) / 1000000) := by linarith
  have hR := tailR1_bounds.1
  nlinarith

/-! ### Theorem 8.1(1): Closure of Condition (A) -/

private lemma inv_mertensD_le_of_abs {y E r0 : ℝ} (hy : 1 < y) (hE : 0 ≤ E) (hr0 : 0 < r0)
    (hry : r0 ≤ Real.log y)
    (hm : |Real.log (mertensD y * Real.log y) + Real.eulerMascheroniConstant| ≤ E / Real.log y) :
    1 / mertensD y ≤
      Real.exp Real.eulerMascheroniConstant * Real.exp (E / r0) * Real.log y := by
  have hDy : 0 < mertensD y := mertensD_pos y
  have hly : 0 < Real.log y := Real.log_pos hy
  have h1 : -(Real.log (mertensD y * Real.log y) + Real.eulerMascheroniConstant) ≤ E / r0 :=
    (by linarith [(abs_le.mp hm).1] : _ ≤ E / Real.log y).trans
      (div_le_div_of_nonneg_left hE hr0 hry)
  have hex := Real.exp_le_exp.mpr h1
  rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (mul_pos hDy hly)] at hex
  rw [div_le_iff₀ hDy]
  calc (1 : ℝ)
      = (mertensD y * Real.log y)⁻¹ * (Real.exp Real.eulerMascheroniConstant)⁻¹ *
          (Real.exp Real.eulerMascheroniConstant * Real.log y * mertensD y) := by field_simp
    _ ≤ Real.exp (E / r0) * (Real.exp Real.eulerMascheroniConstant * Real.log y * mertensD y) :=
        mul_le_mul_of_nonneg_right hex (by positivity)
    _ = Real.exp Real.eulerMascheroniConstant * Real.exp (E / r0) * Real.log y * mertensD y := by
        ring

private lemma tailBigB_closed (m : ℕ) :
    tailBigB m =
      if m ≤ 290 then (117 / 10000 : ℝ) * (m : ℝ)
      else (117 / 10000 : ℝ) * 290 + (13 / 1000 : ℝ) * ((m - 290 : ℕ) : ℝ) := by
  induction m with
  | zero => simp [tailBigB]
  | succ m ih =>
    rw [tailBigB_succ, ih]; unfold tailH tailBeta
    by_cases h1 : m + 1 ≤ 290
    · have h0 : m ≤ 290 := by omega
      simp only [h1, h0, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
    · by_cases h0 : m ≤ 290
      · have hm : m = 290 := by omega
        subst hm; norm_num
      · have hsub : ((m + 1 - 290 : ℕ) : ℝ) = ((m - 290 : ℕ) : ℝ) + 1 := by
          have : m + 1 - 290 = (m - 290) + 1 := by omega
          exact_mod_cast this
        simp only [h1, h0, ↓reduceIte, hsub]; ring

private lemma tailDelta_sum_le_c4 (hm : MertensCertBounds) {ε₀ : ℝ}
    (hε0 : 0 < ε₀) (hε_hi : ε₀ < 10890 / 100000000) {N : ℕ} (hN : 1 ≤ N) :
    ∑ ℓ ∈ Icc 1 N, tailDelta ε₀ ℓ ≤ tailC4 := by
  have _ := hN
  have hR1 := tailR1_bounds
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlam := tailLambda1_bounds
  have hfp : (fpScale : ℝ) = 1000000 := by unfold fpScale; norm_num
  set C0 : ℝ := ε₀ * Real.exp Real.eulerMascheroniConstant * tailLambda1⁻¹ / Real.log 4
  have hC0_pos : 0 < C0 := by
    have : 0 < tailLambda1⁻¹ := inv_pos.mpr (by linarith [hlam.1])
    positivity
  set q1 : ℝ := Real.exp (-(17 / 10000 : ℝ))
  set q2 : ℝ := Real.exp (-(3 / 1000 : ℝ))
  have hq1_lt : q1 < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hq2_lt : q2 < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hq1_pos : 0 < q1 := Real.exp_pos _
  have hq2_pos : 0 < q2 := Real.exp_pos _
  -- Per-term bound for `1 ≤ ℓ ≤ 290`
  have hterm1 : ∀ ℓ ∈ Icc 1 (min N 290), tailDelta ε₀ ℓ ≤
      C0 * tailR1 * Real.exp ((16 / 100 : ℝ) / tailR1) *
        (1 - Real.exp (-(117 / 10000 : ℝ))) * q1 ^ (ℓ - 1) := by
    intro ℓ hℓ
    obtain ⟨hℓ1, hℓm⟩ := mem_Icc.mp hℓ
    have hℓ290 : ℓ ≤ 290 := hℓm.trans (min_le_right _ _)
    have hP_ge : (500000000 : ℝ) ≤ (tailP ℓ : ℝ) := by
      have := tailP_ge_P1 hℓ1; unfold tailP1 at this; exact_mod_cast this
    obtain ⟨hr_lo, hr_hi⟩ := log_tailP_bounds hℓ1
    have hD := inv_mertensD_le_of_abs (by linarith) (by norm_num) (by linarith [hR1.1])
      ((tailR_ge_R1 ℓ).trans hr_lo) (hm.tier1 _ hP_ge)
    have hD' : 1 / mertensD (tailP ℓ : ℝ) ≤
        Real.exp Real.eulerMascheroniConstant * Real.exp ((16 / 100 : ℝ) / tailR1) *
          (tailLambda1⁻¹ * tailR ℓ) :=
      hD.trans (mul_le_mul_of_nonneg_left hr_hi (by positivity))
    have hZ_r : (tailZ (ℓ - 1) - tailZ ℓ) * tailR ℓ =
        tailR1 * (1 - Real.exp (-(117 / 10000 : ℝ))) * q1 ^ (ℓ - 1) := by
      unfold tailZ tailR tailH
      rw [tailBigB_closed (ℓ - 1), tailBigB_closed ℓ, if_pos (by omega), if_pos hℓ290]
      have hcast : (ℓ : ℝ) = ((ℓ - 1 : ℕ) : ℝ) + 1 := by
        have : ℓ = (ℓ - 1) + 1 := by omega
        exact_mod_cast this
      rw [hcast, ← Real.exp_nat_mul]
      set a0 : ℝ := -((117 / 10000 : ℝ) * ((ℓ - 1 : ℕ) : ℝ))
      have he1 : -((117 / 10000 : ℝ) * (((ℓ - 1 : ℕ) : ℝ) + 1)) =
          a0 + (-(117 / 10000 : ℝ)) := by dsimp only [a0]; ring
      rw [he1, Real.exp_add, show (Real.exp a0 - Real.exp a0 * Real.exp (-(117 / 10000 : ℝ))) *
          (tailR1 * Real.exp (((ℓ - 1 : ℕ) : ℝ) * (1 / 100))) =
          tailR1 * (1 - Real.exp (-(117 / 10000 : ℝ))) *
            (Real.exp a0 * Real.exp (((ℓ - 1 : ℕ) : ℝ) * (1 / 100))) by ring,
        ← Real.exp_add]
      congr 2; dsimp only [a0]; ring
    have hy_pos : 0 < tailY ε₀ ℓ := tailY_pos hε0 hℓ1
    unfold tailDelta
    calc
      tailY ε₀ ℓ / (mertensD (tailP ℓ : ℝ) * Real.log 4)
        = (tailY ε₀ ℓ / Real.log 4) * (1 / mertensD (tailP ℓ : ℝ)) := by ring
      _ ≤ (tailY ε₀ ℓ / Real.log 4) * (Real.exp Real.eulerMascheroniConstant *
            Real.exp ((16 / 100 : ℝ) / tailR1) * (tailLambda1⁻¹ * tailR ℓ)) :=
          mul_le_mul_of_nonneg_left hD' (by positivity)
      _ = C0 * Real.exp ((16 / 100 : ℝ) / tailR1) * ((tailZ (ℓ - 1) - tailZ ℓ) * tailR ℓ) := by
          dsimp only [C0, tailY]; ring
      _ = _ := by rw [hZ_r]; ring
  -- Per-term bound for `ℓ ∈ Icc 291 N`
  have hterm2 : ∀ ℓ ∈ Icc 291 N, tailDelta ε₀ ℓ ≤
      C0 * tailR1 * Real.exp ((12 / 100 : ℝ) / 364) * Real.exp (-(493 / 1000 : ℝ)) *
        (1 - Real.exp (-(13 / 1000 : ℝ))) * q2 ^ (ℓ - 291) := by
    intro ℓ hℓ
    obtain ⟨hℓ291, _⟩ := mem_Icc.mp hℓ
    have hℓ1 : 1 ≤ ℓ := by omega
    have hr364 : (364 : ℝ) < tailR ℓ := lt_of_lt_of_le tailR_291_gt (by
      rcases eq_or_lt_of_le hℓ291 with rfl | hlt
      · exact le_rfl
      · exact (tailR_strictMono (by decide) hlt).le)
    have hP_t2 : (4000000000000000 : ℝ) ≤ (tailP ℓ : ℝ) :=
      (hm.exp36_gt.le.trans (Real.exp_le_exp.mpr (by linarith))).trans (Nat.le_ceil _)
    obtain ⟨hr_lo, hr_hi⟩ := log_tailP_bounds hℓ1
    have hD := inv_mertensD_le_of_abs (by linarith) (by norm_num) (by norm_num)
      (hr364.le.trans hr_lo) (hm.tier2 _ hP_t2)
    have hD' : 1 / mertensD (tailP ℓ : ℝ) ≤
        Real.exp Real.eulerMascheroniConstant * Real.exp ((12 / 100 : ℝ) / 364) *
          (tailLambda1⁻¹ * tailR ℓ) :=
      hD.trans (mul_le_mul_of_nonneg_left hr_hi (by positivity))
    have hZ_r : (tailZ (ℓ - 1) - tailZ ℓ) * tailR ℓ =
        tailR1 * Real.exp (-(493 / 1000 : ℝ)) *
          (1 - Real.exp (-(13 / 1000 : ℝ))) * q2 ^ (ℓ - 291) := by
      unfold tailZ tailR tailH
      rw [tailBigB_closed (ℓ - 1), tailBigB_closed ℓ, if_neg (by omega : ¬ ℓ ≤ 290)]
      have hprev : (if ℓ - 1 ≤ 290 then (117 / 10000 : ℝ) * ((ℓ - 1 : ℕ) : ℝ)
          else (117 / 10000 : ℝ) * 290 + (13 / 1000 : ℝ) * ((ℓ - 1 - 290 : ℕ) : ℝ)) =
          (117 / 10000 : ℝ) * 290 + (13 / 1000 : ℝ) * ((ℓ - 291 : ℕ) : ℝ) := by
        split_ifs with h
        · have : ℓ = 291 := by omega
          subst this; norm_num
        · have : ℓ - 1 - 290 = ℓ - 291 := by omega
          rw [this]
      rw [hprev]
      set k : ℕ := ℓ - 291
      have hk1 : ((ℓ - 290 : ℕ) : ℝ) = (k : ℝ) + 1 := by
        have : ℓ - 290 = k + 1 := by omega
        exact_mod_cast this
      have hk2 : ((ℓ - 1 : ℕ) : ℝ) = 290 + (k : ℝ) := by
        have : ℓ - 1 = 290 + k := by omega
        exact_mod_cast this
      rw [hk1, hk2, ← Real.exp_nat_mul]
      set b0 : ℝ := -((117 / 10000 : ℝ) * 290 + (13 / 1000 : ℝ) * (k : ℝ))
      have he1 : -((117 / 10000 : ℝ) * 290 + (13 / 1000 : ℝ) * ((k : ℝ) + 1)) =
          b0 + (-(13 / 1000 : ℝ)) := by dsimp only [b0]; ring
      rw [he1, Real.exp_add, show (Real.exp b0 - Real.exp b0 * Real.exp (-(13 / 1000 : ℝ))) *
          (tailR1 * Real.exp ((290 + (k : ℝ)) * (1 / 100))) =
          tailR1 * (1 - Real.exp (-(13 / 1000 : ℝ))) *
            (Real.exp b0 * Real.exp ((290 + (k : ℝ)) * (1 / 100))) by ring,
        ← Real.exp_add, show b0 + (290 + (k : ℝ)) * (1 / 100) =
          -(493 / 1000 : ℝ) + (k : ℝ) * (-(3 / 1000 : ℝ)) by dsimp only [b0]; ring,
        Real.exp_add]
      ring
    have hy_pos : 0 < tailY ε₀ ℓ := tailY_pos hε0 hℓ1
    unfold tailDelta
    calc
      tailY ε₀ ℓ / (mertensD (tailP ℓ : ℝ) * Real.log 4)
        = (tailY ε₀ ℓ / Real.log 4) * (1 / mertensD (tailP ℓ : ℝ)) := by ring
      _ ≤ (tailY ε₀ ℓ / Real.log 4) * (Real.exp Real.eulerMascheroniConstant *
            Real.exp ((12 / 100 : ℝ) / 364) * (tailLambda1⁻¹ * tailR ℓ)) :=
          mul_le_mul_of_nonneg_left hD' (by positivity)
      _ = C0 * Real.exp ((12 / 100 : ℝ) / 364) * ((tailZ (ℓ - 1) - tailZ ℓ) * tailR ℓ) := by
          dsimp only [C0, tailY]; ring
      _ = _ := by rw [hZ_r]; ring
  -- Split `Icc 1 N = Icc 1 (min N 290) ∪ Icc 291 N` and sum the two finite geometric series
  have hsplit : Icc 1 N = Icc 1 (min N 290) ∪ Icc 291 N := by
    ext ℓ; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 (min N 290)) (Icc 291 N) :=
    disjoint_left.mpr fun ℓ h1 h2 ↦ by
      have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
  have hgeom1 : ∑ ℓ ∈ Icc 1 (min N 290), q1 ^ (ℓ - 1) ≤ (1 - q1 ^ 290) / (1 - q1) := by
    set M := min N 290
    have hbij : ∑ ℓ ∈ Icc 1 M, q1 ^ (ℓ - 1) = ∑ k ∈ range M, q1 ^ k :=
      sum_nbij' (· - 1) (· + 1)
        (fun ℓ h ↦ by
          have := mem_Icc.mp (mem_coe.mp h); exact mem_coe.mpr (mem_range.mpr (by omega)))
        (fun k h ↦ by
          have := mem_range.mp (mem_coe.mp h)
          exact mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩))
        (fun ℓ h ↦ by have := (mem_Icc.mp (mem_coe.mp h)).1; omega)
        (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
    rw [hbij, geom_sum_eq hq1_lt.ne,
      show (q1 ^ M - 1) / (q1 - 1) = (1 - q1 ^ M) / (1 - q1) by
        rw [← neg_div_neg_eq]; congr 1 <;> ring]
    have hpow : q1 ^ 290 ≤ q1 ^ M :=
      pow_le_pow_of_le_one (Real.exp_pos _).le hq1_lt.le (min_le_right N 290)
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hgeom2 : ∑ ℓ ∈ Icc 291 N, q2 ^ (ℓ - 291) ≤ 1 / (1 - q2) := by
    set K := N - 290
    have hbij : ∑ ℓ ∈ Icc 291 N, q2 ^ (ℓ - 291) = ∑ k ∈ range K, q2 ^ k :=
      sum_nbij' (· - 291) (· + 291)
        (fun ℓ h ↦ by
          have := mem_Icc.mp (mem_coe.mp h); exact mem_coe.mpr (mem_range.mpr (by omega)))
        (fun k h ↦ by
          have := mem_range.mp (mem_coe.mp h)
          exact mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩))
        (fun ℓ h ↦ by have := (mem_Icc.mp (mem_coe.mp h)).1; omega)
        (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
    have hflip : (q2 ^ K - 1) / (q2 - 1) = (1 - q2 ^ K) / (1 - q2) := by
      have ha : q2 ^ K - 1 = -(1 - q2 ^ K) := by ring
      have hb : q2 - 1 = -(1 - q2) := by ring
      rw [ha, hb, neg_div_neg_eq]
    rw [hbij, geom_sum_eq hq2_lt.ne, hflip]
    have hqK : 0 ≤ q2 ^ K := by
      dsimp only [q2]; rw [← Real.exp_nat_mul]; exact (Real.exp_pos _).le
    exact div_le_div_of_nonneg_right (sub_le_self 1 hqK) (sub_nonneg.mpr hq2_lt.le)
  -- Numerical bounds on all factors
  have he1 : Real.exp ((16 / 100 : ℝ) / tailR1) ≤ 1008027 / 1000000 := by
    have hle : (16 / 100 : ℝ) / tailR1 ≤ ((7988 : ℤ) : ℝ) / (fpScale : ℝ) := by
      rw [hfp, div_le_div_iff₀ (by linarith [hR1.1]) (by norm_num)]; push_cast; linarith [hR1.1]
    have hi := le_expIntHi 7988
    have hv : expIntHi 7988 = 1008027 := by decide
    have h1 := Real.exp_le_exp.mpr hle
    rw [hv, hfp] at hi; rw [hfp] at h1; push_cast at hi h1; linarith
  have he2 : Real.exp ((12 / 100 : ℝ) / 364) ≤ 1000338 / 1000000 := by
    have hle : (12 / 100 : ℝ) / 364 ≤ ((330 : ℤ) : ℝ) / (fpScale : ℝ) := by rw [hfp]; norm_num
    have hi := le_expIntHi 330
    have hv : expIntHi 330 = 1000338 := by decide
    have h1 := Real.exp_le_exp.mpr hle
    rw [hv, hfp] at hi; rw [hfp] at h1; push_cast at hi h1; linarith
  have hq290_lo : (610790 : ℝ) / 1000000 ≤ q1 ^ 290 := by
    have hlo := expIntLo_le (-493000)
    have heq : q1 ^ 290 = Real.exp (((-493000 : ℤ) : ℝ) / (fpScale : ℝ)) := by
      dsimp only [q1]; rw [← Real.exp_nat_mul, hfp]; congr 1; norm_num
    rw [show expIntLo (-493000) = 610790 by decide, hfp] at hlo
    rw [heq, hfp]; push_cast at hlo ⊢; linarith
  have hq290_hi : Real.exp (-(493 / 1000 : ℝ)) ≤ 610795 / 1000000 := by
    have hhi := le_expIntHi (-493000)
    have heq : (-(493 / 1000 : ℝ)) = ((-493000 : ℤ) : ℝ) / (fpScale : ℝ) := by rw [hfp]; norm_num
    rw [show expIntHi (-493000) = 610795 by decide, hfp] at hhi
    rw [heq, hfp]; push_cast at hhi ⊢; linarith
  have hd1 : (17 / 10000 : ℝ) - (17 / 10000) ^ 2 / 2 ≤ 1 - q1 :=
    sub_half_sq_le_one_sub_exp_neg (by norm_num)
  have hd2 : (3 / 1000 : ℝ) - (3 / 1000) ^ 2 / 2 ≤ 1 - q2 :=
    sub_half_sq_le_one_sub_exp_neg (by norm_num)
  have hn1 : 1 - Real.exp (-(117 / 10000 : ℝ)) ≤ 117 / 10000 := one_sub_exp_neg_le _
  have hn2 : 1 - Real.exp (-(13 / 1000 : ℝ)) ≤ 13 / 1000 := one_sub_exp_neg_le _
  have hn1_nn : 0 ≤ 1 - Real.exp (-(117 / 10000 : ℝ)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  have hn2_nn : 0 ≤ 1 - Real.exp (-(13 / 1000 : ℝ)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  have hC0R_hi : C0 * tailR1 ≤
      ((10890 / 100000000 : ℝ) * (178108 / 100000) * (10000000001 / 10000000000) /
        (1386294361 / 1000000000)) * (200301187 / 10000000) := by
    dsimp only [C0]
    have hnum : ε₀ * Real.exp Real.eulerMascheroniConstant * tailLambda1⁻¹ ≤
        (10890 / 100000000 : ℝ) * (178108 / 100000) * (10000000001 / 10000000000) :=
      mul_le_mul (mul_le_mul hε_hi.le exp_eulerMascheroni_bounds.2.le (by positivity) (by norm_num))
        hlam.2.2.le (inv_nonneg.mpr (by linarith [hlam.1])) (by norm_num)
    have hcd : ε₀ * Real.exp Real.eulerMascheroniConstant * tailLambda1⁻¹ / Real.log 4 ≤
        (10890 / 100000000 : ℝ) * (178108 / 100000) * (10000000001 / 10000000000) /
          (1386294361 / 1000000000) :=
      div_le_div₀ (by norm_num) hnum (by norm_num) log_four_bounds.1.le
    exact mul_le_mul hcd hR1.2.le (by linarith [hR1.1]) (by norm_num)
  have hs1 : ∑ ℓ ∈ Icc 1 (min N 290), tailDelta ε₀ ℓ ≤ C0 * tailR1 *
      ((1008027 / 1000000) * (117 / 10000) *
        ((1 - 610790 / 1000000) / (17 / 10000 - (17 / 10000) ^ 2 / 2))) := by
    refine (sum_le_sum hterm1).trans ?_
    rw [← mul_sum, mul_assoc (C0 * tailR1), mul_assoc (C0 * tailR1)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos hC0_pos (by linarith [hR1.1])).le
    have hg1' : (1 - q1 ^ 290) / (1 - q1) ≤
        (1 - 610790 / 1000000) / (17 / 10000 - (17 / 10000) ^ 2 / 2) :=
      div_le_div₀ (by norm_num) (by linarith) (by norm_num) hd1
    exact mul_le_mul (mul_le_mul he1 hn1 hn1_nn (by norm_num)) (hgeom1.trans hg1')
      (sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
  have hs2 : ∑ ℓ ∈ Icc 291 N, tailDelta ε₀ ℓ ≤ C0 * tailR1 *
      ((1000338 / 1000000) * (610795 / 1000000) * (13 / 1000) *
        (1 / (3 / 1000 - (3 / 1000) ^ 2 / 2))) := by
    refine (sum_le_sum hterm2).trans ?_
    rw [← mul_sum]
    have hassoc : C0 * tailR1 * Real.exp ((12 / 100 : ℝ) / 364) * Real.exp (-(493 / 1000 : ℝ)) *
        (1 - Real.exp (-(13 / 1000 : ℝ))) * (∑ ℓ ∈ Icc 291 N, q2 ^ (ℓ - 291)) =
        (C0 * tailR1) * (Real.exp ((12 / 100 : ℝ) / 364) * Real.exp (-(493 / 1000 : ℝ)) *
          (1 - Real.exp (-(13 / 1000 : ℝ))) * (∑ ℓ ∈ Icc 291 N, q2 ^ (ℓ - 291))) := by ring
    rw [hassoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos hC0_pos (by linarith [hR1.1])).le
    have hg2' : 1 / (1 - q2) ≤ 1 / (3 / 1000 - (3 / 1000) ^ 2 / 2) :=
      one_div_le_one_div_of_le (by norm_num) hd2
    exact mul_le_mul
      (mul_le_mul (mul_le_mul he2 hq290_hi (by positivity) (by norm_num)) hn2 hn2_nn (by norm_num))
      (hgeom2.trans hg2') (sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
  rw [hsplit, sum_union hdisj]
  refine (add_le_add hs1 hs2).trans ?_
  rw [← mul_add]
  refine (mul_le_mul_of_nonneg_right hC0R_hi (by norm_num)).trans ?_
  unfold tailC4; norm_num

/-! ### Theorem 8.1(2): Closure of Condition (D') -/

/-- Sieve tail pointwise bound in `τ`-coordinates: for `ℓ ≥ 1`, `τ ≥ 6`, `λ₁ τ ≤ s`,
`tailG ℓ ((tailP ℓ)^s) ≤ 991 * exp(-(17856 / 10000) * τ) + 78 * exp(-2 * τ)` (`≤ 24 / 1000`). -/
private lemma tailG_sieve_bound (hm : MertensCertBounds) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {s τ : ℝ} (hτ : 6 ≤ τ) (hs : tailLambda1 * τ ≤ s) :
    tailG ℓ ((tailP ℓ : ℝ) ^ s) ≤
      991 * Real.exp (-(17856 / 10000 : ℝ) * τ) + 78 * Real.exp (-2 * τ) ∧
    tailG ℓ ((tailP ℓ : ℝ) ^ s) ≤ 24 / 1000 := by
  have hR1 := tailR1_bounds
  have hlam := tailLambda1_bounds
  have hfp : (fpScale : ℝ) = 1000000 := by unfold fpScale; norm_num
  have hs6 : 6 * tailLambda1 ≤ s := by
    rw [mul_comm]; exact (mul_le_mul_of_nonneg_left hτ (by linarith [hlam.1])).trans hs
  have hst := windowU_sieve_tail hm (tailP_ge_P1 hℓ) hs6
  have hmu1 : (17856 / 10000 : ℝ) * τ ≤
      (9 / 5 : ℝ) * Real.exp (-(16 / 100 : ℝ) / tailR1) * s := by
    have he : 1 - (16 / 100 : ℝ) / tailR1 ≤ Real.exp (-(16 / 100 : ℝ) / tailR1) := by
      have h0 := Real.add_one_le_exp (-(16 / 100 : ℝ) / tailR1)
      have h1 : 1 + (-(16 / 100 : ℝ) / tailR1) = 1 - (16 / 100 : ℝ) / tailR1 := by ring
      linarith
    have hc : (17856 / 10000 : ℝ) ≤
        (9 / 5 : ℝ) * (1 - (16 / 100 : ℝ) / tailR1) * tailLambda1 := by
      have h1 : (16 / 100 : ℝ) / tailR1 ≤ 7988 / 1000000 := by
        rw [div_le_div_iff₀ (by linarith [hR1.1]) (by norm_num)]; linarith [hR1.1]
      calc (17856 / 10000 : ℝ)
          ≤ (9 / 5) * (1 - 7988 / 1000000) * (99999999 / 100000000) := by norm_num
        _ ≤ (9 / 5) * (1 - (16 / 100 : ℝ) / tailR1) * tailLambda1 :=
            mul_le_mul (by linarith) hlam.1.le (by norm_num) (by linarith)
    have hc' : (17856 / 10000 : ℝ) ≤
        (9 / 5 : ℝ) * Real.exp (-(16 / 100 : ℝ) / tailR1) * tailLambda1 :=
      hc.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith [hlam.1]))
    calc (17856 / 10000 : ℝ) * τ
        ≤ ((9 / 5 : ℝ) * Real.exp (-(16 / 100 : ℝ) / tailR1) * tailLambda1) * τ :=
          mul_le_mul_of_nonneg_right hc' (by linarith)
      _ = (9 / 5 : ℝ) * Real.exp (-(16 / 100 : ℝ) / tailR1) * (tailLambda1 * τ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have hmu2 : 2 * τ ≤ (tailR1 / 10) * s := by
    have hc : (2 : ℝ) ≤ (tailR1 / 10) * tailLambda1 := by nlinarith [hR1.1, hlam.1]
    calc 2 * τ ≤ ((tailR1 / 10) * tailLambda1) * τ := mul_le_mul_of_nonneg_right hc (by linarith)
      _ = (tailR1 / 10) * (tailLambda1 * τ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by linarith [hR1.1])
  have hCrem : 3 * Real.exp Real.eulerMascheroniConstant *
      Real.exp ((16 / 100 : ℝ) / tailR1) * tailR1 / Real.log 4 ≤ 78 := by
    have he1 : Real.exp ((16 / 100 : ℝ) / tailR1) ≤ 1008027 / 1000000 := by
      have hle : (16 / 100 : ℝ) / tailR1 ≤ ((7988 : ℤ) : ℝ) / (fpScale : ℝ) := by
        rw [hfp, div_le_div_iff₀ (by linarith [hR1.1]) (by norm_num)]; push_cast; linarith [hR1.1]
      have hi := le_expIntHi 7988
      have h1 := Real.exp_le_exp.mpr hle
      rw [show expIntHi 7988 = 1008027 by decide, hfp] at hi
      rw [hfp] at h1; push_cast at hi h1; linarith
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    have hnum : 3 * Real.exp Real.eulerMascheroniConstant *
        Real.exp ((16 / 100 : ℝ) / tailR1) * tailR1 ≤
        3 * (178108 / 100000) * (1008027 / 1000000) * (200301187 / 10000000) :=
      mul_le_mul (mul_le_mul (by linarith [exp_eulerMascheroni_bounds.2]) he1
        (by positivity) (by norm_num)) hR1.2.le (by linarith [hR1.1]) (by norm_num)
    linarith [log_four_bounds.1]
  have hmain : tailG ℓ ((tailP ℓ : ℝ) ^ s) ≤
      991 * Real.exp (-(17856 / 10000 : ℝ) * τ) + 78 * Real.exp (-2 * τ) := by
    unfold tailG
    refine hst.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    · exact mul_le_mul hCrem (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by norm_num)
  refine ⟨hmain, hmain.trans ?_⟩
  have he_a : Real.exp (-(17856 / 10000 : ℝ) * τ) ≤ 23 / 1000000 := by
    have h1 : Real.exp (-(17856 / 10000 : ℝ) * τ) ≤
        Real.exp (((-10713600 : ℤ) : ℝ) / (fpScale : ℝ)) :=
      Real.exp_le_exp.mpr (by rw [hfp]; push_cast; linarith)
    have h2 := le_expIntHi (-10713600)
    rw [show expIntHi (-10713600) = 23 by decide, hfp] at h2
    rw [hfp] at h1; push_cast at h2 h1; linarith
  have he_b : Real.exp (-2 * τ) ≤ 7 / 1000000 := by
    have h1 : Real.exp (-2 * τ) ≤ Real.exp (((-12000000 : ℤ) : ℝ) / (fpScale : ℝ)) :=
      Real.exp_le_exp.mpr (by rw [hfp]; push_cast; linarith)
    have h2 := le_expIntHi (-12000000)
    rw [show expIntHi (-12000000) = 7 by decide, hfp] at h2
    rw [hfp] at h1; push_cast at h2 h1; linarith
  linarith

/-- Concavity tangent inequality `τ ^ α ≤ A + B * (τ - 6)` for `0 < α < 1` and `τ ≥ 6`. -/
private lemma rpow_le_tangent_six {α A B τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hA : (6 : ℝ) ^ α ≤ A) (hB : α * (6 : ℝ) ^ (α - 1) ≤ B) (hτ : 6 ≤ τ) :
    τ ^ α ≤ A + B * (τ - 6) := by
  rcases eq_or_lt_of_le hτ with rfl | hlt
  · linarith
  · obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ α) hlt
      (fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))).continuousAt
        |>.continuousWithinAt)
      (fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))).differentiableAt
        |>.differentiableWithinAt)
    rw [(Real.hasDerivAt_rpow_const (p := α) (Or.inl (by linarith [hξ.1]))).deriv] at hsl
    have hξ_le : ξ ^ (α - 1) ≤ (6 : ℝ) ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hξ.1.le (by linarith)
    have hsl_le : (τ ^ α - (6 : ℝ) ^ α) / (τ - 6) ≤ B := by
      rw [← hsl]; exact (mul_le_mul_of_nonneg_left hξ_le hα0.le).trans hB
    have hm := mul_le_mul_of_nonneg_right hsl_le (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hm
    linarith

/-- Zero-integral MVT sieve tail telescoping on `[6, ∞)`. -/
private lemma sieve_tail_telescoped (hm : MertensCertBounds) {L : ℕ} (hL : 1 ≤ L)
    {w β A B cap : ℝ} (hw : tailR L ≤ w) (hβ1 : 1 < β) (hβ2 : β < 2)
    (hA : (6 : ℝ) ^ (β - 1) ≤ A) (hB : (β - 1) * (6 : ℝ) ^ (β - 2) ≤ B)
    (hcap : β * 991 * (A / (17856 / 10000) + B / (17856 / 10000) ^ 2) * (23 / 1000000) +
      β * 78 * (A / 2 + B / 4) * (7 / 1000000) ≤ cap) :
    ∑ ℓ ∈ Icc 1 (L - 1),
        ((max 6 (w / tailR ℓ)) ^ β - (max 6 (w / tailR (ℓ + 1))) ^ β) *
          max 0 (tailG ℓ (Real.exp w)) ≤ cap := by
  have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hB_pos : 0 < B := lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) hB
  let ψ (μ t : ℝ) : ℝ := -((A + B * (t - 6)) / μ + B / μ ^ 2) * Real.exp (-μ * t)
  have hψ_der : ∀ {μ : ℝ}, 0 < μ → ∀ t : ℝ,
      HasDerivAt (ψ μ) ((A + B * (t - 6)) * Real.exp (-μ * t)) t := fun {μ} hμ t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -((A + B * (u - 6)) / μ + B / μ ^ 2)) (-B / μ) t :=
      ((((((hasDerivAt_id' t).sub_const 6).const_mul B).const_add A).div_const μ).add_const
        (B / μ ^ 2)).neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-μ * u)) (-μ * Real.exp (-μ * t)) t :=
      (HasDerivAt.comp (h₂ := Real.exp) (h := fun u : ℝ ↦ -μ * u) t
        (Real.hasDerivAt_exp (-μ * t)) ((hasDerivAt_id' t).const_mul (-μ))).congr_deriv (by ring)
    have hμ_ne : μ ≠ 0 := hμ.ne'
    exact (h1.mul h2).congr_deriv (by field_simp; ring)
  let Φ (t : ℝ) : ℝ := β * (991 * ψ (17856 / 10000) t + 78 * ψ 2 t)
  have hΦ_der : ∀ t : ℝ, HasDerivAt Φ
      (β * (A + B * (t - 6)) *
        (991 * Real.exp (-(17856 / 10000 : ℝ) * t) + 78 * Real.exp (-2 * t))) t := fun t ↦
    ((((hψ_der (by norm_num) t).const_mul 991).add
      ((hψ_der (by norm_num) t).const_mul 78)).const_mul β).congr_deriv (by ring)
  have hΦ_mono : ∀ {u v : ℝ}, 6 ≤ u → u ≤ v → Φ u ≤ Φ v := fun {u v} hu huv ↦ by
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope Φ hlt
        (fun t _ ↦ (hΦ_der t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hΦ_der t).differentiableAt.differentiableWithinAt)
      rw [(hΦ_der ξ).deriv] at hsl
      have hAB : 0 ≤ A + B * (ξ - 6) := by nlinarith [hξ.1]
      have hnn : 0 ≤ (Φ v - Φ u) / (v - u) := by rw [← hsl]; positivity
      have hm := mul_nonneg hnn (sub_pos.mpr hlt).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hm; linarith
  have hstep : ∀ ℓ ∈ Icc 1 (L - 1),
      ((max 6 (w / tailR ℓ)) ^ β - (max 6 (w / tailR (ℓ + 1))) ^ β) *
        max 0 (tailG ℓ (Real.exp w)) ≤
      Φ (max 6 (w / tailR ℓ)) - Φ (max 6 (w / tailR (ℓ + 1))) := by
    intro ℓ hℓ
    obtain ⟨hℓ1, hℓL⟩ := mem_Icc.mp hℓ
    set u := max 6 (w / tailR (ℓ + 1))
    set v := max 6 (w / tailR ℓ)
    have hR1 := tailR1_bounds.1
    have hr_pos : 0 < tailR ℓ := lt_of_lt_of_le (by linarith) (tailR_ge_R1 ℓ)
    have hw_pos : 0 < w := lt_of_lt_of_le (lt_of_lt_of_le (by linarith) (tailR_ge_R1 L)) hw
    have huv : u ≤ v := max_le_max_left 6
      (div_le_div_of_nonneg_left hw_pos.le hr_pos (tailR_strictMono hℓ1 (by omega)).le)
    rcases eq_or_lt_of_le huv with heq | hlt
    · rw [heq]; simp
    · have hu6 : 6 ≤ u := le_max_left _ _
      have hv_gt : 6 < v := lt_of_le_of_lt hu6 hlt
      have hv_eq : v = w / tailR ℓ :=
        max_eq_right (by by_contra! h; have : v = 6 := max_eq_left h.le; linarith)
      set s := w / Real.log (tailP ℓ : ℝ)
      obtain ⟨hr_lo, hr_hi⟩ := log_tailP_bounds hℓ1
      have hlam_pos : 0 < tailLambda1 := by linarith [tailLambda1_bounds.1]
      have hs_ge : tailLambda1 * v ≤ s := by
        rw [hv_eq]; dsimp only [s]
        have h1 : w / (tailLambda1⁻¹ * tailR ℓ) ≤ w / Real.log (tailP ℓ : ℝ) :=
          div_le_div_of_nonneg_left hw_pos.le (by linarith) hr_hi
        rwa [show w / (tailLambda1⁻¹ * tailR ℓ) = tailLambda1 * (w / tailR ℓ) by
          field_simp] at h1
      have hx_eq : Real.exp w = (tailP ℓ : ℝ) ^ s := by
        have hP_pos : (0 : ℝ) < (tailP ℓ : ℝ) :=
          lt_of_lt_of_le (Real.exp_pos _) (Nat.le_ceil (Real.exp (tailR ℓ)))
        rw [Real.rpow_def_of_pos hP_pos]; dsimp only [s]
        rw [mul_div_cancel₀ _ (by linarith : Real.log (tailP ℓ : ℝ) ≠ 0)]
      set cv := 991 * Real.exp (-(17856 / 10000 : ℝ) * v) + 78 * Real.exp (-2 * v)
      have hg_le : max 0 (tailG ℓ (Real.exp w)) ≤ cv :=
        max_le (by positivity) (hx_eq ▸ (tailG_sieve_bound hm hℓ1 hv_gt.le hs_ge).1)
      have hvb_ge : 0 ≤ v ^ β - u ^ β :=
        sub_nonneg.mpr (Real.rpow_le_rpow (by linarith) hlt.le (by linarith))
      refine (mul_le_mul_of_nonneg_left hg_le hvb_ge).trans ?_
      let H (t : ℝ) : ℝ := Φ t - cv * t ^ β
      have hH_der : ∀ t : ℝ, 0 < t → HasDerivAt H
          (β * (A + B * (t - 6)) *
            (991 * Real.exp (-(17856 / 10000 : ℝ) * t) + 78 * Real.exp (-2 * t)) -
            cv * (β * t ^ (β - 1))) t := fun t ht ↦
        (hΦ_der t).sub ((Real.hasDerivAt_rpow_const (p := β) (Or.inl ht.ne')).const_mul cv)
      obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope H hlt
        (fun t ht ↦ (hH_der t (by linarith [ht.1])).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hH_der t (by linarith [ht.1])).differentiableAt.differentiableWithinAt)
      rw [(hH_der ξ (by linarith [hξ.1])).deriv] at hsl
      have htan : ξ ^ (β - 1) ≤ A + B * (ξ - 6) :=
        rpow_le_tangent_six (by linarith) (by linarith) hA
          (by rwa [show β - 1 - 1 = β - 2 by ring]) (by linarith [hξ.1])
      have hex_ge : cv ≤
          991 * Real.exp (-(17856 / 10000 : ℝ) * ξ) + 78 * Real.exp (-2 * ξ) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hξ.2])) (by norm_num))
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hξ.2])) (by norm_num))
      have hd_nn : 0 ≤ (H v - H u) / (v - u) := by
        rw [← hsl]
        have hξ_pos : 0 < ξ := by linarith [hξ.1]
        have h1 : β * ξ ^ (β - 1) * cv ≤
            β * (A + B * (ξ - 6)) *
              (991 * Real.exp (-(17856 / 10000 : ℝ) * ξ) + 78 * Real.exp (-2 * ξ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left htan (by linarith)) hex_ge
            (by positivity)
            (mul_nonneg (by linarith) ((Real.rpow_pos_of_pos hξ_pos (β - 1)).le.trans htan))
        linarith
      have hm0 := mul_nonneg hd_nn (sub_pos.mpr hlt).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hm0
      dsimp only [H] at hm0; linarith
  -- Telescope `∑ ℓ ∈ Icc 1 (L - 1), (Φ(max 6 s̃_ℓ) - Φ(max 6 s̃_{ℓ+1})) ≤ -Φ 6 ≤ cap`
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hB0 : 0 < B := lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) hB
  have hΦ_np : ∀ t : ℝ, 6 ≤ t → Φ t ≤ 0 := fun t ht6 ↦ by
    have hBt : 0 ≤ B * (t - 6) := mul_nonneg hB0.le (sub_nonneg.mpr ht6)
    have h1 : ψ (17856 / 10000) t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg
        (div_nonneg (add_nonneg hA0.le hBt) (by norm_num))
        (div_nonneg hB0.le (by norm_num)))) (Real.exp_pos _).le
    have h2 : ψ 2 t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg
        (div_nonneg (add_nonneg hA0.le hBt) (by norm_num))
        (div_nonneg hB0.le (by norm_num)))) (Real.exp_pos _).le
    have h12 : 991 * ψ (17856 / 10000) t + 78 * ψ 2 t ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) h12
  have htel : ∀ m : ℕ,
      ∑ ℓ ∈ Icc 1 m, (Φ (max 6 (w / tailR ℓ)) - Φ (max 6 (w / tailR (ℓ + 1)))) ≤ -Φ 6 := by
    intro m; rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [show Icc 1 0 = ∅ by decide, sum_empty]; linarith [hΦ_np 6 le_rfl]
    · have hsum_eq : ∀ K ≥ 1,
          ∑ ℓ ∈ Icc 1 K, (Φ (max 6 (w / tailR ℓ)) - Φ (max 6 (w / tailR (ℓ + 1)))) =
            Φ (max 6 (w / tailR 1)) - Φ (max 6 (w / tailR (K + 1))) := by
        intro K; induction K with
        | zero => intro h; omega
        | succ K ihK =>
          intro _
          rcases Nat.eq_zero_or_pos K with rfl | hK
          · simp
          · rw [Finset.sum_Icc_succ_top (by omega), ihK hK]; ring
      rw [hsum_eq m hm_pos]
      linarith [hΦ_np (max 6 (w / tailR 1)) (le_max_left 6 (w / tailR 1)),
        hΦ_mono le_rfl (le_max_left 6 (w / tailR (m + 1)))]
  have hΦ6_le : -Φ 6 ≤ cap := by
    have hfp : (fpScale : ℝ) = 1000000 := by unfold fpScale; norm_num
    have he_a : Real.exp (-(17856 / 10000 : ℝ) * 6) ≤ 23 / 1000000 := by
      have h2 := le_expIntHi (-10713600)
      rw [show -(17856 / 10000 : ℝ) * 6 = ((-10713600 : ℤ) : ℝ) / (fpScale : ℝ) by
        rw [hfp]; norm_num]
      rw [show expIntHi (-10713600) = 23 by decide, hfp] at h2
      rw [hfp]; push_cast at h2 ⊢; linarith
    have he_b : Real.exp (-2 * (6 : ℝ)) ≤ 7 / 1000000 := by
      have h2 := le_expIntHi (-12000000)
      rw [show -2 * (6 : ℝ) = ((-12000000 : ℤ) : ℝ) / (fpScale : ℝ) by rw [hfp]; norm_num]
      rw [show expIntHi (-12000000) = 7 by decide, hfp] at h2
      rw [hfp]; push_cast at h2 ⊢; linarith
    have heq : -Φ 6 =
        (β * 991 * (A / (17856 / 10000) + B / (17856 / 10000) ^ 2)) *
          Real.exp (-(17856 / 10000 : ℝ) * 6) +
        (β * 78 * (A / 2 + B / 4)) * Real.exp (-2 * (6 : ℝ)) := by
      dsimp only [Φ, ψ]; ring
    rw [heq]
    exact (add_le_add (mul_le_mul_of_nonneg_left he_a (by positivity))
      (mul_le_mul_of_nonneg_left he_b (by positivity))).trans hcap
  have _ := hL
  exact ((sum_le_sum hstep).trans (htel (L - 1))).trans hΦ6_le

/-- Pure-`Nat` `10^6`-scaled certified caps `(ahi, sig, eta, cg, dp, cm, cv, b2, b3, b4, b5)`
for Buchstab tiers `T₀` (`isT1 = false`) and `T₁` (`isT1 = true`). -/
private structure TierNat6 where
  ahi : ℕ
  sig : ℕ
  eta : ℕ
  cg : ℕ
  dp : ℕ
  cm : ℕ
  cv : ℕ
  b2 : ℕ
  b3 : ℕ
  b4 : ℕ
  b5 : ℕ

private def tierNat6 (isT1 : Bool) : TierNat6 :=
  if isT1 then
    ⟨1006400, 34658, 1003010, 1786440, 8945, 1813853, 156, 1051000, 1052400, 1054300, 1055900⟩
  else
    ⟨1007400, 69211, 1008052, 1795422, 10388, 1827358, 360, 1079500, 1081400, 1084500, 1087300⟩

private def f1Cap6 (isT1 : Bool) (ua6 : ℕ) : ℕ :=
  let p := tierNat6 isT1
  if ua6 ≤ 1000000 + p.sig then p.cm
  else
    let t1 := Cert.ceilDiv (p.ahi * 1000000) (2 * ua6)
    let t2 := Cert.ceilDiv ((p.ahi + 2 * p.dp) * 1000000) (2 * (ua6 - p.sig))
    Cert.ceilDiv (p.cg * (t1 + t2)) 1000000

private def I1Cap6 (isT1 : Bool) (wn wd : ℕ) : ℕ :=
  let p := tierNat6 isT1
  let lw6 := if wd < wn then logRatHi wn wd 1000000 else 0
  let rem6 := Cert.ceilDiv (p.sig * (1000000 + p.sig)) 2000000
  let inner6 := Cert.ceilDiv (p.ahi * (lw6 + rem6)) 1000000 +
    Cert.ceilDiv (p.dp * (lw6 + p.sig)) 1000000
  Cert.ceilDiv (p.cg * inner6) 1000000

private def f2Cap6 (isT1 : Bool) (sa6 sb50 : ℕ) : ℕ :=
  let p := tierNat6 isT1
  let i1 := I1Cap6 isT1 (sb50 - 50) 50
  let main6 := Cert.ceilDiv (p.ahi * i1) sa6
  let var6 := Cert.ceilDiv (2 * p.cv * p.cm) 1000000
  min p.b2 (f1Cap6 isT1 sa6 + Cert.ceilDiv (p.eta * (main6 + var6)) 1000000)

private def binGPlus6 (isT1 : Bool) (ta10 tb10 : ℕ) : ℕ :=
  let p := tierNat6 isT1
  let ua6 := max 1000000 ((999999 * ta10) / 10)
  let ub6 := Cert.ceilDiv (1010057 * tb10) 10
  let g1 := if ua6 < 2000000 then f1Cap6 isT1 ua6 - 1000000 else 0
  let g2 := if 2000000 ≤ ub6 && ua6 < 3000000 then
      f2Cap6 isT1 (max 2000000 ua6) (min 150 (max 100 (Cert.ceilDiv ub6 20000))) - 1000000
    else 0
  let g3 := if 3000000 ≤ ub6 && ua6 < 4000000 then p.b3 - 1000000 else 0
  let g4 := if 4000000 ≤ ub6 && ua6 < 5000000 then p.b4 - 1000000 else 0
  let g5 := if 5000000 ≤ ub6 && ua6 < 6000000 then p.b5 - 1000000 else 0
  let g6 := if 6000000 ≤ ub6 then 24000 else 0
  max g1 (max g2 (max g3 (max g4 (max g5 g6))))

private def sumI23Step (isT1 : Bool) (bnum bden t0 t1 : ℕ) : ℕ :=
  if t0 < t1 then
    let gp6 := binGPlus6 isT1 t0 t1
    if gp6 = 0 then 0
    else Cert.ceilDiv ((rpowRatHi t1 10 bnum bden - rpowRatLo t0 10 bnum bden) * gp6) 1000000
  else 0

/-- Complete 24-bin tenths knot sequence `10, 11, …, 30, 40, 50, 55, 60` covering `[1, 6]`. -/
private def b23Pairs : List (ℕ × ℕ) :=
  ((List.range 20).map fun m ↦ (10 + m, 11 + m)) ++ [(30, 40), (40, 50), (50, 55), (55, 60)]

private def sumI23_6 (isT1 : Bool) (bnum bden a10 c10 : ℕ) : ℕ :=
  (b23Pairs.map fun lr ↦ sumI23Step isT1 bnum bden (max a10 lr.1) (min c10 lr.2)).sum

private lemma max_div_pos (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc.le)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc.le)]

private lemma min_div_pos (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc.le)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc.le)]

private lemma sub_one_le_sub_million {a : ℕ} {y : ℝ} (hy : y ≤ (a : ℝ) / 1000000) :
    y - 1 ≤ ((a - 1000000 : ℕ) : ℝ) / 1000000 := by
  by_cases h : 1000000 ≤ a
  · rw [Nat.cast_sub h]; linarith
  · have hlt : (a : ℝ) < 1000000 := by
      simpa only [Nat.cast_ofNat] using Nat.cast_lt (α := ℝ).mpr (Nat.lt_of_not_ge h)
    have hnn : (0 : ℝ) ≤ ((a - 1000000 : ℕ) : ℝ) / 1000000 :=
      div_nonneg (Nat.cast_nonneg _) (by norm_num)
    linarith

private lemma nat_le_max6 (g1 g2 g3 g4 g5 g6 : ℕ) :
    g1 ≤ max g1 (max g2 (max g3 (max g4 (max g5 g6)))) ∧
    g2 ≤ max g1 (max g2 (max g3 (max g4 (max g5 g6)))) ∧
    g3 ≤ max g1 (max g2 (max g3 (max g4 (max g5 g6)))) ∧
    g4 ≤ max g1 (max g2 (max g3 (max g4 (max g5 g6)))) ∧
    g5 ≤ max g1 (max g2 (max g3 (max g4 (max g5 g6)))) ∧
    g6 ≤ max g1 (max g2 (max g3 (max g4 (max g5 g6)))) := by omega

/-- Soundness of `f1Cap6` and `I1Cap6` on `T : BuchstabTier`. -/
private lemma f1Cap6_sound (isT1 : Bool) {T : BuchstabTier}
    (hahi : T.ahi = ((tierNat6 isT1).ahi : ℝ) / 1000000)
    (hc : T.RatCaps (((tierNat6 isT1).sig : ℝ) / 1000000) (((tierNat6 isT1).eta : ℝ) / 1000000)
      (((tierNat6 isT1).cg : ℝ) / 1000000) (((tierNat6 isT1).dp : ℝ) / 1000000)
      (((tierNat6 isT1).cm : ℝ) / 1000000) (((tierNat6 isT1).cv : ℝ) / 1000000))
    {u6 : ℕ} (hu6 : 1000000 ≤ u6) :
    T.f1 ((u6 : ℝ) / 1000000) ≤ (f1Cap6 isT1 u6 : ℝ) / 1000000 := by
  let p := tierNat6 isT1
  have hpsig : p.sig < 100000 := by cases isT1 <;> decide
  dsimp only [f1Cap6]
  split_ifs with hle
  · exact (T.f1_le_cM (by rw [one_le_div (by norm_num)]; exact_mod_cast hu6)).trans hc.hcm
  · change ¬ u6 ≤ 1000000 + p.sig at hle
    have hgt : 1 + (p.sig : ℝ) / 1000000 < (u6 : ℝ) / 1000000 := by
      have : ((1000000 + p.sig : ℕ) : ℝ) < (u6 : ℝ) := Nat.cast_lt.mpr (by omega)
      push_cast at this; linarith
    refine (T.f1_le_of_caps hc hgt).trans ?_
    set t1 := Cert.ceilDiv (p.ahi * 1000000) (2 * u6)
    set t2 := Cert.ceilDiv ((p.ahi + 2 * p.dp) * 1000000) (2 * (u6 - p.sig))
    have ht1 : (T.ahi / 2) * (1 / ((u6 : ℝ) / 1000000)) ≤ (t1 : ℝ) / 1000000 := by
      have h0 := ceilDiv_ge_div (p.ahi * 1000000) (2 * u6) (by omega)
      push_cast at h0
      have heq : (T.ahi / 2) * (1 / ((u6 : ℝ) / 1000000)) =
          ((p.ahi : ℝ) * 1000000 / (2 * (u6 : ℝ))) / 1000000 := by
        rw [hahi]; have : (u6 : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
        field_simp; ring
      rw [heq]; linarith
    have ht2 : (T.ahi / 2) * (1 / ((u6 : ℝ) / 1000000 - (p.sig : ℝ) / 1000000)) +
        ((p.dp : ℝ) / 1000000) / ((u6 : ℝ) / 1000000 - (p.sig : ℝ) / 1000000) ≤
        (t2 : ℝ) / 1000000 := by
      have h0 := ceilDiv_ge_div ((p.ahi + 2 * p.dp) * 1000000) (2 * (u6 - p.sig)) (by omega)
      push_cast [Nat.cast_sub (by omega : p.sig ≤ u6)] at h0
      have hne : (u6 : ℝ) - (p.sig : ℝ) ≠ 0 := by
        have : (p.sig : ℝ) < (u6 : ℝ) := Nat.cast_lt.mpr (by omega)
        linarith
      have heq : (T.ahi / 2) * (1 / ((u6 : ℝ) / 1000000 - (p.sig : ℝ) / 1000000)) +
          ((p.dp : ℝ) / 1000000) / ((u6 : ℝ) / 1000000 - (p.sig : ℝ) / 1000000) =
          (((p.ahi : ℝ) + 2 * (p.dp : ℝ)) * 1000000 /
            (2 * ((u6 : ℝ) - (p.sig : ℝ)))) / 1000000 := by
        rw [hahi]; field_simp; ring
      rw [heq]; linarith
    have hcg0 := ceilDiv_ge_div (p.cg * (t1 + t2)) 1000000 (by decide)
    push_cast at hcg0
    calc
      ((p.cg : ℝ) / 1000000) * ((T.ahi / 2) * (1 / ((u6 : ℝ) / 1000000) +
          1 / ((u6 : ℝ) / 1000000 - (p.sig : ℝ) / 1000000)) +
          ((p.dp : ℝ) / 1000000) / ((u6 : ℝ) / 1000000 - (p.sig : ℝ) / 1000000))
        ≤ ((p.cg : ℝ) / 1000000) * ((t1 : ℝ) / 1000000 + (t2 : ℝ) / 1000000) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (Nat.cast_nonneg _) (by norm_num))
      _ = ((p.cg : ℝ) * ((t1 : ℝ) + (t2 : ℝ)) / 1000000) / 1000000 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hcg0 (by norm_num)

private lemma I1Cap6_sound (isT1 : Bool) {T : BuchstabTier}
    (hahi : T.ahi = ((tierNat6 isT1).ahi : ℝ) / 1000000)
    (hc : T.RatCaps (((tierNat6 isT1).sig : ℝ) / 1000000) (((tierNat6 isT1).eta : ℝ) / 1000000)
      (((tierNat6 isT1).cg : ℝ) / 1000000) (((tierNat6 isT1).dp : ℝ) / 1000000)
      (((tierNat6 isT1).cm : ℝ) / 1000000) (((tierNat6 isT1).cv : ℝ) / 1000000))
    {sb50 : ℕ} (hsb : 100 ≤ sb50) :
    T.I1 ((sb50 : ℝ) / 50 - 1) ≤ (I1Cap6 isT1 (sb50 - 50) 50 : ℝ) / 1000000 := by
  let p := tierNat6 isT1
  have hw_eq : (sb50 : ℝ) / 50 - 1 = ((sb50 - 50 : ℕ) : ℝ) / 50 := by
    rw [Nat.cast_sub (by omega : 50 ≤ sb50)]; push_cast; ring
  rw [hw_eq]; unfold I1Cap6
  set wn := sb50 - 50
  have hwn : 50 ≤ wn := by omega
  set lw6 := if 50 < wn then logRatHi wn 50 1000000 else 0
  have hlw : Real.log ((wn : ℝ) / 50) ≤ (lw6 : ℝ) / 1000000 := by
    dsimp only [lw6]; split_ifs with h
    · have := le_logRatHi (p := wn) (q := 50) (by decide) hwn 1000000
      push_cast at this; linarith
    · have : wn = 50 := by omega
      rw [this]; norm_num
  refine (T.I1_le_of_caps hc (by rw [one_le_div (by norm_num)]; exact_mod_cast hwn) hlw).trans ?_
  set rem6 := Cert.ceilDiv (p.sig * (1000000 + p.sig)) 2000000
  have hrem : ((p.sig : ℝ) / 1000000) * (1 + (p.sig : ℝ) / 1000000) / 2 ≤ (rem6 : ℝ) / 1000000 := by
    have := ceilDiv_ge_div (p.sig * (1000000 + p.sig)) 2000000 (by decide)
    push_cast at this; linarith
  set in1 := Cert.ceilDiv (p.ahi * (lw6 + rem6)) 1000000
  set in2 := Cert.ceilDiv (p.dp * (lw6 + p.sig)) 1000000
  have hin1 : T.ahi * ((lw6 : ℝ) / 1000000 +
      ((p.sig : ℝ) / 1000000) * (1 + (p.sig : ℝ) / 1000000) / 2) ≤ (in1 : ℝ) / 1000000 := by
    have h0 := ceilDiv_ge_div (p.ahi * (lw6 + rem6)) 1000000 (by decide); push_cast at h0
    calc T.ahi * _
        ≤ ((p.ahi : ℝ) / 1000000) * ((lw6 : ℝ) / 1000000 + (rem6 : ℝ) / 1000000) := by
          rw [hahi]; exact mul_le_mul_of_nonneg_left (by linarith)
            (div_nonneg (Nat.cast_nonneg _) (by norm_num))
      _ = ((p.ahi : ℝ) * ((lw6 : ℝ) + (rem6 : ℝ)) / 1000000) / 1000000 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h0 (by norm_num)
  have hin2 : ((p.dp : ℝ) / 1000000) * ((lw6 : ℝ) / 1000000 + (p.sig : ℝ) / 1000000) ≤
      (in2 : ℝ) / 1000000 := by
    have h0 := ceilDiv_ge_div (p.dp * (lw6 + p.sig)) 1000000 (by decide); push_cast at h0; linarith
  have hcg0 := ceilDiv_ge_div (p.cg * (in1 + in2)) 1000000 (by decide); push_cast at hcg0
  calc ((p.cg : ℝ) / 1000000) * _
      ≤ ((p.cg : ℝ) / 1000000) * ((in1 : ℝ) / 1000000 + (in2 : ℝ) / 1000000) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (Nat.cast_nonneg _) (by norm_num))
    _ ≤ _ := by linarith

/-- Soundness of `f2Cap6` on `T : BuchstabTier` for `s ∈ [2, 3)`. -/
private lemma f2Cap6_sound (isT1 : Bool) {T : BuchstabTier}
    (hahi : T.ahi = ((tierNat6 isT1).ahi : ℝ) / 1000000)
    (hc : T.RatCaps (((tierNat6 isT1).sig : ℝ) / 1000000) (((tierNat6 isT1).eta : ℝ) / 1000000)
      (((tierNat6 isT1).cg : ℝ) / 1000000) (((tierNat6 isT1).dp : ℝ) / 1000000)
      (((tierNat6 isT1).cm : ℝ) / 1000000) (((tierNat6 isT1).cv : ℝ) / 1000000))
    {P : ℕ} (hP2 : 2 ≤ P) (hrT : T.r0 ≤ Real.log (P : ℝ))
    {s : ℝ} (hs2 : 2 ≤ s) (hs3 : s < 3)
    (hb2 : windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤
      ((tierNat6 isT1).b2 : ℝ) / 1000000)
    {sa6 sb50 : ℕ} (hsa : 2000000 ≤ sa6) (hsb : 100 ≤ sb50)
    (hsa_le : (sa6 : ℝ) / 1000000 ≤ s) (hsb_ge : s ≤ (sb50 : ℝ) / 50) :
    windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤
      (f2Cap6 isT1 sa6 sb50 : ℝ) / 1000000 := by
  let p := tierNat6 isT1
  have hsa_ge2 : (2 : ℝ) ≤ (sa6 : ℝ) / 1000000 := by
    have : ((2000000 : ℕ) : ℝ) ≤ (sa6 : ℝ) := Nat.cast_le.mpr hsa
    push_cast at this; linarith
  have hi1_le := I1Cap6_sound isT1 hahi hc (sb50 := sb50) hsb
  unfold f2Cap6; rw [Nat.cast_min, min_div_pos _ _ (by norm_num)]
  refine le_min hb2 ?_
  refine ((T.windowU_le_F2 hP2 hrT hs2 hs3).trans (T.F2_le_iv hsa_ge2 hsa_le hsb_ge)).trans ?_
  rw [Nat.cast_add, add_div]
  refine add_le_add (f1Cap6_sound isT1 hahi hc (by omega)) ?_
  set i1 := I1Cap6 isT1 (sb50 - 50) 50
  set main6 := Cert.ceilDiv (p.ahi * i1) sa6
  set var6 := Cert.ceilDiv (2 * p.cv * p.cm) 1000000
  have hm6 : T.ahi * (T.I1 ((sb50 : ℝ) / 50 - 1) / ((sa6 : ℝ) / 1000000)) ≤
      (main6 : ℝ) / 1000000 := by
    have h0 := ceilDiv_ge_div (p.ahi * i1) sa6 (by omega); push_cast at h0
    have hsa_pos : (0 : ℝ) < (sa6 : ℝ) := Nat.cast_pos.mpr (by omega)
    calc T.ahi * (T.I1 ((sb50 : ℝ) / 50 - 1) / ((sa6 : ℝ) / 1000000))
        ≤ ((p.ahi : ℝ) / 1000000) * (((i1 : ℝ) / 1000000) / ((sa6 : ℝ) / 1000000)) := by
          rw [hahi]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hi1_le (by linarith))
            (div_nonneg (Nat.cast_nonneg _) (by norm_num))
      _ = ((p.ahi : ℝ) * (i1 : ℝ) / (sa6 : ℝ)) / 1000000 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right h0 (by norm_num)
  have hv6 : 2 * T.delta * T.cM / T.r0 ≤ (var6 : ℝ) / 1000000 := by
    have h0 := ceilDiv_ge_div (2 * p.cv * p.cm) 1000000 (by decide); push_cast at h0
    have h1 : (T.delta / T.r0) * T.cM ≤ ((p.cv : ℝ) / 1000000) * ((p.cm : ℝ) / 1000000) :=
      mul_le_mul hc.hcv hc.hcm T.cM_pos.le (div_nonneg (Nat.cast_nonneg _) (by norm_num))
    rw [show 2 * T.delta * T.cM / T.r0 = 2 * ((T.delta / T.r0) * T.cM) by ring]; linarith
  have he0 := ceilDiv_ge_div (p.eta * (main6 + var6)) 1000000 (by decide); push_cast at he0
  have hsb_w1 : (1 : ℝ) ≤ (sb50 : ℝ) / 50 - 1 := by
    have : (100 : ℝ) ≤ (sb50 : ℝ) := by exact_mod_cast hsb
    linarith
  have hnn : 0 ≤ T.ahi * (T.I1 ((sb50 : ℝ) / 50 - 1) / ((sa6 : ℝ) / 1000000)) +
      2 * T.delta * T.cM / T.r0 :=
    add_nonneg (mul_nonneg T.ahi_pos.le (div_nonneg (T.I1_nonneg hsb_w1) (by linarith)))
      (div_nonneg (mul_nonneg (by linarith [T.delta_pos]) T.cM_pos.le) T.r0_pos.le)
  calc T.eta0 * _
      ≤ ((p.eta : ℝ) / 1000000) * ((main6 : ℝ) / 1000000 + (var6 : ℝ) / 1000000) :=
        mul_le_mul hc.heta (add_le_add hm6 hv6) hnn (div_nonneg (Nat.cast_nonneg _) (by norm_num))
    _ = ((p.eta : ℝ) * ((main6 : ℝ) + (var6 : ℝ)) / 1000000) / 1000000 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right he0 (by norm_num)

private lemma sub_one_le_of_nat_le {a bg : ℕ} {y : ℝ}
    (hy : y ≤ (a : ℝ) / 1000000) (h : a - 1000000 ≤ bg) :
    y - 1 ≤ (bg : ℝ) / 1000000 :=
  (sub_one_le_sub_million hy).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num))

/-- Pointwise soundness of `binGPlus6` for both tiers `T₀` and `T₁`. -/
private lemma tailG_le_binGPlus6 (hDE : Cert.checkDiamondErdos = true) (hm : MertensCertBounds)
    (isT1 : Bool) {ta10 tb10 ℓ : ℕ} (hta : 10 ≤ ta10) (hab : ta10 < tb10) (htb : tb10 ≤ 60)
    (hℓ : 1 ≤ ℓ) (hrℓ : (if isT1 then (40 : ℝ) else tailR1) ≤ Real.log (tailP ℓ : ℝ))
    {s : ℝ} (hs1 : 1 ≤ s) (hs_lo : tailLambda1 * ((ta10 : ℝ) / 10) ≤ s)
    (hs_hi : s ≤ Real.exp tailH * ((tb10 : ℝ) / 10)) :
    max 0 (tailG ℓ ((tailP ℓ : ℝ) ^ s)) ≤ (binGPlus6 isT1 ta10 tb10 : ℝ) / 1000000 := by
  have _ := hta; have _ := hab; have _ := htb
  refine max_le (div_nonneg (Nat.cast_nonneg _) (by norm_num)) ?_
  let T : BuchstabTier := if isT1 then buchstabTier1 hDE hm else buchstabTier0 hDE hm
  let p := tierNat6 isT1
  have hP2 : 2 ≤ tailP ℓ := by
    have h1 := tailP_ge_P1 hℓ; have h2 : tailP1 = 500000000 := rfl; omega
  have hahi : T.ahi = (p.ahi : ℝ) / 1000000 := by
    cases isT1 <;> simp [T, p, tierNat6, buchstabTier0, buchstabTier1] <;> norm_num
  have hcaps : T.RatCaps ((p.sig : ℝ) / 1000000) ((p.eta : ℝ) / 1000000)
      ((p.cg : ℝ) / 1000000) ((p.dp : ℝ) / 1000000) ((p.cm : ℝ) / 1000000)
      ((p.cv : ℝ) / 1000000) ∧
      (∀ v ∈ Set.Ico (2 : ℝ) 3,
        windowU (tailP ℓ) ((tailP ℓ : ℝ) ^ v) / (mertensD (tailP ℓ : ℝ) * Real.log 4) ≤
          (p.b2 : ℝ) / 1000000) ∧
      (∀ v ∈ Set.Ico (3 : ℝ) 4,
        windowU (tailP ℓ) ((tailP ℓ : ℝ) ^ v) / (mertensD (tailP ℓ : ℝ) * Real.log 4) ≤
          (p.b3 : ℝ) / 1000000) ∧
      (∀ v ∈ Set.Ico (4 : ℝ) 5,
        windowU (tailP ℓ) ((tailP ℓ : ℝ) ^ v) / (mertensD (tailP ℓ : ℝ) * Real.log 4) ≤
          (p.b4 : ℝ) / 1000000) ∧
      (∀ v ∈ Set.Ico (5 : ℝ) 6,
        windowU (tailP ℓ) ((tailP ℓ : ℝ) ^ v) / (mertensD (tailP ℓ : ℝ) * Real.log 4) ≤
          (p.b5 : ℝ) / 1000000) := by
    cases isT1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrℓ
      obtain ⟨hc, _, hst⟩ := buchstab_tier0_bounds hDE hm
      obtain ⟨h2, h3, h4, h5⟩ := hst (tailP ℓ) hP2 hrℓ
      dsimp only [T, p, tierNat6]
      refine ⟨⟨hc.hsig.trans (by norm_num), by norm_num, hc.heta.trans (by norm_num),
        hc.hcg.trans (by norm_num), hc.hdp.trans (by norm_num), hc.hcm.trans (by norm_num),
        hc.hcv.trans (by norm_num)⟩,
        fun v hv ↦ (h2 v hv).trans (by norm_num), fun v hv ↦ (h3 v hv).trans (by norm_num),
        fun v hv ↦ (h4 v hv).trans (by norm_num), fun v hv ↦ (h5 v hv).trans (by norm_num)⟩
    · simp only [↓reduceIte] at hrℓ
      obtain ⟨hc, _, hst⟩ := buchstab_tier1_bounds hDE hm
      obtain ⟨h2, h3, h4, h5⟩ := hst (tailP ℓ) hP2 hrℓ
      dsimp only [T, p, tierNat6]
      refine ⟨⟨hc.hsig.trans (by norm_num), by norm_num, hc.heta.trans (by norm_num),
        hc.hcg.trans (by norm_num), hc.hdp.trans (by norm_num), hc.hcm.trans (by norm_num),
        hc.hcv.trans (by norm_num)⟩,
        fun v hv ↦ (h2 v hv).trans (by norm_num), fun v hv ↦ (h3 v hv).trans (by norm_num),
        fun v hv ↦ (h4 v hv).trans (by norm_num), fun v hv ↦ (h5 v hv).trans (by norm_num)⟩
  obtain ⟨hc, hb2, hb3, hb4, hb5⟩ := hcaps
  have hrT : T.r0 ≤ Real.log (tailP ℓ : ℝ) := by
    cases isT1 <;> simpa [T, buchstabTier0, buchstabTier1] using hrℓ
  set ua6 : ℕ := max 1000000 ((999999 * ta10) / 10)
  set ub6 : ℕ := Cert.ceilDiv (1010057 * tb10) 10
  have hua6_ge : 1000000 ≤ ua6 := le_max_left _ _
  have hua_le : (ua6 : ℝ) / 1000000 ≤ s := by
    dsimp only [ua6]; rw [Nat.cast_max, max_div_pos _ _ (by norm_num)]
    refine max_le (by norm_num; exact hs1) ?_
    have h1 : (((999999 * ta10) / 10 : ℕ) : ℝ) ≤ (999999 * (ta10 : ℝ)) / 10 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self (999999 * ta10) 10
    have hlam : (999999 : ℝ) / 1000000 ≤ tailLambda1 := by linarith [tailLambda1_bounds.1]
    calc (((999999 * ta10) / 10 : ℕ) : ℝ) / 1000000
        ≤ ((999999 : ℝ) / 1000000) * ((ta10 : ℝ) / 10) := by linarith
      _ ≤ tailLambda1 * ((ta10 : ℝ) / 10) := mul_le_mul_of_nonneg_right hlam (by positivity)
      _ ≤ s := hs_lo
  have hs_ub : s ≤ (ub6 : ℝ) / 1000000 := by
    have h1 := ceilDiv_ge_div (1010057 * tb10) 10 (by decide)
    push_cast at h1
    calc s ≤ Real.exp tailH * ((tb10 : ℝ) / 10) := hs_hi
      _ ≤ ((1010057 : ℝ) / 1000000) * ((tb10 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_right exp_tailH_le (by positivity)
      _ ≤ (ub6 : ℝ) / 1000000 := by linarith
  have hnat_lt {a b : ℕ} (h : (a : ℝ) < (b : ℝ)) : a < b := Nat.cast_lt.mp h
  have hnat_le {a b : ℕ} (h : (a : ℝ) ≤ (b : ℝ)) : a ≤ b := Nat.cast_le.mp h
  generalize hbg_eq : binGPlus6 isT1 ta10 tb10 = bg
  have ⟨hm1, hm2, hm3, hm4, hm5, hm6⟩ :
      (if ua6 < 2000000 then f1Cap6 isT1 ua6 - 1000000 else 0) ≤ bg ∧
      (if 2000000 ≤ ub6 && ua6 < 3000000 then
        f2Cap6 isT1 (max 2000000 ua6) (min 150 (max 100 (Cert.ceilDiv ub6 20000))) - 1000000
        else 0) ≤ bg ∧
      (if 3000000 ≤ ub6 && ua6 < 4000000 then p.b3 - 1000000 else 0) ≤ bg ∧
      (if 4000000 ≤ ub6 && ua6 < 5000000 then p.b4 - 1000000 else 0) ≤ bg ∧
      (if 5000000 ≤ ub6 && ua6 < 6000000 then p.b5 - 1000000 else 0) ≤ bg ∧
      (if 6000000 ≤ ub6 then 24000 else 0) ≤ bg := by
    subst hbg_eq; exact nat_le_max6 _ _ _ _ _ _
  clear hbg_eq
  unfold tailG
  by_cases hc2 : s < 2
  · have hlt : ua6 < 2000000 := hnat_lt (by push_cast; linarith)
    have hu : windowU (tailP ℓ) ((tailP ℓ : ℝ) ^ s) / (mertensD (tailP ℓ : ℝ) * Real.log 4) ≤
        (f1Cap6 isT1 ua6 : ℝ) / 1000000 :=
      (((T.windowU_le_H1 hP2 hrT hs1 hc2).trans (T.H1_le_f1 hs1)).trans
        (T.f1_antitone (by rw [one_le_div (by norm_num)]; exact_mod_cast hua6_ge) hua_le)).trans
        (f1Cap6_sound isT1 hahi hc hua6_ge)
    rw [if_pos hlt] at hm1
    exact sub_one_le_of_nat_le hu hm1
  · by_cases hc3 : s < 3
    · have hcond : (2000000 ≤ ub6 && ua6 < 3000000) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hnat_le (by push_cast; linarith), hnat_lt (by push_cast; linarith)⟩
      have hsa_le : ((max 2000000 ua6 : ℕ) : ℝ) / 1000000 ≤ s := by
        rw [Nat.cast_max, max_div_pos _ _ (by norm_num)]
        exact max_le (by linarith) hua_le
      have hsb_ge : s ≤ ((min 150 (max 100 (Cert.ceilDiv ub6 20000)) : ℕ) : ℝ) / 50 := by
        rw [Nat.cast_min, Nat.cast_max, min_div_pos _ _ (by norm_num),
          max_div_pos _ _ (by norm_num)]
        refine le_min (by norm_num; linarith) (le_trans ?_ (le_max_right _ _))
        have h0 := ceilDiv_ge_div ub6 20000 (by decide); push_cast at h0; linarith
      have hu := f2Cap6_sound isT1 hahi hc hP2 hrT (by linarith) hc3 (hb2 s ⟨by linarith, hc3⟩)
        (le_max_left 2000000 ua6) (le_min (by decide) (le_max_left _ _)) hsa_le hsb_ge
      rw [if_pos hcond] at hm2
      exact sub_one_le_of_nat_le hu hm2
    · by_cases hc4 : s < 4
      · have hcond : (3000000 ≤ ub6 && ua6 < 4000000) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hnat_le (by push_cast; linarith), hnat_lt (by push_cast; linarith)⟩
        rw [if_pos hcond] at hm3
        exact sub_one_le_of_nat_le (hb3 s ⟨by linarith, hc4⟩) hm3
      · by_cases hc5 : s < 5
        · have hcond : (4000000 ≤ ub6 && ua6 < 5000000) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hnat_le (by push_cast; linarith), hnat_lt (by push_cast; linarith)⟩
          rw [if_pos hcond] at hm4
          exact sub_one_le_of_nat_le (hb4 s ⟨by linarith, hc5⟩) hm4
        · by_cases hc6 : s < 6
          · have hcond : (5000000 ≤ ub6 && ua6 < 6000000) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨hnat_le (by push_cast; linarith), hnat_lt (by push_cast; linarith)⟩
            rw [if_pos hcond] at hm5
            exact sub_one_le_of_nat_le (hb5 s ⟨by linarith, hc6⟩) hm5
          · have hcond : 6000000 ≤ ub6 := hnat_le (by push_cast; linarith)
            rw [if_pos hcond] at hm6
            have hsv := (tailG_sieve_bound hm hℓ (s := s) (τ := 6) le_rfl
              (by linarith [tailLambda1_bounds.2])).2
            unfold tailG at hsv
            have hbg24 : (24000 : ℝ) / 1000000 ≤ (bg : ℝ) / 1000000 :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr hm6) (by norm_num)
            exact (hsv.trans (by norm_num : (24 / 1000 : ℝ) ≤ (24000 : ℝ) / 1000000)).trans hbg24

private noncomputable def rClamp (l r x : ℝ) : ℝ := min r (max l x)

private lemma rClamp_split {l m r u v β : ℝ} (hlm : l ≤ m) (hmr : m ≤ r) (huv : u ≤ v) :
    (rClamp l r v) ^ β - (rClamp l r u) ^ β =
      ((rClamp l m v) ^ β - (rClamp l m u) ^ β) +
      ((rClamp m r v) ^ β - (rClamp m r u) ^ β) := by
  unfold rClamp
  by_cases hv : v ≤ m
  · have h1 : min r (max l v) = min m (max l v) := by
      rw [min_eq_right (max_le (hlm.trans hmr) (hv.trans hmr)), min_eq_right (max_le hlm hv)]
    have h2 : min r (max l u) = min m (max l u) := by
      rw [min_eq_right (max_le (hlm.trans hmr) ((huv.trans hv).trans hmr)),
        min_eq_right (max_le hlm (huv.trans hv))]
    rw [h1, h2, max_eq_left hv, max_eq_left (huv.trans hv), min_eq_right hmr]; ring
  · by_cases hu : m ≤ u
    · rw [max_eq_right (hlm.trans (hu.trans huv)), max_eq_right (hlm.trans hu),
        min_eq_left (hu.trans huv), min_eq_left hu, max_eq_right (hu.trans huv),
        max_eq_right hu]; ring
    · rw [max_eq_right (show l ≤ v by linarith), min_eq_left (show m ≤ v by linarith),
        max_eq_right (show m ≤ v by linarith), max_eq_left (show u ≤ m by linarith),
        min_eq_right hmr,
        show min r (max l u) = min m (max l u) by
          rw [min_eq_right (max_le (hlm.trans hmr) (by linarith)),
            min_eq_right (max_le hlm (by linarith))]]
      ring

private lemma rClamp_tail_split {c u v β : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    v ^ β - u ^ β =
      ((rClamp 1 c v) ^ β - (rClamp 1 c u) ^ β) + ((max c v) ^ β - (max c u) ^ β) := by
  unfold rClamp
  rw [max_eq_right (hu.trans huv), max_eq_right hu]
  by_cases hv : v ≤ c
  · rw [min_eq_right hv, min_eq_right (huv.trans hv), max_eq_left hv,
      max_eq_left (huv.trans hv)]; ring
  · by_cases hcu : c ≤ u
    · rw [min_eq_left (hcu.trans huv), min_eq_left hcu, max_eq_right (hcu.trans huv),
        max_eq_right hcu]; ring
    · rw [min_eq_left (by linarith), min_eq_right (by linarith),
        max_eq_right (by linarith), max_eq_left (by linarith)]; ring

private def chainOkB : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | p0, p1, [] => p0 == p1
  | p0, p1, (l, r) :: rest => (p0 == l) && decide (l ≤ r) && chainOkB r p1 rest

/-- Finite 23-bin telescoping bound on `[a10 / 10, c10 / 10] ⊆ [1, 6]`. -/
private lemma sumI23_sound (hDE : Cert.checkDiamondErdos = true) (hm : MertensCertBounds)
    (isT1 : Bool) {bnum bden a10 c10 L : ℕ} (hbn : 0 < bnum) (hbd : 0 < bden)
    (ha : 10 ≤ a10) (hac : a10 ≤ c10) (hc : c10 ≤ 60) (hL : 1 ≤ L)
    {w : ℝ} (hw : tailR L ≤ w)
    (hwtier : isT1 = true → 40 * ((1010057 / 1000000 : ℝ) * ((c10 : ℝ) / 10)) ≤ w) :
    let β := (bnum : ℝ) / (bden : ℝ)
    ∑ ℓ ∈ Icc 1 (L - 1),
      ((rClamp ((a10 : ℝ) / 10) ((c10 : ℝ) / 10) (w / tailR ℓ)) ^ β -
        (rClamp ((a10 : ℝ) / 10) ((c10 : ℝ) / 10) (w / tailR (ℓ + 1))) ^ β) *
        max 0 (tailG ℓ (Real.exp w)) ≤
      (sumI23_6 isT1 bnum bden a10 c10 : ℝ) / 1000000 := by
  intro β
  have _ := hL
  have hβ_pos : 0 < β := div_pos (Nat.cast_pos.mpr hbn) (Nat.cast_pos.mpr hbd)
  have hR1_pos : 0 < tailR1 := by linarith [tailR1_bounds.1]
  have hw_pos : 0 < w := lt_of_lt_of_le (lt_of_lt_of_le hR1_pos (tailR_ge_R1 L)) hw
  -- Single bin `[t0 / 10, t1 / 10]` bound
  have hone : ∀ t0 t1 : ℕ, a10 ≤ t0 → t0 ≤ t1 → t1 ≤ c10 →
      ∑ ℓ ∈ Icc 1 (L - 1),
        ((rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) (w / tailR ℓ)) ^ β -
          (rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) (w / tailR (ℓ + 1))) ^ β) *
          max 0 (tailG ℓ (Real.exp w)) ≤
        (sumI23Step isT1 bnum bden t0 t1 : ℝ) / 1000000 := by
    intro t0 t1 hat0 ht01 ht1c
    unfold sumI23Step
    by_cases hlt : t0 < t1
    · rw [if_pos hlt]
      set gp6 := binGPlus6 isT1 t0 t1
      have hterm : ∀ ℓ ∈ Icc 1 (L - 1),
          ((rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) (w / tailR ℓ)) ^ β -
            (rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) (w / tailR (ℓ + 1))) ^ β) *
            max 0 (tailG ℓ (Real.exp w)) ≤
          ((rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) (w / tailR ℓ)) ^ β -
            (rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) (w / tailR (ℓ + 1))) ^ β) *
            ((gp6 : ℝ) / 1000000) := by
        intro ℓ hℓ
        obtain ⟨hℓ1, hℓL⟩ := mem_Icc.mp hℓ
        set su := w / tailR (ℓ + 1)
        set sv := w / tailR ℓ
        have hsu_sv : su ≤ sv := div_le_div_of_nonneg_left hw_pos.le
          (lt_of_lt_of_le hR1_pos (tailR_ge_R1 ℓ)) (tailR_strictMono hℓ1 (by omega)).le
        have hcl_le : rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) su ≤
            rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) sv :=
          min_le_min_left _ (max_le_max_left _ hsu_sv)
        have ht0_pos : (0 : ℝ) < (t0 : ℝ) / 10 :=
          div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)
        have ht1_pos : (0 : ℝ) < (t1 : ℝ) / 10 :=
          div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)
        have hcl_pos : 0 < rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) su :=
          lt_min ht1_pos (lt_of_lt_of_le ht0_pos (le_max_left _ _))
        rcases eq_or_lt_of_le hcl_le with heq | hcl_lt
        · rw [heq]; simp
        · have hdiff_nn : 0 ≤ (rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) sv) ^ β -
              (rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) su) ^ β :=
            sub_nonneg.mpr (Real.rpow_le_rpow hcl_pos.le hcl_lt.le hβ_pos.le)
          have hsu_lt : su < (t1 : ℝ) / 10 := by
            by_contra! h
            have : rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) su = (t1 : ℝ) / 10 :=
              min_eq_left (le_trans h (le_max_right _ _))
            have : rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) sv ≤ (t1 : ℝ) / 10 := min_le_left _ _
            linarith
          have hsv_gt : (t0 : ℝ) / 10 < sv := by
            by_contra! h
            have h1 : (t0 : ℝ) / 10 ≤ (t1 : ℝ) / 10 :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr hlt.le) (by norm_num)
            have : rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) sv = (t0 : ℝ) / 10 := by
              unfold rClamp; rw [max_eq_left h, min_eq_right h1]
            have : (t0 : ℝ) / 10 ≤ rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) su :=
              le_min h1 (le_max_left _ _)
            linarith
          have hsv_le : sv ≤ Real.exp tailH * ((t1 : ℝ) / 10) := by
            have hrel : sv = Real.exp tailH * su := by
              dsimp only [sv, su]; rw [tailR_succ hℓ1]
              have : Real.exp tailH ≠ 0 := (Real.exp_pos _).ne'
              field_simp
            rw [hrel]; exact mul_le_mul_of_nonneg_left hsu_lt.le (Real.exp_pos _).le
          obtain ⟨hr_lo, hr_hi⟩ := log_tailP_bounds hℓ1
          set s := w / Real.log (tailP ℓ : ℝ)
          have hs1 : 1 ≤ s := by
            refine (one_le_div (lt_of_lt_of_le (lt_of_lt_of_le hR1_pos (tailR_ge_R1 ℓ))
              hr_lo)).mpr ?_
            have hℓ1_L : ℓ + 1 ≤ L := by omega
            have hP_le : (tailP ℓ : ℝ) ≤ Real.exp (tailR (ℓ + 1)) := by
              have h1 := log_tailP_bounds hℓ1
              have h2 : Real.log (tailP ℓ : ℝ) ≤ tailR (ℓ + 1) := by
                rw [tailR_succ hℓ1]
                refine h1.2.trans (mul_le_mul_of_nonneg_right ?_
                  (lt_of_lt_of_le hR1_pos (tailR_ge_R1 ℓ)).le)
                have h0 := Real.add_one_le_exp tailH
                have htH : tailH = 1 / 100 := rfl
                rw [htH] at h0 ⊢; linarith [tailLambda1_bounds.2.2]
              have hP_pos : (0 : ℝ) < (tailP ℓ : ℝ) :=
                lt_of_lt_of_le (Real.exp_pos _) (Nat.le_ceil (Real.exp (tailR ℓ)))
              rw [← Real.exp_log hP_pos]; exact Real.exp_le_exp.mpr h2
            have hr1_le : tailR (ℓ + 1) ≤ w := by
              rcases eq_or_lt_of_le hℓ1_L with he | hlt'
              · rwa [he]
              · exact (tailR_strictMono (by omega) hlt').le.trans hw
            have hP_pos : (0 : ℝ) < (tailP ℓ : ℝ) :=
              lt_of_lt_of_le (Real.exp_pos _) (Nat.le_ceil (Real.exp (tailR ℓ)))
            exact ((Real.log_le_log hP_pos hP_le).trans_eq (Real.log_exp _)).trans hr1_le
          have hs_lo : tailLambda1 * ((t0 : ℝ) / 10) ≤ s := by
            have hlam_pos : 0 < tailLambda1 := by linarith [tailLambda1_bounds.1]
            calc tailLambda1 * ((t0 : ℝ) / 10)
                ≤ tailLambda1 * sv := mul_le_mul_of_nonneg_left hsv_gt.le hlam_pos.le
              _ = w / (tailLambda1⁻¹ * tailR ℓ) := by dsimp only [sv]; field_simp
              _ ≤ s := div_le_div_of_nonneg_left hw_pos.le
                  (lt_of_lt_of_le (lt_of_lt_of_le hR1_pos (tailR_ge_R1 ℓ)) hr_lo) hr_hi
          have hs_hi : s ≤ Real.exp tailH * ((t1 : ℝ) / 10) :=
            (div_le_div_of_nonneg_left hw_pos.le
              (lt_of_lt_of_le hR1_pos (tailR_ge_R1 ℓ)) hr_lo).trans hsv_le
          have hr_tier : (if isT1 then (40 : ℝ) else tailR1) ≤ Real.log (tailP ℓ : ℝ) := by
            refine le_trans ?_ hr_lo
            cases isT1
            · simpa using tailR_ge_R1 ℓ
            · simp only [↓reduceIte]
              have hsv_pos : 0 < sv := div_pos hw_pos (lt_of_lt_of_le hR1_pos (tailR_ge_R1 ℓ))
              have hr_eq : tailR ℓ = w / sv := by
                dsimp only [sv]; field_simp [(lt_of_lt_of_le hR1_pos (tailR_ge_R1 ℓ)).ne']
              have hsv_cap : sv ≤ (1010057 / 1000000 : ℝ) * ((c10 : ℝ) / 10) :=
                hsv_le.trans (mul_le_mul exp_tailH_le
                  (div_le_div_of_nonneg_right (Nat.cast_le.mpr ht1c) (by norm_num))
                  (by positivity) (by norm_num))
              rw [hr_eq, le_div_iff₀ hsv_pos]
              exact (mul_le_mul_of_nonneg_left hsv_cap (by norm_num)).trans (hwtier rfl)
          have hx_eq : Real.exp w = (tailP ℓ : ℝ) ^ s := by
            have hP_pos : (0 : ℝ) < (tailP ℓ : ℝ) :=
              lt_of_lt_of_le (Real.exp_pos _) (Nat.le_ceil (Real.exp (tailR ℓ)))
            rw [Real.rpow_def_of_pos hP_pos]; dsimp only [s]
            rw [mul_div_cancel₀ _
              (lt_of_lt_of_le (lt_of_lt_of_le hR1_pos (tailR_ge_R1 ℓ)) hr_lo).ne']
          refine mul_le_mul_of_nonneg_left ?_ hdiff_nn
          rw [hx_eq]
          exact tailG_le_binGPlus6 hDE hm isT1 (ha.trans hat0) hlt (ht1c.trans hc)
            hℓ1 hr_tier hs1 hs_lo hs_hi
      have htel_cl : ∑ ℓ ∈ Icc 1 (L - 1),
          ((rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) (w / tailR ℓ)) ^ β -
            (rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) (w / tailR (ℓ + 1))) ^ β) ≤
          ((t1 : ℝ) / 10) ^ β - ((t0 : ℝ) / 10) ^ β := by
        have ht01_r : (t0 : ℝ) / 10 ≤ (t1 : ℝ) / 10 :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) (by norm_num)
        rcases Nat.eq_zero_or_pos (L - 1) with h0 | hm_pos
        · rw [h0, show Icc 1 0 = ∅ by decide, sum_empty]
          exact sub_nonneg.mpr (Real.rpow_le_rpow (by positivity) ht01_r hβ_pos.le)
        · have heq : ∀ K ≥ 1, ∑ ℓ ∈ Icc 1 K,
              ((rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) (w / tailR ℓ)) ^ β -
                (rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) (w / tailR (ℓ + 1))) ^ β) =
              (rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) (w / tailR 1)) ^ β -
                (rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) (w / tailR (K + 1))) ^ β := by
            intro K; induction K with
            | zero => intro h; omega
            | succ K ihK =>
              intro _
              rcases Nat.eq_zero_or_pos K with rfl | hK
              · simp
              · rw [Finset.sum_Icc_succ_top (by omega), ihK hK]; ring
          rw [heq (L - 1) hm_pos]
          have hhi_b : (rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) (w / tailR 1)) ^ β ≤
              ((t1 : ℝ) / 10) ^ β :=
            Real.rpow_le_rpow (le_min (by positivity) (le_trans (by positivity) (le_max_left _ _)))
              (min_le_left _ _) hβ_pos.le
          have hlo_b : ((t0 : ℝ) / 10) ^ β ≤
              (rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) (w / tailR (L - 1 + 1))) ^ β :=
            Real.rpow_le_rpow (by positivity) (le_min ht01_r (le_max_left _ _)) hβ_pos.le
          linarith
      have h1_sum : ∑ ℓ ∈ Icc 1 (L - 1),
          ((rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) (w / tailR ℓ)) ^ β -
            (rClamp ((t0 : ℝ) / 10) ((t1 : ℝ) / 10) (w / tailR (ℓ + 1))) ^ β) *
            max 0 (tailG ℓ (Real.exp w)) ≤
          (((t1 : ℝ) / 10) ^ β - ((t0 : ℝ) / 10) ^ β) * ((gp6 : ℝ) / 1000000) := by
        refine (sum_le_sum hterm).trans ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right htel_cl (by positivity)
      refine h1_sum.trans ?_
      by_cases hgp0 : gp6 = 0
      · simp [hgp0]
      · rw [if_neg hgp0]
        have hfp : (fpScale : ℝ) = 1000000 := by unfold fpScale; norm_num
        have hhi := le_rpowRatHi (p := t1) (q := 10) (bnum := bnum) (by decide) (by omega) hbd
        have hlo := rpowRatLo_le (p := t0) (q := 10) (bnum := bnum) (by decide) (by omega) hbd
        rw [hfp] at hhi hlo; push_cast at hhi hlo
        have hsub_r : ((t1 : ℝ) / 10) ^ β - ((t0 : ℝ) / 10) ^ β ≤
            ((rpowRatHi t1 10 bnum bden - rpowRatLo t0 10 bnum bden : ℕ) : ℝ) / 1000000 := by
          have hord : rpowRatLo t0 10 bnum bden ≤ rpowRatHi t1 10 bnum bden := by
            have : ((t0 : ℝ) / 10) ^ β ≤ ((t1 : ℝ) / 10) ^ β :=
              Real.rpow_le_rpow (by positivity)
                (div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) (by norm_num)) hβ_pos.le
            exact_mod_cast (show (rpowRatLo t0 10 bnum bden : ℝ) ≤
              (rpowRatHi t1 10 bnum bden : ℝ) by linarith)
          rw [Nat.cast_sub hord]; dsimp only [β] at *; linarith
        have hcd := ceilDiv_ge_div
          ((rpowRatHi t1 10 bnum bden - rpowRatLo t0 10 bnum bden) * gp6) 1000000 (by decide)
        push_cast at hcd
        calc (((t1 : ℝ) / 10) ^ β - ((t0 : ℝ) / 10) ^ β) * ((gp6 : ℝ) / 1000000)
            ≤ (((rpowRatHi t1 10 bnum bden - rpowRatLo t0 10 bnum bden : ℕ) : ℝ) / 1000000) *
                ((gp6 : ℝ) / 1000000) :=
              mul_le_mul_of_nonneg_right hsub_r (by positivity)
          _ ≤ _ := by linarith
    · rw [if_neg hlt]
      have heq : t0 = t1 := by omega
      subst heq
      have hcl_self (x : ℝ) : rClamp ((t0 : ℝ) / 10) ((t0 : ℝ) / 10) x = (t0 : ℝ) / 10 :=
        le_antisymm (min_le_left _ _) (le_min le_rfl (le_max_left _ _))
      simp [hcl_self]
  -- Chain across any contiguous list of pairs `(l, r)` covering `[10, 60]`
  have hchain_le : ∀ ps p0 p1, chainOkB p0 p1 ps = true → p0 ≤ p1 := by
    intro ps; induction ps with
    | nil => intro p0 p1 h; exact (beq_iff_eq.mp h).le
    | cons lr rest ih =>
      rcases lr with ⟨l, r⟩; intro p0 p1 h
      simp only [chainOkB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨heq, hlr⟩, hrest⟩ := h
      rw [heq]; exact hlr.trans (ih r p1 hrest)
  have hchain_sum : ∀ ps p0 p1, chainOkB p0 p1 ps = true →
      ∑ ℓ ∈ Icc 1 (L - 1),
        ((rClamp (((min c10 (max a10 p0) : ℕ) : ℝ) / 10) (((min c10 (max a10 p1) : ℕ) : ℝ) / 10)
            (w / tailR ℓ)) ^ β -
          (rClamp (((min c10 (max a10 p0) : ℕ) : ℝ) / 10) (((min c10 (max a10 p1) : ℕ) : ℝ) / 10)
            (w / tailR (ℓ + 1))) ^ β) *
          max 0 (tailG ℓ (Real.exp w)) ≤
      ((ps.map fun lr ↦ sumI23Step isT1 bnum bden (max a10 lr.1) (min c10 lr.2)).sum : ℝ) /
        1000000 := by
    intro ps; induction ps with
    | nil =>
      intro p0 p1 h; rw [beq_iff_eq.mp h]
      have hcl_self (a x : ℝ) : rClamp a a x = a :=
        le_antisymm (min_le_left _ _) (le_min le_rfl (le_max_left _ _))
      simp [hcl_self]
    | cons lr rest ih =>
      rcases lr with ⟨l, r⟩; intro p0 p1 h
      simp only [chainOkB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨heq, hlr⟩, hrest⟩ := h
      subst heq
      have hrp1 : r ≤ p1 := hchain_le rest r p1 hrest
      set kl := min c10 (max a10 p0)
      set km := min c10 (max a10 r)
      set kr := min c10 (max a10 p1)
      have hlm : kl ≤ km := by omega
      have hmr : km ≤ kr := by omega
      have hsp_sum : ∀ ℓ ∈ Icc 1 (L - 1),
          ((rClamp ((kl : ℝ) / 10) ((kr : ℝ) / 10) (w / tailR ℓ)) ^ β -
            (rClamp ((kl : ℝ) / 10) ((kr : ℝ) / 10) (w / tailR (ℓ + 1))) ^ β) *
            max 0 (tailG ℓ (Real.exp w)) =
          ((rClamp ((kl : ℝ) / 10) ((km : ℝ) / 10) (w / tailR ℓ)) ^ β -
            (rClamp ((kl : ℝ) / 10) ((km : ℝ) / 10) (w / tailR (ℓ + 1))) ^ β) *
            max 0 (tailG ℓ (Real.exp w)) +
          ((rClamp ((km : ℝ) / 10) ((kr : ℝ) / 10) (w / tailR ℓ)) ^ β -
            (rClamp ((km : ℝ) / 10) ((kr : ℝ) / 10) (w / tailR (ℓ + 1))) ^ β) *
            max 0 (tailG ℓ (Real.exp w)) := by
        intro ℓ hℓ
        have hℓ1 := (mem_Icc.mp hℓ).1
        have huv : w / tailR (ℓ + 1) ≤ w / tailR ℓ :=
          div_le_div_of_nonneg_left hw_pos.le (lt_of_lt_of_le hR1_pos (tailR_ge_R1 ℓ))
            (tailR_strictMono hℓ1 (by omega)).le
        exact (congrArg (· * max 0 (tailG ℓ (Real.exp w)))
          (rClamp_split (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlm) (by norm_num))
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr hmr) (by norm_num)) huv)).trans
          (add_mul _ _ _)
      rw [sum_congr rfl hsp_sum, sum_add_distrib]
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
      refine add_le_add ?_ (ih r p1 hrest)
      have hhead : sumI23Step isT1 bnum bden kl km =
          sumI23Step isT1 bnum bden (max a10 p0) (min c10 r) := by
        by_cases h1 : kl < km
        · have e1 : kl = max a10 p0 := by omega
          have e2 : km = min c10 r := by omega
          rw [e1, e2]
        · have h2 : ¬ max a10 p0 < min c10 r := by omega
          unfold sumI23Step; rw [if_neg h1, if_neg h2]
      rw [← hhead]; exact hone kl km (by omega) hlm (by omega)
  have hres := hchain_sum b23Pairs 10 60 (by decide)
  have he10 : min c10 (max a10 10) = a10 := by omega
  have he60 : min c10 (max a10 60) = c10 := by omega
  rw [he10, he60] at hres; exact hres

/-- Antitonicity of the base-remainder envelope `φ_β(w) = (w / R₁)^β * exp(-(w - R₁))` for
`0 < β ≤ 13 / 10` and `R₁ ≤ w₀ ≤ w`. -/
private lemma phi_base_anti {β w₀ w : ℝ} (_hβ0 : 0 < β) (hβ : β ≤ 13 / 10)
    (hw₀ : tailR1 ≤ w₀) (hww : w₀ ≤ w) :
    (w / tailR1) ^ β * Real.exp (-(w - tailR1)) ≤
      (w₀ / tailR1) ^ β * Real.exp (-(w₀ - tailR1)) := by
  rcases eq_or_lt_of_le hww with rfl | hlt
  · exact le_rfl
  · have hR1 : (20 : ℝ) < tailR1 := by linarith [tailR1_bounds.1]
    let φ (t : ℝ) : ℝ := (t / tailR1) ^ β * Real.exp (-(t - tailR1))
    have hd : ∀ t : ℝ, tailR1 ≤ t →
        HasDerivAt φ ((t / tailR1) ^ β * Real.exp (-(t - tailR1)) * (β / t - 1)) t := by
      intro t ht
      have ht_pos : 0 < t := by linarith
      have hd1 : HasDerivAt (fun u : ℝ ↦ (u / tailR1) ^ β)
          (β * (t / tailR1) ^ (β - 1) / tailR1) t :=
        (HasDerivAt.comp (h₂ := fun z : ℝ ↦ z ^ β) (h := fun u : ℝ ↦ u / tailR1) t
          (Real.hasDerivAt_rpow_const (Or.inl (div_pos ht_pos (by linarith)).ne'))
          ((hasDerivAt_id' t).div_const tailR1)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u - tailR1)))
          (-Real.exp (-(t - tailR1))) t :=
        (HasDerivAt.comp (h₂ := Real.exp) (h := fun u : ℝ ↦ -(u - tailR1)) t
          (Real.hasDerivAt_exp (-(t - tailR1)))
          (((hasDerivAt_id' t).sub_const tailR1).neg)).congr_deriv (by ring)
      refine (hd1.mul hd2).congr_deriv ?_
      have hpow : (t / tailR1) ^ β = (t / tailR1) ^ (β - 1) * (t / tailR1) := by
        rw [← Real.rpow_add_one (div_pos ht_pos (by linarith)).ne']; congr 1; ring
      rw [hpow]; have : t ≠ 0 := ht_pos.ne'; have : tailR1 ≠ 0 := by linarith
      field_simp; ring
    obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope φ hlt
      (fun t ht ↦ (hd t (hw₀.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (hw₀.trans ht.1.le)).differentiableAt.differentiableWithinAt)
    rw [(hd ξ (hw₀.trans hξ.1.le)).deriv] at hsl
    have hξ_pos : 0 < ξ := by linarith [hξ.1]
    have hbr : β / ξ - 1 ≤ 0 := by
      have : β / ξ ≤ 1 := (div_le_one hξ_pos).mpr (by linarith [hξ.1])
      linarith
    have hnp : (φ w - φ w₀) / (w - w₀) ≤ 0 := by
      rw [← hsl]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hbr
    have hm := mul_nonpos_of_nonpos_of_nonneg hnp (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hm
    dsimp only [φ] at hm; linarith

private lemma sumI23_val_1a : sumI23_6 false 117 100 10 12 = 183589 := by decide
private lemma sumI23_val_1b : sumI23_6 false 117 100 10 55 = 851081 := by decide
private lemma sumI23_val_1c1 : sumI23_6 true 117 100 10 27 = 439396 := by decide
private lemma sumI23_val_1c2 : sumI23_6 false 117 100 27 60 = 424245 := by decide
private lemma sumI23_val_1d1 : sumI23_6 true 117 100 10 40 = 539567 := by decide
private lemma sumI23_val_1d2 : sumI23_6 false 117 100 40 60 = 268345 := by decide
private lemma sumI23_val_2 : sumI23_6 true 13 10 10 60 = 873087 := by decide

private lemma tail_condition_D_prime_case1 (hDE : Cert.checkDiamondErdos = true)
    (hm : MertensCertBounds) {L : ℕ} (hL1 : 1 ≤ L) (hPL2 : 2 ≤ tailP L)
    {x w τ₀ : ℝ} (hw_ge_rL : tailR L ≤ w)
    (hsL_Ico : 1 ≤ w / Real.log (tailP L : ℝ) ∧ w / Real.log (tailP L : ℝ) < 2)
    (hx_sL : x = (tailP L : ℝ) ^ (w / Real.log (tailP L : ℝ)))
    (hs_ord : ∀ ℓ ∈ Icc 1 (L - 1), 1 ≤ w / tailR (ℓ + 1) ∧ w / tailR (ℓ + 1) ≤ w / tailR ℓ)
    (hτ_nn : 0 ≤ τ₀) (hτ₀_lt : τ₀ < 485500 / 1000000) :
    let βs : ℝ := 117 / 100
    Real.exp (βs * tailH) * (τ₀ * ((w / tailR1) ^ βs * Real.exp (-(w - tailR1))) +
      ((∑ ℓ ∈ Icc 1 (L - 1),
          ((w / tailR ℓ) ^ βs - (w / tailR (ℓ + 1)) ^ βs) * max 0 (tailG ℓ (Real.exp w))) +
        (1 - Real.exp (-(βs * tailH))) * max 0 (tailG L x))) ≤ 1 := by
  intro βs
  have hβ_eq : βs = 117 / 100 := rfl
  have hβs_pos : 0 < βs := by norm_num
  have hR1 := tailR1_bounds
  have hfp : (fpScale : ℝ) = 1000000 := by unfold fpScale; norm_num
  have hw_ge_R1 : tailR1 ≤ w := (tailR_ge_R1 L).trans hw_ge_rL
  have hebh : Real.exp (βs * tailH) ≤ 1011776 / 1000000 := by
    have h := le_expIntHi 11700
    rw [show expIntHi 11700 = 1011776 by decide, hfp,
      show ((11700 : ℤ) : ℝ) / 1000000 = βs * tailH by rw [hβ_eq]; unfold tailH; norm_num] at h
    push_cast at h; linarith
  have htop0 : (1 - Real.exp (-(βs * tailH))) * max 0 (tailG L x) ≤ 9681 / 1000000 := by
    obtain ⟨hc0, _, _⟩ := buchstab_tier0_bounds hDE hm
    have hg0 : max 0 (tailG L x) ≤ (1827358 - 1000000 : ℝ) / 1000000 := by
      refine max_le (by norm_num) ?_
      unfold tailG; rw [hx_sL]
      have hu := (((buchstabTier0 hDE hm).windowU_le_H1 hPL2
        ((tailR_ge_R1 L).trans (log_tailP_bounds hL1).1) hsL_Ico.1 hsL_Ico.2).trans
        ((buchstabTier0 hDE hm).H1_le_f1 hsL_Ico.1)).trans
        (((buchstabTier0 hDE hm).f1_le_cM hsL_Ico.1).trans hc0.hcm)
      linarith
    have h1 : 1 - Real.exp (-(βs * tailH)) ≤ 11700 / 1000000 :=
      (one_sub_exp_neg_le _).trans (by rw [hβ_eq]; unfold tailH; norm_num)
    exact (mul_le_mul h1 hg0 (le_max_left _ _) (by norm_num)).trans (by norm_num)
  have htau1 : tailR1 + 3 ≤ w →
      τ₀ * ((w / tailR1) ^ βs * Real.exp (-(w - tailR1))) ≤ 28600 / 1000000 := fun hw3 ↦ by
    have ha := phi_base_anti hβs_pos (by norm_num) (by linarith) hw3
    have hrat : (tailR1 + 3) / tailR1 ≤ 23 / 20 := by
      rw [div_le_div_iff₀ (by linarith [hR1.1]) (by norm_num)]; linarith [hR1.1]
    have hrat_nn : 0 ≤ (tailR1 + 3) / tailR1 :=
      div_nonneg (by linarith [hR1.1]) (by linarith [hR1.1])
    have hrp : ((tailR1 + 3) / tailR1) ^ βs ≤ 1177660 / 1000000 := by
      rw [hβ_eq]
      refine (Real.rpow_le_rpow hrat_nn hrat (by norm_num)).trans ?_
      have h := le_rpowRatHi (p := 23) (q := 20) (bnum := 117) (bden := 100)
        (by decide) (by decide) (by decide)
      rw [show rpowRatHi 23 20 117 100 = 1177660 by decide, hfp] at h; push_cast at h; linarith
    have hex : Real.exp (-(tailR1 + 3 - tailR1)) ≤ 49788 / 1000000 := by
      have h := le_expIntHi (-3000000)
      rw [show expIntHi (-3000000) = 49788 by decide, hfp,
        show ((-3000000 : ℤ) : ℝ) / 1000000 = -(tailR1 + 3 - tailR1) by push_cast; ring] at h
      push_cast at h; linarith
    refine (mul_le_mul_of_nonneg_left
      (ha.trans (mul_le_mul hrp hex (Real.exp_pos _).le (by norm_num))) hτ_nn).trans ?_
    exact (mul_le_mul_of_nonneg_right hτ₀_lt.le (by norm_num)).trans (by norm_num)
  have hsieve1 : ∑ ℓ ∈ Icc 1 (L - 1),
      ((max 6 (w / tailR ℓ)) ^ βs - (max 6 (w / tailR (ℓ + 1))) ^ βs) *
        max 0 (tailG ℓ (Real.exp w)) ≤ 22000 / 1000000 := by
    have h6 : (6 : ℝ) ^ (17 / 100 : ℝ) ≤ 1356088 / 1000000 := by
      have h := le_rpowRatHi (p := 6) (q := 1) (bnum := 17) (bden := 100)
        (by decide) (by decide) (by decide)
      rw [show rpowRatHi 6 1 17 100 = 1356088 by decide, hfp] at h; push_cast at h; linarith
    have h6' : (17 / 100 : ℝ) * (6 : ℝ) ^ (-(83 / 100 : ℝ)) ≤ 39 / 1000 := by
      have : (6 : ℝ) ^ (-(83 / 100 : ℝ)) = (6 : ℝ) ^ (17 / 100 : ℝ) / 6 := by
        rw [eq_div_iff (by norm_num), ← Real.rpow_add_one (by norm_num)]; norm_num
      rw [this]; linarith
    rw [hβ_eq]
    exact sieve_tail_telescoped hm hL1 hw_ge_rL (A := 136 / 100) (B := 39 / 1000)
      (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; exact h6') (by norm_num)
  have hclose (M6 tau6 : ℕ)
      (hM : ∑ ℓ ∈ Icc 1 (L - 1),
          ((w / tailR ℓ) ^ βs - (w / tailR (ℓ + 1)) ^ βs) * max 0 (tailG ℓ (Real.exp w)) ≤
          (M6 : ℝ) / 1000000)
      (htau : τ₀ * ((w / tailR1) ^ βs * Real.exp (-(w - tailR1))) ≤ (tau6 : ℝ) / 1000000)
      (hdec : 1011776 * (M6 + 9681 + tau6) ≤ 1000000 * 1000000) :
      Real.exp (βs * tailH) * (τ₀ * ((w / tailR1) ^ βs * Real.exp (-(w - tailR1))) +
        ((∑ ℓ ∈ Icc 1 (L - 1),
            ((w / tailR ℓ) ^ βs - (w / tailR (ℓ + 1)) ^ βs) * max 0 (tailG ℓ (Real.exp w))) +
          (1 - Real.exp (-(βs * tailH))) * max 0 (tailG L x))) ≤ 1 := by
    have hdec_r : (1011776 : ℝ) * ((M6 : ℝ) + 9681 + (tau6 : ℝ)) ≤ 1000000 * 1000000 := by
      exact_mod_cast hdec
    have hsum_nn : 0 ≤ τ₀ * ((w / tailR1) ^ βs * Real.exp (-(w - tailR1))) +
        ((∑ ℓ ∈ Icc 1 (L - 1),
            ((w / tailR ℓ) ^ βs - (w / tailR (ℓ + 1)) ^ βs) * max 0 (tailG ℓ (Real.exp w))) +
          (1 - Real.exp (-(βs * tailH))) * max 0 (tailG L x)) := by
      have hw_r1_nn : 0 ≤ w / tailR1 := div_nonneg (by linarith [hR1.1]) (by linarith [hR1.1])
      have h1 : 0 ≤ τ₀ * ((w / tailR1) ^ βs * Real.exp (-(w - tailR1))) :=
        mul_nonneg hτ_nn (mul_nonneg (Real.rpow_nonneg hw_r1_nn _) (Real.exp_pos _).le)
      have h2 : 0 ≤ ∑ ℓ ∈ Icc 1 (L - 1),
          ((w / tailR ℓ) ^ βs - (w / tailR (ℓ + 1)) ^ βs) * max 0 (tailG ℓ (Real.exp w)) :=
        sum_nonneg fun ℓ hℓ ↦ mul_nonneg
          (sub_nonneg.mpr (Real.rpow_le_rpow (by linarith [(hs_ord ℓ hℓ).1])
            (hs_ord ℓ hℓ).2 hβs_pos.le)) (le_max_left _ _)
      have h3 : 0 ≤ (1 - Real.exp (-(βs * tailH))) * max 0 (tailG L x) :=
        mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (by rw [hβ_eq]; unfold tailH; norm_num))) (le_max_left _ _)
      linarith
    calc Real.exp (βs * tailH) * _
        ≤ (1011776 / 1000000 : ℝ) * (((M6 : ℝ) + 9681 + (tau6 : ℝ)) / 1000000) :=
          mul_le_mul hebh (by linarith) hsum_nn (by norm_num)
      _ ≤ 1 := by linarith
  by_cases hw3 : w < tailR1 + 3
  · -- Case 1a: `1 ≤ L ≤ 290`, `R₁ ≤ w < R₁ + 3`, `w / R₁ < 12 / 10`
    refine hclose 183589 485500 ?_ ?_ (by decide)
    · have hsub : ∑ ℓ ∈ Icc 1 (L - 1),
          ((w / tailR ℓ) ^ βs - (w / tailR (ℓ + 1)) ^ βs) * max 0 (tailG ℓ (Real.exp w)) =
          ∑ ℓ ∈ Icc 1 (L - 1),
            ((rClamp ((10 : ℝ) / 10) ((12 : ℝ) / 10) (w / tailR ℓ)) ^ βs -
              (rClamp ((10 : ℝ) / 10) ((12 : ℝ) / 10) (w / tailR (ℓ + 1))) ^ βs) *
              max 0 (tailG ℓ (Real.exp w)) := by
        refine sum_congr rfl fun ℓ hℓ ↦ ?_
        obtain ⟨h1, h2⟩ := hs_ord ℓ hℓ
        have hhi_s : w / tailR ℓ ≤ (12 : ℝ) / 10 := by
          refine (div_le_div_of_nonneg_left (by linarith [hR1.1]) (by linarith [hR1.1])
            (tailR_ge_R1 ℓ)).trans ?_
          rw [div_le_div_iff₀ (by linarith [hR1.1]) (by norm_num)]; linarith [hR1.1]
        have h10 : ((10 : ℝ) / 10) = 1 := by norm_num
        unfold rClamp; rw [h10, max_eq_right (h1.trans h2), min_eq_right hhi_s,
          max_eq_right h1, min_eq_right (h2.trans hhi_s)]
      have hi := sumI23_sound hDE hm false (bnum := 117) (bden := 100) (a10 := 10) (c10 := 12)
        (by decide) (by decide) (by decide) (by decide) (by decide) hL1 hw_ge_rL (by simp)
      dsimp only at hi; rw [sumI23_val_1a] at hi; push_cast at hi; rw [← hβ_eq] at hi
      rwa [hsub]
    · have ha := phi_base_anti hβs_pos (by norm_num) le_rfl hw_ge_R1
      rw [div_self (by linarith [hR1.1]), Real.one_rpow, sub_self, neg_zero, Real.exp_zero,
        mul_one] at ha
      exact (mul_le_mul_of_nonneg_left ha hτ_nn).trans (by linarith [hτ₀_lt])
  · by_cases hw110 : w < 110
    · -- Case 1b: `1 ≤ L ≤ 290`, `R₁ + 3 ≤ w < 110`, `w / R₁ < 55 / 10`
      refine hclose 851081 28600 ?_ (htau1 (by linarith)) (by decide)
      have hsub : ∑ ℓ ∈ Icc 1 (L - 1),
          ((w / tailR ℓ) ^ βs - (w / tailR (ℓ + 1)) ^ βs) * max 0 (tailG ℓ (Real.exp w)) =
          ∑ ℓ ∈ Icc 1 (L - 1),
            ((rClamp ((10 : ℝ) / 10) ((55 : ℝ) / 10) (w / tailR ℓ)) ^ βs -
              (rClamp ((10 : ℝ) / 10) ((55 : ℝ) / 10) (w / tailR (ℓ + 1))) ^ βs) *
              max 0 (tailG ℓ (Real.exp w)) := by
        refine sum_congr rfl fun ℓ hℓ ↦ ?_
        obtain ⟨h1, h2⟩ := hs_ord ℓ hℓ
        have hhi_s : w / tailR ℓ ≤ (55 : ℝ) / 10 := by
          refine (div_le_div_of_nonneg_left (by linarith [hR1.1]) (by linarith [hR1.1])
            (tailR_ge_R1 ℓ)).trans ?_
          rw [div_le_div_iff₀ (by linarith [hR1.1]) (by norm_num)]; linarith [hR1.1]
        have h10 : ((10 : ℝ) / 10) = 1 := by norm_num
        unfold rClamp; rw [h10, max_eq_right (h1.trans h2), min_eq_right hhi_s,
          max_eq_right h1, min_eq_right (h2.trans hhi_s)]
      have hi := sumI23_sound hDE hm false (bnum := 117) (bden := 100) (a10 := 10) (c10 := 55)
        (by decide) (by decide) (by decide) (by decide) (by decide) hL1 hw_ge_rL (by simp)
      dsimp only at hi; rw [sumI23_val_1b] at hi; push_cast at hi; rw [← hβ_eq] at hi
      rwa [hsub]
    · by_cases hw162 : w < 162
      · -- Case 1c: `1 ≤ L ≤ 290`, `110 ≤ w < 162`, `T₁` on `[1, 27/10]`, `T₀` on `[27/10, 6]`
        refine hclose (439396 + 424245 + 22000) 28600 ?_ (htau1 (by linarith)) (by decide)
        have hsp3 : ∀ ℓ ∈ Icc 1 (L - 1),
            ((w / tailR ℓ) ^ βs - (w / tailR (ℓ + 1)) ^ βs) * max 0 (tailG ℓ (Real.exp w)) =
            ((rClamp ((10 : ℝ) / 10) ((27 : ℝ) / 10) (w / tailR ℓ)) ^ βs -
              (rClamp ((10 : ℝ) / 10) ((27 : ℝ) / 10) (w / tailR (ℓ + 1))) ^ βs) *
              max 0 (tailG ℓ (Real.exp w)) +
            ((rClamp ((27 : ℝ) / 10) ((60 : ℝ) / 10) (w / tailR ℓ)) ^ βs -
              (rClamp ((27 : ℝ) / 10) ((60 : ℝ) / 10) (w / tailR (ℓ + 1))) ^ βs) *
              max 0 (tailG ℓ (Real.exp w)) +
            ((max 6 (w / tailR ℓ)) ^ βs - (max 6 (w / tailR (ℓ + 1))) ^ βs) *
              max 0 (tailG ℓ (Real.exp w)) := fun ℓ hℓ ↦ by
          obtain ⟨h1, h2⟩ := hs_ord ℓ hℓ
          have ha := rClamp_tail_split (c := 6) (β := βs) h1 h2
          have hb := rClamp_split (l := 1) (m := 27 / 10) (r := 6) (β := βs)
            (by norm_num) (by norm_num) h2
          rw [show ((10 : ℝ) / 10) = 1 by norm_num, show ((60 : ℝ) / 10) = 6 by norm_num,
            ha, hb]; ring
        rw [sum_congr rfl hsp3, sum_add_distrib, sum_add_distrib]
        have hi1 := sumI23_sound hDE hm true (bnum := 117) (bden := 100) (a10 := 10) (c10 := 27)
          (by decide) (by decide) (by decide) (by decide) (by decide) hL1 hw_ge_rL
          (fun _ ↦ by linarith)
        have hi2 := sumI23_sound hDE hm false (bnum := 117) (bden := 100) (a10 := 27) (c10 := 60)
          (by decide) (by decide) (by decide) (by decide) (by decide) hL1 hw_ge_rL (by simp)
        dsimp only at hi1 hi2
        rw [sumI23_val_1c1] at hi1; rw [sumI23_val_1c2] at hi2
        push_cast at hi1 hi2 ⊢; rw [← hβ_eq] at hi1 hi2; linarith
      · -- Case 1d: `1 ≤ L ≤ 290`, `162 ≤ w`, `T₁` on `[1, 4]`, `T₀` on `[4, 6]`
        refine hclose (539567 + 268345 + 22000) 28600 ?_ (htau1 (by linarith)) (by decide)
        have hsp3 : ∀ ℓ ∈ Icc 1 (L - 1),
            ((w / tailR ℓ) ^ βs - (w / tailR (ℓ + 1)) ^ βs) * max 0 (tailG ℓ (Real.exp w)) =
            ((rClamp ((10 : ℝ) / 10) ((40 : ℝ) / 10) (w / tailR ℓ)) ^ βs -
              (rClamp ((10 : ℝ) / 10) ((40 : ℝ) / 10) (w / tailR (ℓ + 1))) ^ βs) *
              max 0 (tailG ℓ (Real.exp w)) +
            ((rClamp ((40 : ℝ) / 10) ((60 : ℝ) / 10) (w / tailR ℓ)) ^ βs -
              (rClamp ((40 : ℝ) / 10) ((60 : ℝ) / 10) (w / tailR (ℓ + 1))) ^ βs) *
              max 0 (tailG ℓ (Real.exp w)) +
            ((max 6 (w / tailR ℓ)) ^ βs - (max 6 (w / tailR (ℓ + 1))) ^ βs) *
              max 0 (tailG ℓ (Real.exp w)) := fun ℓ hℓ ↦ by
          obtain ⟨h1, h2⟩ := hs_ord ℓ hℓ
          have ha := rClamp_tail_split (c := 6) (β := βs) h1 h2
          have hb := rClamp_split (l := 1) (m := 40 / 10) (r := 6) (β := βs)
            (by norm_num) (by norm_num) h2
          rw [show ((10 : ℝ) / 10) = 1 by norm_num, show ((60 : ℝ) / 10) = 6 by norm_num,
            ha, hb]; ring
        rw [sum_congr rfl hsp3, sum_add_distrib, sum_add_distrib]
        have hi1 := sumI23_sound hDE hm true (bnum := 117) (bden := 100) (a10 := 10) (c10 := 40)
          (by decide) (by decide) (by decide) (by decide) (by decide) hL1 hw_ge_rL
          (fun _ ↦ by linarith)
        have hi2 := sumI23_sound hDE hm false (bnum := 117) (bden := 100) (a10 := 40) (c10 := 60)
          (by decide) (by decide) (by decide) (by decide) (by decide) hL1 hw_ge_rL (by simp)
        dsimp only at hi1 hi2
        rw [sumI23_val_1d1] at hi1; rw [sumI23_val_1d2] at hi2
        push_cast at hi1 hi2 ⊢; rw [← hβ_eq] at hi1 hi2; linarith

private lemma tail_condition_D_prime (hDE : Cert.checkDiamondErdos = true)
    (hm : MertensCertBounds) (hb : BaseCertBounds) {b : ℕ} (hbb : 2 * tailP1 ≤ b) :
    let ε₀ := baseLambda4 hb.W hb.B0 - 1
    max 0 (baseLambda4 hb.W hb.B0 - baseDualA hb.W 4 b) +
      ∑ ℓ ∈ Icc 1 (tailL b), tailY ε₀ ℓ * max 0 (tailG ℓ ((b : ℝ) / 2)) ≤
      ε₀ * tailZ (tailL b) := by
  intro ε₀
  have hε0 : 0 < ε₀ := lt_trans (by norm_num) hb.heps0.1
  have hR1 := tailR1_bounds
  have hfp : (fpScale : ℝ) = 1000000 := by unfold fpScale; norm_num
  set L := tailL b
  obtain ⟨hL1, hPL_le, hPL1_gt⟩ := tailL_spec hbb
  set x : ℝ := (b : ℝ) / 2
  have hx_ge_PL : (tailP L : ℝ) ≤ x := by
    have : (tailP L : ℝ) ≤ ((b / 2 : ℕ) : ℝ) := by exact_mod_cast hPL_le
    have h2 : ((b / 2 : ℕ) : ℝ) ≤ (b : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      have := Nat.div_mul_le_self b 2; exact_mod_cast this
    exact this.trans h2
  have hx_lt_PL1 : x < (tailP (L + 1) : ℝ) := by
    have hdiv := Nat.div_add_mod b 2
    have hmod := Nat.mod_lt b (by decide : 0 < 2)
    have hlt : b < 2 * tailP (L + 1) := by dsimp only [L]; omega
    have hr : (b : ℝ) < 2 * (tailP (L + 1) : ℝ) := by exact_mod_cast hlt
    dsimp only [x]; linarith
  have hP1_pos : (0 : ℝ) < (tailP1 : ℝ) := by unfold tailP1; norm_num
  have hP1_le_PL : (tailP1 : ℝ) ≤ (tailP L : ℝ) := Nat.cast_le.mpr (tailP_ge_P1 hL1)
  have hPL_pos : (0 : ℝ) < (tailP L : ℝ) := lt_of_lt_of_le hP1_pos hP1_le_PL
  have hx_ge_P1 : (tailP1 : ℝ) ≤ x := hP1_le_PL.trans hx_ge_PL
  have hx_pos : 0 < x := lt_of_lt_of_le hP1_pos hx_ge_P1
  set w : ℝ := Real.log x
  have hexp_w : Real.exp w = x := Real.exp_log hx_pos
  have hw_ge_rL : tailR L ≤ w := (log_tailP_bounds hL1).1.trans (Real.log_le_log hPL_pos hx_ge_PL)
  set βs := tailBeta L
  have hβs_pos : 0 < βs := by dsimp only [βs, tailBeta]; split_ifs <;> norm_num
  have hZ_pos : 0 < tailZ L := tailZ_pos L
  have hden_pos : 0 < ε₀ * tailZ L := mul_pos hε0 hZ_pos
  rw [← div_le_one hden_pos, add_div]
  have hsplitL : (∑ ℓ ∈ Icc 1 L, tailY ε₀ ℓ * max 0 (tailG ℓ x)) / (ε₀ * tailZ L) ≤
      Real.exp (βs * tailH) *
        ((∑ ℓ ∈ Icc 1 (L - 1),
            ((w / tailR ℓ) ^ βs - (w / tailR (ℓ + 1)) ^ βs) * max 0 (tailG ℓ (Real.exp w))) +
          (1 - Real.exp (-(βs * tailH))) * max 0 (tailG L x)) := by
    have hsp : Icc 1 L = insert L (Icc 1 (L - 1)) := by
      ext ℓ; simp only [mem_Icc, mem_insert]; omega
    rw [hsp, sum_insert (by simp only [mem_Icc]; omega), add_comm, add_div, sum_div, mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_sum]
      refine sum_le_sum fun ℓ hℓ ↦ ?_
      obtain ⟨hℓ1, hℓL⟩ := mem_Icc.mp hℓ
      rw [mul_div_right_comm, hexp_w, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (tailY_ratio_le hε0 hℓ1 (by omega) hw_ge_rL) (le_max_left _ _)
    · rw [mul_div_right_comm, tailY_top_eq hε0 hL1, mul_assoc]
  set τ₀ : ℝ := (52862 : ℝ) / (2 * (tailP1 : ℝ) * (10889 / 100000000))
  have hτ_nn : 0 ≤ τ₀ := by dsimp only [τ₀]; unfold tailP1; positivity
  have hτ₀_lt : τ₀ < 485500 / 1000000 := by dsimp only [τ₀]; unfold tailP1; norm_num
  have hbase_le : max 0 (baseLambda4 hb.W hb.B0 - baseDualA hb.W 4 b) / (ε₀ * tailZ L) ≤
      Real.exp (βs * tailH) * (τ₀ * ((w / tailR1) ^ βs * Real.exp (-(w - tailR1)))) := by
    have hrem : max 0 (baseLambda4 hb.W hb.B0 - baseDualA hb.W 4 b) ≤ 52862 / (b : ℝ) :=
      max_le (by positivity) (by linarith [(abs_le.mp (hb.hA4_rem b hbb)).1])
    have hb_eq : (52862 : ℝ) / (b : ℝ) =
        (52862 / (2 * (tailP1 : ℝ))) * Real.exp (-(w - tailR1)) := by
      rw [neg_sub, Real.exp_sub, hexp_w]; unfold tailR1
      rw [Real.exp_log hP1_pos]; dsimp only [x]; field_simp
    have hε_div : (52862 / (2 * (tailP1 : ℝ))) / ε₀ ≤ τ₀ := by
      dsimp only [τ₀]
      have : (52862 : ℝ) / (2 * (tailP1 : ℝ) * (10889 / 100000000)) =
          (52862 / (2 * (tailP1 : ℝ))) / (10889 / 100000000) := by ring
      rw [this]
      exact div_le_div_of_nonneg_left (by unfold tailP1; norm_num) (by norm_num) hb.heps0.1.le
    calc
      max 0 (baseLambda4 hb.W hb.B0 - baseDualA hb.W 4 b) / (ε₀ * tailZ L)
        ≤ (52862 / (b : ℝ)) / (ε₀ * tailZ L) :=
          div_le_div_of_nonneg_right hrem hden_pos.le
      _ = ((52862 / (2 * (tailP1 : ℝ))) / ε₀) * (1 / tailZ L) * Real.exp (-(w - tailR1)) := by
          rw [hb_eq]; ring
      _ ≤ τ₀ * (Real.exp (βs * tailH) * (w / tailR1) ^ βs) * Real.exp (-(w - tailR1)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hε_div (inv_tailZ_le hL1 hw_ge_rL) (by positivity) hτ_nn)
            (Real.exp_pos _).le
      _ = _ := by ring
  have hsL_Ico : 1 ≤ w / Real.log (tailP L : ℝ) ∧ w / Real.log (tailP L : ℝ) < 2 := by
    have hrL := (log_tailP_bounds hL1).1
    have hlL_pos : 0 < Real.log (tailP L : ℝ) :=
      lt_of_lt_of_le (lt_of_lt_of_le (by linarith [hR1.1]) (tailR_ge_R1 L)) hrL
    refine ⟨(one_le_div hlL_pos).mpr (Real.log_le_log hPL_pos hx_ge_PL), ?_⟩
    rw [div_lt_iff₀ hlL_pos]
    have hx_up : x < Real.exp (tailR (L + 1)) * 2 := by
      have h1 : (tailP (L + 1) : ℝ) < Real.exp (tailR (L + 1)) + 1 :=
        Nat.ceil_lt_add_one (Real.exp_pos _).le
      have h2 : (1 : ℝ) ≤ Real.exp (tailR (L + 1)) :=
        Real.one_le_exp (lt_of_lt_of_le (by linarith [hR1.1]) (tailR_ge_R1 (L + 1))).le
      linarith
    have hw_up : w < tailR (L + 1) + Real.log 2 := by
      have := Real.log_lt_log hx_pos hx_up
      rwa [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at this
    rw [tailR_succ hL1] at hw_up
    have hrL_20 : (20 : ℝ) < tailR L := lt_of_lt_of_le (by linarith [hR1.1]) (tailR_ge_R1 L)
    have hmul : tailR L * Real.exp tailH ≤ tailR L * (1010057 / 1000000) :=
      mul_le_mul_of_nonneg_left exp_tailH_le (by linarith)
    linarith [log_two_tight.2]
  have hx_sL : x = (tailP L : ℝ) ^ (w / Real.log (tailP L : ℝ)) := by
    have hlL_pos : 0 < Real.log (tailP L : ℝ) :=
      lt_of_lt_of_le (lt_of_lt_of_le (by linarith [hR1.1]) (tailR_ge_R1 L))
        (log_tailP_bounds hL1).1
    rw [Real.rpow_def_of_pos hPL_pos, mul_div_cancel₀ _ hlL_pos.ne', hexp_w]
  have hPL2 : 2 ≤ tailP L := le_trans (by decide : 2 ≤ tailP1) (tailP_ge_P1 hL1)
  have hs_ord : ∀ ℓ ∈ Icc 1 (L - 1),
      1 ≤ w / tailR (ℓ + 1) ∧ w / tailR (ℓ + 1) ≤ w / tailR ℓ := by
    intro ℓ hℓ
    obtain ⟨hℓ1, hℓL⟩ := mem_Icc.mp hℓ
    have hr_pos : 0 < tailR ℓ := lt_of_lt_of_le (by linarith [hR1.1]) (tailR_ge_R1 ℓ)
    have hr1_pos : 0 < tailR (ℓ + 1) := lt_of_lt_of_le (by linarith [hR1.1]) (tailR_ge_R1 (ℓ + 1))
    have hr1_w : tailR (ℓ + 1) ≤ w := by
      rcases eq_or_lt_of_le (show ℓ + 1 ≤ L by omega) with he | hlt
      · rwa [he]
      · exact (tailR_strictMono (by omega) hlt).le.trans hw_ge_rL
    exact ⟨(one_le_div hr1_pos).mpr hr1_w,
      div_le_div_of_nonneg_left (by linarith) hr_pos (tailR_strictMono hℓ1 (by omega)).le⟩
  refine (add_le_add hbase_le hsplitL).trans ?_
  rw [← mul_add]
  by_cases hL290 : L ≤ 290
  · have hβ_eq : βs = 117 / 100 := by dsimp only [βs, tailBeta]; rw [if_pos hL290]
    rw [hβ_eq]
    exact tail_condition_D_prime_case1 hDE hm hL1 hPL2 hw_ge_rL hsL_Ico hx_sL hs_ord hτ_nn hτ₀_lt
  · -- Case 2: `291 ≤ L` (`βs = 13 / 10`, `w ≥ tailR 291 > 364`, `T₁` on all `[1, 6]`)
    have hβ_eq : βs = 13 / 10 := by dsimp only [βs, tailBeta]; rw [if_neg hL290]
    have hrL_364 : (364 : ℝ) < tailR L := lt_of_lt_of_le tailR_291_gt (by
      rcases eq_or_lt_of_le (show 291 ≤ L by omega) with he | hlt
      · rw [he]
      · exact (tailR_strictMono (by decide) hlt).le)
    have hw364 : (364 : ℝ) < w := lt_of_lt_of_le hrL_364 hw_ge_rL
    have hebh : Real.exp (βs * tailH) ≤ 1013092 / 1000000 := by
      have h := le_expIntHi 13000
      rw [show expIntHi 13000 = 1013092 by decide, hfp,
        show ((13000 : ℤ) : ℝ) / 1000000 = βs * tailH by rw [hβ_eq]; unfold tailH; norm_num] at h
      push_cast at h; linarith
    have htop1 : (1 - Real.exp (-(βs * tailH))) * max 0 (tailG L x) ≤ 10581 / 1000000 := by
      obtain ⟨hc1, _, _⟩ := buchstab_tier1_bounds hDE hm
      have hg1 : max 0 (tailG L x) ≤ (1813853 - 1000000 : ℝ) / 1000000 := by
        refine max_le (by norm_num) ?_
        unfold tailG; rw [hx_sL]
        have hu := (((buchstabTier1 hDE hm).windowU_le_H1 hPL2
          (show (40 : ℝ) ≤ Real.log (tailP L : ℝ) by linarith [(log_tailP_bounds hL1).1])
          hsL_Ico.1 hsL_Ico.2).trans
          ((buchstabTier1 hDE hm).H1_le_f1 hsL_Ico.1)).trans
          (((buchstabTier1 hDE hm).f1_le_cM hsL_Ico.1).trans hc1.hcm)
        linarith
      have h1 : 1 - Real.exp (-(βs * tailH)) ≤ 13000 / 1000000 :=
        (one_sub_exp_neg_le _).trans (by rw [hβ_eq]; unfold tailH; norm_num)
      exact (mul_le_mul h1 hg1 (le_max_left _ _) (by norm_num)).trans (by norm_num)
    have htau2 : τ₀ * ((w / tailR1) ^ βs * Real.exp (-(w - tailR1))) ≤ 100 / 1000000 := by
      have ha := phi_base_anti hβs_pos (by rw [hβ_eq]) (by linarith [hR1.2]) hw364.le
      have hrp : (364 / tailR1) ^ βs ≤ (19 : ℝ) ^ (2 : ℕ) := by
        have h19 : 364 / tailR1 ≤ 19 := by
          rw [div_le_iff₀ (by linarith [hR1.1])]; linarith [hR1.1]
        have hnn : 0 ≤ 364 / tailR1 := div_nonneg (by norm_num) (by linarith [hR1.1])
        rw [hβ_eq, ← Real.rpow_natCast]
        exact (Real.rpow_le_rpow hnn h19 (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
      have hex : Real.exp (-(364 - tailR1)) ≤ (1 / 1000000 : ℝ) ^ 2 := by
        have h1 : Real.exp (-(364 - tailR1)) ≤
            (Real.exp (((-20000000 : ℤ) : ℝ) / (fpScale : ℝ))) ^ (2 : ℕ) := by
          rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
          rw [hfp]; push_cast; linarith [hR1.2]
        have h2 := le_expIntHi (-20000000)
        rw [show expIntHi (-20000000) = 1 by decide, hfp] at h2
        rw [hfp] at h1; push_cast at h1 h2
        exact h1.trans (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 2)
      refine (mul_le_mul_of_nonneg_left
        (ha.trans (mul_le_mul hrp hex (Real.exp_pos _).le (by norm_num))) hτ_nn).trans ?_
      exact (mul_le_mul_of_nonneg_right hτ₀_lt.le (by norm_num)).trans (by norm_num)
    have hsieve2 : ∑ ℓ ∈ Icc 1 (L - 1),
        ((max 6 (w / tailR ℓ)) ^ βs - (max 6 (w / tailR (ℓ + 1))) ^ βs) *
          max 0 (tailG ℓ (Real.exp w)) ≤ 31000 / 1000000 := by
      have h6 : (6 : ℝ) ^ (3 / 10 : ℝ) ≤ 1711777 / 1000000 := by
        have h := le_rpowRatHi (p := 6) (q := 1) (bnum := 3) (bden := 10)
          (by decide) (by decide) (by decide)
        rw [show rpowRatHi 6 1 3 10 = 1711777 by decide, hfp] at h; push_cast at h; linarith
      have h6' : (3 / 10 : ℝ) * (6 : ℝ) ^ (-(7 / 10 : ℝ)) ≤ 86 / 1000 := by
        have : (6 : ℝ) ^ (-(7 / 10 : ℝ)) = (6 : ℝ) ^ (3 / 10 : ℝ) / 6 := by
          rw [eq_div_iff (by norm_num), ← Real.rpow_add_one (by norm_num)]; norm_num
        rw [this]; linarith
      rw [hβ_eq]
      exact sieve_tail_telescoped hm hL1 hw_ge_rL (A := 172 / 100) (B := 86 / 1000)
        (by norm_num) (by norm_num) (by norm_num; linarith)
        (by rw [show (13 / 10 : ℝ) - 1 = 3 / 10 by norm_num,
                show (13 / 10 : ℝ) - 2 = -(7 / 10) by norm_num]; exact h6')
        (by norm_num)
    have hsp2 : ∀ ℓ ∈ Icc 1 (L - 1),
        ((w / tailR ℓ) ^ βs - (w / tailR (ℓ + 1)) ^ βs) * max 0 (tailG ℓ (Real.exp w)) =
        ((rClamp ((10 : ℝ) / 10) ((60 : ℝ) / 10) (w / tailR ℓ)) ^ βs -
          (rClamp ((10 : ℝ) / 10) ((60 : ℝ) / 10) (w / tailR (ℓ + 1))) ^ βs) *
          max 0 (tailG ℓ (Real.exp w)) +
        ((max 6 (w / tailR ℓ)) ^ βs - (max 6 (w / tailR (ℓ + 1))) ^ βs) *
          max 0 (tailG ℓ (Real.exp w)) := fun ℓ hℓ ↦ by
      obtain ⟨h1, h2⟩ := hs_ord ℓ hℓ
      rw [show ((10 : ℝ) / 10) = 1 by norm_num, show ((60 : ℝ) / 10) = 6 by norm_num,
        rClamp_tail_split (c := 6) (β := βs) h1 h2, add_mul]
    have hi1 := sumI23_sound hDE hm true (bnum := 13) (bden := 10) (a10 := 10) (c10 := 60)
      (by decide) (by decide) (by decide) (by decide) (by decide) hL1 hw_ge_rL
      (fun _ ↦ by linarith)
    dsimp only at hi1; rw [sumI23_val_2] at hi1; push_cast at hi1; rw [← hβ_eq] at hi1
    have hM2 : ∑ ℓ ∈ Icc 1 (L - 1),
        ((w / tailR ℓ) ^ βs - (w / tailR (ℓ + 1)) ^ βs) * max 0 (tailG ℓ (Real.exp w)) ≤
        (873087 + 31000 : ℝ) / 1000000 := by
      rw [sum_congr rfl hsp2, sum_add_distrib]; linarith
    have hsum_nn : 0 ≤ τ₀ * ((w / tailR1) ^ βs * Real.exp (-(w - tailR1))) +
        ((∑ ℓ ∈ Icc 1 (L - 1),
            ((w / tailR ℓ) ^ βs - (w / tailR (ℓ + 1)) ^ βs) * max 0 (tailG ℓ (Real.exp w))) +
          (1 - Real.exp (-(βs * tailH))) * max 0 (tailG L x)) := by
      have hw_r1_nn : 0 ≤ w / tailR1 := div_nonneg (by linarith) (by linarith [hR1.1])
      have h1 : 0 ≤ τ₀ * ((w / tailR1) ^ βs * Real.exp (-(w - tailR1))) :=
        mul_nonneg hτ_nn (mul_nonneg (Real.rpow_nonneg hw_r1_nn _) (Real.exp_pos _).le)
      have h2 : 0 ≤ ∑ ℓ ∈ Icc 1 (L - 1),
          ((w / tailR ℓ) ^ βs - (w / tailR (ℓ + 1)) ^ βs) * max 0 (tailG ℓ (Real.exp w)) :=
        sum_nonneg fun ℓ hℓ ↦ mul_nonneg
          (sub_nonneg.mpr (Real.rpow_le_rpow (by linarith [(hs_ord ℓ hℓ).1])
            (hs_ord ℓ hℓ).2 hβs_pos.le)) (le_max_left _ _)
      have h3 : 0 ≤ (1 - Real.exp (-(βs * tailH))) * max 0 (tailG L x) :=
        mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (by rw [hβ_eq]; unfold tailH; norm_num))) (le_max_left _ _)
      linarith
    calc Real.exp (βs * tailH) * _
        ≤ (1013092 / 1000000 : ℝ) * ((873087 + 31000 + 10581 + 100 : ℝ) / 1000000) :=
          mul_le_mul hebh (by linarith) hsum_nn (by norm_num)
      _ ≤ 1 := by norm_num

/-! ### Theorem 8.1(3)–(4): Main Layer-1 Effective Rate and `one_add_little_o` Theorems -/

private lemma log_primorialLt_le_psi (P : ℕ) : Real.log (primorialLt P : ℝ) ≤ psiFn (P : ℝ) := by
  unfold primorialLt psiFn
  rw [Nat.floor_natCast, Nat.cast_prod,
    Real.log_prod fun p hp ↦ (Nat.cast_pos.mpr (mem_filter.mp hp).2.pos).ne']
  have heq : ∑ p ∈ (range P).filter Nat.Prime, Real.log (p : ℝ) =
      ∑ p ∈ (range P).filter Nat.Prime, ArithmeticFunction.vonMangoldt p :=
    sum_congr rfl fun p hp ↦ (ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2).symm
  rw [heq]
  exact sum_le_sum_of_subset_of_nonneg
    (fun p hp ↦ by
      obtain ⟨h1, h2⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨h2.pos, (mem_range.mp h1).le⟩)
    (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)

private lemma tailZ_decay_all (N : ℕ) :
    tailZ N ≤ Real.exp (377 / 1000 : ℝ) * (tailR1 / tailR (N + 1)) ^ (13 / 10 : ℝ) := by
  have hR1_pos : 0 < tailR1 := by linarith [tailR1_bounds.1]
  have hrat : (tailR1 / tailR (N + 1)) ^ (13 / 10 : ℝ) =
      Real.exp (-((13 / 1000 : ℝ) * (N : ℝ))) := by
    unfold tailR tailH
    rw [Nat.add_sub_cancel, show tailR1 / (tailR1 * Real.exp ((N : ℝ) * (1 / 100))) =
      Real.exp (-((N : ℝ) * (1 / 100))) by rw [Real.exp_neg]; field_simp,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1; ring
  rw [hrat, ← Real.exp_add]; unfold tailZ
  refine Real.exp_le_exp.mpr ?_
  rw [tailBigB_closed N]; split_ifs with h
  · have : (N : ℝ) ≤ 290 := by exact_mod_cast h
    linarith
  · have : ((N - 290 : ℕ) : ℝ) = (N : ℝ) - 290 := Nat.cast_sub (by omega)
    rw [this]; linarith

private lemma card_Icc_filter_eq_countP (p : ℕ → Bool) :
    ∀ m : ℕ, ((Icc 1 m).filter fun r ↦ p r = true).card =
      (List.range m).countP fun k ↦ p (k + 1)
  | 0 => by simp
  | m + 1 => by
    have hsp : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext r; simp only [mem_Icc, mem_insert]; omega
    rw [hsp, filter_insert, List.range_succ, List.countP_append, List.countP_cons, List.countP_nil,
      Nat.add_zero, ← card_Icc_filter_eq_countP p m]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
    · simp

private lemma effective_asymptotic (hDE : Cert.checkDiamondErdos = true)
    (hm : MertensCertBounds) (hb : BaseCertBounds) {n : ℕ} (hn16 : 16 ≤ n)
    (hln : (1015000000 : ℝ) ≤ Real.log (n : ℝ)) {A : Finset ℕ} (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a ≤
      1 + (1 / 100 : ℝ) / (Real.log (Real.log (n : ℝ))) ^ (13 / 10 : ℝ) := by
  have hR1 := tailR1_bounds
  have hfp : (fpScale : ℝ) = 1000000 := by unfold fpScale; norm_num
  set y : ℝ := Real.log (n : ℝ) / 2
  have hy_ge : (507500000 : ℝ) ≤ y := by dsimp only [y]; linarith
  -- Choose greatest `N ≥ 1` with `(1008 / 1000) * exp(tailR N) ≤ y`
  have hN_ex : ∃ N : ℕ, 1 ≤ N ∧ (1008 / 1000 : ℝ) * Real.exp (tailR N) ≤ y ∧
      y < (1008 / 1000 : ℝ) * Real.exp (tailR (N + 1)) := by
    classical
    have h1_le : (1008 / 1000 : ℝ) * Real.exp (tailR 1) ≤ y := by
      unfold tailR tailR1 tailP1; simp only [Nat.sub_self, Nat.cast_zero, zero_mul, Real.exp_zero,
        mul_one]; push_cast; rw [Real.exp_log (by norm_num)]; linarith
    set K : ℕ := ⌈y⌉₊ + 1
    have hK_gt : ∀ m : ℕ, K ≤ m → y < (1008 / 1000 : ℝ) * Real.exp (tailR m) := by
      intro m hm
      have hm1 : 1 ≤ m := by dsimp only [K] at hm; omega
      have h3 : y < (m : ℝ) := lt_of_lt_of_le
        (lt_of_le_of_lt (Nat.le_ceil y) (Nat.cast_lt.mpr (show ⌈y⌉₊ < K by omega)))
        (Nat.cast_le.mpr hm)
      have h1 : (m : ℝ) / 5 ≤ tailR m := by
        unfold tailR tailH
        have hm1_r : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
        have he := Real.add_one_le_exp (((m - 1 : ℕ) : ℝ) * (1 / 100))
        have hc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
        rw [hc] at he ⊢; nlinarith [hR1.1]
      have h2 : (m : ℝ) < Real.exp (tailR m) := by
        have hq := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) / 5 by linarith) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hq
        norm_num at hq
        exact lt_of_lt_of_le (by nlinarith) (Real.exp_le_exp.mpr h1)
      linarith [Real.exp_pos (tailR m)]
    set F := (Icc 1 K).filter fun m ↦ (1008 / 1000 : ℝ) * Real.exp (tailR m) ≤ y
    have h1F : 1 ∈ F := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by dsimp [K]; omega⟩, h1_le⟩
    set N := F.sup id
    have hN1 : 1 ≤ N := le_sup (f := id) h1F
    obtain ⟨m, hmF, hsup⟩ := exists_mem_eq_sup F ⟨1, h1F⟩ id
    have hNF : N ∈ F := by simpa only [N, id] using hsup.symm ▸ hmF
    refine ⟨N, hN1, (mem_filter.mp hNF).2, ?_⟩
    by_contra! hle
    have hltK : N + 1 < K := by by_contra! hge; linarith [hK_gt (N + 1) hge]
    have : N + 1 ≤ N := le_sup (f := id)
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hltK.le⟩, hle⟩)
    omega
  obtain ⟨N, hN1, hN_le, hN1_gt⟩ := hN_ex
  -- Apply Theorem 2.1 (`mod210_tail_drive`) at truncation `N`
  have hdrive := mod210_tail_drive hb.hB0 hb.W (fun j _ q ↦ hb.hW_nn j q)
    (fun j _ q hq ↦ hb.hW_supp j q hq) (lt_trans (by norm_num) hb.heps0.1)
    hb.hfeas hb.hhead4
    (fun M hM ↦ tailDelta_sum_le_c4 hm (lt_trans (by norm_num) hb.heps0.1) hb.heps0.2 hM)
    (fun b hbb ↦ tail_condition_D_prime hDE hm hb hbb)
    hN1 (by omega) hA
  -- Bound `primorialLt (tailP N) ≤ exp y = √n`, so `primorialLt / (2 n) * CW ≤ 123664 * exp(-y)`
  have hprim : (primorialLt (tailP N) : ℝ) ≤ Real.exp y := by
    have hPN_ge : (500000000 : ℝ) ≤ (tailP N : ℝ) := by
      have h1 : 500000000 ≤ tailP N := tailP_ge_P1 hN1
      simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ).mpr h1)
    have hpsi := ((psi_tiers_of_cert hDE).2.2.1 (tailP N : ℝ) (by linarith)).2
    have hPN_up : (tailP N : ℝ) ≤ (1 + 1 / 500000000) * Real.exp (tailR N) := by
      have h1 : (tailP N : ℝ) < Real.exp (tailR N) + 1 :=
        Nat.ceil_lt_add_one (Real.exp_pos _).le
      have h2 : (500000000 : ℝ) ≤ Real.exp (tailR N) := by
        calc (500000000 : ℝ) = Real.exp tailR1 := by
              unfold tailR1 tailP1; push_cast; rw [Real.exp_log (by norm_num)]
          _ ≤ Real.exp (tailR N) := Real.exp_le_exp.mpr (tailR_ge_R1 N)
      linarith
    have hlog_le : Real.log (primorialLt (tailP N) : ℝ) ≤ y :=
      ((log_primorialLt_le_psi _).trans hpsi).trans
        ((mul_le_mul_of_nonneg_left hPN_up (by norm_num)).trans (by linarith))
    have hp_pos : (0 : ℝ) < (primorialLt (tailP N) : ℝ) :=
      Nat.cast_pos.mpr (Finset.prod_pos fun _ hp ↦ (mem_filter.mp hp).2.pos)
    rw [← Real.exp_log hp_pos]; exact Real.exp_le_exp.mpr hlog_le
  have hrem_term : (primorialLt (tailP N) : ℝ) / (2 * (n : ℝ)) * baseCW hb.W hb.B0 ≤
      123664 * Real.exp (-y) := by
    have hn_eq : (n : ℝ) = Real.exp (2 * y) := by
      rw [show 2 * y = Real.log (n : ℝ) by dsimp only [y]; ring,
        Real.exp_log (by positivity)]
    have hdiv : (primorialLt (tailP N) : ℝ) / (2 * (n : ℝ)) ≤ (1 / 2) * Real.exp (-y) := by
      rw [hn_eq]
      calc (primorialLt (tailP N) : ℝ) / (2 * Real.exp (2 * y))
          ≤ Real.exp y / (2 * Real.exp (2 * y)) :=
            div_le_div_of_nonneg_right hprim (by positivity)
        _ = (1 / 2) * Real.exp (-y) := by
            rw [show -y = y - 2 * y by ring, Real.exp_sub]; field_simp
    have hcw_nn : 0 ≤ baseCW hb.W hb.B0 :=
      sum_nonneg fun j _ ↦ mul_nonneg (by unfold alphaBase; positivity)
        (sum_nonneg fun q _ ↦ mul_nonneg (by positivity) (hb.hW_nn j q))
    calc _ ≤ ((1 / 2) * Real.exp (-y)) * 247328 :=
          mul_le_mul hdiv hb.hCW hcw_nn (by positivity)
      _ = 123664 * Real.exp (-y) := by ring
  -- Lower bound `tailR (N + 1) ≥ (96 / 100) * log (log n)`
  set ll := Real.log (Real.log (n : ℝ))
  have hll_ge : (2072 / 100 : ℝ) < ll := by
    have h1 : Real.log ((10 : ℝ) ^ (9 : ℕ)) ≤ ll :=
      Real.log_le_log (by norm_num) (by linarith)
    rw [Real.log_pow] at h1; push_cast at h1; linarith [log_ten_tight.1]
  have hrN1 : (96 / 100 : ℝ) * ll ≤ tailR (N + 1) := by
    have h1 : y / (1008 / 1000) < Real.exp (tailR (N + 1)) := by linarith
    have h2 : Real.log (y / (1008 / 1000)) < tailR (N + 1) :=
      (Real.log_lt_iff_lt_exp (by positivity)).mpr h1
    have h3 : Real.log (y / (1008 / 1000)) = ll - Real.log (2016 / 1000) := by
      have : y / (1008 / 1000) = Real.log (n : ℝ) / (2016 / 1000) := by dsimp only [y]; ring
      rw [this, Real.log_div (by linarith) (by norm_num)]
    have hl2016 : Real.log (2016 / 1000 : ℝ) < 71 / 100 := by
      rw [show (2016 / 1000 : ℝ) = 2 * (1 + 8 / 1000) by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
      have : Real.log (1 + 8 / 1000 : ℝ) ≤ 8 / 1000 :=
        (Real.log_le_iff_le_exp (by norm_num)).mpr
          (by linarith [Real.add_one_le_exp (8 / 1000 : ℝ)])
      linarith [log_two_tight.2]
    linarith
  have hll_pos : 0 < ll := by linarith
  have hmain_term : (baseLambda4 hb.W hb.B0 - 1) * tailZ N ≤
      (93 / 10000 : ℝ) / ll ^ (13 / 10 : ℝ) := by
    have hZ := tailZ_decay_all N
    have hrat : (tailR1 / tailR (N + 1)) ^ (13 / 10 : ℝ) ≤
        ((209 / 10 : ℝ) ^ (13 / 10 : ℝ)) / ll ^ (13 / 10 : ℝ) := by
      rw [← Real.div_rpow (by norm_num) hll_pos.le]
      refine Real.rpow_le_rpow (div_nonneg (by linarith [hR1.1]) (by linarith)) ?_ (by norm_num)
      calc tailR1 / tailR (N + 1)
          ≤ tailR1 / ((96 / 100) * ll) :=
            div_le_div_of_nonneg_left (by linarith [hR1.1]) (by positivity) hrN1
        _ = (tailR1 / (96 / 100)) / ll := by ring
        _ ≤ (209 / 10) / ll := div_le_div_of_nonneg_right (by linarith [hR1.2]) hll_pos.le
    have h209 : (209 / 10 : ℝ) ^ (13 / 10 : ℝ) ≤ 58 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by norm_num : (13 / 10 : ℝ) ≤ 4 / 3)).trans ?_
      have : (58 : ℝ) = ((58 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [this, show (209 / 10 : ℝ) ^ (4 / 3 : ℝ) = ((209 / 10 : ℝ) ^ (4 : ℕ)) ^ (1 / 3 : ℝ) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have he377 : Real.exp (377 / 1000 : ℝ) ≤ 1457910 / 1000000 := by
      have h := le_expIntHi 377000
      rw [show expIntHi 377000 = 1457910 by decide, hfp,
        show ((377000 : ℤ) : ℝ) / 1000000 = 377 / 1000 by norm_num] at h
      push_cast at h; linarith
    calc (baseLambda4 hb.W hb.B0 - 1) * tailZ N
        ≤ (10890 / 100000000) * ((1457910 / 1000000) * (58 / ll ^ (13 / 10 : ℝ))) :=
          mul_le_mul hb.heps0.2.le
            (hZ.trans (mul_le_mul he377
              (hrat.trans (div_le_div_of_nonneg_right h209 (Real.rpow_nonneg hll_pos.le _)))
              (Real.rpow_nonneg (div_nonneg (by linarith [hR1.1]) (by linarith)) _) (by norm_num)))
            (tailZ_pos N).le (by norm_num)
      _ ≤ (93 / 10000) / ll ^ (13 / 10 : ℝ) := by
          rw [show (10890 / 100000000 : ℝ) * ((1457910 / 1000000) * (58 / ll ^ (13 / 10 : ℝ))) =
            ((10890 / 100000000) * (1457910 / 1000000) * 58) / ll ^ (13 / 10 : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hrem_ll : 123664 * Real.exp (-y) ≤ (7 / 10000 : ℝ) / ll ^ (13 / 10 : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have hll_2y : ll ^ (13 / 10 : ℝ) ≤ 4 * y ^ 2 := by
      have h1 : ll ≤ 2 * y := by
        rw [show 2 * y = Real.log (n : ℝ) by dsimp only [y]; ring]
        exact (Real.log_le_iff_le_exp (by linarith)).mpr
          (by linarith [Real.add_one_le_exp (Real.log (n : ℝ))])
      calc ll ^ (13 / 10 : ℝ) ≤ (2 * y) ^ (13 / 10 : ℝ) :=
            Real.rpow_le_rpow hll_pos.le h1 (by norm_num)
        _ ≤ (2 * y) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = 4 * y ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hey : y ^ 4 / 24 ≤ Real.exp y := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ y by linarith) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      have : 0 ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by positivity
      norm_num at h; linarith
    have hex_inv : Real.exp (-y) ≤ 24 / y ^ 4 := by
      rw [Real.exp_neg, ← one_div]
      exact (one_div_le_one_div_of_le (by positivity) hey).trans_eq (by field_simp)
    calc 123664 * Real.exp (-y) * ll ^ (13 / 10 : ℝ)
        ≤ 123664 * (24 / y ^ 4) * (4 * y ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hex_inv (by norm_num)) hll_2y
            (by positivity) (by positivity)
      _ = (123664 * 24 * 4) / y ^ 2 := by field_simp
      _ ≤ (123664 * 24 * 4) / (507500000 : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            (pow_le_pow_left₀ (by norm_num) hy_ge 2)
      _ ≤ 7 / 10000 := by norm_num
  have hsum : (93 / 10000 : ℝ) / ll ^ (13 / 10 : ℝ) + (7 / 10000) / ll ^ (13 / 10 : ℝ) =
      (1 / 100) / ll ^ (13 / 10 : ℝ) := by ring
  linarith

/-- **Theorem 8.1(3) (Effective quantitative rate, Layer 1, `0 native_decide`)**: assuming
`Cert.allCertsValid = true`, every LCM-free `A ⊆ {1, …, n}` satisfies
`∑ a ∈ A, 1 / a ≤ 1 + (3 / 2) / (log (log n)) ^ (13 / 10)` for all `n ≥ 16`, and
`∑ a ∈ A, 1 / a ≤ 1 + (1 / 100) / (log (log n)) ^ (13 / 10)` for all
`n ≥ ⌈exp 1_015_000_000⌉₊`. -/
theorem erdos_542_effective_of_cert (hcert : Cert.allCertsValid = true) :
    (∀ (n : ℕ), 16 ≤ n → ∀ (A : Finset ℕ), IsLcmFree n A →
      ∑ a ∈ A, (1 : ℝ) / a ≤
        1 + (3 / 2 : ℝ) / (Real.log (Real.log (n : ℝ))) ^ (13 / 10 : ℝ)) ∧
    (∀ (n : ℕ), ⌈Real.exp 1015000000⌉₊ ≤ n → ∀ (A : Finset ℕ), IsLcmFree n A →
      ∑ a ∈ A, (1 : ℝ) / a ≤
        1 + (1 / 100 : ℝ) / (Real.log (Real.log (n : ℝ))) ^ (13 / 10 : ℝ)) := by
  unfold Cert.allCertsValid at hcert
  simp only [Bool.and_eq_true] at hcert
  obtain ⟨⟨hDE, hSM⟩, hBC⟩ := hcert
  have hm := mertens_tiers_and_sieve_of_cert hDE hSM
  obtain ⟨hb⟩ := checkBaseCert_sound hBC
  -- Second conjunct: `n ≥ ⌈exp 1_015_000_000⌉₊`
  have hasym : ∀ (n : ℕ), ⌈Real.exp 1015000000⌉₊ ≤ n → ∀ (A : Finset ℕ), IsLcmFree n A →
      ∑ a ∈ A, (1 : ℝ) / a ≤
        1 + (1 / 100 : ℝ) / (Real.log (Real.log (n : ℝ))) ^ (13 / 10 : ℝ) := by
    intro n hn A hA
    have hexp_le : Real.exp 1015000000 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have h16 : 16 ≤ n := by
      have h16_exp : (16 : ℝ) ≤ Real.exp 1015000000 := by
        linarith [Real.add_one_le_exp (1015000000 : ℝ)]
      exact Nat.cast_le.mp (h16_exp.trans hexp_le)
    have hln : (1015000000 : ℝ) ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp 1015000000]; exact Real.log_le_log (Real.exp_pos _) hexp_le
    exact effective_asymptotic hDE hm hb h16 hln hA
  refine ⟨?_, hasym⟩
  -- Helper: `L = 0` dual bound `∑_{a ∈ A} 1/a ≤ 1 + 12/100 + 13 / (2 n)` for all `n ≥ 1`
  have hL0 : ∀ {n : ℕ}, 1 ≤ n → ∀ {A : Finset ℕ}, IsLcmFree n A →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + 12 / 100 + 13 / (2 * (n : ℝ)) := by
    intro n hn A hA
    have hd := divisibility_chain_dual (L := 0) (piC := fun _ ↦ 1) rfl le_rfl
      (fun _ h ↦ by omega) (B₀ := hb.B0) hb.W
      (fun j _ q ↦ hb.hW_nn j q) (fun j _ q hq ↦ hb.hW_supp j q hq)
      (fun k hk b hbb ↦ by
        have hk0 : k = 0 := by omega
        subst hk0; simpa only [baseDualA, Nat.zero_min] using hb.hfeas 0 (by decide) b hbb)
      hn hA
    have ha0 : chainAlpha 0 (fun _ ↦ 1) 0 = 1 := by
      unfold chainAlpha
      have h0 : chainBeta 0 (fun _ ↦ 1) 1 = 0 :=
        Nat.eq_zero_of_le_zero ((chainBeta_spec (L := 0) (piC := fun _ ↦ 1) rfl
          (fun _ h ↦ by omega) 1).1)
      have hcard : ((Icc 1 1).filter fun r ↦ chainBeta 0 (fun _ ↦ 1) r = 0).card = 1 := by
        rw [show Icc 1 1 = {1} by decide, filter_singleton, if_pos h0]; rfl
      rw [hcard]; norm_num
    simp only [show Icc 0 0 = {0} by decide, sum_singleton, ha0, one_mul, Nat.cast_one] at hd
    have hn_pos : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
    have hmul : (1 / (2 * (n : ℝ))) * ∑ q ∈ Icc 2 hb.B0, ((q : ℝ) + 1) * hb.W 0 q ≤
        13 / (2 * (n : ℝ)) :=
      (mul_le_mul_of_nonneg_left hb.hk0.2.le hn_pos.le).trans_eq (by ring)
    linarith [hb.hk0.1]
  -- Helper: `(ll) ^ (13 / 10) ≤ c * r` whenever `0 < ll ≤ c`, `1 ≤ c`, `c ≤ r ^ 2`
  have hrpow32 {ll c r : ℝ} (h0 : 0 < ll) (hlc : ll ≤ c) (hc1 : 1 ≤ c) (hr0 : 0 ≤ r)
      (hcr : c ≤ r ^ 2) : ll ^ (13 / 10 : ℝ) ≤ c * r := by
    calc ll ^ (13 / 10 : ℝ) ≤ c ^ (13 / 10 : ℝ) := Real.rpow_le_rpow h0.le hlc (by norm_num)
      _ ≤ c ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      _ = c * Real.sqrt c := by
          rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
            Real.rpow_add (by linarith), Real.rpow_one]
      _ ≤ c * r := mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff).mpr ⟨hr0, hcr⟩) (by linarith)
  intro n hn A hA
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by
    refine Real.log_pos ?_
    have h1 : Real.log (16 : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow] at h1
    push_cast at h1; linarith [log_two_tight.1]
  by_cases hln_big : (1015000000 : ℝ) ≤ Real.log (n : ℝ)
  · refine (effective_asymptotic hDE hm hb hn hln_big hA).trans ?_
    exact add_le_add_right (div_le_div_of_nonneg_right (by norm_num) (by positivity)) 1
  · by_cases hn200 : n < 200
    · -- Finite Case 1: `16 ≤ n < 200`
      have h1 := hL0 (by omega) hA
      have h2 : (13 : ℝ) / (2 * (n : ℝ)) ≤ 13 / 32 := by
        have hn_r : (16 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have hll_hi : Real.log (Real.log (n : ℝ)) ≤ 172 / 100 := by
        have hln : Real.log (n : ℝ) ≤ 53 / 10 := by
          refine (Real.log_le_log (by positivity)
            (show (n : ℝ) ≤ 200 by exact_mod_cast hn200.le)).trans ?_
          rw [show (200 : ℝ) = 2 * (10 : ℝ) ^ (2 : ℕ) by norm_num,
            Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
          push_cast; linarith [log_two_tight.2, log_ten_tight.2]
        refine (Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
          hln).trans ?_
        rw [show (53 / 10 : ℝ) = 4 * (1 + 325 / 1000) by norm_num,
          Real.log_mul (by norm_num) (by norm_num)]
        have : Real.log (1 + 325 / 1000 : ℝ) ≤ 325 / 1000 :=
          (Real.log_le_iff_le_exp (by norm_num)).mpr
            (by linarith [Real.add_one_le_exp (325 / 1000 : ℝ)])
        linarith [log_four_bounds.2]
      have hrp := hrpow32 hll_pos hll_hi (by norm_num) (r := 132 / 100) (by norm_num) (by norm_num)
      have hrate : (12 / 100 : ℝ) + 13 / 32 ≤
          (3 / 2) / (Real.log (Real.log (n : ℝ))) ^ (13 / 10 : ℝ) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith
    · by_cases hn10 : n < 10000000000
      · -- Finite Case 2: `200 ≤ n < 10^10`
        have h1 := hL0 (by omega) hA
        have h2 : (13 : ℝ) / (2 * (n : ℝ)) ≤ 13 / 400 := by
          have h200 : 200 ≤ n := by omega
          have hn_r : (200 : ℝ) ≤ (n : ℝ) := by
            simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ).mpr h200)
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        have hll_hi : Real.log (Real.log (n : ℝ)) ≤ 159 / 50 := by
          have hln : Real.log (n : ℝ) ≤ 24 := by
            have hn_hi : (n : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ) :=
              (Nat.cast_le.mpr hn10.le).trans_eq (by norm_num)
            refine (Real.log_le_log (by positivity) hn_hi).trans ?_
            rw [Real.log_pow]; push_cast; linarith [log_ten_tight.2]
          refine (Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
            hln).trans ?_
          rw [show (24 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * 3 by norm_num,
            Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
          push_cast; linarith [log_two_tight.2, log_three_tight.2]
        have hrp := hrpow32 hll_pos hll_hi (by norm_num) (r := 9 / 5) (by norm_num) (by norm_num)
        have hrate : (12 / 100 : ℝ) + 13 / 400 ≤
            (3 / 2) / (Real.log (Real.log (n : ℝ))) ^ (13 / 10 : ℝ) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
        linarith
      · -- Finite Case 3: `10^10 ≤ n` and `log n < 1_015_000_000` (mod-210 base dual `L = 4`)
        have hdvd4 : ∀ k < 4, Cert.basePi k ∣ Cert.basePi (k + 1) := fun k hk ↦ by
          have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> decide
        have hbeta_eq : ∀ u : ℕ, chainBeta 4 Cert.basePi u = Cert.beta4 u := fun u ↦ by
          obtain ⟨hle, hsp⟩ := chainBeta_spec (L := 4) (piC := Cert.basePi) rfl hdvd4 u
          unfold Cert.beta4
          by_cases c4 : Nat.gcd u 210 == 1
          · rw [if_pos c4]; have := (hsp 4 le_rfl).mpr (beq_iff_eq.mp c4); omega
          · have n4 : ¬ 4 ≤ chainBeta 4 Cert.basePi u :=
              fun h ↦ c4 (beq_iff_eq.mpr ((hsp 4 le_rfl).mp h))
            rw [if_neg c4]
            by_cases c3 : Nat.gcd u 30 == 1
            · rw [if_pos c3]; have := (hsp 3 (by decide)).mpr (beq_iff_eq.mp c3); omega
            · have n3 : ¬ 3 ≤ chainBeta 4 Cert.basePi u :=
                fun h ↦ c3 (beq_iff_eq.mpr ((hsp 3 (by decide)).mp h))
              rw [if_neg c3]
              by_cases c2 : Nat.gcd u 6 == 1
              · rw [if_pos c2]; have := (hsp 2 (by decide)).mpr (beq_iff_eq.mp c2); omega
              · have n2 : ¬ 2 ≤ chainBeta 4 Cert.basePi u :=
                  fun h ↦ c2 (beq_iff_eq.mpr ((hsp 2 (by decide)).mp h))
                rw [if_neg c2]
                by_cases c1 : Nat.gcd u 2 == 1
                · rw [if_pos c1]; have := (hsp 1 (by decide)).mpr (beq_iff_eq.mp c1); omega
                · have n1 : ¬ 1 ≤ chainBeta 4 Cert.basePi u :=
                    fun h ↦ c1 (beq_iff_eq.mpr ((hsp 1 (by decide)).mp h))
                  rw [if_neg c1]; omega
        have hcnt (j a b : ℕ)
            (ha : ((List.range 105).countP fun k ↦ Cert.beta4 (k + 1) == j) = a)
            (hb : ((List.range 105).countP
              ((fun k ↦ Cert.beta4 (k + 1) == j) ∘ (105 + ·))) = b) :
            ((Icc 1 210).filter fun r ↦ chainBeta 4 Cert.basePi r = j).card = a + b := by
          have hf : ((Icc 1 210).filter fun r ↦ chainBeta 4 Cert.basePi r = j) =
              ((Icc 1 210).filter fun r ↦ (Cert.beta4 r == j) = true) :=
            filter_congr fun r _ ↦ by rw [hbeta_eq, beq_iff_eq]
          rw [hf, card_Icc_filter_eq_countP, show (210 : ℕ) = 105 + 105 by rfl,
            List.range_add, List.countP_append, List.countP_map, ha, hb]
        have halpha_eq : ∀ j ∈ range 5, chainAlpha 4 Cert.basePi j = alphaBase j := by
          intro j hj
          unfold chainAlpha alphaBase
          have hpi4 : Cert.basePi 4 = 210 := rfl
          rw [hpi4]
          have hj5 : j < 5 := mem_range.mp hj
          have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl
          · rw [hcnt 0 52 53 (by decide) (by decide)]; unfold Cert.alphaBaseNum; norm_num
          · rw [hcnt 1 18 17 (by decide) (by decide)]; unfold Cert.alphaBaseNum; norm_num
          · rw [hcnt 2 7 7 (by decide) (by decide)]; unfold Cert.alphaBaseNum; norm_num
          · rw [hcnt 3 4 4 (by decide) (by decide)]; unfold Cert.alphaBaseNum; norm_num
          · rw [hcnt 4 24 24 (by decide) (by decide)]; unfold Cert.alphaBaseNum; norm_num
        have hd := divisibility_chain_dual (L := 4) (piC := Cert.basePi) rfl (by decide) hdvd4
          (B₀ := hb.B0) hb.W (fun j _ q ↦ hb.hW_nn j q) (fun j _ q hq ↦ hb.hW_supp j q hq)
          (fun k hk b hbb ↦ by
            simpa only [baseDualA, hbeta_eq] using hb.hfeas k (by omega) b hbb)
          (by omega) hA
        have hIcc5 : Icc 0 4 = range 5 := by decide
        have hlam_rw : ∑ j ∈ Icc 0 4, chainAlpha 4 Cert.basePi j *
            ∑ q ∈ Icc 2 hb.B0, hb.W j q * Real.log (((q : ℝ) + 1) / (q : ℝ)) =
            baseLambda4 hb.W hb.B0 := by
          rw [hIcc5]; unfold baseLambda4
          exact sum_congr rfl fun j hj ↦ by rw [halpha_eq j hj]
        have hcw_rw : ∑ j ∈ Icc 0 4, chainAlpha 4 Cert.basePi j *
            ∑ q ∈ Icc 2 hb.B0, ((q : ℝ) + 1) * hb.W j q = baseCW hb.W hb.B0 := by
          rw [hIcc5]; unfold baseCW
          exact sum_congr rfl fun j hj ↦ by rw [halpha_eq j hj]
        rw [hlam_rw, hcw_rw, show (Cert.basePi 4 : ℝ) = 210 by rfl] at hd
        have hcw_nn : 0 ≤ baseCW hb.W hb.B0 :=
          sum_nonneg fun j _ ↦ mul_nonneg (by unfold alphaBase; positivity)
            (sum_nonneg fun q _ ↦ mul_nonneg (by positivity) (hb.hW_nn j q))
        have hrem4 : (210 : ℝ) / (2 * (n : ℝ)) * baseCW hb.W hb.B0 ≤
            (105 * 247328 : ℝ) / 10000000000 := by
          have hn_ge : (10000000000 : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (show 10000000000 ≤ n by omega)
          calc (210 : ℝ) / (2 * (n : ℝ)) * baseCW hb.W hb.B0
              ≤ (105 / 10000000000) * 247328 :=
                mul_le_mul (by rw [show (210 : ℝ) / (2 * (n : ℝ)) = 105 / (n : ℝ) by ring]
                               exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn_ge)
                  hb.hCW hcw_nn (by norm_num)
            _ = _ := by ring
        have hll_hi : Real.log (Real.log (n : ℝ)) ≤ 21 := by
          refine (Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
            (by linarith : Real.log (n : ℝ) ≤ 1015000000)).trans ?_
          rw [show (1015000000 : ℝ) = (10 : ℝ) ^ (9 : ℕ) * (1 + 15 / 1000) by norm_num,
            Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
          have : Real.log (1 + 15 / 1000 : ℝ) ≤ 15 / 1000 :=
            (Real.log_le_iff_le_exp (by norm_num)).mpr
              (by linarith [Real.add_one_le_exp (15 / 1000 : ℝ)])
          push_cast; linarith [log_ten_tight.2]
        have hrp := hrpow32 hll_pos hll_hi (by norm_num) (r := 5) (by norm_num) (by norm_num)
        have hrate : (10890 / 100000000 : ℝ) + (105 * 247328) / 10000000000 ≤
            (3 / 2) / (Real.log (Real.log (n : ℝ))) ^ (13 / 10 : ℝ) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
        linarith [hb.heps0.2]

/-- **Theorem 8.1(4) (Layer-1 proof of `Erdos542.erdos_542.variants.one_add_little_o`,
`0 native_decide`)**: assuming `Cert.allCertsValid = true`, every LCM-free `A ⊆ {1, …, n}` has
reciprocal sum `∑ a ∈ A, 1 / a ≤ 1 + o(1)` as `n → ∞`. -/
theorem erdos_542_one_add_little_o_of_cert (hcert : Cert.allCertsValid = true) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
      ∀ (n : ℕ) (A : Finset ℕ), IsLcmFree n A → ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o n := by
  have heff := (erdos_542_effective_of_cert hcert).1
  let o : ℕ → ℝ := fun n ↦
    if n = 0 then 0
    else if n < 16 then ∑ a ∈ Icc 1 n, (1 : ℝ) / (a : ℝ)
    else (3 / 2 : ℝ) / (Real.log (Real.log (n : ℝ))) ^ (13 / 10 : ℝ)
  refine ⟨o, ?_, ?_⟩
  · have hll : Tendsto (fun n : ℕ ↦ (Real.log (Real.log (n : ℝ))) ^ (13 / 10 : ℝ))
        atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 13 / 10)).comp
        ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop)
    have hlim : Tendsto
        (fun n : ℕ ↦ (3 / 2 : ℝ) / (Real.log (Real.log (n : ℝ))) ^ (13 / 10 : ℝ))
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hll
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 16] with n hn
    simp only [o, show n ≠ 0 by omega, show ¬ n < 16 by omega, ↓reduceIte]
  · intro n A hA
    by_cases hn0 : n = 0
    · subst hn0
      have hA0 : A = ∅ := subset_empty.mp (hA.1.trans (by decide))
      simp [hA0, o]
    · by_cases hn16 : n < 16
      · have hle : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ ∑ a ∈ Icc 1 n, (1 : ℝ) / (a : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hA.1 fun _ _ _ ↦ by positivity
        simp only [o, hn0, hn16, ↓reduceIte]; linarith
      · simp only [o, hn0, hn16, ↓reduceIte]
        exact heff n (by omega) A hA

end Erdos542

end
