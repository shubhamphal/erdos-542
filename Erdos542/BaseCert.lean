module

public import Erdos542.Dual

@[expose] public section

/-!
# Erdős Problem 542 — Section 7: Mod-210 Base Certificate Soundness (Layer 1, `0 native_decide`)

This module proves:
* **Lemma 7.1** (`mod210_level_harmonic` and `mod210_single_abel`): explicit mod-210 level harmonic
  remainders `K_{k, j}` and truncated Abel summation for all 15 pairs `0 ≤ j ≤ k ≤ 4`;
* **Proposition 7.2** (`checkBaseCert_sound`): pure Layer-1 soundness of `Cert.checkBaseCert = true`
  constructing `B₀ : ℕ` (`7 ≤ B₀`) and `W : ℕ → ℕ → ℝ` certifying universal dual feasibility on all
  `k ∈ {0, …, 4}` and all `b ≥ 2`, six-bin headroom `c₄ = 31 / 2048`, exact objective enclosure
  `10889 / 10^8 < Λ₄ - 1 < 10890 / 10^8`, `C_W ≤ 247328`, `|A₄^base(b) - Λ₄| ≤ 52862 / b` for
  `b ≥ 2 P₁`, and the `k = 0` explicit-rate bounds (`< 112 / 100` and `< 13`).

Contains **zero** `sorry`, **zero** `native_decide`, and **zero** custom axioms.
-/

namespace Erdos542

open Finset

/-! ### Lemma 7.1: Mod-210 Level Harmonic Remainder and Truncated Abel Summation -/

private lemma abs_log_one_sub_add_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 - t) + t| ≤ t ^ 2 / (2 * (1 - |t|)) := by
  have hlt : |t| < 1 := by linarith
  have h1 : HasSum (fun n : ℕ ↦ t ^ (n + 1) / ((n : ℝ) + 1)) (-Real.log (1 - t)) := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.hasSum_pow_div_log_of_abs_lt_one hlt
  have h2 : HasSum (fun k : ℕ ↦ t ^ (k + 2) / ((k : ℝ) + 2)) (-Real.log (1 - t) - t) := by
    have hs := (hasSum_nat_add_iff' 1).mpr h1
    simp only [range_one, sum_singleton, zero_add, pow_one, Nat.cast_zero, div_one] at hs
    refine hs.congr_fun fun k ↦ ?_
    rw [show k + 1 + 1 = k + 2 by omega]; push_cast; congr 1; ring
  have hgeom : HasSum (fun k : ℕ ↦ (|t| ^ 2 / 2) * |t| ^ k) (t ^ 2 / (2 * (1 - |t|))) := by
    have hg := (hasSum_geometric_of_lt_one (abs_nonneg t) hlt).mul_left (|t| ^ 2 / 2)
    rwa [show |t| ^ 2 / 2 * (1 - |t|)⁻¹ = t ^ 2 / (2 * (1 - |t|)) by rw [sq_abs]; field_simp] at hg
  have hdom (k : ℕ) : ‖t ^ (k + 2) / ((k : ℝ) + 2)‖ ≤ (|t| ^ 2 / 2) * |t| ^ k := by
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2),
      show k + 2 = 2 + k by omega, pow_add, div_eq_mul_inv, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg t) k)
    rw [← div_eq_mul_inv]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact div_le_div_of_nonneg_left (sq_nonneg |t|) (by norm_num) (by linarith)
  have hnorm : Summable (fun k : ℕ ↦ ‖t ^ (k + 2) / ((k : ℝ) + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hgeom.summable
  have htsum : ‖-Real.log (1 - t) - t‖ ≤ t ^ 2 / (2 * (1 - |t|)) := by
    rw [← h2.tsum_eq, ← hgeom.tsum_eq]
    exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hdom hgeom.summable)
  rw [Real.norm_eq_abs, show -Real.log (1 - t) - t = -(Real.log (1 - t) + t) by ring,
    abs_neg] at htsum
  exact htsum

private lemma harmonic_real_sawtooth {y : ℝ} (hy : 5 ≤ y) :
    |(∑ m ∈ Icc 1 ⌊y⌋₊, (1 : ℝ) / (m : ℝ)) -
      (Real.log y + Real.eulerMascheroniConstant - ((y - (⌊y⌋₊ : ℝ)) - 1 / 2) / y)| ≤
      (y / (24 * (y - 1) ^ 2) + 1 / (4 * (2 * y - 1))) / y := by
  set N := ⌊y⌋₊
  have hy_pos : 0 < y := by linarith
  have hN5 : 5 ≤ N := Nat.le_floor (by exact_mod_cast hy)
  have hN1 : 1 ≤ N := by omega
  have hN_le : (N : ℝ) ≤ y := Nat.floor_le hy_pos.le
  have hN_gt : y - 1 < (N : ℝ) := by linarith [Nat.lt_floor_add_one y]
  have hsum_eq : ∑ m ∈ Icc 1 N, (1 : ℝ) / (m : ℝ) = (harmonic N : ℝ) := by
    unfold harmonic; rw [Rat.cast_sum]; symm
    refine sum_nbij (fun i : ℕ ↦ i + 1)
      (fun i hi ↦ mem_Icc.mpr ⟨by omega, by have := mem_range.mp (mem_coe.mp hi); omega⟩)
      (fun a _ b _ (h : a + 1 = b + 1) ↦ by omega)
      (fun q hq ↦ ⟨q - 1,
        mem_coe.mpr (mem_range.mpr (by have := mem_Icc.mp (mem_coe.mp hq); omega)),
        by dsimp only; have := (mem_Icc.mp (mem_coe.mp hq)).1; omega⟩)
      (fun i _ ↦ by push_cast; rw [one_div])
  rw [hsum_eq]
  obtain ⟨hlo, hhi⟩ := harmonic_eulerMascheroni_bounds hN1
  have herr1 : |(harmonic N : ℝ) - (Real.log ((N : ℝ) + 1 / 2) + Real.eulerMascheroniConstant)| ≤
      (y / (24 * (y - 1) ^ 2)) / y := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlo0 : (0 : ℝ) < 1 / (12 * (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1)) := by positivity
    have hhi_le : 1 / (24 * (N : ℝ) * ((N : ℝ) + 1)) ≤ 1 / (24 * (N : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hnn24 : (0 : ℝ) ≤ 1 / (24 * (N : ℝ) ^ 2) := by positivity
    have h1 : |(harmonic N : ℝ) - (Real.log ((N : ℝ) + 1 / 2) + Real.eulerMascheroniConstant)| ≤
        1 / (24 * (N : ℝ) ^ 2) := abs_le.mpr ⟨by linarith, by linarith⟩
    have hym1 : 0 < y - 1 := by linarith
    have h2 : 1 / (24 * (N : ℝ) ^ 2) ≤ 1 / (24 * (y - 1) ^ 2) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hN_gt.le) (by norm_num))
    have h3 : (y / (24 * (y - 1) ^ 2)) / y = 1 / (24 * (y - 1) ^ 2) := by field_simp
    rw [h3]; exact h1.trans h2
  set t : ℝ := ((y - (N : ℝ)) - 1 / 2) / y
  have ht_abs : |t| ≤ 1 / (2 * y) := by
    rw [abs_div, abs_of_pos hy_pos, show (1 : ℝ) / (2 * y) = (1 / 2) / y by ring]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hy_pos.le
  have ht_half : |t| ≤ 1 / 2 := ht_abs.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hlog_eq : Real.log ((N : ℝ) + 1 / 2) = Real.log y + Real.log (1 - t) := by
    have hmul : (N : ℝ) + 1 / 2 = y * (1 - t) := by dsimp only [t]; field_simp; ring
    rw [hmul, Real.log_mul hy_pos.ne' (by linarith [(abs_le.mp ht_half).2])]
  have herr2 : |Real.log (1 - t) + t| ≤ (1 / (4 * (2 * y - 1))) / y := by
    refine (abs_log_one_sub_add_le ht_half).trans ?_
    have hsq : t ^ 2 ≤ (1 / (2 * y)) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg t]) ht_abs
    have hden : 2 * (1 - 1 / (2 * y)) ≤ 2 * (1 - |t|) := by linarith
    have hden_pos : 0 < 2 * (1 - 1 / (2 * y)) := by
      have : 1 / (2 * y) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    calc
      t ^ 2 / (2 * (1 - |t|))
        ≤ (1 / (2 * y)) ^ 2 / (2 * (1 - 1 / (2 * y))) :=
          div_le_div₀ (by positivity) hsq hden_pos hden
      _ = (1 / (4 * (2 * y - 1))) / y := by
          have : 2 * y - 1 ≠ 0 := by linarith
          field_simp; ring
  have hsplit : (harmonic N : ℝ) - (Real.log y + Real.eulerMascheroniConstant - t) =
      ((harmonic N : ℝ) - (Real.log ((N : ℝ) + 1 / 2) + Real.eulerMascheroniConstant)) +
        (Real.log (1 - t) + t) := by rw [hlog_eq]; ring
  rw [hsplit, add_div]
  exact (abs_add_le _ _).trans (add_le_add herr1 herr2)

private lemma gTilde_anti {y₁ y₂ : ℝ} (h1 : 2 ≤ y₁) (h12 : y₁ ≤ y₂) :
    y₂ / (24 * (y₂ - 1) ^ 2) + 1 / (4 * (2 * y₂ - 1)) ≤
      y₁ / (24 * (y₁ - 1) ^ 2) + 1 / (4 * (2 * y₁ - 1)) := by
  refine add_le_add ?_ (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hy1 : 0 < y₁ - 1 := by linarith
  have hy2 : 0 < y₂ - 1 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod : 0 ≤ (y₂ - y₁) * (y₁ * y₂ - 1) := mul_nonneg (by linarith) (by nlinarith)
  linarith

private def basePrime4 : Nat → Nat
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | _ => 7

private def sqfreeDivs : Nat → List (Nat × Int)
  | 0 => [(1, 1)]
  | k + 1 =>
    let L := sqfreeDivs k
    L ++ L.map fun dm => (dm.1 * basePrime4 k, -dm.2)

private def mobiusDivs (k j : Nat) : List (Nat × Int) :=
  if j = k then sqfreeDivs k
  else (sqfreeDivs j).map fun dm => (dm.1 * basePrime4 j, dm.2)

private def err10kTerm (X a : Nat) : Nat :=
  Cert.ceilDiv (10000 * a * X) (24 * (X - a) ^ 2) +
    Cert.ceilDiv (10000 * a) (4 * (2 * X - a))

private def sawD0 (md : List (Nat × Int)) (r : Nat) : Int :=
  (md.map fun dm => (-dm.2) * ((((210 / dm.1) * (r % dm.1) : Nat) : Int) - 105)).sum

private def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allBelow n p

private lemma allBelow_iff (n : ℕ) (p : ℕ → Bool) :
    allBelow n p = true ↔ ∀ m < n, p m = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    refine ⟨fun ⟨hn, hlt⟩ m hm ↦ ?_,
      fun h ↦ ⟨h n (Nat.lt_succ_self n), fun m hm ↦ h m (by omega)⟩⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | h
    · exact hn
    · exact hlt m h

private def allBelowP (P : Nat) (p : Nat → Bool) : Bool :=
  if P = 210 then allBelow 70 fun r => p r && p (r + 70) && p (r + 140)
  else allBelow P p

private lemma allBelowP_iff (P : ℕ) (p : ℕ → Bool) :
    allBelowP P p = true ↔ ∀ m < P, p m = true := by
  unfold allBelowP
  split_ifs with h
  · subst h
    simp only [allBelow_iff, Bool.and_eq_true]
    refine ⟨fun h m hm ↦ ?_, fun h r hr ↦ ⟨⟨h r (by omega), h (r + 70) (by omega)⟩,
      h (r + 140) (by omega)⟩⟩
    by_cases h1 : m < 70
    · exact (h m h1).1.1
    · by_cases h2 : m < 140
      · have := (h (m - 70) (by omega)).1.2
        rwa [show m - 70 + 70 = m by omega] at this
      · have := (h (m - 140) (by omega)).2
        rwa [show m - 140 + 140 = m by omega] at this
  · exact allBelow_iff P p

private def checkLemma71Pair (k j : Nat) : Bool :=
  let md := mobiusDivs k j
  let P := Cert.basePi k
  let X := Cert.xThr k
  let akj := Cert.alphaKJNum k j
  let okDivs := md.all fun dm =>
    decide (1 ≤ dm.1 ∧ dm.1 ∣ P ∧ 5 * dm.1 ≤ X ∧ (dm.2 = 1 ∨ dm.2 = -1))
  let okInd := allBelowP P fun m =>
    decide ((if min k (Cert.beta4 m) = j then (1 : Int) else 0) =
      (md.map fun dm => if dm.1 ∣ m then dm.2 else 0).sum)
  let okAlpha := decide ((md.map fun dm => dm.2 * ((210 / dm.1 : Nat) : Int)).sum = (akj : Int))
  let err10k := (md.map fun dm => err10kTerm X dm.1).sum
  let okRem := allBelowP P fun r =>
    let d0 := sawD0 md r
    let ms := Nat.max d0.natAbs (d0 - (akj : Int)).natAbs
    decide (ms * 10000 + err10k * 210 < Cert.kRemNum k j * 500 * 210)
  okDivs && okInd && okAlpha && okRem

private lemma checkLemma71Pair_true {k j : ℕ} (hk : k < 5) (hjk : j ≤ k) :
    checkLemma71Pair k j = true := by
  have hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk5 with rfl | rfl | rfl | rfl | rfl
  · have : j = 0 := by omega
    subst this; decide
  · have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> decide
  · have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

private lemma gcd_mod_of_dvd (m d P : ℕ) (hd : d ∣ P) :
    Nat.gcd (m % P) d = Nat.gcd m d := by
  rw [Nat.gcd_comm (m % P) d, Nat.gcd_rec, Nat.mod_mod_of_dvd m hd, ← Nat.gcd_rec, Nat.gcd_comm]

private lemma min_beta4_mod {k : ℕ} (hk : k < 5) (m : ℕ) :
    min k (Cert.beta4 m) = min k (Cert.beta4 (m % Cert.basePi k)) := by
  have hg (x a b : ℕ) (hab : a ∣ b) (h : (Nat.gcd x b == 1) = true) : (Nat.gcd x a == 1) = true :=
    beq_iff_eq.mpr (Nat.dvd_one.mp
      ((beq_iff_eq.mp h) ▸ Nat.dvd_gcd (Nat.gcd_dvd_left x a) ((Nat.gcd_dvd_right x a).trans hab)))
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl
  · simp
  · have hf (x : ℕ) : min 1 (Cert.beta4 x) = if Nat.gcd x 2 == 1 then 1 else 0 := by
      unfold Cert.beta4
      by_cases h1 : (x.gcd 210 == 1) = true; · simp [h1, hg x 2 210 (by decide) h1]
      by_cases h2 : (x.gcd 30 == 1) = true; · simp [h1, h2, hg x 2 30 (by decide) h2]
      by_cases h3 : (x.gcd 6 == 1) = true; · simp [h1, h2, h3, hg x 2 6 (by decide) h3]
      by_cases h4 : (x.gcd 2 == 1) = true <;> simp [h1, h2, h3, h4]
    rw [hf, hf, Cert.basePi, gcd_mod_of_dvd m 2 2 dvd_rfl]
  · have hf (x : ℕ) : min 2 (Cert.beta4 x) =
        if Nat.gcd x 6 == 1 then 2 else if Nat.gcd x 2 == 1 then 1 else 0 := by
      unfold Cert.beta4
      by_cases h1 : (x.gcd 210 == 1) = true; · simp [h1, hg x 6 210 (by decide) h1]
      by_cases h2 : (x.gcd 30 == 1) = true; · simp [h1, h2, hg x 6 30 (by decide) h2]
      by_cases h3 : (x.gcd 6 == 1) = true; · simp [h1, h2, h3]
      by_cases h4 : (x.gcd 2 == 1) = true <;> simp [h1, h2, h3, h4]
    rw [hf, hf, Cert.basePi, gcd_mod_of_dvd m 6 6 dvd_rfl, gcd_mod_of_dvd m 2 6 (by decide)]
  · have hf (x : ℕ) : min 3 (Cert.beta4 x) =
        if Nat.gcd x 30 == 1 then 3 else if Nat.gcd x 6 == 1 then 2
        else if Nat.gcd x 2 == 1 then 1 else 0 := by
      unfold Cert.beta4
      by_cases h1 : (x.gcd 210 == 1) = true; · simp [h1, hg x 30 210 (by decide) h1]
      by_cases h2 : (x.gcd 30 == 1) = true; · simp [h1, h2]
      by_cases h3 : (x.gcd 6 == 1) = true; · simp [h1, h2, h3]
      by_cases h4 : (x.gcd 2 == 1) = true <;> simp [h1, h2, h3, h4]
    rw [hf, hf, Cert.basePi, gcd_mod_of_dvd m 30 30 dvd_rfl, gcd_mod_of_dvd m 6 30 (by decide),
      gcd_mod_of_dvd m 2 30 (by decide)]
  · simp only [Cert.basePi, Cert.beta4,
      gcd_mod_of_dvd m 210 210 dvd_rfl, gcd_mod_of_dvd m 30 210 (by decide),
      gcd_mod_of_dvd m 6 210 (by decide), gcd_mod_of_dvd m 2 210 (by decide)]

private lemma beta4_add_mul_210 (base r : ℕ) (hb : 210 ∣ base) :
    Cert.beta4 (base + r) = Cert.beta4 r := by
  obtain ⟨t, rfl⟩ := hb
  have h1 := min_beta4_mod (k := 4) (by decide) (210 * t + r)
  have h2 := min_beta4_mod (k := 4) (by decide) r
  have hle (x : ℕ) : min 4 (Cert.beta4 x) = Cert.beta4 x := by
    unfold Cert.beta4; split_ifs <;> decide
  simp only [hle, Cert.basePi, Nat.mul_add_mod_self_left] at h1 h2
  exact h1.trans h2.symm

private lemma floor_div_nat_eq {x : ℝ} (hx : 0 ≤ x) {a : ℕ} (ha : 1 ≤ a) :
    ⌊x / (a : ℝ)⌋₊ = ⌊x⌋₊ / a := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  refine le_antisymm ?_ ?_
  · refine Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).mpr ?_)
    rw [div_lt_iff₀ ha_pos]
    have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ / a + 1) * a := by
      have := Nat.div_add_mod ⌊x⌋₊ a
      have := Nat.mod_lt ⌊x⌋₊ (by omega : 0 < a)
      linarith
    have h2' : (⌊x⌋₊ : ℝ) + 1 ≤ (((⌊x⌋₊ / a : ℕ) : ℝ) + 1) * (a : ℝ) := by exact_mod_cast h2
    push_cast; linarith
  · refine (Nat.le_floor_iff (by positivity)).mpr ((le_div_iff₀ ha_pos).mpr ?_)
    have h1 : (⌊x⌋₊ / a) * a ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ a
    exact (show ((⌊x⌋₊ / a : ℕ) : ℝ) * (a : ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast h1).trans
      (Nat.floor_le hx)

private lemma list_sum_map_add {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map fun x ↦ f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_sub {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map fun x ↦ f x - g x).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_mul_right {α : Type*} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map fun x ↦ f x * c).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_abs_sum_map_le {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ x ∈ L, |f x| ≤ g x) :
    |(L.map f).sum| ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (h a List.mem_cons_self)
      (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)))

private lemma list_sum_finset_comm {α β : Type*} (L : List α) (s : Finset β) (f : α → β → ℝ) :
    ∑ b ∈ s, (L.map fun a ↦ f a b).sum = (L.map fun a ↦ ∑ b ∈ s, f a b).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

/-- **Lemma 7.1(1) (Mod-210 level harmonic remainder)** for all 15 pairs `0 ≤ j ≤ k ≤ 4`. -/
lemma mod210_level_harmonic {k j : ℕ} (hk : k < 5) (hjk : j ≤ k) :
    ∃ c : ℝ, ∀ {x : ℝ}, (Cert.xThr k : ℝ) ≤ x →
      |(∑ m ∈ (Icc 1 ⌊x⌋₊).filter (fun m ↦ min k (Cert.beta4 m) = j), (1 : ℝ) / (m : ℝ)) -
        (((Cert.alphaKJNum k j : ℝ) / 210) * Real.log x + c)| ≤
        ((Cert.kRemNum k j : ℝ) / 20) / x := by
  have hpair : checkLemma71Pair k j = true := checkLemma71Pair_true hk hjk
  unfold checkLemma71Pair at hpair
  simp only [Bool.and_eq_true, List.all_eq_true, allBelowP_iff, decide_eq_true_eq] at hpair
  obtain ⟨⟨⟨hokDivs, hokInd⟩, hokAlpha⟩, hokRem⟩ := hpair
  set md := mobiusDivs k j
  set P := Cert.basePi k
  set X := Cert.xThr k
  set akj := Cert.alphaKJNum k j
  have hP_pos : 0 < P := by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  have hP_dvd210 : P ∣ 210 := by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  have halpha_real : (md.map fun dm ↦ (dm.2 : ℝ) / (dm.1 : ℝ)).sum = (akj : ℝ) / 210 := by
    have hcast : (((md.map fun dm ↦ dm.2 * ((210 / dm.1 : ℕ) : ℤ)).sum : ℤ) : ℝ) = (akj : ℝ) := by
      exact_mod_cast hokAlpha
    rw [Int.cast_list_sum, List.map_map] at hcast
    have heq : (md.map ((fun z : ℤ ↦ (z : ℝ)) ∘ fun dm : ℕ × ℤ ↦
          dm.2 * ((210 / dm.1 : ℕ) : ℤ))).sum =
        (md.map fun dm ↦ ((dm.2 : ℝ) / (dm.1 : ℝ)) * 210).sum := by
      congr 1; refine List.map_congr_left fun dm hdm ↦ ?_
      obtain ⟨ha1, haP, _, _⟩ := hokDivs dm hdm
      have ha210 : dm.1 ∣ 210 := haP.trans hP_dvd210
      have hmul : ((210 / dm.1 : ℕ) : ℝ) * (dm.1 : ℝ) = 210 := by
        exact_mod_cast Nat.div_mul_cancel ha210
      have ha_ne : (dm.1 : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha1).ne'
      simp only [Function.comp_apply, Int.cast_mul, Int.cast_natCast]
      rw [div_mul_eq_mul_div, eq_div_iff ha_ne, mul_assoc, hmul]
    rw [heq, list_sum_map_mul_right] at hcast
    linarith
  refine ⟨((akj : ℝ) / 210) * Real.eulerMascheroniConstant -
    (md.map fun dm ↦ (dm.2 : ℝ) * Real.log (dm.1 : ℝ) / (dm.1 : ℝ)).sum, ?_⟩
  intro x hx
  have hX_pos : 10 ≤ X := by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  have hx_pos : 0 < x := lt_of_lt_of_le (by exact_mod_cast (show 0 < X by omega)) hx
  set N := ⌊x⌋₊
  set f : ℝ := x - (N : ℝ)
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Nat.floor_le hx_pos.le)
  have hf1 : f < 1 := by linarith [Nat.lt_floor_add_one x]
  set r := N % P
  have hr_lt : r < P := Nat.mod_lt N hP_pos
  -- Step 1: Möbius-inclusion-exclusion identity on the level harmonic sum
  have hsum_md : ∑ m ∈ (Icc 1 N).filter (fun m ↦ min k (Cert.beta4 m) = j), (1 : ℝ) / (m : ℝ) =
      (md.map fun dm ↦ ((dm.2 : ℝ) / (dm.1 : ℝ)) *
        ∑ q ∈ Icc 1 ⌊x / (dm.1 : ℝ)⌋₊, (1 : ℝ) / (q : ℝ)).sum := by
    rw [sum_filter]
    have hind (m : ℕ) : (if min k (Cert.beta4 m) = j then (1 : ℝ) / (m : ℝ) else 0) =
        (md.map fun dm ↦ if dm.1 ∣ m then (dm.2 : ℝ) / (m : ℝ) else 0).sum := by
      have hm0 := hokInd (m % P) (Nat.mod_lt m hP_pos)
      rw [← min_beta4_mod hk m] at hm0
      have hdvd_eq : (md.map fun dm ↦ if dm.1 ∣ m % P then dm.2 else 0) =
          (md.map fun dm ↦ if dm.1 ∣ m then dm.2 else 0) :=
        List.map_congr_left fun dm hdm ↦ by
          have haP := (hokDivs dm hdm).2.1
          have hiff : dm.1 ∣ m % P ↔ dm.1 ∣ m := by
            rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd m haP]
          by_cases h : dm.1 ∣ m <;> simp [h, hiff.mpr, mt hiff.mp]
      rw [hdvd_eq] at hm0
      have hcast : (if min k (Cert.beta4 m) = j then (1 : ℝ) else 0) =
          (md.map fun dm ↦ if dm.1 ∣ m then (dm.2 : ℝ) else 0).sum := by
        have hc : (((if min k (Cert.beta4 m) = j then (1 : ℤ) else 0) : ℤ) : ℝ) =
            (((md.map fun dm ↦ if dm.1 ∣ m then dm.2 else 0).sum : ℤ) : ℝ) := by
          exact_mod_cast hm0
        rw [Int.cast_list_sum, List.map_map] at hc
        have hl : (if min k (Cert.beta4 m) = j then (1 : ℝ) else 0) =
            (((if min k (Cert.beta4 m) = j then (1 : ℤ) else 0) : ℤ) : ℝ) := by
          split_ifs <;> simp
        have hr : (md.map fun dm ↦ if dm.1 ∣ m then (dm.2 : ℝ) else 0) =
            md.map ((fun z : ℤ ↦ (z : ℝ)) ∘ fun dm : ℕ × ℤ ↦ if dm.1 ∣ m then dm.2 else 0) :=
          List.map_congr_left fun dm _ ↦ by simp only [Function.comp_apply]; split_ifs <;> simp
        rw [hl, hr, hc]
      have hmul := congrArg (· * ((1 : ℝ) / (m : ℝ))) hcast
      rw [← list_sum_map_mul_right] at hmul
      have hl2 : (if min k (Cert.beta4 m) = j then (1 : ℝ) / (m : ℝ) else 0) =
          (if min k (Cert.beta4 m) = j then (1 : ℝ) else 0) * ((1 : ℝ) / (m : ℝ)) := by
        split_ifs <;> ring
      have hr2 : (md.map fun dm ↦ if dm.1 ∣ m then (dm.2 : ℝ) / (m : ℝ) else 0) =
          md.map (fun dm ↦ (if dm.1 ∣ m then (dm.2 : ℝ) else 0) * ((1 : ℝ) / (m : ℝ))) :=
        List.map_congr_left fun dm _ ↦ by split_ifs <;> ring
      rw [hl2, hr2, hmul]
    calc
      ∑ m ∈ Icc 1 N, (if min k (Cert.beta4 m) = j then (1 : ℝ) / (m : ℝ) else 0)
        = ∑ m ∈ Icc 1 N, (md.map fun dm ↦ if dm.1 ∣ m then (dm.2 : ℝ) / (m : ℝ) else 0).sum :=
          sum_congr rfl fun m _ ↦ hind m
      _ = (md.map fun dm ↦
            ∑ m ∈ Icc 1 N, if dm.1 ∣ m then (dm.2 : ℝ) / (m : ℝ) else 0).sum :=
          list_sum_finset_comm md (Icc 1 N) _
      _ = _ := by
          congr 1; refine List.map_congr_left fun dm hdm ↦ ?_
          have ha1 := (hokDivs dm hdm).1
          rw [floor_div_nat_eq hx_pos.le ha1, ← sum_filter, mul_sum]
          symm
          refine sum_nbij' (fun q ↦ dm.1 * q) (fun m ↦ m / dm.1)
            (fun q hq ↦ by
              obtain ⟨hq1, hq2⟩ := mem_Icc.mp (mem_coe.mp hq)
              exact mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha1 hq1,
                (mul_comm dm.1 q ▸ Nat.mul_le_of_le_div dm.1 q N hq2)⟩, dvd_mul_right dm.1 q⟩))
            (fun m hm ↦ by
              obtain ⟨hmI, hdiv⟩ := mem_filter.mp (mem_coe.mp hm)
              obtain ⟨hm1, hmN⟩ := mem_Icc.mp hmI
              obtain ⟨q, rfl⟩ := hdiv
              rw [Nat.mul_div_cancel_left q ha1]
              have hq1 : 1 ≤ q := by
                rcases Nat.eq_zero_or_pos q with rfl | hqp
                · simp at hm1
                · exact hqp
              exact mem_coe.mpr (mem_Icc.mpr ⟨hq1,
                Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)⟩))
            (fun q _ ↦ Nat.mul_div_cancel_left q ha1)
            (fun m hm ↦ Nat.mul_div_cancel' (mem_filter.mp (mem_coe.mp hm)).2)
            (fun q _ ↦ by push_cast; ring)
  -- Step 2: Decompose into main term + explicit sawtooth / x + second-order remainder / x
  let fa (a : ℕ) : ℝ := x / (a : ℝ) - (⌊x / (a : ℝ)⌋₊ : ℝ)
  let mainTerm (dm : ℕ × ℤ) : ℝ :=
    ((dm.2 : ℝ) / (dm.1 : ℝ)) * (Real.log (x / (dm.1 : ℝ)) + Real.eulerMascheroniConstant)
  let sawTerm (dm : ℕ × ℤ) : ℝ := -(dm.2 : ℝ) * (fa dm.1 - 1 / 2)
  let remTerm (dm : ℕ × ℤ) : ℝ :=
    ((dm.2 : ℝ) / (dm.1 : ℝ)) *
      ((∑ q ∈ Icc 1 ⌊x / (dm.1 : ℝ)⌋₊, (1 : ℝ) / (q : ℝ)) -
        (Real.log (x / (dm.1 : ℝ)) + Real.eulerMascheroniConstant -
          (fa dm.1 - 1 / 2) / (x / (dm.1 : ℝ))))
  have hmain_sum : (md.map mainTerm).sum =
      ((akj : ℝ) / 210) * Real.log x +
        (((akj : ℝ) / 210) * Real.eulerMascheroniConstant -
          (md.map fun dm ↦ (dm.2 : ℝ) * Real.log (dm.1 : ℝ) / (dm.1 : ℝ)).sum) := by
    have h1 : (md.map mainTerm).sum =
        (md.map fun dm ↦ ((dm.2 : ℝ) / (dm.1 : ℝ)) *
            (Real.log x + Real.eulerMascheroniConstant) -
          (dm.2 : ℝ) * Real.log (dm.1 : ℝ) / (dm.1 : ℝ)).sum := by
      congr 1; refine List.map_congr_left fun dm hdm ↦ ?_
      have ha_pos : (0 : ℝ) < (dm.1 : ℝ) := Nat.cast_pos.mpr (hokDivs dm hdm).1
      dsimp only [mainTerm]; rw [Real.log_div hx_pos.ne' ha_pos.ne']; ring
    rw [h1, list_sum_map_sub, list_sum_map_mul_right, halpha_real]; ring
  have hdecomp :
      (∑ m ∈ (Icc 1 N).filter (fun m ↦ min k (Cert.beta4 m) = j), (1 : ℝ) / (m : ℝ)) -
        (((akj : ℝ) / 210) * Real.log x +
          (((akj : ℝ) / 210) * Real.eulerMascheroniConstant -
            (md.map fun dm ↦ (dm.2 : ℝ) * Real.log (dm.1 : ℝ) / (dm.1 : ℝ)).sum)) =
      (md.map sawTerm).sum / x + (md.map remTerm).sum := by
    rw [hsum_md, ← hmain_sum]
    have hpt : (md.map fun dm ↦ ((dm.2 : ℝ) / (dm.1 : ℝ)) *
          ∑ q ∈ Icc 1 ⌊x / (dm.1 : ℝ)⌋₊, (1 : ℝ) / (q : ℝ)) =
        (md.map fun dm ↦ (mainTerm dm + sawTerm dm * (1 / x)) + remTerm dm) := by
      refine List.map_congr_left fun dm hdm ↦ ?_
      have ha_ne : (dm.1 : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hokDivs dm hdm).1).ne'
      have hx_ne : x ≠ 0 := hx_pos.ne'
      dsimp only [mainTerm, sawTerm, remTerm]; field_simp; ring
    rw [hpt, list_sum_map_add, list_sum_map_add, list_sum_map_mul_right]; ring
  -- Step 3: Bound |(md.map sawTerm).sum| ≤ max(|d0|, |d0 - akj|) / 210
  have hsaw_eq : (md.map sawTerm).sum * 210 = (sawD0 md r : ℝ) - (akj : ℝ) * f := by
    rw [← list_sum_map_mul_right]
    have hpt : (md.map fun dm ↦ sawTerm dm * 210) =
        (md.map fun dm ↦
          (((-dm.2) * ((((210 / dm.1) * (r % dm.1) : ℕ) : ℤ) - 105) : ℤ) : ℝ) -
            ((dm.2 : ℝ) / (dm.1 : ℝ)) * (210 * f)) := by
      refine List.map_congr_left fun dm hdm ↦ ?_
      obtain ⟨ha1, haP, _, _⟩ := hokDivs dm hdm
      have ha_pos : (0 : ℝ) < (dm.1 : ℝ) := Nat.cast_pos.mpr ha1
      have hfa : fa dm.1 = (((r % dm.1 : ℕ) : ℝ) + f) / (dm.1 : ℝ) := by
        dsimp only [fa, f]
        rw [floor_div_nat_eq hx_pos.le ha1]
        have hmod : N % dm.1 = r % dm.1 := (Nat.mod_mod_of_dvd N haP).symm
        have hdiv : (N : ℝ) = (dm.1 : ℝ) * ((N / dm.1 : ℕ) : ℝ) + ((r % dm.1 : ℕ) : ℝ) := by
          have := (Nat.div_add_mod N dm.1).symm; rw [hmod] at this; exact_mod_cast this
        have ha_ne : (dm.1 : ℝ) ≠ 0 := ha_pos.ne'
        field_simp; linarith
      have hmul210 : ((210 / dm.1 : ℕ) : ℝ) * (dm.1 : ℝ) = 210 := by
        exact_mod_cast Nat.div_mul_cancel (haP.trans hP_dvd210)
      have h210_div : (210 : ℝ) / (dm.1 : ℝ) = ((210 / dm.1 : ℕ) : ℝ) :=
        (div_eq_iff (Nat.cast_pos.mpr ha1).ne').mpr hmul210.symm
      dsimp only [sawTerm]
      rw [hfa, Int.cast_mul, Int.cast_neg, Int.cast_sub, Int.cast_natCast, Nat.cast_mul,
        Int.cast_ofNat, ← h210_div]
      ring
    rw [hpt, list_sum_map_sub, list_sum_map_mul_right, halpha_real]
    have hd0 : (sawD0 md r : ℝ) = (md.map fun dm : ℕ × ℤ ↦
        (((-dm.2) * ((((210 / dm.1) * (r % dm.1) : ℕ) : ℤ) - 105) : ℤ) : ℝ)).sum := by
      unfold sawD0; rw [Int.cast_list_sum, List.map_map]; rfl
    rw [hd0]; ring
  set ms := Nat.max (sawD0 md r).natAbs (sawD0 md r - (akj : ℤ)).natAbs
  have hsaw_bd : |(md.map sawTerm).sum| ≤ (ms : ℝ) / 210 := by
    have h0 : |(sawD0 md r : ℝ)| ≤ (ms : ℝ) := by
      have hz : |sawD0 md r| ≤ (ms : ℤ) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_max_left _ _
      exact_mod_cast hz
    have h1 : |(sawD0 md r : ℝ) - (akj : ℝ)| ≤ (ms : ℝ) := by
      have hz : |sawD0 md r - (akj : ℤ)| ≤ (ms : ℤ) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_max_right _ _
      exact_mod_cast hz
    have hconv : (sawD0 md r : ℝ) - (akj : ℝ) * f =
        (1 - f) * (sawD0 md r : ℝ) + f * ((sawD0 md r : ℝ) - (akj : ℝ)) := by ring
    have habs : |(sawD0 md r : ℝ) - (akj : ℝ) * f| ≤ (ms : ℝ) := by
      rw [hconv]
      calc
        |(1 - f) * (sawD0 md r : ℝ) + f * ((sawD0 md r : ℝ) - (akj : ℝ))|
          ≤ (1 - f) * |(sawD0 md r : ℝ)| + f * |(sawD0 md r : ℝ) - (akj : ℝ)| := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg (by linarith)]
            · rw [abs_mul, abs_of_nonneg hf0]
        _ ≤ (1 - f) * (ms : ℝ) + f * (ms : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left h0 (by linarith))
              (mul_le_mul_of_nonneg_left h1 hf0)
        _ = (ms : ℝ) := by ring
    rw [← hsaw_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 210)] at habs
    linarith
  -- Step 4: Bound |(md.map remTerm).sum| ≤ (err10k / 10000) / x
  set err10k := (md.map fun dm ↦ err10kTerm X dm.1).sum
  have hrem_bd : |(md.map remTerm).sum| ≤ ((err10k : ℝ) / 10000) / x := by
    have hpt : ∀ dm ∈ md, |remTerm dm| ≤ ((err10kTerm X dm.1 : ℝ) / 10000) * (1 / x) := by
      intro dm hdm
      obtain ⟨ha1, _, h5a, hmu⟩ := hokDivs dm hdm
      have ha_pos : (0 : ℝ) < (dm.1 : ℝ) := Nat.cast_pos.mpr ha1
      have hXa : (5 : ℝ) ≤ (X : ℝ) / (dm.1 : ℝ) :=
        (le_div_iff₀ ha_pos).mpr (by exact_mod_cast h5a)
      have hxa : (X : ℝ) / (dm.1 : ℝ) ≤ x / (dm.1 : ℝ) :=
        div_le_div_of_nonneg_right hx ha_pos.le
      have hmu_abs : |(dm.2 : ℝ)| = 1 := by
        rcases hmu with h | h <;> simp [h]
      have hsaw := harmonic_real_sawtooth (hXa.trans hxa)
      have hanti := gTilde_anti (by linarith : (2 : ℝ) ≤ (X : ℝ) / (dm.1 : ℝ)) hxa
      have hg_le : ((X : ℝ) / (dm.1 : ℝ)) / (24 * ((X : ℝ) / (dm.1 : ℝ) - 1) ^ 2) +
            1 / (4 * (2 * ((X : ℝ) / (dm.1 : ℝ)) - 1)) ≤
          (err10kTerm X dm.1 : ℝ) / 10000 := by
        unfold err10kTerm; push_cast
        have hlt1 : dm.1 < X := by omega
        have hlt2 : dm.1 < 2 * X := by omega
        have hd1 : 0 < 24 * (X - dm.1) ^ 2 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
        have hd2 : 0 < 4 * (2 * X - dm.1) := Nat.mul_pos (by decide) (by omega)
        have hc1 := real_le_ceilDiv (10000 * dm.1 * X) hd1
        have hc2 := real_le_ceilDiv (10000 * dm.1) hd2
        push_cast [Nat.cast_sub hlt1.le, Nat.cast_sub hlt2.le] at hc1 hc2
        have hsub1 : (X : ℝ) - (dm.1 : ℝ) ≠ 0 := by
          have : (dm.1 : ℝ) < (X : ℝ) := by exact_mod_cast hlt1
          linarith
        have hsub2 : 2 * (X : ℝ) - (dm.1 : ℝ) ≠ 0 := by
          have : (dm.1 : ℝ) < 2 * (X : ℝ) := by exact_mod_cast hlt2
          linarith
        have he1 : ((X : ℝ) / (dm.1 : ℝ)) / (24 * ((X : ℝ) / (dm.1 : ℝ) - 1) ^ 2) =
            (10000 * (dm.1 : ℝ) * (X : ℝ) / (24 * ((X : ℝ) - (dm.1 : ℝ)) ^ 2)) / 10000 := by
          field_simp
        have he2 : (1 : ℝ) / (4 * (2 * ((X : ℝ) / (dm.1 : ℝ)) - 1)) =
            (10000 * (dm.1 : ℝ) / (4 * (2 * (X : ℝ) - (dm.1 : ℝ)))) / 10000 := by
          field_simp
        rw [he1, he2]; linarith
      dsimp only [remTerm]
      rw [abs_mul, abs_div, hmu_abs, abs_of_pos ha_pos]
      calc
        (1 / (dm.1 : ℝ)) *
            |(∑ q ∈ Icc 1 ⌊x / (dm.1 : ℝ)⌋₊, (1 : ℝ) / (q : ℝ)) -
              (Real.log (x / (dm.1 : ℝ)) + Real.eulerMascheroniConstant -
                (fa dm.1 - 1 / 2) / (x / (dm.1 : ℝ)))|
          ≤ (1 / (dm.1 : ℝ)) * (((err10kTerm X dm.1 : ℝ) / 10000) / (x / (dm.1 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (hsaw.trans (div_le_div_of_nonneg_right (hanti.trans hg_le) (by positivity)))
              (by positivity)
        _ = ((err10kTerm X dm.1 : ℝ) / 10000) * (1 / x) := by field_simp
    refine (list_abs_sum_map_le md remTerm _ hpt).trans_eq ?_
    rw [list_sum_map_mul_right, show (err10k : ℝ) =
      (md.map fun dm ↦ (err10kTerm X dm.1 : ℝ)).sum by
        dsimp only [err10k]; rw [Nat.cast_list_sum, List.map_map]; rfl]
    have : (md.map fun dm ↦ (err10kTerm X dm.1 : ℝ) / 10000).sum =
        (md.map fun dm ↦ (err10kTerm X dm.1 : ℝ)).sum * (1 / 10000) := by
      rw [← list_sum_map_mul_right]; congr 1; ext dm; ring
    rw [this]; ring
  -- Combine Step 3 and Step 4 via `hokRem r hr_lt`
  have hfin : (ms : ℝ) / 210 + (err10k : ℝ) / 10000 ≤ (Cert.kRemNum k j : ℝ) / 20 := by
    have hlt : (ms : ℝ) * 10000 + (err10k : ℝ) * 210 < (Cert.kRemNum k j : ℝ) * 500 * 210 := by
      exact_mod_cast hokRem r hr_lt
    linarith
  rw [hdecomp]
  calc
    |(md.map sawTerm).sum / x + (md.map remTerm).sum|
      ≤ |(md.map sawTerm).sum| / x + |(md.map remTerm).sum| :=
        (abs_add_le _ _).trans_eq (by rw [abs_div, abs_of_pos hx_pos])
    _ ≤ ((ms : ℝ) / 210) / x + ((err10k : ℝ) / 10000) / x :=
        add_le_add (div_le_div_of_nonneg_right hsaw_bd hx_pos.le) hrem_bd
    _ = ((ms : ℝ) / 210 + (err10k : ℝ) / 10000) / x := by ring
    _ ≤ ((Cert.kRemNum k j : ℝ) / 20) / x := div_le_div_of_nonneg_right hfin hx_pos.le

private lemma abel_diff_sum (w R : ℕ → ℝ) :
    ∀ Q : ℕ, 2 ≤ Q →
      ∑ q ∈ Icc 2 Q, w q * (R q - R (q + 1)) =
        (∑ q ∈ Icc 2 Q, (w q - (if q = 2 then 0 else w (q - 1))) * R q) - w Q * R (Q + 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by simp; ring
  | Q + 3, _ => by
    have ih := abel_diff_sum w R (Q + 2) (by omega)
    rw [sum_Icc_succ_top (by omega : 2 ≤ Q + 3), sum_Icc_succ_top (by omega : 2 ≤ Q + 3), ih]
    simp only [show Q + 3 ≠ 2 by omega, ↓reduceIte, show Q + 3 - 1 = Q + 2 by omega]
    ring

/-- **Lemma 7.1(2) (Single-level truncated Abel summation)**: exact bridge for `checkSubcritLevel`,
`accumLevel4Stats`, and `buildTruncLoop` (summing over `j = 0, …, k` gives (7.2) and (7.3)). -/
lemma mod210_single_abel {k j Q b : ℕ} (hk : k < 5) (hjk : j ≤ k) (hQ : 2 ≤ Q)
    (hb : Cert.xThr k * (Q + 1) ≤ b) (w : ℕ → ℝ) :
    |(∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ min k (Cert.beta4 u) = j ∧ b / u ≤ Q),
        w (b / u) / (u : ℝ)) -
      ((Cert.alphaKJNum k j : ℝ) / 210) *
        ∑ q ∈ Icc 2 Q, w q * Real.log (((q : ℝ) + 1) / (q : ℝ))| ≤
      (((Cert.kRemNum k j : ℝ) / 20) *
        ((∑ q ∈ Icc 2 Q, (q : ℝ) * |w q - (if q = 2 then 0 else w (q - 1))|) +
          ((Q + 1 : ℕ) : ℝ) * |w Q|)) / (b : ℝ) := by
  have hX10 : 10 ≤ Cert.xThr k := by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by nlinarith)
  obtain ⟨c, hc⟩ := mod210_level_harmonic hk hjk
  let H (q : ℕ) : ℝ :=
    ∑ u ∈ (Icc 1 (b / q)).filter (fun u ↦ min k (Cert.beta4 u) = j), (1 : ℝ) / (u : ℝ)
  let α : ℝ := (Cert.alphaKJNum k j : ℝ) / 210
  let K : ℝ := (Cert.kRemNum k j : ℝ) / 20
  let R (q : ℕ) : ℝ := H q - (α * Real.log ((b : ℝ) / (q : ℝ)) + c)
  have hR_bd : ∀ q ∈ Icc 2 (Q + 1), |R q| ≤ K * (q : ℝ) / (b : ℝ) := by
    intro q hq
    obtain ⟨hq2, hqQ⟩ := mem_Icc.mp hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hx_ge : (Cert.xThr k : ℝ) ≤ (b : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos]
      exact_mod_cast (Nat.mul_le_mul_left (Cert.xThr k) hqQ).trans hb
    have hfl : ⌊(b : ℝ) / (q : ℝ)⌋₊ = b / q := by
      simpa using floor_div_nat_eq hb_pos.le (by omega : 1 ≤ q)
    have h1 := hc hx_ge
    rw [hfl] at h1
    simpa only [R, H, α, K, div_div_eq_mul_div] using h1
  -- Partition the u-sum into fibers `b / u = q` (`q ∈ Icc 2 Q`)
  have hfiber_sum :
      ∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ min k (Cert.beta4 u) = j ∧ b / u ≤ Q),
        w (b / u) / (u : ℝ) =
      ∑ q ∈ Icc 2 Q, w q * (H q - H (q + 1)) := by
    have hpart := (sum_fiberwise_of_maps_to (s := (Icc 2 (b / 2)).filter
        (fun u ↦ min k (Cert.beta4 u) = j ∧ b / u ≤ Q)) (t := Icc 2 Q) (g := fun u ↦ b / u)
      (fun u hu ↦ by
        obtain ⟨huI, _, hleQ⟩ := mem_filter.mp hu
        obtain ⟨hu2, hub2⟩ := mem_Icc.mp huI
        refine mem_Icc.mpr ⟨?_, hleQ⟩
        exact (Nat.le_div_iff_mul_le (by omega)).mpr
          (by have := Nat.div_mul_le_self b 2; omega))
      (fun u ↦ w (b / u) / (u : ℝ))).symm
    rw [hpart]
    refine sum_congr rfl fun q hq ↦ ?_
    obtain ⟨hq2, hqQ⟩ := mem_Icc.mp hq
    have hbq1_ge : 1 ≤ b / (q + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have : 1 * (q + 1) ≤ Cert.xThr k * (Q + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hsub : (Icc 1 (b / (q + 1))).filter (fun u ↦ min k (Cert.beta4 u) = j) ⊆
        (Icc 1 (b / q)).filter (fun u ↦ min k (Cert.beta4 u) = j) :=
      filter_subset_filter _ (Icc_subset_Icc_right (Nat.div_le_div_left (by omega) (by omega)))
    have hsd : ((Icc 1 (b / q)).filter (fun u ↦ min k (Cert.beta4 u) = j)) \
          ((Icc 1 (b / (q + 1))).filter (fun u ↦ min k (Cert.beta4 u) = j)) =
        ((Icc 2 (b / 2)).filter (fun u ↦ min k (Cert.beta4 u) = j ∧ b / u ≤ Q)).filter
          (fun u ↦ b / u = q) := by
      ext u; simp only [mem_sdiff, mem_filter, mem_Icc]
      refine ⟨fun ⟨⟨⟨hu1, huq⟩, hj⟩, hnot⟩ ↦ ?_, fun ⟨⟨⟨hu2, _⟩, hj, _⟩, hbu⟩ ↦ ?_⟩
      · have hgt : b / (q + 1) < u := by by_contra! hle; exact hnot ⟨⟨hu1, hle⟩, hj⟩
        have hu2 : 2 ≤ u := by omega
        have hub2 : u ≤ b / 2 := huq.trans (Nat.div_le_div_left hq2 (by decide))
        have hqu : q * u ≤ b := by
          have := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp huq; linarith
        have hq1u : b < (q + 1) * u := by
          by_contra! hle
          have : u ≤ b / (q + 1) :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
          omega
        have hbu : b / u = q :=
          le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr hq1u))
            ((Nat.le_div_iff_mul_le (by omega)).mpr hqu)
        exact ⟨⟨⟨hu2, hub2⟩, hj, hbu ▸ hqQ⟩, hbu⟩
      · have hqu : q * u ≤ b := by rw [← hbu]; exact Nat.div_mul_le_self b u
        have hq1u : b < (q + 1) * u := by
          rw [← hbu]; exact (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
        refine ⟨⟨⟨by omega, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩, hj⟩,
          fun ⟨⟨_, hle⟩, _⟩ ↦ ?_⟩
        have := (Nat.le_div_iff_mul_le (by omega : 0 < q + 1)).mp hle
        linarith
    have hdiff : H q - H (q + 1) =
        ∑ u ∈ ((Icc 2 (b / 2)).filter (fun u ↦ min k (Cert.beta4 u) = j ∧ b / u ≤ Q)).filter
          (fun u ↦ b / u = q), (1 : ℝ) / (u : ℝ) := by
      dsimp only [H]; rw [← sum_sdiff hsub, hsd]; ring
    rw [hdiff, mul_sum]
    refine sum_congr rfl fun u hu ↦ by rw [(mem_filter.mp hu).2, div_eq_mul_one_div]
  rw [hfiber_sum, mul_sum, ← sum_sub_distrib]
  have hterm_eq : ∑ q ∈ Icc 2 Q,
        (w q * (H q - H (q + 1)) - α * (w q * Real.log (((q : ℝ) + 1) / (q : ℝ)))) =
      ∑ q ∈ Icc 2 Q, w q * (R q - R (q + 1)) := by
    refine sum_congr rfl fun q hq ↦ ?_
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by have := (mem_Icc.mp hq).1; omega)
    have hlog : Real.log ((b : ℝ) / (q : ℝ)) - Real.log ((b : ℝ) / ((q + 1 : ℕ) : ℝ)) =
        Real.log (((q : ℝ) + 1) / (q : ℝ)) := by
      rw [Real.log_div hb_pos.ne' hq_pos.ne', Real.log_div hb_pos.ne' (by positivity),
        Real.log_div (by positivity) hq_pos.ne', Nat.cast_add, Nat.cast_one]
      ring
    dsimp only [R]
    calc
      w q * (H q - H (q + 1)) - α * (w q * Real.log (((q : ℝ) + 1) / (q : ℝ)))
        = w q * (H q - H (q + 1)) - w q * (α * (Real.log ((b : ℝ) / (q : ℝ)) -
            Real.log ((b : ℝ) / ((q + 1 : ℕ) : ℝ)))) := by rw [hlog]; ring
      _ = _ := by ring
  rw [hterm_eq, abel_diff_sum w R Q hQ]
  calc
    |(∑ q ∈ Icc 2 Q, (w q - (if q = 2 then 0 else w (q - 1))) * R q) - w Q * R (Q + 1)|
      ≤ (∑ q ∈ Icc 2 Q, |w q - (if q = 2 then 0 else w (q - 1))| * |R q|) +
          |w Q| * |R (Q + 1)| := by
        refine (abs_sub _ _).trans (add_le_add ?_ (abs_mul _ _).le)
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ ↦ (abs_mul _ _).le)
    _ ≤ (∑ q ∈ Icc 2 Q, |w q - (if q = 2 then 0 else w (q - 1))| * (K * (q : ℝ) / (b : ℝ))) +
          |w Q| * (K * ((Q + 1 : ℕ) : ℝ) / (b : ℝ)) := by
        refine add_le_add (sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left
          (hR_bd q (Icc_subset_Icc_right (Nat.le_succ Q) hq)) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hR_bd (Q + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩))
            (abs_nonneg _))
    _ = (K * ((∑ q ∈ Icc 2 Q, (q : ℝ) * |w q - (if q = 2 then 0 else w (q - 1))|) +
          ((Q + 1 : ℕ) : ℝ) * |w Q|)) / (b : ℝ) := by
        symm; rw [mul_add, add_div, mul_sum, sum_div]
        congr 1
        · exact sum_congr rfl fun q _ ↦ by ring
        · ring

/-! ### Proposition 7.2: Pure Layer-1 Soundness of `Cert.checkBaseCert` -/

/-- Package of all base-certificate properties required by Theorem 2.1 and Theorem 8.1. -/
structure BaseCertBounds where
  /-- Finite weight support cutoff `B₀`. -/
  B0 : ℕ
  /-- Nonnegative base dual weights `W : ℕ → ℕ → ℝ` (`j ∈ {0..4}`, `q ∈ {2..B₀}`). -/
  W : ℕ → ℕ → ℝ
  /-- `7 ≤ B₀`. -/
  hB0 : 7 ≤ B0
  /-- `W j q ≥ 0` for all `j, q`. -/
  hW_nn : ∀ j q : ℕ, 0 ≤ W j q
  /-- `W j q = 0` outside `q ∈ [2, B₀]`. -/
  hW_supp : ∀ j q : ℕ, q < 2 ∨ B0 < q → W j q = 0
  /-- Universal mod-210 base dual feasibility for every `k ∈ {0, 1, 2, 3, 4}` and every `b ≥ 2`. -/
  hfeas : ∀ k < 5, ∀ b : ℕ, 2 ≤ b → 1 ≤ W k b + baseDualA W k b
  /-- Six-bin weight and feasibility headroom `c₄ = 31 / 2048` on `q ∈ {2, …, 7}`. -/
  hhead4 : ∀ q ∈ Icc 2 7, tailC4 ≤ W 4 q ∧ 1 + tailC4 ≤ W 4 q + baseDualA W 4 q
  /-- Objective surplus `ε₀ = Λ₄ - 1 ∈ (10889 / 10^8, 10890 / 10^8)`. -/
  heps0 : (10889 : ℝ) / 100000000 < baseLambda4 W B0 - 1 ∧
    baseLambda4 W B0 - 1 < (10890 : ℝ) / 100000000
  /-- Finite-`n` remainder bound `C_W ≤ 247328`. -/
  hCW : baseCW W B0 ≤ 247328
  /-- Tail base-dual stability `|A₄^base(b) - Λ₄| ≤ 52862 / b` for all `b ≥ 2 P₁`. -/
  hA4_rem : ∀ b : ℕ, 2 * tailP1 ≤ b → |baseDualA W 4 b - baseLambda4 W B0| ≤ 52862 / (b : ℝ)
  /-- Level-`0` (`L = 0`) explicit small-`n` rate bounds. -/
  hk0 : (∑ q ∈ Icc 2 B0, W 0 q * Real.log (((q : ℝ) + 1) / (q : ℝ))) < 112 / 100 ∧
    (∑ q ∈ Icc 2 B0, ((q : ℝ) + 1) * W 0 q) < 13

private lemma baseDW_pos : 0 < Cert.baseDW := by decide
private lemma baseSU_pos : 0 < Cert.baseSU := by decide
private lemma baseONE_pos : 0 < Cert.baseONE := by decide
private lemma baseONE_eq : Cert.baseONE = Cert.baseDW * Cert.baseSU := rfl

private lemma addAtNat_size (arr : Array ℕ) (idx v : ℕ) :
    (Cert.addAtNat arr idx v).size = arr.size := by
  unfold Cert.addAtNat; split_ifs <;> simp

private lemma addAtNat_getD (arr : Array ℕ) (idx v i : ℕ) (h : idx < arr.size) :
    (Cert.addAtNat arr idx v).getD i 0 = arr.getD i 0 + if i = idx then v else 0 := by
  unfold Cert.addAtNat
  rw [dif_pos h]
  by_cases hi : i < arr.size
  · rw [Array.getD, dif_pos (by simp [hi]), Array.getD, dif_pos hi]
    by_cases he : idx = i
    · subst he; simp
    · simp [Array.getElem_set, he, Ne.symm he]
  · have hne : i ≠ idx := fun he ↦ hi (he ▸ h)
    simp [Array.getD, hi, hne]

private lemma diff_interval_sum {i0 N lo hi1 b : ℕ} (v : ℤ)
    (hlo : i0 ≤ lo) (hlt : lo < hi1) (hb : b ∈ Icc i0 N) :
    ∑ i ∈ Icc i0 b, ((if i = lo then v else 0) - (if i = hi1 then v else 0)) =
      if lo ≤ b ∧ b < hi1 then v else 0 := by
  obtain ⟨hbi0, _⟩ := mem_Icc.mp hb
  rw [sum_sub_distrib, sum_ite_eq' (Icc i0 b) lo (fun _ ↦ v),
    sum_ite_eq' (Icc i0 b) hi1 (fun _ ↦ v)]
  simp only [mem_Icc]
  by_cases h1 : lo ≤ b <;> by_cases h2 : hi1 ≤ b
  · have : ¬(b < hi1) := by omega
    simp [hlo, h1, show i0 ≤ hi1 by omega, h2, this]
  · have : b < hi1 := by omega
    simp [hlo, h1, h2, this]
  · exfalso; omega
  · simp [h1, h2]

private lemma buildResList_spec (k j : ℕ) :
    (Cert.buildResList k j).Pairwise (· < ·) ∧
    ∀ r ∈ Cert.buildResList k j, r < 210 ∧ min k (Cert.beta4 r) = j := by
  unfold Cert.buildResList
  refine ⟨List.Pairwise.filter _ List.pairwise_lt_range, fun r hr ↦ ?_⟩
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hr
  exact hr

private lemma natAbsDiff_cast (a b : ℕ) :
    (Cert.natAbsDiff a b : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  unfold Cert.natAbsDiff
  split_ifs with h
  · have hr : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub h, abs_of_nonneg (by linarith)]
  · push Not at h
    have hr : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h.le
    rw [Nat.cast_sub h.le, abs_of_nonpos (by linarith)]; ring

private lemma ceilDiv_le_iff_real {a b c : ℕ} (hb : 0 < b) (h : Cert.ceilDiv a b ≤ c) :
    (a : ℝ) / (b : ℝ) ≤ (c : ℝ) :=
  (real_le_ceilDiv a hb).trans (by exact_mod_cast h)

/-! #### Direct-build difference-array invariant and `buildAllLevels` soundness -/

/-- Invariant for `(dAdd, dSub)` during level-`k` direct construction on `[2, lim]`:
records a set `S` of distinct scattered `(q, u)` pairs and their exact values `val q`. -/
private def directInv (lim : ℕ) (val : ℕ → ℕ → ℕ) (S : Finset (ℕ × ℕ))
    (dAdd dSub : Array ℕ) : Prop :=
  dAdd.size = lim + 2 ∧ dSub.size = lim + 2 ∧
  (∀ p ∈ S, 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 * p.2 ≤ lim) ∧
  ∀ b ∈ Icc 2 lim,
    ∑ i ∈ Icc 2 b, ((dAdd.getD i 0 : ℤ) - (dSub.getD i 0 : ℤ)) =
      ∑ p ∈ S.filter (fun p ↦ b / p.2 = p.1), (((Cert.baseSU * val p.1 p.2) / p.2 : ℕ) : ℤ)

private lemma directInv_empty (lim : ℕ) (val : ℕ → ℕ → ℕ) :
    directInv lim val ∅ (Array.replicate (lim + 2) 0) (Array.replicate (lim + 2) 0) := by
  refine ⟨by simp, by simp, by simp, fun b _ ↦ ?_⟩
  simp only [filter_empty, sum_empty]
  exact sum_eq_zero fun i _ ↦ by simp [Array.getD]

private lemma directInv_insert {lim q u : ℕ} {val : ℕ → ℕ → ℕ} {S : Finset (ℕ × ℕ)}
    {dAdd dSub : Array ℕ} (hinv : directInv lim val S dAdd dSub)
    (hnot : (q, u) ∉ S) (hq : 2 ≤ q) (hu : 2 ≤ u) (hqu : q * u ≤ lim) :
    let v := (Cert.baseSU * val q u) / u
    let lo := q * u
    let hi1 := min lim ((q + 1) * u - 1) + 1
    directInv lim val (insert (q, u) S)
      (Cert.addAtNat dAdd lo v) (Cert.addAtNat dSub hi1 v) := by
  intro v lo hi1
  obtain ⟨hsA, hsB, hmem, hsum⟩ := hinv
  have hlo2 : 2 ≤ lo := by dsimp only [lo]; nlinarith
  have hlo_sz : lo < dAdd.size := by rw [hsA]; dsimp only [lo]; omega
  have hlt : lo < hi1 := by
    have : q * u ≤ (q + 1) * u - 1 := by rw [add_mul, one_mul]; omega
    have : q * u ≤ min lim ((q + 1) * u - 1) := le_min hqu this
    dsimp only [lo, hi1]; omega
  have hhi_sz : hi1 < dSub.size := by
    have : min lim ((q + 1) * u - 1) ≤ lim := min_le_left _ _
    rw [hsB]; dsimp only [hi1]; omega
  refine ⟨(addAtNat_size _ _ _).trans hsA, (addAtNat_size _ _ _).trans hsB,
    fun p hp ↦ by
      rcases mem_insert.mp hp with rfl | hpS
      · exact ⟨hq, hu, hqu⟩
      · exact hmem p hpS,
    fun b hb ↦ ?_⟩
  have hstep : ∑ i ∈ Icc 2 b,
        (((Cert.addAtNat dAdd lo v).getD i 0 : ℤ) - ((Cert.addAtNat dSub hi1 v).getD i 0 : ℤ)) =
      (∑ i ∈ Icc 2 b, ((dAdd.getD i 0 : ℤ) - (dSub.getD i 0 : ℤ))) +
      ∑ i ∈ Icc 2 b, ((if i = lo then (v : ℤ) else 0) - (if i = hi1 then (v : ℤ) else 0)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [addAtNat_getD dAdd lo v i hlo_sz, addAtNat_getD dSub hi1 v i hhi_sz]
    split_ifs <;> push_cast <;> ring
  rw [hstep, hsum b hb, diff_interval_sum (v : ℤ) hlo2 hlt hb, filter_insert]
  have hiff : (lo ≤ b ∧ b < hi1) ↔ b / u = q := by
    obtain ⟨_, hblim⟩ := mem_Icc.mp hb
    dsimp only [lo, hi1]
    have h1 : b < min lim ((q + 1) * u - 1) + 1 ↔ b < (q + 1) * u := by
      have : 1 ≤ (q + 1) * u := by nlinarith
      omega
    rw [h1]
    refine ⟨fun ⟨hge, hlt'⟩ ↦ le_antisymm
        (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr hlt'))
        ((Nat.le_div_iff_mul_le (by omega)).mpr hge),
      fun heq ↦ ⟨by rw [← heq]; exact Nat.div_mul_le_self b u,
        by rw [← heq]; exact (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)⟩⟩
  by_cases hcond : b / u = q
  · rw [if_pos (hiff.mpr hcond), if_pos hcond,
      sum_insert (fun h ↦ hnot (mem_filter.mp h).1), add_comm]
  · rw [if_neg (mt hiff.mp hcond), if_neg hcond, add_zero]

private lemma directInv_congr_val {lim : ℕ} {v1 v2 : ℕ → ℕ → ℕ} {S : Finset (ℕ × ℕ)}
    {dAdd dSub : Array ℕ} (hinv : directInv lim v1 S dAdd dSub)
    (heq : ∀ p ∈ S, v1 p.1 p.2 = v2 p.1 p.2) :
    directInv lim v2 S dAdd dSub :=
  ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun b hb ↦
    (hinv.2.2.2 b hb).trans (sum_congr rfl fun p hp ↦ by rw [heq p (mem_filter.mp hp).1])⟩

private lemma scatterDirectRes_sound (lim k j q mq umax base : ℕ)
    (val : ℕ → ℕ → ℕ) (hq : 2 ≤ q) (humax : umax = lim / q) (hbase : 210 ∣ base)
    (hval : ∀ u, min k (Cert.beta4 u) = j → val q u = mq) :
    ∀ (rs : List ℕ) (S : Finset (ℕ × ℕ)) (dAdd dSub : Array ℕ),
      rs.Pairwise (· < ·) →
      (∀ r ∈ rs, r < 210 ∧ min k (Cert.beta4 r) = j) →
      (∀ r ∈ rs, (q, base + r) ∉ S) →
      directInv lim val S dAdd dSub →
      ∃ S' : Finset (ℕ × ℕ), S ⊆ S' ∧
        (∀ p ∈ S', p ∈ S ∨ (p.1 = q ∧ base ≤ p.2 ∧ p.2 < base + 210 ∧
          min k (Cert.beta4 p.2) = j)) ∧
        directInv lim val S'
          (Cert.scatterDirectRes lim q (Cert.baseSU * mq) umax base rs dAdd dSub).1
          (Cert.scatterDirectRes lim q (Cert.baseSU * mq) umax base rs dAdd dSub).2
  | [], S, dAdd, dSub, _, _, _, hinv => ⟨S, Subset.rfl, fun _ hp ↦ Or.inl hp, hinv⟩
  | r :: rs, S, dAdd, dSub, hpw, hrs, hdisj, hinv => by
    obtain ⟨hr_lt, hpw'⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hr210, hrj⟩ := hrs r List.mem_cons_self
    have hrs' : ∀ r' ∈ rs, r' < 210 ∧ min k (Cert.beta4 r') = j :=
      fun r' hr' ↦ hrs r' (List.mem_cons_of_mem r hr')
    simp only [Cert.scatterDirectRes]
    by_cases hu2 : base + r < 2
    · rw [if_pos hu2]
      exact scatterDirectRes_sound lim k j q mq umax base val hq humax hbase hval rs S dAdd dSub
        hpw' hrs' (fun r' hr' ↦ hdisj r' (List.mem_cons_of_mem r hr')) hinv
    · rw [if_neg hu2]
      by_cases hum : umax < base + r
      · rw [if_pos hum]; exact ⟨S, Subset.rfl, fun _ hp ↦ Or.inl hp, hinv⟩
      · rw [if_neg hum]
        have huj : min k (Cert.beta4 (base + r)) = j := by
          rw [beta4_add_mul_210 base r hbase]; exact hrj
        have hqu : q * (base + r) ≤ lim := by
          have hle : base + r ≤ lim / q := by omega
          exact (Nat.mul_le_mul_left q hle).trans (Nat.mul_div_le lim q)
        have hinv1 := directInv_insert hinv (hdisj r List.mem_cons_self) hq (by omega) hqu
        simp only [hval (base + r) huj] at hinv1
        have hdisj' : ∀ r' ∈ rs, (q, base + r') ∉ insert (q, base + r) S := fun r' hr' hmem ↦ by
          rcases mem_insert.mp hmem with heq | hS
          · have := hr_lt r' hr'; simp only [Prod.mk.injEq] at heq; omega
          · exact hdisj r' (List.mem_cons_of_mem r hr') hS
        obtain ⟨S', hsub', hS', hinv'⟩ := scatterDirectRes_sound lim k j q mq umax base val hq
          humax hbase hval rs (insert (q, base + r) S) _ _ hpw' hrs' hdisj' hinv1
        refine ⟨S', (subset_insert _ _).trans hsub', fun p hp ↦ ?_, hinv'⟩
        rcases hS' p hp with h1 | h2
        · rcases mem_insert.mp h1 with rfl | hS
          · exact Or.inr ⟨rfl, by omega, by omega, huj⟩
          · exact Or.inl hS
        · exact Or.inr h2

private lemma scatterDirectBlocks_sound (lim k j q mq umax : ℕ) (rs : List ℕ)
    (val : ℕ → ℕ → ℕ) (hq : 2 ≤ q) (humax : umax = lim / q)
    (hpw : rs.Pairwise (· < ·)) (hrs : ∀ r ∈ rs, r < 210 ∧ min k (Cert.beta4 r) = j)
    (hval : ∀ u, min k (Cert.beta4 u) = j → val q u = mq) :
    ∀ (rem base : ℕ) (S : Finset (ℕ × ℕ)) (dAdd dSub : Array ℕ),
      210 ∣ base →
      (∀ p ∈ S, p.1 = q → min k (Cert.beta4 p.2) = j → p.2 < base) →
      directInv lim val S dAdd dSub →
      ∃ S' : Finset (ℕ × ℕ), S ⊆ S' ∧
        (∀ p ∈ S', p ∈ S ∨ (p.1 = q ∧ base ≤ p.2 ∧ min k (Cert.beta4 p.2) = j)) ∧
        directInv lim val S'
          (Cert.scatterDirectBlocks lim q (Cert.baseSU * mq) umax rs rem base dAdd dSub).1
          (Cert.scatterDirectBlocks lim q (Cert.baseSU * mq) umax rs rem base dAdd dSub).2
  | 0, _, S, dAdd, dSub, _, _, hinv => ⟨S, Subset.rfl, fun _ hp ↦ Or.inl hp, hinv⟩
  | rem + 1, base, S, dAdd, dSub, hbase, hlt, hinv => by
    simp only [Cert.scatterDirectBlocks]
    have hdisj : ∀ r ∈ rs, (q, base + r) ∉ S := fun r hr hS ↦ by
      have := hlt (q, base + r) hS rfl (by rw [beta4_add_mul_210 base r hbase]; exact (hrs r hr).2)
      omega
    obtain ⟨S1, hsub1, hS1, hinv1⟩ := scatterDirectRes_sound lim k j q mq umax base val hq humax
      hbase hval rs S dAdd dSub hpw hrs hdisj hinv
    obtain ⟨S2, hsub2, hS2, hinv2⟩ := scatterDirectBlocks_sound lim k j q mq umax rs val hq humax
      hpw hrs hval rem (base + 210) S1 _ _ (dvd_add hbase (dvd_refl 210))
      (fun p hp hpq hpj ↦ by
        rcases hS1 p hp with hS | ⟨_, _, hlt210, _⟩
        · have := hlt p hS hpq hpj; omega
        · exact hlt210) hinv1
    refine ⟨S2, hsub1.trans hsub2, fun p hp ↦ ?_, hinv2⟩
    rcases hS2 p hp with h1 | ⟨hpq, hge, hpj⟩
    · rcases hS1 p h1 with hS | ⟨hpq, hge, _, hpj⟩
      · exact Or.inl hS
      · exact Or.inr ⟨hpq, hge, hpj⟩
    · exact Or.inr ⟨hpq, by omega, hpj⟩

private lemma scatterDirectOne_sound (lim k j q mq : ℕ) (rs : List ℕ)
    (val : ℕ → ℕ → ℕ) (hq : 2 ≤ q)
    (hpw : rs.Pairwise (· < ·)) (hrs : ∀ r ∈ rs, r < 210 ∧ min k (Cert.beta4 r) = j)
    (hval : ∀ u, min k (Cert.beta4 u) = j → val q u = mq)
    (S : Finset (ℕ × ℕ)) (dAdd dSub : Array ℕ)
    (hfresh : ∀ p ∈ S, p.1 = q → min k (Cert.beta4 p.2) ≠ j)
    (hinv : directInv lim val S dAdd dSub) :
    ∃ S' : Finset (ℕ × ℕ), S ⊆ S' ∧
      (∀ p ∈ S', p ∈ S ∨ (p.1 = q ∧ min k (Cert.beta4 p.2) = j)) ∧
      directInv lim val S'
        (Cert.scatterDirectOne lim q mq rs dAdd dSub).1
        (Cert.scatterDirectOne lim q mq rs dAdd dSub).2 := by
  unfold Cert.scatterDirectOne; dsimp only
  split_ifs with hlt
  · exact ⟨S, Subset.rfl, fun _ hp ↦ Or.inl hp, hinv⟩
  · obtain ⟨S', hsub', hS', hinv'⟩ := scatterDirectBlocks_sound lim k j q mq (lim / q) rs val hq
      rfl hpw hrs hval ((lim / q) / 210 + 1) 0 S dAdd dSub (dvd_zero 210)
      (fun p hp hpq hpj ↦ absurd hpj (hfresh p hp hpq)) hinv
    exact ⟨S', hsub', fun p hp ↦ (hS' p hp).imp id fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, hinv'⟩

/-- Sparse nonzero-weight array specification for a completed base level. -/
private def nzSpec (lb : ℕ) (nz : Array (ℕ × ℕ)) (m : ℕ → ℕ) : Prop :=
  (∀ i, (hi : i < nz.size) → 2 ≤ (nz[i]).1 ∧ (nz[i]).1 ≤ lb ∧ (nz[i]).2 = m (nz[i]).1) ∧
  (∀ i1 i2, (h1 : i1 < nz.size) → (h2 : i2 < nz.size) → i1 < i2 → (nz[i1]).1 < (nz[i2]).1) ∧
  (∀ q, (∀ i, (hi : i < nz.size) → q ≠ (nz[i]).1) → m q = 0)

private lemma scatterPrevLevel_sound (lim k j lb : ℕ) (nz : Array (ℕ × ℕ))
    (m : ℕ → ℕ → ℕ) (hnz : nzSpec lb nz (m j)) :
    ∀ (rem idx : ℕ) (S : Finset (ℕ × ℕ)) (dAdd dSub : Array ℕ),
      idx + rem = nz.size →
      (∀ p ∈ S, min k (Cert.beta4 p.2) = j →
        ∀ t, (ht : idx ≤ t ∧ t < nz.size) → p.1 ≠ (nz[t]'(ht.2)).1) →
      directInv lim (fun q u ↦ m (min k (Cert.beta4 u)) q) S dAdd dSub →
      ∃ S' : Finset (ℕ × ℕ),
        (∀ p ∈ S', p ∈ S ∨ min k (Cert.beta4 p.2) = j) ∧
        directInv lim (fun q u ↦ m (min k (Cert.beta4 u)) q) S'
          (Cert.scatterPrevLevel lim (Cert.buildResList k j) nz rem idx dAdd dSub).1
          (Cert.scatterPrevLevel lim (Cert.buildResList k j) nz rem idx dAdd dSub).2
  | 0, _, S, dAdd, dSub, _, _, hinv => ⟨S, fun _ hp ↦ Or.inl hp, hinv⟩
  | rem + 1, idx, S, dAdd, dSub, hsz, hfr, hinv => by
    have hidx : idx < nz.size := by omega
    obtain ⟨hpw, hrs⟩ := buildResList_spec k j
    have hget : nz.getD idx (0, 0) = nz[idx] := by simp [Array.getD, hidx]
    obtain ⟨hq2, _, hmq⟩ := hnz.1 idx hidx
    simp only [Cert.scatterPrevLevel, hget]
    by_cases hcond : (2 ≤ (nz[idx]).1 && 0 < (nz[idx]).2) = true
    · rw [if_pos hcond]
      obtain ⟨S1, _, hS1, hinv1⟩ := scatterDirectOne_sound lim k j (nz[idx]).1 (nz[idx]).2
        (Cert.buildResList k j) (fun q u ↦ m (min k (Cert.beta4 u)) q) hq2 hpw hrs
        (fun u huj ↦ by rw [huj, hmq]) S dAdd dSub
        (fun p hp hpq hpj ↦ hfr p hp hpj idx ⟨le_rfl, hidx⟩ hpq) hinv
      obtain ⟨S2, hS2, hinv2⟩ := scatterPrevLevel_sound lim k j lb nz m hnz rem (idx + 1) S1 _ _
        (by omega)
        (fun p hp hpj t ht heq ↦ by
          rcases hS1 p hp with hS | ⟨hpq, _⟩
          · exact hfr p hS hpj t ⟨by omega, ht.2⟩ heq
          · have hlt := hnz.2.1 idx t hidx ht.2 (by omega)
            omega) hinv1
      exact ⟨S2, fun p hp ↦ (hS2 p hp).elim
        (fun h1 ↦ (hS1 p h1).imp id fun h2 ↦ h2.2) Or.inr, hinv2⟩
    · rw [if_neg hcond]
      exact scatterPrevLevel_sound lim k j lb nz m hnz rem (idx + 1) S dAdd dSub (by omega)
        (fun p hp hpj t ht ↦ hfr p hp hpj t ⟨by omega, ht.2⟩) hinv

private lemma scatterAllPrev_sound (k lim : ℕ) (lbs : Array ℕ)
    (prevNz : Array (Array (ℕ × ℕ))) (m : ℕ → ℕ → ℕ)
    (hprev : ∀ j < k, nzSpec (lbs.getD j 0) (prevNz.getD j #[]) (m j)) :
    ∀ (rem j : ℕ) (S : Finset (ℕ × ℕ)) (dAdd dSub : Array ℕ),
      j + rem = k →
      (∀ p ∈ S, min k (Cert.beta4 p.2) < j) →
      directInv lim (fun q u ↦ m (min k (Cert.beta4 u)) q) S dAdd dSub →
      ∃ S' : Finset (ℕ × ℕ),
        (∀ p ∈ S', min k (Cert.beta4 p.2) < k) ∧
        directInv lim (fun q u ↦ m (min k (Cert.beta4 u)) q) S'
          (Cert.scatterAllPrev k lim prevNz rem j dAdd dSub).1
          (Cert.scatterAllPrev k lim prevNz rem j dAdd dSub).2
  | 0, j, S, dAdd, dSub, hjk, hlt, hinv => ⟨S, fun p hp ↦ hjk ▸ hlt p hp, hinv⟩
  | rem + 1, j, S, dAdd, dSub, hjk, hlt, hinv => by
    have hjl : j < k := by omega
    simp only [Cert.scatterAllPrev]
    obtain ⟨S1, hS1, hinv1⟩ := scatterPrevLevel_sound lim k j (lbs.getD j 0) (prevNz.getD j #[])
      m (hprev j hjl) (prevNz.getD j #[]).size 0 S dAdd dSub (by omega)
      (fun p hp hpj _ _ _ ↦ by have := hlt p hp; omega) hinv
    exact scatterAllPrev_sound k lim lbs prevNz m hprev rem (j + 1) S1 _ _ (by omega)
      (fun p hp ↦ by
        rcases hS1 p hp with hS | hpj
        · have := hlt p hS; omega
        · omega) hinv1

private lemma fillDenseLoop_sound (lb : ℕ) (nz : Array (ℕ × ℕ)) (m : ℕ → ℕ)
    (h1 : ∀ i, (hi : i < nz.size) → 2 ≤ (nz[i]).1 ∧ (nz[i]).1 ≤ lb ∧ (nz[i]).2 = m (nz[i]).1)
    (h2 : ∀ i1 i2, (ha : i1 < nz.size) → (hb : i2 < nz.size) → i1 < i2 → (nz[i1]).1 < (nz[i2]).1) :
    ∀ (rem idx : ℕ) (arr : Array ℕ),
      idx + rem = nz.size →
      arr.size = lb + 1 →
      (∀ q ≤ lb, (∀ t, (ht : idx ≤ t ∧ t < nz.size) → q ≠ (nz[t]'(ht.2)).1) → arr.getD q 0 = m q) →
      ∀ q ≤ lb, (Cert.fillDenseLoop nz rem idx arr).getD q 0 = m q
  | 0, _, arr, hsz, _, harr, q, hq => harr q hq fun _ ht ↦ by omega
  | rem + 1, idx, arr, hsz, hasz, harr, q, hq => by
    have hidx : idx < nz.size := by omega
    have hget : nz.getD idx (0, 0) = nz[idx] := by simp [Array.getD, hidx]
    obtain ⟨_, hqlb, hmq⟩ := h1 idx hidx
    simp only [Cert.fillDenseLoop, hget]
    refine fillDenseLoop_sound lb nz m h1 h2 rem (idx + 1)
      (arr.setIfInBounds (nz[idx]).1 (nz[idx]).2) (by omega) (by simp [hasz])
      (fun q' hq' hne ↦ ?_) q hq
    have hlt_sz : (nz[idx]).1 < arr.size := by omega
    have hq'_sz : q' < arr.size := by omega
    by_cases he : q' = (nz[idx]).1
    · subst he
      simp [Array.getD, hlt_sz, hmq]
    · have hne' : (nz[idx]).1 ≠ q' := Ne.symm he
      have hsame : (arr.setIfInBounds (nz[idx]).1 (nz[idx]).2).getD q' 0 = arr.getD q' 0 := by
        have hsz2 : q' < (arr.setIfInBounds (nz[idx]).1 (nz[idx]).2).size := by simp [hq'_sz]
        simp only [Array.getD, hsz2, hq'_sz, ↓reduceDIte]
        exact Array.getElem_setIfInBounds_ne hq'_sz hne'
      rw [hsame]
      refine harr q' hq' fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · exact he
      · exact hne t ⟨by omega, ht.2⟩

private lemma buildLevelSweep_sound (k lim : ℕ) (hlim : 2 ≤ lim) (mPrev : ℕ → ℕ → ℕ) :
    ∀ (rem b run lb : ℕ) (nz : Array (ℕ × ℕ)) (dAdd dSub : Array ℕ)
      (mkAcc : ℕ → ℕ) (S : Finset (ℕ × ℕ)) (lbOut : ℕ) (nzOut : Array (ℕ × ℕ)),
      2 ≤ b → b + rem = lim + 1 → lb < b →
      (∀ i, (hi : i < nz.size) → 2 ≤ (nz[i]).1 ∧ (nz[i]).1 ≤ lb ∧ (nz[i]).2 = mkAcc (nz[i]).1) →
      (∀ i1 i2, (h1 : i1 < nz.size) → (h2 : i2 < nz.size) → i1 < i2 → (nz[i1]).1 < (nz[i2]).1) →
      (∀ q, (∀ i, (hi : i < nz.size) → q ≠ (nz[i]).1) → mkAcc q = 0) →
      (∀ q ∈ Icc 2 (b - 1),
        (∃ S0 : Finset (ℕ × ℕ),
          (∀ p ∈ S0, 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ (min k (Cert.beta4 p.2) = k → p.1 < q)) ∧
          Cert.baseONE + Cert.baseExtra k q * Cert.baseSU ≤
            mkAcc q * Cert.baseSU +
              ∑ p ∈ S0.filter (fun p ↦ q / p.2 = p.1),
                (Cert.baseSU *
                  (if min k (Cert.beta4 p.2) < k then mPrev (min k (Cert.beta4 p.2)) p.1
                   else mkAcc p.1)) / p.2) ∧
        Cert.baseExtra k q ≤ mkAcc q) →
      (∀ p ∈ S, min k (Cert.beta4 p.2) = k → p.1 < b) →
      directInv lim
        (fun q u ↦ if min k (Cert.beta4 u) < k then mPrev (min k (Cert.beta4 u)) q else mkAcc q)
        S dAdd dSub →
      (run : ℤ) = ∑ i ∈ Icc 2 (b - 1), ((dAdd.getD i 0 : ℤ) - (dSub.getD i 0 : ℤ)) →
      Cert.buildLevelSweep k lim (Cert.buildResList k k) rem b run lb nz dAdd dSub =
        some (lbOut, nzOut) →
      ∃ mkFin : ℕ → ℕ,
        nzSpec lbOut nzOut mkFin ∧
        lbOut ≤ lim ∧
        (∀ q ∈ Icc 2 lim,
          Cert.baseExtra k q ≤ mkFin q ∧
          (Cert.baseONE : ℝ) + (Cert.baseExtra k q : ℝ) * (Cert.baseSU : ℝ) ≤
            (mkFin q : ℝ) * (Cert.baseSU : ℝ) +
              (Cert.baseSU : ℝ) * ∑ u ∈ Icc 2 (q / 2),
                ((if min k (Cert.beta4 u) < k then mPrev (min k (Cert.beta4 u)) (q / u)
                  else mkFin (q / u) : ℕ) : ℝ) / (u : ℝ))
  | 0, b, _, lb, nz, _, _, mkAcc, _, lbOut, nzOut, _, hbrem, hlb,
      hnz1, hnz2, hzero, hprevQ, _, _, _, hres => by
    simp only [Cert.buildLevelSweep, Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, rfl⟩
    have hb_eq : b - 1 = lim := by omega
    rw [hb_eq] at hprevQ
    refine ⟨mkAcc, ⟨hnz1, hnz2, hzero⟩, by omega, fun q hq ↦ ?_⟩
    obtain ⟨⟨S0, hS0, hineq⟩, hext⟩ := hprevQ q hq
    refine ⟨hext, ?_⟩
    have hcast : (Cert.baseONE : ℝ) + (Cert.baseExtra k q : ℝ) * (Cert.baseSU : ℝ) ≤
        (mkAcc q : ℝ) * (Cert.baseSU : ℝ) +
          ∑ p ∈ S0.filter (fun p ↦ q / p.2 = p.1),
            (((Cert.baseSU *
              (if min k (Cert.beta4 p.2) < k then mPrev (min k (Cert.beta4 p.2)) p.1
               else mkAcc p.1)) / p.2 : ℕ) : ℝ) := by exact_mod_cast hineq
    refine hcast.trans (add_le_add_right ?_ _)
    let f (u : ℕ) : ℝ := (Cert.baseSU : ℝ) *
      (((if min k (Cert.beta4 u) < k then mPrev (min k (Cert.beta4 u)) (q / u)
         else mkAcc (q / u) : ℕ) : ℝ) / (u : ℝ))
    calc
      _ ≤ ∑ p ∈ S0.filter (fun p ↦ q / p.2 = p.1), f p.2 := by
          refine sum_le_sum fun p hp ↦ (nat_div_le_real _ _).trans_eq ?_
          dsimp only [f]; rw [(mem_filter.mp hp).2, Nat.cast_mul]; ring
      _ = ∑ u ∈ (S0.filter (fun p ↦ q / p.2 = p.1)).image Prod.snd, f u :=
          (sum_image (f := f) (g := Prod.snd) fun p1 hp1 p2 hp2 he ↦ by
            have h1 : q / p1.2 = p1.1 := (mem_filter.mp (mem_coe.mp hp1)).2
            have h2 : q / p2.2 = p2.1 := (mem_filter.mp (mem_coe.mp hp2)).2
            exact Prod.ext (by rw [← h1, ← h2, he]) he).symm
      _ ≤ ∑ u ∈ Icc 2 (q / 2), f u :=
          sum_le_sum_of_subset_of_nonneg
            (fun u hu ↦ by
              obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
              obtain ⟨hpS, hqp⟩ := mem_filter.mp hp
              obtain ⟨hp1, hp2, _⟩ := hS0 p hpS
              refine mem_Icc.mpr ⟨hp2, (Nat.le_div_iff_mul_le (by decide)).mpr ?_⟩
              have : p.1 * p.2 ≤ q := hqp ▸ Nat.div_mul_le_self q p.2
              nlinarith)
            (fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
              (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      _ = _ := by rw [mul_sum]
  | rem + 1, b, run, lb, nz, dAdd, dSub, mkAcc, S, lbOut, nzOut, hb2, hbrem, hlb,
      hnz1, hnz2, hzero, hprevQ, hSlt, hinv, hrun, hres => by
    have hblim : b ≤ lim := by omega
    simp only [Cert.buildLevelSweep] at hres
    by_cases hlt1 : run + dAdd.getD b 0 < dSub.getD b 0
    · rw [if_pos hlt1] at hres; simp at hres
    · rw [if_neg hlt1] at hres
      set run' := run + dAdd.getD b 0 - dSub.getD b 0
      set need := if run' < Cert.baseONE then Cert.ceilDiv (Cert.baseONE - run') Cert.baseSU else 0
      set extra := Cert.baseExtra k b
      set mk := need + extra
      by_cases hlt2 : mk * Cert.baseSU + run' < Cert.baseONE + extra * Cert.baseSU
      · simp only [hlt2, ↓reduceIte] at hres; exact absurd hres (by simp)
      · rw [if_neg hlt2] at hres
        have hfeas_b : Cert.baseONE + extra * Cert.baseSU ≤ mk * Cert.baseSU + run' := by omega
        have hrun'_z : (run' : ℤ) =
            ∑ i ∈ Icc 2 b, ((dAdd.getD i 0 : ℤ) - (dSub.getD i 0 : ℤ)) := by
          have hcast : (run' : ℤ) = (run : ℤ) + ((dAdd.getD b 0 : ℤ) - (dSub.getD b 0 : ℤ)) := by
            dsimp only [run']; omega
          rw [hcast, hrun]
          rcases eq_or_lt_of_le hb2 with rfl | hb3
          · simp
          · have hsub : b - 1 + 1 = b := by omega
            have := sum_Icc_succ_top (a := 2) (b := b - 1) (by omega)
              (fun i ↦ (dAdd.getD i 0 : ℤ) - (dSub.getD i 0 : ℤ))
            rw [hsub] at this; linarith
        have hrun'_eq : run' = ∑ p ∈ S.filter (fun p ↦ b / p.2 = p.1),
            (Cert.baseSU *
              (if min k (Cert.beta4 p.2) < k then mPrev (min k (Cert.beta4 p.2)) p.1
               else mkAcc p.1)) / p.2 := by
          have hz := hrun'_z.trans (hinv.2.2.2 b (mem_Icc.mpr ⟨hb2, hblim⟩))
          exact_mod_cast hz
        let mkAcc' (q : ℕ) : ℕ := if q = b then mk else mkAcc q
        have hmk_agree : ∀ q < b, mkAcc' q = mkAcc q := fun q hq ↦ if_neg (by omega)
        have hprevQ' : ∀ q ∈ Icc 2 b,
            (∃ S0 : Finset (ℕ × ℕ),
              (∀ p ∈ S0, 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ (min k (Cert.beta4 p.2) = k → p.1 < q)) ∧
              Cert.baseONE + Cert.baseExtra k q * Cert.baseSU ≤
                mkAcc' q * Cert.baseSU +
                  ∑ p ∈ S0.filter (fun p ↦ q / p.2 = p.1),
                    (Cert.baseSU *
                      (if min k (Cert.beta4 p.2) < k then mPrev (min k (Cert.beta4 p.2)) p.1
                       else mkAcc' p.1)) / p.2) ∧
            Cert.baseExtra k q ≤ mkAcc' q := by
          intro q hq
          obtain ⟨hq2, hqb⟩ := mem_Icc.mp hq
          rcases eq_or_lt_of_le hqb with rfl | hqlt
          · refine ⟨⟨S, fun p hp ↦ ⟨(hinv.2.2.1 p hp).1, (hinv.2.2.1 p hp).2.1, hSlt p hp⟩, ?_⟩,
              by simp only [mkAcc', ↓reduceIte]; omega⟩
            simp only [mkAcc', ↓reduceIte]
            have hsum_eq : ∑ p ∈ S.filter (fun p ↦ q / p.2 = p.1),
                  (Cert.baseSU *
                    (if min k (Cert.beta4 p.2) < k then mPrev (min k (Cert.beta4 p.2)) p.1
                     else if p.1 = q then mk else mkAcc p.1)) / p.2 = run' := by
              rw [hrun'_eq]; refine sum_congr rfl fun p hp ↦ ?_
              split_ifs with h1 h2
              · rfl
              · have : min k (Cert.beta4 p.2) = k := by
                  have := min_le_left k (Cert.beta4 p.2); omega
                exact absurd h2 (hSlt p (mem_filter.mp hp).1 this).ne
              · rfl
            rw [hsum_eq]; exact hfeas_b
          · obtain ⟨⟨S0, hS0, hi⟩, he⟩ := hprevQ q (mem_Icc.mpr ⟨hq2, by omega⟩)
            rw [hmk_agree q hqlt]
            refine ⟨⟨S0, hS0, hi.trans_eq (congrArg (mkAcc q * Cert.baseSU + ·)
              (sum_congr rfl fun p hp ↦ ?_))⟩, he⟩
            split_ifs with h1
            · rfl
            · have hk_eq : min k (Cert.beta4 p.2) = k := by
                have := min_le_left k (Cert.beta4 p.2); omega
              rw [hmk_agree p.1 (lt_trans ((hS0 p (mem_filter.mp hp).1).2.2 hk_eq) hqlt)]
        have hinv_upd : directInv lim
            (fun q u ↦ if min k (Cert.beta4 u) < k then mPrev (min k (Cert.beta4 u)) q
              else mkAcc' q) S dAdd dSub :=
          directInv_congr_val hinv fun p hp ↦ by
            split_ifs with h1
            · rfl
            · have hk_eq : min k (Cert.beta4 p.2) = k := by
                have := min_le_left k (Cert.beta4 p.2); omega
              exact (hmk_agree p.1 (hSlt p hp hk_eq)).symm
        have hsub_next : b + 1 - 1 = b := by omega
        by_cases hmk : 0 < mk
        · rw [if_pos hmk] at hres
          obtain ⟨hpw, hrs⟩ := buildResList_spec k k
          obtain ⟨S', hsubS', hS', hinv'⟩ := scatterDirectOne_sound lim k k b mk
            (Cert.buildResList k k)
            (fun q u ↦ if min k (Cert.beta4 u) < k then mPrev (min k (Cert.beta4 u)) q
              else mkAcc' q) hb2 hpw hrs
            (fun u huk ↦ by simp [huk, mkAcc']) S dAdd dSub
            (fun p hp hpb hpk ↦ (hSlt p hp hpk).ne hpb) hinv_upd
          have hrun'_next : (run' : ℤ) =
              ∑ i ∈ Icc 2 b,
                (((Cert.scatterDirectOne lim b mk (Cert.buildResList k k) dAdd dSub).1.getD i 0 :
                    ℤ) -
                 ((Cert.scatterDirectOne lim b mk (Cert.buildResList k k) dAdd dSub).2.getD i 0 :
                    ℤ)) := by
            rw [hinv'.2.2.2 b (mem_Icc.mpr ⟨hb2, hblim⟩), hrun'_z,
              hinv_upd.2.2.2 b (mem_Icc.mpr ⟨hb2, hblim⟩)]
            refine congrArg (Finset.sum · _) (ext fun p ↦ ?_)
            simp only [mem_filter]
            refine ⟨fun ⟨hpS, hbp⟩ ↦ ⟨hsubS' hpS, hbp⟩, fun ⟨hpS', hbp⟩ ↦ ⟨?_, hbp⟩⟩
            rcases hS' p hpS' with hS | ⟨hpb, _⟩
            · exact hS
            · exfalso
              have hu2 : 2 ≤ p.2 := (hinv'.2.2.1 p hpS').2.1
              have : p.1 * p.2 ≤ b := hbp ▸ Nat.div_mul_le_self b p.2
              nlinarith
          have hnz1' : ∀ i, (hi : i < (nz.push (b, mk)).size) →
              2 ≤ ((nz.push (b, mk))[i]).1 ∧ ((nz.push (b, mk))[i]).1 ≤ b ∧
                ((nz.push (b, mk))[i]).2 = mkAcc' ((nz.push (b, mk))[i]).1 := by
            intro i hi
            have hsz' : i < nz.size + 1 := by simpa [Array.size_push] using hi
            by_cases hlt_i : i < nz.size
            · simp only [Array.getElem_push_lt hlt_i]
              obtain ⟨h1, h2, h3⟩ := hnz1 i hlt_i
              exact ⟨h1, by omega, h3.trans (hmk_agree _ (by omega)).symm⟩
            · have heq : i = nz.size := by omega
              subst heq; simp [Array.getElem_push_eq, hb2, mkAcc']
          have hnz2' : ∀ i1 i2, (h1 : i1 < (nz.push (b, mk)).size) →
              (h2 : i2 < (nz.push (b, mk)).size) → i1 < i2 →
              ((nz.push (b, mk))[i1]).1 < ((nz.push (b, mk))[i2]).1 := by
            intro i1 i2 h1 h2 h12; rw [Array.size_push] at h1 h2
            by_cases h2lt : i2 < nz.size
            · have h1lt : i1 < nz.size := by omega
              simp only [Array.getElem_push_lt h1lt, Array.getElem_push_lt h2lt]
              exact hnz2 i1 i2 h1lt h2lt h12
            · have he2 : i2 = nz.size := by omega
              have h1lt : i1 < nz.size := by omega
              subst he2; simp only [Array.getElem_push_lt h1lt, Array.getElem_push_eq]
              have := (hnz1 i1 h1lt).2.1; omega
          have hzero' : ∀ q, (∀ i, (hi : i < (nz.push (b, mk)).size) →
              q ≠ ((nz.push (b, mk))[i]).1) → mkAcc' q = 0 := fun q hq ↦ by
            have hqb : q ≠ b := by
              have h := hq nz.size (by simp); simpa using h
            simp only [mkAcc', hqb, ↓reduceIte]
            refine hzero q fun i hi ↦ ?_
            have h := hq i (by rw [Array.size_push]; omega)
            rwa [Array.getElem_push_lt hi] at h
          exact buildLevelSweep_sound k lim hlim mPrev rem (b + 1) run' b (nz.push (b, mk)) _ _
            mkAcc' S' lbOut nzOut (by omega) (by omega) (by omega) hnz1' hnz2' hzero'
            (by rwa [hsub_next])
            (fun p hp hpk ↦ by
              rcases hS' p hp with hS | ⟨hpb, _⟩
              · exact lt_trans (hSlt p hS hpk) (Nat.lt_succ_self b)
              · omega)
            hinv' (by rwa [hsub_next]) hres
        · rw [if_neg hmk] at hres
          have hmk0 : mk = 0 := by omega
          have hmk_same : mkAcc' = mkAcc := by
            funext q
            by_cases h : q = b
            · subst h
              have hval : mkAcc' q = mk := if_pos rfl
              rw [hval, hmk0, hzero q fun i hi ↦ by have := (hnz1 i hi).2.1; omega]
            · exact if_neg h
          rw [hmk_same] at hprevQ' hinv_upd
          exact buildLevelSweep_sound k lim hlim mPrev rem (b + 1) run' lb nz dAdd dSub mkAcc S
            lbOut nzOut (by omega) (by omega) (by omega) hnz1 hnz2 hzero
            (by rwa [hsub_next]) (fun p hp hpk ↦ lt_trans (hSlt p hp hpk) (Nat.lt_succ_self b))
            hinv_upd (by rwa [hsub_next]) hres

private lemma buildAllLevels_sound :
    ∀ (rem k : ℕ) (lbs : Array ℕ) (nzs : Array (Array (ℕ × ℕ))) (ms : Array (Array ℕ))
      (lbsOut : Array ℕ) (nzsOut : Array (Array (ℕ × ℕ))) (msOut : Array (Array ℕ)),
      k + rem = 5 →
      lbs.size = k → nzs.size = k → ms.size = k →
      (∀ j < k,
        let mj := fun q ↦ if 2 ≤ q ∧ q ≤ lbs.getD j 0 then (ms.getD j #[]).getD q 0 else 0
        nzSpec (lbs.getD j 0) (nzs.getD j #[]) mj ∧
        lbs.getD j 0 ≤ Cert.baseLim j ∧
        (∀ q ∈ Icc 2 (Cert.baseLim j),
          Cert.baseExtra j q ≤ mj q ∧
          (Cert.baseONE : ℝ) + (Cert.baseExtra j q : ℝ) * (Cert.baseSU : ℝ) ≤
            (mj q : ℝ) * (Cert.baseSU : ℝ) +
              (Cert.baseSU : ℝ) * ∑ u ∈ Icc 2 (q / 2),
                ((let r := min j (Cert.beta4 u)
                  if 2 ≤ q / u ∧ q / u ≤ lbs.getD r 0 then
                    (ms.getD r #[]).getD (q / u) 0
                  else 0 : ℕ) : ℝ) / (u : ℝ))) →
      Cert.buildAllLevels rem k lbs nzs ms = some (lbsOut, nzsOut, msOut) →
      lbsOut.size = 5 ∧ msOut.size = 5 ∧
      ∀ j < 5,
        lbsOut.getD j 0 ≤ Cert.baseLim j ∧
        let mj := fun q ↦
          if 2 ≤ q ∧ q ≤ lbsOut.getD j 0 then (msOut.getD j #[]).getD q 0 else 0
        ∀ q ∈ Icc 2 (Cert.baseLim j),
          Cert.baseExtra j q ≤ mj q ∧
          (Cert.baseONE : ℝ) + (Cert.baseExtra j q : ℝ) * (Cert.baseSU : ℝ) ≤
            (mj q : ℝ) * (Cert.baseSU : ℝ) +
              (Cert.baseSU : ℝ) * ∑ u ∈ Icc 2 (q / 2),
                ((let r := min j (Cert.beta4 u)
                  if 2 ≤ q / u ∧ q / u ≤ lbsOut.getD r 0 then
                    (msOut.getD r #[]).getD (q / u) 0
                  else 0 : ℕ) : ℝ) / (u : ℝ)
  | 0, k, lbs, _, ms, lbsOut, _, msOut, hk5, hlsz, _, hmsz, hinv, hres => by
    simp only [Cert.buildAllLevels, Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, _, rfl⟩
    have hk : k = 5 := by omega
    subst hk
    exact ⟨hlsz, hmsz, fun j hj ↦ ⟨(hinv j hj).2.1, (hinv j hj).2.2⟩⟩
  | rem + 1, k, lbs, nzs, ms, lbsOut, nzsOut, msOut, hk5, hlsz, hnsz, hmsz, hinv, hres => by
    have hk_lt : k < 5 := by omega
    set lim := Cert.baseLim k
    have hlim2 : 2 ≤ lim := by
      dsimp only [lim]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [Cert.buildAllLevels] at hres
    cases hsw : Cert.buildLevelSweep k lim (Cert.buildResList k k) (lim - 1) 2 0 0 #[]
        (Cert.scatterAllPrev k lim nzs k 0
          (Array.replicate (lim + 2) 0) (Array.replicate (lim + 2) 0)).1
        (Cert.scatterAllPrev k lim nzs k 0
          (Array.replicate (lim + 2) 0) (Array.replicate (lim + 2) 0)).2 with
    | none => simp [lim, hsw] at hres
    | some p =>
      rcases p with ⟨lb, nz⟩
      simp only [show Cert.baseLim k = lim from rfl, hsw] at hres
      let mPrev (j q : ℕ) : ℕ :=
        if 2 ≤ q ∧ q ≤ lbs.getD j 0 then (ms.getD j #[]).getD q 0 else 0
      obtain ⟨S1, hS1, hinv1⟩ := scatterAllPrev_sound k lim lbs nzs mPrev
        (fun j hj ↦ (hinv j hj).1) k 0 ∅
        (Array.replicate (lim + 2) 0) (Array.replicate (lim + 2) 0)
        (by omega) (by simp) (directInv_empty lim _)
      have hinv1' : directInv lim
          (fun q u ↦ if min k (Cert.beta4 u) < k then mPrev (min k (Cert.beta4 u)) q else 0)
          S1 _ _ :=
        directInv_congr_val hinv1 fun p hp ↦ by rw [if_pos (hS1 p hp)]
      obtain ⟨mkFin, hnzFin, hlb_lim, hfeasK⟩ := buildLevelSweep_sound k lim hlim2 mPrev
        (lim - 1) 2 0 0 #[] _ _ (fun _ ↦ 0) S1 lb nz (by decide) (by omega) (by decide)
        (by simp) (by simp) (fun _ _ ↦ rfl) (by simp)
        (fun p hp hpk ↦ by have := hS1 p hp; omega) hinv1' (by simp) hsw
      set dense := Cert.fillDenseLoop nz nz.size 0 (Array.replicate (lb + 1) 0)
      have hdense : ∀ q ≤ lb, dense.getD q 0 = mkFin q :=
        fillDenseLoop_sound lb nz mkFin hnzFin.1 hnzFin.2.1 nz.size 0
          (Array.replicate (lb + 1) 0) (by omega) (by simp)
          (fun q hq hne ↦ by
            have h0 : (Array.replicate (lb + 1) 0).getD q 0 = 0 := by
              simp [Array.getD, show q < lb + 1 by omega]
            rw [h0]
            exact (hnzFin.2.2 q fun t ht ↦ hne t ⟨Nat.zero_le t, ht⟩).symm)
      set lbs' := lbs.push lb
      set nzs' := nzs.push nz
      set ms' := ms.push dense
      have hget_lt : ∀ r < k, lbs'.getD r 0 = lbs.getD r 0 ∧
          nzs'.getD r #[] = nzs.getD r #[] ∧ ms'.getD r #[] = ms.getD r #[] := fun r hr ↦ by
        simp [lbs', nzs', ms', Array.getD, hlsz, hnsz, hmsz, hr, show r < k + 1 by omega,
          Array.getElem_push_lt]
      have hget_eq : lbs'.getD k 0 = lb ∧ nzs'.getD k #[] = nz ∧ ms'.getD k #[] = dense := by
        refine ⟨?_, ?_, ?_⟩
        · simp [lbs', Array.getD, ← hlsz]
        · simp [nzs', Array.getD, ← hnsz]
        · simp [ms', Array.getD, ← hmsz]
      have hmk_eq : ∀ q, (if 2 ≤ q ∧ q ≤ lb then dense.getD q 0 else 0) = mkFin q := fun q ↦ by
        split_ifs with h
        · exact hdense q h.2
        · exact (hnzFin.2.2 q fun i hi ↦ by
            obtain ⟨h1, h2, _⟩ := hnzFin.1 i hi; omega).symm
      refine buildAllLevels_sound rem (k + 1) lbs' nzs' ms' lbsOut nzsOut msOut
        (by omega) (by simp [lbs', hlsz]) (by simp [nzs', hnsz]) (by simp [ms', hmsz])
        (fun j hj ↦ ?_) hres
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | rfl
      · obtain ⟨hl, hn, hm⟩ := hget_lt j hjlt
        simp only [hl, hn, hm]
        obtain ⟨h1, h2, h3⟩ := hinv j hjlt
        refine ⟨h1, h2, fun q hq ↦ ?_⟩
        obtain ⟨he, hf⟩ := h3 q hq
        refine ⟨he, hf.trans_eq (congrArg _ (congrArg _ (sum_congr rfl fun u _ ↦ ?_)))⟩
        have hr_lt : min j (Cert.beta4 u) < k := lt_of_le_of_lt (min_le_left _ _) hjlt
        simp only [(hget_lt _ hr_lt).1, (hget_lt _ hr_lt).2.2]
      · simp only [hget_eq.1, hget_eq.2.1, hget_eq.2.2]
        have hfn : (fun q ↦ if 2 ≤ q ∧ q ≤ lb then dense.getD q 0 else 0) = mkFin := funext hmk_eq
        refine ⟨hfn.symm ▸ hnzFin, hlb_lim, fun q hq ↦ ?_⟩
        obtain ⟨he, hf⟩ := hfeasK q hq
        refine ⟨(hmk_eq q).symm ▸ he, ?_⟩
        rw [hmk_eq q]
        refine hf.trans_eq (congrArg _ (congrArg _ (sum_congr rfl fun u _ ↦ ?_)))
        by_cases hlt_r : min j (Cert.beta4 u) < j
        · simp only [hlt_r, ↓reduceIte, (hget_lt _ hlt_r).1, (hget_lt _ hlt_r).2.2, mPrev]
        · have heq_r : min j (Cert.beta4 u) = j := le_antisymm (min_le_left _ _) (by omega)
          simp only [heq_r, lt_self_iff_false, ↓reduceIte, hget_eq.1, hget_eq.2.2, hmk_eq]

/-! #### Analytic tail and objective/TV accumulators (`checkSubcritLevel`, `accumLevel4Stats`,
`accumLevel0Rate`) -/

private lemma accumSubcritPair_sound (sLam aKJ kKJ lbj : ℕ) (mj : Array ℕ) :
    let m (q : ℕ) : ℕ := if 2 ≤ q ∧ q ≤ lbj then mj.getD q 0 else 0
    let w (q : ℕ) : ℝ := (m q : ℝ) / (Cert.baseDW : ℝ)
    ∀ (rem q prv lam ctv : ℕ),
      2 ≤ q → q + rem = lbj + 2 →
      prv = (if q = 2 then 0 else m (q - 1)) →
      let out := Cert.accumSubcritPair sLam aKJ kKJ lbj mj rem q prv lam ctv
      (out.1 : ℝ) ≤ (lam : ℝ) + (sLam : ℝ) * ((aKJ : ℝ) / 210) *
          ∑ t ∈ Icc q lbj, w t * Real.log (((t : ℝ) + 1) / (t : ℝ)) ∧
      (ctv : ℝ) + (Cert.baseDW : ℝ) * (kKJ : ℝ) *
          ∑ t ∈ Icc q (lbj + 1), (t : ℝ) * |w t - (if t = 2 then 0 else w (t - 1))| ≤
        (out.2 : ℝ) := by
  intro m w rem
  induction rem with
  | zero =>
    intro q prv lam ctv hq2 hqrem _
    have h1 : Icc q lbj = ∅ := Icc_eq_empty (by omega)
    have h2 : Icc q (lbj + 1) = ∅ := Icc_eq_empty (by omega)
    simp [Cert.accumSubcritPair, h1, h2]
  | succ rem ih =>
    intro q prv lam ctv hq2 hqrem hprv
    set cur := if q ≤ lbj then mj.getD q 0 else 0
    have hcur_eq : cur = m q := by dsimp only [cur, m]; simp [hq2]
    set lam' := if 0 < cur then
        lam + ((Cert.logStepLo q sLam * cur) / Cert.baseDW * aKJ) / 210 else lam
    set ctv' := ctv + kKJ * q * Cert.natAbsDiff cur prv
    have hih := ih (q + 1) cur lam' ctv' (by omega) (by omega)
      (by simp [show q + 1 ≠ 2 by omega, hcur_eq])
    simp only [Cert.accumSubcritPair]
    have hlam_step : (lam' : ℝ) ≤ (lam : ℝ) + (sLam : ℝ) * ((aKJ : ℝ) / 210) *
        (if q ≤ lbj then w q * Real.log (((q : ℝ) + 1) / (q : ℝ)) else 0) := by
      dsimp only [lam']
      by_cases hc : 0 < cur
      · rw [if_pos hc]
        have hqlb : q ≤ lbj := by by_contra h; simp [cur, h] at hc
        rw [if_pos hqlb, Nat.cast_add]
        refine add_le_add le_rfl ?_
        have hd1 := nat_div_le_real ((Cert.logStepLo q sLam * cur) / Cert.baseDW * aKJ) 210
        have hd2 := nat_div_le_real (Cert.logStepLo q sLam * cur) Cert.baseDW
        have hlog := logStepLo_le (q := q) (by omega) sLam
        rw [Nat.cast_add, Nat.cast_one] at hlog
        have hDW_pos : (0 : ℝ) < (Cert.baseDW : ℝ) := Nat.cast_pos.mpr baseDW_pos
        calc
          ((((Cert.logStepLo q sLam * cur) / Cert.baseDW * aKJ) / 210 : ℕ) : ℝ)
            ≤ (((Cert.logStepLo q sLam * cur) / Cert.baseDW : ℕ) : ℝ) * ((aKJ : ℝ) / 210) := by
              push_cast at hd1; linarith
          _ ≤ ((Cert.logStepLo q sLam : ℝ) * (cur : ℝ) / (Cert.baseDW : ℝ)) *
                ((aKJ : ℝ) / 210) :=
              mul_le_mul_of_nonneg_right (by push_cast at hd2; exact hd2) (by positivity)
          _ ≤ ((sLam : ℝ) * Real.log (((q : ℝ) + 1) / (q : ℝ)) * (cur : ℝ) / (Cert.baseDW : ℝ)) *
                ((aKJ : ℝ) / 210) :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlog (by positivity))
                  hDW_pos.le) (by positivity)
          _ = (sLam : ℝ) * ((aKJ : ℝ) / 210) * (w q * Real.log (((q : ℝ) + 1) / (q : ℝ))) := by
              dsimp only [w]; rw [← hcur_eq]; ring
      · rw [if_neg hc]
        have hc0 : cur = 0 := by omega
        have hw0 : w q = 0 := by dsimp only [w]; rw [← hcur_eq, hc0]; simp
        split_ifs <;> simp [hw0]
    have hctv_step : (ctv' : ℝ) = (ctv : ℝ) + (Cert.baseDW : ℝ) * (kKJ : ℝ) *
        ((q : ℝ) * |w q - (if q = 2 then 0 else w (q - 1))|) := by
      have hDW_pos : (0 : ℝ) < (Cert.baseDW : ℝ) := Nat.cast_pos.mpr baseDW_pos
      have hprv_w : (prv : ℝ) / (Cert.baseDW : ℝ) = if q = 2 then 0 else w (q - 1) := by
        rw [hprv]; split_ifs <;> simp [w]
      have hdiff : (Cert.natAbsDiff cur prv : ℝ) =
          (Cert.baseDW : ℝ) * |w q - (if q = 2 then 0 else w (q - 1))| := by
        rw [natAbsDiff_cast, ← hprv_w, show w q = (cur : ℝ) / (Cert.baseDW : ℝ) by rw [hcur_eq],
          ← sub_div, abs_div, abs_of_pos hDW_pos, mul_div_cancel₀ _ hDW_pos.ne']
      dsimp only [ctv']; push_cast; rw [hdiff]; ring
    have hsum1 : (if q ≤ lbj then w q * Real.log (((q : ℝ) + 1) / (q : ℝ)) else 0) +
        (∑ t ∈ Icc (q + 1) lbj, w t * Real.log (((t : ℝ) + 1) / (t : ℝ))) =
        ∑ t ∈ Icc q lbj, w t * Real.log (((t : ℝ) + 1) / (t : ℝ)) := by
      by_cases hqlb : q ≤ lbj
      · rw [if_pos hqlb, ← insert_Icc_add_one_left_eq_Icc hqlb, sum_insert (by simp)]
      · rw [if_neg hqlb, Icc_eq_empty hqlb, Icc_eq_empty (by omega)]; simp
    have hsum2 : (q : ℝ) * |w q - (if q = 2 then 0 else w (q - 1))| +
        (∑ t ∈ Icc (q + 1) (lbj + 1), (t : ℝ) * |w t - (if t = 2 then 0 else w (t - 1))|) =
        ∑ t ∈ Icc q (lbj + 1), (t : ℝ) * |w t - (if t = 2 then 0 else w (t - 1))| := by
      rw [← insert_Icc_add_one_left_eq_Icc (by omega : q ≤ lbj + 1), sum_insert (by simp)]
    refine ⟨hih.1.trans ?_, ?_⟩
    · calc
        (lam' : ℝ) + (sLam : ℝ) * ((aKJ : ℝ) / 210) *
            ∑ t ∈ Icc (q + 1) lbj, w t * Real.log (((t : ℝ) + 1) / (t : ℝ))
          ≤ (lam : ℝ) + (sLam : ℝ) * ((aKJ : ℝ) / 210) *
              ((if q ≤ lbj then w q * Real.log (((q : ℝ) + 1) / (q : ℝ)) else 0) +
                ∑ t ∈ Icc (q + 1) lbj, w t * Real.log (((t : ℝ) + 1) / (t : ℝ))) := by
            linarith
        _ = _ := by rw [hsum1]
    · rw [← hsum2, mul_add, ← add_assoc, ← hctv_step]; exact hih.2

/-- Apply `mod210_single_abel` to a weight supported on `[2, lbj]` (including `lbj < 2`). -/
private lemma baseDualA_single_level_approx {k j lbj b : ℕ} (hk : k < 5) (hjk : j ≤ k)
    (hthr : Cert.xThr k * (lbj + 1) ≤ b) (w : ℕ → ℝ)
    (hsupp : ∀ q, q < 2 ∨ lbj < q → w q = 0) :
    |(∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ min k (Cert.beta4 u) = j), w (b / u) / (u : ℝ)) -
      ((Cert.alphaKJNum k j : ℝ) / 210) *
        ∑ q ∈ Icc 2 lbj, w q * Real.log (((q : ℝ) + 1) / (q : ℝ))| ≤
      (((Cert.kRemNum k j : ℝ) / 20) *
        ∑ q ∈ Icc 2 (lbj + 1), (q : ℝ) * |w q - (if q = 2 then 0 else w (q - 1))|) / (b : ℝ) := by
  by_cases hlb2 : 2 ≤ lbj
  · have heq_u : ∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ min k (Cert.beta4 u) = j),
          w (b / u) / (u : ℝ) =
        ∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ min k (Cert.beta4 u) = j ∧ b / u ≤ lbj),
          w (b / u) / (u : ℝ) := by
      symm; refine sum_subset (fun u hu ↦ by
        obtain ⟨h1, h2, _⟩ := mem_filter.mp hu; exact mem_filter.mpr ⟨h1, h2⟩)
        (fun u hu hnot ↦ ?_)
      obtain ⟨h1, h2⟩ := mem_filter.mp hu
      have hgt : lbj < b / u := by by_contra! hle; exact hnot (mem_filter.mpr ⟨h1, h2, hle⟩)
      rw [hsupp (b / u) (Or.inr hgt), zero_div]
    have htv_eq : (∑ q ∈ Icc 2 lbj, (q : ℝ) * |w q - (if q = 2 then 0 else w (q - 1))|) +
          ((lbj + 1 : ℕ) : ℝ) * |w lbj| =
        ∑ q ∈ Icc 2 (lbj + 1), (q : ℝ) * |w q - (if q = 2 then 0 else w (q - 1))| := by
      rw [sum_Icc_succ_top (by omega : 2 ≤ lbj + 1)]
      simp [show lbj + 1 ≠ 2 by omega, hsupp (lbj + 1) (Or.inr (Nat.lt_succ_self lbj))]
    rw [heq_u, ← htv_eq]
    exact mod210_single_abel hk hjk hlb2 hthr w
  · have hu0 : ∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ min k (Cert.beta4 u) = j),
        w (b / u) / (u : ℝ) = 0 :=
      sum_eq_zero fun u _ ↦ by rw [hsupp (b / u) (by omega), zero_div]
    have hq0 : Icc 2 lbj = ∅ := Icc_eq_empty hlb2
    rw [hu0, hq0, sum_empty, mul_zero, sub_zero, abs_zero]
    exact div_nonneg (mul_nonneg (by positivity)
      (sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (abs_nonneg _))) (by positivity)

private lemma baseDualA_split_levels (W : ℕ → ℕ → ℝ) (k b : ℕ) :
    baseDualA W k b = ∑ j ∈ range (k + 1),
      ∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ min k (Cert.beta4 u) = j),
        W j (b / u) / (u : ℝ) := by
  unfold baseDualA
  rw [← sum_fiberwise_of_maps_to (t := range (k + 1)) (g := fun u ↦ min k (Cert.beta4 u))
    (fun u _ ↦ mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _)))]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun u hu ↦ by rw [(mem_filter.mp hu).2]

private lemma checkSubcritLevel_sound {sLam k : ℕ} (hsLam : 0 < sLam) (hk : k < 4)
    (lbs : Array ℕ) (ms : Array (Array ℕ))
    (W : ℕ → ℕ → ℝ)
    (hW : ∀ j < 5, ∀ q, W j q =
      ((if 2 ≤ q ∧ q ≤ lbs.getD j 0 then (ms.getD j #[]).getD q 0 else 0 : ℕ) : ℝ) /
        (Cert.baseDW : ℝ))
    (hok : Cert.checkSubcritLevel sLam k lbs ms = true) :
    ∀ b : ℕ, Cert.baseLim k < b → 1 ≤ baseDualA W k b := by
  unfold Cert.checkSubcritLevel at hok
  set pair := (List.range (k + 1)).foldl
    (fun (acc : ℕ × ℕ) j ↦
      let lbj := lbs.getD j 0
      let mj := ms.getD j #[]
      Cert.accumSubcritPair sLam (Cert.alphaKJNum k j) (Cert.kRemNum k j) lbj mj
        lbj 2 0 acc.1 acc.2) (0, 0)
  by_cases hle : pair.1 ≤ sLam
  · change (if pair.1 ≤ sLam then false else _) = true at hok
    rw [if_pos hle] at hok; exact absurd hok (by decide)
  · change (if pair.1 ≤ sLam then false else _) = true at hok
    rw [if_neg hle] at hok
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
    obtain ⟨hokThr, hlt_ctv⟩ := hok
    -- Fold invariant over `List.range n` (`n ≤ k + 1`)
    have hfold : ∀ n ≤ k + 1,
        let pn := (List.range n).foldl
          (fun (acc : ℕ × ℕ) j ↦
            Cert.accumSubcritPair sLam (Cert.alphaKJNum k j) (Cert.kRemNum k j)
              (lbs.getD j 0) (ms.getD j #[]) (lbs.getD j 0) 2 0 acc.1 acc.2) (0, 0)
        (pn.1 : ℝ) ≤ (sLam : ℝ) * ∑ j ∈ range n, ((Cert.alphaKJNum k j : ℝ) / 210) *
            ∑ q ∈ Icc 2 (lbs.getD j 0), W j q * Real.log (((q : ℝ) + 1) / (q : ℝ)) ∧
        (20 : ℝ) * (Cert.baseDW : ℝ) * ∑ j ∈ range n, ((Cert.kRemNum k j : ℝ) / 20) *
            ∑ q ∈ Icc 2 (lbs.getD j 0 + 1),
              (q : ℝ) * |W j q - (if q = 2 then 0 else W j (q - 1))| ≤ (pn.2 : ℝ) := by
      intro n; induction n with
      | zero => simp
      | succ n ihn =>
        intro hn
        set acc0 := (List.range n).foldl
          (fun (acc : ℕ × ℕ) j ↦
            Cert.accumSubcritPair sLam (Cert.alphaKJNum k j) (Cert.kRemNum k j)
              (lbs.getD j 0) (ms.getD j #[]) (lbs.getD j 0) 2 0 acc.1 acc.2) (0, 0)
        obtain ⟨ih1, ih2⟩ := ihn (by omega)
        have hstep := accumSubcritPair_sound sLam (Cert.alphaKJNum k n) (Cert.kRemNum k n)
          (lbs.getD n 0) (ms.getD n #[]) (lbs.getD n 0) 2 0 acc0.1 acc0.2
          (by decide) (by omega) (by simp)
        have hw_eq : ∀ q, ((if 2 ≤ q ∧ q ≤ lbs.getD n 0 then (ms.getD n #[]).getD q 0
            else 0 : ℕ) : ℝ) / (Cert.baseDW : ℝ) = W n q := fun q ↦ (hW n (by omega) q).symm
        dsimp only at hstep; simp_rw [hw_eq] at hstep
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          sum_range_succ]
        refine ⟨hstep.1.trans (by rw [mul_add, ← mul_assoc]; linarith), ?_⟩
        calc
          _ = (20 : ℝ) * (Cert.baseDW : ℝ) * (∑ j ∈ range n, ((Cert.kRemNum k j : ℝ) / 20) *
                ∑ q ∈ Icc 2 (lbs.getD j 0 + 1),
                  (q : ℝ) * |W j q - (if q = 2 then 0 else W j (q - 1))|) +
              (Cert.baseDW : ℝ) * (Cert.kRemNum k n : ℝ) *
                ∑ q ∈ Icc 2 (lbs.getD n 0 + 1),
                  (q : ℝ) * |W n q - (if q = 2 then 0 else W n (q - 1))| := by ring
          _ ≤ _ := (add_le_add ih2 le_rfl).trans hstep.2
    obtain ⟨hlam_le, hctv_ge⟩ := hfold (k + 1) le_rfl
    intro b hb
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsLam_pos : (0 : ℝ) < (sLam : ℝ) := Nat.cast_pos.mpr hsLam
    have hDW_pos : (0 : ℝ) < (Cert.baseDW : ℝ) := Nat.cast_pos.mpr baseDW_pos
    rw [baseDualA_split_levels]
    have hsum_lo : (∑ j ∈ range (k + 1), ((Cert.alphaKJNum k j : ℝ) / 210) *
          ∑ q ∈ Icc 2 (lbs.getD j 0), W j q * Real.log (((q : ℝ) + 1) / (q : ℝ))) -
        (∑ j ∈ range (k + 1), ((Cert.kRemNum k j : ℝ) / 20) *
          ∑ q ∈ Icc 2 (lbs.getD j 0 + 1),
            (q : ℝ) * |W j q - (if q = 2 then 0 else W j (q - 1))|) / (b : ℝ) ≤
        ∑ j ∈ range (k + 1),
          ∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ min k (Cert.beta4 u) = j),
            W j (b / u) / (u : ℝ) := by
      rw [sum_div, ← sum_sub_distrib]
      refine sum_le_sum fun j hj ↦ ?_
      have hjl : j < k + 1 := mem_range.mp hj
      have hab := baseDualA_single_level_approx (k := k) (j := j) (lbj := lbs.getD j 0) (b := b)
        (by omega) (by omega) ((hokThr j hjl).trans hb.le) (W j)
        (fun q hq ↦ by rw [hW j (by omega) q, if_neg (by omega)]; simp)
      linarith [(abs_le.mp hab).1]
    refine le_trans ?_ hsum_lo
    have hctv_lt : (pair.2 : ℝ) * (sLam : ℝ) <
        20 * (Cert.baseDW : ℝ) * (b : ℝ) * ((pair.1 : ℝ) - (sLam : ℝ)) := by
      have h1 : pair.2 * sLam < 20 * Cert.baseDW * b * (pair.1 - sLam) :=
        lt_of_lt_of_le hlt_ctv (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb.le))
      have h1' : (pair.2 : ℝ) * (sLam : ℝ) <
          20 * (Cert.baseDW : ℝ) * (b : ℝ) * (((pair.1 - sLam : ℕ) : ℝ)) := by exact_mod_cast h1
      rwa [Nat.cast_sub (by omega : sLam ≤ pair.1)] at h1'
    have hlam' : (pair.1 : ℝ) / (sLam : ℝ) ≤
        ∑ j ∈ range (k + 1), ((Cert.alphaKJNum k j : ℝ) / 210) *
          ∑ q ∈ Icc 2 (lbs.getD j 0), W j q * Real.log (((q : ℝ) + 1) / (q : ℝ)) :=
      (div_le_iff₀ hsLam_pos).mpr (by linarith)
    have hctv' : (∑ j ∈ range (k + 1), ((Cert.kRemNum k j : ℝ) / 20) *
          ∑ q ∈ Icc 2 (lbs.getD j 0 + 1),
            (q : ℝ) * |W j q - (if q = 2 then 0 else W j (q - 1))|) / (b : ℝ) ≤
        (pair.2 : ℝ) / (20 * (Cert.baseDW : ℝ) * (b : ℝ)) := by
      rw [div_le_div_iff₀ hb_pos (by positivity)]
      have : (20 * (Cert.baseDW : ℝ)) *
          (∑ j ∈ range (k + 1), ((Cert.kRemNum k j : ℝ) / 20) *
            ∑ q ∈ Icc 2 (lbs.getD j 0 + 1),
              (q : ℝ) * |W j q - (if q = 2 then 0 else W j (q - 1))|) ≤ (pair.2 : ℝ) := hctv_ge
      nlinarith
    have hgt1 :
        1 ≤ (pair.1 : ℝ) / (sLam : ℝ) - (pair.2 : ℝ) / (20 * (Cert.baseDW : ℝ) * (b : ℝ)) := by
      have : (pair.2 : ℝ) / (20 * (Cert.baseDW : ℝ) * (b : ℝ)) ≤
          ((pair.1 : ℝ) - (sLam : ℝ)) / (sLam : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hsLam_pos]; linarith
      rw [sub_div, div_self hsLam_pos.ne'] at this; linarith
    linarith

private lemma accumLevel4Stats_sound (sLam aJ k4J lbj : ℕ) (hsLam : 0 < sLam) (mj : Array ℕ) :
    let m (q : ℕ) : ℕ := if 2 ≤ q ∧ q ≤ lbj then mj.getD q 0 else 0
    let w (q : ℕ) : ℝ := (m q : ℝ) / (Cert.baseDW : ℝ)
    ∀ (rem q prv llo lhi ctv cw : ℕ),
      2 ≤ q → q + rem = lbj + 2 →
      prv = (if q = 2 then 0 else m (q - 1)) →
      let out := Cert.accumLevel4Stats sLam aJ k4J lbj mj rem q prv llo lhi ctv cw
      (out.1 : ℝ) ≤ (llo : ℝ) + (sLam : ℝ) * ((aJ : ℝ) / 210) *
          ∑ t ∈ Icc q lbj, w t * Real.log (((t : ℝ) + 1) / (t : ℝ)) ∧
      (lhi : ℝ) + (sLam : ℝ) * ((aJ : ℝ) / 210) *
          ∑ t ∈ Icc q lbj, w t * Real.log (((t : ℝ) + 1) / (t : ℝ)) ≤ (out.2.1 : ℝ) ∧
      (ctv : ℝ) + (Cert.baseDW : ℝ) * (k4J : ℝ) *
          ∑ t ∈ Icc q (lbj + 1), (t : ℝ) * |w t - (if t = 2 then 0 else w (t - 1))| ≤
        (out.2.2.1 : ℝ) ∧
      (cw : ℝ) + 210 * (Cert.baseDW : ℝ) * ((aJ : ℝ) / 210) *
          ∑ t ∈ Icc q lbj, ((t : ℝ) + 1) * w t ≤ (out.2.2.2 : ℝ) := by
  intro m w rem
  induction rem with
  | zero =>
    intro q _ llo lhi ctv cw _ hqrem _
    simp [Cert.accumLevel4Stats, Icc_eq_empty (by omega : ¬q ≤ lbj),
      Icc_eq_empty (by omega : ¬q ≤ lbj + 1)]
  | succ rem ih =>
    intro q prv llo lhi ctv cw hq2 hqrem hprv
    set cur := if q ≤ lbj then mj.getD q 0 else 0
    have hcur_eq : cur = m q := by dsimp only [cur, m]; simp [hq2]
    set den := 210 * Cert.baseDW
    have hden_pos : 0 < den := Nat.mul_pos (by decide) baseDW_pos
    have hDW_pos : (0 : ℝ) < (Cert.baseDW : ℝ) := Nat.cast_pos.mpr baseDW_pos
    set triple := if 0 < cur then
      (llo + (Cert.logStepLo q sLam * (aJ * cur)) / den,
       lhi + Cert.ceilDiv (Cert.logStepHi q sLam * (aJ * cur)) den,
       cw + aJ * (q + 1) * cur) else (llo, lhi, cw)
    set ctv' := ctv + k4J * q * Cert.natAbsDiff cur prv
    have hih := ih (q + 1) cur triple.1 triple.2.1 ctv' triple.2.2 (by omega) (by omega)
      (by simp [show q + 1 ≠ 2 by omega, hcur_eq])
    simp only [Cert.accumLevel4Stats]
    have hstep :
        (triple.1 : ℝ) ≤ (llo : ℝ) + (sLam : ℝ) * ((aJ : ℝ) / 210) *
          (if q ≤ lbj then w q * Real.log (((q : ℝ) + 1) / (q : ℝ)) else 0) ∧
        (lhi : ℝ) + (sLam : ℝ) * ((aJ : ℝ) / 210) *
          (if q ≤ lbj then w q * Real.log (((q : ℝ) + 1) / (q : ℝ)) else 0) ≤ (triple.2.1 : ℝ) ∧
        (cw : ℝ) + 210 * (Cert.baseDW : ℝ) * ((aJ : ℝ) / 210) *
          (if q ≤ lbj then ((q : ℝ) + 1) * w q else 0) ≤ (triple.2.2 : ℝ) := by
      dsimp only [triple]
      by_cases hc : 0 < cur
      · have hqlb : q ≤ lbj := by by_contra h; simp [cur, h] at hc
        simp only [hc, hqlb, ↓reduceIte, Nat.cast_add]
        have hlo := logStepLo_le (q := q) (by omega) sLam
        have hhi := le_logStepHi (q := q) (by omega) sLam
        rw [Nat.cast_add, Nat.cast_one] at hlo hhi
        have hd1 := nat_div_le_real (Cert.logStepLo q sLam * (aJ * cur)) den
        have hd2 := real_le_ceilDiv (Cert.logStepHi q sLam * (aJ * cur)) hden_pos
        push_cast [den] at hd1 hd2
        have halg (L : ℝ) : L * ((aJ : ℝ) * (cur : ℝ)) / (210 * (Cert.baseDW : ℝ)) =
            ((aJ : ℝ) / 210) * w q * L := by dsimp only [w]; rw [← hcur_eq]; ring
        refine ⟨add_le_add le_rfl (hd1.trans ?_), add_le_add le_rfl (le_trans ?_ hd2), ?_⟩
        · rw [halg]
          exact (mul_le_mul_of_nonneg_left hlo (by positivity)).trans_eq (by ring)
        · rw [halg]
          exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hhi (by positivity))
        · have : 210 * (Cert.baseDW : ℝ) * ((aJ : ℝ) / 210) * (((q : ℝ) + 1) * w q) =
              ((aJ * (q + 1) * cur : ℕ) : ℝ) := by
            dsimp only [w]; rw [← hcur_eq]; push_cast; field_simp
          linarith
      · have hc0 : cur = 0 := by omega
        have hw0 : w q = 0 := by dsimp only [w]; rw [← hcur_eq, hc0]; simp
        simp [hc, hw0]
    have hctv_step : (ctv' : ℝ) = (ctv : ℝ) + (Cert.baseDW : ℝ) * (k4J : ℝ) *
        ((q : ℝ) * |w q - (if q = 2 then 0 else w (q - 1))|) := by
      have hprv_w : (prv : ℝ) / (Cert.baseDW : ℝ) = if q = 2 then 0 else w (q - 1) := by
        rw [hprv]; split_ifs <;> simp [w]
      have hdiff : (Cert.natAbsDiff cur prv : ℝ) =
          (Cert.baseDW : ℝ) * |w q - (if q = 2 then 0 else w (q - 1))| := by
        rw [natAbsDiff_cast, ← hprv_w, show w q = (cur : ℝ) / (Cert.baseDW : ℝ) by rw [hcur_eq],
          ← sub_div, abs_div, abs_of_pos hDW_pos, mul_div_cancel₀ _ hDW_pos.ne']
      dsimp only [ctv']; push_cast; rw [hdiff]; ring
    have hsum_q (g : ℕ → ℝ) :
        (if q ≤ lbj then g q else 0) + (∑ t ∈ Icc (q + 1) lbj, g t) = ∑ t ∈ Icc q lbj, g t := by
      by_cases hqlb : q ≤ lbj
      · rw [if_pos hqlb, ← insert_Icc_add_one_left_eq_Icc hqlb, sum_insert (by simp)]
      · rw [if_neg hqlb, Icc_eq_empty hqlb, Icc_eq_empty (by omega)]; simp
    have hsum_tv : (q : ℝ) * |w q - (if q = 2 then 0 else w (q - 1))| +
        (∑ t ∈ Icc (q + 1) (lbj + 1), (t : ℝ) * |w t - (if t = 2 then 0 else w (t - 1))|) =
        ∑ t ∈ Icc q (lbj + 1), (t : ℝ) * |w t - (if t = 2 then 0 else w (t - 1))| := by
      rw [← insert_Icc_add_one_left_eq_Icc (by omega : q ≤ lbj + 1), sum_insert (by simp)]
    have _ := hsLam
    refine ⟨hih.1.trans (by rw [← hsum_q]; linarith [hstep.1]),
      (by rw [← hsum_q]; linarith [hstep.2.1, hih.2.1]),
      (by rw [← hsum_tv, mul_add, ← add_assoc, ← hctv_step]; exact hih.2.2.1),
      (by rw [← hsum_q]; linarith [hstep.2.2, hih.2.2.2])⟩

private lemma accumLevel0Rate_sound (sLam lb0 : ℕ) (m0 : Array ℕ) :
    let w0 (q : ℕ) : ℝ :=
      ((if 2 ≤ q ∧ q ≤ lb0 then m0.getD q 0 else 0 : ℕ) : ℝ) / (Cert.baseDW : ℝ)
    ∀ (rem q i0 cw0 : ℕ),
      2 ≤ q → (rem = 0 → lb0 < q) → (0 < rem → q + rem = lb0 + 1) →
      let out := Cert.accumLevel0Rate sLam m0 rem q i0 cw0
      (i0 : ℝ) + (sLam : ℝ) * ∑ t ∈ Icc q lb0, w0 t * Real.log (((t : ℝ) + 1) / (t : ℝ)) ≤
        (out.1 : ℝ) ∧
      (cw0 : ℝ) + (Cert.baseDW : ℝ) * ∑ t ∈ Icc q lb0, ((t : ℝ) + 1) * w0 t ≤ (out.2 : ℝ) := by
  intro w0 rem
  induction rem with
  | zero =>
    intro q i0 cw0 _ h0 _
    simp [Cert.accumLevel0Rate, Icc_eq_empty (not_le_of_gt (h0 rfl))]
  | succ rem ih =>
    intro q i0 cw0 hq2 _ hpos
    have hqrem : q + (rem + 1) = lb0 + 1 := hpos (Nat.succ_pos _)
    have hqlb : q ≤ lb0 := by omega
    set cur := m0.getD q 0
    have hw_eq : w0 q = (cur : ℝ) / (Cert.baseDW : ℝ) := by simp [w0, hq2, hqlb, cur]
    have hDW_pos : (0 : ℝ) < (Cert.baseDW : ℝ) := Nat.cast_pos.mpr baseDW_pos
    set pair := if 0 < cur then
      (i0 + Cert.ceilDiv (Cert.logStepHi q sLam * cur) Cert.baseDW, cw0 + (q + 1) * cur)
      else (i0, cw0)
    have hih := ih (q + 1) pair.1 pair.2 (by omega) (fun h ↦ by omega) (fun _ ↦ by omega)
    simp only [Cert.accumLevel0Rate]
    have hstep : (i0 : ℝ) + (sLam : ℝ) * (w0 q * Real.log (((q : ℝ) + 1) / (q : ℝ))) ≤
          (pair.1 : ℝ) ∧
        (cw0 : ℝ) + (Cert.baseDW : ℝ) * (((q : ℝ) + 1) * w0 q) ≤ (pair.2 : ℝ) := by
      dsimp only [pair]
      by_cases hc : 0 < cur
      · simp only [hc, ↓reduceIte, Nat.cast_add]
        have hhi := le_logStepHi (q := q) (by omega) sLam
        rw [Nat.cast_add, Nat.cast_one] at hhi
        have hd := real_le_ceilDiv (Cert.logStepHi q sLam * cur) baseDW_pos
        push_cast at hd
        refine ⟨add_le_add le_rfl (le_trans ?_ hd), ?_⟩
        · rw [hw_eq]
          calc
            (sLam : ℝ) * ((cur : ℝ) / (Cert.baseDW : ℝ) * Real.log (((q : ℝ) + 1) / (q : ℝ)))
              = ((sLam : ℝ) * Real.log (((q : ℝ) + 1) / (q : ℝ))) * (cur : ℝ) / (Cert.baseDW : ℝ) :=
                by ring
            _ ≤ (Cert.logStepHi q sLam : ℝ) * (cur : ℝ) / (Cert.baseDW : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hhi (by positivity))
                  hDW_pos.le
        · rw [hw_eq]
          have : (Cert.baseDW : ℝ) * (((q : ℝ) + 1) * ((cur : ℝ) / (Cert.baseDW : ℝ))) =
              (((q + 1) * cur : ℕ) : ℝ) := by push_cast; field_simp
          linarith
      · have hc0 : cur = 0 := by omega
        simp [hw_eq, hc0]
    have hsplit (g : ℕ → ℝ) :
        g q + (∑ t ∈ Icc (q + 1) lb0, g t) = ∑ t ∈ Icc q lb0, g t := by
      rw [← insert_Icc_add_one_left_eq_Icc hqlb, sum_insert (by simp)]
    exact ⟨by rw [← hsplit]; linarith [hstep.1, hih.1],
      by rw [← hsplit]; linarith [hstep.2, hih.2]⟩

/-! #### `buildTruncLoop`, segment scatter, `checkOneSegment`, and `sweepSegmentsLoop` soundness -/

private def wQ0Spec (qLim : ℕ) (mkFn : ℕ → ℕ → ℕ) (wQ0 : Array (ℕ × ℕ × ℕ)) : Prop :=
  (∀ i, (hi : i < wQ0.size) →
    let e := wQ0[i]
    2 ≤ e.1 ∧ e.1 < qLim ∧ e.2.1 < 5 ∧ e.2.2 = mkFn e.2.1 e.1) ∧
  (∀ i1 i2, (h1 : i1 < wQ0.size) → (h2 : i2 < wQ0.size) → i1 ≠ i2 →
    ((wQ0[i1]).1, (wQ0[i1]).2.1) ≠ ((wQ0[i2]).1, (wQ0[i2]).2.1))

private lemma buildTruncInner_sound (q : ℕ) (hq2 : 2 ≤ q)
    (lbs : Array ℕ) (ms : Array (Array ℕ))
    (mkFn : ℕ → ℕ → ℕ) (W : ℕ → ℕ → ℝ)
    (hmk : ∀ j < 5, ∀ t, mkFn j t =
      if 2 ≤ t ∧ t ≤ lbs.getD j 0 then (ms.getD j #[]).getD t 0 else 0)
    (hW : ∀ j < 5, ∀ t, W j t = (mkFn j t : ℝ) / (Cert.baseDW : ℝ))
    (rl rc : ℕ) (wQ0 : Array (ℕ × ℕ × ℕ)) (hw : wQ0Spec q mkFn wQ0) :
    let st := (List.range 5).foldl
      (fun (st : ℕ × ℕ × ℕ × Array (ℕ × ℕ × ℕ)) j ↦
        let lbj := lbs.getD j 0
        let mj := ms.getD j #[]
        let cur := if q ≤ lbj then mj.getD q 0 else 0
        let prv := if 3 ≤ q && q - 1 ≤ lbj then mj.getD (q - 1) 0 else 0
        let p1 := if 0 < cur then
          (st.1 + Cert.logStepLo q (Cert.alphaBaseNum j * cur * Cert.baseSU) / 210,
           st.2.2.2.push (q, j, cur)) else (st.1, st.2.2.2)
        let k4j := Cert.kRemNum 4 j
        (p1.1, st.2.1 + k4j * q * Cert.natAbsDiff cur prv,
         st.2.2.1 + k4j * (q + 1) * cur, p1.2))
      (rl, rc, 0, wQ0)
    (st.1 : ℝ) ≤ (rl : ℝ) + (Cert.baseONE : ℝ) *
        ∑ j ∈ range 5, alphaBase j * (W j q * Real.log (((q : ℝ) + 1) / (q : ℝ))) ∧
    (rc : ℝ) + 20 * (Cert.baseDW : ℝ) *
        ∑ j ∈ range 5, ((Cert.kRemNum 4 j : ℝ) / 20) *
          ((q : ℝ) * |W j q - (if q = 2 then 0 else W j (q - 1))|) ≤ (st.2.1 : ℝ) ∧
    20 * (Cert.baseDW : ℝ) *
        ∑ j ∈ range 5, ((Cert.kRemNum 4 j : ℝ) / 20) * (((q + 1 : ℕ) : ℝ) * |W j q|) ≤
      (st.2.2.1 : ℝ) ∧
    wQ0Spec (q + 1) mkFn st.2.2.2 := by
  have hDW_pos : (0 : ℝ) < (Cert.baseDW : ℝ) := Nat.cast_pos.mpr baseDW_pos
  suffices h : ∀ n ≤ 5,
      let st := (List.range n).foldl
        (fun (st : ℕ × ℕ × ℕ × Array (ℕ × ℕ × ℕ)) j ↦
          let lbj := lbs.getD j 0
          let mj := ms.getD j #[]
          let cur := if q ≤ lbj then mj.getD q 0 else 0
          let prv := if 3 ≤ q && q - 1 ≤ lbj then mj.getD (q - 1) 0 else 0
          let p1 := if 0 < cur then
            (st.1 + Cert.logStepLo q (Cert.alphaBaseNum j * cur * Cert.baseSU) / 210,
             st.2.2.2.push (q, j, cur)) else (st.1, st.2.2.2)
          let k4j := Cert.kRemNum 4 j
          (p1.1, st.2.1 + k4j * q * Cert.natAbsDiff cur prv,
           st.2.2.1 + k4j * (q + 1) * cur, p1.2))
        (rl, rc, 0, wQ0)
      (st.1 : ℝ) ≤ (rl : ℝ) + (Cert.baseONE : ℝ) *
          ∑ j ∈ range n, alphaBase j * (W j q * Real.log (((q : ℝ) + 1) / (q : ℝ))) ∧
      (rc : ℝ) + 20 * (Cert.baseDW : ℝ) *
          ∑ j ∈ range n, ((Cert.kRemNum 4 j : ℝ) / 20) *
            ((q : ℝ) * |W j q - (if q = 2 then 0 else W j (q - 1))|) ≤ (st.2.1 : ℝ) ∧
      20 * (Cert.baseDW : ℝ) *
          ∑ j ∈ range n, ((Cert.kRemNum 4 j : ℝ) / 20) * (((q + 1 : ℕ) : ℝ) * |W j q|) ≤
        (st.2.2.1 : ℝ) ∧
      (∀ i, (hi : i < st.2.2.2.size) →
        let e := st.2.2.2[i]
        2 ≤ e.1 ∧ (e.1 < q ∨ (e.1 = q ∧ e.2.1 < n)) ∧ e.2.1 < 5 ∧ e.2.2 = mkFn e.2.1 e.1) ∧
      (∀ i1 i2, (h1 : i1 < st.2.2.2.size) → (h2 : i2 < st.2.2.2.size) → i1 ≠ i2 →
        ((st.2.2.2[i1]).1, (st.2.2.2[i1]).2.1) ≠ ((st.2.2.2[i2]).1, (st.2.2.2[i2]).2.1)) by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h 5 le_rfl
    exact ⟨h1, h2, h3, fun i hi ↦ by
      obtain ⟨a, b, c, d⟩ := h4 i hi; exact ⟨a, by omega, c, d⟩, h5⟩
  intro n; induction n with
  | zero =>
    intro _
    simp only [List.range_zero, List.foldl_nil, range_zero, sum_empty, mul_zero, add_zero, le_rfl,
      Nat.cast_zero, true_and]
    exact ⟨fun i hi ↦ ⟨(hw.1 i hi).1, Or.inl (hw.1 i hi).2.1, (hw.1 i hi).2.2.1,
      (hw.1 i hi).2.2.2⟩, hw.2⟩
  | succ n ihn =>
    intro hn
    have hnl : n < 5 := by omega
    obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := ihn (by omega)
    set lbj := lbs.getD n 0
    set mj := ms.getD n #[]
    set cur := if q ≤ lbj then mj.getD q 0 else 0
    set prv := if 3 ≤ q && q - 1 ≤ lbj then mj.getD (q - 1) 0 else 0
    have hcur_mk : cur = mkFn n q := by rw [hmk n hnl q]; simp [cur, lbj, mj, hq2]
    have hcur_w : W n q = (cur : ℝ) / (Cert.baseDW : ℝ) := by rw [hW n hnl q, hcur_mk]
    have hprv_w : (if q = 2 then 0 else W n (q - 1)) = (prv : ℝ) / (Cert.baseDW : ℝ) := by
      by_cases hq_eq : q = 2
      · subst hq_eq; simp [prv]
      · rw [if_neg hq_eq, hW n hnl (q - 1), hmk n hnl (q - 1)]
        have h3 : 3 ≤ q := by omega
        have h2 : 2 ≤ q - 1 := by omega
        have hprv_eq : prv = if q - 1 ≤ lbj then mj.getD (q - 1) 0 else 0 := by
          dsimp only [prv]
          by_cases hle' : q - 1 ≤ lbj
          · have hc' : (3 ≤ q && q - 1 ≤ lbj) = true := by simp [h3, hle']
            rw [if_pos hc', if_pos hle']
          · have hc' : ¬(3 ≤ q && q - 1 ≤ lbj) = true := by simp [hle']
            rw [if_neg hc', if_neg hle']
        rw [hprv_eq]
        by_cases hle' : q - 1 ≤ lbj
        · rw [if_pos ⟨h2, hle'⟩, if_pos hle']
        · rw [if_neg (by omega), if_neg hle']
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, sum_range_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hc : 0 < cur
      · rw [if_pos hc, Nat.cast_add]
        have hd := nat_div_le_real
          (Cert.logStepLo q (Cert.alphaBaseNum n * cur * Cert.baseSU)) 210
        have hlo := logStepLo_le (q := q) (by omega) (Cert.alphaBaseNum n * cur * Cert.baseSU)
        rw [Nat.cast_add, Nat.cast_one] at hlo
        have hterm : ((Cert.logStepLo q (Cert.alphaBaseNum n * cur * Cert.baseSU) / 210 : ℕ) :
              ℝ) ≤ (Cert.baseONE : ℝ) *
            (alphaBase n * (W n q * Real.log (((q : ℝ) + 1) / (q : ℝ)))) := by
          refine hd.trans ((div_le_div_of_nonneg_right hlo (by norm_num)).trans_eq ?_)
          rw [baseONE_eq, hcur_w]; unfold alphaBase; push_cast; field_simp
        rw [mul_add]; linarith
      · have hc0 : cur = 0 := by omega
        rw [if_neg hc]
        simp only [hcur_w, hc0, Nat.cast_zero, zero_div, zero_mul, mul_zero, add_zero]
        exact ih1
    · rw [Nat.cast_add, mul_add]
      have hdiff : (((Cert.kRemNum 4 n * q * Cert.natAbsDiff cur prv : ℕ) : ℝ)) =
          20 * (Cert.baseDW : ℝ) * (((Cert.kRemNum 4 n : ℝ) / 20) *
            ((q : ℝ) * |W n q - (if q = 2 then 0 else W n (q - 1))|)) := by
        push_cast; rw [natAbsDiff_cast, hcur_w, hprv_w, ← sub_div, abs_div, abs_of_pos hDW_pos]
        field_simp
      linarith
    · rw [mul_add]
      have hbt : (((Cert.kRemNum 4 n * (q + 1) * cur : ℕ) : ℝ)) =
          20 * (Cert.baseDW : ℝ) * (((Cert.kRemNum 4 n : ℝ) / 20) *
            (((q + 1 : ℕ) : ℝ) * |W n q|)) := by
        rw [hcur_w, abs_of_nonneg (by positivity)]; push_cast; field_simp
      exact (add_le_add ih3 (le_of_eq hbt.symm)).trans_eq (Nat.cast_add _ _).symm
    · have hpush_ok (arr : Array (ℕ × ℕ × ℕ))
          (h4 : ∀ i, (hi : i < arr.size) →
            let e := arr[i]
            2 ≤ e.1 ∧ (e.1 < q ∨ (e.1 = q ∧ e.2.1 < n)) ∧ e.2.1 < 5 ∧ e.2.2 = mkFn e.2.1 e.1)
          (h5 : ∀ i1 i2, (h1 : i1 < arr.size) → (h2 : i2 < arr.size) → i1 ≠ i2 →
            ((arr[i1]).1, (arr[i1]).2.1) ≠ ((arr[i2]).1, (arr[i2]).2.1))
          (a1 a2 : ℕ) :
          let arr' := (if 0 < cur then (a1, arr.push (q, n, cur)) else (a2, arr)).2
          (∀ i, (hi : i < arr'.size) →
            let e := arr'[i]
            2 ≤ e.1 ∧ (e.1 < q ∨ (e.1 = q ∧ e.2.1 < n + 1)) ∧
              e.2.1 < 5 ∧ e.2.2 = mkFn e.2.1 e.1) ∧
          (∀ i1 i2, (h1 : i1 < arr'.size) → (h2 : i2 < arr'.size) → i1 ≠ i2 →
            ((arr'[i1]).1, (arr'[i1]).2.1) ≠ ((arr'[i2]).1, (arr'[i2]).2.1)) := by
        by_cases hc : 0 < cur
        · dsimp only; simp only [if_pos hc]
          refine ⟨fun i hi ↦ ?_, fun i1 i2 h1 h2 hne ↦ ?_⟩
          · rw [Array.size_push] at hi
            by_cases hilt : i < arr.size
            · simp only [Array.getElem_push_lt hilt]
              obtain ⟨a, b, c, d⟩ := h4 i hilt
              exact ⟨a, b.imp id fun ⟨e1, e2⟩ ↦ ⟨e1, by omega⟩, c, d⟩
            · have heq : i = arr.size := by omega
              subst heq; simp [Array.getElem_push_eq, hq2, hnl, hcur_mk]
          · rw [Array.size_push] at h1 h2
            by_cases h1lt : i1 < arr.size <;> by_cases h2lt : i2 < arr.size
            · simp only [Array.getElem_push_lt h1lt, Array.getElem_push_lt h2lt]
              exact h5 i1 i2 h1lt h2lt hne
            · have he2 : i2 = arr.size := by omega
              subst he2; simp only [Array.getElem_push_lt h1lt, Array.getElem_push_eq, ne_eq,
                Prod.mk.injEq, not_and]
              intro _; have := (h4 i1 h1lt).2.1; omega
            · have he1 : i1 = arr.size := by omega
              subst he1; simp only [Array.getElem_push_eq, Array.getElem_push_lt h2lt, ne_eq,
                Prod.mk.injEq, not_and]
              intro _; have := (h4 i2 h2lt).2.1; omega
            · omega
        · dsimp only; simp only [if_neg hc]
          exact ⟨fun i hi ↦ by
            obtain ⟨a, b, c, d⟩ := h4 i hi
            exact ⟨a, b.imp id fun ⟨e1, e2⟩ ↦ ⟨e1, by omega⟩, c, d⟩, h5⟩
      exact hpush_ok _ ih4 ih5 _ _

private lemma buildTruncLoop_sound (q0 : ℕ) (lbs : Array ℕ) (ms : Array (Array ℕ))
    (mkFn : ℕ → ℕ → ℕ) (W : ℕ → ℕ → ℝ)
    (hmk : ∀ j < 5, ∀ t, mkFn j t =
      if 2 ≤ t ∧ t ≤ lbs.getD j 0 then (ms.getD j #[]).getD t 0 else 0)
    (hW : ∀ j < 5, ∀ t, W j t = (mkFn j t : ℝ) / (Cert.baseDW : ℝ)) :
    ∀ (rem q rl rc : ℕ) (lamH ctvH qStart : Array ℕ) (wQ0 : Array (ℕ × ℕ × ℕ)),
      2 ≤ q → q + rem = q0 + 1 →
      lamH.size = q0 + 1 → ctvH.size = q0 + 1 →
      (rl : ℝ) ≤ (Cert.baseONE : ℝ) *
        ∑ j ∈ range 5, alphaBase j *
          ∑ t ∈ Icc 2 (q - 1), W j t * Real.log (((t : ℝ) + 1) / (t : ℝ)) →
      20 * (Cert.baseDW : ℝ) *
        ∑ j ∈ range 5, ((Cert.kRemNum 4 j : ℝ) / 20) *
          ∑ t ∈ Icc 2 (q - 1), (t : ℝ) * |W j t - (if t = 2 then 0 else W j (t - 1))| ≤
        (rc : ℝ) →
      (∀ Q ∈ Icc 2 (q - 1),
        (lamH.getD Q 0 : ℝ) ≤ (Cert.baseONE : ℝ) *
          ∑ j ∈ range 5, alphaBase j *
            ∑ t ∈ Icc 2 Q, W j t * Real.log (((t : ℝ) + 1) / (t : ℝ)) ∧
        20 * (Cert.baseDW : ℝ) *
          ∑ j ∈ range 5, ((Cert.kRemNum 4 j : ℝ) / 20) *
            ((∑ t ∈ Icc 2 Q, (t : ℝ) * |W j t - (if t = 2 then 0 else W j (t - 1))|) +
              ((Q + 1 : ℕ) : ℝ) * |W j Q|) ≤ (ctvH.getD Q 0 : ℝ)) →
      wQ0Spec q mkFn wQ0 →
      let out := Cert.buildTruncLoop lbs ms rem q rl rc lamH ctvH qStart wQ0
      (∀ Q ∈ Icc 2 q0,
        (out.1.getD Q 0 : ℝ) ≤ (Cert.baseONE : ℝ) *
          ∑ j ∈ range 5, alphaBase j *
            ∑ t ∈ Icc 2 Q, W j t * Real.log (((t : ℝ) + 1) / (t : ℝ)) ∧
        20 * (Cert.baseDW : ℝ) *
          ∑ j ∈ range 5, ((Cert.kRemNum 4 j : ℝ) / 20) *
            ((∑ t ∈ Icc 2 Q, (t : ℝ) * |W j t - (if t = 2 then 0 else W j (t - 1))|) +
              ((Q + 1 : ℕ) : ℝ) * |W j Q|) ≤ (out.2.1.getD Q 0 : ℝ)) ∧
      wQ0Spec (q0 + 1) mkFn out.2.2.2 := by
  intro rem
  induction rem with
  | zero =>
    intro q _ _ lamH ctvH qStart wQ0 _ hqrem _ _ _ _ hprev hw
    have hq_eq : q = q0 + 1 := by omega
    subst hq_eq
    rw [Nat.add_sub_cancel] at hprev
    exact ⟨hprev, hw⟩
  | succ rem ih =>
    intro q rl rc lamH ctvH qStart wQ0 hq2 hqrem hlsz hcsz hrl hrc hprev hw
    have hq_le : q ≤ q0 := by omega
    have hbi := buildTruncInner_sound q hq2 lbs ms mkFn W hmk hW rl rc wQ0 hw
    rcases hbi with ⟨hs1, hs2, hs3, hsw⟩
    have hadd_q (g : ℕ → ℕ → ℝ) (j : ℕ) :
        (∑ t ∈ Icc 2 (q - 1), g j t) + g j q = ∑ t ∈ Icc 2 q, g j t := by
      rcases eq_or_lt_of_le hq2 with rfl | hq3
      · simp
      · have h1 : q - 1 + 1 = q := by omega
        have hs := (sum_Icc_succ_top (a := 2) (b := q - 1) (by omega) (g j)).symm
        rwa [h1] at hs
    have hrl' : _ ≤ (Cert.baseONE : ℝ) * ∑ j ∈ range 5, alphaBase j *
        ∑ t ∈ Icc 2 q, W j t * Real.log (((t : ℝ) + 1) / (t : ℝ)) :=
      hs1.trans (le_trans (add_le_add hrl le_rfl) (le_of_eq (by
        rw [← mul_add, ← sum_add_distrib]
        refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
        rw [← mul_add, hadd_q (fun j t ↦ W j t * Real.log (((t : ℝ) + 1) / (t : ℝ))) j])))
    have hrc' : 20 * (Cert.baseDW : ℝ) * ∑ j ∈ range 5, ((Cert.kRemNum 4 j : ℝ) / 20) *
        ∑ t ∈ Icc 2 q, (t : ℝ) * |W j t - (if t = 2 then 0 else W j (t - 1))| ≤ _ :=
      le_trans (le_trans (le_of_eq (by
        rw [← mul_add, ← sum_add_distrib]
        refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
        rw [← mul_add,
          hadd_q (fun j t ↦ (t : ℝ) * |W j t - (if t = 2 then 0 else W j (t - 1))|) j]))
        (add_le_add hrc le_rfl)) hs2
    simp only [Cert.buildTruncLoop]
    refine ih (q + 1) _ _ _ _ _ _ (by omega) (by omega) (by simp [hlsz]) (by simp [hcsz])
      (by simpa only [Nat.add_sub_cancel] using hrl')
      (by simpa only [Nat.add_sub_cancel] using hrc') (fun Q hQ ↦ ?_) hsw
    simp only [Nat.add_sub_cancel] at hQ
    obtain ⟨hQ2, hQq⟩ := mem_Icc.mp hQ
    have hQ_sz : Q < q0 + 1 := by omega
    rcases eq_or_lt_of_le hQq with rfl | hQlt
    · have hget_l : ∀ v : ℕ, (lamH.setIfInBounds Q v).getD Q 0 = v := fun v ↦ by
        rw [Array.getD_eq_getD_getElem?,
          Array.getElem?_setIfInBounds_self_of_lt (by omega), Option.getD_some]
      have hget_c : ∀ v : ℕ, (ctvH.setIfInBounds Q v).getD Q 0 = v := fun v ↦ by
        rw [Array.getD_eq_getD_getElem?,
          Array.getElem?_setIfInBounds_self_of_lt (by omega), Option.getD_some]
      rw [hget_l, hget_c]
      refine ⟨hrl', ?_⟩
      refine le_trans (le_of_eq ?_) ((add_le_add hrc' hs3).trans_eq (Nat.cast_add _ _).symm)
      rw [← mul_add, ← sum_add_distrib]
      exact congrArg _ (sum_congr rfl fun j _ ↦ by rw [mul_add])
    · have hne : q ≠ Q := by omega
      have hne_l : ∀ v : ℕ, (lamH.setIfInBounds q v).getD Q 0 = lamH.getD Q 0 := fun _ ↦ by
        rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_setIfInBounds_ne hne]
      have hne_c : ∀ v : ℕ, (ctvH.setIfInBounds q v).getD Q 0 = ctvH.getD Q 0 := fun _ ↦ by
        rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_setIfInBounds_ne hne]
      rw [hne_l, hne_c]
      exact hprev Q (mem_Icc.mpr ⟨hQ2, by omega⟩)

private lemma trunc_head_le {q0 Q b : ℕ} {lamH ctvH : Array ℕ} {W : ℕ → ℕ → ℝ}
    (hQ : Q ∈ Icc 2 q0) (hb : 1050 * (Q + 1) ≤ b)
    (htr : (lamH.getD Q 0 : ℝ) ≤ (Cert.baseONE : ℝ) *
        ∑ j ∈ range 5, alphaBase j *
          ∑ t ∈ Icc 2 Q, W j t * Real.log (((t : ℝ) + 1) / (t : ℝ)) ∧
      20 * (Cert.baseDW : ℝ) *
        ∑ j ∈ range 5, ((Cert.kRemNum 4 j : ℝ) / 20) *
          ((∑ t ∈ Icc 2 Q, (t : ℝ) * |W j t - (if t = 2 then 0 else W j (t - 1))|) +
            ((Q + 1 : ℕ) : ℝ) * |W j Q|) ≤ (ctvH.getD Q 0 : ℝ)) :
    (lamH.getD Q 0 : ℝ) / (Cert.baseONE : ℝ) -
        (ctvH.getD Q 0 : ℝ) / (20 * (Cert.baseDW : ℝ) * (b : ℝ)) ≤
      ∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ b / u ≤ Q),
        W (Cert.beta4 u) (b / u) / (u : ℝ) := by
  have hQ2 : 2 ≤ Q := (mem_Icc.mp hQ).1
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hONE_pos : (0 : ℝ) < (Cert.baseONE : ℝ) := Nat.cast_pos.mpr baseONE_pos
  have hDW_pos : (0 : ℝ) < (Cert.baseDW : ℝ) := Nat.cast_pos.mpr baseDW_pos
  have hmin4 (u : ℕ) : min 4 (Cert.beta4 u) = Cert.beta4 u := by
    unfold Cert.beta4; split_ifs <;> decide
  have hsplit : ∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ b / u ≤ Q),
        W (Cert.beta4 u) (b / u) / (u : ℝ) =
      ∑ j ∈ range 5,
        ∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ min 4 (Cert.beta4 u) = j ∧ b / u ≤ Q),
          W j (b / u) / (u : ℝ) := by
    rw [← sum_fiberwise_of_maps_to (t := range 5) (g := fun u ↦ min 4 (Cert.beta4 u))
      (fun u _ ↦ mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _)))]
    refine sum_congr rfl fun j _ ↦ ?_
    calc
      _ = ∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ min 4 (Cert.beta4 u) = j ∧ b / u ≤ Q),
            W (Cert.beta4 u) (b / u) / (u : ℝ) := by
          congr 1; ext u; simp only [mem_filter]; tauto
      _ = _ := sum_congr rfl fun u hu ↦ by rw [← hmin4 u, (mem_filter.mp hu).2.1]
  have haKJ : ∀ j ∈ range 5, (Cert.alphaKJNum 4 j : ℝ) / 210 = alphaBase j := fun j hj ↦ by
    have hjl := mem_range.mp hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [hsplit]
  have hlo : (∑ j ∈ range 5, alphaBase j *
        ∑ t ∈ Icc 2 Q, W j t * Real.log (((t : ℝ) + 1) / (t : ℝ))) -
      (∑ j ∈ range 5, ((Cert.kRemNum 4 j : ℝ) / 20) *
        ((∑ t ∈ Icc 2 Q, (t : ℝ) * |W j t - (if t = 2 then 0 else W j (t - 1))|) +
          ((Q + 1 : ℕ) : ℝ) * |W j Q|)) / (b : ℝ) ≤
      ∑ j ∈ range 5,
        ∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ min 4 (Cert.beta4 u) = j ∧ b / u ≤ Q),
          W j (b / u) / (u : ℝ) := by
    rw [sum_div, ← sum_sub_distrib]
    refine sum_le_sum fun j hj ↦ ?_
    have hab := mod210_single_abel (k := 4) (j := j) (Q := Q) (b := b) (by decide)
      (by have := mem_range.mp hj; omega) hQ2 hb (W j)
    rw [haKJ j hj] at hab
    linarith [(abs_le.mp hab).1]
  have h1 : (lamH.getD Q 0 : ℝ) / (Cert.baseONE : ℝ) ≤
      ∑ j ∈ range 5, alphaBase j *
        ∑ t ∈ Icc 2 Q, W j t * Real.log (((t : ℝ) + 1) / (t : ℝ)) :=
    (div_le_iff₀ hONE_pos).mpr (by linarith [htr.1])
  have h2 : (∑ j ∈ range 5, ((Cert.kRemNum 4 j : ℝ) / 20) *
        ((∑ t ∈ Icc 2 Q, (t : ℝ) * |W j t - (if t = 2 then 0 else W j (t - 1))|) +
          ((Q + 1 : ℕ) : ℝ) * |W j Q|)) / (b : ℝ) ≤
      (ctvH.getD Q 0 : ℝ) / (20 * (Cert.baseDW : ℝ) * (b : ℝ)) := by
    rw [div_le_div_iff₀ hb_pos (by positivity)]; nlinarith [htr.2]
  linarith

/-- Segment difference-array invariant on `[ba, ba + len - 1]` (`len ≥ 1`) for `q > q1`. -/
private def segInv (ba len q1 : ℕ) (mkFn : ℕ → ℕ → ℕ) (S : Finset (ℕ × ℕ))
    (dAdd dSub : Array ℕ) : Prop :=
  dAdd.size = len + 2 ∧ dSub.size = len + 2 ∧
  (∀ p ∈ S, 2 ≤ p.1 ∧ q1 < p.1 ∧ 2 ≤ p.2) ∧
  ∀ idx < len,
    ∑ t ∈ Icc 0 idx, ((dAdd.getD t 0 : ℤ) - (dSub.getD t 0 : ℤ)) =
      ∑ p ∈ S.filter (fun p ↦ (ba + idx) / p.2 = p.1),
        (((Cert.baseSU * mkFn (Cert.beta4 p.2) p.1) / p.2 : ℕ) : ℤ)

private lemma segInv_empty (ba len q1 : ℕ) (mkFn : ℕ → ℕ → ℕ) :
    segInv ba len q1 mkFn ∅ (Array.replicate (len + 2) 0) (Array.replicate (len + 2) 0) :=
  ⟨by simp, by simp, by simp, fun _ _ ↦ by
    simp only [filter_empty, sum_empty]; exact sum_eq_zero fun _ _ ↦ by simp [Array.getD]⟩

private lemma segInv_insert {ba len q1 q u : ℕ} (hlen : 1 ≤ len) {mkFn : ℕ → ℕ → ℕ}
    {S : Finset (ℕ × ℕ)} {dAdd dSub : Array ℕ} (hinv : segInv ba len q1 mkFn S dAdd dSub)
    (hnot : (q, u) ∉ S) (hq2 : 2 ≤ q) (hqq1 : q1 < q) (hu2 : 2 ≤ u)
    (hqu_le : q * u ≤ ba + len - 1) (hq1u_ge : ba < (q + 1) * u) :
    let v := (Cert.baseSU * mkFn (Cert.beta4 u) q) / u
    let lo := if ba ≤ q * u then q * u - ba else 0
    let hi := min (len - 1) (((q + 1) * u - 1) - ba)
    segInv ba len q1 mkFn (insert (q, u) S)
      (Cert.addAtNat dAdd lo v) (Cert.addAtNat dSub (hi + 1) v) := by
  intro v lo hi
  obtain ⟨hsA, hsB, hmem, hsum⟩ := hinv
  have hlt : lo < hi + 1 := by
    have : q * u ≤ (q + 1) * u - 1 := by rw [add_mul, one_mul]; omega
    dsimp only [lo, hi]; split_ifs <;> omega
  have hlo_sz : lo < dAdd.size := by rw [hsA]; dsimp only [lo]; split_ifs <;> omega
  have hhi_sz : hi + 1 < dSub.size := by rw [hsB]; dsimp only [hi]; omega
  refine ⟨(addAtNat_size _ _ _).trans hsA, (addAtNat_size _ _ _).trans hsB,
    fun p hp ↦ by
      rcases mem_insert.mp hp with rfl | hpS
      · exact ⟨hq2, hqq1, hu2⟩
      · exact hmem p hpS,
    fun idx hidx ↦ ?_⟩
  have hstep : ∑ t ∈ Icc 0 idx,
        (((Cert.addAtNat dAdd lo v).getD t 0 : ℤ) -
         ((Cert.addAtNat dSub (hi + 1) v).getD t 0 : ℤ)) =
      (∑ t ∈ Icc 0 idx, ((dAdd.getD t 0 : ℤ) - (dSub.getD t 0 : ℤ))) +
      ∑ t ∈ Icc 0 idx, ((if t = lo then (v : ℤ) else 0) - (if t = hi + 1 then (v : ℤ) else 0)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [addAtNat_getD dAdd lo v t hlo_sz, addAtNat_getD dSub (hi + 1) v t hhi_sz]
    split_ifs <;> push_cast <;> ring
  rw [hstep, hsum idx hidx,
    diff_interval_sum (N := len - 1) (v : ℤ) (Nat.zero_le lo) hlt
      (mem_Icc.mpr ⟨by omega, by omega⟩),
    filter_insert]
  have hiff : (lo ≤ idx ∧ idx < hi + 1) ↔ (ba + idx) / u = q := by
    have h1 : lo ≤ idx ↔ q * u ≤ ba + idx := by dsimp only [lo]; split_ifs <;> omega
    have h2 : idx < hi + 1 ↔ ba + idx < (q + 1) * u := by dsimp only [hi]; omega
    rw [h1, h2]
    exact ⟨fun ⟨hge, hlt'⟩ ↦ le_antisymm
        (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr hlt'))
        ((Nat.le_div_iff_mul_le (by omega)).mpr hge),
      fun heq ↦ ⟨by rw [← heq]; exact Nat.div_mul_le_self _ u,
        by rw [← heq]; exact (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)⟩⟩
  by_cases hcond : (ba + idx) / u = q
  · rw [if_pos (hiff.mpr hcond), if_pos hcond,
      sum_insert (fun h ↦ hnot (mem_filter.mp h).1), add_comm]
  · rw [if_neg (mt hiff.mp hcond), if_neg hcond, add_zero]

private lemma scatterSegRes_sound (ba len q1 q j mq ulo uhi base : ℕ) (hlen : 1 ≤ len)
    (mkFn : ℕ → ℕ → ℕ) (hq2 : 2 ≤ q) (hqq1 : q1 < q) (hmq : mq = mkFn j q)
    (hulo2 : 2 ≤ ulo) (hulo_ba : ba < (q + 1) * ulo) (huhi_bb : q * uhi ≤ ba + len - 1)
    (hbase : 210 ∣ base) :
    ∀ (rs : List ℕ) (S : Finset (ℕ × ℕ)) (dAdd dSub : Array ℕ),
      rs.Pairwise (· < ·) →
      (∀ r ∈ rs, r < 210 ∧ Cert.beta4 r = j) →
      (∀ r ∈ rs, (q, base + r) ∉ S) →
      segInv ba len q1 mkFn S dAdd dSub →
      ∃ S' : Finset (ℕ × ℕ),
        (∀ p ∈ S', p ∈ S ∨ (p.1 = q ∧ base ≤ p.2 ∧ p.2 < base + 210 ∧ Cert.beta4 p.2 = j)) ∧
        segInv ba len q1 mkFn S'
          (Cert.scatterSegRes ba len q (Cert.baseSU * mq) ulo uhi base rs dAdd dSub).1
          (Cert.scatterSegRes ba len q (Cert.baseSU * mq) ulo uhi base rs dAdd dSub).2
  | [], S, dAdd, dSub, _, _, _, hinv => ⟨S, fun _ hp ↦ Or.inl hp, hinv⟩
  | r :: rs, S, dAdd, dSub, hpw, hrs, hdisj, hinv => by
    obtain ⟨hr_lt, hpw'⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hr210, hrj⟩ := hrs r List.mem_cons_self
    have hrs' : ∀ r' ∈ rs, r' < 210 ∧ Cert.beta4 r' = j :=
      fun r' hr' ↦ hrs r' (List.mem_cons_of_mem r hr')
    simp only [Cert.scatterSegRes]
    by_cases h1 : base + r < ulo
    · rw [if_pos h1]
      exact scatterSegRes_sound ba len q1 q j mq ulo uhi base hlen mkFn hq2 hqq1 hmq hulo2
        hulo_ba huhi_bb hbase rs S dAdd dSub hpw' hrs'
        (fun r' hr' ↦ hdisj r' (List.mem_cons_of_mem r hr')) hinv
    · rw [if_neg h1]
      by_cases h2 : uhi < base + r
      · rw [if_pos h2]; exact ⟨S, fun _ hp ↦ Or.inl hp, hinv⟩
      · rw [if_neg h2]
        have huj : Cert.beta4 (base + r) = j := (beta4_add_mul_210 base r hbase).trans hrj
        have hqu : q * (base + r) ≤ ba + len - 1 :=
          (Nat.mul_le_mul_left q (by omega : base + r ≤ uhi)).trans huhi_bb
        have hq1u : ba < (q + 1) * (base + r) :=
          lt_of_lt_of_le hulo_ba (Nat.mul_le_mul_left (q + 1) (by omega : ulo ≤ base + r))
        have hinv1 := segInv_insert hlen hinv (hdisj r List.mem_cons_self) hq2 hqq1 (by omega)
          hqu hq1u
        simp only [huj, ← hmq] at hinv1
        have hdisj' : ∀ r' ∈ rs, (q, base + r') ∉ insert (q, base + r) S := fun r' hr' hm ↦ by
          rcases mem_insert.mp hm with he | hS
          · have := hr_lt r' hr'; simp only [Prod.mk.injEq] at he; omega
          · exact hdisj r' (List.mem_cons_of_mem r hr') hS
        obtain ⟨S', hS', hinv'⟩ := scatterSegRes_sound ba len q1 q j mq ulo uhi base hlen mkFn
          hq2 hqq1 hmq hulo2 hulo_ba huhi_bb hbase rs (insert (q, base + r) S) _ _
          hpw' hrs' hdisj' hinv1
        refine ⟨S', fun p hp ↦ ?_, hinv'⟩
        rcases hS' p hp with hA | hB
        · rcases mem_insert.mp hA with rfl | hS
          · exact Or.inr ⟨rfl, by omega, by omega, huj⟩
          · exact Or.inl hS
        · exact Or.inr hB

private lemma scatterSegBlocks_sound (ba len q1 q j mq ulo uhi : ℕ) (rs : List ℕ)
    (hlen : 1 ≤ len) (mkFn : ℕ → ℕ → ℕ) (hq2 : 2 ≤ q) (hqq1 : q1 < q) (hmq : mq = mkFn j q)
    (hulo2 : 2 ≤ ulo) (hulo_ba : ba < (q + 1) * ulo) (huhi_bb : q * uhi ≤ ba + len - 1)
    (hpw : rs.Pairwise (· < ·)) (hrs : ∀ r ∈ rs, r < 210 ∧ Cert.beta4 r = j) :
    ∀ (rem base : ℕ) (S : Finset (ℕ × ℕ)) (dAdd dSub : Array ℕ),
      210 ∣ base →
      (∀ p ∈ S, p.1 = q → Cert.beta4 p.2 = j → p.2 < base) →
      segInv ba len q1 mkFn S dAdd dSub →
      ∃ S' : Finset (ℕ × ℕ),
        (∀ p ∈ S', p ∈ S ∨ (p.1 = q ∧ base ≤ p.2 ∧ Cert.beta4 p.2 = j)) ∧
        segInv ba len q1 mkFn S'
          (Cert.scatterSegBlocks ba len q (Cert.baseSU * mq) ulo uhi rs rem base dAdd dSub).1
          (Cert.scatterSegBlocks ba len q (Cert.baseSU * mq) ulo uhi rs rem base dAdd dSub).2
  | 0, _, S, dAdd, dSub, _, _, hinv => ⟨S, fun _ hp ↦ Or.inl hp, hinv⟩
  | rem + 1, base, S, dAdd, dSub, hbase, hlt, hinv => by
    simp only [Cert.scatterSegBlocks]
    have hdisj : ∀ r ∈ rs, (q, base + r) ∉ S := fun r hr hS ↦ by
      have := hlt (q, base + r) hS rfl ((beta4_add_mul_210 base r hbase).trans (hrs r hr).2)
      omega
    obtain ⟨S1, hS1, hinv1⟩ := scatterSegRes_sound ba len q1 q j mq ulo uhi base hlen mkFn
      hq2 hqq1 hmq hulo2 hulo_ba huhi_bb hbase rs S dAdd dSub hpw hrs hdisj hinv
    obtain ⟨S2, hS2, hinv2⟩ := scatterSegBlocks_sound ba len q1 q j mq ulo uhi rs hlen mkFn
      hq2 hqq1 hmq hulo2 hulo_ba huhi_bb hpw hrs rem (base + 210) S1 _ _
      (dvd_add hbase (dvd_refl 210))
      (fun p hp hpq hpj ↦ by
        rcases hS1 p hp with hS | ⟨_, _, h210, _⟩
        · have := hlt p hS hpq hpj; omega
        · exact h210) hinv1
    refine ⟨S2, fun p hp ↦ ?_, hinv2⟩
    rcases hS2 p hp with h1 | ⟨hpq, hge, hpj⟩
    · rcases hS1 p h1 with hS | ⟨hpq, hge, _, hpj⟩
      · exact Or.inl hS
      · exact Or.inr ⟨hpq, hge, hpj⟩
    · exact Or.inr ⟨hpq, by omega, hpj⟩

private lemma scatterSegWeights_sound (ba bb len q0 q1 : ℕ) (hbb : ba ≤ bb)
    (hlen_eq : len = bb - ba + 1) (res4 : Array (List ℕ))
    (hres4 : ∀ j < 5, res4.getD j [] = Cert.buildResList 4 j)
    (mkFn : ℕ → ℕ → ℕ) (wQ0 : Array (ℕ × ℕ × ℕ)) (hw : wQ0Spec (q0 + 1) mkFn wQ0) :
    ∀ (rem idx : ℕ) (S : Finset (ℕ × ℕ)) (dAdd dSub : Array ℕ),
      rem = 0 ∨ idx + rem ≤ wQ0.size →
      (∀ p ∈ S, ∀ t, (ht : idx ≤ t ∧ t < wQ0.size) →
        (p.1, Cert.beta4 p.2) ≠ ((wQ0[t]'(ht.2)).1, (wQ0[t]'(ht.2)).2.1)) →
      segInv ba len q1 mkFn S dAdd dSub →
      ∃ S' : Finset (ℕ × ℕ),
        segInv ba len q1 mkFn S'
          (Cert.scatterSegWeights ba bb len q1 res4 wQ0 rem idx dAdd dSub).1
          (Cert.scatterSegWeights ba bb len q1 res4 wQ0 rem idx dAdd dSub).2
  | 0, _, S, dAdd, dSub, _, _, hinv => ⟨S, hinv⟩
  | rem + 1, idx, S, dAdd, dSub, hsz, hfr, hinv => by
    have hsz' : idx + (rem + 1) ≤ wQ0.size := hsz.resolve_left (Nat.succ_ne_zero rem)
    have hidx : idx < wQ0.size := by omega
    have hget : wQ0.getD idx (0, 0, 0) = wQ0[idx] := by simp [Array.getD, hidx]
    obtain ⟨hq2, _, hj5, hmq⟩ := hw.1 idx hidx
    set q := (wQ0[idx]).1
    set j := (wQ0[idx]).2.1
    set mq := (wQ0[idx]).2.2
    simp only [Cert.scatterSegWeights, hget]
    by_cases hle : q ≤ q1
    · rw [if_pos hle]
      exact scatterSegWeights_sound ba bb len q0 q1 hbb hlen_eq res4 hres4 mkFn wQ0 hw
        rem (idx + 1) S dAdd dSub (Or.inr (by omega))
        (fun p hp t ht ↦ hfr p hp t ⟨by omega, ht.2⟩) hinv
    · rw [if_neg hle]
      set ulo := max 2 (Cert.ceilDiv (ba + 1) (q + 1))
      set uhi := bb / q
      by_cases hlt : uhi < ulo
      · rw [if_pos hlt]
        exact scatterSegWeights_sound ba bb len q0 q1 hbb hlen_eq res4 hres4 mkFn wQ0 hw
          rem (idx + 1) S dAdd dSub (Or.inr (by omega))
          (fun p hp t ht ↦ hfr p hp t ⟨by omega, ht.2⟩) hinv
      · rw [if_neg hlt]
        have hulo_ba : ba < (q + 1) * ulo := by
          have hcd : Cert.ceilDiv (ba + 1) (q + 1) ≤ ulo := le_max_right _ _
          have hmul : ba + 1 ≤ (q + 1) * Cert.ceilDiv (ba + 1) (q + 1) := by
            unfold Cert.ceilDiv
            have h1 := Nat.div_add_mod (ba + 1 + (q + 1) - 1) (q + 1)
            have h2 := Nat.mod_lt (ba + 1 + (q + 1) - 1) (by omega : 0 < q + 1)
            omega
          exact lt_of_lt_of_le (Nat.lt_succ_self ba)
            (hmul.trans (Nat.mul_le_mul_left (q + 1) hcd))
        have huhi_bb : q * uhi ≤ ba + len - 1 := by
          have : ba + len - 1 = bb := by omega
          rw [this]; exact Nat.mul_div_le bb q
        have hmin4 (r : ℕ) : min 4 (Cert.beta4 r) = Cert.beta4 r := by
          unfold Cert.beta4; split_ifs <;> decide
        obtain ⟨hpw, hrs0⟩ := buildResList_spec 4 j
        have hrs : ∀ r ∈ Cert.buildResList 4 j, r < 210 ∧ Cert.beta4 r = j := fun r hr ↦
          ⟨(hrs0 r hr).1, (hmin4 r).symm.trans (hrs0 r hr).2⟩
        rw [hres4 j hj5]
        obtain ⟨S1, hS1, hinv1⟩ := scatterSegBlocks_sound ba len q1 q j mq ulo uhi
          (Cert.buildResList 4 j) (by omega) mkFn hq2 (by omega) hmq (le_max_left _ _)
          hulo_ba huhi_bb hpw hrs
          ((uhi - (ulo / 210) * 210) / 210 + 1) ((ulo / 210) * 210) S dAdd dSub
          (dvd_mul_left 210 _)
          (fun p hp hpq hpj ↦ absurd (Prod.ext hpq hpj) (hfr p hp idx ⟨le_rfl, hidx⟩)) hinv
        exact scatterSegWeights_sound ba bb len q0 q1 hbb hlen_eq res4 hres4 mkFn wQ0 hw
          rem (idx + 1) S1 _ _ (Or.inr (by omega))
          (fun p hp t ht ↦ by
            rcases hS1 p hp with hS | ⟨hpq, _, hpj⟩
            · exact hfr p hS t ⟨by omega, ht.2⟩
            · rw [hpq, hpj]; exact hw.2 idx t hidx ht.2 (by omega)) hinv1

private lemma checkSegPrefix_sound (headVal : ℕ) (dAdd dSub : Array ℕ) :
    ∀ (rem i run : ℕ),
      (run : ℤ) = (headVal : ℤ) +
        (if i = 0 then 0 else ∑ t ∈ Icc 0 (i - 1), ((dAdd.getD t 0 : ℤ) - (dSub.getD t 0 : ℤ))) →
      Cert.checkSegPrefix rem i run dAdd dSub = true →
      ∀ idx, i ≤ idx → idx < i + rem →
        (Cert.baseONE : ℤ) ≤ (headVal : ℤ) +
          ∑ t ∈ Icc 0 idx, ((dAdd.getD t 0 : ℤ) - (dSub.getD t 0 : ℤ))
  | 0, _, _, _, _, _, h1, h2 => by omega
  | rem + 1, i, run, hrun, hok, idx, hge, hlt => by
    simp only [Cert.checkSegPrefix] at hok
    by_cases h1 : run + dAdd.getD i 0 < dSub.getD i 0
    · rw [if_pos h1] at hok; exact absurd hok (by decide)
    · rw [if_neg h1] at hok
      set run' := run + dAdd.getD i 0 - dSub.getD i 0
      by_cases h2 : run' < Cert.baseONE
      · rw [if_pos h2] at hok; exact absurd hok (by decide)
      · rw [if_neg h2] at hok
        have hrun' : (run' : ℤ) = (headVal : ℤ) +
            ∑ t ∈ Icc 0 i, ((dAdd.getD t 0 : ℤ) - (dSub.getD t 0 : ℤ)) := by
          have hc : (run' : ℤ) = (run : ℤ) + ((dAdd.getD i 0 : ℤ) - (dSub.getD i 0 : ℤ)) := by
            dsimp only [run']; omega
          rw [hc, hrun]
          rcases Nat.eq_zero_or_pos i with rfl | hip
          · simp
          · rw [if_neg (by omega)]
            have hsub : i - 1 + 1 = i := by omega
            have hs := sum_Icc_succ_top (a := 0) (b := i - 1) (by omega)
              (fun t ↦ (dAdd.getD t 0 : ℤ) - (dSub.getD t 0 : ℤ))
            rw [hsub] at hs; linarith
        rcases eq_or_lt_of_le hge with rfl | hgt
        · rw [← hrun']; exact_mod_cast (show Cert.baseONE ≤ run' by omega)
        · exact checkSegPrefix_sound headVal dAdd dSub rem (i + 1) run'
            (by simp [hrun']) hok idx (by omega) (by omega)

private lemma checkOneSegment_sound {ba bb len q0 q1 : ℕ} (hba2 : 2 ≤ ba) (hbb : ba ≤ bb)
    (hlen_eq : len = bb - ba + 1) {lamH ctvH qStart : Array ℕ} {res4 : Array (List ℕ)}
    {wQ0 : Array (ℕ × ℕ × ℕ)} {mkFn : ℕ → ℕ → ℕ} {W : ℕ → ℕ → ℝ}
    (hW : ∀ j < 5, ∀ t, W j t = (mkFn j t : ℝ) / (Cert.baseDW : ℝ))
    (hres4 : ∀ j < 5, res4.getD j [] = Cert.buildResList 4 j)
    (htr : ∀ Q ∈ Icc 2 q0,
      (lamH.getD Q 0 : ℝ) ≤ (Cert.baseONE : ℝ) *
        ∑ j ∈ range 5, alphaBase j *
          ∑ t ∈ Icc 2 Q, W j t * Real.log (((t : ℝ) + 1) / (t : ℝ)) ∧
      20 * (Cert.baseDW : ℝ) *
        ∑ j ∈ range 5, ((Cert.kRemNum 4 j : ℝ) / 20) *
          ((∑ t ∈ Icc 2 Q, (t : ℝ) * |W j t - (if t = 2 then 0 else W j (t - 1))|) +
            ((Q + 1 : ℕ) : ℝ) * |W j Q|) ≤ (ctvH.getD Q 0 : ℝ))
    (hw : wQ0Spec (q0 + 1) mkFn wQ0)
    (hok : Cert.checkOneSegment ba bb len q0 q1 lamH ctvH qStart res4 wQ0 = true) :
    ∀ b ∈ Icc ba bb, 1 ≤ baseDualA W 4 b := by
  have hONE_pos : (0 : ℝ) < (Cert.baseONE : ℝ) := Nat.cast_pos.mpr baseONE_pos
  have hDW_pos : (0 : ℝ) < (Cert.baseDW : ℝ) := Nat.cast_pos.mpr baseDW_pos
  have hmin4 (u : ℕ) : min 4 (Cert.beta4 u) = Cert.beta4 u := by
    unfold Cert.beta4; split_ifs <;> decide
  have hbeta_lt (u : ℕ) : Cert.beta4 u < 5 := by unfold Cert.beta4; split_ifs <;> decide
  unfold Cert.checkOneSegment at hok
  -- Extract `headVal` and prove its universal lower bound for all `b ∈ Icc ba bb`
  have hhead : ∃ headVal : ℕ,
      (∀ b ∈ Icc ba bb, (headVal : ℝ) / (Cert.baseONE : ℝ) ≤
        ∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ b / u ≤ q1),
          W (Cert.beta4 u) (b / u) / (u : ℝ)) ∧
      (Cert.baseONE ≤ headVal ∨
        let startIdx := if q1 < q0 then qStart.getD (q1 + 1) 0 else wQ0.size
        let p := Cert.scatterSegWeights ba bb len q1 res4 wQ0 (wQ0.size - startIdx) startIdx
          (Array.replicate (len + 2) 0) (Array.replicate (len + 2) 0)
        Cert.checkSegPrefix len 0 headVal p.1 p.2 = true) := by
    by_cases hq15 : 15 ≤ q1
    · simp only [hq15, ↓reduceIte] at hok
      by_cases hcond : (q1 ≤ q0 && 1050 * (q1 + 1) < ba) = true
      · simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        set pen := Cert.ceilDiv (ctvH.getD q1 0 * Cert.baseSU) (20 * ba)
        set lq := lamH.getD q1 0
        by_cases hlt : lq < pen
        · change (match (if lq < pen then none else some (lq - pen)) with
            | none => false | some _ => _) = true at hok
          rw [if_pos hlt] at hok; cases hok
        · change (match (if lq < pen then none else some (lq - pen)) with
            | none => false | some _ => _) = true at hok
          rw [if_neg hlt] at hok
          dsimp only at hok
          refine ⟨lq - pen, fun b hb ↦ ?_, ?_⟩
          · obtain ⟨hb_ge, _⟩ := mem_Icc.mp hb
            have h1 := trunc_head_le (mem_Icc.mpr ⟨by omega, hcond.1⟩) (hcond.2.le.trans hb_ge)
              (htr q1 (mem_Icc.mpr ⟨by omega, hcond.1⟩))
            refine le_trans ?_ h1
            rw [Nat.cast_sub (by omega : pen ≤ lq), sub_div]
            have hpen : (ctvH.getD q1 0 : ℝ) / (20 * (Cert.baseDW : ℝ) * (b : ℝ)) ≤
                (pen : ℝ) / (Cert.baseONE : ℝ) := by
              have hba_pos : 0 < 20 * ba := by omega
              have hcd := real_le_ceilDiv (ctvH.getD q1 0 * Cert.baseSU) hba_pos
              push_cast at hcd
              have hmono : (ctvH.getD q1 0 : ℝ) / (20 * (Cert.baseDW : ℝ) * (b : ℝ)) ≤
                  (ctvH.getD q1 0 : ℝ) / (20 * (Cert.baseDW : ℝ) * (ba : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (mul_le_mul_of_nonneg_left (by exact_mod_cast hb_ge) (by positivity))
              refine hmono.trans ?_
              have heq : (ctvH.getD q1 0 : ℝ) / (20 * (Cert.baseDW : ℝ) * (ba : ℝ)) =
                  ((ctvH.getD q1 0 : ℝ) * (Cert.baseSU : ℝ) / (20 * (ba : ℝ))) /
                    (Cert.baseONE : ℝ) := by
                rw [baseONE_eq]; push_cast
                have : (Cert.baseSU : ℝ) ≠ 0 := (Nat.cast_pos.mpr baseSU_pos).ne'
                field_simp
              rw [heq]; exact div_le_div_of_nonneg_right hcd hONE_pos.le
            linarith
          · by_cases hge1 : Cert.baseONE ≤ lq - pen
            · exact Or.inl hge1
            · rw [if_neg hge1] at hok; exact Or.inr hok
      · simp [hcond] at hok
    · simp only [hq15, ↓reduceIte] at hok
      refine ⟨0, fun b _ ↦ by
        simp only [Nat.cast_zero, zero_div]
        exact sum_nonneg fun u _ ↦ div_nonneg
          (by rw [hW _ (hbeta_lt u) _]; positivity) (by positivity), ?_⟩
      by_cases hge1 : Cert.baseONE ≤ 0
      · exact Or.inl hge1
      · rw [if_neg hge1] at hok; exact Or.inr hok
  obtain ⟨headVal, hhead_le, hcase⟩ := hhead
  intro b hb
  obtain ⟨hb_ba, hb_bb⟩ := mem_Icc.mp hb
  have hsplit_dual : baseDualA W 4 b =
      (∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ b / u ≤ q1),
        W (Cert.beta4 u) (b / u) / (u : ℝ)) +
      (∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ q1 < b / u),
        W (Cert.beta4 u) (b / u) / (u : ℝ)) := by
    unfold baseDualA
    simp_rw [hmin4]
    have := sum_filter_add_sum_filter_not (Icc 2 (b / 2)) (fun u ↦ b / u ≤ q1)
      (fun u ↦ W (Cert.beta4 u) (b / u) / (u : ℝ))
    rw [← this]; congr 2; ext u; simp only [mem_filter, not_le]
  rw [hsplit_dual]
  rcases hcase with hge1 | hpref
  · have h1 : (1 : ℝ) ≤ (headVal : ℝ) / (Cert.baseONE : ℝ) :=
      (one_le_div hONE_pos).mpr (by exact_mod_cast hge1)
    have hnn : 0 ≤ ∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ q1 < b / u),
        W (Cert.beta4 u) (b / u) / (u : ℝ) :=
      sum_nonneg fun u _ ↦ div_nonneg (by rw [hW _ (hbeta_lt u) _]; positivity) (by positivity)
    linarith [hhead_le b hb]
  · set startIdx := if q1 < q0 then qStart.getD (q1 + 1) 0 else wQ0.size
    obtain ⟨S', hinv'⟩ := scatterSegWeights_sound ba bb len q0 q1 hbb hlen_eq res4 hres4 mkFn
      wQ0 hw (wQ0.size - startIdx) startIdx ∅
      (Array.replicate (len + 2) 0) (Array.replicate (len + 2) 0)
      (by by_cases hs : startIdx ≤ wQ0.size
          · exact Or.inr (by omega)
          · exact Or.inl (by omega))
      (by simp) (segInv_empty ba len q1 mkFn)
    set idx := b - ba
    have hidx_lt : idx < len := by rw [hlen_eq]; dsimp only [idx]; omega
    have hba_idx : ba + idx = b := by dsimp only [idx]; omega
    have hpz := checkSegPrefix_sound headVal _ _ len 0 headVal (by simp) hpref idx
      (Nat.zero_le idx) (by simpa using hidx_lt)
    rw [hinv'.2.2.2 idx hidx_lt, hba_idx] at hpz
    have hpr : (Cert.baseONE : ℝ) ≤ (headVal : ℝ) +
        ∑ p ∈ S'.filter (fun p ↦ b / p.2 = p.1),
          (((Cert.baseSU * mkFn (Cert.beta4 p.2) p.1) / p.2 : ℕ) : ℝ) := by exact_mod_cast hpz
    have htail : (∑ p ∈ S'.filter (fun p ↦ b / p.2 = p.1),
          (((Cert.baseSU * mkFn (Cert.beta4 p.2) p.1) / p.2 : ℕ) : ℝ)) / (Cert.baseONE : ℝ) ≤
        ∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ q1 < b / u),
          W (Cert.beta4 u) (b / u) / (u : ℝ) := by
      rw [sum_div]
      calc
        _ ≤ ∑ p ∈ S'.filter (fun p ↦ b / p.2 = p.1),
              W (Cert.beta4 p.2) (b / p.2) / (p.2 : ℝ) := by
            refine sum_le_sum fun p hp ↦ ?_
            rw [(mem_filter.mp hp).2, hW _ (hbeta_lt p.2) _]
            refine (div_le_div_of_nonneg_right (nat_div_le_real _ _) hONE_pos.le).trans_eq ?_
            rw [baseONE_eq]; push_cast
            have : (Cert.baseSU : ℝ) ≠ 0 := (Nat.cast_pos.mpr baseSU_pos).ne'
            field_simp
        _ = ∑ u ∈ (S'.filter (fun p ↦ b / p.2 = p.1)).image Prod.snd,
              W (Cert.beta4 u) (b / u) / (u : ℝ) :=
            (sum_image (f := fun u ↦ W (Cert.beta4 u) (b / u) / (u : ℝ)) (g := Prod.snd)
              fun p1 hp1 p2 hp2 (he : p1.2 = p2.2) ↦ by
                have h1 : b / p1.2 = p1.1 := (mem_filter.mp (mem_coe.mp hp1)).2
                have h2 : b / p2.2 = p2.1 := (mem_filter.mp (mem_coe.mp hp2)).2
                exact Prod.ext (by rw [← h1, ← h2, he]) he).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg
            (fun u hu ↦ by
              obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
              obtain ⟨hpS, hbp⟩ := mem_filter.mp hp
              obtain ⟨hp2, hpq1, hu2⟩ := hinv'.2.2.1 p hpS
              refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hu2, (Nat.le_div_iff_mul_le (by decide)).mpr ?_⟩,
                hbp.symm ▸ hpq1⟩
              have : p.1 * p.2 ≤ b := hbp ▸ Nat.div_mul_le_self b p.2
              nlinarith)
            (fun u _ _ ↦ div_nonneg (by rw [hW _ (hbeta_lt u) _]; positivity) (by positivity))
    have _ := hba2
    have hdiv1 : (1 : ℝ) ≤ (headVal : ℝ) / (Cert.baseONE : ℝ) +
        (∑ p ∈ S'.filter (fun p ↦ b / p.2 = p.1),
          (((Cert.baseSU * mkFn (Cert.beta4 p.2) p.1) / p.2 : ℕ) : ℝ)) / (Cert.baseONE : ℝ) := by
      rw [← add_div, one_le_div hONE_pos]; exact hpr
    linarith [hhead_le b hb]

private lemma sweepSegmentsLoop_sound {bc seg q0 excQ0 : ℕ} (hseg : 0 < seg)
    {lamH ctvH qStart : Array ℕ} {res4 : Array (List ℕ)} {wQ0 : Array (ℕ × ℕ × ℕ)}
    {mkFn : ℕ → ℕ → ℕ} {W : ℕ → ℕ → ℝ}
    (hW : ∀ j < 5, ∀ t, W j t = (mkFn j t : ℝ) / (Cert.baseDW : ℝ))
    (hres4 : ∀ j < 5, res4.getD j [] = Cert.buildResList 4 j)
    (htr : ∀ Q ∈ Icc 2 q0,
      (lamH.getD Q 0 : ℝ) ≤ (Cert.baseONE : ℝ) *
        ∑ j ∈ range 5, alphaBase j *
          ∑ t ∈ Icc 2 Q, W j t * Real.log (((t : ℝ) + 1) / (t : ℝ)) ∧
      20 * (Cert.baseDW : ℝ) *
        ∑ j ∈ range 5, ((Cert.kRemNum 4 j : ℝ) / 20) *
          ((∑ t ∈ Icc 2 Q, (t : ℝ) * |W j t - (if t = 2 then 0 else W j (t - 1))|) +
            ((Q + 1 : ℕ) : ℝ) * |W j Q|) ≤ (ctvH.getD Q 0 : ℝ))
    (hw : wQ0Spec (q0 + 1) mkFn wQ0) :
    ∀ (rem ba : ℕ), 2 ≤ ba → bc < ba + rem * seg →
      Cert.sweepSegmentsLoop bc seg q0 excQ0 lamH ctvH qStart res4 wQ0 rem ba = true →
      ∀ b ∈ Icc ba bc, 1 ≤ baseDualA W 4 b
  | 0, ba, _, hcov, _, b, hb => by
    obtain ⟨h1, h2⟩ := mem_Icc.mp hb; simp at hcov; omega
  | rem + 1, ba, hba2, hcov, hok, b, hb => by
    obtain ⟨hb_ba, hb_bc⟩ := mem_Icc.mp hb
    have hle : ¬(bc < ba) := by omega
    simp only [Cert.sweepSegmentsLoop, hle, ↓reduceIte] at hok
    set bb := min bc (ba + seg - 1)
    set len := bb - ba + 1
    set qmax := min q0 ((ba - 1) / 1050 - 1)
    let pick (pct : ℕ) : ℕ :=
      if 15 ≤ qmax then Cert.findQ1 ctvH ba ((pct * excQ0) / 100) (qmax - 14) qmax else 0
    have hboth : (Cert.checkOneSegment ba bb len q0 (pick 96) lamH ctvH qStart res4 wQ0 ||
        Cert.checkOneSegment ba bb len q0 (pick 75) lamH ctvH qStart res4 wQ0 ||
        Cert.checkOneSegment ba bb len q0 (pick 38) lamH ctvH qStart res4 wQ0) = true ∧
        Cert.sweepSegmentsLoop bc seg q0 excQ0 lamH ctvH qStart res4 wQ0 rem (ba + seg) = true := by
      change (if !((Cert.checkOneSegment ba bb len q0 (pick 96) lamH ctvH qStart res4 wQ0 ||
          Cert.checkOneSegment ba bb len q0 (pick 75) lamH ctvH qStart res4 wQ0 ||
          Cert.checkOneSegment ba bb len q0 (pick 38) lamH ctvH qStart res4 wQ0)) then false
        else Cert.sweepSegmentsLoop bc seg q0 excQ0 lamH ctvH qStart res4 wQ0 rem (ba + seg)) =
          true at hok
      cases hc : (Cert.checkOneSegment ba bb len q0 (pick 96) lamH ctvH qStart res4 wQ0 ||
          Cert.checkOneSegment ba bb len q0 (pick 75) lamH ctvH qStart res4 wQ0 ||
          Cert.checkOneSegment ba bb len q0 (pick 38) lamH ctvH qStart res4 wQ0)
      · rw [hc] at hok; cases hok
      · rw [hc] at hok; exact ⟨rfl, hok⟩
    by_cases hseg_b : b ≤ bb
    · have hor := hboth.1
      simp only [Bool.or_eq_true] at hor
      rcases hor with (h1 | h2) | h3
      · exact checkOneSegment_sound hba2 (by omega) rfl hW hres4 htr hw h1 b
          (mem_Icc.mpr ⟨hb_ba, hseg_b⟩)
      · exact checkOneSegment_sound hba2 (by omega) rfl hW hres4 htr hw h2 b
          (mem_Icc.mpr ⟨hb_ba, hseg_b⟩)
      · exact checkOneSegment_sound hba2 (by omega) rfl hW hres4 htr hw h3 b
          (mem_Icc.mpr ⟨hb_ba, hseg_b⟩)
    · have hcov' : bc < ba + seg + rem * seg := by
        rw [Nat.succ_mul] at hcov; linarith
      exact sweepSegmentsLoop_sound hseg hW hres4 htr hw rem (ba + seg) (by omega) hcov' hboth.2 b
        (mem_Icc.mpr ⟨by omega, hb_bc⟩)

private def accumLevel4Step (sLam : ℕ) (lbs : Array ℕ) (ms : Array (Array ℕ))
    (st : ℕ × ℕ × ℕ × ℕ) (j : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let lbj := lbs.getD j 0
  let mj := ms.getD j #[]
  Cert.accumLevel4Stats sLam (Cert.alphaBaseNum j) (Cert.kRemNum 4 j) lbj mj
    lbj 2 0 st.1 st.2.1 st.2.2.1 st.2.2.2

private lemma accumLevel4All_sound {sLam : ℕ} (hsLam_pos : 0 < sLam)
    (lbs : Array ℕ) (ms : Array (Array ℕ)) (W : ℕ → ℕ → ℝ)
    (hW_exp : ∀ j < 5, ∀ q, W j q =
      ((if 2 ≤ q ∧ q ≤ lbs.getD j 0 then (ms.getD j #[]).getD q 0 else 0 : ℕ) : ℝ) /
        (Cert.baseDW : ℝ)) :
    ∀ n ≤ 5,
      let sn := (List.range n).foldl (accumLevel4Step sLam lbs ms) (0, 0, 0, 0)
      (sn.1 : ℝ) ≤ (sLam : ℝ) * ∑ j ∈ range n, alphaBase j *
          ∑ q ∈ Icc 2 (lbs.getD j 0), W j q * Real.log (((q : ℝ) + 1) / (q : ℝ)) ∧
      (sLam : ℝ) * ∑ j ∈ range n, alphaBase j *
          ∑ q ∈ Icc 2 (lbs.getD j 0), W j q * Real.log (((q : ℝ) + 1) / (q : ℝ)) ≤
        (sn.2.1 : ℝ) ∧
      20 * (Cert.baseDW : ℝ) * ∑ j ∈ range n, ((Cert.kRemNum 4 j : ℝ) / 20) *
          ∑ q ∈ Icc 2 (lbs.getD j 0 + 1),
            (q : ℝ) * |W j q - (if q = 2 then 0 else W j (q - 1))| ≤ (sn.2.2.1 : ℝ) ∧
      210 * (Cert.baseDW : ℝ) * ∑ j ∈ range n, alphaBase j *
          ∑ q ∈ Icc 2 (lbs.getD j 0), ((q : ℝ) + 1) * W j q ≤ (sn.2.2.2 : ℝ) := by
  intro n; induction n with
  | zero => simp
  | succ n ihn =>
    intro hn
    have hih := ihn (by omega)
    dsimp only at hih
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, sum_range_succ]
    generalize (List.range n).foldl (accumLevel4Step sLam lbs ms) (0, 0, 0, 0) = sn at hih ⊢
    rcases sn with ⟨sa, sb, sc, sd⟩
    obtain ⟨i1, i2, i3, i4⟩ := hih
    unfold accumLevel4Step
    have hs := accumLevel4Stats_sound sLam (Cert.alphaBaseNum n) (Cert.kRemNum 4 n)
      (lbs.getD n 0) hsLam_pos (ms.getD n #[]) (lbs.getD n 0) 2 0
      sa sb sc sd (by decide) (by omega) (by simp)
    have hw_eq : ∀ q, ((if 2 ≤ q ∧ q ≤ lbs.getD n 0 then (ms.getD n #[]).getD q 0
        else 0 : ℕ) : ℝ) / (Cert.baseDW : ℝ) = W n q :=
      fun q ↦ (hW_exp n (by omega) q).symm
    dsimp only at hs i1 i2 i3 i4 ⊢
    simp_rw [hw_eq] at hs
    generalize Cert.accumLevel4Stats sLam (Cert.alphaBaseNum n) (Cert.kRemNum 4 n)
      (lbs.getD n 0) (ms.getD n #[]) (lbs.getD n 0) 2 0 sa sb sc sd = sn' at hs ⊢
    unfold alphaBase at i1 i2 i4 ⊢
    exact ⟨hs.1.trans (by rw [mul_add]; linarith),
      by rw [mul_add]; linarith [hs.2.1],
      by rw [mul_add]; linarith [hs.2.2.1],
      by rw [mul_add]; linarith [hs.2.2.2]⟩

private lemma checkBaseCert_stats_sound {sLam B0 st4a st4b st4c st4d r0a r0b : ℕ}
    (hsLam_pos : 0 < sLam) (lbs : Array ℕ) (ms : Array (Array ℕ)) (W : ℕ → ℕ → ℝ)
    (hW_exp : ∀ j < 5, ∀ q, W j q =
      ((if 2 ≤ q ∧ q ≤ lbs.getD j 0 then (ms.getD j #[]).getD q 0 else 0 : ℕ) : ℝ) /
        (Cert.baseDW : ℝ))
    (hsum_ext : ∀ j < 5, ∀ g : ℕ → ℝ, (∀ q, W j q = 0 → g q = 0) →
      ∑ q ∈ Icc 2 (lbs.getD j 0), g q = ∑ q ∈ Icc 2 B0, g q)
    (hl4_lo : (st4a : ℝ) ≤ (sLam : ℝ) * ∑ j ∈ range 5, alphaBase j *
      ∑ q ∈ Icc 2 (lbs.getD j 0), W j q * Real.log (((q : ℝ) + 1) / (q : ℝ)))
    (hl4_hi : (sLam : ℝ) * ∑ j ∈ range 5, alphaBase j *
      ∑ q ∈ Icc 2 (lbs.getD j 0), W j q * Real.log (((q : ℝ) + 1) / (q : ℝ)) ≤ (st4b : ℝ))
    (hctv4_ge : 20 * (Cert.baseDW : ℝ) * ∑ j ∈ range 5, ((Cert.kRemNum 4 j : ℝ) / 20) *
      ∑ q ∈ Icc 2 (lbs.getD j 0 + 1),
        (q : ℝ) * |W j q - (if q = 2 then 0 else W j (q - 1))| ≤ (st4c : ℝ))
    (hcw4_ge : 210 * (Cert.baseDW : ℝ) * ∑ j ∈ range 5, alphaBase j *
      ∑ q ∈ Icc 2 (lbs.getD j 0), ((q : ℝ) + 1) * W j q ≤ (st4d : ℝ))
    (hr0_1 : (sLam : ℝ) * ∑ t ∈ Icc 2 (lbs.getD 0 0),
      W 0 t * Real.log (((t : ℝ) + 1) / (t : ℝ)) ≤ (r0a : ℝ))
    (hr0_2 : (Cert.baseDW : ℝ) * ∑ t ∈ Icc 2 (lbs.getD 0 0),
      ((t : ℝ) + 1) * W 0 t ≤ (r0b : ℝ))
    (hord4 : sLam < st4a ∧ st4a ≤ st4b)
    (heps_lo : 10889 * sLam < (st4a - sLam) * 100000000)
    (heps_hi : (st4b - sLam) * 100000000 < 10890 * sLam)
    (hsup : ∀ j < 5, 1050 * (lbs.getD j 0 + 1) < 1000000000)
    (hctv_le : Cert.ceilDiv st4c (20 * Cert.baseDW) ≤ 52862)
    (hcw_le : Cert.ceilDiv st4d (210 * Cert.baseDW) ≤ 247328)
    (hi0_lt : r0a * 100 < 112 * sLam)
    (hcw0_lt : r0b < 13 * Cert.baseDW) :
    ((10889 : ℝ) / 100000000 < baseLambda4 W B0 - 1 ∧
      baseLambda4 W B0 - 1 < (10890 : ℝ) / 100000000) ∧
    baseCW W B0 ≤ 247328 ∧
    (∀ b : ℕ, 2 * tailP1 ≤ b → |baseDualA W 4 b - baseLambda4 W B0| ≤ 52862 / (b : ℝ)) ∧
    ((∑ q ∈ Icc 2 B0, W 0 q * Real.log (((q : ℝ) + 1) / (q : ℝ))) < 112 / 100 ∧
      (∑ q ∈ Icc 2 B0, ((q : ℝ) + 1) * W 0 q) < 13) := by
  have hlam4_eq : ∑ j ∈ range 5, alphaBase j *
        ∑ q ∈ Icc 2 (lbs.getD j 0), W j q * Real.log (((q : ℝ) + 1) / (q : ℝ)) =
      baseLambda4 W B0 :=
    sum_congr rfl fun j hj ↦ congrArg _ (hsum_ext j (mem_range.mp hj) _ fun _ h0 ↦ by simp [h0])
  have hcw4_eq : ∑ j ∈ range 5, alphaBase j *
        ∑ q ∈ Icc 2 (lbs.getD j 0), ((q : ℝ) + 1) * W j q = baseCW W B0 :=
    sum_congr rfl fun j hj ↦ congrArg _ (hsum_ext j (mem_range.mp hj) _ fun _ h0 ↦ by simp [h0])
  rw [hlam4_eq] at hl4_lo hl4_hi
  rw [hcw4_eq] at hcw4_ge
  have hsLam_r : (0 : ℝ) < (sLam : ℝ) := Nat.cast_pos.mpr hsLam_pos
  have heps0 : (10889 : ℝ) / 100000000 < baseLambda4 W B0 - 1 ∧
      baseLambda4 W B0 - 1 < (10890 : ℝ) / 100000000 := by
    have h1 : (10889 : ℝ) * (sLam : ℝ) < ((st4a : ℝ) - (sLam : ℝ)) * 100000000 := by
      rw [← Nat.cast_sub hord4.1.le]; exact_mod_cast heps_lo
    have h2 : ((st4b : ℝ) - (sLam : ℝ)) * 100000000 < (10890 : ℝ) * (sLam : ℝ) := by
      rw [← Nat.cast_sub (hord4.1.le.trans hord4.2)]; exact_mod_cast heps_hi
    refine ⟨?_, ?_⟩
    · rw [div_lt_iff₀ (by norm_num)]
      have hm : (sLam : ℝ) * (10889 : ℝ) <
          (sLam : ℝ) * ((baseLambda4 W B0 - 1) * 100000000) := by linarith
      exact lt_of_mul_lt_mul_left hm hsLam_r.le
    · rw [lt_div_iff₀ (by norm_num)]
      have hm : (sLam : ℝ) * ((baseLambda4 W B0 - 1) * 100000000) <
          (sLam : ℝ) * (10890 : ℝ) := by linarith
      exact lt_of_mul_lt_mul_left hm hsLam_r.le
  have hCW : baseCW W B0 ≤ 247328 := by
    have h210 : (0 : ℝ) < ((210 * Cert.baseDW : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (by decide) baseDW_pos)
    have h1 := ceilDiv_le_iff_real (Nat.mul_pos (by decide) baseDW_pos) hcw_le
    rw [div_le_iff₀ h210] at h1
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (247328 : ℝ)] at h1
    rw [Nat.cast_mul, Nat.cast_ofNat] at h210
    have hm : (210 * (Cert.baseDW : ℝ)) * baseCW W B0 ≤ (210 * (Cert.baseDW : ℝ)) * 247328 :=
      hcw4_ge.trans h1
    exact le_of_mul_le_mul_left hm h210
  have hA4_rem : ∀ b : ℕ, 2 * tailP1 ≤ b →
      |baseDualA W 4 b - baseLambda4 W B0| ≤ 52862 / (b : ℝ) := by
    intro b hb
    have hb1e9 : 1000000000 ≤ b := by unfold tailP1 at hb; omega
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [baseDualA_split_levels, ← hlam4_eq, ← sum_sub_distrib]
    have haKJ : ∀ j ∈ range 5, (Cert.alphaKJNum 4 j : ℝ) / 210 = alphaBase j := fun j hj ↦ by
      have := mem_range.mp hj
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
    calc
      _ ≤ ∑ j ∈ range 5,
            |(∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ min 4 (Cert.beta4 u) = j),
                W j (b / u) / (u : ℝ)) -
              alphaBase j * ∑ q ∈ Icc 2 (lbs.getD j 0),
                W j q * Real.log (((q : ℝ) + 1) / (q : ℝ))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range 5, (((Cert.kRemNum 4 j : ℝ) / 20) *
            ∑ q ∈ Icc 2 (lbs.getD j 0 + 1),
              (q : ℝ) * |W j q - (if q = 2 then 0 else W j (q - 1))|) / (b : ℝ) := by
          refine sum_le_sum fun j hj ↦ ?_
          have hjl := mem_range.mp hj
          rw [← haKJ j hj]
          exact baseDualA_single_level_approx (by decide) (by omega)
            ((hsup j hjl).le.trans hb1e9) (W j)
            (fun q hq ↦ by rw [hW_exp j hjl q, if_neg (by omega)]; simp)
      _ ≤ 52862 / (b : ℝ) := by
          rw [← sum_div]
          refine div_le_div_of_nonneg_right ?_ hb_pos.le
          have h20 : (0 : ℝ) < ((20 * Cert.baseDW : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (Nat.mul_pos (by decide) baseDW_pos)
          have h1 := ceilDiv_le_iff_real (Nat.mul_pos (by decide) baseDW_pos) hctv_le
          rw [div_le_iff₀ h20] at h1
          rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (52862 : ℝ)] at h1
          rw [Nat.cast_mul, Nat.cast_ofNat] at h20
          have hm : (20 * (Cert.baseDW : ℝ)) * _ ≤ (20 * (Cert.baseDW : ℝ)) * 52862 :=
            hctv4_ge.trans h1
          exact le_of_mul_le_mul_left hm h20
  have hk0 : (∑ q ∈ Icc 2 B0, W 0 q * Real.log (((q : ℝ) + 1) / (q : ℝ))) < 112 / 100 ∧
      (∑ q ∈ Icc 2 B0, ((q : ℝ) + 1) * W 0 q) < 13 := by
    rw [← hsum_ext 0 (by decide) _ fun _ h0 ↦ by simp [h0],
      ← hsum_ext 0 (by decide) _ fun _ h0 ↦ by simp [h0]]
    have h1 : (r0a : ℝ) * 100 < 112 * (sLam : ℝ) := by exact_mod_cast hi0_lt
    have h2 : (r0b : ℝ) < 13 * (Cert.baseDW : ℝ) := by exact_mod_cast hcw0_lt
    have hDW_r : (0 : ℝ) < (Cert.baseDW : ℝ) := Nat.cast_pos.mpr baseDW_pos
    refine ⟨?_, ?_⟩
    · have hm : (sLam : ℝ) *
          (∑ q ∈ Icc 2 (lbs.getD 0 0), W 0 q * Real.log (((q : ℝ) + 1) / (q : ℝ))) <
          (sLam : ℝ) * (112 / 100 : ℝ) := by linarith
      exact lt_of_mul_lt_mul_left hm hsLam_r.le
    · have hm : (Cert.baseDW : ℝ) *
          (∑ q ∈ Icc 2 (lbs.getD 0 0), ((q : ℝ) + 1) * W 0 q) <
          (Cert.baseDW : ℝ) * 13 := by linarith
      exact lt_of_mul_lt_mul_left hm hDW_r.le
  exact ⟨heps0, hCW, hA4_rem, hk0⟩

private lemma checkBaseCert_tail_sound {q0 seg lamQ0 ctvQ0 excQ0 bc : ℕ}
    (hq0_2 : 2 ≤ q0) (hseg_pos : 0 < seg)
    {lamH ctvH qStart : Array ℕ} {res4 : Array (List ℕ)} {wQ0 : Array (ℕ × ℕ × ℕ)}
    {mkFn : ℕ → ℕ → ℕ} {W : ℕ → ℕ → ℝ}
    (hW_lt : ∀ j < 5, ∀ q, W j q = (mkFn j q : ℝ) / (Cert.baseDW : ℝ))
    (hW_nn : ∀ j q, 0 ≤ W j q)
    (hres4 : ∀ j < 5, res4.getD j [] = Cert.buildResList 4 j)
    (hdirect4 : ∀ b ∈ Icc 2 (Cert.baseLim 4), 1 ≤ W 4 b + baseDualA W 4 b)
    (htr : ∀ Q ∈ Icc 2 q0,
      (lamH.getD Q 0 : ℝ) ≤ (Cert.baseONE : ℝ) *
          ∑ j ∈ range 5, alphaBase j *
            ∑ t ∈ Icc 2 Q, W j t * Real.log (((t : ℝ) + 1) / (t : ℝ)) ∧
      20 * (Cert.baseDW : ℝ) *
          ∑ j ∈ range 5, ((Cert.kRemNum 4 j : ℝ) / 20) *
            ((∑ t ∈ Icc 2 Q, (t : ℝ) * |W j t - (if t = 2 then 0 else W j (t - 1))|) +
              ((Q + 1 : ℕ) : ℝ) * |W j Q|) ≤ (ctvH.getD Q 0 : ℝ))
    (hwQ0 : wQ0Spec (q0 + 1) mkFn wQ0)
    (hlam_eq : lamH.getD q0 0 = lamQ0) (hctv_eq : ctvH.getD q0 0 = ctvQ0)
    (hgtQ0 : Cert.baseONE < lamQ0) (hexc_eq : excQ0 = lamQ0 - Cert.baseONE)
    (hok1 : 1050 * (q0 + 1) < bc + 1)
    (hok2 : ctvQ0 * Cert.baseSU < 20 * (bc + 1) * excQ0)
    (hsweep : Cert.sweepSegmentsLoop bc seg q0 excQ0 lamH ctvH qStart res4 wQ0
      (if Cert.baseLim 4 + 1 ≤ bc then (bc - (Cert.baseLim 4 + 1)) / seg + 1 else 0)
      (Cert.baseLim 4 + 1) = true) :
    ∀ b : ℕ, 2 ≤ b → 1 ≤ W 4 b + baseDualA W 4 b := by
  have hONE_pos : (0 : ℝ) < (Cert.baseONE : ℝ) := Nat.cast_pos.mpr baseONE_pos
  intro b hb
  by_cases h1 : b ≤ Cert.baseLim 4
  · exact hdirect4 b (mem_Icc.mpr ⟨hb, h1⟩)
  · by_cases h2 : b ≤ bc
    · have hba0_le : Cert.baseLim 4 + 1 ≤ bc := by omega
      have hsw_ok : Cert.sweepSegmentsLoop bc seg q0 excQ0 lamH ctvH qStart res4 wQ0
          ((bc - (Cert.baseLim 4 + 1)) / seg + 1) (Cert.baseLim 4 + 1) = true := by
        simpa only [if_pos hba0_le] using hsweep
      have hcov : bc < Cert.baseLim 4 + 1 + ((bc - (Cert.baseLim 4 + 1)) / seg + 1) * seg := by
        rw [Nat.add_mul, one_mul]
        have hdm := Nat.div_add_mod (bc - (Cert.baseLim 4 + 1)) seg
        have hml := Nat.mod_lt (bc - (Cert.baseLim 4 + 1)) hseg_pos
        rw [Nat.mul_comm seg] at hdm; omega
      have hsw := sweepSegmentsLoop_sound hseg_pos hW_lt hres4 htr hwQ0
        _ (Cert.baseLim 4 + 1) (by unfold Cert.baseLim; decide) hcov hsw_ok b
        (mem_Icc.mpr ⟨by omega, h2⟩)
      linarith [hW_nn 4 b]
    · have hb_gt : 1050 * (q0 + 1) < b := by omega
      have hhead := trunc_head_le (mem_Icc.mpr ⟨hq0_2, le_rfl⟩) hb_gt.le
        (htr q0 (mem_Icc.mpr ⟨hq0_2, le_rfl⟩))
      rw [hlam_eq, hctv_eq] at hhead
      have hlt_b : (ctvQ0 : ℝ) * (Cert.baseSU : ℝ) <
          20 * (b : ℝ) * ((lamQ0 : ℝ) - (Cert.baseONE : ℝ)) := by
        have hn : ctvQ0 * Cert.baseSU < 20 * b * excQ0 :=
          lt_of_lt_of_le hok2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 (by omega)))
        have hr : (ctvQ0 : ℝ) * (Cert.baseSU : ℝ) < 20 * (b : ℝ) * (excQ0 : ℝ) := by
          exact_mod_cast hn
        rwa [hexc_eq, Nat.cast_sub hgtQ0.le] at hr
      have hge1 : 1 ≤ (lamQ0 : ℝ) / (Cert.baseONE : ℝ) -
          (ctvQ0 : ℝ) / (20 * (Cert.baseDW : ℝ) * (b : ℝ)) := by
        have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
        have hDW_pos : (0 : ℝ) < (Cert.baseDW : ℝ) := Nat.cast_pos.mpr baseDW_pos
        have hden_pos : 0 < 20 * (Cert.baseDW : ℝ) * (b : ℝ) :=
          mul_pos (mul_pos (by norm_num) hDW_pos) hb_pos
        have hpen : (ctvQ0 : ℝ) / (20 * (Cert.baseDW : ℝ) * (b : ℝ)) ≤
            ((lamQ0 : ℝ) - (Cert.baseONE : ℝ)) / (Cert.baseONE : ℝ) := by
          rw [div_le_div_iff₀ hden_pos hONE_pos]
          have he1 : (ctvQ0 : ℝ) * (Cert.baseONE : ℝ) =
              (Cert.baseDW : ℝ) * ((ctvQ0 : ℝ) * (Cert.baseSU : ℝ)) := by
            rw [baseONE_eq, Nat.cast_mul]; ring
          have he2 : ((lamQ0 : ℝ) - (Cert.baseONE : ℝ)) * (20 * (Cert.baseDW : ℝ) * (b : ℝ)) =
              (Cert.baseDW : ℝ) * (20 * (b : ℝ) * ((lamQ0 : ℝ) - (Cert.baseONE : ℝ))) := by ring
          rw [he1, he2]
          exact mul_le_mul_of_nonneg_left hlt_b.le hDW_pos.le
        rw [sub_div, div_self hONE_pos.ne'] at hpen; linarith
      have hmin4 (u : ℕ) : min 4 (Cert.beta4 u) = Cert.beta4 u := by
        unfold Cert.beta4; split_ifs <;> decide
      have hsub_dual : ∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ b / u ≤ q0),
            W (Cert.beta4 u) (b / u) / (u : ℝ) ≤ baseDualA W 4 b := by
        unfold baseDualA; simp_rw [hmin4]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ ↦ div_nonneg (hW_nn _ _) (Nat.cast_nonneg _))
      linarith [hW_nn 4 b]

private lemma baseCert_direct_sound (lbs : Array ℕ) (ms : Array (Array ℕ)) (W : ℕ → ℕ → ℝ)
    (hW_exp : ∀ j < 5, ∀ q, W j q =
      ((if 2 ≤ q ∧ q ≤ lbs.getD j 0 then (ms.getD j #[]).getD q 0 else 0 : ℕ) : ℝ) /
        (Cert.baseDW : ℝ))
    (hlevels : ∀ k < 5, ∀ b ∈ Icc 2 (Cert.baseLim k),
      Cert.baseExtra k b ≤
        (if 2 ≤ b ∧ b ≤ lbs.getD k 0 then (ms.getD k #[]).getD b 0 else 0) ∧
      (Cert.baseONE : ℝ) + (Cert.baseExtra k b : ℝ) * (Cert.baseSU : ℝ) ≤
        ((if 2 ≤ b ∧ b ≤ lbs.getD k 0 then (ms.getD k #[]).getD b 0 else 0 : ℕ) : ℝ) *
          (Cert.baseSU : ℝ) +
        (Cert.baseSU : ℝ) * ∑ u ∈ Icc 2 (b / 2),
          ((if 2 ≤ b / u ∧ b / u ≤ lbs.getD (min k (Cert.beta4 u)) 0 then
              (ms.getD (min k (Cert.beta4 u)) #[]).getD (b / u) 0 else 0 : ℕ) : ℝ) / (u : ℝ)) :
    (∀ k < 5, ∀ b ∈ Icc 2 (Cert.baseLim k), 1 ≤ W k b + baseDualA W k b) ∧
    (∀ q ∈ Icc 2 7, tailC4 ≤ W 4 q ∧ 1 + tailC4 ≤ W 4 q + baseDualA W 4 q) := by
  have hONE_pos : (0 : ℝ) < (Cert.baseONE : ℝ) := Nat.cast_pos.mpr baseONE_pos
  have hSU_ne : (Cert.baseSU : ℝ) ≠ 0 := (Nat.cast_pos.mpr baseSU_pos).ne'
  have hDW_ne : (Cert.baseDW : ℝ) ≠ 0 := (Nat.cast_pos.mpr baseDW_pos).ne'
  have hdirect : ∀ k < 5, ∀ b ∈ Icc 2 (Cert.baseLim k),
      (Cert.baseExtra k b : ℝ) / (Cert.baseDW : ℝ) ≤ W k b ∧
      1 + (Cert.baseExtra k b : ℝ) / (Cert.baseDW : ℝ) ≤ W k b + baseDualA W k b := by
    intro k hk b hb
    obtain ⟨he, hf⟩ := hlevels k hk b hb
    refine ⟨?_, ?_⟩
    · rw [hW_exp k hk b]
      exact div_le_div_of_nonneg_right (by exact_mod_cast he) (Nat.cast_nonneg _)
    · have hdiv := div_le_div_of_nonneg_right hf hONE_pos.le
      have hlhs : ((Cert.baseONE : ℝ) + (Cert.baseExtra k b : ℝ) * (Cert.baseSU : ℝ)) /
          (Cert.baseONE : ℝ) = 1 + (Cert.baseExtra k b : ℝ) / (Cert.baseDW : ℝ) := by
        rw [add_div, div_self hONE_pos.ne', baseONE_eq]; push_cast; field_simp
      have hrhs : ((if 2 ≤ b ∧ b ≤ lbs.getD k 0 then (ms.getD k #[]).getD b 0 else 0 : ℕ) : ℝ) *
            (Cert.baseSU : ℝ) / (Cert.baseONE : ℝ) = W k b := by
        rw [hW_exp k hk b, baseONE_eq]; push_cast; field_simp
      have hdual : (Cert.baseSU : ℝ) * (∑ u ∈ Icc 2 (b / 2),
            ((if 2 ≤ b / u ∧ b / u ≤ lbs.getD (min k (Cert.beta4 u)) 0 then
                (ms.getD (min k (Cert.beta4 u)) #[]).getD (b / u) 0 else 0 : ℕ) : ℝ) / (u : ℝ)) /
          (Cert.baseONE : ℝ) = baseDualA W k b := by
        unfold baseDualA
        rw [baseONE_eq, Nat.cast_mul, mul_comm (Cert.baseDW : ℝ) (Cert.baseSU : ℝ),
          mul_div_mul_left _ _ hSU_ne, sum_div]
        refine sum_congr rfl fun u _ ↦ ?_
        rw [hW_exp (min k (Cert.beta4 u)) (lt_of_le_of_lt (min_le_left _ _) hk) (b / u)]; ring
      rwa [hlhs, add_div, hrhs, hdual] at hdiv
  refine ⟨fun k hk b hb ↦ ?_, fun q hq ↦ ?_⟩
  · have hd := (hdirect k hk b hb).2
    have hnn : (0 : ℝ) ≤ (Cert.baseExtra k b : ℝ) / (Cert.baseDW : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  · obtain ⟨hq2, hq7⟩ := mem_Icc.mp hq
    have hlim4 : Cert.baseLim 4 = 1300000 := rfl
    obtain ⟨h1, h2⟩ := hdirect 4 (by decide) q (mem_Icc.mpr ⟨hq2, by omega⟩)
    have hext : (Cert.baseExtra 4 q : ℝ) / (Cert.baseDW : ℝ) = tailC4 := by
      have hval : Cert.baseExtra 4 q = 31 * (Cert.baseDW / 2048) := by
        unfold Cert.baseExtra; simp [hq2, hq7]
      have hdw : Cert.baseDW = 3145728 := by decide
      rw [hval, hdw]; unfold tailC4; norm_num
    rw [hext] at h1 h2; exact ⟨h1, h2⟩

private lemma ite_not_eq_true {b r : Bool} (h : (if !b then false else r) = true) :
    b = true ∧ r = true := by
  cases b
  · cases h
  · exact ⟨rfl, h⟩

private lemma ite_false_eq_true {P : Prop} [Decidable P] {r : Bool}
    (h : (if P then false else r) = true) : ¬ P ∧ r = true := by
  by_cases hp : P
  · rw [if_pos hp] at h; cases h
  · rw [if_neg hp] at h; exact ⟨hp, h⟩

private lemma array5_getD {α : Type*} (a0 a1 a2 a3 a4 d : α) (f : ℕ → α)
    (h0 : f 0 = a0) (h1 : f 1 = a1) (h2 : f 2 = a2) (h3 : f 3 = a3) (h4 : f 4 = a4) :
    ∀ j < 5, #[a0, a1, a2, a3, a4].getD j d = f j := by
  intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [*]

private lemma baseCert_res4_getD : ∀ j < 5,
    (#[Cert.buildResList 4 0, Cert.buildResList 4 1, Cert.buildResList 4 2,
       Cert.buildResList 4 3, Cert.buildResList 4 4] : Array (List ℕ)).getD j [] =
    Cert.buildResList 4 j :=
  array5_getD _ _ _ _ _ [] (Cert.buildResList 4) rfl rfl rfl rfl rfl

private lemma baseCert_shift64_pos : 0 < (1 <<< 64 : ℕ) := by decide
private lemma baseCert_shift17_pos : 0 < (1 <<< 17 : ℕ) := by decide
private lemma baseCert_two_le_q0 : 2 ≤ (38000 : ℕ) := by decide

private lemma baseCert_lb_le_B0 (lbs : Array ℕ) :
    ∀ j < 5, lbs.getD j 0 ≤
      max 7 ((List.range 5).foldl (fun acc i ↦ max acc (lbs.getD i 0)) 0) := by
  have hfl : ∀ n (init : ℕ), ∀ j < n, lbs.getD j 0 ≤
      (List.range n).foldl (fun acc i ↦ max acc (lbs.getD i 0)) init := by
    intro n; induction n with
    | zero => intro _ _ h; omega
    | succ n ihn =>
      intro init j hj
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact (ihn init j hlt).trans (le_max_left _ _)
      · exact le_max_right _ _
  exact fun j hj ↦ (hfl 5 0 j hj).trans (le_max_right _ _)

private lemma baseCert_subcrit_sound {sLam : ℕ} (hsLam : 0 < sLam)
    (lbs : Array ℕ) (ms : Array (Array ℕ)) (W : ℕ → ℕ → ℝ)
    (hW_exp : ∀ j < 5, ∀ q, W j q =
      ((if 2 ≤ q ∧ q ≤ lbs.getD j 0 then (ms.getD j #[]).getD q 0 else 0 : ℕ) : ℝ) /
        (Cert.baseDW : ℝ))
    (hW_nn : ∀ j q, 0 ≤ W j q)
    (hdir : ∀ k < 5, ∀ b ∈ Icc 2 (Cert.baseLim k), 1 ≤ W k b + baseDualA W k b)
    (hokSub : (Cert.checkSubcritLevel sLam 0 lbs ms &&
      Cert.checkSubcritLevel sLam 1 lbs ms &&
      Cert.checkSubcritLevel sLam 2 lbs ms &&
      Cert.checkSubcritLevel sLam 3 lbs ms) = true) :
    ∀ k < 4, ∀ b : ℕ, 2 ≤ b → 1 ≤ W k b + baseDualA W k b := by
  simp only [Bool.and_eq_true] at hokSub
  obtain ⟨⟨⟨hsub0, hsub1⟩, hsub2⟩, hsub3⟩ := hokSub
  intro k hk b hb
  by_cases hle : b ≤ Cert.baseLim k
  · exact hdir k (by omega) b (mem_Icc.mpr ⟨hb, hle⟩)
  · have hsubk : Cert.checkSubcritLevel sLam k lbs ms = true := by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl; exacts [hsub0, hsub1, hsub2, hsub3]
    linarith [checkSubcritLevel_sound hsLam hk lbs ms W hW_exp hsubk b (by omega), hW_nn k b]

private lemma baseCert_parse_stats {sLam st4a st4b st4c st4d r0a r0b : ℕ} {lbs : Array ℕ}
    (h : ((decide (10889 * sLam < (st4a - sLam) * 100000000) &&
           decide ((st4b - sLam) * 100000000 < 10890 * sLam)) &&
          (decide ((List.range 5).all fun j ↦
             decide (1050 * (lbs.getD j 0 + 1) < 1000000000)) &&
           decide (1050 * (lbs.getD 4 0 + 1) < 1000000000)) &&
          (decide (Cert.ceilDiv st4c (20 * Cert.baseDW) ≤ 52862) &&
           decide (Cert.ceilDiv st4d (210 * Cert.baseDW) ≤ 247328)) &&
          (decide (r0a * 100 < 112 * sLam) &&
           decide (r0b < 13 * Cert.baseDW))) = true) :
    10889 * sLam < (st4a - sLam) * 100000000 ∧
    (st4b - sLam) * 100000000 < 10890 * sLam ∧
    (∀ j < 5, 1050 * (lbs.getD j 0 + 1) < 1000000000) ∧
    Cert.ceilDiv st4c (20 * Cert.baseDW) ≤ 52862 ∧
    Cert.ceilDiv st4d (210 * Cert.baseDW) ≤ 247328 ∧
    r0a * 100 < 112 * sLam ∧ r0b < 13 * Cert.baseDW := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3, _⟩, h4, h5⟩, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private lemma checkBaseCertFrom_sound {sLam q0 seg : ℕ} {res4 : Array (List ℕ)}
    (hsLam : 0 < sLam) (hq0_2 : 2 ≤ q0) (hseg_pos : 0 < seg)
    (hres4 : ∀ j < 5, res4.getD j [] = Cert.buildResList 4 j)
    (lbs : Array ℕ) (nzs : Array (Array (ℕ × ℕ))) (ms : Array (Array ℕ))
    (hbuild : Cert.buildAllLevels 5 0 #[] #[] #[] = some (lbs, nzs, ms))
    (hbody : Cert.checkBaseCertFrom sLam q0 seg res4 (some (lbs, nzs, ms)) = true) :
    Nonempty BaseCertBounds := by
  obtain ⟨_, _, hlevels⟩ := buildAllLevels_sound 5 0 #[] #[] #[] lbs nzs ms
    (by decide) rfl rfl rfl (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hbuild
  clear hbuild
  let mkFn (j q : ℕ) : ℕ :=
    if j < 5 ∧ 2 ≤ q ∧ q ≤ lbs.getD j 0 then (ms.getD j #[]).getD q 0 else 0
  let W (j q : ℕ) : ℝ := (mkFn j q : ℝ) / (Cert.baseDW : ℝ)
  let B0 : ℕ := max 7 ((List.range 5).foldl (fun acc j ↦ max acc (lbs.getD j 0)) 0)
  have hlb_le_B0 : ∀ j < 5, lbs.getD j 0 ≤ B0 := baseCert_lb_le_B0 lbs
  have hmk_lt : ∀ j < 5, ∀ q, mkFn j q =
      if 2 ≤ q ∧ q ≤ lbs.getD j 0 then (ms.getD j #[]).getD q 0 else 0 :=
    fun j hj q ↦ by simp [mkFn, hj]
  have hW_lt : ∀ j < 5, ∀ q, W j q = (mkFn j q : ℝ) / (Cert.baseDW : ℝ) := fun _ _ _ ↦ rfl
  have hW_exp : ∀ j < 5, ∀ q, W j q =
      ((if 2 ≤ q ∧ q ≤ lbs.getD j 0 then (ms.getD j #[]).getD q 0 else 0 : ℕ) : ℝ) /
        (Cert.baseDW : ℝ) := fun j hj q ↦ by rw [hW_lt j hj q, hmk_lt j hj q]
  have hW_nn : ∀ j q, 0 ≤ W j q :=
    fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hW_supp : ∀ j q, q < 2 ∨ B0 < q → W j q = 0 := fun j q hq ↦ by
    dsimp only [W, mkFn]
    split_ifs with h
    · have := hlb_le_B0 j h.1; omega
    · simp
  have hsum_ext (j : ℕ) (hj : j < 5) (g : ℕ → ℝ) (hg0 : ∀ q, W j q = 0 → g q = 0) :
      ∑ q ∈ Icc 2 (lbs.getD j 0), g q = ∑ q ∈ Icc 2 B0, g q :=
    sum_subset (Icc_subset_Icc_right (hlb_le_B0 j hj)) fun q _ hnot ↦
      hg0 q (by rw [hW_exp j hj q, if_neg (fun h ↦ hnot (mem_Icc.mpr h))]; simp)
  obtain ⟨hdir, hhead4⟩ := baseCert_direct_sound lbs ms W hW_exp fun k hk ↦ (hlevels k hk).2
  clear hlevels
  simp only [Cert.checkBaseCertFrom] at hbody
  obtain ⟨hokSub, hbody⟩ := ite_not_eq_true hbody
  have hfeas_sub := baseCert_subcrit_sound hsLam lbs ms W hW_exp hW_nn hdir hokSub
  have hst4 := accumLevel4All_sound hsLam lbs ms W hW_exp 5 le_rfl
  dsimp only at hst4
  obtain ⟨hord4, hbody⟩ := ite_not_eq_true hbody
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hord4
  obtain ⟨hstats, hbody⟩ := ite_not_eq_true hbody
  obtain ⟨heps_lo, heps_hi, hsup, hctv_le, hcw_le, hi0_lt, hcw0_lt⟩ := baseCert_parse_stats hstats
  have hr0 := accumLevel0Rate_sound sLam (lbs.getD 0 0) (ms.getD 0 #[])
    (if 2 ≤ lbs.getD 0 0 then lbs.getD 0 0 - 1 else 0) 2 0 0 le_rfl
    (fun h ↦ by split_ifs at h <;> omega) (fun h ↦ by split_ifs at h ⊢ <;> omega)
  have hw0 : ∀ q, ((if 2 ≤ q ∧ q ≤ lbs.getD 0 0 then (ms.getD 0 #[]).getD q 0
      else 0 : ℕ) : ℝ) / (Cert.baseDW : ℝ) = W 0 q :=
    fun q ↦ (hW_exp 0 (by decide) q).symm
  obtain ⟨hr0_1, hr0_2⟩ := hr0
  dsimp only at hr0_1 hr0_2
  simp_rw [hw0] at hr0_1 hr0_2
  simp only [Nat.cast_zero, zero_add] at hr0_1 hr0_2
  obtain ⟨heps0, hCW, hA4_rem, hk0⟩ := checkBaseCert_stats_sound hsLam lbs ms W hW_exp
    hsum_ext hst4.1 hst4.2.1 hst4.2.2.1 hst4.2.2.2 hr0_1 hr0_2 hord4 heps_lo heps_hi
    hsup hctv_le hcw_le hi0_lt hcw0_lt
  have htrp := buildTruncLoop_sound q0 lbs ms mkFn W hmk_lt hW_lt
    (q0 - 1) 2 0 0 (Array.replicate (q0 + 1) 0) (Array.replicate (q0 + 1) 0)
    (Array.replicate (q0 + 1) 0) #[] le_rfl (by omega)
    (Array.size_replicate ..) (Array.size_replicate ..)
    (by simp) (by simp) (by simp) ⟨by simp, by simp⟩
  obtain ⟨hleQ0, hbody⟩ := ite_false_eq_true hbody
  obtain ⟨hokT, hbody⟩ := ite_not_eq_true hbody
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hokT
  have hfeas4 := checkBaseCert_tail_sound hq0_2 hseg_pos hW_lt hW_nn hres4
    (hdir 4 (by decide)) htrp.1 htrp.2 rfl rfl (Nat.lt_of_not_le hleQ0) rfl
    hokT.1 hokT.2 hbody
  exact ⟨⟨B0, W, le_max_left _ _, hW_nn, hW_supp,
    fun k hk b hb ↦ by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · exact hfeas_sub k hlt b hb
      · exact hfeas4 b hb,
    hhead4, heps0, hCW, hA4_rem, hk0⟩⟩

/-- **Proposition 7.2 (Mod-210 base certificate soundness, Layer 1, `0 native_decide`)**:
if `Cert.checkBaseCert = true`, there exist `B₀ ≥ 7` and nonnegative weights `W` satisfying all
properties in `BaseCertBounds`. -/
theorem checkBaseCert_sound (hcert : Cert.checkBaseCert = true) : Nonempty BaseCertBounds := by
  delta Cert.checkBaseCert at hcert
  cases hbuild : Cert.buildAllLevels 5 0 #[] #[] #[] with
  | none => rw [hbuild] at hcert; cases hcert
  | some t =>
    rcases t with ⟨lbs, nzs, ms⟩
    rw [hbuild] at hcert
    exact checkBaseCertFrom_sound baseCert_shift64_pos baseCert_two_le_q0 baseCert_shift17_pos
      baseCert_res4_getD lbs nzs ms hbuild hcert

end Erdos542

end
