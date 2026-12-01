module

public import Erdos542.Sieve

@[expose] public section

/-!
# Erdős Problem #542 — Section 6: Closed-Form 1D Buchstab Upper Bound

Formalizes Section 6 of the elementary proof of Erdős Problem #542:
- `BuchstabTier`: tier parameters `(r₀, Pmin, α₋, α₊, E₃)` and derived constants (6.1).
- Lemma 6.1: exact LPF decomposition `windowU_lpf_decomp` (6.2), prime-window bound `f1` (6.3),
  `P`-independent monotone envelope `H1`, and closed-form integral bound `I1` (6.4).
- Lemma 6.2: pure Chebyshev–Abel composite bounds on `[2, 3)` and `[k, k + 1)` (`k ∈ {3, 4, 5}`)
  with zero Mertens-2 and zero 2D grid (6.5)–(6.6).
- Proposition 6.3: certified two-tier 1D Buchstab bounds `buchstab_tier0_bounds` (`T₀`) and
  `buchstab_tier1_bounds` (`T₁`) with zero `native_decide` and zero subinterval loops.
-/

noncomputable section

open Finset Real MeasureTheory Filter Topology

namespace Erdos542

/-! ### Buchstab Tier Parameters and Derived Constants (eq. (6.1)) -/

/-- A certified Buchstab tier `T = (r₀, Pmin, alo, ahi, E₃)` satisfying the hypotheses of §6. -/
structure BuchstabTier where
  /-- Lower bound on `log P`. -/
  r0 : ℝ
  /-- Lower bound on `P` (`Pmin ≤ exp r₀`). -/
  Pmin : ℝ
  /-- Chebyshev lower constant `alo * y ≤ ψ(y)` for `y ≥ Pmin / 4`. -/
  alo : ℝ
  /-- Chebyshev upper constant `ψ(y) ≤ ahi * y` for `y ≥ Pmin / 4`. -/
  ahi : ℝ
  /-- Mertens-3 numerator constant for `y ≥ Pmin`. -/
  E3 : ℝ
  hr0 : tailR1 ≤ r0
  hPmin : (tailP1 : ℝ) ≤ Pmin
  hPmin_le : Pmin ≤ Real.exp r0
  halo : 0 < alo
  halt : alo < ahi
  hE3 : 0 ≤ E3
  hpsi : ∀ y : ℝ, Pmin / 4 ≤ y → alo * y ≤ psiFn y ∧ psiFn y ≤ ahi * y
  hmert : ∀ y : ℝ, Pmin ≤ y →
    |Real.log (mertensD y * Real.log y) + Real.eulerMascheroniConstant| ≤ E3 / Real.log y
  hmert_ratio : ∀ y x : ℝ, Pmin ≤ y → y ≤ x →
    |Real.log ((mertensD x * Real.log x) / (mertensD y * Real.log y))| ≤ E3 / Real.log y

namespace BuchstabTier

/-- Chebyshev half-width `δ = (α₊ - α₋) / 2` (eq. (6.1)). -/
def delta (T : BuchstabTier) : ℝ := (T.ahi - T.alo) / 2

/-- Maximum log-window width `σ₀ = log 4 / r₀` (eq. (6.1)). -/
def sig0 (T : BuchstabTier) : ℝ := Real.log 4 / T.r0

/-- Mertens error factor `η₀ = exp(E₃ / r₀)` (eq. (6.1)). -/
def eta0 (T : BuchstabTier) : ℝ := Real.exp (T.E3 / T.r0)

/-- Scaled `e^γ` factor `c_γ = e^γ * η₀` (eq. (6.1)). -/
def cgam (T : BuchstabTier) : ℝ := Real.exp Real.eulerMascheroniConstant * T.eta0

/-- Prime-window Chebyshev error `δ_ψ = (α₊ - α₋) / log 4` (eq. (6.1)). -/
def dpsi (T : BuchstabTier) : ℝ := (T.ahi - T.alo) / Real.log 4

/-- Prime-window uniform cap `c_M = c_γ * (α₊ + δ_ψ)` (eq. (6.1)). -/
def cM (T : BuchstabTier) : ℝ := T.cgam * (T.ahi + T.dpsi)

/-- Algebraic prime-window upper bound `f₁^T(s)` (eq. (6.3)). -/
def f1 (T : BuchstabTier) (s : ℝ) : ℝ :=
  if s ≤ 1 + T.sig0 then T.cM
  else T.cgam * ((T.ahi / 2) * (1 / s + 1 / (s - T.sig0)) + T.dpsi / (s - T.sig0))

/-- Smooth branch of `H₁^T` on `(1 + σ₀, ∞)`. -/
def H1Hi (T : BuchstabTier) (v : ℝ) : ℝ :=
  T.cgam * (T.ahi * (Real.log (v / (v - T.sig0)) / T.sig0) + T.dpsi / (v - T.sig0))

/-- `P`-independent monotone envelope `H₁^T(v)` on `[1, 2]` (Lemma 6.1(3)). -/
def H1 (T : BuchstabTier) (v : ℝ) : ℝ :=
  if v ≤ 1 + T.sig0 then T.cM else T.H1Hi v

/-- Closed-form upper bound `I₁^T(w)` on `∫₁^w H₁^T(v) dv` (eq. (6.4)). -/
def I1 (T : BuchstabTier) (w : ℝ) : ℝ :=
  if w ≤ 1 + T.sig0 then T.cM * (w - 1)
  else T.cgam * (T.ahi * (Real.log w + T.sig0 * (1 + T.sig0) / 2) +
    T.dpsi * (Real.log w + T.sig0))

/-- Closed-form Buchstab upper bound `F₂^T(s)` on `[2, 3)` (Proposition 6.3). -/
def F2 (T : BuchstabTier) (s : ℝ) : ℝ :=
  T.f1 s + T.eta0 * (T.ahi * (T.I1 (s - 1) / s) + 2 * T.delta * T.cM / T.r0)

/-- Closed-form Buchstab upper bound `F_k^T(s)` on `[k, k + 1)` for `k ∈ {3, 4, 5}`. -/
def Fk (T : BuchstabTier) (k : ℕ) (csum blast s : ℝ) : ℝ :=
  T.f1 s + T.eta0 * ((T.ahi / s) * (T.I1 2 + csum + blast * (s - (k : ℝ))) +
    2 * T.delta * (T.cM + blast) / T.r0)

lemma r0_gt_twenty (T : BuchstabTier) : (20 : ℝ) < T.r0 := by
  have h1 : (20 : ℝ) < tailR1 := by
    unfold tailR1 tailP1; push_cast; linarith [log_P1_bounds.1]
  linarith [T.hr0]

lemma r0_pos (T : BuchstabTier) : 0 < T.r0 := lt_trans (by norm_num) T.r0_gt_twenty

lemma Pmin_ge (T : BuchstabTier) : (500000000 : ℝ) ≤ T.Pmin := by
  have : (tailP1 : ℝ) = 500000000 := by unfold tailP1; norm_num
  linarith [T.hPmin]

lemma ahi_pos (T : BuchstabTier) : 0 < T.ahi := lt_trans T.halo T.halt

lemma delta_pos (T : BuchstabTier) : 0 < T.delta := by
  unfold delta; linarith [T.halt]

lemma sig0_pos (T : BuchstabTier) : 0 < T.sig0 :=
  div_pos (Real.log_pos (by norm_num)) T.r0_pos

lemma sig0_lt (T : BuchstabTier) : T.sig0 < 1 / 10 := by
  unfold sig0
  rw [div_lt_iff₀ T.r0_pos]
  linarith [log_four_bounds.2, T.r0_gt_twenty]

lemma one_le_eta0 (T : BuchstabTier) : 1 ≤ T.eta0 :=
  Real.one_le_exp (div_nonneg T.hE3 T.r0_pos.le)

lemma eta0_pos (T : BuchstabTier) : 0 < T.eta0 := lt_of_lt_of_le one_pos T.one_le_eta0

lemma cgam_pos (T : BuchstabTier) : 0 < T.cgam :=
  mul_pos (Real.exp_pos _) T.eta0_pos

lemma dpsi_pos (T : BuchstabTier) : 0 < T.dpsi :=
  div_pos (by linarith [T.halt]) (Real.log_pos (by norm_num))

lemma cM_pos (T : BuchstabTier) : 0 < T.cM :=
  mul_pos T.cgam_pos (add_pos T.ahi_pos T.dpsi_pos)

lemma le_of_r0_le_log (T : BuchstabTier) {y : ℝ} (hy : 0 < y) (hr : T.r0 ≤ Real.log y) :
    T.Pmin ≤ y :=
  T.hPmin_le.trans ((Real.exp_le_exp.mpr hr).trans_eq (Real.exp_log hy))

lemma rPsi_abs_le (T : BuchstabTier) {y : ℝ} (hy : T.Pmin / 4 ≤ y) :
    |psiFn y - ((T.alo + T.ahi) / 2) * y| ≤ T.delta * y := by
  obtain ⟨hlo, hhi⟩ := T.hpsi y hy
  rw [abs_le]; unfold delta; constructor <;> linarith

lemma inv_mertensD_log4_le (T : BuchstabTier) {y : ℝ} (hy : 0 < y) (hr : T.r0 ≤ Real.log y) :
    1 / (mertensD y * Real.log 4) ≤ T.cgam * Real.log y / Real.log 4 := by
  have hPy : T.Pmin ≤ y := T.le_of_r0_le_log hy hr
  have hly : 0 < Real.log y := lt_of_lt_of_le T.r0_pos hr
  have hDy : 0 < mertensD y := mertensD_pos y
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hm := (abs_le.mp (T.hmert y hPy)).1
  have hle : -(Real.log (mertensD y * Real.log y) + Real.eulerMascheroniConstant) ≤
      T.E3 / T.r0 :=
    (by linarith : _ ≤ T.E3 / Real.log y).trans
      (div_le_div_of_nonneg_left T.hE3 T.r0_pos hr)
  have hexp : Real.exp (-(Real.log (mertensD y * Real.log y) + Real.eulerMascheroniConstant)) ≤
      T.eta0 := Real.exp_le_exp.mpr hle
  rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (mul_pos hDy hly)] at hexp
  have h1 : 1 / mertensD y ≤ T.cgam * Real.log y := by
    rw [div_le_iff₀ hDy]
    have hmul := mul_le_mul_of_nonneg_left hexp
      (mul_pos (mul_pos hDy hly) (Real.exp_pos Real.eulerMascheroniConstant)).le
    have hsimp :
        mertensD y * Real.log y * Real.exp Real.eulerMascheroniConstant *
          ((mertensD y * Real.log y)⁻¹ * Real.exp (-Real.eulerMascheroniConstant)) = 1 := by
      rw [Real.exp_neg]; field_simp
    rw [hsimp] at hmul
    unfold cgam; linarith
  have hdiv := div_le_div_of_nonneg_right h1 hl4.le
  rwa [show 1 / (mertensD y * Real.log 4) = (1 / mertensD y) / Real.log 4 by ring]

lemma mertensD_div_le (T : BuchstabTier) {P p : ℝ} (hP : 0 < P) (hrP : T.r0 ≤ Real.log P)
    (hPp : P ≤ p) :
    mertensD p / mertensD P ≤ T.eta0 * (Real.log P / Real.log p) := by
  have hPm : T.Pmin ≤ P := T.le_of_r0_le_log hP hrP
  have hP1 : 1 < P := by linarith [T.Pmin_ge]
  have hrP_pos : 0 < Real.log P := lt_of_lt_of_le T.r0_pos hrP
  have hrp_pos : 0 < Real.log p := lt_of_lt_of_le hrP_pos (Real.log_le_log hP hPp)
  have h1 := (abs_le.mp (T.hmert_ratio P p hPm hPp)).2
  have h2 : Real.log ((mertensD p * Real.log p) / (mertensD P * Real.log P)) ≤ T.E3 / T.r0 :=
    h1.trans (div_le_div_of_nonneg_left T.hE3 T.r0_pos hrP)
  have h3 : (mertensD p * Real.log p) / (mertensD P * Real.log P) ≤ T.eta0 := by
    rw [← Real.exp_log (div_pos (mul_pos (mertensD_pos p) hrp_pos)
      (mul_pos (mertensD_pos P) hrP_pos))]
    exact Real.exp_le_exp.mpr h2
  have h4 := mul_le_mul_of_nonneg_right h3 (div_pos hrP_pos hrp_pos).le
  have hsimp : (mertensD p * Real.log p) / (mertensD P * Real.log P) *
      (Real.log P / Real.log p) = mertensD p / mertensD P := by field_simp
  rwa [hsimp] at h4

end BuchstabTier

/-! ### Lemma 6.1: LPF Decomposition, Prime Window Bound, and Monotone Envelope `H₁` -/

/-- **Lemma 6.1(1) (Exact LPF decomposition, eq. (6.2))**: for every integer `P ≥ 2` and real
`x ≥ P`, `U_P^{(4)}(x)` splits into primes `p ∈ [P, x]` with `p > x / 4` plus composites grouped
uniquely by their least prime factor `p ∈ [P, √x]`. -/
lemma windowU_lpf_decomp {P : ℕ} (hP : 2 ≤ P) {x : ℝ} (hx : (P : ℝ) ≤ x) :
    windowU P x =
      (∑ p ∈ (Icc P ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ x / 4 < (p : ℝ)), (1 : ℝ) / (p : ℝ)) +
      ∑ p ∈ (Icc P ⌊Real.sqrt x⌋₊).filter Nat.Prime,
        ((1 : ℝ) / (p : ℝ)) * windowU p (x / (p : ℝ)) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  set S : Finset ℕ := (Icc 2 ⌊x⌋₊).filter (fun u : ℕ ↦ x / 4 < (u : ℝ) ∧ P ≤ u.minFac)
  change (∑ u ∈ S, (1 : ℝ) / (u : ℝ)) = _
  rw [← sum_filter_add_sum_filter_not S Nat.Prime]
  congr 1
  · congr 1; ext p
    simp only [S, mem_filter, mem_Icc]
    refine ⟨fun ⟨⟨⟨_, hpx⟩, hx4, hPm⟩, hpr⟩ ↦ ⟨⟨hPm.trans_eq hpr.minFac_eq, hpx⟩, hpr, hx4⟩,
      fun ⟨⟨hPp, hpx⟩, hpr, hx4⟩ ↦ ⟨⟨⟨hP.trans hPp, hpx⟩, hx4, hpr.minFac_eq.symm ▸ hPp⟩, hpr⟩⟩
  · set Pset : Finset ℕ := (Icc P ⌊Real.sqrt x⌋₊).filter Nat.Prime
    let Mset (p : ℕ) : Finset ℕ :=
      (Icc 2 ⌊x / (p : ℝ)⌋₊).filter (fun m : ℕ ↦ (x / (p : ℝ)) / 4 < (m : ℝ) ∧ p ≤ m.minFac)
    have hrhs : ∑ p ∈ Pset, ((1 : ℝ) / (p : ℝ)) * windowU p (x / (p : ℝ)) =
        ∑ pm ∈ Pset.sigma Mset, (1 : ℝ) / ((pm.1 * pm.2 : ℕ) : ℝ) := by
      rw [sum_sigma]
      refine sum_congr rfl fun p _ ↦ ?_
      unfold windowU; rw [mul_sum]
      refine sum_congr rfl fun m _ ↦ by push_cast; ring
    rw [hrhs]; symm
    refine sum_nbij (fun pm ↦ pm.1 * pm.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨p, m⟩ hpm
      obtain ⟨hpP, hmM⟩ := mem_sigma.mp hpm
      obtain ⟨hpI, hpr⟩ := mem_filter.mp hpP
      obtain ⟨hPp, _⟩ := mem_Icc.mp hpI
      obtain ⟨hmI, hm4, hpmf⟩ := mem_filter.mp hmM
      obtain ⟨hm2, hmx⟩ := mem_Icc.mp hmI
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hpm_le : ((p * m : ℕ) : ℝ) ≤ x := by
        rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_left ((Nat.le_floor_iff (by positivity)).mp hmx)
          hp_pos.le).trans_eq (mul_div_cancel₀ x hp_pos.ne')
      have hpm_gt : x / 4 < ((p * m : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        have := mul_lt_mul_of_pos_left hm4 hp_pos
        rwa [show (p : ℝ) * (x / (p : ℝ) / 4) = x / 4 by field_simp] at this
      have hmf_eq : (p * m).minFac = p := by
        have hle : (p * m).minFac ≤ p := Nat.minFac_le_of_dvd hpr.two_le (dvd_mul_right p m)
        have hpr_u : (p * m).minFac.Prime := Nat.minFac_prime (by nlinarith [hpr.two_le])
        have hdvd := Nat.minFac_dvd (p * m)
        rcases hpr_u.dvd_mul.mp hdvd with h1 | h2
        · exact ((hpr.dvd_iff_eq hpr_u.ne_one).mp h1).symm
        · exact le_antisymm hle (hpmf.trans (Nat.minFac_le_of_dvd hpr_u.two_le h2))
      have hnot_pr : ¬ (p * m).Prime :=
        Nat.not_prime_mul hpr.ne_one (by change 2 ≤ m at hm2; omega)
      have hPp_mf : P ≤ (p * m).minFac := by rwa [hmf_eq]
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith [hpr.two_le],
        (Nat.le_floor_iff hx_pos.le).mpr hpm_le⟩, hpm_gt, hPp_mf⟩, hnot_pr⟩
    · rintro ⟨p₁, m₁⟩ h1 ⟨p₂, m₂⟩ h2 heq
      dsimp only at heq
      obtain ⟨hp1, hm1⟩ := mem_sigma.mp (mem_coe.mp h1)
      obtain ⟨hp2, hm2⟩ := mem_sigma.mp (mem_coe.mp h2)
      have hpr1 : p₁.Prime := (mem_filter.mp hp1).2
      have hpr2 : p₂.Prime := (mem_filter.mp hp2).2
      have hmf1 : (p₁ * m₁).minFac = p₁ := by
        have hpmf := (mem_filter.mp hm1).2.2
        have hm2' := (mem_Icc.mp (mem_filter.mp hm1).1).1
        have hle := Nat.minFac_le_of_dvd hpr1.two_le (dvd_mul_right p₁ m₁)
        have hpru := Nat.minFac_prime (n := p₁ * m₁) (by nlinarith [hpr1.two_le])
        rcases hpru.dvd_mul.mp (Nat.minFac_dvd (p₁ * m₁)) with hd | hd
        · exact ((hpr1.dvd_iff_eq hpru.ne_one).mp hd).symm
        · exact le_antisymm hle (hpmf.trans (Nat.minFac_le_of_dvd hpru.two_le hd))
      have hmf2 : (p₂ * m₂).minFac = p₂ := by
        have hpmf := (mem_filter.mp hm2).2.2
        have hm2' := (mem_Icc.mp (mem_filter.mp hm2).1).1
        have hle := Nat.minFac_le_of_dvd hpr2.two_le (dvd_mul_right p₂ m₂)
        have hpru := Nat.minFac_prime (n := p₂ * m₂) (by nlinarith [hpr2.two_le])
        rcases hpru.dvd_mul.mp (Nat.minFac_dvd (p₂ * m₂)) with hd | hd
        · exact ((hpr2.dvd_iff_eq hpru.ne_one).mp hd).symm
        · exact le_antisymm hle (hpmf.trans (Nat.minFac_le_of_dvd hpru.two_le hd))
      have hpeq : p₁ = p₂ := by rw [← hmf1, heq, hmf2]
      subst hpeq
      exact Sigma.ext rfl (heq_of_eq (Nat.eq_of_mul_eq_mul_left hpr1.pos heq))
    · intro u hu
      obtain ⟨huS, hnot_pr⟩ := mem_filter.mp (mem_coe.mp hu)
      obtain ⟨huI, hx4, hPmf⟩ := mem_filter.mp huS
      obtain ⟨hu2, hux⟩ := mem_Icc.mp huI
      set p := u.minFac
      have hpr : p.Prime := Nat.minFac_prime (by omega)
      have hdvd : p ∣ u := Nat.minFac_dvd u
      set m := u / p
      have hpm : p * m = u := Nat.mul_div_cancel' hdvd
      have hm2 : 2 ≤ m := by
        by_contra! hlt
        interval_cases m
        · rw [mul_zero] at hpm; omega
        · rw [mul_one] at hpm; exact hnot_pr (hpm ▸ hpr)
      have hpmf : p ≤ m.minFac :=
        Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
          ((Nat.minFac_dvd m).trans ⟨p, by rw [← hpm, mul_comm]⟩)
      have hpm_le : p ≤ m := hpmf.trans (Nat.minFac_le (by omega))
      have hux_r : (u : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp hux
      have hpsq : (p : ℝ) ≤ Real.sqrt x := by
        refine Real.le_sqrt_of_sq_le ?_
        have : p * p ≤ u := by rw [← hpm]; exact Nat.mul_le_mul_left p hpm_le
        have : ((p * p : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast this
        rw [Nat.cast_mul] at this; nlinarith
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hmx : (m : ℝ) ≤ x / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos, mul_comm, ← Nat.cast_mul, hpm]; exact hux_r
      have hm4 : (x / (p : ℝ)) / 4 < (m : ℝ) := by
        rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ hp_pos]
        have : (u : ℝ) = (p : ℝ) * (m : ℝ) := by exact_mod_cast hpm.symm
        linarith
      refine ⟨⟨p, m⟩, mem_coe.mpr (mem_sigma.mpr ⟨?_, ?_⟩), hpm⟩
      · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hPmf,
          (Nat.le_floor_iff (Real.sqrt_nonneg x)).mpr hpsq⟩, hpr⟩
      · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hm2,
          (Nat.le_floor_iff (by positivity)).mpr hmx⟩, hm4, hpmf⟩

/-- For `1 ≤ s < 2` and `P ≥ 2`, the composite sum in (6.2) is empty. -/
private lemma windowU_eq_primes_of_lt_two {P : ℕ} (hP : 2 ≤ P) {s : ℝ}
    (hs1 : 1 ≤ s) (hs2 : s < 2) :
    windowU P ((P : ℝ) ^ s) =
      ∑ p ∈ (Icc P ⌊(P : ℝ) ^ s⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (P : ℝ) ^ s / 4 < (p : ℝ)),
        (1 : ℝ) / (p : ℝ) := by
  have hP1 : (1 : ℝ) < (P : ℝ) := by exact_mod_cast (show 1 < P by omega)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hPx : (P : ℝ) ≤ (P : ℝ) ^ s := by
    conv_lhs => rw [← Real.rpow_one (P : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hP1.le hs1
  rw [windowU_lpf_decomp hP hPx]
  have hsqrt_lt : Real.sqrt ((P : ℝ) ^ s) < (P : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hP_pos.le]
    conv_rhs => rw [← Real.rpow_one (P : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt hP1 (by linarith)
  have hemp : ∑ p ∈ (Icc P ⌊Real.sqrt ((P : ℝ) ^ s)⌋₊).filter Nat.Prime,
      ((1 : ℝ) / (p : ℝ)) * windowU p ((P : ℝ) ^ s / (p : ℝ)) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    exfalso
    obtain ⟨hPp, hps⟩ := mem_Icc.mp (mem_filter.mp hp).1
    have h1 : (p : ℝ) ≤ Real.sqrt ((P : ℝ) ^ s) :=
      (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp hps
    have h2 : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast hPp
    linarith
  rw [hemp, add_zero]

/-- Chebyshev–Abel prime reciprocal bound on `(a, x]` (`T.Pmin / 4 ≤ a ≤ x`). -/
private lemma prime_sum_Ioc_le (T : BuchstabTier) {a x : ℝ}
    (ha : T.Pmin / 4 ≤ a) (hax : a ≤ x) :
    ∑ p ∈ (Ioc ⌊a⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      T.ahi * Real.log (Real.log x / Real.log a) + (T.ahi - T.alo) / Real.log a := by
  have ha_gt : (2 : ℝ) < a := by linarith [T.Pmin_ge]
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlx : 0 < Real.log x := lt_of_lt_of_le hla (Real.log_le_log (by linarith) hax)
  let f (t : ℝ) : ℝ := 1 / (t * Real.log t)
  let f' (t : ℝ) : ℝ := -(1 + Real.log t) / (t * Real.log t) ^ 2
  have hf_der : ∀ t : ℝ, 1 < t → HasDerivAt f (f' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have hlt0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
    have hmul : HasDerivAt (fun u : ℝ ↦ u * Real.log u) (Real.log t + 1) t :=
      ((hasDerivAt_id' t).mul (Real.hasDerivAt_log ht0)).congr_deriv (by field_simp)
    exact ((hmul.inv (mul_ne_zero ht0 hlt0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by simp [f])).congr_deriv (by dsimp only [f']; ring)
  have hstep1 : ∑ p ∈ (Ioc ⌊a⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      ∑ n ∈ Ioc ⌊a⌋₊ ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * f (n : ℝ) := by
    rw [sum_filter]
    refine sum_le_sum fun n hn ↦ ?_
    have hn1 : (1 : ℝ) < (n : ℝ) := by
      have : ⌊a⌋₊ < n := (mem_Ioc.mp hn).1
      have : a < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one a) (by exact_mod_cast this)
      linarith
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    split_ifs with hpr
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
      exact le_of_eq (by dsimp only [f]; field_simp)
    · exact mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))
        (by dsimp only [f]; positivity)
  have hf_diff : ∀ t ∈ Set.Icc a x, DifferentiableAt ℝ f t :=
    fun t ht ↦ (hf_der t (by linarith [ht.1])).differentiableAt
  have hder_eq : ∀ t ∈ Set.Icc a x, deriv f t = f' t :=
    fun t ht ↦ (hf_der t (by linarith [ht.1])).deriv
  have hlog_c : ContinuousOn Real.log (Set.Icc a x) :=
    Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (by linarith [ht.1])
  have hf'_cont : ContinuousOn f' (Set.Icc a x) :=
    ContinuousOn.div (continuousOn_const.add hlog_c).neg
      ((continuousOn_id.mul hlog_c).pow 2)
      fun t ht ↦ pow_ne_zero 2 (mul_ne_zero (by dsimp; linarith [ht.1])
        (Real.log_pos (by linarith [ht.1])).ne')
  have hf_int : IntegrableOn (deriv f) (Set.Icc a x) :=
    (hf'_cont.integrableOn_Icc).congr_fun (fun t ht ↦ (hder_eq t ht).symm) measurableSet_Icc
  have habel := abel_psi_Ioc (by linarith : 0 ≤ a) hax hf_diff hf_int
  -- Bound the integral term `-∫_{Ioc a x} ψ(t) f'(t) dt`
  let g (t : ℝ) : ℝ := 1 / (t * Real.log t) + 1 / (t * (Real.log t) ^ 2)
  have hg_cont : ContinuousOn g (Set.Icc a x) :=
    ContinuousOn.add
      (continuousOn_const.div (continuousOn_id.mul hlog_c)
        fun t ht ↦ mul_ne_zero (by dsimp; linarith [ht.1]) (Real.log_pos (by linarith [ht.1])).ne')
      (continuousOn_const.div (continuousOn_id.mul (hlog_c.pow 2))
        fun t ht ↦ mul_ne_zero (by dsimp; linarith [ht.1])
          (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'))
  have hint_psi : IntegrableOn (fun t : ℝ ↦ -(psiFn t * deriv f t)) (Set.Ioc a x) := by
    refine IntegrableOn.neg ⟨(psiFn_monotone.measurable.aestronglyMeasurable).mul
      (hf_int.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable, ?_⟩
    have hdom0 : IntegrableOn (fun t : ℝ ↦ T.ahi * g t) (Set.Ioc a x) volume :=
      (hg_cont.const_mul T.ahi).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine HasFiniteIntegral.mono' hdom0.hasFiniteIntegral
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    have ht1 : 1 < t := by linarith [ht.1]
    have hlt : 0 < Real.log t := Real.log_pos ht1
    have hps_nn : 0 ≤ psiFn t :=
      (mul_nonneg T.halo.le (by linarith)).trans (T.hpsi t (by linarith [ht.1])).1
    have hps_hi : psiFn t ≤ T.ahi * t := (T.hpsi t (by linarith [ht.1])).2
    rw [hder_eq t ⟨ht.1.le, ht.2⟩, Real.norm_eq_abs, abs_mul, abs_of_nonneg hps_nn]
    have hf'_abs : |f' t| = (1 + Real.log t) / (t * Real.log t) ^ 2 := by
      dsimp only [f']; rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    rw [hf'_abs]
    calc
      psiFn t * ((1 + Real.log t) / (t * Real.log t) ^ 2)
        ≤ (T.ahi * t) * ((1 + Real.log t) / (t * Real.log t) ^ 2) :=
          mul_le_mul_of_nonneg_right hps_hi (by positivity)
      _ = T.ahi * g t := by dsimp only [g]; field_simp; ring
  have hint_le : -(∫ t in Set.Ioc a x, psiFn t * deriv f t) ≤
      T.ahi * (Real.log (Real.log x / Real.log a) + 1 / Real.log a - 1 / Real.log x) := by
    rw [← integral_neg]
    have hdom : IntegrableOn (fun t : ℝ ↦ T.ahi * g t) (Set.Ioc a x) :=
      (hg_cont.const_mul T.ahi).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hle1 : ∫ t in Set.Ioc a x, -(psiFn t * deriv f t) ≤
        ∫ t in Set.Ioc a x, T.ahi * g t := by
      refine setIntegral_mono_on hint_psi hdom measurableSet_Ioc fun t ht ↦ ?_
      have ht1 : 1 < t := by linarith [ht.1]
      have hlt : 0 < Real.log t := Real.log_pos ht1
      have hps_hi : psiFn t ≤ T.ahi * t := (T.hpsi t (by linarith [ht.1])).2
      rw [hder_eq t ⟨ht.1.le, ht.2⟩]
      calc
        -(psiFn t * f' t) = psiFn t * ((1 + Real.log t) / (t * Real.log t) ^ 2) := by
          dsimp only [f']; ring
        _ ≤ (T.ahi * t) * ((1 + Real.log t) / (t * Real.log t) ^ 2) :=
          mul_le_mul_of_nonneg_right hps_hi (by positivity)
        _ = T.ahi * g t := by dsimp only [g]; field_simp; ring
    have hg_eval : ∫ t in Set.Ioc a x, g t =
        Real.log (Real.log x / Real.log a) + 1 / Real.log a - 1 / Real.log x := by
      rw [← intervalIntegral.integral_of_le hax]
      let G (t : ℝ) : ℝ := Real.log (Real.log t) - 1 / Real.log t
      have hG_der : ∀ t ∈ Set.uIcc a x, HasDerivAt G (g t) t := by
        rw [Set.uIcc_of_le hax]; intro t ht
        have ht1 : 1 < t := by linarith [ht.1]
        have hlt : 0 < Real.log t := Real.log_pos ht1
        have hd1 : HasDerivAt (fun u : ℝ ↦ Real.log (Real.log u)) (1 / (t * Real.log t)) t :=
          ((Real.hasDerivAt_log hlt.ne').comp t
            (Real.hasDerivAt_log (by linarith))).congr_deriv (by field_simp)
        have hd2 : HasDerivAt (fun u : ℝ ↦ (Real.log u)⁻¹) (-(1 / (t * (Real.log t) ^ 2))) t :=
          ((Real.hasDerivAt_log (by linarith : t ≠ 0)).inv hlt.ne').congr_deriv (by field_simp)
        exact ((hd1.sub hd2).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u ↦ by simp [G, one_div])).congr_deriv
            (by dsimp only [g]; rw [sub_neg_eq_add])
      have hgi : IntervalIntegrable g volume a x :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hax).mpr
          (hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_der hgi]
      simp only [G, Real.log_div hlx.ne' hla.ne']; ring
    rw [integral_const_mul, hg_eval] at hle1
    exact hle1
  have hbx : psiFn x * f x ≤ T.ahi / Real.log x := by
    have hx_pos : 0 < x := by linarith
    calc
      psiFn x * f x ≤ (T.ahi * x) * (1 / (x * Real.log x)) :=
        mul_le_mul_of_nonneg_right (T.hpsi x (by linarith)).2 (by positivity)
      _ = T.ahi / Real.log x := by field_simp
  have hba : T.alo / Real.log a ≤ psiFn a * f a := by
    have ha_pos : 0 < a := by linarith
    calc
      T.alo / Real.log a = (T.alo * a) * (1 / (a * Real.log a)) := by field_simp
      _ ≤ psiFn a * f a := mul_le_mul_of_nonneg_right (T.hpsi a ha).1 (by positivity)
  rw [mul_comm (psiFn x)] at hbx; rw [mul_comm (psiFn a)] at hba
  have hcomm : ∫ t in Set.Ioc a x, deriv f t * psiFn t =
      ∫ t in Set.Ioc a x, psiFn t * deriv f t :=
    setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ mul_comm _ _
  have halg : T.ahi * (Real.log (Real.log x / Real.log a) + 1 / Real.log a - 1 / Real.log x) +
      T.ahi / Real.log x - T.alo / Real.log a =
      T.ahi * Real.log (Real.log x / Real.log a) + (T.ahi - T.alo) / Real.log a := by ring
  linarith

/-- Integral representation `log(v / (v - d)) / d = ∫₀¹ 1 / (v - θ d) dθ` (`0 < d < v`), yielding
monotonicity in `d`, upper bound `1` when `d ≤ v - 1`, and trapezoidal bound `(1/v + 1/(v-d))/2`. -/
private lemma log_div_sub_props {v d : ℝ} (hd : 0 < d) (hdv : d < v) :
    (∀ {d' : ℝ}, d ≤ d' → d' < v →
      Real.log (v / (v - d)) / d ≤ Real.log (v / (v - d')) / d') ∧
    (d ≤ v - 1 → Real.log (v / (v - d)) / d ≤ 1) ∧
    Real.log (v / (v - d)) / d ≤ (1 / 2 : ℝ) * (1 / v + 1 / (v - d)) := by
  have hint_eq : ∀ {c : ℝ}, 0 < c → c < v →
      ∫ θ in (0 : ℝ)..1, 1 / (v - θ * c) = Real.log (v / (v - c)) / c := by
    intro c hc hcv
    let G (θ : ℝ) : ℝ := -(Real.log (v - θ * c) / c)
    have hder : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (1 / (v - θ * c)) θ := by
      rw [Set.uIcc_of_le zero_le_one]; intro θ hθ
      have hpos : 0 < v - θ * c := by nlinarith [hθ.1, hθ.2]
      have hlin : HasDerivAt (fun u : ℝ ↦ v - u * c) (-c) θ :=
        ((hasDerivAt_const θ v).sub ((hasDerivAt_id' θ).mul_const c)).congr_deriv (by ring)
      have hlg := ((Real.hasDerivAt_log hpos.ne').comp θ hlin).div_const c
      exact hlg.neg.congr_deriv (by field_simp)
    have hcont : ContinuousOn (fun θ : ℝ ↦ 1 / (v - θ * c)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact continuousOn_const.div
        (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
        fun θ hθ ↦ ne_of_gt (by nlinarith [hθ.1, hθ.2])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
    have hv_pos : 0 < v := by linarith
    have hvc_pos : 0 < v - c := by linarith
    simp only [G, zero_mul, sub_zero, one_mul, Real.log_div hv_pos.ne' hvc_pos.ne']; ring
  have hci : ∀ {c : ℝ}, 0 < c → c < v →
      IntervalIntegrable (fun θ : ℝ ↦ 1 / (v - θ * c)) volume 0 1 := by
    intro c hc hcv
    refine (ContinuousOn.div continuousOn_const
      (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
      fun θ hθ ↦ ?_).intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one] at hθ
    have : 0 < v - θ * c := by nlinarith [hθ.1, hθ.2]
    exact this.ne'
  refine ⟨fun {d'} hdd' hd'v ↦ ?_, fun hd1 ↦ ?_, ?_⟩
  · rw [← hint_eq hd hdv, ← hint_eq (lt_of_lt_of_le hd hdd') hd'v]
    refine intervalIntegral.integral_mono_on zero_le_one (hci hd hdv)
      (hci (lt_of_lt_of_le hd hdd') hd'v) fun θ hθ ↦ ?_
    exact one_div_le_one_div_of_le (by nlinarith [hθ.1, hθ.2]) (by nlinarith [hθ.1])
  · rw [← hint_eq hd hdv]
    calc
      ∫ θ in (0 : ℝ)..1, 1 / (v - θ * d) ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on zero_le_one (hci hd hdv) intervalIntegrable_const
          fun θ hθ ↦ div_le_one_of_le₀ (by nlinarith [hθ.1, hθ.2]) (by nlinarith [hθ.1, hθ.2])
      _ = 1 := by simp
  · rw [← hint_eq hd hdv]
    let lin (θ : ℝ) : ℝ := θ / (v - d) + (1 - θ) / v
    have hlin_int : IntervalIntegrable lin volume 0 1 :=
      ((continuous_id.div_const _).add
        ((continuous_const.sub continuous_id).div_const _)).intervalIntegrable 0 1
    have hle : ∫ θ in (0 : ℝ)..1, 1 / (v - θ * d) ≤ ∫ θ in (0 : ℝ)..1, lin θ := by
      refine intervalIntegral.integral_mono_on zero_le_one (hci hd hdv) hlin_int fun θ hθ ↦ ?_
      have hv_pos : 0 < v := by linarith
      have hvd_pos : 0 < v - d := by linarith
      have hvθ_pos : 0 < v - θ * d := by nlinarith [hθ.1, hθ.2]
      have hdiff : lin θ - 1 / (v - θ * d) =
          θ * (1 - θ) * d ^ 2 / ((v - d) * v * (v - θ * d)) := by
        dsimp only [lin]; field_simp; ring
      have hnn : 0 ≤ θ * (1 - θ) * d ^ 2 / ((v - d) * v * (v - θ * d)) :=
        div_nonneg (mul_nonneg (mul_nonneg hθ.1 (by linarith [hθ.2])) (sq_nonneg d)) (by positivity)
      linarith
    have heval : ∫ θ in (0 : ℝ)..1, lin θ = (1 / 2 : ℝ) * (1 / v + 1 / (v - d)) := by
      let L (θ : ℝ) : ℝ := (θ ^ 2 / 2) / (v - d) + (θ - θ ^ 2 / 2) / v
      have hL : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt L (lin θ) θ := fun θ _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) θ θ := by
          simpa using ((hasDerivAt_pow 2 θ).div_const 2)
        have h2 := (h1.div_const (v - d)).add (((hasDerivAt_id' θ).sub h1).div_const v)
        exact h2.congr_deriv (by dsimp only [lin])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hL hlin_int]
      simp only [L]; ring
    linarith

/-- **Lemma 6.1(2) (Prime window bound)**: for every integer `P ≥ 2` with `log P ≥ T.r0` and every
`s ≥ 1`, the normalized prime window is bounded by `T.H1 s` and by `T.f1 s`, and `T.H1 s ≤ T.f1 s`
and `T.f1` is positive and antitone on `[1, ∞)`. -/
lemma prime_window_le_H1 (T : BuchstabTier) {P : ℕ} (hP : 2 ≤ P)
    (hrP : T.r0 ≤ Real.log (P : ℝ)) {s : ℝ} (hs : 1 ≤ s) :
    (1 / (mertensD (P : ℝ) * Real.log 4)) *
      (∑ p ∈ (Icc P ⌊(P : ℝ) ^ s⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (P : ℝ) ^ s / 4 < (p : ℝ)),
        (1 : ℝ) / (p : ℝ)) ≤ T.H1 s := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hP1 : (1 : ℝ) < (P : ℝ) := by exact_mod_cast (show 1 < P by omega)
  have hPm : T.Pmin ≤ (P : ℝ) := T.le_of_r0_le_log hP_pos hrP
  have hP_big : (500000000 : ℝ) ≤ (P : ℝ) := T.Pmin_ge.trans hPm
  set rP : ℝ := Real.log (P : ℝ)
  have hrP_pos : 0 < rP := lt_of_lt_of_le T.r0_pos hrP
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set dP : ℝ := Real.log 4 / rP
  have hdP_pos : 0 < dP := div_pos hl4 hrP_pos
  have hdP_le : dP ≤ T.sig0 := div_le_div_of_nonneg_left hl4.le T.r0_pos hrP
  set x : ℝ := (P : ℝ) ^ s
  have hx_ge : (P : ℝ) ≤ x := by
    dsimp only [x]; conv_lhs => rw [← Real.rpow_one (P : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hP1.le hs
  have hlogx : Real.log x = s * rP := Real.log_rpow hP_pos s
  have hD_le : 1 / (mertensD (P : ℝ) * Real.log 4) ≤ T.cgam / dP := by
    have := T.inv_mertensD_log4_le hP_pos hrP
    simpa only [dP, div_div_eq_mul_div, mul_div_assoc] using this
  have hdpsi_eq : (T.ahi - T.alo) / (rP * dP) = T.dpsi := by
    dsimp only [dP, BuchstabTier.dpsi]; rw [mul_div_cancel₀ _ hrP_pos.ne']
  by_cases hsd : s ≤ 1 + dP
  · -- Subcase `1 ≤ s ≤ 1 + dP`: also `s ≤ 1 + σ₀`, so `T.H1 s = T.cM`
    have hs_sig : s ≤ 1 + T.sig0 := by linarith
    rw [BuchstabTier.H1, if_pos hs_sig]
    -- Apply `prime_sum_Ioc_le` to `a = P - ε` (`0 < ε < 1/2`) and let `ε → 0⁺`
    have hsum_le : ∑ p ∈ (Icc P ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ x / 4 < (p : ℝ)),
          (1 : ℝ) / (p : ℝ) ≤
        T.ahi * Real.log s + (T.ahi - T.alo) / rP := by
      have hfor_eps : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
          ∑ p ∈ (Icc P ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ x / 4 < (p : ℝ)),
            (1 : ℝ) / (p : ℝ) ≤
          T.ahi * Real.log ((s * rP) / Real.log ((P : ℝ) - ε)) +
            (T.ahi - T.alo) / Real.log ((P : ℝ) - ε) := by
        intro ε hε0 hε1
        have ha_ge : T.Pmin / 4 ≤ (P : ℝ) - ε := by linarith
        have hfl_eq : ⌊(P : ℝ) - ε⌋₊ = P - 1 := by
          refine (Nat.floor_eq_iff (by linarith)).mpr ?_
          have h1 : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
          rw [h1]; exact ⟨by linarith, by linarith⟩
        have hsub : (Icc P ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ x / 4 < (p : ℝ)) ⊆
            (Ioc ⌊(P : ℝ) - ε⌋₊ ⌊x⌋₊).filter Nat.Prime := by
          intro p hp
          obtain ⟨hpI, hpr, _⟩ := mem_filter.mp hp
          obtain ⟨hPp, hpx⟩ := mem_Icc.mp hpI
          exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by rw [hfl_eq]; omega, hpx⟩, hpr⟩
        refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
        have hPx : (P : ℝ) ≤ x := by
          conv_lhs => rw [← Real.rpow_one (P : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ P by omega)) hs
        simpa only [hlogx] using prime_sum_Ioc_le T ha_ge (by linarith : (P : ℝ) - ε ≤ x)
      -- Pass `ε → 0⁺` along `ε_n = 1 / (n + 3)`
      have hlim : Tendsto (fun n : ℕ ↦
          T.ahi * Real.log ((s * rP) / Real.log ((P : ℝ) - 1 / ((n : ℝ) + 3))) +
            (T.ahi - T.alo) / Real.log ((P : ℝ) - 1 / ((n : ℝ) + 3)))
          atTop (nhds (T.ahi * Real.log ((s * rP) / rP) + (T.ahi - T.alo) / rP)) := by
        have h1 : Tendsto (fun n : ℕ ↦ (P : ℝ) - 1 / ((n : ℝ) + 3)) atTop (nhds (P : ℝ)) := by
          have hz : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (nhds 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).comp
              (tendsto_add_atTop_nat 2)).congr fun n ↦ by
                simp only [Function.comp_apply]; push_cast; ring
          simpa using (tendsto_const_nhds (x := (P : ℝ))).sub hz
        have h2 : Tendsto (fun n : ℕ ↦ Real.log ((P : ℝ) - 1 / ((n : ℝ) + 3)))
            atTop (nhds rP) := (Real.continuousAt_log hP_pos.ne').tendsto.comp h1
        have h3 : Tendsto (fun n : ℕ ↦ (s * rP) / Real.log ((P : ℝ) - 1 / ((n : ℝ) + 3)))
            atTop (nhds ((s * rP) / rP)) := tendsto_const_nhds.div h2 hrP_pos.ne'
        have hs_pos : 0 < (s * rP) / rP := by positivity
        exact ((Real.continuousAt_log hs_pos.ne').tendsto.comp h3).const_mul T.ahi |>.add
          (tendsto_const_nhds.div h2 hrP_pos.ne')
      rw [mul_div_cancel_right₀ s hrP_pos.ne'] at hlim
      refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hfor_eps _ (by positivity) ?_)
      exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hls : Real.log s ≤ dP :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    calc
      _ ≤ (T.cgam / dP) * (T.ahi * Real.log s + (T.ahi - T.alo) / rP) :=
          mul_le_mul hD_le hsum_le (sum_nonneg fun _ _ ↦ by positivity)
            (div_nonneg T.cgam_pos.le hdP_pos.le)
      _ = T.cgam * (T.ahi * (Real.log s / dP) + (T.ahi - T.alo) / (rP * dP)) := by
          field_simp
      _ ≤ T.cgam * (T.ahi * 1 + T.dpsi) := by
          rw [hdpsi_eq]
          exact mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left
              (div_le_one_of_le₀ hls hdP_pos.le) T.ahi_pos.le) le_rfl) T.cgam_pos.le
      _ = T.cM := by unfold BuchstabTier.cM; ring
  · -- Subcase `s > 1 + dP`: apply `prime_sum_Ioc_le` to `a = x / 4 > P`
    push Not at hsd
    have hlog_x4 : Real.log (x / 4) = (s - dP) * rP := by
      rw [Real.log_div (by linarith) (by norm_num), hlogx]
      dsimp only [dP]; rw [sub_mul, div_mul_cancel₀ _ hrP_pos.ne']
    have hx4_gt_P : (P : ℝ) < x / 4 := by
      rw [← Real.log_lt_log_iff hP_pos (by linarith), hlog_x4]
      nlinarith
    have hsub : (Icc P ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ x / 4 < (p : ℝ)) ⊆
        (Ioc ⌊x / 4⌋₊ ⌊x⌋₊).filter Nat.Prime := by
      intro p hp
      obtain ⟨hpI, hpr, hx4⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.floor_lt (by linarith) |>.mpr hx4,
        (mem_Icc.mp hpI).2⟩, hpr⟩
    have hsum_le : ∑ p ∈ (Icc P ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ x / 4 < (p : ℝ)),
          (1 : ℝ) / (p : ℝ) ≤
        T.ahi * Real.log (s / (s - dP)) + (T.ahi - T.alo) / ((s - dP) * rP) := by
      refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
      have h0 := prime_sum_Ioc_le T (a := x / 4) (x := x) (by linarith) (by linarith)
      rw [hlogx, hlog_x4, mul_div_mul_right _ _ hrP_pos.ne'] at h0
      exact h0
    have hpi_le : (1 / (mertensD (P : ℝ) * Real.log 4)) *
          (∑ p ∈ (Icc P ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ x / 4 < (p : ℝ)),
            (1 : ℝ) / (p : ℝ)) ≤
        T.cgam * (T.ahi * (Real.log (s / (s - dP)) / dP) + T.dpsi / (s - dP)) := by
      calc
        _ ≤ (T.cgam / dP) *
              (T.ahi * Real.log (s / (s - dP)) + (T.ahi - T.alo) / ((s - dP) * rP)) :=
            mul_le_mul hD_le hsum_le (sum_nonneg fun _ _ ↦ by positivity)
              (div_nonneg T.cgam_pos.le hdP_pos.le)
        _ = T.cgam * (T.ahi * (Real.log (s / (s - dP)) / dP) +
              ((T.ahi - T.alo) / (rP * dP)) / (s - dP)) := by
            have : 0 < s - dP := by linarith
            field_simp
        _ = _ := by rw [hdpsi_eq]
    have hl_props := log_div_sub_props hdP_pos (show dP < s by linarith)
    unfold BuchstabTier.H1
    split_ifs with hs_sig
    · refine hpi_le.trans ?_
      have h1 : Real.log (s / (s - dP)) / dP ≤ 1 := hl_props.2.1 (by linarith)
      have h2 : T.dpsi / (s - dP) ≤ T.dpsi :=
        div_le_self T.dpsi_pos.le (by linarith)
      unfold BuchstabTier.cM
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_of_le_one_right T.ahi_pos.le h1) h2) T.cgam_pos.le
    · push Not at hs_sig
      refine hpi_le.trans ?_
      unfold BuchstabTier.H1Hi
      have h1 := hl_props.1 hdP_le (by linarith)
      have h2 : T.dpsi / (s - dP) ≤ T.dpsi / (s - T.sig0) :=
        div_le_div_of_nonneg_left T.dpsi_pos.le (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left h1 T.ahi_pos.le) h2) T.cgam_pos.le

namespace BuchstabTier

lemma H1_le_f1 (T : BuchstabTier) {s : ℝ} (hs : 1 ≤ s) : T.H1 s ≤ T.f1 s := by
  have := hs
  unfold H1 f1 H1Hi
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have hl := (log_div_sub_props T.sig0_pos (show T.sig0 < s by linarith)).2.2
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) T.cgam_pos.le
    have := mul_le_mul_of_nonneg_left hl T.ahi_pos.le
    linarith

lemma f1_le_cM (T : BuchstabTier) {s : ℝ} (hs : 1 ≤ s) : T.f1 s ≤ T.cM := by
  have := hs
  unfold f1
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have hs_pos : 0 < s := by linarith [T.sig0_pos]
    have hss : 1 < s - T.sig0 := by linarith
    have h1 : 1 / s ≤ 1 := div_le_one_of_le₀ (by linarith [T.sig0_pos]) hs_pos.le
    have h2 : 1 / (s - T.sig0) ≤ 1 := div_le_one_of_le₀ hss.le (by linarith)
    have h3 : T.dpsi / (s - T.sig0) ≤ T.dpsi := div_le_self T.dpsi_pos.le hss.le
    unfold cM
    exact mul_le_mul_of_nonneg_left
      (add_le_add (by nlinarith [T.ahi_pos]) h3) T.cgam_pos.le

lemma f1_pos (T : BuchstabTier) {s : ℝ} (hs : 1 ≤ s) : 0 < T.f1 s := by
  have := hs
  unfold f1
  split_ifs with h
  · exact T.cM_pos
  · push Not at h
    have : 0 < s - T.sig0 := by linarith
    have : 0 < s := by linarith [T.sig0_pos]
    have := T.cgam_pos; have := T.ahi_pos; have := T.dpsi_pos
    positivity

lemma f1_antitone (T : BuchstabTier) {s₁ s₂ : ℝ} (h1 : 1 ≤ s₁) (h12 : s₁ ≤ s₂) :
    T.f1 s₂ ≤ T.f1 s₁ := by
  by_cases ha : s₁ ≤ 1 + T.sig0
  · rw [show T.f1 s₁ = T.cM from if_pos ha]; exact T.f1_le_cM (h1.trans h12)
  · push Not at ha
    have hb : ¬ s₂ ≤ 1 + T.sig0 := by linarith
    rw [show T.f1 s₁ = _ from if_neg ha.not_ge, show T.f1 s₂ = _ from if_neg hb]
    have hss1 : 0 < s₁ - T.sig0 := by linarith
    have hs1_pos : 0 < s₁ := by linarith [T.sig0_pos]
    refine mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add
        (one_div_le_one_div_of_le hs1_pos h12)
        (one_div_le_one_div_of_le hss1 (by linarith))) (by linarith [T.ahi_pos]))
      (div_le_div_of_nonneg_left T.dpsi_pos.le hss1 (by linarith))) T.cgam_pos.le

lemma prime_window_le_f1 (T : BuchstabTier) {P : ℕ} (hP : 2 ≤ P)
    (hrP : T.r0 ≤ Real.log (P : ℝ)) {s : ℝ} (hs : 1 ≤ s) :
    (1 / (mertensD (P : ℝ) * Real.log 4)) *
      (∑ p ∈ (Icc P ⌊(P : ℝ) ^ s⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (P : ℝ) ^ s / 4 < (p : ℝ)),
        (1 : ℝ) / (p : ℝ)) ≤ T.f1 s :=
  (prime_window_le_H1 T hP hrP hs).trans (T.H1_le_f1 hs)

/-- **Lemma 6.1(1)–(2)** on `[1, 2)`: `U_P^{(4)}(P^s) / (D(P) log 4) ≤ f₁^T(s)` and `≤ H₁^T(s)`. -/
lemma windowU_le_H1 (T : BuchstabTier) {P : ℕ} (hP : 2 ≤ P)
    (hrP : T.r0 ≤ Real.log (P : ℝ)) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) :
    windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤ T.H1 s := by
  rw [windowU_eq_primes_of_lt_two hP hs1 hs2, ← one_div_mul_eq_div]
  exact prime_window_le_H1 T hP hrP hs1

lemma windowU_le_f1 (T : BuchstabTier) {P : ℕ} (hP : 2 ≤ P)
    (hrP : T.r0 ≤ Real.log (P : ℝ)) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) :
    windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤ T.f1 s :=
  (T.windowU_le_H1 hP hrP hs1 hs2).trans (T.H1_le_f1 hs1)

/-- Derivative formula for `H1Hi` on `(σ₀, ∞)` (strictly negative). -/
def H1HiDeriv (T : BuchstabTier) (v : ℝ) : ℝ :=
  T.cgam * (T.ahi * ((1 / v - 1 / (v - T.sig0)) / T.sig0) - T.dpsi / (v - T.sig0) ^ 2)

lemma hasDerivAt_H1Hi (T : BuchstabTier) {v : ℝ} (hv : T.sig0 < v) :
    HasDerivAt T.H1Hi (T.H1HiDeriv v) v := by
  have hsig : 0 < T.sig0 := T.sig0_pos
  have hv_pos : 0 < v := lt_trans hsig hv
  have hvs : 0 < v - T.sig0 := by linarith
  have hlg1 : HasDerivAt Real.log (1 / v) v := by
    simpa only [one_div] using Real.hasDerivAt_log hv_pos.ne'
  have hlg2 : HasDerivAt (fun u : ℝ ↦ Real.log (u - T.sig0)) (1 / (v - T.sig0)) v :=
    (HasDerivAt.comp (h₂ := Real.log) (h := fun u : ℝ ↦ u - T.sig0) v
      (Real.hasDerivAt_log hvs.ne') ((hasDerivAt_id' v).sub_const T.sig0)).congr_deriv
        (by rw [one_div, mul_one])
  have hlg : HasDerivAt (fun u : ℝ ↦ Real.log (u / (u - T.sig0)))
      (1 / v - 1 / (v - T.sig0)) v := by
    refine (hlg1.sub hlg2).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show T.sig0 < v by linarith)] with u hu
    have hu' : 0 < u - T.sig0 := sub_pos.mpr hu
    simp only [Pi.sub_apply, Real.log_div (by linarith [T.sig0_pos]) hu'.ne']
  have hd2 : HasDerivAt (fun u : ℝ ↦ T.dpsi / (u - T.sig0)) (-T.dpsi / (v - T.sig0) ^ 2) v :=
    (((((hasDerivAt_id' v).sub_const T.sig0).inv hvs.ne').const_mul T.dpsi).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ (div_eq_mul_inv T.dpsi _).symm)).congr_deriv (by ring)
  have htot := (((hlg.div_const T.sig0).const_mul T.ahi).add hd2).const_mul T.cgam
  exact htot.congr_deriv (by unfold H1HiDeriv; ring)

lemma H1HiDeriv_nonpos (T : BuchstabTier) {v : ℝ} (hv : T.sig0 < v) :
    T.H1HiDeriv v ≤ 0 := by
  have hsig : 0 < T.sig0 := T.sig0_pos
  have hv_pos : 0 < v := lt_trans hsig hv
  have hvs : 0 < v - T.sig0 := by linarith
  have h1 : 1 / v ≤ 1 / (v - T.sig0) := one_div_le_one_div_of_le hvs (by linarith)
  have h2 : (1 / v - 1 / (v - T.sig0)) / T.sig0 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hsig.le
  unfold H1HiDeriv
  refine mul_nonpos_of_nonneg_of_nonpos T.cgam_pos.le ?_
  have : 0 ≤ T.dpsi / (v - T.sig0) ^ 2 := div_nonneg T.dpsi_pos.le (sq_nonneg _)
  nlinarith [T.ahi_pos]

lemma H1Hi_pos (T : BuchstabTier) {v : ℝ} (hv : T.sig0 < v) : 0 < T.H1Hi v := by
  have hsig := T.sig0_pos
  have hvs : 0 < v - T.sig0 := by linarith
  have hlg : 0 < Real.log (v / (v - T.sig0)) :=
    Real.log_pos ((one_lt_div hvs).mpr (by linarith))
  unfold H1Hi
  exact mul_pos T.cgam_pos (add_pos (mul_pos T.ahi_pos (div_pos hlg hsig))
    (div_pos T.dpsi_pos hvs))

lemma H1Hi_le_cM (T : BuchstabTier) {v : ℝ} (hv : 1 + T.sig0 ≤ v) : T.H1Hi v ≤ T.cM := by
  have h1 := (log_div_sub_props T.sig0_pos (show T.sig0 < v by linarith)).2.1 (by linarith)
  have h2 : T.dpsi / (v - T.sig0) ≤ T.dpsi := div_le_self T.dpsi_pos.le (by linarith)
  unfold H1Hi cM
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_of_le_one_right T.ahi_pos.le h1) h2) T.cgam_pos.le

/-- Elementary quadratic lower bound `u - u² / 2 ≤ log(1 + u)` for all `u ≥ 0`. -/
private lemma sub_half_sq_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let g (t : ℝ) : ℝ := Real.log (1 + t) - (t - t ^ 2 / 2)
  have hder : ∀ t ∈ Set.uIcc (0 : ℝ) u, HasDerivAt g (t ^ 2 / (1 + t)) t := by
    rw [Set.uIcc_of_le hu]; intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t :=
      ((Real.hasDerivAt_log ht1.ne').comp t ((hasDerivAt_id' t).const_add 1)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t :=
      ((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by field_simp; ring)
  have hci : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 / (1 + t)) volume 0 u := by
    refine (ContinuousOn.div (continuousOn_id.pow 2) (continuousOn_const.add continuousOn_id)
      fun t ht ↦ ?_).intervalIntegrable
    rw [Set.uIcc_of_le hu] at ht; exact ne_of_gt (by dsimp; linarith [ht.1])
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hci
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..u, t ^ 2 / (1 + t) :=
    intervalIntegral.integral_nonneg hu fun t ht ↦
      div_nonneg (sq_nonneg t) (by linarith [ht.1])
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hint
  dsimp only [g] at hint; linarith

/-- **Lemma 6.1(3) (Closed-form integral bound `∫₁^w H₁^T ≤ I₁^T(w)`, eq. (6.4))**, together with
positivity, monotonicity, and unified logarithmic majorant of `I₁^T` on `[1, 2]`. -/
lemma integral_H1_le_I1 (T : BuchstabTier) {w : ℝ} (hw1 : 1 ≤ w) (hw2 : w ≤ 2) :
    (∫ v in (1 : ℝ)..w, T.H1 v) ≤ T.I1 w := by
  have := hw2
  have hsig : 0 < T.sig0 := T.sig0_pos
  by_cases hws : w ≤ 1 + T.sig0
  · rw [I1, if_pos hws]
    have heq : ∫ v in (1 : ℝ)..w, T.H1 v = ∫ _ in (1 : ℝ)..w, T.cM :=
      intervalIntegral.integral_congr fun v hv ↦ by
        rw [Set.uIcc_of_le hw1] at hv
        exact if_pos (hv.2.trans hws)
    rw [heq, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  · push Not at hws
    rw [I1, if_neg (not_le.mpr hws)]
    set s1 : ℝ := 1 + T.sig0
    have h1s : 1 ≤ s1 := by dsimp only [s1]; linarith
    have hsw : s1 ≤ w := hws.le
    have hi_left : IntervalIntegrable T.H1 volume 1 s1 := by
      refine intervalIntegrable_const (c := T.cM) |>.congr fun v hv ↦ ?_
      rw [Set.uIoc_of_le h1s] at hv; exact (if_pos hv.2).symm
    have hH1Hi_cont : ContinuousOn T.H1Hi (Set.Icc s1 w) :=
      fun v hv ↦ (T.hasDerivAt_H1Hi (by dsimp only [s1] at hv; linarith [hv.1])).continuousAt
        |>.continuousWithinAt
    have hi_right : IntervalIntegrable T.H1 volume s1 w := by
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsw).mpr
        (hH1Hi_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).congr fun v hv ↦ ?_
      rw [Set.uIoc_of_le hsw] at hv; exact (if_neg (not_le.mpr hv.1)).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right]
    have hval_left : ∫ v in (1 : ℝ)..s1, T.H1 v = T.cM * T.sig0 := by
      have : ∫ v in (1 : ℝ)..s1, T.H1 v = ∫ _ in (1 : ℝ)..s1, T.cM :=
        intervalIntegral.integral_congr fun v hv ↦ by
          rw [Set.uIcc_of_le h1s] at hv; exact if_pos hv.2
      rw [this, intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [s1]; ring
    have hval_right : ∫ v in s1..w, T.H1 v = ∫ v in s1..w, T.H1Hi v := by
      rw [intervalIntegral.integral_of_le hsw, intervalIntegral.integral_of_le hsw]
      exact setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ if_neg (not_le.mpr hv.1)
    -- Evaluate `∫_{s1}^w H1Hi v dv` via exact antiderivative using `L(t) = t log t - t`
    let L (t : ℝ) : ℝ := t * Real.log t - t
    have hL_der : ∀ {t : ℝ}, 0 < t → HasDerivAt L (Real.log t) t := fun {t} ht ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ u * Real.log u) (Real.log t + 1) t :=
        ((hasDerivAt_id' t).mul (Real.hasDerivAt_log ht.ne')).congr_deriv (by field_simp)
      exact (h1.sub (hasDerivAt_id' t)).congr_deriv (by ring)
    let G (v : ℝ) : ℝ :=
      T.cgam * (T.ahi * ((L v - L (v - T.sig0)) / T.sig0) + T.dpsi * Real.log (v - T.sig0))
    have hG_der : ∀ v ∈ Set.uIcc s1 w, HasDerivAt G (T.H1Hi v) v := by
      rw [Set.uIcc_of_le hsw]; intro v hv
      have hvs : 0 < v - T.sig0 := by dsimp only [s1] at hv; linarith [hv.1]
      have hv_pos : 0 < v := by linarith
      have hdL1 := hL_der hv_pos
      have hdL2 : HasDerivAt (fun u : ℝ ↦ L (u - T.sig0)) (Real.log (v - T.sig0)) v :=
        (HasDerivAt.comp (h₂ := L) (h := fun u : ℝ ↦ u - T.sig0) v
          (hL_der hvs) ((hasDerivAt_id' v).sub_const T.sig0)).congr_deriv (by rw [mul_one])
      have hdR : HasDerivAt (fun u : ℝ ↦ Real.log (u - T.sig0)) (1 / (v - T.sig0)) v :=
        (HasDerivAt.comp (h₂ := Real.log) (h := fun u : ℝ ↦ u - T.sig0) v
          (Real.hasDerivAt_log hvs.ne') ((hasDerivAt_id' v).sub_const T.sig0)).congr_deriv
            (by rw [one_div, mul_one])
      have htot := ((((hdL1.sub hdL2).div_const T.sig0).const_mul T.ahi).add
        (hdR.const_mul T.dpsi)).const_mul T.cgam
      exact htot.congr_deriv
        (by unfold H1Hi; rw [Real.log_div hv_pos.ne' hvs.ne']; ring)
    have hH1_eval : ∫ v in s1..w, T.H1Hi v = G w - G s1 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG_der
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsw).mpr
          (hH1Hi_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self))
    rw [hval_left, hval_right, hH1_eval]
    -- Bound 1: `(L w - L (w - σ₀)) / σ₀ ≤ log w`
    have hLw_le : (L w - L (w - T.sig0)) / T.sig0 ≤ Real.log w := by
      have hww : w - T.sig0 ≤ w := by linarith
      have hli : IntervalIntegrable Real.log volume (w - T.sig0) w :=
        intervalIntegral.intervalIntegrable_log'
      have heqL : L w - L (w - T.sig0) = ∫ t in (w - T.sig0)..w, Real.log t :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ by
            rw [Set.uIcc_of_le hww] at ht
            exact hL_der (by dsimp only [s1] at hsw; linarith [ht.1])) hli).symm
      rw [div_le_iff₀ hsig, heqL]
      calc
        ∫ t in (w - T.sig0)..w, Real.log t ≤ ∫ _ in (w - T.sig0)..w, Real.log w :=
          intervalIntegral.integral_mono_on hww hli intervalIntegrable_const fun t ht ↦
            Real.log_le_log (by dsimp only [s1] at hsw; linarith [ht.1]) ht.2
        _ = Real.log w * T.sig0 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    -- Bound 2: `(L s1 - L 1) / σ₀ = ((1 + σ₀) log(1 + σ₀) - σ₀) / σ₀ ≥ σ₀ (1 - σ₀) / 2`
    have hLs1_ge : T.sig0 * (1 - T.sig0) / 2 ≤ (L s1 - L (s1 - T.sig0)) / T.sig0 := by
      have hs1_sub : s1 - T.sig0 = 1 := by dsimp only [s1]; ring
      rw [hs1_sub, le_div_iff₀ hsig]
      have hq := sub_half_sq_le_log_one_add hsig.le
      have hmul := mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ 1 + T.sig0 by linarith)
      simp only [L, s1, Real.log_one, mul_zero, zero_sub]
      linarith
    -- Bound 3: `log(w - σ₀) - log(s1 - σ₀) = log(w - σ₀) ≤ log w`
    have hLd_le : Real.log (w - T.sig0) - Real.log (s1 - T.sig0) ≤ Real.log w := by
      have hs1_sub : s1 - T.sig0 = 1 := by dsimp only [s1]; ring
      rw [hs1_sub, Real.log_one, sub_zero]
      exact Real.log_le_log (by dsimp only [s1] at hsw; linarith) (by linarith)
    dsimp only [G, cM]
    have hsubG : T.cgam * (T.ahi + T.dpsi) * T.sig0 +
        (T.cgam * (T.ahi * ((L w - L (w - T.sig0)) / T.sig0) + T.dpsi * Real.log (w - T.sig0)) -
         T.cgam * (T.ahi * ((L s1 - L (s1 - T.sig0)) / T.sig0) + T.dpsi * Real.log (s1 - T.sig0))) =
        T.cgam * (T.ahi * (T.sig0 + (L w - L (w - T.sig0)) / T.sig0 -
            (L s1 - L (s1 - T.sig0)) / T.sig0) +
          T.dpsi * (T.sig0 + (Real.log (w - T.sig0) - Real.log (s1 - T.sig0)))) := by ring
    rw [hsubG]
    refine mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (by linarith) T.ahi_pos.le)
      (mul_le_mul_of_nonneg_left (by linarith) T.dpsi_pos.le)) T.cgam_pos.le

lemma I1_nonneg (T : BuchstabTier) {w : ℝ} (hw1 : 1 ≤ w) : 0 ≤ T.I1 w := by
  unfold I1
  split_ifs with h
  · exact mul_nonneg T.cM_pos.le (by linarith)
  · have hlw : 0 ≤ Real.log w := Real.log_nonneg hw1
    have hsig : 0 < T.sig0 := T.sig0_pos
    have := T.cgam_pos; have := T.ahi_pos; have := T.dpsi_pos
    positivity

/-- Unified logarithmic upper bound valid for ALL `w ∈ [1, 2]` (both branches of `I₁^T`). -/
lemma I1_le_log (T : BuchstabTier) {w : ℝ} (hw1 : 1 ≤ w) :
    T.I1 w ≤ T.cgam * (T.ahi * (Real.log w + T.sig0 * (1 + T.sig0) / 2) +
      T.dpsi * (Real.log w + T.sig0)) := by
  unfold I1
  split_ifs with h
  · have hu : 0 ≤ w - 1 := by linarith
    have hsig : 0 < T.sig0 := T.sig0_pos
    have hq : (w - 1) - (w - 1) ^ 2 / 2 ≤ Real.log w := by
      simpa only [add_sub_cancel] using sub_half_sq_le_log_one_add hu
    have hsq : (w - 1) ^ 2 ≤ T.sig0 ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have ha : w - 1 ≤ Real.log w + T.sig0 * (1 + T.sig0) / 2 := by linarith
    have hd : w - 1 ≤ Real.log w + T.sig0 := by nlinarith [T.sig0_lt]
    unfold cM
    rw [show T.cgam * (T.ahi + T.dpsi) * (w - 1) =
      T.cgam * (T.ahi * (w - 1) + T.dpsi * (w - 1)) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left ha T.ahi_pos.le)
      (mul_le_mul_of_nonneg_left hd T.dpsi_pos.le)) T.cgam_pos.le
  · exact le_rfl

lemma I1_mono (T : BuchstabTier) {w₁ w₂ : ℝ} (h1 : 1 ≤ w₁) (h12 : w₁ ≤ w₂) :
    T.I1 w₁ ≤ T.I1 w₂ := by
  by_cases hb : w₂ ≤ 1 + T.sig0
  · rw [I1, if_pos (h12.trans hb), I1, if_pos hb]
    exact mul_le_mul_of_nonneg_left (by linarith) T.cM_pos.le
  · push Not at hb
    refine (T.I1_le_log h1).trans ?_
    rw [I1, if_neg (not_le.mpr hb)]
    have hlg : Real.log w₁ ≤ Real.log w₂ := Real.log_le_log (by linarith) h12
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (by linarith) T.ahi_pos.le)
      (mul_le_mul_of_nonneg_left (by linarith) T.dpsi_pos.le)) T.cgam_pos.le

lemma F2_le_iv (T : BuchstabTier) {sa sb s : ℝ} (h2 : 2 ≤ sa) (has : sa ≤ s)
    (hsb : s ≤ sb) :
    T.F2 s ≤ T.f1 sa + T.eta0 * (T.ahi * (T.I1 (sb - 1) / sa) + 2 * T.delta * T.cM / T.r0) := by
  unfold F2
  refine add_le_add (T.f1_antitone (by linarith) has)
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left ?_ T.ahi_pos.le) le_rfl) T.eta0_pos.le)
  exact div_le_div₀ (T.I1_nonneg (by linarith))
    (T.I1_mono (by linarith) (by linarith)) (by linarith) has

end BuchstabTier

/-! ### Lemma 6.2: Pure Chebyshev–Abel Composite Bound (Zero Mertens-2, Zero `eVariationOn`) -/

/-- Single smooth-piece Chebyshev–Abel inequality on `(P^{ua}, P^{ub}]` (`1 ≤ ua ≤ ub`): for any
nonnegative `C¹` function `q` on `[ua, ub]`, decomposes `ψ(t) = ᾱ t + r_ψ(t)` and integrates by
parts, keeping exact endpoint `r_ψ` terms for telescoping across breakpoints. -/
private lemma cheb_abel_smooth_piece (T : BuchstabTier) {P : ℕ} (hP : 2 ≤ P)
    (hrP : T.r0 ≤ Real.log (P : ℝ)) {ua ub : ℝ} (hua : 1 ≤ ua) (hab : ua ≤ ub)
    {q q' : ℝ → ℝ} (hq_nn : ∀ u ∈ Set.Icc ua ub, 0 ≤ q u)
    (hq_der : ∀ u ∈ Set.Icc ua ub, HasDerivAt q (q' u) u)
    (hq'_cont : ContinuousOn q' (Set.Icc ua ub)) :
    let rP := Real.log (P : ℝ)
    let rPsi (t : ℝ) := psiFn t - ((T.alo + T.ahi) / 2) * t
    ∑ n ∈ Ioc ⌊(P : ℝ) ^ ua⌋₊ ⌊(P : ℝ) ^ ub⌋₊,
        ArithmeticFunction.vonMangoldt n * (q (Real.log (n : ℝ) / rP) / (rP * (n : ℝ))) ≤
      T.ahi * (∫ u in ua..ub, q u) +
        (rPsi ((P : ℝ) ^ ub) / (rP * (P : ℝ) ^ ub)) * q ub -
        (rPsi ((P : ℝ) ^ ua) / (rP * (P : ℝ) ^ ua)) * q ua +
        (T.delta / rP) * (∫ u in ua..ub, |q' u|) := by
  intro rP rPsi
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hP1 : (1 : ℝ) < (P : ℝ) := by exact_mod_cast (show 1 < P by omega)
  have hPm : T.Pmin ≤ (P : ℝ) := T.le_of_r0_le_log hP_pos hrP
  have hrP_pos : 0 < rP := lt_of_lt_of_le T.r0_pos hrP
  set ta : ℝ := (P : ℝ) ^ ua
  set tb : ℝ := (P : ℝ) ^ ub
  have hta_ge : (P : ℝ) ≤ ta := by
    dsimp only [ta]; conv_lhs => rw [← Real.rpow_one (P : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hP1.le hua
  have hta_pos : 0 < ta := lt_of_lt_of_le hP_pos hta_ge
  have htab : ta ≤ tb := Real.rpow_le_rpow_of_exponent_le hP1.le hab
  have htb_pos : 0 < tb := lt_of_lt_of_le hta_pos htab
  have hu_mem : ∀ {t : ℝ}, t ∈ Set.Icc ta tb → Real.log t / rP ∈ Set.Icc ua ub := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hta_pos ht.1
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hrP_pos, ← Real.log_rpow hP_pos ua]; exact Real.log_le_log hta_pos ht.1
    · rw [div_le_iff₀ hrP_pos, ← Real.log_rpow hP_pos ub]; exact Real.log_le_log ht_pos ht.2
  have hua_eq : Real.log ta / rP = ua := by
    rw [Real.log_rpow hP_pos ua, mul_div_cancel_right₀ _ hrP_pos.ne']
  have hub_eq : Real.log tb / rP = ub := by
    rw [Real.log_rpow hP_pos ub, mul_div_cancel_right₀ _ hrP_pos.ne']
  let Φ (t : ℝ) : ℝ := q (Real.log t / rP) / (rP * t)
  let Φ' (t : ℝ) : ℝ :=
    -q (Real.log t / rP) / (rP * t ^ 2) + q' (Real.log t / rP) / (rP ^ 2 * t ^ 2)
  have hΦ_der : ∀ t ∈ Set.Icc ta tb, HasDerivAt Φ (Φ' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hta_pos ht.1
    have hdu : HasDerivAt (fun y : ℝ ↦ Real.log y / rP) (1 / (rP * t)) t :=
      ((Real.hasDerivAt_log ht_pos.ne').div_const rP).congr_deriv (by field_simp)
    have hdq : HasDerivAt (fun y : ℝ ↦ q (Real.log y / rP))
        (q' (Real.log t / rP) / (rP * t)) t :=
      ((hq_der _ (hu_mem ht)).comp t hdu).congr_deriv (by ring)
    have hdinv : HasDerivAt (fun y : ℝ ↦ (rP * y)⁻¹) (-rP / (rP * t) ^ 2) t :=
      (((hasDerivAt_id' t).const_mul rP).inv (mul_ne_zero hrP_pos.ne' ht_pos.ne')).congr_deriv
        (by ring)
    exact ((hdq.mul hdinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).congr_deriv
        (by dsimp only [Φ']; field_simp; ring)
  have hq_cont : ContinuousOn q (Set.Icc ua ub) :=
    fun u hu ↦ (hq_der u hu).continuousAt.continuousWithinAt
  have hu_cont : ContinuousOn (fun t : ℝ ↦ Real.log t / rP) (Set.Icc ta tb) :=
    (Real.continuousOn_log.mono fun t ht ↦ (lt_of_lt_of_le hta_pos ht.1).ne').div_const rP
  have hΦ'_cont : ContinuousOn Φ' (Set.Icc ta tb) := by
    have hq_c : ContinuousOn (fun t : ℝ ↦ q (Real.log t / rP)) (Set.Icc ta tb) :=
      hq_cont.comp hu_cont fun _ ht ↦ hu_mem ht
    have hq'_c : ContinuousOn (fun t : ℝ ↦ q' (Real.log t / rP)) (Set.Icc ta tb) :=
      hq'_cont.comp hu_cont fun _ ht ↦ hu_mem ht
    refine ContinuousOn.add
      (hq_c.neg.div (continuousOn_const.mul (continuousOn_id.pow 2))
        fun t ht ↦ mul_ne_zero hrP_pos.ne' (pow_ne_zero 2 (lt_of_lt_of_le hta_pos ht.1).ne'))
      (hq'_c.div (continuousOn_const.mul (continuousOn_id.pow 2))
        fun t ht ↦ mul_ne_zero (pow_ne_zero 2 hrP_pos.ne')
          (pow_ne_zero 2 (lt_of_lt_of_le hta_pos ht.1).ne'))
  have hΦ_int : IntegrableOn (deriv Φ) (Set.Icc ta tb) :=
    hΦ'_cont.integrableOn_Icc.congr_fun
      (fun t ht ↦ (hΦ_der t ht).deriv.symm) measurableSet_Icc
  have habel := abel_psi_Ioc hta_pos.le htab
    (fun t ht ↦ (hΦ_der t ht).differentiableAt) hΦ_int
  -- Change of variable helper: `∫_{ta}^{tb} F(log t / rP) / (rP * t) dt = ∫_{ua}^{ub} F(u) du`
  have hsubst : ∀ {F : ℝ → ℝ}, ContinuousOn F (Set.Icc ua ub) →
      ∫ t in Set.Ioc ta tb, F (Real.log t / rP) / (rP * t) = ∫ u in ua..ub, F u := by
    intro F hFc
    rw [← intervalIntegral.integral_of_le htab]
    let g (u : ℝ) : ℝ := Real.exp (rP * u)
    have hga : g ua = ta := by dsimp only [g, ta, rP]; rw [Real.rpow_def_of_pos hP_pos]
    have hgb : g ub = tb := by dsimp only [g, tb, rP]; rw [Real.rpow_def_of_pos hP_pos]
    rw [← hga, ← hgb]
    have hg_der : ∀ u ∈ Set.uIcc ua ub, HasDerivAt g (rP * Real.exp (rP * u)) u := fun u _ ↦
      ((Real.hasDerivAt_exp (rP * u)).comp u ((hasDerivAt_id' u).const_mul rP)).congr_deriv
        (by ring)
    have hg'_cont : ContinuousOn (fun u : ℝ ↦ rP * Real.exp (rP * u)) (Set.uIcc ua ub) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn
    have hF_t : ContinuousOn (fun t : ℝ ↦ F (Real.log t / rP) / (rP * t)) (Set.uIcc ta tb) := by
      rw [Set.uIcc_of_le htab]
      exact (hFc.comp hu_cont fun _ ht ↦ hu_mem ht).div
        (continuousOn_const.mul continuousOn_id)
        fun t ht ↦ mul_ne_zero hrP_pos.ne' (lt_of_lt_of_le hta_pos ht.1).ne'
    have hF_g : ContinuousOn (fun t : ℝ ↦ F (Real.log t / rP) / (rP * t))
        (g '' Set.uIcc ua ub) := by
      refine hF_t.mono ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [Set.uIcc_of_le hab] at hu; rw [Set.uIcc_of_le htab, ← hga, ← hgb]
      exact ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.1 hrP_pos.le),
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hrP_pos.le)⟩
    rw [← intervalIntegral.integral_deriv_smul_comp' hg_der hg'_cont hF_g]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hexp_pos : 0 < Real.exp (rP * u) := Real.exp_pos _
    simp only [g, Function.comp_apply, smul_eq_mul, Real.log_exp,
      mul_div_cancel_left₀ u hrP_pos.ne']
    field_simp
  -- Split `ψ(t) = αbar * t + rPsi t`
  set αbar : ℝ := (T.alo + T.ahi) / 2
  have hlin_int : IntegrableOn (fun t : ℝ ↦ αbar * t * deriv Φ t) (Set.Ioc ta tb) := by
    have hc : ContinuousOn (fun t : ℝ ↦ αbar * t * Φ' t) (Set.Icc ta tb) :=
      (continuousOn_const.mul continuousOn_id).mul hΦ'_cont
    exact (hc.integrableOn_Icc.congr_fun
      (fun t ht ↦ by rw [(hΦ_der t ht).deriv]) measurableSet_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hpsi_int : IntegrableOn (fun t : ℝ ↦ psiFn t * deriv Φ t) (Set.Ioc ta tb) := by
    refine ⟨psiFn_monotone.measurable.aestronglyMeasurable.mul
      (hΦ_int.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable, ?_⟩
    have hdom_c : ContinuousOn (fun t : ℝ ↦ T.ahi * t * |Φ' t|) (Set.Icc ta tb) :=
      (continuousOn_const.mul continuousOn_id).mul hΦ'_cont.abs
    refine HasFiniteIntegral.mono'
      (hdom_c.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).hasFiniteIntegral
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    have htp : T.Pmin / 4 ≤ t := by linarith [T.Pmin_ge, hPm, hta_ge, ht.1]
    have hnn : 0 ≤ psiFn t := (mul_nonneg T.halo.le (by linarith [hta_pos, ht.1])).trans
      (T.hpsi t htp).1
    rw [(hΦ_der t ⟨ht.1.le, ht.2⟩).deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (T.hpsi t htp).2 (abs_nonneg _)
  have hr_int : IntegrableOn (fun t : ℝ ↦ rPsi t * deriv Φ t) (Set.Ioc ta tb) :=
    (hpsi_int.sub hlin_int).congr_fun
      (fun t _ ↦ by simp only [Pi.sub_apply, rPsi]; ring) measurableSet_Ioc
  have hsplit_int : ∫ t in Set.Ioc ta tb, psiFn t * deriv Φ t =
      (∫ t in Set.Ioc ta tb, αbar * t * deriv Φ t) +
      (∫ t in Set.Ioc ta tb, rPsi t * deriv Φ t) := by
    rw [← integral_add hlin_int hr_int]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by dsimp only [rPsi]; ring
  -- Integration by parts on main term: `(αbar * tb * Φ tb - αbar * ta * Φ ta) - ∫ αbar * t * Φ'`
  have hibp : αbar * tb * Φ tb - αbar * ta * Φ ta -
      (∫ t in Set.Ioc ta tb, αbar * t * deriv Φ t) = αbar * (∫ u in ua..ub, q u) := by
    have hprod_der : ∀ t ∈ Set.uIcc ta tb,
        HasDerivAt (fun y : ℝ ↦ αbar * y * Φ y) (αbar * Φ t + αbar * t * Φ' t) t := by
      rw [Set.uIcc_of_le htab]; intro t ht
      exact (((hasDerivAt_id' t).const_mul αbar).mul (hΦ_der t ht)).congr_deriv (by ring)
    have hΦ_cont : ContinuousOn Φ (Set.Icc ta tb) :=
      (hq_cont.comp hu_cont fun _ ht ↦ hu_mem ht).div
        (continuousOn_const.mul continuousOn_id)
        fun t ht ↦ mul_ne_zero hrP_pos.ne' (lt_of_lt_of_le hta_pos ht.1).ne'
    have hci1 : IntegrableOn (fun t : ℝ ↦ αbar * Φ t) (Set.Ioc ta tb) :=
      (hΦ_cont.const_mul αbar).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hci2 : IntegrableOn (fun t : ℝ ↦ αbar * t * Φ' t) (Set.Ioc ta tb) :=
      ((continuousOn_const.mul continuousOn_id).mul hΦ'_cont).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_der
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le htab).mpr (hci1.add hci2))
    rw [intervalIntegral.integral_of_le htab, integral_add hci1 hci2,
      integral_const_mul, hsubst hq_cont] at hftc
    have heq2 : ∫ t in Set.Ioc ta tb, αbar * t * deriv Φ t =
        ∫ t in Set.Ioc ta tb, αbar * t * Φ' t :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [(hΦ_der t ⟨ht.1.le, ht.2⟩).deriv]
    rw [heq2]; linarith
  -- Bound remainder term `-(∫ rPsi t * deriv Φ t)`
  have hrem_bd : -(∫ t in Set.Ioc ta tb, rPsi t * deriv Φ t) ≤
      T.delta * (∫ u in ua..ub, q u) + (T.delta / rP) * (∫ u in ua..ub, |q' u|) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ T.delta * (q (Real.log t / rP) / (rP * t)))
        (Set.Ioc ta tb) :=
      (((hq_cont.comp hu_cont fun _ ht ↦ hu_mem ht).div
        (continuousOn_const.mul continuousOn_id)
        fun t ht ↦ mul_ne_zero hrP_pos.ne' (lt_of_lt_of_le hta_pos ht.1).ne').const_mul
        T.delta).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun t : ℝ ↦ (T.delta / rP) * (|q' (Real.log t / rP)| / (rP * t)))
        (Set.Ioc ta tb) :=
      (((hq'_cont.abs.comp hu_cont fun _ ht ↦ hu_mem ht).div
        (continuousOn_const.mul continuousOn_id)
        fun t ht ↦ mul_ne_zero hrP_pos.ne' (lt_of_lt_of_le hta_pos ht.1).ne').const_mul
        (T.delta / rP)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hle : ∫ t in Set.Ioc ta tb, -(rPsi t * deriv Φ t) ≤
        ∫ t in Set.Ioc ta tb,
          (T.delta * (q (Real.log t / rP) / (rP * t)) +
           (T.delta / rP) * (|q' (Real.log t / rP)| / (rP * t))) := by
      refine setIntegral_mono_on hr_int.neg (h1.add h2) measurableSet_Ioc fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_trans hta_pos ht.1
      have htp : T.Pmin / 4 ≤ t := by linarith [T.Pmin_ge, hPm, hta_ge, ht.1]
      have hr_abs : |rPsi t| ≤ T.delta * t := T.rPsi_abs_le htp
      have hq_pos : 0 ≤ q (Real.log t / rP) := hq_nn _ (hu_mem ⟨ht.1.le, ht.2⟩)
      rw [(hΦ_der t ⟨ht.1.le, ht.2⟩).deriv]
      refine (le_abs_self _).trans ?_
      rw [abs_neg, abs_mul]
      have hΦ'_abs : |Φ' t| ≤ q (Real.log t / rP) / (rP * t ^ 2) +
          |q' (Real.log t / rP)| / (rP ^ 2 * t ^ 2) := by
        dsimp only [Φ']
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg hq_pos (by positivity))]
        · rw [abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hrP_pos) (sq_pos_of_pos ht_pos))]
      calc
        |rPsi t| * |Φ' t|
          ≤ (T.delta * t) * (q (Real.log t / rP) / (rP * t ^ 2) +
              |q' (Real.log t / rP)| / (rP ^ 2 * t ^ 2)) :=
            mul_le_mul hr_abs hΦ'_abs (abs_nonneg _) (mul_nonneg T.delta_pos.le ht_pos.le)
        _ = T.delta * (q (Real.log t / rP) / (rP * t)) +
              (T.delta / rP) * (|q' (Real.log t / rP)| / (rP * t)) := by field_simp
    rw [← integral_neg]
    refine hle.trans_eq ?_
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
      hsubst hq_cont, hsubst hq'_cont.abs]
  have hbt : psiFn tb * Φ tb =
      αbar * tb * Φ tb + (rPsi tb / (rP * tb)) * q ub := by
    dsimp only [Φ, rPsi]; rw [hub_eq]; ring
  have hba : psiFn ta * Φ ta =
      αbar * ta * Φ ta + (rPsi ta / (rP * ta)) * q ua := by
    dsimp only [Φ, rPsi]; rw [hua_eq]; ring
  have hα_sum : αbar + T.delta = T.ahi := by dsimp only [αbar, BuchstabTier.delta]; ring
  change ∑ n ∈ Ioc ⌊ta⌋₊ ⌊tb⌋₊, ArithmeticFunction.vonMangoldt n * Φ (n : ℝ) ≤ _
  rw [habel, mul_comm (Φ tb), mul_comm (Φ ta), hbt, hba]
  have hcomm_i : ∫ t in Set.Ioc ta tb, deriv Φ t * psiFn t =
      ∫ t in Set.Ioc ta tb, psiFn t * deriv Φ t :=
    setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ mul_comm _ _
  rw [hcomm_i, hsplit_int]
  have hα_mul : T.ahi * ∫ u in ua..ub, q u =
      αbar * (∫ u in ua..ub, q u) + T.delta * ∫ u in ua..ub, q u := by rw [← hα_sum, add_mul]
  linarith

/-- Exact single-point identity for `Λ(P) / (rP * P)` matching the left endpoint `rPsi P` term. -/
private lemma vonMangoldt_single_point (T : BuchstabTier) {P : ℕ} (hP : 2 ≤ P)
    (hrP : T.r0 ≤ Real.log (P : ℝ)) :
    let rP := Real.log (P : ℝ)
    let rPsi (t : ℝ) := psiFn t - ((T.alo + T.ahi) / 2) * t
    ∃ ρ : ℝ, |ρ| ≤ T.delta ∧
      ArithmeticFunction.vonMangoldt P / (rP * (P : ℝ)) =
        rPsi (P : ℝ) / (rP * (P : ℝ)) - ρ / rP := by
  intro rP rPsi
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hPm : T.Pmin ≤ (P : ℝ) := T.le_of_r0_le_log hP_pos hrP
  have hP_big : (500000000 : ℝ) ≤ (P : ℝ) := T.Pmin_ge.trans hPm
  set αbar : ℝ := (T.alo + T.ahi) / 2
  refine ⟨(rPsi (P : ℝ) - ArithmeticFunction.vonMangoldt P) / (P : ℝ), ?_, by field_simp; ring⟩
  have hfor : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      |(rPsi (P : ℝ) - ArithmeticFunction.vonMangoldt P) / (P : ℝ)| ≤
        T.delta + (αbar / (P : ℝ)) * ε := by
    intro ε hε0 hε1
    have hfl : ⌊(P : ℝ) - ε⌋₊ = P - 1 := by
      refine (Nat.floor_eq_iff (by linarith)).mpr ?_
      rw [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]; exact ⟨by linarith, by linarith⟩
    have hjump : psiFn (P : ℝ) - psiFn ((P : ℝ) - ε) = ArithmeticFunction.vonMangoldt P := by
      unfold psiFn
      have hP_eq : P - 1 + 1 = P := by omega
      have hs := Finset.sum_Icc_succ_top (a := 1) (b := P - 1) (by omega)
        (fun k ↦ ArithmeticFunction.vonMangoldt k)
      rw [hP_eq] at hs
      rw [Nat.floor_natCast, hfl, hs, add_sub_cancel_left]
    have hid : rPsi (P : ℝ) - ArithmeticFunction.vonMangoldt P =
        rPsi ((P : ℝ) - ε) - αbar * ε := by
      rw [← hjump]; dsimp only [rPsi, αbar]; ring
    rw [hid, abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos]
    have hr := T.rPsi_abs_le (y := (P : ℝ) - ε) (by linarith)
    have hα_pos : 0 < αbar := by dsimp only [αbar]; linarith [T.halo, T.halt]
    calc
      |rPsi ((P : ℝ) - ε) - αbar * ε|
        ≤ |rPsi ((P : ℝ) - ε)| + |αbar * ε| := abs_sub _ _
      _ ≤ T.delta * ((P : ℝ) - ε) + αbar * ε := by
          rw [abs_of_pos (mul_pos hα_pos hε0)]; linarith
      _ ≤ (T.delta + αbar / (P : ℝ) * ε) * (P : ℝ) := by
          have : (T.delta + αbar / (P : ℝ) * ε) * (P : ℝ) = T.delta * (P : ℝ) + αbar * ε := by
            field_simp
          rw [this]; dsimp only [αbar]; nlinarith [T.delta_pos]
  by_contra! hgt
  set gap := |(rPsi (P : ℝ) - ArithmeticFunction.vonMangoldt P) / (P : ℝ)| - T.delta
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  have hα_pos : 0 < αbar := by dsimp only [αbar]; linarith [T.halo, T.halt]
  set c := αbar / (P : ℝ)
  have hc_pos : 0 < c := div_pos hα_pos hP_pos
  set ε := min (1 / 4 : ℝ) (gap / (2 * c))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_lt : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1 := hfor ε hε_pos hε_lt
  have h2 : c * ε ≤ gap / 2 := by
    calc c * ε ≤ c * (gap / (2 * c)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc_pos.le
      _ = gap / 2 := by field_simp
  linarith

/-- Specialization of `cheb_abel_smooth_piece` to `q(u) = c / u²` (`c ≥ 0`, `1 ≤ ua ≤ ub`). -/
private lemma cheb_abel_const_piece (T : BuchstabTier) {P : ℕ} (hP : 2 ≤ P)
    (hrP : T.r0 ≤ Real.log (P : ℝ)) {ua ub c : ℝ} (hua : 1 ≤ ua) (hab : ua ≤ ub) (hc : 0 ≤ c) :
    let rP := Real.log (P : ℝ)
    let rPsi (t : ℝ) := psiFn t - ((T.alo + T.ahi) / 2) * t
    ∑ n ∈ Ioc ⌊(P : ℝ) ^ ua⌋₊ ⌊(P : ℝ) ^ ub⌋₊,
        ArithmeticFunction.vonMangoldt n *
          ((c / (Real.log (n : ℝ) / rP) ^ 2) / (rP * (n : ℝ))) ≤
      T.ahi * (c * (1 / ua - 1 / ub)) +
        (rPsi ((P : ℝ) ^ ub) / (rP * (P : ℝ) ^ ub)) * (c / ub ^ 2) -
        (rPsi ((P : ℝ) ^ ua) / (rP * (P : ℝ) ^ ua)) * (c / ua ^ 2) +
        (T.delta / rP) * (c / ua ^ 2 - c / ub ^ 2) := by
  intro rP rPsi
  let q (u : ℝ) : ℝ := c / u ^ 2
  let q' (u : ℝ) : ℝ := -2 * c / u ^ 3
  have hq_der : ∀ u : ℝ, 0 < u → HasDerivAt q (q' u) u := fun u hu ↦
    ((((hasDerivAt_pow 2 u).inv (pow_ne_zero 2 hu.ne')).const_mul c).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv c _).symm)).congr_deriv
        (by dsimp only [q']; field_simp; ring)
  have hq'_cont : ContinuousOn q' (Set.Icc ua ub) :=
    continuousOn_const.div (continuousOn_id.pow 3)
      fun u hu ↦ pow_ne_zero 3 (ne_of_gt (by linarith [hu.1]))
  have h0 := cheb_abel_smooth_piece T hP hrP hua hab
    (q := q) (q' := q')
    (fun u _ ↦ div_nonneg hc (sq_nonneg u))
    (fun u hu ↦ hq_der u (by linarith [hu.1])) hq'_cont
  have hi1 : ∫ u in ua..ub, q u = c * (1 / ua - 1 / ub) := by
    let G (u : ℝ) : ℝ := -(c / u)
    have hG : ∀ u ∈ Set.uIcc ua ub, HasDerivAt G (q u) u := by
      rw [Set.uIcc_of_le hab]; intro u hu
      have hu0 : (0 : ℝ) < u := by linarith [hu.1]
      exact ((((hasDerivAt_inv hu0.ne').const_mul c).neg).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [G, div_eq_mul_inv])).congr_deriv
          (by dsimp only [q]; field_simp)
    have hqi : IntervalIntegrable q volume ua ub :=
      (continuousOn_const.div (continuousOn_id.pow 2) fun u hu ↦ by
        rw [Set.uIcc_of_le hab] at hu
        exact pow_ne_zero 2 (ne_of_gt (by dsimp; linarith [hu.1]))).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hqi]
    simp only [G]; ring
  have hi2 : ∫ u in ua..ub, |q' u| = c / ua ^ 2 - c / ub ^ 2 := by
    have hcongr : ∫ u in ua..ub, |q' u| = ∫ u in ua..ub, -q' u :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : (0 : ℝ) < u := by linarith [hu.1]
        have hnp : q' u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        exact abs_of_nonpos hnp
    rw [hcongr, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ by rw [Set.uIcc_of_le hab] at hu; exact hq_der u (by linarith [hu.1]))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
          (hq'_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self))]
    simp only [q]; ring
  rw [hi1, hi2] at h0
  exact h0

/-- Product derivative, continuity, main integral, and variation bound for
`q₁(u) = H₁Hi((s - u) / u) / u²` on `[ua, ucut]`. -/
private lemma cheb_abel_H1_smooth_aux (T : BuchstabTier) {s w : ℝ} (hs : 2 < s)
    (hw1 : 1 < w) (hw2 : w ≤ 2) (hwsig : 1 + T.sig0 < w)
    (hua_ge1 : 1 ≤ s / (1 + w)) :
    let ua := s / (1 + w)
    let ub := s / 2
    let ucut := s / (2 + T.sig0)
    let q1 (u : ℝ) : ℝ := T.H1Hi ((s - u) / u) / u ^ 2
    let q1' (u : ℝ) : ℝ := (-2 / u ^ 3) * T.H1Hi ((s - u) / u) +
      (1 / u ^ 2) * (T.H1HiDeriv ((s - u) / u) * (-s / u ^ 2))
    (∀ u ∈ Set.Icc ua ucut, 0 ≤ q1 u) ∧
    (∀ u ∈ Set.Icc ua ucut, HasDerivAt q1 (q1' u) u) ∧
    ContinuousOn q1' (Set.Icc ua ucut) ∧
    (∫ u in ua..ucut, q1 u) + T.cM * (1 / ucut - 1 / ub) ≤ T.I1 w / s ∧
    (∫ u in ua..ucut, |q1' u|) ≤
      2 * (T.H1Hi (1 + T.sig0) / ua ^ 2) - q1 ua - q1 ucut := by
  intro ua ub ucut q1 q1'
  have hsig : 0 < T.sig0 := T.sig0_pos
  have hua_pos : 0 < ua := by linarith
  have h1 : ua < ucut :=
    div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
  have hvc : (s - ucut) / ucut = 1 + T.sig0 := by dsimp only [ucut]; field_simp; ring
  have hv_ge : ∀ u ∈ Set.Icc ua ucut, 1 + T.sig0 ≤ (s - u) / u := fun u hu ↦ by
    have hu_pos : 0 < u := by linarith [hu.1]
    have hdiv : (s - u) / u = s / u - 1 := by field_simp
    have hge : s / ucut ≤ s / u := div_le_div_of_nonneg_left (by linarith) hu_pos hu.2
    have hsc : s / ucut = 2 + T.sig0 := by dsimp only [ucut]; field_simp
    linarith
  have hv_gt_sig : ∀ u ∈ Set.Icc ua ucut, T.sig0 < (s - u) / u :=
    fun u hu ↦ by linarith [hv_ge u hu]
  have hq1_nn : ∀ u ∈ Set.Icc ua ucut, 0 ≤ q1 u :=
    fun u hu ↦ div_nonneg (T.H1Hi_pos (hv_gt_sig u hu)).le (sq_nonneg u)
  have hq1_der : ∀ u ∈ Set.Icc ua ucut, HasDerivAt q1 (q1' u) u := fun u hu ↦ by
    have hu_pos : 0 < u := by linarith [hu.1]
    have hda : HasDerivAt (fun y : ℝ ↦ 1 / y ^ 2) (-2 / u ^ 3) u :=
      (((hasDerivAt_pow 2 u).inv (pow_ne_zero 2 hu_pos.ne')).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by change 1 / y ^ 2 = (y ^ 2)⁻¹; rw [one_div]))
          |>.congr_deriv (by field_simp; ring)
    have hdv : HasDerivAt (fun y : ℝ ↦ (s - y) / y) (-s / u ^ 2) u :=
      ((((hasDerivAt_inv hu_pos.ne').const_mul s).sub_const 1).congr_deriv
        (by ring)).congr_of_eventuallyEq (by
          filter_upwards [lt_mem_nhds hu_pos] with y hy
          rw [sub_div, div_self hy.ne', div_eq_mul_inv])
    have hdb : HasDerivAt (fun y : ℝ ↦ T.H1Hi ((s - y) / y))
        (T.H1HiDeriv ((s - u) / u) * (-s / u ^ 2)) u :=
      HasDerivAt.comp (h₂ := T.H1Hi) (h := fun y : ℝ ↦ (s - y) / y) u
        (T.hasDerivAt_H1Hi (hv_gt_sig u hu)) hdv
    exact ((hda.mul hdb).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp only [q1, Pi.mul_apply]; ring)).congr_deriv
        (by dsimp only [q1'])
  have hv_c : ContinuousOn (fun u : ℝ ↦ (s - u) / u) (Set.Icc ua ucut) :=
    (continuousOn_const.sub continuousOn_id).div continuousOn_id
      fun u hu ↦ ne_of_gt (by linarith [hu.1])
  have hH_c : ContinuousOn (fun u : ℝ ↦ T.H1Hi ((s - u) / u)) (Set.Icc ua ucut) :=
    fun u hu ↦ ContinuousAt.comp_continuousWithinAt (g := T.H1Hi) (f := fun y : ℝ ↦ (s - y) / y)
      (T.hasDerivAt_H1Hi (hv_gt_sig u hu)).continuousAt (hv_c u hu)
  have hHd_c : ContinuousOn (fun u : ℝ ↦ T.H1HiDeriv ((s - u) / u)) (Set.Icc ua ucut) := by
    unfold BuchstabTier.H1HiDeriv
    refine continuousOn_const.mul (ContinuousOn.sub
      (continuousOn_const.mul ((ContinuousOn.sub
        (continuousOn_const.div hv_c fun u hu ↦ (lt_trans hsig (hv_gt_sig u hu)).ne')
        (continuousOn_const.div (hv_c.sub continuousOn_const)
          fun u hu ↦ sub_ne_zero.mpr (hv_gt_sig u hu).ne')).div_const T.sig0))
      (continuousOn_const.div ((hv_c.sub continuousOn_const).pow 2)
        fun u hu ↦ pow_ne_zero 2 (sub_ne_zero.mpr (hv_gt_sig u hu).ne')))
  have hinv2_c : ContinuousOn (fun u : ℝ ↦ u ^ 2) (Set.Icc ua ucut) := continuousOn_id.pow 2
  have hinv3_c : ContinuousOn (fun u : ℝ ↦ u ^ 3) (Set.Icc ua ucut) := continuousOn_id.pow 3
  have hnz2 : ∀ u ∈ Set.Icc ua ucut, u ^ 2 ≠ 0 :=
    fun u hu ↦ pow_ne_zero 2 (ne_of_gt (by linarith [hu.1]))
  have hnz3 : ∀ u ∈ Set.Icc ua ucut, u ^ 3 ≠ 0 :=
    fun u hu ↦ pow_ne_zero 3 (ne_of_gt (by linarith [hu.1]))
  have hq1'_cont : ContinuousOn q1' (Set.Icc ua ucut) :=
    ((continuousOn_const.div hinv3_c hnz3).mul hH_c).add
      ((continuousOn_const.div hinv2_c hnz2).mul
        (hHd_c.mul (continuousOn_const.div hinv2_c hnz2)))
  have hmain_le : (∫ u in ua..ucut, q1 u) + T.cM * (1 / ucut - 1 / ub) ≤ T.I1 w / s := by
    set s1 : ℝ := 1 + T.sig0
    have hsw : s1 ≤ w := hwsig.le
    have h1s : (1 : ℝ) ≤ s1 := by dsimp only [s1]; linarith
    let g (v : ℝ) : ℝ := s / (1 + v)
    have hgs1 : g s1 = ucut := by dsimp only [g, s1, ucut]; ring
    have hgw : g w = ua := rfl
    have hg_der : ∀ v ∈ Set.uIcc s1 w, HasDerivAt g (-s / (1 + v) ^ 2) v := by
      rw [Set.uIcc_of_le hsw]; intro v hv
      have hv1 : (0 : ℝ) < 1 + v := by dsimp only [s1] at hv; linarith [hv.1]
      exact (((((hasDerivAt_id' v).const_add 1).inv hv1.ne').const_mul s).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv s _).symm)).congr_deriv (by ring)
    have hg'_c : ContinuousOn (fun v : ℝ ↦ -s / (1 + v) ^ 2) (Set.uIcc s1 w) := by
      rw [Set.uIcc_of_le hsw]
      exact continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
        fun v hv ↦ pow_ne_zero 2 (ne_of_gt (by linarith [hv.1]))
    have hq1_c : ContinuousOn q1 (g '' Set.uIcc s1 w) := by
      refine (show ContinuousOn q1 (Set.Icc ua ucut) from
        fun u hu ↦ (hq1_der u hu).continuousAt.continuousWithinAt).mono ?_
      rintro _ ⟨v, hv, rfl⟩
      rw [Set.uIcc_of_le hsw] at hv; rw [← hgw, ← hgs1]
      exact ⟨div_le_div_of_nonneg_left (by linarith) (by linarith [hv.1]) (by linarith [hv.2]),
        div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith [hv.1])⟩
    have hsub_i := intervalIntegral.integral_deriv_smul_comp' hg_der hg'_c hq1_c
    rw [hgs1, hgw, intervalIntegral.integral_symm ua ucut] at hsub_i
    have hsimp_i : ∫ v in s1..w, (-s / (1 + v) ^ 2) • (q1 ∘ g) v =
        -(1 / s) * (∫ v in s1..w, T.H1 v) := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hsw,
        intervalIntegral.integral_of_le hsw]
      refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
      have hv1 : (0 : ℝ) < 1 + v := by linarith [hv.1]
      have hs_ne : s ≠ 0 := by linarith
      have hgv : (s - g v) / g v = v := by dsimp only [g]; field_simp; ring
      have hnv : ¬ v ≤ 1 + T.sig0 := not_le.mpr (by dsimp only [s1] at hv; linarith [hv.1])
      simp only [Function.comp_apply, smul_eq_mul, q1, hgv, BuchstabTier.H1, if_neg hnv]
      dsimp only [g]; field_simp
    have hi1_eq : ∫ u in ua..ucut, q1 u = (1 / s) * (∫ v in s1..w, T.H1 v) := by linarith
    have hi2_eq : T.cM * (1 / ucut - 1 / ub) = (1 / s) * (∫ v in (1 : ℝ)..s1, T.H1 v) := by
      have hc : ∫ v in (1 : ℝ)..s1, T.H1 v = T.cM * T.sig0 := by
        rw [show (∫ v in (1 : ℝ)..s1, T.H1 v) = ∫ _ in (1 : ℝ)..s1, T.cM from
          intervalIntegral.integral_congr fun v hv ↦ by
            rw [Set.uIcc_of_le h1s] at hv; exact if_pos hv.2,
          intervalIntegral.integral_const, smul_eq_mul]; dsimp only [s1]; ring
      rw [hc]; dsimp only [ucut, ub]; field_simp; ring
    have hi_l : IntervalIntegrable T.H1 volume 1 s1 :=
      (intervalIntegrable_const (c := T.cM)).congr fun v hv ↦ by
        rw [Set.uIoc_of_le h1s] at hv; exact (if_pos hv.2).symm
    have hi_r : IntervalIntegrable T.H1 volume s1 w := by
      have hc : ContinuousOn T.H1Hi (Set.Icc s1 w) := fun v hv ↦
        (T.hasDerivAt_H1Hi (by dsimp only [s1] at hv; linarith [hv.1])).continuousAt
          |>.continuousWithinAt
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsw).mpr
        (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).congr fun v hv ↦ by
          rw [Set.uIoc_of_le hsw] at hv; exact (if_neg (not_le.mpr hv.1)).symm
    rw [hi1_eq, hi2_eq, ← mul_add, add_comm (∫ v in s1..w, T.H1 v),
      intervalIntegral.integral_add_adjacent_intervals hi_l hi_r, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (T.integral_H1_le_I1 hw1.le hw2) (by linarith)
  have hvar1 : ∫ u in ua..ucut, |q1' u| ≤
      2 * (T.H1Hi (1 + T.sig0) / ua ^ 2) - q1 ua - q1 ucut := by
    set h0 : ℝ := T.H1Hi (1 + T.sig0)
    let dom (u : ℝ) : ℝ :=
      (2 / u ^ 3) * h0 + (1 / ua ^ 2) * (T.H1HiDeriv ((s - u) / u) * (-s / u ^ 2))
    let Dom (u : ℝ) : ℝ := -(h0 / u ^ 2) + (1 / ua ^ 2) * T.H1Hi ((s - u) / u)
    have hDom_der : ∀ u ∈ Set.uIcc ua ucut, HasDerivAt Dom (dom u) u := by
      rw [Set.uIcc_of_le h1.le]; intro u hu
      have hu_pos : 0 < u := by linarith [hu.1]
      have hd1 : HasDerivAt (fun y : ℝ ↦ -(h0 / y ^ 2)) ((2 / u ^ 3) * h0) u :=
        (((((hasDerivAt_pow 2 u).inv (pow_ne_zero 2 hu_pos.ne')).const_mul h0).neg)
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
            change -(h0 / y ^ 2) = -(h0 * (y ^ 2)⁻¹); rw [div_eq_mul_inv])).congr_deriv
              (by field_simp; ring)
      have hdv : HasDerivAt (fun y : ℝ ↦ (s - y) / y) (-s / u ^ 2) u :=
        ((((hasDerivAt_inv hu_pos.ne').const_mul s).sub_const 1).congr_deriv
          (by ring)).congr_of_eventuallyEq (by
            filter_upwards [lt_mem_nhds hu_pos] with y hy
            rw [sub_div, div_self hy.ne', div_eq_mul_inv])
      have hd2 := (HasDerivAt.comp (h₂ := T.H1Hi) (h := fun y : ℝ ↦ (s - y) / y) u
        (T.hasDerivAt_H1Hi (hv_gt_sig u hu)) hdv).const_mul (1 / ua ^ 2)
      exact hd1.add hd2
    have hdom_c : ContinuousOn dom (Set.Icc ua ucut) :=
      ((continuousOn_const.div hinv3_c hnz3).mul continuousOn_const).add
        (continuousOn_const.mul (hHd_c.mul (continuousOn_const.div hinv2_c hnz2)))
    have hdom_i : IntervalIntegrable dom volume ua ucut :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h1.le).mpr
        (hdom_c.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    have hq1'_i : IntervalIntegrable (fun u ↦ |q1' u|) volume ua ucut :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h1.le).mpr
        (hq1'_cont.abs.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    have hH_le : ∀ u ∈ Set.Icc ua ucut, T.H1Hi ((s - u) / u) ≤ h0 := by
      intro u hu
      rcases eq_or_lt_of_le (hv_ge u hu) with heq | hlt
      · dsimp only [h0]; rw [← heq]
      · obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope T.H1Hi hlt
          (fun y hy ↦ (T.hasDerivAt_H1Hi (by linarith [hy.1])).continuousAt.continuousWithinAt)
          (fun y hy ↦ (T.hasDerivAt_H1Hi (by linarith [hy.1])).differentiableAt
            |>.differentiableWithinAt)
        have hnp : (T.H1Hi ((s - u) / u) - h0) / ((s - u) / u - (1 + T.sig0)) ≤ 0 := by
          dsimp only [h0]
          rw [← hsl, (T.hasDerivAt_H1Hi (by linarith [hξ.1])).deriv]
          exact T.H1HiDeriv_nonpos (by linarith [hξ.1])
        have := mul_nonpos_of_nonpos_of_nonneg hnp (sub_pos.mpr hlt).le
        rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at this; linarith
    have hle_i : ∫ u in ua..ucut, |q1' u| ≤ ∫ u in ua..ucut, dom u := by
      refine intervalIntegral.integral_mono_on h1.le hq1'_i hdom_i fun u hu ↦ ?_
      have hu_pos : 0 < u := by linarith [hu.1]
      have hH_nn : 0 ≤ T.H1Hi ((s - u) / u) := (T.H1Hi_pos (hv_gt_sig u hu)).le
      have hb'_nn : 0 ≤ T.H1HiDeriv ((s - u) / u) * (-s / u ^ 2) :=
        mul_nonneg_of_nonpos_of_nonpos (T.H1HiDeriv_nonpos (hv_gt_sig u hu))
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg u))
      have ha_le : 1 / u ^ 2 ≤ 1 / ua ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hua_pos) (pow_le_pow_left₀ hua_pos.le hu.1 2)
      dsimp only [q1', dom]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · have hpos3 : 0 < 2 / u ^ 3 := div_pos two_pos (pow_pos hu_pos 3)
        rw [abs_mul, show (-2 : ℝ) / u ^ 3 = -(2 / u ^ 3) by ring, abs_neg,
          abs_of_pos hpos3, abs_of_nonneg hH_nn]
        exact mul_le_mul_of_nonneg_left (hH_le u hu) hpos3.le
      · rw [abs_mul, abs_of_pos (div_pos one_pos (sq_pos_of_pos hu_pos)), abs_of_nonneg hb'_nn]
        exact mul_le_mul_of_nonneg_right ha_le hb'_nn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDom_der hdom_i] at hle_i
    dsimp only [Dom, q1] at hle_i ⊢
    rw [hvc] at hle_i ⊢
    have hring1 : (1 / ua ^ 2) * T.H1Hi ((s - ua) / ua) = T.H1Hi ((s - ua) / ua) / ua ^ 2 := by
      ring
    have hring2 : (1 / ua ^ 2) * h0 = h0 / ua ^ 2 := by ring
    dsimp only [h0] at hle_i hring2
    linarith
  exact ⟨hq1_nn, hq1_der, hq1'_cont, hmain_le, hvar1⟩

/-- Specialization of `cheb_abel_smooth_piece` to the `[1, w]` `H₁^T` range (`1 < w ≤ 2`, `s > 2`,
`ua = s / (1 + w) ≥ 1`, `ub = s / 2`): returns `(T.ahi / s) * T.I1 w` plus telescoped variation
`≤ 2 * (1 / ua²) * T.cM`, retaining the left endpoint `rPsi` term for joining at `ua = s / 3`. -/
private lemma cheb_abel_H1_range (T : BuchstabTier) {P : ℕ} (hP : 2 ≤ P)
    (hrP : T.r0 ≤ Real.log (P : ℝ)) {s w : ℝ} (hs : 2 < s) (hw1 : 1 < w) (hw2 : w ≤ 2)
    (hws : w ≤ s - 1) :
    let rP := Real.log (P : ℝ)
    let rPsi (t : ℝ) := psiFn t - ((T.alo + T.ahi) / 2) * t
    let ua := s / (1 + w)
    let ub := s / 2
    ∃ qL : ℝ, 0 ≤ qL ∧ qL = T.H1 w / ua ^ 2 ∧
      ∑ n ∈ Ioc ⌊(P : ℝ) ^ ua⌋₊ ⌊(P : ℝ) ^ ub⌋₊,
          ArithmeticFunction.vonMangoldt n *
            ((T.H1 ((s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP)) /
              (Real.log (n : ℝ) / rP) ^ 2) / (rP * (n : ℝ))) ≤
        T.ahi * (T.I1 w / s) -
          (rPsi ((P : ℝ) ^ ua) / (rP * (P : ℝ) ^ ua)) * qL +
          (T.delta / rP) * (2 * (T.cM / ua ^ 2) - qL) := by
  intro rP rPsi ua ub
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hPm : T.Pmin ≤ (P : ℝ) := T.le_of_r0_le_log hP_pos hrP
  have hrP_pos : 0 < rP := lt_of_lt_of_le T.r0_pos hrP
  have hua_ge1 : 1 ≤ ua := (one_le_div (by linarith)).mpr (by linarith)
  have hua_pos : 0 < ua := by linarith
  have huab : ua < ub := by
    dsimp only [ua, ub]
    exact div_lt_div_of_pos_left (by linarith) (by norm_num) (by linarith)
  have hr_bd : ∀ u : ℝ, 1 ≤ u → |rPsi ((P : ℝ) ^ u) / (rP * (P : ℝ) ^ u)| ≤ T.delta / rP := by
    intro u hu
    have hP1 : (1 : ℝ) < (P : ℝ) := by exact_mod_cast (show 1 < P by omega)
    have hge : (P : ℝ) ≤ (P : ℝ) ^ u := by
      conv_lhs => rw [← Real.rpow_one (P : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hP1.le hu
    have hpos : 0 < (P : ℝ) ^ u := lt_of_lt_of_le hP_pos hge
    rw [abs_div, abs_of_pos (mul_pos hrP_pos hpos), div_le_iff₀ (mul_pos hrP_pos hpos)]
    have := T.rPsi_abs_le (y := (P : ℝ) ^ u) (by linarith [T.Pmin_ge])
    calc |rPsi ((P : ℝ) ^ u)| ≤ T.delta * (P : ℝ) ^ u := this
      _ = T.delta / rP * (rP * (P : ℝ) ^ u) := by field_simp
  by_cases hwsig : w ≤ 1 + T.sig0
  · -- Single constant piece `H₁(v) = T.cM` on `[ua, ub]`
    refine ⟨T.cM / ua ^ 2, div_nonneg T.cM_pos.le (sq_nonneg _), ?_, ?_⟩
    · rw [BuchstabTier.H1, if_pos hwsig]
    have heq_sum : ∑ n ∈ Ioc ⌊(P : ℝ) ^ ua⌋₊ ⌊(P : ℝ) ^ ub⌋₊,
          ArithmeticFunction.vonMangoldt n *
            ((T.H1 ((s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP)) /
              (Real.log (n : ℝ) / rP) ^ 2) / (rP * (n : ℝ))) =
        ∑ n ∈ Ioc ⌊(P : ℝ) ^ ua⌋₊ ⌊(P : ℝ) ^ ub⌋₊,
          ArithmeticFunction.vonMangoldt n *
            ((T.cM / (Real.log (n : ℝ) / rP) ^ 2) / (rP * (n : ℝ))) := by
      refine sum_congr rfl fun n hn ↦ ?_
      have hgt : (P : ℝ) ^ ua < (n : ℝ) :=
        lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast (mem_Ioc.mp hn).1)
      have hua_lt : ua < Real.log (n : ℝ) / rP := by
        rw [lt_div_iff₀ hrP_pos, ← Real.log_rpow hP_pos ua]
        exact Real.log_lt_log (Real.rpow_pos_of_pos hP_pos ua) hgt
      have hv_le : (s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP) ≤ 1 + T.sig0 := by
        have hu_pos : 0 < Real.log (n : ℝ) / rP := lt_trans hua_pos hua_lt
        have : (s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP) =
            s / (Real.log (n : ℝ) / rP) - 1 := by
          have : Real.log (n : ℝ) / rP ≠ 0 := hu_pos.ne'
          rw [sub_div, div_self this]
        rw [this]
        have h1 : s / (Real.log (n : ℝ) / rP) ≤ s / ua :=
          div_le_div_of_nonneg_left (by linarith) hua_pos hua_lt.le
        have h2 : s / ua = 1 + w := by dsimp only [ua]; field_simp
        linarith
      rw [BuchstabTier.H1, if_pos hv_le]
    rw [heq_sum]
    have h0 := cheb_abel_const_piece T hP hrP hua_ge1 huab.le T.cM_pos.le
    have hmain : T.cM * (1 / ua - 1 / ub) = T.I1 w / s := by
      rw [BuchstabTier.I1, if_pos hwsig]; dsimp only [ua, ub]; field_simp; ring
    have hrb : (rPsi ((P : ℝ) ^ ub) / (rP * (P : ℝ) ^ ub)) * (T.cM / ub ^ 2) ≤
        (T.delta / rP) * (T.cM / ub ^ 2) :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hr_bd ub (by linarith)))
        (div_nonneg T.cM_pos.le (sq_nonneg _))
    rw [hmain] at h0; linarith
  · -- Two pieces: `[ua, ucut]` with `H1Hi` and `[ucut, ub]` with `cM`
    push Not at hwsig
    have hsig : 0 < T.sig0 := T.sig0_pos
    set ucut : ℝ := s / (2 + T.sig0)
    have h1 : ua < ucut :=
      div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
    have h2 : ucut < ub :=
      div_lt_div_of_pos_left (by linarith) (by norm_num) (by linarith)
    have hfl_mono : ⌊(P : ℝ) ^ ua⌋₊ ≤ ⌊(P : ℝ) ^ ucut⌋₊ ∧
        ⌊(P : ℝ) ^ ucut⌋₊ ≤ ⌊(P : ℝ) ^ ub⌋₊ := by
      have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
      exact ⟨Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hP1 h1.le),
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hP1 h2.le)⟩
    let q1 (u : ℝ) : ℝ := T.H1Hi ((s - u) / u) / u ^ 2
    let q1' (u : ℝ) : ℝ :=
      (-2 / u ^ 3) * T.H1Hi ((s - u) / u) + (1 / u ^ 2) * (T.H1HiDeriv ((s - u) / u) * (-s / u ^ 2))
    refine ⟨q1 ua, ?_, ?_, ?_⟩
    · dsimp only [q1]
      have hvw : (s - ua) / ua = w := by dsimp only [ua]; field_simp; ring
      rw [hvw]; exact div_nonneg (T.H1Hi_pos (by linarith [T.sig0_lt])).le (sq_nonneg _)
    · dsimp only [q1]
      have hvw : (s - ua) / ua = w := by dsimp only [ua]; field_simp; ring
      rw [hvw, BuchstabTier.H1, if_neg (not_le.mpr hwsig)]
    -- Split the `Ioc` sum at `⌊P ^ ucut⌋₊`
    have hsplit_Ioc : ∀ f : ℕ → ℝ,
        ∑ n ∈ Ioc ⌊(P : ℝ) ^ ua⌋₊ ⌊(P : ℝ) ^ ub⌋₊, f n =
          (∑ n ∈ Ioc ⌊(P : ℝ) ^ ua⌋₊ ⌊(P : ℝ) ^ ucut⌋₊, f n) +
          (∑ n ∈ Ioc ⌊(P : ℝ) ^ ucut⌋₊ ⌊(P : ℝ) ^ ub⌋₊, f n) := fun f ↦
      by rw [← sum_union (Ioc_disjoint_Ioc_of_le le_rfl),
        Ioc_union_Ioc_eq_Ioc hfl_mono.1 hfl_mono.2]
    rw [hsplit_Ioc]
    -- Bound left piece by `q1` (using `H1(1 + σ₀) = cM` vs `H1Hi(1 + σ₀)`: handle `u = ucut`
    -- cleanly by noting `n = P^ucut` adds `(cM - H1Hi(1 + σ₀)) / ucut² * Λ(n) / (rP * n)` —
    -- or directly compare `q1` on `(ua, ucut)` and absorb `u = ucut` into the boundary jump!)
    have hleft_le : ∑ n ∈ Ioc ⌊(P : ℝ) ^ ua⌋₊ ⌊(P : ℝ) ^ ucut⌋₊,
          ArithmeticFunction.vonMangoldt n *
            ((T.H1 ((s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP)) /
              (Real.log (n : ℝ) / rP) ^ 2) / (rP * (n : ℝ))) ≤
        (∑ n ∈ Ioc ⌊(P : ℝ) ^ ua⌋₊ ⌊(P : ℝ) ^ ucut⌋₊,
          ArithmeticFunction.vonMangoldt n * (q1 (Real.log (n : ℝ) / rP) / (rP * (n : ℝ)))) +
        (if ((⌊(P : ℝ) ^ ucut⌋₊ : ℕ) : ℝ) = (P : ℝ) ^ ucut then
          (ArithmeticFunction.vonMangoldt ⌊(P : ℝ) ^ ucut⌋₊ / (rP * (P : ℝ) ^ ucut)) *
            (T.cM / ucut ^ 2 - q1 ucut)
         else 0) := by
      have hterm : ∀ n ∈ Ioc ⌊(P : ℝ) ^ ua⌋₊ ⌊(P : ℝ) ^ ucut⌋₊,
          ArithmeticFunction.vonMangoldt n *
            ((T.H1 ((s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP)) /
              (Real.log (n : ℝ) / rP) ^ 2) / (rP * (n : ℝ))) =
          ArithmeticFunction.vonMangoldt n * (q1 (Real.log (n : ℝ) / rP) / (rP * (n : ℝ))) +
          (if (n : ℝ) = (P : ℝ) ^ ucut then
            (ArithmeticFunction.vonMangoldt n / (rP * (P : ℝ) ^ ucut)) *
              (T.cM / ucut ^ 2 - q1 ucut)
           else 0) := by
        intro n hn
        obtain ⟨hgt0, hle0⟩ := mem_Ioc.mp hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have := lt_of_lt_of_le (Nat.lt_floor_add_one ((P : ℝ) ^ ua))
            (show ((⌊(P : ℝ) ^ ua⌋₊ : ℝ) + 1) ≤ (n : ℝ) by exact_mod_cast Nat.succ_le_of_lt hgt0)
          linarith [Real.rpow_pos_of_pos hP_pos ua]
        have hle_c : (n : ℝ) ≤ (P : ℝ) ^ ucut :=
          (Nat.le_floor_iff (Real.rpow_pos_of_pos hP_pos ucut).le).mp hle0
        have hu_pos : 0 < Real.log (n : ℝ) / rP := by
          have hgt := lt_of_lt_of_le (Nat.lt_floor_add_one ((P : ℝ) ^ ua))
            (show ((⌊(P : ℝ) ^ ua⌋₊ : ℝ) + 1) ≤ (n : ℝ) by exact_mod_cast Nat.succ_le_of_lt hgt0)
          have : ua < Real.log (n : ℝ) / rP := by
            rw [lt_div_iff₀ hrP_pos, ← Real.log_rpow hP_pos ua]
            exact Real.log_lt_log (Real.rpow_pos_of_pos hP_pos ua) hgt
          linarith
        split_ifs with hnc
        · have huc : Real.log (n : ℝ) / rP = ucut := by
            rw [hnc, Real.log_rpow hP_pos ucut, mul_div_cancel_right₀ _ hrP_pos.ne']
          have hvc : (s - ucut) / ucut = 1 + T.sig0 := by dsimp only [ucut]; field_simp; ring
          rw [huc, hnc, hvc, BuchstabTier.H1, if_pos le_rfl]; ring
        · have hu_lt : Real.log (n : ℝ) / rP < ucut := by
            rw [div_lt_iff₀ hrP_pos, ← Real.log_rpow hP_pos ucut]
            exact Real.log_lt_log hn_pos (lt_of_le_of_ne hle_c hnc)
          have hv_gt : 1 + T.sig0 < (s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP) := by
            have : (s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP) =
                s / (Real.log (n : ℝ) / rP) - 1 := by
              rw [sub_div, div_self hu_pos.ne']
            rw [this]
            have hlt' : s / ucut < s / (Real.log (n : ℝ) / rP) :=
              div_lt_div_of_pos_left (by linarith) hu_pos hu_lt
            have hsc : s / ucut = 2 + T.sig0 := by dsimp only [ucut]; field_simp
            linarith
          dsimp only [q1]; rw [BuchstabTier.H1, if_neg (not_le.mpr hv_gt), add_zero]
      rw [sum_congr rfl hterm, sum_add_distrib]
      exact add_le_add_right (by
        split_ifs with hflc
        · by_cases hmem : ⌊(P : ℝ) ^ ucut⌋₊ ∈ Ioc ⌊(P : ℝ) ^ ua⌋₊ ⌊(P : ℝ) ^ ucut⌋₊
          · rw [sum_eq_single ⌊(P : ℝ) ^ ucut⌋₊
              (fun n _ hne ↦ if_neg fun hnc ↦ hne (by exact_mod_cast hnc.trans hflc.symm))
              (fun h ↦ absurd hmem h), if_pos hflc]
          · have h0sum : ∑ n ∈ Ioc ⌊(P : ℝ) ^ ua⌋₊ ⌊(P : ℝ) ^ ucut⌋₊,
                (if (n : ℝ) = (P : ℝ) ^ ucut then
                  (ArithmeticFunction.vonMangoldt n / (rP * (P : ℝ) ^ ucut)) *
                    (T.cM / ucut ^ 2 - q1 ucut)
                 else 0) = 0 :=
              sum_eq_zero fun n hn ↦ if_neg fun hnc ↦ hmem (by
                have heq : n = ⌊(P : ℝ) ^ ucut⌋₊ := by exact_mod_cast hnc.trans hflc.symm
                exact heq ▸ hn)
            rw [h0sum]
            have hvc : (s - ucut) / ucut = 1 + T.sig0 := by dsimp only [ucut]; field_simp; ring
            have hdiff_nn : 0 ≤ T.cM / ucut ^ 2 - q1 ucut := by
              dsimp only [q1]; rw [hvc]
              exact sub_nonneg.mpr
                (div_le_div_of_nonneg_right (T.H1Hi_le_cM le_rfl) (sq_nonneg _))
            exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
              (mul_pos hrP_pos (Real.rpow_pos_of_pos hP_pos ucut)).le) hdiff_nn
        · refine le_of_eq (sum_eq_zero fun n hn ↦ if_neg fun hnc ↦ hflc ?_)
          have h1' : n ≤ ⌊(P : ℝ) ^ ucut⌋₊ := (mem_Ioc.mp hn).2
          have h2' : (⌊(P : ℝ) ^ ucut⌋₊ : ℝ) ≤ (P : ℝ) ^ ucut :=
            Nat.floor_le (Real.rpow_pos_of_pos hP_pos ucut).le
          have h3' : (n : ℝ) ≤ (⌊(P : ℝ) ^ ucut⌋₊ : ℝ) := by exact_mod_cast h1'
          linarith) _
    have hright_eq : ∑ n ∈ Ioc ⌊(P : ℝ) ^ ucut⌋₊ ⌊(P : ℝ) ^ ub⌋₊,
          ArithmeticFunction.vonMangoldt n *
            ((T.H1 ((s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP)) /
              (Real.log (n : ℝ) / rP) ^ 2) / (rP * (n : ℝ))) =
        ∑ n ∈ Ioc ⌊(P : ℝ) ^ ucut⌋₊ ⌊(P : ℝ) ^ ub⌋₊,
          ArithmeticFunction.vonMangoldt n *
            ((T.cM / (Real.log (n : ℝ) / rP) ^ 2) / (rP * (n : ℝ))) := by
      refine sum_congr rfl fun n hn ↦ ?_
      have hgt := lt_of_lt_of_le (Nat.lt_floor_add_one ((P : ℝ) ^ ucut))
        (show ((⌊(P : ℝ) ^ ucut⌋₊ : ℝ) + 1) ≤ (n : ℝ) by
          exact_mod_cast Nat.succ_le_of_lt (mem_Ioc.mp hn).1)
      have huc_lt : ucut < Real.log (n : ℝ) / rP := by
        rw [lt_div_iff₀ hrP_pos, ← Real.log_rpow hP_pos ucut]
        exact Real.log_lt_log (Real.rpow_pos_of_pos hP_pos ucut) hgt
      have hu_pos : 0 < Real.log (n : ℝ) / rP := by linarith
      have hv_le : (s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP) ≤ 1 + T.sig0 := by
        have : (s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP) =
            s / (Real.log (n : ℝ) / rP) - 1 := by
          have : Real.log (n : ℝ) / rP ≠ 0 := hu_pos.ne'
          rw [sub_div, div_self this]
        rw [this]
        have hle' : s / (Real.log (n : ℝ) / rP) ≤ s / ucut :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) huc_lt.le
        have hsc : s / ucut = 2 + T.sig0 := by dsimp only [ucut]; field_simp
        linarith
      rw [BuchstabTier.H1, if_pos hv_le]
    -- Apply `cheb_abel_smooth_piece` on `[ua, ucut]` and `cheb_abel_const_piece` on `[ucut, ub]`
    obtain ⟨hq1_nn, hq1_der, hq1'_cont, hmain_le, hvar1⟩ :=
      cheb_abel_H1_smooth_aux T hs hw1 hw2 hwsig hua_ge1
    have hpiece1 := cheb_abel_smooth_piece T hP hrP hua_ge1 h1.le hq1_nn hq1_der hq1'_cont
    have hpiece2 := cheb_abel_const_piece T hP hrP (by linarith) h2.le T.cM_pos.le
    -- Bound the `if ⌊P^ucut⌋₊ = P^ucut` correction + interior jump at `ucut`
    have hvc : (s - ucut) / ucut = 1 + T.sig0 := by dsimp only [ucut]; field_simp; ring
    have hq1c_le : q1 ucut ≤ T.cM / ucut ^ 2 := by
      dsimp only [q1]; rw [hvc]
      exact div_le_div_of_nonneg_right (T.H1Hi_le_cM le_rfl) (sq_nonneg _)
    have hjump_bd :
        (rPsi ((P : ℝ) ^ ucut) / (rP * (P : ℝ) ^ ucut)) * q1 ucut -
        (rPsi ((P : ℝ) ^ ucut) / (rP * (P : ℝ) ^ ucut)) * (T.cM / ucut ^ 2) +
        (if ((⌊(P : ℝ) ^ ucut⌋₊ : ℕ) : ℝ) = (P : ℝ) ^ ucut then
          (ArithmeticFunction.vonMangoldt ⌊(P : ℝ) ^ ucut⌋₊ / (rP * (P : ℝ) ^ ucut)) *
            (T.cM / ucut ^ 2 - q1 ucut)
         else 0) ≤
        (T.delta / rP) * (T.cM / ucut ^ 2 - q1 ucut) := by
      have hdiff_nn : 0 ≤ T.cM / ucut ^ 2 - q1 ucut := by linarith
      split_ifs with hflc
      · set M : ℕ := ⌊(P : ℝ) ^ ucut⌋₊
        have hM2 : 2 ≤ M := by
          have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
          have : (P : ℝ) ≤ (M : ℝ) := by
            rw [hflc]; conv_lhs => rw [← Real.rpow_one (P : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
          exact_mod_cast (show (2 : ℝ) ≤ (M : ℝ) by linarith [T.Pmin_ge, hPm])
        have hrM : T.r0 ≤ Real.log (M : ℝ) := by
          rw [hflc, Real.log_rpow hP_pos ucut]; nlinarith [T.r0_pos]
        obtain ⟨ρ, hρ, hsp⟩ := vonMangoldt_single_point T hM2 hrM
        have hsp' : ArithmeticFunction.vonMangoldt M / (rP * (M : ℝ)) =
            rPsi (M : ℝ) / (rP * (M : ℝ)) - ρ / rP := by
          have hrM_pos : 0 < Real.log (M : ℝ) := lt_of_lt_of_le T.r0_pos hrM
          have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
          have hmul := congrArg (fun z : ℝ ↦ z * (Real.log (M : ℝ) * (M : ℝ))) hsp
          dsimp only at hmul
          have h1 : ArithmeticFunction.vonMangoldt M = rPsi (M : ℝ) - ρ * (M : ℝ) := by
            have hrM_ne := hrM_pos.ne'; have hM_ne := hM_pos.ne'
            have hl : ArithmeticFunction.vonMangoldt M / (Real.log (M : ℝ) * (M : ℝ)) *
                (Real.log (M : ℝ) * (M : ℝ)) = ArithmeticFunction.vonMangoldt M := by field_simp
            have hr : (rPsi (M : ℝ) / (Real.log (M : ℝ) * (M : ℝ)) - ρ / Real.log (M : ℝ)) *
                (Real.log (M : ℝ) * (M : ℝ)) = rPsi (M : ℝ) - ρ * (M : ℝ) := by field_simp
            rw [hl, hr] at hmul; exact hmul
          have hrP_ne := hrP_pos.ne'; have hM_ne := hM_pos.ne'
          rw [h1]; field_simp
        rw [← hflc, hsp']
        have hring : rPsi (M : ℝ) / (rP * (M : ℝ)) * q1 ucut -
            rPsi (M : ℝ) / (rP * (M : ℝ)) * (T.cM / ucut ^ 2) +
            (rPsi (M : ℝ) / (rP * (M : ℝ)) - ρ / rP) * (T.cM / ucut ^ 2 - q1 ucut) =
            (-ρ / rP) * (T.cM / ucut ^ 2 - q1 ucut) := by ring
        rw [hring]
        refine mul_le_mul_of_nonneg_right ?_ hdiff_nn
        exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hρ).1]) hrP_pos.le
      · rw [add_zero, show rPsi ((P : ℝ) ^ ucut) / (rP * (P : ℝ) ^ ucut) * q1 ucut -
          rPsi ((P : ℝ) ^ ucut) / (rP * (P : ℝ) ^ ucut) * (T.cM / ucut ^ 2) =
          -(rPsi ((P : ℝ) ^ ucut) / (rP * (P : ℝ) ^ ucut)) * (T.cM / ucut ^ 2 - q1 ucut) by ring]
        exact mul_le_mul_of_nonneg_right
          ((neg_le_abs _).trans (hr_bd ucut (by linarith))) hdiff_nn
    -- Combine both pieces + jump + right endpoint `ub`
    have hrb : (rPsi ((P : ℝ) ^ ub) / (rP * (P : ℝ) ^ ub)) * (T.cM / ub ^ 2) ≤
        (T.delta / rP) * (T.cM / ub ^ 2) :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hr_bd ub (by linarith)))
        (div_nonneg T.cM_pos.le (sq_nonneg _))
    have hcomb_var :
        (T.cM / ucut ^ 2 - q1 ucut) + (T.cM / ub ^ 2) +
          (2 * (T.H1Hi (1 + T.sig0) / ua ^ 2) - q1 ua - q1 ucut) +
          (T.cM / ucut ^ 2 - T.cM / ub ^ 2) ≤
        2 * (T.cM / ua ^ 2) - q1 ua := by
      have hdiff_cM : 0 ≤ T.cM - T.H1Hi (1 + T.sig0) := sub_nonneg.mpr (T.H1Hi_le_cM le_rfl)
      have hua_uc : 1 / ucut ^ 2 ≤ 1 / ua ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hua_pos) (pow_le_pow_left₀ hua_pos.le h1.le 2)
      have hkey : (T.cM - T.H1Hi (1 + T.sig0)) * (1 / ucut ^ 2) ≤
          (T.cM - T.H1Hi (1 + T.sig0)) * (1 / ua ^ 2) :=
        mul_le_mul_of_nonneg_left hua_uc hdiff_cM
      dsimp only [q1]; rw [hvc]
      have hid1 : (T.cM - T.H1Hi (1 + T.sig0)) * (1 / ucut ^ 2) =
          T.cM / ucut ^ 2 - T.H1Hi (1 + T.sig0) / ucut ^ 2 := by ring
      have hid2 : (T.cM - T.H1Hi (1 + T.sig0)) * (1 / ua ^ 2) =
          T.cM / ua ^ 2 - T.H1Hi (1 + T.sig0) / ua ^ 2 := by ring
      linarith
    have hδ_nn : 0 ≤ T.delta / rP := div_nonneg T.delta_pos.le hrP_pos.le
    rw [hright_eq]
    change (∫ u in ua..ucut, q1 u) + T.cM * (1 / ucut - 1 / ub) ≤ T.I1 w / s at hmain_le
    change (∫ u in ua..ucut, |q1' u|) ≤
      2 * (T.H1Hi (1 + T.sig0) / ua ^ 2) - q1 ua - q1 ucut at hvar1
    have hsum12 := add_le_add hleft_le hpiece2
    have htot1 := add_le_add (mul_le_mul_of_nonneg_left hmain_le T.ahi_pos.le)
      (mul_le_mul_of_nonneg_left hcomb_var hδ_nn)
    have hvar1' := mul_le_mul_of_nonneg_left hvar1 hδ_nn
    dsimp only at hpiece1 hpiece2
    change ∑ n ∈ Ioc ⌊(P : ℝ) ^ ua⌋₊ ⌊(P : ℝ) ^ ucut⌋₊,
        ArithmeticFunction.vonMangoldt n * (q1 (Real.log (n : ℝ) / rP) / (rP * (n : ℝ))) ≤
      T.ahi * (∫ u in ua..ucut, q1 u) +
        rPsi ((P : ℝ) ^ ucut) / (rP * (P : ℝ) ^ ucut) * q1 ucut -
        rPsi ((P : ℝ) ^ ua) / (rP * (P : ℝ) ^ ua) * q1 ua +
        (T.delta / rP) * ∫ u in ua..ucut, |q1' u| at hpiece1
    linarith [hpiece1, hjump_bd, hrb]

/-- Upper bound translating the composite prime sum `∑_{P ≤ p ≤ √(P^s)} U_p^{(4)}(P^s / p) / p` into
a von Mangoldt sum against `H((s - u) / u) / u²`. -/
private lemma composite_le_vonMangoldt_sum (T : BuchstabTier) {P : ℕ} (hP : 2 ≤ P)
    (hrP : T.r0 ≤ Real.log (P : ℝ)) {s : ℝ} (hs : 2 ≤ s) {H : ℝ → ℝ}
    (hH_nn : ∀ v ∈ Set.Icc 1 (s - 1), 0 ≤ H v)
    (hH_bd : ∀ (p : ℕ), p.Prime → P ≤ p → ∀ v ∈ Set.Icc 1 (s - 1),
      windowU p ((p : ℝ) ^ v) / (mertensD (p : ℝ) * Real.log 4) ≤ H v) :
    let rP := Real.log (P : ℝ)
    (1 / (mertensD (P : ℝ) * Real.log 4)) *
      (∑ p ∈ (Icc P ⌊Real.sqrt ((P : ℝ) ^ s)⌋₊).filter Nat.Prime,
        ((1 : ℝ) / (p : ℝ)) * windowU p ((P : ℝ) ^ s / (p : ℝ))) ≤
    T.eta0 * ((ArithmeticFunction.vonMangoldt P * (H (s - 1) / (rP * (P : ℝ)))) +
      ∑ n ∈ Ioc P ⌊(P : ℝ) ^ (s / 2)⌋₊,
        ArithmeticFunction.vonMangoldt n *
          ((H ((s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP)) /
            (Real.log (n : ℝ) / rP) ^ 2) / (rP * (n : ℝ)))) := by
  intro rP
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hP1 : (1 : ℝ) < (P : ℝ) := by exact_mod_cast (show 1 < P by omega)
  have hrP_pos : 0 < rP := lt_of_lt_of_le T.r0_pos hrP
  have hsqrt_eq : Real.sqrt ((P : ℝ) ^ s) = (P : ℝ) ^ (s / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hP_pos.le]; congr 1; ring
  have hfl_ge : P ≤ ⌊(P : ℝ) ^ (s / 2)⌋₊ := by
    refine (Nat.le_floor_iff (Real.rpow_pos_of_pos hP_pos _).le).mpr ?_
    conv_lhs => rw [← Real.rpow_one (P : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hP1.le (by linarith)
  rw [hsqrt_eq, one_div_mul_eq_div, sum_div]
  let Φ (n : ℕ) : ℝ :=
    (H ((s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP)) /
      (Real.log (n : ℝ) / rP) ^ 2) / (rP * (n : ℝ))
  have hΦ_P : Φ P = H (s - 1) / (rP * (P : ℝ)) := by
    dsimp only [Φ]; rw [div_self hrP_pos.ne']; norm_num
  have hsplit : ∑ n ∈ Icc P ⌊(P : ℝ) ^ (s / 2)⌋₊,
      T.eta0 * (ArithmeticFunction.vonMangoldt n * Φ n) =
      T.eta0 * (ArithmeticFunction.vonMangoldt P * (H (s - 1) / (rP * (P : ℝ))) +
        ∑ n ∈ Ioc P ⌊(P : ℝ) ^ (s / 2)⌋₊, ArithmeticFunction.vonMangoldt n * Φ n) := by
    rw [← mul_sum, show Icc P ⌊(P : ℝ) ^ (s / 2)⌋₊ = insert P (Ioc P ⌊(P : ℝ) ^ (s / 2)⌋₊) by
      ext n; simp only [mem_Icc, mem_insert, mem_Ioc]; omega,
      sum_insert (by simp), hΦ_P]
  rw [← hsplit, sum_filter]
  refine sum_le_sum fun n hn ↦ ?_
  obtain ⟨hPn, hns⟩ := mem_Icc.mp hn
  have hn_ge : (P : ℝ) ≤ (n : ℝ) := by exact_mod_cast hPn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hP_pos hn_ge
  have hns_r : (n : ℝ) ≤ (P : ℝ) ^ (s / 2) :=
    (Nat.le_floor_iff (Real.rpow_pos_of_pos hP_pos _).le).mp hns
  set u : ℝ := Real.log (n : ℝ) / rP
  have hu1 : 1 ≤ u := (one_le_div hrP_pos).mpr (Real.log_le_log hP_pos hn_ge)
  have hu2 : u ≤ s / 2 := by
    rw [div_le_iff₀ hrP_pos, ← Real.log_rpow hP_pos (s / 2)]
    exact Real.log_le_log hn_pos hns_r
  have hu_pos : 0 < u := lt_of_lt_of_le one_pos hu1
  set v : ℝ := (s - u) / u
  have hv_mem : v ∈ Set.Icc 1 (s - 1) := by
    have hv_eq : v = s / u - 1 := by dsimp only [v]; field_simp
    rw [hv_eq]
    refine ⟨?_, ?_⟩
    · have : s / (s / 2) ≤ s / u := div_le_div_of_nonneg_left (by linarith) hu_pos hu2
      have hs2 : s / (s / 2) = 2 := by field_simp
      linarith
    · have : s / u ≤ s / 1 := div_le_div_of_nonneg_left (by linarith) one_pos hu1
      linarith
  split_ifs with hpr
  · have hxp : (P : ℝ) ^ s / (n : ℝ) = (n : ℝ) ^ v := by
      have hln : Real.log (n : ℝ) = u * rP := by dsimp only [u]; rw [div_mul_cancel₀ _ hrP_pos.ne']
      rw [Real.rpow_def_of_pos hP_pos, Real.rpow_def_of_pos hn_pos, ← Real.exp_log hn_pos]
      conv_lhs => rw [← Real.exp_sub]
      congr 1; rw [Real.log_exp, hln]; dsimp only [v, rP]; field_simp
    have hD_rat : mertensD (n : ℝ) / mertensD (P : ℝ) ≤ T.eta0 / u := by
      have := T.mertensD_div_le hP_pos hrP hn_ge
      have hru : rP / Real.log (n : ℝ) = 1 / u := by dsimp only [u]; rw [one_div_div]
      rw [hru] at this; simpa only [mul_one_div] using this
    have hU_bd := hH_bd n hpr hPn v hv_mem
    have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hDn : 0 < mertensD (n : ℝ) := mertensD_pos (n : ℝ)
    have hDP : 0 < mertensD (P : ℝ) := mertensD_pos (P : ℝ)
    have hrew : (1 / (n : ℝ) * windowU n ((P : ℝ) ^ s / (n : ℝ))) /
        (mertensD (P : ℝ) * Real.log 4) =
        (1 / (n : ℝ)) * (mertensD (n : ℝ) / mertensD (P : ℝ)) *
          (windowU n ((n : ℝ) ^ v) / (mertensD (n : ℝ) * Real.log 4)) := by
      rw [hxp]; field_simp
    rw [hrew, ArithmeticFunction.vonMangoldt_apply_prime hpr]
    calc
      (1 / (n : ℝ)) * (mertensD (n : ℝ) / mertensD (P : ℝ)) *
          (windowU n ((n : ℝ) ^ v) / (mertensD (n : ℝ) * Real.log 4))
        ≤ (1 / (n : ℝ)) * (T.eta0 / u) * H v :=
          mul_le_mul (mul_le_mul_of_nonneg_left hD_rat (by positivity)) hU_bd
            (div_nonneg (windowU_nonneg _ _) (by positivity))
            (mul_nonneg (by positivity) (div_nonneg T.eta0_pos.le (by linarith)))
      _ = T.eta0 * (Real.log (n : ℝ) * Φ n) := by
          have hln : Real.log (n : ℝ) = u * rP := by
            dsimp only [u]; rw [div_mul_cancel₀ _ hrP_pos.ne']
          dsimp only [Φ]; change _ = T.eta0 * (Real.log (n : ℝ) * ((H v / u ^ 2) / (rP * n)))
          rw [hln]; field_simp
  · exact mul_nonneg T.eta0_pos.le (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (div_nonneg (div_nonneg (hH_nn v hv_mem) (sq_nonneg u)) (by positivity)))

namespace BuchstabTier

/-- **Lemma 6.2(1) & Proposition 6.3 on `[2, 3)`**: `U_P^{(4)}(P^s) / (D(P) log 4) ≤ T.F2 s`. -/
lemma windowU_le_F2 (T : BuchstabTier) {P : ℕ} (hP : 2 ≤ P)
    (hrP : T.r0 ≤ Real.log (P : ℝ)) {s : ℝ} (hs2 : 2 ≤ s) (hs3 : s < 3) :
    windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤ T.F2 s := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hP1 : (1 : ℝ) < (P : ℝ) := by exact_mod_cast (show 1 < P by omega)
  have hPm : T.Pmin ≤ (P : ℝ) := T.le_of_r0_le_log hP_pos hrP
  set rP := Real.log (P : ℝ)
  have hrP_pos : 0 < rP := lt_of_lt_of_le T.r0_pos hrP
  have hPx : (P : ℝ) ≤ (P : ℝ) ^ s := by
    conv_lhs => rw [← Real.rpow_one (P : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hP1.le (by linarith)
  have hdiv_split (a b c : ℝ) : (a + b) / c = (1 / c) * a + (1 / c) * b := by ring
  rw [windowU_lpf_decomp hP hPx, hdiv_split]
  refine add_le_add (T.prime_window_le_f1 hP hrP (by linarith)) ?_
  have hH_nn : ∀ v ∈ Set.Icc 1 (s - 1), 0 ≤ T.H1 v := fun v hv ↦ by
    unfold H1; split_ifs with h
    · exact T.cM_pos.le
    · push Not at h; exact (T.H1Hi_pos (by linarith)).le
  have hH_bd : ∀ (p : ℕ), p.Prime → P ≤ p → ∀ v ∈ Set.Icc 1 (s - 1),
      windowU p ((p : ℝ) ^ v) / (mertensD (p : ℝ) * Real.log 4) ≤ T.H1 v :=
    fun p hpr hPp v hv ↦ T.windowU_le_H1 hpr.two_le
      (hrP.trans (Real.log_le_log hP_pos (by exact_mod_cast hPp))) hv.1 (by linarith [hv.2])
  refine (composite_le_vonMangoldt_sum T hP hrP hs2 hH_nn hH_bd).trans
    (mul_le_mul_of_nonneg_left ?_ T.eta0_pos.le)
  have hδ_mono : T.delta / rP ≤ T.delta / T.r0 :=
    div_le_div_of_nonneg_left T.delta_pos.le T.r0_pos hrP
  obtain ⟨ρ, hρ, hsp⟩ := vonMangoldt_single_point T hP hrP
  let rPsi (t : ℝ) : ℝ := psiFn t - ((T.alo + T.ahi) / 2) * t
  have hrP_abs : |rPsi (P : ℝ) / (rP * (P : ℝ))| ≤ T.delta / rP := by
    rw [abs_div, abs_of_pos (mul_pos hrP_pos hP_pos), div_le_iff₀ (mul_pos hrP_pos hP_pos)]
    calc |rPsi (P : ℝ)| ≤ T.delta * (P : ℝ) := T.rPsi_abs_le (by linarith [T.Pmin_ge])
      _ = T.delta / rP * (rP * (P : ℝ)) := by field_simp
  have hρ_le : |ρ / rP| ≤ T.delta / rP := by
    rw [abs_div, abs_of_pos hrP_pos]; exact div_le_div_of_nonneg_right hρ hrP_pos.le
  rcases eq_or_lt_of_le hs2 with rfl | hs2_lt
  · -- `s = 2`: `Ioc P ⌊P⌋₊` is empty, single point gives `≤ 2 * δ * cM / r₀`
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Nat.floor_natCast, Ioc_self, sum_empty,
      add_zero, show (2 : ℝ) - 1 = 1 by norm_num, H1, if_pos (by linarith [T.sig0_pos]),
      mul_div_left_comm, hsp]
    have h1 : T.cM * (rPsi (P : ℝ) / (rP * (P : ℝ)) - ρ / rP) ≤ T.cM * (2 * (T.delta / rP)) :=
      mul_le_mul_of_nonneg_left
        (by linarith [(abs_le.mp hrP_abs).2, (abs_le.mp hρ_le).1]) T.cM_pos.le
    have h2 : 0 ≤ T.ahi * (T.I1 ((2 : ℝ) - 1) / 2) :=
      mul_nonneg T.ahi_pos.le (div_nonneg (T.I1_nonneg (by norm_num)) (by norm_num))
    have h3 : T.cM * (2 * (T.delta / rP)) ≤ 2 * T.delta * T.cM / T.r0 := by
      calc T.cM * (2 * (T.delta / rP)) = (2 * T.cM) * (T.delta / rP) := by ring
        _ ≤ (2 * T.cM) * (T.delta / T.r0) :=
            mul_le_mul_of_nonneg_left hδ_mono (by linarith [T.cM_pos])
        _ = 2 * T.delta * T.cM / T.r0 := by ring
    linarith
  · -- `2 < s < 3`: apply `cheb_abel_H1_range` with `w = s - 1 ∈ (1, 2)`, `ua = 1`
    obtain ⟨qL, hqL0, hqL_eq, hrange⟩ :=
      cheb_abel_H1_range T hP hrP hs2_lt (by linarith) (by linarith) le_rfl
    have hua1 : s / (1 + (s - 1)) = 1 := by
      rw [show 1 + (s - 1) = s by ring]; exact div_self (by linarith)
    simp only [hua1, Real.rpow_one, Nat.floor_natCast, one_pow, div_one] at hqL_eq hrange
    subst hqL_eq
    have hpt : ArithmeticFunction.vonMangoldt P * (T.H1 (s - 1) / (rP * (P : ℝ))) -
        (rPsi (P : ℝ) / (rP * (P : ℝ))) * T.H1 (s - 1) ≤ (T.delta / rP) * T.H1 (s - 1) := by
      rw [mul_div_left_comm, hsp]
      have hring : T.H1 (s - 1) * (rPsi (P : ℝ) / (rP * (P : ℝ)) - ρ / rP) -
          (rPsi (P : ℝ) / (rP * (P : ℝ))) * T.H1 (s - 1) = (-(ρ / rP)) * T.H1 (s - 1) := by ring
      rw [hring]
      exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hρ_le).1]) hqL0
    have hvar : (T.delta / rP) * (2 * T.cM) ≤ 2 * T.delta * T.cM / T.r0 := by
      calc (T.delta / rP) * (2 * T.cM) ≤ (T.delta / T.r0) * (2 * T.cM) :=
            mul_le_mul_of_nonneg_right hδ_mono (by linarith [T.cM_pos])
        _ = 2 * T.delta * T.cM / T.r0 := by ring
    linarith

/-- **Lemma 6.2(2) & Proposition 6.3 on `[k, k + 1)`** (`k ≥ 3`): given nondecreasing step upper
bounds `0 ≤ bar 2 ≤ ⋯ ≤ bar (k - 1)` on `[2, 3), …, [k - 1, k)`, bounds
`U_P^{(4)}(P^s) / (D(P) log 4) ≤ T.Fk k (∑_{m ∈ Ico 2 (k - 1)} bar m) (bar (k - 1)) s`. -/
lemma windowU_le_Fk (T : BuchstabTier) {k : ℕ} (hk : 3 ≤ k) (bar : ℕ → ℝ)
    (hbar0 : 0 ≤ bar 2) (hbar_mono : ∀ m ∈ Ico 2 (k - 1), bar m ≤ bar (m + 1))
    (hbar_bd : ∀ m ∈ Ico 2 k, ∀ (p : ℕ), p.Prime → T.r0 ≤ Real.log (p : ℝ) →
      ∀ v : ℝ, (m : ℝ) ≤ v → v < ((m + 1 : ℕ) : ℝ) →
        windowU p ((p : ℝ) ^ v) / (mertensD (p : ℝ) * Real.log 4) ≤ bar m)
    {P : ℕ} (hP : 2 ≤ P) (hrP : T.r0 ≤ Real.log (P : ℝ)) {s : ℝ}
    (hsk : (k : ℝ) ≤ s) (hsk1 : s < ((k + 1 : ℕ) : ℝ)) :
    windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤
      T.Fk k (∑ m ∈ Ico 2 (k - 1), bar m) (bar (k - 1)) s := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hP1 : (1 : ℝ) < (P : ℝ) := by exact_mod_cast (show 1 < P by omega)
  have hPm : T.Pmin ≤ (P : ℝ) := T.le_of_r0_le_log hP_pos hrP
  set rP := Real.log (P : ℝ)
  have hrP_pos : 0 < rP := lt_of_lt_of_le T.r0_pos hrP
  have hs3 : (3 : ℝ) ≤ s := (show (3 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk).trans hsk
  have hbar_nn : ∀ m ∈ Ico 2 k, 0 ≤ bar m := by
    have hstep : ∀ d, 2 + d < k → 0 ≤ bar (2 + d) := by
      intro d; induction d with
      | zero => intro _; exact hbar0
      | succ d ih =>
        intro hd
        exact (ih (by omega)).trans (hbar_mono (2 + d) (mem_Ico.mpr ⟨by omega, by omega⟩))
    intro m hm
    obtain ⟨hm2, hmk⟩ := mem_Ico.mp hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm2
    exact hstep d hmk
  have hPx : (P : ℝ) ≤ (P : ℝ) ^ s := by
    conv_lhs => rw [← Real.rpow_one (P : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hP1.le (by linarith)
  have hdiv_split (a b c : ℝ) : (a + b) / c = (1 / c) * a + (1 / c) * b := by ring
  rw [windowU_lpf_decomp hP hPx, hdiv_split]
  unfold Fk
  refine add_le_add (T.prime_window_le_f1 hP hrP (by linarith)) ?_
  -- Define right-continuous piecewise envelope `H` on `[1, s - 1]`
  let H (v : ℝ) : ℝ := if v < 2 then T.H1 v else bar ⌊v⌋₊
  have hfl_mem : ∀ {v : ℝ}, 2 ≤ v → v ≤ s - 1 → ⌊v⌋₊ ∈ Ico 2 k := fun {v} hv2 hvs ↦ by
    refine mem_Ico.mpr ⟨(Nat.le_floor_iff (by linarith)).mpr (by norm_num; exact hv2), ?_⟩
    have hlt : v < (k : ℝ) := by push_cast at hsk1; linarith
    exact (Nat.floor_lt (by linarith)).mpr hlt
  have hH_nn : ∀ v ∈ Set.Icc 1 (s - 1), 0 ≤ H v := fun v hv ↦ by
    dsimp only [H]; split_ifs with h
    · unfold H1; split_ifs with h1
      · exact T.cM_pos.le
      · push Not at h1; exact (T.H1Hi_pos (by linarith)).le
    · push Not at h; exact hbar_nn _ (hfl_mem h hv.2)
  have hH_bd : ∀ (p : ℕ), p.Prime → P ≤ p → ∀ v ∈ Set.Icc 1 (s - 1),
      windowU p ((p : ℝ) ^ v) / (mertensD (p : ℝ) * Real.log 4) ≤ H v := by
    intro p hpr hPp v hv
    have hrp : T.r0 ≤ Real.log (p : ℝ) :=
      hrP.trans (Real.log_le_log hP_pos (by exact_mod_cast hPp))
    dsimp only [H]; split_ifs with h
    · exact T.windowU_le_H1 hpr.two_le hrp hv.1 h
    · push Not at h
      exact hbar_bd ⌊v⌋₊ (hfl_mem h hv.2) p hpr hrp v
        (Nat.floor_le (by linarith)) (by push_cast; exact Nat.lt_floor_add_one v)
  refine (composite_le_vonMangoldt_sum T hP hrP (by linarith) hH_nn hH_bd).trans
    (mul_le_mul_of_nonneg_left ?_ T.eta0_pos.le)
  let rPsi (t : ℝ) : ℝ := psiFn t - ((T.alo + T.ahi) / 2) * t
  have hr_bd : ∀ u : ℝ, 1 ≤ u → |rPsi ((P : ℝ) ^ u) / (rP * (P : ℝ) ^ u)| ≤ T.delta / rP := by
    intro u hu
    have hge : (P : ℝ) ≤ (P : ℝ) ^ u := by
      conv_lhs => rw [← Real.rpow_one (P : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hP1.le hu
    have hpos : 0 < (P : ℝ) ^ u := lt_of_lt_of_le hP_pos hge
    rw [abs_div, abs_of_pos (mul_pos hrP_pos hpos), div_le_iff₀ (mul_pos hrP_pos hpos)]
    calc |rPsi ((P : ℝ) ^ u)| ≤ T.delta * (P : ℝ) ^ u := T.rPsi_abs_le (by linarith [T.Pmin_ge])
      _ = T.delta / rP * (rP * (P : ℝ) ^ u) := by field_simp
  -- Split `Ioc P ⌊P^{s/2}⌋₊` at `⌊P^{s/3}⌋₊`
  have hfl_s3 : P ≤ ⌊(P : ℝ) ^ (s / 3)⌋₊ ∧ ⌊(P : ℝ) ^ (s / 3)⌋₊ ≤ ⌊(P : ℝ) ^ (s / 2)⌋₊ := by
    refine ⟨(Nat.le_floor_iff (Real.rpow_pos_of_pos hP_pos _).le).mpr ?_,
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hP1.le (by linarith))⟩
    conv_lhs => rw [← Real.rpow_one (P : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hP1.le (by linarith)
  rw [← Ioc_union_Ioc_eq_Ioc hfl_s3.1 hfl_s3.2, sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  -- (A) Right part `Ioc ⌊P^{s/3}⌋₊ ⌊P^{s/2}⌋₊` (`v ∈ [1, 2)`): `≤ (ahi/s) * I1 2 + 2*(δ/rP)*cM`
  have hright_bd : ∑ n ∈ Ioc ⌊(P : ℝ) ^ (s / 3)⌋₊ ⌊(P : ℝ) ^ (s / 2)⌋₊,
        ArithmeticFunction.vonMangoldt n *
          ((H ((s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP)) /
            (Real.log (n : ℝ) / rP) ^ 2) / (rP * (n : ℝ))) ≤
      (T.ahi / s) * T.I1 2 + (T.delta / rP) * (2 * T.cM) := by
    have hcongr : ∑ n ∈ Ioc ⌊(P : ℝ) ^ (s / 3)⌋₊ ⌊(P : ℝ) ^ (s / 2)⌋₊,
          ArithmeticFunction.vonMangoldt n *
            ((H ((s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP)) /
              (Real.log (n : ℝ) / rP) ^ 2) / (rP * (n : ℝ))) =
        ∑ n ∈ Ioc ⌊(P : ℝ) ^ (s / (1 + 2))⌋₊ ⌊(P : ℝ) ^ (s / 2)⌋₊,
          ArithmeticFunction.vonMangoldt n *
            ((T.H1 ((s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP)) /
              (Real.log (n : ℝ) / rP) ^ 2) / (rP * (n : ℝ))) := by
      rw [show (1 : ℝ) + 2 = 3 by norm_num]
      refine sum_congr rfl fun n hn ↦ ?_
      have hgt := lt_of_lt_of_le (Nat.lt_floor_add_one ((P : ℝ) ^ (s / 3)))
        (show ((⌊(P : ℝ) ^ (s / 3)⌋₊ : ℝ) + 1) ≤ (n : ℝ) by
          exact_mod_cast Nat.succ_le_of_lt (mem_Ioc.mp hn).1)
      have hu_gt : s / 3 < Real.log (n : ℝ) / rP := by
        rw [lt_div_iff₀ hrP_pos, ← Real.log_rpow hP_pos (s / 3)]
        exact Real.log_lt_log (Real.rpow_pos_of_pos hP_pos _) hgt
      have hu_pos : 0 < Real.log (n : ℝ) / rP := by linarith
      have hv_lt2 : (s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP) < 2 := by
        rw [div_lt_iff₀ hu_pos]; linarith
      dsimp only [H]; rw [if_pos hv_lt2]
    rw [hcongr]
    obtain ⟨qL, hqL0, _, hrange⟩ :=
      cheb_abel_H1_range T hP hrP (by linarith : 2 < s) one_lt_two le_rfl
        (by linarith : (2 : ℝ) ≤ s - 1)
    rw [show (1 : ℝ) + 2 = 3 by norm_num] at hrange
    have hr_qL : -(rPsi ((P : ℝ) ^ (s / 3)) / (rP * (P : ℝ) ^ (s / 3))) * qL ≤
        (T.delta / rP) * qL :=
      mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (hr_bd (s / 3) (by linarith))) hqL0
    have hcM_le : T.cM / (s / 3) ^ 2 ≤ T.cM :=
      div_le_self T.cM_pos.le (by nlinarith)
    have hδ_nn : 0 ≤ T.delta / rP := div_nonneg T.delta_pos.le hrP_pos.le
    have h1 : T.ahi * (T.I1 2 / s) = (T.ahi / s) * T.I1 2 := by ring
    nlinarith
  -- (B) Step-sum helper: on each `Ioc ⌊P^{ua}⌋₊ ⌊P^{s/(m+1)}⌋₊` (`s/(m+2) ≤ ua ≤ s/(m+1)`),
  -- `H(v) = bar m` identically (since `m ≤ v < m + 1`).
  have hstep_piece : ∀ (m : ℕ), m ∈ Ico 2 k → ∀ (ua : ℝ),
      1 ≤ ua → s / ((m + 2 : ℕ) : ℝ) ≤ ua → ua ≤ s / ((m + 1 : ℕ) : ℝ) →
      ∑ n ∈ Ioc ⌊(P : ℝ) ^ ua⌋₊ ⌊(P : ℝ) ^ (s / ((m + 1 : ℕ) : ℝ))⌋₊,
        ArithmeticFunction.vonMangoldt n *
          ((H ((s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP)) /
            (Real.log (n : ℝ) / rP) ^ 2) / (rP * (n : ℝ))) ≤
      T.ahi * (bar m * (1 / ua - ((m + 1 : ℕ) : ℝ) / s)) +
        (rPsi ((P : ℝ) ^ (s / ((m + 1 : ℕ) : ℝ))) /
          (rP * (P : ℝ) ^ (s / ((m + 1 : ℕ) : ℝ)))) *
          (bar m / (s / ((m + 1 : ℕ) : ℝ)) ^ 2) -
        (rPsi ((P : ℝ) ^ ua) / (rP * (P : ℝ) ^ ua)) * (bar m / ua ^ 2) +
        (T.delta / rP) * (bar m / ua ^ 2 - bar m / (s / ((m + 1 : ℕ) : ℝ)) ^ 2) := by
    intro m hm ua hua1 hua_lo hua_hi
    set ub := s / ((m + 1 : ℕ) : ℝ)
    have hcongr : ∑ n ∈ Ioc ⌊(P : ℝ) ^ ua⌋₊ ⌊(P : ℝ) ^ ub⌋₊,
          ArithmeticFunction.vonMangoldt n *
            ((H ((s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP)) /
              (Real.log (n : ℝ) / rP) ^ 2) / (rP * (n : ℝ))) =
        ∑ n ∈ Ioc ⌊(P : ℝ) ^ ua⌋₊ ⌊(P : ℝ) ^ ub⌋₊,
          ArithmeticFunction.vonMangoldt n *
            ((bar m / (Real.log (n : ℝ) / rP) ^ 2) / (rP * (n : ℝ))) := by
      refine sum_congr rfl fun n hn ↦ ?_
      obtain ⟨hgt0, hle0⟩ := mem_Ioc.mp hn
      have hgt := lt_of_lt_of_le (Nat.lt_floor_add_one ((P : ℝ) ^ ua))
        (show ((⌊(P : ℝ) ^ ua⌋₊ : ℝ) + 1) ≤ (n : ℝ) by exact_mod_cast Nat.succ_le_of_lt hgt0)
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (Real.rpow_pos_of_pos hP_pos ua) hgt
      have hle_b : (n : ℝ) ≤ (P : ℝ) ^ ub :=
        (Nat.le_floor_iff (Real.rpow_pos_of_pos hP_pos ub).le).mp hle0
      set u := Real.log (n : ℝ) / rP
      have hu_gt : ua < u := by
        rw [lt_div_iff₀ hrP_pos, ← Real.log_rpow hP_pos ua]
        exact Real.log_lt_log (Real.rpow_pos_of_pos hP_pos ua) hgt
      have hu_le : u ≤ ub := by
        rw [div_le_iff₀ hrP_pos, ← Real.log_rpow hP_pos ub]
        exact Real.log_le_log hn_pos hle_b
      have hu_pos : 0 < u := by linarith
      set v := (s - u) / u
      have hv_ge : (m : ℝ) ≤ v := by
        rw [le_div_iff₀ hu_pos]
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have : u * ((m + 1 : ℕ) : ℝ) ≤ s := by
          have := mul_le_mul_of_nonneg_right hu_le hm1_pos.le
          rwa [div_mul_cancel₀ _ hm1_pos.ne'] at this
        push_cast at this; linarith
      have hv_lt : v < (m : ℝ) + 1 := by
        rw [div_lt_iff₀ hu_pos]
        have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        have : s < u * ((m + 2 : ℕ) : ℝ) := by
          have := mul_lt_mul_of_pos_right (lt_of_le_of_lt hua_lo hu_gt) hm2_pos
          rwa [div_mul_cancel₀ _ hm2_pos.ne'] at this
        push_cast at this; linarith
      have hv2 : ¬ v < 2 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_Ico.mp hm).1
        linarith
      have hfl_v : ⌊v⌋₊ = m := (Nat.floor_eq_iff (by linarith)).mpr ⟨hv_ge, hv_lt⟩
      dsimp only [H]; rw [if_neg hv2, hfl_v]
    rw [hcongr]
    have h0 := cheb_abel_const_piece T hP hrP hua1 hua_hi (hbar_nn m hm)
    have hub_inv : 1 / ub = ((m + 1 : ℕ) : ℝ) / s := by dsimp only [ub]; rw [one_div_div]
    rwa [hub_inv] at h0
  -- Inductively accumulate full unit blocks `m = 2, …, 2 + d - 1` (`d ≤ k - 3`)
  have hblocks : ∀ d : ℕ, d ≤ k - 3 →
      let r := 2 + d
      let ur := s / ((r + 1 : ℕ) : ℝ)
      ∑ n ∈ Ioc ⌊(P : ℝ) ^ ur⌋₊ ⌊(P : ℝ) ^ (s / 3)⌋₊,
        ArithmeticFunction.vonMangoldt n *
          ((H ((s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP)) /
            (Real.log (n : ℝ) / rP) ^ 2) / (rP * (n : ℝ))) ≤
      (T.ahi / s) * (∑ m ∈ Ico 2 r, bar m) +
        (if d = 0 then 0
         else -(rPsi ((P : ℝ) ^ ur) / (rP * (P : ℝ) ^ ur)) * (bar (r - 1) / ur ^ 2) +
           (T.delta / rP) * (bar (r - 1) / ur ^ 2)) := by
    intro d; induction d with
    | zero =>
      intro _; simp
    | succ d ih =>
      intro hd
      have hd' : d ≤ k - 3 := by omega
      have hprev := ih hd'
      set r := 2 + d
      set ur := s / ((r + 1 : ℕ) : ℝ)
      set ur1 := s / ((r + 1 + 1 : ℕ) : ℝ)
      have hur1_ge1 : 1 ≤ ur1 := (one_le_div (by positivity)).mpr
        ((show ((r + 1 + 1 : ℕ) : ℝ) ≤ (k : ℝ) by exact_mod_cast (by omega)).trans hsk)
      have hur1_le : ur1 ≤ ur :=
        div_le_div_of_nonneg_left (by linarith) (by positivity)
          (by exact_mod_cast (show r + 1 ≤ r + 1 + 1 by omega))
      have hfl1 : ⌊(P : ℝ) ^ ur1⌋₊ ≤ ⌊(P : ℝ) ^ ur⌋₊ :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hP1.le hur1_le)
      have hfl2 : ⌊(P : ℝ) ^ ur⌋₊ ≤ ⌊(P : ℝ) ^ (s / 3)⌋₊ :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hP1.le
          (div_le_div_of_nonneg_left (by linarith) (by norm_num)
            (by exact_mod_cast (show 3 ≤ r + 1 by omega))))
      change ∑ n ∈ Ioc ⌊(P : ℝ) ^ ur1⌋₊ ⌊(P : ℝ) ^ (s / 3)⌋₊, _ ≤ _
      rw [← Ioc_union_Ioc_eq_Ioc hfl1 hfl2, sum_union (Ioc_disjoint_Ioc_of_le le_rfl),
        show 2 + (d + 1) = r + 1 by omega, Finset.sum_Ico_succ_top (by omega),
        if_neg (Nat.succ_ne_zero d), show r + 1 - 1 = r by omega]
      have hsp := hstep_piece r (mem_Ico.mpr ⟨by omega, by omega⟩) ur1 hur1_ge1 le_rfl hur1_le
      have hmain_r : T.ahi * (bar r * (1 / ur1 - ((r + 1 : ℕ) : ℝ) / s)) =
          (T.ahi / s) * bar r := by
        have hur1_inv : 1 / ur1 = ((r + 1 + 1 : ℕ) : ℝ) / s := by dsimp only [ur1]; rw [one_div_div]
        rw [hur1_inv]; push_cast; field_simp; ring
      rw [hmain_r] at hsp
      cases d with
      | zero =>
        change _ ≤ (T.ahi / s) * ∑ m ∈ Ico 2 r, bar m + 0 at hprev
        rw [add_zero] at hprev
        have hrb : (rPsi ((P : ℝ) ^ ur) / (rP * (P : ℝ) ^ ur)) * (bar r / ur ^ 2) ≤
            (T.delta / rP) * (bar r / ur ^ 2) :=
          mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans (hr_bd ur (hur1_ge1.trans hur1_le)))
            (div_nonneg (hbar_nn r (mem_Ico.mpr ⟨by omega, by omega⟩)) (sq_nonneg _))
        rw [mul_add]; dsimp only [ur, ur1] at hsp hrb hprev ⊢; linarith
      | succ d0 =>
        simp only [if_neg (Nat.succ_ne_zero d0)] at hprev
        have hbm : bar (r - 1) ≤ bar r := by
          have := hbar_mono (r - 1) (mem_Ico.mpr ⟨by omega, by omega⟩)
          rwa [show r - 1 + 1 = r by omega] at this
        have hjoin : (rPsi ((P : ℝ) ^ ur) / (rP * (P : ℝ) ^ ur)) *
            (bar r / ur ^ 2 - bar (r - 1) / ur ^ 2) ≤
            (T.delta / rP) * (bar r / ur ^ 2 - bar (r - 1) / ur ^ 2) :=
          mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans (hr_bd ur (hur1_ge1.trans hur1_le)))
            (by rw [← sub_div]; exact div_nonneg (by linarith) (sq_nonneg _))
        rw [mul_add]; linarith
  -- Apply `hblocks (k - 3)` and add the final partial block `[1, s / k]` + point `n = P`
  have hblk := hblocks (k - 3) le_rfl
  dsimp only at hblk
  have hrk : 2 + (k - 3) = k - 1 := by omega
  have hrk1 : 2 + (k - 3) + 1 = k := by omega
  rw [hrk1, hrk] at hblk
  set uk := s / (k : ℝ)
  have huk_ge1 : 1 ≤ uk := (one_le_div (by positivity)).mpr hsk
  have hfl_uk : P ≤ ⌊(P : ℝ) ^ uk⌋₊ ∧ ⌊(P : ℝ) ^ uk⌋₊ ≤ ⌊(P : ℝ) ^ (s / 3)⌋₊ := by
    refine ⟨(Nat.le_floor_iff (Real.rpow_pos_of_pos hP_pos _).le).mpr ?_,
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hP1.le
        (div_le_div_of_nonneg_left (by linarith) (by norm_num) (by exact_mod_cast hk)))⟩
    conv_lhs => rw [← Real.rpow_one (P : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hP1.le huk_ge1
  rw [← Ioc_union_Ioc_eq_Ioc hfl_uk.1 hfl_uk.2, sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  have htail_piece : ∑ n ∈ Ioc P ⌊(P : ℝ) ^ uk⌋₊,
        ArithmeticFunction.vonMangoldt n *
          ((H ((s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP)) /
            (Real.log (n : ℝ) / rP) ^ 2) / (rP * (n : ℝ))) ≤
      (T.ahi / s) * (bar (k - 1) * (s - (k : ℝ))) +
        (rPsi ((P : ℝ) ^ uk) / (rP * (P : ℝ) ^ uk)) * (bar (k - 1) / uk ^ 2) -
        (rPsi (P : ℝ) / (rP * (P : ℝ))) * bar (k - 1) +
        (T.delta / rP) * (bar (k - 1) - bar (k - 1) / uk ^ 2) := by
    have h0 := hstep_piece (k - 1) (mem_Ico.mpr ⟨by omega, by omega⟩) 1 le_rfl
      (by rw [show k - 1 + 2 = k + 1 by omega]; exact (div_le_one (by positivity)).mpr hsk1.le)
      (by rw [show k - 1 + 1 = k by omega]; exact huk_ge1)
    simp only [show k - 1 + 1 = k by omega, Real.rpow_one, Nat.floor_natCast, one_pow,
      div_one] at h0
    have hmain : T.ahi * (bar (k - 1) * (1 - (k : ℝ) / s)) =
        (T.ahi / s) * (bar (k - 1) * (s - (k : ℝ))) := by field_simp
    rwa [hmain] at h0
  obtain ⟨ρ, hρ, hsp⟩ := vonMangoldt_single_point T hP hrP
  have hH_top : H (s - 1) = bar (k - 1) := by
    dsimp only [H]; rw [if_neg (by linarith)]
    have hfl_top : ⌊s - 1⌋₊ = k - 1 := by
      refine (Nat.floor_eq_iff (by linarith)).mpr ?_
      rw [Nat.cast_sub (by omega)]; push_cast at hsk1 ⊢
      exact ⟨by linarith, by linarith⟩
    rw [hfl_top]
  rw [hH_top, mul_div_left_comm, hsp]
  have hpt_cancel : bar (k - 1) * (rPsi (P : ℝ) / (rP * (P : ℝ)) - ρ / rP) -
      (rPsi (P : ℝ) / (rP * (P : ℝ))) * bar (k - 1) ≤ (T.delta / rP) * bar (k - 1) := by
    rw [show bar (k - 1) * (rPsi (P : ℝ) / (rP * (P : ℝ)) - ρ / rP) -
      (rPsi (P : ℝ) / (rP * (P : ℝ))) * bar (k - 1) = (-(ρ / rP)) * bar (k - 1) by ring]
    refine mul_le_mul_of_nonneg_right ?_ (hbar_nn (k - 1) (mem_Ico.mpr ⟨by omega, by omega⟩))
    rw [show -(ρ / rP) = (-ρ) / rP by ring]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hρ).1]) hrP_pos.le
  have hjoin_uk :
      (rPsi ((P : ℝ) ^ uk) / (rP * (P : ℝ) ^ uk)) * (bar (k - 1) / uk ^ 2) +
        (T.delta / rP) * (bar (k - 1) - bar (k - 1) / uk ^ 2) +
        (if k - 3 = 0 then 0
         else -(rPsi ((P : ℝ) ^ uk) / (rP * (P : ℝ) ^ uk)) * (bar (k - 1 - 1) / uk ^ 2) +
           (T.delta / rP) * (bar (k - 1 - 1) / uk ^ 2)) ≤
      (T.delta / rP) * bar (k - 1) := by
    split_ifs with hk3
    · rw [add_zero]
      have := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hr_bd uk huk_ge1))
        (div_nonneg (hbar_nn (k - 1) (mem_Ico.mpr ⟨by omega, by omega⟩)) (sq_nonneg uk))
      linarith
    · have hbm : bar (k - 1 - 1) ≤ bar (k - 1) := by
        have := hbar_mono (k - 1 - 1) (mem_Ico.mpr ⟨by omega, by omega⟩)
        rwa [show k - 1 - 1 + 1 = k - 1 by omega] at this
      have := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hr_bd uk huk_ge1))
        (show 0 ≤ bar (k - 1) / uk ^ 2 - bar (k - 1 - 1) / uk ^ 2 by
          rw [← sub_div]; exact div_nonneg (by linarith) (sq_nonneg uk))
      linarith
  have hleft_tot : bar (k - 1) * (rPsi (P : ℝ) / (rP * (P : ℝ)) - ρ / rP) +
      ((∑ n ∈ Ioc P ⌊(P : ℝ) ^ uk⌋₊,
          ArithmeticFunction.vonMangoldt n *
            ((H ((s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP)) /
              (Real.log (n : ℝ) / rP) ^ 2) / (rP * (n : ℝ)))) +
       (∑ n ∈ Ioc ⌊(P : ℝ) ^ uk⌋₊ ⌊(P : ℝ) ^ (s / 3)⌋₊,
          ArithmeticFunction.vonMangoldt n *
            ((H ((s - Real.log (n : ℝ) / rP) / (Real.log (n : ℝ) / rP)) /
              (Real.log (n : ℝ) / rP) ^ 2) / (rP * (n : ℝ))))) ≤
      (T.ahi / s) * ((∑ m ∈ Ico 2 (k - 1), bar m) + bar (k - 1) * (s - (k : ℝ))) +
        (T.delta / rP) * (2 * bar (k - 1)) := by
    rw [mul_add]; linarith
  have hvar_mono : (T.delta / rP) * (2 * T.cM + 2 * bar (k - 1)) ≤
      2 * T.delta * (T.cM + bar (k - 1)) / T.r0 := by
    have h1 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left T.delta_pos.le T.r0_pos hrP)
      (show 0 ≤ 2 * T.cM + 2 * bar (k - 1) by
        linarith [T.cM_pos, hbar_nn (k - 1) (mem_Ico.mpr ⟨by omega, by omega⟩)])
    exact h1.trans_eq (by ring)
  linarith

/-! ### Rational Majorant Helpers and Proposition 6.3 (Certified Tiers `T₀` and `T₁`) -/

/-- Convenience rational parameters upper-bounding `T`'s derived constants. -/
structure RatCaps (T : BuchstabTier) (sig eta cg dp cm cv : ℝ) : Prop where
  hsig : T.sig0 ≤ sig
  hsig1 : sig < 1
  heta : T.eta0 ≤ eta
  hcg : T.cgam ≤ cg
  hdp : T.dpsi ≤ dp
  hcm : T.cM ≤ cm
  hcv : T.delta / T.r0 ≤ cv

lemma f1_le_of_caps {T : BuchstabTier} {sig eta cg dp cm cv : ℝ}
    (hc : T.RatCaps sig eta cg dp cm cv) {s : ℝ} (hs : 1 + sig < s) :
    T.f1 s ≤ cg * ((T.ahi / 2) * (1 / s + 1 / (s - sig)) + dp / (s - sig)) := by
  have hsig0 := T.sig0_pos
  have hs_gt : ¬ s ≤ 1 + T.sig0 := not_le.mpr (lt_of_le_of_lt (by linarith [hc.hsig]) hs)
  rw [f1, if_neg hs_gt]
  have hss : 0 < s - sig := by linarith
  have hs_pos : 0 < s := by linarith [hc.hsig]
  have hinv : 1 / (s - T.sig0) ≤ 1 / (s - sig) :=
    one_div_le_one_div_of_le hss (by linarith [hc.hsig])
  have hinner : (T.ahi / 2) * (1 / s + 1 / (s - T.sig0)) + T.dpsi / (s - T.sig0) ≤
      (T.ahi / 2) * (1 / s + 1 / (s - sig)) + dp / (s - sig) :=
    add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hinv) (by linarith [T.ahi_pos]))
      (div_le_div₀ (T.dpsi_pos.le.trans hc.hdp) hc.hdp hss (by linarith [hc.hsig]))
  have hinner_nn : 0 ≤ (T.ahi / 2) * (1 / s + 1 / (s - T.sig0)) + T.dpsi / (s - T.sig0) :=
    add_nonneg (mul_nonneg (half_pos T.ahi_pos).le
      (add_nonneg (by positivity) (div_nonneg zero_le_one (by linarith [hc.hsig]))))
      (div_nonneg T.dpsi_pos.le (by linarith [hc.hsig]))
  exact mul_le_mul hc.hcg hinner hinner_nn (T.cgam_pos.le.trans hc.hcg)

lemma I1_le_of_caps {T : BuchstabTier} {sig eta cg dp cm cv : ℝ}
    (hc : T.RatCaps sig eta cg dp cm cv) {w lw : ℝ} (hw1 : 1 ≤ w) (hlw : Real.log w ≤ lw) :
    T.I1 w ≤ cg * (T.ahi * (lw + sig * (1 + sig) / 2) + dp * (lw + sig)) := by
  refine (T.I1_le_log hw1).trans ?_
  have hsig0 : 0 < T.sig0 := T.sig0_pos
  have hsig_pos : 0 < sig := lt_of_lt_of_le hsig0 hc.hsig
  have hlw0 : 0 ≤ Real.log w := Real.log_nonneg hw1
  have hrem : T.sig0 * (1 + T.sig0) / 2 ≤ sig * (1 + sig) / 2 := by nlinarith [hc.hsig]
  exact mul_le_mul hc.hcg
    (add_le_add (mul_le_mul_of_nonneg_left (by linarith) T.ahi_pos.le)
      (mul_le_mul hc.hdp (by linarith [hc.hsig]) (by positivity) (T.dpsi_pos.le.trans hc.hdp)))
    (by have := T.ahi_pos; have := T.dpsi_pos; positivity) (T.cgam_pos.le.trans hc.hcg)

/-- One-line quadratic verifier for `A₀ + B₀ / s + C₀ / (s - sig) ≤ Fbar` on `[sa, sb]`. -/
private lemma rat_hyperbola_le_on_Icc {A0 B0 C0 sig Fbar sa sb s : ℝ}
    (hsa : 0 < sa) (hssig : sig < sa) (has : sa ≤ s) (hsb : s ≤ sb)
    (hquad : let a := Fbar - A0
      let b := -(Fbar - A0) * sig - B0 - C0
      let c := B0 * sig
      (a ≤ 0 ∧ 0 ≤ a * sa ^ 2 + b * sa + c ∧ 0 ≤ a * sb ^ 2 + b * sb + c) ∨
      (0 ≤ a ∧ 0 ≤ a * sa ^ 2 + b * sa + c ∧ 0 ≤ 2 * a * sa + b)) :
    A0 + B0 / s + C0 / (s - sig) ≤ Fbar := by
  have hs_pos : 0 < s := lt_of_lt_of_le hsa has
  have hss_pos : 0 < s - sig := by linarith
  set a := Fbar - A0
  set b := -(Fbar - A0) * sig - B0 - C0
  set c := B0 * sig
  have hp_nn : 0 ≤ a * s ^ 2 + b * s + c := by
    rcases hquad with ⟨ha, hpa, hpb⟩ | ⟨ha, hpa, hda⟩
    · rcases eq_or_lt_of_le (has.trans hsb) with heq | hlt
      · have : s = sa := le_antisymm (hsb.trans_eq heq.symm) has
        subst this; exact hpa
      · have hid : (sb - sa) * (a * s ^ 2 + b * s + c) =
            (sb - s) * (a * sa ^ 2 + b * sa + c) +
            (s - sa) * (a * sb ^ 2 + b * sb + c) +
            (-a) * (sb - sa) * (s - sa) * (sb - s) := by ring
        have h1 : 0 ≤ (sb - s) * (a * sa ^ 2 + b * sa + c) := mul_nonneg (by linarith) hpa
        have h2 : 0 ≤ (s - sa) * (a * sb ^ 2 + b * sb + c) := mul_nonneg (by linarith) hpb
        have h3 : 0 ≤ (-a) * (sb - sa) * (s - sa) * (sb - s) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
            (by linarith)
        have hpos : 0 < sb - sa := sub_pos.mpr hlt
        nlinarith
    · have hid : a * s ^ 2 + b * s + c =
          (a * sa ^ 2 + b * sa + c) + (2 * a * sa + b) * (s - sa) + a * (s - sa) ^ 2 := by ring
      nlinarith [sq_nonneg (s - sa)]
  have hdiff : Fbar - (A0 + B0 / s + C0 / (s - sig)) =
      (a * s ^ 2 + b * s + c) / (s * (s - sig)) := by
    dsimp only [a, b, c]; field_simp; ring
  have hnn : 0 ≤ (a * s ^ 2 + b * s + c) / (s * (s - sig)) := div_nonneg hp_nn (by positivity)
  linarith

/-- Tangent-line `F₂` majorant on `[sa, sb] ⊆ [2, 3]` at `w₀ > 0` (`log w₀ ≤ lw₀`). -/
private lemma F2_le_of_tangent {T : BuchstabTier} {sig eta cg dp cm cv F2bar sa sb w0 lw0 s : ℝ}
    (hc : T.RatCaps sig eta cg dp cm cv) (hsa : 2 ≤ sa) (has : sa ≤ s) (hsb : s ≤ sb)
    (hw0 : 0 < w0) (hlw0 : Real.log w0 ≤ lw0)
    (hquad : let K := lw0 - (1 + w0) / w0
      let A0 := eta * (T.ahi * cg * (T.ahi + dp) / w0 + cv * (2 * cm))
      let B0 := cg * T.ahi / 2 + eta * T.ahi * cg *
        (T.ahi * (K + sig * (1 + sig) / 2) + dp * (K + sig))
      let C0 := cg * (T.ahi / 2 + dp)
      let a := F2bar - A0
      let b := -(F2bar - A0) * sig - B0 - C0
      let c := B0 * sig
      (a ≤ 0 ∧ 0 ≤ a * sa ^ 2 + b * sa + c ∧ 0 ≤ a * sb ^ 2 + b * sb + c) ∨
      (0 ≤ a ∧ 0 ≤ a * sa ^ 2 + b * sa + c ∧ 0 ≤ 2 * a * sa + b)) :
    T.F2 s ≤ F2bar := by
  have hs_pos : 0 < s := by linarith
  have htan : Real.log (s - 1) ≤ lw0 + (s - 1 - w0) / w0 := by
    have h1 : Real.log ((s - 1) / w0) ≤ (s - 1) / w0 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) hw0)
    rw [Real.log_div (by linarith) hw0.ne'] at h1
    have h2 : (s - 1) / w0 - 1 = (s - 1 - w0) / w0 := by field_simp
    linarith
  have hf1 := T.f1_le_of_caps hc (s := s) (by linarith [hc.hsig1])
  have hI1 := T.I1_le_of_caps hc (w := s - 1) (by linarith) htan
  have hI1_nn : 0 ≤ T.I1 (s - 1) := T.I1_nonneg (by linarith)
  have hvar : 2 * T.delta * T.cM / T.r0 ≤ cv * (2 * cm) := by
    rw [show 2 * T.delta * T.cM / T.r0 = (T.delta / T.r0) * (2 * T.cM) by ring]
    exact mul_le_mul hc.hcv (by linarith [hc.hcm]) (by linarith [T.cM_pos])
      ((div_pos T.delta_pos T.r0_pos).le.trans hc.hcv)
  have hcomp : T.eta0 * (T.ahi * (T.I1 (s - 1) / s) + 2 * T.delta * T.cM / T.r0) ≤
      eta * (T.ahi * ((cg * (T.ahi * ((lw0 + (s - 1 - w0) / w0) + sig * (1 + sig) / 2) +
        dp * ((lw0 + (s - 1 - w0) / w0) + sig))) / s) + cv * (2 * cm)) :=
    mul_le_mul hc.heta
      (add_le_add
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hI1 hs_pos.le) T.ahi_pos.le)
        hvar)
      (add_nonneg (mul_nonneg T.ahi_pos.le (div_nonneg hI1_nn hs_pos.le))
        (div_nonneg (mul_nonneg (by linarith [T.delta_pos]) T.cM_pos.le) T.r0_pos.le))
      (T.eta0_pos.le.trans hc.heta)
  set K := lw0 - (1 + w0) / w0
  set A0 := eta * (T.ahi * cg * (T.ahi + dp) / w0 + cv * (2 * cm))
  set B0 := cg * T.ahi / 2 + eta * T.ahi * cg *
    (T.ahi * (K + sig * (1 + sig) / 2) + dp * (K + sig))
  set C0 := cg * (T.ahi / 2 + dp)
  have halg : cg * ((T.ahi / 2) * (1 / s + 1 / (s - sig)) + dp / (s - sig)) +
      eta * (T.ahi * ((cg * (T.ahi * ((lw0 + (s - 1 - w0) / w0) + sig * (1 + sig) / 2) +
        dp * ((lw0 + (s - 1 - w0) / w0) + sig))) / s) + cv * (2 * cm)) =
      A0 + B0 / s + C0 / (s - sig) := by
    have : s - sig ≠ 0 := by linarith [hc.hsig1]
    dsimp only [A0, B0, C0, K]; field_simp; ring
  have hhyp := rat_hyperbola_le_on_Icc (A0 := A0) (B0 := B0) (C0 := C0) (sig := sig)
    (Fbar := F2bar) (by linarith) (by linarith [hc.hsig1]) has hsb hquad
  unfold F2; linarith

/-- One-shot `F_k` majorant on `[k, k + 1]` (`k ≥ 3`). -/
private lemma Fk_le_of_caps {T : BuchstabTier} {sig eta cg dp cm cv : ℝ}
    (hc : T.RatCaps sig eta cg dp cm cv) {k : ℕ} (hk : 3 ≤ k)
    {csum blast Fbar s : ℝ} (hcsum : 0 ≤ csum) (hblast : 0 ≤ blast)
    (hsk : (k : ℝ) ≤ s) (hsk1 : s ≤ (k : ℝ) + 1)
    (hquad : let I12 := cg * (T.ahi * (6931472 / 10000000 + sig * (1 + sig) / 2) +
        dp * (6931472 / 10000000 + sig))
      let A0 := eta * (T.ahi * blast + cv * (2 * (cm + blast)))
      let B0 := cg * T.ahi / 2 + eta * T.ahi * (I12 + csum - (k : ℝ) * blast)
      let C0 := cg * (T.ahi / 2 + dp)
      let a := Fbar - A0
      let b := -(Fbar - A0) * sig - B0 - C0
      let c := B0 * sig
      (a ≤ 0 ∧ 0 ≤ a * (k : ℝ) ^ 2 + b * (k : ℝ) + c ∧
        0 ≤ a * ((k : ℝ) + 1) ^ 2 + b * ((k : ℝ) + 1) + c) ∨
      (0 ≤ a ∧ 0 ≤ a * (k : ℝ) ^ 2 + b * (k : ℝ) + c ∧ 0 ≤ 2 * a * (k : ℝ) + b)) :
    T.Fk k csum blast s ≤ Fbar := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs_pos : 0 < s := by linarith
  have hf1 := T.f1_le_of_caps hc (s := s) (by linarith [hc.hsig1])
  have hI12 := T.I1_le_of_caps hc (w := 2) (by norm_num)
    (by linarith [log_two_tight.2] : Real.log 2 ≤ 6931472 / 10000000)
  set I12 := cg * (T.ahi * (6931472 / 10000000 + sig * (1 + sig) / 2) +
    dp * (6931472 / 10000000 + sig))
  have hvar : 2 * T.delta * (T.cM + blast) / T.r0 ≤ cv * (2 * (cm + blast)) := by
    rw [show 2 * T.delta * (T.cM + blast) / T.r0 = (T.delta / T.r0) * (2 * (T.cM + blast)) by ring]
    exact mul_le_mul hc.hcv (by linarith [hc.hcm]) (by linarith [T.cM_pos])
      ((div_pos T.delta_pos T.r0_pos).le.trans hc.hcv)
  have hmain_nn : 0 ≤ (T.ahi / s) * (T.I1 2 + csum + blast * (s - (k : ℝ))) :=
    mul_nonneg (div_nonneg T.ahi_pos.le hs_pos.le)
      (add_nonneg (add_nonneg (T.I1_nonneg (by norm_num)) hcsum)
        (mul_nonneg hblast (by linarith)))
  have hcomp : T.eta0 * ((T.ahi / s) * (T.I1 2 + csum + blast * (s - (k : ℝ))) +
        2 * T.delta * (T.cM + blast) / T.r0) ≤
      eta * ((T.ahi / s) * (I12 + csum + blast * (s - (k : ℝ))) + cv * (2 * (cm + blast))) :=
    mul_le_mul hc.heta
      (add_le_add (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg T.ahi_pos.le hs_pos.le))
        hvar)
      (add_nonneg hmain_nn (div_nonneg (mul_nonneg (by linarith [T.delta_pos])
        (by linarith [T.cM_pos])) T.r0_pos.le))
      (T.eta0_pos.le.trans hc.heta)
  set A0 := eta * (T.ahi * blast + cv * (2 * (cm + blast)))
  set B0 := cg * T.ahi / 2 + eta * T.ahi * (I12 + csum - (k : ℝ) * blast)
  set C0 := cg * (T.ahi / 2 + dp)
  have halg : cg * ((T.ahi / 2) * (1 / s + 1 / (s - sig)) + dp / (s - sig)) +
      eta * ((T.ahi / s) * (I12 + csum + blast * (s - (k : ℝ))) + cv * (2 * (cm + blast))) =
      A0 + B0 / s + C0 / (s - sig) := by
    have : s - sig ≠ 0 := by linarith [hc.hsig1]
    dsimp only [A0, B0, C0]; field_simp; ring
  have hhyp := rat_hyperbola_le_on_Icc (A0 := A0) (B0 := B0) (C0 := C0) (sig := sig)
    (Fbar := Fbar) (by linarith) (by linarith [hc.hsig1]) hsk hsk1 hquad
  unfold Fk; linarith

end BuchstabTier

/-- Certified Buchstab Tier `T₀`: `r₀ = R₁ = log(5×10⁸)`, `Pmin = 5×10⁸`,
`[α₋, α₊] = [993/1000, 10074/10000]`, `E₃ = 16/100` (Proposition 6.3). -/
def buchstabTier0 (hDE : Cert.checkDiamondErdos = true) (hm : MertensCertBounds) :
    BuchstabTier where
  r0 := tailR1
  Pmin := (tailP1 : ℝ)
  alo := 993 / 1000
  ahi := 10074 / 10000
  E3 := 16 / 100
  hr0 := le_rfl
  hPmin := le_rfl
  hPmin_le := by
    unfold tailR1; rw [Real.exp_log (by unfold tailP1; norm_num)]
  halo := by norm_num
  halt := by norm_num
  hE3 := by norm_num
  hpsi := fun y hy ↦ (psi_tiers_of_cert hDE).2.2.1 y
    (by unfold tailP1 at hy; push_cast at hy; linarith)
  hmert := fun y hy ↦ hm.tier1 y (by unfold tailP1 at hy; push_cast at hy; linarith)
  hmert_ratio := fun y x hy hyx ↦ hm.tier1_ratio y x
    (by unfold tailP1 at hy; push_cast at hy; linarith) hyx

/-- Certified Buchstab Tier `T₁`: `r₀ = 40`, `Pmin = 4×10¹⁵`,
`[α₋, α₊] = [994/1000, 10064/10000]`, `E₃ = 12/100` (Proposition 6.3). -/
def buchstabTier1 (hDE : Cert.checkDiamondErdos = true) (hm : MertensCertBounds) :
    BuchstabTier where
  r0 := 40
  Pmin := 4000000000000000
  alo := 994 / 1000
  ahi := 10064 / 10000
  E3 := 12 / 100
  hr0 := by unfold tailR1 tailP1; push_cast; linarith [log_P1_bounds.2]
  hPmin := by unfold tailP1; norm_num
  hPmin_le := (hm.exp36_gt.trans (Real.exp_lt_exp.mpr (by norm_num))).le
  halo := by norm_num
  halt := by norm_num
  hE3 := by norm_num
  hpsi := fun y hy ↦ (psi_tiers_of_cert hDE).2.2.2 y (by linarith)
  hmert := hm.tier2
  hmert_ratio := hm.tier2_ratio

/-- Logarithmic bounds `log(4/3) ≤ 2876821/10^7`, `log(5/3) ≤ 5108257/10^7`,
`log(9/5) ≤ 5877867/10^7` (from `log_three_tight`, `log_four_bounds`, `log_five_tight`). -/
private lemma buchstab_tangent_logs :
    Real.log (4 / 3 : ℝ) ≤ 2876821 / 10000000 ∧
    Real.log (5 / 3 : ℝ) ≤ 5108257 / 10000000 ∧
    Real.log (9 / 5 : ℝ) ≤ 5877867 / 10000000 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.log_div (by norm_num) (by norm_num)]
    linarith [log_four_bounds.2, log_three_tight.1]
  · rw [Real.log_div (by norm_num) (by norm_num)]
    linarith [log_five_tight.2, log_three_tight.1]
  · rw [Real.log_div (by norm_num) (by norm_num),
      show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith [log_three_tight.2, log_five_tight.1]

/-- Simple quadratic `exp u ≤ 1 + u + u²` for `0 ≤ u ≤ 1` (case `m = 1` of `exp_le_sum_add_two`). -/
private lemma exp_le_one_add_add_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have h := exp_le_sum_add_two hu0 hu1 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    pow_zero, pow_one, div_one, zero_add] at h
  linarith

/-- **Proposition 6.3(a) (Certified 1D Buchstab bounds for Tier `T₀`)**: rational caps and exact
4-decimal step bounds `(2159/2000, 5407/5000, 2169/2000, 10873/10000)` on `[2, 3), …, [5, 6)`. -/
theorem buchstab_tier0_bounds (hDE : Cert.checkDiamondErdos = true) (hm : MertensCertBounds) :
    let T := buchstabTier0 hDE hm
    T.RatCaps (346053 / 5000000) (10080519 / 10000000) (4488553 / 2500000)
      (25969 / 2500000) (2284197 / 1250000) (899 / 2500000) ∧
    (∀ s ∈ Set.Ico (2 : ℝ) 3, T.F2 s ≤ 2159 / 2000) ∧
    (∀ (P : ℕ), 2 ≤ P → tailR1 ≤ Real.log (P : ℝ) →
      (∀ s ∈ Set.Ico (2 : ℝ) 3,
        windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤ 2159 / 2000) ∧
      (∀ s ∈ Set.Ico (3 : ℝ) 4,
        windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤ 5407 / 5000) ∧
      (∀ s ∈ Set.Ico (4 : ℝ) 5,
        windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤ 2169 / 2000) ∧
      (∀ s ∈ Set.Ico (5 : ℝ) 6,
        windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤ 10873 / 10000)) := by
  intro T
  have hR1 : (200301186 : ℝ) / 10000000 < tailR1 := by
    unfold tailR1 tailP1; push_cast; exact log_P1_bounds.1
  have hcaps : T.RatCaps (346053 / 5000000) (10080519 / 10000000) (4488553 / 2500000)
      (25969 / 2500000) (2284197 / 1250000) (899 / 2500000) := by
    have hsig : T.sig0 ≤ 346053 / 5000000 := by
      change Real.log 4 / tailR1 ≤ _; rw [div_le_iff₀ (by linarith)]
      linarith [log_four_bounds.2]
    have hu : (16 / 100 : ℝ) / tailR1 ≤ (16 / 100 : ℝ) / (200301186 / 10000000) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR1.le
    have heta : T.eta0 ≤ 10080519 / 10000000 := by
      change Real.exp ((16 / 100 : ℝ) / tailR1) ≤ _
      refine (Real.exp_le_exp.mpr hu).trans ((exp_le_one_add_add_sq (by norm_num)
        (by norm_num)).trans (by norm_num))
    have hcg : T.cgam ≤ 4488553 / 2500000 :=
      (mul_le_mul exp_eulerMascheroni_bounds.2.le heta T.eta0_pos.le (by norm_num)).trans
        (by norm_num)
    have hdp : T.dpsi ≤ 25969 / 2500000 := by
      change ((10074 / 10000 : ℝ) - 993 / 1000) / Real.log 4 ≤ _
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]; linarith [log_four_bounds.1]
    have hcm : T.cM ≤ 2284197 / 1250000 := by
      unfold BuchstabTier.cM
      refine (mul_le_mul hcg (show T.ahi + T.dpsi ≤ 10074 / 10000 + 25969 / 2500000 by
        change (10074 / 10000 : ℝ) + T.dpsi ≤ _; linarith)
        (add_pos T.ahi_pos T.dpsi_pos).le (by norm_num)).trans (by norm_num)
    have hcv : T.delta / T.r0 ≤ 899 / 2500000 := by
      change ((10074 / 10000 : ℝ) - 993 / 1000) / 2 / tailR1 ≤ _
      rw [div_le_iff₀ (by linarith)]; linarith
    exact ⟨hsig, by norm_num, heta, hcg, hdp, hcm, hcv⟩
  obtain ⟨hl43, hl53, hl95⟩ := buchstab_tangent_logs
  have hahi : T.ahi = 10074 / 10000 := rfl
  have hF2 : ∀ s ∈ Set.Ico (2 : ℝ) 3, T.F2 s ≤ 2159 / 2000 := by
    intro s hs
    by_cases h1 : s ≤ 9 / 4
    · exact T.F2_le_of_tangent hcaps le_rfl hs.1 h1 one_pos (lw0 := 0) (by simp)
        (by dsimp only; rw [hahi]; norm_num)
    · by_cases h2 : s ≤ 5 / 2
      · exact T.F2_le_of_tangent hcaps (by norm_num) (by linarith : (9 / 4 : ℝ) ≤ s) h2
          (by norm_num) hl43 (by dsimp only; rw [hahi]; norm_num)
      · by_cases h3 : s ≤ 27 / 10
        · exact T.F2_le_of_tangent hcaps (by norm_num) (by linarith : (5 / 2 : ℝ) ≤ s) h3
            (by norm_num) hl53 (by dsimp only; rw [hahi]; norm_num)
        · exact T.F2_le_of_tangent hcaps (by norm_num) (by linarith : (27 / 10 : ℝ) ≤ s) hs.2.le
            (by norm_num) hl95 (by dsimp only; rw [hahi]; norm_num)
  let bar : ℕ → ℝ
    | 2 => 2159 / 2000
    | 3 => 5407 / 5000
    | _ => 2169 / 2000
  have hb2 : ∀ (P : ℕ), 2 ≤ P → tailR1 ≤ Real.log (P : ℝ) → ∀ s ∈ Set.Ico (2 : ℝ) 3,
      windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤ 2159 / 2000 :=
    fun P hP hrP s hs ↦ (T.windowU_le_F2 hP hrP hs.1 hs.2).trans (hF2 s hs)
  have hb3 : ∀ (P : ℕ), 2 ≤ P → tailR1 ≤ Real.log (P : ℝ) → ∀ s ∈ Set.Ico (3 : ℝ) 4,
      windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤ 5407 / 5000 := by
    intro P hP hrP s hs
    refine (T.windowU_le_Fk (k := 3) le_rfl bar (by norm_num [bar])
      (fun m hm ↦ by simp at hm)
      (fun m hm p hpr hrp v hv1 hv2 ↦ by
        have : m = 2 := by have := mem_Ico.mp hm; omega
        subst this; exact hb2 p hpr.two_le hrp v ⟨by simpa using hv1, by simpa using hv2⟩)
      hP hrP (by simpa using hs.1) (by norm_num; exact hs.2)).trans ?_
    simpa [bar] using T.Fk_le_of_caps hcaps (k := 3) le_rfl (csum := 0) (blast := 2159 / 2000)
      (Fbar := 5407 / 5000) le_rfl (by norm_num) (by simpa using hs.1)
      (by norm_num; linarith [hs.2])
      (by dsimp only; rw [hahi]; norm_num)
  have hb4 : ∀ (P : ℕ), 2 ≤ P → tailR1 ≤ Real.log (P : ℝ) → ∀ s ∈ Set.Ico (4 : ℝ) 5,
      windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤ 2169 / 2000 := by
    intro P hP hrP s hs
    refine (T.windowU_le_Fk (k := 4) (by decide) bar (by norm_num [bar])
      (fun m hm ↦ by
        have : m = 2 := by have := mem_Ico.mp hm; omega
        subst this; norm_num [bar])
      (fun m hm p hpr hrp v hv1 hv2 ↦ by
        have : m = 2 ∨ m = 3 := by have := mem_Ico.mp hm; omega
        rcases this with rfl | rfl
        · exact hb2 p hpr.two_le hrp v ⟨by simpa using hv1, by norm_num at hv2; exact hv2⟩
        · exact hb3 p hpr.two_le hrp v ⟨by simpa using hv1, by norm_num at hv2; exact hv2⟩)
      hP hrP (by simpa using hs.1) (by norm_num; exact hs.2)).trans ?_
    have hsum : ∑ m ∈ Ico 2 (4 - 1), bar m = 2159 / 2000 := by
      rw [show Ico 2 3 = {2} by decide, sum_singleton]; rfl
    rw [hsum]
    exact T.Fk_le_of_caps hcaps (k := 4) (by decide) (by norm_num) (by norm_num [bar])
      (by simpa using hs.1) (by norm_num; linarith [hs.2])
      (by dsimp only [bar]; rw [hahi]; norm_num)
  have hb5 : ∀ (P : ℕ), 2 ≤ P → tailR1 ≤ Real.log (P : ℝ) → ∀ s ∈ Set.Ico (5 : ℝ) 6,
      windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤ 10873 / 10000 := by
    intro P hP hrP s hs
    refine (T.windowU_le_Fk (k := 5) (by decide) bar (by norm_num [bar])
      (fun m hm ↦ by
        have : m = 2 ∨ m = 3 := by have := mem_Ico.mp hm; omega
        rcases this with rfl | rfl <;> norm_num [bar])
      (fun m hm p hpr hrp v hv1 hv2 ↦ by
        have : m = 2 ∨ m = 3 ∨ m = 4 := by have := mem_Ico.mp hm; omega
        rcases this with rfl | rfl | rfl
        · exact hb2 p hpr.two_le hrp v ⟨by simpa using hv1, by norm_num at hv2; exact hv2⟩
        · exact hb3 p hpr.two_le hrp v ⟨by simpa using hv1, by norm_num at hv2; exact hv2⟩
        · exact hb4 p hpr.two_le hrp v ⟨by simpa using hv1, by norm_num at hv2; exact hv2⟩)
      hP hrP (by simpa using hs.1) (by norm_num; exact hs.2)).trans ?_
    have hsum : ∑ m ∈ Ico 2 (5 - 1), bar m = 2159 / 2000 + 5407 / 5000 := by
      rw [show Ico 2 4 = {2, 3} by decide]; norm_num [bar]
    rw [hsum]
    exact T.Fk_le_of_caps hcaps (k := 5) (by decide) (by norm_num) (by norm_num [bar])
      (by simpa using hs.1) (by norm_num; linarith [hs.2])
      (by dsimp only [bar]; rw [hahi]; norm_num)
  exact ⟨hcaps, hF2, fun P hP hrP ↦ ⟨hb2 P hP hrP, hb3 P hP hrP, hb4 P hP hrP, hb5 P hP hrP⟩⟩

/-- **Proposition 6.3(b) (Certified 1D Buchstab bounds for Tier `T₁`)**: rational caps and exact
4-decimal step bounds `(1051/1000, 2631/2500, 10543/10000, 10559/10000)` on `[2, 3), …, [5, 6)`. -/
theorem buchstab_tier1_bounds (hDE : Cert.checkDiamondErdos = true) (hm : MertensCertBounds) :
    let T := buchstabTier1 hDE hm
    T.RatCaps (13863 / 400000) (10030091 / 10000000) (4466099 / 2500000)
      (89449 / 10000000) (725541 / 400000) (1551 / 10000000) ∧
    (∀ s ∈ Set.Ico (2 : ℝ) 3, T.F2 s ≤ 1051 / 1000) ∧
    (∀ (P : ℕ), 2 ≤ P → (40 : ℝ) ≤ Real.log (P : ℝ) →
      (∀ s ∈ Set.Ico (2 : ℝ) 3,
        windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤ 1051 / 1000) ∧
      (∀ s ∈ Set.Ico (3 : ℝ) 4,
        windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤ 2631 / 2500) ∧
      (∀ s ∈ Set.Ico (4 : ℝ) 5,
        windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤ 10543 / 10000) ∧
      (∀ s ∈ Set.Ico (5 : ℝ) 6,
        windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤ 10559 / 10000)) := by
  intro T
  have hcaps : T.RatCaps (13863 / 400000) (10030091 / 10000000) (4466099 / 2500000)
      (89449 / 10000000) (725541 / 400000) (1551 / 10000000) := by
    have hsig : T.sig0 ≤ 13863 / 400000 := by
      change Real.log 4 / 40 ≤ _; linarith [log_four_bounds.2]
    have heta : T.eta0 ≤ 10030091 / 10000000 := by
      change Real.exp ((12 / 100 : ℝ) / 40) ≤ _
      exact (exp_le_one_add_add_sq (by norm_num) (by norm_num)).trans (by norm_num)
    have hcg : T.cgam ≤ 4466099 / 2500000 :=
      (mul_le_mul exp_eulerMascheroni_bounds.2.le heta T.eta0_pos.le (by norm_num)).trans
        (by norm_num)
    have hdp : T.dpsi ≤ 89449 / 10000000 := by
      change ((10064 / 10000 : ℝ) - 994 / 1000) / Real.log 4 ≤ _
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]; linarith [log_four_bounds.1]
    have hcm : T.cM ≤ 725541 / 400000 := by
      unfold BuchstabTier.cM
      refine (mul_le_mul hcg (show T.ahi + T.dpsi ≤ 10064 / 10000 + 89449 / 10000000 by
        change (10064 / 10000 : ℝ) + T.dpsi ≤ _; linarith)
        (add_pos T.ahi_pos T.dpsi_pos).le (by norm_num)).trans (by norm_num)
    have hcv : T.delta / T.r0 ≤ 1551 / 10000000 := by
      change ((10064 / 10000 : ℝ) - 994 / 1000) / 2 / 40 ≤ _; norm_num
    exact ⟨hsig, by norm_num, heta, hcg, hdp, hcm, hcv⟩
  obtain ⟨hl43, hl53, hl95⟩ := buchstab_tangent_logs
  have hahi : T.ahi = 10064 / 10000 := rfl
  have hF2 : ∀ s ∈ Set.Ico (2 : ℝ) 3, T.F2 s ≤ 1051 / 1000 := by
    intro s hs
    by_cases h1 : s ≤ 9 / 4
    · exact T.F2_le_of_tangent hcaps le_rfl hs.1 h1 one_pos (lw0 := 0) (by simp)
        (by dsimp only; rw [hahi]; norm_num)
    · by_cases h2 : s ≤ 5 / 2
      · exact T.F2_le_of_tangent hcaps (by norm_num) (by linarith : (9 / 4 : ℝ) ≤ s) h2
          (by norm_num) hl43 (by dsimp only; rw [hahi]; norm_num)
      · by_cases h3 : s ≤ 27 / 10
        · exact T.F2_le_of_tangent hcaps (by norm_num) (by linarith : (5 / 2 : ℝ) ≤ s) h3
            (by norm_num) hl53 (by dsimp only; rw [hahi]; norm_num)
        · exact T.F2_le_of_tangent hcaps (by norm_num) (by linarith : (27 / 10 : ℝ) ≤ s) hs.2.le
            (by norm_num) hl95 (by dsimp only; rw [hahi]; norm_num)
  let bar : ℕ → ℝ
    | 2 => 1051 / 1000
    | 3 => 2631 / 2500
    | _ => 10543 / 10000
  have hb2 : ∀ (P : ℕ), 2 ≤ P → (40 : ℝ) ≤ Real.log (P : ℝ) → ∀ s ∈ Set.Ico (2 : ℝ) 3,
      windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤ 1051 / 1000 :=
    fun P hP hrP s hs ↦ (T.windowU_le_F2 hP hrP hs.1 hs.2).trans (hF2 s hs)
  have hb3 : ∀ (P : ℕ), 2 ≤ P → (40 : ℝ) ≤ Real.log (P : ℝ) → ∀ s ∈ Set.Ico (3 : ℝ) 4,
      windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤ 2631 / 2500 := by
    intro P hP hrP s hs
    refine (T.windowU_le_Fk (k := 3) le_rfl bar (by norm_num [bar])
      (fun m hm ↦ by simp at hm)
      (fun m hm p hpr hrp v hv1 hv2 ↦ by
        have : m = 2 := by have := mem_Ico.mp hm; omega
        subst this; exact hb2 p hpr.two_le hrp v ⟨by simpa using hv1, by simpa using hv2⟩)
      hP hrP (by simpa using hs.1) (by norm_num; exact hs.2)).trans ?_
    simpa [bar] using T.Fk_le_of_caps hcaps (k := 3) le_rfl (csum := 0) (blast := 1051 / 1000)
      (Fbar := 2631 / 2500) le_rfl (by norm_num) (by simpa using hs.1)
      (by norm_num; linarith [hs.2])
      (by dsimp only; rw [hahi]; norm_num)
  have hb4 : ∀ (P : ℕ), 2 ≤ P → (40 : ℝ) ≤ Real.log (P : ℝ) → ∀ s ∈ Set.Ico (4 : ℝ) 5,
      windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤ 10543 / 10000 := by
    intro P hP hrP s hs
    refine (T.windowU_le_Fk (k := 4) (by decide) bar (by norm_num [bar])
      (fun m hm ↦ by
        have : m = 2 := by have := mem_Ico.mp hm; omega
        subst this; norm_num [bar])
      (fun m hm p hpr hrp v hv1 hv2 ↦ by
        have : m = 2 ∨ m = 3 := by have := mem_Ico.mp hm; omega
        rcases this with rfl | rfl
        · exact hb2 p hpr.two_le hrp v ⟨by simpa using hv1, by norm_num at hv2; exact hv2⟩
        · exact hb3 p hpr.two_le hrp v ⟨by simpa using hv1, by norm_num at hv2; exact hv2⟩)
      hP hrP (by simpa using hs.1) (by norm_num; exact hs.2)).trans ?_
    have hsum : ∑ m ∈ Ico 2 (4 - 1), bar m = 1051 / 1000 := by
      rw [show Ico 2 3 = {2} by decide, sum_singleton]; rfl
    rw [hsum]
    exact T.Fk_le_of_caps hcaps (k := 4) (by decide) (by norm_num) (by norm_num [bar])
      (by simpa using hs.1) (by norm_num; linarith [hs.2])
      (by dsimp only [bar]; rw [hahi]; norm_num)
  have hb5 : ∀ (P : ℕ), 2 ≤ P → (40 : ℝ) ≤ Real.log (P : ℝ) → ∀ s ∈ Set.Ico (5 : ℝ) 6,
      windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) ≤ 10559 / 10000 := by
    intro P hP hrP s hs
    refine (T.windowU_le_Fk (k := 5) (by decide) bar (by norm_num [bar])
      (fun m hm ↦ by
        have : m = 2 ∨ m = 3 := by have := mem_Ico.mp hm; omega
        rcases this with rfl | rfl <;> norm_num [bar])
      (fun m hm p hpr hrp v hv1 hv2 ↦ by
        have : m = 2 ∨ m = 3 ∨ m = 4 := by have := mem_Ico.mp hm; omega
        rcases this with rfl | rfl | rfl
        · exact hb2 p hpr.two_le hrp v ⟨by simpa using hv1, by norm_num at hv2; exact hv2⟩
        · exact hb3 p hpr.two_le hrp v ⟨by simpa using hv1, by norm_num at hv2; exact hv2⟩
        · exact hb4 p hpr.two_le hrp v ⟨by simpa using hv1, by norm_num at hv2; exact hv2⟩)
      hP hrP (by simpa using hs.1) (by norm_num; exact hs.2)).trans ?_
    have hsum : ∑ m ∈ Ico 2 (5 - 1), bar m = 1051 / 1000 + 2631 / 2500 := by
      rw [show Ico 2 4 = {2, 3} by decide]; norm_num [bar]
    rw [hsum]
    exact T.Fk_le_of_caps hcaps (k := 5) (by decide) (by norm_num) (by norm_num [bar])
      (by simpa using hs.1) (by norm_num; linarith [hs.2])
      (by dsimp only [bar]; rw [hahi]; norm_num)
  exact ⟨hcaps, hF2, fun P hP hrP ↦ ⟨hb2 P hP hrP, hb3 P hP hrP, hb4 P hP hrP, hb5 P hP hrP⟩⟩

end Erdos542

end

