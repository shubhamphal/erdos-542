module

public import Erdos542.Mertens
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Squarefree

/-!
# Erdős Problem 542 — Layer 1 (Part IV): Elementary `B = 4` Mertens Linear Sieve (Section 5)

Pure Mathlib (`0` `sorry`, `0` `native_decide`, `0` custom axioms). Formalizes:

* Reusable scale-`10^6` pure-integer exponential enclosure `expIntLo` / `expIntHi` built on
  `Cert.exp7Lo` / `Cert.exp7Hi` (for fast pure-kernel `decide` checks across Sections 5, 6, 8).
* **Lemma 5.1 (`sievePlus_lt`, `sievePlus_upper`, `sieveErr_rec`, `sieveErr_nonneg`)**:
  upper-bound combinatorial linear sieve at `B = 4` and its exact two-prime recursion (5.2).
* **Theorem 5.2 (`sieveErr_decay`)**: elementary exponential decay of `E^+(z, D)` with constants
  `16` (`α = 1`), `127` (`α = 3/2`, `ŝ ≥ 3/2`), `1267` (`α = 2`, `ŝ ≥ 2`), and `991` (`α = 2`,
  `ŝ ≥ 5`), proved using zero `E₁(c)` and zero `native_decide`.
* **Corollary 5.3 (`windowU_sieve_tail`)**: explicit upper bound on `U_P^{(4)}(P^s)` for all
  `P ≥ P₁` and `s ≥ 6 λ₁`.
-/

@[expose] public section

open Finset MeasureTheory

namespace Erdos542

/-! ### Reusable pure-kernel scale-`10^6` exponential bracket (`0 native_decide`) -/

/-- Fixed-point scale `10^6` for fast pure-kernel `decide` transcendental checks. -/
def fpScale : ℕ := 1000000

/-- Rigorous lower bound `⌊10^6 * log 2⌋ = 693147 < 10^6 * log 2`. -/
def fpLog2Lo : ℕ := 693147

/-- Rigorous upper bound `⌈10^6 * log 2⌉ = 693148 > 10^6 * log 2`. -/
def fpLog2Hi : ℕ := 693148

lemma fpLog2_bounds :
    (fpLog2Lo : ℝ) / (fpScale : ℝ) < Real.log 2 ∧
    Real.log 2 < (fpLog2Hi : ℝ) / (fpScale : ℝ) := by
  unfold fpLog2Lo fpLog2Hi fpScale
  obtain ⟨hl, hh⟩ := log_two_tight
  exact ⟨by linarith, by linarith⟩

/-- Computable lower bound on `10^6 * exp(x / 10^6)` for any `x : ℤ`. -/
def expIntLo (x : ℤ) : ℕ :=
  if 0 ≤ x then
    let xn := x.toNat
    let k := xn / fpLog2Hi
    let r := xn % fpLog2Hi
    Cert.exp7Lo r fpScale * (2 ^ k)
  else
    let yn := (-x).toNat
    let k := Cert.ceilDiv yn fpLog2Lo
    let r := (x + (k : ℤ) * (fpLog2Lo : ℤ)).toNat
    Cert.exp7Lo r fpScale / (2 ^ k)

/-- Computable upper bound on `10^6 * exp(x / 10^6)` for any `x : ℤ`. -/
def expIntHi (x : ℤ) : ℕ :=
  if 0 ≤ x then
    let xn := x.toNat
    let k := xn / fpLog2Lo
    let r := xn % fpLog2Lo
    Cert.exp7Hi r fpScale * (2 ^ k)
  else
    let yn := (-x).toNat
    let k := Cert.ceilDiv yn fpLog2Hi
    let r := (x + (k : ℤ) * (fpLog2Hi : ℤ)).toNat
    Cert.ceilDiv (Cert.exp7Hi r fpScale) (2 ^ k)

lemma expIntLo_le (x : ℤ) :
    (expIntLo x : ℝ) ≤ (fpScale : ℝ) * Real.exp ((x : ℝ) / (fpScale : ℝ)) := by
  have hS : 0 < fpScale := by decide
  have hS_pos : (0 : ℝ) < (fpScale : ℝ) := Nat.cast_pos.mpr hS
  have hl2h : Real.log 2 < (fpLog2Hi : ℝ) / (fpScale : ℝ) := fpLog2_bounds.2
  have hl2_pos : 0 < fpLog2Hi := by decide
  unfold expIntLo
  split_ifs with hx
  · set xn := x.toNat
    set k := xn / fpLog2Hi
    set r := xn % fpLog2Hi
    have hxn : (xn : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx
    have hdm : (fpLog2Hi : ℝ) * (k : ℝ) + (r : ℝ) = (xn : ℝ) := by
      exact_mod_cast Nat.div_add_mod xn fpLog2Hi
    have hle : (k : ℝ) * Real.log 2 + (r : ℝ) / (fpScale : ℝ) ≤ (x : ℝ) / (fpScale : ℝ) := by
      have : (x : ℝ) / (fpScale : ℝ) =
          (k : ℝ) * ((fpLog2Hi : ℝ) / (fpScale : ℝ)) + (r : ℝ) / (fpScale : ℝ) := by
        rw [← hxn, ← hdm, add_div]; ring
      have hkm : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * ((fpLog2Hi : ℝ) / (fpScale : ℝ)) :=
        mul_le_mul_of_nonneg_left hl2h.le (Nat.cast_nonneg k)
      rw [this]; exact add_le_add_left hkm _
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      (Cert.exp7Lo r fpScale : ℝ) * (2 : ℝ) ^ k
        ≤ ((fpScale : ℝ) * Real.exp ((r : ℝ) / (fpScale : ℝ))) * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (exp7Lo_le r hS) (by positivity)
      _ = (fpScale : ℝ) * Real.exp ((k : ℝ) * Real.log 2 + (r : ℝ) / (fpScale : ℝ)) := by
          rw [Real.exp_add, ← Real.log_pow,
            Real.exp_log (by positivity)]; ring
      _ ≤ (fpScale : ℝ) * Real.exp ((x : ℝ) / (fpScale : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hS_pos.le
  · have hl2l : (fpLog2Lo : ℝ) / (fpScale : ℝ) < Real.log 2 := fpLog2_bounds.1
    have hl2l_pos : 0 < fpLog2Lo := by decide
    set yn := (-x).toNat
    set k := Cert.ceilDiv yn fpLog2Lo
    have hyn : (yn : ℤ) = -x := Int.toNat_of_nonneg (by omega)
    have hk_ge : yn ≤ k * fpLog2Lo := by
      dsimp only [k, Cert.ceilDiv]
      have hyn1 : 1 ≤ yn := by omega
      have hdm := Nat.div_add_mod (yn + fpLog2Lo - 1) fpLog2Lo
      have hrm := Nat.mod_lt (yn + fpLog2Lo - 1) hl2l_pos
      rw [mul_comm]; omega
    have hr_nn : 0 ≤ x + (k : ℤ) * (fpLog2Lo : ℤ) := by
      have : (yn : ℤ) ≤ (k : ℤ) * (fpLog2Lo : ℤ) := by exact_mod_cast hk_ge
      omega
    set r := (x + (k : ℤ) * (fpLog2Lo : ℤ)).toNat
    have hr_eq : (r : ℝ) = (x : ℝ) + (k : ℝ) * (fpLog2Lo : ℝ) := by
      have : (r : ℤ) = x + (k : ℤ) * (fpLog2Lo : ℤ) := Int.toNat_of_nonneg hr_nn
      exact_mod_cast this
    have hle : -(k : ℝ) * Real.log 2 + (r : ℝ) / (fpScale : ℝ) ≤ (x : ℝ) / (fpScale : ℝ) := by
      have hkm : (k : ℝ) * ((fpLog2Lo : ℝ) / (fpScale : ℝ)) ≤ (k : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hl2l.le (Nat.cast_nonneg k)
      have h1 : -(k : ℝ) * Real.log 2 + (r : ℝ) / (fpScale : ℝ) =
          (x : ℝ) / (fpScale : ℝ) +
            ((k : ℝ) * ((fpLog2Lo : ℝ) / (fpScale : ℝ)) - (k : ℝ) * Real.log 2) := by
        rw [hr_eq, add_div]; ring
      rw [h1]; linarith
    calc
      ((Cert.exp7Lo r fpScale / 2 ^ k : ℕ) : ℝ)
        ≤ (Cert.exp7Lo r fpScale : ℝ) / (2 : ℝ) ^ k := by
          simpa using nat_div_le_real (Cert.exp7Lo r fpScale) (2 ^ k)
      _ ≤ ((fpScale : ℝ) * Real.exp ((r : ℝ) / (fpScale : ℝ))) / (2 : ℝ) ^ k :=
          div_le_div_of_nonneg_right (exp7Lo_le r hS) (by positivity)
      _ = (fpScale : ℝ) * Real.exp (-(k : ℝ) * Real.log 2 + (r : ℝ) / (fpScale : ℝ)) := by
          rw [Real.exp_add, neg_mul, Real.exp_neg, ← Real.log_pow,
            Real.exp_log (by positivity)]; ring
      _ ≤ (fpScale : ℝ) * Real.exp ((x : ℝ) / (fpScale : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hS_pos.le

lemma le_expIntHi (x : ℤ) :
    (fpScale : ℝ) * Real.exp ((x : ℝ) / (fpScale : ℝ)) ≤ (expIntHi x : ℝ) := by
  have hS : 0 < fpScale := by decide
  have hS_pos : (0 : ℝ) < (fpScale : ℝ) := Nat.cast_pos.mpr hS
  have hl2l : (fpLog2Lo : ℝ) / (fpScale : ℝ) < Real.log 2 := fpLog2_bounds.1
  have hl2_pos : 0 < fpLog2Lo := by decide
  have hl2_34 : 4 * fpLog2Lo ≤ 3 * fpScale := by decide
  unfold expIntHi
  split_ifs with hx
  · set xn := x.toNat
    set k := xn / fpLog2Lo
    set r := xn % fpLog2Lo
    have hr_lt : r < fpLog2Lo := Nat.mod_lt xn hl2_pos
    have hxn : (xn : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx
    have hdm : (fpLog2Lo : ℝ) * (k : ℝ) + (r : ℝ) = (xn : ℝ) := by
      exact_mod_cast Nat.div_add_mod xn fpLog2Lo
    have hle : (x : ℝ) / (fpScale : ℝ) ≤ (k : ℝ) * Real.log 2 + (r : ℝ) / (fpScale : ℝ) := by
      have : (x : ℝ) / (fpScale : ℝ) =
          (k : ℝ) * ((fpLog2Lo : ℝ) / (fpScale : ℝ)) + (r : ℝ) / (fpScale : ℝ) := by
        rw [← hxn, ← hdm, add_div]; ring
      have hkm : (k : ℝ) * ((fpLog2Lo : ℝ) / (fpScale : ℝ)) ≤ (k : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hl2l.le (Nat.cast_nonneg k)
      rw [this]; exact add_le_add_left hkm _
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      (fpScale : ℝ) * Real.exp ((x : ℝ) / (fpScale : ℝ))
        ≤ (fpScale : ℝ) * Real.exp ((k : ℝ) * Real.log 2 + (r : ℝ) / (fpScale : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hS_pos.le
      _ = ((fpScale : ℝ) * Real.exp ((r : ℝ) / (fpScale : ℝ))) * (2 : ℝ) ^ k := by
          rw [Real.exp_add, ← Real.log_pow,
            Real.exp_log (by positivity)]; ring
      _ ≤ (Cert.exp7Hi r fpScale : ℝ) * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (le_exp7Hi hS (by omega)) (by positivity)
  · have hl2h : Real.log 2 < (fpLog2Hi : ℝ) / (fpScale : ℝ) := fpLog2_bounds.2
    have hl2h_pos : 0 < fpLog2Hi := by decide
    have hl2h_34 : 4 * fpLog2Hi ≤ 3 * fpScale := by decide
    set yn := (-x).toNat
    set k := Cert.ceilDiv yn fpLog2Hi
    have hyn : (yn : ℤ) = -x := Int.toNat_of_nonneg (by omega)
    have hk_bounds : yn ≤ k * fpLog2Hi ∧ k * fpLog2Hi < yn + fpLog2Hi := by
      dsimp only [k, Cert.ceilDiv]
      have hyn1 : 1 ≤ yn := by omega
      have hdm := Nat.div_add_mod (yn + fpLog2Hi - 1) fpLog2Hi
      have hrm := Nat.mod_lt (yn + fpLog2Hi - 1) hl2h_pos
      rw [mul_comm]; omega
    have hr_nn : 0 ≤ x + (k : ℤ) * (fpLog2Hi : ℤ) := by
      have : (yn : ℤ) ≤ (k : ℤ) * (fpLog2Hi : ℤ) := by exact_mod_cast hk_bounds.1
      omega
    have hr_lt_z : x + (k : ℤ) * (fpLog2Hi : ℤ) < (fpLog2Hi : ℤ) := by
      have : (k : ℤ) * (fpLog2Hi : ℤ) < (yn : ℤ) + (fpLog2Hi : ℤ) := by
        exact_mod_cast hk_bounds.2
      omega
    set r := (x + (k : ℤ) * (fpLog2Hi : ℤ)).toNat
    have hr_lt : r < fpLog2Hi := by
      have : (r : ℤ) = x + (k : ℤ) * (fpLog2Hi : ℤ) := Int.toNat_of_nonneg hr_nn
      omega
    have hr_eq : (r : ℝ) = (x : ℝ) + (k : ℝ) * (fpLog2Hi : ℝ) := by
      have : (r : ℤ) = x + (k : ℤ) * (fpLog2Hi : ℤ) := Int.toNat_of_nonneg hr_nn
      exact_mod_cast this
    have hle : (x : ℝ) / (fpScale : ℝ) ≤ -(k : ℝ) * Real.log 2 + (r : ℝ) / (fpScale : ℝ) := by
      have hkm : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * ((fpLog2Hi : ℝ) / (fpScale : ℝ)) :=
        mul_le_mul_of_nonneg_left hl2h.le (Nat.cast_nonneg k)
      have h1 : -(k : ℝ) * Real.log 2 + (r : ℝ) / (fpScale : ℝ) =
          (x : ℝ) / (fpScale : ℝ) +
            ((k : ℝ) * ((fpLog2Hi : ℝ) / (fpScale : ℝ)) - (k : ℝ) * Real.log 2) := by
        rw [hr_eq, add_div]; ring
      rw [h1]; linarith
    calc
      (fpScale : ℝ) * Real.exp ((x : ℝ) / (fpScale : ℝ))
        ≤ (fpScale : ℝ) * Real.exp (-(k : ℝ) * Real.log 2 + (r : ℝ) / (fpScale : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hS_pos.le
      _ = ((fpScale : ℝ) * Real.exp ((r : ℝ) / (fpScale : ℝ))) / (2 : ℝ) ^ k := by
          rw [Real.exp_add, neg_mul, Real.exp_neg, ← Real.log_pow,
            Real.exp_log (by positivity)]; ring
      _ ≤ (Cert.exp7Hi r fpScale : ℝ) / (2 : ℝ) ^ k :=
          div_le_div_of_nonneg_right (le_exp7Hi hS (by omega)) (by positivity)
      _ ≤ (Cert.ceilDiv (Cert.exp7Hi r fpScale) (2 ^ k) : ℝ) := by
          have h2p : 0 < 2 ^ k := Nat.pow_pos (by decide)
          simpa using real_le_ceilDiv (Cert.exp7Hi r fpScale) h2p

lemma log_gt_of_expIntHi_lt {a : ℤ} {m : ℕ} (h : expIntHi a < m * fpScale) :
    (a : ℝ) / (fpScale : ℝ) < Real.log (m : ℝ) := by
  have hS_pos : (0 : ℝ) < (fpScale : ℝ) := by unfold fpScale; norm_num
  have h1 : (fpScale : ℝ) * Real.exp ((a : ℝ) / (fpScale : ℝ)) < (m : ℝ) * (fpScale : ℝ) :=
    lt_of_le_of_lt (le_expIntHi a) (by exact_mod_cast h)
  have h2 : Real.exp ((a : ℝ) / (fpScale : ℝ)) < (m : ℝ) := by nlinarith
  rw [← Real.log_exp ((a : ℝ) / (fpScale : ℝ))]
  exact Real.log_lt_log (Real.exp_pos _) h2

lemma log_lt_of_lt_expIntLo {a : ℤ} {m : ℕ} (hm : 0 < m) (h : m * fpScale < expIntLo a) :
    Real.log (m : ℝ) < (a : ℝ) / (fpScale : ℝ) := by
  have hS_pos : (0 : ℝ) < (fpScale : ℝ) := by unfold fpScale; norm_num
  have h1 : (m : ℝ) * (fpScale : ℝ) < (fpScale : ℝ) * Real.exp ((a : ℝ) / (fpScale : ℝ)) :=
    lt_of_lt_of_le (by exact_mod_cast h) (expIntLo_le a)
  have h2 : (m : ℝ) < Real.exp ((a : ℝ) / (fpScale : ℝ)) := by nlinarith
  rw [← Real.exp_lt_exp, Real.exp_log (Nat.cast_pos.mpr hm)]
  exact h2

/-! ### Lemma 5.1: Upper-Bound Combinatorial Linear Sieve at `B = 4` -/

/-- Strictly decreasing list of prime factors of `d`. -/
def descPrimes (d : ℕ) : List ℕ :=
  d.primeFactors.sort (· ≥ ·)

/-- Odd-index `B = 4` sieve acceptance predicate on a strictly decreasing list of primes, with
running prefix product `pref : ℝ` and parity flag `isOdd : Bool`. -/
def sieveChainOk (D pref : ℝ) : Bool → List ℕ → Prop
  | _, [] => True
  | true, p :: ps => pref * (p : ℝ) ^ 4 < D ∧ sieveChainOk D (pref * (p : ℝ)) false ps
  | false, p :: ps => sieveChainOk D (pref * (p : ℝ)) true ps

/-- Squarefree products over subsets of `(range z).filter Nat.Prime`: `primorialLt z` is squarefree
and positive, and its divisors correspond bijectively to subsets of primes `< z`. -/
private lemma primorialLt_ne_zero (z : ℕ) : primorialLt z ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hp ↦ (mem_filter.mp hp).2.ne_zero

private lemma squarefree_primorialLt (z : ℕ) : Squarefree (primorialLt z) := by
  unfold primorialLt
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := by
    intro S; induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hps ih =>
      intro hpr
      have hp := hpr p (mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hpr q (mem_insert_of_mem hq)
      rw [prod_insert hps, Nat.squarefree_mul_iff]
      refine ⟨?_, hp.squarefree, ih hs⟩
      refine Nat.coprime_of_dvd' fun r hr hrp hrs ↦ ?_
      rcases (hp.dvd_iff_eq hr.ne_one).mp hrp with rfl
      rw [Prime.dvd_finsetProd_iff hr.prime] at hrs
      obtain ⟨q, hq, hrq⟩ := hrs
      exact absurd (((hs q hq).dvd_iff_eq hr.ne_one).mp hrq ▸ hq) hps
  exact hgen _ fun _ hp ↦ (mem_filter.mp hp).2

private lemma primeFactors_dvd_primorialLt {z d : ℕ} (hd : d ∣ primorialLt z) :
    d.primeFactors ⊆ (range z).filter Nat.Prime ∧ ∏ p ∈ d.primeFactors, p = d := by
  have hne : d ≠ 0 := fun h0 ↦ primorialLt_ne_zero z (zero_dvd_iff.mp (h0 ▸ hd))
  have hsq : Squarefree d := (squarefree_primorialLt z).squarefree_of_dvd hd
  refine ⟨fun p hp ↦ ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
  obtain ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  have hpP : p ∣ primorialLt z := hpd.trans hd
  unfold primorialLt at hpP
  rw [Prime.dvd_finsetProd_iff hpr.prime] at hpP
  obtain ⟨q, hq, hpq⟩ := hpP
  obtain ⟨hqz, hqpr⟩ := mem_filter.mp hq
  exact ((hqpr.dvd_iff_eq hpr.ne_one).mp hpq) ▸ hq

private lemma descPrimes_prod_of_squarefree {d : ℕ} (hsq : Squarefree d) :
    (descPrimes d).prod = d := by
  unfold descPrimes
  rw [(d.primeFactors.sort_perm_toList (· ≥ ·)).prod_eq, Finset.prod_toList]
  exact Nat.prod_primeFactors_of_squarefree hsq

private lemma descPrimes_pairwise_gt (d : ℕ) : (descPrimes d).Pairwise (· > ·) := by
  unfold descPrimes
  have hle := d.primeFactors.pairwise_sort (· ≥ ·)
  have hnd := d.primeFactors.sort_nodup (· ≥ ·)
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  have hge := hle i j hi hj hij
  have hne : (d.primeFactors.sort (· ≥ ·))[i] ≠ (d.primeFactors.sort (· ≥ ·))[j] :=
    fun heq ↦ (Nat.ne_of_lt hij) ((List.Nodup.getElem_inj_iff hnd).mp heq)
  omega

private lemma descPrimes_append_small {d q : ℕ} (hd : d ≠ 0) (hq : q.Prime)
    (hsmall : ∀ p ∈ d.primeFactors, q < p) :
    descPrimes (d * q) = descPrimes d ++ [q] := by
  have hq_not : q ∉ d.primeFactors := fun h ↦ lt_irrefl q (hsmall q h)
  have hcop : Nat.Coprime d q :=
    (hq.coprime_iff_not_dvd.mpr fun hqd ↦ hq_not (Nat.mem_primeFactors.mpr ⟨hq, hqd, hd⟩)).symm
  have hpf : (d * q).primeFactors = insert q d.primeFactors := by
    rw [hcop.primeFactors_mul, hq.primeFactors, union_comm, Finset.singleton_union]
  unfold descPrimes
  have hperm : ((d * q).primeFactors.sort (· ≥ ·)).Perm
      (d.primeFactors.sort (· ≥ ·) ++ [q]) := by
    rw [List.perm_iff_count]; intro a
    rw [List.count_append, List.count_singleton]
    have hnd1 := (d * q).primeFactors.sort_nodup (· ≥ ·)
    have hnd2 := d.primeFactors.sort_nodup (· ≥ ·)
    rw [hnd1.count, hnd2.count]
    simp only [Finset.mem_sort, hpf, mem_insert]
    by_cases haq : a = q
    · subst haq; simp [hq_not]
    · have hne : q ≠ a := Ne.symm haq
      simp [haq, hne]
  refine hperm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ le_antisymm h2 h1)
    ((d * q).primeFactors.pairwise_sort (· ≥ ·)) ?_
  rw [List.pairwise_append]
  refine ⟨d.primeFactors.pairwise_sort (· ≥ ·), List.pairwise_singleton _ _,
    fun p hp r hr ↦ ?_⟩
  rw [List.mem_singleton.mp hr]
  exact (hsmall p ((Finset.mem_sort _).mp hp)).le

private lemma descPrimes_cons_large {p t : ℕ} (hp : p.Prime) (ht : t ≠ 0)
    (hlarge : ∀ q ∈ t.primeFactors, q < p) :
    descPrimes (p * t) = p :: descPrimes t := by
  have hp_not : p ∉ t.primeFactors := fun h ↦ lt_irrefl p (hlarge p h)
  have hcop : Nat.Coprime p t :=
    hp.coprime_iff_not_dvd.mpr fun hpt ↦ hp_not (Nat.mem_primeFactors.mpr ⟨hp, hpt, ht⟩)
  have hpf : (p * t).primeFactors = insert p t.primeFactors := by
    rw [hcop.primeFactors_mul, hp.primeFactors, Finset.singleton_union]
  unfold descPrimes
  have hperm : ((p * t).primeFactors.sort (· ≥ ·)).Perm (p :: t.primeFactors.sort (· ≥ ·)) := by
    rw [List.perm_iff_count]; intro a
    rw [List.count_cons, ((p * t).primeFactors.sort_nodup (· ≥ ·)).count,
      (t.primeFactors.sort_nodup (· ≥ ·)).count]
    simp only [Finset.mem_sort, hpf, mem_insert]
    by_cases hap : a = p
    · subst hap; simp [hp_not]
    · simp [hap, show (p == a) = false from beq_false_of_ne (Ne.symm hap)]
  refine hperm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ le_antisymm h2 h1)
    ((p * t).primeFactors.pairwise_sort (· ≥ ·)) ?_
  rw [List.pairwise_cons]
  exact ⟨fun q hq ↦ (hlarge q ((Finset.mem_sort _).mp hq)).le,
    t.primeFactors.pairwise_sort (· ≥ ·)⟩

/-- Upper-bound `B = 4` sieve support `𝒮^+(z, D)` (eq. (5.1)). -/
noncomputable def sievePlus (z : ℕ) (D : ℝ) : Finset ℕ :=
  open scoped Classical in
  (primorialLt z).divisors.filter (fun d ↦ sieveChainOk D 1 true (descPrimes d))

/-- Möbius sign `μ(d) = (-1)^{ω(d)}` on squarefree integers. -/
def muSign (d : ℕ) : ℝ :=
  (-1 : ℝ) ^ (descPrimes d).length

/-- Upper-bound `B = 4` sieve error `E^+(z, D) = ∑_{d ∈ 𝒮^+(z, D)} μ(d) / d - D(z)`. -/
noncomputable def sieveErr (z : ℕ) (D : ℝ) : ℝ :=
  (∑ d ∈ sievePlus z D, muSign d / (d : ℝ)) - mertensD (z : ℝ)

/-- **Lemma 5.1(1)**: every `d ∈ 𝒮^+(z, D)` (with `2 ≤ z < D`) satisfies `1 ≤ d` and `d < D`;
hence `(sievePlus z D).card ≤ D`. -/
lemma sievePlus_lt {z : ℕ} {D : ℝ} (hz : 2 ≤ z) (hD : (z : ℝ) < D) :
    (∀ d ∈ sievePlus z D, 1 ≤ d ∧ (d : ℝ) < D) ∧ ((sievePlus z D).card : ℝ) ≤ D := by
  classical
  have hchain' : ∀ (ps : List ℕ) (pref : ℝ) (b : Bool),
      0 < pref → (∀ p ∈ ps, 1 ≤ p) → ps.Pairwise (· > ·) →
      (b = true → pref < D) →
      (b = false → (ps = [] → pref < D) ∧ ∀ p ∈ ps.head?, pref * (p : ℝ) < D) →
      sieveChainOk D pref b ps → pref * ((ps.prod : ℕ) : ℝ) < D := by
    intro ps; induction ps with
    | nil =>
      intro pref b _ _ _ hbt hbf _
      simp only [List.prod_nil, Nat.cast_one, mul_one]
      cases b
      · exact (hbf rfl).1 rfl
      · exact hbt rfl
    | cons p rest ih =>
      intro pref b hpref hge1 hpw hbt hbf hok
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge1 p List.mem_cons_self
      have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le one_pos hp1
      rw [List.pairwise_cons] at hpw
      have hge1' : ∀ q ∈ rest, 1 ≤ q := fun q hq ↦ hge1 q (List.mem_cons_of_mem p hq)
      rw [List.prod_cons, Nat.cast_mul, ← mul_assoc]
      cases b with
      | true =>
        obtain ⟨hp4, hok'⟩ := hok
        have hp2_ge1 : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
        have hp4_ge2 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 4 := by nlinarith
        have hp4_ge1 : (p : ℝ) ≤ (p : ℝ) ^ 4 := hp2_ge1.trans hp4_ge2
        refine ih (pref * (p : ℝ)) false (mul_pos hpref hp_pos) hge1' hpw.2 (by simp)
          (fun _ ↦ ⟨fun _ ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp4_ge1 hpref.le) hp4,
            fun q hq ↦ ?_⟩) hok'
        have hqm : q ∈ rest := List.mem_of_mem_head? hq
        have hqp : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hpw.1 q hqm).le
        have hmul : (p : ℝ) * (q : ℝ) ≤ (p : ℝ) ^ 4 := by nlinarith
        exact lt_of_le_of_lt (by linarith [mul_le_mul_of_nonneg_left hmul hpref.le]) hp4
      | false =>
        exact ih (pref * (p : ℝ)) true (mul_pos hpref hp_pos) hge1' hpw.2
          (fun _ ↦ (hbf rfl).2 p rfl) (by simp) hok
  have h1D : (1 : ℝ) < D := lt_trans (by exact_mod_cast (show 1 < z by omega)) hD
  have hmem : ∀ d ∈ sievePlus z D, 1 ≤ d ∧ (d : ℝ) < D := by
    intro d hd
    obtain ⟨hdD, hok⟩ := mem_filter.mp hd
    have hdvd : d ∣ primorialLt z := Nat.dvd_of_mem_divisors hdD
    have hpos : 1 ≤ d := Nat.pos_of_ne_zero (Nat.pos_of_mem_divisors hdD).ne'
    have hsq : Squarefree d := (squarefree_primorialLt z).squarefree_of_dvd hdvd
    have hlt := hchain' (descPrimes d) 1 true one_pos
      (fun p hp ↦ (Nat.prime_of_mem_primeFactors ((Finset.mem_sort _).mp hp)).one_le)
      (descPrimes_pairwise_gt d) (fun _ ↦ h1D) (by simp) hok
    rw [one_mul, descPrimes_prod_of_squarefree hsq] at hlt
    exact ⟨hpos, hlt⟩
  refine ⟨hmem, ?_⟩
  have hsub : sievePlus z D ⊆ Icc 1 ⌊D⌋₊ := fun d hd ↦
    mem_Icc.mpr ⟨(hmem d hd).1, (Nat.le_floor_iff (by linarith)).mpr (hmem d hd).2.le⟩
  calc
    ((sievePlus z D).card : ℝ) ≤ ((Icc 1 ⌊D⌋₊).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ = (⌊D⌋₊ : ℝ) := by simp
    _ ≤ D := Nat.floor_le (by linarith)

/-- **Lemma 5.1(2)**: combinatorial upper-bound sieve inequality for every integer `u ≥ 1`. -/
lemma sievePlus_upper (z : ℕ) (D : ℝ) {u : ℕ} (hu : 1 ≤ u) :
    (if Nat.Coprime u (primorialLt z) then (1 : ℝ) else 0) ≤
      ∑ d ∈ (sievePlus z D).filter (· ∣ u), muSign d := by
  classical
  have hpref_closed : ∀ (ps : List ℕ) (q : ℕ) (pref : ℝ) (b : Bool),
      sieveChainOk D pref b (ps ++ [q]) → sieveChainOk D pref b ps := by
    intro ps; induction ps with
    | nil => intros; trivial
    | cons p rest ih =>
      intro q pref b hok
      cases b with
      | true => exact ⟨hok.1, ih q (pref * p) false hok.2⟩
      | false => exact ih q (pref * p) true hok
  have hfail_even : ∀ (ps : List ℕ) (q : ℕ) (pref : ℝ) (b : Bool),
      sieveChainOk D pref b ps → ¬ sieveChainOk D pref b (ps ++ [q]) →
      (b = true ↔ Even ps.length) := by
    intro ps; induction ps with
    | nil =>
      intro q pref b _ hnot
      cases b
      · exfalso; exact hnot trivial
      · simp
    | cons p rest ih =>
      intro q pref b hok hnot
      cases b with
      | true =>
        have h := ih q (pref * p) false hok.2 (fun h2 ↦ hnot ⟨hok.1, h2⟩)
        simp only [Bool.false_eq_true, false_iff, true_iff, List.length_cons,
          Nat.even_add_one] at h ⊢
        exact h
      | false =>
        have h := ih q (pref * p) true hok hnot
        simp only [true_iff, Bool.false_eq_true, false_iff, List.length_cons,
          Nat.even_add_one, not_not] at h ⊢
        exact h
  set g := Nat.gcd u (primorialLt z)
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ hu
  have hg_dvd_P : g ∣ primorialLt z := Nat.gcd_dvd_right u (primorialLt z)
  have hg_sq : Squarefree g := (squarefree_primorialLt z).squarefree_of_dvd hg_dvd_P
  have hset : (sievePlus z D).filter (· ∣ u) =
      g.divisors.filter (fun d ↦ sieveChainOk D 1 true (descPrimes d)) := by
    ext d; simp only [sievePlus, mem_filter, Nat.mem_divisors, primorialLt_ne_zero z,
      show g ≠ 0 by omega, ne_eq, not_false_eq_true, and_true]
    exact ⟨fun ⟨⟨hdP, hok⟩, hdu⟩ ↦ ⟨Nat.dvd_gcd hdu hdP, hok⟩,
      fun ⟨hdg, hok⟩ ↦ ⟨⟨hdg.trans hg_dvd_P, hok⟩, hdg.trans (Nat.gcd_dvd_left u _)⟩⟩
  rw [hset]
  by_cases hcop : Nat.Coprime u (primorialLt z)
  · rw [if_pos hcop]
    have hg1 : g = 1 := hcop
    rw [hg1, Nat.divisors_one]
    have h1ok : sieveChainOk D 1 true (descPrimes 1) := by
      have : descPrimes 1 = [] := by simp [descPrimes]
      rw [this]; trivial
    rw [filter_singleton, if_pos h1ok, sum_singleton]
    simp [muSign, descPrimes]
  · rw [if_neg hcop]
    have hg2 : 2 ≤ g := by change g ≠ 1 at hcop; omega
    set q := g.minFac
    have hq_pr : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ g := Nat.minFac_dvd g
    set g' := g / q
    have hg_eq : g = g' * q := (Nat.div_mul_cancel hq_dvd).symm
    have hg'_ne : g' ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hg_eq; omega
    have hq_not_g' : ¬ q ∣ g' := fun h ↦ by
      obtain ⟨c, hc⟩ := h
      have : q * q ∣ g := ⟨c, by rw [hg_eq, hc]; ring⟩
      exact hq_pr.not_isUnit (hg_sq q this)
    have hsmall_g' : ∀ d' ∈ g'.divisors, ∀ p ∈ d'.primeFactors, q < p := by
      intro d' hd' p hp
      obtain ⟨hpr, hpd', _⟩ := Nat.mem_primeFactors.mp hp
      have hpg' : p ∣ g' := hpd'.trans (Nat.dvd_of_mem_divisors hd')
      have hpg : p ∣ g := hpg'.trans ⟨q, hg_eq⟩
      have hle : q ≤ p := Nat.minFac_le_of_dvd hpr.two_le hpg
      exact lt_of_le_of_ne hle fun heq ↦ hq_not_g' (heq ▸ hpg')
    have hpart : g.divisors = g'.divisors ∪ g'.divisors.image (· * q) := by
      ext d; simp only [Nat.mem_divisors, show g ≠ 0 by omega, hg'_ne, ne_eq, not_false_eq_true,
        and_true, mem_union, mem_image]
      refine ⟨fun hdg ↦ ?_, fun h ↦ h.elim (fun hd' ↦ hd'.trans ⟨q, hg_eq⟩)
        fun ⟨d', hd', hdeq⟩ ↦ hdeq ▸ hg_eq ▸ Nat.mul_dvd_mul_right hd' q⟩
      by_cases hqd : q ∣ d
      · obtain ⟨d', rfl⟩ := hqd
        have hd'g : d' ∣ g' := by
          rw [hg_eq, mul_comm q d'] at hdg
          exact (Nat.mul_dvd_mul_iff_right hq_pr.pos).mp hdg
        exact Or.inr ⟨d', hd'g, mul_comm d' q⟩
      · refine Or.inl ?_
        rw [hg_eq] at hdg
        exact (hq_pr.coprime_iff_not_dvd.mpr hqd).symm.dvd_of_dvd_mul_right hdg
    have hdisj : Disjoint g'.divisors (g'.divisors.image (· * q)) :=
      disjoint_left.mpr fun d hd1 hd2 ↦ by
        obtain ⟨d', _, rfl⟩ := mem_image.mp hd2
        exact hq_not_g' ((dvd_mul_left q d').trans (Nat.dvd_of_mem_divisors hd1))
    rw [hpart, filter_union, sum_union (hdisj.mono (filter_subset _ _) (filter_subset _ _)),
      sum_filter, sum_filter, sum_image fun a _ b _ h ↦ Nat.eq_of_mul_eq_mul_right hq_pr.pos h,
      ← sum_add_distrib]
    refine sum_nonneg fun d' hd' ↦ ?_
    have hd'_ne : d' ≠ 0 := (Nat.pos_of_mem_divisors hd').ne'
    have happ : descPrimes (d' * q) = descPrimes d' ++ [q] :=
      descPrimes_append_small hd'_ne hq_pr (hsmall_g' d' hd')
    have hmu_mul : muSign (d' * q) = -muSign d' := by
      simp only [muSign, happ, List.length_append, List.length_singleton, pow_add, pow_one]; ring
    rw [happ, hmu_mul]
    by_cases h2 : sieveChainOk D 1 true (descPrimes d' ++ [q])
    · rw [if_pos (hpref_closed _ _ _ _ h2), if_pos h2]; ring_nf; exact le_rfl
    · rw [if_neg h2, add_zero]
      by_cases h1 : sieveChainOk D 1 true (descPrimes d')
      · rw [if_pos h1]
        have hev : Even (descPrimes d').length := (hfail_even _ _ _ _ h1 h2).mp rfl
        simp only [muSign, hev.neg_one_pow]; norm_num
      · rw [if_neg h1]

/-- Exact Möbius-divisor identity `∑_{d ∣ P(z)} μ(d) / d = D(z)`. -/
private lemma sum_muSign_divisors_eq_mertensD (z : ℕ) :
    ∑ d ∈ (primorialLt z).divisors, muSign d / (d : ℝ) = mertensD (z : ℝ) := by
  unfold primorialLt mertensD
  rw [Nat.ceil_natCast]
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∑ d ∈ (∏ p ∈ S, p).divisors, muSign d / (d : ℝ) = ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      intro _; simp [muSign, descPrimes]
    | @insert p s hps ih =>
      intro hpr
      have hp := hpr p (mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hpr q (mem_insert_of_mem hq)
      set P := ∏ q ∈ s, q
      have hP_ne : P ≠ 0 := prod_ne_zero_iff.mpr fun q hq ↦ (hs q hq).ne_zero
      have hp_ndvd : ¬ p ∣ P := fun h ↦ by
        rw [Prime.dvd_finsetProd_iff hp.prime] at h
        obtain ⟨q, hq, hpq⟩ := h
        exact hps (((hs q hq).dvd_iff_eq hp.ne_one).mp hpq ▸ hq)
      have hcop : Nat.Coprime p P := hp.coprime_iff_not_dvd.mpr hp_ndvd
      have hdiv : (p * P).divisors = P.divisors ∪ P.divisors.image (p * ·) := by
        ext d; simp only [Nat.mem_divisors, mul_ne_zero hp.ne_zero hP_ne, hP_ne, ne_eq,
          not_false_eq_true, and_true, mem_union, mem_image]
        refine ⟨fun hd ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1.trans (dvd_mul_left P p))
          fun ⟨d', hd', hdeq⟩ ↦ hdeq ▸ Nat.mul_dvd_mul_left p hd'⟩
        by_cases hpd : p ∣ d
        · obtain ⟨d', rfl⟩ := hpd
          exact Or.inr ⟨d', (Nat.mul_dvd_mul_iff_left hp.pos).mp hd, rfl⟩
        · exact Or.inl ((hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd)
      have hdisj : Disjoint P.divisors (P.divisors.image (p * ·)) :=
        disjoint_left.mpr fun d hd1 hd2 ↦ by
          obtain ⟨d', _, rfl⟩ := mem_image.mp hd2
          exact hp_ndvd ((dvd_mul_right p d').trans (Nat.dvd_of_mem_divisors hd1))
      have hmu_p : ∀ d' ∈ P.divisors, muSign (p * d') = -muSign d' := by
        intro d' hd'
        have hd'_ne : d' ≠ 0 := (Nat.pos_of_mem_divisors hd').ne'
        have hnd : p ∉ d'.primeFactors := fun hm ↦
          hp_ndvd ((Nat.dvd_of_mem_primeFactors hm).trans (Nat.dvd_of_mem_divisors hd'))
        have hcd : Nat.Coprime p d' :=
          hp.coprime_iff_not_dvd.mpr fun h ↦ hnd (Nat.mem_primeFactors.mpr ⟨hp, h, hd'_ne⟩)
        have hlen : (descPrimes (p * d')).length = (descPrimes d').length + 1 := by
          simp only [descPrimes, Finset.length_sort, hcd.primeFactors_mul, hp.primeFactors]
          rw [Finset.singleton_union, card_insert_of_notMem hnd]
        simp only [muSign, hlen, pow_succ]; ring
      rw [prod_insert hps, prod_insert hps, hdiv, sum_union hdisj,
        sum_image fun a _ b _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h, ← sum_add_distrib]
      have hfac : ∑ x ∈ P.divisors, (muSign x / (x : ℝ) + muSign (p * x) / ((p * x : ℕ) : ℝ)) =
          (1 - 1 / (p : ℝ)) * ∑ x ∈ P.divisors, muSign x / (x : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun x hx ↦ by rw [hmu_p x hx, Nat.cast_mul]; ring
      rw [hfac, ih hs]
  exact hgen _ fun _ hp ↦ (mem_filter.mp hp).2

/-- Base case `E^+(2, D) = 0` for `D > 2`. -/
lemma sieveErr_two {D : ℝ} (hD : (2 : ℝ) < D) : sieveErr 2 D = 0 := by
  classical
  have hP2 : primorialLt 2 = 1 := by
    have : (range 2).filter Nat.Prime = ∅ := by decide
    simp [primorialLt, this]
  have h1 : sievePlus 2 D = {1} := by
    simp only [sievePlus, hP2, Nat.divisors_one, filter_singleton]
    have : descPrimes 1 = [] := by simp [descPrimes]
    rw [if_pos (by rw [this]; trivial)]
  unfold sieveErr
  rw [h1, sum_singleton, show ((2 : ℕ) : ℝ) = 2 by norm_num, mertensD_eq_one_of_le_two le_rfl]
  have : muSign 1 = 1 := by simp [muSign, descPrimes]
  rw [this]; have := hD; norm_num

/-- **Lemma 5.1(3a) (Exact recursion (5.2))**: for `z ≥ 2` and `D > z`, setting
`w := min (z : ℝ) (D ^ (1 / 4 : ℝ))`,
`E^+(z, D) = (D(w) - D(z)) + ∑_{w > p₁ > p₂ ≥ 3} E^+(p₂, D / (p₁ p₂)) / (p₁ p₂)`,
and every `(p₁, p₂)` in the sum satisfies `D / (p₁ p₂) > p₂`. -/
lemma sieveErr_rec {z : ℕ} {D : ℝ} (hz : 2 ≤ z) (hD : (z : ℝ) < D) :
    let w : ℝ := min (z : ℝ) (D ^ (1 / 4 : ℝ))
    let P2 : Finset (ℕ × ℕ) :=
      (((range z).filter Nat.Prime) ×ˢ ((range z).filter Nat.Prime)).filter
        (fun pp ↦ (pp.1 : ℝ) < w ∧ pp.2 < pp.1 ∧ 3 ≤ pp.2)
    (∀ pp ∈ P2, (pp.2 : ℝ) < D / ((pp.1 : ℝ) * (pp.2 : ℝ))) ∧
    sieveErr z D = (mertensD w - mertensD (z : ℝ)) +
      ∑ pp ∈ P2, (1 : ℝ) / ((pp.1 : ℝ) * (pp.2 : ℝ)) *
        sieveErr pp.2 (D / ((pp.1 : ℝ) * (pp.2 : ℝ))) := by
  classical
  intro w P2
  have hD_pos : 0 < D := lt_trans (by positivity) hD
  have hw_iff {p : ℕ} (hpz : p < z) : (p : ℝ) < w ↔ (p : ℝ) ^ (4 : ℕ) < D := by
    simp only [w, lt_min_iff, show (p : ℝ) < (z : ℝ) by exact_mod_cast hpz, true_and]
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc
        (p : ℝ) ^ (4 : ℕ) = ((p : ℝ) : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast _ 4).symm
        _ < (D ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := Real.rpow_lt_rpow hp_nn h (by norm_num)
        _ = D := by rw [← Real.rpow_mul hD_pos.le]; norm_num
    · calc
        (p : ℝ) = ((p : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp_nn]; norm_num
        _ < D ^ (1 / 4 : ℝ) := Real.rpow_lt_rpow (by positivity) h (by norm_num)
  have hpair_D : ∀ pp ∈ P2, (pp.2 : ℝ) < D / ((pp.1 : ℝ) * (pp.2 : ℝ)) := by
    intro ⟨p₁, p₂⟩ hpp
    obtain ⟨hp12, hp1w, hp21, hp23⟩ := mem_filter.mp hpp
    have hp1z : p₁ < z := mem_range.mp (mem_filter.mp (mem_product.mp hp12).1).1
    have hp14 : (p₁ : ℝ) ^ (4 : ℕ) < D := (hw_iff hp1z).mp hp1w
    have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by positivity
    rw [lt_div_iff₀ (mul_pos hp1_pos hp2_pos)]
    have hlt1 : (p₂ : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp21
    have hp2_r : (3 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp23
    have hge1 : (1 : ℝ) ≤ (p₁ : ℝ) := by linarith
    have : (p₂ : ℝ) * ((p₁ : ℝ) * (p₂ : ℝ)) < (p₁ : ℝ) ^ 4 := by
      have h1 : (p₂ : ℝ) ^ 2 < (p₁ : ℝ) ^ 2 := sq_lt_sq' (by linarith) hlt1
      have h2 : (p₁ : ℝ) ^ 3 ≤ (p₁ : ℝ) ^ 4 := by
        have hsq : 0 ≤ (p₁ : ℝ) ^ 3 := by positivity
        nlinarith
      nlinarith
    linarith
  refine ⟨hpair_D, ?_⟩
  -- Complementary representation E^+(z, D) = ∑_{d ∣ P(z), ¬ ok d} (-μ(d)) / d
  let comp (m : ℕ) (X : ℝ) : Finset ℕ :=
    (primorialLt m).divisors.filter (fun d ↦ ¬ sieveChainOk X 1 true (descPrimes d))
  have herr_eq (m : ℕ) (X : ℝ) :
      sieveErr m X = ∑ d ∈ comp m X, (-muSign d) / (d : ℝ) := by
    unfold sieveErr sievePlus
    rw [← sum_muSign_divisors_eq_mertensD m]
    have := sum_filter_add_sum_filter_not (primorialLt m).divisors
      (fun d ↦ sieveChainOk X 1 true (descPrimes d)) (fun d ↦ muSign d / (d : ℝ))
    have hsub : (∑ d ∈ (primorialLt m).divisors.filter
          (fun d ↦ sieveChainOk X 1 true (descPrimes d)), muSign d / (d : ℝ)) -
        (∑ d ∈ (primorialLt m).divisors, muSign d / (d : ℝ)) =
        -(∑ d ∈ comp m X, muSign d / (d : ℝ)) := by dsimp only [comp]; linarith
    rw [hsub, ← sum_neg_distrib]
    exact sum_congr rfl fun d _ ↦ (neg_div _ _).symm
  -- Scaling property of sieveChainOk
  have hchain_scale : ∀ (ps : List ℕ) (X c pref : ℝ) (b : Bool), 0 < c →
      (sieveChainOk X (c * pref) b ps ↔ sieveChainOk (X / c) pref b ps) := by
    intro ps; induction ps with
    | nil => intros; simp [sieveChainOk]
    | cons p rest ih =>
      intro X c pref b hc
      cases b with
      | true =>
        simp only [sieveChainOk, mul_assoc, ih X c (pref * p) false hc, lt_div_iff₀ hc]
        rw [mul_comm c (pref * (p : ℝ) ^ 4), mul_assoc]
      | false =>
        simp only [sieveChainOk, mul_assoc, ih X c (pref * p) true hc]
  -- Partition comp z D by maximum prime factor p₁ < z
  let Pz := (range z).filter Nat.Prime
  have hcomp_part : comp z D =
      (Pz.filter (fun p₁ : ℕ ↦ ¬ (p₁ : ℝ) < w)).biUnion
        (fun p₁ : ℕ ↦ (primorialLt p₁).divisors.image (p₁ * ·)) ∪
      (P2.biUnion (fun pp ↦ (comp pp.2 (D / ((pp.1 : ℝ) * (pp.2 : ℝ)))).image
        (fun t : ℕ ↦ pp.1 * pp.2 * t))) := by
    ext d; simp only [comp, mem_filter, mem_union, mem_biUnion, mem_image]
    constructor
    · rintro ⟨hdD, hnot⟩
      have hdvd : d ∣ primorialLt z := Nat.dvd_of_mem_divisors hdD
      have hd_ne : d ≠ 0 := (Nat.pos_of_mem_divisors hdD).ne'
      have hsq : Squarefree d := (squarefree_primorialLt z).squarefree_of_dvd hdvd
      have hpf_sub := (primeFactors_dvd_primorialLt hdvd).1
      cases hls : descPrimes d with
      | nil => exfalso; rw [hls] at hnot; exact hnot trivial
      | cons p₁ rest =>
        have hp₁_mem : p₁ ∈ d.primeFactors := by
          refine (Finset.mem_sort (· ≥ ·)).mp ?_
          change p₁ ∈ descPrimes d; rw [hls]; exact List.mem_cons_self
        have hp₁_Pz : p₁ ∈ Pz := hpf_sub hp₁_mem
        have hp₁_pr : p₁.Prime := (mem_filter.mp hp₁_Pz).2
        have hp₁z : p₁ < z := mem_range.mp (mem_filter.mp hp₁_Pz).1
        have hpw := hls ▸ descPrimes_pairwise_gt d
        rw [List.pairwise_cons] at hpw
        set t₁ := rest.prod
        have hd_eq1 : d = p₁ * t₁ := by
          have := descPrimes_prod_of_squarefree hsq
          rw [hls, List.prod_cons] at this; exact this.symm
        have ht₁_dvd : t₁ ∣ primorialLt p₁ := by
          have hsub_r : rest.toFinset ⊆ (range p₁).filter Nat.Prime := fun q hq ↦ by
            have hqr : q ∈ rest := List.mem_toFinset.mp hq
            have hqd : q ∈ d.primeFactors := by
              refine (Finset.mem_sort (· ≥ ·)).mp ?_
              change q ∈ descPrimes d; rw [hls]; exact List.mem_cons_of_mem p₁ hqr
            exact mem_filter.mpr ⟨mem_range.mpr (hpw.1 q hqr), (mem_filter.mp (hpf_sub hqd)).2⟩
          have hnd_r : rest.Nodup := by
            have h : (descPrimes d).Nodup := d.primeFactors.sort_nodup (· ≥ ·)
            rw [hls] at h; exact h.of_cons
          have hpr_eq : rest.prod = ∏ q ∈ rest.toFinset, q := by
            simpa using (List.prod_toFinset id hnd_r).symm
          dsimp only [t₁]; rw [hpr_eq]
          exact prod_dvd_prod_of_subset _ _ id hsub_r
        by_cases hp1w : (p₁ : ℝ) < w
        · right
          have hp14 : (p₁ : ℝ) ^ (4 : ℕ) < D := (hw_iff hp₁z).mp hp1w
          rw [hls] at hnot
          have hnot2 : ¬ sieveChainOk D (1 * (p₁ : ℝ)) false rest :=
            fun h2 ↦ hnot ⟨by simpa using hp14, h2⟩
          cases rest with
          | nil => exfalso; exact hnot2 trivial
          | cons p₂ rest2 =>
            have hpw_all : (p₁ :: p₂ :: rest2).Pairwise (· > ·) := hls ▸ descPrimes_pairwise_gt d
            have hp₂_mem : p₂ ∈ d.primeFactors := by
              refine (Finset.mem_sort (· ≥ ·)).mp ?_
              change p₂ ∈ descPrimes d; rw [hls]
              exact List.mem_cons_of_mem p₁ List.mem_cons_self
            have hp₂_Pz : p₂ ∈ Pz := hpf_sub hp₂_mem
            have hp₂_pr : p₂.Prime := (mem_filter.mp hp₂_Pz).2
            have hp₂1 : p₂ < p₁ := (List.pairwise_cons.mp hpw_all).1 p₂ List.mem_cons_self
            set t₂ := rest2.prod
            have hd_eq2 : d = p₁ * p₂ * t₂ := by
              rw [hd_eq1]; dsimp only [t₁]; rw [List.prod_cons]; ring
            have hnd2 : rest2.Nodup := by
              have h : (descPrimes d).Nodup := d.primeFactors.sort_nodup (· ≥ ·)
              rw [hls] at h; exact h.of_cons.of_cons
            have hpw2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw_all).2).1
            have ht₂_dvd : t₂ ∣ primorialLt p₂ := by
              have hsub2 : rest2.toFinset ⊆ (range p₂).filter Nat.Prime := fun q hq ↦ by
                have hqr : q ∈ rest2 := List.mem_toFinset.mp hq
                have hqd : q ∈ d.primeFactors := by
                  refine (Finset.mem_sort (· ≥ ·)).mp ?_
                  change q ∈ descPrimes d; rw [hls]
                  exact List.mem_cons_of_mem p₁ (List.mem_cons_of_mem p₂ hqr)
                exact mem_filter.mpr ⟨mem_range.mpr (hpw2 q hqr), (mem_filter.mp (hpf_sub hqd)).2⟩
              have hpr2 : rest2.prod = ∏ q ∈ rest2.toFinset, q := by
                simpa using (List.prod_toFinset id hnd2).symm
              dsimp only [t₂]; rw [hpr2]
              exact prod_dvd_prod_of_subset _ _ id hsub2
            have ht₂_ne : t₂ ≠ 0 :=
              fun h0 ↦ primorialLt_ne_zero p₂ (zero_dvd_iff.mp (h0 ▸ ht₂_dvd))
            have hdesc_t₂ : descPrimes t₂ = rest2 := by
              have h1 := descPrimes_cons_large hp₂_pr ht₂_ne fun q hq ↦
                mem_range.mp (mem_filter.mp ((primeFactors_dvd_primorialLt ht₂_dvd).1 hq)).1
              have h2 := descPrimes_cons_large hp₁_pr (mul_ne_zero hp₂_pr.ne_zero ht₂_ne)
                fun q hq ↦ by
                  have hqp : q ∈ insert p₂ t₂.primeFactors := by
                    have hcop2 : Nat.Coprime p₂ t₂ := hp₂_pr.coprime_iff_not_dvd.mpr fun hd2 ↦ by
                      have := (primeFactors_dvd_primorialLt ht₂_dvd).1
                        (Nat.mem_primeFactors.mpr ⟨hp₂_pr, hd2, ht₂_ne⟩)
                      exact lt_irrefl p₂ (mem_range.mp (mem_filter.mp this).1)
                    rw [hcop2.primeFactors_mul, hp₂_pr.primeFactors, Finset.singleton_union] at hq
                    exact hq
                  rcases mem_insert.mp hqp with rfl | hqt
                  · exact hp₂1
                  · exact lt_trans
                      (mem_range.mp
                        (mem_filter.mp ((primeFactors_dvd_primorialLt ht₂_dvd).1 hqt)).1)
                      hp₂1
              rw [show p₁ * (p₂ * t₂) = d by rw [hd_eq2]; ring, hls, h1] at h2
              exact (List.cons.inj (List.cons.inj h2).2).2.symm
            have hnot_t₂ : ¬ sieveChainOk (D / ((p₁ : ℝ) * (p₂ : ℝ))) 1 true (descPrimes t₂) := by
              rw [hdesc_t₂]
              intro hok2
              apply hnot2
              simp only [sieveChainOk, one_mul]
              rwa [show (p₁ : ℝ) * (p₂ : ℝ) = ((p₁ : ℝ) * (p₂ : ℝ)) * 1 by ring,
                hchain_scale rest2 D ((p₁ : ℝ) * (p₂ : ℝ)) 1 true
                  (mul_pos (Nat.cast_pos.mpr hp₁_pr.pos) (Nat.cast_pos.mpr hp₂_pr.pos))]
            have hp₂3 : 3 ≤ p₂ := by
              cases rest2 with
              | nil => exfalso; rw [hdesc_t₂] at hnot_t₂; exact hnot_t₂ trivial
              | cons p₃ rest3 =>
                have hp₃_mem : p₃ ∈ d.primeFactors := by
                  refine (Finset.mem_sort (· ≥ ·)).mp ?_
                  change p₃ ∈ descPrimes d; rw [hls]
                  exact List.mem_cons_of_mem p₁ (List.mem_cons_of_mem p₂ List.mem_cons_self)
                have hp₃2 : 2 ≤ p₃ := (Nat.prime_of_mem_primeFactors hp₃_mem).two_le
                have hp₃p₂ : p₃ < p₂ := hpw2 p₃ List.mem_cons_self
                omega
            exact ⟨(p₁, p₂),
              mem_filter.mpr ⟨mem_product.mpr ⟨hp₁_Pz, hp₂_Pz⟩, hp1w, hp₂1, hp₂3⟩,
              t₂, ⟨Nat.mem_divisors.mpr ⟨ht₂_dvd, primorialLt_ne_zero p₂⟩, hnot_t₂⟩,
              hd_eq2.symm⟩
        · left
          exact ⟨p₁, ⟨hp₁_Pz, hp1w⟩, t₁,
            Nat.mem_divisors.mpr ⟨ht₁_dvd, primorialLt_ne_zero p₁⟩, hd_eq1.symm⟩
    · rintro (⟨p₁, ⟨hp₁_Pz, hnw⟩, t, htD, rfl⟩ | ⟨⟨p₁, p₂⟩, hpp, t, ⟨htD, hnot_t⟩, rfl⟩)
      · have hp₁_pr : p₁.Prime := (mem_filter.mp hp₁_Pz).2
        have hp₁z : p₁ < z := mem_range.mp (mem_filter.mp hp₁_Pz).1
        have ht_dvd : t ∣ primorialLt p₁ := Nat.dvd_of_mem_divisors htD
        have ht_ne : t ≠ 0 := (Nat.pos_of_mem_divisors htD).ne'
        have hd_dvd : p₁ * t ∣ primorialLt z := by
          have hsp : (range z).filter Nat.Prime =
              insert p₁ (((range z).filter Nat.Prime).erase p₁) :=
            (insert_erase hp₁_Pz).symm
          unfold primorialLt
          rw [hsp, prod_insert (notMem_erase _ _)]
          refine Nat.mul_dvd_mul_left p₁
            (ht_dvd.trans (prod_dvd_prod_of_subset _ _ _ fun q hq ↦ ?_))
          obtain ⟨hqp, hqpr⟩ := mem_filter.mp hq
          have hlt : q < p₁ := mem_range.mp hqp
          exact mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨mem_range.mpr (by omega), hqpr⟩⟩
        have hdesc : descPrimes (p₁ * t) = p₁ :: descPrimes t :=
          descPrimes_cons_large hp₁_pr ht_ne fun q hq ↦
            mem_range.mp (mem_filter.mp ((primeFactors_dvd_primorialLt ht_dvd).1 hq)).1
        refine ⟨Nat.mem_divisors.mpr ⟨hd_dvd, primorialLt_ne_zero z⟩, ?_⟩
        rw [hdesc]; simp only [sieveChainOk, one_mul, not_and]
        intro hp14 _; exact hnw ((hw_iff hp₁z).mpr hp14)
      · obtain ⟨hp12, hp1w, hp21, _⟩ := mem_filter.mp hpp
        have hp₁_Pz := (mem_product.mp hp12).1
        have hp₂_Pz := (mem_product.mp hp12).2
        have hp₁_pr : p₁.Prime := (mem_filter.mp hp₁_Pz).2
        have hp₂_pr : p₂.Prime := (mem_filter.mp hp₂_Pz).2
        have hp₁z : p₁ < z := mem_range.mp (mem_filter.mp hp₁_Pz).1
        have ht_dvd : t ∣ primorialLt p₂ := Nat.dvd_of_mem_divisors htD
        have ht_ne : t ≠ 0 := (Nat.pos_of_mem_divisors htD).ne'
        have hdesc2 : descPrimes (p₂ * t) = p₂ :: descPrimes t :=
          descPrimes_cons_large hp₂_pr ht_ne fun q hq ↦
            mem_range.mp (mem_filter.mp ((primeFactors_dvd_primorialLt ht_dvd).1 hq)).1
        have hdesc1 : descPrimes (p₁ * p₂ * t) = p₁ :: p₂ :: descPrimes t := by
          rw [mul_assoc, ← hdesc2]
          refine descPrimes_cons_large hp₁_pr (mul_ne_zero hp₂_pr.ne_zero ht_ne) fun q hq ↦ ?_
          have hmem : q ∈ p₂ :: descPrimes t := hdesc2 ▸ (Finset.mem_sort (· ≥ ·)).mpr hq
          rcases List.mem_cons.mp hmem with rfl | hqt
          · exact hp21
          · exact lt_trans (mem_range.mp (mem_filter.mp
              ((primeFactors_dvd_primorialLt ht_dvd).1 ((Finset.mem_sort (· ≥ ·)).mp hqt))).1) hp21
        have hd_dvd : p₁ * p₂ * t ∣ primorialLt z := by
          have hp2t_dvd : p₂ * t ∣ primorialLt p₁ := by
            have hp₂_mem : p₂ ∈ (range p₁).filter Nat.Prime :=
              mem_filter.mpr ⟨mem_range.mpr hp21, hp₂_pr⟩
            unfold primorialLt
            rw [← insert_erase hp₂_mem, prod_insert (notMem_erase _ _)]
            refine Nat.mul_dvd_mul_left p₂
              (ht_dvd.trans (prod_dvd_prod_of_subset _ _ _ fun q hq ↦ ?_))
            obtain ⟨hqp, hqpr⟩ := mem_filter.mp hq
            have hlt : q < p₂ := mem_range.mp hqp
            exact mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨mem_range.mpr (by omega), hqpr⟩⟩
          rw [mul_assoc]
          unfold primorialLt
          rw [← insert_erase hp₁_Pz, prod_insert (notMem_erase _ _)]
          refine Nat.mul_dvd_mul_left p₁
            (hp2t_dvd.trans (prod_dvd_prod_of_subset _ _ _ fun q hq ↦ ?_))
          obtain ⟨hqp, hqpr⟩ := mem_filter.mp hq
          have hlt : q < p₁ := mem_range.mp hqp
          exact mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨mem_range.mpr (by omega), hqpr⟩⟩
        refine ⟨Nat.mem_divisors.mpr ⟨hd_dvd, primorialLt_ne_zero z⟩, ?_⟩
        rw [hdesc1]; simp only [sieveChainOk, one_mul]
        rintro ⟨_, hok2⟩
        rw [show (p₁ : ℝ) * (p₂ : ℝ) = ((p₁ : ℝ) * (p₂ : ℝ)) * 1 by ring,
          hchain_scale _ D ((p₁ : ℝ) * (p₂ : ℝ)) 1 true
            (mul_pos (Nat.cast_pos.mpr hp₁_pr.pos) (Nat.cast_pos.mpr hp₂_pr.pos))] at hok2
        exact hnot_t hok2
  -- Helper characterizing descPrimes of the two families (giving pairwise disjointness!)
  have hhead1 {p₁ t : ℕ} (hp₁ : p₁.Prime) (ht : t ∈ (primorialLt p₁).divisors) :
      descPrimes (p₁ * t) = p₁ :: descPrimes t :=
    descPrimes_cons_large hp₁ (Nat.pos_of_mem_divisors ht).ne' fun q hq ↦
      mem_range.mp (mem_filter.mp
        ((primeFactors_dvd_primorialLt (Nat.dvd_of_mem_divisors ht)).1 hq)).1
  have hhead2 {p₁ p₂ t : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp21 : p₂ < p₁)
      (ht : t ∈ (primorialLt p₂).divisors) :
      descPrimes (p₁ * p₂ * t) = p₁ :: p₂ :: descPrimes t := by
    have h2 := hhead1 hp₂ ht
    rw [mul_assoc, ← h2]
    refine descPrimes_cons_large hp₁
      (mul_ne_zero hp₂.ne_zero (Nat.pos_of_mem_divisors ht).ne') fun q hq ↦ ?_
    have hm : q ∈ p₂ :: descPrimes t := h2 ▸ (Finset.mem_sort (· ≥ ·)).mpr hq
    rcases List.mem_cons.mp hm with rfl | hqt
    · exact hp21
    · exact lt_trans (mem_range.mp (mem_filter.mp ((primeFactors_dvd_primorialLt
        (Nat.dvd_of_mem_divisors ht)).1 ((Finset.mem_sort (· ≥ ·)).mp hqt))).1) hp21
  have hdisj_top : Disjoint
      ((Pz.filter (fun p₁ : ℕ ↦ ¬ (p₁ : ℝ) < w)).biUnion
        (fun p₁ : ℕ ↦ (primorialLt p₁).divisors.image (p₁ * ·)))
      (P2.biUnion (fun pp ↦ (comp pp.2 (D / ((pp.1 : ℝ) * (pp.2 : ℝ)))).image
        (fun t : ℕ ↦ pp.1 * pp.2 * t))) :=
    disjoint_left.mpr fun d h1 h2 ↦ by
      obtain ⟨p₁, hp₁, h1'⟩ := mem_biUnion.mp h1
      obtain ⟨t₁, ht₁, rfl⟩ := mem_image.mp h1'
      obtain ⟨⟨q₁, q₂⟩, hq, h2'⟩ := mem_biUnion.mp h2
      obtain ⟨t₂, ht₂, heq⟩ := mem_image.mp h2'
      have hd1 := hhead1 (mem_filter.mp (mem_filter.mp hp₁).1).2 ht₁
      have hd2 := hhead2 (mem_filter.mp (mem_product.mp (mem_filter.mp hq).1).1).2
        (mem_filter.mp (mem_product.mp (mem_filter.mp hq).1).2).2
        (mem_filter.mp hq).2.2.1 (mem_filter.mp ht₂).1
      rw [heq, hd1] at hd2
      have hpeq : q₁ = p₁ := (List.cons.inj hd2).1.symm
      exact (mem_filter.mp hp₁).2 (hpeq ▸ (mem_filter.mp hq).2.1)
  have hdisj_1 : ((Pz.filter (fun p₁ : ℕ ↦ ¬ (p₁ : ℝ) < w)) : Set ℕ).PairwiseDisjoint
      (fun p₁ : ℕ ↦ (primorialLt p₁).divisors.image (p₁ * ·)) :=
    fun a ha b hb hne ↦ disjoint_left.mpr fun d h1 h2 ↦ by
      obtain ⟨t₁, ht₁, rfl⟩ := mem_image.mp h1
      obtain ⟨t₂, ht₂, heq⟩ := mem_image.mp h2
      have hd1 := hhead1 (mem_filter.mp (mem_filter.mp (mem_coe.mp ha)).1).2 ht₁
      have hd2 := hhead1 (mem_filter.mp (mem_filter.mp (mem_coe.mp hb)).1).2 ht₂
      rw [heq, hd1] at hd2
      exact hne (List.cons.inj hd2).1
  have hdisj_2 : (P2 : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun pp ↦ (comp pp.2 (D / ((pp.1 : ℝ) * (pp.2 : ℝ)))).image
        (fun t : ℕ ↦ pp.1 * pp.2 * t)) :=
    fun ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb hne ↦ disjoint_left.mpr fun d h1 h2 ↦ by
      obtain ⟨t₁, ht₁, rfl⟩ := mem_image.mp h1
      obtain ⟨t₂, ht₂, heq⟩ := mem_image.mp h2
      have hd1 := hhead2 (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_coe.mp ha)).1).1).2
        (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_coe.mp ha)).1).2).2
        (mem_filter.mp (mem_coe.mp ha)).2.2.1 (mem_filter.mp ht₁).1
      have hd2 := hhead2 (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_coe.mp hb)).1).1).2
        (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_coe.mp hb)).1).2).2
        (mem_filter.mp (mem_coe.mp hb)).2.2.1 (mem_filter.mp ht₂).1
      rw [heq, hd1] at hd2
      exact hne (Prod.ext (List.cons.inj hd2).1
        (List.cons.inj (List.cons.inj hd2).2).1)
  rw [herr_eq z D, hcomp_part, sum_union hdisj_top, sum_biUnion hdisj_1, sum_biUnion hdisj_2]
  congr 1
  · -- First sum telescopes to D(w) - D(z)
    have hterm1 : ∀ p₁ ∈ Pz.filter (fun p₁ : ℕ ↦ ¬ (p₁ : ℝ) < w),
        ∑ d ∈ (primorialLt p₁).divisors.image (p₁ * ·), (-muSign d) / (d : ℝ) =
          mertensD (p₁ : ℝ) - mertensD ((p₁ + 1 : ℕ) : ℝ) := by
      intro p₁ hp₁
      have hpr : p₁.Prime := (mem_filter.mp (mem_filter.mp hp₁).1).2
      rw [sum_image fun a _ b _ h ↦ Nat.eq_of_mul_eq_mul_left hpr.pos h]
      have heq : ∑ t ∈ (primorialLt p₁).divisors, (-muSign (p₁ * t)) / ((p₁ * t : ℕ) : ℝ) =
          ((1 : ℝ) / (p₁ : ℝ)) * ∑ t ∈ (primorialLt p₁).divisors, muSign t / (t : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun t ht ↦ ?_
        have hmu : -muSign (p₁ * t) = muSign t := by
          simp only [muSign, hhead1 hpr ht, List.length_cons, pow_succ]; ring
        rw [hmu, Nat.cast_mul]; ring
      rw [heq, sum_muSign_divisors_eq_mertensD p₁, mertensD_prime_succ hpr]; ring
    rw [sum_congr rfl hterm1]
    have hflt_eq : Pz.filter (fun p₁ : ℕ ↦ ¬ (p₁ : ℝ) < w) = (Ico ⌈w⌉₊ z).filter Nat.Prime := by
      ext p; simp only [Pz, mem_filter, mem_range, mem_Ico, not_lt, Nat.ceil_le]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h3, h1⟩, h2⟩, fun ⟨⟨h3, h1⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
    have hcw_le : ⌈w⌉₊ ≤ z := Nat.ceil_le.mpr (min_le_left _ _)
    have hDw : mertensD w = mertensD (⌈w⌉₊ : ℝ) := by simp [mertensD]
    rw [hflt_eq, hDw]
    obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le hcw_le
    rw [hK]; clear hK hcw_le
    induction K with
    | zero => simp
    | succ j ih =>
      rw [show ⌈w⌉₊ + (j + 1) = (⌈w⌉₊ + j) + 1 by omega,
        ← Finset.insert_Ico_right_eq_Ico_add_one (by omega), filter_insert]
      split_ifs with hpr
      · rw [sum_insert (by simp), ih]; push_cast; ring
      · rw [ih]
        have heqD : mertensD ((⌈w⌉₊ + j + 1 : ℕ) : ℝ) = mertensD ((⌈w⌉₊ + j : ℕ) : ℝ) := by
          unfold mertensD
          rw [Nat.ceil_natCast, Nat.ceil_natCast, range_add_one, filter_insert, if_neg hpr]
        rw [heqD]
  · -- Second sum gives ∑_{(p₁, p₂) ∈ P2} E^+(p₂, D / (p₁ p₂)) / (p₁ p₂)
    refine sum_congr rfl fun ⟨p₁, p₂⟩ hpp ↦ ?_
    obtain ⟨hp12, _, hp21, _⟩ := mem_filter.mp hpp
    have hp₁ : p₁.Prime := (mem_filter.mp (mem_product.mp hp12).1).2
    have hp₂ : p₂.Prime := (mem_filter.mp (mem_product.mp hp12).2).2
    rw [sum_image fun a _ b _ h ↦
      Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp₁.pos hp₂.pos) h,
      herr_eq p₂ (D / ((p₁ : ℝ) * (p₂ : ℝ))), mul_sum]
    refine sum_congr rfl fun t ht ↦ ?_
    have hmu : -muSign (p₁ * p₂ * t) = -muSign t := by
      simp only [muSign, hhead2 hp₁ hp₂ hp21 (mem_filter.mp ht).1, List.length_cons, pow_succ]
      ring
    rw [hmu]; push_cast; ring

/-- **Lemma 5.1(3b)**: `0 ≤ E^+(z, D)` for all `z ≥ 2` and `D > z`. -/
lemma sieveErr_nonneg {z : ℕ} {D : ℝ} (hz : 2 ≤ z) (hD : (z : ℝ) < D) :
    0 ≤ sieveErr z D := by
  induction z using Nat.strong_induction_on generalizing D with
  | h z ih =>
    obtain ⟨hpD, hrec⟩ := sieveErr_rec hz hD
    rw [hrec]
    refine add_nonneg (sub_nonneg.mpr (mertensD_anti (min_le_left _ _)))
      (sum_nonneg fun ⟨p₁, p₂⟩ hpp ↦ mul_nonneg (by positivity) ?_)
    obtain ⟨hp12, _, hp21, hp23⟩ := mem_filter.mp hpp
    have hp1z : p₁ < z := mem_range.mp (mem_filter.mp (mem_product.mp hp12).1).1
    exact ih p₂ (by omega) (by omega) (hpD (p₁, p₂) hpp)

/-- When `z ≤ D ^ (1/4)` and `z ≤ 5` (with `2 ≤ z < D`), `E^+(z, D) = 0`. -/
private lemma sieveErr_eq_zero_of_le_five {z : ℕ} {D : ℝ} (hz : 2 ≤ z) (hz5 : z ≤ 5)
    (hD : (z : ℝ) < D) (hw : (z : ℝ) ≤ D ^ (1 / 4 : ℝ)) : sieveErr z D = 0 := by
  obtain ⟨_, hrec⟩ := sieveErr_rec hz hD
  have hmin : min (z : ℝ) (D ^ (1 / 4 : ℝ)) = (z : ℝ) := min_eq_left hw
  rw [hrec, hmin, sub_self, zero_add]
  refine sum_eq_zero fun ⟨p₁, p₂⟩ hpp ↦ ?_
  obtain ⟨hp12, _, hp21, hp23⟩ := mem_filter.mp hpp
  have hp1z : p₁ < z := mem_range.mp (mem_filter.mp (mem_product.mp hp12).1).1
  have hp1_pr : p₁.Prime := (mem_filter.mp (mem_product.mp hp12).1).2
  have : p₁ = 4 := by omega
  subst this; exact absurd hp1_pr (by decide)

/-! ### Theorem 5.2: Elementary Exponential Decay of `E^+(z, D)` (`0 native_decide`) -/

/-- Universal 5-line contraction inequality (eq. (5.3)). -/
private lemma sieve_contraction {w α s₀ : ℝ} (_hw : 3 < w) (hα : 0 < α)
    (hs₀ : (1032 / 1000 : ℝ) < s₀)
    (hkap : ∀ p : ℕ, p.Prime → 3 ≤ p → mertensM (p : ℝ) < 1032 / 1000) :
    let κ : ℝ := 1032 / 1000
    let V (u : ℝ) : ℝ := mertensD u / mertensD w
    let P2 : Finset (ℕ × ℕ) :=
      (((range ⌈w⌉₊).filter Nat.Prime) ×ˢ ((range ⌈w⌉₊).filter Nat.Prime)).filter
        (fun pp ↦ pp.2 < pp.1 ∧ 3 ≤ pp.2)
    ∑ pp ∈ P2, (V (pp.2 : ℝ) / ((pp.1 : ℝ) * (pp.2 : ℝ))) *
      Real.exp (α * ((V (pp.2 : ℝ) / V (pp.1 : ℝ)) * mertensM (pp.1 : ℝ) +
        mertensM (pp.2 : ℝ) - (V (pp.2 : ℝ) - 1) * s₀)) ≤
      Real.exp (2 * α * κ) / (α ^ 2 * s₀ * (s₀ - κ)) := by
  intro κ V P2
  have hκ_pos : 0 < κ := by dsimp only [κ]; norm_num
  have hsk_pos : 0 < s₀ - κ := by dsimp only [κ]; linarith
  have hDw_pos : 0 < mertensD w := mertensD_pos w
  set Pw : Finset ℕ := (range ⌈w⌉₊).filter (fun p ↦ p.Prime ∧ 3 ≤ p)
  -- For each prime p ∈ Pw, put tLo p = V(p + 1) ≥ 1 and tHi p = V(p) > tLo p, with
  -- tHi p - tLo p = V(p) / p and tHi q ≤ tLo p for p < q.
  let tLo (p : ℕ) : ℝ := V ((p + 1 : ℕ) : ℝ)
  let tHi (p : ℕ) : ℝ := V (p : ℝ)
  have ht_props {p : ℕ} (hp : p ∈ Pw) :
      1 ≤ tLo p ∧ tLo p < tHi p ∧ tHi p - tLo p = V (p : ℝ) / (p : ℝ) ∧ 1 < tHi p := by
    obtain ⟨hpw, hpr, hp3⟩ := mem_filter.mp hp
    have hlt_w : (p : ℝ) < w := Nat.lt_ceil.mp (mem_range.mp hpw)
    have hle_1 : 1 ≤ tLo p := by
      dsimp only [tLo, V]
      rw [one_le_div hDw_pos]
      have hsub : (range ⌈((p + 1 : ℕ) : ℝ)⌉₊).filter Nat.Prime ⊆
          (range ⌈w⌉₊).filter Nat.Prime := by
        rw [Nat.ceil_natCast]
        exact filter_subset_filter _ (range_mono (Nat.succ_le_of_lt (mem_range.mp hpw)))
      unfold mertensD
      have hfac : ∀ q ∈ (range ⌈w⌉₊).filter Nat.Prime,
          0 ≤ (1 - (1 : ℝ) / q) ∧ (1 - (1 : ℝ) / q) ≤ 1 := fun q hq ↦ by
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (mem_filter.mp hq).2.two_le
        have h0 : (0 : ℝ) ≤ 1 / q := by positivity
        exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)), by linarith⟩
      rw [← prod_sdiff hsub]
      exact mul_le_of_le_one_left (prod_nonneg fun q hq ↦ (hfac q (hsub hq)).1)
        (prod_le_one₀ (fun q hq ↦ (hfac q (sdiff_subset hq)).1)
          (fun q hq ↦ (hfac q (sdiff_subset hq)).2))
    have hdiff : tHi p - tLo p = V (p : ℝ) / (p : ℝ) := by
      dsimp only [tHi, tLo, V]
      rw [mertensD_prime_succ hpr]; field_simp; ring
    have hVp_pos : 0 < V (p : ℝ) / (p : ℝ) :=
      div_pos (div_pos (mertensD_pos _) hDw_pos) (by positivity)
    exact ⟨hle_1, by linarith, hdiff, by linarith⟩
  have ht_ord {p q : ℕ} (hpq : p < q) : tHi q ≤ tLo p :=
    div_le_div_of_nonneg_right (mertensD_anti (by exact_mod_cast Nat.succ_le_of_lt hpq)) hDw_pos.le
  -- Exact Laplace integral ∫_a^b exp(-c*(x-1)) dx = (exp(-c*(a-1)) - exp(-c*(b-1))) / c
  have hlap {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) :
      ∫ x in a..b, Real.exp (-c * (x - 1)) =
        (Real.exp (-c * (a - 1)) - Real.exp (-c * (b - 1))) / c := by
    have hd : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t ↦ -Real.exp (-c * (t - 1)) / c) (Real.exp (-c * (x - 1))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ -c * (t - 1)) (-c) x := by
        simpa using ((hasDerivAt_id x).sub_const 1).const_mul (-c)
      have h2 := ((h1.exp).neg).div_const c
      have heqd : -(Real.exp (-c * (x - 1)) * -c) / c = Real.exp (-c * (x - 1)) := by
        rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ hc.ne']
      rwa [heqd] at h2
    have hci : IntervalIntegrable (fun x ↦ Real.exp (-c * (x - 1))) volume a b :=
      (by fun_prop : Continuous (fun x ↦ Real.exp (-c * (x - 1)))).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]; ring
  -- Bound inner sum over p₁ > p₂ for fixed p₂ ∈ Pw:
  have hinner (p₂ : ℕ) (hp₂ : p₂ ∈ Pw) :
      ∑ p₁ ∈ Pw.filter (fun p₁ ↦ p₂ < p₁),
        ((1 : ℝ) / (p₁ : ℝ)) *
          Real.exp (α * κ * (tHi p₂ / tHi p₁ - 1 - (tHi p₂ - 1))) ≤
        (1 - Real.exp (-α * κ * (tLo p₂ - 1))) / (α * κ) := by
    have hc : 0 < α * κ := mul_pos hα hκ_pos
    set S1 := Pw.filter (fun p₁ ↦ p₂ < p₁)
    have hpt (p₁ : ℕ) (hp₁ : p₁ ∈ S1) :
        ((1 : ℝ) / (p₁ : ℝ)) * Real.exp (α * κ * (tHi p₂ / tHi p₁ - 1 - (tHi p₂ - 1))) ≤
          ∫ u in Set.Ico (tLo p₁) (tHi p₁), Real.exp (-α * κ * (u - 1)) := by
      obtain ⟨hp1P, hp21⟩ := mem_filter.mp hp₁
      obtain ⟨hu1, hlt, hdiff, hgt1⟩ := ht_props hp1P
      have hlen : (1 : ℝ) / (p₁ : ℝ) ≤ tHi p₁ - tLo p₁ := by
        rw [hdiff]; change 1 / (p₁ : ℝ) ≤ tHi p₁ / (p₁ : ℝ)
        exact div_le_div_of_nonneg_right hgt1.le (by positivity)
      have hint_le : (tHi p₁ - tLo p₁) *
            Real.exp (α * κ * (tHi p₂ / tHi p₁ - 1 - (tHi p₂ - 1))) ≤
          ∫ u in Set.Ico (tLo p₁) (tHi p₁), Real.exp (-α * κ * (u - 1)) := by
        rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlt.le]
        have hci : IntervalIntegrable (fun u ↦ Real.exp (-α * κ * (u - 1))) volume
            (tLo p₁) (tHi p₁) :=
          (by fun_prop : Continuous (fun u ↦ Real.exp (-α * κ * (u - 1)))).intervalIntegrable _ _
        have hm := intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const hci
          fun u hu ↦ Real.exp_le_exp.mpr (by
            have hu_ge1 : 1 ≤ u := hu1.trans hu.1
            have hu_pos : 0 < u := lt_of_lt_of_le one_pos hu_ge1
            have ht2_ge : u ≤ tHi p₂ := hu.2.trans ((ht_ord hp21).trans (ht_props hp₂).2.1.le)
            have hrat1 : tHi p₂ / tHi p₁ ≤ tHi p₂ / u :=
              div_le_div_of_nonneg_left (by linarith) hu_pos hu.2
            have hrat2 : tHi p₂ / u ≤ 1 + (tHi p₂ - u) := by
              rw [div_le_iff₀ hu_pos]
              have : 0 ≤ (u - 1) * (tHi p₂ - u) := mul_nonneg (by linarith) (by linarith)
              linarith
            have hmul_e := mul_le_mul_of_nonneg_left
              (show tHi p₂ / tHi p₁ - 1 - (tHi p₂ - 1) ≤ -(u - 1) by linarith) hc.le
            exact hmul_e.trans_eq (by ring))
        simpa [smul_eq_mul] using hm
      exact (mul_le_mul_of_nonneg_right hlen (Real.exp_pos _).le).trans hint_le
    have hdisj : (S1 : Set ℕ).PairwiseDisjoint (fun p ↦ Set.Ico (tLo p) (tHi p)) :=
      fun p hp q hq hne ↦ Set.disjoint_left.mpr fun u hu1 hu2 ↦ by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [hu1.1, hu2.2, ht_ord hlt]
        · linarith [hu2.1, hu1.2, ht_ord hgt]
    have hB : 1 ≤ tLo p₂ := (ht_props hp₂).1
    have hsub : (⋃ p ∈ S1, Set.Ico (tLo p) (tHi p)) ⊆ Set.Icc 1 (tLo p₂) := fun u hu ↦ by
      simp only [Set.mem_iUnion] at hu
      obtain ⟨p, hp, hu1, hu2⟩ := hu
      obtain ⟨hpP, hp2p⟩ := mem_filter.mp hp
      exact ⟨(ht_props hpP).1.trans hu1, hu2.le.trans (ht_ord hp2p)⟩
    have hint_B : IntegrableOn (fun u : ℝ ↦ Real.exp (-α * κ * (u - 1))) (Set.Icc 1 (tLo p₂)) :=
      (by fun_prop : Continuous (fun u : ℝ ↦ Real.exp (-α * κ * (u - 1)))).integrableOn_Icc
    calc
      _ ≤ ∑ p₁ ∈ S1, ∫ u in Set.Ico (tLo p₁) (tHi p₁), Real.exp (-α * κ * (u - 1)) :=
          sum_le_sum hpt
      _ = ∫ u in (⋃ p ∈ S1, Set.Ico (tLo p) (tHi p)), Real.exp (-α * κ * (u - 1)) :=
          (integral_biUnion_finset S1 (fun _ _ ↦ measurableSet_Ico) hdisj
            fun p hp ↦ hint_B.mono_set fun u hu ↦ hsub (Set.mem_biUnion hp hu)).symm
      _ ≤ ∫ u in Set.Icc 1 (tLo p₂), Real.exp (-α * κ * (u - 1)) :=
          setIntegral_mono_set hint_B (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
            hsub.eventuallyLE
      _ = (1 - Real.exp (-α * κ * (tLo p₂ - 1))) / (α * κ) := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hB]
          have h0 := hlap hB hc
          simp only [sub_self, mul_zero, Real.exp_zero, show -(α * κ) = -α * κ by ring] at h0
          exact h0
  -- Outer sum over p₂ ∈ Pw: bound by ∫_{1}^{B} ((1 - exp(-ακ(v-1)))/(ακ)) exp(-α(s₀-κ)(v-1)) dv
  have houter :
      ∑ p₂ ∈ Pw, (tHi p₂ - tLo p₂) * Real.exp (-α * (s₀ - κ) * (tHi p₂ - 1)) *
          ((1 - Real.exp (-α * κ * (tLo p₂ - 1))) / (α * κ)) ≤
        1 / (α ^ 2 * s₀ * (s₀ - κ)) := by
    have hc1 : 0 < α * κ := mul_pos hα hκ_pos
    have hc2 : 0 < α * (s₀ - κ) := mul_pos hα hsk_pos
    have hc12 : 0 < α * s₀ := by linarith
    let B : ℝ := 1 + ∑ p ∈ Pw, tHi p
    have hB_ge1 : 1 ≤ B := by
      dsimp only [B]
      linarith [sum_nonneg fun p (hp : p ∈ Pw) ↦ (lt_trans zero_lt_one (ht_props hp).2.2.2).le]
    have hB_p : ∀ p ∈ Pw, tHi p ≤ B := fun p hp ↦ by
      dsimp only [B]
      have : tHi p ≤ ∑ q ∈ Pw, tHi q :=
        single_le_sum (fun q hq ↦ (lt_trans zero_lt_one (ht_props hq).2.2.2).le) hp
      linarith
    let Φ (v : ℝ) : ℝ :=
      Real.exp (-α * (s₀ - κ) * (v - 1)) * ((1 - Real.exp (-α * κ * (v - 1))) / (α * κ))
    have hΦ_nn : ∀ v : ℝ, 1 ≤ v → 0 ≤ Φ v := fun v hv ↦
      mul_nonneg (Real.exp_pos _).le (div_nonneg
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) hc1.le)
    have hpt2 (p₂ : ℕ) (hp₂ : p₂ ∈ Pw) :
        (tHi p₂ - tLo p₂) * Real.exp (-α * (s₀ - κ) * (tHi p₂ - 1)) *
            ((1 - Real.exp (-α * κ * (tLo p₂ - 1))) / (α * κ)) ≤
          ∫ v in Set.Ico (tLo p₂) (tHi p₂), Φ v := by
      obtain ⟨hv1, hlt, _, _⟩ := ht_props hp₂
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlt.le]
      have hΦ_ci : IntervalIntegrable Φ volume (tLo p₂) (tHi p₂) :=
        (by fun_prop : Continuous Φ).intervalIntegrable _ _
      have hm := intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const hΦ_ci
        fun v hv ↦ by
          have he1 : Real.exp (-α * (s₀ - κ) * (tHi p₂ - 1)) ≤
              Real.exp (-α * (s₀ - κ) * (v - 1)) := Real.exp_le_exp.mpr (by nlinarith [hv.2])
          have he2 : (1 - Real.exp (-α * κ * (tLo p₂ - 1))) / (α * κ) ≤
              (1 - Real.exp (-α * κ * (v - 1))) / (α * κ) :=
            div_le_div_of_nonneg_right
              (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [hv.1])) 1) hc1.le
          have hnn2 : 0 ≤ (1 - Real.exp (-α * κ * (tLo p₂ - 1))) / (α * κ) :=
            div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) hc1.le
          exact mul_le_mul he1 he2 hnn2 (Real.exp_pos _).le
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      exact (by ring_nf at hm ⊢; exact hm)
    have hdisj : (Pw : Set ℕ).PairwiseDisjoint (fun p ↦ Set.Ico (tLo p) (tHi p)) :=
      fun p hp q hq hne ↦ Set.disjoint_left.mpr fun v hv1 hv2 ↦ by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [hv1.1, hv2.2, ht_ord hlt]
        · linarith [hv2.1, hv1.2, ht_ord hgt]
    have hsub : (⋃ p ∈ Pw, Set.Ico (tLo p) (tHi p)) ⊆ Set.Icc 1 B := fun v hv ↦ by
      simp only [Set.mem_iUnion] at hv
      obtain ⟨p, hp, hv1, hv2⟩ := hv
      exact ⟨(ht_props hp).1.trans hv1, hv2.le.trans (hB_p p hp)⟩
    have hint_Φ : IntegrableOn Φ (Set.Icc 1 B) :=
      (by fun_prop : Continuous Φ).integrableOn_Icc
    have hint_val : ∫ v in Set.Icc 1 B, Φ v ≤ 1 / (α ^ 2 * s₀ * (s₀ - κ)) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hB_ge1]
      have hrew : ∀ v : ℝ, Φ v = (1 / (α * κ)) *
          (Real.exp (-(α * (s₀ - κ)) * (v - 1)) - Real.exp (-(α * s₀) * (v - 1))) := fun v ↦ by
        dsimp only [Φ]
        have : -α * (s₀ - κ) * (v - 1) + (-α * κ * (v - 1)) = -(α * s₀) * (v - 1) := by ring
        rw [← this, Real.exp_add]; ring
      simp_rw [hrew]
      have hciA : IntervalIntegrable (fun v ↦ Real.exp (-(α * (s₀ - κ)) * (v - 1))) volume 1 B :=
        (by fun_prop : Continuous (fun v ↦ Real.exp (-(α * (s₀ - κ)) * (v - 1)))).intervalIntegrable
          1 B
      have hciB : IntervalIntegrable (fun v ↦ Real.exp (-(α * s₀) * (v - 1))) volume 1 B :=
        (by fun_prop : Continuous (fun v ↦ Real.exp (-(α * s₀) * (v - 1)))).intervalIntegrable 1 B
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hciA hciB,
        hlap hB_ge1 hc2, hlap hB_ge1 hc12]
      simp only [sub_self, mul_zero, Real.exp_zero]
      -- (1/c1) * ((1 - e1)/c2 - (1 - e2)/c12) = 1/(c2*c12) - (1/c1)*(e1/c2 - e2/c12)
      -- where e1 = exp(-c2*(B-1)) ≥ e2 = exp(-c12*(B-1)) and 1/c2 ≥ 1/c12, so e1/c2 ≥ e2/c12!
      set e1 := Real.exp (-(α * (s₀ - κ)) * (B - 1))
      set e2 := Real.exp (-(α * s₀) * (B - 1))
      have he21 : e2 ≤ e1 := Real.exp_le_exp.mpr (by nlinarith)
      have hdiv_ge : e2 / (α * s₀) ≤ e1 / (α * (s₀ - κ)) :=
        div_le_div₀ (Real.exp_pos _).le he21 hc2 (by nlinarith)
      have hmain : (1 / (α * κ)) * (1 / (α * (s₀ - κ)) - 1 / (α * s₀)) =
          1 / (α ^ 2 * s₀ * (s₀ - κ)) := by field_simp; ring
      have hextra : 0 ≤ (1 / (α * κ)) * (e1 / (α * (s₀ - κ)) - e2 / (α * s₀)) :=
        mul_nonneg (by positivity) (by linarith)
      have halg : (1 / (α * κ)) * ((1 - e1) / (α * (s₀ - κ)) - (1 - e2) / (α * s₀)) =
          (1 / (α * κ)) * (1 / (α * (s₀ - κ)) - 1 / (α * s₀)) -
            (1 / (α * κ)) * (e1 / (α * (s₀ - κ)) - e2 / (α * s₀)) := by ring
      linarith
    calc
      _ ≤ ∑ p₂ ∈ Pw, ∫ v in Set.Ico (tLo p₂) (tHi p₂), Φ v := sum_le_sum hpt2
      _ = ∫ v in (⋃ p ∈ Pw, Set.Ico (tLo p) (tHi p)), Φ v :=
          (integral_biUnion_finset Pw (fun _ _ ↦ measurableSet_Ico) hdisj
            fun p hp ↦ hint_Φ.mono_set fun v hv ↦ hsub (Set.mem_biUnion hp hv)).symm
      _ ≤ ∫ v in Set.Icc 1 B, Φ v :=
          setIntegral_mono_set hint_Φ
            (ae_restrict_of_forall_mem measurableSet_Icc fun v hv ↦ hΦ_nn v hv.1)
            hsub.eventuallyLE
      _ ≤ 1 / (α ^ 2 * s₀ * (s₀ - κ)) := hint_val
  -- Assemble the double sum over P2
  have hP2_eq : P2 = Pw.biUnion (fun p₂ ↦ (Pw.filter (fun p₁ ↦ p₂ < p₁)).image
      (fun p₁ ↦ (p₁, p₂))) := by
    ext ⟨p₁, p₂⟩
    simp only [P2, Pw, mem_filter, mem_product, mem_range, mem_biUnion, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨h1w, h1p⟩, ⟨h2w, h2p⟩⟩, h21, h23⟩
      exact ⟨p₂, ⟨h2w, h2p, h23⟩, p₁, ⟨⟨h1w, h1p, by omega⟩, h21⟩, rfl, rfl⟩
    · rintro ⟨q₂, ⟨h2w, h2p, h23⟩, q₁, ⟨⟨h1w, h1p, _⟩, h21⟩, rfl, rfl⟩
      exact ⟨⟨⟨h1w, h1p⟩, ⟨h2w, h2p⟩⟩, h21, h23⟩
  have hdisj_P2 : (Pw : Set ℕ).PairwiseDisjoint
      (fun p₂ ↦ (Pw.filter (fun p₁ ↦ p₂ < p₁)).image (fun p₁ ↦ (p₁, p₂))) :=
    fun a _ b _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := mem_image.mp h1
      obtain ⟨_, _, heq⟩ := mem_image.mp h2
      exact hne (Prod.mk.inj heq).2.symm
  calc
    ∑ pp ∈ P2, (V (pp.2 : ℝ) / ((pp.1 : ℝ) * (pp.2 : ℝ))) *
        Real.exp (α * ((V (pp.2 : ℝ) / V (pp.1 : ℝ)) * mertensM (pp.1 : ℝ) +
          mertensM (pp.2 : ℝ) - (V (pp.2 : ℝ) - 1) * s₀))
      ≤ ∑ pp ∈ P2, (V (pp.2 : ℝ) / ((pp.1 : ℝ) * (pp.2 : ℝ))) *
          (Real.exp (2 * α * κ) * Real.exp (-α * (s₀ - κ) * (tHi pp.2 - 1)) *
            Real.exp (α * κ * (tHi pp.2 / tHi pp.1 - 1 - (tHi pp.2 - 1)))) := by
        refine sum_le_sum fun ⟨p₁, p₂⟩ hpp ↦ ?_
        obtain ⟨hp12, hp21, hp23⟩ := mem_filter.mp hpp
        have hp1 : p₁.Prime := (mem_filter.mp (mem_product.mp hp12).1).2
        have hp2 : p₂.Prime := (mem_filter.mp (mem_product.mp hp12).2).2
        have hm1 : mertensM (p₁ : ℝ) ≤ κ := (hkap p₁ hp1 (by omega)).le
        have hm2 : mertensM (p₂ : ℝ) ≤ κ := (hkap p₂ hp2 hp23).le
        have hV_nn : 0 ≤ V (p₂ : ℝ) / V (p₁ : ℝ) :=
          div_nonneg (div_nonneg (mertensD_pos _).le hDw_pos.le)
            (div_nonneg (mertensD_pos _).le hDw_pos.le)
        refine mul_le_mul_of_nonneg_left ?_
          (div_nonneg (div_nonneg (mertensD_pos _).le hDw_pos.le) (by positivity))
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : (V (p₂ : ℝ) / V (p₁ : ℝ)) * mertensM (p₁ : ℝ) ≤
            (V (p₂ : ℝ) / V (p₁ : ℝ)) * κ := mul_le_mul_of_nonneg_left hm1 hV_nn
        have hsum_e : α * ((V (p₂ : ℝ) / V (p₁ : ℝ)) * mertensM (p₁ : ℝ) +
              mertensM (p₂ : ℝ) - (V (p₂ : ℝ) - 1) * s₀) ≤
            α * ((V (p₂ : ℝ) / V (p₁ : ℝ)) * κ + κ - (V (p₂ : ℝ) - 1) * s₀) :=
          mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add h1 hm2) _) hα.le
        have hring : α * ((V (p₂ : ℝ) / V (p₁ : ℝ)) * κ + κ - (V (p₂ : ℝ) - 1) * s₀) =
            2 * α * κ + -α * (s₀ - κ) * (tHi p₂ - 1) +
              α * κ * (tHi p₂ / tHi p₁ - 1 - (tHi p₂ - 1)) := by
          dsimp only [tHi]; ring
        exact hsum_e.trans_eq hring
    _ = Real.exp (2 * α * κ) *
          ∑ p₂ ∈ Pw, (tHi p₂ - tLo p₂) * Real.exp (-α * (s₀ - κ) * (tHi p₂ - 1)) *
            ∑ p₁ ∈ Pw.filter (fun p₁ ↦ p₂ < p₁),
              ((1 : ℝ) / (p₁ : ℝ)) *
                Real.exp (α * κ * (tHi p₂ / tHi p₁ - 1 - (tHi p₂ - 1))) := by
        rw [hP2_eq, sum_biUnion hdisj_P2, mul_sum]
        refine sum_congr rfl fun p₂ hp₂ ↦ ?_
        rw [sum_image fun a _ b _ h ↦ (Prod.mk.inj h).1, mul_sum, mul_sum,
          (ht_props hp₂).2.2.1]
        refine sum_congr rfl fun p₁ _ ↦ by dsimp only [tHi]; ring
    _ ≤ Real.exp (2 * α * κ) *
          ∑ p₂ ∈ Pw, (tHi p₂ - tLo p₂) * Real.exp (-α * (s₀ - κ) * (tHi p₂ - 1)) *
            ((1 - Real.exp (-α * κ * (tLo p₂ - 1))) / (α * κ)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun p₂ hp₂ ↦
          mul_le_mul_of_nonneg_left (hinner p₂ hp₂)
            (mul_nonneg (sub_nonneg.mpr (ht_props hp₂).2.1.le) (Real.exp_pos _).le))
          (Real.exp_pos _).le
    _ ≤ Real.exp (2 * α * κ) / (α ^ 2 * s₀ * (s₀ - κ)) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left houter (Real.exp_pos _).le

/-! #### Pure-kernel finite verifications for Case 2 (15 primes `5 ≤ q ≤ 59`) and interval covers -/

/-- The 18 primes `≤ 61` in strictly increasing order (`idx = 0..17`). -/
private def smallPrimes18 : Array ℕ :=
  #[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

/-- Certified lower/upper enclosures `(lo, hi)` of `10^6 * log p` for the 18 primes `≤ 61`. -/
private def smallPrimeLogIv : ℕ → ℕ × ℕ
  | 3 => (1098602, 1098623)
  | 5 => (1609427, 1609448)
  | 7 => (1945900, 1945921)
  | 11 => (2397885, 2397906)
  | 13 => (2564939, 2564960)
  | 17 => (2833203, 2833224)
  | 19 => (2944428, 2944449)
  | 23 => (3135484, 3135505)
  | 29 => (3367285, 3367306)
  | 31 => (3433977, 3433998)
  | 37 => (3610907, 3610928)
  | 41 => (3713562, 3713583)
  | 43 => (3761190, 3761211)
  | 47 => (3850137, 3850158)
  | 53 => (3970281, 3970302)
  | 59 => (4077527, 4077548)
  | 61 => (4110863, 4110884)
  | _ => (0, 0)

/-- Verify all 17 odd prime log brackets via `expIntHi lo < p * 10^6 < expIntLo hi`. -/
private def checkSmallPrimeLogs : Bool :=
  (List.range 17).all fun j ↦
    let p := smallPrimes18.getD (j + 1) 0
    let (lo, hi) := smallPrimeLogIv p
    decide (0 < p) && decide (expIntHi (lo : ℤ) < p * fpScale) &&
      decide (p * fpScale < expIntLo (hi : ℤ))

private lemma smallPrimeLogIv_spec {j : ℕ} (hj : 1 ≤ j) (hj17 : j ≤ 17) :
    let p := smallPrimes18.getD j 0
    ((smallPrimeLogIv p).1 : ℝ) / (fpScale : ℝ) < Real.log (p : ℝ) ∧
    Real.log (p : ℝ) < ((smallPrimeLogIv p).2 : ℝ) / (fpScale : ℝ) := by
  have hdec : checkSmallPrimeLogs = true := by decide
  have hmem : j - 1 ∈ List.range 17 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp hdec (j - 1) hmem
  rw [show j - 1 + 1 = j by omega] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨by simpa using log_gt_of_expIntHi_lt h.1.2,
    by simpa using log_lt_of_lt_expIntLo h.1.1 h.2⟩

/-- Exact reduced rational `(num, den)` of `D(smallPrimes18[idx])` for `idx ≤ 17`. -/
private def smallMertensRat : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 =>
    let (n, d) := smallMertensRat k
    let p := smallPrimes18.getD k 1
    let n' := n * (p - 1)
    let d' := d * p
    let g := Nat.gcd n' d'
    (n' / g, d' / g)

private lemma smallMertensRat_spec :
    ∀ idx ≤ 17, 0 < (smallMertensRat idx).1 ∧ 0 < (smallMertensRat idx).2 ∧
      mertensD (smallPrimes18.getD idx 0 : ℝ) =
        ((smallMertensRat idx).1 : ℝ) / ((smallMertensRat idx).2 : ℝ)
  | 0, _ => by
    refine ⟨by decide, by decide, ?_⟩
    have h0a : smallPrimes18.getD 0 0 = 2 := by decide
    have h0b : smallMertensRat 0 = (1, 1) := by decide
    rw [h0a, h0b]; push_cast
    rw [mertensD_eq_one_of_le_two le_rfl, div_one]
  | k + 1, hk => by
    obtain ⟨hn, hd, heq⟩ := smallMertensRat_spec k (by omega)
    set p := smallPrimes18.getD k 0
    set p' := smallPrimes18.getD (k + 1) 0
    have hp_eq : smallPrimes18.getD k 1 = p := by
      have : k < 18 := by omega
      have hchk : ∀ i : Fin 18, smallPrimes18.getD i.1 1 = smallPrimes18.getD i.1 0 := by decide
      exact hchk ⟨k, this⟩
    have hp_pr : p.Prime ∧ p < p' ∧ ∀ r, p < r → r < p' → ¬ r.Prime := by
      have hchk : ∀ i : Fin 17,
          (smallPrimes18.getD i.1 0).Prime ∧
          smallPrimes18.getD i.1 0 < smallPrimes18.getD (i.1 + 1) 0 ∧
          ∀ r ∈ Icc (smallPrimes18.getD i.1 0 + 1) (smallPrimes18.getD (i.1 + 1) 0 - 1),
            ¬ r.Prime := by decide
      obtain ⟨h1, h2, h3⟩ := hchk ⟨k, by omega⟩
      dsimp only at h1 h2 h3
      exact ⟨h1, h2, fun r hr1 hr2 ↦ h3 r (mem_Icc.mpr ⟨hr1, by omega⟩)⟩
    have hD_step : mertensD (p' : ℝ) = mertensD (p : ℝ) * (((p - 1 : ℕ) : ℝ) / (p : ℝ)) := by
      have hsame : mertensD (p' : ℝ) = mertensD ((p + 1 : ℕ) : ℝ) := by
        unfold mertensD; rw [Nat.ceil_natCast, Nat.ceil_natCast]
        congr 1; ext r; simp only [mem_filter, mem_range]
        refine ⟨fun ⟨hr, hpr⟩ ↦ ⟨?_, hpr⟩, fun ⟨hr, hpr⟩ ↦ ⟨by omega, hpr⟩⟩
        by_contra! hge; exact hp_pr.2.2 r (by omega) hr hpr
      rw [hsame, mertensD_prime_succ hp_pr.1]
      congr 1
      have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.1.pos
      rw [Nat.cast_sub hp_pr.1.one_le, Nat.cast_one]; field_simp
    simp only [smallMertensRat, hp_eq]
    set n := (smallMertensRat k).1
    set d := (smallMertensRat k).2
    set n' := n * (p - 1)
    set d' := d * p
    set g := Nat.gcd n' d'
    have hn'_pos : 0 < n' := Nat.mul_pos hn (by have := hp_pr.1.two_le; omega)
    have hd'_pos : 0 < d' := Nat.mul_pos hd hp_pr.1.pos
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d' hn'_pos
    have hgn : g ∣ n' := Nat.gcd_dvd_left n' d'
    have hgd : g ∣ d' := Nat.gcd_dvd_right n' d'
    refine ⟨Nat.div_pos (Nat.le_of_dvd hn'_pos hgn) hg_pos,
      Nat.div_pos (Nat.le_of_dvd hd'_pos hgd) hg_pos, ?_⟩
    rw [hD_step, heq]
    have hcn : (n' : ℝ) = ((n' / g : ℕ) : ℝ) * (g : ℝ) := by
      exact_mod_cast (Nat.div_mul_cancel hgn).symm
    have hcd : (d' : ℝ) = ((d' / g : ℕ) : ℝ) * (g : ℝ) := by
      exact_mod_cast (Nat.div_mul_cancel hgd).symm
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hmul : ((n : ℝ) / (d : ℝ)) * (((p - 1 : ℕ) : ℝ) / (p : ℝ)) = (n' : ℝ) / (d' : ℝ) := by
      simp only [n', d', Nat.cast_mul]; ring
    rw [hmul, hcn, hcd, mul_div_mul_right _ _ hg_ne]

/-- Computable upper bound on `10^6 * Σ₁(w, s₀⁻(q))` for `q = smallPrimes18[idx]` (`2..16`). -/
private def checkCase2Prime (idx : ℕ) : Bool :=
  let q := smallPrimes18.getD idx 0
  let qn := smallPrimes18.getD (idx + 1) 0
  let (wn, wd) := smallMertensRat (idx + 1)
  let s0m : ℕ := (4 * 1781070 * wn * (smallPrimeLogIv q).1) / (wd * fpScale)
  let s0p : ℕ := Cert.ceilDiv (4 * 1781080 * wn * (smallPrimeLogIv qn).2) (wd * fpScale)
  let pairContrib (i1 i2 : ℕ) : ℕ :=
    let p1 := smallPrimes18.getD i1 0
    let p2 := smallPrimes18.getD i2 0
    let (n1, d1) := smallMertensRat i1
    let (n2, d2) := smallMertensRat i2
    let mp1 := Cert.ceilDiv (1781080 * n1 * (smallPrimeLogIv p1).2) (d1 * fpScale)
    let mp2 := Cert.ceilDiv (1781080 * n2 * (smallPrimeLogIv p2).2) (d2 * fpScale)
    let t1 := Cert.ceilDiv (mp1 * n2 * d1) (d2 * n1)
    let vn := n2 * wd
    let vd := d2 * wn
    let t3 := (s0m * (vn - vd)) / vd
    let eh := expIntHi ((t1 + mp2 : ℕ) - (t3 : ℤ))
    Cert.ceilDiv (vn * eh) (vd * p1 * p2)
  let tot : ℕ := (List.range (idx - 1)).foldl (fun acc a ↦
    let i1 := a + 2
    acc + (List.range (i1 - 1)).foldl (fun acc2 b ↦ acc2 + pairContrib i1 (b + 1)) 0) 0
  decide (3050000 < s0m) && decide (s0p < 4000000) && decide (tot < 330000)

private lemma foldl_add_eq_sum (k : ℕ) (f : ℕ → ℕ) (init : ℕ) :
    (List.range k).foldl (fun acc a ↦ acc + f a) init = init + ∑ a ∈ range k, f a := by
  induction k generalizing init with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih init, sum_range_succ, add_assoc]

/-- Pure-kernel certification of Case 2 (`5 < w ≤ 61`): `3.05 < 4 M(w) < 4` and
`Σ₁(w, s₀) < 33 / 100` for every `s₀ ≥ 4 M(w)`. -/
private lemma sieve_case2_discrete {w s₀ : ℝ} (hw5 : 5 < w) (hw61 : w ≤ 61)
    (hs₀ : 4 * mertensM w ≤ s₀) :
    (305 / 100 : ℝ) < 4 * mertensM w ∧ 4 * mertensM w < 4 ∧
    ∑ pp ∈ (((range ⌈w⌉₊).filter Nat.Prime) ×ˢ ((range ⌈w⌉₊).filter Nat.Prime)).filter
        (fun pp ↦ pp.2 < pp.1 ∧ 3 ≤ pp.2),
      ((mertensD (pp.2 : ℝ) / mertensD w) / ((pp.1 : ℝ) * (pp.2 : ℝ))) *
        Real.exp (((mertensD (pp.2 : ℝ) / mertensD (pp.1 : ℝ)) * mertensM (pp.1 : ℝ) +
          mertensM (pp.2 : ℝ) - (mertensD (pp.2 : ℝ) / mertensD w - 1) * s₀)) ≤ 33 / 100 := by
  have hdec : ((List.range 15).all fun t ↦ checkCase2Prime (t + 2)) = true := by decide
  -- Locate the unique index idx ∈ [2, 16] with smallPrimes18[idx] < w ≤ smallPrimes18[idx + 1]
  have hidx_ex : ∃ idx ∈ Icc 2 16,
      (smallPrimes18.getD idx 0 : ℝ) < w ∧ w ≤ (smallPrimes18.getD (idx + 1) 0 : ℝ) := by
    set S := (Icc 2 16).filter (fun i ↦ (smallPrimes18.getD i 0 : ℝ) < w)
    have h2 : 2 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by decide⟩, by
      change (5 : ℝ) < w; exact hw5⟩
    refine ⟨S.max' ⟨2, h2⟩, (mem_filter.mp (max'_mem S ⟨2, h2⟩)).1,
      (mem_filter.mp (max'_mem S ⟨2, h2⟩)).2, ?_⟩
    set idx := S.max' ⟨2, h2⟩
    have hI := mem_Icc.mp (mem_filter.mp (max'_mem S ⟨2, h2⟩)).1
    by_cases h16 : idx = 16
    · rw [h16]; change w ≤ (61 : ℝ); exact hw61
    · by_contra! hgt
      have hmem : idx + 1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hgt⟩
      have := le_max' S (idx + 1) hmem; omega
  obtain ⟨idx, hidxI, hqw, hwqn⟩ := hidx_ex
  obtain ⟨hidx2, hidx16⟩ := mem_Icc.mp hidxI
  have hchk : checkCase2Prime idx = true := by
    have := List.all_eq_true.mp hdec (idx - 2) (List.mem_range.mpr (by omega))
    rwa [show idx - 2 + 2 = idx by omega] at this
  -- Exact prime set (range ⌈w⌉₊).filter Prime = (range (idx + 1)).image (smallPrimes18.getD · 0)
  have hprimes_eq : (range ⌈w⌉₊).filter Nat.Prime =
      (range (idx + 1)).image (fun i ↦ smallPrimes18.getD i 0) := by
    have hcw_gt : smallPrimes18.getD idx 0 < ⌈w⌉₊ := Nat.lt_ceil.mpr hqw
    have hcw_le : ⌈w⌉₊ ≤ smallPrimes18.getD (idx + 1) 0 := Nat.ceil_le.mpr hwqn
    have htbl : ∀ k : Fin 17, ∀ m : ℕ,
        smallPrimes18.getD k.1 0 < m → m ≤ smallPrimes18.getD (k.1 + 1) 0 →
        (range m).filter Nat.Prime =
          (range (k.1 + 1)).image (fun i ↦ smallPrimes18.getD i 0) := by
      have hall : ∀ k : Fin 17,
          (∀ i ∈ range (k.1 + 1), (smallPrimes18.getD i 0).Prime ∧
            smallPrimes18.getD i 0 ≤ smallPrimes18.getD k.1 0) ∧
          (∀ p ∈ (range (smallPrimes18.getD (k.1 + 1) 0)).filter Nat.Prime,
            p ∈ (range (k.1 + 1)).image (fun i ↦ smallPrimes18.getD i 0)) := by decide
      intro k m hm1 hm2
      obtain ⟨h1, h2⟩ := hall k
      ext p; simp only [mem_filter, mem_range]
      refine ⟨fun ⟨hpm, hpr⟩ ↦ h2 p (mem_filter.mpr ⟨mem_range.mpr (by omega), hpr⟩),
        fun hp ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      exact ⟨lt_of_le_of_lt (h1 i hi).2 hm1, (h1 i hi).1⟩
    exact htbl ⟨idx, by omega⟩ ⌈w⌉₊ hcw_gt hcw_le
  have hDw_eq : mertensD w = mertensD (smallPrimes18.getD (idx + 1) 0 : ℝ) := by
    unfold mertensD
    rw [hprimes_eq, Nat.ceil_natCast]
    have htbl2 : ∀ k : Fin 17,
        (range (smallPrimes18.getD (k.1 + 1) 0)).filter Nat.Prime =
          (range (k.1 + 1)).image (fun i ↦ smallPrimes18.getD i 0) := by decide
    rw [htbl2 ⟨idx, by omega⟩]
  have hS_pos : (0 : ℝ) < (fpScale : ℝ) := by unfold fpScale; norm_num
  have hS_eq : (fpScale : ℝ) = 1000000 := by unfold fpScale; norm_num
  obtain ⟨hwn_pos, hwd_pos, hDw_rat⟩ := smallMertensRat_spec (idx + 1) (by omega)
  rw [← hDw_eq] at hDw_rat
  obtain ⟨heg_lo, heg_hi⟩ := exp_eulerMascheroni_bounds
  -- Unpack checkCase2Prime idx = true
  unfold checkCase2Prime at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hs0m_gt, hs0p_lt⟩, htot_lt⟩ := hchk
  set q := smallPrimes18.getD idx 0
  set qn := smallPrimes18.getD (idx + 1) 0
  set wn := (smallMertensRat (idx + 1)).1
  set wd := (smallMertensRat (idx + 1)).2
  set s0m := 4 * 1781070 * wn * (smallPrimeLogIv q).1 / (wd * fpScale)
  set s0p := Cert.ceilDiv (4 * 1781080 * wn * (smallPrimeLogIv qn).2) (wd * fpScale)
  have hq_log := smallPrimeLogIv_spec (j := idx) (by omega) (by omega)
  have hqn_log := smallPrimeLogIv_spec (j := idx + 1) (by omega) (by omega)
  have h4Mw_gt : (s0m : ℝ) / (fpScale : ℝ) < 4 * mertensM w := by
    have hfl := nat_div_le_real (4 * 1781070 * wn * (smallPrimeLogIv q).1) (wd * fpScale)
    push_cast at hfl
    have h1 : (s0m : ℝ) / (fpScale : ℝ) ≤
        4 * (1781070 / (fpScale : ℝ)) * ((wn : ℝ) / (wd : ℝ)) *
          (((smallPrimeLogIv q).1 : ℝ) / (fpScale : ℝ)) := by
      rw [div_le_iff₀ hS_pos]
      have hwd_ne : (wd : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hwd_pos.ne'
      have : 4 * (1781070 / (fpScale : ℝ)) * ((wn : ℝ) / (wd : ℝ)) *
          (((smallPrimeLogIv q).1 : ℝ) / (fpScale : ℝ)) * (fpScale : ℝ) =
          4 * 1781070 * (wn : ℝ) * ((smallPrimeLogIv q).1 : ℝ) /
            ((wd : ℝ) * (fpScale : ℝ)) := by field_simp
      linarith
    have hq_pos_r : (0 : ℝ) < (q : ℝ) := by
      have hchk0 : ∀ i : Fin 18, 0 < smallPrimes18.getD i.1 0 := by decide
      exact Nat.cast_pos.mpr (hchk0 ⟨idx, by omega⟩)
    have hlog_q_w : ((smallPrimeLogIv q).1 : ℝ) / (fpScale : ℝ) < Real.log w :=
      lt_trans hq_log.1 (Real.log_lt_log hq_pos_r hqw)
    have heg' : (1781070 : ℝ) / (fpScale : ℝ) < Real.exp Real.eulerMascheroniConstant := by
      rw [hS_eq]; linarith
    unfold mertensM
    rw [hDw_rat]
    have hfac1 : 4 * (1781070 / (fpScale : ℝ)) * ((wn : ℝ) / (wd : ℝ)) <
        4 * Real.exp Real.eulerMascheroniConstant * ((wn : ℝ) / (wd : ℝ)) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    have hlw_pos : 0 < Real.log w :=
      lt_trans (Real.log_pos (by norm_num : (1 : ℝ) < 5)) (Real.log_lt_log (by norm_num) hw5)
    have hst1 : 4 * (1781070 / (fpScale : ℝ)) * ((wn : ℝ) / (wd : ℝ)) *
          (((smallPrimeLogIv q).1 : ℝ) / (fpScale : ℝ)) ≤
        4 * (1781070 / (fpScale : ℝ)) * ((wn : ℝ) / (wd : ℝ)) * Real.log w :=
      mul_le_mul_of_nonneg_left hlog_q_w.le (by positivity)
    have hst2 : 4 * (1781070 / (fpScale : ℝ)) * ((wn : ℝ) / (wd : ℝ)) * Real.log w <
        4 * Real.exp Real.eulerMascheroniConstant * ((wn : ℝ) / (wd : ℝ)) * Real.log w :=
      mul_lt_mul_of_pos_right hfac1 hlw_pos
    linarith
  have h4Mw_lt : 4 * mertensM w < (s0p : ℝ) / (fpScale : ℝ) := by
    have hS_nat : 0 < fpScale := by decide
    have hcl := real_le_ceilDiv (4 * 1781080 * wn * (smallPrimeLogIv qn).2)
      (Nat.mul_pos hwd_pos hS_nat)
    push_cast at hcl
    have h1 : 4 * (1781080 / (fpScale : ℝ)) * ((wn : ℝ) / (wd : ℝ)) *
          (((smallPrimeLogIv qn).2 : ℝ) / (fpScale : ℝ)) ≤ (s0p : ℝ) / (fpScale : ℝ) := by
      rw [le_div_iff₀ hS_pos]
      have hwd_ne : (wd : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hwd_pos.ne'
      have : 4 * (1781080 / (fpScale : ℝ)) * ((wn : ℝ) / (wd : ℝ)) *
          (((smallPrimeLogIv qn).2 : ℝ) / (fpScale : ℝ)) * (fpScale : ℝ) =
          4 * 1781080 * (wn : ℝ) * ((smallPrimeLogIv qn).2 : ℝ) /
            ((wd : ℝ) * (fpScale : ℝ)) := by field_simp
      linarith
    have hlog_w_qn : Real.log w < ((smallPrimeLogIv qn).2 : ℝ) / (fpScale : ℝ) :=
      lt_of_le_of_lt (Real.log_le_log (show 0 < w by linarith) hwqn) hqn_log.2
    have heg' : Real.exp Real.eulerMascheroniConstant < (1781080 : ℝ) / (fpScale : ℝ) := by
      rw [hS_eq]; linarith
    unfold mertensM
    rw [hDw_rat]
    have hfac1 : 4 * Real.exp Real.eulerMascheroniConstant * ((wn : ℝ) / (wd : ℝ)) <
        4 * (1781080 / (fpScale : ℝ)) * ((wn : ℝ) / (wd : ℝ)) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    have hlw_pos : 0 < Real.log w :=
      lt_trans (Real.log_pos (by norm_num : (1 : ℝ) < 5)) (Real.log_lt_log (by norm_num) hw5)
    have hst1 : 4 * Real.exp Real.eulerMascheroniConstant * ((wn : ℝ) / (wd : ℝ)) * Real.log w <
        4 * (1781080 / (fpScale : ℝ)) * ((wn : ℝ) / (wd : ℝ)) * Real.log w :=
      mul_lt_mul_of_pos_right hfac1 hlw_pos
    have hst2 : 4 * (1781080 / (fpScale : ℝ)) * ((wn : ℝ) / (wd : ℝ)) * Real.log w ≤
        4 * (1781080 / (fpScale : ℝ)) * ((wn : ℝ) / (wd : ℝ)) *
          (((smallPrimeLogIv qn).2 : ℝ) / (fpScale : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_w_qn.le (by positivity)
    linarith
  have h305 : (305 / 100 : ℝ) < 4 * mertensM w := by
    have : (305 / 100 : ℝ) < (s0m : ℝ) / (fpScale : ℝ) := by
      rw [hS_eq]; have : (3050000 : ℝ) < (s0m : ℝ) := by exact_mod_cast hs0m_gt
      linarith
    linarith
  have h400 : 4 * mertensM w < 4 := by
    have : (s0p : ℝ) / (fpScale : ℝ) < 4 := by
      rw [hS_eq]; have : (s0p : ℝ) < 4000000 := by exact_mod_cast hs0p_lt
      linarith
    linarith
  refine ⟨h305, h400, ?_⟩
  -- Bound the double sum by tot / fpScale < 330000 / 10^6 = 33 / 100
  have hs0_ge : (s0m : ℝ) / (fpScale : ℝ) ≤ s₀ := h4Mw_gt.le.trans hs₀
  have hmono_18 : ∀ i j, i < j → j ≤ 17 →
      smallPrimes18.getD i 0 < smallPrimes18.getD j 0 := by
    have hchk' : ∀ i : Fin 18, ∀ j : Fin 18, i.1 < j.1 →
        smallPrimes18.getD i.1 0 < smallPrimes18.getD j.1 0 := by decide
    exact fun i j hij hj ↦ hchk' ⟨i, by omega⟩ ⟨j, by omega⟩ hij
  have hge3_iff : ∀ i ≤ 17, 3 ≤ smallPrimes18.getD i 0 ↔ 1 ≤ i := by
    have hchk' : ∀ i : Fin 18, 3 ≤ smallPrimes18.getD i 0 ↔ 1 ≤ i.1 := by decide
    exact fun i hi ↦ hchk' ⟨i, by omega⟩
  let pc (i1 i2 : ℕ) : ℕ :=
    let p1 := smallPrimes18.getD i1 0
    let p2 := smallPrimes18.getD i2 0
    let n1 := (smallMertensRat i1).1
    let d1 := (smallMertensRat i1).2
    let n2 := (smallMertensRat i2).1
    let d2 := (smallMertensRat i2).2
    let mp1 := Cert.ceilDiv (1781080 * n1 * (smallPrimeLogIv p1).2) (d1 * fpScale)
    let mp2 := Cert.ceilDiv (1781080 * n2 * (smallPrimeLogIv p2).2) (d2 * fpScale)
    let t1 := Cert.ceilDiv (mp1 * n2 * d1) (d2 * n1)
    let vn := n2 * wd
    let vd := d2 * wn
    let t3 := s0m * (vn - vd) / vd
    let eh := expIntHi ((t1 + mp2 : ℕ) - (t3 : ℤ))
    Cert.ceilDiv (vn * eh) (vd * p1 * p2)
  have htot_eq : ∑ a ∈ range (idx - 1), ∑ b ∈ range (a + 2 - 1), pc (a + 2) (b + 1) < 330000 := by
    have hf : (List.range (idx - 1)).foldl
        (fun acc a ↦ acc + (List.range (a + 2 - 1)).foldl
          (fun acc2 b ↦ acc2 + pc (a + 2) (b + 1)) 0) 0 =
        ∑ a ∈ range (idx - 1), ∑ b ∈ range (a + 2 - 1), pc (a + 2) (b + 1) := by
      rw [foldl_add_eq_sum, zero_add]
      refine sum_congr rfl fun a _ ↦ by rw [foldl_add_eq_sum, zero_add]
    rw [← hf]; exact htot_lt
  -- Pairwise term bound for 1 ≤ i2 < i1 ≤ idx
  have hM_ub {i : ℕ} (hi1 : 1 ≤ i) (hi17 : i ≤ 17) :
      mertensM (smallPrimes18.getD i 0 : ℝ) ≤
        (Cert.ceilDiv (1781080 * (smallMertensRat i).1 *
          (smallPrimeLogIv (smallPrimes18.getD i 0)).2)
          ((smallMertensRat i).2 * fpScale) : ℝ) / (fpScale : ℝ) := by
    obtain ⟨hn, hd, hDi⟩ := smallMertensRat_spec i hi17
    have hli := (smallPrimeLogIv_spec hi1 hi17).2
    have hpi_ge3 : 3 ≤ smallPrimes18.getD i 0 := (hge3_iff i hi17).mpr hi1
    have hlog_pos : 0 < Real.log (smallPrimes18.getD i 0 : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < smallPrimes18.getD i 0 by omega))
    have hS_nat : 0 < fpScale := by decide
    have hcl := real_le_ceilDiv
      (1781080 * (smallMertensRat i).1 * (smallPrimeLogIv (smallPrimes18.getD i 0)).2)
      (Nat.mul_pos hd hS_nat)
    push_cast at hcl
    have heg' : Real.exp Real.eulerMascheroniConstant ≤ (1781080 : ℝ) / (fpScale : ℝ) := by
      rw [hS_eq]; linarith
    unfold mertensM; rw [hDi, le_div_iff₀ hS_pos]
    have hprod : Real.exp Real.eulerMascheroniConstant *
          (((smallMertensRat i).1 : ℝ) / ((smallMertensRat i).2 : ℝ)) *
          Real.log (smallPrimes18.getD i 0 : ℝ) ≤
        (1781080 / (fpScale : ℝ)) *
          (((smallMertensRat i).1 : ℝ) / ((smallMertensRat i).2 : ℝ)) *
          (((smallPrimeLogIv (smallPrimes18.getD i 0)).2 : ℝ) / (fpScale : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right heg' (by positivity)) hli.le hlog_pos.le
        (by positivity)
    have hd_ne : ((smallMertensRat i).2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have halg : (1781080 / (fpScale : ℝ)) *
          (((smallMertensRat i).1 : ℝ) / ((smallMertensRat i).2 : ℝ)) *
          (((smallPrimeLogIv (smallPrimes18.getD i 0)).2 : ℝ) / (fpScale : ℝ)) * (fpScale : ℝ) =
        1781080 * ((smallMertensRat i).1 : ℝ) *
          ((smallPrimeLogIv (smallPrimes18.getD i 0)).2 : ℝ) /
          (((smallMertensRat i).2 : ℝ) * (fpScale : ℝ)) := by field_simp
    linarith [mul_le_mul_of_nonneg_right hprod hS_pos.le]
  have hpc_le {i1 i2 : ℕ} (hi2 : 1 ≤ i2) (h21 : i2 < i1) (hi1 : i1 ≤ idx) :
      let p1 := smallPrimes18.getD i1 0
      let p2 := smallPrimes18.getD i2 0
      ((mertensD (p2 : ℝ) / mertensD w) / ((p1 : ℝ) * (p2 : ℝ))) *
        Real.exp ((mertensD (p2 : ℝ) / mertensD (p1 : ℝ)) * mertensM (p1 : ℝ) +
          mertensM (p2 : ℝ) - (mertensD (p2 : ℝ) / mertensD w - 1) * s₀) ≤
      (pc i1 i2 : ℝ) / (fpScale : ℝ) := by
    intro p1 p2
    obtain ⟨hn1, hd1, hD1⟩ := smallMertensRat_spec i1 (by omega)
    obtain ⟨hn2, hd2, hD2⟩ := smallMertensRat_spec i2 (by omega)
    set n1 := (smallMertensRat i1).1; set d1 := (smallMertensRat i1).2
    set n2 := (smallMertensRat i2).1; set d2 := (smallMertensRat i2).2
    set mp1 := Cert.ceilDiv (1781080 * n1 * (smallPrimeLogIv p1).2) (d1 * fpScale)
    set mp2 := Cert.ceilDiv (1781080 * n2 * (smallPrimeLogIv p2).2) (d2 * fpScale)
    set t1 := Cert.ceilDiv (mp1 * n2 * d1) (d2 * n1)
    set vn := n2 * wd; set vd := d2 * wn
    set t3 := s0m * (vn - vd) / vd
    set eh := expIntHi ((t1 + mp2 : ℕ) - (t3 : ℤ))
    have hp2_ge3 : 3 ≤ p2 := (hge3_iff i2 (by omega)).mpr hi2
    have hp1_gt : p2 < p1 := hmono_18 i2 i1 h21 (by omega)
    have hV2_eq : mertensD (p2 : ℝ) / mertensD w = (vn : ℝ) / (vd : ℝ) := by
      rw [hD2, hDw_rat]; simp only [vn, vd, Nat.cast_mul]; field_simp
    have hp1_le_q : p1 ≤ q := by
      rcases eq_or_lt_of_le hi1 with rfl | hlt
      · rfl
      · exact (hmono_18 i1 idx hlt (by omega)).le
    have hp2_lt_q : p2 < q := lt_of_lt_of_le hp1_gt hp1_le_q
    have hV2_ge1 : 1 ≤ mertensD (p2 : ℝ) / mertensD w :=
      (one_le_div (mertensD_pos w)).mpr
        (mertensD_anti (lt_trans (by exact_mod_cast hp2_lt_q) hqw).le)
    have hvd_le_vn : vd ≤ vn := by
      have : (vd : ℝ) ≤ (vn : ℝ) := (one_le_div (by positivity)).mp (hV2_eq ▸ hV2_ge1)
      exact_mod_cast this
    have hD21_eq : mertensD (p2 : ℝ) / mertensD (p1 : ℝ) =
        ((n2 * d1 : ℕ) : ℝ) / ((d2 * n1 : ℕ) : ℝ) := by
      rw [hD2, hD1]; push_cast; field_simp
    have ht1_ge : (mertensD (p2 : ℝ) / mertensD (p1 : ℝ)) * mertensM (p1 : ℝ) ≤
        (t1 : ℝ) / (fpScale : ℝ) := by
      have hm1 := hM_ub (i := i1) (by omega) (by omega)
      have hcl := real_le_ceilDiv (mp1 * n2 * d1) (Nat.mul_pos hd2 hn1)
      push_cast at hcl
      calc
        _ ≤ (((n2 * d1 : ℕ) : ℝ) / ((d2 * n1 : ℕ) : ℝ)) * ((mp1 : ℝ) / (fpScale : ℝ)) := by
            rw [hD21_eq]; exact mul_le_mul_of_nonneg_left hm1 (by positivity)
        _ = ((mp1 : ℝ) * (n2 : ℝ) * (d1 : ℝ) / ((d2 : ℝ) * (n1 : ℝ))) / (fpScale : ℝ) := by
            push_cast; ring
        _ ≤ (t1 : ℝ) / (fpScale : ℝ) := div_le_div_of_nonneg_right hcl hS_pos.le
    have ht3_le : (t3 : ℝ) / (fpScale : ℝ) ≤ (mertensD (p2 : ℝ) / mertensD w - 1) * s₀ := by
      have hfl := nat_div_le_real (s0m * (vn - vd)) vd
      push_cast at hfl
      calc
        (t3 : ℝ) / (fpScale : ℝ)
          ≤ ((s0m : ℝ) * ((vn - vd : ℕ) : ℝ) / (vd : ℝ)) / (fpScale : ℝ) :=
            div_le_div_of_nonneg_right hfl hS_pos.le
        _ = ((vn : ℝ) / (vd : ℝ) - 1) * ((s0m : ℝ) / (fpScale : ℝ)) := by
            have hvd_ne : (vd : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hd2 hwn_pos).ne'
            rw [Nat.cast_sub hvd_le_vn]; field_simp
        _ ≤ (mertensD (p2 : ℝ) / mertensD w - 1) * s₀ := by
            rw [← hV2_eq]; exact mul_le_mul_of_nonneg_left hs0_ge (by linarith)
    have hex_le : (mertensD (p2 : ℝ) / mertensD (p1 : ℝ)) * mertensM (p1 : ℝ) +
          mertensM (p2 : ℝ) - (mertensD (p2 : ℝ) / mertensD w - 1) * s₀ ≤
        ((((t1 + mp2 : ℕ) : ℤ) - (t3 : ℤ) : ℤ) : ℝ) / (fpScale : ℝ) := by
      have hm2 := hM_ub (i := i2) hi2 (by omega)
      push_cast; rw [sub_div, add_div]; linarith
    have heh_ge : Real.exp ((mertensD (p2 : ℝ) / mertensD (p1 : ℝ)) * mertensM (p1 : ℝ) +
          mertensM (p2 : ℝ) - (mertensD (p2 : ℝ) / mertensD w - 1) * s₀) ≤
        (eh : ℝ) / (fpScale : ℝ) := by
      rw [le_div_iff₀ hS_pos, mul_comm]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex_le) hS_pos.le).trans
        (le_expIntHi _)
    have hcl_f : ((vn : ℝ) * (eh : ℝ)) / ((vd : ℝ) * (p1 : ℝ) * (p2 : ℝ)) ≤
        (pc i1 i2 : ℝ) := by
      have h0 := real_le_ceilDiv (vn * eh)
        (show 0 < vd * p1 * p2 from
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd2 hwn_pos) (by omega)) (by omega))
      have h1 : ((vn : ℝ) * (eh : ℝ)) / ((vd : ℝ) * (p1 : ℝ) * (p2 : ℝ)) ≤
          (Cert.ceilDiv (vn * eh) (vd * p1 * p2) : ℝ) := by
        simpa only [Nat.cast_mul, mul_assoc] using h0
      exact h1
    calc
      ((mertensD (p2 : ℝ) / mertensD w) / ((p1 : ℝ) * (p2 : ℝ))) *
          Real.exp ((mertensD (p2 : ℝ) / mertensD (p1 : ℝ)) * mertensM (p1 : ℝ) +
            mertensM (p2 : ℝ) - (mertensD (p2 : ℝ) / mertensD w - 1) * s₀)
        ≤ (((vn : ℝ) / (vd : ℝ)) / ((p1 : ℝ) * (p2 : ℝ))) * ((eh : ℝ) / (fpScale : ℝ)) := by
          rw [← hV2_eq]
          exact mul_le_mul_of_nonneg_left heh_ge
            (div_nonneg (div_nonneg (mertensD_pos _).le (mertensD_pos _).le) (by positivity))
      _ = ((vn : ℝ) * (eh : ℝ) / ((vd : ℝ) * (p1 : ℝ) * (p2 : ℝ))) / (fpScale : ℝ) := by ring
      _ ≤ (pc i1 i2 : ℝ) / (fpScale : ℝ) := div_le_div_of_nonneg_right hcl_f hS_pos.le
  -- Reindex P2 into (a, b) with a ∈ range (idx - 1), b ∈ range (a + 1), i1 = a + 2, i2 = b + 1
  set IdxPairs : Finset (ℕ × ℕ) :=
    (range (idx - 1)).biUnion (fun a ↦ (range (a + 2 - 1)).image (fun b ↦ (a + 2, b + 1)))
  have hbij_sum :
      ∑ pp ∈ (((range ⌈w⌉₊).filter Nat.Prime) ×ˢ ((range ⌈w⌉₊).filter Nat.Prime)).filter
          (fun pp ↦ pp.2 < pp.1 ∧ 3 ≤ pp.2),
        ((mertensD (pp.2 : ℝ) / mertensD w) / ((pp.1 : ℝ) * (pp.2 : ℝ))) *
          Real.exp ((mertensD (pp.2 : ℝ) / mertensD (pp.1 : ℝ)) * mertensM (pp.1 : ℝ) +
            mertensM (pp.2 : ℝ) - (mertensD (pp.2 : ℝ) / mertensD w - 1) * s₀) =
      ∑ ij ∈ IdxPairs,
        ((mertensD (smallPrimes18.getD ij.2 0 : ℝ) / mertensD w) /
          ((smallPrimes18.getD ij.1 0 : ℝ) * (smallPrimes18.getD ij.2 0 : ℝ))) *
          Real.exp ((mertensD (smallPrimes18.getD ij.2 0 : ℝ) /
              mertensD (smallPrimes18.getD ij.1 0 : ℝ)) *
              mertensM (smallPrimes18.getD ij.1 0 : ℝ) +
            mertensM (smallPrimes18.getD ij.2 0 : ℝ) -
            (mertensD (smallPrimes18.getD ij.2 0 : ℝ) / mertensD w - 1) * s₀) := by
    symm
    refine sum_nbij (fun ij ↦ (smallPrimes18.getD ij.1 0, smallPrimes18.getD ij.2 0)) ?_ ?_ ?_
      (fun _ _ ↦ rfl)
    · intro ⟨i1, i2⟩ hij
      simp only [IdxPairs, mem_biUnion, mem_range, mem_image, Prod.mk.injEq] at hij
      obtain ⟨a, ha, b, hb, rfl, rfl⟩ := hij
      refine mem_filter.mpr ⟨mem_product.mpr ?_,
        hmono_18 (b + 1) (a + 2) (by omega) (by omega),
        (hge3_iff (b + 1) (by omega)).mpr (by omega)⟩
      rw [hprimes_eq]
      exact ⟨mem_image.mpr ⟨a + 2, mem_range.mpr (by omega), rfl⟩,
        mem_image.mpr ⟨b + 1, mem_range.mpr (by omega), rfl⟩⟩
    · intro ⟨i1, i2⟩ h1 ⟨j1, j2⟩ h2 heq
      simp only [IdxPairs, mem_coe, mem_biUnion, mem_range, mem_image, Prod.mk.injEq] at h1 h2
      obtain ⟨a1, ha1, b1, hb1, rfl, rfl⟩ := h1
      obtain ⟨a2, ha2, b2, hb2, rfl, rfl⟩ := h2
      obtain ⟨he1, he2⟩ := Prod.mk.inj heq
      have h1' : a1 + 2 = a2 + 2 := by
        rcases lt_trichotomy (a1 + 2) (a2 + 2) with h | h | h
        · exact absurd he1 (ne_of_lt (hmono_18 _ _ h (by omega)))
        · exact h
        · exact absurd he1 (ne_of_gt (hmono_18 _ _ h (by omega)))
      have h2' : b1 + 1 = b2 + 1 := by
        rcases lt_trichotomy (b1 + 1) (b2 + 1) with h | h | h
        · exact absurd he2 (ne_of_lt (hmono_18 _ _ h (by omega)))
        · exact h
        · exact absurd he2 (ne_of_gt (hmono_18 _ _ h (by omega)))
      exact Prod.ext h1' h2'
    · intro ⟨p1, p2⟩ hpp
      obtain ⟨hp12, hp21, hp23⟩ := mem_filter.mp (mem_coe.mp hpp)
      rw [hprimes_eq] at hp12
      obtain ⟨i1, hi1, rfl⟩ := mem_image.mp (mem_product.mp hp12).1
      obtain ⟨i2, hi2, rfl⟩ := mem_image.mp (mem_product.mp hp12).2
      have hi1_lt := mem_range.mp hi1
      have hi2_lt := mem_range.mp hi2
      have hi2_ge1 : 1 ≤ i2 := (hge3_iff i2 (by omega)).mp hp23
      have hi21 : i2 < i1 := by
        by_contra! hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · omega
        · exact absurd hp21 (not_lt.mpr (hmono_18 i1 i2 hlt (by omega)).le)
      refine ⟨(i1, i2), mem_coe.mpr ?_, rfl⟩
      simp only [IdxPairs, mem_biUnion, mem_range, mem_image, Prod.mk.injEq]
      exact ⟨i1 - 2, by omega, i2 - 1, by omega, by omega, by omega⟩
  rw [hbij_sum]
  calc
    _ ≤ ∑ ij ∈ IdxPairs, (pc ij.1 ij.2 : ℝ) / (fpScale : ℝ) := by
        refine sum_le_sum fun ⟨i1, i2⟩ hij ↦ ?_
        simp only [IdxPairs, mem_biUnion, mem_range, mem_image, Prod.mk.injEq] at hij
        obtain ⟨a, ha, b, hb, rfl, rfl⟩ := hij
        exact hpc_le (by omega) (by omega) (by omega)
    _ = ((∑ a ∈ range (idx - 1), ∑ b ∈ range (a + 2 - 1), pc (a + 2) (b + 1) : ℕ) : ℝ) /
          (fpScale : ℝ) := by
        rw [← sum_div, Nat.cast_sum]
        congr 1
        simp only [IdxPairs]
        rw [sum_biUnion fun a1 _ a2 _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦ by
          obtain ⟨_, _, rfl⟩ := mem_image.mp h1
          obtain ⟨_, _, heq⟩ := mem_image.mp h2
          exact hne (by have := (Prod.mk.inj heq).1; omega)]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [sum_image fun b1 _ b2 _ h ↦ by have := (Prod.mk.inj h).2; omega, Nat.cast_sum]
    _ ≤ 33 / 100 := by
        rw [hS_eq]
        have : ((∑ a ∈ range (idx - 1), ∑ b ∈ range (a + 2 - 1),
            pc (a + 2) (b + 1) : ℕ) : ℝ) < 330000 := by exact_mod_cast htot_eq
        linarith

/-- Computable subinterval cover verifying `(1/16) max(0, sMax/s - 1) e^s + ρ max(1, (μ/s) e^{s-μ})`
is `< 1` on `[20 i₀ / 1000, 20 (i₀ + n) / 1000]` (with `(sMax, μ)` scaled by `1000` and `ρ` by
`100`). -/
private def checkSieveIntervalCover (sMaxK muK rhoPct i0 count : ℕ) : Bool :=
  (List.range count).all fun k ↦
    let a := 20 * (i0 + k)
    let b := 20 * (i0 + k + 1)
    let t1 :=
      if a < sMaxK then Cert.ceilDiv ((sMaxK - a) * expIntHi ((b * 1000 : ℕ) : ℤ)) (16 * a)
      else 0
    let t2 :=
      if a < muK then
        Cert.ceilDiv (rhoPct * muK * expIntHi (((b : ℤ) - (muK : ℤ)) * 1000)) (100 * a)
      else rhoPct * 10000
    decide (0 < a) && decide (t1 + t2 < fpScale)

private lemma sieve_w_lt_z_cover {sMaxK muK rhoPct i0 count : ℕ} (hmu : 1000 < muK)
    (hcount_pos : 0 < count)
    (hcover : checkSieveIntervalCover sMaxK muK rhoPct i0 count = true)
    {sh s0 : ℝ} (hsh_lo : ((20 * i0 : ℕ) : ℝ) / 1000 ≤ sh)
    (hsh_hi : sh ≤ ((20 * (i0 + count) : ℕ) : ℝ) / 1000)
    (hs0_sh : sh ≤ s0) (hs0_hi : s0 ≤ (sMaxK : ℝ) / 1000)
    (hs0_mu : (muK : ℝ) / 1000 ≤ s0) :
    ((1 : ℝ) / 16) * (s0 / sh - 1) * Real.exp sh +
      ((rhoPct : ℝ) / 100) * (s0 / sh) * Real.exp (sh - s0) < 1 := by
  have hS_pos : (0 : ℝ) < (fpScale : ℝ) := by unfold fpScale; norm_num
  have hS_eq : (fpScale : ℝ) = 1000000 := by unfold fpScale; norm_num
  -- Monotonicity: t ↦ t * exp(-t) is antitone on [1, ∞)
  have hte_anti {t₁ t₂ : ℝ} (ht₁ : 1 ≤ t₁) (h12 : t₁ ≤ t₂) :
      t₂ * Real.exp (-t₂) ≤ t₁ * Real.exp (-t₁) := by
    have := Real.add_one_le_exp (t₂ - t₁)
    have hmul : t₂ ≤ t₁ * Real.exp (t₂ - t₁) := by
      have h1 : t₁ * (1 + (t₂ - t₁)) ≤ t₁ * Real.exp (t₂ - t₁) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 : t₂ ≤ t₁ * (1 + (t₂ - t₁)) := by nlinarith
      linarith
    have := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-t₂)).le
    rwa [mul_assoc, ← Real.exp_add, show t₂ - t₁ + -t₂ = -t₁ by ring] at this
  -- Pick subinterval k ∈ range count containing sh
  let k_raw : ℕ := ⌊(sh * 1000 - ((20 * i0 : ℕ) : ℝ)) / 20⌋₊
  let k : ℕ := min k_raw (count - 1)
  have hk_lt : k < count := by omega
  set a := 20 * (i0 + k)
  set b := 20 * (i0 + k + 1)
  have hsh_ab : (a : ℝ) / 1000 ≤ sh ∧ sh ≤ (b : ℝ) / 1000 := by
    have hnn : 0 ≤ (sh * 1000 - ((20 * i0 : ℕ) : ℝ)) / 20 := by
      have hlo' := mul_le_mul_of_nonneg_right hsh_lo (by norm_num : (0 : ℝ) ≤ 1000)
      rw [div_mul_cancel₀ _ (by norm_num)] at hlo'
      exact div_nonneg (sub_nonneg.mpr hlo') (by norm_num)
    refine ⟨?_, ?_⟩
    · have hkle : (k : ℝ) ≤ (k_raw : ℝ) := by exact_mod_cast min_le_left k_raw (count - 1)
      have hfl : (k_raw : ℝ) ≤ (sh * 1000 - ((20 * i0 : ℕ) : ℝ)) / 20 := Nat.floor_le hnn
      simp only [a]; push_cast at hfl ⊢; linarith
    · by_cases hlt : k_raw < count - 1
      · have hkeq : k = k_raw := min_eq_left hlt.le
        have hfl : (sh * 1000 - ((20 * i0 : ℕ) : ℝ)) / 20 < (k_raw : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have h20 : ((20 * i0 : ℕ) : ℝ) = 20 * (i0 : ℝ) := by push_cast; ring
        have hb : (b : ℝ) = 20 * ((i0 : ℝ) + (k_raw : ℝ) + 1) := by
          simp only [b, hkeq]; push_cast; ring
        rw [h20] at hfl; rw [hb]; linarith
      · have hkeq : k = count - 1 := min_eq_right (by omega)
        have hbc : i0 + k + 1 = i0 + count := by omega
        simp only [b, hbc]; exact hsh_hi
  have hitem := List.all_eq_true.mp hcover k (List.mem_range.mpr hk_lt)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hitem
  obtain ⟨ha_pos, hsum_lt⟩ := hitem
  have hsh_pos : 0 < sh := lt_of_lt_of_le (by positivity) hsh_ab.1
  -- Bound first term
  set t1 := if a < sMaxK then Cert.ceilDiv ((sMaxK - a) * expIntHi ((b * 1000 : ℕ) : ℤ)) (16 * a)
    else 0
  have ht1_bd : ((1 : ℝ) / 16) * (s0 / sh - 1) * Real.exp sh ≤ (t1 : ℝ) / (fpScale : ℝ) := by
    have hsub_nn : 0 ≤ s0 / sh - 1 := by
      rw [sub_nonneg, one_le_div hsh_pos]; exact hs0_sh
    by_cases hlt : a < sMaxK
    · simp only [t1, if_pos hlt]
      have hrat : s0 / sh - 1 ≤ ((sMaxK - a : ℕ) : ℝ) / (a : ℝ) := by
        have h1 : s0 / sh ≤ ((sMaxK : ℝ) / 1000) / ((a : ℝ) / 1000) :=
          div_le_div₀ (by positivity) hs0_hi (by positivity) hsh_ab.1
        have h2 : ((sMaxK : ℝ) / 1000) / ((a : ℝ) / 1000) - 1 =
            ((sMaxK - a : ℕ) : ℝ) / (a : ℝ) := by
          have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
          rw [Nat.cast_sub hlt.le]; field_simp
        linarith
      have hexp : Real.exp sh ≤ (expIntHi ((b * 1000 : ℕ) : ℤ) : ℝ) / (fpScale : ℝ) := by
        rw [le_div_iff₀ hS_pos, mul_comm]
        have hle : sh ≤ (((b * 1000 : ℕ) : ℤ) : ℝ) / (fpScale : ℝ) := by
          rw [hS_eq]; push_cast; linarith [hsh_ab.2]
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hS_pos.le).trans (le_expIntHi _)
      have hcl := real_le_ceilDiv ((sMaxK - a) * expIntHi ((b * 1000 : ℕ) : ℤ))
        (show 0 < 16 * a by omega)
      push_cast at hcl
      calc
        ((1 : ℝ) / 16) * (s0 / sh - 1) * Real.exp sh
          ≤ ((1 : ℝ) / 16) * (((sMaxK - a : ℕ) : ℝ) / (a : ℝ)) *
              ((expIntHi ((b * 1000 : ℕ) : ℤ) : ℝ) / (fpScale : ℝ)) := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hrat hexp (Real.exp_pos _).le (by positivity)) (by norm_num)
        _ = (((sMaxK - a : ℕ) : ℝ) * (expIntHi ((b * 1000 : ℕ) : ℤ) : ℝ) /
              (16 * (a : ℝ))) / (fpScale : ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hcl hS_pos.le
    · have hs0_eq : s0 / sh - 1 = 0 := by
        have : (sMaxK : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show sMaxK ≤ a by omega)
        have : s0 ≤ sh := by linarith [hsh_ab.1]
        have : s0 / sh ≤ 1 := div_le_one_of_le₀ this hsh_pos.le
        linarith
      simp only [t1, if_neg hlt, hs0_eq, mul_zero, zero_mul, Nat.cast_zero, zero_div, le_rfl]
  -- Bound second term via t * exp(-t) decreasing on [1, ∞)
  set t2 := if a < muK then
      Cert.ceilDiv (rhoPct * muK * expIntHi (((b : ℤ) - (muK : ℤ)) * 1000)) (100 * a)
    else rhoPct * 10000
  have ht2_bd : ((rhoPct : ℝ) / 100) * (s0 / sh) * Real.exp (sh - s0) ≤
      (t2 : ℝ) / (fpScale : ℝ) := by
    have hmu1 : (1 : ℝ) < (muK : ℝ) / 1000 := by
      have : (1000 : ℝ) < (muK : ℝ) := by exact_mod_cast hmu
      linarith
    have hrew : (s0 / sh) * Real.exp (sh - s0) =
        (Real.exp sh / sh) * (s0 * Real.exp (-s0)) := by
      rw [show sh - s0 = sh + -s0 by ring, Real.exp_add]; ring
    by_cases hlt : a < muK
    · simp only [t2, if_pos hlt]
      have hunif : (s0 / sh) * Real.exp (sh - s0) ≤
          ((muK : ℝ) / (a : ℝ)) * Real.exp (((b : ℝ) - (muK : ℝ)) / 1000) := by
        by_cases hsh_mu : sh ≤ (muK : ℝ) / 1000
        · rw [hrew]
          calc
            (Real.exp sh / sh) * (s0 * Real.exp (-s0))
              ≤ (Real.exp sh / sh) * (((muK : ℝ) / 1000) * Real.exp (-((muK : ℝ) / 1000))) :=
                mul_le_mul_of_nonneg_left (hte_anti hmu1.le hs0_mu) (by positivity)
            _ = (((muK : ℝ) / 1000) / sh) * Real.exp (sh - (muK : ℝ) / 1000) := by
                rw [show sh - (muK : ℝ) / 1000 = sh + -((muK : ℝ) / 1000) by ring, Real.exp_add]
                ring
            _ ≤ (((muK : ℝ) / 1000) / ((a : ℝ) / 1000)) *
                  Real.exp (((b : ℝ) - (muK : ℝ)) / 1000) :=
                mul_le_mul
                  (div_le_div_of_nonneg_left (by positivity) (by positivity) hsh_ab.1)
                  (Real.exp_le_exp.mpr (by linarith [hsh_ab.2]))
                  (Real.exp_pos _).le (by positivity)
            _ = ((muK : ℝ) / (a : ℝ)) * Real.exp (((b : ℝ) - (muK : ℝ)) / 1000) := by
                congr 1; field_simp
        · rw [hrew]
          have h1 : (Real.exp sh / sh) * (s0 * Real.exp (-s0)) ≤ 1 := by
            calc
              _ ≤ (Real.exp sh / sh) * (sh * Real.exp (-sh)) :=
                  mul_le_mul_of_nonneg_left (hte_anti (by linarith) hs0_sh) (by positivity)
              _ = 1 := by
                  rw [div_mul_eq_mul_div, mul_comm (Real.exp sh), mul_assoc,
                    ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, div_self hsh_pos.ne']
          exact h1.trans (one_le_mul_of_one_le_of_one_le
            ((one_le_div (by positivity)).mpr (by exact_mod_cast hlt.le))
            (Real.one_le_exp (by linarith [hsh_ab.2])))
      have hexp : Real.exp (((b : ℝ) - (muK : ℝ)) / 1000) ≤
          (expIntHi (((b : ℤ) - (muK : ℤ)) * 1000) : ℝ) / (fpScale : ℝ) := by
        rw [le_div_iff₀ hS_pos, mul_comm]
        have heq_e : ((b : ℝ) - (muK : ℝ)) / 1000 =
            (((((b : ℤ) - (muK : ℤ)) * 1000 : ℤ) : ℝ)) / (fpScale : ℝ) := by
          rw [hS_eq]; push_cast; ring
        rw [heq_e]; exact le_expIntHi _
      have hcl := real_le_ceilDiv
        (rhoPct * muK * expIntHi (((b : ℤ) - (muK : ℤ)) * 1000))
        (show 0 < 100 * a by omega)
      push_cast at hcl
      calc
        ((rhoPct : ℝ) / 100) * (s0 / sh) * Real.exp (sh - s0)
          ≤ ((rhoPct : ℝ) / 100) * (((muK : ℝ) / (a : ℝ)) *
              ((expIntHi (((b : ℤ) - (muK : ℤ)) * 1000) : ℝ) / (fpScale : ℝ))) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (hunif.trans (mul_le_mul_of_nonneg_left hexp (by positivity))) (by positivity)
        _ = ((rhoPct : ℝ) * (muK : ℝ) * (expIntHi (((b : ℤ) - (muK : ℤ)) * 1000) : ℝ) /
              (100 * (a : ℝ))) / (fpScale : ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hcl hS_pos.le
    · simp only [t2, if_neg hlt]
      have hsh1 : 1 ≤ sh := by
        have : (muK : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show muK ≤ a by omega)
        linarith [hsh_ab.1]
      have hle1 : (s0 / sh) * Real.exp (sh - s0) ≤ 1 := by
        rw [hrew]
        calc
          _ ≤ (Real.exp sh / sh) * (sh * Real.exp (-sh)) :=
              mul_le_mul_of_nonneg_left (hte_anti hsh1 hs0_sh) (by positivity)
          _ = 1 := by
              rw [div_mul_eq_mul_div, mul_comm (Real.exp sh), mul_assoc,
                ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, div_self hsh_pos.ne']
      rw [mul_assoc, hS_eq]; push_cast
      have : (rhoPct : ℝ) / 100 * ((s0 / sh) * Real.exp (sh - s0)) ≤ (rhoPct : ℝ) / 100 :=
        mul_le_of_le_one_right (by positivity) hle1
      linarith
  have htot : (t1 : ℝ) / (fpScale : ℝ) + (t2 : ℝ) / (fpScale : ℝ) < 1 := by
    rw [← add_div, div_lt_one hS_pos]; exact_mod_cast hsum_lt
  linarith

/-- Helper: if `z ≥ 3`, `D > z`, and `D ^ (1/4) < z`, then `e^γ D(z) log D < 4 * (1032 / 1000)`. -/
private lemma shat_lt_four_kappa_of_w_lt_z {z : ℕ} {D : ℝ} (hz : 3 ≤ z) (hD : (z : ℝ) < D)
    (hwz : D ^ (1 / 4 : ℝ) < (z : ℝ))
    (hkap : ∀ p : ℕ, p.Prime → 3 ≤ p → mertensM (p : ℝ) < 1032 / 1000) :
    Real.exp Real.eulerMascheroniConstant * mertensD (z : ℝ) * Real.log D <
      4 * (1032 / 1000 : ℝ) := by
  have hD_pos : 0 < D := lt_trans (by positivity) hD
  set w := D ^ (1 / 4 : ℝ)
  have hw_pos : 0 < w := by positivity
  have hlogD : Real.log D = 4 * Real.log w := by
    have : D = w ^ (4 : ℕ) := by
      dsimp only [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num
    rw [this, Real.log_pow]; push_cast; rfl
  by_cases hw3 : w ≤ 3
  · have hDz : mertensD (z : ℝ) ≤ 1 / 2 :=
      (mertensD_anti (show (3 : ℝ) ≤ (z : ℝ) by exact_mod_cast hz)).trans (by
        unfold mertensD; rw [show ⌈(3 : ℝ)⌉₊ = 3 by norm_num]
        have : (range 3).filter Nat.Prime = {2} := by decide
        rw [this, prod_singleton]; norm_num)
    have hlw : Real.log w ≤ Real.log 3 := Real.log_le_log hw_pos hw3
    have hlogD_pos : 0 < Real.log D :=
      Real.log_pos (lt_trans (by exact_mod_cast (show 1 < z by omega)) hD)
    calc
      Real.exp Real.eulerMascheroniConstant * mertensD (z : ℝ) * Real.log D
        ≤ (178108 / 100000) * (1 / 2) * (4 * (1098612289 / 1000000000)) :=
          mul_le_mul
            (mul_le_mul exp_eulerMascheroni_bounds.2.le hDz (mertensD_pos _).le (by norm_num))
            (by rw [hlogD]; linarith [log_three_tight.2]) hlogD_pos.le (by norm_num)
      _ < 4 * (1032 / 1000 : ℝ) := by norm_num
  · push Not at hw3
    -- Let p ≥ 5 be the least prime ≥ ⌈w⌉₊
    obtain ⟨p, hpw, hp_pr⟩ := Nat.exists_infinite_primes ⌈w⌉₊
    have hp_ge_w : w ≤ (p : ℝ) := (Nat.le_ceil w).trans (by exact_mod_cast hpw)
    -- Better: pick minimal such p so D(w) = D(p)
    let p₀ := Nat.find (Nat.exists_infinite_primes ⌈w⌉₊)
    have hp₀_spec := Nat.find_spec (Nat.exists_infinite_primes ⌈w⌉₊)
    have hp₀_ge : w ≤ (p₀ : ℝ) := (Nat.le_ceil w).trans (by exact_mod_cast hp₀_spec.1)
    have hp₀_3 : 3 ≤ p₀ := by
      have : (3 : ℝ) < (p₀ : ℝ) := lt_of_lt_of_le hw3 hp₀_ge
      exact_mod_cast (show 3 ≤ p₀ by
        by_contra! h; have : (p₀ : ℝ) ≤ 2 := by exact_mod_cast (show p₀ ≤ 2 by omega)
        linarith)
    have hDw_eq : mertensD w = mertensD (p₀ : ℝ) := by
      unfold mertensD; rw [Nat.ceil_natCast]
      congr 1; ext q; simp only [mem_filter, mem_range]
      refine ⟨fun ⟨hq, hqpr⟩ ↦ ⟨lt_of_lt_of_le hq hp₀_spec.1, hqpr⟩, fun ⟨hq, hqpr⟩ ↦ ⟨?_, hqpr⟩⟩
      by_contra! hge
      exact Nat.find_min (Nat.exists_infinite_primes ⌈w⌉₊) hq ⟨hge, hqpr⟩
    have hDz_le : mertensD (z : ℝ) ≤ mertensD (p₀ : ℝ) :=
      hDw_eq ▸ mertensD_anti hwz.le
    have hlw_le : Real.log w ≤ Real.log (p₀ : ℝ) := Real.log_le_log hw_pos hp₀_ge
    calc
      Real.exp Real.eulerMascheroniConstant * mertensD (z : ℝ) * Real.log D
        = 4 * (Real.exp Real.eulerMascheroniConstant * mertensD (z : ℝ) * Real.log w) := by
          rw [hlogD]; ring
      _ ≤ 4 * mertensM (p₀ : ℝ) := by
          unfold mertensM
          refine mul_le_mul_of_nonneg_left (mul_le_mul
            (mul_le_mul_of_nonneg_left hDz_le (Real.exp_pos _).le) hlw_le
            (Real.log_pos (by linarith)).le
            (mul_nonneg (Real.exp_pos _).le (mertensD_pos _).le)) (by norm_num)
      _ < 4 * (1032 / 1000 : ℝ) := mul_lt_mul_of_pos_left (hkap p₀ hp₀_spec.2 hp₀_3) (by norm_num)

/-- Case 1 (`w = D ^ (1/4) ≤ 5`, `w < z`) inequality for `sieveErr_decay` Step 1. -/
private lemma sieve_case1_w_le_five {z : ℕ} {D : ℝ} (hz3 : 2 < z) (hD : (z : ℝ) < D)
    (hw5 : D ^ (1 / 4 : ℝ) ≤ 5) (hwlt : D ^ (1 / 4 : ℝ) < (z : ℝ))
    (hz84 : ∀ z : ℕ, 6 ≤ z → 84 / 100 < mertensM (z : ℝ)) :
    let w := D ^ (1 / 4 : ℝ)
    let sh := Real.exp Real.eulerMascheroniConstant * mertensD (z : ℝ) * Real.log D
    let s₀ := Real.exp Real.eulerMascheroniConstant * mertensD w * Real.log D
    ((1 : ℝ) / 16) * (s₀ / sh - 1) * Real.exp sh ≤ 1 := by
  intro w sh s₀
  have hS_eq : (fpScale : ℝ) = 1000000 := by unfold fpScale; norm_num
  have hD_pos : 0 < D := lt_trans (by positivity) hD
  have hw_pos : 0 < w := by positivity
  have hDw_pos : 0 < mertensD w := mertensD_pos w
  have hDz_pos : 0 < mertensD (z : ℝ) := mertensD_pos (z : ℝ)
  have hlogD_pos : 0 < Real.log D :=
    Real.log_pos (lt_trans (by exact_mod_cast (show 1 < z by omega)) hD)
  have hsh_pos : 0 < sh := mul_pos (mul_pos (Real.exp_pos _) hDz_pos) hlogD_pos
  have hratio_eq : mertensD w / mertensD (z : ℝ) = s₀ / sh := by
    dsimp only [s₀, sh]; field_simp
  have hD_pow : D = w ^ (4 : ℕ) := by
    dsimp only [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num
  have hD_le625 : D ≤ 625 := by
    rw [hD_pow]; exact (pow_le_pow_left₀ hw_pos.le hw5 4).trans (by norm_num)
  have hF_anti {A a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
      (hquad : ∀ t ∈ Set.Icc a b, -t ^ 2 + A * t - A ≤ 0) :
      (A / b - 1) * Real.exp b ≤ (A / a - 1) * Real.exp a := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · let F (t : ℝ) : ℝ := (A / t - 1) * Real.exp t
      have hdF : ∀ t ∈ Set.Icc a b,
          HasDerivAt F ((-t ^ 2 + A * t - A) / t ^ 2 * Real.exp t) t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
        have h1 : HasDerivAt (fun u ↦ A / u - 1) (-A / t ^ 2) t := by
          have h0 := ((hasDerivAt_inv ht_pos.ne').const_mul A).sub_const 1
          have heqf : (fun u : ℝ ↦ A * u⁻¹ - 1) = (fun u : ℝ ↦ A / u - 1) := by
            ext u; rw [div_eq_mul_inv]
          have heqd : A * (-(t ^ 2)⁻¹) = -A / t ^ 2 := by ring
          rwa [heqf, heqd] at h0
        have h2 := h1.mul (Real.hasDerivAt_exp t)
        have heqd2 : -A / t ^ 2 * Real.exp t + (A / t - 1) * Real.exp t =
            (-t ^ 2 + A * t - A) / t ^ 2 * Real.exp t := by
          have hne : t ≠ 0 := ht_pos.ne'; field_simp; ring
        rwa [heqd2] at h2
      obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope F hlt
        (fun t ht ↦ (hdF t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hdF t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      have hd_neg : (F b - F a) / (b - a) ≤ 0 := by
        rw [hsl.symm.trans (hdF c (Set.Ioo_subset_Icc_self hc)).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg (hquad c (Set.Ioo_subset_Icc_self hc))
            (sq_nonneg c)) (Real.exp_pos c).le
      have := mul_nonpos_of_nonpos_of_nonneg hd_neg (sub_pos.mpr hlt).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at this
      dsimp only [F] at this; linarith
  have he84 : Real.exp (84 / 100 : ℝ) < 232 / 100 := by
    have hd : expIntHi 840000 < 2320000 := by decide
    have hd' : (expIntHi 840000 : ℝ) < 2320000 := by exact_mod_cast hd
    have he := le_expIntHi 840000; rw [hS_eq] at he
    rw [show (84 / 100 : ℝ) = (840000 : ℤ) / 1000000 by push_cast; norm_num]; linarith
  have heg_hi := exp_eulerMascheroni_bounds.2
  have hl2_hi := log_two_tight.2
  have hl3_hi := log_three_tight.2
  have hl5_hi := log_five_tight.2
  by_cases hz6 : 6 ≤ z
  · have hsh84 : (84 / 100 : ℝ) < sh :=
      lt_trans (hz84 z hz6) (mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) hD)
        (by positivity))
    by_cases hw2 : w ≤ 2
    · have hD16 : D ≤ 16 := by
        rw [hD_pow]; exact (pow_le_pow_left₀ hw_pos.le hw2 4).trans (by norm_num)
      have hlD : Real.log D ≤ 4 * Real.log 2 := by
        have h16 : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
        exact (Real.log_le_log hD_pos hD16).trans_eq h16
      have hs₀_le : s₀ ≤ 494 / 100 :=
        (mul_le_mul (mul_le_mul heg_hi.le (mertensD_le_one w) hDw_pos.le (by norm_num))
          hlD hlogD_pos.le (by norm_num)).trans (by linarith)
      have hDz6 : mertensD (z : ℝ) ≤ 4 / 15 :=
        (mertensD_anti (show (6 : ℝ) ≤ (z : ℝ) by exact_mod_cast hz6)).trans (by
          unfold mertensD; rw [show ⌈(6 : ℝ)⌉₊ = 6 by norm_num]
          rw [show (range 6).filter Nat.Prime = {2, 3, 5} by decide]; norm_num)
      have hsh_le : sh ≤ 135 / 100 :=
        (mul_le_mul (mul_le_mul heg_hi.le hDz6 hDz_pos.le (by norm_num))
          hlD hlogD_pos.le (by norm_num)).trans (by linarith)
      have h1 : (s₀ / sh - 1) * Real.exp sh ≤
          ((494 / 100 : ℝ) / (84 / 100) - 1) * Real.exp (84 / 100) :=
        (mul_le_mul_of_nonneg_right
          (sub_le_sub_right (div_le_div_of_nonneg_right hs₀_le hsh_pos.le) 1)
          (Real.exp_pos _).le).trans
          (hF_anti (by norm_num) hsh84.le fun t ht ↦ by nlinarith [ht.1, ht.2])
      linarith
    · push Not at hw2
      have hs₀_le4 : s₀ ≤ 4 := by
        by_cases hw3 : w ≤ 3
        · have hDw2 : mertensD w ≤ 1 / 2 := by
            have hsub : ({2} : Finset ℕ) ⊆ (range ⌈w⌉₊).filter Nat.Prime :=
              singleton_subset_iff.mpr (mem_filter.mpr
                ⟨mem_range.mpr (Nat.lt_ceil.mpr (by norm_num; linarith)), by decide⟩)
            unfold mertensD; rw [← prod_sdiff hsub]
            rw [show ∏ p ∈ ({2} : Finset ℕ), (1 - (1 : ℝ) / p) = 1 / 2 by norm_num]
            exact mul_le_of_le_one_left (by norm_num) (prod_le_one₀
              (fun q hq ↦ by
                have hq2 : (2 : ℝ) ≤ q := by
                  exact_mod_cast (mem_filter.mp (sdiff_subset hq)).2.two_le
                exact sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)))
              (fun q _ ↦ by linarith [show (0 : ℝ) ≤ 1 / q by positivity]))
          have hD81 : D ≤ 81 := by
            rw [hD_pow]; exact (pow_le_pow_left₀ hw_pos.le hw3 4).trans (by norm_num)
          have hlD : Real.log D ≤ 4 * Real.log 3 := by
            have h81 : Real.log 81 = 4 * Real.log 3 := by
              rw [show (81 : ℝ) = (3 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
            exact (Real.log_le_log hD_pos hD81).trans_eq h81
          exact (mul_le_mul (mul_le_mul heg_hi.le hDw2 hDw_pos.le (by norm_num))
            hlD hlogD_pos.le (by norm_num)).trans (by linarith)
        · push Not at hw3
          have hDw3 : mertensD w ≤ 1 / 3 := by
            have hsub : ({2, 3} : Finset ℕ) ⊆ (range ⌈w⌉₊).filter Nat.Prime := by
              intro p hp; simp only [mem_insert, mem_singleton] at hp
              rcases hp with rfl | rfl <;>
                exact mem_filter.mpr
                  ⟨mem_range.mpr (Nat.lt_ceil.mpr (by norm_num; linarith)), by decide⟩
            unfold mertensD; rw [← prod_sdiff hsub]
            rw [show ∏ p ∈ ({2, 3} : Finset ℕ), (1 - (1 : ℝ) / p) = 1 / 3 by norm_num]
            exact mul_le_of_le_one_left (by norm_num) (prod_le_one₀
              (fun q hq ↦ by
                have hq2 : (2 : ℝ) ≤ q := by
                  exact_mod_cast (mem_filter.mp (sdiff_subset hq)).2.two_le
                exact sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)))
              (fun q _ ↦ by linarith [show (0 : ℝ) ≤ 1 / q by positivity]))
          have hlD : Real.log D ≤ 4 * Real.log 5 := by
            have h625 : Real.log 625 = 4 * Real.log 5 := by
              rw [show (625 : ℝ) = (5 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
            exact (Real.log_le_log hD_pos hD_le625).trans_eq h625
          exact (mul_le_mul (mul_le_mul heg_hi.le hDw3 hDw_pos.le (by norm_num))
            hlD hlogD_pos.le (by norm_num)).trans (by linarith)
      have h1 : (s₀ / sh - 1) * Real.exp sh ≤ ((4 : ℝ) / (84 / 100) - 1) * Real.exp (84 / 100) :=
        (mul_le_mul_of_nonneg_right
          (sub_le_sub_right (div_le_div_of_nonneg_right hs₀_le4 hsh_pos.le) 1)
          (Real.exp_pos _).le).trans
          (hF_anti (by norm_num) hsh84.le fun t _ ↦ by linarith [sq_nonneg (t - 2)])
      linarith
  · rw [← hratio_eq]
    have hz_cases : z = 3 ∨ z = 4 ∨ z = 5 := by omega
    have hD3 : mertensD (3 : ℝ) = 1 / 2 := by
      unfold mertensD; rw [show ⌈(3 : ℝ)⌉₊ = 3 by norm_num]
      rw [show (range 3).filter Nat.Prime = {2} by decide]; norm_num
    have hD45 : mertensD (4 : ℝ) = 1 / 3 ∧ mertensD (5 : ℝ) = 1 / 3 := by
      refine ⟨?_, ?_⟩
      · unfold mertensD; rw [show ⌈(4 : ℝ)⌉₊ = 4 by norm_num]
        rw [show (range 4).filter Nat.Prime = {2, 3} by decide]; norm_num
      · unfold mertensD; rw [show ⌈(5 : ℝ)⌉₊ = 5 by norm_num]
        rw [show (range 5).filter Nat.Prime = {2, 3} by decide]; norm_num
    have hprod_le {r E : ℝ} (hr : mertensD w / mertensD (z : ℝ) - 1 ≤ r)
        (hE : Real.exp sh ≤ E) (hE0 : 0 ≤ E) (h16 : r * E ≤ 16) :
        (1 / 16 : ℝ) * (mertensD w / mertensD (z : ℝ) - 1) * Real.exp sh ≤ 1 := by
      by_cases hnn : 0 ≤ mertensD w / mertensD (z : ℝ) - 1
      · linarith [mul_le_mul hr hE (Real.exp_pos _).le (hnn.trans hr)]
      · have := hE0
        have hneg : mertensD w / mertensD (z : ℝ) - 1 ≤ 0 := by linarith
        linarith [mul_nonpos_of_nonpos_of_nonneg hneg (Real.exp_pos sh).le]
    by_cases hw2 : w ≤ 2
    · have hD16 : D ≤ 16 := by
        rw [hD_pow]; exact (pow_le_pow_left₀ hw_pos.le hw2 4).trans (by norm_num)
      have hlD : Real.log D ≤ 4 * Real.log 2 := by
        have h16 : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
        exact (Real.log_le_log hD_pos hD16).trans_eq h16
      have hDw1 : mertensD w ≤ 1 := mertensD_le_one w
      rcases hz_cases with rfl | h45
      · have hsh_ub : sh ≤ (2470000 : ℤ) / 1000000 := by
          dsimp only [sh]; rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, hD3]
          have h1 : Real.exp Real.eulerMascheroniConstant * (1 / 2) ≤ 178108 / 200000 := by
            linarith
          exact (mul_le_mul h1 hlD hlogD_pos.le (by norm_num)).trans (by push_cast; linarith)
        have hexp : Real.exp sh ≤ 12 := by
          have hd : expIntHi 2470000 < 12 * fpScale := by decide
          have hd' : (expIntHi 2470000 : ℝ) < 12 * 1000000 := by rw [← hS_eq]; exact_mod_cast hd
          have he := le_expIntHi 2470000; rw [hS_eq] at he
          linarith [Real.exp_le_exp.mpr hsh_ub]
        exact hprod_le (r := 1) (E := 12)
          (by rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, hD3]; linarith)
          hexp (by norm_num) (by norm_num)
      · have hDz_eq : mertensD (z : ℝ) = 1 / 3 := by
          rcases h45 with rfl | rfl; exacts [by simpa using hD45.1, by simpa using hD45.2]
        have hsh_ub : sh ≤ (1650000 : ℤ) / 1000000 := by
          dsimp only [sh]; rw [hDz_eq]
          have h1 : Real.exp Real.eulerMascheroniConstant * (1 / 3) ≤ 178108 / 300000 := by
            linarith
          exact (mul_le_mul h1 hlD hlogD_pos.le (by norm_num)).trans (by push_cast; linarith)
        have hexp : Real.exp sh ≤ 6 := by
          have hd : expIntHi 1650000 < 6 * fpScale := by decide
          have hd' : (expIntHi 1650000 : ℝ) < 6 * 1000000 := by rw [← hS_eq]; exact_mod_cast hd
          have he := le_expIntHi 1650000; rw [hS_eq] at he
          linarith [Real.exp_le_exp.mpr hsh_ub]
        exact hprod_le (r := 2) (E := 6) (by rw [hDz_eq]; linarith) hexp (by norm_num) (by norm_num)
    · push Not at hw2
      have hDw2 : mertensD w ≤ 1 / 2 := by
        have hsub : ({2} : Finset ℕ) ⊆ (range ⌈w⌉₊).filter Nat.Prime :=
          singleton_subset_iff.mpr (mem_filter.mpr
            ⟨mem_range.mpr (Nat.lt_ceil.mpr (by norm_num; linarith)), by decide⟩)
        unfold mertensD; rw [← prod_sdiff hsub]
        rw [show ∏ p ∈ ({2} : Finset ℕ), (1 - (1 : ℝ) / p) = 1 / 2 by norm_num]
        exact mul_le_of_le_one_left (by norm_num) (prod_le_one₀
          (fun q hq ↦ by
            have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (mem_filter.mp (sdiff_subset hq)).2.two_le
            exact sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)))
          (fun q _ ↦ by linarith [show (0 : ℝ) ≤ 1 / q by positivity]))
      by_cases hw3 : w ≤ 3
      · have hD81 : D ≤ 81 := by
          rw [hD_pow]; exact (pow_le_pow_left₀ hw_pos.le hw3 4).trans (by norm_num)
        have hlD : Real.log D ≤ 4 * Real.log 3 := by
          have h81 : Real.log 81 = 4 * Real.log 3 := by
            rw [show (81 : ℝ) = (3 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
          exact (Real.log_le_log hD_pos hD81).trans_eq h81
        rcases hz_cases with rfl | h45
        · exact hprod_le (r := 0) (E := Real.exp sh)
            (by rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, hD3]; linarith)
            le_rfl (Real.exp_pos _).le (by norm_num)
        · have hDz_eq : mertensD (z : ℝ) = 1 / 3 := by
            rcases h45 with rfl | rfl; exacts [by simpa using hD45.1, by simpa using hD45.2]
          have hsh_ub : sh ≤ (2610000 : ℤ) / 1000000 := by
            dsimp only [sh]; rw [hDz_eq]
            have h1 : Real.exp Real.eulerMascheroniConstant * (1 / 3) ≤ 178108 / 300000 := by
              linarith
            exact (mul_le_mul h1 hlD hlogD_pos.le (by norm_num)).trans (by push_cast; linarith)
          have hexp : Real.exp sh ≤ 14 := by
            have hd : expIntHi 2610000 < 14 * fpScale := by decide
            have hd' : (expIntHi 2610000 : ℝ) < 14 * 1000000 := by rw [← hS_eq]; exact_mod_cast hd
            have he := le_expIntHi 2610000; rw [hS_eq] at he
            linarith [Real.exp_le_exp.mpr hsh_ub]
          exact hprod_le (r := 1 / 2) (E := 14) (by rw [hDz_eq]; linarith)
            hexp (by norm_num) (by norm_num)
      · push Not at hw3
        have hDw3 : mertensD w ≤ 1 / 3 := by
          have hsub : ({2, 3} : Finset ℕ) ⊆ (range ⌈w⌉₊).filter Nat.Prime := by
            intro p hp; simp only [mem_insert, mem_singleton] at hp
            rcases hp with rfl | rfl <;>
              exact mem_filter.mpr
                ⟨mem_range.mpr (Nat.lt_ceil.mpr (by norm_num; linarith)), by decide⟩
          unfold mertensD; rw [← prod_sdiff hsub]
          rw [show ∏ p ∈ ({2, 3} : Finset ℕ), (1 - (1 : ℝ) / p) = 1 / 3 by norm_num]
          exact mul_le_of_le_one_left (by norm_num) (prod_le_one₀
            (fun q hq ↦ by
              have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (mem_filter.mp (sdiff_subset hq)).2.two_le
              exact sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)))
            (fun q _ ↦ by linarith [show (0 : ℝ) ≤ 1 / q by positivity]))
        have hDz3 : mertensD (z : ℝ) = 1 / 3 := by
          rcases hz_cases with rfl | rfl | rfl
          · norm_num at hwlt; linarith
          · simpa using hD45.1
          · simpa using hD45.2
        exact hprod_le (r := 0) (E := Real.exp sh) (by rw [hDz3]; linarith)
          le_rfl (Real.exp_pos _).le (by norm_num)

private noncomputable abbrev sieveShat (z : ℕ) (D : ℝ) : ℝ :=
  Real.exp Real.eulerMascheroniConstant * mertensD (z : ℝ) * Real.log D

/-- Exact algebraic identity (5.4) and composite-sum reduction for `sieveErr`. -/
private lemma sieveErr_comp_bound {z : ℕ} {D α C : ℝ} (hz : 3 ≤ z) (hD : (z : ℝ) < D) (_hC : 0 < C)
    (hih : ∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime →
      (p₁ : ℝ) < min (z : ℝ) (D ^ (1 / 4 : ℝ)) → p₂ < p₁ → 3 ≤ p₂ →
      sieveErr p₂ (D / ((p₁ : ℝ) * (p₂ : ℝ))) ≤
        C * mertensD (p₂ : ℝ) * Real.exp (-α * sieveShat p₂ (D / ((p₁ : ℝ) * (p₂ : ℝ))))) :
    let w := min (z : ℝ) (D ^ (1 / 4 : ℝ))
    let s₀ := Real.exp Real.eulerMascheroniConstant * mertensD w * Real.log D
    let V (u : ℝ) := mertensD u / mertensD w
    let P2w := (((range ⌈w⌉₊).filter Nat.Prime) ×ˢ ((range ⌈w⌉₊).filter Nat.Prime)).filter
      (fun pp ↦ pp.2 < pp.1 ∧ 3 ≤ pp.2)
    sieveErr z D ≤ (mertensD w - mertensD (z : ℝ)) +
      C * mertensD w * Real.exp (-α * s₀) *
        ∑ pp ∈ P2w, (V (pp.2 : ℝ) / ((pp.1 : ℝ) * (pp.2 : ℝ))) *
          Real.exp (α * ((V (pp.2 : ℝ) / V (pp.1 : ℝ)) * mertensM (pp.1 : ℝ) +
            mertensM (pp.2 : ℝ) - (V (pp.2 : ℝ) - 1) * s₀)) := by
  intro w s₀ V P2w
  have hD_pos : 0 < D := lt_trans (by positivity) hD
  have hDw_pos : 0 < mertensD w := mertensD_pos w
  obtain ⟨_, hrec⟩ := sieveErr_rec (by omega) hD
  rw [hrec]
  refine add_le_add_right ?_ _
  have hset_eq : (((range z).filter Nat.Prime) ×ˢ ((range z).filter Nat.Prime)).filter
        (fun pp ↦ (pp.1 : ℝ) < w ∧ pp.2 < pp.1 ∧ 3 ≤ pp.2) = P2w := by
    ext ⟨p₁, p₂⟩
    simp only [P2w, mem_filter, mem_product, mem_range, Nat.lt_ceil]
    have hwz : w ≤ (z : ℝ) := min_le_left _ _
    refine ⟨fun ⟨⟨⟨_, h1p⟩, ⟨_, h2p⟩⟩, h1w, h21, h23⟩ ↦
        ⟨⟨⟨h1w, h1p⟩, ⟨lt_trans (by exact_mod_cast h21) h1w, h2p⟩⟩, h21, h23⟩,
      fun ⟨⟨⟨h1w, h1p⟩, ⟨h2w, h2p⟩⟩, h21, h23⟩ ↦
        ⟨⟨⟨by exact_mod_cast lt_of_lt_of_le h1w hwz, h1p⟩,
          ⟨by exact_mod_cast lt_of_lt_of_le h2w hwz, h2p⟩⟩, h1w, h21, h23⟩⟩
  rw [hset_eq, mul_sum]
  refine sum_le_sum fun ⟨p₁, p₂⟩ hpp ↦ ?_
  obtain ⟨hp12, hp21, hp23⟩ := mem_filter.mp hpp
  have hp1 : p₁.Prime := (mem_filter.mp (mem_product.mp hp12).1).2
  have hp2 : p₂.Prime := (mem_filter.mp (mem_product.mp hp12).2).2
  have hp1w : (p₁ : ℝ) < w :=
    Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp (mem_product.mp hp12).1).1)
  have hib := hih p₁ p₂ hp1 hp2 hp1w hp21 hp23
  have hid54 : s₀ - sieveShat p₂ (D / ((p₁ : ℝ) * (p₂ : ℝ))) =
      (V (p₂ : ℝ) / V (p₁ : ℝ)) * mertensM (p₁ : ℝ) +
        mertensM (p₂ : ℝ) - (V (p₂ : ℝ) - 1) * s₀ := by
    have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp1.pos
    have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := Nat.cast_pos.mpr hp2.pos
    have hD1_ne : mertensD (p₁ : ℝ) ≠ 0 := (mertensD_pos _).ne'
    have hDw_ne : mertensD w ≠ 0 := hDw_pos.ne'
    simp only [s₀, sieveShat, V, mertensM]
    rw [Real.log_div hD_pos.ne' (mul_pos hp1_pos hp2_pos).ne',
      Real.log_mul hp1_pos.ne' hp2_pos.ne']
    field_simp; ring
  calc
    (1 : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)) * sieveErr p₂ (D / ((p₁ : ℝ) * (p₂ : ℝ)))
      ≤ (1 : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)) *
          (C * mertensD (p₂ : ℝ) * Real.exp (-α * sieveShat p₂ (D / ((p₁ : ℝ) * (p₂ : ℝ))))) :=
        mul_le_mul_of_nonneg_left hib (by positivity)
    _ = C * mertensD w * Real.exp (-α * s₀) *
          ((V (p₂ : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ))) *
            Real.exp (α * ((V (p₂ : ℝ) / V (p₁ : ℝ)) * mertensM (p₁ : ℝ) +
              mertensM (p₂ : ℝ) - (V (p₂ : ℝ) - 1) * s₀))) := by
        rw [← hid54]
        have hex : Real.exp (-α * s₀) *
            Real.exp (α * (s₀ - sieveShat p₂ (D / ((p₁ : ℝ) * (p₂ : ℝ))))) =
            Real.exp (-α * sieveShat p₂ (D / ((p₁ : ℝ) * (p₂ : ℝ)))) := by
          rw [← Real.exp_add]; congr 1; ring
        have hV2 : mertensD w * V (p₂ : ℝ) = mertensD (p₂ : ℝ) :=
          mul_div_cancel₀ _ hDw_pos.ne'
        calc
          _ = C * (mertensD w * V (p₂ : ℝ)) / ((p₁ : ℝ) * (p₂ : ℝ)) *
                (Real.exp (-α * s₀) *
                  Real.exp (α * (s₀ - sieveShat p₂ (D / ((p₁ : ℝ) * (p₂ : ℝ)))))) := by
              rw [hV2, hex]; ring
          _ = _ := by ring

/-- Step 1 (`α = 1, C₁ = 16`) of Theorem 5.2. -/
private lemma sieveErr_step1
    (hkap : ∀ p : ℕ, p.Prime → 3 ≤ p → mertensM (p : ℝ) < 1032 / 1000)
    (hmu0 : ∀ w : ℝ, 61 < w → 385 / 100 < 4 * mertensM w)
    (hz84 : ∀ z : ℕ, 6 ≤ z → 84 / 100 < mertensM (z : ℝ)) :
    ∀ z : ℕ, 2 ≤ z → ∀ D : ℝ, (z : ℝ) < D →
      sieveErr z D ≤ 16 * mertensD (z : ℝ) * Real.exp (-sieveShat z D) := by
  have hR1_385 : Real.exp (2 * 1 * (1032 / 1000 : ℝ)) /
      ((1 : ℝ) ^ 2 * (385 / 100) * (385 / 100 - 1032 / 1000)) ≤ 73 / 100 := by
    have hS_eq : (fpScale : ℝ) = 1000000 := by unfold fpScale; norm_num
    have hd : expIntHi 2064000 * 10000000 < 73 * fpScale * 385 * 2818 := by decide
    have hd' : (expIntHi 2064000 : ℝ) * 10000000 <
        73 * 1000000 * 385 * 2818 := by rw [← hS_eq]; exact_mod_cast hd
    have he := le_expIntHi 2064000; rw [hS_eq] at he; push_cast at he
    rw [show (2 : ℝ) * 1 * (1032 / 1000) = 2064000 / 1000000 by norm_num]
    rw [div_le_iff₀ (by norm_num)]; linarith
  let shat := sieveShat
  intro z; induction z using Nat.strong_induction_on with
  | h z ih =>
      intro hz D hD
      rcases eq_or_lt_of_le hz with rfl | hz3
      · rw [sieveErr_two hD]
        exact mul_nonneg (mul_nonneg (by norm_num) (mertensD_pos _).le) (Real.exp_pos _).le
      · have hD_pos : 0 < D := lt_trans (by positivity) hD
        set w : ℝ := min (z : ℝ) (D ^ (1 / 4 : ℝ))
        set s₀ : ℝ := Real.exp Real.eulerMascheroniConstant * mertensD w * Real.log D
        have hw_pos : 0 < w := lt_min (by positivity) (by positivity)
        have hDw_pos : 0 < mertensD w := mertensD_pos w
        have hDz_pos : 0 < mertensD (z : ℝ) := mertensD_pos (z : ℝ)
        have hlogD_pos : 0 < Real.log D :=
          Real.log_pos (lt_trans (by exact_mod_cast (show 1 < z by omega)) hD)
        have hsh_pos : 0 < shat z D :=
          mul_pos (mul_pos (Real.exp_pos _) hDz_pos) hlogD_pos
        have hs₀_ge_4Mw : 4 * mertensM w ≤ s₀ := by
          have hw4 : w ^ (4 : ℕ) ≤ D := by
            calc
              w ^ (4 : ℕ) ≤ (D ^ (1 / 4 : ℝ)) ^ (4 : ℕ) :=
                pow_le_pow_left₀ hw_pos.le (min_le_right _ _) 4
              _ = D := by rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num
          have hlw : 4 * Real.log w ≤ Real.log D := by
            have := Real.log_le_log (by positivity) hw4
            rw [Real.log_pow] at this; push_cast at this; linarith
          dsimp only [s₀, mertensM]
          have hfac : 0 < Real.exp Real.eulerMascheroniConstant * mertensD w :=
            mul_pos (Real.exp_pos _) hDw_pos
          nlinarith
        have hs₀_ge_sh : shat z D ≤ s₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mertensD_anti (min_le_left _ _)) (Real.exp_pos _).le)
            hlogD_pos.le
        have hratio_eq : mertensD w / mertensD (z : ℝ) = s₀ / shat z D := by
          dsimp only [s₀, shat]
          have heg_ne : Real.exp Real.eulerMascheroniConstant ≠ 0 := (Real.exp_pos _).ne'
          have hl_ne : Real.log D ≠ 0 := hlogD_pos.ne'
          field_simp
        have hcb := sieveErr_comp_bound (α := 1) (C := 16) hz3 hD (by norm_num)
          (fun p₁ p₂ _ hp2 hp1w hp21 hp23 ↦ by
            have hp1z : p₁ < z := by
              exact_mod_cast lt_of_lt_of_le hp1w (min_le_left _ _)
            have hp2D : (p₂ : ℝ) < D / ((p₁ : ℝ) * (p₂ : ℝ)) := by
              have hp14 : (p₁ : ℝ) ^ (4 : ℕ) < D := by
                have hlt : (p₁ : ℝ) < D ^ (1 / 4 : ℝ) := lt_of_lt_of_le hp1w (min_le_right _ _)
                calc (p₁ : ℝ) ^ (4 : ℕ) = (p₁ : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast _ 4).symm
                  _ < (D ^ (1 / 4 : ℝ)) ^ (4 : ℝ) :=
                      Real.rpow_lt_rpow (by positivity) hlt (by norm_num)
                  _ = D := by rw [← Real.rpow_mul hD_pos.le]; norm_num
              have hp1p2_pos : (0 : ℝ) < (p₁ : ℝ) * (p₂ : ℝ) :=
                mul_pos (Nat.cast_pos.mpr (by omega)) (by positivity)
              rw [lt_div_iff₀ hp1p2_pos]
              have h1 : (p₂ : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp21
              have hp2_r : (3 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp23
              have h2 : (p₂ : ℝ) ^ 2 < (p₁ : ℝ) ^ 2 := sq_lt_sq' (by linarith) h1
              have h3 : (1 : ℝ) ≤ (p₁ : ℝ) := by linarith
              have h4 : (p₁ : ℝ) ^ 3 ≤ (p₁ : ℝ) ^ 4 := by
                have : 0 ≤ (p₁ : ℝ) ^ 3 := by positivity
                nlinarith
              nlinarith
            simpa only [one_mul, neg_mul] using ih p₂ (by omega) hp2.two_le _ hp2D)
        dsimp only at hcb
        simp only [one_mul, neg_mul] at hcb
        -- Helper turning (hcb + Σ₁ ≤ ρ) into final bound both for w = z and w < z
        have hfinish {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
            (hSig : ∑ pp ∈ (((range ⌈w⌉₊).filter Nat.Prime) ×ˢ
                ((range ⌈w⌉₊).filter Nat.Prime)).filter (fun pp ↦ pp.2 < pp.1 ∧ 3 ≤ pp.2),
              ((mertensD (pp.2 : ℝ) / mertensD w) / ((pp.1 : ℝ) * (pp.2 : ℝ))) *
                Real.exp ((mertensD (pp.2 : ℝ) / mertensD w) /
                    (mertensD (pp.1 : ℝ) / mertensD w) * mertensM (pp.1 : ℝ) +
                  mertensM (pp.2 : ℝ) - (mertensD (pp.2 : ℝ) / mertensD w - 1) * s₀) ≤ ρ)
            (hwlt : w < (z : ℝ) →
              ((1 : ℝ) / 16) * (s₀ / shat z D - 1) * Real.exp (shat z D) +
                ρ * (s₀ / shat z D) * Real.exp (shat z D - s₀) ≤ 1) :
            sieveErr z D ≤ 16 * mertensD (z : ℝ) * Real.exp (-shat z D) := by
          have he1 : sieveErr z D ≤
              (mertensD w - mertensD (z : ℝ)) + 16 * mertensD w * Real.exp (-s₀) * ρ :=
            hcb.trans (add_le_add_right (mul_le_mul_of_nonneg_left hSig (by positivity)) _)
          rcases eq_or_lt_of_le (min_le_left (z : ℝ) (D ^ (1 / 4 : ℝ))) with heq | hlt
          · have hw_eq : w = (z : ℝ) := heq
            have hs_eq : s₀ = shat z D := by simp [s₀, shat, hw_eq]
            rw [hw_eq, hs_eq, sub_self, zero_add] at he1
            exact he1.trans (mul_le_of_le_one_right (by positivity) hρ1)
          · have hnorm := hwlt hlt
            have hpos_den : 0 < 16 * mertensD (z : ℝ) * Real.exp (-shat z D) := by positivity
            have hmul := mul_le_mul_of_nonneg_left hnorm hpos_den.le
            have halg : (16 * mertensD (z : ℝ) * Real.exp (-shat z D)) *
                (((1 : ℝ) / 16) * (s₀ / shat z D - 1) * Real.exp (shat z D) +
                  ρ * (s₀ / shat z D) * Real.exp (shat z D - s₀)) =
                (mertensD w - mertensD (z : ℝ)) + 16 * mertensD w * Real.exp (-s₀) * ρ := by
              rw [← hratio_eq, show shat z D - s₀ = shat z D + -s₀ by ring, Real.exp_add]
              have h1 : Real.exp (-shat z D) * Real.exp (shat z D) = 1 := by
                rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
              have hDz_ne : mertensD (z : ℝ) ≠ 0 := hDz_pos.ne'
              calc
                _ = 16 * mertensD (z : ℝ) * ((1 / 16) * (mertensD w / mertensD (z : ℝ) - 1)) *
                      (Real.exp (-shat z D) * Real.exp (shat z D)) +
                    16 * (mertensD (z : ℝ) * (mertensD w / mertensD (z : ℝ))) *
                      Real.exp (-s₀) * ρ * (Real.exp (-shat z D) * Real.exp (shat z D)) := by ring
                _ = _ := by rw [h1]; field_simp [hDz_ne]
            rw [halg, mul_one] at hmul
            exact he1.trans hmul
        -- Split into Case 1 (w ≤ 5), Case 2 (5 < w ≤ 61), Case 3 (61 < w)
        by_cases hw5 : w ≤ 5
        · -- Case 1: w ≤ 5 (composite sum is empty!)
          refine hfinish (ρ := 0) le_rfl zero_le_one (le_of_eq (sum_eq_zero fun ⟨p₁, p₂⟩ hpp ↦ ?_))
            fun hwlt ↦ ?_
          · obtain ⟨hp12, hp21, hp23⟩ := mem_filter.mp hpp
            have hp1_pr : p₁.Prime := (mem_filter.mp (mem_product.mp hp12).1).2
            have hp1_lt : (p₁ : ℝ) < 5 :=
              lt_of_lt_of_le
                (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp (mem_product.mp hp12).1).1)) hw5
            have : p₁ < 5 := by exact_mod_cast hp1_lt
            have : p₁ = 4 := by omega
            subst this; exact absurd hp1_pr (by decide)
          · simp only [zero_mul, add_zero]
            have hw_eq : w = D ^ (1 / 4 : ℝ) :=
              min_eq_right (le_of_not_gt fun h : (z : ℝ) < D ^ (1 / 4 : ℝ) ↦
                lt_irrefl w (hwlt.trans_le (le_min le_rfl h.le)))
            have h0 := sieve_case1_w_le_five hz3 hD (hw_eq ▸ hw5) (hw_eq ▸ hwlt) hz84
            simpa only [s₀, shat, hw_eq] using h0
        · push Not at hw5
          by_cases hw61 : w ≤ 61
          · -- Case 2: 5 < w ≤ 61
            obtain ⟨h305, h400, hdisc⟩ := sieve_case2_discrete hw5 hw61 hs₀_ge_4Mw
            refine hfinish (ρ := 33 / 100) (by norm_num) (by norm_num)
              (le_trans (le_of_eq (sum_congr rfl fun _ _ ↦ by
                rw [div_div_div_cancel_right₀ hDw_pos.ne'])) hdisc)
              fun hwlt ↦ ?_
            have hw_eq : w = D ^ (1 / 4 : ℝ) :=
              min_eq_right (le_of_not_gt fun h : (z : ℝ) < D ^ (1 / 4 : ℝ) ↦
                lt_irrefl w (hwlt.trans_le (le_min le_rfl h.le)))
            have hs₀_eq : s₀ = 4 * mertensM w := by
              have hD_pow : D = w ^ (4 : ℕ) := by
                rw [hw_eq, ← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num
              dsimp only [s₀, mertensM]; rw [hD_pow, Real.log_pow]; push_cast; ring
            have hz6 : 6 ≤ z := by
              have : (5 : ℝ) < (z : ℝ) := lt_trans hw5 hwlt
              exact_mod_cast (show 5 < z by exact_mod_cast this)
            have hsh_gt : (84 / 100 : ℝ) < shat z D :=
              lt_trans (hz84 z hz6) (mul_lt_mul_of_pos_left
                (Real.log_lt_log (by positivity) hD) (by positivity))
            have hcov : checkSieveIntervalCover 4000 3050 33 42 158 = true := by decide
            exact (sieve_w_lt_z_cover (by decide) (by decide) hcov
              (by norm_num; linarith) (by norm_num; linarith)
              hs₀_ge_sh (by norm_num; linarith) (by norm_num; linarith)).le
          · -- Case 3: w > 61
            push Not at hw61
            have hs₀_385 : (385 / 100 : ℝ) < s₀ := lt_of_lt_of_le (hmu0 w hw61) hs₀_ge_4Mw
            have hcontr := sieve_contraction (w := w) (α := 1) (s₀ := s₀) (by linarith)
              one_pos (by linarith) hkap
            dsimp only at hcontr; simp only [one_mul] at hcontr
            have hR_mono : Real.exp (2 * 1 * (1032 / 1000 : ℝ)) /
                  ((1 : ℝ) ^ 2 * s₀ * (s₀ - 1032 / 1000)) ≤
                Real.exp (2 * 1 * (1032 / 1000 : ℝ)) /
                  ((1 : ℝ) ^ 2 * (385 / 100) * (385 / 100 - 1032 / 1000)) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by nlinarith)
            refine hfinish (ρ := 73 / 100) (by norm_num) (by norm_num)
              (hcontr.trans (hR_mono.trans hR1_385)) fun hwlt ↦ ?_
            have hw_eq : w = D ^ (1 / 4 : ℝ) :=
              min_eq_right (le_of_not_gt fun h : (z : ℝ) < D ^ (1 / 4 : ℝ) ↦
                lt_irrefl w (hwlt.trans_le (le_min le_rfl h.le)))
            have hs₀_eq : s₀ = 4 * mertensM w := by
              have hD_pow : D = w ^ (4 : ℕ) := by
                rw [hw_eq, ← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num
              dsimp only [s₀, mertensM]; rw [hD_pow, Real.log_pow]; push_cast; ring
            -- Upper bound s₀ = 4 M(w) ≤ 4 M(p₀) < 4 * 1032 / 1000 where p₀ = least prime ≥ ⌈w⌉₊
            have hs₀_lt : s₀ < 4128 / 1000 := by
              let p₀ := Nat.find (Nat.exists_infinite_primes ⌈w⌉₊)
              have hp₀_spec := Nat.find_spec (Nat.exists_infinite_primes ⌈w⌉₊)
              have hp₀_ge : w ≤ (p₀ : ℝ) := (Nat.le_ceil w).trans (by exact_mod_cast hp₀_spec.1)
              have hp₀_3 : 3 ≤ p₀ := by
                by_contra! h
                have : (p₀ : ℝ) ≤ 2 := by exact_mod_cast (show p₀ ≤ 2 by omega)
                linarith
              have hDw_p : mertensD w = mertensD (p₀ : ℝ) := by
                unfold mertensD; rw [Nat.ceil_natCast]
                congr 1; ext q; simp only [mem_filter, mem_range]
                refine ⟨fun ⟨hq, hqpr⟩ ↦ ⟨lt_of_lt_of_le hq hp₀_spec.1, hqpr⟩,
                  fun ⟨hq, hqpr⟩ ↦ ⟨?_, hqpr⟩⟩
                by_contra! hge
                exact Nat.find_min (Nat.exists_infinite_primes ⌈w⌉₊) hq ⟨hge, hqpr⟩
              have hMw_le : mertensM w ≤ mertensM (p₀ : ℝ) := by
                unfold mertensM; rw [hDw_p]
                exact mul_le_mul_of_nonneg_left (Real.log_le_log hw_pos hp₀_ge)
                  (mul_pos (Real.exp_pos _) (mertensD_pos _)).le
              linarith [hkap p₀ hp₀_spec.2 hp₀_3]
            have hz_gt61 : (61 : ℝ) < (z : ℝ) := lt_trans hw61 hwlt
            have hsh_gt : (96 / 100 : ℝ) < shat z D := by
              have hMz := hmu0 (z : ℝ) hz_gt61
              have : mertensM (z : ℝ) < shat z D :=
                mul_lt_mul_of_pos_left (Real.log_lt_log (by linarith) hD)
                  (mul_pos (Real.exp_pos _) (mertensD_pos _))
              linarith
            have hcov : checkSieveIntervalCover 4128 3850 73 48 159 = true := by decide
            exact (sieve_w_lt_z_cover (by decide) (by decide) hcov
              (by norm_num; linarith) (by norm_num; linarith)
              hs₀_ge_sh (by norm_num; linarith) (by norm_num; linarith)).le

/-- **Theorem 5.2 (Elementary exponential decay of `E^+(z, D)`)**. -/
theorem sieveErr_decay
    (hkap : ∀ p : ℕ, p.Prime → 3 ≤ p → mertensM (p : ℝ) < 1032 / 1000)
    (hmu0 : ∀ w : ℝ, 61 < w → 385 / 100 < 4 * mertensM w)
    (hz84 : ∀ z : ℕ, 6 ≤ z → 84 / 100 < mertensM (z : ℝ)) :
    (∀ z : ℕ, 2 ≤ z → ∀ D : ℝ, (z : ℝ) < D →
      sieveErr z D ≤ 16 * mertensD (z : ℝ) *
        Real.exp (-(Real.exp Real.eulerMascheroniConstant * mertensD (z : ℝ) * Real.log D))) ∧
    (∀ z : ℕ, 2 ≤ z → ∀ D : ℝ, (z : ℝ) < D →
      (3 / 2 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant * mertensD (z : ℝ) * Real.log D →
      sieveErr z D ≤ 127 * mertensD (z : ℝ) *
        Real.exp (-(3 / 2 : ℝ) *
          (Real.exp Real.eulerMascheroniConstant * mertensD (z : ℝ) * Real.log D))) ∧
    (∀ z : ℕ, 2 ≤ z → ∀ D : ℝ, (z : ℝ) < D →
      (2 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant * mertensD (z : ℝ) * Real.log D →
      sieveErr z D ≤ 1267 * mertensD (z : ℝ) *
        Real.exp (-2 *
          (Real.exp Real.eulerMascheroniConstant * mertensD (z : ℝ) * Real.log D))) ∧
    (∀ z : ℕ, 2 ≤ z → ∀ D : ℝ, (z : ℝ) < D →
      (5 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant * mertensD (z : ℝ) * Real.log D →
      sieveErr z D ≤ 991 * mertensD (z : ℝ) *
        Real.exp (-2 *
          (Real.exp Real.eulerMascheroniConstant * mertensD (z : ℝ) * Real.log D))) := by
  let shat := sieveShat
  have hstep1 := sieveErr_step1 hkap hmu0 hz84
  have hshat_child {w D : ℝ} (hD : 0 < D) {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
      (hp1w : (p₁ : ℝ) < w) (hp21 : p₂ < p₁) (hp23 : 3 ≤ p₂)
      (hs₀_gt : (1032 / 1000 : ℝ) <
        Real.exp Real.eulerMascheroniConstant * mertensD w * Real.log D) :
      Real.exp Real.eulerMascheroniConstant * mertensD w * Real.log D - 2 * (1032 / 1000 : ℝ) <
        shat p₂ (D / ((p₁ : ℝ) * (p₂ : ℝ))) := by
    set s₀ := Real.exp Real.eulerMascheroniConstant * mertensD w * Real.log D
    set V := fun u : ℝ ↦ mertensD u / mertensD w
    have hDw_pos : 0 < mertensD w := mertensD_pos w
    have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp₁.pos
    have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := Nat.cast_pos.mpr hp₂.pos
    have hid : shat p₂ (D / ((p₁ : ℝ) * (p₂ : ℝ))) =
        V (p₂ : ℝ) * (s₀ - (1 / V (p₁ : ℝ)) * mertensM (p₁ : ℝ)) - mertensM (p₂ : ℝ) := by
      have hD1_ne : mertensD (p₁ : ℝ) ≠ 0 := (mertensD_pos _).ne'
      have hDw_ne : mertensD w ≠ 0 := hDw_pos.ne'
      simp only [s₀, shat, sieveShat, V, mertensM]
      rw [Real.log_div hD.ne' (mul_pos hp1_pos hp2_pos).ne',
        Real.log_mul hp1_pos.ne' hp2_pos.ne']
      field_simp; ring
    have hV1_ge1 : 1 ≤ V (p₁ : ℝ) := (one_le_div hDw_pos).mpr (mertensD_anti hp1w.le)
    have hV2_ge1 : 1 ≤ V (p₂ : ℝ) :=
      (one_le_div hDw_pos).mpr (mertensD_anti (lt_trans (by exact_mod_cast hp21) hp1w).le)
    have h1V1 : 1 / V (p₁ : ℝ) ≤ 1 := div_le_one_of_le₀ hV1_ge1 (by linarith)
    have hm1 := hkap p₁ hp₁ (by omega)
    have hm2 := hkap p₂ hp₂ hp23
    have hm1_pos : 0 < mertensM (p₁ : ℝ) :=
      mul_pos (mul_pos (Real.exp_pos _) (mertensD_pos _))
        (Real.log_pos (by exact_mod_cast hp₁.one_lt))
    have hprod1 : (1 / V (p₁ : ℝ)) * mertensM (p₁ : ℝ) < 1032 / 1000 :=
      lt_of_le_of_lt (mul_le_of_le_one_left hm1_pos.le h1V1) hm1
    have hge : s₀ - 1032 / 1000 ≤ V (p₂ : ℝ) * (s₀ - (1 / V (p₁ : ℝ)) * mertensM (p₁ : ℝ)) :=
      (by linarith : s₀ - 1032 / 1000 ≤ 1 * (s₀ - (1 / V (p₁ : ℝ)) * mertensM (p₁ : ℝ))).trans
        (mul_le_mul_of_nonneg_right hV2_ge1 (by linarith))
    rw [hid]; linarith
  have hS_eq : (fpScale : ℝ) = 1000000 := by unfold fpScale; norm_num
  have hexp_ub (m : ℤ) {M : ℝ} (h : (expIntHi m : ℝ) ≤ M * (fpScale : ℝ)) :
      Real.exp ((m : ℝ) / 1000000) ≤ M := by
    have he := le_expIntHi m; rw [hS_eq] at he h; linarith
  have hR15_414 : Real.exp (2 * (3 / 2 : ℝ) * (1032 / 1000 : ℝ)) /
      ((3 / 2 : ℝ) ^ 2 * (414 / 100) * (414 / 100 - 1032 / 1000)) ≤ 77 / 100 := by
    have hd : expIntHi 3096000 * 4 * 10000000 < 77 * fpScale * 9 * 414 * 3108 := by decide
    have hd' : (expIntHi 3096000 : ℝ) * 4 * 10000000 <
        77 * 1000000 * 9 * 414 * 3108 := by rw [← hS_eq]; exact_mod_cast hd
    have he := le_expIntHi 3096000; rw [hS_eq] at he; push_cast at he
    rw [show (2 : ℝ) * (3 / 2) * (1032 / 1000) = 3096000 / 1000000 by norm_num]
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hR2_460 : Real.exp (2 * 2 * (1032 / 1000 : ℝ)) /
      ((2 : ℝ) ^ 2 * (460 / 100) * (460 / 100 - 1032 / 1000)) ≤ 95 / 100 := by
    have hd : expIntHi 4128000 * 10000000 < 95 * fpScale * 4 * 460 * 3568 := by decide
    have hd' : (expIntHi 4128000 : ℝ) * 10000000 <
        95 * 1000000 * 4 * 460 * 3568 := by rw [← hS_eq]; exact_mod_cast hd
    have he := le_expIntHi 4128000; rw [hS_eq] at he; push_cast at he
    rw [show (2 : ℝ) * 2 * (1032 / 1000) = 4128000 / 1000000 by norm_num]
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hR2_5 : 1267 * (Real.exp (2 * 2 * (1032 / 1000 : ℝ)) /
      ((2 : ℝ) ^ 2 * 5 * (5 - 1032 / 1000))) ≤ 991 := by
    have hd : 1267 * expIntHi 4128000 * 1000 < 991 * fpScale * 4 * 5 * 3968 := by decide
    have hd' : 1267 * (expIntHi 4128000 : ℝ) * 1000 <
        991 * 1000000 * 4 * 5 * 3968 := by rw [← hS_eq]; exact_mod_cast hd
    have he := le_expIntHi 4128000; rw [hS_eq] at he; push_cast at he
    rw [show (2 : ℝ) * 2 * (1032 / 1000) = 4128000 / 1000000 by norm_num]
    rw [mul_div_assoc', div_le_iff₀ (by norm_num)]; linarith
  have hp2D_helper {D : ℝ} (hD_pos : 0 < D) {p₁ p₂ : ℕ}
      (hlt : (p₁ : ℝ) < D ^ (1 / 4 : ℝ)) (hp21 : p₂ < p₁) (hp23 : 3 ≤ p₂) :
      (p₂ : ℝ) < D / ((p₁ : ℝ) * (p₂ : ℝ)) := by
    have hp14 : (p₁ : ℝ) ^ (4 : ℕ) < D := by
      calc (p₁ : ℝ) ^ (4 : ℕ) = (p₁ : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast _ 4).symm
        _ < (D ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := Real.rpow_lt_rpow (by positivity) hlt (by norm_num)
        _ = D := by rw [← Real.rpow_mul hD_pos.le]; norm_num
    rw [lt_div_iff₀ (mul_pos (Nat.cast_pos.mpr (by omega)) (by positivity))]
    have h1 : (p₂ : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp21
    have hp2_r : (3 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp23
    have h2 : (p₂ : ℝ) ^ 2 < (p₁ : ℝ) ^ 2 := sq_lt_sq' (by linarith) h1
    have h3 : (p₁ : ℝ) ^ 3 ≤ (p₁ : ℝ) ^ 4 := by
      have : 0 ≤ (p₁ : ℝ) ^ 3 := by positivity
      nlinarith
    nlinarith
  -- ========== STEP 2: α = 3/2, C₂ = 127, shat ≥ 3/2 (split at s₂ = 414/100) ==========
  have hstep2 : ∀ z : ℕ, 2 ≤ z → ∀ D : ℝ, (z : ℝ) < D → (3 / 2 : ℝ) ≤ shat z D →
      sieveErr z D ≤ 127 * mertensD (z : ℝ) * Real.exp (-(3 / 2 : ℝ) * shat z D) := by
    intro z; induction z using Nat.strong_induction_on with
    | h z ih =>
      intro hz D hD hsh
      have hnn_rhs : 0 ≤ 127 * mertensD (z : ℝ) * Real.exp (-(3 / 2 : ℝ) * shat z D) :=
        mul_nonneg (mul_nonneg (by norm_num) (mertensD_pos _).le) (Real.exp_pos _).le
      rcases eq_or_lt_of_le hz with rfl | hz3
      · rw [sieveErr_two hD]; exact hnn_rhs
      · have hD_pos : 0 < D := lt_trans (by positivity) hD
        by_cases hle : shat z D ≤ 414 / 100
        · have he_up : 16 * Real.exp ((1 / 2 : ℝ) * shat z D) ≤ 127 := by
            have hd : 16 * expIntHi 2070000 < 127 * fpScale := by decide
            have hd' : 16 * (expIntHi 2070000 : ℝ) < 127 * (fpScale : ℝ) := by exact_mod_cast hd
            have he := hexp_ub 2070000 (M := (127 : ℝ) / 16) (by linarith)
            push_cast at he
            have h1 : Real.exp ((1 / 2 : ℝ) * shat z D) ≤ Real.exp (2070000 / 1000000) :=
              Real.exp_le_exp.mpr (by linarith)
            linarith
          calc
            sieveErr z D ≤ 16 * mertensD (z : ℝ) * Real.exp (-shat z D) := hstep1 z hz D hD
            _ = (16 * Real.exp ((1 / 2 : ℝ) * shat z D)) *
                  (mertensD (z : ℝ) * Real.exp (-(3 / 2 : ℝ) * shat z D)) := by
                have : Real.exp ((1 / 2 : ℝ) * shat z D) *
                    Real.exp (-(3 / 2 : ℝ) * shat z D) = Real.exp (-shat z D) := by
                  rw [← Real.exp_add]; congr 1; ring
                calc _ = 16 * mertensD (z : ℝ) *
                      (Real.exp ((1 / 2 : ℝ) * shat z D) *
                        Real.exp (-(3 / 2 : ℝ) * shat z D)) := by rw [this]
                  _ = _ := by ring
            _ ≤ 127 * mertensD (z : ℝ) * Real.exp (-(3 / 2 : ℝ) * shat z D) := by
                rw [mul_assoc 127]
                exact mul_le_mul_of_nonneg_right he_up
                  (mul_nonneg (mertensD_pos _).le (Real.exp_pos _).le)
        · push Not at hle
          have hw_ge : (z : ℝ) ≤ D ^ (1 / 4 : ℝ) := by
            by_contra! hlt
            linarith [shat_lt_four_kappa_of_w_lt_z hz3 hD hlt hkap]
          have hw_eq : min (z : ℝ) (D ^ (1 / 4 : ℝ)) = (z : ℝ) := min_eq_left hw_ge
          by_cases hz4 : 4 ≤ z
          · have hcb := sieveErr_comp_bound (α := 3 / 2) (C := 127) hz3 hD (by norm_num)
              (fun p₁ p₂ hp1 hp2 hp1w hp21 hp23 ↦ by
                rw [hw_eq] at hp1w
                have hp1z : p₁ < z := by exact_mod_cast hp1w
                have hp2D := hp2D_helper hD_pos (lt_of_lt_of_le hp1w hw_ge) hp21 hp23
                have hch := hshat_child (w := (z : ℝ)) hD_pos hp1 hp2 hp1w hp21 hp23
                  (by change _ < shat z D; linarith)
                exact ih p₂ (by omega) hp2.two_le _ hp2D
                  (by change shat z D - _ < _ at hch; linarith))
            dsimp only at hcb; simp only [hw_eq, sub_self, zero_add] at hcb
            have hcontr := sieve_contraction (w := (z : ℝ)) (α := 3 / 2) (s₀ := shat z D)
              (by exact_mod_cast hz4) (by norm_num) (by linarith) hkap
            have hmono : Real.exp (2 * (3 / 2 : ℝ) * (1032 / 1000 : ℝ)) /
                  ((3 / 2 : ℝ) ^ 2 * shat z D * (shat z D - 1032 / 1000)) ≤
                Real.exp (2 * (3 / 2 : ℝ) * (1032 / 1000 : ℝ)) /
                  ((3 / 2 : ℝ) ^ 2 * (414 / 100) * (414 / 100 - 1032 / 1000)) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by nlinarith)
            exact hcb.trans (mul_le_of_le_one_right hnn_rhs
              ((hcontr.trans (hmono.trans hR15_414)).trans (by norm_num)))
          · rw [sieveErr_eq_zero_of_le_five hz (by omega) hD hw_ge]; exact hnn_rhs
  -- ========== STEP 3: α = 2, C₃ = 1267 (shat ≥ 2), sharpened to 991 (shat ≥ 5) ==========
  have hstep3 : ∀ z : ℕ, 2 ≤ z → ∀ D : ℝ, (z : ℝ) < D → (2 : ℝ) ≤ shat z D →
      sieveErr z D ≤ 1267 * mertensD (z : ℝ) * Real.exp (-2 * shat z D) := by
    intro z; induction z using Nat.strong_induction_on with
    | h z ih =>
      intro hz D hD hsh
      have hnn_rhs : 0 ≤ 1267 * mertensD (z : ℝ) * Real.exp (-2 * shat z D) :=
        mul_nonneg (mul_nonneg (by norm_num) (mertensD_pos _).le) (Real.exp_pos _).le
      rcases eq_or_lt_of_le hz with rfl | hz3
      · rw [sieveErr_two hD]; exact hnn_rhs
      · have hD_pos : 0 < D := lt_trans (by positivity) hD
        by_cases hle : shat z D ≤ 460 / 100
        · have he_up : 127 * Real.exp ((1 / 2 : ℝ) * shat z D) ≤ 1267 := by
            have hd : 127 * expIntHi 2300000 < 1267 * fpScale := by decide
            have hd' : 127 * (expIntHi 2300000 : ℝ) < 1267 * (fpScale : ℝ) := by exact_mod_cast hd
            have he := hexp_ub 2300000 (M := (1267 : ℝ) / 127) (by linarith)
            push_cast at he
            have h1 : Real.exp ((1 / 2 : ℝ) * shat z D) ≤ Real.exp (2300000 / 1000000) :=
              Real.exp_le_exp.mpr (by linarith)
            linarith
          calc
            sieveErr z D ≤ 127 * mertensD (z : ℝ) * Real.exp (-(3 / 2 : ℝ) * shat z D) :=
              hstep2 z hz D hD (by linarith)
            _ = (127 * Real.exp ((1 / 2 : ℝ) * shat z D)) *
                  (mertensD (z : ℝ) * Real.exp (-2 * shat z D)) := by
                have : Real.exp ((1 / 2 : ℝ) * shat z D) * Real.exp (-2 * shat z D) =
                    Real.exp (-(3 / 2 : ℝ) * shat z D) := by
                  rw [← Real.exp_add]; congr 1; ring
                calc _ = 127 * mertensD (z : ℝ) *
                      (Real.exp ((1 / 2 : ℝ) * shat z D) * Real.exp (-2 * shat z D)) := by
                      rw [this]
                  _ = _ := by ring
            _ ≤ 1267 * mertensD (z : ℝ) * Real.exp (-2 * shat z D) := by
                rw [mul_assoc 1267]
                exact mul_le_mul_of_nonneg_right he_up
                  (mul_nonneg (mertensD_pos _).le (Real.exp_pos _).le)
        · push Not at hle
          have hw_ge : (z : ℝ) ≤ D ^ (1 / 4 : ℝ) := by
            by_contra! hlt
            linarith [shat_lt_four_kappa_of_w_lt_z hz3 hD hlt hkap]
          have hw_eq : min (z : ℝ) (D ^ (1 / 4 : ℝ)) = (z : ℝ) := min_eq_left hw_ge
          by_cases hz4 : 4 ≤ z
          · have hcb := sieveErr_comp_bound (α := 2) (C := 1267) hz3 hD (by norm_num)
              (fun p₁ p₂ hp1 hp2 hp1w hp21 hp23 ↦ by
                rw [hw_eq] at hp1w
                have hp1z : p₁ < z := by exact_mod_cast hp1w
                have hp2D := hp2D_helper hD_pos (lt_of_lt_of_le hp1w hw_ge) hp21 hp23
                have hch := hshat_child (w := (z : ℝ)) hD_pos hp1 hp2 hp1w hp21 hp23
                  (by change _ < shat z D; linarith)
                exact ih p₂ (by omega) hp2.two_le _ hp2D
                  (by change shat z D - _ < _ at hch; linarith))
            dsimp only at hcb; simp only [hw_eq, sub_self, zero_add] at hcb
            have hcontr := sieve_contraction (w := (z : ℝ)) (α := 2) (s₀ := shat z D)
              (by exact_mod_cast hz4) (by norm_num) (by linarith) hkap
            have hmono : Real.exp (2 * 2 * (1032 / 1000 : ℝ)) /
                  ((2 : ℝ) ^ 2 * shat z D * (shat z D - 1032 / 1000)) ≤
                Real.exp (2 * 2 * (1032 / 1000 : ℝ)) /
                  ((2 : ℝ) ^ 2 * (460 / 100) * (460 / 100 - 1032 / 1000)) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by nlinarith)
            exact hcb.trans (mul_le_of_le_one_right hnn_rhs
              ((hcontr.trans (hmono.trans hR2_460)).trans (by norm_num)))
          · rw [sieveErr_eq_zero_of_le_five hz (by omega) hD hw_ge]; exact hnn_rhs
  -- One-step sharpening at shat ≥ 5: 1267 * R₂^elem(5) < 991
  have hstep3_5 : ∀ z : ℕ, 2 ≤ z → ∀ D : ℝ, (z : ℝ) < D → (5 : ℝ) ≤ shat z D →
      sieveErr z D ≤ 991 * mertensD (z : ℝ) * Real.exp (-2 * shat z D) := by
    intro z hz D hD hsh
    have hnn_rhs : 0 ≤ 991 * mertensD (z : ℝ) * Real.exp (-2 * shat z D) :=
      mul_nonneg (mul_nonneg (by norm_num) (mertensD_pos _).le) (Real.exp_pos _).le
    rcases eq_or_lt_of_le hz with rfl | hz3
    · rw [sieveErr_two hD]; exact hnn_rhs
    · have hD_pos : 0 < D := lt_trans (by positivity) hD
      have hw_ge : (z : ℝ) ≤ D ^ (1 / 4 : ℝ) := by
        by_contra! hlt
        linarith [shat_lt_four_kappa_of_w_lt_z hz3 hD hlt hkap]
      have hw_eq : min (z : ℝ) (D ^ (1 / 4 : ℝ)) = (z : ℝ) := min_eq_left hw_ge
      by_cases hz4 : 4 ≤ z
      · have hcb := sieveErr_comp_bound (α := 2) (C := 1267) hz3 hD (by norm_num)
          (fun p₁ p₂ hp1 hp2 hp1w hp21 hp23 ↦ by
            rw [hw_eq] at hp1w
            have hp2D := hp2D_helper hD_pos (lt_of_lt_of_le hp1w hw_ge) hp21 hp23
            have hch := hshat_child (w := (z : ℝ)) hD_pos hp1 hp2 hp1w hp21 hp23
              (by change _ < shat z D; linarith)
            exact hstep3 p₂ hp2.two_le _ hp2D (by change shat z D - _ < _ at hch; linarith))
        dsimp only at hcb; simp only [hw_eq, sub_self, zero_add] at hcb
        have hcontr := sieve_contraction (w := (z : ℝ)) (α := 2) (s₀ := shat z D)
          (by exact_mod_cast hz4) (by norm_num) (by linarith) hkap
        have hmono : Real.exp (2 * 2 * (1032 / 1000 : ℝ)) /
              ((2 : ℝ) ^ 2 * shat z D * (shat z D - 1032 / 1000)) ≤
            Real.exp (2 * 2 * (1032 / 1000 : ℝ)) /
              ((2 : ℝ) ^ 2 * 5 * (5 - 1032 / 1000)) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by nlinarith)
        calc
          sieveErr z D
            ≤ 1267 * mertensD (z : ℝ) * Real.exp (-2 * shat z D) *
                (Real.exp (2 * 2 * (1032 / 1000 : ℝ)) /
                  ((2 : ℝ) ^ 2 * 5 * (5 - 1032 / 1000))) :=
              hcb.trans (mul_le_mul_of_nonneg_left (hcontr.trans hmono)
                (mul_nonneg (mul_nonneg (by norm_num) (mertensD_pos _).le) (Real.exp_pos _).le))
          _ = (1267 * (Real.exp (2 * 2 * (1032 / 1000 : ℝ)) /
                  ((2 : ℝ) ^ 2 * 5 * (5 - 1032 / 1000)))) *
                (mertensD (z : ℝ) * Real.exp (-2 * shat z D)) := by ring
          _ ≤ 991 * mertensD (z : ℝ) * Real.exp (-2 * shat z D) := by
              rw [mul_assoc 991]
              exact mul_le_mul_of_nonneg_right hR2_5
                (mul_nonneg (mertensD_pos _).le (Real.exp_pos _).le)
      · rw [sieveErr_eq_zero_of_le_five hz (by omega) hD hw_ge]; positivity
  exact ⟨hstep1, hstep2, hstep3, hstep3_5⟩

/-! ### Elementary Harmonic Remainder (`k = j = 0` of Lemma 7.1) & Corollary 5.3 -/

/-- **Elementary real-endpoint harmonic approximation**: for every real `y ≥ 1`,
`|∑_{1 ≤ q ≤ y} 1/q - (log y + γ)| ≤ (1 / 2 + 1 / (24 ⌊y⌋₊)) / ⌊y⌋₊`; in particular, for
every `y ≥ 10`, `|∑_{1 ≤ q ≤ y} 1/q - (log y + γ)| ≤ (11 / 20) / y` (reused in Lemma 7.1!). -/
lemma harmonic_real_approx {y : ℝ} (hy : 10 ≤ y) :
    |(∑ q ∈ Icc 1 ⌊y⌋₊, (1 : ℝ) / (q : ℝ)) - (Real.log y + Real.eulerMascheroniConstant)| ≤
      (11 / 20 : ℝ) / y := by
  set N := ⌊y⌋₊
  have hN10 : 10 ≤ N := Nat.le_floor (by exact_mod_cast hy)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hy_pos : 0 < y := by linarith
  have hNy : (N : ℝ) ≤ y := Nat.floor_le hy_pos.le
  have hyN1 : y < (N : ℝ) + 1 := Nat.lt_floor_add_one y
  have hsum_eq : ∑ q ∈ Icc 1 N, (1 : ℝ) / (q : ℝ) = (harmonic N : ℝ) := by
    unfold harmonic; rw [Rat.cast_sum]
    symm
    refine sum_nbij (fun i : ℕ ↦ i + 1)
      (fun i hi ↦ mem_Icc.mpr ⟨by omega, by have := mem_range.mp (mem_coe.mp hi); omega⟩)
      (fun a _ b _ (h : a + 1 = b + 1) ↦ by omega)
      (fun q hq ↦ ⟨q - 1,
        mem_coe.mpr (mem_range.mpr (by have := mem_Icc.mp (mem_coe.mp hq); omega)),
        by dsimp only; have := (mem_Icc.mp (mem_coe.mp hq)).1; omega⟩)
      (fun i _ ↦ by push_cast; rw [one_div])
  rw [hsum_eq]
  obtain ⟨hlo, hhi⟩ := harmonic_eulerMascheroni_bounds (N := N) (by omega)
  have h10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
  -- Compare log(N + 1/2) and log y for y ∈ [N, N + 1):
  -- -(1 / (2 y)) ≤ log(N + 1/2) - log y ≤ 1 / (2 N) = ((N + 1)/(2 N)) / y ≤ (11/20) / y
  have hlog_hi : Real.log ((N : ℝ) + 1 / 2) - Real.log y ≤ 1 / (2 * (N : ℝ)) := by
    rw [← Real.log_div (by positivity) hy_pos.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have : ((N : ℝ) + 1 / 2) / y ≤ ((N : ℝ) + 1 / 2) / (N : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hN_pos hNy
    have heq : ((N : ℝ) + 1 / 2) / (N : ℝ) - 1 = 1 / (2 * (N : ℝ)) := by field_simp; ring
    linarith
  have hlog_lo : -(1 / (2 * (N : ℝ) + 1)) ≤ Real.log ((N : ℝ) + 1 / 2) - Real.log y := by
    have : Real.log y - Real.log ((N : ℝ) + 1 / 2) ≤ 1 / (2 * (N : ℝ) + 1) := by
      rw [← Real.log_div hy_pos.ne' (by positivity)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      have h1 : y / ((N : ℝ) + 1 / 2) ≤ ((N : ℝ) + 1) / ((N : ℝ) + 1 / 2) :=
        div_le_div_of_nonneg_right hyN1.le (by positivity)
      have heq : ((N : ℝ) + 1) / ((N : ℝ) + 1 / 2) - 1 = 1 / (2 * (N : ℝ) + 1) := by
        field_simp; ring
      linarith
    linarith
  -- Upper side: H(N) - log y - γ < 1/(24 N(N+1)) + 1/(2 N) ≤ (11/20)/y for N ≥ 11; direct at N=10.
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hpos_lo : (0 : ℝ) < 1 / (12 * (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1)) := by positivity
    have hside : 1 / (2 * (N : ℝ) + 1) ≤ (11 / 20 : ℝ) / y := by
      rw [div_le_div_iff₀ (by positivity) hy_pos]; linarith
    linarith
  · have h24 : 1 / (24 * (N : ℝ) * ((N : ℝ) + 1)) + 1 / (2 * (N : ℝ)) =
        (12 * (N : ℝ) + 13) / (24 * (N : ℝ) * ((N : ℝ) + 1)) := by field_simp; ring
    by_cases hN11 : 11 ≤ N
    · have h11 : (11 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN11
      have hside : (12 * (N : ℝ) + 13) / (24 * (N : ℝ) * ((N : ℝ) + 1)) ≤ (11 / 20 : ℝ) / y := by
        rw [div_le_div_iff₀ (by positivity) hy_pos]
        have : (12 * (N : ℝ) + 13) * y ≤ (12 * (N : ℝ) + 13) * ((N : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hyN1.le (by positivity)
        nlinarith
      linarith
    · -- N = 10, y ∈ [10, 11): split y ≤ 10.5 vs y > 10.5!
      have hNeq : N = 10 := by omega
      have hNr : (N : ℝ) = 10 := by exact_mod_cast hNeq
      by_cases hy105 : y ≤ 21 / 2
      · have hside : (12 * (N : ℝ) + 13) / (24 * (N : ℝ) * ((N : ℝ) + 1)) ≤
            (11 / 20 : ℝ) / y := by
          rw [hNr, div_le_div_iff₀ (by norm_num) hy_pos]; linarith
        linarith
      · have hlog_neg : Real.log ((N : ℝ) + 1 / 2) - Real.log y ≤ 0 := by
          have : (N : ℝ) + 1 / 2 ≤ y := by linarith
          linarith [Real.log_le_log (by positivity) this]
        have hside : 1 / (24 * (N : ℝ) * ((N : ℝ) + 1)) ≤ (11 / 20 : ℝ) / y := by
          rw [hNr, div_le_div_iff₀ (by norm_num) hy_pos]; linarith
        linarith

/-- Step-shift factor `λ₁ = (1 + 1 / (P₁ R₁))⁻¹` of Corollary 5.3 / Section 8. -/
noncomputable def tailLambda1 : ℝ :=
  (1 + 1 / ((tailP1 : ℝ) * tailR1))⁻¹

/-- Scaled monotonicity of `t ↦ t * exp(-t)` on `[1, ∞)`. -/
private lemma mul_exp_neg_mul_anti {c a b : ℝ} (hc : 0 < c) (h1 : 1 ≤ c * a) (hab : a ≤ b) :
    b * Real.exp (-(c * b)) ≤ a * Real.exp (-(c * a)) := by
  set t₁ := c * a
  set t₂ := c * b
  have h12 : t₁ ≤ t₂ := mul_le_mul_of_nonneg_left hab hc.le
  have hex := Real.add_one_le_exp (t₂ - t₁)
  have hmul : t₂ ≤ t₁ * Real.exp (t₂ - t₁) :=
    (show t₂ ≤ t₁ * (1 + (t₂ - t₁)) by nlinarith).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hte : t₂ * Real.exp (-t₂) ≤ t₁ * Real.exp (-t₁) :=
    (mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-t₂)).le).trans_eq
      (by rw [mul_assoc, ← Real.exp_add, show t₂ - t₁ + -t₂ = -t₁ by ring])
  have h5 := mul_le_mul_of_nonneg_left hte (inv_nonneg.mpr hc.le)
  simpa only [t₁, t₂, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h5

/-- Fundamental-lemma upper bound reducing `windowU P x` to `sieveErr P (x^{9/10})`. -/
private lemma windowU_le_sieveErr {P : ℕ} (hP2 : 2 ≤ P) {x : ℝ} (hx_pos : 0 < x)
    (hP_lt_D : (P : ℝ) < x ^ (9 / 10 : ℝ)) (hx10_gt : (40 : ℝ) < x ^ (1 / 10 : ℝ)) :
    windowU P x ≤
      Real.log 4 * (mertensD (P : ℝ) + sieveErr P (x ^ (9 / 10 : ℝ))) +
        3 * x ^ (-(1 / 10 : ℝ)) := by
  set D : ℝ := x ^ (9 / 10 : ℝ)
  obtain ⟨hd_lt, hcard_D⟩ := sievePlus_lt hP2 hP_lt_D
  have hx_ge4 : (4 : ℝ) ≤ x := by
    have hpow : (40 : ℝ) ^ (10 : ℕ) < (x ^ (1 / 10 : ℝ)) ^ (10 : ℕ) :=
      pow_lt_pow_left₀ hx10_gt (by norm_num) (by decide)
    have hsimp : (x ^ (1 / 10 : ℝ)) ^ (10 : ℕ) = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    rw [hsimp] at hpow; linarith
  have hU_sieve : windowU P x ≤
      ∑ d ∈ sievePlus P D, (muSign d / (d : ℝ)) *
        ∑ q ∈ Ioc ⌊x / (4 * (d : ℝ))⌋₊ ⌊x / (d : ℝ)⌋₊, (1 : ℝ) / (q : ℝ) := by
    let Win : Finset ℕ := (Icc 1 ⌊x⌋₊).filter (fun u : ℕ ↦ x / 4 < (u : ℝ))
    have hU_eq : windowU P x =
        ∑ u ∈ Win,
          (if Nat.Coprime u (primorialLt P) then (1 : ℝ) else 0) * ((1 : ℝ) / (u : ℝ)) := by
      unfold windowU
      have hcongr : ∑ u ∈ Win,
            (if Nat.Coprime u (primorialLt P) then (1 : ℝ) else 0) * ((1 : ℝ) / (u : ℝ)) =
          ∑ u ∈ Win.filter (fun u ↦ Nat.Coprime u (primorialLt P)), (1 : ℝ) / (u : ℝ) := by
        calc _ = ∑ u ∈ Win, if Nat.Coprime u (primorialLt P) then (1 : ℝ) / (u : ℝ) else 0 :=
              sum_congr rfl fun u _ ↦ by split_ifs <;> ring
          _ = _ := (sum_filter _ _).symm
      rw [hcongr]; congr 1
      ext u; simp only [Win, mem_filter, mem_Icc]
      refine ⟨fun ⟨⟨hu2, hux⟩, hgt, hmf⟩ ↦
          ⟨⟨⟨by omega, hux⟩, hgt⟩, (by
            refine Nat.coprime_of_dvd' fun p hp hpu hpP ↦ ?_
            have hPp : P ≤ p := hmf.trans (Nat.minFac_le_of_dvd hp.two_le hpu)
            unfold primorialLt at hpP
            rw [Prime.dvd_finsetProd_iff hp.prime] at hpP
            obtain ⟨q, hq, hpq⟩ := hpP
            have hqp := ((mem_filter.mp hq).2.dvd_iff_eq hp.ne_one).mp hpq
            have := mem_range.mp (mem_filter.mp hq).1; omega)⟩,
        fun ⟨⟨⟨_, hux⟩, hgt⟩, hcop⟩ ↦ ?_⟩
      have hu2 : 2 ≤ u := by
        have : (1 : ℝ) < (u : ℝ) := by linarith
        exact_mod_cast (show 1 < u by exact_mod_cast this)
      refine ⟨⟨hu2, hux⟩, hgt, ?_⟩
      by_contra! hlt
      have hpr : u.minFac.Prime := Nat.minFac_prime (by omega)
      have hdP : u.minFac ∣ primorialLt P :=
        dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hlt, hpr⟩)
      exact hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.minFac_dvd u) hdP)
    rw [hU_eq]
    calc
      _ ≤ ∑ u ∈ Win, (∑ d ∈ (sievePlus P D).filter (· ∣ u), muSign d) * ((1 : ℝ) / (u : ℝ)) :=
          sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_right
            (sievePlus_upper P D (mem_Icc.mp (mem_filter.mp hu).1).1) (by positivity)
      _ = ∑ d ∈ sievePlus P D, muSign d *
            ∑ u ∈ Win.filter (fun u ↦ d ∣ u), (1 : ℝ) / (u : ℝ) := by
          simp_rw [sum_mul, sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun d _ ↦ ?_
          rw [mul_sum]; refine sum_congr rfl fun u _ ↦ by split_ifs <;> ring
      _ = ∑ d ∈ sievePlus P D, (muSign d / (d : ℝ)) *
            ∑ q ∈ Ioc ⌊x / (4 * (d : ℝ))⌋₊ ⌊x / (d : ℝ)⌋₊, (1 : ℝ) / (q : ℝ) := by
          refine sum_congr rfl fun d hd ↦ ?_
          have hd1 : 1 ≤ d := (hd_lt d hd).1
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
          have hbij : ∑ u ∈ Win.filter (fun u ↦ d ∣ u), (1 : ℝ) / (u : ℝ) =
              ((1 : ℝ) / (d : ℝ)) *
                ∑ q ∈ Ioc ⌊x / (4 * (d : ℝ))⌋₊ ⌊x / (d : ℝ)⌋₊, (1 : ℝ) / (q : ℝ) := by
            rw [mul_sum]
            symm
            refine sum_nbij' (fun q ↦ d * q) (fun u ↦ u / d) ?_ ?_ ?_ ?_ ?_
            · intro q hq
              obtain ⟨hq1, hq2⟩ := mem_Ioc.mp (mem_coe.mp hq)
              have hgt : x / (4 * (d : ℝ)) < (q : ℝ) := Nat.lt_of_floor_lt hq1
              have hle : (q : ℝ) ≤ x / (d : ℝ) := (Nat.le_floor_iff (by positivity)).mp hq2
              have hq_pos : 1 ≤ q := by omega
              have hmul_le : (d : ℝ) * (q : ℝ) ≤ x := by
                have := (le_div_iff₀ hd_pos).mp hle; linarith
              have hmul_gt : x / 4 < (d : ℝ) * (q : ℝ) := by
                have := (div_lt_iff₀ (show (0 : ℝ) < 4 * d by positivity)).mp hgt; linarith
              exact mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr
                ⟨mem_Icc.mpr ⟨Nat.mul_pos hd1 hq_pos,
                  (Nat.le_floor_iff hx_pos.le).mpr (by exact_mod_cast hmul_le)⟩,
                 by exact_mod_cast hmul_gt⟩, dvd_mul_right d q⟩)
            · intro u hu
              obtain ⟨huW, hdu⟩ := mem_filter.mp (mem_coe.mp hu)
              obtain ⟨huI, hgt⟩ := mem_filter.mp huW
              obtain ⟨_, hux⟩ := mem_Icc.mp huI
              obtain ⟨q, rfl⟩ := hdu
              have hux' : (d : ℝ) * (q : ℝ) ≤ x := by
                exact_mod_cast (Nat.le_floor_iff hx_pos.le).mp hux
              have hgt' : x / 4 < (d : ℝ) * (q : ℝ) := by exact_mod_cast hgt
              refine mem_coe.mpr (mem_Ioc.mpr ?_)
              rw [Nat.mul_div_cancel_left q hd1]
              refine ⟨Nat.floor_lt (by positivity) |>.mpr
                  ((div_lt_iff₀ (by positivity)).mpr (by linarith)),
                (Nat.le_floor_iff (by positivity)).mpr
                  ((le_div_iff₀ hd_pos).mpr (by linarith))⟩
            · intro q _; exact Nat.mul_div_cancel_left q hd1
            · intro u hu; exact Nat.mul_div_cancel' (mem_filter.mp (mem_coe.mp hu)).2
            · intro q _; push_cast; ring
          rw [hbij]; ring
  have hinner_approx : ∀ d ∈ sievePlus P D,
      |(∑ q ∈ Ioc ⌊x / (4 * (d : ℝ))⌋₊ ⌊x / (d : ℝ)⌋₊, (1 : ℝ) / (q : ℝ)) - Real.log 4| ≤
        3 * (d : ℝ) / x := by
    intro d hd
    obtain ⟨hd1, hdD⟩ := hd_lt d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    set y : ℝ := x / (d : ℝ)
    have hy_gt : (40 : ℝ) < y := by
      have h1 : x ^ (1 / 10 : ℝ) = x / D := by
        calc x ^ (1 / 10 : ℝ) = x ^ ((1 : ℝ) - 9 / 10) := by norm_num
          _ = x ^ (1 : ℝ) / D := Real.rpow_sub hx_pos 1 (9 / 10)
          _ = x / D := by rw [Real.rpow_one]
      have h2 : x / D < x / (d : ℝ) := div_lt_div_of_pos_left hx_pos hd_pos hdD
      linarith
    have hy4_eq : x / (4 * (d : ℝ)) = y / 4 := by dsimp only [y]; ring
    rw [hy4_eq]
    have hsp : ∑ q ∈ Ioc ⌊y / 4⌋₊ ⌊y⌋₊, (1 : ℝ) / (q : ℝ) =
        (∑ q ∈ Icc 1 ⌊y⌋₊, (1 : ℝ) / (q : ℝ)) - ∑ q ∈ Icc 1 ⌊y / 4⌋₊, (1 : ℝ) / (q : ℝ) := by
      have hsub : Icc 1 ⌊y / 4⌋₊ ⊆ Icc 1 ⌊y⌋₊ :=
        Icc_subset_Icc_right (Nat.floor_mono (by linarith))
      have hsd : Icc 1 ⌊y⌋₊ \ Icc 1 ⌊y / 4⌋₊ = Ioc ⌊y / 4⌋₊ ⌊y⌋₊ := by
        ext q; simp only [mem_sdiff, mem_Icc, mem_Ioc]; omega
      rw [← sum_sdiff hsub, hsd]; ring
    have ha1 := harmonic_real_approx (y := y) (by linarith)
    have ha2 := harmonic_real_approx (y := y / 4) (by linarith)
    have hldiff : (Real.log y + Real.eulerMascheroniConstant) -
        (Real.log (y / 4) + Real.eulerMascheroniConstant) = Real.log 4 := by
      have hly4 : Real.log (y / 4) = Real.log y - Real.log 4 :=
        Real.log_div (by linarith) (by norm_num)
      rw [hly4]; ring
    have herr_sum : (11 / 20 : ℝ) / y + (11 / 20 : ℝ) / (y / 4) ≤ 3 * (d : ℝ) / x := by
      have heq : (11 / 20 : ℝ) / y + (11 / 20 : ℝ) / (y / 4) = (11 / 4 : ℝ) * (d : ℝ) / x := by
        dsimp only [y]; field_simp; ring
      rw [heq]; exact div_le_div_of_nonneg_right (by linarith) hx_pos.le
    rw [hsp, abs_le]; rw [abs_le] at ha1 ha2
    constructor <;> linarith
  have hmain : ∑ d ∈ sievePlus P D, (muSign d / (d : ℝ)) * Real.log 4 =
      Real.log 4 * (mertensD (P : ℝ) + sieveErr P D) := by
    rw [← sum_mul, mul_comm]; unfold sieveErr; ring
  have hrem : ∑ d ∈ sievePlus P D,
        (muSign d / (d : ℝ)) *
          ((∑ q ∈ Ioc ⌊x / (4 * (d : ℝ))⌋₊ ⌊x / (d : ℝ)⌋₊, (1 : ℝ) / (q : ℝ)) - Real.log 4) ≤
      3 * x ^ (-(1 / 10 : ℝ)) := by
    calc
      _ ≤ ∑ d ∈ sievePlus P D,
            |(muSign d / (d : ℝ)) *
              ((∑ q ∈ Ioc ⌊x / (4 * (d : ℝ))⌋₊ ⌊x / (d : ℝ)⌋₊, (1 : ℝ) / (q : ℝ)) -
                Real.log 4)| :=
          sum_le_sum fun d _ ↦ le_abs_self _
      _ ≤ ∑ _d ∈ sievePlus P D, (3 : ℝ) / x := by
          refine sum_le_sum fun d hd ↦ ?_
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (hd_lt d hd).1
          rw [abs_mul, abs_div, show |muSign d| = 1 by simp [muSign], abs_of_pos hd_pos]
          calc
            (1 / (d : ℝ)) *
                |(∑ q ∈ Ioc ⌊x / (4 * (d : ℝ))⌋₊ ⌊x / (d : ℝ)⌋₊, (1 : ℝ) / (q : ℝ)) -
                  Real.log 4|
              ≤ (1 / (d : ℝ)) * (3 * (d : ℝ) / x) :=
                mul_le_mul_of_nonneg_left (hinner_approx d hd) (by positivity)
            _ = 3 / x := by field_simp
      _ = ((sievePlus P D).card : ℝ) * (3 / x) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ D * (3 / x) := mul_le_mul_of_nonneg_right hcard_D (by positivity)
      _ = 3 * x ^ (-(1 / 10 : ℝ)) := by
          dsimp only [D]
          have : x ^ (9 / 10 : ℝ) / x = x ^ (-(1 / 10 : ℝ)) := by
            calc x ^ (9 / 10 : ℝ) / x = x ^ (9 / 10 : ℝ) / x ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = x ^ ((9 / 10 : ℝ) - 1) := (Real.rpow_sub hx_pos (9 / 10) 1).symm
              _ = x ^ (-(1 / 10 : ℝ)) := by norm_num
          rw [mul_div_left_comm, this]
  have hsplit : ∑ d ∈ sievePlus P D, (muSign d / (d : ℝ)) *
        ∑ q ∈ Ioc ⌊x / (4 * (d : ℝ))⌋₊ ⌊x / (d : ℝ)⌋₊, (1 : ℝ) / (q : ℝ) =
      (∑ d ∈ sievePlus P D, (muSign d / (d : ℝ)) * Real.log 4) +
      ∑ d ∈ sievePlus P D, (muSign d / (d : ℝ)) *
        ((∑ q ∈ Ioc ⌊x / (4 * (d : ℝ))⌋₊ ⌊x / (d : ℝ)⌋₊, (1 : ℝ) / (q : ℝ)) -
          Real.log 4) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- **Corollary 5.3 (Sieve tail bound on `U_P^{(4)}(P^s)` for `P ≥ P₁`, `s ≥ 6 λ₁`, (5.5))**. -/
theorem windowU_sieve_tail (hm : MertensCertBounds) {P : ℕ} (hP : tailP1 ≤ P)
    {s : ℝ} (hs : 6 * tailLambda1 ≤ s) :
    windowU P ((P : ℝ) ^ s) / (mertensD (P : ℝ) * Real.log 4) - 1 ≤
      991 * Real.exp (-(9 / 5 : ℝ) * Real.exp (-(16 / 100 : ℝ) / tailR1) * s) +
      (3 * Real.exp Real.eulerMascheroniConstant * Real.exp ((16 / 100 : ℝ) / tailR1) * tailR1 /
        Real.log 4) * Real.exp (-(tailR1 / 10) * s) := by
  have hR1_bounds : (200301186 : ℝ) / 10000000 < tailR1 ∧
      tailR1 < (200301187 : ℝ) / 10000000 := by
    unfold tailR1 tailP1; push_cast; exact log_P1_bounds
  have hR1_pos : 0 < tailR1 := by linarith [hR1_bounds.1]
  have hP1_val : (tailP1 : ℝ) = 500000000 := by unfold tailP1; norm_num
  have hlam1_gt : (99999999 : ℝ) / 100000000 < tailLambda1 := by
    unfold tailLambda1
    rw [lt_inv_comm₀ (by norm_num) (by positivity), hP1_val]
    have : 1 / ((500000000 : ℝ) * tailR1) < 1 / (500000000 * 20) :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith [hR1_bounds.1])
    linarith
  have hs_gt : (599 / 100 : ℝ) < s := by linarith
  have hP2 : 2 ≤ P := by unfold tailP1 at hP; omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hP_ge : (500000000 : ℝ) ≤ (P : ℝ) := by rw [← hP1_val]; exact_mod_cast hP
  set rP : ℝ := Real.log (P : ℝ)
  have hrP_ge : tailR1 ≤ rP := Real.log_le_log (by unfold tailP1; norm_num) (by exact_mod_cast hP)
  set x : ℝ := (P : ℝ) ^ s
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hP_pos s
  set D : ℝ := x ^ (9 / 10 : ℝ)
  have hD_eq : D = (P : ℝ) ^ ((9 / 10 : ℝ) * s) := by
    dsimp only [D, x]; rw [← Real.rpow_mul hP_pos.le, mul_comm]
  have hP_lt_D : (P : ℝ) < D := by
    rw [hD_eq]; conv_lhs => rw [← Real.rpow_one (P : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < P by omega)) (by linarith)
  have hD_pos : 0 < D := lt_trans hP_pos hP_lt_D
  have hx10_gt : (40 : ℝ) < x ^ (1 / 10 : ℝ) := by
    have h1 : x ^ (1 / 10 : ℝ) = Real.exp ((s / 10) * rP) := by
      dsimp only [x, rP]
      rw [← Real.rpow_mul hP_pos.le, Real.rpow_def_of_pos hP_pos]; congr 1; ring
    have h2 : (11 : ℝ) < (s / 10) * rP := by nlinarith [hR1_bounds.1]
    have h3 : (40 : ℝ) < Real.exp 11 := by
      have : (64 : ℝ) = Real.exp (6 * Real.log 2) := by
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
          Real.exp_log (by norm_num)]; norm_num
      have hl : 6 * Real.log 2 < 11 := by linarith [log_two_tight.2]
      linarith [Real.exp_lt_exp.mpr hl]
    rw [h1]; exact lt_trans h3 (Real.exp_lt_exp.mpr h2)
  have hU_step : windowU P x ≤
      Real.log 4 * (mertensD (P : ℝ) + sieveErr P D) + 3 * x ^ (-(1 / 10 : ℝ)) :=
    windowU_le_sieveErr hP2 hx_pos hP_lt_D hx10_gt
  -- Apply Mertens Tier 1 at P ≥ P₁ and Theorem 5.2(3) (constant 991 at ŝ ≥ 5)
  have hm1 := hm.tier1 (P : ℝ) hP_ge
  have herr_le : (16 / 100 : ℝ) / rP ≤ (16 / 100 : ℝ) / tailR1 :=
    div_le_div_of_nonneg_left (by norm_num) hR1_pos hrP_ge
  have hlogM : Real.log (mertensM (P : ℝ)) =
      Real.log (mertensD (P : ℝ) * rP) + Real.eulerMascheroniConstant := by
    unfold mertensM
    rw [mul_assoc, Real.log_mul (Real.exp_pos _).ne'
      (mul_pos (mertensD_pos _) (lt_of_lt_of_le hR1_pos hrP_ge)).ne', Real.log_exp]
    dsimp only [rP]; ring
  have hMP_pos : 0 < mertensM (P : ℝ) :=
    mul_pos (mul_pos (Real.exp_pos _) (mertensD_pos _)) (lt_of_lt_of_le hR1_pos hrP_ge)
  have hMP_lo : Real.exp (-(16 / 100 : ℝ) / tailR1) ≤ mertensM (P : ℝ) := by
    rw [← Real.exp_log hMP_pos, hlogM]
    have := (abs_le.mp (hm1.trans herr_le)).1
    exact Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
  have hMP_hi : (1 : ℝ) / mertensD (P : ℝ) ≤
      Real.exp Real.eulerMascheroniConstant * Real.exp ((16 / 100 : ℝ) / tailR1) * rP := by
    have hinv : Real.exp (-(16 / 100 : ℝ) / tailR1) ≤ mertensM (P : ℝ) := hMP_lo
    have hmul : (1 : ℝ) ≤ mertensM (P : ℝ) * Real.exp ((16 / 100 : ℝ) / tailR1) := by
      calc (1 : ℝ) = Real.exp (-(16 / 100 : ℝ) / tailR1) * Real.exp ((16 / 100 : ℝ) / tailR1) := by
            rw [← Real.exp_add, show -(16 / 100 : ℝ) / tailR1 + (16 / 100) / tailR1 = 0 by ring,
              Real.exp_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
    rw [div_le_iff₀ (mertensD_pos _)]
    unfold mertensM at hmul; dsimp only [rP]; linarith [show
      Real.exp Real.eulerMascheroniConstant * Real.exp ((16 / 100 : ℝ) / tailR1) *
        Real.log (P : ℝ) * mertensD (P : ℝ) =
      Real.exp Real.eulerMascheroniConstant * mertensD (P : ℝ) * Real.log (P : ℝ) *
        Real.exp ((16 / 100 : ℝ) / tailR1) by ring]
  -- Bound ŝ(P, D) = (9/10) * M(P) * s ≥ (9/10) * exp(-0.16 / R₁) * s > 5
  set sh : ℝ := Real.exp Real.eulerMascheroniConstant * mertensD (P : ℝ) * Real.log D
  have hsh_eq : sh = (9 / 10 : ℝ) * mertensM (P : ℝ) * s := by
    dsimp only [sh, mertensM]
    rw [hD_eq, Real.log_rpow hP_pos]; ring
  have hsh_ge : (9 / 10 : ℝ) * Real.exp (-(16 / 100 : ℝ) / tailR1) * s ≤ sh := by
    rw [hsh_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMP_lo (by norm_num))
      (by linarith)
  have hsh_ge5 : (5 : ℝ) ≤ sh := by
    have he_lo : (99 / 100 : ℝ) ≤ Real.exp (-(16 / 100 : ℝ) / tailR1) := by
      have : -(1 / 100 : ℝ) ≤ -(16 / 100 : ℝ) / tailR1 := by
        rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith [hR1_bounds.1]
      linarith [Real.add_one_le_exp (-(16 / 100 : ℝ) / tailR1)]
    nlinarith
  have h991 := (sieveErr_decay hm.sieve_kappa hm.sieve_mu0 hm.sieve_z84).2.2.2 P hP2 D hP_lt_D
    hsh_ge5
  have hterm1 : sieveErr P D / mertensD (P : ℝ) ≤
      991 * Real.exp (-(9 / 5 : ℝ) * Real.exp (-(16 / 100 : ℝ) / tailR1) * s) := by
    rw [div_le_iff₀ (mertensD_pos _)]
    calc
      sieveErr P D ≤ 991 * mertensD (P : ℝ) * Real.exp (-2 * sh) := h991
      _ ≤ 991 * Real.exp (-(9 / 5 : ℝ) * Real.exp (-(16 / 100 : ℝ) / tailR1) * s) *
            mertensD (P : ℝ) := by
          have hex : Real.exp (-2 * sh) ≤
              Real.exp (-(9 / 5 : ℝ) * Real.exp (-(16 / 100 : ℝ) / tailR1) * s) :=
            Real.exp_le_exp.mpr (by linarith)
          linarith [mul_le_mul_of_nonneg_left hex
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 991) (mertensD_pos (P : ℝ)).le)]
  -- Bound second term: rP * exp(-(s/10) rP) ≤ R₁ * exp(-(s/10) R₁) (as (s/10) R₁ > 1)
  have hterm2 : (3 * x ^ (-(1 / 10 : ℝ))) / (mertensD (P : ℝ) * Real.log 4) ≤
      (3 * Real.exp Real.eulerMascheroniConstant * Real.exp ((16 / 100 : ℝ) / tailR1) * tailR1 /
        Real.log 4) * Real.exp (-(tailR1 / 10) * s) := by
    have hl4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hx_neg : x ^ (-(1 / 10 : ℝ)) = Real.exp (-((s / 10) * rP)) := by
      dsimp only [x, rP]
      rw [← Real.rpow_mul hP_pos.le, Real.rpow_def_of_pos hP_pos]; congr 1; ring
    have hr_anti : rP * Real.exp (-((s / 10) * rP)) ≤
        tailR1 * Real.exp (-((s / 10) * tailR1)) :=
      mul_exp_neg_mul_anti (by linarith) (by nlinarith [hR1_bounds.1]) hrP_ge
    calc
      (3 * x ^ (-(1 / 10 : ℝ))) / (mertensD (P : ℝ) * Real.log 4)
        = (3 / Real.log 4) * (1 / mertensD (P : ℝ)) * Real.exp (-((s / 10) * rP)) := by
          rw [hx_neg]; ring
      _ ≤ (3 / Real.log 4) *
            (Real.exp Real.eulerMascheroniConstant * Real.exp ((16 / 100 : ℝ) / tailR1) * rP) *
            Real.exp (-((s / 10) * rP)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMP_hi (by positivity))
            (Real.exp_pos _).le
      _ = (3 * Real.exp Real.eulerMascheroniConstant * Real.exp ((16 / 100 : ℝ) / tailR1) /
            Real.log 4) * (rP * Real.exp (-((s / 10) * rP))) := by ring
      _ ≤ (3 * Real.exp Real.eulerMascheroniConstant * Real.exp ((16 / 100 : ℝ) / tailR1) /
            Real.log 4) * (tailR1 * Real.exp (-((s / 10) * tailR1))) :=
          mul_le_mul_of_nonneg_left hr_anti (by positivity)
      _ = _ := by
          rw [show -((s / 10) * tailR1) = -(tailR1 / 10) * s by ring]; ring
  -- Combine hU_step, hterm1, hterm2
  have hden_pos : 0 < mertensD (P : ℝ) * Real.log 4 :=
    mul_pos (mertensD_pos _) (Real.log_pos (by norm_num))
  have hdiv := div_le_div_of_nonneg_right hU_step hden_pos.le
  have halg : (Real.log 4 * (mertensD (P : ℝ) + sieveErr P D) + 3 * x ^ (-(1 / 10 : ℝ))) /
        (mertensD (P : ℝ) * Real.log 4) - 1 =
      sieveErr P D / mertensD (P : ℝ) +
        (3 * x ^ (-(1 / 10 : ℝ))) / (mertensD (P : ℝ) * Real.log 4) := by
    have hD_ne : mertensD (P : ℝ) ≠ 0 := (mertensD_pos _).ne'
    have hl_ne : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp; ring
  linarith

end Erdos542

end
