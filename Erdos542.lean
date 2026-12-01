module

public import Erdos542.Closure
meta import Erdos542.Cert

@[expose] public section

/-!
# Erdős Problem #542 (`erdos_542.variants.one_add_little_o` and Effective Quantitative Rate)

We give an unconditional, self-contained elementary proof of the open variant
`Erdos542.erdos_542.variants.one_add_little_o` of Erdős Problem #542, together with an explicit
effective quantitative rate `Erdos542.erdos_542_effective`: every LCM-free subset
`A ⊆ {1, …, n}` (`∀ a b ∈ A, a ≠ b → n < Nat.lcm a b`) satisfies `∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o(1)`
as `n → ∞`, and explicitly

* `∑ a ∈ A, (1 : ℝ) / a ≤ 1 + (3 / 2) / (log (log n)) ^ (13 / 10)` for all `n ≥ 16`, and
* `∑ a ∈ A, (1 : ℝ) / a ≤ 1 + (1 / 100) / (log (log n)) ^ (13 / 10)` for all
  `n ≥ ⌈exp 1_015_000_000⌉₊`.

The proof avoids the Prime Number Theorem, complex `ζ(s)`, Rosser–Schoenfeld inequalities,
Schinzel–Szekeres, and stored certificate tables, and is organized in a strict two-layer
architecture:

* **Layer 1** (`0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):
  * `Erdos542/Dual.lean` — `Erdos542.IsLcmFree`, arithmetic-progression harmonic bounds,
    divisibility-chain and least-prime-factor duals, and the mod-`210` `K = 4` tail drive;
  * `Erdos542/Chebyshev.lean` — elementary Stirling and period-`30` Chebyshev bounds plus the
    one-shot running-max Diamond–Erdős identity (`psi_tiers_of_cert`);
  * `Erdos542/Mertens.lean` — pure-real Euler-product proof of explicit Mertens bounds (`C_M = -γ`)
    and prime-walk soundness (`mertens_tiers_and_sieve_of_cert`);
  * `Erdos542/Sieve.lean` — elementary `B = 4` upper-bound Mertens linear sieve and window tail
    bound (`windowU_sieve_tail`);
  * `Erdos542/Buchstab.lean` — closed-form 1D `K = 4` Buchstab window recurrence across tiers `T₀`
    and `T₁` (`buchstab_tier0_bounds`, `buchstab_tier1_bounds`);
  * `Erdos542/BaseCert.lean` — exact soundness of the self-generating mod-`210` dual base
    certificate (`checkBaseCert_sound`);
  * `Erdos542/Closure.lean` — Condition (A), five-case Condition (D'), and the pure Layer-1
    theorems `Erdos542.erdos_542_effective_of_cert` and
    `Erdos542.erdos_542_one_add_little_o_of_cert`.
* **Layer 2**: `Erdos542/Cert.lean` defines the pure, total, structurally-recursive `Nat`/`Int`
  checker `Erdos542.Cert.allCertsValid : Bool` (`0` imports, `0` stored tables, `0` `Float`/`IO`),
  discharged below by the single isolated `private theorem allCertsValid_eq_true` to yield the
  unconditional theorems `Erdos542.erdos_542.variants.one_add_little_o` and
  `Erdos542.erdos_542_effective`.
-/

open Filter
open scoped Topology

namespace Erdos542

set_option linter.style.nativeDecide false in
/-- Layer-2 discharge of the pure total `Nat`/`Int` finite certificate checker. -/
private theorem allCertsValid_eq_true : Cert.allCertsValid = true := by
  native_decide

/-- Unconditional resolution of the open variant `Erdos542.erdos_542.variants.one_add_little_o`
(`FormalConjectures/ErdosProblems/542.lean:128–131`): every LCM-free subset `A ⊆ {1, …, n}`
satisfies `∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o(1)` as `n → ∞`. -/
theorem erdos_542.variants.one_add_little_o :
    ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
      ∀ (n : ℕ) (A : Finset ℕ), IsLcmFree n A → ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o n :=
  erdos_542_one_add_little_o_of_cert allCertsValid_eq_true

/-- Unconditional effective quantitative `(log (log n)) ^ (-13 / 10)` upper bound for all LCM-free
subsets `A ⊆ {1, …, n}`: constant `3 / 2` for all `n ≥ 16`, and constant `1 / 100` for all
`n ≥ ⌈exp 1_015_000_000⌉₊`. -/
theorem erdos_542_effective :
    (∀ (n : ℕ), 16 ≤ n → ∀ (A : Finset ℕ), IsLcmFree n A →
      ∑ a ∈ A, (1 : ℝ) / a ≤
        1 + (3 / 2 : ℝ) / (Real.log (Real.log (n : ℝ))) ^ (13 / 10 : ℝ)) ∧
    (∀ (n : ℕ), ⌈Real.exp 1015000000⌉₊ ≤ n → ∀ (A : Finset ℕ), IsLcmFree n A →
      ∑ a ∈ A, (1 : ℝ) / a ≤
        1 + (1 / 100 : ℝ) / (Real.log (Real.log (n : ℝ))) ^ (13 / 10 : ℝ)) :=
  erdos_542_effective_of_cert allCertsValid_eq_true

end Erdos542

set_option linter.hashCommand false in
/--
info: 'Erdos542.erdos_542_one_add_little_o_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Erdos542.erdos_542_one_add_little_o_of_cert

set_option linter.hashCommand false in
/--
info: 'Erdos542.erdos_542_effective_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Erdos542.erdos_542_effective_of_cert

set_option linter.hashCommand false in
/--
info: 'Erdos542.erdos_542.variants.one_add_little_o' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Erdos542.allCertsValid_eq_true._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Erdos542.erdos_542.variants.one_add_little_o

set_option linter.hashCommand false in
/--
info: 'Erdos542.erdos_542_effective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Erdos542.allCertsValid_eq_true._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Erdos542.erdos_542_effective

end
