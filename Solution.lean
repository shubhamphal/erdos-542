module

public import Erdos542.Closure

/-!
# Solution — Erdős Problem #542 (Pure-Kernel Layer 1)

Re-exports `Erdos542.erdos_542_one_add_little_o_of_cert` and `Erdos542.erdos_542_effective_of_cert`
from `Erdos542.Closure` (strictly `[propext, Classical.choice, Quot.sound]`, zero `native_decide`)
for mechanical verification by `lake comparator` against `Challenge.lean`. See `Erdos542.lean` for
the unconditional theorems discharging `Cert.allCertsValid = true` via a single `native_decide`.
-/
