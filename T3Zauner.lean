import QInfoKernel.Frames
import T3Zauner.Defs
import T3Zauner.Spec
import T3Zauner.Subproblems

/-!
# T3Zauner: Zauner's Conjecture & Bos–Waldron Overlap Characterization (Weyl–Heisenberg SIC-POVMs)

Root module of the verified library.
Only `QInfoKernel.Frames`, `T3Zauner.Defs`, `T3Zauner.Spec` (frozen, `sorry`-free definitions and
target propositions), `T3Zauner.Subproblems` (maintainer-protected decomposition subproblems),
and maintainer-promoted `sorry`-free modules under `T3Zauner.Proofs.*` may be imported here.
`T3Zauner.Suggested` is intentionally NOT imported so `lake build T3Zauner` stays 0-`sorry`.
-/
