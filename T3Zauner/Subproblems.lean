import T3Zauner.Spec

/-!
# T3Zauner.Subproblems — Maintainer-Protected Subproblem Registry (DO NOT MODIFY IN PROOF PRs)

This file defines frozen, `sorry`-free subproblem propositions (`Prop`) approved by
maintainers for decomposition reductions (`Mx_reduce`) in `Deepmodeling-math/t3-qinfo-zauner`.

Security Policy (P1 v3 Anti-Cheat):
- Proof and reduction PRs MUST NOT define ad-hoc subproblems in `T3Zauner/Proofs/` and
  register them as reduction `children` in `roadmap.json`.
- Every `child` listed in `roadmap.json` under `milestones[*].reductions[*].children`
  must be pre-registered in `scripts/subproblems.json`, verified by SHA-256 in
  `scripts/spec_checksums.json`, and definitionally matched (`rfl`) in Lean 4 against
  this protected file (or an authorized upstream milestone target in `T3Zauner/Spec.lean`).
- Initially the subproblem table is empty while M1–M3 are open as warmup milestones.
  To propose new decomposition subproblems (e.g. dimension-specific slices of Zauner's
  conjecture or Stark-conjecture reduction nodes for M4), open an Issue or proposal PR
  for maintainer review; once approved, maintainers add the subproblem here and regenerate
  `scripts/spec_checksums.json`.
-/

namespace T3Zauner.Subproblems

end T3Zauner.Subproblems
