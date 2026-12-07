module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# QInfoKernel.Frames: POVMs, MUBs, Complex Hadamard Matrices, ETFs & SIC-POVMs (81P15)

Audited finite-dimensional definitions for quantum measurement & state geometry problems
(MSC2020 `81P15`: MUB existence, Zauner's SIC-POVM conjecture, complex Hadamard matrices,
equiangular tight frames, and Weyl-Heisenberg operators).
-/

@[expose] public section

namespace QInfoKernel

open Matrix
open scoped ComplexOrder BigOperators

noncomputable section

/-- A finite-outcome positive operator-valued measure (POVM) in dimension `d` with `m` outcomes. -/
structure POVM (d m : ℕ) where
  effect : Fin m → Matrix (Fin d) (Fin d) ℂ
  isPosSemidef : ∀ i, (effect i).PosSemidef
  sum_eq_one : (∑ i : Fin m, effect i) = (1 : Matrix (Fin d) (Fin d) ℂ)

/-- Standard Hermitian inner product `⟨u, v⟩ = ∑ j, star (u j) * v j` on `ℂ^d`. -/
def cInner {d : ℕ} (u v : Fin d → ℂ) : ℂ :=
  ∑ j : Fin d, star (u j) * v j

/-- A family of `d` vectors in `ℂ^d` is an orthonormal basis iff `⟨e_i, e_j⟩ = δ_{ij}`. -/
def IsOrthonormalBasis {d : ℕ} (B : Fin d → (Fin d → ℂ)) : Prop :=
  ∀ i j : Fin d, cInner (B i) (B j) = if i = j then 1 else 0

/-- A collection of `k` bases in `ℂ^d` is mutually unbiased (MUB) iff each basis is orthonormal
and `|⟨B_a(i), B_b(j)⟩|² = 1/d` for all `a ≠ b` and all `i, j`. -/
def IsMUB {d k : ℕ} (bases : Fin k → Fin d → (Fin d → ℂ)) : Prop :=
  (∀ a, IsOrthonormalBasis (bases a)) ∧
  (∀ a b : Fin k, a ≠ b → ∀ i j : Fin d,
    Complex.normSq (cInner (bases a i) (bases b j)) = (1 : ℝ) / (d : ℝ))

/-- A `d × d` complex Hadamard matrix: every entry has modulus 1 and `H * H† = d • I`. -/
def IsComplexHadamard {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ i j : Fin d, Complex.normSq (H i j) = 1) ∧
  H * Hᴴ = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- A unit-norm equiangular system of `m` vectors in `ℂ^d` with common overlap `α : ℝ`. -/
def IsEquiangularUnitLines {d m : ℕ} (α : ℝ) (v : Fin m → (Fin d → ℂ)) : Prop :=
  (∀ i : Fin m, cInner (v i) (v i) = 1) ∧
  (∀ i j : Fin m, i ≠ j → Complex.normSq (cInner (v i) (v j)) = α)

/-- A rank-1 Symmetric Informationally Complete POVM (SIC-POVM) in dimension `d`:
`d²` unit vectors in `ℂ^d` with `|⟨v_i, v_j⟩|² = 1 / (d + 1)` for all `i ≠ j`. -/
def IsSICPOVM (d : ℕ) (v : Fin (d * d) → (Fin d → ℂ)) : Prop :=
  IsEquiangularUnitLines ((1 : ℝ) / ((d : ℝ) + 1)) v

/-- Canonical Weyl-Heisenberg shift matrix `X` in dimension `d` (`d ≥ 1`): `(X)_{i,j} = δ_{i, j+1 mod d}`. -/
def weylHeisenbergShift (d : ℕ) [NeZero d] : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if i.val = (j.val + 1) % d then 1 else 0

/-- Canonical Weyl-Heisenberg clock matrix `Z` in dimension `d` (`d ≥ 1`):
`(Z)_{i,j} = δ_{i,j} exp(2π i j / d)`. -/
def weylHeisenbergClock (d : ℕ) [NeZero d] : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun j : Fin d =>
    Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / (d : ℂ))

/-- Sanity lemma: the standard basis of `ℂ^d` is an orthonormal basis. -/
theorem stdBasis_isOrthonormalBasis (d : ℕ) :
    IsOrthonormalBasis (fun i j : Fin d => if i = j then (1 : ℂ) else 0) := by
  intro i j
  unfold cInner
  simp [Finset.sum_ite_eq, Finset.mem_univ]

end

end QInfoKernel

end
