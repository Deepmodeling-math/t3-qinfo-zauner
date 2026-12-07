import QInfoKernel.Frames
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Weyl–Heisenberg SIC-POVM & Bos–Waldron Overlap Equations (`WHSICOverlapsDefs`)

Audited domain definitions for formalizing Zauner's Conjecture in the Weyl–Heisenberg SIC
overlap framework of:
  Len Bos and Shayne Waldron, *"Equations for the overlaps of a SIC"*,
  arXiv:2405.14123 (2024), Section 1 & Theorem 2.1 (`cvcharthm`).

This module builds directly on `QInfoKernel.Frames` (`weylHeisenbergShift`,
`weylHeisenbergClock`, `cInner`, `IsSICPOVM`) from the audited `v0.2` Track A kernel:
1. Primitive `d`-th root of unity `whRoot d = exp(2π i / d)` and Weyl–Heisenberg
   displacement operators `whOp d j k = S^j Ω^k` for `(j, k) ∈ Fin d × Fin d`.
2. Fiducial overlap matrix `whOverlap d v j k = ⟨v, S^j Ω^k v⟩` (matching Bos–Waldron's
   `c_{jk} = ⟨S^j Ω^k v, v⟩` under standard Hermitian inner product linearity).
3. Projective Fourier reconstruction operator `whReconstruction d c = (1/d) ∑_{j,k} c_{jk} (S^j Ω^k)†`
   and the Bos–Waldron quartic overlap characterization `IsBosWaldronSICOverlap d c`
   (Theorem 2.1 of arXiv:2405.14123).
4. Weyl–Heisenberg SIC fiducial predicate `IsWHSICFiducial d v` and dimension-level
   existence predicate `HasWHSICFiducial d`.

Machine-verified sanity theorems proved in this file (zero `sorry`):
- Unitarity of `weylHeisenbergShift`, `weylHeisenbergClock`, and every displacement `whOp d j k`.
- Weyl–Heisenberg commutation relation `Ω S = ω S Ω` and `whOp_zero_zero`.
- Exact bridge `whSicFiducial_to_sicPOVM`: every Weyl–Heisenberg SIC fiducial vector
  generates a valid rank-1 `QInfoKernel.IsSICPOVM d`.
- Explicit non-vacuity witness `whSicFiducial_d3_hesse`: the exact `d = 3` Hesse fiducial
  `v = (0, 1/√2, -1/√2)` satisfies `IsWHSICFiducial 3 v` (hence `HasWHSICFiducial 3`).
-/

namespace QInfoTargets

open Matrix BigOperators
open scoped ComplexOrder

noncomputable section

/-- Primitive `d`-th root of unity `ω = exp(2π i / d)`. -/
def whRoot (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))

/-- Weyl–Heisenberg displacement operator `ρ_{j,k} = S^j Ω^k` in dimension `d`,
reusing `QInfoKernel.weylHeisenbergShift` and `QInfoKernel.weylHeisenbergClock`. -/
def whOp (d : ℕ) [NeZero d] (j k : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  (QInfoKernel.weylHeisenbergShift d) ^ j.val * (QInfoKernel.weylHeisenbergClock d) ^ k.val

/-- Overlap `c_{j,k}(v) = ∑_r conj(v_r) * (S^j Ω^k v)_r` of a vector `v ∈ ℂ^d`
under the Weyl–Heisenberg displacement `S^j Ω^k` (Eq. (1.5) of arXiv:2405.14123). -/
def whOverlap (d : ℕ) [NeZero d] (v : Fin d → ℂ) (j k : Fin d) : ℂ :=
  QInfoKernel.cInner v (whOp d j k *ᵥ v)

/-- Projective Fourier reconstruction operator `T c = (1 / d) ∑_{j,k} c_{j,k} (S^j Ω^k)†`
(Eq. (2.2) of arXiv:2405.14123). -/
def whReconstruction (d : ℕ) [NeZero d] (c : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((d : ℂ)⁻¹) • ∑ j : Fin d, ∑ k : Fin d, c j k • (whOp d j k)ᴴ

/-- Modular negation on `Fin d` (identifying `Fin d` with `ℤ / dℤ`). -/
def finModNeg {d : ℕ} [NeZero d] (j : Fin d) : Fin d :=
  ⟨(d - j.val) % d, Nat.mod_lt _ (NeZero.pos d)⟩

/-- Bos–Waldron overlap characterization of a Weyl–Heisenberg SIC fiducial projector
(Theorem 2.1 of arXiv:2405.14123):
(i) `c_{j,k} = ω^{-jk} conj(c_{-j,-k})`,
(ii) `c_{0,0} = 1`,
(iii) `|c_{j,k}|² = 1 / (d + 1)` for `(j, k) ≠ (0, 0)`,
(iv) `Tr((T c)⁴) = 1`. -/
def IsBosWaldronSICOverlap (d : ℕ) [NeZero d] (c : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ j k : Fin d,
    c j k = (whRoot d) ^ (-(j.val * k.val : ℤ)) * star (c (finModNeg j) (finModNeg k))) ∧
  c ⟨0, NeZero.pos d⟩ ⟨0, NeZero.pos d⟩ = 1 ∧
  (∀ j k : Fin d, (j.val ≠ 0 ∨ k.val ≠ 0) →
    Complex.normSq (c j k) = (1 : ℝ) / ((d : ℝ) + 1)) ∧
  ((whReconstruction d c) ^ 4).trace = 1

/-- A unit vector `v ∈ ℂ^d` is a Weyl–Heisenberg SIC fiducial vector (Eq. (1.4) of
arXiv:2405.14123) iff `⟨v, v⟩ = 1` and `|⟨v, S^j Ω^k v⟩|² = 1 / (d + 1)` for all
`(j, k) ≠ (0, 0)`. -/
def IsWHSICFiducial (d : ℕ) [NeZero d] (v : Fin d → ℂ) : Prop :=
  QInfoKernel.cInner v v = 1 ∧
  ∀ j k : Fin d, (j.val ≠ 0 ∨ k.val ≠ 0) →
    Complex.normSq (whOverlap d v j k) = (1 : ℝ) / ((d : ℝ) + 1)

/-- Dimension-level existence predicate for a Weyl–Heisenberg SIC fiducial vector in `ℂ^d`. -/
def HasWHSICFiducial (d : ℕ) : Prop :=
  ∃ (h : NeZero d) (v : Fin d → ℂ), @IsWHSICFiducial d h v

lemma whShift_mul_conjTranspose (d : ℕ) [NeZero d] :
    QInfoKernel.weylHeisenbergShift d * (QInfoKernel.weylHeisenbergShift d)ᴴ = 1 := by
  ext i j
  simp only [QInfoKernel.weylHeisenbergShift, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.one_apply]
  have hd : 0 < d := NeZero.pos d
  let k0 : Fin d := ⟨(i.val + d - 1) % d, Nat.mod_lt _ hd⟩
  have hk0 : i.val = (k0.val + 1) % d := by
    dsimp [k0]
    have hi : i.val < d := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0]
      have h1 : (0 + d - 1) % d = d - 1 := by
        rw [Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : d - 1 + 1 = d := by omega
      rw [h2, Nat.mod_self]
    · have h1 : (i.val + d - 1) % d = i.val - 1 := by
        have : i.val + d - 1 = (i.val - 1) + d := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : i.val - 1 + 1 = i.val := by omega
      rw [h2, Nat.mod_eq_of_lt hi]
  have huniq : ∀ k : Fin d, i.val = (k.val + 1) % d → k = k0 := by
    intro k hk
    ext
    have hi : i.val < d := i.isLt
    have hklt : k.val < d := k.isLt
    dsimp [k0]
    by_cases hlast : k.val + 1 = d
    · have hi0 : i.val = 0 := by rw [hk, hlast, Nat.mod_self]
      rw [hi0]
      have : (0 + d - 1) % d = d - 1 := by
        rw [Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      omega
    · have hmod : (k.val + 1) % d = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hk
      have : (i.val + d - 1) % d = k.val := by
        have hsub : i.val + d - 1 = k.val + d := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hklt]
      exact this.symm
  rw [Finset.sum_eq_single k0]
  · simp only [hk0, ↓reduceIte, one_mul]
    by_cases hij : i = j
    · subst hij
      simp [hk0]
    · simp only [hij, ↓reduceIte]
      have hne : j.val ≠ (k0.val + 1) % d := by
        intro hj
        apply hij
        ext
        omega
      simp [hne]
  · intro k _ hk_ne
    have hne : i.val ≠ (k.val + 1) % d := fun h => hk_ne (huniq k h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ k0) h

lemma whShift_conjTranspose_mul (d : ℕ) [NeZero d] :
    (QInfoKernel.weylHeisenbergShift d)ᴴ * QInfoKernel.weylHeisenbergShift d = 1 := by
  ext i j
  simp only [QInfoKernel.weylHeisenbergShift, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.one_apply]
  have hd : 0 < d := NeZero.pos d
  let k0 : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ hd⟩
  rw [Finset.sum_eq_single k0]
  · simp only [k0, ↓reduceIte, star_one, one_mul]
    by_cases hij : i = j
    · subst hij
      simp
    · simp only [hij, ↓reduceIte]
      have hne : (i.val + 1) % d ≠ (j.val + 1) % d := by
        intro heq
        apply hij
        ext
        have hi : i.val < d := i.isLt
        have hj : j.val < d := j.isLt
        by_cases hi1 : i.val + 1 = d <;> by_cases hj1 : j.val + 1 = d
        · omega
        · rw [hi1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [hj1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
      simp [hne]
  · intro k _ hk_ne
    have hne : k.val ≠ (i.val + 1) % d := by
      intro hk
      apply hk_ne
      ext
      exact hk
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ k0) h

lemma exp_imag_mul_star (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) * star (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

lemma whClock_mul_conjTranspose (d : ℕ) [NeZero d] :
    QInfoKernel.weylHeisenbergClock d * (QInfoKernel.weylHeisenbergClock d)ᴴ = 1 := by
  unfold QInfoKernel.weylHeisenbergClock
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
    have harg : (2 * (Real.pi : ℂ) * Complex.I * (i.val : ℂ) / (d : ℂ)) =
        (((2 * Real.pi * (i.val : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg]
    exact exp_imag_mul_star (2 * Real.pi * (i.val : ℝ) / (d : ℝ))
  · simp [hij]

lemma whClock_conjTranspose_mul (d : ℕ) [NeZero d] :
    (QInfoKernel.weylHeisenbergClock d)ᴴ * QInfoKernel.weylHeisenbergClock d = 1 := by
  unfold QInfoKernel.weylHeisenbergClock
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
    rw [mul_comm]
    have harg : (2 * (Real.pi : ℂ) * Complex.I * (i.val : ℂ) / (d : ℂ)) =
        (((2 * Real.pi * (i.val : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg]
    exact exp_imag_mul_star (2 * Real.pi * (i.val : ℝ) / (d : ℝ))
  · simp [hij]

lemma unitary_pow_mul_conjTranspose {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U * Uᴴ = 1) (m : ℕ) : U ^ m * (U ^ m)ᴴ = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU,
      Matrix.one_mul, ih]

lemma unitary_pow_conjTranspose_mul {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : Uᴴ * U = 1) (m : ℕ) : (U ^ m)ᴴ * U ^ m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU,
      Matrix.one_mul, ih]

/-- Every Weyl–Heisenberg displacement operator `S^j Ω^k` is unitary (`U U† = I`). -/
theorem whOp_mul_conjTranspose (d : ℕ) [NeZero d] (j k : Fin d) :
    whOp d j k * (whOp d j k)ᴴ = 1 := by
  unfold whOp
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((QInfoKernel.weylHeisenbergClock d) ^ k.val),
    unitary_pow_mul_conjTranspose _ (whClock_mul_conjTranspose d) k.val,
    Matrix.one_mul,
    unitary_pow_mul_conjTranspose _ (whShift_mul_conjTranspose d) j.val]

/-- Every Weyl–Heisenberg displacement operator `S^j Ω^k` is unitary (`U† U = I`). -/
theorem whOp_conjTranspose_mul (d : ℕ) [NeZero d] (j k : Fin d) :
    (whOp d j k)ᴴ * whOp d j k = 1 := by
  unfold whOp
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((QInfoKernel.weylHeisenbergShift d) ^ j.val)ᴴ,
    unitary_pow_conjTranspose_mul _ (whShift_conjTranspose_mul d) j.val,
    Matrix.one_mul,
    unitary_pow_conjTranspose_mul _ (whClock_conjTranspose_mul d) k.val]

lemma whOp_zero_zero (d : ℕ) [NeZero d] :
    whOp d ⟨0, NeZero.pos d⟩ ⟨0, NeZero.pos d⟩ = 1 := by
  simp [whOp]

lemma whOverlap_zero_zero (d : ℕ) [NeZero d] (v : Fin d → ℂ) :
    whOverlap d v ⟨0, NeZero.pos d⟩ ⟨0, NeZero.pos d⟩ = QInfoKernel.cInner v v := by
  unfold whOverlap
  rw [whOp_zero_zero, Matrix.one_mulVec]

lemma whRoot_pow_d (d : ℕ) [NeZero d] : (whRoot d) ^ d = 1 := by
  unfold whRoot
  rw [← Complex.exp_nat_mul]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have harg : (d : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hd]
  rw [harg, Complex.exp_two_pi_mul_I]

lemma whRoot_normSq (d : ℕ) : Complex.normSq (whRoot d) = 1 := by
  unfold whRoot
  have harg : (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ)) =
      (((2 * Real.pi / (d : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  have h := exp_imag_mul_star (2 * Real.pi / (d : ℝ))
  rw [Complex.star_def, Complex.mul_conj] at h
  exact_mod_cast h

/-- Fundamental Weyl–Heisenberg commutation relation: `Ω S = ω S Ω`. -/
theorem whClock_mul_whShift (d : ℕ) [NeZero d] :
    QInfoKernel.weylHeisenbergClock d * QInfoKernel.weylHeisenbergShift d =
      (whRoot d) • (QInfoKernel.weylHeisenbergShift d * QInfoKernel.weylHeisenbergClock d) := by
  ext i j
  simp only [QInfoKernel.weylHeisenbergClock, QInfoKernel.weylHeisenbergShift,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i.val = (j.val + 1) % d
  · simp only [h, ↓reduceIte, mul_one, one_mul, whRoot]
    rw [← Complex.exp_add]
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    by_cases hj : j.val + 1 < d
    · have hmod : (j.val + 1) % d = j.val + 1 := Nat.mod_eq_of_lt hj
      rw [hmod]
      congr 1
      push_cast
      field_simp [hd_ne]
      ring
    · have hj_eq : j.val + 1 = d := by omega
      have hmod : (j.val + 1) % d = 0 := by rw [hj_eq, Nat.mod_self]
      rw [hmod]
      have hsub : 2 * (Real.pi : ℂ) * Complex.I / (d : ℂ) +
          2 * Real.pi * Complex.I * (j.val : ℂ) / (d : ℂ) =
          2 * Real.pi * Complex.I := by
        have hjc : (j.val : ℂ) + 1 = (d : ℂ) := by exact_mod_cast hj_eq
        calc
          2 * (Real.pi : ℂ) * Complex.I / (d : ℂ) +
              2 * Real.pi * Complex.I * (j.val : ℂ) / (d : ℂ)
              = 2 * Real.pi * Complex.I * ((j.val : ℂ) + 1) / (d : ℂ) := by ring
          _ = 2 * Real.pi * Complex.I * (d : ℂ) / (d : ℂ) := by rw [hjc]
          _ = 2 * Real.pi * Complex.I := by field_simp [hd_ne]
      rw [hsub, Complex.exp_two_pi_mul_I]
      simp
  · simp [h]

lemma whShift_pow_d (d : ℕ) [NeZero d] : (QInfoKernel.weylHeisenbergShift d) ^ d = 1 := by
  have hpow : ∀ m : ℕ, (QInfoKernel.weylHeisenbergShift d) ^ m =
      Matrix.of fun i j : Fin d => if i.val = (j.val + m) % d then (1 : ℂ) else 0 := by
    intro m
    induction m with
    | zero =>
      ext i j
      simp [Matrix.one_apply, Fin.ext_iff, Nat.mod_eq_of_lt j.isLt]
    | succ m ih =>
      rw [pow_succ, ih]
      ext i j
      simp only [QInfoKernel.weylHeisenbergShift, Matrix.mul_apply, Matrix.of_apply]
      let k0 : Fin d := ⟨(j.val + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩
      rw [Finset.sum_eq_single k0]
      · simp only [k0, ↓reduceIte, mul_one, Nat.mod_add_mod, add_assoc]
        have : j.val + (1 + m) = j.val + (m + 1) := by omega
        rw [this]
      · intro k _ hkne
        have : k.val ≠ (j.val + 1) % d := fun h => hkne (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ k0) h
  rw [hpow d]
  ext i j
  simp [Matrix.one_apply, Fin.ext_iff, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

lemma whClock_pow_d (d : ℕ) [NeZero d] : (QInfoKernel.weylHeisenbergClock d) ^ d = 1 := by
  have hpow : ∀ m : ℕ, (QInfoKernel.weylHeisenbergClock d) ^ m =
      Matrix.diagonal fun j : Fin d => (whRoot d) ^ (m * j.val) := by
    intro m
    induction m with
    | zero =>
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    | succ m ih =>
      rw [pow_succ, ih]
      ext i j
      simp only [QInfoKernel.weylHeisenbergClock, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, whRoot, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      · simp [hij]
  rw [hpow d]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, pow_mul, whRoot_pow_d, one_pow]
  · simp [hij]

lemma whClock_pow_mul_whShift (d : ℕ) [NeZero d] (k : ℕ) :
    (QInfoKernel.weylHeisenbergClock d) ^ k * QInfoKernel.weylHeisenbergShift d =
      (whRoot d) ^ k • (QInfoKernel.weylHeisenbergShift d * (QInfoKernel.weylHeisenbergClock d) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (QInfoKernel.weylHeisenbergClock d) ^ (k + 1) * QInfoKernel.weylHeisenbergShift d
          = (QInfoKernel.weylHeisenbergClock d) ^ k *
              (QInfoKernel.weylHeisenbergClock d * QInfoKernel.weylHeisenbergShift d) := by
            rw [pow_succ, Matrix.mul_assoc]
      _ = (QInfoKernel.weylHeisenbergClock d) ^ k *
            ((whRoot d) • (QInfoKernel.weylHeisenbergShift d * QInfoKernel.weylHeisenbergClock d)) := by
            rw [whClock_mul_whShift]
      _ = (whRoot d) • (((QInfoKernel.weylHeisenbergClock d) ^ k * QInfoKernel.weylHeisenbergShift d) *
            QInfoKernel.weylHeisenbergClock d) := by
            rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = (whRoot d) • (((whRoot d) ^ k • (QInfoKernel.weylHeisenbergShift d *
            (QInfoKernel.weylHeisenbergClock d) ^ k)) * QInfoKernel.weylHeisenbergClock d) := by
            rw [ih]
      _ = (whRoot d) ^ (k + 1) • (QInfoKernel.weylHeisenbergShift d *
            (QInfoKernel.weylHeisenbergClock d) ^ (k + 1)) := by
            rw [Matrix.smul_mul, smul_smul, pow_succ', Matrix.mul_assoc, ← pow_succ]

lemma whClock_pow_mul_whShift_pow (d : ℕ) [NeZero d] (k j : ℕ) :
    (QInfoKernel.weylHeisenbergClock d) ^ k * (QInfoKernel.weylHeisenbergShift d) ^ j =
      (whRoot d) ^ (k * j) • ((QInfoKernel.weylHeisenbergShift d) ^ j *
        (QInfoKernel.weylHeisenbergClock d) ^ k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      (QInfoKernel.weylHeisenbergClock d) ^ k * (QInfoKernel.weylHeisenbergShift d) ^ (j + 1)
          = ((QInfoKernel.weylHeisenbergClock d) ^ k * (QInfoKernel.weylHeisenbergShift d) ^ j) *
              QInfoKernel.weylHeisenbergShift d := by
            rw [pow_succ, ← Matrix.mul_assoc]
      _ = ((whRoot d) ^ (k * j) • ((QInfoKernel.weylHeisenbergShift d) ^ j *
            (QInfoKernel.weylHeisenbergClock d) ^ k)) * QInfoKernel.weylHeisenbergShift d := by
            rw [ih]
      _ = (whRoot d) ^ (k * j) • ((QInfoKernel.weylHeisenbergShift d) ^ j *
            ((QInfoKernel.weylHeisenbergClock d) ^ k * QInfoKernel.weylHeisenbergShift d)) := by
            rw [Matrix.smul_mul, Matrix.mul_assoc]
      _ = (whRoot d) ^ (k * j) • ((QInfoKernel.weylHeisenbergShift d) ^ j *
            ((whRoot d) ^ k • (QInfoKernel.weylHeisenbergShift d *
              (QInfoKernel.weylHeisenbergClock d) ^ k))) := by
            rw [whClock_pow_mul_whShift]
      _ = (whRoot d) ^ (k * (j + 1)) • ((QInfoKernel.weylHeisenbergShift d) ^ (j + 1) *
            (QInfoKernel.weylHeisenbergClock d) ^ k) := by
            rw [Matrix.mul_smul, smul_smul, ← pow_add, Nat.mul_succ, ← Matrix.mul_assoc, ← pow_succ]

lemma cInner_mulVec_left {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (u v : Fin d → ℂ) :
    QInfoKernel.cInner (A *ᵥ u) v = QInfoKernel.cInner u (Aᴴ *ᵥ v) := by
  unfold QInfoKernel.cInner
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul']
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma cInner_smul_right {d : ℕ} (c : ℂ) (u v : Fin d → ℂ) :
    QInfoKernel.cInner u (c • v) = c * QInfoKernel.cInner u v := by
  unfold QInfoKernel.cInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma whShift_pow_mod (d : ℕ) [NeZero d] (m : ℕ) :
    (QInfoKernel.weylHeisenbergShift d) ^ m = (QInfoKernel.weylHeisenbergShift d) ^ (m % d) := by
  conv_lhs => rw [← Nat.div_add_mod m d]
  rw [pow_add, pow_mul, whShift_pow_d, one_pow, one_mul]

lemma whClock_pow_mod (d : ℕ) [NeZero d] (m : ℕ) :
    (QInfoKernel.weylHeisenbergClock d) ^ m = (QInfoKernel.weylHeisenbergClock d) ^ (m % d) := by
  conv_lhs => rw [← Nat.div_add_mod m d]
  rw [pow_add, pow_mul, whClock_pow_d, one_pow, one_mul]

lemma whShift_pow_conjTranspose (d : ℕ) [NeZero d] (j : Fin d) :
    ((QInfoKernel.weylHeisenbergShift d) ^ j.val)ᴴ =
      (QInfoKernel.weylHeisenbergShift d) ^ (d - j.val) := by
  have hmul : (QInfoKernel.weylHeisenbergShift d) ^ j.val *
      (QInfoKernel.weylHeisenbergShift d) ^ (d - j.val) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le j.isLt.le, whShift_pow_d]
  calc
    ((QInfoKernel.weylHeisenbergShift d) ^ j.val)ᴴ
        = ((QInfoKernel.weylHeisenbergShift d) ^ j.val)ᴴ *
            ((QInfoKernel.weylHeisenbergShift d) ^ j.val *
              (QInfoKernel.weylHeisenbergShift d) ^ (d - j.val)) := by rw [hmul, Matrix.mul_one]
    _ = (((QInfoKernel.weylHeisenbergShift d) ^ j.val)ᴴ *
          (QInfoKernel.weylHeisenbergShift d) ^ j.val) *
            (QInfoKernel.weylHeisenbergShift d) ^ (d - j.val) := by rw [Matrix.mul_assoc]
    _ = (QInfoKernel.weylHeisenbergShift d) ^ (d - j.val) := by
          rw [unitary_pow_conjTranspose_mul _ (whShift_conjTranspose_mul d) j.val, Matrix.one_mul]

lemma whClock_pow_conjTranspose (d : ℕ) [NeZero d] (k : Fin d) :
    ((QInfoKernel.weylHeisenbergClock d) ^ k.val)ᴴ =
      (QInfoKernel.weylHeisenbergClock d) ^ (d - k.val) := by
  have hmul : (QInfoKernel.weylHeisenbergClock d) ^ k.val *
      (QInfoKernel.weylHeisenbergClock d) ^ (d - k.val) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le k.isLt.le, whClock_pow_d]
  calc
    ((QInfoKernel.weylHeisenbergClock d) ^ k.val)ᴴ
        = ((QInfoKernel.weylHeisenbergClock d) ^ k.val)ᴴ *
            ((QInfoKernel.weylHeisenbergClock d) ^ k.val *
              (QInfoKernel.weylHeisenbergClock d) ^ (d - k.val)) := by rw [hmul, Matrix.mul_one]
    _ = (((QInfoKernel.weylHeisenbergClock d) ^ k.val)ᴴ *
          (QInfoKernel.weylHeisenbergClock d) ^ k.val) *
            (QInfoKernel.weylHeisenbergClock d) ^ (d - k.val) := by rw [Matrix.mul_assoc]
    _ = (QInfoKernel.weylHeisenbergClock d) ^ (d - k.val) := by
          rw [unitary_pow_conjTranspose_mul _ (whClock_conjTranspose_mul d) k.val, Matrix.one_mul]

/-- Exact bridge to `QInfoKernel.Frames.IsSICPOVM`: every Weyl–Heisenberg SIC fiducial vector
generates a `d²`-element rank-1 SIC-POVM in `ℂ^d`. -/
theorem whSicFiducial_to_sicPOVM (d : ℕ) [NeZero d] (v : Fin d → ℂ)
    (hv : IsWHSICFiducial d v) :
    QInfoKernel.IsSICPOVM d
      (fun idx : Fin (d * d) =>
        whOp d ⟨idx.val / d, Nat.div_lt_of_lt_mul idx.isLt⟩
               ⟨idx.val % d, Nat.mod_lt _ (NeZero.pos d)⟩ *ᵥ v) := by
  have hd : 0 < d := NeZero.pos d
  constructor
  · intro idx
    rw [cInner_mulVec_left, Matrix.mulVec_mulVec, whOp_conjTranspose_mul, Matrix.one_mulVec]
    exact hv.1
  · intro idx₁ idx₂ hne
    set j₁ : Fin d := ⟨idx₁.val / d, Nat.div_lt_of_lt_mul idx₁.isLt⟩
    set k₁ : Fin d := ⟨idx₁.val % d, Nat.mod_lt _ hd⟩
    set j₂ : Fin d := ⟨idx₂.val / d, Nat.div_lt_of_lt_mul idx₂.isLt⟩
    set k₂ : Fin d := ⟨idx₂.val % d, Nat.mod_lt _ hd⟩
    set dj : Fin d := ⟨(d - j₁.val + j₂.val) % d, Nat.mod_lt _ hd⟩
    set dk : Fin d := ⟨(d - k₁.val + k₂.val) % d, Nat.mod_lt _ hd⟩
    have hmat : (whOp d j₁ k₁)ᴴ * whOp d j₂ k₂ =
        (whRoot d) ^ ((d - k₁.val) * (d - j₁.val + j₂.val)) • whOp d dj dk := by
      unfold whOp
      rw [Matrix.conjTranspose_mul, whShift_pow_conjTranspose, whClock_pow_conjTranspose]
      calc
        (QInfoKernel.weylHeisenbergClock d) ^ (d - k₁.val) *
            (QInfoKernel.weylHeisenbergShift d) ^ (d - j₁.val) *
            ((QInfoKernel.weylHeisenbergShift d) ^ j₂.val *
              (QInfoKernel.weylHeisenbergClock d) ^ k₂.val)
            = ((QInfoKernel.weylHeisenbergClock d) ^ (d - k₁.val) *
                (QInfoKernel.weylHeisenbergShift d) ^ (d - j₁.val + j₂.val)) *
                  (QInfoKernel.weylHeisenbergClock d) ^ k₂.val := by
              rw [pow_add]; simp only [Matrix.mul_assoc]
        _ = ((whRoot d) ^ ((d - k₁.val) * (d - j₁.val + j₂.val)) •
              ((QInfoKernel.weylHeisenbergShift d) ^ (d - j₁.val + j₂.val) *
                (QInfoKernel.weylHeisenbergClock d) ^ (d - k₁.val))) *
                  (QInfoKernel.weylHeisenbergClock d) ^ k₂.val := by
              rw [whClock_pow_mul_whShift_pow]
        _ = (whRoot d) ^ ((d - k₁.val) * (d - j₁.val + j₂.val)) •
              ((QInfoKernel.weylHeisenbergShift d) ^ (d - j₁.val + j₂.val) *
                (QInfoKernel.weylHeisenbergClock d) ^ (d - k₁.val + k₂.val)) := by
              rw [Matrix.smul_mul, Matrix.mul_assoc, ← pow_add]
        _ = (whRoot d) ^ ((d - k₁.val) * (d - j₁.val + j₂.val)) •
              ((QInfoKernel.weylHeisenbergShift d) ^ dj.val *
                (QInfoKernel.weylHeisenbergClock d) ^ dk.val) := by
              rw [whShift_pow_mod d (d - j₁.val + j₂.val), whClock_pow_mod d (d - k₁.val + k₂.val)]
    rw [cInner_mulVec_left, Matrix.mulVec_mulVec, hmat, Matrix.smul_mulVec, cInner_smul_right,
      map_mul, map_pow, whRoot_normSq, one_pow, one_mul]
    have hdiff_ne : dj.val ≠ 0 ∨ dk.val ≠ 0 := by
      by_contra hboth
      have hdj : dj.val = 0 := Classical.byContradiction fun h => hboth (Or.inl h)
      have hdk : dk.val = 0 := Classical.byContradiction fun h => hboth (Or.inr h)
      have hj_eq : j₁.val = j₂.val := by
        dsimp [dj] at hdj
        have h1 : j₁.val < d := j₁.isLt
        have h2 : j₂.val < d := j₂.isLt
        have hdiv : d ∣ (d - j₁.val + j₂.val) := Nat.dvd_of_mod_eq_zero hdj
        rcases hdiv with ⟨q, hq⟩
        have hq1 : q = 1 := by
          rcases q with _ | _ | q'
          · omega
          · rfl
          · have : 2 * d ≤ d * (q' + 1 + 1) := by nlinarith
            omega
        subst hq1
        omega
      have hk_eq : k₁.val = k₂.val := by
        dsimp [dk] at hdk
        have h1 : k₁.val < d := k₁.isLt
        have h2 : k₂.val < d := k₂.isLt
        have hdiv : d ∣ (d - k₁.val + k₂.val) := Nat.dvd_of_mod_eq_zero hdk
        rcases hdiv with ⟨q, hq⟩
        have hq1 : q = 1 := by
          rcases q with _ | _ | q'
          · omega
          · rfl
          · have : 2 * d ≤ d * (q' + 1 + 1) := by nlinarith
            omega
        subst hq1
        omega
      apply hne
      ext
      have hdiv1 := Nat.div_add_mod idx₁.val d
      have hdiv2 := Nat.div_add_mod idx₂.val d
      dsimp [j₁, k₁, j₂, k₂] at hj_eq hk_eq
      rw [← hdiv1, ← hdiv2, hj_eq, hk_eq]
    exact hv.2 dj dk hdiff_ne

/-- Explicit `d = 3` Hesse fiducial vector `v = (0, 1/√2, -1/√2) ∈ ℂ³`. -/
def hesseFiducial : Fin 3 → ℂ :=
  ![0, ((Real.sqrt 2 : ℂ)⁻¹), -((Real.sqrt 2 : ℂ)⁻¹)]

lemma whRoot_three_sum : 1 + whRoot 3 + (whRoot 3) ^ 2 = 0 := by
  have h3 : (whRoot 3) ^ 3 = 1 := whRoot_pow_d 3
  have hne : whRoot 3 ≠ 1 := by
    intro h
    have hre : (whRoot 3).re = 1 := by rw [h]; simp
    unfold whRoot at hre
    push_cast at hre
    have harg : (2 * (Real.pi : ℂ) * Complex.I / (3 : ℂ)) =
        (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re] at hre
    have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have hsplit : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [hsplit, Real.cos_pi_sub, Real.cos_pi_div_three]
    linarith
  have hfac : (whRoot 3 - 1) * (1 + whRoot 3 + (whRoot 3) ^ 2) = 0 := by
    linear_combination h3
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)

/-- Machine-verified non-vacuity sanity theorem: the `d = 3` Hesse fiducial vector
`(0, 1/√2, -1/√2)` is a valid Weyl–Heisenberg SIC fiducial vector (satisfying all 8
off-origin equiangularity equations `|c_{j,k}|² = 1 / 4`). -/
theorem whSicFiducial_d3_hesse : IsWHSICFiducial 3 hesseFiducial := by
  have hsq2 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsq2C : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    have : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = ((((Real.sqrt 2)⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, hsq2]; push_cast; rfl
  have hω3 : (whRoot 3) ^ 3 = 1 := whRoot_pow_d 3
  have hωsum : 1 + whRoot 3 + (whRoot 3) ^ 2 = 0 := whRoot_three_sum
  have hωn : Complex.normSq (whRoot 3) = 1 := whRoot_normSq 3
  constructor
  · unfold QInfoKernel.cInner hesseFiducial
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Complex.star_def, map_inv₀, Complex.conj_ofReal]
    norm_num
    linear_combination 2 * hsq2C
  · intro j k hne
    have hclock_pow : ∀ m : ℕ, (QInfoKernel.weylHeisenbergClock 3) ^ m =
        Matrix.diagonal fun r : Fin 3 => (whRoot 3) ^ (m * r.val) := by
      intro m
      induction m with
      | zero => ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]
      | succ m ih =>
        rw [pow_succ, ih]
        ext a b
        simp only [QInfoKernel.weylHeisenbergClock, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte, whRoot, ← Complex.exp_nat_mul, ← Complex.exp_add]
          congr 1; push_cast; ring
        · simp [hab]
    have hshift_pow : ∀ m : ℕ, (QInfoKernel.weylHeisenbergShift 3) ^ m =
        Matrix.of fun a b : Fin 3 => if a.val = (b.val + m) % 3 then (1 : ℂ) else 0 := by
      intro m
      induction m with
      | zero => ext a b; simp [Matrix.one_apply, Fin.ext_iff, Nat.mod_eq_of_lt b.isLt]
      | succ m ih =>
        rw [pow_succ, ih]
        ext a b
        simp only [QInfoKernel.weylHeisenbergShift, Matrix.mul_apply, Matrix.of_apply]
        let k0 : Fin 3 := ⟨(b.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
        rw [Finset.sum_eq_single k0]
        · simp only [k0, ↓reduceIte, mul_one, Nat.mod_add_mod, add_assoc]
          have : b.val + (1 + m) = b.val + (m + 1) := by omega
          rw [this]
        · intro r _ hrne
          have : r.val ≠ (b.val + 1) % 3 := fun h => hrne (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ k0) h
    have hinner : whOverlap 3 hesseFiducial j k =
        ∑ r : Fin 3, star (hesseFiducial r) *
          (∑ s : Fin 3, (if r.val = (s.val + j.val) % 3 then (1 : ℂ) else 0) *
            ((whRoot 3) ^ (k.val * s.val) * hesseFiducial s)) := by
      unfold whOverlap whOp QInfoKernel.cInner
      rw [hshift_pow j.val, hclock_pow k.val, ← Matrix.mulVec_mulVec]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    rw [hinner]
    fin_cases j <;> fin_cases k
    · exact absurd hne (by simp)
    · -- j = 0, k = 1: overlap = (1/2) * (ω + ω^2) = -1/2
      have hval : (∑ r : Fin 3, star (hesseFiducial r) *
          ∑ s : Fin 3, (if r.val = (s.val + 0) % 3 then (1 : ℂ) else 0) *
            ((whRoot 3) ^ (1 * s.val) * hesseFiducial s)) = -(1 / 2 : ℂ) := by
        simp only [Fin.sum_univ_three, hesseFiducial, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Complex.star_def, map_inv₀, Complex.conj_ofReal]
        norm_num
        ring_nf
        rw [hsq2C]
        linear_combination (1 / 2 : ℂ) * hωsum
      rw [hval]; norm_num [Complex.normSq_apply]
    · -- j = 0, k = 2: overlap = (1/2) * (ω^2 + ω^4) = -1/2
      have hval : (∑ r : Fin 3, star (hesseFiducial r) *
          ∑ s : Fin 3, (if r.val = (s.val + 0) % 3 then (1 : ℂ) else 0) *
            ((whRoot 3) ^ (2 * s.val) * hesseFiducial s)) = -(1 / 2 : ℂ) := by
        simp only [Fin.sum_univ_three, hesseFiducial, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Complex.star_def, map_inv₀, Complex.conj_ofReal]
        norm_num
        ring_nf
        rw [hsq2C]
        linear_combination (1 / 2 : ℂ) * hωsum + (1 / 2 : ℂ) * whRoot 3 * hω3
      rw [hval]; norm_num [Complex.normSq_apply]
    · -- j = 1, k = 0: overlap = -1/2
      have hval : (∑ r : Fin 3, star (hesseFiducial r) *
          ∑ s : Fin 3, (if r.val = (s.val + 1) % 3 then (1 : ℂ) else 0) *
            ((whRoot 3) ^ (0 * s.val) * hesseFiducial s)) = -(1 / 2 : ℂ) := by
        simp only [Fin.sum_univ_three, hesseFiducial, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Complex.star_def, map_inv₀, Complex.conj_ofReal]
        norm_num
        ring_nf
        rw [hsq2C]
      rw [hval]; norm_num [Complex.normSq_apply]
    · -- j = 1, k = 1: overlap = -(1/2) * ω
      have hval : (∑ r : Fin 3, star (hesseFiducial r) *
          ∑ s : Fin 3, (if r.val = (s.val + 1) % 3 then (1 : ℂ) else 0) *
            ((whRoot 3) ^ (1 * s.val) * hesseFiducial s)) = -(1 / 2 : ℂ) * whRoot 3 := by
        simp only [Fin.sum_univ_three, hesseFiducial, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Complex.star_def, map_inv₀, Complex.conj_ofReal]
        norm_num
        ring_nf
        rw [hsq2C]
        ring
      rw [hval, map_mul, hωn]; norm_num [Complex.normSq_apply]
    · -- j = 1, k = 2: overlap = -(1/2) * ω^2
      have hval : (∑ r : Fin 3, star (hesseFiducial r) *
          ∑ s : Fin 3, (if r.val = (s.val + 1) % 3 then (1 : ℂ) else 0) *
            ((whRoot 3) ^ (2 * s.val) * hesseFiducial s)) = -(1 / 2 : ℂ) * (whRoot 3) ^ 2 := by
        simp only [Fin.sum_univ_three, hesseFiducial, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Complex.star_def, map_inv₀, Complex.conj_ofReal]
        norm_num
        ring_nf
        rw [hsq2C]
        ring
      rw [hval, map_mul, map_pow, hωn]; norm_num [Complex.normSq_apply]
    · -- j = 2, k = 0: overlap = -1/2
      have hval : (∑ r : Fin 3, star (hesseFiducial r) *
          ∑ s : Fin 3, (if r.val = (s.val + 2) % 3 then (1 : ℂ) else 0) *
            ((whRoot 3) ^ (0 * s.val) * hesseFiducial s)) = -(1 / 2 : ℂ) := by
        simp only [Fin.sum_univ_three, hesseFiducial, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Complex.star_def, map_inv₀, Complex.conj_ofReal]
        norm_num
        ring_nf
        rw [hsq2C]
      rw [hval]; norm_num [Complex.normSq_apply]
    · -- j = 2, k = 1: overlap = -(1/2) * ω^2
      have hval : (∑ r : Fin 3, star (hesseFiducial r) *
          ∑ s : Fin 3, (if r.val = (s.val + 2) % 3 then (1 : ℂ) else 0) *
            ((whRoot 3) ^ (1 * s.val) * hesseFiducial s)) = -(1 / 2 : ℂ) * (whRoot 3) ^ 2 := by
        simp only [Fin.sum_univ_three, hesseFiducial, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Complex.star_def, map_inv₀, Complex.conj_ofReal]
        norm_num
        ring_nf
        rw [hsq2C]
        ring
      rw [hval, map_mul, map_pow, hωn]; norm_num [Complex.normSq_apply]
    · -- j = 2, k = 2: overlap = -(1/2) * ω^4
      have hval : (∑ r : Fin 3, star (hesseFiducial r) *
          ∑ s : Fin 3, (if r.val = (s.val + 2) % 3 then (1 : ℂ) else 0) *
            ((whRoot 3) ^ (2 * s.val) * hesseFiducial s)) = -(1 / 2 : ℂ) * (whRoot 3) ^ 4 := by
        simp only [Fin.sum_univ_three, hesseFiducial, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Complex.star_def, map_inv₀, Complex.conj_ofReal]
        norm_num
        ring_nf
        rw [hsq2C]
        ring
      rw [hval, map_mul, map_pow, hωn]; norm_num [Complex.normSq_apply]

/-- Corollary: `HasWHSICFiducial 3` holds unconditionally (non-vacuity witness). -/
theorem hasWHSICFiducial_three : HasWHSICFiducial 3 :=
  ⟨inferInstance, hesseFiducial, whSicFiducial_d3_hesse⟩

end

end QInfoTargets
