import T3Zauner.Spec
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# M2 (`tier2_bos_waldron_necessity`)

Lean 4 formalization of the forward direction of the Bos–Waldron theorem
(Theorem 2.1 of arXiv:2405.14123): the overlap matrix of any Weyl–Heisenberg
SIC fiducial vector satisfies the four Bos–Waldron conditions.

Main ingredients (all proven, zero `sorry`):
- the Weyl–Heisenberg adjoint relation `(S^j Ω^k)† = ω^{jk} · S^{-j} Ω^{-k}`;
- the Weyl frame identity `∑_{j,k} tr(S^jΩ^k P) (S^jΩ^k)† = d · P`,
  obtained from the clock-sum lemma `∑_k tr(Ω^k A) (Ω^k)† = d · diag(A)`;
- hence the projective Fourier reconstruction of the overlap matrix of a
  rank-one projector `v v†` returns the projector itself, whose fourth power
  has trace one.

All results are proved from the definitions in `T3Zauner.Defs` using only the
standard axioms.-/

open Matrix BigOperators
open scoped ComplexOrder

namespace T3Zauner.Proofs

open QInfoTargets

noncomputable section

/-! ## Roots of unity and geometric sums -/

private lemma whRoot_isPrimitiveRoot (d : ℕ) [NeZero d] : IsPrimitiveRoot (whRoot d) d := by
  have h := Complex.isPrimitiveRoot_exp d (NeZero.ne d)
  convert h using 2
  unfold whRoot
  ring_nf

private lemma sum_pow_eq (d : ℕ) [NeZero d] (r : ℂ) (hr : r ^ d = 1) :
    (∑ k : Fin d, r ^ k.val) = if r = 1 then (d : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  by_cases h : r = 1
  · subst h
    simp
  · simp only [h, ite_false]
    have hg := geom_sum_mul r d
    rw [hr, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr h)

private lemma whRoot_normSq_pow (d n : ℕ) : Complex.normSq ((whRoot d) ^ n) = 1 := by
  rw [map_pow, whRoot_normSq, one_pow]

private lemma whRoot_pow_ne_zero (d n : ℕ) : (whRoot d) ^ n ≠ 0 := by
  intro h
  have := whRoot_normSq_pow d n
  rw [h] at this
  simp at this

private lemma star_eq_inv_of_normSq_one {z : ℂ} (h : Complex.normSq z = 1) : star z = z⁻¹ := by
  have hmul : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, h]
    norm_num
  exact (inv_eq_of_mul_eq_one_right hmul).symm

private lemma star_whRoot_pow_mul (d : ℕ) [NeZero d] (k b : ℕ) (hb : b ≤ d) :
    star ((whRoot d) ^ (k * b)) = (whRoot d) ^ (k * (d - b)) := by
  have h1 : (whRoot d) ^ (k * b) * (whRoot d) ^ (k * (d - b)) = 1 := by
    rw [← pow_add]
    have he : k * b + k * (d - b) = d * k := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hb, Nat.mul_comm]
    rw [he, pow_mul, whRoot_pow_d, one_pow]
  exact (star_eq_inv_of_normSq_one (whRoot_normSq_pow d (k * b))).trans
    (inv_eq_of_mul_eq_one_right h1)

private lemma geom_sum_pow (d : ℕ) [NeZero d] (m : ℕ) :
    (∑ k : Fin d, (whRoot d) ^ (k.val * m)) = if d ∣ m then (d : ℂ) else 0 := by
  have hterm : ∀ k : Fin d, (whRoot d) ^ (k.val * m) = ((whRoot d) ^ m) ^ k.val := by
    intro k
    rw [Nat.mul_comm k.val m, pow_mul]
  simp_rw [hterm]
  have hr : ((whRoot d) ^ m) ^ d = 1 := by
    rw [← pow_mul, Nat.mul_comm m d, pow_mul, whRoot_pow_d, one_pow]
  rw [sum_pow_eq d ((whRoot d) ^ m) hr]
  have hp := whRoot_isPrimitiveRoot d
  by_cases h : d ∣ m
  · simp only [h, ite_true, (hp.pow_eq_one_iff_dvd m).mpr h]
  · have h' : (whRoot d) ^ m ≠ 1 := fun hh => h ((hp.pow_eq_one_iff_dvd m).mp hh)
    simp only [h, h', ite_false]

private lemma geom_pair (d : ℕ) [NeZero d] (a b : Fin d) :
    (∑ k : Fin d, (whRoot d) ^ (k.val * a.val) * star ((whRoot d) ^ (k.val * b.val)))
      = if a = b then (d : ℂ) else 0 := by
  have hterm : ∀ k : Fin d, (whRoot d) ^ (k.val * a.val) * star ((whRoot d) ^ (k.val * b.val))
      = (whRoot d) ^ (k.val * (a.val + (d - b.val))) := by
    intro k
    rw [star_whRoot_pow_mul d k.val b.val b.isLt.le, ← pow_add, ← Nat.mul_add]
  simp_rw [hterm]
  rw [geom_sum_pow d (a.val + (d - b.val))]
  have hdvd : (d ∣ (a.val + (d - b.val))) ↔ a = b := by
    constructor
    · rintro ⟨q, hq⟩
      have h1 : a.val + (d - b.val) < 2 * d := by have := a.isLt; have := b.isLt; omega
      have h2 : 1 ≤ a.val + (d - b.val) := by have := b.isLt; omega
      have hd : 0 < d := NeZero.pos d
      rcases q with _ | q
      · omega
      · rcases q with _ | q
        · omega
        · exfalso
          have hge : 2 * d ≤ d * (q + 1 + 1) := by nlinarith
          omega
    · rintro rfl
      have hh : a.val + (d - a.val) = d := by omega
      rw [hh]
  by_cases h : a = b
  · subst h
    simp only [hdvd.mpr rfl, ite_true]
  · have h' : ¬ (d ∣ (a.val + (d - b.val))) := fun hh => h (hdvd.mp hh)
    simp only [h, h', ite_false]

/-! ## Arithmetic of residues -/

private lemma add_mod_self (d a b : ℕ) (ha : a ≤ d) (hb : b < d) :
    (a + (b + d - a) % d) % d = b := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : a + (b + d - a) = b + d := by omega
  rw [h1, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hb]

private lemma mod_add_cancel (d a x y : ℕ) (ha : a < d) (hx : x < d) (hy : y < d)
    (h : (a + x) % d = (a + y) % d) : x = y := by
  by_cases h1 : a + x < d <;> by_cases h2 : a + y < d
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1] at h
    rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp h2), Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_of_lt h2] at h
    rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp h1), Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp h1), Nat.mod_eq_sub_mod (Nat.not_lt.mp h2)] at h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

/-! ## Entries of the shift and clock powers -/

private lemma whShift_pow_eq_of (d : ℕ) [NeZero d] (m : ℕ) :
    (QInfoKernel.weylHeisenbergShift d) ^ m =
      Matrix.of fun i j : Fin d => if i.val = (j.val + m) % d then (1 : ℂ) else 0 := by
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
      have hk : k.val ≠ (j.val + 1) % d := fun h => hkne (Fin.ext h)
      simp [hk]
    · intro h; exact absurd (Finset.mem_univ k0) h

private lemma whShift_pow_apply (d : ℕ) [NeZero d] (m : ℕ) (i j : Fin d) :
    ((QInfoKernel.weylHeisenbergShift d) ^ m) i j =
      if i.val = (j.val + m) % d then (1 : ℂ) else 0 := by
  rw [whShift_pow_eq_of]
  rfl

private lemma whShift_pow_conjTranspose_apply (d : ℕ) [NeZero d] (m : ℕ) (i j : Fin d) :
    (((QInfoKernel.weylHeisenbergShift d) ^ m)ᴴ) i j =
      if j.val = (i.val + m) % d then (1 : ℂ) else 0 := by
  rw [Matrix.conjTranspose_apply, whShift_pow_apply]
  by_cases h : j.val = (i.val + m) % d
  · simp only [h, ite_true, star_one]
  · simp only [h, ite_false, star_zero]

private lemma whClock_eq_diagonal (d : ℕ) [NeZero d] :
    QInfoKernel.weylHeisenbergClock d =
      Matrix.diagonal (fun j : Fin d => (whRoot d) ^ j.val) := by
  unfold QInfoKernel.weylHeisenbergClock
  congr 1
  funext j
  unfold whRoot
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma whClock_pow_diagonal (d : ℕ) [NeZero d] (m : ℕ) :
    (QInfoKernel.weylHeisenbergClock d) ^ m =
      Matrix.diagonal (fun j : Fin d => (whRoot d) ^ (m * j.val)) := by
  induction m with
  | zero =>
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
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

private lemma whClock_pow_apply (d : ℕ) [NeZero d] (m : ℕ) (i j : Fin d) :
    ((QInfoKernel.weylHeisenbergClock d) ^ m) i j =
      if i = j then (whRoot d) ^ (m * i.val) else 0 := by
  rw [whClock_pow_diagonal, Matrix.diagonal_apply]

private lemma whClock_pow_conjTranspose_apply (d : ℕ) [NeZero d] (m : ℕ) (i j : Fin d) :
    (((QInfoKernel.weylHeisenbergClock d) ^ m)ᴴ) i j =
      if i = j then star ((whRoot d) ^ (m * i.val)) else 0 := by
  rw [Matrix.conjTranspose_apply, whClock_pow_apply]
  by_cases h : j = i
  · subst h
    simp only [ite_true]
  · have h' : ¬ (i = j) := fun hh => h hh.symm
    simp only [h, h', ite_false, star_zero]

/-! ## Sums of matrices applied to entries -/

private lemma matrix_sum_apply {d : ℕ} {M : Fin d → Matrix (Fin d) (Fin d) ℂ} {a b : Fin d} :
    (∑ k, M k) a b = ∑ k, M k a b := by
  rw [show (∑ k : Fin d, M k) a = ∑ k : Fin d, M k a from Fintype.sum_apply a _]
  exact Fintype.sum_apply b _

private lemma matrix_sum_smul_apply {d : ℕ} {c : Fin d → ℂ} {M : Fin d → Matrix (Fin d) (Fin d) ℂ}
    {a b : Fin d} :
    (∑ k, c k • M k) a b = ∑ k, c k * M k a b := by
  rw [matrix_sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]

/-! ## The clock sum identity `∑_k tr(Ω^k A) (Ω^k)† = d · diag(A)` -/

private def clockSum (d : ℕ) [NeZero d] (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ k : Fin d, ((QInfoKernel.weylHeisenbergClock d) ^ k.val * A).trace •
    (((QInfoKernel.weylHeisenbergClock d) ^ k.val)ᴴ)

private lemma clockSum_eq (d : ℕ) [NeZero d] (A : Matrix (Fin d) (Fin d) ℂ) :
    clockSum d A = (d : ℂ) • Matrix.diagonal (fun a : Fin d => A a a) := by
  ext a b
  by_cases hab : a = b
  · subst hab
    rw [clockSum, matrix_sum_smul_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq]
    have hper : ∀ k : Fin d, ((QInfoKernel.weylHeisenbergClock d) ^ k.val * A).trace *
        (((QInfoKernel.weylHeisenbergClock d) ^ k.val)ᴴ) a a
        = (∑ i : Fin d, (whRoot d) ^ (k.val * i.val) * A i i) *
          star ((whRoot d) ^ (k.val * a.val)) := by
      intro k
      have h1 : ((QInfoKernel.weylHeisenbergClock d) ^ k.val * A).trace =
          ∑ i : Fin d, (whRoot d) ^ (k.val * i.val) * A i i := by
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [whClock_pow_apply]
          simp only [ite_true]
        · intro j _ hj
          rw [whClock_pow_apply]
          have hji : ¬ (i = j) := fun hh => hj hh.symm
          simp only [hji, ite_false, zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [h1, whClock_pow_conjTranspose_apply]
      simp only [ite_true]
    simp_rw [hper]
    calc ∑ k : Fin d, (∑ i : Fin d, (whRoot d) ^ (k.val * i.val) * A i i) *
            star ((whRoot d) ^ (k.val * a.val))
        = ∑ k : Fin d, ∑ i : Fin d, ((whRoot d) ^ (k.val * i.val) * A i i) *
            star ((whRoot d) ^ (k.val * a.val)) := by
          simp_rw [Finset.sum_mul]
      _ = ∑ i : Fin d, ∑ k : Fin d, ((whRoot d) ^ (k.val * i.val) * A i i) *
            star ((whRoot d) ^ (k.val * a.val)) := by
          rw [Finset.sum_comm]
      _ = ∑ i : Fin d, A i i * (if i = a then (d : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show (∑ k : Fin d, (whRoot d) ^ (k.val * i.val) * A i i *
                star ((whRoot d) ^ (k.val * a.val)))
              = ∑ k : Fin d, A i i * ((whRoot d) ^ (k.val * i.val) *
                star ((whRoot d) ^ (k.val * a.val))) from
              Finset.sum_congr rfl fun k _ => by ring]
          rw [← Finset.mul_sum, geom_pair d i a]
      _ = (d : ℂ) * A a a := by
          rw [Finset.sum_eq_single a]
          · simp only [ite_true, mul_comm]
          · intro i _ hi
            have hai : ¬ (i = a) := hi
            simp only [hai, ite_false, mul_zero]
          · intro h; exact absurd (Finset.mem_univ a) h
  · rw [clockSum, matrix_sum_smul_apply]
    rw [Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.diagonal_apply, hab, ite_false, mul_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [whClock_pow_conjTranspose_apply]
    have h' : ¬ (a = b) := hab
    simp only [h', ite_false, mul_zero]

private lemma clockSum_mul (d : ℕ) [NeZero d] (A M : Matrix (Fin d) (Fin d) ℂ) :
    (∑ k : Fin d, ((QInfoKernel.weylHeisenbergClock d) ^ k.val * A).trace •
        (((QInfoKernel.weylHeisenbergClock d) ^ k.val)ᴴ * M)) = clockSum d A * M := by
  ext a b
  rw [matrix_sum_smul_apply, Matrix.mul_apply]
  have h1 : ∀ k : Fin d, (((QInfoKernel.weylHeisenbergClock d) ^ k.val)ᴴ * M) a b =
      (((QInfoKernel.weylHeisenbergClock d) ^ k.val)ᴴ) a a * M a b := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · intro e _ he
      rw [whClock_pow_conjTranspose_apply]
      have h' : ¬ (a = e) := fun hh => he hh.symm
      simp only [h', ite_false, zero_mul]
    · intro h; exact absurd (Finset.mem_univ a) h
  simp_rw [h1]
  have h2 : clockSum d A a a = ∑ k : Fin d,
      ((QInfoKernel.weylHeisenbergClock d) ^ k.val * A).trace *
        (((QInfoKernel.weylHeisenbergClock d) ^ k.val)ᴴ) a a := by
    rw [clockSum]
    exact matrix_sum_smul_apply
  have h3 : ∀ j : Fin d, j ≠ a → clockSum d A a j = 0 := by
    intro j hj
    rw [clockSum, matrix_sum_smul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [whClock_pow_conjTranspose_apply]
    have h' : ¬ (a = j) := fun hh => hj hh.symm
    simp only [h', ite_false, mul_zero]
  rw [show (∑ k : Fin d, ((QInfoKernel.weylHeisenbergClock d) ^ k.val * A).trace *
        ((((QInfoKernel.weylHeisenbergClock d) ^ k.val)ᴴ) a a * M a b))
      = (∑ k : Fin d, ((QInfoKernel.weylHeisenbergClock d) ^ k.val * A).trace *
        ((((QInfoKernel.weylHeisenbergClock d) ^ k.val)ᴴ) a a)) * M a b from by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring]
  rw [← h2, show (∑ j : Fin d, clockSum d A a j * M j b) = clockSum d A a a * M a b from
      Finset.sum_eq_single a (fun j _ hj => by rw [h3 j hj, zero_mul])
        (fun h => absurd (Finset.mem_univ a) h)]

/-! ## The diagonal-shift sum `∑_j diag(P S^j) (S^j)† = P` -/

private lemma diag_shift_sum (d : ℕ) [NeZero d] (P : Matrix (Fin d) (Fin d) ℂ) :
    (∑ j : Fin d, Matrix.diagonal
        (fun a : Fin d => (P * (QInfoKernel.weylHeisenbergShift d) ^ j.val) a a) *
      ((QInfoKernel.weylHeisenbergShift d) ^ j.val)ᴴ) = P := by
  ext a b
  rw [matrix_sum_apply]
  have hterm : ∀ j : Fin d, (Matrix.diagonal
        (fun a : Fin d => (P * (QInfoKernel.weylHeisenbergShift d) ^ j.val) a a) *
      ((QInfoKernel.weylHeisenbergShift d) ^ j.val)ᴴ) a b
      = (P * (QInfoKernel.weylHeisenbergShift d) ^ j.val) a a *
        (if b.val = (a.val + j.val) % d then (1 : ℂ) else 0) := by
    intro j
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [Matrix.diagonal_apply_eq, whShift_pow_conjTranspose_apply]
    · intro e _ he
      rw [Matrix.diagonal_apply]
      have h' : ¬ (a = e) := fun hh => he hh.symm
      simp only [h', ite_false, zero_mul]
    · intro h; exact absurd (Finset.mem_univ a) h
  simp_rw [hterm]
  have hPS : ∀ j : Fin d, (P * (QInfoKernel.weylHeisenbergShift d) ^ j.val) a a =
      P a ⟨(a.val + j.val) % d, Nat.mod_lt _ (NeZero.pos d)⟩ := by
    intro j
    rw [Matrix.mul_apply,
      Finset.sum_eq_single ⟨(a.val + j.val) % d, Nat.mod_lt _ (NeZero.pos d)⟩]
    · rw [whShift_pow_apply]
      simp only [ite_true, mul_one]
    · intro x _ hx
      rw [whShift_pow_apply]
      have h' : ¬ (x.val = (a.val + j.val) % d) := fun hh => hx (Fin.ext hh)
      simp only [h', ite_false, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hPS]
  set j0 : Fin d := ⟨(b.val + d - a.val) % d, Nat.mod_lt _ (NeZero.pos d)⟩ with hj0
  have hex : (a.val + j0.val) % d = b.val := add_mod_self d a.val b.val a.isLt.le b.isLt
  have huniq : ∀ j : Fin d, j ≠ j0 → (a.val + j.val) % d ≠ b.val := by
    intro j hj hh
    exact hj (Fin.ext (mod_add_cancel d a.val j.val j0.val a.isLt j.isLt j0.isLt
      (by rw [hh, hex])))
  rw [Finset.sum_eq_single j0]
  · have hit : (if b.val = (a.val + j0.val) % d then (1 : ℂ) else 0) = 1 := by
      simp only [hex, ite_true]
    rw [hit, mul_one]
    congr 1
    exact Fin.ext hex
  · intro j _ hj
    have h' : ¬ (b.val = (a.val + j.val) % d) := fun hh => huniq j hj hh.symm
    simp only [h', ite_false, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j0) h

/-! ## The Weyl frame identity -/

private lemma weyl_sum (d : ℕ) [NeZero d] (P : Matrix (Fin d) (Fin d) ℂ) :
    (∑ j : Fin d, ∑ k : Fin d, ((whOp d j k * P).trace) • (whOp d j k)ᴴ) = (d : ℂ) • P := by
  have h1 : ∀ j : Fin d, (∑ k : Fin d, ((whOp d j k * P).trace) • (whOp d j k)ᴴ)
      = clockSum d (P * (QInfoKernel.weylHeisenbergShift d) ^ j.val) *
          ((QInfoKernel.weylHeisenbergShift d) ^ j.val)ᴴ := by
    intro j
    have hterm : ∀ k : Fin d, ((whOp d j k * P).trace) • (whOp d j k)ᴴ
        = ((QInfoKernel.weylHeisenbergClock d) ^ k.val *
              (P * (QInfoKernel.weylHeisenbergShift d) ^ j.val)).trace •
            (((QInfoKernel.weylHeisenbergClock d) ^ k.val)ᴴ *
              ((QInfoKernel.weylHeisenbergShift d) ^ j.val)ᴴ) := by
      intro k
      have htr : (whOp d j k * P).trace = ((QInfoKernel.weylHeisenbergClock d) ^ k.val *
            (P * (QInfoKernel.weylHeisenbergShift d) ^ j.val)).trace := by
        rw [whOp, Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
      have hmat : (whOp d j k)ᴴ = ((QInfoKernel.weylHeisenbergClock d) ^ k.val)ᴴ *
            ((QInfoKernel.weylHeisenbergShift d) ^ j.val)ᴴ := by
        rw [whOp, Matrix.conjTranspose_mul]
      rw [htr, hmat]
    exact (Finset.sum_congr rfl (fun k _ => hterm k)).trans (clockSum_mul d _ _)
  calc (∑ j : Fin d, ∑ k : Fin d, ((whOp d j k * P).trace) • (whOp d j k)ᴴ)
      = ∑ j : Fin d, clockSum d (P * (QInfoKernel.weylHeisenbergShift d) ^ j.val) *
          ((QInfoKernel.weylHeisenbergShift d) ^ j.val)ᴴ := Finset.sum_congr rfl (fun j _ => h1 j)
    _ = ∑ j : Fin d, ((d : ℂ) • Matrix.diagonal
          (fun a : Fin d => (P * (QInfoKernel.weylHeisenbergShift d) ^ j.val) a a)) *
          ((QInfoKernel.weylHeisenbergShift d) ^ j.val)ᴴ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [clockSum_eq]
    _ = ∑ j : Fin d, (d : ℂ) • (Matrix.diagonal
          (fun a : Fin d => (P * (QInfoKernel.weylHeisenbergShift d) ^ j.val) a a) *
          ((QInfoKernel.weylHeisenbergShift d) ^ j.val)ᴴ) :=
          Finset.sum_congr rfl (fun j _ => by rw [Matrix.smul_mul])
    _ = (d : ℂ) • P := by
          rw [← Finset.smul_sum, diag_shift_sum]

/-! ## Reconstruction of a rank-one projector -/

private def rankOne (d : ℕ) (v : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => v i * star (v j)

private lemma trace_mul_rankOne (d : ℕ) [NeZero d] (W : Matrix (Fin d) (Fin d) ℂ)
    (v : Fin d → ℂ) :
    (W * rankOne d v).trace = QInfoKernel.cInner v (W *ᵥ v) := by
  rw [QInfoKernel.cInner, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    simp only [rankOne]
    ring

private lemma reconstruction_eq (d : ℕ) [NeZero d] (v : Fin d → ℂ) :
    whReconstruction d (whOverlap d v) = rankOne d v := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hc : ∀ j k : Fin d, whOverlap d v j k =
      ((whOp d j k * rankOne d v).trace) := by
    intro j k
    rw [whOverlap]
    exact (trace_mul_rankOne d (whOp d j k) v).symm
  have hweyl : (∑ j : Fin d, ∑ k : Fin d,
      ((whOp d j k * rankOne d v).trace) • (whOp d j k)ᴴ) = (d : ℂ) • rankOne d v :=
    weyl_sum d (rankOne d v)
  calc whReconstruction d (whOverlap d v)
      = ((d : ℂ)⁻¹) • (∑ j : Fin d, ∑ k : Fin d,
          ((whOp d j k * rankOne d v).trace) • (whOp d j k)ᴴ) := by
          unfold whReconstruction
          congr 1
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [hc j k]
    _ = ((d : ℂ)⁻¹) • ((d : ℂ) • rankOne d v) := by rw [hweyl]
    _ = rankOne d v := by rw [smul_smul, inv_mul_cancel₀ hd, one_smul]

private lemma rankOne_trace (d : ℕ) [NeZero d] (v : Fin d → ℂ) :
    (rankOne d v).trace = QInfoKernel.cInner v v := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, rankOne]
  rw [QInfoKernel.cInner]
  exact Finset.sum_congr rfl fun i _ => mul_comm (v i) (star (v i))

private lemma rankOne_mul_self (d : ℕ) [NeZero d] (v : Fin d → ℂ)
    (hv : QInfoKernel.cInner v v = 1) : rankOne d v * rankOne d v = rankOne d v := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [rankOne]
  have h1 : (∑ x : Fin d, v i * star (v x) * (v x * star (v j))) =
      (v i * star (v j)) * (∑ x : Fin d, star (v x) * v x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1]
  have h2 : (∑ x : Fin d, star (v x) * v x) = 1 := hv
  rw [h2, mul_one]

/-! ## The Weyl–Heisenberg adjoint relation and the overlap conjugation symmetry -/

private lemma star_cInner {d : ℕ} (x y : Fin d → ℂ) :
    star (QInfoKernel.cInner x y) = QInfoKernel.cInner y x := by
  rw [QInfoKernel.cInner, QInfoKernel.cInner, star_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [star_mul, star_star]

private lemma whOp_adj_eq (d : ℕ) [NeZero d] (j k : Fin d) :
    ((whRoot d) ^ (j.val * k.val) • whOp d j k) =
      (whOp d (finModNeg j) (finModNeg k))ᴴ := by
  have hSj : ((QInfoKernel.weylHeisenbergShift d) ^ (finModNeg j).val) =
      (QInfoKernel.weylHeisenbergShift d) ^ (d - j.val) := by
    rw [show (finModNeg j).val = (d - j.val) % d from rfl, ← whShift_pow_mod d (d - j.val)]
  have hCk : ((QInfoKernel.weylHeisenbergClock d) ^ (finModNeg k).val) =
      (QInfoKernel.weylHeisenbergClock d) ^ (d - k.val) := by
    rw [show (finModNeg k).val = (d - k.val) % d from rfl, ← whClock_pow_mod d (d - k.val)]
  have key : (QInfoKernel.weylHeisenbergShift d) ^ j.val *
        (QInfoKernel.weylHeisenbergClock d) ^ k.val *
        ((QInfoKernel.weylHeisenbergShift d) ^ (d - j.val) *
          (QInfoKernel.weylHeisenbergClock d) ^ (d - k.val)) =
      (whRoot d) ^ (k.val * (d - j.val)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [Matrix.mul_assoc ((QInfoKernel.weylHeisenbergShift d) ^ j.val)
      ((QInfoKernel.weylHeisenbergClock d) ^ k.val)
      ((QInfoKernel.weylHeisenbergShift d) ^ (d - j.val) *
        (QInfoKernel.weylHeisenbergClock d) ^ (d - k.val))]
    rw [← Matrix.mul_assoc ((QInfoKernel.weylHeisenbergClock d) ^ k.val)
      ((QInfoKernel.weylHeisenbergShift d) ^ (d - j.val))
      ((QInfoKernel.weylHeisenbergClock d) ^ (d - k.val))]
    rw [whClock_pow_mul_whShift_pow, Matrix.smul_mul, Matrix.mul_smul]
    rw [← Matrix.mul_assoc ((QInfoKernel.weylHeisenbergShift d) ^ j.val)
      ((QInfoKernel.weylHeisenbergShift d) ^ (d - j.val) *
        (QInfoKernel.weylHeisenbergClock d) ^ k.val)
      ((QInfoKernel.weylHeisenbergClock d) ^ (d - k.val))]
    rw [← Matrix.mul_assoc ((QInfoKernel.weylHeisenbergShift d) ^ j.val)
      ((QInfoKernel.weylHeisenbergShift d) ^ (d - j.val))
      ((QInfoKernel.weylHeisenbergClock d) ^ k.val)]
    rw [← pow_add, Nat.add_sub_of_le j.isLt.le, whShift_pow_d, Matrix.one_mul]
    rw [← pow_add, Nat.add_sub_of_le k.isLt.le, whClock_pow_d]
  have e1 : whOp d j k * whOp d (finModNeg j) (finModNeg k) =
      (whRoot d) ^ (k.val * (d - j.val)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [whOp, whOp, hSj, hCk, key]
  have hmul : ((whRoot d) ^ (j.val * k.val) • whOp d j k) *
      whOp d (finModNeg j) (finModNeg k) = 1 := by
    rw [Matrix.smul_mul, e1, smul_smul, ← pow_add]
    have he : j.val * k.val + k.val * (d - j.val) = d * k.val := by
      rw [Nat.mul_comm j.val k.val, ← Nat.mul_add, Nat.add_sub_of_le j.isLt.le, Nat.mul_comm]
    rw [he, pow_mul, whRoot_pow_d, one_pow, one_smul]
  calc ((whRoot d) ^ (j.val * k.val) • whOp d j k)
      = ((whRoot d) ^ (j.val * k.val) • whOp d j k) * 1 := by rw [Matrix.mul_one]
    _ = ((whRoot d) ^ (j.val * k.val) • whOp d j k) *
          (whOp d (finModNeg j) (finModNeg k) *
            (whOp d (finModNeg j) (finModNeg k))ᴴ) := by
          rw [whOp_mul_conjTranspose]
    _ = (((whRoot d) ^ (j.val * k.val) • whOp d j k) *
          whOp d (finModNeg j) (finModNeg k)) *
            (whOp d (finModNeg j) (finModNeg k))ᴴ := by rw [Matrix.mul_assoc]
    _ = (whOp d (finModNeg j) (finModNeg k))ᴴ := by rw [hmul, Matrix.one_mul]

private lemma overlap_conj (d : ℕ) [NeZero d] (v : Fin d → ℂ) (j k : Fin d) :
    whOverlap d v j k = (whRoot d) ^ (-(j.val * k.val : ℤ)) *
      star (whOverlap d v (finModNeg j) (finModNeg k)) := by
  have hX := whOp_adj_eq d j k
  have hstar : star (whOverlap d v (finModNeg j) (finModNeg k)) =
      (whRoot d) ^ (j.val * k.val) * whOverlap d v j k := by
    have h1 : star (whOverlap d v (finModNeg j) (finModNeg k)) =
        QInfoKernel.cInner ((whOp d (finModNeg j) (finModNeg k)) *ᵥ v) v := by
      rw [whOverlap, star_cInner]
    rw [h1, cInner_mulVec_left, ← hX, Matrix.smul_mulVec, cInner_smul_right]
    rfl
  rw [hstar, ← mul_assoc]
  have hω0 : whRoot d ≠ 0 := by
    have h := whRoot_pow_ne_zero d 1
    simpa using h
  have hω : (whRoot d) ^ (-(j.val * k.val : ℤ)) * (whRoot d) ^ (j.val * k.val) = 1 := by
    have he : (-(j.val * k.val : ℤ)) = -((j.val * k.val : ℕ) : ℤ) := by push_cast; ring
    rw [he, ← zpow_natCast (whRoot d) (j.val * k.val), ← zpow_add₀ hω0, neg_add_cancel,
      zpow_zero]
  rw [hω, one_mul]

/-! ## Main theorem -/

theorem tier2_bos_waldron_necessity : T3Zauner.wh_sic_bos_waldron_necessity_stmt := by
  intro d hd v hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j k
    exact overlap_conj d v j k
  · rw [whOverlap_zero_zero]
    exact hv.1
  · exact hv.2
  · rw [reconstruction_eq d v]
    have h2 : rankOne d v ^ 2 = rankOne d v := by
      rw [pow_two]
      exact rankOne_mul_self d v hv.1
    have h4 : rankOne d v ^ 4 = rankOne d v := by
      calc rankOne d v ^ 4 = rankOne d v ^ 2 * rankOne d v ^ 2 := by
            rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]
        _ = rankOne d v := by rw [h2, rankOne_mul_self d v hv.1]
    rw [h4, rankOne_trace, hv.1]

end

end T3Zauner.Proofs
