import T3Zauner.Spec

namespace T3Zauner.Proofs

open QInfoTargets

private noncomputable def m1a : ℝ := Real.sqrt ((3 + Real.sqrt 3) / 6)

private noncomputable def m1c : ℝ := Real.sqrt ((3 - Real.sqrt 3) / 12)

private noncomputable def d2v : Fin 2 → ℂ :=
  fun i => if i = 0 then (m1a : ℂ) else (m1c : ℂ) * (1 + Complex.I)

private lemma sqrt3_lt_three : Real.sqrt 3 < 3 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

private lemma sqrt3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma m1a_sq : m1a ^ 2 = (3 + Real.sqrt 3) / 6 := by
  unfold m1a
  exact Real.sq_sqrt (by positivity)

private lemma m1c_sq : m1c ^ 2 = (3 - Real.sqrt 3) / 12 := by
  unfold m1c
  exact Real.sq_sqrt (by nlinarith [sqrt3_lt_three])

private lemma norm_sq_sum : m1a ^ 2 + 2 * m1c ^ 2 = 1 := by
  rw [m1a_sq, m1c_sq]
  nlinarith [sqrt3_sq]

private lemma norm_sq_diff : (m1a ^ 2 - 2 * m1c ^ 2) * (m1a ^ 2 - 2 * m1c ^ 2) = 1 / 3 := by
  rw [m1a_sq, m1c_sq]
  nlinarith [sqrt3_sq]

private lemma norm_sq_cross : (2 * m1a * m1c) * (2 * m1a * m1c) = 1 / 3 := by
  have h : (2 * m1a * m1c) * (2 * m1a * m1c) = 4 * m1a ^ 2 * m1c ^ 2 := by ring
  rw [h, m1a_sq, m1c_sq]
  nlinarith [sqrt3_sq]

private lemma shift2_apply (i j : Fin 2) :
    QInfoKernel.weylHeisenbergShift 2 i j = if i.val = (j.val + 1) % 2 then 1 else 0 := rfl

private lemma exp_half : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (2 : ℂ)) = -1 := by
  have h : (2 * (Real.pi : ℂ) * Complex.I / (2 : ℂ)) = Real.pi * Complex.I := by ring
  rw [h, Complex.exp_pi_mul_I]

private lemma clock2_apply (i j : Fin 2) :
    QInfoKernel.weylHeisenbergClock 2 i j =
      if i = j then (if j = 0 then (1 : ℂ) else -1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [QInfoKernel.weylHeisenbergClock, exp_half]

private lemma norm_self : QInfoKernel.cInner d2v d2v = ((m1a ^ 2 + 2 * m1c ^ 2 : ℝ) : ℂ) := by
  simp [QInfoKernel.cInner, d2v, Fin.sum_univ_two]
  try ring_nf
  try simp [Complex.I_sq, mul_two, add_assoc]
  try abel

private lemma ov_01 : whOverlap 2 d2v 0 1 = ((m1a ^ 2 - 2 * m1c ^ 2 : ℝ) : ℂ) := by
  simp [whOverlap, whOp, d2v, QInfoKernel.cInner, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two,
    Matrix.mul_apply, shift2_apply, clock2_apply]
  try ring_nf
  try simp [Complex.I_sq, mul_two, add_assoc]
  try abel

private lemma ov_10 : whOverlap 2 d2v 1 0 = ((2 * m1a * m1c : ℝ) : ℂ) := by
  simp [whOverlap, whOp, d2v, QInfoKernel.cInner, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two,
    Matrix.mul_apply, shift2_apply, clock2_apply]
  try ring_nf
  try simp [Complex.I_sq, mul_two, add_assoc]
  try abel

private lemma ov_11 : whOverlap 2 d2v 1 1 = ((-(2 * m1a * m1c) : ℝ) : ℂ) * Complex.I := by
  simp [whOverlap, whOp, d2v, QInfoKernel.cInner, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two,
    Matrix.mul_apply, shift2_apply, clock2_apply]
  try ring_nf
  try simp [Complex.I_sq, mul_two, add_assoc]
  try abel

private lemma normSq_imag :
    Complex.normSq (((-(2 * m1a * m1c) : ℝ) : ℂ) * Complex.I) = 1 / 3 := by
  have h : Complex.normSq (((-(2 * m1a * m1c) : ℝ) : ℂ) * Complex.I)
      = (2 * m1a * m1c) * (2 * m1a * m1c) := by
    simp [RCLike.normSq_apply]
    ring
  rw [h, norm_sq_cross]

private theorem d2v_is_fiducial : IsWHSICFiducial 2 d2v := by
  constructor
  · rw [norm_self, norm_sq_sum]
    norm_num
  · intro j k hjk
    fin_cases j <;> fin_cases k
    · simp at hjk
    · change Complex.normSq (whOverlap 2 d2v 0 1) = (1 : ℝ) / ((2 : ℝ) + 1)
      rw [ov_01, Complex.normSq_ofReal]
      rw [show (1 : ℝ) / ((2 : ℝ) + 1) = 1 / 3 from by norm_num]
      exact norm_sq_diff
    · change Complex.normSq (whOverlap 2 d2v 1 0) = (1 : ℝ) / ((2 : ℝ) + 1)
      rw [ov_10, Complex.normSq_ofReal]
      rw [show (1 : ℝ) / ((2 : ℝ) + 1) = 1 / 3 from by norm_num]
      exact norm_sq_cross
    · change Complex.normSq (whOverlap 2 d2v 1 1) = (1 : ℝ) / ((2 : ℝ) + 1)
      rw [ov_11]
      rw [show (1 : ℝ) / ((2 : ℝ) + 1) = 1 / 3 from by norm_num]
      exact normSq_imag

theorem tier1_d2_fiducial : T3Zauner.wh_sic_d2_stmt :=
  ⟨inferInstance, d2v, d2v_is_fiducial⟩

end T3Zauner.Proofs
