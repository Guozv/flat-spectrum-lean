module

public import FlatSpectrum.Compress

/-! Double centering and shrinkage of a compressed matrix.
The bounds are finite-dimensional, before random rounding. -/
@[expose] public section
noncomputable section

open Matrix Finset WithLp
namespace FlatSpectrum.Recenter

variable {n : ℕ}

def J (n : ℕ) (c : ℝ) : Mat n := Matrix.of fun _ _ => c
def P (n : ℕ) : Mat n := 1 - J n (1 / n)
def centered (U : Mat n) : Mat n := P n * U * P n
def correction (U : Mat n) (ω : ℝ) : Mat n := centered U - U + J n ω
def shrink (U : Mat n) (ω δ : ℝ) : Mat n := J n ω + (1 - δ) • centered U

theorem P_action (v : Fin n → ℝ) (i : Fin n) :
    (P n *ᵥ v) i = v i - (∑ j, v j) / n := by
  rw [P, sub_mulVec, one_mulVec, Pi.sub_apply]
  simp only [J, Matrix.mulVec, dotProduct, Matrix.of_apply, ← Finset.mul_sum]
  ring

theorem P_constant (hn : 0 < n) (c : ℝ) : P n * J n c = 0 := by
  have h : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  ext i j
  change (P n *ᵥ (fun _ => c)) i = 0
  rw [P_action]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem centered_shift (hn : 0 < n) (U : Mat n) (ρ : ℝ) :
    centered (U - J n ρ) = centered U := by
  rw [centered, Matrix.mul_sub, P_constant hn, sub_zero]
  rfl

theorem P_contraction (hn : 0 < n) (v : Fin n → ℝ) :
    Repair.euclidean (P n *ᵥ v) ≤ Repair.euclidean v := by
  apply Real.sqrt_le_sqrt
  let m := (∑ j, v j) / (n : ℝ)
  have hm : ∑ j, v j = (n : ℝ) * m := (mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne').symm
  calc
    _ = ∑ i, (v i ^ 2 - v i * (2*m) + m^2) := by
      apply sum_congr rfl
      intro i _
      rw [P_action]
      unfold m
      ring
    _ ≤ _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← Finset.sum_mul, hm, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg m)]

theorem centered_norm (hn : 0 < n) (U : Mat n) (ρ : ℝ) :
    spectralNorm (centered U) ≤ spectralNorm (U - J n ρ) := by
  rw [← centered_shift hn U ρ]
  let B := U - J n ρ
  have hB : 0 ≤ spectralNorm B := norm_nonneg _
  refine (Repair.opNorm_bounds _ hB ?_).2
  intro v
  have h := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)).le_opNorm
    (toLp 2 (P n *ᵥ v))
  change ‖toLp 2 (B *ᵥ P n *ᵥ v)‖ ≤ spectralNorm B * ‖toLp 2 (P n *ᵥ v)‖ at h
  rw [← Repair.euclidean_eq, ← Repair.euclidean_eq, ofLp_toLp, ofLp_toLp] at h
  rw [centered, ← mulVec_mulVec, ← mulVec_mulVec]
  exact (P_contraction hn _).trans (h.trans (mul_le_mul_of_nonneg_left (P_contraction hn v) hB))

theorem centered_rows (hn : 0 < n) (U : Mat n) (i : Fin n) :
    ∑ j, centered U i j = 0 := by
  have h : centered U * J n 1 = 0 := by
    rw [centered, Matrix.mul_assoc, P_constant hn, Matrix.mul_zero]
  simpa only [Matrix.mul_apply, J, Matrix.of_apply, mul_one, Matrix.zero_apply] using
    congrArg (fun A : Mat n => A i i) h

theorem centered_transpose (U : Mat n) : (centered U)ᵀ = centered Uᵀ := by
  have h : (P n)ᵀ = P n := by
    rw [P, transpose_sub, transpose_one]
    rfl
  rw [centered, transpose_mul, transpose_mul, h, ← Matrix.mul_assoc]
  rfl

theorem shrink_sums (hn : 0 < n) (U : Mat n) (ω δ : ℝ) :
    (∀ i, ∑ j, shrink U ω δ i j = (n : ℝ) * ω) ∧
    (∀ j, ∑ i, shrink U ω δ i j = (n : ℝ) * ω) := by
  have hc (j : Fin n) : ∑ i, centered U i j = 0 := by
    change ∑ i, (centered U)ᵀ j i = 0
    rw [centered_transpose, centered_rows hn]
  constructor <;> intro i <;>
    simp only [shrink, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, J, Matrix.of_apply,
      sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, centered_rows hn, hc, mul_zero, add_zero]

theorem shrink_norm (hn : 0 < n) (U : Mat n) (ρ ω : ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ ∧ δ ≤ 1) :
    spectralNorm (shrink U ω δ - J n ω) ≤ spectralNorm (U - J n ρ) := by
  rw [shrink, add_sub_cancel_left]
  refine le_trans ?_ (centered_norm hn U ρ)
  unfold spectralNorm
  rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hδ.2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hδ.1)

theorem shrink_symmetric (U : Mat n) (hu : Uᵀ = U) (ω δ : ℝ) :
    (shrink U ω δ)ᵀ = shrink U ω δ := by
  rw [shrink, transpose_add, transpose_smul, centered_transpose, hu]
  rfl

private theorem correction_formula (U : Mat n) (ω : ℝ) (i j : Fin n) :
    correction U ω i j =
      ω - (∑ k, U i k) / n - (∑ k, U k j) / n +
        ((∑ k, ∑ l, U k l) / n) / n := by
  have hp (A : Mat n) (r s : Fin n) :
      (P n * A) r s = A r s - (∑ k, A k s) / n :=
    P_action (fun k => A k s) r
  have hq (A : Mat n) (r s : Fin n) :
      (A * P n) r s = A r s - (∑ k, A r k) / n := by
    rw [P, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
    simp only [Matrix.mul_apply, J, Matrix.of_apply, ← Finset.sum_mul]
    ring
  simp only [correction, centered, Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply, hp, hq,
    J, Matrix.of_apply, sum_sub_distrib, ← Finset.sum_div]
  ring

/-- Bound the adjustment by three row/column mean errors and one density error. -/
theorem correction_bound (hn : 0 < n) (U : Mat n) (ρ ω t : ℝ)
    (hr : ∀ i, |(∑ j, U i j) - ρ * n| ≤ t)
    (hc : ∀ j, |(∑ i, U i j) - ρ * n| ≤ t) (i j : Fin n) :
    |correction U ω i j| ≤ |ω - ρ| + 3 * (t / n) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv (a : ℝ) (ha : |a - ρ * n| ≤ t) : |a / n - ρ| ≤ t / n := by
    rw [show a / n - ρ = (a - ρ * n) / n by rw [sub_div, mul_div_cancel_right₀ _ hn'.ne'],
      abs_div, abs_of_pos hn']
    exact div_le_div_of_nonneg_right ha hn'.le
  have hg : |((∑ k, ∑ l, U k l) / (n : ℝ)) - ρ * n| ≤ t := by
    have hsum := (abs_sum_le_sum_abs (fun k => (∑ l, U k l) - ρ * n) univ).trans
      (sum_le_card_nsmul _ _ t (fun i _ => hr i))
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      nsmul_eq_mul] at hsum
    rw [show (∑ k, ∑ l, U k l) / (n : ℝ) - ρ * n =
      ((∑ k, ∑ l, U k l) - n * (ρ * n)) / n by
        rw [sub_div, mul_div_cancel_left₀ _ hn'.ne'], abs_div, abs_of_pos hn',
      div_le_iff₀ hn', mul_comm t]
    exact hsum
  rw [correction_formula]
  have a := abs_le.mp (hdiv _ (hr i))
  have b := abs_le.mp (hdiv _ (hc j))
  have c := abs_le.mp (hdiv _ hg)
  have d := abs_le.mp (le_refl |ω - ρ|)
  apply abs_le.mpr
  constructor <;> linarith only [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2]

/-- Maximum absolute entry of the correction, with a witness that n > 0. -/
def maxError (hn : 0 < n) (U : Mat n) (ω : ℝ) : ℝ :=
  univ.sup' (show (univ : Finset (Fin n × Fin n)).Nonempty from
    ⟨(⟨0,hn⟩,⟨0,hn⟩), mem_univ _⟩)
    (fun p => |correction U ω p.1 p.2|)

def delta (hn : 0 < n) (U : Mat n) (ω : ℝ) : ℝ :=
  maxError hn U ω / min ω (1 - ω)

theorem le_maxError (hn : 0 < n) (U : Mat n) (ω : ℝ) (i j : Fin n) :
    |correction U ω i j| ≤ maxError hn U ω :=
  Finset.le_sup' (fun p : Fin n × Fin n => |correction U ω p.1 p.2|) (mem_univ (i,j))

theorem maxError_bound (hn : 0 < n) (U : Mat n) (ρ ω t : ℝ)
    (hr : ∀ i, |(∑ j, U i j) - ρ * n| ≤ t)
    (hc : ∀ j, |(∑ i, U i j) - ρ * n| ≤ t) :
    maxError hn U ω ≤ |ω - ρ| + 3 * (t / n) :=
  Finset.sup'_le _ _ (fun p _ => correction_bound hn U ρ ω t hr hc p.1 p.2)

theorem delta_bounds (hn : 0 < n) (U : Mat n) {ω : ℝ} (hω : 0 < ω ∧ ω < 1)
    (hsmall : maxError hn U ω ≤ min ω (1 - ω)) :
    0 ≤ delta hn U ω ∧ delta hn U ω ≤ 1 := by
  have hm := lt_min hω.1 (sub_pos.mpr hω.2)
  have he := (abs_nonneg _).trans (le_maxError hn U ω ⟨0,hn⟩ ⟨0,hn⟩)
  exact ⟨div_nonneg he hm.le, (div_le_iff₀ hm).mpr (by rwa [one_mul])⟩

theorem shrink_formula (U : Mat n) (ω δ : ℝ) (i j : Fin n) :
    shrink U ω δ i j =
      (1 - δ) * U i j + δ * ω + (1 - δ) * correction U ω i j := by
  simp only [shrink, correction, J, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- The exact parameter of the draft suffices provided the finite correction
is at most the distance of ω to the boundary. -/
theorem shrink_unit (hn : 0 < n) (U : Mat n) (hu : ∀ i j, 0 ≤ U i j ∧ U i j ≤ 1)
    {ω : ℝ} (hω : 0 < ω ∧ ω < 1) (hsmall : maxError hn U ω ≤ min ω (1 - ω))
    (i j : Fin n) :
    0 ≤ shrink U ω (delta hn U ω) i j ∧ shrink U ω (delta hn U ω) i j ≤ 1 := by
  let d := delta hn U ω
  obtain ⟨hd, hd'⟩ := delta_bounds hn U hω hsmall
  have h1 : 0 ≤ 1 - d := sub_nonneg.mpr hd'
  have hm := lt_min hω.1 (sub_pos.mpr hω.2)
  have he : |(1 - d) * correction U ω i j| ≤ d * min ω (1 - ω) := by
    rw [abs_mul, abs_of_nonneg h1, show d * min ω (1 - ω) = maxError hn U ω from
      div_mul_cancel₀ _ hm.ne']
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hd)).trans
      (le_maxError hn U ω i j)
  have hl := (abs_le.mp (he.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hd))).1
  have hh := (abs_le.mp (he.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hd))).2
  simp only [shrink_formula]
  constructor
  · linarith only [mul_nonneg h1 (hu i j).1, hl]
  · linarith only [mul_le_of_le_one_right h1 (hu i j).2, hh]

theorem shrink_change (hn : 0 < n) (U : Mat n) (hu : ∀ i j, 0 ≤ U i j ∧ U i j ≤ 1)
    {ω : ℝ} (hω : 0 < ω ∧ ω < 1) (hsmall : maxError hn U ω ≤ min ω (1 - ω))
    (i j : Fin n) :
    |shrink U ω (delta hn U ω) i j - U i j| ≤ delta hn U ω + maxError hn U ω := by
  let d := delta hn U ω
  obtain ⟨hd, hd'⟩ := delta_bounds hn U hω hsmall
  have hm : |ω - U i j| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hω.1, (hu i j).2], by linarith only [hω.2, (hu i j).1]⟩
  rw [shrink_formula, show (1 - d) * U i j + d * ω + (1 - d) * correction U ω i j - U i j =
    d * (ω - U i j) + (1 - d) * correction U ω i j by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hd]
    exact mul_le_of_le_one_right hd hm
  · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hd')]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hd)).trans
      (le_maxError hn U ω i j)

private theorem variance_change {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    x * (1 - x) ≤ y * (1 - y) + |x - y| := by
  have h : |1 - x - y| ≤ 1 := abs_le.mpr
    ⟨by linarith only [hx.2, hy.2], by linarith only [hx.1, hy.1]⟩
  have h' := le_abs_self ((x - y) * (1 - x - y))
  rw [abs_mul] at h'
  linarith only [h'.trans (mul_le_of_le_one_right (abs_nonneg _) h)]

/-- Each variance sum increases by at most n times the uniform entry error. -/
theorem shrink_row_variance (hn : 0 < n) (U : Mat n)
    (hu : ∀ i j, 0 ≤ U i j ∧ U i j ≤ 1) {ω : ℝ} (hω : 0 < ω ∧ ω < 1)
    (hsmall : maxError hn U ω ≤ min ω (1 - ω)) (i : Fin n) :
    let C := shrink U ω (delta hn U ω)
    (∑ j, C i j * (1 - C i j)) ≤
      (∑ j, U i j * (1 - U i j)) + n * (delta hn U ω + maxError hn U ω) := by
  have h := sum_le_sum (s := univ) (fun j _ =>
    (variance_change (shrink_unit hn U hu hω hsmall i j) (hu i j)).trans
      (add_le_add_right (shrink_change hn U hu hω hsmall i j) _))
  simpa only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, _root_.mul_add] using h

/-- For the leading block of a larger matrix the correction is controlled
directly by the order gap q−n and the target density shift. -/
theorem compressed_error {q : ℕ} (hn : 0 < n) (hnq : n ≤ q) (B : Mat q)
    (hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hr : ∀ i, ∑ j, B i j = ρ * q) (hc : ∀ j, ∑ i, B i j = ρ * q) (ω : ℝ) :
    maxError hn (restrictMat hnq B) ω ≤ |ω - ρ| + 3 * (((q : ℝ) - n) / n) := by
  obtain ⟨hr', hc'⟩ := restrictMat_deviations hnq B hB hρ hr hc
  exact maxError_bound hn _ ρ ω _ hr' hc'

theorem compressed_norm {q : ℕ} (hn : 0 < n) (hnq : n ≤ q) (B : Mat q)
    (ρ ω : ℝ) {δ : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ 1) :
    spectralNorm (shrink (restrictMat hnq B) ω δ - J n ω) ≤ spectralNorm (B - J q ρ) :=
  (shrink_norm hn _ ρ ω hδ).trans (restrictMat_centered_norm hnq B ρ)

end FlatSpectrum.Recenter
