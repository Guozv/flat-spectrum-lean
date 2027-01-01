module

public import FlatSpectrum.Regular

/-! A direct dual certificate for the energy bound. Testing a rounded graph against the
fractional seed avoids evaluating a nuclear norm of a non-graph matrix. -/
@[expose] public section
noncomputable section
open Matrix Finset WithLp Unitary
open scoped Classical
namespace FlatSpectrum

variable {n : ℕ}

def total (B : Mat n) : ℝ := ∑ i, ∑ j, B i j
def varianceSum (B : Mat n) : ℝ := ∑ i, ∑ j, B i j * (1 - B i j)
def fluct (ρ : ℝ) (B : Mat n) : Mat n := Matrix.of (fun i j => B i j - ρ)

/-- The diagonal of a real matrix in any orthonormal basis is bounded
in absolute value by the Euclidean operator norm. -/
theorem diag_bound {A : Mat n} (ha : A.IsHermitian) (Y : Mat n) (i : Fin n) :
    |(star (ha.eigenvectorUnitary : Mat n) * Y * ha.eigenvectorUnitary) i i| ≤
      spectralNorm Y := by
  let x := ha.eigenvectorBasis i
  let U : Mat n := ha.eigenvectorUnitary
  have hx : Repair.euclidean x.ofLp = 1 := by
    rw [Repair.euclidean_eq]
    exact ha.eigenvectorBasis.orthonormal.1 i
  have hd : (star U * Y * U) i i = x.ofLp ⬝ᵥ (Y *ᵥ x.ofLp) := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, U,
      Matrix.IsHermitian.eigenvectorUnitary_apply, x, mulVec, dotProduct]
  rw [hd]
  apply (Repair.dot_le _ _).trans
  rw [hx, one_mul]
  have ht := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Y)).le_opNorm x
  change ‖toLp 2 (Y *ᵥ x.ofLp)‖ ≤ spectralNorm Y * ‖x‖ at ht
  rw [← Repair.euclidean_eq x, hx, mul_one, ← Repair.euclidean_eq] at ht
  exact ht

theorem trace_against_graph (G : SimpleGraph (Fin n)) (Y : Mat n) :
    (Y * G.adjMatrix ℝ).trace ≤ spectralNorm Y * energy G := by
  let A := G.adjMatrix ℝ
  let ha := G.isHermitian_adjMatrix ℝ
  let U : Mat n := ha.eigenvectorUnitary
  let D : Mat n := Matrix.diagonal ha.eigenvalues
  have hd : A = U * D * star U := by
    simpa only [conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
      ha.spectral_theorem
  have ht : (Y * A).trace = (star U * Y * U * D).trace := by
    rw [hd, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc]
  change (Y * A).trace ≤ spectralNorm Y * ∑ i, |ha.eigenvalues i|
  rw [ht, mul_sum]
  unfold Matrix.trace
  apply sum_le_sum
  intro i _
  rw [Matrix.diag_apply, show D = Matrix.diagonal ha.eigenvalues from rfl, mul_diagonal]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (diag_bound ha Y i) (abs_nonneg _))

private theorem entry_comparison {b ρ : ℝ} (a : ℝ)
    (hb : 0 ≤ b ∧ b ≤ 1) (hr : 0 ≤ ρ ∧ ρ ≤ 1) :
    (1-ρ)*b - b*(1-b) - |a-b| ≤ (b-ρ)*a := by
  have hv : |b-ρ| ≤ 1 := abs_le.mpr ⟨by linarith [hb.1,hr.2],by linarith [hb.2,hr.1]⟩
  have hw : |(b-ρ)*(a-b)| ≤ |a-b| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hv
  linarith only [(abs_le.mp hw).1]

theorem energy_comparison (G : SimpleGraph (Fin n)) (B : Mat n) (ρ : ℝ)
    (hb : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) (hr : 0 ≤ ρ ∧ ρ ≤ 1) :
    (1-ρ)*total B - varianceSum B - (∑ i, ∑ j, |(G.adjMatrix ℝ) i j - B i j|) ≤
    spectralNorm (fluct ρ B) * energy G := by
  apply le_trans _ (trace_against_graph G (fluct ρ B))
  unfold total varianceSum Matrix.trace
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, diag_apply, Matrix.mul_apply]
  apply sum_le_sum
  intro j _
  rw [show G.adjMatrix ℝ j i = G.adjMatrix ℝ i j from
    congrArg (fun M : Mat n => M i j) G.transpose_adjMatrix]
  exact entry_comparison _ (hb i j) hr

end FlatSpectrum
