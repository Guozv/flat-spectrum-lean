module

public import FlatSpectrum.ShortRoute

/-!
# An upper bound for the energy of every graph within budget

A constant matrix contributes at most its trace in the adjacency eigenbasis.
Cauchy–Schwarz bounds the remaining diagonal by the Frobenius norm of the
centered adjacency matrix. No degree constraint or connectedness is needed.
-/

@[expose] public section
noncomputable section
namespace FlatSpectrum

open Matrix Finset Unitary
open scoped Classical

variable {n : ℕ}

private theorem frobenius_trace (X : Mat n) :
    (X * star X).trace = ∑ i, ∑ j, X i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
    star_trivial, sq]

private theorem change_basis_mass (U X : Mat n) (hu : U * star U = 1) :
    (∑ i, ∑ j, (star U * X * U) i j ^ 2) = ∑ i, ∑ j, X i j ^ 2 := by
  rw [← frobenius_trace, ← frobenius_trace, star_mul, star_mul, star_star,
    ← Matrix.mul_assoc, Matrix.mul_assoc (star U * X), hu, Matrix.mul_one,
    ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc,
    hu, Matrix.one_mul]

private theorem diagonal_cs (C : Mat n) :
    (∑ i, |C i i|) ^ 2 ≤ (n : ℝ) * ∑ i, ∑ j, C i j ^ 2 := by
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1 : ℝ)) (fun i => |C i i|)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sq_abs] at cs
  refine cs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  apply sum_le_sum
  intro i _
  exact single_le_sum (f := fun j => C i j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)

private theorem centered_mass (G : SimpleGraph (Fin n)) (ρ : ℝ) :
    (∑ i, ∑ j, (G.adjMatrix ℝ i j - ρ) ^ 2) =
      (1 - 2 * ρ) * (2 * G.edgeFinset.card) + ρ^2 * (n : ℝ)^2 := by
  have entry (i j) : (G.adjMatrix ℝ i j - ρ) ^ 2 =
      (1 - 2 * ρ) * G.adjMatrix ℝ i j + ρ^2 := by
    rw [SimpleGraph.adjMatrix_apply]
    split <;> ring
  simp only [entry, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, adjacency_mass]
  ring

private theorem centered_mass_bound {ρ : ℝ} (hρ' : ρ ≤ 1/2)
    (G : SimpleGraph (Fin n)) (hcard : (G.edgeFinset.card : ℝ) ≤ ρ*(n:ℝ)^2/2) :
    (∑ i, ∑ j, (G.adjMatrix ℝ i j - ρ) ^ 2) ≤ ρ * (1 - ρ) * (n : ℝ)^2 := by
  rw [centered_mass]
  have he : (2 : ℝ) * G.edgeFinset.card ≤ ρ * (n : ℝ)^2 := by linarith
  linarith only [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1 - 2 * ρ)]

private theorem constant_diagonal (U : Mat n) (ρ : ℝ) (i : Fin n) :
    (star U * (Matrix.of (fun _ _ => ρ) : Mat n) * U) i i = ρ * (∑ t, U t i) ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.of_apply,
    ← sum_mul, ← mul_sum]
  ring

/-- A centered Frobenius-norm upper bound for every graph with at most ρn²/2
edges. The endpoint ρ = 1/2 is included. -/
theorem budget_upper {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hcard : (G.edgeFinset.card : ℝ) ≤ ρ*(n:ℝ)^2/2) :
    energy G ≤ ρ*n + scale ρ * ((n:ℝ)*√(n:ℝ)) := by
  let ha := G.isHermitian_adjMatrix ℝ
  let U : Mat n := ha.eigenvectorUnitary
  let A := G.adjMatrix ℝ
  let R : Mat n := Matrix.of fun _ _ => ρ
  let C := star U * (A - R) * U
  let D := star U * R * U
  have hu : U * star U = 1 := ha.eigenvectorUnitary.property.2
  have hu' : star U * U = 1 := ha.eigenvectorUnitary.property.1
  have hd : A = U * Matrix.diagonal ha.eigenvalues * star U := by
    simpa only [conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
      ha.spectral_theorem
  have hsum : C + D = Matrix.diagonal ha.eigenvalues := by
    unfold C D
    rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_cancel, hd,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu', Matrix.one_mul,
      Matrix.mul_assoc, hu', Matrix.mul_one]
  have hD (i : Fin n) : 0 ≤ D i i := by
    unfold D R
    rw [constant_diagonal]
    exact mul_nonneg hρ.le (sq_nonneg _)
  have htrace : (∑ i, D i i) = ρ * n := by
    change (star U * R * U).trace = _
    rw [trace_mul_cycle, hu, Matrix.one_mul]
    simp only [R, Matrix.trace, Matrix.diag_apply, Matrix.of_apply,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hpoint (i : Fin n) : |ha.eigenvalues i| ≤ D i i + |C i i| := by
    have h := congrArg (fun M : Mat n => M i i) hsum
    simp only [Matrix.add_apply, diagonal_apply_eq] at h
    rw [← h, add_comm (C i i)]
    simpa only [abs_of_nonneg (hD i)] using abs_add_le (D i i) (C i i)
  have hsq : (∑ i, |C i i|) ^ 2 ≤ (n : ℝ) * (ρ * (1 - ρ) * (n : ℝ)^2) := by
    apply (diagonal_cs C).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [change_basis_mass U (A - R) hu]
    exact centered_mass_bound hρ' G hcard
  have hC : (∑ i, |C i i|) ≤ scale ρ * ((n:ℝ) * √(n:ℝ)) := by
    unfold scale
    apply (sq_le_sq₀ (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hρ.le (by linarith : 0 ≤ 1 - ρ)),
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hsq.trans_eq (by ring)
  calc
    energy G ≤ ∑ i, (D i i + |C i i|) := sum_le_sum fun i _ => hpoint i
    _ ≤ _ := by
      rw [sum_add_distrib, htrace]
      exact add_le_add le_rfl hC

end FlatSpectrum
