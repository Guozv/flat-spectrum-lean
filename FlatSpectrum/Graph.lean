module

public import FlatSpectrum.Bounds
public import Mathlib.Analysis.Matrix.Spectrum

/-! Spectral bounds for actual simple graphs on Fin n, with no assumption
that the degree eigenvalue has multiplicity one. -/
@[expose] public section
noncomputable section
open Matrix Finset WithLp Unitary
namespace FlatSpectrum
variable {n k : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Spectral (Euclidean operator) norm, not the entrywise sup norm. -/
def spectralNorm (A : Mat n) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖

def center (k : ℕ) (A : Mat n) : Mat n :=
  A - Matrix.of (fun _ _ => (k : ℝ) / n)

/-- Graph energy via all eigenvalues with multiplicity, before centering. -/
def energy (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  ∑ i, |(G.isHermitian_adjMatrix ℝ).eigenvalues i|

def lambdaStar (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  spectralNorm (center k (G.adjMatrix ℝ))

theorem trace_square_spectral {A : Mat n} (hA : A.IsHermitian) :
    (A ^ 2).trace = ∑ i, hA.eigenvalues i ^ 2 := by
  conv_lhs =>
    rw [hA.spectral_theorem, ← map_pow, conjStarAlgAut_apply, trace_mul_cycle,
      coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
  simp

theorem eig_norm_bound {A : Mat n} {v : Fin n → ℝ} {t : ℝ}
    (hv : v ≠ 0) (he : A *ᵥ v = t • v) : |t| ≤ spectralNorm A := by
  let T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
  have hb := T.le_opNorm (toLp 2 v)
  change ‖toLp 2 (A *ᵥ v)‖ ≤ spectralNorm A * ‖toLp 2 v‖ at hb
  rw [he, toLp_smul, norm_smul, Real.norm_eq_abs] at hb
  exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr ((toLp_eq_zero 2).not.mpr hv))

theorem center_zero_sum (A : Mat n) (k : ℕ) (v : Fin n → ℝ)
    (hv : ∑ i, v i = 0) : center k A *ᵥ v = A *ᵥ v := by
  rw [center, sub_mulVec]
  ext i
  simp only [Pi.sub_apply, sub_eq_self]
  change ∑ j, ((k : ℝ) / n) * v j = 0
  rw [← mul_sum, hv, mul_zero]

/-- At least one column of the orthogonal eigenvector matrix has nonzero sum. -/
theorem exists_column {A : Mat n} (hA : A.IsHermitian) (hn : 0 < n) :
    ∃ j, ∑ i, hA.eigenvectorBasis j i ≠ 0 := by
  by_contra! h
  let U : Mat n := hA.eigenvectorUnitary
  have hv : star U *ᵥ 1 = 0 := by
    ext j
    change ∑ i, star U j i * (1 : ℝ) = 0
    simpa only [Matrix.star_apply, star_trivial, mul_one, U,
      Matrix.IsHermitian.eigenvectorUnitary_apply] using h j
  have hc := congrArg (fun v => U *ᵥ v) hv
  change U *ᵥ star U *ᵥ 1 = U *ᵥ 0 at hc
  rw [mulVec_mulVec, show U * star U = 1 from hA.eigenvectorUnitary.property.2,
    one_mulVec, mulVec_zero] at hc
  exact one_ne_zero (α := ℝ) (congrFun hc ⟨0,hn⟩)

/-- A nonzero-sum eigenvector of the adjacency matrix must have eigenvalue k. -/
theorem degree_eig (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : G.IsRegularOfDegree k) {t : ℝ} (x : Fin n → ℝ)
    (he : G.adjMatrix ℝ *ᵥ x = t • x) (hx : ∑ i, x i ≠ 0) : t = k := by
  have hd (i : Fin n) : G.degree i = k := hr i
  have hcol : (1 : Fin n → ℝ) ᵥ* G.adjMatrix ℝ = fun _ => (k : ℝ) := by
    ext i
    simp [hd]
  have h := Matrix.dotProduct_mulVec (1 : Fin n → ℝ) (G.adjMatrix ℝ) x
  rw [he, hcol] at h
  simp only [dotProduct, Pi.one_apply, Pi.smul_apply, smul_eq_mul, one_mul, ← mul_sum] at h
  exact mul_right_cancel₀ hx h

/-- Even if k has multiplicity greater than one, we can remove one copy.
Subtract a multiple of column j, obtaining a nonzero zero-sum eigenvector. -/
theorem remove_constant_direction (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : G.IsRegularOfDegree k) (hn : 0 < n) :
    ∃ j, (G.isHermitian_adjMatrix ℝ).eigenvalues j = k ∧
      ∀ i, i ≠ j → |(G.isHermitian_adjMatrix ℝ).eigenvalues i| ≤ lambdaStar G k := by
  let H := G.isHermitian_adjMatrix ℝ
  let V : Fin n → Fin n → ℝ := fun i => (H.eigenvectorBasis i).ofLp
  let s (i : Fin n) := ∑ a, V i a
  obtain ⟨j, hj⟩ := exists_column H hn
  change s j ≠ 0 at hj
  have hdeg (i : Fin n) (hi : s i ≠ 0) : H.eigenvalues i = k :=
    degree_eig G hr (V i) (H.mulVec_eigenvectorBasis i) hi
  refine ⟨j, hdeg j hj, ?_⟩
  intro i hij
  let c := s i / s j
  let w := V i - c • V j
  have hw : ∑ a, w a = 0 := by
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum]
    exact sub_eq_zero.mpr (div_mul_cancel₀ (s i) hj).symm
  have hnz : w ≠ 0 := by
    intro hz
    have heq : V i = c • V j := sub_eq_zero.mp hz
    have heq' := congrArg (fun v => star (H.eigenvectorUnitary : Mat n) *ᵥ v) heq
    simp only [V, mulVec_smul, H.star_eigenvectorUnitary_mulVec] at heq'
    have hc := congrFun heq' i
    simp [Pi.single_eq_of_ne hij] at hc
  apply eig_norm_bound (A := center k (G.adjMatrix ℝ)) hnz
  rw [center_zero_sum _ _ _ hw]
  change G.adjMatrix ℝ *ᵥ (V i - c • V j) = H.eigenvalues i • (V i - c • V j)
  have he (a : Fin n) : G.adjMatrix ℝ *ᵥ V a = H.eigenvalues a • V a :=
    H.mulVec_eigenvectorBasis a
  rw [mulVec_sub, mulVec_smul, he, he, smul_sub]
  by_cases hi : s i = 0
  · simp [c, hi]
  · rw [hdeg i hi, hdeg j hj, smul_comm c]

/-- §§1 and 4. The spectral lower bound and both energy inequalities. -/
theorem regular_bounds (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : G.IsRegularOfDegree k) (hn : 0 < n) {L : ℝ} (hL : lambdaStar G k ≤ L) :
    (k : ℝ) * ((n : ℝ) - k) ≤ L * (energy G - k) ∧
    (energy G - k)^2 ≤ ((n : ℝ)-1) * ((k : ℝ) * ((n : ℝ)-k)) ∧
    (k : ℝ) * ((n : ℝ)-k) ≤ ((n : ℝ)-1) * L^2 := by
  obtain ⟨j,hj,hb⟩ := remove_constant_direction G hr hn
  exact bounds_of_spectrum _ j hj
    ((trace_square_spectral (G.isHermitian_adjMatrix ℝ)).symm.trans (adj_trace_square G hr))
    (fun i hi => (hb i hi).trans hL)

theorem trace_lower_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : G.IsRegularOfDegree k) (hn : 1 < n) :
    √((k : ℝ) * ((n : ℝ)-k) / ((n : ℝ)-1)) ≤ lambdaStar G k := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have ht := (regular_bounds G hr (by omega) le_rfl).2.2
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _,
    (div_le_iff₀ (sub_pos.mpr hn')).mpr (by rwa [mul_comm (lambdaStar G k ^ 2)])⟩

end FlatSpectrum
