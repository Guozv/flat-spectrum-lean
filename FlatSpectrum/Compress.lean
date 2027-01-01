module

public import FlatSpectrum.Regular

/-!
# Compression to a prescribed order

Restricting the same rows and columns is a contraction for the Euclidean
operator norm. No symmetry, regularity or eigenvalue hypotheses are needed.
Scalar entrywise bounds separately control the lost mass and variance.
-/

@[expose] public section
noncomputable section

open Matrix Finset WithLp
namespace FlatSpectrum

variable {n q : ℕ}

/-- The leading principal block, indexed by the first n vertices. -/
def restrictMat (hn : n ≤ q) (B : Mat q) : Mat n :=
  B.submatrix (Fin.castLE hn) (Fin.castLE hn)

theorem restrictMat_apply (hn : n ≤ q) (B : Mat q) (i j : Fin n) :
    restrictMat hn B i j = B (Fin.castLE hn i) (Fin.castLE hn j) := rfl

theorem restrictMat_unit (hn : n ≤ q) (B : Mat q) (hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) :
    ∀ i j, 0 ≤ restrictMat hn B i j ∧ restrictMat hn B i j ≤ 1 :=
  fun i j => hB (Fin.castLE hn i) (Fin.castLE hn j)

private theorem sum_prefix_le (hn : n ≤ q) (f : Fin q → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, f (Fin.castLE hn i) ≤ ∑ i, f i := by
  rw [← Finset.sum_image (Fin.castLE_injective hn).injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)

theorem restrictMat_sum_le (hn : n ≤ q) (B : Mat q) (hB : ∀ i j, 0 ≤ B i j) :
    (∑ i, ∑ j, restrictMat hn B i j) ≤ ∑ i, ∑ j, B i j := by
  refine le_trans ?_ (sum_prefix_le hn (fun i => ∑ j, B i j)
    fun i => sum_nonneg fun j _ => hB i j)
  exact sum_le_sum fun i _ => sum_prefix_le hn _ (hB (Fin.castLE hn i))

/-- Apply monotonicity to the complementary weights, counted entry by entry. -/
theorem restrictMat_loss (hn : n ≤ q) (B : Mat q) (hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) :
    (∑ i, ∑ j, B i j) - (∑ i, ∑ j, restrictMat hn B i j) ≤ (q : ℝ)^2 - (n : ℝ)^2 := by
  have h := restrictMat_sum_le hn (Matrix.of fun i j => 1 - B i j)
    (fun i j => sub_nonneg.mpr (hB i j).2)
  simp only [restrictMat_apply, Matrix.of_apply, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h ⊢
  linarith only [h]

/-- The total Bernoulli variance can only decrease under restriction. -/
theorem restrictMat_variance (hn : n ≤ q) (B : Mat q) (hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) :
    (∑ i, ∑ j, restrictMat hn B i j * (1 - restrictMat hn B i j)) ≤
    ∑ i, ∑ j, B i j * (1 - B i j) :=
  restrictMat_sum_le hn (Matrix.of fun i j => B i j * (1 - B i j))
    (fun i j => mul_nonneg (hB i j).1 (sub_nonneg.mpr (hB i j).2))

private def pad (hn : n ≤ q) (x : Fin n → ℝ) : Fin q → ℝ :=
  Function.extend (Fin.castLE hn) x 0

private theorem pad_cast (hn : n ≤ q) (x : Fin n → ℝ) (i : Fin n) :
    pad hn x (Fin.castLE hn i) = x i :=
  (Fin.castLE_injective hn).extend_apply x 0 i

private theorem pad_outside (hn : n ≤ q) (x : Fin n → ℝ) (i : Fin q)
    (hi : i ∉ Set.range (Fin.castLE hn)) : pad hn x i = 0 :=
  Function.extend_apply' (f := Fin.castLE hn) x (0 : Fin q → ℝ) i hi

private theorem pad_norm (hn : n ≤ q) (x : Fin n → ℝ) :
    Repair.euclidean (pad hn x) = Repair.euclidean x := by
  unfold Repair.euclidean
  congr 1
  symm
  exact Fintype.sum_of_injective _ (Fin.castLE_injective hn) _ _
    (fun i hi => by simp [pad_outside hn x i hi])
    (fun i => by rw [pad_cast])

private theorem pad_action (hn : n ≤ q) (B : Mat q) (x : Fin n → ℝ) (i : Fin n) :
    (restrictMat hn B *ᵥ x) i = (B *ᵥ pad hn x) (Fin.castLE hn i) := by
  unfold Matrix.mulVec dotProduct
  exact Fintype.sum_of_injective _ (Fin.castLE_injective hn) _ _
    (fun j hj => by simp [pad_outside hn x j hj])
    (fun j => by simp only [pad_cast, restrictMat_apply])

/-- Compressing a matrix to its leading principal block costs no operator norm. -/
theorem restrictMat_norm (hn : n ≤ q) (B : Mat q) :
    spectralNorm (restrictMat hn B) ≤ spectralNorm B := by
  have hB : 0 ≤ spectralNorm B := norm_nonneg _
  refine (Repair.opNorm_bounds _ hB ?_).2
  intro x
  have h := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)).le_opNorm
    (toLp 2 (pad hn x))
  change ‖toLp 2 (B *ᵥ pad hn x)‖ ≤ spectralNorm B * ‖toLp 2 (pad hn x)‖ at h
  rw [← Repair.euclidean_eq, ← Repair.euclidean_eq, ofLp_toLp, ofLp_toLp, pad_norm] at h
  refine le_trans ?_ h
  apply Real.sqrt_le_sqrt
  simp only [pad_action]
  exact sum_prefix_le hn (fun i => ((B *ᵥ pad hn x) i)^2) (fun _ => sq_nonneg _)

theorem restrictMat_centered_norm (hn : n ≤ q) (B : Mat q) (ρ : ℝ) :
    spectralNorm (restrictMat hn B - Matrix.of (fun _ _ => ρ)) ≤
    spectralNorm (B - Matrix.of (fun _ _ => ρ)) :=
  by
    have he : restrictMat hn B - Matrix.of (fun _ _ => ρ) =
        restrictMat hn (B - Matrix.of (fun _ _ => ρ)) := by
      ext i j
      simp only [restrictMat_apply, Matrix.sub_apply, Matrix.of_apply]
    rw [he]
    exact restrictMat_norm hn _

/-- Uniform loss for any single row with entries in the unit interval. -/
theorem prefix_mass_loss (hn : n ≤ q) (f : Fin q → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    0 ≤ (∑ j, f j) - (∑ j, f (Fin.castLE hn j)) ∧
      (∑ j, f j) - (∑ j, f (Fin.castLE hn j)) ≤ (q : ℝ) - n := by
  refine ⟨sub_nonneg.mpr (sum_prefix_le hn f fun j => (hf j).1), ?_⟩
  have h := sum_prefix_le hn (fun j => 1 - f j) (fun j => sub_nonneg.mpr (hf j).2)
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  linarith only [h]

private theorem prefix_deviation (hn : n ≤ q) (f : Fin q → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (hs : ∑ j, f j = ρ * q) :
    |(∑ j, f (Fin.castLE hn j)) - ρ * n| ≤ (q : ℝ) - n := by
  obtain ⟨hl, hu⟩ := prefix_mass_loss hn f hf
  have hqn := sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hn)
  apply abs_le.mpr
  constructor
  · linarith only [hu, hs, mul_nonneg hρ.1 hqn]
  · linarith only [hl, hs, mul_le_of_le_one_left hqn hρ.2]

/-- Uniform bounds on the deviations of every retained row and column sum. -/
theorem restrictMat_deviations (hn : n ≤ q) (B : Mat q)
    (hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hr : ∀ i, ∑ j, B i j = ρ * q) (hc : ∀ j, ∑ i, B i j = ρ * q) :
    (∀ i, |(∑ j, restrictMat hn B i j) - ρ * n| ≤ (q : ℝ) - n) ∧
    (∀ j, |(∑ i, restrictMat hn B i j) - ρ * n| ≤ (q : ℝ) - n) :=
  ⟨fun i => prefix_deviation hn _ (hB (Fin.castLE hn i)) hρ (hr _),
   fun j => prefix_deviation hn (fun i => B i (Fin.castLE hn j))
     (fun i => hB i _) hρ (hc _)⟩

/-- The row and column variance bounds survive compression with no extra term. -/
theorem restrictMat_variance_bounds (hn : n ≤ q) (B : Mat q)
    (hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) {R : ℝ}
    (hr : ∀ i, ∑ j, B i j * (1 - B i j) ≤ R)
    (hc : ∀ j, ∑ i, B i j * (1 - B i j) ≤ R) :
    (∀ i, ∑ j, restrictMat hn B i j * (1 - restrictMat hn B i j) ≤ R) ∧
    (∀ j, ∑ i, restrictMat hn B i j * (1 - restrictMat hn B i j) ≤ R) := by
  have hv (i j) : 0 ≤ B i j * (1 - B i j) := mul_nonneg (hB i j).1 (sub_nonneg.mpr (hB i j).2)
  exact ⟨fun i => (sum_prefix_le hn _ (hv (Fin.castLE hn i))).trans (hr _),
    fun j => (sum_prefix_le hn (fun i => B i (Fin.castLE hn j) * (1 - B i (Fin.castLE hn j)))
      (fun i => hv i _)).trans (hc _)⟩

end FlatSpectrum
