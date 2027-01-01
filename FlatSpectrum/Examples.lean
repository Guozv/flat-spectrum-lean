module

public import FlatSpectrum.Graph
public import FlatSpectrum.Recenter

/-! Boundary checks for the exact finite graph inequalities. -/
@[expose] public section
noncomputable section
open SimpleGraph Finset Matrix
namespace FlatSpectrum.Examples

/-- A single vertex has no nonconstant directions. No division by n−1 is used. -/
theorem singleton_test :
    (⊥ : SimpleGraph (Fin 1)).IsRegularOfDegree 0 ∧
    lambdaStar (⊥ : SimpleGraph (Fin 1)) 0 = 0 ∧
    energy (⊥ : SimpleGraph (Fin 1)) = 0 := by
  have hr : (⊥ : SimpleGraph (Fin 1)).IsRegularOfDegree 0 := IsRegularOfDegree.bot
  have hl : lambdaStar (⊥ : SimpleGraph (Fin 1)) 0 = 0 := by
    have hc : center 0 ((⊥ : SimpleGraph (Fin 1)).adjMatrix ℝ) = 0 := by
      ext i j
      simp [center]
    rw [lambdaStar, hc, spectralNorm, map_zero, map_zero, norm_zero]
  refine ⟨hr, hl, ?_⟩
  have h := (regular_bounds _ hr (by decide) hl.le).2.1
  norm_num at h
  nlinarith

/-- Two disjoint edges, connecting 0 to 3 and 1 to 2. -/
def matching : SimpleGraph (Fin 4) where
  Adj i j := i.rev = j
  symm := ⟨by intro i j h; subst j; exact Fin.rev_rev i⟩
  loopless := ⟨by decide⟩

instance : DecidableRel matching.Adj := fun i j => inferInstanceAs (Decidable (i.rev = j))

theorem matching_regular : matching.IsRegularOfDegree 1 := by
  intro i
  have h : matching.neighborFinset i = {i.rev} := by
    ext j
    rw [mem_neighborFinset, mem_singleton]
    exact eq_comm
  rw [← card_neighborFinset_eq_degree, h, card_singleton]

/-- The centered adjacency operator is mean subtraction followed by reversal. -/
theorem matching_action (v : Fin 4 → ℝ) (i : Fin 4) :
    (center 1 (matching.adjMatrix ℝ) *ᵥ v) i =
      (Recenter.P 4 *ᵥ v) (Fin.revPerm i) := by
  rw [Recenter.P_action, center, sub_mulVec, Pi.sub_apply]
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Matrix.of_apply, ite_mul, one_mul,
    zero_mul, Nat.cast_one, ← Finset.mul_sum, Fin.revPerm_apply]
  change (∑ j, if i.rev = j then v j else 0) - _ = _
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  ring

theorem matching_norm_le : lambdaStar matching 1 ≤ 1 := by
  refine (Repair.opNorm_bounds _ zero_le_one ?_).2
  intro v
  rw [one_mul]
  refine le_trans ?_ (Recenter.P_contraction (by decide : 0 < 4) v)
  apply Real.sqrt_le_sqrt
  simp only [matching_action]
  exact (Equiv.sum_comp Fin.revPerm (fun i => ((Recenter.P 4 *ᵥ v) i)^2)).le

/-- The lower trace bound is attained even with a repeated degree eigenvalue. -/
theorem matching_test : lambdaStar matching 1 = 1 ∧ energy matching = 4 := by
  have hl := trace_lower_bound matching matching_regular (by decide)
  norm_num at hl
  have hb := regular_bounds matching matching_regular (by decide) matching_norm_le
  norm_num at hb
  exact ⟨le_antisymm matching_norm_le hl, by nlinarith [hb.1, hb.2]⟩

end FlatSpectrum.Examples
