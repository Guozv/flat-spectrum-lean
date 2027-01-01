module

public import FlatSpectrum.Graph

/-!
# Rounding a fractional graph under an edge budget

The finite deletion step in the alternative energy proof. We round each
unordered pair by the same threshold, remove loops, and keep an arbitrary
subset of the permitted size. The cost is in ordered adjacency entries, so
every deleted edge contributes exactly two units. No regularity is used.
-/

@[expose] public section

namespace FlatSpectrum

open scoped Classical
open Matrix Finset SimpleGraph
noncomputable section

variable {n : ℕ}

/-- Round half up off the diagonal. No choice of the orientation of an edge
affects the result because the input matrix is symmetric. -/
def thresholdGraph (B : Mat n) (hs : B.IsSymm) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ 1 / 2 ≤ B i j
  symm := ⟨fun i j hij => ⟨hij.1.symm, (hs.apply i j).symm ▸ hij.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem threshold_entry (B : Mat n) (hs : B.IsSymm)
    (hb : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) (i j : Fin n) :
    |(thresholdGraph B hs).adjMatrix ℝ i j - B i j| ≤
      2 * (B i j * (1 - B i j)) + if i = j then 1 else 0 := by
  obtain ⟨h0, h1⟩ := hb i j
  rw [adjMatrix_apply]
  by_cases hij : i = j
  · subst j
    simp only [SimpleGraph.irrefl, ite_false, ite_true, zero_sub, abs_neg, abs_of_nonneg h0]
    nlinarith
  · rw [ite_eq_right hij]
    by_cases ha : (1 : ℝ) / 2 ≤ B i j
    · rw [ite_eq_left (show (thresholdGraph B hs).Adj i j from ⟨hij, ha⟩),
        abs_of_nonneg (sub_nonneg.mpr h1)]
      nlinarith
    · rw [ite_eq_right (show ¬(thresholdGraph B hs).Adj i j from fun e => ha e.2),
        zero_sub, abs_neg, abs_of_nonneg h0]
      nlinarith

/-- Total threshold error, including a unit allowance at each diagonal entry. -/
theorem threshold_cost (B : Mat n) (hs : B.IsSymm)
    (hb : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) :
    (∑ i, ∑ j, |(thresholdGraph B hs).adjMatrix ℝ i j - B i j|) ≤
      2 * (∑ i, ∑ j, B i j * (1 - B i j)) + (n : ℝ) := by
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => threshold_entry B hs hb i j).trans_eq ?_
  simp [sum_add_distrib, ← mul_sum]

/-- For a real adjacency matrix its entry sum counts each edge twice. -/
theorem adjacency_mass (G : SimpleGraph (Fin n)) :
    (∑ i, ∑ j, G.adjMatrix ℝ i j) = 2 * (G.edgeFinset.card : ℝ) := by
  have row (i : Fin n) : (∑ j, G.adjMatrix ℝ i j) = (G.degree i : ℝ) := by
    have h := adjMatrix_mulVec_const_apply (G := G) (a := (1 : ℝ)) (v := i)
    change (∑ j, G.adjMatrix ℝ i j * 1) = (G.degree i : ℝ) * 1 at h
    simpa using h
  simp_rw [row]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Keep exactly m edges, preserving the vertex set. -/
theorem spanning_trim (G : SimpleGraph (Fin n)) (m : ℕ) (hm : m ≤ G.edgeFinset.card) :
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ H.edgeFinset.card = m := by
  obtain ⟨s, hs, hc⟩ := exists_subset_card_eq hm
  have hsub : (s : Set (Sym2 (Fin n))) ⊆ G.edgeSet := by
    rw [← G.coe_edgeFinset]
    exact coe_subset.mpr hs
  obtain ⟨H, he⟩ : ∃ H : SimpleGraph (Fin n), H.edgeSet = (s : Set (Sym2 (Fin n))) :=
    ⟨fromEdgeSet ↑s, (edgeSet_eq_iff _ _).mpr ⟨rfl, G.disjoint_edgeSet_diagSet.mono_left hsub⟩⟩
  have hef : H.edgeFinset = s := by
    apply Finset.coe_injective
    rw [H.coe_edgeFinset, he]
  exact ⟨H, edgeFinset_subset_edgeFinset.mp (by rw [hef]; exact hs), by rw [hef, hc]⟩


theorem adjacency_mass_gap (G : SimpleGraph (Fin n)) (B : Mat n) :
    2 * (G.edgeFinset.card : ℝ) - (∑ i, ∑ j, B i j) ≤
      ∑ i, ∑ j, |G.adjMatrix ℝ i j - B i j| := by
  rw [← adjacency_mass G, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_sub_distrib]
  exact sum_le_sum fun j _ => le_abs_self _

/-- The ℓ¹ change in the adjacency matrix of a spanning subgraph is exact. -/
theorem deletion_cost (G H : SimpleGraph (Fin n)) (sub : H ≤ G) :
    (∑ i, ∑ j, |H.adjMatrix ℝ i j - G.adjMatrix ℝ i j|) =
      2 * (G.edgeFinset.card : ℝ) - 2 * (H.edgeFinset.card : ℝ) := by
  rw [← adjacency_mass G, ← adjacency_mass H, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [abs_sub_comm]
  apply abs_of_nonneg
  rw [adjMatrix_apply, adjMatrix_apply]
  by_cases h : H.Adj i j
  · simp [h, sub h]
  · simp [h]
    split <;> norm_num

theorem trim_triangle (B : Mat n) (G H : SimpleGraph (Fin n)) (sub : H ≤ G) :
    (∑ i, ∑ j, |H.adjMatrix ℝ i j - B i j|) ≤
      (2 * (G.edgeFinset.card : ℝ) - 2 * (H.edgeFinset.card : ℝ)) +
      (∑ i, ∑ j, |G.adjMatrix ℝ i j - B i j|) := by
  rw [← deletion_cost G H sub, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub_le _ _ _

/-- Threshold a symmetric fractional matrix and remove any excess edges.
There is no lower bound on the order and no division by the density. -/
theorem trim_to_budget (B : Mat n) (ρ : ℝ) (hs : B.IsSymm)
    (hb : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) (hρ : 0 ≤ ρ) :
    ∃ G : SimpleGraph (Fin n), (G.edgeFinset.card : ℝ) ≤ ρ * (n : ℝ)^2 / 2 ∧
      (∑ i, ∑ j, |G.adjMatrix ℝ i j - B i j|) ≤
        4 * (∑ i, ∑ j, B i j * (1 - B i j)) + 2 * (n : ℝ) +
        |(∑ i, ∑ j, B i j) - ρ * (n : ℝ)^2| + 2 := by
  obtain ⟨G, hg⟩ : ∃ G : SimpleGraph (Fin n),
      (∑ i, ∑ j, |G.adjMatrix ℝ i j - B i j|) ≤
        2 * (∑ i, ∑ j, B i j * (1 - B i j)) + (n : ℝ) :=
    ⟨thresholdGraph B hs, threshold_cost B hs hb⟩
  let cap := ρ * (n : ℝ)^2 / 2
  have hc : 0 ≤ cap := div_nonneg (mul_nonneg hρ (sq_nonneg _)) (by norm_num)
  by_cases ok : (G.edgeFinset.card : ℝ) ≤ cap
  · refine ⟨G, ok, ?_⟩
    have nonneg : 0 ≤ (∑ i, ∑ j, |G.adjMatrix ℝ i j - B i j|) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    linarith [abs_nonneg ((∑ i, ∑ j, B i j) - ρ * (n : ℝ)^2)]
  · have hex : ⌊cap⌋₊ < G.edgeFinset.card := (Nat.floor_lt hc).mpr (lt_of_not_ge ok)
    obtain ⟨H, sub, he⟩ := spanning_trim G _ hex.le
    refine ⟨H, by rw [he]; exact Nat.floor_le hc, ?_⟩
    apply (trim_triangle B G H sub).trans
    rw [he]
    have floor_err : ρ * (n : ℝ)^2 / 2 < (⌊cap⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one cap
    linarith [adjacency_mass_gap G B, le_abs_self ((∑ i, ∑ j, B i j) - ρ * (n : ℝ)^2)]

end
end FlatSpectrum
