module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Real.Sqrt

/-! The trace and energy inequalities in §§2 and 8. The spectral inputs of
`bounds_of_spectrum` will all be discharged for actual graphs in Graph.lean. -/
@[expose] public section
noncomputable section
open Finset Matrix
namespace FlatSpectrum

variable {n k : ℕ}

/-- A regular simple graph uses exactly nk/2 edges, including at k = 0. -/
theorem edge_identity (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : G.IsRegularOfDegree k) : 2 * G.edgeFinset.card = n * k := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  have hd (i : Fin n) : G.degree i = k := h i
  simp [hd]

theorem edge_budget (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : G.IsRegularOfDegree k) {ρ : ℝ} (hdeg : (k : ℝ) ≤ ρ * n) :
    (G.edgeFinset.card : ℝ) ≤ ρ * (n : ℝ)^2 / 2 := by
  have hs : 2 * (G.edgeFinset.card : ℝ) = (n : ℝ) * k := by
    exact_mod_cast edge_identity G h
  nlinarith [mul_le_mul_of_nonneg_left hdeg (Nat.cast_nonneg (α := ℝ) n)]

theorem adj_trace_square (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : G.IsRegularOfDegree k) :
    ((G.adjMatrix ℝ)^2).trace = (n : ℝ) * k := by
  simp only [sq, Matrix.trace, Matrix.diag_apply, G.adjMatrix_mul_self_apply_self]
  have hd (i : Fin n) : G.degree i = k := h i
  simp [hd]

/-- Removing one copy of the trivial eigenvalue leaves k(n-k) units of squared mass. -/
theorem rest_mass (f : Fin n → ℝ) (j : Fin n)
    (hj : f j = k) (hs : ∑ i, f i ^ 2 = (n : ℝ) * k) :
    ∑ i ∈ univ.erase j, f i ^ 2 = (k : ℝ) * ((n : ℝ) - k) := by
  rw [sum_erase_eq_sub (mem_univ j), hs, hj]
  ring

/-- No division by the norm, so the zero graph and the one-vertex case are harmless. -/
theorem bounds_of_spectrum (f : Fin n → ℝ) (j : Fin n) {L : ℝ}
    (hj : f j = k) (hs : ∑ i, f i ^ 2 = (n : ℝ) * k)
    (hb : ∀ i, i ≠ j → |f i| ≤ L) :
    (k : ℝ) * ((n : ℝ) - k) ≤ L * ((∑ i, |f i|) - k) ∧
    ((∑ i, |f i|) - k)^2 ≤ ((n : ℝ) - 1) * ((k : ℝ) * ((n : ℝ) - k)) ∧
    (k : ℝ) * ((n : ℝ) - k) ≤ ((n : ℝ) - 1) * L^2 := by
  have hn : 1 ≤ n := Nat.succ_le_iff.mpr (Nat.zero_lt_of_lt j.isLt)
  let s := univ.erase j
  have hc : (s.card : ℝ) = (n : ℝ) - 1 := by
    simp [s, card_erase_of_mem, Nat.cast_sub hn]
  have ht : ∑ i ∈ s, |f i| = (∑ i, |f i|) - k := by
    rw [sum_erase_eq_sub (mem_univ j), hj, abs_of_nonneg (Nat.cast_nonneg k)]
  rw [← rest_mass f j hj hs, ← ht, ← hc]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_sum]
    apply sum_le_sum
    intro i hi
    simpa only [← sq, sq_abs] using
      mul_le_mul_of_nonneg_right (hb i (mem_erase.mp hi).1) (abs_nonneg (f i))
  · simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] using
      sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => |f i|)
  · rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro i hi
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb i (mem_erase.mp hi).1) _

end FlatSpectrum
