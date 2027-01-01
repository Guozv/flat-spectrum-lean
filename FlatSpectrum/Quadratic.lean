module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring

/-!
# Quadratic-character correlations

In odd characteristic the translates of the quadratic character have Gram
matrix qI − J. Indexing entries by i + j makes the resulting matrix symmetric
for every odd prime, without any congruence requirement modulo four.
-/

@[expose] public section

namespace FlatSpectrum

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The point t = −j maps to 1 under the permutation extending the ratio.
It is the sole correction term in the character sum. -/
theorem quadratic_cross (hF : ringChar F ≠ 2) (i j : F) (hij : i ≠ j) :
    ∑ t, quadraticChar F (i + t) * quadraticChar F (j + t) = -1 := by
  let e := (((Equiv.addLeft j).trans (Equiv.inv F)).trans
    (Equiv.mulLeft₀ (i - j) (sub_ne_zero.mpr hij))).trans (Equiv.addLeft 1)
  have step (t : F) : quadraticChar F (e t) =
      quadraticChar F (i + t) * quadraticChar F (j + t) + if -j = t then 1 else 0 := by
    change quadraticChar F (1 + (i - j) * (j + t)⁻¹) = _
    by_cases h : -j = t
    · subst t
      simp
    · have hn : j + t ≠ 0 := mt add_eq_zero_iff_neg_eq.mp h
      have he : (1 + (i - j) * (j + t)⁻¹) * (j + t) = i + t := by
        rw [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hn, mul_one]
        ring
      rw [ite_eq_right h, add_zero, ← he, map_mul, mul_assoc, ← sq,
        quadraticChar_sq_one hn, mul_one]
  have total := (e.sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hF)
  simp_rw [step] at total
  rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ _)] at total
  exact eq_neg_of_add_eq_zero_left total

theorem quadratic_diagonal (i : F) :
    ∑ t, quadraticChar F (i + t) * quadraticChar F (i + t) =
      (Fintype.card F : ℤ) - 1 := by
  have step (t : F) : quadraticChar F (i + t) * quadraticChar F (i + t) =
      1 - (if -i = t then 1 else 0) := by
    by_cases h : -i = t
    · subst t
      simp
    · rw [ite_eq_right h, sub_zero, ← sq]
      exact quadraticChar_sq_one (mt add_eq_zero_iff_neg_eq.mp h)
  simp_rw [step]
  simp [sum_sub_distrib]

/-- An explicit real sequence at every prime order greater than two. -/
theorem quadratic_sequence (q : ℕ) [Fact q.Prime] (hq : 2 < q) :
    ∃ χ : ZMod q → ℝ, χ 0 = 0 ∧ (∀ x, x ≠ 0 → χ x = 1 ∨ χ x = -1) ∧
      (∑ x, χ x) = 0 ∧ ∀ i j : ZMod q,
        (∑ t, χ (i+t) * χ (j+t)) = if i = j then (q : ℝ) - 1 else -1 := by
  have hF : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hq.ne'
  refine ⟨fun x => (quadraticChar (ZMod q) x : ℝ), ?_, ?_, ?_, ?_⟩
  · simp
  · intro x hx
    rcases quadraticChar_dichotomy hx with h | h
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp [h])
  · rw [← Int.cast_sum, quadraticChar_sum_zero hF, Int.cast_zero]
  · intro i j
    simp only [← Int.cast_mul, ← Int.cast_sum]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, quadratic_diagonal, ZMod.card]
      push_cast
      rfl
    · rw [ite_eq_right h, quadratic_cross hF i j h, Int.cast_neg, Int.cast_one]

end FlatSpectrum
