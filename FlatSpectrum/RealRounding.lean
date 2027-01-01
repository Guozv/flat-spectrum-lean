module

public import FlatSpectrum.Discrepancy
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Filter.Finite

/-!
# Discrepancy rounding on the real unit cube

Dyadic truncations converge coordinatewise. A single binary output occurs
frequently enough to pass all row bounds to the limit, even for infinitely many
rows. At zero potential the input itself is binary.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace FlatSpectrum.Discrepancy

variable {I R : Type*} {x : I → ℝ}

private def truncation (x : I → ℝ) (k : ℕ) (i : I) : ℝ :=
  (⌊x i * 2^k⌋₊ : ℝ) / 2^k

private theorem truncation_dyadic (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (k : ℕ) :
    Dyadic k (truncation x k) := by
  intro i
  have hp : (0 : ℝ) < 2^k := by positivity
  have hle : (⌊x i * 2^k⌋₊ : ℝ) ≤ (2 : ℝ)^k :=
    (Nat.floor_le (mul_nonneg (hx i).1 hp.le)).trans (mul_le_of_le_one_left hp.le (hx i).2)
  refine ⟨(⌊x i * 2^k⌋₊ : ℕ), by positivity, ?_, ?_⟩
  · exact_mod_cast hle
  · rw [truncation, mul_div_cancel₀ _ hp.ne', Int.cast_natCast]

private theorem tendsto_truncation (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (i : I) :
    Tendsto (fun k => truncation x k i) atTop (𝓝 (x i)) :=
  (tendsto_nat_floor_mul_div_atTop (hx i).1).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))

variable [Fintype I]

private theorem binary_of_zero (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hv : potential x = 0) :
    ∀ i, x i = 0 ∨ x i = 1 := by
  have hg (i : I) : 0 ≤ gap (x i) := le_min (hx i).1 (sub_nonneg.mpr (hx i).2)
  intro i
  have he := (sum_eq_zero_iff_of_nonneg (fun j _ => hg j)).mp hv i (mem_univ i)
  unfold gap at he
  rcases le_total (x i) (1 - x i) with h | h
  · exact .inl ((min_eq_left h).symm.trans he)
  · rw [min_eq_right h] at he
    exact .inr (sub_eq_zero.mp he).symm

/-- The dyadic estimate extends to real inputs with the same signing hypothesis
and the same constant. The number of rows need not be finite. -/
theorem discrepancy_real [DecidableEq I] {M : R → I → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) {m C : ℝ} (hC : 0 ≤ C)
    (hm : (Fintype.card I : ℝ) ≤ m)
    (hs : Signing M (fun h => C * Real.sqrt ((h : ℝ) * Real.log (16 * m / h)))) :
    ∃ y : I → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧
      ∀ r, |row M r y - row M r x| ≤
        3 * (C * Real.sqrt (potential x * Real.log (16 * m / potential x))) := by
  by_cases hv : potential x = 0
  · exact ⟨x, binary_of_zero hx hv, fun r => by simp [hv]⟩
  have hpos : 0 < potential x := lt_of_le_of_ne
    (sum_nonneg fun i _ => le_min (hx i).1 (sub_nonneg.mpr (hx i).2)) (Ne.symm hv)
  have hmpos : 0 < m := by
    apply hpos.trans_le
    apply le_trans (sum_le_sum (s := univ) fun i _ =>
      (show gap (x i) ≤ 1 from (min_le_left _ _).trans (hx i).2))
    simpa using hm
  let bound (v : ℝ) := 3 * (C * Real.sqrt (v * Real.log (16 * m / v)))
  have ht : Tendsto (fun k => potential (truncation x k)) atTop (𝓝 (potential x)) := by
    unfold potential gap
    exact tendsto_finsetSum _ fun i _ =>
      (tendsto_truncation hx i).min (tendsto_const_nhds.sub (tendsto_truncation hx i))
  have hb : Tendsto (fun k => bound (potential (truncation x k))) atTop
      (𝓝 (bound (potential x))) := by
    have hl := ((tendsto_const_nhds (x := 16 * m)).div ht hv).log (by positivity)
    exact ((ht.mul hl).sqrt.const_mul C).const_mul 3
  have hfin : {y : I → ℝ | ∀ i, y i = 0 ∨ y i = 1}.Finite := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
      (Set.Finite.pi' fun _ : I => (Set.finite_singleton (1 : ℝ)).insert 0)
  have hf : ∃ᶠ k in atTop, ∃ y ∈ {y : I → ℝ | ∀ i, y i = 0 ∨ y i = 1},
      ∀ r, |row M r y - row M r (truncation x k)| ≤ bound (potential (truncation x k)) :=
    Frequently.of_forall fun k => discrepancy_dyadic (truncation_dyadic hx k) hC hm hs
  obtain ⟨y, hy, he⟩ := hfin.frequently_exists.mp hf
  refine ⟨y, hy, fun r => ?_⟩
  have hr : Tendsto (fun k => row M r (truncation x k)) atTop (𝓝 (row M r x)) := by
    unfold row
    exact tendsto_finsetSum _ fun i _ => (tendsto_truncation hx i).const_mul (M r i)
  exact le_of_tendsto_of_tendsto_of_frequently
    ((tendsto_const_nhds (x := row M r y)).sub hr).abs hb (he.mono fun _ h => h r)

end FlatSpectrum.Discrepancy
