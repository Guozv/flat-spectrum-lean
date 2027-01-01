module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Dyadic discrepancy rounding and correction of opposite pairs

The signing estimate for every restricted set of columns is an explicit
hypothesis. This file treats the deterministic finite rounding steps in
Section 5. It does not prove the partial coloring theorem.
-/
@[expose] public section
noncomputable section
open Finset

namespace FlatSpectrum.Discrepancy
variable {I R : Type*} [Fintype I]

def gap (t : ℝ) := min t (1 - t)
def potential (x : I → ℝ) := ∑ i, gap (x i)

theorem gap_le_variance {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    gap x ≤ 2 * x * (1 - x) := by
  rcases le_total x (1-x) with h | h
  · exact (min_le_left _ _).trans (by nlinarith [mul_nonneg hx (sub_nonneg.mpr h)])
  · exact (min_le_right _ _).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr h)])

theorem gap_mid (x t : ℝ) : gap (x + t) + gap (x - t) ≤ 2 * gap x := by
  unfold gap
  rw [two_mul]
  rcases le_total x (1-x) with h | h
  · rw [min_eq_left h]
    linarith [min_le_left (x+t) (1-(x+t)), min_le_left (x-t) (1-(x-t))]
  · rw [min_eq_right h]
    linarith [min_le_right (x+t) (1-(x+t)), min_le_right (x-t) (1-(x-t))]

theorem reverse_or_keep (x t : I → ℝ) :
    potential (fun i => x i + t i) ≤ potential x ∨
    potential (fun i => x i - t i) ≤ potential x := by
  have hs := sum_le_sum (s := univ) fun i _ => gap_mid (x i) (t i)
  rw [sum_add_distrib, ← mul_sum] at hs
  unfold potential
  by_cases h : ∑ i, gap (x i + t i) ≤ ∑ i, gap (x i)
  · exact .inl h
  · exact .inr (by linarith)

def Dyadic (k : ℕ) (x : I → ℝ) : Prop :=
  ∀ i, ∃ n : ℤ, 0 ≤ n ∧ n ≤ (2 : ℤ)^k ∧ (2 : ℝ)^k * x i = n

def row (M : R → I → ℝ) (r : R) (x : I → ℝ) := ∑ i, M r i * x i

/-- A single bound for all restricted column sets, including the empty set. -/
def Signing [DecidableEq I] (M : R → I → ℝ) (cost : ℕ → ℝ) : Prop :=
  ∀ A : Finset I, ∃ s : I → ℤ,
    (∀ i, if i ∈ A then s i = 1 ∨ s i = -1 else s i = 0) ∧
    ∀ r, |∑ i, M r i * (s i : ℝ)| ≤ cost A.card

private theorem halve {x : ℝ} {n s : ℤ} {k : ℕ}
    (h0 : 0 ≤ n) (h1 : n ≤ (2 : ℤ)^(k+1)) (hx : (2 : ℝ)^(k+1) * x = n)
    (hs : if n % 2 = 1 then s = 1 ∨ s = -1 else s = 0) :
    ∃ m : ℤ, 0 ≤ m ∧ m ≤ (2 : ℤ)^k ∧ (2 : ℝ)^k * (x + s / 2^(k+1)) = m := by
  rw [pow_succ] at h1
  have hm : 0 ≤ (n+s)/2 ∧ (n+s)/2 ≤ (2 : ℤ)^k ∧ (n+s)/2 * 2 = n+s := by
    split at hs <;> omega
  refine ⟨_, hm.1, hm.2.1, ?_⟩
  have he : (((n+s)/2 : ℤ) : ℝ) * 2 = (n : ℝ) + (s : ℝ) := by exact_mod_cast hm.2.2
  rw [pow_succ] at hx ⊢
  field_simp
  nlinarith

variable {x : I → ℝ} {k : ℕ} {M : R → I → ℝ} {cost : ℕ → ℝ}

omit [Fintype I] in
theorem Dyadic.unit (hx : Dyadic k x) (i : I) : 0 ≤ x i ∧ x i ≤ 1 := by
  obtain ⟨n,h0,h1,hn⟩ := hx i
  have hp : (0 : ℝ) < 2^k := by positivity
  constructor
  · rw [← mul_le_mul_iff_right₀ hp, mul_zero, hn]
    exact_mod_cast h0
  · rw [← mul_le_mul_iff_right₀ hp, mul_one, hn]
    exact_mod_cast h1

theorem active_bound (hx : Dyadic (k+1) x) (n : I → ℤ)
    (hn : ∀ i, 0 ≤ n i ∧ n i ≤ (2 : ℤ)^(k+1) ∧ (2 : ℝ)^(k+1) * x i = n i) :
    ((univ.filter (fun i => n i % 2 = 1)).card : ℝ) ≤ 2^(k+1) * potential x := by
  unfold potential
  rw [mul_sum]
  let A := univ.filter (fun i => n i % 2 = 1)
  have hp : (0 : ℝ) < 2^(k+1) := by positivity
  calc
    _ = ∑ _i ∈ A, (1 : ℝ) := by simp [A]
    _ ≤ ∑ i ∈ A, (2 : ℝ)^(k+1) * gap (x i) := by
      apply sum_le_sum
      intro i hi
      have hodd := (mem_filter.mp hi).2
      obtain ⟨h0,h1,he⟩ := hn i
      have hlo : 1 ≤ n i := by omega
      have hhi : n i + 1 ≤ (2 : ℤ)^(k+1) := by rw [pow_succ] at h1 ⊢; omega
      have hl : (1 : ℝ) ≤ n i := by exact_mod_cast hlo
      have hh : (n i : ℝ) + 1 ≤ (2 : ℝ)^(k+1) := by exact_mod_cast hhi
      unfold gap
      rcases le_total (x i) (1 - x i) with h | h
      · rw [min_eq_left h, he]; exact hl
      · rw [min_eq_right h, mul_sub, mul_one, he]; linarith
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ A)
      intro i _ _
      exact mul_nonneg hp.le (le_min (hx.unit i).1 (sub_nonneg.mpr (hx.unit i).2))

variable [DecidableEq I]

/-- The orientation is common to all rows. Reversal does not change any
absolute row discrepancy, and one orientation decreases the potential weakly. -/
theorem dyadic_step (hx : Dyadic (k+1) x) (hs : Signing M cost) :
    ∃ (y : I → ℝ) (h : ℕ), Dyadic k y ∧ potential y ≤ potential x ∧
      h ≤ Fintype.card I ∧ (h : ℝ) ≤ 2^(k+1) * potential x ∧
      ∀ r, |row M r y - row M r x| ≤ cost h / 2^(k+1) := by
  have hcopy := hx
  choose n hn using hcopy
  let A := univ.filter (fun i => n i % 2 = 1)
  obtain ⟨s,hsig,hcost⟩ := hs A
  have hs' (i : I) : if n i % 2 = 1 then s i = 1 ∨ s i = -1 else s i = 0 := by
    simpa [A] using hsig i
  let t (i : I) := (s i : ℝ) / 2^(k+1)
  have herr (r : R) : |row M r t| ≤ cost A.card / 2^(k+1) := by
    unfold row t
    simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2^(k+1))]
    exact div_le_div_of_nonneg_right (hcost r) (by positivity)
  rcases reverse_or_keep x t with h | h
  · refine ⟨_, A.card, ?_, h, card_le_univ A, active_bound hx n hn, ?_⟩
    · intro i
      exact halve (hn i).1 (hn i).2.1 (hn i).2.2 (hs' i)
    · intro r
      simp only [row, mul_add, sum_add_distrib, add_sub_cancel_left]
      exact herr r
  · refine ⟨_, A.card, ?_, h, card_le_univ A, active_bound hx n hn, ?_⟩
    · intro i
      have negs : if n i % 2 = 1 then -s i = 1 ∨ -s i = -1 else -s i = 0 := by
        have h' := hs' i
        split at h' <;> split <;> omega
      simpa only [Int.cast_neg, neg_div, ← sub_eq_add_neg, t] using
        halve (hn i).1 (hn i).2.1 (hn i).2.2 negs
    · intro r
      simp only [row, mul_sub, sum_sub_distrib, sub_sub_cancel_left, abs_neg]
      exact herr r

/-- Iteration down to denominator one. The budget can be any per-level
majorant of the signing cost on the proven range of active set sizes. -/
theorem round_dyadic (hx : Dyadic k x) (hs : Signing M cost) (budget : ℕ → ℝ)
    (hb : ∀ j h : ℕ, h ≤ Fintype.card I → (h : ℝ) ≤ 2^(j+1) * potential x →
      cost h / 2^(j+1) ≤ budget j) :
    ∃ y : I → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧ potential y ≤ potential x ∧
      ∀ r, |row M r y - row M r x| ≤ ∑ j ∈ range k, budget j := by
  induction k generalizing x with
  | zero =>
    refine ⟨x, ?_, le_rfl, fun r => by simp⟩
    intro i
    obtain ⟨n,h0,h1,he⟩ := hx i
    rw [pow_zero] at h1
    rw [pow_zero, one_mul] at he
    rcases (show n = 0 ∨ n = 1 by omega) with h | h <;> simp [he, h]
  | succ k ih =>
    obtain ⟨z,h,hz,hp,hd,hh,he⟩ := dyadic_step hx hs
    have hsub : ∀ j a : ℕ, a ≤ Fintype.card I → (a : ℝ) ≤ 2^(j+1) * potential z →
        cost a / 2^(j+1) ≤ budget j := fun j a ha hv =>
      hb j a ha (hv.trans (mul_le_mul_of_nonneg_left hp (by positivity)))
    obtain ⟨y,hy,hy',herr⟩ := ih hz hsub
    refine ⟨y, hy, hy'.trans hp, fun r => ?_⟩
    rw [sum_range_succ]
    exact (abs_sub_le _ (row M r z) _).trans
      (add_le_add (herr r) ((he r).trans (hb k h hd hh)))

omit [Fintype I] in
private theorem nested_row_cost {S T : Finset I} (hst : S ⊆ T) (v : I → ℝ)
    (hv : ∀ i, |v i| ≤ 1) :
    |(∑ i ∈ T, v i) - ∑ i ∈ S, v i| ≤ (T.card : ℝ) - S.card := by
  rw [← sum_sdiff_eq_sub hst]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := T \ S) fun i _ => hv i).trans
  rw [sum_const, card_sdiff_of_subset hst, nsmul_eq_mul, mul_one,
    Nat.cast_sub (card_le_card hst)]

/-- Each representative indexes a pair {t, -t}. Adding or deleting whole pairs
achieves any admissible even degree. The row cost includes the factor two
from adding both members and is at most the absolute degree correction. -/
theorem adjust_pairs (S : Finset I) {p : ℕ} (hp : p ≤ Fintype.card I)
    (hM : ∀ r i, |M r i| ≤ 1) :
    ∃ T : Finset I, T.card = p ∧ (T ⊆ S ∨ S ⊆ T) ∧
      ∀ r, |2 * (∑ i ∈ T, M r i) - 2 * (∑ i ∈ S, M r i)| ≤
        |2 * (p : ℝ) - 2 * (S.card : ℝ)| := by
  rcases le_total p S.card with h | h
  · obtain ⟨T,ht,htp⟩ := exists_subset_card_eq h
    refine ⟨T, htp, Or.inl ht, fun r => ?_⟩
    have hb := nested_row_cost ht (M r) (hM r)
    rw [htp] at hb
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_sub_comm, abs_sub_comm (p : ℝ)]
    exact mul_le_mul_of_nonneg_left (hb.trans (le_abs_self _)) (abs_nonneg _)
  · obtain ⟨T,ht,_,htp⟩ := exists_subsuperset_card_eq (subset_univ S) h
      (by simpa using hp)
    refine ⟨T, htp, Or.inr ht, fun r => ?_⟩
    have hb := nested_row_cost ht (M r) (hM r)
    rw [htp] at hb
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb.trans (le_abs_self _)) (abs_nonneg _)

/-- The constant row controls the exact extra cost of repairing the degree. -/
theorem adjust_with_constant_row (S : Finset I) (r₀ : R) (h₀ : ∀ i, M r₀ i = 1)
    {p : ℕ} (hp : p ≤ Fintype.card I) (hM : ∀ r i, |M r i| ≤ 1)
    (target : R → ℝ) (ht : target r₀ = 2 * (p : ℝ)) {E : ℝ}
    (he : ∀ r, |2 * (∑ i ∈ S, M r i) - target r| ≤ E) :
    ∃ T : Finset I, T.card = p ∧
      ∀ r, |2 * (∑ i ∈ T, M r i) - target r| ≤ 2 * E := by
  obtain ⟨T,hcard,_,herr⟩ := adjust_pairs S hp hM
  have hcount := he r₀
  simp only [h₀, ht, sum_const, nsmul_eq_mul, mul_one] at hcount
  rw [abs_sub_comm] at hcount
  refine ⟨T,hcard,fun r => ?_⟩
  rw [two_mul E]
  exact (abs_sub_le _ (2 * ∑ i ∈ S, M r i) _).trans
    (add_le_add ((herr r).trans hcount) (he r))


/-- The factor 16 ensures the logarithm exceeds one even at maximal potential. -/
private theorem log_large {v m : ℝ} (hv : 0 < v) (hm : v ≤ m) :
    1 ≤ Real.log (16 * m / v) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  have he : (4 : ℝ) ^ 2 ≤ 16 * m / v := (le_div_iff₀ hv).mpr (by linarith)
  have h' := Real.log_le_log (by norm_num : (0 : ℝ) < (4 : ℝ)^2) he
  rw [Real.log_pow] at h'
  norm_num at h'
  linarith

private theorem log_cost {v m h a : ℝ} (hv : 0 ≤ v) (hm : v ≤ m)
    (hh : 0 ≤ h) (ha : 1 ≤ a) (hact : h ≤ a * v) :
    h * Real.log (16 * m / h) ≤ a * (v * Real.log (16 * m / v)) := by
  rcases hv.eq_or_lt with he | hp
  · subst v
    simp at hact
    rw [le_antisymm hact hh]
    simp
  have hl := log_large hp hm
  rcases hh.eq_or_lt with he | hh'
  · subst h
    rw [zero_mul]
    exact mul_nonneg (by linarith) (mul_nonneg hp.le (by linarith))
  have hm' : 0 < 16 * m := by linarith
  have ht := (le_div_iff₀ hh').mp
    (show Real.log (v/h) + 1 ≤ v/h by linarith [Real.log_le_sub_one_of_pos (div_pos hp hh')])
  have he : Real.log (16 * m / h) = Real.log (16 * m / v) + Real.log (v/h) := by
    rw [Real.log_div hm'.ne' hh'.ne', Real.log_div hm'.ne' hp.ne', Real.log_div hp.ne' hh'.ne']
    ring
  rw [he]
  linarith [mul_nonneg (sub_nonneg.mpr hact) (sub_nonneg.mpr hl),
    mul_nonneg (sub_nonneg.mpr ha) hp.le]

private theorem layer_cost {v m h C : ℝ} (hv : 0 ≤ v) (hm : v ≤ m)
    (hh : 0 ≤ h) (hc : 0 ≤ C) (j : ℕ) (hact : h ≤ 2^j * v) :
    C * Real.sqrt (h * Real.log (16 * m / h)) / 2^j ≤
      C * Real.sqrt (v * Real.log (16 * m / v)) * (3/4)^j := by
  let a := (2 : ℝ)^j
  let r := (3/4 : ℝ)^j
  let b := v * Real.log (16 * m / v)
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have ha' : 0 < a := by linarith
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : 1 ≤ a * r^2 := by
    unfold a r
    rw [← pow_mul, mul_comm j 2, pow_mul, ← mul_pow]
    exact one_le_pow₀ (by norm_num)
  have hsq : Real.sqrt (h * Real.log (16*m/h)) ≤ Real.sqrt b * r * a := by
    apply (Real.sqrt_le_left (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hr) ha'.le)).mpr
    apply (log_cost hv hm hh ha hact).trans
    calc
      a * b ≤ a * (Real.sqrt b)^2 := mul_le_mul_of_nonneg_left ((Real.sqrt_le_left (Real.sqrt_nonneg b)).mp le_rfl) ha'.le
      _ ≤ (Real.sqrt b * r * a)^2 := by
        have h := mul_le_mul_of_nonneg_left hr' (mul_nonneg ha'.le (sq_nonneg (Real.sqrt b)))
        linarith
  apply (div_le_iff₀ ha').mpr
  exact (mul_le_mul_of_nonneg_left hsq hc).trans (le_of_eq (by unfold b r a; ring))

private theorem geometric_cost (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    ∑ j ∈ range n, a * (3/4 : ℝ)^(j+1) ≤ 3 * a := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    rw [sum_range_succ']
    have he (j : ℕ) : a * (3/4 : ℝ)^(j+1+1) = a * (3/4 : ℝ)^(j+1) * (3/4) := by
      rw [pow_succ _ (j+1), mul_assoc]
    simp_rw [he]
    rw [← sum_mul]
    linarith

/-- The finite dyadic version of the discrepancy bound, with explicit constant
three times the signing constant. The formula also covers zero potential. -/
theorem discrepancy_dyadic (hx : Dyadic k x) {m C : ℝ} (hC : 0 ≤ C)
    (hm : (Fintype.card I : ℝ) ≤ m)
    (hs : Signing M (fun h => C * Real.sqrt ((h : ℝ) * Real.log (16 * m / h)))) :
    ∃ y : I → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧
      ∀ r, |row M r y - row M r x| ≤
        3 * (C * Real.sqrt (potential x * Real.log (16 * m / potential x))) := by
  have hv : 0 ≤ potential x := sum_nonneg fun i _ =>
    le_min (hx.unit i).1 (sub_nonneg.mpr (hx.unit i).2)
  have hvm : potential x ≤ m := by
    apply le_trans (sum_le_sum (s := univ) fun i _ =>
      (show gap (x i) ≤ 1 from (min_le_left _ _).trans (hx.unit i).2))
    simpa using hm
  let a := C * Real.sqrt (potential x * Real.log (16 * m / potential x))
  obtain ⟨y,hy,_,he⟩ := round_dyadic hx hs (fun j => a * (3/4)^(j+1))
    (fun j h _ hact => layer_cost hv hvm (Nat.cast_nonneg h) hC (j+1) hact)
  exact ⟨y,hy,fun r => (he r).trans (geometric_cost a (mul_nonneg hC (Real.sqrt_nonneg _)) k)⟩

end FlatSpectrum.Discrepancy
