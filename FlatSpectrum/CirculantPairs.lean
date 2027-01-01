module

public import FlatSpectrum.RealRounding
public import FlatSpectrum.Transfer
public import Mathlib.Algebra.CharP.CharAndCard

/-!
# Rounding an even kernel in opposite pairs

We split the nonzero field elements into opposite pairs and include the
constant row among the Fourier constraints. This controls both the initial
rounding and the subsequent correction to any prescribed even degree.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace FlatSpectrum.Circulant
open Transfer Discrepancy

variable {G : Type*} [Field G] [Fintype G]

/-- One element of every nonzero opposite pair, selected by a finite labeling. -/
def reps (G : Type*) [Field G] [Fintype G] : Finset G :=
  univ.filter fun x => Fintype.equivFin G x < Fintype.equivFin G (-x)

private theorem rep_neg {x : G} (hx : x ∈ reps G) : -x ∉ reps G := by
  simp only [reps, mem_filter, mem_univ, true_and, neg_neg] at hx ⊢
  exact hx.not_gt

private theorem split_pairs (h₂ : (2 : G) ≠ 0) {E : Type*} [AddCommMonoid E] (f : G → E) :
    ∑ x, f x = f 0 + ∑ i : ↥(reps G), (f i + f (-i.val)) := by
  let Q := univ.filter fun x : G => Fintype.equivFin G (-x) < Fintype.equivFin G x
  have hQ : ∑ i ∈ reps G, f (-i) = ∑ i ∈ Q, f i := by
    refine sum_bij (fun x _ => -x) ?_ (fun _ _ _ _ h => neg_injective h) ?_ (fun _ _ => rfl)
    · intro x hx
      simpa [Q, reps] using hx
    · intro x hx
      exact ⟨-x, by simpa [Q, reps] using hx, neg_neg _⟩
  have hd : Disjoint (reps G) Q := by
    rw [disjoint_left]
    exact fun _ h h' => (mem_filter.mp h).2.not_gt (mem_filter.mp h').2
  have hu : reps G ∪ Q = univ.erase 0 := by
    ext x
    simp only [reps, Q, mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
    rw [← ne_iff_lt_or_gt, (Fintype.equivFin G).injective.ne_iff]
    constructor
    · rintro h rfl
      exact h (neg_zero.symm)
    · intro h he
      apply h
      apply (mul_eq_zero.mp (show (2 : G) * x = 0 from by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he)).resolve_left h₂
  rw [← sum_subtype (reps G) (fun _ => Iff.rfl) (fun x => f x + f (-x)),
    sum_add_distrib, hQ, ← sum_union hd, hu, add_sum_erase _ _ (mem_univ _)]

private theorem card_pairs (h₂ : (2 : G) ≠ 0) :
    Fintype.card G = 1 + 2 * Fintype.card ↥(reps G) := by
  simpa [mul_comm] using split_pairs h₂ (fun _ => (1 : ℕ))

private def select (S : Finset ↥(reps G)) (x : G) : ℝ :=
  if ∃ i ∈ S, x = i.val ∨ x = -i.val then 1 else 0

private theorem select_zero (S : Finset ↥(reps G)) : select S 0 = 0 := by
  apply ite_eq_right
  rintro ⟨i, _, hi⟩
  have hn : i.val ≠ 0 := by
    intro h
    have := i.property
    simp [h, reps] at this
  exact hi.elim (fun h => hn h.symm) (fun h => neg_ne_zero.mpr hn h.symm)

private theorem select_even (S : Finset ↥(reps G)) (x : G) : select S (-x) = select S x := by
  simp only [select, neg_eq_iff_eq_neg, neg_neg, or_comm]

private theorem select_rep (S : Finset ↥(reps G)) (x : ↥(reps G)) :
    select S x = if x ∈ S then 1 else 0 := by
  unfold select
  have h : (∃ i ∈ S, x.val = i.val ∨ x.val = -i.val) ↔ x ∈ S := by
    constructor
    · rintro ⟨i, hi, he | he⟩
      · exact (Subtype.ext he : x = i) ▸ hi
      · exact (rep_neg i.property (he ▸ x.property)).elim
    · exact fun hx => ⟨x, hx, Or.inl rfl⟩
  simp only [h]

/-- The real parts of the additive characters are the cosine rows. -/
def rows (ψ : G → ℂ) (l : G) (i : ↥(reps G)) := (ψ (l * i.val)).re

variable {ψ : G → ℂ} {h : G → ℝ}

theorem fourier_pairs (h₂ : (2 : G) ≠ 0) (hp : AdditivePhase ψ)
    (he : ∀ x, h (-x) = h x) (l : G) :
    fourier ψ h l = ↑(h 0 + 2 * row (rows ψ) l (fun i => h i.val)) := by
  unfold fourier
  rw [split_pairs h₂, mul_zero, hp.atZero, mul_one, Complex.ofReal_add]
  congr 1
  rw [row, mul_sum, Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [he, mul_neg, ← hp.conj_eq, ← mul_add, Complex.add_conj]
  simp only [rows, Complex.ofReal_mul]
  ring

private theorem selected_row (S : Finset ↥(reps G)) (l : G) :
    row (rows ψ) l (fun i => select S i.val) = ∑ i ∈ S, rows ψ l i := by
  have h : (reps G).attach ∩ S = S := univ_inter _
  simp [row, select_rep, h]

private theorem selected_mass (h₂ : (2 : G) ≠ 0) (S : Finset ↥(reps G)) :
    ∑ x, select S x = 2 * (S.card : ℝ) := by
  rw [split_pairs h₂, select_zero, zero_add]
  simp_rw [select_even, select_rep, ← two_mul, ← mul_sum]
  have h : (reps G).attach ∩ S = S := univ_inter _
  simp [h]

/-- The potential on the smaller column set is bounded by the full potential. -/
private theorem potential_reps (hu : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    potential (fun i : ↥(reps G) => h i) ≤ potential h := by
  unfold potential
  rw [← sum_subtype (reps G) (fun _ => Iff.rfl) (fun x => gap (h x))]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun i _ _ => le_min (hu i).1 (sub_nonneg.mpr (hu i).2)

def roundingCost (C m V : ℝ) := 12 * C * Real.sqrt (V * Real.log (16 * m / V)) + 2

/-- The kernel is binary, even, loopless, and of the prescribed mass.
The Fourier error includes the deletion of the entry at zero. -/
theorem round_pairs (h₂ : (2 : G) ≠ 0) (hp : AdditivePhase ψ)
    (hu : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (he : ∀ x, h (-x) = h x)
    {k : ℕ} (hk : k < Fintype.card G) (hke : Even k) (hm : ∑ x, h x = k)
    {C : ℝ} (hC : 0 ≤ C)
    (hs : Signing (rows ψ) (fun j => C * Real.sqrt (j * Real.log (16 * orderR G / j)))) :
    ∃ (b : G → ℝ) (V : ℝ), (∀ x, b x = 0 ∨ b x = 1) ∧
      (∀ x, b (-x) = b x) ∧ b 0 = 0 ∧ (∑ x, b x) = k ∧
      0 ≤ V ∧ V ≤ potential h ∧
      ∀ l, ‖fourier ψ b l - fourier ψ h l‖ ≤ roundingCost C (orderR G) V := by
  let x (i : ↥(reps G)) := h i.val
  let V := potential x
  let D := 3 * (C * Real.sqrt (V * Real.log (16 * orderR G / V)))
  have hcard : (Fintype.card ↥(reps G) : ℝ) ≤ orderR G := by
    unfold orderR
    exact_mod_cast Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun i => i ∈ reps G))
  obtain ⟨y, hy, hy'⟩ := discrepancy_real (x := x) (fun i => hu _) hC hcard hs
  let S := univ.filter fun i => y i = 1
  have hyS (l : G) : ∑ i ∈ S, rows ψ l i = row (rows ψ) l y := by
    unfold S
    rw [row, sum_filter]
    apply sum_congr rfl
    intro i _
    rcases hy i with hh|hh <;> simp [hh]
  let target (l : G) := h 0 + 2 * row (rows ψ) l x
  have herr (l : G) : |2 * (∑ i ∈ S, rows ψ l i) - target l| ≤ 2 * D + 1 := by
    have hb : |row (rows ψ) l y - row (rows ψ) l x| ≤ D := hy' l
    rw [hyS]
    unfold target
    apply abs_le.mpr
    obtain ⟨ha, hb⟩ := abs_le.mp hb
    constructor <;> linarith only [ha, hb, (hu 0).1, (hu 0).2]
  have h₀ (i) : rows ψ 0 i = 1 := by simp [rows, hp.atZero]
  have hm₀ : target 0 = k := by
    apply Complex.ofReal_injective
    rw [← hm, Complex.ofReal_sum]
    change (↑(h 0 + 2 * row (rows ψ) 0 (fun i => h i.val)) : ℂ) = _
    rw [← fourier_pairs h₂ hp he]
    simp [fourier, hp.atZero]
  have hr (l i) : |rows ψ l i| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (hp.unit _)
  obtain ⟨p, rfl⟩ := hke
  have hpc : p ≤ Fintype.card ↥(reps G) := by rw [card_pairs h₂] at hk; omega
  have hpt : target 0 = 2 * (p : ℝ) := by rw [hm₀, Nat.cast_add, two_mul]
  obtain ⟨T, ht, hb⟩ := adjust_with_constant_row S 0 h₀ hpc hr target hpt herr
  refine ⟨select T, V, fun a => ?_, select_even T, select_zero T, ?_, ?_,
    potential_reps hu, fun l => ?_⟩
  · unfold select
    split <;> simp
  · rw [selected_mass h₂, ht, Nat.cast_add, two_mul]
  · exact sum_nonneg fun i _ => le_min (hu _).1 (sub_nonneg.mpr (hu _).2)
  · rw [fourier_pairs h₂ hp (select_even T), fourier_pairs h₂ hp he, select_zero, zero_add,
      selected_row, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (hb l).trans_eq ?_
    unfold D roundingCost
    ring

private theorem gap_shift {x y : ℝ} (h : x ≤ y) : gap y ≤ gap x + (y - x) := by
  unfold gap
  rcases le_total x (1-x) with hx|hx
  · rw [min_eq_left hx]
    linarith [min_le_left y (1-y)]
  · rw [min_eq_right hx]
    linarith [min_le_right y (1-y)]

omit [Field G] in
private theorem potential_shift {f g : G → ℝ} (h : (∀ i, f i ≤ g i) ∨ (∀ i, g i ≤ f i)) :
    potential g ≤ potential f + |(∑ i, g i) - ∑ i, f i| := by
  rcases h with h|h
  · have hs := sum_le_sum (s := univ) fun i _ => gap_shift (h i)
    rw [sum_add_distrib, sum_sub_distrib] at hs
    exact hs.trans (add_le_add le_rfl (le_abs_self _))
  · have h' (i : G) : gap (g i) ≤ gap (f i) + (f i - g i) := by
      have ha := gap_shift (sub_le_sub_left (h i) (1 : ℝ))
      simpa only [gap, sub_sub_cancel, min_comm (1 - g i), min_comm (1 - f i),
        sub_sub_sub_cancel_left] using ha
    have hs := sum_le_sum (s := univ) fun i _ => h' i
    rw [sum_add_distrib, sum_sub_distrib] at hs
    rw [abs_sub_comm]
    exact hs.trans (add_le_add le_rfl (le_abs_self _))

/-- Retune the total mass before discarding the origin. The affine map
toward zero or one contracts every nonconstant Fourier coefficient. -/
theorem retune {ρ ε : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hp : AdditivePhase ψ) (hh : FractionalKernel ψ ρ ε h)
    {k : ℕ} (hk : k < Fintype.card G) :
    ∃ g : G → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 1) ∧ (∀ i, g (-i) = g i) ∧
      (∑ i, g i) = k ∧ potential g ≤ 2 * variance h + |(k : ℝ) - ρ * orderR G| ∧
      ∀ l : G, l ≠ 0 → ‖fourier ψ g l‖ ≤ ‖fourier ψ h l‖ := by
  have hq := orderR_pos (G := G)
  have hk' : (k : ℝ) < orderR G := by unfold orderR; exact_mod_cast hk
  have ex : ∃ a b : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ (b = 0 ∨ b = 1 - a) ∧
      a * (ρ * orderR G) + orderR G * b = k := by
    rcases le_total (k : ℝ) (ρ * orderR G) with hl|hl
    · have hs := mul_pos hρ hq
      exact ⟨k / (ρ * orderR G), 0, by positivity, (div_le_one hs).mpr hl, Or.inl rfl,
        by rw [div_mul_cancel₀ _ hs.ne', mul_zero, add_zero]⟩
    · let a := (orderR G - k) / (orderR G - ρ * orderR G)
      have hd := sub_pos.mpr (mul_lt_of_lt_one_left hq hρ')
      refine ⟨a, 1 - a, div_nonneg (sub_nonneg.mpr hk'.le) hd.le,
        (div_le_one hd).mpr (by linarith), Or.inr rfl, ?_⟩
      have ha : a * (orderR G - ρ * orderR G) = orderR G - k := div_mul_cancel₀ _ hd.ne'
      linarith only [ha]
  obtain ⟨a, b, ha, ha', hb, hab⟩ := ex
  let g (i : G) := a * h i + b
  have hm : ∑ i, g i = k := by
    simp only [g, sum_add_distrib, ← mul_sum, hh.mass, sum_const, card_univ, nsmul_eq_mul]
    exact hab
  refine ⟨g, fun i => ?_, fun i => by simp [g, hh.even], hm, ?_, fun l hl => ?_⟩
  · obtain ⟨h₀, h₁⟩ := hh.range i
    have h₃ := mul_nonneg ha h₀
    have h₄ := mul_le_of_le_one_right ha h₁
    unfold g
    rcases hb with rfl|rfl <;> constructor <;> linarith
  · have hmono : (∀ i, h i ≤ g i) ∨ (∀ i, g i ≤ h i) := by
      rcases hb with rfl|rfl
      · exact .inr (fun i => by simpa [g] using mul_le_of_le_one_left (hh.range i).1 ha')
      · exact .inl (fun i => by
          unfold g
          nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr (hh.range i).2)])
    have hs := potential_shift hmono
    rw [hm, hh.mass] at hs
    refine hs.trans (add_le_add ?_ le_rfl)
    unfold variance
    rw [mul_sum]
    exact sum_le_sum fun i _ => (gap_le_variance (hh.range i).1 (hh.range i).2).trans_eq
      (mul_assoc _ _ _)
  · have hf : fourier ψ g l = (a : ℂ) * fourier ψ h l := by
      unfold fourier g
      simp_rw [Complex.ofReal_add, Complex.ofReal_mul, add_mul, mul_assoc]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, additive_sum_zero hp.add hp.active hl,
        mul_zero, add_zero]
    rw [hf, norm_mul, Complex.norm_of_nonneg ha]
    exact mul_le_of_le_one_left (norm_nonneg _) ha'

end FlatSpectrum.Circulant
