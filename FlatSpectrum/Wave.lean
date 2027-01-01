module
public import FlatSpectrum.Truncate
public import FlatSpectrum.Bias

/-! Restoring conjugate frequencies and choosing disjoint time intervals. -/
@[expose] public section
noncomputable section
namespace FlatSpectrum.Matching
open Transfer (sigma sigma_pos)
open Finset
open scoped Classical ComplexConjugate

variable {A B M : Type*} [Fintype M]

def both (a : A → ℂ) : A ⊕ A → ℂ := Sum.elim a (fun i => conj (a i))
def signed (w : A → M → ℤ) : A ⊕ A → M → ℤ := Sum.elim w (fun i => -w i)

theorem both_sum {a : A → ℂ} (h : Summable (fun i => ‖a i‖)) :
    Summable (fun i => ‖both a i‖) := by
  apply Summable.sum
  · exact h
  · simpa [Function.comp_def,both] using h

theorem eval_sum {a : A → ℂ} (w : A → M → ℤ) (v : M → ℤ) {z : ℂ} (hz : ‖z‖ = 1)
    (h : Summable (fun i => ‖a i‖)) : Summable (fun i => a i * z ^ dot (w i) v) := by
  apply Summable.of_norm
  simpa only [norm_mul,norm_zpow,hz,one_zpow,mul_one] using h

theorem both_eval {a : A → ℂ} (w : A → M → ℤ) (v : M → ℤ) {z : ℂ} (hz : ‖z‖ = 1)
    (h : Summable (fun i => ‖a i‖)) :
    series (signed w) (both a) v z = ↑(2 * (series w a v z).re) := by
  let f := fun i => both a i * z ^ dot (signed w i) v
  have hb : Summable f := eval_sum _ _ hz (both_sum h)
  have hr (i : A) : f (Sum.inr i) = conj (f (Sum.inl i)) := by
    simp [f,both,signed,dot,map_zpow₀,← Complex.inv_eq_conj hz]
  change ∑' i, f i = _
  rw [Summable.tsum_sum (f := f) (hb.comp_injective Sum.inl_injective)
    (hb.comp_injective Sum.inr_injective)]
  simp only [hr,← Complex.conj_tsum, Complex.add_conj]
  rfl

theorem finite_of_positive {ρ δ ε : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (hδε : δ < ε) (hε : ε < 1)
    (w : A → M → ℤ) (f g : A → ℂ)
    (hinj : Function.Injective w) (hn : ∀ i j, w i ≠ -w j)
    (hf : Summable (fun i => ‖f i‖)) (hg : Summable (fun i => ‖g i‖))
    (he : Summable (fun i => ‖f i‖^2)) (hen : 1 - δ < 2 * ∑' i, ‖f i‖^2)
    (hm : Summable (fun i => |‖f i‖ - ‖g i‖|)) (hgap : 2 * (∑' i, |‖f i‖ - ‖g i‖|) ≤ δ)
    (hbound : ∀ (v : M → ℤ) (z : ℂ), ‖z‖ = 1 →
     -(1+δ)*(ρ/sigma ρ) ≤ 2 * (series w f v z).re ∧
      2 * (series w f v z).re ≤ (1+δ)*((1-ρ)/sigma ρ) ∧
      |2 * (series w g v z).re| ≤ 1+δ) : FinitePair ρ ε := by
  apply SeriesPair.truncate (w := signed w) (f := both f) (g := both g)
    (opp := Sum.swap) _ hρ hρ' hδε hε
  have h0 (i : A) : w i ≠ 0 := fun e => hn i i (by simp [e])
  refine ⟨?_,?_,?_,?_,?_,?_,both_sum hf,both_sum hg,?_,?_,?_⟩
  · rintro (i|i) (j|j) h
    · exact congrArg _ (hinj h)
    · exact (hn i j h).elim
    · exact (hn j i h.symm).elim
    · exact congrArg _ (hinj (neg_injective h))
  · rintro (i|i) <;> simp [signed,h0]
  · rintro (i|i) <;> rfl
  · rintro (i|i) <;> simp [signed]
  · rintro (i|i) <;> simp [both]
  · rintro (i|i) <;> simp [both]
  · rw [Summable.tsum_sum (h₁ := he) (h₂ := by simpa [Function.comp_def,both] using he)]
    simpa [both, two_mul] using hen
  · rw [Summable.tsum_sum (h₁ := hm) (h₂ := by simpa [Function.comp_def,both] using hm)]
    simpa [both, two_mul] using hgap
  · intro v z hz
    rw [both_eval _ _ hz hf, both_eval _ _ hz hg, Complex.ofReal_re, Complex.norm_real,
      Real.norm_eq_abs]
    exact hbound v z hz

variable [Fintype A] [Fintype B]

/-- Lay out intervals of total length one. The interiors do not overlap. -/
theorem place (l : A → ℝ) (hp : ∀ a, 0 < l a) (hs : ∑ a, l a = 1) :
    ∃ t : A → ℝ, (∀ a, 0 ≤ t a ∧ t a + l a ≤ 1) ∧
    ∀ r a b, r ∈ Set.Ioo (t a) (t a + l a) → r ∈ Set.Ioo (t b) (t b + l b) → a = b := by
  let e := Fintype.equivFin A
  let s (a : A) := univ.filter fun i => e i < e a
  let t a := ∑ i ∈ s a, l i
  have h (a : A) : t a + l a = ∑ i ∈ insert a (s a), l i := by
    rw [sum_insert (show a ∉ s a by simp [s]),add_comm]
  have cmp {a b : A} (hab : e a < e b) : t a + l a ≤ t b := by
    rw [h]
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (hp i).le)
    intro i hi
    rcases mem_insert.mp hi with ha|ha
    · subst i; exact mem_filter.mpr ⟨mem_univ _,hab⟩
    exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp ha).2 hab⟩
  refine ⟨t, fun a => ⟨sum_nonneg fun i _ => (hp i).le, ?_⟩, ?_⟩
  · rw [h,← hs]
    exact sum_le_univ_sum_of_nonneg (fun i => (hp i).le)
  · intro r a b ha hb
    rcases lt_trichotomy (e a) (e b) with hab|hab|hab
    · exact (not_le.mpr (hb.1.trans ha.2) (cmp hab)).elim
    · exact e.injective hab
    · exact (not_le.mpr (ha.1.trans hb.2) (cmp hab)).elim

/-- Nonoverlap is used only for this pointwise estimate. -/
theorem block_bound (l t : A → ℝ) (hp : ∀ a, 0 < l a)
    (hd : ∀ r a b, r ∈ Set.Ioo (t a) (t a + l a) → r ∈ Set.Ioo (t b) (t b + l b) → a = b)
    (χ : ℝ → ℝ) (hc : Function.support χ ⊆ Set.Ioo (0:ℝ) 1)
    (hr : ∀ r, χ r ∈ Set.Icc (0:ℝ) 1) (r : ℝ) (F : A → ℂ)
    {low high : ℝ} (hl : low ≤ 0) (hh : 0 ≤ high)
    (he : ∀ a, 2 * (F a).re ∈ Set.Icc low high) :
    2 * (∑ a, (χ ((r-t a)/l a) : ℂ) * F a).re ∈ Set.Icc low high := by
  have active (a : A) (h : χ ((r-t a)/l a) ≠ 0) : r ∈ Set.Ioo (t a) (t a+l a) := by
    have w := hc (show (r-t a)/l a ∈ Function.support χ from h)
    exact ⟨sub_pos.mp ((div_pos_iff_of_pos_right (hp a)).mp w.1),
      by linarith [(div_lt_iff₀ (hp a)).mp w.2]⟩
  by_cases ha : ∃ a, χ ((r-t a)/l a) ≠ 0
  · obtain ⟨a,ha⟩ := ha
    rw [Fintype.sum_eq_single a]
    · simp only [Complex.re_ofReal_mul]
      have h₁ := mul_le_mul_of_nonneg_left (he a).1 (hr ((r-t a)/l a)).1
      have h₂ := mul_le_mul_of_nonneg_left (he a).2 (hr ((r-t a)/l a)).1
      constructor <;> nlinarith only [h₁,h₂,
        mul_le_mul_of_nonpos_right (hr ((r-t a)/l a)).2 hl,
        mul_le_mul_of_nonneg_right (hr ((r-t a)/l a)).2 hh]
    · intro b hba
      have hx : χ ((r-t b)/l b) = 0 := by
        by_contra h
        exact hba (hd _ _ _ (active b h) (active a ha))
      simp [hx]
  · push Not at ha
    simpa [ha] using (show (0 : ℝ) ∈ Set.Icc low high from ⟨hl,hh⟩)

end FlatSpectrum.Matching
