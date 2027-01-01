module

public import FlatSpectrum.ShortRoute

/-!
# Two separate hypotheses for the fixed-density claim

The coefficient arrays represent real trigonometric polynomials in a unit
complex variable. The phase-selection hypothesis only asks about *positive*
frequencies. It does not mention graphs or the matching polynomials.
Neither hypothesis is registered as an axiom.
-/
@[expose] public section
noncomputable section
open Filter Finset
open scoped ComplexConjugate Classical
namespace FlatSpectrum
open Transfer

/-- Approximate matching in finite Laurent polynomial form. The two polynomials have
no constant coefficient and are indexed by a common symmetric support. -/
def MatchingInput (ρ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/4 →
    ∃ (d D : ℕ) (j : Fin d → ℤ) (f g : Fin d → ℂ) (opp : Fin d → Fin d),
      Function.Injective j ∧ (∀ i, j i ≠ 0) ∧ (∀ i, |j i| ≤ D) ∧
      (∀ i, j (opp i) = -j i ∧ f (opp i) = conj (f i) ∧ g (opp i) = conj (g i)) ∧
      1 - δ ≤ ∑ i, ‖f i‖^2 ∧ (∑ i, |‖f i‖ - ‖g i‖|) ≤ δ ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        (∃ r : ℝ, (r : ℂ) = ∑ i, f i * z ^ (j i) ∧
          -(1+δ)*(ρ/sigma ρ) ≤ r ∧ r ≤ (1+δ)*((1-ρ)/sigma ρ)) ∧
        ‖∑ i, g i * z ^ (j i)‖ ≤ 1+δ

/-- The consequence of the variable-characteristic equidistribution theorem
needed in §4. No claim is made here to formalize that external theorem. -/
def GaussInput : Prop :=
  ∀ (d D : ℕ) (j : Fin d → ℤ) (η : Fin d → ℂ),
    Function.Injective j → (∀ i, |j i| ≤ D) → (∀ i, ‖η i‖ = 1) →
    ∀ τ : ℝ, 0 < τ → ∀ᶠ q : ℕ in atTop, Nat.Prime q →
      ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q ∧
        ∃ χ ψ : F → ℂ, AdditivePhase ψ ∧ χ 0 = 0 ∧
          (∀ a b, χ (a*b) = χ a * χ b) ∧ (∀ t, t ≠ 0 → ‖χ t‖ = 1) ∧
          (∀ m : ℤ, m ≠ 0 → |m| ≤ 4*D → ∃ a, a ≠ 0 ∧ χ a ^ m ≠ 1) ∧
          ∀ i, 0 < j i → ‖gamma ψ (evenPower χ j i) - η i‖ ≤ τ

theorem analytic_of_two_inputs {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (matching : MatchingInput ρ) (gauss : GaussInput) : AnalyticInput ρ := by
  intro δ hd hd'
  obtain ⟨d,D,j,f,g,opp,hj,h0,hD,ho,henergy,hmatch,hr⟩ := matching δ hd hd'
  choose η hη halign using fun i => align (f i) (g i)
  let ζ (i : Fin d) := if 0 < j i then η i else conj (η (opp i))
  have hζ (i : Fin d) : ‖ζ i‖ = 1 := by unfold ζ; split <;> simp [hη]
  have ha (i : Fin d) : ‖f i * ζ i - g i‖ = |‖f i‖ - ‖g i‖| := by
    unfold ζ
    split
    · exact halign i
    · have hh := halign (opp i)
      rw [← Complex.norm_conj (f (opp i) * η (opp i) - g (opp i)),
        map_sub, map_mul, (ho i).2.1, (ho i).2.2] at hh
      simpa only [starRingEnd_self_apply, Complex.norm_conj] using hh
  refine ⟨d,D,j,f,g,ζ,⟨hj,h0,hD,henergy,hmatch,hζ,ha⟩,?_⟩
  let S := ∑ i, ‖f i‖
  have hS : 0 ≤ S := sum_nonneg fun _ _ => norm_nonneg _
  let τ := δ / (S+1)
  have hτ : 0 < τ := div_pos hd (by linarith)
  filter_upwards [gauss d D j η hj hD hη τ hτ] with q hq
  intro hp
  obtain ⟨F,field,fin,hcard,χ,ψ,hψ,hzero,hmul,hunit,hord,hphase⟩ := hq hp
  have hw := EvenModes.ofHighOrder hzero hmul hunit hord hj h0 hD
  have hs (a : F) (hn : a ≠ 0) :
      (∃ r : ℝ, (r : ℂ) = ∑ i, f i * evenPower χ j i a ∧
        -(1+δ)*(ρ/sigma ρ) ≤ r ∧ r ≤ (1+δ)*((1-ρ)/sigma ρ)) ∧
      ‖∑ i, g i * evenPower χ j i a‖ ≤ 1+δ := by
    have hx := hr (χ a ^ (2 : ℤ)) (by rw [norm_zpow, hunit a hn, one_zpow])
    simpa only [evenPower, zpow_mul] using hx
  have sample (a : F) : ∃ r : ℝ, (r : ℂ) = ∑ i, f i * evenPower χ j i a ∧
      -(1+δ)*(ρ/sigma ρ) ≤ r ∧ r ≤ (1+δ)*((1-ρ)/sigma ρ) := by
    by_cases h : a = 0
    · subst a
      have hs' := sigma_pos hρ hρ'
      refine ⟨0, by simp [hw.atZero], ?_, ?_⟩
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_pos hρ hs').le
      · exact mul_nonneg (by linarith) (div_pos (sub_pos.mpr hρ') hs').le
    exact (hs a h).1
  choose u hu hrange using sample
  refine ⟨F,field,fin,hcard,χ,ψ,u,hψ,hzero,hmul,hunit,hord,hu,hrange,
    fun a h => (hs a h).2, ?_⟩
  have hpair (i : Fin d) : ‖gamma ψ (evenPower χ j i) - ζ i‖ ≤ τ := by
    unfold ζ
    split
    · exact hphase i (by assumption)
    · have hpos : 0 < j (opp i) := by rw [(ho i).1]; have hi := h0 i; omega
      have ht := hw.opposite_gamma hψ (opp i) i (fun t => by
        rw [evenPower, evenPower, (ho i).1, mul_neg, zpow_neg, inv_inv])
      rw [ht, ← map_sub, Complex.norm_conj]
      exact hphase _ hpos
  apply (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hpair i) (norm_nonneg (f i))).trans
  rw [← sum_mul]
  change S * τ ≤ δ
  have hh : (S+1)*τ = δ := mul_div_cancel₀ _ (by linarith : S+1 ≠ 0)
  linarith

/-- Section 9, conditional on two analytic statements only. -/
theorem energy_of_two_inputs {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (matching : MatchingInput ρ) (gauss : GaussInput) : EnergyBudget ρ :=
  budget_of_analytic hρ hρ' (analytic_of_two_inputs hρ hρ' matching gauss)

end FlatSpectrum
