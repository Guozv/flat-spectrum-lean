module

public import FlatSpectrum.CirculantGraph
public import FlatSpectrum.Equidistribution
public import FlatSpectrum.PrimeBase

/-!
# Asymptotically flat regular circulants along prime orders

The orders may repeat. Only divergence of the orders, eventual admissibility
and convergence of the degree ratio are needed. The signing and harmonic
inputs are separate hypotheses.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Classical
namespace FlatSpectrum.Circulant
open Transfer Discrepancy

variable {ρ : ℝ} {q k : ℕ → ℕ}

theorem cap_limit (C : ℝ) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hq : Tendsto q atTop atTop) (hk : Tendsto (fun n => (k n : ℝ) / q n) atTop (𝓝 ρ)) :
    Tendsto (fun n => cap C ρ (ε n) (q n) (k n) / √(q n : ℝ)) atTop (𝓝 (scale ρ)) := by
  have hq' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hq
  have ho := tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))
  have hv : Tendsto (fun n => varianceBound ρ (ε n) (q n)) atTop (𝓝 0) := by
    simpa [varianceBound, Function.comp_def] using
      (ho.sub (((ho.sub hq'.inv_tendsto_atTop).mul (ho.sub hε)).div ((ho.add hε).pow 2)
        (by norm_num))).const_mul (sigma ρ ^ 2)
  have hU : Tendsto (fun n => normalizedError ρ (ε n) (q n) (k n)) atTop (𝓝 0) := by
    simpa [normalizedError] using (hv.const_mul 2).add (hk.sub_const ρ).abs
  have ha : Tendsto (fun n => amp ρ (ε n)) atTop (𝓝 (scale ρ)) := by
    simpa [amp] using ((ho.add (hε.const_mul 3)).div (ho.add hε) (by norm_num)).mul_const (scale ρ)
  have h := (ha.add (hU.sqrt.sqrt.const_mul (36*C))).add
    ((Real.tendsto_sqrt_atTop.comp hq').const_div_atTop 2)
  simp only [Real.sqrt_zero, mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [hq.eventually (eventually_gt_atTop 0)] with n hn
  have hp : 0 < √(q n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  simp only [Function.comp_apply, cap, add_div, mul_div_cancel_right₀ _ hp.ne']

/-- Choose the same vanishing tolerance in the fractional Fourier and
variance estimates. Outside the eventual prime set no data are required. -/
theorem kernels (hρ : 0 < ρ) (hρ' : ρ < 1) (ha : AnalyticInput ρ)
    (hq : Tendsto q atTop atTop) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (q n).Prime →
        ∃ (G : Type) (_ : Field G) (_ : Fintype G), Fintype.card G = q n ∧
          ∃ (ψ : G → ℂ) (h : G → ℝ), AdditivePhase ψ ∧ FractionalKernel ψ ρ (ε n) h := by
  let P (δ : ℝ) (n : ℕ) := δ < 1/4 → (q n).Prime →
    ∃ (G : Type) (_ : Field G) (_ : Fintype G), Fintype.card G = q n ∧
      ∃ (ψ : G → ℂ) (h : G → ℝ), AdditivePhase ψ ∧ FractionalKernel ψ ρ δ h
  have hfix (δ : ℝ) (hd : 0 < δ) : ∀ᶠ n in atTop, P δ n := by
    by_cases hsmall : δ < 1/4
    · obtain ⟨d, D, j, f, g, ζ, hm, hs⟩ := ha δ hd hsmall
      filter_upwards [hq.eventually hs] with n hn
      intro _ hprime
      obtain ⟨G, field, fin, hcard, χ, ψ, u, hw⟩ := hn hprime
      have he := EvenModes.ofHighOrder hw.atZero hw.mul hw.unit hw.highOrder
        hm.distinct hm.nonzero hm.degree
      have hphase := (phase_cost f g ζ (fun i => gamma ψ (evenPower χ j i)) hm.aligned).trans
        (add_le_add hm.match_le hw.approximation)
      exact ⟨G, field, fin, hcard, ψ, seed ρ δ u, hw.additive, fractional_circulant hρ hρ' hd.le
        he hw.sample hw.range hm.energy hw.target hw.additive.add hw.additive.active
        (hphase.trans (by linarith))⟩
    exact .of_forall fun _ hd => (hsmall hd).elim
  obtain ⟨ε, hp, he, hw⟩ := diagonal_tolerance P hfix
  refine ⟨ε, hp, he, ?_⟩
  filter_upwards [hw, he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))]
    with n hn hsmall
  exact hn hsmall

/-- The prime-order proposition with explicit circulant witnesses and a
spectral majorant converging to the asymptotically optimal constant. -/
theorem exists_of_analytic (hρ : 0 < ρ) (hρ' : ρ < 1)
    (ha : AnalyticInput ρ) (hs : SigningInput)
    (hq : Tendsto q atTop atTop)
    (hadm : ∀ᶠ n in atTop, (q n).Prime ∧ k n < q n ∧ Even (k n))
    (hk : Tendsto (fun n => (k n : ℝ) / q n) atTop (𝓝 ρ)) :
    ∃ (H : (n : ℕ) → SimpleGraph (Fin (q n))) (L : ℕ → ℝ),
      (∀ᶠ n in atTop, IsCirculant (H n) ∧ (H n).IsRegularOfDegree (k n) ∧
        lambdaStar (H n) (k n) ≤ L n) ∧
      Tendsto (fun n => L n / √(q n : ℝ)) atTop (𝓝 (scale ρ)) := by
  obtain ⟨C, hC, hsign⟩ := hs
  obtain ⟨ε, hp, he, hw⟩ := kernels hρ hρ' ha hq
  let L (n : ℕ) := cap C ρ (ε n) (q n) (k n)
  let P (n : ℕ) (H : SimpleGraph (Fin (q n))) :=
    IsCirculant H ∧ H.IsRegularOfDegree (k n) ∧ lambdaStar H (k n) ≤ L n
  have h : ∀ᶠ n in atTop, ∃ H, P n H := by
    filter_upwards [hadm, hw, hq.eventually (eventually_gt_atTop 2)] with n hn hw' hq'
    obtain ⟨G, field, fin, hcard, ψ, f, hψ, hf⟩ := hw' hn.1
    refine graph_of_kernel hρ hρ' (hp n).le hC hcard hn.1 hq' hψ hf hn.2.1 hn.2.2 ?_
    exact hsign G ↥(reps G) (rows ψ)
      (Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun i => i ∈ reps G)))
      (fun r i => (Complex.abs_re_le_norm _).trans_eq (hψ.unit _))
  let H (n : ℕ) : SimpleGraph (Fin (q n)) :=
    if h : ∃ H, P n H then h.choose else ⊥
  refine ⟨H, L, ?_, cap_limit C he hq hk⟩
  filter_upwards [h] with n hn
  change P n (H n)
  unfold H
  rw [dite_eq_left hn]
  exact hn.choose_spec

theorem exists_of_inputs (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hm : MatchingInput ρ) (hr : RojasLeon) (hs : SigningInput)
    (hq : Tendsto q atTop atTop)
    (hadm : ∀ᶠ n in atTop, (q n).Prime ∧ k n < q n ∧ Even (k n))
    (hk : Tendsto (fun n => (k n : ℝ) / q n) atTop (𝓝 ρ)) :
    ∃ (H : (n : ℕ) → SimpleGraph (Fin (q n))) (L : ℕ → ℝ),
      (∀ᶠ n in atTop, IsCirculant (H n) ∧ (H n).IsRegularOfDegree (k n) ∧
        lambdaStar (H n) (k n) ≤ L n) ∧
      Tendsto (fun n => L n / √(q n : ℝ)) atTop (𝓝 (scale ρ)) :=
  exists_of_analytic hρ hρ' (analytic_of_two_inputs hρ hρ' hm (gaussInput_of_rojasLeon hr))
    hs hq hadm hk

/-- Forgetting the extra circulant structure supplies the indexed
prime-order graphs used in the reduction to arbitrary orders. -/
theorem primeInput_of_inputs (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hm : MatchingInput ρ) (hr : RojasLeon) (hs : SigningInput) : PrimeInput ρ := by
  intro q k hadm _ hk
  have hq : Tendsto q atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [hadm, eventually_ge_atTop b] with n hn hb
    exact hb.trans hn.1
  obtain ⟨H, L, he, hL⟩ := exists_of_inputs hρ hρ' hm hr hs hq
    (hadm.mono fun _ hn => hn.2) hk
  exact ⟨H, L, he.mono fun _ hn => hn.2, hL⟩

end FlatSpectrum.Circulant
