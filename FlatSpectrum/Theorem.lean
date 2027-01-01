module

public import FlatSpectrum.Results
public import FlatSpectrum.HalfRegular
public import FlatSpectrum.CirculantAsymptotics
public import FlatSpectrum.PrimeRestrict
public import FlatSpectrum.Exchange
public import FlatSpectrum.HighOrder
public import FlatSpectrum.Fractional
public import FlatSpectrum.Signing

/-!
# Flat nontrivial spectra at a prescribed graph density

The only external mathematical hypothesis of the general conclusions is
the specified equidistribution input `RojasLeon`. It is a visible argument.
The deterministic proof constructs regular circulants first, then takes a
principal block and repairs its degrees. No random matrix estimate is used.
-/
@[expose] public section
noncomputable section
open Filter Topology Finset
open scoped Classical ComplexConjugate
namespace FlatSpectrum
open Transfer (sigma)

/-- Lemma 2, with strict ℓ¹ error as in the paper. The Laurent coefficients
are indexed by distinct nonzero integers and satisfy conjugate symmetry. -/
theorem matching_strict {ρ ε : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (he : 0 < ε) (he' : ε < 1/4) :
    ∃ (d D : ℕ) (j : Fin d → ℤ) (f g : Fin d → ℂ) (opp : Fin d → Fin d),
      Function.Injective j ∧ (∀ i, j i ≠ 0) ∧ (∀ i, |j i| ≤ D) ∧
      (∀ i, j (opp i) = -j i ∧ f (opp i) = conj (f i) ∧ g (opp i) = conj (g i)) ∧
      1 - ε ≤ ∑ i, ‖f i‖^2 ∧ (∑ i, |‖f i‖ - ‖g i‖|) < ε ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        (∃ r : ℝ, (r : ℂ) = ∑ i, f i * z ^ j i ∧
          -(1+ε)*(ρ/sigma ρ) ≤ r ∧ r ≤ (1+ε)*((1-ρ)/sigma ρ)) ∧
        ‖∑ i, g i * z ^ j i‖ ≤ 1+ε := by
  obtain ⟨d,D,j,f,g,opp,hi,hz,hD,ho,he₁,he₂,hv⟩ :=
    matchingInput hρ hρ' (ε/2) (half_pos he) (by linarith)
  refine ⟨d,D,j,f,g,opp,hi,hz,hD,ho,by linarith,by linarith,?_⟩
  intro z hz'
  obtain ⟨⟨r,hr,hl,hu⟩,hg⟩ := hv z hz'
  have hs := Transfer.sigma_pos hρ hρ'
  exact ⟨⟨r,hr,(mul_le_mul_of_nonneg_right (by linarith) (div_pos hρ hs).le).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right (by linarith) (div_pos (sub_pos.mpr hρ') hs).le)⟩,
    by linarith⟩

variable {ρ : ℝ}

/-- §3. The same positive tolerance tends to zero in the explicit Fourier
and variance bounds, for every sufficiently large prime. -/
theorem fractional_kernel (external : RojasLeon) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ q : ℕ in atTop, q.Prime →
        ∃ (G : Type) (_ : Field G) (_ : Fintype G), Fintype.card G = q ∧
          ∃ (ψ : G → ℂ) (h : G → ℝ), Transfer.AdditivePhase ψ ∧
            Transfer.FractionalKernel ψ ρ (ε q) h :=
  Circulant.kernels (q := id) hρ hρ'
    (analytic_of_two_inputs hρ hρ' (matchingInput hρ hρ') (gaussInput_of_rojasLeon external))
    tendsto_id

/-- §3. Uniform row variance, exact sums and a spectral upper bound. -/
theorem fractional_theorem (external : RojasLeon) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    FractionalInput ρ :=
  fractional_of_inputs hρ hρ' (matchingInput hρ hρ') external

/-- §6. Circulant structure, exact degree and both ratios, for any sequence
of prime orders tending to infinity, including repeated primes. -/
theorem prime_theorem (external : RojasLeon) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (q k : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (hadm : ∀ᶠ n in atTop, (q n).Prime ∧ k n < q n ∧ Even (k n))
    (hk : Tendsto (fun n => (k n : ℝ) / q n) atTop (𝓝 ρ)) :
    ∃ H : (n : ℕ) → SimpleGraph (Fin (q n)),
      (∀ᶠ n in atTop, Circulant.IsCirculant (H n) ∧ (H n).IsRegularOfDegree (k n)) ∧
      Tendsto (fun n => lambdaStar (H n) (k n) / (scale ρ * √(q n : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun n => energy (H n) / (scale ρ * ((q n : ℝ) * √(q n : ℝ)))) atTop (𝓝 1) :=
  Circulant.prime_ratios hρ hρ' (matchingInput hρ hρ') external signingInput hq hadm hk

/-- Lemma 5 via deterministic prime restriction instead of independent rounding. -/
theorem preliminary_theorem (external : RojasLeon) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    PreliminaryInput ρ :=
  preliminary_of_prime hρ hρ'
    (Circulant.primeInput_of_inputs hρ hρ' (matchingInput hρ hρ') external signingInput)

/-- Theorem 1 for the complete sequence of orders. Both normalized limits
are proved for the very same sequence of regular simple graphs. -/
theorem flat_spectra (external : RojasLeon) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (k : ℕ → ℕ) (hadm : ∀ᶠ n in atTop, k n < n ∧ Even (n * k n))
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 ρ)) :
    ∃ G : GraphSeq, (∀ᶠ n in atTop, (G n).IsRegularOfDegree (k n)) ∧
      Tendsto (fun n => lambdaStar (G n) (k n) / (scale ρ * √(n : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun n => energy (G n) / (scale ρ * ((n : ℝ) * √(n : ℝ)))) atTop (𝓝 1) := by
  obtain ⟨G,L,hG,hL,hE⟩ := regular_from_preliminary hρ hρ'
    (preliminary_theorem external hρ hρ') k hadm hk
  have hl := (Circulant.limits_of_cap (q := id) (k := k) hρ hρ' tendsto_id hk G
    (L := L) ((hadm.and hG).mono fun _ hn => ⟨hn.1.1,hn.2⟩) hL).1
  refine ⟨G,hG.mono fun _ hn => hn.1,?_,hE⟩
  have hp : 0 < scale ρ := Transfer.sigma_pos hρ hρ'
  have hd := hl.div_const (scale ρ)
  rw [div_self hp.ne'] at hd
  exact hd.congr' (.of_forall fun n => by simp only [id,div_div,mul_comm (scale ρ)])

/-- §5. One sequence meets the edge budget and the asymptotic energy
target. The degree is the largest even integer at most ρ n. -/
theorem graph_energy_sequence (external : RojasLeon) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2) :
    ∃ G : GraphSeq, (∀ᶠ n in atTop, (G n).IsRegularOfDegree (budgetDegree ρ n) ∧
        ((G n).edgeFinset.card : ℝ) ≤ ρ * (n : ℝ)^2 / 2) ∧
      Tendsto (fun n => energy (G n) / (scale ρ * ((n : ℝ) * √(n : ℝ)))) atTop (𝓝 1) := by
  have h1 : ρ < 1 := by linarith
  obtain ⟨G,hG,_,hE⟩ := flat_spectra external hρ h1 (budgetDegree ρ)
    ((eventually_gt_atTop 0).mono fun n hn =>
      ⟨budgetDegree_lt hρ h1 hn, budgetDegree_even ρ n⟩) (budgetDegree_limit hρ)
  exact ⟨G,hG.mono fun n hn => ⟨hn,edge_budget (G n) hn (budgetDegree_le hρ n)⟩,hE⟩

/-- The shorter energy-only route, valid for any interior density. -/
theorem graph_energy (external : RojasLeon) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    EnergyBudget ρ :=
  energy_of_two_inputs hρ hρ' (matchingInput hρ hρ') (gaussInput_of_rojasLeon external)

theorem one_sixth (external : RojasLeon) : EnergyBudget (1/6) :=
  graph_energy external (by norm_num) (by norm_num)

end FlatSpectrum
