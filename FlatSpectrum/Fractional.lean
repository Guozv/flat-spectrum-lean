module

public import FlatSpectrum.FractionalBase
public import FlatSpectrum.Equidistribution

/-!
# From harmonic inputs to the fractional matrices for regular graphs

Relabeling a prime-field difference kernel preserves the two pointwise
row estimates. With the spectral estimate these give a family of fractional
matrices at each fixed accuracy. A diagonal choice of accuracy then gives
the two limits in `FractionalInput`.
-/

@[expose] public section
noncomputable section
open Filter Finset Topology
open scoped Classical
namespace FlatSpectrum
open Transfer

variable {ρ δ : ℝ} {q d D : ℕ}

/-- Exact row mass and a variance bound on every row, in the same labeling
as the operator norm bound. -/
theorem fractional_at_of_kernel {G : Type*} [Field G] [Fintype G]
    {h : G → ℝ} {ψ : G → ℂ} (hρ : 0 < ρ) (hρ' : ρ < 1) (hd : 0 ≤ δ)
    (hq : Fintype.card G = q) (hp : AdditivePhase ψ) (hh : FractionalKernel ψ ρ δ h) :
    ∃ B : Mat q, FractionalAt ρ B (amp ρ δ * √(q : ℝ)) (varianceBound ρ δ q * q) := by
  let e := (Fintype.equivFinOfCardEq hq).symm
  let B : Mat q := Matrix.of fun i j => circulant h (e i) (e j)
  have hcard : orderR G = (q : ℝ) := by rw [orderR, hq]
  refine ⟨B, ?_, fun i j => hh.range (e i - e j), ?_, ?_, ?_⟩
  · ext i j
    exact hh.symmetric (e j) (e i)
  · intro i
    change ∑ j, circulant h (e i) (e j) = _
    rw [Equiv.sum_comp e (circulant h (e i)), (hh.marginals (e i)).1, hcard]
  · intro i
    have hb := (div_le_iff₀ orderR_pos).mp (hh.variance_marginals (e i)).1
    rw [hcard] at hb
    exact (Equiv.sum_comp e (fun b => circulant h (e i) b *
      (1 - circulant h (e i) b))).le.trans hb
  · have hb := hh.opNorm hp hρ hρ' hd e
    rw [hcard] at hb
    exact hb

/-- A fixed coefficient match and a single character sample suffice for the
rowwise conclusions. Both approximation costs enter the Fourier bound. -/
theorem fractional_at_of_sample {G : Type*} [Field G] [Fintype G]
    {j : Fin d → ℤ} {f g ζ : Fin d → ℂ} {χ ψ : G → ℂ} {u : G → ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hd : 0 ≤ δ) (hq : Fintype.card G = q)
    (hm : MatchedCoefficients δ D j f g ζ) (hs : CharacterSample ρ δ D j f g ζ χ ψ u) :
    ∃ B : Mat q, FractionalAt ρ B (amp ρ δ * √(q : ℝ)) (varianceBound ρ δ q * q) := by
  have hw := EvenModes.ofHighOrder hs.atZero hs.mul hs.unit hs.highOrder
    hm.distinct hm.nonzero hm.degree
  have hphase := (phase_cost f g ζ (fun i => gamma ψ (evenPower χ j i)) hm.aligned).trans
    (add_le_add hm.match_le hs.approximation)
  apply fractional_at_of_kernel (h := seed ρ δ u) hρ hρ' hd hq hs.additive
  exact fractional_circulant hρ hρ' hd hw hs.sample hs.range hm.energy hs.target
    hs.additive.add hs.additive.active (hphase.trans (by linarith))

/-- The diagonal tolerance is eventually below the upper endpoint of the
fixed-accuracy theorem. Orders outside the eventual prime set impose no
conditions on the chosen matrices. -/
theorem fractional_of_analytic (hρ : 0 < ρ) (hρ' : ρ < 1)
    (ha : AnalyticInput ρ) : FractionalInput ρ := by
  let P (ε : ℝ) (n : ℕ) := ε < 1/4 → n.Prime →
    ∃ B : Mat n, FractionalAt ρ B (amp ρ ε * √(n : ℝ)) (varianceBound ρ ε n * n)
  have hp (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, P ε n := by
    by_cases hsmall : ε < 1/4
    · obtain ⟨d, D, j, f, g, ζ, hm, hs⟩ := ha ε he hsmall
      filter_upwards [hs] with n hn
      intro _ hprime
      obtain ⟨G, field, fin, hcard, χ, ψ, u, hw⟩ := hn hprime
      exact fractional_at_of_sample hρ hρ' he.le hcard hm hw
    exact .of_forall fun _ h => (hsmall h).elim
  obtain ⟨ε, _, he, hε⟩ := diagonal_tolerance P hp
  let L (n : ℕ) := amp ρ (ε n) * √(n : ℝ)
  let v (n : ℕ) := varianceBound ρ (ε n) n * n
  let W (n : ℕ) := ∃ B : Mat n, FractionalAt ρ B (L n) (v n)
  let B (n : ℕ) : Mat n := if h : W n then h.choose else 0
  refine ⟨B, L, v, ?_, ?_, ?_⟩
  · have hL : Tendsto (fun n => amp ρ (ε n)) atTop (𝓝 (scale ρ)) := by
      simpa [amp] using (((tendsto_const_nhds (x := (1 : ℝ))).add (he.const_mul 3)).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add he) (by norm_num)).mul_const (scale ρ)
    apply hL.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne').symm
  · have ho := tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))
    have hq := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
    have hv : Tendsto (fun n => varianceBound ρ (ε n) n) atTop (𝓝 0) := by
      simpa [varianceBound] using
        (ho.sub (((ho.sub hq).mul (ho.sub he)).div ((ho.add he).pow 2)
          (by norm_num))).const_mul (sigma ρ ^ 2)
    apply hv.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne').symm
  filter_upwards [hε, he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))]
    with n hn hsmall
  intro hprime
  have hw : W n := hn hsmall hprime
  unfold B
  rw [dite_eq_left hw]
  exact hw.choose_spec

/-- Fractional matrices with exact row sums and uniform row variance,
conditional only on the matching and equidistribution inputs. -/
theorem fractional_of_inputs {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (matching : MatchingInput ρ) (h : RojasLeon) : FractionalInput ρ :=
  fractional_of_analytic hρ hρ'
    (analytic_of_two_inputs hρ hρ' matching (gaussInput_of_rojasLeon h))

end FlatSpectrum
