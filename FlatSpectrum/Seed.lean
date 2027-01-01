module

public import FlatSpectrum.Transfer
public import FlatSpectrum.Dual

/-!
# From prime-field phase approximations to fractional graph matrices

The coefficients and target phases are fixed before taking large primes.
The remaining analytic input concerns the existence of polynomials and
characters at a prescribed accuracy. All statements about the resulting
matrices follow from the finite character calculation.
-/

@[expose] public section

noncomputable section
open Filter Finset
namespace FlatSpectrum
open Transfer

/-- Quantitative matrix data at one order, with the Fourier normalization
and the variance bound of the fractional circulant construction. -/
def SeedAt (ρ ε : ℝ) (q : ℕ) : Prop :=
  ∃ B : Mat q, B.IsSymm ∧ (∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) ∧
    total B = ρ * (q : ℝ) ^ 2 ∧
    varianceSum B ≤ Transfer.varianceBound ρ ε (q : ℝ) * (q : ℝ) ^ 2 ∧
    spectralNorm (fluct ρ B) ≤ (1 + 3 * ε) / (1 + ε) * scale ρ * Real.sqrt (q : ℝ)

variable {ρ ε δ : ℝ} {q d D : ℕ}

/-- Label the finite field by vertices without changing row sums, variances,
or the Euclidean operator norm bound. -/
theorem seed_of_kernel {G : Type*} [Field G] [Fintype G] {h : G → ℝ} {ψ : G → ℂ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (he : 0 ≤ ε) (hq : Fintype.card G = q)
    (hp : AdditivePhase ψ) (hh : FractionalKernel ψ ρ ε h) : SeedAt ρ ε q := by
  let e := (Fintype.equivFinOfCardEq hq).symm
  let B : Mat q := Matrix.of fun i j => circulant h (e i) (e j)
  have hcard : orderR G = (q : ℝ) := by rw [orderR, hq]
  refine ⟨B, ?_, fun i j => hh.range (e i - e j), ?_, ?_, ?_⟩
  · ext i j
    exact hh.symmetric (e j) (e i)
  · have hrow (i : Fin q) : ∑ j, B i j = ρ * q := by
      change ∑ j, circulant h (e i) (e j) = _
      rw [Equiv.sum_comp e (circulant h (e i)), (hh.marginals (e i)).1, hcard]
    unfold total
    simp_rw [hrow]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · have hrow (i : Fin q) :
        ∑ j, B i j * (1 - B i j) ≤ varianceBound ρ ε q * q := by
      have hv := (hh.variance_marginals (e i)).1
      have hb := (div_le_iff₀ orderR_pos).mp hv
      rw [hcard] at hb
      exact (Equiv.sum_comp e (fun b => circulant h (e i) b *
        (1 - circulant h (e i) b))).le.trans hb
    unfold varianceSum
    apply (sum_le_sum (s := univ) fun i _ => hrow i).trans
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  · have hb := hh.opNorm hp hρ hρ' he e
    rw [hcard] at hb
    exact hb

/-- The two finite Fourier coefficient requirements. Opposite coefficients
can be assigned conjugate phases. Only the alignment identity is needed here. -/
structure MatchedCoefficients (δ : ℝ) (D : ℕ) (j : Fin d → ℤ) (f g ζ : Fin d → ℂ) : Prop where
  distinct : Function.Injective j
  nonzero : ∀ i, j i ≠ 0
  degree : ∀ i, |j i| ≤ D
  energy : 1 - δ ≤ ∑ i, ‖f i‖ ^ 2
  match_le : ∑ i, |‖f i‖ - ‖g i‖| ≤ δ
  phases : ∀ i, ‖ζ i‖ = 1
  aligned : ∀ i, ‖f i * ζ i - g i‖ = |‖f i‖ - ‖g i‖|

/-- The information needed at one prime. There is no matrix or graph witness
in this predicate. The sampled values are real and satisfy the range conditions
from the matching lemma. The Gauss sums themselves are defined by finite sums. -/
structure CharacterSample {G : Type*} [Field G] [Fintype G]
    (ρ δ : ℝ) (D : ℕ) (j : Fin d → ℤ) (f g ζ : Fin d → ℂ)
    (χ ψ : G → ℂ) (u : G → ℝ) : Prop where
  additive : AdditivePhase ψ
  atZero : χ 0 = 0
  mul : ∀ a b, χ (a * b) = χ a * χ b
  unit : ∀ t, t ≠ 0 → ‖χ t‖ = 1
  highOrder : ∀ m : ℤ, m ≠ 0 → |m| ≤ 4 * D → ∃ a, a ≠ 0 ∧ χ a ^ m ≠ 1
  sample : ∀ t, (u t : ℂ) = ∑ i, f i * evenPower χ j i t
  range : ∀ t, -(1 + δ) * (ρ / sigma ρ) ≤ u t ∧
    u t ≤ (1 + δ) * ((1 - ρ) / sigma ρ)
  target : ∀ a, a ≠ 0 → ‖∑ i, g i * evenPower χ j i a‖ ≤ 1 + δ
  approximation : ∑ i, ‖f i‖ * ‖gamma ψ (evenPower χ j i) - ζ i‖ ≤ δ

/-- The finite theorem also works when the analytic tolerances are smaller
than the tolerance used to scale the final kernel. -/
theorem seed_of_sample {G : Type*} [Field G] [Fintype G]
    {j : Fin d → ℤ} {f g ζ : Fin d → ℂ} {χ ψ : G → ℂ} {u : G → ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (he : 0 ≤ ε) (hδε : δ ≤ ε)
    (hq : Fintype.card G = q) (hm : MatchedCoefficients δ D j f g ζ)
    (hs : CharacterSample ρ δ D j f g ζ χ ψ u) : SeedAt ρ ε q := by
  have hw := EvenModes.ofHighOrder hs.atZero hs.mul hs.unit hs.highOrder
    hm.distinct hm.nonzero hm.degree
  have hp := sigma_pos hρ hρ'
  have hphase := (phase_cost f g ζ (fun i => gamma ψ (evenPower χ j i)) hm.aligned).trans
    (add_le_add hm.match_le hs.approximation)
  apply seed_of_kernel (h := seed ρ ε u) hρ hρ' he hq hs.additive
  apply fractional_circulant (f := f) (g := g) hρ hρ' he hw hs.sample
  · intro t
    obtain ⟨hl, hu⟩ := hs.range t
    constructor
    · exact (mul_le_mul_of_nonneg_right (by linarith : -(1 + ε) ≤ -(1 + δ))
        (div_pos hρ hp).le).trans hl
    · exact hu.trans (mul_le_mul_of_nonneg_right (by linarith : 1 + δ ≤ 1 + ε)
        (div_pos (sub_pos.mpr hρ') hp).le)
  · exact (sub_le_sub_left hδε 1).trans hm.energy
  · intro a ha
    exact (hs.target a ha).trans (by linarith)
  · exact hs.additive.add
  · exact hs.additive.active
  · exact hphase.trans (by linarith)

/-- Remaining analytic existence input. The index set, both coefficient lists
and the target phases are fixed at each accuracy before the prime varies. -/
def AnalyticInput (ρ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
    ∃ (d D : ℕ) (j : Fin d → ℤ) (f g ζ : Fin d → ℂ),
      MatchedCoefficients δ D j f g ζ ∧
      ∀ᶠ q : ℕ in atTop, Nat.Prime q →
        ∃ (G : Type) (_ : Field G) (_ : Fintype G), Fintype.card G = q ∧
          ∃ (χ ψ : G → ℂ) (u : G → ℝ), CharacterSample ρ δ D j f g ζ χ ψ u

theorem seed_of_analytic {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (ha : AnalyticInput ρ)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, Nat.Prime q → SeedAt ρ ε q := by
  let δ := min ε (1 / 8)
  have hd : 0 < δ := lt_min he (by norm_num)
  have hd' : δ < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨d, D, j, f, g, ζ, hm, hs⟩ := ha δ hd hd'
  filter_upwards [hs] with q hq
  intro hprime
  obtain ⟨G, iG, fG, hcard, χ, ψ, u, hw⟩ := hq hprime
  exact seed_of_sample hρ hρ' he.le (min_le_left _ _) hcard hm hw

end FlatSpectrum
