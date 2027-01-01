module

public import FlatSpectrum.Regular

/-! Prime-order input indexed by the requested orders. Coincident primes
can be assigned different degrees at different indices. -/
@[expose] public section
noncomputable section
open Filter Topology
open scoped Classical
namespace FlatSpectrum

def PrimeInput (ρ : ℝ) : Prop :=
  ∀ q k : ℕ → ℕ, (∀ᶠ n in atTop, n ≤ q n ∧ (q n).Prime ∧ k n < q n ∧ Even (k n)) →
    Tendsto (fun n => (q n : ℝ) / n) atTop (𝓝 1) →
    Tendsto (fun n => (k n : ℝ) / q n) atTop (𝓝 ρ) →
    ∃ (G : (n : ℕ) → SimpleGraph (Fin (q n))) (L : ℕ → ℝ),
      (∀ᶠ n in atTop, (G n).IsRegularOfDegree (k n) ∧ lambdaStar (G n) (k n) ≤ L n) ∧
      Tendsto (fun n => L n / √(q n : ℝ)) atTop (𝓝 (scale ρ))

end FlatSpectrum
