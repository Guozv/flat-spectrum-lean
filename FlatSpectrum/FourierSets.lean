module

public import FlatSpectrum.Theorem

/-! The Fourier convention and the generating sets for prime-order circulants. -/
@[expose] public section
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace FlatSpectrum

/-- The zero-order branch only totalizes expressions before eventual primality. -/
def rootPhase {p : ℕ} (x : ZMod p) : ℂ :=
  if h : NeZero p then @ZMod.stdAddChar p h x else 1

theorem rootPhase_eq {p : ℕ} [NeZero p] (x : ZMod p) :
    rootPhase x = ZMod.stdAddChar x := by
  unfold rootPhase
  exact dite_eq_left (inferInstance : NeZero p)

/-- Fourier sums here have no normalization. -/
structure FourierSet (p k : ℕ) (L : ℝ) (S : Finset (ZMod p)) : Prop where
  card : S.card = k
  zero : 0 ∉ S
  symm : ∀ x, x ∈ S → -x ∈ S
  bound : ∀ a : ZMod p, a ≠ 0 → ‖∑ x ∈ S, rootPhase (a*x)‖ ≤ L

def PrimeFourier : Prop :=
  ∀ {ρ : ℝ}, RojasLeon → 0 < ρ → ρ < 1 → ∀ (q k : ℕ → ℕ), Tendsto q atTop atTop →
    (∀ᶠ n in atTop, (q n).Prime ∧ k n < q n ∧ Even (k n)) →
    Tendsto (fun n => (k n : ℝ) / q n) atTop (𝓝 ρ) →
    ∃ L : ℕ → ℝ, Tendsto (fun n => L n / √(q n : ℝ)) atTop (𝓝 (scale ρ)) ∧
      ∀ᶠ n in atTop, ∃ S : Finset (ZMod (q n)), FourierSet (q n) (k n) (L n) S

end FlatSpectrum
