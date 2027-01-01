module

public import FlatSpectrum.Recenter

/-! Prime-order fractional input for the regular graph construction.
Symmetry gives the corresponding column constraints. -/
@[expose] public section
noncomputable section
open Matrix Finset Filter Topology
namespace FlatSpectrum

structure FractionalAt {q : ℕ} (ρ : ℝ) (B : Mat q) (L v : ℝ) : Prop where
  symm : Bᵀ = B
  unit : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1
  rows : ∀ i, ∑ j, B i j = ρ * q
  variance : ∀ i, ∑ j, B i j * (1 - B i j) ≤ v
  spectral : spectralNorm (B - Recenter.J q ρ) ≤ L

def FractionalInput (ρ : ℝ) : Prop :=
  ∃ (B : (q : ℕ) → Mat q) (L v : ℕ → ℝ),
    Tendsto (fun q => L q / √(q : ℝ)) atTop (𝓝 (scale ρ)) ∧
    Tendsto (fun q => v q / (q : ℝ)) atTop (𝓝 0) ∧
    ∀ᶠ q in atTop, q.Prime → FractionalAt ρ (B q) (L q) (v q)

end FlatSpectrum
