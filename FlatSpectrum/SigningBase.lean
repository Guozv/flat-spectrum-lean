module
public import FlatSpectrum.RealRounding
@[expose] public section
namespace FlatSpectrum
def SigningInput : Prop := ∃ C : ℝ, 0 ≤ C ∧
  ∀ (R I : Type) [Fintype R] [Fintype I] [DecidableEq I] (M : R → I → ℝ),
  Fintype.card I ≤ Fintype.card R → (∀ r i, |M r i| ≤ 1) →
  Discrepancy.Signing M (fun j => C * Real.sqrt (j * Real.log (16 * (Fintype.card R : ℝ) / j)))
end FlatSpectrum
