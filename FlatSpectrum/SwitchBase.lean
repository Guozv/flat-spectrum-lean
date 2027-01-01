module
public import FlatSpectrum.Regular

/-! Per-step witness for a signed alternating path. Both requests can be at one vertex. -/
@[expose] public section
namespace FlatSpectrum.Repair
open Matrix Finset
open scoped Classical

structure Switch {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) (p q : Bool)
    (S : Finset (Fin n)) where
  G' : SimpleGraph (Fin n)
  X : Mat n
  Z : Mat n
  changes : G'.adjMatrix ℝ - G.adjMatrix ℝ = X + Xᵀ + Z
  degrees : ∀ i, (G'.degree i : ℝ) - G.degree i =
    (if i = a then (if p then -1 else 1) else 0) + (if i = b then (if q then -1 else 1) else 0)
  rows : ∀ i, ∑ j, |X i j| = (if i = a then 1 else 0) + (if i = b then 1 else 0)
  distinct : ∀ j, ∑ i, |X i j| ≤ 1
  outsideX : ∀ j, j ∉ S → ∀ i, X i j = 0
  symmetric : Zᵀ = Z
  internalStep : ∀ i, ∑ j, |Z i j| ≤ 2
  outsideZ : ∀ i, i ∉ S → ∀ j, Z i j = 0
  totalZ : ∑ i, ∑ j, |Z i j| ≤ 4

end FlatSpectrum.Repair
