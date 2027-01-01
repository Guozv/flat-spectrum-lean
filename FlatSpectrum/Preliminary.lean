module

public import FlatSpectrum.FractionalBase
public import FlatSpectrum.Primes
public import FlatSpectrum.Paths

/-! Operator and degree estimates used when restricting a regular graph. -/
@[expose] public section
noncomputable section
open Matrix Finset WithLp Filter Topology Asymptotics
open scoped Classical
namespace FlatSpectrum

namespace Preliminary
variable {n : ℕ}

theorem action (Y : Mat n) (x : Fin n → ℝ) :
    Repair.euclidean (Y *ᵥ x) ≤ spectralNorm Y * Repair.euclidean x := by
  have h := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Y)).le_opNorm (toLp 2 x)
  change ‖toLp 2 (Y *ᵥ x)‖ ≤ spectralNorm Y * ‖toLp 2 x‖ at h
  rw [← Repair.euclidean_eq, ← Repair.euclidean_eq] at h
  exact h

theorem errors_small (G : GraphSeq) (k : ℕ → ℕ) (R : ℕ → ℝ)
    (hR : Tendsto (fun n => R n / √(n : ℝ)) atTop (𝓝 0))
    (hG : ∀ᶠ n in atTop, Repair.euclidean (Repair.errors (G n) (k n)) ≤ R n * √(n : ℝ)) :
    (fun n => ∑ i, degreeError G k n i ^ 2) =o[atTop] (fun n => (n : ℝ) ^ 2) := by
  have he : Tendsto (fun n => Repair.euclidean (degreeError G k n) / n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR
    · exact Eventually.of_forall fun _ => div_nonneg (Repair.euclidean_nonneg _)
        (Nat.cast_nonneg _)
    filter_upwards [hG,eventually_gt_atTop (0 : ℕ)] with n hg hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hr := Real.sqrt_pos_of_pos hn'
    apply (div_le_div_of_nonneg_right hg hn'.le).trans_eq
    rw [div_eq_div_iff hn'.ne' hr.ne',mul_assoc,Real.mul_self_sqrt hn'.le]
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact fun h => False.elim ((pow_ne_zero 2 (Nat.cast_pos.mpr hn).ne') h)
  simpa only [div_pow,Repair.euclidean_sq,zero_pow (by decide : (2:ℕ) ≠ 0)] using he.pow 2

end Preliminary
end FlatSpectrum
