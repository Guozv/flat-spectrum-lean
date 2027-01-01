module

public import FlatSpectrum.Theorem

/-!
# Exact matching of coefficient magnitudes

Keep the biased polynomial fixed. Rotate its coefficients toward those
of the balanced polynomial, choosing phases in conjugate pairs. The
ℓ¹ error from approximate matching bounds the uniform change on the circle.
-/
@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace FlatSpectrum
open Transfer (sigma)

/-- Exact matching on a common set of distinct nonzero frequencies.
Both Laurent polynomials are real on the unit circle. -/
theorem matching_exact {ρ ε : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (he : 0 < ε) (he' : ε < 1/4) :
    ∃ (d D : ℕ) (j : Fin d → ℤ) (f g : Fin d → ℂ) (opp : Fin d → Fin d),
      Function.Injective j ∧ (∀ i, j i ≠ 0) ∧ (∀ i, |j i| ≤ D) ∧
      (∀ i, j (opp i) = -j i ∧ f (opp i) = conj (f i) ∧ g (opp i) = conj (g i)) ∧
      1 - ε ≤ ∑ i, ‖f i‖^2 ∧ (∀ i, ‖f i‖ = ‖g i‖) ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        (∃ r : ℝ, (r : ℂ) = ∑ i, f i * z ^ j i ∧
          -(1+ε)*(ρ/sigma ρ) ≤ r ∧ r ≤ (1+ε)*((1-ρ)/sigma ρ)) ∧
        (∃ s : ℝ, (s : ℂ) = ∑ i, g i * z ^ j i ∧ |s| ≤ 1+ε) := by
  obtain ⟨d,D,j,f,g,opp,hj,h0,hD,ho,henergy,hgap,hval⟩ :=
    matchingInput hρ hρ' (ε/2) (half_pos he) (by linarith)
  have hinv : Function.Involutive opp := by
    intro i
    apply hj
    rw [(ho (opp i)).1, (ho i).1, neg_neg]
  choose η hη halign using fun i => Transfer.align (f i) (g i)
  let ζ (i : Fin d) := if 0 < j i then η i else conj (η (opp i))
  let b (i : Fin d) := f i * ζ i
  have hconj (i : Fin d) : b (opp i) = conj (b i) := by
    unfold b ζ
    rw [(ho i).2.1, (ho i).1, hinv i, map_mul]
    rcases lt_or_gt_of_ne (h0 i) with hi | hi
    · rw [ite_eq_left (neg_pos.mpr hi), ite_eq_right hi.not_gt, starRingEnd_self_apply]
    · rw [ite_eq_right (neg_neg_of_pos hi).not_gt, ite_eq_left hi]
  have hdist (i : Fin d) : ‖b i - g i‖ = |‖f i‖ - ‖g i‖| := by
    rcases lt_or_gt_of_ne (h0 i).symm with hi | hi
    · simpa only [b, ζ, ite_eq_left hi] using halign i
    have hp : 0 < j (opp i) := by rw [(ho i).1]; exact neg_pos.mpr hi
    have ha : ‖b (opp i) - g (opp i)‖ = |‖f (opp i)‖ - ‖g (opp i)‖| := by
      simpa only [b, ζ, ite_eq_left hp] using halign (opp i)
    simpa only [hconj, (ho i).2.1, (ho i).2.2, ← map_sub, Complex.norm_conj] using ha
  refine ⟨d,D,j,f,b,opp,hj,h0,hD,fun i => ⟨(ho i).1,(ho i).2.1,hconj i⟩,
    by linarith,?_,?_⟩
  · intro i
    unfold b ζ
    split <;> simp [hη]
  intro z hz
  obtain ⟨⟨r,hr,hl,hu⟩,hg⟩ := hval z hz
  have hs := Transfer.sigma_pos hρ hρ'
  refine ⟨⟨r,hr,(mul_le_mul_of_nonneg_right (by linarith) (div_pos hρ hs).le).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right (by linarith) (div_pos (sub_pos.mpr hρ') hs).le)⟩,
    (∑ i, b i * z ^ j i).re,?_,?_⟩
  · rw [← Complex.conj_eq_iff_re, map_sum]
    apply sum_bij (fun i _ => opp i) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => hinv.injective h) (fun i _ => ⟨opp i,mem_univ _,hinv i⟩)
    intro i _
    rw [hconj, (ho i).1, map_mul, map_zpow₀, ← Complex.inv_eq_conj hz, inv_zpow, zpow_neg]
  · have hdiff : ‖(∑ i, b i * z ^ j i) - ∑ i, g i * z ^ j i‖ ≤ ε/2 := by
      rw [← sum_sub_distrib]
      apply (norm_sum_le _ _).trans
      simpa only [← sub_mul, norm_mul, norm_zpow, hz, one_zpow, mul_one, hdist] using hgap
    apply (Complex.abs_re_le_norm _).trans
    exact (norm_le_norm_sub_add _ (∑ i, g i * z ^ j i)).trans (by linarith)

end FlatSpectrum
