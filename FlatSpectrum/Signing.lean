module

public import FlatSpectrum.Packing
public import FlatSpectrum.TailCost

/-! An elementary signing argument. Two signs with the same rounded row
sums differ on at least one eighth of the columns. On the rest, recurse.
No partial coloring or probabilistic existence theorem is assumed. -/
@[expose] public section
noncomputable section
namespace FlatSpectrum.Spencer
open Finset Real
open scoped Classical

variable {R I : Type} [Fintype R] [Fintype I]

def sizeCost (m h : ℝ) := √(h * log (16*m/h))

theorem recursive_cost {m h k : ℝ} (hh : 0 < h) (hm : h ≤ m) (hk : 0 ≤ k)
    (hk' : 8*k ≤ 7*h) :
    sizeCost m k ≤ (31/32) * sizeCost m h := by
  rcases hk.eq_or_lt with rfl | hkp
  · unfold sizeCost
    rw [zero_mul, Real.sqrt_zero]
    positivity
  have hp := hh.trans_le hm
  have hl := log_two hh hm
  have he : log (16*m/k) = log (16*m/h) + log (h/k) := by
    rw [log_div (by positivity) hkp.ne',log_div (by positivity) hh.ne',log_div hh.ne' hkp.ne']
    ring
  have hd : k * log (h/k) ≤ h - k := by
    have ht := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hh hkp)) hk
    rwa [mul_sub,mul_div_cancel₀ _ hkp.ne',mul_one] at ht
  unfold sizeCost
  apply Real.sqrt_le_left (by positivity) |>.mpr
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hh.le (by linarith : 0 ≤ log (16*m/h))),he]
  linarith only [hd, hk', hh, mul_nonneg (sub_nonneg.mpr hk')
    (sub_nonneg.mpr hl),mul_nonneg hh.le (sub_nonneg.mpr hl)]

private def diffSign (a b : Bool) : ℤ := (if a then 1 else 0) - (if b then 1 else 0)

private theorem diffSign_cast (a b : Bool) :
    (diffSign a b : ℝ) = (sign a - sign b) / 2 := by
  cases a <;> cases b <;> norm_num [sign,diffSign]

private theorem diffSign_ne (a b : Bool) :
    diffSign a b ≠ 0 ↔ a ≠ b := by cases a <;> cases b <;> norm_num [diffSign]

omit [Fintype I] in
theorem partial_sign (M : R → I → ℝ) (hM : ∀ r i, |M r i| ≤ 1)
    (S : Finset I) (hs : 0 < S.card) (hm : S.card ≤ Fintype.card R) :
    ∃ p : I → ℤ, (∀ i, i ∉ S → p i = 0) ∧ (∀ i, p i = 0 ∨ p i = 1 ∨ p i = -1) ∧
      S.card ≤ 8 * (S.filter fun i => p i ≠ 0).card ∧
      ∀ r, |∑ i ∈ S, M r i * (p i : ℝ)| ≤ 6 * sizeCost (Fintype.card R) S.card := by
  have hi : 0 < Fintype.card ↥S := by rw [Fintype.card_coe]; exact hs
  obtain ⟨c,t,hc,ht,he,hb,hb',hco⟩ := price_param
    (Nat.cast_pos.mpr hi) (Nat.cast_le.mpr (show Fintype.card ↥S ≤ Fintype.card R by simpa))
  let N (r : R) (i : ↥S) := M r i
  have hN (r i) : |N r i| ≤ 1 := hM _ _
  obtain ⟨s,u,hv,hd⟩ := packing (fun w r => bin c t (value (N r) w)) c hi hc hb hb'
    (all_prices hc he N hN hb)
  let p (i : I) := if h : i ∈ S then diffSign (s ⟨i,h⟩) (u ⟨i,h⟩) else 0
  have hp (i : ↥S) : p i = diffSign (s i) (u i) := by simp [p,i.property]
  refine ⟨p,fun i h => by simp [p,h],?_,?_,?_⟩
  · intro i
    by_cases h : i ∈ S
    · rw [hp ⟨i,h⟩]
      unfold diffSign
      split_ifs <;> norm_num
    · exact .inl (by simp [p,h])
  · have hh : (univ.filter fun i : ↥S => s i ≠ u i).card =
        (S.filter fun i => p i ≠ 0).card := by
      rw [card_filter,card_filter, sum_subtype (p := fun i => i ∈ S) (F := (inferInstance : Fintype ↥S)) S (fun _ => Iff.rfl)
        (fun i => if p i ≠ 0 then 1 else 0)]
      simp only [hp,diffSign_ne]
    rw [hh,Fintype.card_coe] at hd
    exact hd
  · intro r
    have hval : ∑ i ∈ S, M r i * (p i : ℝ) = (value (N r) s - value (N r) u)/2 := by
      rw [sum_subtype (p := fun i => i ∈ S) (F := (inferInstance : Fintype ↥S)) S (fun _ => Iff.rfl),value,value,← sum_sub_distrib,div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun i _ => by rw [hp i,diffSign_cast]; unfold N; ring
    rw [hval]
    rw [Fintype.card_coe] at hco
    exact (same_bin hc ht (congrFun hv r)).trans hco

/-- Each call signs at least 1/8 of the current columns. The logarithm
grows as columns are removed, but the total cost contracts geometrically. -/
theorem sign_subset [DecidableEq I] (M : R → I → ℝ) (hM : ∀ r i, |M r i| ≤ 1)
    (hm : Fintype.card I ≤ Fintype.card R) (S : Finset I) :
    ∃ s : I → ℤ, (∀ i, if i ∈ S then s i = 1 ∨ s i = -1 else s i = 0) ∧
      ∀ r, |∑ i ∈ S, M r i * (s i : ℝ)| ≤ 192 * sizeCost (Fintype.card R) S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h0 : S = ∅
    · subst S
      exact ⟨fun _ => 0,by simp,by simp [sizeCost]⟩
    have hs := card_pos.mpr (ne_empty_iff_nonempty.mp h0)
    have hb := (card_le_univ S).trans hm
    obtain ⟨p,hp,hp',hsize,hrow⟩ := partial_sign M hM S hs hb
    let T := S.filter (fun i => p i = 0)
    have hsub : T ⊆ S := filter_subset _ _
    have hcount : 8*T.card ≤ 7*S.card := by
      have h := card_filter_add_card_filter_not (s := S) fun i => p i = 0
      change 8*(S.filter (fun i => p i = 0)).card ≤ _
      have he : (S.filter fun i => ¬p i = 0).card = (S.filter fun i => p i ≠ 0).card := by
        congr 1
      omega
    have hlt : T ⊂ S := ⟨hsub,fun he => by have := card_le_card he; omega⟩
    obtain ⟨s,hse,hsr⟩ := ih T hlt
    refine ⟨fun i => p i + s i,?_,?_⟩
    · intro i
      have hx := hse i
      by_cases hi : i ∈ S
      · by_cases hz : p i = 0
        · simpa [T,hi,hz] using hx
        · simp [T,hz] at hx
          simpa [hi,hx] using (hp' i).resolve_left hz
      · have hni : i ∉ T := fun h => hi (hsub h)
        simp [hni] at hx
        simp [hi,hp i hi,hx]
    · intro r
      have hc := recursive_cost (Nat.cast_pos.mpr hs) (Nat.cast_le.mpr hb)
        (Nat.cast_nonneg T.card) (by exact_mod_cast hcount)
      have eq : ∑ i ∈ T, M r i * (s i : ℝ) = ∑ i ∈ S, M r i * (s i : ℝ) := by
        apply sum_subset hsub
        intro i _ h
        have ht := hse i
        simp [h] at ht
        simp [ht]
      simp only [Int.cast_add,mul_add,sum_add_distrib,← eq]
      apply (abs_add_le _ _).trans
      linarith only [hrow r,hsr r,hc]

end FlatSpectrum.Spencer

namespace FlatSpectrum

/-- A signing constant obtained without a partial-coloring oracle. -/
theorem signingInput : SigningInput := by
  refine ⟨192,by norm_num,?_⟩
  intro R I fR fI dI M hm hb S
  obtain ⟨s, hs, hr⟩ := Spencer.sign_subset M hb hm S
  refine ⟨s,hs,?_⟩
  intro r
  rw [← Finset.sum_subset (Finset.subset_univ S) (f := fun i => M r i * (s i : ℝ))
    (fun i _ hi => by have := hs i; rw [ite_eq_right hi] at this; simp [this])]
  exact hr r

end FlatSpectrum
