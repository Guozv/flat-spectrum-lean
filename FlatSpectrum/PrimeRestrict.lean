module

public import FlatSpectrum.PrimeBase
public import FlatSpectrum.HalfRegular
public import FlatSpectrum.Preliminary

/-! Restricting regular prime-order graphs. This route never rounds a
fractional matrix. Regularity makes the removed indicator sufficient for
controlling degree errors in the induced graph. -/
@[expose] public section
noncomputable section
open Matrix Finset WithLp Filter Topology Asymptotics
open scoped Classical
namespace FlatSpectrum
namespace PrimeRestrict

variable {n q k d : ℕ} {L : ℝ}

/-- The leading block applied to the constant vector is the negative of
the corresponding part of the full matrix applied to the omitted indicator. -/
theorem lost_rows (hn : n ≤ q) (A : Mat q) (ha : ∀ i, ∑ j, A i j = 0) :
    Repair.euclidean (restrictMat hn A *ᵥ 1) ≤ spectralNorm A * √((q : ℝ) - n) := by
  let f := Fin.castLE hn
  let S := univ.image f
  let x : Fin q → ℝ := fun j => if j ∈ Sᶜ then 1 else 0
  have hx : Repair.euclidean x = √((q : ℝ) - n) := by
    have hs : S.card = n := by
      rw [show S = univ.image (Fin.castLE hn) from rfl,
        card_image_of_injective _ (Fin.castLE_injective hn),card_univ,Fintype.card_fin]
    simp only [Repair.euclidean,x,ite_pow,one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),
      sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one,card_compl,hs,Fintype.card_fin,
      Nat.cast_sub hn]
  have hi (i : Fin n) : (restrictMat hn A *ᵥ 1) i = -(A *ᵥ x) (f i) := by
    have ht := sum_add_sum_compl S (A (f i))
    rw [ha] at ht
    have he : ∑ j ∈ S, A (f i) j = ∑ j, A (f i) (f j) :=
      sum_image (Fin.castLE_injective hn).injOn
    rw [he] at ht
    apply eq_neg_of_add_eq_zero_left
    simpa only [mulVec,dotProduct,x,restrictMat_apply, Pi.one_apply,mul_one,mul_ite,
      mul_zero,sum_ite_mem,univ_inter] using ht
  rw [← hx]
  apply le_trans _ (Preliminary.action A x)
  apply Real.sqrt_le_sqrt
  simp only [hi, neg_sq]
  rw [← sum_image (g := f) (f := fun i => (A *ᵥ x) i ^ 2) (Fin.castLE_injective hn).injOn]
  exact sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)

theorem regular_rows (G : SimpleGraph (Fin q)) (hq : 0 < q) (hr : G.IsRegularOfDegree d) :
    ∀ i, ∑ j, center d (G.adjMatrix ℝ) i j = 0 := by
  intro i
  have he := SimpleGraph.adjMatrix_mulVec_const_apply (G := G) (v := i) (a := (1 : ℝ))
  change (∑ j, G.adjMatrix ℝ i j * 1) = (G.degree i : ℝ) * 1 at he
  simp only [mul_one,show G.degree i = d from hr i] at he
  change (∑ j, (G.adjMatrix ℝ i j - (d : ℝ) / q)) = 0
  rw [sum_sub_distrib,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr hq).ne',sub_self]

/-- Rounding the prime degree down to an even integer moves the new center
by at most two in absolute row sum. -/
theorem center_shift (hn : n ≤ q) (hn' : 0 < n) (hk : 0 < (k : ℝ) / n)
    (hd : d = budgetDegree ((k : ℝ) / n) q) :
    (n : ℝ) * |(d : ℝ) / q - (k : ℝ) / n| ≤ 2 := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (hn'.trans_le hn)
  have hnq : (n : ℝ) ≤ q := Nat.cast_le.mpr hn
  apply (mul_le_mul_of_nonneg_right hnq (abs_nonneg _)).trans
  conv_lhs => lhs; rw [← abs_of_pos hq]
  rw [← abs_mul,mul_sub,mul_div_cancel₀ _ hq.ne']
  have hu := budgetDegree_le hk q
  have hl := budgetDegree_lower ((k : ℝ) / n) q
  rw [hd]
  apply abs_le.mpr
  constructor <;> linarith


/-- Finite induced-graph bounds. We use the same ordered subset for the
rows and columns, so the restricted graph is simple without further edits. -/
theorem induced (G : SimpleGraph (Fin q)) (hn : n ≤ q) (hn' : 0 < n)
    (hk : 0 < (k : ℝ) / n) (hd : d = budgetDegree ((k : ℝ) / n) q)
    (hr : G.IsRegularOfDegree d) (hL : lambdaStar G d ≤ L) :
    ∃ H : SimpleGraph (Fin n), lambdaStar H k ≤ L + 2 ∧
      Repair.euclidean (Repair.errors H k) ≤ L * √((q : ℝ) - n) + 2 * √(n : ℝ) := by
  let f := Fin.castLE hn
  let H := G.comap f
  let _ : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  let A := center d (G.adjMatrix ℝ)
  let D := Recenter.J n ((d : ℝ) / q - (k : ℝ) / n)
  have he : center k (H.adjMatrix ℝ) = restrictMat hn A + D := by
    ext i j
    have hx : H.adjMatrix ℝ i j = G.adjMatrix ℝ (f i) (f j) := by
      simp [SimpleGraph.adjMatrix_apply,H, SimpleGraph.comap_adj]
    change H.adjMatrix ℝ i j - (k : ℝ) / n =
      (G.adjMatrix ℝ (f i) (f j) - (d : ℝ) / q) + ((d : ℝ) / q - (k : ℝ) / n)
    rw [hx]
    ring
  have hrow (i : Fin n) : ∑ j, |D i j| ≤ 2 := by
    simpa only [D,Recenter.J,of_apply,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      using (show (n : ℝ) * |(d : ℝ) / q - (k : ℝ) / n| ≤ 2 from center_shift hn hn' hk hd)
  have hD := Repair.symmetric_norm D (by norm_num : (0 : ℝ) ≤ 2) rfl hrow
  have hnorm : spectralNorm D ≤ 2 := (Repair.opNorm_bounds _ (by norm_num) hD).2
  refine ⟨H,?_,?_⟩
  · rw [lambdaStar,he]
    exact (spectral_triangle _ _).trans (add_le_add ((restrictMat_norm hn A).trans hL) hnorm)
  · rw [HalfRegular.degree_length H hn',he,Matrix.add_mulVec]
    have hA := lost_rows hn A (regular_rows G (hn'.trans_le hn) hr)
    have ht := hD 1
    rw [show Repair.euclidean (1 : Fin n → ℝ) = √(n : ℝ) by simp [Repair.euclidean]] at ht
    exact (Repair.euclidean_add _ _).trans (add_le_add
      (hA.trans (mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg _))) ht)

theorem degree_limit (q k : ℕ → ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hq : ∀ n, n ≤ q n) (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 ρ)) :
    Tendsto (fun n => (budgetDegree ((k n : ℝ) / n) (q n) : ℝ) / q n)
      atTop (𝓝 ρ) := by
  have hqt : Tendsto q atTop atTop := tendsto_atTop_mono hq tendsto_id
  have hconst : Tendsto (fun n => (2 : ℝ) / q n) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hqt).const_div_atTop 2
  have hl := hk.sub hconst
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hk
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hq' : 0 < (q n : ℝ) := Nat.cast_pos.mpr (hn.trans_le (hq n))
    rw [le_div_iff₀ hq',sub_mul,div_mul_cancel₀ _ hq'.ne']
    exact (budgetDegree_lower _ _).le
  · filter_upwards [eventually_gt_atTop (0 : ℕ),hk.eventually (lt_mem_nhds hρ)] with n hn hkn
    exact (div_le_iff₀ (Nat.cast_pos.mpr (hn.trans_le (hq n)))).mpr (budgetDegree_le hkn _)


end PrimeRestrict

/-- Nearby regular prime orders suffice for every admissible degree
sequence. No estimate for rounding fractional matrices enters this proof. -/
theorem preliminary_of_prime {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (hp : PrimeInput ρ) :
    PreliminaryInput ρ := by
  intro k _ hk
  obtain ⟨q,hnq,prime,hq⟩ := nearby_primes
  let d (n : ℕ) := budgetDegree ((k n : ℝ) / n) (q n)
  have hk' := hk.eventually (lt_mem_nhds hρ)
  have hd : ∀ᶠ n in atTop, n ≤ q n ∧ (q n).Prime ∧ d n < q n ∧ Even (d n) := by
    filter_upwards [hk',hk.eventually (gt_mem_nhds hρ')] with n hlo hhi
    exact ⟨hnq n,prime n,budgetDegree_lt hlo hhi (prime n).pos,even_two_mul _⟩
  obtain ⟨G,L,hG,hL⟩ := hp q d hd hq (PrimeRestrict.degree_limit q k hρ hnq hk)
  have hL' : Tendsto (fun n => L n / √(n : ℝ)) atTop (𝓝 (scale ρ)) := by
    have ht := hL.mul hq.sqrt
    rw [Real.sqrt_one,mul_one] at ht
    apply ht.congr'
    exact Eventually.of_forall fun n => by
      have hn := (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (prime n).pos)).ne'
      simp only [Real.sqrt_div (Nat.cast_nonneg _),← mul_div_assoc,div_mul_cancel₀ _ hn]
  have hgap : Tendsto (fun n => √(((q n : ℝ) - n) / n)) atTop (𝓝 0) := by
    have ht := (hq.sub_const 1).sqrt
    rw [sub_self,Real.sqrt_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [sub_div,div_self (Nat.cast_pos.mpr hn).ne']
  have hi : Tendsto (fun n : ℕ => (2 : ℝ) / √(n : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 2
  let R (n : ℕ) := L n * √(((q n : ℝ) - n) / n) + 2
  have hR : Tendsto (fun n => R n / √(n : ℝ)) atTop (𝓝 0) := by
    have ht := (hL'.mul hgap).add hi
    rw [mul_zero,add_zero] at ht
    apply ht.congr'
    exact Eventually.of_forall fun n => by simp only [R,add_div,div_mul_eq_mul_div]
  let P (n : ℕ) (H : SimpleGraph (Fin n)) :=
    lambdaStar H (k n) ≤ L n + 2 ∧
      Repair.euclidean (Repair.errors H (k n)) ≤ R n * √(n : ℝ)
  have he : ∀ᶠ n in atTop, ∃ H, P n H := by
    filter_upwards [hG,hk',eventually_gt_atTop (0 : ℕ)] with n hg hkn hn
    obtain ⟨H,hs,hb⟩ := PrimeRestrict.induced (G n) (hnq n) hn hkn rfl hg.1 hg.2
    refine ⟨H,hs,hb.trans_eq ?_⟩
    have hqn : (n : ℝ) ≤ q n := Nat.cast_le.mpr (hnq n)
    have hr := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn)
    unfold R
    rw [add_mul,Real.sqrt_div (sub_nonneg.mpr hqn),mul_assoc,
      div_mul_cancel₀ _ hr.ne']
  let H : GraphSeq := fun n => if h : ∃ G, P n G then h.choose else ⊥
  have hH : ∀ᶠ n in atTop, P n (H n) := by
    filter_upwards [he] with n he'
    rw [show H n = he'.choose by simp [H,he']]
    exact he'.choose_spec
  refine ⟨H,fun n => L n + 2,?_,Preliminary.errors_small H k R hR
    (hH.mono fun _ h => h.2),hH.mono fun _ h => h.1⟩
  simpa only [add_div,add_zero] using hL'.add hi

theorem regular_of_prime {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (hp : PrimeInput ρ)
    (k : ℕ → ℕ) (hadm : ∀ᶠ n in atTop, k n < n ∧ Even (n * k n))
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 ρ)) : RegularConclusion ρ k :=
  regular_from_preliminary hρ hρ' (preliminary_of_prime hρ hρ' hp) k hadm hk

end FlatSpectrum

