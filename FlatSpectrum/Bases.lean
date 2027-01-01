module
public import FlatSpectrum.Wave

/-! Select one representative of each pair of opposite frequencies. -/
@[expose] public section
noncomputable section
namespace FlatSpectrum.Matching
open Transfer (sigma sigma_pos)
open Finset
open scoped ComplexConjugate Classical
variable {I M : Type*}

def positive (S : Finset I) (h : I → ℤ) : Finset I := S.filter (fun a => 0 < h a)

private theorem halves [AddCommGroup I] (S : Finset I) (h : I → ℤ)
    (hs : ∀ a ∈ S, -a ∈ S ∧ h a ≠ 0) (hn : ∀ a, h (-a) = -h a)
    {E : Type*} [AddCommMonoid E] (f : I → E) :
    ∑ i ∈ S, f i = ∑ i : ↥(positive S h), f i + ∑ i : ↥(positive S h), f (-i.val) := by
  let P := positive S h
  let Q := S.filter (fun a => ¬ 0 < h a)
  have aux : ∑ i ∈ P, f (-i) = ∑ i ∈ Q, f i := by
    refine sum_bij (fun a _ => -a) ?_ (fun _ _ _ _ hh => neg_injective hh) ?_ (fun _ _ => rfl)
    · intro a ha
      obtain ⟨hs',h'⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(hs _ hs').1,by rw [hn]; omega⟩
    · intro a ha
      obtain ⟨hs',h'⟩ := mem_filter.mp ha
      have ha' := hs _ hs'
      refine ⟨-a, mem_filter.mpr ⟨ha'.1,?_⟩, neg_neg a⟩
      rw [hn]
      omega
  rw [← Finset.sum_subtype P (fun _ => Iff.rfl) f,
    ← Finset.sum_subtype P (fun _ => Iff.rfl) (fun i => f (-i)),aux]
  exact (sum_filter_add_sum_filter_not S _ f).symm

private theorem half_mass [AddCommGroup I] (S : Finset I) (h : I → ℤ)
    (c : I → ℂ) (hs : ∀ a ∈ S, -a ∈ S ∧ h a ≠ 0) (hn : ∀ a, h (-a) = -h a)
    (hc : ∀ i ∈ S, c (-i) = conj (c i)) (he : ∑ i ∈ S, ‖c i‖ ^ 2 = 1) :
    ∑ i : ↥(positive S h), 2 * ‖c i‖^2 = 1 := by
  rw [← he, halves S h hs hn (fun i => ‖c i‖^2), ← mul_sum,two_mul]
  congr 1
  exact sum_congr rfl fun i _ => by rw [hc _ (mem_filter.mp i.property).1,Complex.norm_conj]

private theorem half_eval [AddCommGroup I] (S : Finset I) (h : I → ℤ)
    (hs : ∀ a ∈ S, -a ∈ S ∧ h a ≠ 0) (hn : ∀ a, h (-a) = -h a)
    (f : I → ℂ) (hh : ∀ a ∈ S, f (-a) = conj (f a)) :
    (∑ i ∈ S, f i) = ↑(2 * (∑ i : ↥(positive S h), f i).re) := by
  rw [halves S h hs hn, ← Complex.add_conj,map_sum]
  congr 1
  exact sum_congr rfl fun i _ => hh _ (mem_filter.mp i.property).1

structure First (ρ δ : ℝ) (A : Type) [Fintype A] where
  a : A → ℤ
  u : A → ℂ
  inj : Function.Injective a
  pos : ∀ i, 0 < a i
  nz : ∀ i, u i ≠ 0
  mass : ∑ i, 2*‖u i‖^2 = 1
  eval : ∀ z : ℂ, ‖z‖ = 1 →
    2 * (∑ i, u i * z ^ a i).re ∈ Set.Icc (-(1+δ)*(ρ/sigma ρ)) ((1+δ)*((1-ρ)/sigma ρ))

structure Second (δ : ℝ) (B M : Type) [Fintype B] [Fintype M] where
  b : B → M → ℤ
  v : B → ℂ
  inj : Function.Injective b
  axis : M
  pos : ∀ i, 0 < b i axis
  prim : ∀ i, content (b i) = 1
  nz : ∀ i, v i ≠ 0
  mass : ∑ i, 2*‖v i‖^2 = 1
  eval : ∀ (p q : M → ℤ) (z t : ℂ), ‖z‖ = 1 → ‖t‖ = 1 →
    2 * (∑ i, v i * (z ^ dot (b i) p * t ^ dot (b i) q)).re ∈ Set.Icc (-(1+δ)) (1+δ)

theorem first_exists {ρ δ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (hd : 0 < δ) :
    ∃ (A : Type) (_ : Fintype A), Nonempty (First ρ δ A) := by
  obtain ⟨S,c,hz,hc,he,hr⟩ := biased_poly hρ hρ' hd
  have hs (i : ℤ) (hi : i ∈ S) : -i ∈ S ∧ i ≠ 0 :=
    ⟨(hc i hi).1,fun h => hz (h ▸ hi)⟩
  let A := ↥(positive S id)
  refine ⟨A,inferInstance,⟨⟨Subtype.val,fun i => c i,Subtype.val_injective,
    fun i => (mem_filter.mp i.property).2,fun i => (hc _ (mem_filter.mp i.property).1).2.2,
    half_mass S id c hs (fun _ => rfl) (fun i hi => (hc i hi).2.1) he,?_⟩⟩⟩
  intro z h
  obtain ⟨r,hr',hl,hu⟩ := hr z h
  have hcj (i : ℤ) (hi : i ∈ S) : c (-i) * z ^ (-i) = conj (c i * z ^ i) := by
    rw [(hc _ hi).2.1,map_mul,map_zpow₀, ← Complex.inv_eq_conj h]
    simp
  rw [half_eval S id hs (fun _ => rfl) (fun i => c i * z ^ i) hcj] at hr'
  exact Complex.ofReal_injective hr' ▸ (show r ∈ Set.Icc _ _ from ⟨hl,hu⟩)

variable [Fintype M]

private theorem char_prod (p b : M → ℤ) (z : ℂ) (hz : ‖z‖ = 1) :
    (∏ i, (z ^ p i) ^ b i) = z ^ dot b p := by
  have h0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  unfold dot
  induction (univ : Finset M) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,ih,zpow_add₀ h0,← zpow_mul,mul_comm (p i)]

theorem second_of_primitive {δ : ℝ} {m : ℕ}
    (S : Finset (Fin m → ℤ)) (c : (Fin m → ℤ) → ℂ) (i₀ : Fin m)
    (hb : ∀ b ∈ S, b i₀ ≠ 0 ∧ content b = 1 ∧ -b ∈ S ∧ c (-b) = conj (c b) ∧ c b ≠ 0)
    (he : (∑ b ∈ S, ‖c b‖ ^ 2) = 1)
    (hr : ∀ z : Fin m → ℂ, (∀ i, ‖z i‖ = 1) →
      ‖∑ b ∈ S, c b * ∏ i, z i ^ (b i)‖ ≤ 1+δ) :
    ∃ (B : Type) (_ : Fintype B), Nonempty (Second δ B (Fin m)) := by
  let axis := fun b : Fin m → ℤ => b i₀
  let B := ↥(positive S axis)
  have hs (b) (h : b ∈ S) := And.intro (hb b h).2.2.1 (hb b h).1
  have hc (b) (h : b ∈ S) := (hb b h).2.2.2.1
  refine ⟨B,inferInstance,⟨⟨Subtype.val,fun i => c i,Subtype.val_injective,i₀,
    fun i => (mem_filter.mp i.property).2, fun i => (hb _ (mem_filter.mp i.property).1).2.1,
    fun i => (hb _ (mem_filter.mp i.property).1).2.2.2.2,
    half_mass S axis c hs (fun _ => rfl) hc he,?_⟩⟩⟩
  intro p q z t hz ht
  let y (i) := z ^ p i * t ^ q i
  have hy (i) : ‖y i‖ = 1 := by simp [y,norm_zpow,hz,ht]
  let f (b : Fin m → ℤ) := c b * (z ^ dot b p * t ^ dot b q)
  have hsum : ∑ b ∈ S, c b * ∏ i, y i ^ b i = ∑ b ∈ S, f b := by
    apply sum_congr rfl
    intro b _
    simp only [f,y,mul_zpow,prod_mul_distrib,char_prod _ _ _ hz,char_prod _ _ _ ht]
  have hconj (b) (h : b ∈ S) : f (-b) = conj (f b) := by
    simp [f,dot,hc _ h,map_zpow₀,← Complex.inv_eq_conj hz,← Complex.inv_eq_conj ht]
  have hv := hr _ hy
  rw [hsum, half_eval S axis hs (fun _ => rfl) f hconj,Complex.norm_real,Real.norm_eq_abs] at hv
  exact abs_le.mp hv

end FlatSpectrum.Matching
