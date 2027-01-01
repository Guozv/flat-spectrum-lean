module

public import FlatSpectrum.FourierSets

/-!
# A generating set in the prescribed prime cyclic group

Every nontrivial additive phase on the field can be indexed by a
nonzero field element. This identifies the finite Fourier sums of the
binary kernel with the usual sums on the prime cyclic group.
-/

@[expose] public section
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace FlatSpectrum
open Transfer Circulant

variable {G : Type*} [Field G] [Fintype G] {ψ : G → ℂ} {p k : ℕ}

private theorem realize_phase (hp : AdditivePhase ψ) {u : G → ℂ}
    (hu : AdditivePhase u) : ∃ l : G, l ≠ 0 ∧ ∀ x, ψ (l * x) = u x := by
  by_contra! hn
  let h (l x : G) := ψ (l*x) * u (-x)
  have hall (l : G) : ∃ t, ψ (l*t) ≠ u t := by
    by_cases hl : l = 0
    · obtain ⟨x,hx⟩ := hu.active
      exact ⟨x,by rw [hl,zero_mul,hp.atZero]; exact Ne.symm hx⟩
    exact hn l hl
  have hz (l : G) : ∑ x, h l x = 0 := by
    obtain ⟨t,ht⟩ := hall l
    have hne : h l t ≠ 1 := by
      intro he
      have hw := congrArg (fun z : ℂ => z * u t) he
      dsimp [h] at hw
      rw [mul_assoc, ← hu.add,neg_add_cancel,hu.atZero,mul_one,one_mul] at hw
      exact ht hw
    apply sum_zero_of_perm (Equiv.addLeft t) hne
    intro x
    change ψ (l * (t + x)) * u (-(t+x)) = (ψ (l*t) * u (-t)) * (ψ (l*x) * u (-x))
    rw [mul_add, hp.add, neg_add,hu.add]
    ring
  have hs : ∑ l, ∑ x, h l x = 0 := by simp [hz]
  rw [sum_comm, Fintype.sum_eq_single (0 : G)] at hs
  · simp [h,hp.atZero,hu.atZero,Fintype.card_ne_zero] at hs
  intro x hx
  simp only [h, ← sum_mul, mul_comm _ x, additive_sum_zero hp.add hp.active hx, zero_mul]

private theorem to_set {b : G → ℝ} {L : ℝ} (hp : AdditivePhase ψ)
    (hc : Fintype.card G = p) (hprime : p.Prime)
    (hu : ∀ x, b x = 0 ∨ b x = 1) (he : ∀ x, b (-x) = b x)
    (hz : b 0 = 0) (hm : ∑ x, b x = k)
    (hf : ∀ l : G, l ≠ 0 → ‖fourier ψ b l‖ ≤ L) :
    ∃ S : Finset (ZMod p), FourierSet p k L S := by
  let : Fact p.Prime := ⟨hprime⟩
  let r := ZMod.ringEquivOfPrime G hprime hc
  let S := univ.filter fun x : ZMod p => b (r x) = 1
  have hb (x : ZMod p) : b (r x) = if b (r x) = 1 then 1 else 0 := by
    rcases hu (r x) with h|h <;> simp [h]
  refine ⟨S,?_,?_,?_,?_⟩
  · apply Nat.cast_inj (R := ℝ) |>.mp
    rw [← hm,← Equiv.sum_comp r.toEquiv b]
    simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv]
    calc
      _ = ∑ x ∈ S, (1 : ℝ) := by simp
      _ = _ := by
        unfold S
        rw [sum_filter]
        exact sum_congr rfl fun x _ => (hb x).symm
  · simp [S,hz]
  · intro x hx
    simpa [S,he] using hx
  intro a ha
  let u (x : G) : ℂ := ZMod.stdAddChar (a * r.symm x)
  have hu' : AdditivePhase u := by
    refine ⟨fun x y => ?_,⟨r 1,?_⟩,fun x => (Gauss.standard_phase p).unit _⟩
    · unfold u
      rw [map_add,mul_add,(Gauss.standard_phase p).add]
    · unfold u
      rw [r.symm_apply_apply,mul_one]
      intro h1
      exact ha (ZMod.injective_stdAddChar (h1.trans (Gauss.standard_phase p).atZero.symm))
  obtain ⟨l,hl,heq⟩ := realize_phase hp hu'
  have he' : fourier ψ b l = ∑ x ∈ S, rootPhase (a * x) := by
    rw [Transfer.fourier, ← Equiv.sum_comp r.toEquiv (fun x => (b x : ℂ) * ψ (l*x))]
    unfold S
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    change (b (r x) : ℂ) * ψ (l*r x) = _
    rw [heq]
    rcases hu (r x) with hx|hx <;> simp [u,hx,rootPhase_eq]
  rw [← he']
  exact hf _ hl

theorem primeFourier : PrimeFourier := by
  intro ρ external hρ hρ' q k hq hadm hk
  obtain ⟨C,hC,hsign⟩ := signingInput
  obtain ⟨ε,hp,he,hw⟩ := kernels hρ hρ'
    (analytic_of_two_inputs hρ hρ' (matchingInput hρ hρ') (gaussInput_of_rojasLeon external)) hq
  refine ⟨fun n => cap C ρ (ε n) (q n) (k n), cap_limit C he hq hk, ?_⟩
  filter_upwards [hadm,hw,hq.eventually (eventually_gt_atTop 2)] with n hn hw' hq'
  obtain ⟨G, field, fin, hcard, ψ, f, hψ, hf⟩ := hw' hn.1
  have hs := hsign G ↥(reps G) (rows ψ)
    (Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun i => i ∈ reps G)))
    (fun r i => (Complex.abs_re_le_norm _).trans_eq (hψ.unit _))
  obtain ⟨b,hb,hbe,hbz,hbm,hbf⟩ :=
    binary_of_kernel hρ hρ' hC hcard hn.1 hq' hψ hf hn.2.1 hn.2.2 hs
  exact to_set hψ hcard hn.1 hb hbe hbz hbm hbf

end FlatSpectrum
