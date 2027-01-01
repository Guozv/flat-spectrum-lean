module

public import FlatSpectrum.Bases
public import FlatSpectrum.ExchangeMass
public import FlatSpectrum.Primitive

/-! Exchanging two Fourier spectra and projecting to one variable. -/

@[expose] public section
noncomputable section
namespace FlatSpectrum.Matching
open Transfer (sigma sigma_pos)
open Finset Real
open scoped Classical ComplexConjugate

private theorem polar {x : ℂ} (hx : ‖x‖ = 1) :
    ∃ r ∈ Set.Ico (0 : ℝ) 1, Complex.exp (↑(2 * π * r : ℝ) * Complex.I) = x := by
  have he := Complex.norm_mul_exp_arg_mul_I x
  rw [hx,Complex.ofReal_one,one_mul] at he
  let t := x.arg / (2 * π)
  have ht : 2 * π * t = x.arg := mul_div_cancel₀ _ (by positivity)
  have hi : 0 < 2 * π := by positivity
  by_cases h : 0 ≤ t
  · exact ⟨t,⟨h,(div_lt_iff₀ hi).mpr (by linarith [Complex.arg_le_pi x,pi_pos])⟩,
      by rw [ht, he]⟩
  · have hl : -1 < t := (lt_div_iff₀ hi).mpr (by linarith [Complex.neg_pi_lt_arg x,pi_pos])
    refine ⟨t+1,⟨by linarith,by linarith⟩,?_⟩
    rw [mul_add,ht,mul_one,Complex.ofReal_add,add_mul,Complex.exp_add,he]
    simp [Complex.exp_two_pi_mul_I]

variable {A B M : Type} [Fintype A] [Fintype B] [Fintype M]
variable {ρ δ : ℝ}

def carr (U : First ρ δ A) (V : Second δ B M) (i : (A × B) × ℤ) : Option M → ℤ
  | none => i.2
  | some j => U.a i.1.1 * V.b i.1.2 j

theorem carr_inj (U : First ρ δ A) (V : Second δ B M) : Function.Injective (carr U V) := by
  rintro ⟨⟨a,b⟩,k⟩ ⟨⟨a',b'⟩,k'⟩ h
  have ht : k = k' := congrFun h none
  have hp (j : M) : U.a a * V.b b j = U.a a' * V.b b' j := congrFun h (some j)
  have ha := U.pos a
  have ha' := U.pos a'
  have hq := frequency_unique (a := (U.a a).toNat) (a' := (U.a a').toNat)
    (by omega) (V.prim b) (V.prim b') (by
      intro j
      rw [Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg ha'.le,hp])
  have : a = a' := U.inj (by omega)
  have : b = b' := V.inj hq.2
  congr

theorem carr_sep (U : First ρ δ A) (V : Second δ B M) (i j) :
    carr U V i ≠ -carr U V j := by
  intro he
  have h : U.a i.1.1 * V.b i.1.2 V.axis = -(U.a j.1.1 * V.b j.1.2 V.axis) :=
    congrFun he (some V.axis)
  linarith only [h,mul_pos (U.pos i.1.1) (V.pos i.1.2),mul_pos (U.pos j.1.1) (V.pos j.1.2)]

theorem carr_dot (U : First ρ δ A) (V : Second δ B M) (a b k) (l : Option M → ℤ) :
    dot (carr U V ((a,b),k)) l = l none * k + U.a a * dot (V.b b) (l ∘ some) := by
  simp only [dot,Fintype.sum_option,carr,Function.comp_apply,mul_sum]
  rw [mul_comm k]
  simp only [mul_assoc]

def drift (U : First ρ δ A) (V : Second δ B M) (ξ : M → ℤ) (a : A) (b : B) : ℝ :=
  (U.a a : ℝ) * (dot (V.b b) ξ : ℝ)

def phase (T : ℝ) := Complex.exp (↑T * Complex.I)

theorem phase_unit (T : ℝ) : ‖phase T‖ = 1 := Complex.norm_exp_ofReal_mul_I T

theorem phase_mul_int (T : ℝ) (a : ℤ) : phase (T*a) = phase T ^ a := by
  unfold phase
  rw [← Complex.exp_intCast_mul]
  push_cast
  congr 1
  ring

private theorem slice (U : First ρ δ A) (V : Second δ B M) {χ : ℝ → ℝ} (hχ : ChirpWindow χ)
    (a b) (u : ℂ) {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) (h1 : t + L ≤ 1)
    (T : ℝ) (l : Option M → ℤ) {x : ℂ} (hx : ‖x‖ = 1)
    {r : ℝ} (hr : r ∈ Set.Ico (0:ℝ) 1)
    (hr' : Complex.exp (↑(2 * π * r : ℝ) * Complex.I) = x ^ l none) :
    (∑' k, chirpCoeff (fun y => χ y) u L t T k * x ^ dot (carr U V ((a,b),k)) l) =
      u * (χ ((r-t)/L) : ℂ) * phase (π * L * T * ((r-t)/L)^2) *
        x ^ (U.a a * dot (V.b b) (l ∘ some)) := by
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have h := hχ.reconstruct u hL ht h1 T hr
  rw [hr'] at h
  simp_rw [carr_dot,zpow_add₀ hn,zpow_mul x (l none),← mul_assoc]
  rw [tsum_mul_right,h]
  rfl

private theorem left_phase (a b c : ℤ) (r s : ℝ) (x : ℂ) :
    phase (r * (s * ((a : ℝ)*b))) * x ^ (a*c) =
      (phase (r*(s*b)) * x ^ c) ^ a := by
  rw [show r*(s*((a:ℝ)*b)) = r*(s*b)*a by ring,phase_mul_int,
    mul_zpow,mul_comm a c,zpow_mul]

private theorem right_phase (a b c : ℤ) (r s : ℝ) (x : ℂ) :
    phase (r * (s * ((a : ℝ)*b))) * x ^ (a*c) =
      (x ^ a) ^ c * (phase (r*(s*a))) ^ b := by
  rw [show r*(s*((a:ℝ)*b)) = r*(s*a)*b by ring,phase_mul_int,
    zpow_mul,mul_comm]

def width (v : ℂ) := 2 * ‖v‖ ^ 2
theorem width_pos {v : ℂ} (hv : v ≠ 0) : 0 < width v := by unfold width; positivity

def beta (r t L : ℝ) := π * L * ((r-t)/L)^2

private theorem left_bound (U : First ρ δ A) (V : Second δ B M)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hd : 0 < δ)
    {χ : ℝ → ℝ} (hχ : ChirpWindow χ) (t : B → ℝ)
    (ht : ∀ b, 0 ≤ t b ∧ t b + width (V.v b) ≤ 1)
    (ht' : ∀ r a b, r ∈ Set.Ioo (t a) (t a + width (V.v a)) →
      r ∈ Set.Ioo (t b) (t b + width (V.v b)) → a = b)
    (ξ : M → ℤ) (N : ℕ) (l : Option M → ℤ) (x : ℂ) (hx : ‖x‖ = 1) :
    2 * (series (carr U V) (leftCoeff χ U.u V.v t (drift U V ξ) N) l x).re ∈
    Set.Icc (-(1+δ)*(ρ/sigma ρ)) ((1+δ)*((1-ρ)/sigma ρ)) := by
  obtain ⟨r,hr,hr'⟩ := polar (show ‖x ^ l none‖ = 1 by rw [norm_zpow,hx,one_zpow])
  let R (b : B) := beta r (t b) (width (V.v b))
  let y (b : B) := phase (R b * (N * (dot (V.b b) ξ : ℝ))) * x ^ dot (V.b b) (l ∘ some)
  have hy (b) : ‖y b‖ = 1 := by unfold y; rw [norm_mul,phase_unit,norm_zpow,hx,one_zpow,one_mul]
  have hsum : series (carr U V) (leftCoeff χ U.u V.v t (drift U V ξ) N) l x =
      ∑ b, (χ ((r-t b)/width (V.v b)) : ℂ) * ∑ a, U.u a * (y b) ^ U.a a := by
    let f := leftCoeff χ U.u V.v t (drift U V ξ) N
    have hf : Summable (fun i => ‖f i‖) := summable_leftCoeff hχ V.nz N
    unfold series
    rw [(eval_sum (carr U V) l hx hf).tsum_prod,tsum_fintype,Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro b _
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    have hs := slice U V hχ a b (U.u a) (width_pos (V.nz b)) (ht b).1 (ht b).2
      (N * drift U V ξ a b) l hx hr hr'
    refine hs.trans ?_
    rw [show π * width (V.v b) * (N * drift U V ξ a b) * ((r - t b) / width (V.v b))^2 =
      R b * (N * ((U.a a:ℝ) * dot (V.b b) ξ)) by unfold R beta drift; ring,
      mul_assoc (U.u a * _),left_phase]
    unfold y
    ring
  rw [hsum]
  have hp := sigma_pos hρ hρ'
  exact block_bound (fun b => width (V.v b)) t (fun b => width_pos (V.nz b)) ht'
    χ hχ.support hχ.range r (fun b => ∑ a, U.u a * (y b) ^ U.a a)
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_pos hρ hp).le)
    (mul_nonneg (by linarith) (div_pos (sub_pos.mpr hρ') hp).le) (fun b => U.eval _ (hy b))

private theorem right_bound (U : First ρ δ A) (V : Second δ B M) (hd : 0 < δ)
    {χ : ℝ → ℝ} (hχ : ChirpWindow χ) (t : A → ℝ)
    (ht : ∀ a, 0 ≤ t a ∧ t a + width (U.u a) ≤ 1)
    (ht' : ∀ r a b, r ∈ Set.Ioo (t a) (t a + width (U.u a)) →
      r ∈ Set.Ioo (t b) (t b + width (U.u b)) → a = b)
    (ξ : M → ℤ) (N : ℕ) (l : Option M → ℤ) (x : ℂ) (hx : ‖x‖ = 1) :
    |2 * (series (carr U V) (rightCoeff χ U.u V.v t (drift U V ξ) N) l x).re| ≤ 1+δ := by
  obtain ⟨r,hr,hr'⟩ := polar (show ‖x ^ l none‖ = 1 by rw [norm_zpow,hx,one_zpow])
  let R (a : A) := beta r (t a) (width (U.u a))
  let y (a : A) := phase (R a * (N * (U.a a : ℝ)))
  let F (a : A) := ∑ b, V.v b * ((x ^ U.a a) ^ dot (V.b b) (l ∘ some) *
    (y a) ^ dot (V.b b) ξ)
  have hsum : series (carr U V) (rightCoeff χ U.u V.v t (drift U V ξ) N) l x =
      ∑ a, (χ ((r-t a)/width (U.u a)) : ℂ) * F a := by
    let f := rightCoeff χ U.u V.v t (drift U V ξ) N
    have hf : Summable (fun i => ‖f i‖) := summable_rightCoeff hχ U.nz N
    unfold series
    rw [(eval_sum (carr U V) l hx hf).tsum_prod,tsum_fintype,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    unfold F
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    have hs := slice U V hχ a b (V.v b) (width_pos (U.nz a)) (ht a).1 (ht a).2
      (N * drift U V ξ a b) l hx hr hr'
    refine hs.trans ?_
    rw [show π * width (U.u a) * (N * drift U V ξ a b) * ((r - t a) / width (U.u a))^2 =
      R a * (N * ((U.a a:ℝ) * dot (V.b b) ξ)) by unfold R beta drift; ring,
      mul_assoc (V.v b * _),right_phase]
    unfold y
    ring
  rw [hsum]
  apply abs_le.mpr
  exact block_bound (fun a => width (U.u a)) t (fun a => width_pos (U.nz a)) ht'
    χ hχ.support hχ.range r F (by linarith) (by linarith)
    (fun a => V.eval (l ∘ some) ξ (x ^ U.a a) (y a)
      (by rw [norm_zpow,hx,one_zpow]) (phase_unit _))

/-- Exchange the time intervals of two normalized positive spectra. -/
theorem exchange {ε : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (hd : 0 < δ) (hde : δ < ε)
    (he : ε < 1) (U : First ρ δ A) (V : Second δ B M) : FinitePair ρ ε := by
  obtain ⟨χ,hχ,hE⟩ := exists_chirpWindow hd
  obtain ⟨t,ht,ht'⟩ := place (fun b => width (V.v b)) (fun b => width_pos (V.nz b)) V.mass
  obtain ⟨s,hs,hs'⟩ := place (fun a => width (U.u a)) (fun a => width_pos (U.nz a)) U.mass
  obtain ⟨ξ,hξ⟩ := exists_nonzero_direction (univ.image V.b)
  have hdir (a b) : drift U V ξ a b ≠ 0 := by
    have h0 : V.b b ≠ 0 := fun h => (V.pos b).ne' (congrFun h V.axis)
    have hne : dot (V.b b) ξ ≠ 0 := hξ _ (mem_image_of_mem _ (mem_univ b)) h0
    exact mul_ne_zero (Int.cast_ne_zero.mpr (U.pos a).ne') (Int.cast_ne_zero.mpr hne)
  obtain ⟨N,hf,hg,hq,hen,hm,hgap⟩ :=
    exists_exchange_mass hd hχ hE U.nz V.nz U.mass V.mass ht hs hdir
  apply finite_of_positive hρ hρ' hde he _ _ _ (carr_inj U V) (carr_sep U V) hf hg hq hen hm hgap
  intro l x hx
  have hb := left_bound U V hρ hρ' hd hχ t ht ht' ξ N l x hx
  exact ⟨hb.1,hb.2,right_bound U V hd hχ s hs hs' ξ N l x hx⟩

end FlatSpectrum.Matching

namespace FlatSpectrum
open Matching

/-- Matching magnitudes for every bias. No analytic assumptions. -/
theorem matchingInput {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) : MatchingInput ρ := by
  intro ε he he'
  have hd := half_pos he
  obtain ⟨A,fa,⟨U⟩⟩ := first_exists hρ hρ' hd
  obtain ⟨m,S,c,i₀,hb,hE,hV⟩ := primitive_poly hd
  obtain ⟨B,fb,⟨V⟩⟩ := second_of_primitive S c i₀ hb hE hV
  exact exchange hρ hρ' hd (by linarith) (by linarith) U V

end FlatSpectrum
