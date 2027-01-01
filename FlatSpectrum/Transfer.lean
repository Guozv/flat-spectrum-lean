module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Finite phase transfer and fractional circulants

The index type of the modes may include both positive and negative frequencies.
The inputs of the finite theorem are bounds on the sampled polynomials and
a simultaneous approximation of finitely many Gauss phases. Existence of
polynomials and equidistribution along primes are separate analytic questions.
-/

@[expose] public section

noncomputable section

open Finset
namespace FlatSpectrum.Transfer

variable {G I : Type*} [Fintype G] [Fintype I]

def orderR (G : Type*) [Fintype G] : ℝ := Fintype.card G

def sigma (ρ : ℝ) : ℝ := Real.sqrt (ρ * (1 - ρ))

def seed (ρ ε : ℝ) (u : G → ℝ) (t : G) : ℝ := ρ + sigma ρ / (1 + ε) * u t

def variance (h : G → ℝ) : ℝ := ∑ t, h t * (1 - h t)

def varianceBound (ρ ε q : ℝ) : ℝ :=
  sigma ρ ^ 2 * (1 - (1 - q⁻¹) * (1 - ε) / (1 + ε) ^ 2)

variable {ρ ε : ℝ} {u : G → ℝ}

theorem orderR_pos [Nonempty G] : 0 < orderR G := by
  exact Nat.cast_pos.mpr Fintype.card_pos

theorem sigma_pos (hρ : 0 < ρ) (hρ' : ρ < 1) : 0 < sigma ρ :=
  Real.sqrt_pos.mpr (mul_pos hρ (sub_pos.mpr hρ'))

omit [Fintype G] in
theorem seed_mem_unit (hρ : 0 < ρ) (hρ' : ρ < 1) (hε : 0 ≤ ε) {t : G}
    (hu : -(1 + ε) * (ρ / sigma ρ) ≤ u t ∧ u t ≤ (1 + ε) * ((1 - ρ) / sigma ρ)) :
    0 ≤ seed ρ ε u t ∧ seed ρ ε u t ≤ 1 := by
  have hs := sigma_pos hρ hρ'
  have he : 0 < 1 + ε := by linarith
  have hp := (div_pos hs he).le
  have hlo := mul_le_mul_of_nonneg_left hu.1 hp
  have hhi := mul_le_mul_of_nonneg_left hu.2 hp
  have scale (r : ℝ) : sigma ρ / (1 + ε) * ((1 + ε) * (r / sigma ρ)) = r := by
    field_simp
  rw [neg_mul, mul_neg, scale] at hlo
  rw [scale] at hhi
  unfold seed
  constructor <;> linarith

theorem seed_mass (ρ ε : ℝ) (hu : ∑ t, u t = 0) :
    ∑ t, seed ρ ε u t = ρ * orderR G := by
  unfold seed orderR
  rw [sum_add_distrib, ← mul_sum, hu, sum_const, card_univ, nsmul_eq_mul]
  ring

theorem variance_identity (hρ : 0 < ρ) (hρ' : ρ < 1) (ε : ℝ)
    (hu : ∑ t, u t = 0) :
    variance (seed ρ ε u) =
      orderR G * (sigma ρ) ^ 2 - (sigma ρ / (1 + ε)) ^ 2 * ∑ t, u t ^ 2 := by
  have hs : sigma ρ ^ 2 = ρ * (1 - ρ) :=
    Real.sq_sqrt (mul_pos hρ (sub_pos.mpr hρ')).le
  let a := sigma ρ / (1 + ε)
  calc
    _ = ∑ t, (sigma ρ ^ 2 + (a * (1 - 2 * ρ)) * u t - a ^ 2 * u t ^ 2) := by
      apply sum_congr rfl
      intro t _
      change (ρ + a * u t) * (1 - (ρ + a * u t)) = _
      rw [hs]
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hu, sum_const,
        card_univ, nsmul_eq_mul, mul_zero, add_zero]
      rfl

theorem variance_estimate [Nonempty G]
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hε : 0 ≤ ε) (hu : ∑ t, u t = 0)
    (hu₂ : (orderR G - 1) * (1 - ε) ≤ ∑ t, u t ^ 2) :
    variance (seed ρ ε u) / orderR G ≤ varianceBound ρ ε (orderR G) := by
  have hq : 0 < orderR G := orderR_pos
  have he : 0 < 1 + ε := by linarith
  rw [variance_identity hρ hρ' ε hu, div_le_iff₀ hq]
  apply le_trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_left hu₂ (sq_nonneg (sigma ρ / (1 + ε)))) _)
  apply le_of_eq
  unfold varianceBound
  field_simp

/-- Translation by a difference preserves the whole distribution in either index. -/
theorem difference_sums [AddCommGroup G] (h : G → ℝ) (i : G) :
    (∑ j, h (i - j)) = ∑ t, h t ∧ (∑ j, h (j - i)) = ∑ t, h t :=
  ⟨(Equiv.subLeft i).sum_comp h, (Equiv.subRight i).sum_comp h⟩

section Orthogonality
variable [Field G] {R : Type*} [CommRing R] [IsDomain R]

omit [Field G] in
/-- An eigenfunction of a permutation with eigenvalue other than one has zero sum. -/
theorem sum_zero_of_perm {f : G → R} (e : Equiv.Perm G) {a : R} (ha : a ≠ 1)
    (hf : ∀ t, f (e t) = a * f t) : ∑ t, f t = 0 := by
  have he : a * ∑ t, f t = ∑ t, f t := by
    rw [mul_sum]
    exact (sum_congr rfl fun t _ => (hf t).symm).trans (Equiv.sum_comp e f)
  apply (mul_eq_zero.mp (show (a - 1) * ∑ t, f t = 0 by
    rw [sub_mul, one_mul, he, sub_self])).resolve_left
  exact sub_ne_zero.mpr ha

theorem multiplicative_sum_zero {w : G → R}
    (hm : ∀ a b, w (a * b) = w a * w b)
    (hn : ∃ a, a ≠ 0 ∧ w a ≠ 1) : ∑ t, w t = 0 := by
  obtain ⟨a, ha, hw⟩ := hn
  exact sum_zero_of_perm (Equiv.mulLeft₀ a ha) hw (hm a)

theorem additive_sum_zero {ψ : G → R}
    (ha : ∀ a b, ψ (a + b) = ψ a * ψ b)
    (hn : ∃ a, ψ a ≠ 1) {l : G} (hl : l ≠ 0) :
    ∑ t, ψ (l * t) = 0 := by
  rw [(show ∑ t, ψ (l * t) = ∑ t, ψ t from Equiv.sum_comp (Equiv.mulLeft₀ l hl) ψ)]
  obtain ⟨a, hw⟩ := hn
  exact sum_zero_of_perm (Equiv.addLeft a) hw (ha a)

omit [IsDomain R] in
/-- Reindex the raw Gauss sum by multiplication with a nonzero frequency. -/
theorem gauss_dilate {w : G → R} (ψ : G → R)
    (hm : ∀ a b, w (a * b) = w a * w b) {l : G} (hl : l ≠ 0) :
    ∑ t, w t * ψ (l * t) = w l⁻¹ * ∑ t, w t * ψ t := by
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft₀ l hl)
  intro t
  change w t * ψ (l * t) = w l⁻¹ * (w (l * t) * ψ (l * t))
  rw [← mul_assoc, ← hm, inv_mul_cancel_left₀ hl]

end Orthogonality

open scoped ComplexConjugate
variable [Field G]

/-- The explicit finite character hypotheses used in place of the order condition.
For powers of one even character, distinctness and nontriviality are the two
requirements preventing collisions. Each character is extended by zero. -/
structure EvenModes (w : I → G → ℂ) : Prop where
  atZero : ∀ i, w i 0 = 0
  mul : ∀ i a b, w i (a * b) = w i a * w i b
  unit : ∀ i t, t ≠ 0 → ‖w i t‖ = 1
  even : ∀ i t, w i (-t) = w i t
  active : ∀ i, ∃ a, a ≠ 0 ∧ w i a ≠ 1
  separate : ∀ i j, i ≠ j → ∃ a, a ≠ 0 ∧ w i a ≠ w j a

variable {w : I → G → ℂ} {f g : I → ℂ} {ψ : G → ℂ}

omit [Fintype I] [Fintype G] in
theorem EvenModes.unit_conj (hw : EvenModes w) (i : I) {t : G} (ht : t ≠ 0) :
    w i t * conj (w i t) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw.unit i t ht]
  simp

omit [Fintype I] in
theorem EvenModes.cross (hw : EvenModes w) (i j : I) (hij : i ≠ j) :
    ∑ t, w i t * conj (w j t) = 0 := by
  apply multiplicative_sum_zero (w := fun t => w i t * conj (w j t))
  · intro a b
    rw [hw.mul, hw.mul, map_mul]
    ring
  obtain ⟨a, ha, hne⟩ := hw.separate i j hij
  refine ⟨a, ha, ?_⟩
  have hone := hw.unit_conj j ha
  have hn : conj (w j a) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hone
    exact zero_ne_one hone
  exact fun he => hne (mul_right_cancel₀ hn (he.trans hone.symm))

omit [Fintype I] in
theorem EvenModes.diagonal (hw : EvenModes w) (i : I) :
    ∑ t, w i t * conj (w i t) = ((orderR G : ℝ) : ℂ) - 1 := by
  classical
  calc
    _ = ∑ t : G, ((1 : ℂ) - if t = 0 then 1 else 0) := by
      apply sum_congr rfl
      intro t _
      by_cases ht : t = 0
      · simp [ht, hw.atZero]
      · simp [ht, hw.unit_conj i ht]
    _ = _ := by simp [sum_sub_distrib, orderR]

/-- The sample sum is zero by multiplicative character orthogonality. -/
theorem EvenModes.mean_zero (hw : EvenModes w)
    (hu : ∀ t, (u t : ℂ) = ∑ i, f i * w i t) : ∑ t, u t = 0 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_zero]
  simp_rw [hu]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [← mul_sum, multiplicative_sum_zero (hw.mul i) (hw.active i), mul_zero]

omit [Fintype G] in
theorem EvenModes.even_sample (hw : EvenModes w)
    (hu : ∀ t, (u t : ℂ) = ∑ i, f i * w i t) (t : G) : u (-t) = u t := by
  apply Complex.ofReal_injective
  simp_rw [hu, hw.even]

/-- Parseval for a real sample of the multiplicative character polynomial. -/
theorem EvenModes.energy (hw : EvenModes w)
    (hu : ∀ t, (u t : ℂ) = ∑ i, f i * w i t) :
    ∑ t, u t ^ 2 = (orderR G - 1) * ∑ i, ‖f i‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sub,
    Complex.ofReal_one, mul_sum]
  calc
    _ = ∑ t, ∑ i, ∑ j, f i * conj (f j) * (w i t * conj (w j t)) := by
      apply sum_congr rfl
      intro t _
      rw [Complex.ofReal_pow, sq]
      conv_lhs => rhs; rw [← Complex.conj_ofReal (u t)]
      rw [hu, map_sum, sum_mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [map_mul]
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm, Fintype.sum_eq_single i]
      · rw [← mul_sum, hw.diagonal, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
      intro j hj
      rw [← mul_sum, hw.cross i j (Ne.symm hj), mul_zero]

/-- Unnormalized additive Fourier coefficient, using the positive sign convention. -/
def fourier (ψ : G → ℂ) (u : G → ℝ) (l : G) : ℂ :=
  ∑ t, (u t : ℂ) * ψ (l * t)

/-- Normalized Gauss sum. The term at zero vanishes for the chosen modes. -/
def gamma (ψ w : G → ℂ) : ℂ :=
  (∑ t, w t * ψ t) / (Real.sqrt (orderR G) : ℂ)

theorem EvenModes.fourier_sample (hw : EvenModes w)
    (hu : ∀ t, (u t : ℂ) = ∑ i, f i * w i t) (ψ : G → ℂ) {l : G} (hl : l ≠ 0) :
    fourier ψ u l = (Real.sqrt (orderR G) : ℂ) *
      ∑ i, f i * gamma ψ (w i) * w i l⁻¹ := by
  have hs : (Real.sqrt (orderR G) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr orderR_pos).ne'
  unfold fourier
  simp_rw [hu, sum_mul]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_assoc (f i)]
  rw [← mul_sum, gauss_dilate ψ (hw.mul i) hl]
  unfold gamma
  field_simp

/-- Coefficient magnitude errors and errors in Gauss phases contribute additively. -/
theorem phase_cost (f g ζ Γ : I → ℂ)
    (hζ : ∀ i, ‖f i * ζ i - g i‖ = |‖f i‖ - ‖g i‖|) :
    ∑ i, ‖f i * Γ i - g i‖ ≤
      ∑ i, |‖f i‖ - ‖g i‖| + ∑ i, ‖f i‖ * ‖Γ i - ζ i‖ := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← hζ i, ← norm_mul, show f i * Γ i - g i =
    (f i * ζ i - g i) + f i * (Γ i - ζ i) by ring]
  exact norm_add_le _ _

/-- Uniform error control at every evaluation of the modes on the unit circle. -/
theorem phase_error (a b v : I → ℂ) (hv : ∀ i, ‖v i‖ = 1) :
    ‖(∑ i, a i * v i) - ∑ i, b i * v i‖ ≤ ∑ i, ‖a i - b i‖ := by
  rw [← sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  apply sum_le_sum
  intro i _
  rw [← sub_mul, norm_mul, hv i, mul_one]

theorem EvenModes.fourier_bound (hw : EvenModes w)
    (hu : ∀ t, (u t : ℂ) = ∑ i, f i * w i t)
    (hg : ∀ a : G, a ≠ 0 → ‖∑ i, g i * w i a‖ ≤ 1 + ε)
    (hphase : ∑ i, ‖f i * gamma ψ (w i) - g i‖ ≤ 2 * ε)
    {l : G} (hl : l ≠ 0) :
    ‖fourier ψ u l‖ ≤ Real.sqrt (orderR G) * (1 + 3 * ε) := by
  rw [hw.fourier_sample hu ψ hl, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  let a (i : I) := f i * gamma ψ (w i)
  let v (i : I) := w i l⁻¹
  have herr := (phase_error a g v fun i => hw.unit i _ (inv_ne_zero hl)).trans hphase
  apply le_trans (norm_le_norm_sub_add _ (∑ i, g i * v i))
  apply le_trans (add_le_add herr (hg l⁻¹ (inv_ne_zero hl)))
  linarith

theorem fourier_seed (ρ ε : ℝ) (u : G → ℝ)
    (hψ : ∀ a b, ψ (a + b) = ψ a * ψ b) (hn : ∃ a, ψ a ≠ 1)
    {l : G} (hl : l ≠ 0) :
    fourier ψ (seed ρ ε u) l = ((sigma ρ / (1 + ε) : ℝ) : ℂ) * fourier ψ u l := by
  unfold fourier seed
  simp_rw [Complex.ofReal_add, Complex.ofReal_mul, add_mul, mul_assoc]
  rw [sum_add_distrib, ← mul_sum, additive_sum_zero hψ hn hl, mul_zero, zero_add, mul_sum]

/-- Here the finite bound retains the factor 1/(1+ε) used in the range constraint. -/
theorem EvenModes.seed_fourier_bound (hw : EvenModes w)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hε : 0 ≤ ε)
    (hu : ∀ t, (u t : ℂ) = ∑ i, f i * w i t)
    (hg : ∀ a : G, a ≠ 0 → ‖∑ i, g i * w i a‖ ≤ 1 + ε)
    (hψ : ∀ a b, ψ (a + b) = ψ a * ψ b) (hn : ∃ a, ψ a ≠ 1)
    (hphase : ∑ i, ‖f i * gamma ψ (w i) - g i‖ ≤ 2 * ε)
    {l : G} (hl : l ≠ 0) :
    ‖fourier ψ (seed ρ ε u) l‖ ≤
      (1 + 3 * ε) / (1 + ε) * sigma ρ * Real.sqrt (orderR G) := by
  have he : 0 < 1 + ε := by linarith
  have hp := (div_pos (sigma_pos hρ hρ') he).le
  rw [fourier_seed ρ ε u hψ hn hl, norm_mul, Complex.norm_of_nonneg hp]
  apply le_trans (mul_le_mul_of_nonneg_left (hw.fourier_bound hu hg hphase hl) hp)
  apply le_of_eq
  ring

/-- All quantitative claims about the kernel, at one fixed field and tolerance. -/
structure FractionalKernel (ψ : G → ℂ) (ρ ε : ℝ) (h : G → ℝ) : Prop where
  range : ∀ t, 0 ≤ h t ∧ h t ≤ 1
  even : ∀ t, h (-t) = h t
  mass : ∑ t, h t = ρ * orderR G
  variance_le : variance h / orderR G ≤ varianceBound ρ ε (orderR G)
  spectrum : ∀ l : G, l ≠ 0 → ‖fourier ψ h l‖ ≤
    (1 + 3 * ε) / (1 + ε) * sigma ρ * Real.sqrt (orderR G)

/-- The finite implication in the fractional circulant theorem.
The sampled values of the first polynomial are real. Its mean and sampled
energy follow from the character assumptions. The Gauss phase condition
is explicit and applies to the actual finite Gauss sums, with no limiting step. -/
theorem fractional_circulant
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hε : 0 ≤ ε)
    (hw : EvenModes w)
    (hu : ∀ t, (u t : ℂ) = ∑ i, f i * w i t)
    (hrange : ∀ t, -(1 + ε) * (ρ / sigma ρ) ≤ u t ∧
      u t ≤ (1 + ε) * ((1 - ρ) / sigma ρ))
    (henergy : 1 - ε ≤ ∑ i, ‖f i‖ ^ 2)
    (hg : ∀ a : G, a ≠ 0 → ‖∑ i, g i * w i a‖ ≤ 1 + ε)
    (hψ : ∀ a b, ψ (a + b) = ψ a * ψ b) (hn : ∃ a, ψ a ≠ 1)
    (hphase : ∑ i, ‖f i * gamma ψ (w i) - g i‖ ≤ 2 * ε) :
    FractionalKernel ψ ρ ε (seed ρ ε u) where
  range t := seed_mem_unit hρ hρ' hε (hrange t)
  even t := by unfold seed; rw [hw.even_sample hu t]
  mass := seed_mass ρ ε (hw.mean_zero hu)
  variance_le := by
    apply variance_estimate hρ hρ' hε (hw.mean_zero hu)
    rw [hw.energy hu]
    have hq : 1 ≤ orderR G := by
      unfold orderR
      exact_mod_cast (Fintype.card_pos (α := G))
    exact mul_le_mul_of_nonneg_left henergy (sub_nonneg.mpr hq)
  spectrum _ hl := hw.seed_fourier_bound hρ hρ' hε hu hg hψ hn hphase hl

/-- Matrix entries of the difference kernel. -/
def circulant (h : G → ℝ) (i j : G) : ℝ := h (i - j)

variable {h : G → ℝ}

theorem FractionalKernel.symmetric (hh : FractionalKernel ψ ρ ε h) (i j : G) :
    circulant h i j = circulant h j i := by
  simpa only [circulant, neg_sub] using hh.even (j - i)

theorem FractionalKernel.marginals (hh : FractionalKernel ψ ρ ε h) (i : G) :
    (∑ j, circulant h i j) = ρ * orderR G ∧
    (∑ j, circulant h j i) = ρ * orderR G := by
  obtain ⟨hl, hr⟩ := difference_sums h i
  exact ⟨hl.trans hh.mass, hr.trans hh.mass⟩

theorem FractionalKernel.variance_marginals (hh : FractionalKernel ψ ρ ε h) (i : G) :
    (∑ j, circulant h i j * (1 - circulant h i j)) / orderR G ≤
      varianceBound ρ ε (orderR G) ∧
    (∑ j, circulant h j i * (1 - circulant h j i)) / orderR G ≤
      varianceBound ρ ε (orderR G) := by
  obtain ⟨hl, hr⟩ := difference_sums (fun t => h t * (1 - h t)) i
  unfold circulant
  rw [hl, hr]
  exact ⟨hh.variance_le, hh.variance_le⟩

/-- A phase aligning two complex coefficients. The zero cases require no division. -/
theorem align (a b : ℂ) : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖a * ζ - b‖ = |‖a‖ - ‖b‖| := by
  by_cases ha : a = 0
  · exact ⟨1, norm_one, by simp [ha]⟩
  by_cases hb : b = 0
  · exact ⟨1, norm_one, by simp [hb]⟩
  have hna := norm_ne_zero_iff.mpr ha
  have hnb := norm_ne_zero_iff.mpr hb
  have hn : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnb
  have hunit : ‖b / (‖b‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self hnb]
  refine ⟨((‖a‖ : ℂ) / a) * (b / (‖b‖ : ℂ)), ?_, ?_⟩
  · rw [norm_mul, hunit, mul_one, norm_div, Complex.norm_of_nonneg (norm_nonneg _),
      div_self hna]
  · rw [show a * ((↑‖a‖ / a) * (b / ↑‖b‖)) - b =
        ((‖a‖ - ‖b‖ : ℝ) : ℂ) * (b / ↑‖b‖) by
        rw [Complex.ofReal_sub]
        field_simp,
      norm_mul, hunit, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- The target phases can be chosen before the finite field and its characters.
Any simultaneous approximation in this weighted ℓ¹ neighborhood suffices. -/
theorem choose_target (f g : I → ℂ)
    (hmatch : ∑ i, |‖f i‖ - ‖g i‖| ≤ ε) :
    ∃ ζ : I → ℂ, (∀ i, ‖ζ i‖ = 1) ∧
      ∀ Γ : I → ℂ, (∑ i, ‖f i‖ * ‖Γ i - ζ i‖ ≤ ε) →
        ∑ i, ‖f i * Γ i - g i‖ ≤ 2 * ε := by
  choose ζ hunit hfit using fun i => align (f i) (g i)
  refine ⟨ζ, hunit, fun Γ hΓ => ?_⟩
  exact (phase_cost f g ζ Γ hfit).trans (by rw [two_mul]; exact add_le_add hmatch hΓ)


/-- A nontrivial unitary additive character for the Fourier diagonalization. -/
structure AdditivePhase (ψ : G → ℂ) : Prop where
  add : ∀ a b, ψ (a + b) = ψ a * ψ b
  active : ∃ a, ψ a ≠ 1
  unit : ∀ t, ‖ψ t‖ = 1

omit [Fintype G] in
theorem AdditivePhase.atZero (hp : AdditivePhase ψ) : ψ 0 = 1 := by
  have hn := norm_ne_zero_iff.mp (show ‖ψ 0‖ ≠ 0 by rw [hp.unit]; exact one_ne_zero)
  apply mul_left_cancel₀ hn
  simpa only [zero_add, mul_one] using (hp.add 0 0).symm

omit [Fintype G] in
theorem AdditivePhase.conj_eq (hp : AdditivePhase ψ) (a : G) :
    conj (ψ a) = ψ (-a) := by
  have hn := norm_ne_zero_iff.mp (show ‖ψ a‖ ≠ 0 by rw [hp.unit]; exact one_ne_zero)
  apply mul_left_cancel₀ hn
  rw [← hp.add, add_neg_cancel, hp.atZero, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hp.unit]
  simp

theorem AdditivePhase.cross (hp : AdditivePhase ψ) {i j : G} (hij : i ≠ j) :
    ∑ l, ψ (l * i) * conj (ψ (l * j)) = 0 := by
  calc
    _ = ∑ l, ψ ((i - j) * l) := by
      apply sum_congr rfl
      intro l _
      rw [hp.conj_eq, ← hp.add, ← sub_eq_add_neg, ← mul_sub, mul_comm]
    _ = 0 := additive_sum_zero hp.add hp.active (sub_ne_zero.mpr hij)

theorem AdditivePhase.diagonal (hp : AdditivePhase ψ) (i : G) :
    ∑ l, ψ (l * i) * conj (ψ (l * i)) = (orderR G : ℂ) := by
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hp.unit]
  simp [orderR]

/-- The chosen Fourier normalization has Parseval factor equal to the field order. -/
theorem AdditivePhase.parseval (hp : AdditivePhase ψ) (x : G → ℝ) :
    ∑ l, ‖fourier ψ x l‖ ^ 2 = orderR G * ∑ i, x i ^ 2 := by
  classical
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  calc
    _ = ∑ l, ∑ i, ∑ j, (x i : ℂ) * (x j : ℂ) * (ψ (l * i) * conj (ψ (l * j))) := by
      apply sum_congr rfl
      intro l _
      rw [Complex.sq_norm, ← Complex.mul_conj]
      unfold fourier
      rw [map_sum, sum_mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [map_mul, Complex.conj_ofReal]
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm, Fintype.sum_eq_single i]
      · rw [← mul_sum, hp.diagonal, Complex.ofReal_pow, sq, mul_comm]
      intro j hj
      rw [← mul_sum, hp.cross (Ne.symm hj), mul_zero]

/-- Multiplication of a real vector by the matrix of a difference kernel. -/
def applyCirculant (h x : G → ℝ) (i : G) : ℝ := ∑ j, h (i - j) * x j

theorem AdditivePhase.convolution (hp : AdditivePhase ψ) (h x : G → ℝ) (l : G) :
    fourier ψ (applyCirculant h x) l = fourier ψ h l * fourier ψ x l := by
  unfold fourier applyCirculant
  conv_lhs => simp only [Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]
  rw [sum_comm, mul_comm (∑ t, (h t : ℂ) * ψ (l * t)), sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.subRight j)
  intro i
  change (h (i - j) : ℂ) * (x j : ℂ) * ψ (l * i) =
    (x j : ℂ) * ψ (l * j) * ((h (i - j) : ℂ) * ψ (l * (i - j)))
  rw [show ψ (l * i) = ψ (l * j) * ψ (l * (i - j)) by rw [← hp.add]; congr 1; ring]
  ring

/-- The character at frequency zero drops out after subtracting the mean. -/
theorem FractionalKernel.centered_fourier (hh : FractionalKernel ψ ρ ε h)
    (hp : AdditivePhase ψ) (hρ : 0 < ρ) (hρ' : ρ < 1) (hε : 0 ≤ ε) (l : G) :
    ‖fourier ψ (fun t => h t - ρ) l‖ ≤
      (1 + 3 * ε) / (1 + ε) * sigma ρ * Real.sqrt (orderR G) := by
  have he : 0 < 1 + ε := by linarith
  have he' : 0 < 1 + 3 * ε := by linarith
  by_cases hl : l = 0
  · have hs : ∑ t, (h t - ρ) = 0 := by
      rw [sum_sub_distrib, hh.mass, sum_const, card_univ, nsmul_eq_mul]
      unfold orderR
      ring
    rw [hl]
    simp only [fourier, zero_mul, hp.atZero, mul_one, ← Complex.ofReal_sum, hs,
      Complex.ofReal_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (div_pos he' he).le (sigma_pos hρ hρ').le)
      (Real.sqrt_nonneg _)
  · have hf : fourier ψ (fun t => h t - ρ) l = fourier ψ h l := by
      unfold fourier
      simp_rw [Complex.ofReal_sub, sub_mul]
      rw [sum_sub_distrib, ← mul_sum, additive_sum_zero hp.add hp.active hl, mul_zero, sub_zero]
    rw [hf]
    exact hh.spectrum l hl

/-- Squared Euclidean operator bound for the actual centered matrix.
This formulation uses real coordinates and avoids any choice of matrix norm instance. -/
theorem FractionalKernel.operator_bound (hh : FractionalKernel ψ ρ ε h)
    (hp : AdditivePhase ψ) (hρ : 0 < ρ) (hρ' : ρ < 1) (hε : 0 ≤ ε) (x : G → ℝ) :
    (∑ i, (∑ j, (circulant h i j - ρ) * x j) ^ 2) ≤
      ((1 + 3 * ε) / (1 + ε) * sigma ρ * Real.sqrt (orderR G)) ^ 2 * ∑ j, x j ^ 2 := by
  let c (t : G) := h t - ρ
  let C := (1 + 3 * ε) / (1 + ε) * sigma ρ * Real.sqrt (orderR G)
  change (∑ i, (applyCirculant c x i) ^ 2) ≤ C ^ 2 * ∑ j, x j ^ 2
  apply (mul_le_mul_iff_right₀ (orderR_pos (G := G))).mp
  rw [← hp.parseval, mul_left_comm (orderR G) (C ^ 2), ← hp.parseval, mul_sum]
  apply sum_le_sum
  intro l _
  rw [hp.convolution, norm_mul, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (norm_nonneg _) (hh.centered_fourier hp hρ hρ' hε l) 2

/-- Reindexing by any finite label set preserves the spectral norm bound.
Taking `I = Fin n` allows the same theorem to be applied to numbered vertices. -/
theorem FractionalKernel.opNorm [DecidableEq I] (hh : FractionalKernel ψ ρ ε h)
    (hp : AdditivePhase ψ) (hρ : 0 < ρ) (hρ' : ρ < 1) (hε : 0 ≤ ε) (e : I ≃ G) :
    ‖(Matrix.toEuclideanLin (Matrix.of (fun i j : I => h (e i - e j) - ρ))).toContinuousLinearMap‖ ≤
      (1 + 3 * ε) / (1 + ε) * sigma ρ * Real.sqrt (orderR G) := by
  let C := (1 + 3 * ε) / (1 + ε) * sigma ρ * Real.sqrt (orderR G)
  have hc : 0 ≤ C := mul_nonneg
    (mul_nonneg (div_pos (by linarith) (by linarith)).le (sigma_pos hρ hρ').le)
    (Real.sqrt_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  change ∑ i, (∑ j, (h (e i - e j) - ρ) * x.ofLp j) ^ 2 ≤ C ^ 2 * ∑ j, (x.ofLp j) ^ 2
  let y (a : G) := x.ofLp (e.symm a)
  calc
    _ = ∑ a, (∑ b, (circulant h a b - ρ) * y b) ^ 2 := by
      apply Fintype.sum_equiv e
      intro i
      congr 1
      apply Fintype.sum_equiv e
      intro j
      simp [circulant, y]
    _ ≤ C ^ 2 * ∑ b, y b ^ 2 := hh.operator_bound hp hρ hρ' hε y
    _ = _ := by rw [← Equiv.sum_comp e (fun b => y b ^ 2)]; simp [y]

/-- Powers used for positive and negative Fourier indices. -/
def evenPower (χ : G → ℂ) (j : I → ℤ) (i : I) (t : G) := χ t ^ (2 * j i)

omit [Fintype G] [Fintype I] in
/-- A character of order greater than 4D has no trivial power with exponent
of absolute value between 1 and 4D. This finite formulation gives all the
mode hypotheses, including distinctness across opposite frequencies. -/
theorem EvenModes.ofHighOrder {χ : G → ℂ} {j : I → ℤ} {D : ℕ}
    (h0 : χ 0 = 0) (hm : ∀ a b, χ (a * b) = χ a * χ b)
    (hn : ∀ t, t ≠ 0 → ‖χ t‖ = 1)
    (hord : ∀ m : ℤ, m ≠ 0 → |m| ≤ 4 * D → ∃ a, a ≠ 0 ∧ χ a ^ m ≠ 1)
    (hj : Function.Injective j) (hj0 : ∀ i, j i ≠ 0) (hjD : ∀ i, |j i| ≤ D) :
    EvenModes (evenPower χ j) where
  atZero i := by
    rw [evenPower, h0, zero_zpow _ (mul_ne_zero (by decide) (hj0 i))]
  mul i a b := by simp only [evenPower, hm, mul_zpow]
  unit i t ht := by rw [evenPower, norm_zpow, hn _ ht, one_zpow]
  even i t := by
    have hs : (χ (-t)) ^ 2 = (χ t) ^ 2 := by rw [sq, sq, ← hm, ← hm, neg_mul_neg]
    rw [evenPower, evenPower, zpow_mul, zpow_mul, zpow_ofNat, zpow_ofNat, hs]
  active i := by
    apply hord (2 * j i) (mul_ne_zero (by decide) (hj0 i))
    rw [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)]
    linarith [hjD i, abs_nonneg (j i)]
  separate i k hik := by
    have hne : 2 * j i - 2 * j k ≠ 0 := sub_ne_zero.mpr
      (fun h => hik (hj (mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h)))
    have hb : |2 * j i - 2 * j k| ≤ 4 * D := by
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)]
      linarith [hjD i, hjD k]
    obtain ⟨a, ha, hw⟩ := hord _ hne hb
    have hnz : χ a ≠ 0 := norm_ne_zero_iff.mp (by rw [hn a ha]; exact one_ne_zero)
    refine ⟨a, ha, fun eq => hw ?_⟩
    unfold evenPower at eq
    rw [zpow_sub₀ hnz, eq, div_self (zpow_ne_zero _ hnz)]

/-- Opposite even modes have conjugate normalized Gauss sums. -/
theorem AdditivePhase.gamma_conj (hp : AdditivePhase ψ) {v : G → ℂ}
    (hev : ∀ t, v (-t) = v t) :
    gamma ψ (fun t => conj (v t)) = conj (gamma ψ v) := by
  unfold gamma
  rw [map_div₀, Complex.conj_ofReal, map_sum]
  congr 1
  apply Fintype.sum_equiv (Equiv.neg G)
  intro t
  change conj (v t) * ψ t = conj (v (-t) * ψ (-t))
  rw [map_mul, hev, hp.conj_eq, neg_neg]

omit [Fintype I] in
theorem EvenModes.opposite_gamma (hw : EvenModes w) (hp : AdditivePhase ψ)
    (i k : I) (hopp : ∀ t, w k t = (w i t)⁻¹) :
    gamma ψ (w k) = conj (gamma ψ (w i)) := by
  have hk : w k = fun t => conj (w i t) := by
    funext t
    by_cases ht : t = 0
    · simp [ht, hw.atZero]
    · exact (hopp t).trans (inv_eq_of_mul_eq_one_right (hw.unit_conj i ht))
  rw [hk, hp.gamma_conj (hw.even i)]

end FlatSpectrum.Transfer
