module

public import FlatSpectrum.CirculantPairs
public import FlatSpectrum.SigningBase
public import FlatSpectrum.Seed
public import FlatSpectrum.Energy
public import Mathlib.Data.ZMod.Basic

/-!
# Simple regular circulants on a prime number of vertices

Parseval bounds the real centered matrix in Euclidean operator norm. The
displayed cost uses only the tolerance, order, degree, and signing constant.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace FlatSpectrum.Circulant
open Transfer Discrepancy

variable {G : Type*} [Field G] [Fintype G] {ψ : G → ℂ} {q k : ℕ} {ρ ε : ℝ}

/-- A relabeling by residues makes adjacency depend only on the difference. -/
def IsCirculant (H : SimpleGraph (Fin q)) : Prop :=
  ∃ (e : Fin q ≃ ZMod q) (S : Set (ZMod q)), ∀ i j, H.Adj i j ↔ e i - e j ∈ S

/-- A uniform bound away from frequency zero gives the centered operator
bound, since subtracting the exact mean kills the constant frequency. -/
private theorem centered_bound {b : G → ℝ} {L : ℝ} (hp : AdditivePhase ψ)
    (hq : Fintype.card G = q) (hm : ∑ x, b x = k) (hl : 0 ≤ L)
    (hs : ∀ l : G, l ≠ 0 → ‖fourier ψ b l‖ ≤ L) (e : Fin q ≃ G) :
    spectralNorm (Matrix.of (fun i j => b (e i - e j) - (k : ℝ) / q)) ≤ L := by
  let c := fun t => b t - (k : ℝ) / q
  have hn : 0 < (q : ℝ) := by rw [← hq]; exact orderR_pos
  have hc (l : G) : ‖fourier ψ c l‖ ≤ L := by
    by_cases h : l = 0
    · have hz : ∑ i, c i = 0 := by
        unfold c
        rw [sum_sub_distrib, hm, sum_const, card_univ, hq, nsmul_eq_mul,
          mul_div_cancel₀ _ hn.ne', sub_self]
      simpa [h, fourier, hp.atZero, ← Complex.ofReal_sum, hz] using hl
    · have he : fourier ψ c l = fourier ψ b l := by
        unfold fourier c
        simp_rw [Complex.ofReal_sub, sub_mul]
        rw [sum_sub_distrib, ← mul_sum, additive_sum_zero hp.add hp.active h, mul_zero, sub_zero]
      rw [he]
      exact hs l h
  have hsq (x : G → ℝ) : (∑ i, (applyCirculant c x i) ^ 2) ≤ L ^ 2 * ∑ j, x j ^ 2 := by
    apply (mul_le_mul_iff_right₀ (orderR_pos (G := G))).mp
    rw [← hp.parseval, mul_left_comm (orderR G) (L ^ 2), ← hp.parseval, mul_sum]
    apply sum_le_sum
    intro l _
    rw [hp.convolution, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc l) 2) (sq_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ hl
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hl (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  change ∑ i, (∑ j, c (e i - e j) * x.ofLp j) ^ 2 ≤ L ^ 2 * ∑ j, (x.ofLp j) ^ 2
  let y (a : G) := x.ofLp (e.symm a)
  calc
    _ = ∑ a, (applyCirculant c y a) ^ 2 := by
      apply Fintype.sum_equiv e
      intro i
      congr 1
      apply Fintype.sum_equiv e
      intro j
      simp [y]
    _ ≤ _ := (hsq y).trans_eq (by rw [← Equiv.sum_comp e (fun b => y b ^ 2)]; simp [y])

/-- A binary kernel with controlled nonconstant Fourier coefficients defines
a genuine simple regular circulant with the same spectral bound. -/
theorem graph_of_binary {b : G → ℝ} {L : ℝ} (hp : AdditivePhase ψ)
    (hq : Fintype.card G = q) (hprime : q.Prime)
    (hu : ∀ x, b x = 0 ∨ b x = 1) (he : ∀ x, b (-x) = b x) (hz : b 0 = 0)
    (hm : ∑ x, b x = k) (hl : 0 ≤ L) (hs : ∀ l : G, l ≠ 0 → ‖fourier ψ b l‖ ≤ L) :
    ∃ H : SimpleGraph (Fin q), IsCirculant H ∧ H.IsRegularOfDegree k ∧ lambdaStar H k ≤ L := by
  let e := (Fintype.equivFinOfCardEq hq).symm
  let H : SimpleGraph (Fin q) := {
    Adj := fun i j => b (e i - e j) = 1
    symm := ⟨fun i j h => by rw [← neg_sub (e i) (e j), he]; exact h⟩
    loopless := ⟨fun i h => by simp [hz] at h⟩ }
  have ha (i j : Fin q) : H.adjMatrix ℝ i j = b (e i - e j) := by
    rw [SimpleGraph.adjMatrix_apply]
    rcases hu (e i - e j) with h|h
    · have hn : ¬H.Adj i j := fun heq => zero_ne_one (h.symm.trans heq)
      rw [ite_eq_right hn, h]
    · rw [ite_eq_left (show H.Adj i j from h), h]
  refine ⟨H, ?_, ?_, ?_⟩
  · let r := ZMod.ringEquivOfPrime G hprime hq
    refine ⟨e.trans r.symm.toEquiv, {a | b (r a) = 1}, fun i j => ?_⟩
    change b (e i - e j) = 1 ↔ b (r (r.symm (e i) - r.symm (e j))) = 1
    rw [map_sub, r.apply_symm_apply, r.apply_symm_apply]
  · intro i
    have hr := SimpleGraph.adjMatrix_mulVec_const_apply (G := H) (a := (1 : ℝ)) (v := i)
    change (∑ j, H.adjMatrix ℝ i j * 1) = (H.degree i : ℝ) * 1 at hr
    apply Nat.cast_inj (R := ℝ) |>.mp
    simp only [ha, mul_one] at hr
    exact hr.symm.trans ((Equiv.sum_comp (e.trans (Equiv.subLeft (e i))) b).trans hm)
  · have hm' : center k (H.adjMatrix ℝ) =
        Matrix.of fun i j => b (e i - e j) - (k : ℝ) / q := by
      ext i j
      simp only [center, Matrix.sub_apply, ha, Matrix.of_apply]
    rw [lambdaStar, hm']
    exact centered_bound hp hq hm hl hs e

/-- An elementary bound sufficient for the vanishing normalized error. -/
private theorem cost_le {C m V U : ℝ} (hC : 0 ≤ C) (hm : 0 < m)
    (hv : 0 ≤ V) (hu : V / m ≤ U) :
    roundingCost C m V ≤ 36 * C * Real.sqrt (Real.sqrt U) * Real.sqrt m + 2 := by
  have ht : V * Real.log (16 * m / V) ≤ 9 * Real.sqrt U * m := by
    have hs := Real.sqrt_le_sqrt hu
    rcases hv.eq_or_lt with hh|hp
    · simp only [← hh, zero_mul]
      positivity
    let a := Real.sqrt (V / m)
    have ha : 0 < a := Real.sqrt_pos.mpr (div_pos hp hm)
    have ha' : a ^ 2 = V / m := Real.sq_sqrt (div_pos hp hm).le
    have he : 16 * m / V = (4 / a) ^ 2 := by rw [div_pow, ha']; field_simp; ring
    rw [he, Real.log_pow, Nat.cast_ofNat]
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 4 / a by positivity)
    calc
      _ ≤ V * (2 * (4 / a)) := by gcongr; linarith
      _ = 8 * a * m := by field_simp; rw [ha']; field_simp; norm_num
      _ ≤ _ := by
        change a ≤ _ at hs
        gcongr
        norm_num
  have hs : Real.sqrt (V * Real.log (16 * m / V)) ≤ 3 * Real.sqrt (Real.sqrt U) * Real.sqrt m := by
    refine (Real.sqrt_le_left (by positivity)).mpr (ht.trans_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hm.le]
    ring
  unfold roundingCost
  refine add_le_add (le_trans (mul_le_mul_of_nonneg_left hs (by positivity)) ?_) le_rfl
  exact le_of_eq (by ring)

def normalizedError (ρ ε : ℝ) (q k : ℕ) :=
  2 * varianceBound ρ ε q + |(k : ℝ) / q - ρ|

/-- A bound expressed entirely in terms of the input parameters. -/
def cap (C ρ ε : ℝ) (q k : ℕ) :=
  (amp ρ ε + 36 * C * Real.sqrt (Real.sqrt (normalizedError ρ ε q k))) * Real.sqrt q + 2

/-- Record the rounded kernel before passing to a labelled simple graph. -/
theorem binary_of_kernel {h : G → ℝ} {C : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hC : 0 ≤ C)
    (hq : Fintype.card G = q) (hprime : q.Prime) (hq' : 2 < q)
    (hp : AdditivePhase ψ) (hh : FractionalKernel ψ ρ ε h)
    (hk : k < q) (hke : Even k)
    (hs : Signing (rows ψ) (fun j => C * Real.sqrt (j * Real.log (16 * orderR G / j)))) :
    ∃ b : G → ℝ, (∀ x, b x = 0 ∨ b x = 1) ∧ (∀ x, b (-x) = b x) ∧
      b 0 = 0 ∧ (∑ x, b x = k) ∧ ∀ l : G, l ≠ 0 → ‖fourier ψ b l‖ ≤ cap C ρ ε q k := by
  let : Fact q.Prime := ⟨hprime⟩
  let : CharP G q := charP_of_card_eq_prime hq
  have h₂ : (2 : G) ≠ 0 := by
    intro he
    have hd : q ∣ 2 := (CharP.cast_eq_zero_iff G q 2).mp (by simpa using he)
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hq') hd
  have hk' : k < Fintype.card G := by rwa [hq]
  obtain ⟨g, hu, he, hm, hv, hf⟩ := retune hρ hρ' hp hh hk'
  obtain ⟨b, V, hb, hbe, hbz, hbm, hV, hvg, hdiff⟩ :=
    round_pairs h₂ hp hu he hk' hke hm hC hs
  have hqR : orderR G = (q : ℝ) := by rw [orderR, hq]
  have hqp : 0 < (q : ℝ) := Nat.cast_pos.mpr hprime.pos
  have hU : V / q ≤ normalizedError ρ ε q k := by
    have hm' := hh.variance_le
    rw [hqR] at hv hm'
    refine (div_le_div_of_nonneg_right (hvg.trans hv) hqp.le).trans ?_
    unfold normalizedError
    rw [add_div, mul_div_assoc,
      show |(k : ℝ) - ρ * q| / q = |(k : ℝ) / q - ρ| by
        have he : ((k : ℝ) - ρ * q) / q = (k : ℝ) / q - ρ := by
          rw [sub_div, mul_div_cancel_right₀ _ hqp.ne']
        rw [← he, abs_div, abs_of_pos hqp]]
    exact add_le_add (mul_le_mul_of_nonneg_left hm' (by norm_num)) le_rfl
  refine ⟨b,hb,hbe,hbz,hbm,?_⟩
  intro l hl
  have h₁ := hdiff l
  have h₂' := hh.spectrum l hl
  rw [hqR] at h₁ h₂'
  refine (norm_le_norm_sub_add _ (fourier ψ g l)).trans ?_
  refine (add_le_add (h₁.trans (cost_le hC hqp hV hU)) ((hf l hl).trans h₂')).trans_eq ?_
  unfold cap amp sigma scale
  ring

/-- For a prime order and any even admissible degree, symmetric rounding
preserves the circulant form. The signing hypothesis concerns only the
cosine matrix of the additive phase. -/
theorem graph_of_kernel {h : G → ℝ} {C : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hq : Fintype.card G = q) (hprime : q.Prime) (hq' : 2 < q)
    (hp : AdditivePhase ψ) (hh : FractionalKernel ψ ρ ε h)
    (hk : k < q) (hke : Even k)
    (hs : Signing (rows ψ) (fun j => C * Real.sqrt (j * Real.log (16 * orderR G / j)))) :
    ∃ H : SimpleGraph (Fin q), IsCirculant H ∧ H.IsRegularOfDegree k ∧
      lambdaStar H k ≤ cap C ρ ε q k := by
  obtain ⟨b,hb,hbe,hbz,hbm,hb'⟩ :=
    binary_of_kernel hρ hρ' hC hq hprime hq' hp hh hk hke hs
  have hz : 0 ≤ amp ρ ε := mul_nonneg (div_nonneg (by linarith) (by linarith))
    (Real.sqrt_nonneg _)
  exact graph_of_binary hp hq hprime hb hbe hbz hbm (by unfold cap; positivity) hb'

end FlatSpectrum.Circulant
