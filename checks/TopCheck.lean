import FlatSpectrum

open FlatSpectrum Filter Topology
open scoped Classical

set_option pp.funBinderTypes true
set_option pp.proofs false

#check FlatSpectrum.prime_cyclic_sets
#print axioms FlatSpectrum.prime_cyclic_sets
#check FlatSpectrum.primeFourier
#print axioms FlatSpectrum.primeFourier
#check FlatSpectrum.matching_exact
#print axioms FlatSpectrum.matching_exact
#check FlatSpectrum.harmonic_frames
#print axioms FlatSpectrum.harmonic_frames
#check FlatSpectrum.turan_linear_asymptotic
#print axioms FlatSpectrum.turan_linear_asymptotic
#check FlatSpectrum.turan_attained
#print axioms FlatSpectrum.turan_attained
#check FlatSpectrum.turan_linear_witnesses
#print axioms FlatSpectrum.turan_linear_witnesses
#check FlatSpectrum.welch_bound
#print axioms FlatSpectrum.welch_bound
#check FlatSpectrum.power_lower
#print axioms FlatSpectrum.power_lower
#check FlatSpectrum.FourierSet.trace_le
#print axioms FlatSpectrum.FourierSet.trace_le

#print FlatSpectrum.FourierSet
#print FlatSpectrum.PrimeFourier
#print FlatSpectrum.cyclicMin
#print FlatSpectrum.traceScale
#print FlatSpectrum.rootPhase
#print FlatSpectrum.Transfer.FractionalKernel
#print FlatSpectrum.Transfer.sigma
#print FlatSpectrum.Transfer.orderR
#print FlatSpectrum.Circulant.IsCirculant
#print FlatSpectrum.harmonicFrame
#print FlatSpectrum.IsHarmonicFrame
#print FlatSpectrum.frameCoherence
#print FlatSpectrum.welchNumber
#print FlatSpectrum.turan

#check FlatSpectrum.flat_spectra
#print axioms FlatSpectrum.flat_spectra
#check FlatSpectrum.graph_energy_sequence
#print axioms FlatSpectrum.graph_energy_sequence

#print FlatSpectrum.GraphSeq
#print FlatSpectrum.budgetDegree
#print FlatSpectrum.scale
#print FlatSpectrum.energy
#print FlatSpectrum.lambdaStar
#print FlatSpectrum.spectralNorm
#print FlatSpectrum.center

#print FlatSpectrum.RojasLeon
#print FlatSpectrum.Gauss.IndependentAt
#print FlatSpectrum.Gauss.Character
#print FlatSpectrum.Gauss.admissible
#print FlatSpectrum.Gauss.point
#print FlatSpectrum.Transfer.gamma
#print FlatSpectrum.Gauss.haarMean
#print FlatSpectrum.Gauss.sample
#print FlatSpectrum.Gauss.phases
#check FlatSpectrum.Gauss.high_order_equidistribution
#check FlatSpectrum.gaussInput_of_rojasLeon
#print axioms FlatSpectrum.Gauss.high_order_equidistribution
#print axioms FlatSpectrum.gaussInput_of_rojasLeon

#print FlatSpectrum.flat_spectra
#print FlatSpectrum.graph_energy_sequence

#check FlatSpectrum.graph_energy
#print FlatSpectrum.EnergyBudget
#print axioms FlatSpectrum.graph_energy
#check ZMod.stdAddChar_coe
#check FlatSpectrum.Gauss.haarMean_const
#check FlatSpectrum.Gauss.independent_of_injective
#check FlatSpectrum.Gauss.card_small
#check FlatSpectrum.Gauss.average_remove
#check FlatSpectrum.Gauss.haarMean_neg

/- Direct check of the exact quantifiers in Nikiforov's Conjecture 5, eq. (4).
   This test is a standalone client of the library. -/
theorem Audit.nikiforov_five {c : ℝ} (external : RojasLeon)
    (hc : 0 < c) (hc' : c ≤ 1/2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      (G.edgeFinset.card : ℝ) ≤ c * (n : ℝ)^2 / 2 ∧
      (1 - ε) * √(c * (1 - c)) * ((n : ℝ) * √(n : ℝ)) ≤ energy G := by
  obtain ⟨G,hG,hE⟩ := graph_energy_sequence external hc hc'
  intro ε hε
  have hb := hE.eventually (lt_mem_nhds (show 1 - ε < 1 by linarith))
  have hs : 0 < scale c := Real.sqrt_pos_of_pos (mul_pos hc (by linarith))
  filter_upwards [hG, hb, eventually_gt_atTop (0 : ℕ)] with n hg he hn
  refine ⟨G n, hg.2, ?_⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpos := mul_pos hs (mul_pos hn' (Real.sqrt_pos_of_pos hn'))
  rw [mul_assoc]
  exact ((lt_div_iff₀ hpos).mp he).le

#check Audit.nikiforov_five
#print axioms Audit.nikiforov_five
