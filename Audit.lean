import LeanEhrenfestDerivation

open Ehrenfest MeasureTheory
open scoped Ehrenfest

noncomputable section

private def normalizedSpectrum : Spectrum := 1

private def normalizedAxis (a : Fin 3) : AxisSmooth a normalizedSpectrum where
  slope := 0
  along x t := by
    change HasDerivAt (fun _ : ℝ => (1 : ℂ)) 0 t
    exact hasDerivAt_const t 1

example : weight normalizedSpectrum = 1 := by
  simp [weight, normalizedSpectrum]

example (n : ℕ) : mass (packetAt (1/30) normalizedSpectrum n) = 1 := by
  rw [packet_mass_fixed _ (step_stable_small _ (by norm_num) (by norm_num))]
  simp [weight, normalizedSpectrum]

example (a : Fin 3) (n : ℕ) :
    center a (packetAt (1/30) normalizedSpectrum (n+2)) -
      2 * center a (packetAt (1/30) normalizedSpectrum (n+1)) +
      center a (packetAt (1/30) normalizedSpectrum n) = 0 :=
  free_second_difference _ (step_stable_small _ (by norm_num) (by norm_num))
    (normalizedAxis a) n

#print axioms Ehrenfest.action_transverse_step
#print axioms Ehrenfest.action_regulator_step
#print axioms Ehrenfest.packet_recurrence
#print axioms Ehrenfest.synthesis_firstMoment_sum
#print axioms Ehrenfest.synthesis_momentum_sum
#print axioms Ehrenfest.lattice_motion
#print axioms Ehrenfest.lattice_momentum_conserved
#print axioms Ehrenfest.momentum_calibration
#print axioms Ehrenfest.continuum_displacement_bound
#print axioms Ehrenfest.scaled_drift_bound
#print axioms Ehrenfest.packet_onsite_energy_positive
#print axioms Ehrenfest.resting_dent_rises
#print axioms Ehrenfest.occupied_background_step
#print axioms Ehrenfest.occupied_chi_well_positive
#print axioms Ehrenfest.occupied_packet_matter
#print axioms Ehrenfest.occupied_packet_regulator
#print axioms Ehrenfest.occupied_continuum_displacement
