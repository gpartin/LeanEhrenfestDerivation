/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanEhrenfestDerivation.Native

/-! # Native energy in a live homogeneous reference and a scope test -/

namespace Ehrenfest

noncomputable section

open LeanEinstein.V37Substrate LeanEinstein.Stage1.InfiniteDynamics Stage1Native.SharedAction

/-- The exact native state with a homogeneous regulator and no background matter. -/
def regulatorOnly (z : ℂ) : Field :=
  ⟨fun _ => ![0, 0, 0], fun _ => ![0, 0, z]⟩

/-- The native onsite chi well on a homogeneous regulator. -/
def referenceWell (z : ℂ) : ℝ :=
  LeanEinstein.FlatClock.well chi0 (Complex.normSq z)

/-- The full native update on this spatially uniform family. The absence of
bond contributions follows from equality of the two endpoints. -/
theorem homogeneous_regulator_step (dt : ℝ) (old z : ℂ) :
    next dt (regulatorOnly old) (regulatorOnly z) =
      regulatorOnly (2*z - old - (dt : ℂ)^2 *
        ((3 * (Complex.normSq z - (19 : ℝ)^2)^5 / (19 : ℝ)^8 : ℝ) : ℂ) * z) := by
  have hc (w : ℂ) (x : CubicSite) :
      Stage1Native.scalarC19Laplacian infiniteGeometry (fun _ => w) x = 0 := by
    simp [Stage1Native.scalarC19Laplacian]
  unfold next
  conv_rhs => unfold regulatorOnly
  rw [State.mk.injEq]
  constructor
  · funext x j
    fin_cases j <;>
      simp [advance, regulatorOnly, gradP, areaLap, lap, W, wedge, adj,
        Stage1Native.c3Add, Stage1Native.c3ScaleReal, density, Fin.sum_univ_succ, hc]
  · funext x j
    fin_cases j <;>
      simp [advance, regulatorOnly, gradC, areaLap, lap, W, wedge, adj,
        Stage1Native.c3Add, Stage1Native.c3ScaleReal, density, Fin.sum_univ_succ, hc]; ring

theorem reference_energy_nonzero (r : ℝ) (h : 0 < r) (hr : r < chi0) :
    0 < referenceWell (r : ℂ) := by
  have h1 : r^2 - chi0^2 ≠ 0 := by
    have hp : 0 < chi0+r := by unfold chi0; positivity
    nlinarith [mul_pos (sub_pos.mpr hr) hp]
  unfold referenceWell LeanEinstein.FlatClock.well
  rw [Complex.normSq_ofReal]
  have he : 0 < (r^2 - chi0^2)^6 := by
    rw [show (6 : ℕ) = 2*3 by decide, pow_mul]
    exact pow_pos (sq_pos_of_ne_zero h1) 3
  exact div_pos (by simpa only [pow_two] using he) (by unfold chi0; positivity)

/-- A regulator dent below the vacuum, prepared at rest, starts rising under
the unmodified synchronous step. It cannot be treated as a static reference
for the free-packet theorem. -/
theorem resting_dent_rises (dt r : ℝ) (ht : 0 < dt) (hr : 0 < r) (hv : r < chi0)
    (x : CubicSite) :
    r < ((next dt (regulatorOnly (r : ℂ)) (regulatorOnly (r : ℂ))).chi x 2).re := by
  rw [homogeneous_regulator_step]
  have hk : r^2 - (19 : ℝ)^2 < 0 := by
    unfold chi0 at hv
    nlinarith [mul_pos (sub_pos.mpr hv) (show 0 < 19+r by positivity)]
  have hp : (r^2 - (19 : ℝ)^2)^5 < 0 := Odd.pow_neg (by decide) hk
  have hco : 3 * (r^2 - (19 : ℝ)^2)^5 / (19 : ℝ)^8 < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hm := mul_neg_of_neg_of_pos hco hr
  have hm' := mul_neg_of_pos_of_neg (sq_pos_of_pos ht) hm
  simp [regulatorOnly, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]
  nlinarith

/-- Actual homogeneous regulator restoring coefficient. -/
def regulatorRate (r : ℝ) : ℝ := 3 * (r^2 - (19 : ℝ)^2)^5 / (19 : ℝ)^8

/-- A clock built from the same χ field, with prepared radius and initial
phase velocity selected from the exact centered regulator recurrence. -/
def occupiedChi (dt r : ℝ) (n : ℕ) : ℂ :=
  Stage1Native.V2.clockAmplitude (r^2) dt (regulatorRate r) n

theorem occupied_chi_radius (dt r : ℝ) (n : ℕ)
    (h : 0 ≤ Stage1Native.V2.centeredPhaseRateSq dt (regulatorRate r)) :
    Complex.normSq (occupiedChi dt r n) = r^2 := by
  rw [occupiedChi, Stage1Native.V2.clock_norm (r^2) dt (regulatorRate r) n h,
    Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (sq_nonneg r)]

/-- The energy-carrying reference is an exact V3.7 solution. Its regulator
keeps moving while its radius stays fixed. -/
theorem occupied_background_step (dt r : ℝ)
    (h : 0 ≤ Stage1Native.V2.centeredPhaseRateSq dt (regulatorRate r)) (n : ℕ) :
    next dt (regulatorOnly (occupiedChi dt r n)) (regulatorOnly (occupiedChi dt r (n+1))) =
      regulatorOnly (occupiedChi dt r (n+2)) := by
  rw [homogeneous_regulator_step, occupied_chi_radius dt r (n+1) h]
  apply congrArg regulatorOnly
  calc
    _ = 2 * occupiedChi dt r (n+1) - occupiedChi dt r n +
      (dt^2 : ℂ) * (-((regulatorRate r : ℝ) : ℂ) * occupiedChi dt r (n+1)) := by
      unfold regulatorRate
      ring
    _ = _ := (Stage1Native.V2.clock_recurrence (r^2) dt (regulatorRate r) n h).symm

theorem occupied_chi_well_positive (dt r : ℝ) (hr : 19 < r) (n : ℕ)
    (h : 0 ≤ Stage1Native.V2.centeredPhaseRateSq dt (regulatorRate r)) :
    0 < referenceWell (occupiedChi dt r n) := by
  rw [referenceWell, occupied_chi_radius dt r n h, LeanEinstein.FlatClock.well]
  have hR : 0 < r^2 - chi0^2 := by
    unfold chi0
    nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < r+19 by linarith)]
  exact div_pos (pow_pos hR 6) (by norm_num [chi0])

/-- A transverse perturbation at one layer of a homogeneous live regulator. -/
def occupiedLine (z : ℂ) (u : Transverse) (e : ℝ) : Field :=
  ⟨(vacuumLine u e).psi, (regulatorOnly z).chi⟩

private theorem occupied_area_difference (z : ℂ) (u : ScalarField) (e : ℝ)
    (x : CubicSite) :
    difference19 (fun y => -(z * ((e : ℂ) * u y))) x =
      -(z * ((e : ℂ) * difference19 u x)) := by
  unfold difference19 Stage1Native.scalarC19Laplacian
  rw [show -(z * ((e : ℂ) *
    ∑ d : C19Neighbor, (c19Weight d : ℂ) *
      (u x - u (infiniteGeometry.neighbor x d)))) =
      (-z * (e : ℂ)) * ∑ d : C19Neighbor, (c19Weight d : ℂ) *
        (u x - u (infiniteGeometry.neighbor x d)) by ring, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

private theorem regulator_norm_pair (z : ℂ) :
    (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Exact linear and cubic matter coefficients on one homogeneous
regulator layer. The modulus, rather than the angle, sets the tangent
stiffness. -/
theorem occupied_gradient_expansion (z : ℂ) (u : Transverse) (e : ℝ)
    (x : CubicSite) (a : Fin 2) :
    gradP (occupiedLine z u e) x a.castSucc =
      (e : ℂ) * ((Complex.normSq z / chi0^2 : ℝ) : ℂ) * stiffness (u a) x +
      (e : ℂ)^3 * ((Complex.normSq (u 0 x) + Complex.normSq (u 1 x) : ℝ) : ℂ) * u a x := by
  have h (v : ScalarField) := occupied_area_difference z v e x
  fin_cases a <;>
    simp [occupiedLine, regulatorOnly, vacuumLine, gradP, areaLap, lap, W, wedge, adj,
      Stage1Native.c3Add, Stage1Native.c3ScaleReal, density, Fin.sum_univ_succ,
      refold_lap, stiffness, chi0, Complex.normSq_ofReal, ← Complex.ofReal_pow]
  · rw [h (u 0)]
    push_cast
    norm_num
    linear_combination (2/361 : ℂ) * (e : ℂ) * difference19 (u 0) x * regulator_norm_pair z
  · rw [h (u 1)]
    push_cast
    norm_num
    linear_combination (2/361 : ℂ) * (e : ℂ) * difference19 (u 1) x * regulator_norm_pair z

/-- On a constant-radius regulator history the matter tangent is the vacuum
recurrence with a derived time rescaling. Both input layers are still
perturbations of the native two-field states. -/
theorem occupied_action_matter_step (dt r : ℝ) (oldChi nowChi : ℂ)
    (hn : Complex.normSq nowChi = r^2) (old now : Transverse)
    (x : CubicSite) (a : Fin 2) :
    HasDerivAt (fun e => (next dt (occupiedLine oldChi old e)
      (occupiedLine nowChi now e)).psi x a.castSucc)
      (transverseStep (dt*r/chi0) (old a) (now a) x) 0 := by
  have hb (z : ℂ) (v : Transverse) (e : ℝ) :
      (occupiedLine z v e).psi x a.castSucc = (e : ℂ) * v a x := by
    fin_cases a <;> rfl
  have he : (fun e => (next dt (occupiedLine oldChi old e)
      (occupiedLine nowChi now e)).psi x a.castSucc) =
      fun e : ℝ => (e : ℂ) * transverseStep (dt*r/chi0) (old a) (now a) x +
        (e : ℂ)^3 * (-(dt : ℂ)^2 *
          ((Complex.normSq (now 0 x) + Complex.normSq (now 1 x) : ℝ) : ℂ) * now a x) := by
    funext e
    simp only [next, advance, hb, occupied_gradient_expansion, hn, transverseStep]
    norm_num [chi0]
    ring
  rw [he]
  exact origin_polynomial_derivative _ _

/-- At fixed homogeneous χ, every matter-induced regulator term is
quadratic in the transverse perturbation. -/
theorem occupied_regulator_gradient (z : ℂ) (u : Transverse) (e : ℝ)
    (x : CubicSite) (j : Fin 3) :
    gradC (occupiedLine z u e) x j = gradC (regulatorOnly z) x j +
      (e : ℂ)^2 * (gradC (occupiedLine z u 1) x j - gradC (regulatorOnly z) x j) := by
  have hc (w : ℂ) :
      difference19 (fun _ => w) x = 0 := by
    simp [difference19, Stage1Native.scalarC19Laplacian]
  have he (v : ScalarField) := occupied_area_difference z v e x
  have h1 (v : ScalarField) : difference19 (fun y => -(z * v y)) x =
      -(z * difference19 v x) := by
    simpa using occupied_area_difference z v 1 x
  fin_cases j <;>
    simp [occupiedLine, regulatorOnly, vacuumLine, gradC, areaLap, lap, W, wedge, adj,
      Stage1Native.c3Add, Stage1Native.c3ScaleReal, density, Fin.sum_univ_succ,
      refold_lap, hc, Complex.normSq_ofReal, ← Complex.ofReal_pow]
  rw [he (u 0), he (u 1), h1 (u 0), h1 (u 1)]
  push_cast
  ring

theorem occupied_action_regulator_step (dt : ℝ) (oldChi nowChi : ℂ)
    (old now : Transverse) (x : CubicSite) (j : Fin 3) :
    HasDerivAt (fun e => (next dt (occupiedLine oldChi old e)
      (occupiedLine nowChi now e)).chi x j) 0 0 := by
  let base := (next dt (regulatorOnly oldChi) (regulatorOnly nowChi)).chi x j
  let q := -(dt : ℂ)^2 *
    (gradC (occupiedLine nowChi now 1) x j - gradC (regulatorOnly nowChi) x j)
  have he : (fun e => (next dt (occupiedLine oldChi old e) (occupiedLine nowChi now e)).chi x j) =
      fun e : ℝ => base + q * (e : ℂ)^2 := by
    funext e
    change 2 * (regulatorOnly nowChi).chi x j - (regulatorOnly oldChi).chi x j -
      (dt : ℂ)^2 * gradC (occupiedLine nowChi now e) x j = _
    rw [occupied_regulator_gradient]
    unfold base q next advance
    ring
  rw [he]
  have hh := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).pow 2).const_mul q).const_add base
  simpa using hh

end

end Ehrenfest
