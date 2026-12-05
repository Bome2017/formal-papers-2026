module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "Separable surfaces that are
   critical points of the Dirichlet energy", arXiv:2605.13033, https://arxiv.org/abs/2605.13033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.DiscreteSubset
public import Papers.arxiv_2605_13033.Definitions
public import Papers.arxiv_2605_13033.ExampleOne
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.Compactness.Lindelof
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Separable Critical Points of the Dirichlet Energy: Example 2

This module formalizes Example 2 (`Σ₂`) from Section 5.2 of Rafael López,
*"Separable surfaces that are critical points of the Dirichlet energy"* (`arXiv:2605.13033`),
under standard Lean axioms, together with shared planar harmonic continuation helpers reused by
`Papers.arxiv_2605_13033.ExampleThree`.

## Main declarations

* Shared continuation & separation helpers: `hasDerivAt_artanh`, `contDiffAt_artanh`,
  `laplacian_sep_cosh_eq_zero`, `exists_mem_diff_of_open_nonempty`, `reduce_isDiscrete_harmonic`,
  `isPreconnected_open_convex_diff`, `harmonicOnNhd_of_contDiffOn_of_eq_zero_coord_ne`,
  `analytic_continue_across_ball`, `planeAffineIso`, `planeAffineIso_false_apply`,
  `planeAffineIso_true_apply`, `harmonicOnNhd_affine_combo`, `isOpen_rect_Ioo`, and
  `convex_rect_Ioo`.
* Example 2 (`Σ₂`): `f₂`, `g₂` (`g₂_def`), `h₂` (`h₂_def`), `h₂Inv` (`h₂Inv_def`), `z₁_bd`
  (`z₁_bd_def`), `cuboidBase₂` (`cuboidBase₂_def`), `z₂Fun` (`z₂Fun_def`),
  `sigma₂_implicit`, `harmonicOnNhd_z₂Fun`, `tendsto_z₂Fun_L₁`–`tendsto_z₂Fun_L₄`,
  `sigma₂Extended`, `exists_global_doubly_periodic_extension_sigma₂`,
  `not_exists_global_harmonic_graph_sigma₂`, and `sigma₂_sign_erratum`.

## Source correspondence

* Section 5.2, lines 548–598 (equation `\eqref{ex2}` and the Proposition on lines 591–592).

## Formalization Notes

* Section 5.2 (lines 565, 576, 583–586): the sign choice `f(x) = i M(ix, 2)` gives
  `lim_{x → ±x₀} f(x) = ∓∞` and `(x₀, x₀, z₁_bd)` as a limit point, whereas `L₁, L₂` at
  `z = z₁_bd` and `L₃, L₄` at `z = -z₁_bd` require `+f₂(x)`. Also `Σ₂` is doubly periodic in `ℝ³`
  with non-horizontal periods `(4x₀, 0, -4z₁_bd)` and `(0, 4x₀, -4z₁_bd)` and vertical period
  `(0, 0, 8z₁_bd)`, not a single-valued graph on `ℝ²` minus a discrete set.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_13033

open Real TauCeti.Real Filter Set InnerProductSpace
open scoped ContDiff Topology

/-! ### Shared analytic, hyperbolic, elliptic, and planar continuation helpers -/

section SharedHelpers

private lemma one_div_sqrt_two_sq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by simp

private lemma one_div_sqrt_two_sq_lt_one : (1 / √2 : ℝ) ^ 2 < 1 := by
  rw [one_div_sqrt_two_sq]; norm_num

private lemma one_div_sqrt_two_pos : (0 : ℝ) < 1 / √2 := by positivity

private lemma sqrt_two_ne_zero : (√2 : ℝ) ≠ 0 := by positivity

private lemma contDiff_jacobiElliptic_nat {k : ℝ} (hk : k ^ 2 < 1) (n : ℕ) :
    ContDiff ℝ n (jacobiSn k) ∧ ContDiff ℝ n (jacobiCn k) ∧ ContDiff ℝ n (jacobiDn k) := by
  induction n with
  | zero =>
    exact ⟨contDiff_zero.2 (continuous_jacobiSn k),
      contDiff_zero.2 (continuous_jacobiCn k), contDiff_zero.2 (continuous_jacobiDn k)⟩
  | succ n ih =>
    rcases ih with ⟨hsn, hcn, hdn⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun u ↦ (hasDerivAt_jacobiSn hk u).differentiableAt,
        fun h ↦ absurd h (by simp), ?_⟩
      rw [show deriv (jacobiSn k) = fun u ↦ jacobiCn k u * jacobiDn k u from
        funext fun u ↦ (hasDerivAt_jacobiSn hk u).deriv]
      exact hcn.mul hdn
    · rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun u ↦ (hasDerivAt_jacobiCn hk u).differentiableAt,
        fun h ↦ absurd h (by simp), ?_⟩
      rw [show deriv (jacobiCn k) = fun u ↦ -jacobiSn k u * jacobiDn k u from
        funext fun u ↦ (hasDerivAt_jacobiCn hk u).deriv]
      exact hsn.neg.mul hdn
    · rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun u ↦ (hasDerivAt_jacobiDn hk u).differentiableAt,
        fun h ↦ absurd h (by simp), ?_⟩
      rw [show deriv (jacobiDn k) = fun u ↦ -k ^ 2 * jacobiSn k u * jacobiCn k u from
        funext fun u ↦ (hasDerivAt_jacobiDn hk u).deriv]
      exact (contDiff_const.mul hsn).mul hcn

private lemma contDiff_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) : ContDiff ℝ ∞ (jacobiSn k) :=
  contDiff_infty.2 fun n ↦ (contDiff_jacobiElliptic_nat hk n).1

private lemma contDiff_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) : ContDiff ℝ ∞ (jacobiCn k) :=
  contDiff_infty.2 fun n ↦ (contDiff_jacobiElliptic_nat hk n).2.1

private lemma contDiff_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) : ContDiff ℝ ∞ (jacobiDn k) :=
  contDiff_infty.2 fun n ↦ (contDiff_jacobiElliptic_nat hk n).2.2

/-- On `(-1, 1)`, `Real.artanh` has derivative `1 / (1 - t ^ 2)`. -/
lemma hasDerivAt_artanh {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt Real.artanh (1 / (1 - t ^ 2)) t := by
  have hev : Real.artanh =ᶠ[𝓝 t] fun s ↦ 1 / 2 * Real.log ((1 + s) / (1 - s)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hs)
  have h1 : 1 + t ≠ 0 := by linarith [ht.1]
  have h2 : 1 - t ≠ 0 := by linarith [ht.2]
  have hdiv := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).div
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)) h2
  change HasDerivAt (fun s ↦ (1 + s) / (1 - s))
    (((0 + 1) * (1 - t) - (1 + t) * (0 - 1)) / (1 - t) ^ 2) t at hdiv
  refine ((hdiv.log (div_ne_zero h1 h2)).const_mul (1 / 2 : ℝ) |>.congr_of_eventuallyEq
    hev).congr_deriv ?_
  rw [show 1 - t ^ 2 = (1 + t) * (1 - t) by ring]
  field_simp [h1, h2]; ring

/-- On `(-1, 1)`, `Real.artanh` is `C^n` for any smoothness order `n : ℕ∞ω`. -/
lemma contDiffAt_artanh {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) {n : ℕ∞ω} :
    ContDiffAt ℝ n Real.artanh t := by
  have hev : (fun s ↦ 1 / 2 * Real.log ((1 + s) / (1 - s))) =ᶠ[𝓝 t] Real.artanh := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hs)).symm
  have hdiv : ContDiffAt ℝ n (fun s ↦ (1 + s) / (1 - s)) t :=
    (contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id)
      (by linarith [ht.2])
  exact (contDiffAt_const.mul (hdiv.log (div_ne_zero (by linarith [ht.1])
    (by linarith [ht.2])))).congr_of_eventuallyEq hev.symm

private lemma artanh_neg (u : ℝ) : Real.artanh (-u) = -Real.artanh u := by
  by_cases h1 : 1 + u = 0
  · rw [show u = -1 by linarith]; simp [Real.artanh]
  · by_cases h2 : 1 - u = 0
    · rw [show u = 1 by linarith]; simp [Real.artanh]
    · rw [Real.artanh, Real.artanh, show (1 + -u) / (1 - -u) = ((1 + u) / (1 - u))⁻¹ by
        rw [inv_div]; field_simp [h1, show 1 - -u ≠ 0 by intro h; apply h1; linarith]; ring,
        Real.sqrt_inv, Real.log_inv]

private lemma tanh_sub (a b : ℝ) :
    Real.tanh (a - b) = (Real.tanh a - Real.tanh b) / (1 - Real.tanh a * Real.tanh b) := by
  rw [sub_eq_add_neg, Real.tanh_add, Real.tanh_neg]; ring

private lemma cosh_two_mul' (x : ℝ) : Real.cosh (2 * x) = 2 * Real.cosh x ^ 2 - 1 := by
  rw [Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq x]

private lemma cosh_two_mul'' (x : ℝ) : Real.cosh (2 * x) = 2 * Real.sinh x ^ 2 + 1 := by
  rw [Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq x]

private lemma tendsto_sinh_atTop : Filter.Tendsto Real.sinh Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono' Filter.atTop
    (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun _ hx ↦ Real.self_le_sinh_iff.2 hx)
    tendsto_id

private lemma tendsto_sinh_atBot : Filter.Tendsto Real.sinh Filter.atBot Filter.atBot := by
  simpa [Function.comp_def, Real.sinh_neg] using
    tendsto_sinh_atTop.comp Filter.tendsto_neg_atBot_atTop

private lemma tendsto_arctan_sinh_atTop :
    Filter.Tendsto (fun w : ℝ ↦ Real.arctan (Real.sinh w)) Filter.atTop (𝓝 (Real.pi / 2)) :=
  (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_sinh_atTop

private lemma tendsto_arctan_sinh_atBot :
    Filter.Tendsto (fun w : ℝ ↦ Real.arctan (Real.sinh w)) Filter.atBot (𝓝 (-(Real.pi / 2))) :=
  (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp tendsto_sinh_atBot

/-- General Laplacian vanishing lemma for separable harmonic surfaces `φ(x, y) = ψ(F x + G y)`
whose profiles `F, G, ψ` satisfy the hyperbolic separation ODE system with parameters `c, a`. -/
lemma laplacian_sep_cosh_eq_zero {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    {F G ψ : ℝ → ℝ} (c a : ℝ) (hF : ContDiffOn ℝ 2 F I) (hG : ContDiffOn ℝ 2 G J)
    (hψ : ∀ w : ℝ, HasDerivAt ψ (-(1 / √2) / Real.cosh (w + c)) w)
    (hF1 : ∀ x ∈ I, deriv F x ^ 2 = Real.cosh (2 * F x + c) + a)
    (hF2 : ∀ x ∈ I, deriv (deriv F) x = Real.sinh (2 * F x + c))
    (hG1 : ∀ y ∈ J, deriv G y ^ 2 = Real.cosh (2 * G y + c) - a)
    (hG2 : ∀ y ∈ J, deriv (deriv G) y = Real.sinh (2 * G y + c))
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ {p | p 0 ∈ I ∧ p 1 ∈ J})
    (hφ_eq : ∀ p, p 0 ∈ I → p 1 ∈ J → φ p = ψ (F (p 0) + G (p 1)))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 ∈ I ∧ p 1 ∈ J) :
    Laplacian.laplacian φ p = 0 := by
  let x := p 0; let y := p 1
  have hΩ : IsOpen {q : EuclideanSpace ℝ (Fin 2) | q 0 ∈ I ∧ q 1 ∈ J} :=
    (hI.preimage (EuclideanSpace.proj 0).continuous).inter
      (hJ.preimage (EuclideanSpace.proj 1).continuous)
  have hderiv : ∀ (K : Set ℝ), IsOpen K → ∀ (H : ℝ → ℝ), ContDiffOn ℝ 2 H K →
      ∀ t ∈ K, HasDerivAt H (deriv H t) t := fun _ hK _ hH _ ht ↦
    ((hH.differentiableOn (by norm_num)).differentiableAt (hK.mem_nhds ht)).hasDerivAt
  have hderiv2 : ∀ (K : Set ℝ), IsOpen K → ∀ (H : ℝ → ℝ), ContDiffOn ℝ 2 H K →
      ∀ t ∈ K, HasDerivAt (deriv H) (deriv (deriv H) t) t := fun _ hK _ hH _ ht ↦
    (((hH.deriv_of_isOpen hK (m := 1) (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (hK.mem_nhds ht)).hasDerivAt
  have hpdX_nhds : (fun t ↦ pdX φ t y) =ᶠ[𝓝 x]
      fun t ↦ -(1 / √2) * deriv F t / Real.cosh (F t + G y + c) := by
    filter_upwards [hI.mem_nhds hp.1] with t ht
    have hev : (fun s ↦ φ (pt s y)) =ᶠ[𝓝 t] fun s ↦ ψ (F s + G y) := by
      filter_upwards [hI.mem_nhds ht] with s hs
      simpa [pt_zero, pt_one] using hφ_eq (pt s y) (by simpa using hs) (by simpa using hp.2)
    have hcomp := (hψ (F t + G y)).comp t ((hderiv I hI F hF t ht).add_const (G y))
    change HasDerivAt (fun s ↦ ψ (F s + G y)) _ t at hcomp
    rw [pdX_def, hev.deriv_eq, hcomp.deriv]; ring
  have hpdXX : pdXX φ x y = -(1 / √2) * (deriv (deriv F) x * Real.cosh (F x + G y + c) -
      deriv F x ^ 2 * Real.sinh (F x + G y + c)) / Real.cosh (F x + G y + c) ^ 2 := by
    have hdiv := ((hderiv2 I hI F hF x hp.1).const_mul (-(1 / √2))).div
      (((hderiv I hI F hF x hp.1).add_const (G y)).add_const c).cosh (Real.cosh_pos _).ne'
    change HasDerivAt (fun t ↦ -(1 / √2) * deriv F t / Real.cosh (F t + G y + c)) _ x at hdiv
    rw [pdXX_def, hpdX_nhds.deriv_eq, hdiv.deriv]; ring
  have hpdY_nhds : (fun s ↦ pdY φ x s) =ᶠ[𝓝 y]
      fun s ↦ -(1 / √2) * deriv G s / Real.cosh (F x + G s + c) := by
    filter_upwards [hJ.mem_nhds hp.2] with s hs
    have hev : (fun r ↦ φ (pt x r)) =ᶠ[𝓝 s] fun r ↦ ψ (F x + G r) := by
      filter_upwards [hJ.mem_nhds hs] with r hr
      simpa [pt_zero, pt_one] using hφ_eq (pt x r) (by simpa using hp.1) (by simpa using hr)
    have hcomp := (hψ (F x + G s)).comp s ((hderiv J hJ G hG s hs).const_add (F x))
    change HasDerivAt (fun r ↦ ψ (F x + G r)) _ s at hcomp
    rw [pdY_def, hev.deriv_eq, hcomp.deriv]; ring
  have hpdYY : pdYY φ x y = -(1 / √2) * (deriv (deriv G) y * Real.cosh (F x + G y + c) -
      deriv G y ^ 2 * Real.sinh (F x + G y + c)) / Real.cosh (F x + G y + c) ^ 2 := by
    have hdiv := ((hderiv2 J hJ G hG y hp.2).const_mul (-(1 / √2))).div
      (((hderiv J hJ G hG y hp.2).const_add (F x)).add_const c).cosh (Real.cosh_pos _).ne'
    change HasDerivAt (fun s ↦ -(1 / √2) * deriv G s / Real.cosh (F x + G s + c)) _ y at hdiv
    rw [pdYY_def, hpdY_nhds.deriv_eq, hdiv.deriv]; ring
  have hΔ := laplacian_pt_eq (hφ.contDiffAt (hΩ.mem_nhds (by simpa [x, y] using hp)))
  rw [pt_eta p] at hΔ
  rw [hΔ, hpdXX, hpdYY, hF1 x hp.1, hF2 x hp.1, hG1 y hp.2, hG2 y hp.2, ← add_div, ← mul_add]
  have h1 : Real.sinh (2 * F x + c) * Real.cosh (F x + G y + c) -
      Real.cosh (2 * F x + c) * Real.sinh (F x + G y + c) = Real.sinh (F x - G y) := by
    rw [show F x - G y = (2 * F x + c) - (F x + G y + c) by ring, Real.sinh_sub]
  have h2 : Real.sinh (2 * G y + c) * Real.cosh (F x + G y + c) -
      Real.cosh (2 * G y + c) * Real.sinh (F x + G y + c) = -Real.sinh (F x - G y) := by
    rw [show -Real.sinh (F x - G y) = Real.sinh ((2 * G y + c) - (F x + G y + c)) by
      rw [← Real.sinh_neg]; congr 1; ring, Real.sinh_sub]
  have hzero : (Real.sinh (2 * F x + c) * Real.cosh (F x + G y + c) -
      (Real.cosh (2 * F x + c) + a) * Real.sinh (F x + G y + c)) +
      (Real.sinh (2 * G y + c) * Real.cosh (F x + G y + c) -
      (Real.cosh (2 * G y + c) - a) * Real.sinh (F x + G y + c)) = 0 := by
    linear_combination h1 + h2
  rw [hzero, mul_zero, zero_div]

private lemma norm_single_zero :
    ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp)

private lemma infinite_Ioo {a b : ℝ} (hab : a < b) : (Set.Ioo a b).Infinite := by
  let f : ℕ → ℝ := fun n ↦ a + (b - a) / ((n : ℝ) + 2)
  have hinj : Function.Injective f := fun m n hmn ↦ by
    have hm : (m : ℝ) + 2 ≠ 0 := by positivity
    have hn : (n : ℝ) + 2 ≠ 0 := by positivity
    have h1 : (b - a) / ((m : ℝ) + 2) = (b - a) / ((n : ℝ) + 2) := by simpa [f] using hmn
    field_simp [(sub_pos.mpr hab).ne', hm, hn] at h1
    exact Nat.cast_injective (by linarith : (m : ℝ) = n)
  exact Set.infinite_of_injective_forall_mem hinj fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hgt : (1 : ℝ) < (n : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    exact ⟨by simp only [f]; linarith [div_pos (sub_pos.mpr hab) hpos],
      by simp only [f]; linarith [div_lt_self (sub_pos.mpr hab) hgt]⟩

private lemma finite_inter_of_isClosed_isDiscrete {E : Type*} [NormedAddCommGroup E]
    {S K : Set E} (hSc : IsClosed S) (hSd : IsDiscrete S) (hK : IsCompact K) :
    (K ∩ S).Finite := by
  have him := (tendsto_cofinite_cocompact_iff.mp
    (hSc.tendsto_coe_cofinite_of_isDiscrete hSd) K hK).image Subtype.val
  convert him using 1; ext p; simp [and_comm]

/-- A nonempty open set in `ℝ²` cannot be covered by a discrete set `S`. -/
lemma exists_mem_diff_of_open_nonempty {S Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hSd : IsDiscrete S) (hQo : IsOpen Q) (hQne : Q.Nonempty) : (Q \ S).Nonempty := by
  obtain ⟨p, hp⟩ := hQne
  by_contra hnone
  have hsub : Q ⊆ S := Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hnone)
  obtain ⟨U, hUo, hUS⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hSd p (hsub hp)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hUo.inter hQo) p
    ⟨(hUS ▸ Set.mem_singleton p).1, hp⟩
  let q : EuclideanSpace ℝ (Fin 2) := p + (r / 2) • EuclideanSpace.single 0 1
  have hq_dist : dist q p < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      norm_single_zero, mul_one]
    linarith
  have hqU : q ∈ U ∩ S := ⟨(hball hq_dist).1, hsub (hball hq_dist).2⟩
  rw [hUS, Set.mem_singleton_iff] at hqU
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hqU
  simp [q, hr.ne'] at h0

/-- Replaces an arbitrary discrete singular set `S` for a harmonic function `u` by the closed
discrete non-harmonic locus `S' = {p | HarmonicAt u p}ᶜ`, preserving agreement on `Q \ S'`. -/
lemma reduce_isDiscrete_harmonic {Q S : Set (EuclideanSpace ℝ (Fin 2))}
    {u zFun : EuclideanSpace ℝ (Fin 2) → ℝ} (hQo : IsOpen Q) (hSd : IsDiscrete S)
    (hu : HarmonicOnNhd u Sᶜ) (hz_cont : ContinuousOn zFun Q) (hagree : Set.EqOn u zFun (Q \ S)) :
    ∃ S' : Set (EuclideanSpace ℝ (Fin 2)),
      IsClosed S' ∧ IsDiscrete S' ∧ HarmonicOnNhd u S'ᶜ ∧ Set.EqOn u zFun (Q \ S') := by
  refine ⟨({p | HarmonicAt u p})ᶜ, isClosed_compl_iff.mpr (isOpen_setOfPred_harmonicAt u),
    hSd.mono fun p hp ↦ by by_contra hpS; exact hp (hu p hpS), fun p hp ↦ by simpa using hp,
    fun p hp ↦ ?_⟩
  by_contra hne
  obtain ⟨ε, hε, hball_u⟩ := Metric.continuousAt_iff.mp
    ((by simpa using hp.2 : HarmonicAt u p).1.continuousAt) (dist (u p) (zFun p) / 2)
    (half_pos (dist_pos.mpr hne))
  obtain ⟨δ, hδ, hball_z⟩ := Metric.continuousWithinAt_iff.mp
    (hz_cont.continuousWithinAt hp.1) (dist (u p) (zFun p) / 2) (half_pos (dist_pos.mpr hne))
  obtain ⟨η, hη, hball_Q⟩ := Metric.isOpen_iff.mp hQo p hp.1
  obtain ⟨q, hq⟩ := exists_mem_diff_of_open_nonempty hSd Metric.isOpen_ball
    (Metric.nonempty_ball.mpr (lt_min (lt_min hε hδ) hη))
  have hqQ : q ∈ Q := hball_Q ((Metric.mem_ball.1 hq.1).trans_le (min_le_right _ _))
  have hqu := hball_u ((Metric.mem_ball.1 hq.1).trans_le
    ((min_le_left _ _).trans (min_le_left _ _)))
  have hqz := hball_z hqQ ((Metric.mem_ball.1 hq.1).trans_le
    ((min_le_left _ _).trans (min_le_right _ _)))
  rw [hagree ⟨hqQ, hq.2⟩, dist_comm] at hqu
  linarith [dist_triangle (u p) (zFun q) (zFun p)]

private lemma subsingleton_mem_segment_perp {a m v q : EuclideanSpace ℝ (Fin 2)}
    (horth : ⟪v, m - a⟫_ℝ = 0) (hv : 0 < ‖v‖) (hma : 0 < ‖m - a‖) (hqa : q ≠ a) :
    {t : ℝ | q ∈ segment ℝ a (m + t • v)}.Subsingleton := by
  intro t₁ ht₁ t₂ ht₂
  obtain ⟨u₁, v₁, hu₁, hv₁, huv₁, hseg₁⟩ := ht₁
  obtain ⟨u₂, v₂, hu₂, hv₂, huv₂, hseg₂⟩ := ht₂
  have hv1 : 0 < v₁ := lt_of_le_of_ne hv₁ fun h ↦ hqa (by
    have hu : u₁ = 1 := by linarith
    simpa [← h, hu] using hseg₁.symm)
  have hdiff : ∀ {u v' t : ℝ}, u + v' = 1 → u • a + v' • (m + t • v) = q →
      q - a = v' • ((m - a) + t • v) := fun {u v' t} huv hseg ↦ by
    rw [← hseg, show u = 1 - v' by linarith]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hd1 := hdiff huv₁ hseg₁; have hd2 := hdiff huv₂ hseg₂
  have hin : ∀ {v' t : ℝ}, q - a = v' • ((m - a) + t • v) →
      ⟪q - a, m - a⟫_ℝ = v' * ‖m - a‖ ^ 2 := fun h ↦ by
    simp only [h, inner_smul_left, inner_add_left, horth, real_inner_self_eq_norm_sq,
      starRingEnd_apply, star_trivial]; ring
  have hv_eq : v₁ = v₂ :=
    mul_right_cancel₀ (pow_ne_zero 2 hma.ne') ((hin hd1).symm.trans (hin hd2))
  subst hv_eq
  have hadd : (m - a) + t₁ • v = (m - a) + t₂ • v :=
    smul_right_injective _ hv1.ne' (hd1.symm.trans hd2)
  exact smul_left_injective ℝ (norm_pos_iff.mp hv) (add_left_cancel hadd)

/-- Removing a closed discrete set `S` from a planar open convex set `Q` leaves a preconnected
(indeed path-connected) open set `Q \ S`. -/
lemma isPreconnected_open_convex_diff {Q S : Set (EuclideanSpace ℝ (Fin 2))}
    (hQo : IsOpen Q) (hQc : Convex ℝ Q) (hSc : IsClosed S) (hSd : IsDiscrete S) :
    IsPreconnected (Q \ S) := by
  by_cases hne : (Q \ S).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isPreconnected_empty
  refine IsConnected.isPreconnected (IsPathConnected.isConnected ⟨hne.some, hne.some_mem,
    fun {b} hb ↦ ?_⟩)
  let a := hne.some; have ha : a ∈ Q \ S := hne.some_mem
  by_cases hab : a = b
  · subst hab; exact JoinedIn.refl ha
  let d := b - a; have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hab))
  let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (a + b)
  have hma : m - a = (1 / 2 : ℝ) • d := by
    ext i; simp only [m, d, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hmb : m - b = -(1 / 2 : ℝ) • d := by
    ext i; simp only [m, d, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hmQ : m ∈ Q := by
    rw [show m = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b by ext i; simp [m]]
    exact hQc ha.1 hb.1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hQo m hmQ
  let v : EuclideanSpace ℝ (Fin 2) := pt (-d 1) (d 0)
  have hvd : ⟪v, d⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [v]; ring
  have hv_norm : ‖v‖ = ‖d‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]; simp [v]; ring)
  have hv_pos : 0 < ‖v‖ := hv_norm ▸ hd_pos
  let δ : ℝ := r / (2 * ‖v‖); have hδ : 0 < δ := by positivity
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    convexHull ℝ ({a, b, m + δ • v, m + (-δ) • v} : Set (EuclideanSpace ℝ (Fin 2)))
  have hK_fin : ({a, b, m + δ • v, m + (-δ) • v} : Set (EuclideanSpace ℝ (Fin 2))).Finite := by
    simp only [Set.finite_insert, Set.finite_singleton]
  have hKS_fin : (K ∩ S).Finite :=
    finite_inter_of_isClosed_isDiscrete hSc hSd (hK_fin.isCompact_convexHull (𝕜 := ℝ))
  have hm_ball : ∀ t ∈ Set.Ioo (-δ) δ, m + t • v ∈ Q := fun t ht ↦ hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |t| * ‖v‖ < δ * ‖v‖ := mul_lt_mul_of_pos_right (abs_lt.mpr ht) hv_pos
      _ = r / 2 := by simp [δ]; field_simp [hv_pos.ne']
      _ < r := by linarith)
  have hm_K : ∀ t ∈ Set.Ioo (-δ) δ, m + t • v ∈ K := fun t ht ↦ by
    let θ : ℝ := (t + δ) / (2 * δ)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith [ht.1]) (by linarith)
    have hθ1 : θ ≤ 1 := (div_le_one (by linarith : 0 < 2 * δ)).2 (by linarith [ht.2])
    have hlin : (1 - θ) • (m + (-δ) • v) + θ • (m + δ • v) = m + t • v := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, θ]
      field_simp [hδ.ne']; ring
    rw [← hlin]
    exact convex_convexHull ℝ _
      (subset_convexHull ℝ _ (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto))
      (subset_convexHull ℝ _ (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto))
      (by linarith) hθ0 (by ring)
  let bad : Set ℝ := ⋃ q ∈ K ∩ S,
    {t ∈ Set.Ioo (-δ) δ | q ∈ segment ℝ a (m + t • v) ∨ q ∈ segment ℝ b (m + t • v)}
  have hbad_fin : bad.Finite := hKS_fin.biUnion fun q hqS ↦ by
    have hsub : {t ∈ Set.Ioo (-δ) δ |
        q ∈ segment ℝ a (m + t • v) ∨ q ∈ segment ℝ b (m + t • v)} ⊆
        {t | q ∈ segment ℝ a (m + t • v)} ∪ {t | q ∈ segment ℝ b (m + t • v)} :=
      fun _ ht ↦ ht.2
    have hma_pos : 0 < ‖m - a‖ := by
      rw [hma, norm_smul, Real.norm_of_nonneg (by positivity)]; exact mul_pos (by positivity) hd_pos
    have hmb_pos : 0 < ‖m - b‖ := by
      rw [hmb, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
      exact mul_pos (by positivity) hd_pos
    exact ((subsingleton_mem_segment_perp (a := a) (m := m) (v := v) (q := q)
      (by rw [hma, inner_smul_right, hvd, mul_zero]) hv_pos hma_pos
      (fun h ↦ ha.2 (h ▸ hqS.2))).finite.union
      (subsingleton_mem_segment_perp (a := b) (m := m) (v := v) (q := q)
      (by rw [hmb, inner_smul_right, hvd, mul_zero]) hv_pos hmb_pos
      (fun h ↦ hb.2 (h ▸ hqS.2))).finite).subset hsub
  obtain ⟨t, ht_mem, ht_nbad⟩ := ((infinite_Ioo (by linarith : -δ < δ)).sdiff hbad_fin).nonempty
  have hnot : ∀ q ∈ S, q ∉ segment ℝ a (m + t • v) ∧ q ∉ segment ℝ b (m + t • v) := fun q hqS ↦
    ⟨fun hseg ↦ ht_nbad (Set.mem_biUnion ⟨(convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp)) (hm_K t ht_mem) hseg, hqS⟩ ⟨ht_mem, Or.inl hseg⟩),
      fun hseg ↦ ht_nbad (Set.mem_biUnion ⟨(convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp)) (hm_K t ht_mem) hseg, hqS⟩ ⟨ht_mem, Or.inr hseg⟩)⟩
  exact (JoinedIn.of_segment_subset (Set.subset_sdiff.mpr
    ⟨hQc.segment_subset ha.1 (hm_ball t ht_mem),
      Set.disjoint_left.2 fun _ hq hqS ↦ (hnot _ hqS).1 hq⟩)).trans
    ((JoinedIn.of_segment_subset (Set.subset_sdiff.mpr ⟨hQc.segment_subset hb.1 (hm_ball t ht_mem),
      Set.disjoint_left.2 fun _ hq hqS ↦ (hnot _ hqS).2 hq⟩)).symm)

/-- A coordinate-hyperplane removable-singularity criterion for harmonicity: if `w` is `C^∞` on
an open planar set `U` and harmonic on `U ∩ {p | p i ≠ a}`, then `w` is harmonic on all of `U`. -/
lemma harmonicOnNhd_of_contDiffOn_of_eq_zero_coord_ne
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : ContDiffOn ℝ ∞ w U) (i : Fin 2) (a : ℝ) (hzero : ∀ p ∈ U, p i ≠ a → HarmonicAt w p) :
    HarmonicOnNhd w U := by
  rw [← laplacian_eq_zero_iff_harmonicOnNhd hU]
  refine ⟨hw.of_le (by simp), fun p hp ↦ ?_⟩
  by_contra hne
  have hnpos : 0 < ‖Laplacian.laplacian w p‖ := norm_pos_iff.mpr hne
  obtain ⟨ε, hε, hball_L⟩ := Metric.continuousAt_iff.mp
    (((hw.of_le (by simp)).continuousOn_laplacian hU).continuousAt (hU.mem_nhds hp))
    (‖Laplacian.laplacian w p‖ / 2) (half_pos hnpos)
  obtain ⟨δ, hδ, hball_U⟩ := Metric.isOpen_iff.mp hU p hp
  let t := min (ε / 2) (δ / 2); have ht : 0 < t := lt_min (half_pos hε) (half_pos hδ)
  let q : EuclideanSpace ℝ (Fin 2) := p + (if p i = a then t else 0) • EuclideanSpace.single i 1
  have hnorm_single : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; fin_cases i <;> simp)
  have hq_dist : dist q p < min ε δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hnorm_single, mul_one]
    split_ifs
    · rw [abs_of_pos ht]; exact lt_min (by linarith [min_le_left (ε / 2) (δ / 2)])
        (by linarith [min_le_right (ε / 2) (δ / 2)])
    · simpa using lt_min hε hδ
  have hq_ne : q i ≠ a := by
    simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte]
    split_ifs with hpa <;> [linarith; simpa using hpa]
  have hL0 : Laplacian.laplacian w q = 0 :=
    (hzero q (hball_U (hq_dist.trans_le (min_le_right _ _))) hq_ne).2.self_of_nhds
  have hbd := hball_L (hq_dist.trans_le (min_le_left _ _))
  rw [hL0, dist_zero_left] at hbd
  linarith

/-- Analytic continuation across an open ball `B`: if `u` is harmonic off a closed discrete set `S`
and agrees with `f₁` on `Q₁ \ S`, and a harmonic function `w` on `B` agrees with `f₁` on a nonempty
open `V₁ ⊆ B ∩ Q₁` and with `f₂` on a nonempty open `V₂ ⊆ B ∩ Q₂`, then `u = f₂` on `Q₂ \ S`. -/
lemma analytic_continue_across_ball
    {S B Q₁ Q₂ V₁ V₂ : Set (EuclideanSpace ℝ (Fin 2))} {u w f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hSc : IsClosed S) (hSd : IsDiscrete S) (hu : HarmonicOnNhd u Sᶜ)
    (hBo : IsOpen B) (hBc : Convex ℝ B) (hw : HarmonicOnNhd w B)
    (hQ₂o : IsOpen Q₂) (hQ₂c : Convex ℝ Q₂) (hf₂ : HarmonicOnNhd f₂ Q₂)
    (hV₁o : IsOpen V₁) (hV₁ne : V₁.Nonempty) (hV₁B : V₁ ⊆ B) (hV₁Q₁ : V₁ ⊆ Q₁)
    (hV₂o : IsOpen V₂) (hV₂ne : V₂.Nonempty) (hV₂B : V₂ ⊆ B) (hV₂Q₂ : V₂ ⊆ Q₂)
    (hw₁ : ∀ p ∈ V₁, w p = f₁ p) (hw₂ : ∀ p ∈ V₂, w p = f₂ p)
    (hu₁ : Set.EqOn u f₁ (Q₁ \ S)) :
    Set.EqOn u f₂ (Q₂ \ S) := by
  obtain ⟨q₁, hq₁V, hq₁S⟩ := exists_mem_diff_of_open_nonempty hSd hV₁o hV₁ne
  have hev₁ : u =ᶠ[𝓝 q₁] w := by
    filter_upwards [(hV₁o.sdiff hSc).mem_nhds ⟨hq₁V, hq₁S⟩] with p hp
    rw [hu₁ ⟨hV₁Q₁ hp.1, hp.2⟩, hw₁ p hp.1]
  have huB : HarmonicOnNhd u (B \ S) := hu.mono (fun _ hp ↦ hp.2)
  have hwB : HarmonicOnNhd w (B \ S) := hw.mono (fun _ hp ↦ hp.1)
  have heqB : Set.EqOn u w (B \ S) :=
    huB.analyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hwB.analyticOnNhd
      (isPreconnected_open_convex_diff hBo hBc hSc hSd) ⟨hV₁B hq₁V, hq₁S⟩ hev₁
  obtain ⟨q₂, hq₂V, hq₂S⟩ := exists_mem_diff_of_open_nonempty hSd hV₂o hV₂ne
  have hev₂ : u =ᶠ[𝓝 q₂] f₂ := by
    filter_upwards [(hV₂o.sdiff hSc).mem_nhds ⟨hq₂V, hq₂S⟩] with p hp
    rw [heqB ⟨hV₂B hp.1, hp.2⟩, hw₂ p hp.1]
  have huQ₂ : HarmonicOnNhd u (Q₂ \ S) := hu.mono (fun _ hp ↦ hp.2)
  have hf₂Q₂ : HarmonicOnNhd f₂ (Q₂ \ S) := hf₂.mono (fun _ hp ↦ hp.1)
  exact huQ₂.analyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf₂Q₂.analyticOnNhd
    (isPreconnected_open_convex_diff hQ₂o hQ₂c hSc hSd) ⟨hV₂Q₂ hq₂V, hq₂S⟩ hev₂

private def planeLinearIso (σ₀ σ₁ : ℝ) (hs₀ : σ₀ ^ 2 = 1) (hs₁ : σ₁ ^ 2 = 1) (swap : Bool) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := if swap then pt (σ₀ * p 1) (σ₁ * p 0) else pt (σ₀ * p 0) (σ₁ * p 1)
  invFun p := if swap then pt (σ₁ * p 1) (σ₀ * p 0) else pt (σ₀ * p 0) (σ₁ * p 1)
  left_inv p := by
    ext i
    cases swap <;> fin_cases i
    · simp only [Bool.false_eq_true, ↓reduceIte, Fin.isValue, Fin.zero_eta, pt_zero, pt_one]
      rw [← mul_assoc, ← sq, hs₀, one_mul]
    · simp only [Bool.false_eq_true, ↓reduceIte, Fin.isValue, Fin.mk_one, pt_zero, pt_one]
      rw [← mul_assoc, ← sq, hs₁, one_mul]
    · simp only [↓reduceIte, Fin.isValue, Fin.zero_eta, pt_zero, pt_one]
      rw [← mul_assoc, ← sq, hs₁, one_mul]
    · simp only [↓reduceIte, Fin.isValue, Fin.mk_one, pt_zero, pt_one]
      rw [← mul_assoc, ← sq, hs₀, one_mul]
  right_inv p := by
    ext i
    cases swap <;> fin_cases i
    · simp only [Bool.false_eq_true, ↓reduceIte, Fin.isValue, Fin.zero_eta, pt_zero, pt_one]
      rw [← mul_assoc, ← sq, hs₀, one_mul]
    · simp only [Bool.false_eq_true, ↓reduceIte, Fin.isValue, Fin.mk_one, pt_zero, pt_one]
      rw [← mul_assoc, ← sq, hs₁, one_mul]
    · simp only [↓reduceIte, Fin.isValue, Fin.zero_eta, pt_zero, pt_one]
      rw [← mul_assoc, ← sq, hs₀, one_mul]
    · simp only [↓reduceIte, Fin.isValue, Fin.mk_one, pt_zero, pt_one]
      rw [← mul_assoc, ← sq, hs₁, one_mul]
  map_add' p q := by ext i; cases swap <;> fin_cases i <;> simp [mul_add]
  map_smul' c p := by ext i; cases swap <;> fin_cases i <;> simp [mul_left_comm]
  norm_map' p := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    cases swap <;> simp [mul_pow, hs₀, hs₁, add_comm])

/-- Planar affine isometry induced by signed coordinate scaling/swapping and translation by `c`. -/
def planeAffineIso (σ₀ σ₁ : ℝ) (hs₀ : σ₀ ^ 2 = 1) (hs₁ : σ₁ ^ 2 = 1) (swap : Bool)
    (c : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  AffineIsometryEquiv.mk' (fun p ↦ planeLinearIso σ₀ σ₁ hs₀ hs₁ swap p + c)
    (planeLinearIso σ₀ σ₁ hs₀ hs₁ swap) 0 fun p ↦ by simp [vsub_eq_sub, vadd_eq_add]

private lemma planeAffineIso_apply (σ₀ σ₁ : ℝ) (hs₀ : σ₀ ^ 2 = 1) (hs₁ : σ₁ ^ 2 = 1)
    (swap : Bool) (c p : EuclideanSpace ℝ (Fin 2)) :
    planeAffineIso σ₀ σ₁ hs₀ hs₁ swap c p = planeLinearIso σ₀ σ₁ hs₀ hs₁ swap p + c := rfl

@[simp]
theorem planeAffineIso_false_apply (σ₀ σ₁ : ℝ) (hs₀ : σ₀ ^ 2 = 1) (hs₁ : σ₁ ^ 2 = 1)
    (c p : EuclideanSpace ℝ (Fin 2)) :
    planeAffineIso σ₀ σ₁ hs₀ hs₁ false c p = pt (σ₀ * p 0) (σ₁ * p 1) + c := by
  ext i; fin_cases i <;> simp [planeAffineIso, planeLinearIso]

@[simp]
theorem planeAffineIso_true_apply (σ₀ σ₁ : ℝ) (hs₀ : σ₀ ^ 2 = 1) (hs₁ : σ₁ ^ 2 = 1)
    (c p : EuclideanSpace ℝ (Fin 2)) :
    planeAffineIso σ₀ σ₁ hs₀ hs₁ true c p = pt (σ₀ * p 1) (σ₁ * p 0) + c := by
  ext i; fin_cases i <;> simp [planeAffineIso, planeLinearIso]

/-- If `w` is harmonic on `U` and `Φ` is an affine isometry of `ℝ²`, then `p ↦ C + σ * w (Φ p)`
is harmonic on `Φ ⁻¹' U`. -/
lemma harmonicOnNhd_affine_combo {U : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw : HarmonicOnNhd w U)
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (C σ : ℝ) :
    HarmonicOnNhd (fun p ↦ C + σ * w (Φ p)) (Φ ⁻¹' U) := by
  have hcomp := (TauCeti.harmonicOnNhd_comp_affineIsometryEquiv_right_iff Φ).2 hw
  exact fun p hp ↦ (harmonicAt_const C).add ((hcomp p hp).const_smul (c := σ))

/-- Any open coordinate rectangle `{p | p 0 ∈ Ioo a₁ b₁ ∧ p 1 ∈ Ioo a₂ b₂}` in `ℝ²` is open. -/
lemma isOpen_rect_Ioo {a₁ b₁ a₂ b₂ : ℝ} :
    IsOpen {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Ioo a₁ b₁ ∧ p 1 ∈ Set.Ioo a₂ b₂} :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)

/-- Any open coordinate rectangle `{p | p 0 ∈ Ioo a₁ b₁ ∧ p 1 ∈ Ioo a₂ b₂}` in `ℝ²` is convex. -/
lemma convex_rect_Ioo {a₁ b₁ a₂ b₂ : ℝ} :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Ioo a₁ b₁ ∧ p 1 ∈ Set.Ioo a₂ b₂} :=
  ((convex_Ioo a₁ b₁).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap).inter
    ((convex_Ioo a₂ b₂).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap)

end SharedHelpers

/-! ### Example 2 (`Σ₂`, Section 5.2, lines 548–598) -/

section ExampleTwo

private def u₂ (x : ℝ) : ℝ :=
  jacobiSn (1 / √2) (√2 * x) / (√2 * jacobiDn (1 / √2) (√2 * x))

/-- Separation profile `f₂(x) = artanh(sn(√2 x, 1/√2) / (√2 dn(√2 x, 1/√2)))` on `(-x₀, x₀)`. -/
def f₂ (x : ℝ) : ℝ := Real.artanh (u₂ x)

/-- Separation profile `g₂(y) = f₂(y)` for the second coordinate in Example 2. -/
def g₂ (y : ℝ) : ℝ := f₂ y

theorem f₂_def (x : ℝ) :
    f₂ x = Real.artanh
      (jacobiSn (1 / √2) (√2 * x) / (√2 * jacobiDn (1 / √2) (√2 * x))) := by rfl

theorem g₂_def (y : ℝ) : g₂ y = f₂ y := by rfl

private lemma jacobiCn_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-x₀) x₀) :
    0 < jacobiCn (1 / √2) (√2 * x) := by
  rw [jacobiCn_def]
  apply Real.cos_pos_of_mem_Ioo
  have hK : √2 * x₀ = legendreK (1 / √2) := by rw [x₀_def]; field_simp
  have hmono := strictMono_jacobiAm (1 / √2)
  have hamK := jacobiAm_legendreK one_div_sqrt_two_sq_lt_one
  have hlt1 : -legendreK (1 / √2) < √2 * x := by
    rw [← hK, ← mul_neg]; exact mul_lt_mul_of_pos_left hx.1 (by positivity)
  have hlt2 : √2 * x < legendreK (1 / √2) := by
    rw [← hK]; exact mul_lt_mul_of_pos_left hx.2 (by positivity)
  refine ⟨?_, ?_⟩
  · have h := hmono hlt1; rwa [jacobiAm_neg, hamK] at h
  · have h := hmono hlt2; rwa [hamK] at h

private lemma one_sub_u₂_sq (x : ℝ) :
    1 - u₂ x ^ 2 = jacobiCn (1 / √2) (√2 * x) ^ 2 / jacobiDn (1 / √2) (√2 * x) ^ 2 := by
  have hdn : jacobiDn (1 / √2) (√2 * x) ≠ 0 :=
    (jacobiDn_pos one_div_sqrt_two_sq_lt_one _).ne'
  have hdn2 : jacobiDn (1 / √2) (√2 * x) ^ 2 =
      1 - (1 / 2 : ℝ) * jacobiSn (1 / √2) (√2 * x) ^ 2 := by
    simpa [one_div_sqrt_two_sq] using jacobiDn_sq one_div_sqrt_two_sq_lt_one.le (√2 * x)
  have hsn2 := jacobiSn_sq_add_jacobiCn_sq (1 / √2) (√2 * x)
  simp only [u₂, div_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp; linear_combination 2 * hdn2 - 2 * hsn2

private lemma u₂_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-x₀) x₀) : u₂ x ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hcn := jacobiCn_pos_of_mem_Ioo hx
  have hdn := jacobiDn_pos one_div_sqrt_two_sq_lt_one (√2 * x)
  have hpos : 0 < 1 - u₂ x ^ 2 := by rw [one_sub_u₂_sq]; positivity
  exact abs_lt.mp ((sq_lt_one_iff_abs_lt_one (u₂ x)).mp (by linarith))

private lemma contDiff_u₂ : ContDiff ℝ ∞ u₂ := by
  have hlin : ContDiff ℝ ∞ (fun x : ℝ ↦ √2 * x) := contDiff_const.mul contDiff_id
  exact ((contDiff_jacobiSn one_div_sqrt_two_sq_lt_one).comp hlin).div
    (contDiff_const.mul ((contDiff_jacobiDn one_div_sqrt_two_sq_lt_one).comp hlin))
    fun x ↦ mul_ne_zero sqrt_two_ne_zero (jacobiDn_pos one_div_sqrt_two_sq_lt_one _).ne'

theorem contDiffOn_f₂ : ContDiffOn ℝ ∞ f₂ (Set.Ioo (-x₀) x₀) := fun x hx ↦
  ((contDiffAt_artanh (u₂_mem_Ioo hx)).comp x contDiff_u₂.contDiffAt).contDiffWithinAt

private lemma hasDerivAt_u₂ (x : ℝ) :
    HasDerivAt u₂ (jacobiCn (1 / √2) (√2 * x) / jacobiDn (1 / √2) (√2 * x) ^ 2) x := by
  have hu : HasDerivAt (fun t ↦ √2 * t) √2 x := by simpa using (hasDerivAt_id x).const_mul √2
  have hsn := (hasDerivAt_jacobiSn one_div_sqrt_two_sq_lt_one (√2 * x)).comp x hu
  have hdn := ((hasDerivAt_jacobiDn one_div_sqrt_two_sq_lt_one (√2 * x)).comp x hu).const_mul √2
  have hdn_ne' : jacobiDn (1 / √2) (√2 * x) ≠ 0 :=
    (jacobiDn_pos one_div_sqrt_two_sq_lt_one _).ne'
  refine (hsn.div hdn (mul_ne_zero sqrt_two_ne_zero hdn_ne')).congr_deriv ?_
  have hdn2 : jacobiDn (1 / √2) (√2 * x) ^ 2 =
      1 - (1 / 2 : ℝ) * jacobiSn (1 / √2) (√2 * x) ^ 2 := by
    simpa [one_div_sqrt_two_sq] using jacobiDn_sq one_div_sqrt_two_sq_lt_one.le (√2 * x)
  rw [one_div_sqrt_two_sq]
  simp only [Function.comp_def]
  field_simp [sqrt_two_ne_zero, hdn_ne']
  rw [hdn2]; ring

theorem hasDerivAt_f₂ {x : ℝ} (hx : x ∈ Set.Ioo (-x₀) x₀) :
    HasDerivAt f₂ (1 / jacobiCn (1 / √2) (√2 * x)) x := by
  refine ((hasDerivAt_artanh (u₂_mem_Ioo hx)).comp x (hasDerivAt_u₂ x)).congr_deriv ?_
  have hcn := (jacobiCn_pos_of_mem_Ioo hx).ne'
  have hdn := (jacobiDn_pos one_div_sqrt_two_sq_lt_one (√2 * x)).ne'
  rw [one_sub_u₂_sq]; field_simp

theorem deriv_f₂ {x : ℝ} (hx : x ∈ Set.Ioo (-x₀) x₀) :
    deriv f₂ x = 1 / jacobiCn (1 / √2) (√2 * x) := (hasDerivAt_f₂ hx).deriv

theorem sq_deriv_f₂ {x : ℝ} (hx : x ∈ Set.Ioo (-x₀) x₀) :
    deriv f₂ x ^ 2 = Real.cosh (2 * f₂ x) := by
  have hu := u₂_mem_Ioo hx
  have hsq : √(1 - u₂ x ^ 2) ^ 2 = 1 - u₂ x ^ 2 := Real.sq_sqrt (by nlinarith [hu.1, hu.2])
  rw [deriv_f₂ hx, cosh_two_mul', show f₂ x = Real.artanh (u₂ x) from rfl,
    Real.cosh_artanh hu]
  simp only [div_pow, one_pow, hsq]
  rw [one_sub_u₂_sq]
  have hdn2 : jacobiDn (1 / √2) (√2 * x) ^ 2 =
      1 - (1 / 2 : ℝ) * jacobiSn (1 / √2) (√2 * x) ^ 2 := by
    simpa [one_div_sqrt_two_sq] using jacobiDn_sq one_div_sqrt_two_sq_lt_one.le (√2 * x)
  have hsn2 := jacobiSn_sq_add_jacobiCn_sq (1 / √2) (√2 * x)
  have hcn := (jacobiCn_pos_of_mem_Ioo hx).ne'
  have hdn := (jacobiDn_pos one_div_sqrt_two_sq_lt_one (√2 * x)).ne'
  field_simp
  rw [hdn2, show jacobiSn (1 / √2) (√2 * x) ^ 2 = 1 - jacobiCn (1 / √2) (√2 * x) ^ 2 by
    linarith [hsn2]]
  ring

theorem deriv_deriv_f₂ {x : ℝ} (hx : x ∈ Set.Ioo (-x₀) x₀) :
    deriv (deriv f₂) x = Real.sinh (2 * f₂ x) := by
  have hev : deriv f₂ =ᶠ[𝓝 x] fun t ↦ 1 / jacobiCn (1 / √2) (√2 * t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht; exact deriv_f₂ ht
  have hu : HasDerivAt (fun t ↦ √2 * t) √2 x := by simpa using (hasDerivAt_id x).const_mul √2
  have hcn := jacobiCn_pos_of_mem_Ioo hx
  have hdn := jacobiDn_pos one_div_sqrt_two_sq_lt_one (√2 * x)
  have hdiv := (hasDerivAt_const x 1).div
    ((hasDerivAt_jacobiCn one_div_sqrt_two_sq_lt_one (√2 * x)).comp x hu) hcn.ne'
  simp only [Function.comp_def] at hdiv
  change HasDerivAt (fun t ↦ 1 / jacobiCn (1 / √2) (√2 * t)) _ x at hdiv
  rw [hev.deriv_eq, hdiv.deriv, Real.sinh_two_mul, show f₂ x = Real.artanh (u₂ x) from rfl,
    Real.sinh_artanh (u₂_mem_Ioo hx), Real.cosh_artanh (u₂_mem_Ioo hx), one_sub_u₂_sq,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hcn.le, Real.sqrt_sq hdn.le]
  simp only [u₂]; field_simp [hcn.ne', hdn.ne', sqrt_two_ne_zero]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc √2 * (0 * jacobiCn (1 / √2) (√2 * x) -
        -(√2 * jacobiSn (1 / √2) (√2 * x) * jacobiDn (1 / √2) (√2 * x)))
      = (√2 * √2) * (jacobiSn (1 / √2) (√2 * x) * jacobiDn (1 / √2) (√2 * x)) := by ring
    _ = jacobiSn (1 / √2) (√2 * x) * jacobiDn (1 / √2) (√2 * x) * 2 := by rw [h2]; ring

theorem strictMonoOn_f₂ : StrictMonoOn f₂ (Set.Ioo (-x₀) x₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-x₀) x₀) contDiffOn_f₂.continuousOn fun x hx ↦ ?_
  rw [interior_Ioo] at hx; rw [deriv_f₂ hx]
  exact div_pos one_pos (jacobiCn_pos_of_mem_Ioo hx)

@[simp]
theorem f₂_zero : f₂ 0 = 0 := by simp [f₂_def]

@[simp]
theorem f₂_neg (x : ℝ) : f₂ (-x) = -f₂ x := by simp [f₂_def, mul_neg, neg_div, artanh_neg]

private lemma tendsto_u₂_right : Filter.Tendsto u₂ (nhdsWithin x₀ (Set.Iio x₀)) (𝓝[<] 1) := by
  rw [tendsto_nhdsWithin_iff]
  have hx0 : u₂ x₀ = 1 := by
    have hK : √2 * x₀ = legendreK (1 / √2) := by rw [x₀_def]; field_simp
    simp only [u₂, hK, jacobiSn_legendreK one_div_sqrt_two_sq_lt_one,
      jacobiDn_legendreK one_div_sqrt_two_sq_lt_one, one_div_sqrt_two_sq]
    rw [show (1 : ℝ) - 1 / 2 = (1 / √2) ^ 2 by simp; norm_num, Real.sqrt_sq one_div_sqrt_two_pos.le]
    field_simp [sqrt_two_ne_zero]
  refine ⟨hx0 ▸ (contDiff_u₂.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds), ?_⟩
  have hev : Set.Ioo (-x₀) x₀ ∈ nhdsWithin x₀ (Set.Iio x₀) := by
    rw [← Set.Ioi_inter_Iio]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds
      (by change -x₀ < x₀; linarith [x₀_pos]))) self_mem_nhdsWithin
  filter_upwards [hev] with x hx using (u₂_mem_Ioo hx).2

theorem tendsto_f₂_right : Filter.Tendsto f₂ (nhdsWithin x₀ (Set.Iio x₀)) Filter.atTop := by
  have hev : ∀ᶠ x in nhdsWithin x₀ (Set.Iio x₀),
      f₂ x = 1 / 2 * Real.log ((1 + u₂ x) / (1 - u₂ x)) := by
    have hmem : Set.Ioo (-x₀) x₀ ∈ nhdsWithin x₀ (Set.Iio x₀) := by
      rw [← Set.Ioi_inter_Iio]
      exact inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds
        (by change -x₀ < x₀; linarith [x₀_pos]))) self_mem_nhdsWithin
    filter_upwards [hmem] with x hx
    exact Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self (u₂_mem_Ioo hx))
  have h1sub : Filter.Tendsto (fun x ↦ 1 - u₂ x) (nhdsWithin x₀ (Set.Iio x₀)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, (tendsto_nhdsWithin_iff.mp tendsto_u₂_right).2.mono fun _ hx ↦ sub_pos.mpr hx⟩
    have h0 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_u₂_right.mono_right nhdsWithin_le_nhds)
    simpa using h0
  have h1add : Filter.Tendsto (fun x ↦ 1 + u₂ x) (nhdsWithin x₀ (Set.Iio x₀)) (𝓝 2) := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_u₂_right.mono_right nhdsWithin_le_nhds)
  have hratio : Filter.Tendsto (fun x ↦ (1 + u₂ x) / (1 - u₂ x))
      (nhdsWithin x₀ (Set.Iio x₀)) Filter.atTop := by
    simp_rw [div_eq_mul_inv]
    exact h1add.pos_mul_atTop two_pos (tendsto_inv_nhdsGT_zero.comp h1sub)
  exact ((Real.tendsto_log_atTop.comp hratio).const_mul_atTop (by positivity)).congr'
    (hev.mono fun _ hx ↦ hx.symm)

theorem tendsto_f₂_left : Filter.Tendsto f₂ (nhdsWithin (-x₀) (Set.Ioi (-x₀))) Filter.atBot := by
  have hneg : Filter.Tendsto (fun x : ℝ ↦ -x)
      (nhdsWithin (-x₀) (Set.Ioi (-x₀))) (nhdsWithin x₀ (Set.Iio x₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using (continuous_neg.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds : Filter.Tendsto (fun x : ℝ ↦ -x) _ (𝓝 (-(-x₀)))),
      eventually_mem_nhdsWithin.mono fun _ hx ↦ neg_lt.mp hx⟩
  exact (Filter.tendsto_neg_atTop_atBot.comp (tendsto_f₂_right.comp hneg)).congr fun x ↦ by
    simp [Function.comp_def, f₂_neg]

theorem integral_cosh_two_mul_rpow_neg_half_f₂ {x : ℝ} (hx : x ∈ Set.Ioo (-x₀) x₀) :
    ∫ t in (0 : ℝ)..f₂ x, (Real.cosh (2 * t)) ^ (-1 / 2 : ℝ) = x := by
  let g : ℝ → ℝ := fun t ↦ (Real.cosh (2 * t)) ^ (-1 / 2 : ℝ)
  let H : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, g t
  have hg_cont : Continuous g :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.cosh (2 * t)).rpow_const fun _ ↦
      Or.inl (Real.cosh_pos _).ne'
  have hG_deriv : ∀ y ∈ Set.Ioo (-x₀) x₀, HasDerivAt (fun y ↦ H (f₂ y) - y) 0 y := fun y hy ↦ by
    have hdpos : 0 < deriv f₂ y := by
      rw [deriv_f₂ hy]; exact div_pos one_pos (jacobiCn_pos_of_mem_Ioo hy)
    refine ((intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 (f₂ y))
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).comp y
      (hasDerivAt_f₂ hy) |>.sub (hasDerivAt_id y)).congr_deriv ?_
    dsimp only [g]
    rw [← sq_deriv_f₂ hy, neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hdpos.le, ← deriv_f₂ hy, inv_mul_cancel₀ hdpos.ne', sub_self]
  have h0 := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-x₀) x₀).isPreconnected
    (fun t ht ↦ (hG_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hG_deriv t ht).deriv) hx ⟨neg_lt_zero.mpr x₀_pos, x₀_pos⟩
  simp only [H, f₂_zero, intervalIntegral.integral_same, sub_zero, g] at h0
  linarith

/-- The vertical half-height constant `z₁ = π / (2 √2)` of `Σ₂`. -/
def z₁_bd : ℝ := Real.pi / (2 * √2)

theorem z₁_bd_def : z₁_bd = Real.pi / (2 * √2) := by rfl

theorem z₁_bd_pos : 0 < z₁_bd := by unfold z₁_bd; positivity

/-- The vertical profile `h₂(z) = arsinh(tan(√2 z))` on `(-z₁_bd, z₁_bd)`. -/
def h₂ (z : ℝ) : ℝ := Real.arsinh (Real.tan (√2 * z))

theorem h₂_def (z : ℝ) : h₂ z = Real.arsinh (Real.tan (√2 * z)) := by rfl

/-- Explicit inverse `h₂⁻¹(w) = (1 / √2) * arctan(sinh w)`. -/
def h₂Inv (w : ℝ) : ℝ := (1 / √2) * Real.arctan (Real.sinh w)

theorem h₂Inv_def (w : ℝ) : h₂Inv w = (1 / √2) * Real.arctan (Real.sinh w) := by rfl

private lemma sqrt_two_mul_mem_Ioo {z : ℝ} (hz : z ∈ Set.Ioo (-z₁_bd) z₁_bd) :
    √2 * z ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have h1 : √2 * (-z₁_bd) = -(Real.pi / 2) := by rw [z₁_bd_def]; field_simp [sqrt_two_ne_zero]
  have h2 : √2 * z₁_bd = Real.pi / 2 := by rw [z₁_bd_def]; field_simp [sqrt_two_ne_zero]
  exact ⟨h1 ▸ mul_lt_mul_of_pos_left hz.1 (by positivity),
    h2 ▸ mul_lt_mul_of_pos_left hz.2 (by positivity)⟩

private lemma cos_sqrt_two_mul_pos {z : ℝ} (hz : z ∈ Set.Ioo (-z₁_bd) z₁_bd) :
    0 < Real.cos (√2 * z) := Real.cos_pos_of_mem_Ioo (sqrt_two_mul_mem_Ioo hz)

theorem contDiffOn_h₂ : ContDiffOn ℝ ∞ h₂ (Set.Ioo (-z₁_bd) z₁_bd) := fun z hz ↦
  ((Real.contDiffAt_tan.2 (cos_sqrt_two_mul_pos hz).ne').comp z
    (contDiffAt_const.mul contDiffAt_id)).arsinh.contDiffWithinAt

theorem hasDerivAt_h₂ {z : ℝ} (hz : z ∈ Set.Ioo (-z₁_bd) z₁_bd) :
    HasDerivAt h₂ (√2 / Real.cos (√2 * z)) z := by
  have hcos := cos_sqrt_two_mul_pos hz
  have htan := (Real.hasDerivAt_tan hcos.ne').comp z
    (by simpa using (hasDerivAt_id z).const_mul √2)
  refine htan.arsinh.congr_deriv ?_
  have hid : 1 + Real.tan (√2 * z) ^ 2 = 1 / Real.cos (√2 * z) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    field_simp [hcos.ne']; linarith [Real.sin_sq_add_cos_sq (√2 * z)]
  simp only [Function.comp_def]
  rw [hid, one_div, Real.sqrt_inv, Real.sqrt_sq hcos.le, smul_eq_mul, inv_inv]
  field_simp [hcos.ne']

theorem deriv_h₂ {z : ℝ} (hz : z ∈ Set.Ioo (-z₁_bd) z₁_bd) :
    deriv h₂ z = √2 / Real.cos (√2 * z) := (hasDerivAt_h₂ hz).deriv

theorem sq_deriv_h₂ {z : ℝ} (hz : z ∈ Set.Ioo (-z₁_bd) z₁_bd) :
    deriv h₂ z ^ 2 = 1 + Real.cosh (2 * h₂ z) := by
  have hcos := cos_sqrt_two_mul_pos hz
  rw [deriv_h₂ hz, cosh_two_mul', h₂_def, Real.cosh_arsinh, Real.sq_sqrt (by positivity),
    Real.tan_eq_sin_div_cos, div_pow, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [hcos.ne']; linarith [Real.sin_sq_add_cos_sq (√2 * z)]

theorem deriv_deriv_h₂ {z : ℝ} (hz : z ∈ Set.Ioo (-z₁_bd) z₁_bd) :
    deriv (deriv h₂) z = Real.sinh (2 * h₂ z) := by
  have hev : deriv h₂ =ᶠ[𝓝 z] fun t ↦ √2 / Real.cos (√2 * t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht; exact deriv_h₂ ht
  have hcos := cos_sqrt_two_mul_pos hz
  have hdiv := (hasDerivAt_const z √2).div
    ((Real.hasDerivAt_cos (√2 * z)).comp z (by simpa using (hasDerivAt_id z).const_mul √2)) hcos.ne'
  simp only [Function.comp_def] at hdiv
  change HasDerivAt (fun t ↦ √2 / Real.cos (√2 * t)) _ z at hdiv
  rw [hev.deriv_eq, hdiv.deriv, Real.sinh_two_mul, h₂_def, Real.sinh_arsinh, Real.cosh_arsinh]
  have hid : 1 + Real.tan (√2 * z) ^ 2 = 1 / Real.cos (√2 * z) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    field_simp [hcos.ne']; linarith [Real.sin_sq_add_cos_sq (√2 * z)]
  rw [hid, one_div, Real.sqrt_inv, Real.sqrt_sq hcos.le, Real.tan_eq_sin_div_cos]
  field_simp [hcos.ne']; rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

theorem strictMonoOn_h₂ : StrictMonoOn h₂ (Set.Ioo (-z₁_bd) z₁_bd) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-z₁_bd) z₁_bd) contDiffOn_h₂.continuousOn
    fun z hz ↦ ?_
  rw [interior_Ioo] at hz; rw [deriv_h₂ hz]
  exact div_pos (by positivity) (cos_sqrt_two_mul_pos hz)

@[simp]
theorem h₂_zero : h₂ 0 = 0 := by simp [h₂_def]

@[simp]
theorem h₂_neg (z : ℝ) : h₂ (-z) = -h₂ z := by simp [h₂_def, mul_neg]

theorem h₂Inv_mem_Ioo (w : ℝ) : h₂Inv w ∈ Set.Ioo (-z₁_bd) z₁_bd := by
  have h := Real.arctan_mem_Ioo (Real.sinh w)
  have h1 : 1 / √2 * -(Real.pi / 2) = -z₁_bd := by rw [z₁_bd_def]; ring
  have h2 : 1 / √2 * (Real.pi / 2) = z₁_bd := by rw [z₁_bd_def]; ring
  exact ⟨h1 ▸ mul_lt_mul_of_pos_left h.1 one_div_sqrt_two_pos,
    h2 ▸ mul_lt_mul_of_pos_left h.2 one_div_sqrt_two_pos⟩

theorem h₂_h₂Inv (w : ℝ) : h₂ (h₂Inv w) = w := by
  rw [h₂_def, h₂Inv_def, show √2 * ((1 / √2) * Real.arctan (Real.sinh w)) =
      Real.arctan (Real.sinh w) by field_simp [sqrt_two_ne_zero],
    Real.tan_arctan, Real.arsinh_sinh]

theorem h₂Inv_h₂ {z : ℝ} (hz : z ∈ Set.Ioo (-z₁_bd) z₁_bd) : h₂Inv (h₂ z) = z := by
  have hm := sqrt_two_mul_mem_Ioo hz
  rw [h₂Inv_def, h₂_def, Real.sinh_arsinh, Real.arctan_tan hm.1 hm.2]
  field_simp [sqrt_two_ne_zero]

theorem bijOn_h₂ : Set.BijOn h₂ (Set.Ioo (-z₁_bd) z₁_bd) Set.univ :=
  Set.BijOn.mk (fun _ _ ↦ trivial) strictMonoOn_h₂.injOn fun w _ ↦
    ⟨h₂Inv w, h₂Inv_mem_Ioo w, h₂_h₂Inv w⟩

theorem separation_pde_example2 {x y z : ℝ} (hx : x ∈ Set.Ioo (-x₀) x₀)
    (hy : y ∈ Set.Ioo (-x₀) x₀) (hz : z ∈ Set.Ioo (-z₁_bd) z₁_bd) (h : f₂ x + g₂ y + h₂ z = 0) :
    (deriv (deriv f₂) x + deriv (deriv g₂) y) * deriv h₂ z ^ 2 +
      (deriv f₂ x ^ 2 + deriv g₂ y ^ 2) * deriv (deriv h₂) z = 0 := by
  have hz' : h₂ z = -(f₂ x + f₂ y) := by rw [g₂_def] at h; linarith
  have hg : g₂ = f₂ := funext g₂_def
  rw [hg, deriv_deriv_f₂ hx, deriv_deriv_f₂ hy, sq_deriv_f₂ hx, sq_deriv_f₂ hy,
    sq_deriv_h₂ hz, deriv_deriv_h₂ hz, hz', mul_neg, Real.sinh_neg, Real.cosh_neg]
  have h1 : Real.sinh (2 * f₂ x) * Real.cosh (2 * (f₂ x + f₂ y)) -
      Real.cosh (2 * f₂ x) * Real.sinh (2 * (f₂ x + f₂ y)) = -Real.sinh (2 * f₂ y) := by
    rw [show -Real.sinh (2 * f₂ y) = Real.sinh (2 * f₂ x - 2 * (f₂ x + f₂ y)) by
      rw [show 2 * f₂ x - 2 * (f₂ x + f₂ y) = -(2 * f₂ y) by ring, Real.sinh_neg], Real.sinh_sub]
  have h2 : Real.sinh (2 * f₂ y) * Real.cosh (2 * (f₂ x + f₂ y)) -
      Real.cosh (2 * f₂ y) * Real.sinh (2 * (f₂ x + f₂ y)) = -Real.sinh (2 * f₂ x) := by
    rw [show -Real.sinh (2 * f₂ x) = Real.sinh (2 * f₂ y - 2 * (f₂ x + f₂ y)) by
      rw [show 2 * f₂ y - 2 * (f₂ x + f₂ y) = -(2 * f₂ x) by ring, Real.sinh_neg], Real.sinh_sub]
  linear_combination h1 + h2

/-- The open square base `(-x₀, x₀) × (-x₀, x₀)` for the fundamental patch of `Σ₂`. -/
def cuboidBase₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Ioo (-x₀) x₀ ∧ p 1 ∈ Set.Ioo (-x₀) x₀}

theorem cuboidBase₂_def :
    cuboidBase₂ = {p : EuclideanSpace ℝ (Fin 2) |
      p 0 ∈ Set.Ioo (-x₀) x₀ ∧ p 1 ∈ Set.Ioo (-x₀) x₀} := by rfl

@[simp, grind =]
theorem mem_cuboidBase₂_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ cuboidBase₂ ↔ p 0 ∈ Set.Ioo (-x₀) x₀ ∧ p 1 ∈ Set.Ioo (-x₀) x₀ := Iff.rfl

theorem isOpen_cuboidBase₂ : IsOpen cuboidBase₂ := isOpen_rect_Ioo

/-- Explicit graph height `z₂Fun(x, y) = (1 / √2) arctan(sinh(-(f₂(x) + g₂(y))))` for `Σ₂`. -/
def z₂Fun (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / √2) * Real.arctan (Real.sinh (-(f₂ (p 0) + g₂ (p 1))))

theorem z₂Fun_def (p : EuclideanSpace ℝ (Fin 2)) :
    z₂Fun p = (1 / √2) * Real.arctan (Real.sinh (-(f₂ (p 0) + g₂ (p 1)))) := by rfl

private lemma z₂Fun_symm (x y : ℝ) : z₂Fun (pt x y) = z₂Fun (pt y x) := by
  simp [z₂Fun_def, g₂_def, add_comm]

private lemma z₂Fun_neg_pair (x y : ℝ) : z₂Fun (pt (-x) (-y)) = -z₂Fun (pt x y) := by
  simp only [z₂Fun_def, pt_zero, pt_one, g₂_def, f₂_neg]
  rw [show -(-f₂ x + -f₂ y) = f₂ x + f₂ y by ring, Real.sinh_neg, Real.arctan_neg]; ring

theorem contDiffOn_z₂Fun : ContDiffOn ℝ ∞ z₂Fun cuboidBase₂ :=
  contDiffOn_const.mul
    (((contDiffOn_f₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
      fun _ (hp : _ ∈ cuboidBase₂) ↦ hp.1).add
      (contDiffOn_f₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
        fun _ (hp : _ ∈ cuboidBase₂) ↦ hp.2)).neg.sinh.arctan)

theorem laplacian_z₂Fun_eq_zero {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ cuboidBase₂) :
    Laplacian.laplacian z₂Fun p = 0 := by
  let ψ : ℝ → ℝ := fun w ↦ (1 / √2) * Real.arctan (Real.sinh (-w))
  have hψ : ∀ w : ℝ, HasDerivAt ψ (-(1 / √2) / Real.cosh (w + 0)) w := fun w ↦ by
    have h1 : HasDerivAt (fun t ↦ Real.sinh (-t)) (-Real.cosh (-w)) w := by
      simpa using (hasDerivAt_id w).neg.sinh
    refine ((h1.arctan).const_mul (1 / √2)).congr_deriv ?_
    have hsq : 1 + Real.sinh (-w) ^ 2 = Real.cosh w ^ 2 := by
      rw [Real.sinh_neg, neg_sq]; linarith [Real.cosh_sq_sub_sinh_sq w]
    rw [Real.cosh_neg, hsq, add_zero]
    field_simp [(Real.cosh_pos w).ne', sqrt_two_ne_zero]
  exact laplacian_sep_cosh_eq_zero isOpen_Ioo isOpen_Ioo 0 0
    (contDiffOn_f₂.of_le (by simp)) (contDiffOn_f₂.of_le (by simp)) hψ
    (fun x hx ↦ by simpa using sq_deriv_f₂ hx) (fun x hx ↦ by simpa using deriv_deriv_f₂ hx)
    (fun y hy ↦ by simpa using sq_deriv_f₂ hy) (fun y hy ↦ by simpa using deriv_deriv_f₂ hy)
    (contDiffOn_z₂Fun.of_le (by simp)) (fun q _ _ ↦ rfl) hp

theorem harmonicOnNhd_z₂Fun : HarmonicOnNhd z₂Fun cuboidBase₂ :=
  (laplacian_eq_zero_iff_harmonicOnNhd isOpen_cuboidBase₂).1
    ⟨contDiffOn_z₂Fun.of_le (by simp), fun _ hp ↦ laplacian_z₂Fun_eq_zero hp⟩

theorem sigma₂_implicit {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ cuboidBase₂) :
    z₂Fun p ∈ Set.Ioo (-z₁_bd) z₁_bd ∧ HarmonicAt z₂Fun p ∧
      f₂ (p 0) + g₂ (p 1) + h₂ (z₂Fun p) = 0 := by
  have hz : z₂Fun p = h₂Inv (-(f₂ (p 0) + g₂ (p 1))) := by simp [z₂Fun_def, h₂Inv_def]
  refine ⟨?_, harmonicOnNhd_z₂Fun p hp, ?_⟩
  · rw [hz]; exact h₂Inv_mem_Ioo _
  · rw [hz, h₂_h₂Inv]; ring

theorem sigma₂_iff {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ cuboidBase₂) {z : ℝ}
    (hz : z ∈ Set.Ioo (-z₁_bd) z₁_bd) : f₂ (p 0) + g₂ (p 1) + h₂ z = 0 ↔ z = z₂Fun p :=
  ⟨fun h ↦ by rw [← h₂Inv_h₂ hz, show h₂ z = -(f₂ (p 0) + g₂ (p 1)) by linarith,
    z₂Fun_def, h₂Inv_def], fun h ↦ h ▸ (sigma₂_implicit hp).2.2⟩

private lemma tendsto_add_const_atBot {α : Type*} {l : Filter α} {f : α → ℝ} (c : ℝ)
    (hf : Filter.Tendsto f l Filter.atBot) : Filter.Tendsto (fun x ↦ f x + c) l Filter.atBot :=
  (Filter.tendsto_neg_atTop_atBot.comp
    (tendsto_atTop_add_const_right _ (-c) (Filter.tendsto_neg_atBot_atTop.comp hf))).congr
    fun _ ↦ by simp; ring

theorem tendsto_z₂Fun_L₁ {y : ℝ} (hy : y ∈ Set.Ioo (-x₀) x₀) :
    (∀ x ∈ Set.Ioo (-x₀) x₀, pt x y ∈ cuboidBase₂) ∧
      Filter.Tendsto (fun x ↦ z₂Fun (pt x y)) (nhdsWithin (-x₀) (Set.Ioi (-x₀))) (𝓝 z₁_bd) := by
  refine ⟨fun x hx ↦ (mem_cuboidBase₂_iff _).mpr ⟨by simpa using hx, by simpa using hy⟩, ?_⟩
  have hsum : Filter.Tendsto (fun x ↦ -(f₂ x + g₂ y))
      (nhdsWithin (-x₀) (Set.Ioi (-x₀))) Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop.comp (tendsto_add_const_atBot (g₂ y) tendsto_f₂_left)
  have hlim := (tendsto_arctan_sinh_atTop.comp hsum).const_mul (1 / √2)
  rw [show 1 / √2 * (Real.pi / 2) = z₁_bd by rw [z₁_bd_def]; ring] at hlim
  exact hlim.congr fun _ ↦ by simp [z₂Fun_def]

theorem tendsto_z₂Fun_L₃ {y : ℝ} (hy : y ∈ Set.Ioo (-x₀) x₀) :
    (∀ x ∈ Set.Ioo (-x₀) x₀, pt x y ∈ cuboidBase₂) ∧
      Filter.Tendsto (fun x ↦ z₂Fun (pt x y)) (nhdsWithin x₀ (Set.Iio x₀)) (𝓝 (-z₁_bd)) := by
  refine ⟨fun x hx ↦ (mem_cuboidBase₂_iff _).mpr ⟨by simpa using hx, by simpa using hy⟩, ?_⟩
  have hsum : Filter.Tendsto (fun x ↦ -(f₂ x + g₂ y))
      (nhdsWithin x₀ (Set.Iio x₀)) Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ (g₂ y) tendsto_f₂_right)
  have hlim := (tendsto_arctan_sinh_atBot.comp hsum).const_mul (1 / √2)
  rw [show 1 / √2 * -(Real.pi / 2) = -z₁_bd by rw [z₁_bd_def]; ring] at hlim
  exact hlim.congr fun _ ↦ by simp [z₂Fun_def]

theorem tendsto_z₂Fun_L₂ {x : ℝ} (hx : x ∈ Set.Ioo (-x₀) x₀) :
    (∀ y ∈ Set.Ioo (-x₀) x₀, pt x y ∈ cuboidBase₂) ∧
      Filter.Tendsto (fun y ↦ z₂Fun (pt x y)) (nhdsWithin (-x₀) (Set.Ioi (-x₀))) (𝓝 z₁_bd) :=
  ⟨fun y hy ↦ (mem_cuboidBase₂_iff _).mpr ⟨by simpa using hx, by simpa using hy⟩,
    (tendsto_z₂Fun_L₁ hx).2.congr fun y ↦ (z₂Fun_symm x y).symm⟩

theorem tendsto_z₂Fun_L₄ {x : ℝ} (hx : x ∈ Set.Ioo (-x₀) x₀) :
    (∀ y ∈ Set.Ioo (-x₀) x₀, pt x y ∈ cuboidBase₂) ∧
      Filter.Tendsto (fun y ↦ z₂Fun (pt x y)) (nhdsWithin x₀ (Set.Iio x₀)) (𝓝 (-z₁_bd)) :=
  ⟨fun y hy ↦ (mem_cuboidBase₂_iff _).mpr ⟨by simpa using hx, by simpa using hy⟩,
    (tendsto_z₂Fun_L₃ hx).2.congr fun y ↦ (z₂Fun_symm x y).symm⟩

/-- Fundamental patch of `Σ₂` in `ℝ³` together with its four horizontal boundary segments. -/
def sigma₂Patch3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | (q 0 ∈ Set.Ioo (-x₀) x₀ ∧ q 1 ∈ Set.Ioo (-x₀) x₀ ∧ q 2 = z₂Fun (pt (q 0) (q 1))) ∨
    (q 0 = -x₀ ∧ q 1 ∈ Set.Ioo (-x₀) x₀ ∧ q 2 = z₁_bd) ∨
    (q 0 ∈ Set.Ioo (-x₀) x₀ ∧ q 1 = -x₀ ∧ q 2 = z₁_bd) ∨
    (q 0 = x₀ ∧ q 1 ∈ Set.Ioo (-x₀) x₀ ∧ q 2 = -z₁_bd) ∨
    (q 0 ∈ Set.Ioo (-x₀) x₀ ∧ q 1 = x₀ ∧ q 2 = -z₁_bd)}

/-- `180°` rotation in `ℝ³` about the horizontal boundary line `L₁` (`x = -x₀, z = z₁_bd`). -/
def rotL₁₃D (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-2 * x₀ - q 0, q 1, 2 * z₁_bd - q 2]

/-- `180°` rotation in `ℝ³` about the horizontal boundary line `L₂` (`y = -x₀, z = z₁_bd`). -/
def rotL₂₃D (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![q 0, -2 * x₀ - q 1, 2 * z₁_bd - q 2]

/-- `180°` rotation in `ℝ³` about the horizontal boundary line `L₃` (`x = x₀, z = -z₁_bd`). -/
def rotL₃₃D (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 * x₀ - q 0, q 1, -2 * z₁_bd - q 2]

/-- `180°` rotation in `ℝ³` about the horizontal boundary line `L₄` (`y = x₀, z = -z₁_bd`). -/
def rotL₄₃D (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![q 0, 2 * x₀ - q 1, -2 * z₁_bd - q 2]

/-- First lattice period `(4 x₀, 0, -4 z₁_bd)` of the extended surface `sigma₂Extended`. -/
def period₂₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![4 * x₀, 0, -4 * z₁_bd]

/-- Second lattice period `(0, 4 x₀, -4 z₁_bd)` of the extended surface `sigma₂Extended`. -/
def period₂₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 4 * x₀, -4 * z₁_bd]

/-- Global surface obtained by repeatedly rotating `sigma₂Patch3D` across `L₁, L₂, L₃, L₄`. -/
inductive sigma₂Extended : EuclideanSpace ℝ (Fin 3) → Prop
  | base {q} : q ∈ sigma₂Patch3D → sigma₂Extended q
  | rot1 {q} : sigma₂Extended q → sigma₂Extended (rotL₁₃D q)
  | rot2 {q} : sigma₂Extended q → sigma₂Extended (rotL₂₃D q)
  | rot3 {q} : sigma₂Extended q → sigma₂Extended (rotL₃₃D q)
  | rot4 {q} : sigma₂Extended q → sigma₂Extended (rotL₄₃D q)

theorem linearIndependent_periods₂ : LinearIndependent ℝ ![period₂₁, period₂₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
    PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, period₂₁, period₂₂, mul_zero,
    add_zero, zero_add] at h0 h1
  have hx : (4 * x₀ : ℝ) ≠ 0 := (mul_pos (by norm_num) x₀_pos).ne'
  fin_cases i
  · exact (mul_eq_zero.mp h0).resolve_right hx
  · exact (mul_eq_zero.mp h1).resolve_right hx

theorem exists_global_doubly_periodic_extension_sigma₂ :
    sigma₂Patch3D ⊆ {q | sigma₂Extended q} ∧
      (∀ q, sigma₂Extended q →
        sigma₂Extended (q + period₂₁) ∧ sigma₂Extended (q + period₂₂)) ∧
      LinearIndependent ℝ ![period₂₁, period₂₂] ∧
      sigma₂Extended (WithLp.toLp 2 ![0, 0, 0]) ∧
      sigma₂Extended (WithLp.toLp 2 ![0, 0, 8 * z₁_bd]) := by
  have h0 : sigma₂Extended (WithLp.toLp 2 ![0, 0, 0]) := by
    refine sigma₂Extended.base (Or.inl ?_)
    have h0m : (0 : ℝ) ∈ Set.Ioo (-x₀) x₀ := ⟨neg_lt_zero.mpr x₀_pos, x₀_pos⟩
    refine ⟨by simpa using h0m, by simpa using h0m, ?_⟩
    simp [z₂Fun_def, g₂_def]
  refine ⟨fun _ hq ↦ sigma₂Extended.base hq, fun q hq ↦ ⟨?_, ?_⟩, linearIndependent_periods₂,
    h0, ?_⟩
  · rw [show q + period₂₁ = rotL₃₃D (rotL₁₃D q) by
      ext i; fin_cases i <;> simp [rotL₃₃D, rotL₁₃D, period₂₁] <;> ring]
    exact sigma₂Extended.rot3 (sigma₂Extended.rot1 hq)
  · rw [show q + period₂₂ = rotL₄₃D (rotL₂₃D q) by
      ext i; fin_cases i <;> simp [rotL₄₃D, rotL₂₃D, period₂₂] <;> ring]
    exact sigma₂Extended.rot4 (sigma₂Extended.rot2 hq)
  · rw [show WithLp.toLp 2 ![0, 0, 8 * z₁_bd] =
        rotL₁₃D (rotL₄₃D (rotL₁₃D (rotL₄₃D (WithLp.toLp 2 ![0, 0, 0])))) by
      ext i; fin_cases i
      · simp [rotL₁₃D, rotL₄₃D]
      · simp [rotL₁₃D, rotL₄₃D]
      · simp [rotL₁₃D, rotL₄₃D]; ring]
    exact sigma₂Extended.rot1 (sigma₂Extended.rot4 (sigma₂Extended.rot1 (sigma₂Extended.rot4 h0)))

private def N₂ (x y : ℝ) : ℝ :=
  jacobiSn (1 / √2) (√2 * x) * jacobiDn (1 / √2) (√2 * y) +
    jacobiDn (1 / √2) (√2 * x) * jacobiSn (1 / √2) (√2 * y)

private def D₂ (x y : ℝ) : ℝ :=
  √2 * jacobiCn (1 / √2) (√2 * x) * jacobiCn (1 / √2) (√2 * y)

private def w₁₂ (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  z₁_bd - (1 / √2) * Real.arctan (D₂ (p 0) (p 1) / (-N₂ (p 0) (p 1)))

private lemma sinh_neg_f₂_add_g₂ {x y : ℝ} (hx : x ∈ Set.Ioo (-x₀) x₀)
    (hy : y ∈ Set.Ioo (-x₀) x₀) : Real.sinh (-(f₂ x + g₂ y)) = -N₂ x y / D₂ x y := by
  have hcx := jacobiCn_pos_of_mem_Ioo hx; have hcy := jacobiCn_pos_of_mem_Ioo hy
  have hsh : ∀ t ∈ Set.Ioo (-x₀) x₀, Real.sinh (f₂ t) =
      jacobiSn (1 / √2) (√2 * t) / (√2 * jacobiCn (1 / √2) (√2 * t)) := fun t ht ↦ by
    have hct := jacobiCn_pos_of_mem_Ioo ht
    have hdt := jacobiDn_pos one_div_sqrt_two_sq_lt_one (√2 * t)
    rw [show f₂ t = Real.artanh (u₂ t) from rfl, Real.sinh_artanh (u₂_mem_Ioo ht), one_sub_u₂_sq,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hct.le, Real.sqrt_sq hdt.le]
    simp only [u₂]; field_simp [hct.ne', hdt.ne', sqrt_two_ne_zero]
  have hch : ∀ t ∈ Set.Ioo (-x₀) x₀, Real.cosh (f₂ t) =
      jacobiDn (1 / √2) (√2 * t) / jacobiCn (1 / √2) (√2 * t) := fun t ht ↦ by
    have hct := jacobiCn_pos_of_mem_Ioo ht
    have hdt := jacobiDn_pos one_div_sqrt_two_sq_lt_one (√2 * t)
    rw [show f₂ t = Real.artanh (u₂ t) from rfl, Real.cosh_artanh (u₂_mem_Ioo ht), one_sub_u₂_sq,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hct.le, Real.sqrt_sq hdt.le]
    field_simp [hct.ne', hdt.ne']
  rw [g₂_def, Real.sinh_neg, Real.sinh_add, hsh x hx, hsh y hy, hch x hx, hch y hy]
  simp only [N₂, D₂]; field_simp [hcx.ne', hcy.ne', sqrt_two_ne_zero]

private lemma D₂_reflect_left (x y : ℝ) : D₂ (-2 * x₀ - x) y = -D₂ x y := by
  have hK : √2 * (-2 * x₀ - x) = -((√2 * x) + 2 * legendreK (1 / √2)) := by
    rw [x₀_def]; field_simp; ring
  rw [D₂, D₂, hK, jacobiCn_neg, jacobiCn_antiperiodic one_div_sqrt_two_sq_lt_one]; ring

private lemma N₂_reflect_left (x y : ℝ) : N₂ (-2 * x₀ - x) y = N₂ x y := by
  have hK : √2 * (-2 * x₀ - x) = -((√2 * x) + 2 * legendreK (1 / √2)) := by
    rw [x₀_def]; field_simp; ring
  rw [N₂, N₂, hK, jacobiSn_neg, jacobiSn_antiperiodic one_div_sqrt_two_sq_lt_one, neg_neg,
    jacobiDn_neg, jacobiDn_periodic one_div_sqrt_two_sq_lt_one]

private lemma w₁₂_eq_z₂Fun {p : EuclideanSpace ℝ (Fin 2)} (hp : N₂ (p 0) (p 1) < 0)
    (hx : p 0 ∈ Set.Ioo (-x₀) x₀) (hy : p 1 ∈ Set.Ioo (-x₀) x₀) : w₁₂ p = z₂Fun p := by
  have hD : 0 < D₂ (p 0) (p 1) :=
    mul_pos (mul_pos (by positivity) (jacobiCn_pos_of_mem_Ioo hx)) (jacobiCn_pos_of_mem_Ioo hy)
  have hinv := Real.arctan_inv_of_pos (div_pos hD (neg_pos.mpr hp))
  rw [inv_div] at hinv
  rw [w₁₂, z₂Fun_def, sinh_neg_f₂_add_g₂ hx hy, hinv, z₁_bd_def]; ring

private lemma w₁₂_eq_reflect {p : EuclideanSpace ℝ (Fin 2)} (hp : N₂ (p 0) (p 1) < 0)
    (hx : -2 * x₀ - p 0 ∈ Set.Ioo (-x₀) x₀) (hy : p 1 ∈ Set.Ioo (-x₀) x₀) :
    w₁₂ p = 2 * z₁_bd - z₂Fun (pt (-2 * x₀ - p 0) (p 1)) := by
  have hp' : N₂ ((pt (-2 * x₀ - p 0) (p 1)) 0) ((pt (-2 * x₀ - p 0) (p 1)) 1) < 0 := by
    rw [pt_zero, pt_one, N₂_reflect_left]; exact hp
  have heq := w₁₂_eq_z₂Fun hp' (by simpa using hx) (by simpa using hy)
  simp only [w₁₂, pt_zero, pt_one, D₂_reflect_left, N₂_reflect_left, neg_div,
    Real.arctan_neg] at heq ⊢
  linarith

private lemma exists_ball_w₁₂_harmonic :
    ∃ r : ℝ, 0 < r ∧ r ≤ x₀ ∧
      Metric.ball (pt (-x₀) 0) r ⊆
        {p | (p 0 ∈ Set.Ioo (-2 * x₀) 0 ∧ p 1 ∈ Set.Ioo (-x₀) x₀) ∧ N₂ (p 0) (p 1) < 0} ∧
      HarmonicOnNhd w₁₂ (Metric.ball (pt (-x₀) 0) r) := by
  let U₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | (p 0 ∈ Set.Ioo (-2 * x₀) 0 ∧ p 1 ∈ Set.Ioo (-x₀) x₀) ∧ N₂ (p 0) (p 1) < 0}
  have hp0_cd : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ √2 * p 0) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1_cd : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ √2 * p 1) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hN_cd : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ N₂ (p 0) (p 1)) :=
    (((contDiff_jacobiSn one_div_sqrt_two_sq_lt_one).comp hp0_cd).mul
      ((contDiff_jacobiDn one_div_sqrt_two_sq_lt_one).comp hp1_cd)).add
      (((contDiff_jacobiDn one_div_sqrt_two_sq_lt_one).comp hp0_cd).mul
      ((contDiff_jacobiSn one_div_sqrt_two_sq_lt_one).comp hp1_cd))
  have hD_cd : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ D₂ (p 0) (p 1)) :=
    (contDiff_const.mul ((contDiff_jacobiCn one_div_sqrt_two_sq_lt_one).comp hp0_cd)).mul
      ((contDiff_jacobiCn one_div_sqrt_two_sq_lt_one).comp hp1_cd)
  have hU₁ : IsOpen U₁ := isOpen_rect_Ioo.inter (isOpen_Iio.preimage hN_cd.continuous)
  have hU₁_cd : ContDiffOn ℝ ∞ w₁₂ U₁ :=
    contDiffOn_const.sub (contDiffOn_const.mul
      ((hD_cd.contDiffOn.div hN_cd.neg.contDiffOn
        fun _ (hp : _ ∈ U₁) ↦ (neg_pos.mpr hp.2).ne').arctan))
  have hw₁₂_harm : HarmonicOnNhd w₁₂ U₁ := by
    refine harmonicOnNhd_of_contDiffOn_of_eq_zero_coord_ne hU₁ hU₁_cd 0 (-x₀) fun p hp hne ↦ ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let Φ := planeAffineIso (-1) 1 (by norm_num) (by norm_num) false (pt (-2 * x₀) 0)
      have hΦ_apply : ∀ q, Φ q = pt (-2 * x₀ - q 0) (q 1) := fun q ↦ by
        ext i; fin_cases i
        · simp [Φ, planeAffineIso_apply, planeLinearIso]; ring
        · simp [Φ, planeAffineIso_apply, planeLinearIso]
      let V := U₁ ∩ {q : EuclideanSpace ℝ (Fin 2) | q 0 < -x₀}
      have hV : IsOpen V := hU₁.inter (isOpen_Iio.preimage (EuclideanSpace.proj 0).continuous)
      have hV_sub : V ⊆ Φ ⁻¹' cuboidBase₂ := fun q hq ↦ by
        have hqlt : q 0 < -x₀ := hq.2
        rw [Set.mem_preimage, hΦ_apply, mem_cuboidBase₂_iff, pt_zero, pt_one]
        exact ⟨⟨by linarith, by linarith [hq.1.1.1.1, x₀_pos]⟩, hq.1.1.2⟩
      have hev : (fun q ↦ 2 * z₁_bd + (-1 : ℝ) * z₂Fun (Φ q)) =ᶠ[𝓝 p] w₁₂ := by
        filter_upwards [hV.mem_nhds ⟨hp, hlt⟩] with q hq
        have hqlt : q 0 < -x₀ := hq.2
        rw [hΦ_apply, w₁₂_eq_reflect hq.1.2
          ⟨by linarith, by linarith [hq.1.1.1.1, x₀_pos]⟩ hq.1.1.2]
        ring
      exact (harmonicAt_congr_nhds hev).1
        (harmonicOnNhd_affine_combo harmonicOnNhd_z₂Fun Φ (2 * z₁_bd) (-1) p (hV_sub ⟨hp, hlt⟩))
    · have hev : z₂Fun =ᶠ[𝓝 p] w₁₂ := by
        filter_upwards [(hU₁.inter (isOpen_Ioi.preimage
          (EuclideanSpace.proj 0).continuous)).mem_nhds ⟨hp, hgt⟩] with q hq
        have hqgt : -x₀ < q 0 := hq.2
        exact (w₁₂_eq_z₂Fun hq.1.2 ⟨hqgt, by linarith [hq.1.1.1.2, x₀_pos]⟩ hq.1.1.2).symm
      exact (harmonicAt_congr_nhds hev).1 (harmonicOnNhd_z₂Fun p
        ⟨⟨hgt, by linarith [hp.1.1.2, x₀_pos]⟩, hp.1.2⟩)
  have hmid : pt (-x₀) 0 ∈ U₁ := by
    have hK : √2 * (-x₀) = -legendreK (1 / √2) := by rw [x₀_def]; field_simp
    simp only [U₁, Set.mem_ofPred_eq, pt_zero, pt_one, Set.mem_Ioo]
    refine ⟨⟨⟨by linarith [x₀_pos], neg_lt_zero.mpr x₀_pos⟩,
      ⟨neg_lt_zero.mpr x₀_pos, x₀_pos⟩⟩, ?_⟩
    rw [N₂, hK, jacobiSn_neg, jacobiSn_legendreK one_div_sqrt_two_sq_lt_one, mul_zero,
      jacobiDn_zero, jacobiSn_zero, mul_zero, mul_one, add_zero]
    norm_num
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hU₁ (pt (-x₀) 0) hmid
  refine ⟨min r₀ x₀, lt_min hr₀ x₀_pos, min_le_right _ _,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₀,
    hw₁₂_harm.mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hball₀)⟩

private lemma sigma₂_continue_step
    {S' Q₁ Q₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {u f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hS'c : IsClosed S') (hS'd : IsDiscrete S') (hu' : HarmonicOnNhd u S'ᶜ)
    (hQ₂o : IsOpen Q₂) (hQ₂c : Convex ℝ Q₂) (hf₂ : HarmonicOnNhd f₂ Q₂)
    {r : ℝ} (hr : 0 < r)
    (hBU₁ : Metric.ball (pt (-x₀) 0) r ⊆
      {p | (p 0 ∈ Set.Ioo (-2 * x₀) 0 ∧ p 1 ∈ Set.Ioo (-x₀) x₀) ∧ N₂ (p 0) (p 1) < 0})
    (hwB : HarmonicOnNhd w₁₂ (Metric.ball (pt (-x₀) 0) r))
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (C σ : ℝ)
    (hV₁Q₁ : ∀ p, Φ p ∈ Metric.ball (pt (-x₀) 0) r → -x₀ < (Φ p) 0 → p ∈ Q₁)
    (hV₂Q₂ : ∀ p, Φ p ∈ Metric.ball (pt (-x₀) 0) r → (Φ p) 0 < -x₀ → p ∈ Q₂)
    (hw₁ : ∀ p, Φ p ∈ Metric.ball (pt (-x₀) 0) r → -x₀ < (Φ p) 0 →
      C + σ * z₂Fun (Φ p) = f₁ p)
    (hw₂ : ∀ p, Φ p ∈ Metric.ball (pt (-x₀) 0) r → (Φ p) 0 < -x₀ →
      C + σ * (2 * z₁_bd - z₂Fun (pt (-2 * x₀ - (Φ p) 0) ((Φ p) 1))) = f₂ p)
    (hu₁ : Set.EqOn u f₁ (Q₁ \ S')) :
    Set.EqOn u f₂ (Q₂ \ S') := by
  let B := Metric.ball (pt (-x₀) 0) r
  have hB_rad : ∀ {t : ℝ}, |t| < r → pt (-x₀ + t) 0 ∈ B := fun {t} ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : pt (-x₀ + t) 0 - pt (-x₀) 0 = t • EuclideanSpace.single 0 1 := by
      ext i; fin_cases i <;> simp
    simpa [hsub, norm_smul, norm_single_zero] using ht
  have hpt1 : pt (-x₀ + r / 2) 0 ∈ B ∩ {q | -x₀ < q 0} :=
    ⟨hB_rad (by rw [abs_of_pos (half_pos hr)]; linarith),
      by rw [Set.mem_ofPred_eq, pt_zero]; linarith⟩
  have hpt2 : pt (-x₀ - r / 2) 0 ∈ B ∩ {q | q 0 < -x₀} :=
    ⟨by rw [show -x₀ - r / 2 = -x₀ + -(r / 2) by ring]
        exact hB_rad (by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith),
      by rw [Set.mem_ofPred_eq, pt_zero]; linarith⟩
  refine analytic_continue_across_ball hS'c hS'd hu'
    (Metric.isOpen_ball.preimage Φ.continuous)
    ((convex_ball (pt (-x₀) 0) r).affine_preimage Φ.toAffineMap)
    (harmonicOnNhd_affine_combo hwB Φ C σ) hQ₂o hQ₂c hf₂
    ((Metric.isOpen_ball.inter (isOpen_Ioi.preimage (EuclideanSpace.proj 0).continuous)).preimage
      Φ.continuous)
    ⟨Φ.symm (pt (-x₀ + r / 2) 0), by
      simp only [Set.mem_preimage, AffineIsometryEquiv.apply_symm_apply]; exact hpt1⟩
    (Set.preimage_mono Set.inter_subset_left) (fun p hp ↦ hV₁Q₁ p hp.1 hp.2)
    ((Metric.isOpen_ball.inter (isOpen_Iio.preimage (EuclideanSpace.proj 0).continuous)).preimage
      Φ.continuous)
    ⟨Φ.symm (pt (-x₀ - r / 2) 0), by
      simp only [Set.mem_preimage, AffineIsometryEquiv.apply_symm_apply]; exact hpt2⟩
    (Set.preimage_mono Set.inter_subset_left) (fun p hp ↦ hV₂Q₂ p hp.1 hp.2)
    (fun p hp ↦ by
      have hm := hBU₁ hp.1
      rw [w₁₂_eq_z₂Fun hm.2 ⟨hp.2, by linarith [hm.1.1.2, x₀_pos]⟩ hm.1.2]
      exact hw₁ p hp.1 hp.2)
    (fun p hp ↦ by
      have hm := hBU₁ hp.1
      have hplt : (Φ p) 0 < -x₀ := hp.2
      rw [w₁₂_eq_reflect hm.2 ⟨by linarith, by linarith [hm.1.1.1, x₀_pos]⟩ hm.1.2]
      exact hw₂ p hp.1 hp.2)
    hu₁

/-- **Monodromy obstruction for `Σ₂`**: there is no discrete set `S ⊆ ℝ²` and harmonic function
`u` on `ℝ² \ S` agreeing with `z₂Fun` on `cuboidBase₂ \ S`. -/
theorem not_exists_global_harmonic_graph_sigma₂ :
    ¬ ∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsDiscrete S ∧ HarmonicOnNhd u Sᶜ ∧ Set.EqOn u z₂Fun (cuboidBase₂ \ S) := by
  rintro ⟨S, u, hSd, hu, hagree⟩
  obtain ⟨S', hS'c, hS'd, hu', hagree'⟩ := reduce_isDiscrete_harmonic
    isOpen_cuboidBase₂ hSd hu contDiffOn_z₂Fun.continuousOn hagree
  obtain ⟨r, hr, _, hBU₁, hwB⟩ := exists_ball_w₁₂_harmonic
  let Q₃ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Ioo (-3 * x₀) (-x₀) ∧ p 1 ∈ Set.Ioo (-x₀) x₀}
  let Q₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Ioo (-x₀) x₀ ∧ p 1 ∈ Set.Ioo x₀ (3 * x₀)}
  let Q₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Ioo (-3 * x₀) (-x₀) ∧ p 1 ∈ Set.Ioo x₀ (3 * x₀)}
  let Ψ₃ := planeAffineIso (-1) 1 (by norm_num) (by norm_num) false (pt (-2 * x₀) 0)
  have hΨ₃ : ∀ p, Ψ₃ p = pt (-2 * x₀ - p 0) (p 1) := fun p ↦ by
    simp only [Ψ₃, planeAffineIso_false_apply]; ext i; fin_cases i <;> simp; ring
  let f₃_q : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 2 * z₁_bd + (-1 : ℝ) * z₂Fun (Ψ₃ p)
  have hQ₃_sub : Q₃ ⊆ Ψ₃ ⁻¹' cuboidBase₂ := fun p hp ↦ by
    rw [Set.mem_preimage, hΨ₃, mem_cuboidBase₂_iff, pt_zero, pt_one]
    exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  have hu_Q₃ : Set.EqOn u f₃_q (Q₃ \ S') := sigma₂_continue_step hS'c hS'd hu'
    isOpen_rect_Ioo convex_rect_Ioo
    ((harmonicOnNhd_affine_combo harmonicOnNhd_z₂Fun Ψ₃ (2 * z₁_bd) (-1)).mono hQ₃_sub)
    hr hBU₁ hwB (AffineIsometryEquiv.refl ℝ _) 0 1
    (fun p hp hgt ↦ by
      have hm := (hBU₁ hp).1; dsimp at hm hgt
      exact (mem_cuboidBase₂_iff _).mpr ⟨⟨hgt, by linarith [hm.1.2, x₀_pos]⟩, hm.2⟩)
    (fun p hp hlt ↦ by
      have hm := (hBU₁ hp).1; dsimp at hm hlt; exact ⟨⟨by linarith [hm.1.1, x₀_pos], hlt⟩, hm.2⟩)
    (fun _ _ _ ↦ by simp) (fun p _ _ ↦ by simp [f₃_q, hΨ₃]; ring) hagree'
  let Φ₂ := planeAffineIso (-1) (-1) (by norm_num) (by norm_num) true 0
  let Ψ₁ := planeAffineIso 1 (-1) (by norm_num) (by norm_num) false (pt 0 (2 * x₀))
  let f₁_q : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ -2 * z₁_bd + (-1 : ℝ) * z₂Fun (Ψ₁ p)
  have hΦ₂ : ∀ p, Φ₂ p = pt (-p 1) (-p 0) := fun p ↦ by
    simp only [Φ₂, planeAffineIso_true_apply]; ext i; fin_cases i <;> simp
  have hΨ₁ : ∀ p, Ψ₁ p = pt (p 0) (2 * x₀ - p 1) := fun p ↦ by
    simp only [Ψ₁, planeAffineIso_false_apply]; ext i; fin_cases i <;> simp; ring
  have hQ₁_sub : Q₁ ⊆ Ψ₁ ⁻¹' cuboidBase₂ := fun p hp ↦ by
    rw [Set.mem_preimage, hΨ₁, mem_cuboidBase₂_iff, pt_zero, pt_one]
    exact ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
  have hu_Q₁ : Set.EqOn u f₁_q (Q₁ \ S') := sigma₂_continue_step hS'c hS'd hu'
    isOpen_rect_Ioo convex_rect_Ioo
    ((harmonicOnNhd_affine_combo harmonicOnNhd_z₂Fun Ψ₁ (-2 * z₁_bd) (-1)).mono hQ₁_sub)
    hr hBU₁ hwB Φ₂ 0 (-1)
    (fun p hp hgt ↦ by
      have hm := (hBU₁ hp).1; rw [hΦ₂, pt_zero, pt_one] at hm; rw [hΦ₂, pt_zero] at hgt
      exact ⟨⟨by linarith [hm.2.2], by linarith [hm.2.1]⟩,
        ⟨by linarith [hm.1.2, x₀_pos], by linarith⟩⟩)
    (fun p hp hlt ↦ by
      have hm := (hBU₁ hp).1; rw [hΦ₂, pt_zero, pt_one] at hm; rw [hΦ₂, pt_zero] at hlt
      exact ⟨⟨by linarith [hm.2.2], by linarith [hm.2.1]⟩,
        ⟨by linarith, by linarith [hm.1.1, x₀_pos]⟩⟩)
    (fun p _ _ ↦ by
      rw [hΦ₂, zero_add, neg_one_mul, z₂Fun_neg_pair, z₂Fun_symm, neg_neg, pt_eta])
    (fun p _ _ ↦ by
      have hsym : z₂Fun (pt (-2 * x₀ - (Φ₂ p) 0) ((Φ₂ p) 1)) =
          -z₂Fun (pt (p 0) (2 * x₀ - p 1)) := by
        rw [hΦ₂, pt_zero, pt_one, ← z₂Fun_neg_pair, z₂Fun_symm]
        congr 1; apply congr_arg₂ pt <;> ring
      rw [hsym]; simp [f₁_q, hΨ₁]; ring) hagree'
  let Ψ₂ := planeAffineIso (-1) (-1) (by norm_num) (by norm_num) false (pt (-2 * x₀) (2 * x₀))
  let f₂_a : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ -4 * z₁_bd + (1 : ℝ) * z₂Fun (Ψ₂ p)
  let f₂_b : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 4 * z₁_bd + (1 : ℝ) * z₂Fun (Ψ₂ p)
  have hΨ₂ : ∀ p, Ψ₂ p = pt (-2 * x₀ - p 0) (2 * x₀ - p 1) := fun p ↦ by
    simp only [Ψ₂, planeAffineIso_false_apply]; ext i; fin_cases i <;> simp <;> ring
  have hQ₂_sub : Q₂ ⊆ Ψ₂ ⁻¹' cuboidBase₂ := fun p hp ↦ by
    rw [Set.mem_preimage, hΨ₂, mem_cuboidBase₂_iff, pt_zero, pt_one]
    exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
      ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
  have hu_Q₂_a : Set.EqOn u f₂_a (Q₂ \ S') := sigma₂_continue_step hS'c hS'd hu'
    isOpen_rect_Ioo convex_rect_Ioo
    ((harmonicOnNhd_affine_combo harmonicOnNhd_z₂Fun Ψ₂ (-4 * z₁_bd) 1).mono hQ₂_sub)
    hr hBU₁ hwB Ψ₁ (-2 * z₁_bd) (-1)
    (fun p hp hgt ↦ by
      have hm := (hBU₁ hp).1; rw [hΨ₁, pt_zero, pt_one] at hm; rw [hΨ₁, pt_zero] at hgt
      exact ⟨⟨hgt, by linarith [hm.1.2]⟩, ⟨by linarith [hm.2.2], by linarith [hm.2.1]⟩⟩)
    (fun p hp hlt ↦ by
      have hm := (hBU₁ hp).1; rw [hΨ₁, pt_zero, pt_one] at hm; rw [hΨ₁, pt_zero] at hlt
      exact ⟨⟨by linarith [hm.1.1], hlt⟩, ⟨by linarith [hm.2.2], by linarith [hm.2.1]⟩⟩)
    (fun _ _ _ ↦ rfl) (fun p _ _ ↦ by rw [hΨ₁, pt_zero, pt_one]; simp [f₂_a, hΨ₂]; ring) hu_Q₁
  let Φ₄ := planeAffineIso (-1) 1 (by norm_num) (by norm_num) true (pt 0 (2 * x₀))
  have hΦ₄ : ∀ p, Φ₄ p = pt (-p 1) (2 * x₀ + p 0) := fun p ↦ by
    simp only [Φ₄, planeAffineIso_true_apply]; ext i; fin_cases i <;> simp; ring
  have hu_Q₂_b : Set.EqOn u f₂_b (Q₂ \ S') := sigma₂_continue_step hS'c hS'd hu'
    isOpen_rect_Ioo convex_rect_Ioo
    ((harmonicOnNhd_affine_combo harmonicOnNhd_z₂Fun Ψ₂ (4 * z₁_bd) 1).mono hQ₂_sub)
    hr hBU₁ hwB Φ₄ (2 * z₁_bd) 1
    (fun p hp hgt ↦ by
      have hm := (hBU₁ hp).1; rw [hΦ₄, pt_zero, pt_one] at hm; rw [hΦ₄, pt_zero] at hgt
      exact ⟨⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩,
        ⟨by linarith [hm.1.2, x₀_pos], by linarith⟩⟩)
    (fun p hp hlt ↦ by
      have hm := (hBU₁ hp).1; rw [hΦ₄, pt_zero, pt_one] at hm; rw [hΦ₄, pt_zero] at hlt
      exact ⟨⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩,
        ⟨by linarith, by linarith [hm.1.1, x₀_pos]⟩⟩)
    (fun p _ _ ↦ by
      have hsym : z₂Fun (Φ₄ p) = -z₂Fun (Ψ₃ p) := by
        rw [hΦ₄, hΨ₃, ← z₂Fun_neg_pair, z₂Fun_symm]; congr 1; apply congr_arg₂ pt <;> ring
      rw [hsym]; simp [f₃_q])
    (fun p _ _ ↦ by
      have hsym : z₂Fun (pt (-2 * x₀ - (Φ₄ p) 0) ((Φ₄ p) 1)) = -z₂Fun (Ψ₂ p) := by
        rw [hΦ₄, pt_zero, pt_one, hΨ₂, ← z₂Fun_neg_pair, z₂Fun_symm]
        congr 1; apply congr_arg₂ pt <;> ring
      rw [hsym]; simp only [f₂_b, one_mul]; ring)
    hu_Q₃
  obtain ⟨q, hqQ₂, hqS'⟩ := exists_mem_diff_of_open_nonempty hS'd (isOpen_rect_Ioo : IsOpen Q₂)
    ⟨pt (-2 * x₀) (2 * x₀), by
      simp only [Set.mem_ofPred_eq, pt_zero, pt_one, Set.mem_Ioo]
      exact ⟨⟨by linarith [x₀_pos], by linarith [x₀_pos]⟩,
        ⟨by linarith [x₀_pos], by linarith [x₀_pos]⟩⟩⟩
  have ha := hu_Q₂_a ⟨hqQ₂, hqS'⟩
  have hb := hu_Q₂_b ⟨hqQ₂, hqS'⟩
  have hz_eq : -4 * z₁_bd + (1 : ℝ) * z₂Fun (Ψ₂ q) = 4 * z₁_bd + (1 : ℝ) * z₂Fun (Ψ₂ q) :=
    ha.symm.trans hb
  linarith [z₁_bd_pos]

/-- The negated branch `f₂Neg := -f₂` corresponding to `i M(ix, 2)` with `f'(0) = -1`. -/
def f₂Neg (x : ℝ) : ℝ := -f₂ x

/-- Graph height for the negated branch `f₂Neg`, `z₂NegFun p = -z₂Fun p`. -/
def z₂NegFun (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / √2) * Real.arctan (Real.sinh (-(f₂Neg (p 0) + f₂Neg (p 1))))

/-- **Section 5.2 sign erratum**: `f₂Neg` has limits `∓∞` at `±x₀` and corner limit
`(x₀, x₀, z₁_bd)`, whereas its horizontal segment limits along `L₁, L₂` are `-z₁_bd ≠ z₁_bd`
and along `L₃, L₄` are `+z₁_bd ≠ -z₁_bd`. Conversely, `+f₂` matches `L₁..L₄` but has corner
limit `(x₀, x₀, -z₁_bd) ≠ (x₀, x₀, z₁_bd)`. -/
theorem sigma₂_sign_erratum :
    Filter.Tendsto f₂Neg (nhdsWithin x₀ (Set.Iio x₀)) Filter.atBot ∧
      Filter.Tendsto f₂Neg (nhdsWithin (-x₀) (Set.Ioi (-x₀))) Filter.atTop ∧
      Filter.Tendsto (fun t ↦ z₂NegFun (pt t t)) (nhdsWithin x₀ (Set.Iio x₀)) (𝓝 z₁_bd) ∧
      Filter.Tendsto (fun t ↦ z₂Fun (pt t t)) (nhdsWithin x₀ (Set.Iio x₀)) (𝓝 (-z₁_bd)) ∧
      (∀ {y : ℝ}, y ∈ Set.Ioo (-x₀) x₀ →
        Filter.Tendsto (fun x ↦ z₂NegFun (pt x y)) (nhdsWithin (-x₀) (Set.Ioi (-x₀)))
          (𝓝 (-z₁_bd)) ∧
        Filter.Tendsto (fun x ↦ z₂NegFun (pt x y)) (nhdsWithin x₀ (Set.Iio x₀)) (𝓝 z₁_bd)) ∧
      -z₁_bd ≠ z₁_bd := by
  have hzneg : ∀ p : EuclideanSpace ℝ (Fin 2), z₂NegFun p = -z₂Fun p := fun p ↦ by
    simp only [z₂NegFun, f₂Neg, z₂Fun_def, g₂_def]
    rw [show -(-f₂ (p 0) + -f₂ (p 1)) = f₂ (p 0) + f₂ (p 1) by ring,
      Real.sinh_neg, Real.arctan_neg]; ring
  have hdiag : Filter.Tendsto (fun t ↦ z₂Fun (pt t t))
      (nhdsWithin x₀ (Set.Iio x₀)) (𝓝 (-z₁_bd)) := by
    have hsum : Filter.Tendsto (fun t ↦ -(f₂ t + g₂ t))
        (nhdsWithin x₀ (Set.Iio x₀)) Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        ((tendsto_f₂_right.const_mul_atTop two_pos).congr fun t ↦ by simp [g₂_def]; ring)
    have hlim := (tendsto_arctan_sinh_atBot.comp hsum).const_mul (1 / √2)
    rw [show 1 / √2 * -(Real.pi / 2) = -z₁_bd by rw [z₁_bd_def]; ring] at hlim
    exact hlim.congr fun _ ↦ by simp [z₂Fun_def]
  refine ⟨Filter.tendsto_neg_atTop_atBot.comp tendsto_f₂_right,
    Filter.tendsto_neg_atBot_atTop.comp tendsto_f₂_left, ?_, hdiag, fun hy ↦ ⟨?_, ?_⟩,
    by linarith [z₁_bd_pos]⟩
  · simpa [hzneg] using hdiag.neg
  · simpa [hzneg] using (tendsto_z₂Fun_L₁ hy).2.neg
  · simpa [hzneg] using (tendsto_z₂Fun_L₃ hy).2.neg

end ExampleTwo

end Papers.arxiv_2605_13033
