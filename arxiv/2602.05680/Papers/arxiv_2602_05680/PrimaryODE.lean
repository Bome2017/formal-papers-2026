module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, David J. B. Lloyd,
   Daniel J. Ratliff, Patrick Sprenger, "Heteroclinic connections between finite-amplitude
   periodic orbits emerging from a codimension two singularity", arXiv:2602.05680,
   https://arxiv.org/abs/2602.05680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Geometry.Symplectic.Cotangent.StrongDual
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
public import TauCeti.Geometry.Symplectic.SymplecticTransport

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Primary Fourth-Order ODE, Symplectic Coordinates, Action, and Lemma 3.1

Formalizes the foundational fourth-order Hamiltonian ODE `u'''' + σ u'' + V'(u) = 0`, its
Lagrangian and spatial Hamiltonian, its four-dimensional non-canonical symplectic phase-space
representation, the canonical symplectomorphism to `StrongDual` cotangent coordinates, the
Poincaré–Cartan action conservation law for ensembles, periodic orbits, the averaged Lagrangian,
Lemma 3.1 (`H_k = k A_k`, `H_{kk} = A_k + k A_{kk}`), and the fourth-order GNLS standing-wave
reduction with the Section 2.1 displayed-action discrepancy note. All results are verified under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_05680

open Filter Matrix MeasureTheory Set TauCeti
open scoped ContDiff Interval Topology

/-! ### 0. Planar Partial-Derivative and Smoothness Helpers -/

section PlanarPartialDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order partial derivative of `F : ℝ × ℝ → E` in the first coordinate at `p = (x, y)`. -/
@[expose] noncomputable def partialFst (F : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  deriv (fun x ↦ F (x, p.2)) p.1

/-- First-order partial derivative of `F : ℝ × ℝ → E` in the second coordinate at `p = (x, y)`. -/
@[expose] noncomputable def partialSnd (F : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  deriv (fun y ↦ F (p.1, y)) p.2

/-- Definitional unfolding of `partialFst`. -/
theorem partialFst_def (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialFst F p = deriv (fun x ↦ F (x, p.2)) p.1 := rfl

/-- Definitional unfolding of `partialSnd`. -/
theorem partialSnd_def (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialSnd F p = deriv (fun y ↦ F (p.1, y)) p.2 := rfl

/-- Congruence of `partialFst` along an eventually-equal horizontal slice. -/
theorem partialFst_congr_of_eventuallyEq {F G : ℝ × ℝ → E} {p : ℝ × ℝ}
    (h : (fun x ↦ F (x, p.2)) =ᶠ[𝓝 p.1] fun x ↦ G (x, p.2)) :
    partialFst F p = partialFst G p :=
  h.deriv_eq

/-- Congruence of `partialSnd` along an eventually-equal vertical slice. -/
theorem partialSnd_congr_of_eventuallyEq {F G : ℝ × ℝ → E} {p : ℝ × ℝ}
    (h : (fun y ↦ F (p.1, y)) =ᶠ[𝓝 p.2] fun y ↦ G (p.1, y)) :
    partialSnd F p = partialSnd G p :=
  h.deriv_eq

/-- Congruence of `partialFst` for maps agreeing on an open set `Ω`. -/
theorem partialFst_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F G : ℝ × ℝ → E}
    {p : ℝ × ℝ} (hp : p ∈ Ω) (h : EqOn F G Ω) :
    partialFst F p = partialFst G p := by
  refine partialFst_congr_of_eventuallyEq ?_
  have hmem : {x : ℝ | (x, p.2) ∈ Ω} ∈ 𝓝 p.1 :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  filter_upwards [hmem] with x hx
  exact h hx

/-- Congruence of `partialSnd` for maps agreeing on an open set `Ω`. -/
theorem partialSnd_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F G : ℝ × ℝ → E}
    {p : ℝ × ℝ} (hp : p ∈ Ω) (h : EqOn F G Ω) :
    partialSnd F p = partialSnd G p := by
  refine partialSnd_congr_of_eventuallyEq ?_
  have hmem : {y : ℝ | (p.1, y) ∈ Ω} ∈ 𝓝 p.2 :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  filter_upwards [hmem] with y hy
  exact h hy

private lemma hasDerivAt_fst_of_hasFDerivAt {F : ℝ × ℝ → E} {L : ℝ × ℝ →L[ℝ] E} {p : ℝ × ℝ}
    (hF : HasFDerivAt F L p) :
    HasDerivAt (fun x ↦ F (x, p.2)) (L (1, 0)) p.1 :=
  hF.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

private lemma hasDerivAt_snd_of_hasFDerivAt {F : ℝ × ℝ → E} {L : ℝ × ℝ →L[ℝ] E} {p : ℝ × ℝ}
    (hF : HasFDerivAt F L p) :
    HasDerivAt (fun y ↦ F (p.1, y)) (L (0, 1)) p.2 :=
  hF.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

/-- Horizontal-slice differentiability for a `C^n` map (`1 ≤ n`) on an open domain. -/
theorem contDiffOn_differentiableAt_fst {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ n F Ω) (hΩ : IsOpen Ω) (hn : 1 ≤ n)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    DifferentiableAt ℝ (fun x ↦ F (x, p.2)) p.1 :=
  (hasDerivAt_fst_of_hasFDerivAt ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))).hasFDerivAt).differentiableAt

/-- Vertical-slice differentiability for a `C^n` map (`1 ≤ n`) on an open domain. -/
theorem contDiffOn_differentiableAt_snd {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ n F Ω) (hΩ : IsOpen Ω) (hn : 1 ≤ n)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    DifferentiableAt ℝ (fun y ↦ F (p.1, y)) p.2 :=
  (hasDerivAt_snd_of_hasFDerivAt ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))).hasFDerivAt).differentiableAt

/-- Relates `partialFst` of a `C^n` map (`1 ≤ n`) to `fderiv ℝ F p (1, 0)`. -/
theorem contDiffOn_partialFst_eq_fderiv {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ n F Ω) (hΩ : IsOpen Ω) (hn : 1 ≤ n)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst F p = fderiv ℝ F p (1, 0) :=
  (hasDerivAt_fst_of_hasFDerivAt ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))).hasFDerivAt).deriv

/-- Relates `partialSnd` of a `C^n` map (`1 ≤ n`) to `fderiv ℝ F p (0, 1)`. -/
theorem contDiffOn_partialSnd_eq_fderiv {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ n F Ω) (hΩ : IsOpen Ω) (hn : 1 ≤ n)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd F p = fderiv ℝ F p (0, 1) :=
  (hasDerivAt_snd_of_hasFDerivAt ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))).hasFDerivAt).deriv

/-- Smoothness transfer `ContDiffOn ℝ (n + 1) F Ω → ContDiffOn ℝ n (partialFst F) Ω`. -/
theorem contDiffOn_partialFst {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ (n + 1) F Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ n (partialFst F) Ω := by
  have h1 : (1 : WithTop ℕ∞) ≤ n + 1 := le_add_of_nonneg_left zero_le
  exact ((hF.fderiv_of_isOpen hΩ le_rfl).clm_apply contDiffOn_const).congr fun p hp ↦
    contDiffOn_partialFst_eq_fderiv hF hΩ h1 hp

/-- Smoothness transfer `ContDiffOn ℝ (n + 1) F Ω → ContDiffOn ℝ n (partialSnd F) Ω`. -/
theorem contDiffOn_partialSnd {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ (n + 1) F Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ n (partialSnd F) Ω := by
  have h1 : (1 : WithTop ℕ∞) ≤ n + 1 := le_add_of_nonneg_left zero_le
  exact ((hF.fderiv_of_isOpen hΩ le_rfl).clm_apply contDiffOn_const).congr fun p hp ↦
    contDiffOn_partialSnd_eq_fderiv hF hΩ h1 hp

/-- Schwarz mixed-partial symmetry on open planar sets for `C²` maps. -/
theorem partialFst_partialSnd_eq_partialSnd_partialFst {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ 2 F Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (partialSnd F) p = partialSnd (partialFst F) p := by
  rcases p with ⟨x, y⟩
  exact deriv_deriv_comm (by simpa using hF.contDiffAt (hΩ.mem_nhds hp))

/-- Chain rule along a planar curve `s ↦ (x s, y s)` for a `C¹` map on an open domain. -/
theorem hasDerivAt_comp_curve {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → E}
    (hF : ContDiffOn ℝ 1 F Ω) {x y : ℝ → ℝ} {x' y' t : ℝ}
    (hp : (x t, y t) ∈ Ω) (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ F (x s, y s))
      (x' • partialFst F (x t, y t) + y' • partialSnd F (x t, y t)) t := by
  have hd := ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hlin : HasFDerivAt F
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (partialFst F (x t, y t)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (partialSnd F (x t, y t)))
      (x t, y t) := by
    convert hd using 1
    ext <;> simp [(hasDerivAt_fst_of_hasFDerivAt hd).deriv,
      (hasDerivAt_snd_of_hasFDerivAt hd).deriv, partialFst_def, partialSnd_def]
  simpa [Function.comp_def] using hlin.comp_hasDerivAt t (hx.prodMk hy)

end PlanarPartialDefs

section CalculusHelpers

private lemma contDiffAt_iteratedDeriv_of_le {k m : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (m + k : ℕ) f x) : ContDiffAt ℝ m (iteratedDeriv k f) x := by
  rw [show iteratedDeriv k f = fun y ↦ iteratedFDeriv ℝ k f y fun _ : Fin k ↦ (1 : ℝ) from
    funext fun y ↦ iteratedDeriv_eq_iteratedFDeriv]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ
    (fun _ : Fin k ↦ (1 : ℝ))).contDiff.contDiffAt.comp x
    (hf.iteratedFDeriv_right (m := m) le_rfl)

private lemma hasDerivAt_iteratedDeriv_of_lt {k n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hk : k < n) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have hd : DifferentiableAt ℝ (iteratedDeriv k f) x :=
    (contDiffAt_iteratedDeriv_of_le (hf.of_le (by exact_mod_cast (by omega : 1 + k ≤ n)))
      ).differentiableAt one_ne_zero
  rw [iteratedDeriv_succ]; exact hd.hasDerivAt

private lemma contDiffOn_partialFst_iterate {n m : ℕ} :
    ∀ k : ℕ, ∀ {Ω : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ},
      IsOpen Ω → ContDiffOn ℝ m F Ω → n + k ≤ m → ContDiffOn ℝ n (partialFst^[k] F) Ω
  | 0, _, _, _, hF, hnm => hF.of_le (by exact_mod_cast hnm)
  | k + 1, Ω, F, hΩ, hF, _ => by
    rw [Function.iterate_succ_apply']
    exact contDiffOn_partialFst (contDiffOn_partialFst_iterate (n := n + 1) k hΩ hF (by omega)) hΩ

private lemma contDiffOn_partialSnd_iterate {n m : ℕ} :
    ∀ k : ℕ, ∀ {Ω : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ},
      IsOpen Ω → ContDiffOn ℝ m F Ω → n + k ≤ m → ContDiffOn ℝ n (partialSnd^[k] F) Ω
  | 0, _, _, _, hF, hnm => hF.of_le (by exact_mod_cast hnm)
  | k + 1, Ω, F, hΩ, hF, _ => by
    rw [Function.iterate_succ_apply']
    exact contDiffOn_partialSnd (contDiffOn_partialSnd_iterate (n := n + 1) k hΩ hF (by omega)) hΩ

private lemma partialFst_iterate_uncurry (u : ℝ → ℝ → ℝ) :
    ∀ k : ℕ, ∀ x s : ℝ,
      partialFst^[k] (Function.uncurry u) (x, s) = iteratedDeriv k (fun x' ↦ u x' s) x
  | 0, _, _ => rfl
  | k + 1, x, s => by
    rw [Function.iterate_succ_apply', partialFst_def, iteratedDeriv_succ]
    exact congrArg (deriv · x) (funext fun x' ↦ partialFst_iterate_uncurry u k x' s)

private lemma partialSnd_iterate_uncurry (û : ℝ → ℝ → ℝ) :
    ∀ k : ℕ, ∀ m z : ℝ,
      partialSnd^[k] (Function.uncurry û) (m, z) = iteratedDeriv k (û m) z
  | 0, _, _ => rfl
  | k + 1, m, z => by
    rw [Function.iterate_succ_apply', partialSnd_def, iteratedDeriv_succ]
    exact congrArg (deriv · z) (funext fun z' ↦ partialSnd_iterate_uncurry û k m z')

private lemma iteratedDeriv_comp_affine_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k b : ℝ) : ∀ (n : ℕ) {f : ℝ → E} {x : ℝ}, ContDiffAt ℝ n f (k * x + b) →
      iteratedDeriv n (fun y ↦ f (k * y + b)) x = k ^ n • iteratedDeriv n f (k * x + b)
  | 0, _, _, _ => by simp
  | n + 1, f, x, hf => by
    have hcont : Continuous fun y : ℝ ↦ k * y + b :=
      (continuous_const.mul continuous_id).add continuous_const
    have hfun : (fun y ↦ iteratedDeriv n (fun t ↦ f (k * t + b)) y) =ᶠ[𝓝 x]
        fun y ↦ k ^ n • iteratedDeriv n f (k * y + b) :=
      (hcont.continuousAt.eventually ((hf.of_le (by exact_mod_cast Nat.le_succ n)).eventually
        (by simp))).mono fun y hy ↦ iteratedDeriv_comp_affine_at k b n hy
    have hdf : DifferentiableAt ℝ (iteratedDeriv n f) (k * x + b) := by
      rw [show iteratedDeriv n f = fun y ↦ iteratedFDeriv ℝ n f y fun _ : Fin n ↦ (1 : ℝ) from
        funext fun y ↦ iteratedDeriv_eq_iteratedFDeriv]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ ℝ) E
        (fun _ : Fin n ↦ (1 : ℝ))).differentiableAt.comp _
        ((hf.iteratedFDeriv_right (m := (1 : ℕ)) (by exact_mod_cast (by omega : 1 + n ≤ n + 1))
          ).differentiableAt one_ne_zero)
    have haff : HasDerivAt (fun y : ℝ ↦ k * y + b) k x := by
      simpa using ((hasDerivAt_id x).const_mul k).add_const b
    have hcomp := (HasDerivAt.scomp x hdf.hasDerivAt haff).const_smul (k ^ n)
    rw [iteratedDeriv_succ, hfun.deriv_eq]
    change deriv (k ^ n • iteratedDeriv n f ∘ fun y ↦ k * y + b) x = _
    rw [hcomp.deriv, iteratedDeriv_succ, pow_succ', mul_smul, smul_comm]

private lemma periodic_iteratedDeriv {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T)
    (n : ℕ) : Function.Periodic (iteratedDeriv n f) T := fun z ↦ by
  have h := congrFun (iteratedDeriv_comp_add_const n f T) z
  simpa [show (fun w ↦ f (w + T)) = f from funext hf] using h.symm

private lemma integral_deriv_periodic_eq_zero {f : ℝ → ℝ} {T : ℝ}
    (hf : Function.Periodic f T) (hdiff : ∀ z ∈ [[(0 : ℝ), T]], DifferentiableAt ℝ f z)
    (hint : IntervalIntegrable (deriv f) volume 0 T) : ∫ z in (0 : ℝ)..T, deriv f z = 0 := by
  rw [intervalIntegral.integral_deriv_eq_sub hdiff hint,
    show f T = f 0 by simpa using hf 0, sub_self]

private lemma intervalIntegral_mul_deriv_periodic {f g : ℝ → ℝ} {T : ℝ}
    (hf : Function.Periodic f T) (hg : Function.Periodic g T)
    (hfd : ∀ z ∈ [[(0 : ℝ), T]], DifferentiableAt ℝ f z)
    (hgd : ∀ z ∈ [[(0 : ℝ), T]], DifferentiableAt ℝ g z)
    (hfc : ContinuousOn (deriv f) [[(0 : ℝ), T]])
    (hgc : ContinuousOn (deriv g) [[(0 : ℝ), T]]) :
    ∫ z in (0 : ℝ)..T, f z * deriv g z = -∫ z in (0 : ℝ)..T, deriv f z * g z := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun z hz ↦ (hfd z hz).hasDerivAt)
    (fun z hz ↦ (hgd z hz).hasDerivAt) hfc.intervalIntegrable hgc.intervalIntegrable,
    show f T * g T - f 0 * g 0 = 0 by
      rw [show f T = f 0 by simpa using hf 0, show g T = g 0 by simpa using hg 0, sub_self],
    zero_sub]

private lemma intervalIntegral_mul_deriv2_periodic {f g : ℝ → ℝ} {T : ℝ}
    (hf : Function.Periodic f T) (hg : Function.Periodic g T)
    (hf1 : ContDiff ℝ 1 f) (hg2 : ContDiff ℝ 2 g) :
    ∫ z in (0 : ℝ)..T, f z * iteratedDeriv 2 g z =
      -∫ z in (0 : ℝ)..T, deriv f z * deriv g z := by
  have hdd : ∀ z, iteratedDeriv 2 g z = deriv (deriv g) z := fun z ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  simp_rw [hdd]
  have hdg : Differentiable ℝ (deriv g) := fun z ↦ by
    rw [← iteratedDeriv_one]
    exact (contDiffAt_iteratedDeriv_of_le (k := 1) (m := 1) hg2.contDiffAt).differentiableAt
      one_ne_zero
  have hg2c : Continuous (deriv (deriv g)) := by
    simpa [funext hdd] using hg2.continuous_iteratedDeriv 2 le_rfl
  exact intervalIntegral_mul_deriv_periodic hf
    (by simpa [iteratedDeriv_one] using periodic_iteratedDeriv hg 1)
    (fun z _ ↦ hf1.differentiable one_ne_zero z) (fun z _ ↦ hdg z)
    (hf1.continuous_deriv le_rfl).continuousOn hg2c.continuousOn

private lemma intervalIntegral_mul_iteratedDeriv2_periodic {f g : ℝ → ℝ} {T : ℝ}
    (hf : Function.Periodic f T) (hg : Function.Periodic g T)
    (hf2 : ContDiff ℝ 2 f) (hg2 : ContDiff ℝ 2 g) :
    ∫ z in (0 : ℝ)..T, f z * iteratedDeriv 2 g z =
      ∫ z in (0 : ℝ)..T, iteratedDeriv 2 f z * g z := by
  have hddf : ∀ z, iteratedDeriv 2 f z = deriv (deriv f) z := fun z ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hdf : Differentiable ℝ (deriv f) := fun z ↦ by
    rw [← iteratedDeriv_one]
    exact (contDiffAt_iteratedDeriv_of_le (k := 1) (m := 1) hf2.contDiffAt).differentiableAt
      one_ne_zero
  have hf2c : Continuous (deriv (deriv f)) := by
    simpa [funext hddf] using hf2.continuous_iteratedDeriv 2 le_rfl
  rw [intervalIntegral_mul_deriv2_periodic hf hg (hf2.of_le (by norm_num)) hg2,
    intervalIntegral_mul_deriv_periodic
      (by simpa [iteratedDeriv_one] using periodic_iteratedDeriv hf 1) hg
      (fun z _ ↦ hdf z) (fun z _ ↦ hg2.differentiable (by norm_num) z)
      hf2c.continuousOn (hg2.continuous_deriv (by norm_num)).continuousOn,
    neg_neg]
  simp_rw [hddf]

private lemma hasDerivAt_avg_intervalIntegral {G : ℝ × ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {k : ℝ} (hk : k ∈ I) (hG : ContDiffOn ℝ 1 G (I ×ˢ Set.univ)) {val : ℝ}
    (hval : val = (1 / (2 * Real.pi)) *
      ∫ z in (0 : ℝ)..(2 * Real.pi), fderiv ℝ G (k, z) (1, 0)) :
    HasDerivAt (fun k' ↦ (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), G (k', z))
      val k := by
  obtain ⟨_, hd⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (hI.prod isOpen_univ) hG
    (fun p hp ↦ ⟨by simpa using hp.1 ▸ hk, Set.mem_univ _⟩)
  simpa [hval] using hd.const_mul (1 / (2 * Real.pi))

private lemma contDiff_one_of_hasDerivAt {V V' : ℝ → ℝ}
    (hV : ∀ y, HasDerivAt V (V' y) y) (hV' : Continuous V') : ContDiff ℝ 1 V :=
  contDiff_one_iff_deriv.2 ⟨fun y ↦ (hV y).differentiableAt,
    by simpa [funext fun y ↦ (hV y).deriv] using hV'⟩

private lemma contDiff_slice_fst {n : WithTop ℕ∞} {I : Set ℝ} {k : ℝ} (hk : k ∈ I)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ n F (I ×ˢ Set.univ)) : ContDiff ℝ n fun z ↦ F (k, z) :=
  contDiffOn_univ.1 (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun z _ ↦ ⟨hk, Set.mem_univ z⟩)

private lemma partialFst_periodic_of_periodic {I : Set ℝ} (hI : IsOpen I) {k T : ℝ}
    (hk : k ∈ I) {û : ℝ → ℝ → ℝ} (hper : ∀ k' ∈ I, Function.Periodic (û k') T) :
    Function.Periodic (fun z ↦ partialFst (Function.uncurry û) (k, z)) T := fun z ↦ by
  have hev : (fun k' ↦ û k' (z + T)) =ᶠ[𝓝 k] fun k' ↦ û k' z := by
    filter_upwards [hI.mem_nhds hk] with k' hk'; exact hper k' hk' z
  exact hev.deriv_eq

private lemma partialFst_partialSnd2_eq {I : Set ℝ} (hI : IsOpen I) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (I ×ˢ Set.univ)) {k z : ℝ} (hk : k ∈ I) :
    partialFst (partialSnd^[2] F) (k, z) = iteratedDeriv 2 (fun z' ↦ partialFst F (k, z')) z := by
  rw [show partialSnd^[2] F = partialSnd (partialSnd F) from rfl,
    partialFst_partialSnd_eq_partialSnd_partialFst (hI.prod isOpen_univ)
      ((contDiffOn_partialSnd hF (hI.prod isOpen_univ)).of_le le_rfl) ⟨hk, Set.mem_univ z⟩,
    partialSnd_def, iteratedDeriv_succ, iteratedDeriv_one]
  congr 1; funext z'
  rw [partialFst_partialSnd_eq_partialSnd_partialFst (hI.prod isOpen_univ)
    (hF.of_le (by norm_num)) ⟨hk, Set.mem_univ z'⟩, partialSnd_def]

end CalculusHelpers

/-! ### 1. Primary Fourth-Order ODE, Lagrangian, Hamiltonian, and First-Order System -/

section PrimaryFourthOrderODE

/-- Fourth-order spatial ODE residual `u''''(x) + σ u''(x) + V'(u(x))`. -/
noncomputable def fourthOrderResidual (σ : ℝ) (V' : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 4 u x + σ * iteratedDeriv 2 u x + V' (u x)

theorem fourthOrderResidual_def (σ : ℝ) (V' : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fourthOrderResidual σ V' u x =
      iteratedDeriv 4 u x + σ * iteratedDeriv 2 u x + V' (u x) := by rfl

/-- Fourth-order Lagrangian density `u_x u_{xxx} + (1/2) u_{xx}^2 + (1/2) σ u_x^2 - V(u)`. -/
noncomputable def fourthOrderLagrangian (σ : ℝ) (V : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv u x * iteratedDeriv 3 u x + (1 / 2 : ℝ) * iteratedDeriv 2 u x ^ 2 +
    (1 / 2 : ℝ) * σ * deriv u x ^ 2 - V (u x)

theorem fourthOrderLagrangian_def (σ : ℝ) (V : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fourthOrderLagrangian σ V u x = deriv u x * iteratedDeriv 3 u x +
      (1 / 2 : ℝ) * iteratedDeriv 2 u x ^ 2 + (1 / 2 : ℝ) * σ * deriv u x ^ 2 - V (u x) := by rfl

/-- Spatial Hamiltonian `H = u_x u_{xxx} - (1/2) u_{xx}^2 + (1/2) σ u_x^2 + V(u)`. -/
noncomputable def fourthOrderHamiltonian (σ : ℝ) (V : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv u x * iteratedDeriv 3 u x - (1 / 2 : ℝ) * iteratedDeriv 2 u x ^ 2 +
    (1 / 2 : ℝ) * σ * deriv u x ^ 2 + V (u x)

theorem fourthOrderHamiltonian_def (σ : ℝ) (V : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fourthOrderHamiltonian σ V u x = deriv u x * iteratedDeriv 3 u x -
      (1 / 2 : ℝ) * iteratedDeriv 2 u x ^ 2 + (1 / 2 : ℝ) * σ * deriv u x ^ 2 + V (u x) := by rfl

/-- Spatial derivative of the Hamiltonian: `dH/dx = u_x * (u_{xxxx} + σ u_{xx} + V'(u))`. -/
theorem hasDerivAt_fourthOrderHamiltonian {σ : ℝ} {V V' : ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 4 u x) (hV : HasDerivAt V (V' (u x)) (u x)) :
    HasDerivAt (fourthOrderHamiltonian σ V u) (deriv u x * fourthOrderResidual σ V' u x) x := by
  have hd0 : HasDerivAt u (deriv u x) x := by
    simpa [iteratedDeriv_zero, iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_of_lt (k := 0) (n := 4) hu (by omega)
  have hd1 : HasDerivAt (deriv u) (iteratedDeriv 2 u x) x := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_lt (k := 1) (n := 4) hu (by omega)
  have hd2 := hasDerivAt_iteratedDeriv_of_lt (k := 2) (n := 4) hu (by omega)
  have hd3 := hasDerivAt_iteratedDeriv_of_lt (k := 3) (n := 4) hu (by omega)
  convert (((hd1.mul hd3).sub ((hd2.pow 2).const_mul (1 / 2 : ℝ))).add
    ((hd1.pow 2).const_mul ((1 / 2 : ℝ) * σ))).add (hV.comp x hd0) using 1
  · funext y; exact (fourthOrderHamiltonian_def σ V u y).symm
  · rw [fourthOrderResidual_def]; ring

/-- Conservation of `fourthOrderHamiltonian` along solutions of `u'''' + σ u'' + V'(u) = 0`. -/
theorem fourthOrderHamiltonian_eq_of_residual_eq_zero {σ : ℝ} {V V' : ℝ → ℝ} {u : ℝ → ℝ}
    {s : Set ℝ} (hs : IsPreconnected s) (hu : ∀ x ∈ s, ContDiffAt ℝ 4 u x)
    (hV : ∀ x ∈ s, HasDerivAt V (V' (u x)) (u x))
    (hres : ∀ x ∈ s, fourthOrderResidual σ V' u x = 0) {x₀ x : ℝ} (hx₀ : x₀ ∈ s) (hx : x ∈ s) :
    fourthOrderHamiltonian σ V u x = fourthOrderHamiltonian σ V u x₀ := by
  have hd : ∀ y ∈ s, HasDerivWithinAt (fourthOrderHamiltonian σ V u) 0 s y := fun y hy ↦ by
    simpa [hres y hy] using (hasDerivAt_fourthOrderHamiltonian (σ := σ) (hu y hy)
      (hV y hy)).hasDerivWithinAt (s := s)
  simpa [sub_eq_zero] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fourthOrderHamiltonian σ V u) (f' := fun _ ↦ (0 : ℝ)) (C := 0) hd
    (fun _ _ ↦ by simp) (isPreconnected_iff_ordConnected.1 hs).convex hx₀ hx

/-- Phase-space embedding `x ↦ (u(x), u'(x), u''(x), u'''(x))` into `Fin 4 → ℝ`. -/
noncomputable def phaseCurve (u : ℝ → ℝ) (x : ℝ) : Fin 4 → ℝ :=
  ![u x, deriv u x, iteratedDeriv 2 u x, iteratedDeriv 3 u x]

theorem phaseCurve_def (u : ℝ → ℝ) (x : ℝ) :
    phaseCurve u x = ![u x, deriv u x, iteratedDeriv 2 u x, iteratedDeriv 3 u x] := by rfl
@[simp] theorem phaseCurve_zero (u : ℝ → ℝ) (x : ℝ) : phaseCurve u x 0 = u x := by rfl
@[simp] theorem phaseCurve_one (u : ℝ → ℝ) (x : ℝ) : phaseCurve u x 1 = deriv u x := by rfl
@[simp] theorem phaseCurve_two (u : ℝ → ℝ) (x : ℝ) :
    phaseCurve u x 2 = iteratedDeriv 2 u x := by rfl
@[simp] theorem phaseCurve_three (u : ℝ → ℝ) (x : ℝ) :
    phaseCurve u x 3 = iteratedDeriv 3 u x := by rfl

/-- First-order vector field `f(u) = (u₂, u₃, u₄, -σ u₃ - V'(u₁))` in phase space. -/
noncomputable def phaseField (σ : ℝ) (V' : ℝ → ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![u 1, u 2, u 3, -σ * u 2 - V' (u 0)]

theorem phaseField_def (σ : ℝ) (V' : ℝ → ℝ) (u : Fin 4 → ℝ) :
    phaseField σ V' u = ![u 1, u 2, u 3, -σ * u 2 - V' (u 0)] := by rfl
@[simp] theorem phaseField_zero (σ : ℝ) (V' : ℝ → ℝ) (u : Fin 4 → ℝ) :
    phaseField σ V' u 0 = u 1 := by rw [phaseField_def]; rfl
@[simp] theorem phaseField_one (σ : ℝ) (V' : ℝ → ℝ) (u : Fin 4 → ℝ) :
    phaseField σ V' u 1 = u 2 := by rw [phaseField_def]; rfl
@[simp] theorem phaseField_two (σ : ℝ) (V' : ℝ → ℝ) (u : Fin 4 → ℝ) :
    phaseField σ V' u 2 = u 3 := by rw [phaseField_def]; rfl
@[simp] theorem phaseField_three (σ : ℝ) (V' : ℝ → ℝ) (u : Fin 4 → ℝ) :
    phaseField σ V' u 3 = -σ * u 2 - V' (u 0) := by rw [phaseField_def]; rfl

/-- A `C⁴` curve `u` solves `u'''' + σ u'' + V'(u) = 0` iff `phaseCurve u` solves `phaseField`. -/
theorem hasDerivAt_phaseCurve_iff {σ : ℝ} {V' : ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 4 u x) :
    HasDerivAt (phaseCurve u) (phaseField σ V' (phaseCurve u x)) x ↔
      fourthOrderResidual σ V' u x = 0 := by
  have hd0 : HasDerivAt (fun y ↦ phaseCurve u y 0) (deriv u x) x := by
    simpa [iteratedDeriv_zero, iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_of_lt (k := 0) (n := 4) hu (by omega)
  have hd1 : HasDerivAt (fun y ↦ phaseCurve u y 1) (iteratedDeriv 2 u x) x := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_lt (k := 1) (n := 4) hu (by omega)
  have hd2 := hasDerivAt_iteratedDeriv_of_lt (k := 2) (n := 4) hu (by omega)
  have hd3 := hasDerivAt_iteratedDeriv_of_lt (k := 3) (n := 4) hu (by omega)
  rw [hasDerivAt_pi]; constructor
  · intro h; have h3 := HasDerivAt.unique (h 3) hd3
    rw [fourthOrderResidual_def]
    simp only [phaseField_three, phaseCurve_two, phaseCurve_zero] at h3; linarith
  · intro h i; fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
    · refine hd3.congr_deriv ?_; change iteratedDeriv 4 u x = phaseField σ V' (phaseCurve u x) 3
      rw [fourthOrderResidual_def] at h
      simp only [phaseField_three, phaseCurve_two, phaseCurve_zero]; linarith

/-- Spatial Hamiltonian `H` expressed in phase-space coordinates `u = (u₁, u₂, u₃, u₄)`. -/
noncomputable def phaseHamiltonian (σ : ℝ) (V : ℝ → ℝ) (u : Fin 4 → ℝ) : ℝ :=
  u 1 * u 3 - (1 / 2 : ℝ) * u 2 ^ 2 + (1 / 2 : ℝ) * σ * u 1 ^ 2 + V (u 0)

theorem phaseHamiltonian_def (σ : ℝ) (V : ℝ → ℝ) (u : Fin 4 → ℝ) :
    phaseHamiltonian σ V u =
      u 1 * u 3 - (1 / 2 : ℝ) * u 2 ^ 2 + (1 / 2 : ℝ) * σ * u 1 ^ 2 + V (u 0) := by rfl

@[simp] theorem phaseHamiltonian_phaseCurve (σ : ℝ) (V : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    phaseHamiltonian σ V (phaseCurve u x) = fourthOrderHamiltonian σ V u x := by
  simp [phaseHamiltonian_def, fourthOrderHamiltonian_def]

/-- Gradient vector `∇H(u) = (V'(u₁), u₄ + σ u₂, -u₃, u₂)` in `Fin 4 → ℝ`. -/
noncomputable def gradPhaseHamiltonian (σ : ℝ) (V' : ℝ → ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![V' (u 0), u 3 + σ * u 1, -u 2, u 1]

theorem gradPhaseHamiltonian_def (σ : ℝ) (V' : ℝ → ℝ) (u : Fin 4 → ℝ) :
    gradPhaseHamiltonian σ V' u = ![V' (u 0), u 3 + σ * u 1, -u 2, u 1] := by rfl

private noncomputable def dotCLM4 (g : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 4, (g i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i

private lemma hasFDerivAt_phaseHamiltonian_dotCLM4 {σ : ℝ} {V V' : ℝ → ℝ} {u : Fin 4 → ℝ}
    (hV : HasDerivAt V (V' (u 0)) (u 0)) :
    HasFDerivAt (phaseHamiltonian σ V) (dotCLM4 (gradPhaseHamiltonian σ V' u)) u := by
  let p := fun i : Fin 4 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i
  convert (((p 1).hasFDerivAt (x := u)).mul ((p 3).hasFDerivAt (x := u))).sub
    ((((p 2).hasFDerivAt (x := u)).pow 2).const_mul (1 / 2 : ℝ)) |>.add
    ((((p 1).hasFDerivAt (x := u)).pow 2).const_mul ((1 / 2 : ℝ) * σ)) |>.add
    (hV.comp_hasFDerivAt u ((p 0).hasFDerivAt (x := u))) using 1
  · funext x; exact (phaseHamiltonian_def σ V x).symm
  · ext v; simp [p, dotCLM4, Fin.sum_univ_four, gradPhaseHamiltonian_def]; ring

theorem differentiableAt_phaseHamiltonian {σ : ℝ} {V V' : ℝ → ℝ} {u : Fin 4 → ℝ}
    (hV : HasDerivAt V (V' (u 0)) (u 0)) : DifferentiableAt ℝ (phaseHamiltonian σ V) u :=
  (hasFDerivAt_phaseHamiltonian_dotCLM4 hV).differentiableAt

/-- Fréchet derivative of `phaseHamiltonian σ V` is `v ↦ gradPhaseHamiltonian σ V' u ⬝ᵥ v`. -/
theorem fderiv_phaseHamiltonian {σ : ℝ} {V V' : ℝ → ℝ} {u : Fin 4 → ℝ}
    (hV : HasDerivAt V (V' (u 0)) (u 0)) (v : Fin 4 → ℝ) :
    fderiv ℝ (phaseHamiltonian σ V) u v = gradPhaseHamiltonian σ V' u ⬝ᵥ v := by
  rw [(hasFDerivAt_phaseHamiltonian_dotCLM4 hV).fderiv]
  simp [dotCLM4, dotProduct, Fin.sum_univ_four]

/-- Non-canonical symplectic structure matrix `J` from equation `(1.5)`. -/
noncomputable def noncanonicalJ (σ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -σ, 0, -1; σ, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0]

theorem noncanonicalJ_def (σ : ℝ) :
    noncanonicalJ σ = !![0, -σ, 0, -1; σ, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0] := by rfl

/-- Explicit inverse of `noncanonicalJ σ`. -/
noncomputable def noncanonicalJInv (σ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, -σ; -1, 0, σ, 0]

theorem noncanonicalJInv_def (σ : ℝ) :
    noncanonicalJInv σ = !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, -σ; -1, 0, σ, 0] := by rfl

theorem noncanonicalJ_transpose (σ : ℝ) : (noncanonicalJ σ)ᵀ = -noncanonicalJ σ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [noncanonicalJ_def]

theorem noncanonicalJ_mul_noncanonicalJInv (σ : ℝ) : noncanonicalJ σ * noncanonicalJInv σ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [noncanonicalJ_def, noncanonicalJInv_def, Matrix.mul_apply, Fin.sum_univ_four]

theorem noncanonicalJInv_mul_noncanonicalJ (σ : ℝ) : noncanonicalJInv σ * noncanonicalJ σ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [noncanonicalJ_def, noncanonicalJInv_def, Matrix.mul_apply, Fin.sum_univ_four]

private noncomputable def noncanonicalBilinForm (σ : ℝ) : LinearMap.BilinForm ℝ (Fin 4 → ℝ) where
  toFun x :=
    { toFun := fun y ↦ (noncanonicalJ σ *ᵥ x) ⬝ᵥ y
      map_add' := fun _ _ ↦ dotProduct_add _ _ _
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
  map_add' _ _ := by ext y; simp [Matrix.mulVec_add, add_dotProduct]
  map_smul' _ _ := by ext y; simp [Matrix.mulVec_smul, smul_dotProduct]

private lemma noncanonicalBilinForm_isAlt (σ : ℝ) : (noncanonicalBilinForm σ).IsAlt := fun x ↦ by
  change (noncanonicalJ σ *ᵥ x) ⬝ᵥ x = 0
  simp [noncanonicalJ_def, dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring

private lemma noncanonicalBilinForm_nondegenerate (σ : ℝ) :
    (noncanonicalBilinForm σ).Nondegenerate := by
  refine ((noncanonicalBilinForm_isAlt σ).isRefl).nondegenerate_iff_separatingLeft.mpr fun x hx ↦
    ?_
  have hvec : noncanonicalJ σ *ᵥ x = 0 := by
    ext i; simpa [noncanonicalBilinForm] using hx (Pi.single i 1)
  have hmul := congrArg (noncanonicalJInv σ *ᵥ ·) hvec
  rwa [Matrix.mulVec_mulVec, noncanonicalJInv_mul_noncanonicalJ, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hmul

/-- Non-canonical symplectic form `ω(x, y) = (J x) · y` on `Fin 4 → ℝ`. -/
noncomputable def noncanonicalSymplecticForm (σ : ℝ) : SymplecticForm (Fin 4 → ℝ) where
  toBilinForm := noncanonicalBilinForm σ
  isAlt := noncanonicalBilinForm_isAlt σ
  nondegenerate := noncanonicalBilinForm_nondegenerate σ

@[simp] theorem noncanonicalSymplecticForm_apply (σ : ℝ) (x y : Fin 4 → ℝ) :
    noncanonicalSymplecticForm σ x y = (noncanonicalJ σ *ᵥ x) ⬝ᵥ y := by rfl

/-- Multiplying the first-order vector field by `J` gives `∇H`: `J f(u) = ∇H(u)`. -/
theorem noncanonicalJ_mulVec_phaseField (σ : ℝ) (V' : ℝ → ℝ) (u : Fin 4 → ℝ) :
    noncanonicalJ σ *ᵥ phaseField σ V' u = gradPhaseHamiltonian σ V' u := by
  ext i; fin_cases i <;>
    simp [noncanonicalJ_def, phaseField_def, gradPhaseHamiltonian_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four]; ring

/-- `phaseField σ V'` is the Hamiltonian vector field of `phaseHamiltonian σ V`. -/
theorem hamiltonianVectorField_phaseHamiltonian {σ : ℝ} {V V' : ℝ → ℝ} {u : Fin 4 → ℝ}
    (hV : HasDerivAt V (V' (u 0)) (u 0)) :
    (noncanonicalSymplecticForm σ).hamiltonianVectorField (phaseHamiltonian σ V) u =
      phaseField σ V' u := by
  symm; rw [SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v; rw [noncanonicalSymplecticForm_apply, noncanonicalJ_mulVec_phaseField,
    fderiv_phaseHamiltonian hV]

/-- Conservation of `phaseHamiltonian` along integral curves of `phaseField`. -/
theorem phaseHamiltonian_eq_of_hasDerivWithinAt_phaseField {σ : ℝ} {V V' : ℝ → ℝ}
    {γ : ℝ → Fin 4 → ℝ} {s : Set ℝ} (hs : IsPreconnected s) (hV : ∀ y, HasDerivAt V (V' y) y)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (phaseField σ V' (γ t)) s t) {t₀ t : ℝ} (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) : phaseHamiltonian σ V (γ t) = phaseHamiltonian σ V (γ t₀) :=
  (noncanonicalSymplecticForm σ).apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
    (H := phaseHamiltonian σ V) hs
    (fun r hr ↦ by rw [hamiltonianVectorField_phaseHamiltonian (hV (γ r 0))]; exact hγ r hr)
    (fun r _ ↦ differentiableAt_phaseHamiltonian (hV (γ r 0))) ht₀ ht

end PrimaryFourthOrderODE

/-! ### 2. Canonical Symplectomorphism, Euler–Lagrange, and Poincaré–Cartan Conservation -/

section CanonicalSymplecticAndEnsemble

/-- Canonical coordinate transformation matrix `T` from equation `(E.1)`. -/
noncomputable def symplecticTransformMatrix (σ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 0, 1, 0; 0, σ, 0, 1; 0, 1, 0, 0]

theorem symplecticTransformMatrix_def (σ : ℝ) :
    symplecticTransformMatrix σ = !![1, 0, 0, 0; 0, 0, 1, 0; 0, σ, 0, 1; 0, 1, 0, 0] := by rfl

/-- Canonical symplectic matrix `J_C`. -/
noncomputable def canonicalJ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]

theorem canonicalJ_def :
    canonicalJ = !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] := by rfl

/-- Matrix identity `Tᵀ J_C T = J`. -/
theorem symplecticTransformMatrix_transpose_mul_canonicalJ_mul (σ : ℝ) :
    (symplecticTransformMatrix σ)ᵀ * canonicalJ * symplecticTransformMatrix σ =
      noncanonicalJ σ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [symplecticTransformMatrix_def, canonicalJ_def, noncanonicalJ_def,
      Matrix.mul_apply, Fin.sum_univ_four]

private noncomputable def clm2 (a b : ℝ) : StrongDual ℝ (Fin 2 → ℝ) :=
  a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
    b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1

private lemma clm2_apply (a b : ℝ) (v : Fin 2 → ℝ) : clm2 a b v = a * v 0 + b * v 1 := by
  simp [clm2]

private lemma dual_eval_pair (p : StrongDual ℝ (Fin 2 → ℝ)) (a b : ℝ) :
    p ![a, b] = a * p (Pi.single 0 1) + b * p (Pi.single 1 1) := by
  have h : (![a, b] : Fin 2 → ℝ) = a • Pi.single 0 1 + b • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Canonical Darboux map `u ↦ (q, p)` into `(Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)`. -/
noncomputable def canonicalTransform (σ : ℝ) :
    (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) where
  toFun u := (![u 0, u 2], clm2 (u 3 + σ * u 1) (u 1))
  invFun z := ![z.1 0, z.2 (Pi.single 1 1), z.1 1, z.2 (Pi.single 0 1) - σ * z.2 (Pi.single 1 1)]
  map_add' u v := by
    ext i; · fin_cases i <;> simp
    · simp only [clm2_apply, Prod.snd_add, add_apply, Pi.add_apply]; ring
  map_smul' c u := by
    ext i; · fin_cases i <;> simp
    · simp [clm2_apply]; ring
  left_inv u := by ext i; fin_cases i <;> simp [clm2_apply]
  right_inv z := by
    refine Prod.ext (by ext i; fin_cases i <;> simp) ?_
    ext v; rw [show v = v 0 • Pi.single (0 : Fin 2) 1 + v 1 • Pi.single (1 : Fin 2) 1 by
      ext i; fin_cases i <;> simp]; simp [clm2_apply]; ring

@[simp] theorem canonicalTransform_apply_fst_zero (σ : ℝ) (u : Fin 4 → ℝ) :
    (canonicalTransform σ u).1 0 = u 0 := by rfl
@[simp] theorem canonicalTransform_apply_fst_one (σ : ℝ) (u : Fin 4 → ℝ) :
    (canonicalTransform σ u).1 1 = u 2 := by rfl
@[simp] theorem canonicalTransform_apply_snd_apply (σ : ℝ) (u : Fin 4 → ℝ) (v : Fin 2 → ℝ) :
    (canonicalTransform σ u).2 v = (u 3 + σ * u 1) * v 0 + u 1 * v 1 := by
  change clm2 (u 3 + σ * u 1) (u 1) v = _; rw [clm2_apply]
@[simp] theorem canonicalTransform_symm_apply (σ : ℝ)
    (z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) : (canonicalTransform σ).symm z =
    ![z.1 0, z.2 (Pi.single 1 1), z.1 1, z.2 (Pi.single 0 1) - σ * z.2 (Pi.single 1 1)] := by rfl

/-- `canonicalTransform σ` is a symplectomorphism to `strongDualCotangentSymplecticForm`. -/
theorem isSymplectomorphism_canonicalTransform (σ : ℝ) :
    SymplecticForm.IsSymplectomorphism (noncanonicalSymplecticForm σ)
      strongDualCotangentSymplecticForm (canonicalTransform σ) := by
  rw [SymplecticForm.isSymplectomorphism_iff]; intro u v
  simp [strongDualCotangentSymplecticForm_apply, noncanonicalSymplecticForm_apply,
    noncanonicalJ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

/-- Hamiltonian in canonical coordinates `H(q, p) = p₁ p₂ - (σ/2) p₂² - (1/2) q₂² + V(q₁)`. -/
noncomputable def canonicalHamiltonian (σ : ℝ) (V : ℝ → ℝ)
    (z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) : ℝ :=
  z.2 (Pi.single 0 1) * z.2 (Pi.single 1 1) -
    (1 / 2 : ℝ) * σ * z.2 (Pi.single 1 1) ^ 2 - (1 / 2 : ℝ) * z.1 1 ^ 2 + V (z.1 0)

theorem canonicalHamiltonian_def (σ : ℝ) (V : ℝ → ℝ)
    (z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) :
    canonicalHamiltonian σ V z = z.2 (Pi.single 0 1) * z.2 (Pi.single 1 1) -
      (1 / 2 : ℝ) * σ * z.2 (Pi.single 1 1) ^ 2 - (1 / 2 : ℝ) * z.1 1 ^ 2 + V (z.1 0) := by rfl

@[simp] theorem canonicalHamiltonian_canonicalTransform (σ : ℝ) (V : ℝ → ℝ) (u : Fin 4 → ℝ) :
    canonicalHamiltonian σ V (canonicalTransform σ u) = phaseHamiltonian σ V u := by
  simp [canonicalHamiltonian_def, phaseHamiltonian_def]; ring

private lemma hasFDerivAt_canonicalHamiltonian_aux {σ : ℝ} {V V' : ℝ → ℝ}
    {z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)} (hV : HasDerivAt V (V' (z.1 0)) (z.1 0)) :
    HasFDerivAt (canonicalHamiltonian σ V)
      ((V' (z.1 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
          z.1 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).coprod
        (z.2 (Pi.single 1 1) • ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1) +
          (z.2 (Pi.single 0 1) - σ * z.2 (Pi.single 1 1)) •
            ContinuousLinearMap.apply ℝ ℝ (Pi.single 1 1))) z := by
  let fq := ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (StrongDual ℝ (Fin 2 → ℝ))
  let fp := ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (StrongDual ℝ (Fin 2 → ℝ))
  let pr := fun i : Fin 2 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  let q0 := ((pr 0).comp fq).hasFDerivAt (x := z)
  let q1 := ((pr 1).comp fq).hasFDerivAt (x := z)
  let p0 := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1)).comp fp).hasFDerivAt (x := z)
  let p1 := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single 1 1)).comp fp).hasFDerivAt (x := z)
  convert (((p0.mul p1).sub ((p1.pow 2).const_mul ((1 / 2 : ℝ) * σ))).sub
    ((q1.pow 2).const_mul (1 / 2 : ℝ))).add (hV.comp_hasFDerivAt z q0) using 1
  · funext w; exact (canonicalHamiltonian_def σ V w).symm
  · refine ContinuousLinearMap.ext fun δ ↦ ?_
    simp only [ContinuousLinearMap.coprod_apply, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, fq, fp, pr]; ring

theorem differentiableAt_canonicalHamiltonian {σ : ℝ} {V V' : ℝ → ℝ}
    {z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)} (hV : HasDerivAt V (V' (z.1 0)) (z.1 0)) :
    DifferentiableAt ℝ (canonicalHamiltonian σ V) z :=
  (hasFDerivAt_canonicalHamiltonian_aux hV).differentiableAt

/-- Transformed Hamilton's equations `(E.2)` in canonical coordinates. -/
theorem hamiltonianVectorField_canonicalHamiltonian {σ : ℝ} {V V' : ℝ → ℝ}
    {z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)} (hV : HasDerivAt V (V' (z.1 0)) (z.1 0)) :
    strongDualCotangentSymplecticForm.hamiltonianVectorField (canonicalHamiltonian σ V) z =
      (![z.2 (Pi.single 1 1), z.2 (Pi.single 0 1) - σ * z.2 (Pi.single 1 1)],
        (-V' (z.1 0)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          z.1 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) := by
  symm; rw [SymplecticForm.eq_hamiltonianVectorField_iff,
    (hasFDerivAt_canonicalHamiltonian_aux hV).fderiv]
  intro δ; simp only [strongDualCotangentSymplecticForm_apply, ContinuousLinearMap.coprod_apply,
    sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    ContinuousLinearMap.apply_apply, dual_eval_pair δ.2]; ring

/-- Two-DOF Lagrangian `(σ/2) v₁² + v₁ v₂ + (1/2) q₂² - V(q₁)`. -/
noncomputable def canonicalLagrangian2DOF (σ : ℝ) (V : ℝ → ℝ)
    (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (σ / 2 : ℝ) * p.2 0 ^ 2 + p.2 0 * p.2 1 + (1 / 2 : ℝ) * p.1 1 ^ 2 - V (p.1 0)

theorem canonicalLagrangian2DOF_def (σ : ℝ) (V : ℝ → ℝ) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    canonicalLagrangian2DOF σ V p =
      (σ / 2 : ℝ) * p.2 0 ^ 2 + p.2 0 * p.2 1 + (1 / 2 : ℝ) * p.1 1 ^ 2 - V (p.1 0) := by rfl

/-- Velocity inverse map `(q, p) ↦ (p₂, p₁ - σ p₂)` for `canonicalLagrangian2DOF`. -/
noncomputable def canonicalVelOfQP (σ : ℝ) (z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) :
    Fin 2 → ℝ :=
  ![z.2 (Pi.single 1 1), z.2 (Pi.single 0 1) - σ * z.2 (Pi.single 1 1)]

theorem canonicalVelOfQP_def (σ : ℝ) (z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) :
    canonicalVelOfQP σ z =
      ![z.2 (Pi.single 1 1), z.2 (Pi.single 0 1) - σ * z.2 (Pi.single 1 1)] := by rfl

private lemma hasFDerivAt_canonicalLagrangian2DOF_vel (σ : ℝ) (V : ℝ → ℝ) (q v : Fin 2 → ℝ) :
    HasFDerivAt (fun w : Fin 2 → ℝ ↦ canonicalLagrangian2DOF σ V (q, w))
      (clm2 (v 1 + σ * v 0) (v 0)) v := by
  let p := fun i : Fin 2 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  convert (((((p 0).hasFDerivAt (x := v)).pow 2).const_mul (σ / 2 : ℝ)).add
    (((p 0).hasFDerivAt (x := v)).mul ((p 1).hasFDerivAt (x := v)))).add_const
    ((1 / 2 : ℝ) * q 1 ^ 2) |>.sub_const (V (q 0)) using 1
  · funext w; simp [p, canonicalLagrangian2DOF_def]
  · ext δ; simp [p, clm2_apply]; ring

/-- On `(q, v) = ((u₁, u₃), (u₂, u₄))`, the Legendre map equals `canonicalTransform σ u`. -/
theorem linearLegendreMap_canonicalLagrangian2DOF (σ : ℝ) (V : ℝ → ℝ) (u : Fin 4 → ℝ) :
    linearLegendreMap (canonicalLagrangian2DOF σ V) (![u 0, u 2], ![u 1, u 3]) =
      canonicalTransform σ u := by
  refine Prod.ext (linearLegendreMap_fst _ _) ?_
  rw [linearLegendreMap_snd, (hasFDerivAt_canonicalLagrangian2DOF_vel σ V _ _).fderiv]
  ext v; simp [canonicalTransform_apply_snd_apply, clm2_apply]

/-- The Legendre Hamiltonian of `canonicalLagrangian2DOF` equals `canonicalHamiltonian σ V`. -/
theorem legendreHamiltonian_canonicalLagrangian2DOF (σ : ℝ) (V : ℝ → ℝ)
    (z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) :
    legendreHamiltonian (canonicalLagrangian2DOF σ V) (canonicalVelOfQP σ) z =
      canonicalHamiltonian σ V z := by
  rw [legendreHamiltonian_apply, canonicalLagrangian2DOF_def, canonicalHamiltonian_def,
    canonicalVelOfQP_def, dual_eval_pair z.2]; simp; ring

/-- Energy conservation via `TauCeti.energy_eq_of_eulerLagrange`. -/
theorem fourthOrderHamiltonian_eq_of_energy_eq_eulerLagrange {σ : ℝ} {V V' : ℝ → ℝ}
    {u : ℝ → ℝ} (hu : ∀ x, ContDiffAt ℝ 4 u x) (hV : ∀ y, HasDerivAt V (V' y) y)
    (hres : ∀ x, fourthOrderResidual σ V' u x = 0) (x₀ x : ℝ) :
    fourthOrderHamiltonian σ V u x = fourthOrderHamiltonian σ V u x₀ := by
  let p := fun i : Fin 2 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  let q : ℝ → Fin 2 → ℝ := fun t ↦ ![u t, iteratedDeriv 2 u t]
  let v : ℝ → Fin 2 → ℝ := fun t ↦ ![deriv u t, iteratedDeriv 3 u t]
  have hd1 : ∀ t, HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := fun t ↦ by
    simpa [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_of_lt (k := 1) (n := 4) (hu t) (by omega)
  have hd3 : ∀ t, HasDerivAt (iteratedDeriv 3 u) (iteratedDeriv 4 u t) t := fun t ↦
    hasDerivAt_iteratedDeriv_of_lt (k := 3) (n := 4) (hu t) (by omega)
  have hq : ∀ t, HasDerivAt q (v t) t := fun t ↦ (hasDerivAt_pi).2 fun i ↦ by
    fin_cases i
    · simpa [q, v, iteratedDeriv_zero, iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv_of_lt (k := 0) (n := 4) (hu t) (by omega)
    · simpa [q, v] using hasDerivAt_iteratedDeriv_of_lt (k := 2) (n := 4) (hu t) (by omega)
  have hv : ∀ t, DifferentiableAt ℝ v t := fun t ↦ (differentiableAt_pi).2 fun i ↦ by
    fin_cases i; exacts [(hd1 t).differentiableAt, (hd3 t).differentiableAt]
  have hfv : ∀ t, fderiv ℝ (fun w ↦ canonicalLagrangian2DOF σ V (q t, w)) (v t) =
      clm2 (iteratedDeriv 3 u t + σ * deriv u t) (deriv u t) := fun t ↦ by
    simpa [v] using (hasFDerivAt_canonicalLagrangian2DOF_vel σ V (q t) (v t)).fderiv
  have hfq : ∀ t, fderiv ℝ (fun y ↦ canonicalLagrangian2DOF σ V (y, v t)) (q t) =
      clm2 (-V' (u t)) (iteratedDeriv 2 u t) := fun t ↦ HasFDerivAt.fderiv (by
    convert ((((p 1).hasFDerivAt (x := q t)).pow 2).const_mul (1 / 2 : ℝ)).add_const
      ((σ / 2 : ℝ) * v t 0 ^ 2 + v t 0 * v t 1) |>.sub
      ((hV (u t)).comp_hasFDerivAt (q t) ((p 0).hasFDerivAt (x := q t))) using 1
    · funext y; simp [p, canonicalLagrangian2DOF_def]; ring
    · ext δ; simp [p, clm2_apply, q]; ring)
  have hEL : ∀ t, HasDerivAt (fun s ↦ fderiv ℝ (fun w ↦ canonicalLagrangian2DOF σ V (q s, w))
      (v s)) (fderiv ℝ (fun y ↦ canonicalLagrangian2DOF σ V (y, v t)) (q t)) t := fun t ↦ by
    rw [show (fun s ↦ fderiv ℝ (fun w ↦ canonicalLagrangian2DOF σ V (q s, w)) (v s)) =
      fun s ↦ (iteratedDeriv 3 u s + σ * deriv u s) • p 0 + deriv u s • p 1 from
      funext fun s ↦ (by rw [hfv s, clm2])]
    refine (((hd3 t).add ((hd1 t).const_mul σ)).smul_const (p 0) |>.add
      ((hd1 t).smul_const (p 1))).congr_deriv ?_
    rw [hfq t, clm2]; have ht := hres t; rw [fourthOrderResidual_def] at ht
    congr 1; congr 1; linarith
  have hL : ∀ t, DifferentiableAt ℝ (canonicalLagrangian2DOF σ V) (q t, v t) := fun t ↦ by
    let pf := ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)
    let ps := ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)
    exact (show HasFDerivAt (canonicalLagrangian2DOF σ V) _ (q t, v t) from by
      convert ((((((p 0).comp ps).hasFDerivAt (x := (q t, v t))).pow 2).const_mul
        (σ / 2 : ℝ)).add ((((p 0).comp ps).hasFDerivAt (x := (q t, v t))).mul
        (((p 1).comp ps).hasFDerivAt (x := (q t, v t))))).add
        (((((p 1).comp pf).hasFDerivAt (x := (q t, v t))).pow 2).const_mul (1 / 2 : ℝ)) |>.sub
        ((hV (u t)).comp_hasFDerivAt (q t, v t) (((p 0).comp pf).hasFDerivAt (x := (q t, v t))))
        using 1
      funext y; exact (canonicalLagrangian2DOF_def σ V y).symm).differentiableAt
  have he := energy_eq_of_eulerLagrange hq hEL hL hv x x₀
  have evalE : ∀ t, fderiv ℝ (fun w ↦ canonicalLagrangian2DOF σ V (q t, w)) (v t) (v t) -
      canonicalLagrangian2DOF σ V (q t, v t) = fourthOrderHamiltonian σ V u t := fun t ↦ by
    rw [hfv t, clm2_apply, canonicalLagrangian2DOF_def, fourthOrderHamiltonian_def]
    simp only [q, v, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rwa [evalE x, evalE x₀] at he

/-- Ensemble action density `A(x, s) = u_{xxx} u_s + u_x u_{xxs} + σ u_x u_s` from `(3.3)`. -/
noncomputable def ensembleAction (σ : ℝ) (u : ℝ → ℝ → ℝ) (x s : ℝ) : ℝ :=
  iteratedDeriv 3 (fun x' ↦ u x' s) x * deriv (fun s' ↦ u x s') s +
    deriv (fun x' ↦ u x' s) x * deriv (fun s' ↦ iteratedDeriv 2 (fun x' ↦ u x' s') x) s +
    σ * deriv (fun x' ↦ u x' s) x * deriv (fun s' ↦ u x s') s

theorem ensembleAction_def (σ : ℝ) (u : ℝ → ℝ → ℝ) (x s : ℝ) :
    ensembleAction σ u x s =
      iteratedDeriv 3 (fun x' ↦ u x' s) x * deriv (fun s' ↦ u x s') s +
        deriv (fun x' ↦ u x' s) x * deriv (fun s' ↦ iteratedDeriv 2 (fun x' ↦ u x' s') x) s +
        σ * deriv (fun x' ↦ u x' s) x * deriv (fun s' ↦ u x s') s := by rfl

/-- Canonical one-form pairing `p · q_s = A(x, s)` (`Appendix E`). -/
theorem ensembleAction_eq_canonicalPairing (σ : ℝ) (u : ℝ → ℝ → ℝ) (x s : ℝ) :
    ensembleAction σ u x s = (canonicalTransform σ (phaseCurve (fun x' ↦ u x' s) x)).2
      ![deriv (fun s' ↦ u x s') s, deriv (fun s' ↦ iteratedDeriv 2 (fun x' ↦ u x' s') x) s] := by
  simp only [ensembleAction_def, canonicalTransform_apply_snd_apply, phaseCurve_three,
    phaseCurve_one, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma ensemble_lagrangian_fun_eq (σ : ℝ) (V : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x : ℝ) :
    (fun s' ↦ fourthOrderLagrangian σ V (fun x' ↦ u x' s') x) =
      fun s' ↦ partialFst (Function.uncurry u) (x, s') *
        partialFst^[3] (Function.uncurry u) (x, s') +
        (1 / 2 : ℝ) * (partialFst^[2] (Function.uncurry u)) (x, s') ^ 2 +
        (1 / 2 : ℝ) * σ * partialFst (Function.uncurry u) (x, s') ^ 2 -
        V (Function.uncurry u (x, s')) := by
  funext s'
  have e1 := partialFst_iterate_uncurry u 1 x s'
  simp only [Function.iterate_one, iteratedDeriv_one] at e1
  simp only [fourthOrderLagrangian_def, e1, partialFst_iterate_uncurry]; rfl

private lemma ensemble_action_fun_eq (σ : ℝ) (u : ℝ → ℝ → ℝ) (x s : ℝ) :
    ensembleAction σ u x s =
      partialFst^[3] (Function.uncurry u) (x, s) * partialSnd (Function.uncurry u) (x, s) +
        partialFst (Function.uncurry u) (x, s) *
          partialSnd (partialFst^[2] (Function.uncurry u)) (x, s) +
        σ * partialFst (Function.uncurry u) (x, s) * partialSnd (Function.uncurry u) (x, s) := by
  have e1 := partialFst_iterate_uncurry u 1 x s
  simp only [Function.iterate_one, iteratedDeriv_one] at e1
  have e2s : partialSnd (partialFst^[2] (Function.uncurry u)) (x, s) =
      deriv (fun s' ↦ iteratedDeriv 2 (fun t ↦ u t s') x) s := by
    rw [partialSnd_def]; congr 1; funext s'; exact partialFst_iterate_uncurry u 2 x s'
  simp only [ensembleAction_def, e1, partialFst_iterate_uncurry, e2s]; rfl

private lemma contDiffOn_fst_jets4 {Ω : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 4 F Ω) :
    ContDiffOn ℝ 3 (partialFst F) Ω ∧ ContDiffOn ℝ 2 (partialFst^[2] F) Ω ∧
      ContDiffOn ℝ 1 (partialFst^[3] F) Ω ∧ ContDiffOn ℝ 3 (partialSnd F) Ω ∧
      ContDiffOn ℝ 1 (partialSnd (partialFst^[2] F)) Ω :=
  ⟨contDiffOn_partialFst_iterate (n := 3) (m := 4) 1 hΩ hF (by norm_num),
    contDiffOn_partialFst_iterate (n := 2) (m := 4) 2 hΩ hF (by norm_num),
    contDiffOn_partialFst_iterate (n := 1) (m := 4) 3 hΩ hF (by norm_num),
    contDiffOn_partialSnd hF hΩ,
    contDiffOn_partialSnd (contDiffOn_partialFst_iterate (n := 2) (m := 4) 2 hΩ hF (by norm_num))
      hΩ⟩

private lemma ensemble_lagrangian_hasDerivAt {σ : ℝ} {V V' : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 4 (Function.uncurry u) Ω)
    {x s : ℝ} (hxs : (x, s) ∈ Ω) (hV : HasDerivAt V (V' (u x s)) (u x s)) :
    HasDerivAt (fun s' ↦ fourthOrderLagrangian σ V (fun x' ↦ u x' s') x)
      (partialSnd (partialFst (Function.uncurry u)) (x, s) *
          partialFst^[3] (Function.uncurry u) (x, s) +
        partialFst (Function.uncurry u) (x, s) *
          partialSnd (partialFst^[3] (Function.uncurry u)) (x, s) +
        partialFst^[2] (Function.uncurry u) (x, s) *
          partialSnd (partialFst^[2] (Function.uncurry u)) (x, s) +
        σ * partialFst (Function.uncurry u) (x, s) *
          partialSnd (partialFst (Function.uncurry u)) (x, s) -
        V' (u x s) * partialSnd (Function.uncurry u) (x, s)) s := by
  obtain ⟨hux, huxx, huxxx, _, _⟩ := contDiffOn_fst_jets4 hΩ hu
  have hd1 := (contDiffOn_differentiableAt_snd hux hΩ (by norm_num) hxs).hasDerivAt
  have hd2 := (contDiffOn_differentiableAt_snd huxx hΩ (by norm_num) hxs).hasDerivAt
  have hd3 := (contDiffOn_differentiableAt_snd huxxx hΩ le_rfl hxs).hasDerivAt
  have hd0 := (contDiffOn_differentiableAt_snd (hu.of_le (m := 2) (by norm_num)) hΩ
    (by norm_num) hxs).hasDerivAt
  convert (((hd1.mul hd3).add ((hd2.pow 2).const_mul (1 / 2 : ℝ))).add
    ((hd1.pow 2).const_mul ((1 / 2 : ℝ) * σ))).sub (hV.comp s hd0) using 1
  · funext s'; exact congrFun (ensemble_lagrangian_fun_eq σ V u x) s'
  · dsimp only; simp only [partialSnd_def]; ring

/-- Ensemble conservation law `(1.18)` / `(3.3)`:
`∂_s L + u_s * (u_{xxxx} + σ u_{xx} + V'(u)) = ∂_x A`. -/
theorem ensembleConservationLaw {σ : ℝ} {V V' : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 4 (Function.uncurry u) Ω)
    {x s : ℝ} (hxs : (x, s) ∈ Ω) (hV : HasDerivAt V (V' (u x s)) (u x s)) :
    deriv (fun s' ↦ fourthOrderLagrangian σ V (fun x' ↦ u x' s') x) s +
      deriv (fun s' ↦ u x s') s * fourthOrderResidual σ V' (fun x' ↦ u x' s) x =
      deriv (fun x' ↦ ensembleAction σ u x' s) x := by
  let F := Function.uncurry u
  obtain ⟨hux, huxx, huxxx, hus, huxxs⟩ := contDiffOn_fst_jets4 hΩ hu
  have hA_deriv : HasDerivAt (fun x' ↦ ensembleAction σ u x' s)
      (partialFst (partialFst^[3] F) (x, s) * partialSnd F (x, s) +
        partialFst^[3] F (x, s) * partialFst (partialSnd F) (x, s) +
        partialFst (partialFst F) (x, s) * partialSnd (partialFst^[2] F) (x, s) +
        partialFst F (x, s) * partialFst (partialSnd (partialFst^[2] F)) (x, s) +
        σ * partialFst (partialFst F) (x, s) * partialSnd F (x, s) +
        σ * partialFst F (x, s) * partialFst (partialSnd F) (x, s)) x := by
    rw [show (fun x' ↦ ensembleAction σ u x' s) = fun x' ↦ partialFst^[3] F (x', s) *
      partialSnd F (x', s) + partialFst F (x', s) * partialSnd (partialFst^[2] F) (x', s) +
      σ * partialFst F (x', s) * partialSnd F (x', s) from
      funext fun x' ↦ ensemble_action_fun_eq σ u x' s]
    have hd3 := (contDiffOn_differentiableAt_fst huxxx hΩ le_rfl hxs).hasDerivAt
    have hds := (contDiffOn_differentiableAt_fst hus hΩ (by norm_num) hxs).hasDerivAt
    have hd1 := (contDiffOn_differentiableAt_fst hux hΩ (by norm_num) hxs).hasDerivAt
    have hdx2s := (contDiffOn_differentiableAt_fst huxxs hΩ le_rfl hxs).hasDerivAt
    convert ((hd3.mul hds).add (hd1.mul hdx2s)).add ((hd1.const_mul σ).mul hds) using 1
    dsimp only; simp only [partialFst_def]; ring
  have hs1 := (partialFst_partialSnd_eq_partialSnd_partialFst hΩ (hu.of_le (by norm_num)) hxs).symm
  have hs2 : partialSnd (partialFst^[3] F) (x, s) =
      partialFst (partialSnd (partialFst^[2] F)) (x, s) :=
    (partialFst_partialSnd_eq_partialSnd_partialFst hΩ huxx hxs).symm
  have hres : fourthOrderResidual σ V' (fun x' ↦ u x' s) x =
      partialFst (partialFst^[3] F) (x, s) + σ * partialFst (partialFst F) (x, s) +
        V' (u x s) := by
    rw [fourthOrderResidual_def, ← partialFst_iterate_uncurry u 4 x s,
      ← partialFst_iterate_uncurry u 2 x s]; rfl
  rw [(ensemble_lagrangian_hasDerivAt hΩ hu hxs hV).deriv, hA_deriv.deriv, hres, hs1, hs2,
    show partialFst (partialFst F) (x, s) = partialFst^[2] F (x, s) from rfl]
  change _ + partialSnd F (x, s) * _ = _; ring

/-- Poincaré–Cartan integral conservation `(3.4)` / `(E.3)`. -/
theorem hasDerivAt_integral_ensembleAction_eq_zero {σ : ℝ} {V V' : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) {x : ℝ} (hx : x ∈ I)
    (hu : ContDiffOn ℝ 4 (Function.uncurry u) (I ×ˢ Set.univ))
    (hV : ∀ y, HasDerivAt V (V' y) y) (hper : ∀ x' ∈ I, Function.Periodic (u x') (2 * Real.pi))
    (hres : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      fourthOrderResidual σ V' (fun x' ↦ u x' s) x = 0) :
    HasDerivAt (fun x' ↦ ∫ s in (0 : ℝ)..(2 * Real.pi), ensembleAction σ u x' s) 0 x := by
  let Ω := I ×ˢ (Set.univ : Set ℝ); have hΩ : IsOpen Ω := hI.prod isOpen_univ
  let F := Function.uncurry u
  obtain ⟨hux, _, huxxx, hus, huxxs⟩ := contDiffOn_fst_jets4 hΩ hu
  let G : ℝ × ℝ → ℝ := fun p ↦ partialFst^[3] F p * partialSnd F p +
    partialFst F p * partialSnd (partialFst^[2] F) p + σ * partialFst F p * partialSnd F p
  have hG : ContDiffOn ℝ 1 G Ω := ((huxxx.mul (hus.of_le (by norm_num))).add
    ((hux.of_le (by norm_num)).mul huxxs)).add
    ((contDiffOn_const.mul (hux.of_le (by norm_num))).mul (hus.of_le (by norm_num)))
  have hGA : ∀ p, G p = ensembleAction σ u p.1 p.2 := fun p ↦
    (ensemble_action_fun_eq σ u p.1 p.2).symm
  obtain ⟨_, hderiv⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hΩ hG
    (fun p hp ↦ ⟨by simpa using hp.1 ▸ hx, Set.mem_univ _⟩)
  rw [show (fun x' ↦ ∫ s in (0 : ℝ)..(2 * Real.pi), G (x', s)) = fun x' ↦
    ∫ s in (0 : ℝ)..(2 * Real.pi), ensembleAction σ u x' s from
    funext fun x' ↦ intervalIntegral.integral_congr fun s _ ↦ hGA (x', s)] at hderiv
  let Ls : ℝ → ℝ := fun s ↦ fourthOrderLagrangian σ V (fun x' ↦ u x' s) x
  have hLs_per : Function.Periodic Ls (2 * Real.pi) := fun s ↦ by
    have hev : (fun x' ↦ u x' (s + 2 * Real.pi)) =ᶠ[𝓝 x] fun x' ↦ u x' s := by
      filter_upwards [hI.mem_nhds hx] with x' hx'; exact hper x' hx' s
    simp only [Ls, fourthOrderLagrangian_def, hper x hx s, hev.deriv_eq,
      hev.iteratedDeriv_eq 2, hev.iteratedDeriv_eq 3]
  have hLs_eq : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      fderiv ℝ G (x, s) (1, 0) = deriv Ls s := fun s hs ↦ by
    have hxs : (x, s) ∈ Ω := ⟨hx, Set.mem_univ _⟩
    rw [← contDiffOn_partialFst_eq_fderiv hG hΩ le_rfl hxs, partialFst_def,
      show (fun x' ↦ G (x', s)) = fun x' ↦ ensembleAction σ u x' s from
        funext fun x' ↦ hGA (x', s),
      ← ensembleConservationLaw hΩ hu hxs (hV (u x s)), hres s hs, mul_zero, add_zero]
  have hcont : ContinuousOn (deriv Ls) (Icc (0 : ℝ) (2 * Real.pi)) :=
    (((hG.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ ↦ ⟨hx, Set.mem_univ _⟩)).clm_apply continuousOn_const).congr
      fun s hs ↦ (hLs_eq s hs).symm
  have hint0 : ∫ s in (0 : ℝ)..(2 * Real.pi), fderiv ℝ G (x, s) (1, 0) = 0 := by
    rw [intervalIntegral.integral_congr fun s hs ↦
      hLs_eq s (Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ▸ hs)]
    exact integral_deriv_periodic_eq_zero hLs_per (fun s _ ↦ (ensemble_lagrangian_hasDerivAt hΩ hu
      ⟨hx, Set.mem_univ _⟩ (hV (u x s))).differentiableAt)
      ((Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ▸ hcont).intervalIntegrable)
  rwa [hint0] at hderiv

end CanonicalSymplecticAndEnsemble

end Papers.arxiv_2602_05680
