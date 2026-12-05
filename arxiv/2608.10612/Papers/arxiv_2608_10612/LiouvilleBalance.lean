module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Liouville Equation and the Finite-N BBGKY Hierarchy

Formalization of Section 1.1.1 (Liouville equation `(1.4)`, phase-space marginals `(1.5)`, BBGKY
hierarchy `(1.6)`, Koopman/pushforward duality `(1.7)`, and Liouville generator `(1.8)`) of
*Morrey's Derivation of Hydrodynamics from Statistical Mechanics: A Modern Exposition*
(`arXiv:2608.10612`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.10612».fderiv_interactionEnergy_apply_single`: coordinate Fréchet derivative
  of `interactionEnergy` along `Pi.single j h` equals `-⟪pairForce K ε Φ' x j, h⟫_ℝ`.
* `Papers.«arxiv-2608.10612».integral_koopmanPullback_eq_integral_map`: Koopman/pushforward duality
  `(1.7)`.
* `Papers.«arxiv-2608.10612».hasDerivAt_comp_newtonFlow`,
  `Papers.«arxiv-2608.10612».hasDerivAt_koopmanPullback_of_newtonFlow`: Liouville generator `(1.8)`.
* `Papers.«arxiv-2608.10612».IsLiouvilleEquationSolution`,
  `Papers.«arxiv-2608.10612».liouville_const_along_newtonFlow`: Liouville PDE `(1.4)` and
  invariance along Newtonian trajectories.
* `Papers.«arxiv-2608.10612».joinPhase`, `Papers.«arxiv-2608.10612».appendParticle`,
  `Papers.«arxiv-2608.10612».piMarginal`, `Papers.«arxiv-2608.10612».IsSymmetricParticles`,
  `Papers.«arxiv-2608.10612».bbgky_pi_hierarchy`: phase-space marginals `(1.5)` and BBGKY
  hierarchy `(1.6)`.

## Source correspondence

* `main.tex` (`arXiv:2608.10612`):
  - `(1.4)`–`(1.8)` (lines 138–229): `fderiv_interactionEnergy_apply_single` through
    `bbgky_pi_hierarchy`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric Real Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

section

local instance instSigmaFiniteConfig3 (N : ℕ) :
    SigmaFinite (volume : Measure (Config3 N)) := inferInstance

local instance instSigmaFiniteSpace3 : SigmaFinite (volume : Measure Space3) := inferInstance

/-! ### 1. Microscopic Force Derivative, Koopman Duality, and Liouville Equation -/

private lemma hasFDerivAt_norm_ne_zero {y : Space3} (hy : y ≠ 0) :
    HasFDerivAt (fun v : Space3 ↦ ‖v‖) ((‖y‖⁻¹) • innerSL ℝ y) y := by
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hcomp := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).comp_hasFDerivAt y
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  refine (hcomp.congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦ (Real.sqrt_sq (norm_nonneg v)).symm)).congr_fderiv ?_
  ext w
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
    Real.sqrt_sq hpos.le]
  have hn : ‖y‖ ≠ 0 := hpos.ne'; field_simp [hn]

private lemma hasFDerivAt_pairPhi {N : ℕ} {ε : ℝ} {Φ Φ' : ℝ → ℝ}
    (hε : 0 < ε) (hΦ : ∀ r > 0, HasDerivAt Φ (Φ' r) r) {x : Config3 N} {a b : Fin N}
    (hab : x a ≠ x b) :
    HasFDerivAt (fun q : Config3 N ↦ Φ (‖q a - q b‖ / ε))
      ((Φ' (‖x a - x b‖ / ε) / (‖x a - x b‖ * ε)) • ((innerSL ℝ (x a - x b)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Space3) a -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Space3) b))) x := by
  let diffL : Config3 N →L[ℝ] Space3 :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Space3) a -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Space3) b
  have hne : x a - x b ≠ 0 := sub_ne_zero.mpr hab
  have hnorm : HasFDerivAt (fun q : Config3 N ↦ ‖q a - q b‖)
      (((‖x a - x b‖⁻¹) • innerSL ℝ (x a - x b)).comp diffL) x := by
    change HasFDerivAt ((fun v : Space3 ↦ ‖v‖) ∘ diffL) _ x
    exact (hasFDerivAt_norm_ne_zero hne).comp x diffL.hasFDerivAt
  have hdiv : HasFDerivAt (fun q : Config3 N ↦ ‖q a - q b‖ / ε)
      (ε⁻¹ • (((‖x a - x b‖⁻¹) • innerSL ℝ (x a - x b)).comp diffL)) x := by
    simpa only [div_eq_inv_mul, smul_eq_mul] using hnorm.const_mul ε⁻¹
  refine ((hΦ _ (div_pos (norm_pos_iff.mpr hne) hε)).comp_hasFDerivAt x hdiv).congr_fderiv ?_
  ext w; simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]; ring

/-- Fréchet derivative of `interactionEnergy K ε Φ` at any pairwise-distinct configuration `x`. -/
theorem hasFDerivAt_interactionEnergy {N : ℕ} {K ε : ℝ} {Φ Φ' : ℝ → ℝ}
    (hε : 0 < ε) (hΦ : ∀ r > 0, HasDerivAt Φ (Φ' r) r)
    {x : Config3 N} (hdist : ∀ a b : Fin N, a ≠ b → x a ≠ x b) :
    HasFDerivAt (interactionEnergy K ε Φ)
      (- ∑ j : Fin N, (innerSL ℝ (pairForce K ε Φ' x j)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Space3) j)) x := by
  have h0 : HasFDerivAt (fun q : Config3 N ↦ (K / 2) * ∑ a : Fin N,
      ∑ b ∈ Finset.univ.erase a, Φ (‖q a - q b‖ / ε)) ((K / 2) • ∑ a : Fin N,
      ∑ b ∈ Finset.univ.erase a, (Φ' (‖x a - x b‖ / ε) / (‖x a - x b‖ * ε)) •
        ((innerSL ℝ (x a - x b)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Space3) a -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Space3) b))) x :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
      HasFDerivAt.fun_sum (u := Finset.univ.erase a) fun b hb ↦
        hasFDerivAt_pairPhi hε hΦ (hdist a b (Finset.mem_erase.mp hb).1.symm)).const_mul (K / 2)
  refine (h0.congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ interactionEnergy_def K ε Φ q)).congr_fderiv ?_
  ext v
  simp only [neg_apply, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul, pairForce_def, real_inner_smul_left]
  let c (a b : Fin N) := Φ' (‖x a - x b‖ / ε) / (‖x a - x b‖ * ε)
  have her (g : Fin N → Fin N → ℝ) (hd : ∀ a, g a a = 0) (a : Fin N) :
      ∑ b ∈ Finset.univ.erase a, g a b = ∑ b, g a b := by
    have h := Finset.add_sum_erase Finset.univ (g a) (Finset.mem_univ a); rwa [hd a, zero_add] at h
  have hsplit : ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, c a b * ⟪x a - x b, v a - v b⟫_ℝ =
      2 * ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, c j k * ⟪x j - x k, v j⟫_ℝ := by
    simp_rw [inner_sub_right, mul_sub, Finset.sum_sub_distrib,
      her (fun a b ↦ c a b * ⟪x a - x b, v a⟫_ℝ) (fun a ↦ by simp),
      her (fun a b ↦ c a b * ⟪x a - x b, v b⟫_ℝ) (fun a ↦ by simp)]
    have hg2 : ∑ a : Fin N, ∑ b : Fin N, c a b * ⟪x a - x b, v b⟫_ℝ =
        - ∑ a : Fin N, ∑ b : Fin N, c a b * ⟪x a - x b, v a⟫_ℝ := by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp [c]; rw [norm_sub_rev (x a) (x b), ← neg_sub (x b) (x a), inner_neg_left]; ring
    rw [hg2, sub_neg_eq_add, ← two_mul]
  have h2 : -(∑ j : Fin N, -(K / ε) * ⟪∑ k ∈ Finset.univ.erase j,
      (Φ' (‖x j - x k‖ / ε) / ‖x j - x k‖) • (x j - x k), v j⟫_ℝ) =
      K * ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, c j k * ⟪x j - x k, v j⟫_ℝ := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_inner, neg_mul, neg_neg, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [real_inner_smul_left]; dsimp [c]; ring
  change (K / 2) * ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, c a b * ⟪x a - x b, v a - v b⟫_ℝ = _
  rw [hsplit, h2]; ring

/-- Coordinate derivative of `interactionEnergy K ε Φ` along `Pi.single j h` equals
`-⟪pairForce K ε Φ' x j, h⟫_ℝ`. -/
theorem fderiv_interactionEnergy_apply_single {N : ℕ} {K ε : ℝ} {Φ Φ' : ℝ → ℝ}
    (hε : 0 < ε) (hΦ : ∀ r > 0, HasDerivAt Φ (Φ' r) r)
    {x : Config3 N} (hdist : ∀ a b : Fin N, a ≠ b → x a ≠ x b) (j : Fin N) (h : Space3) :
    fderiv ℝ (interactionEnergy K ε Φ) x (Pi.single j h) = -⟪pairForce K ε Φ' x j, h⟫_ℝ := by
  rw [(hasFDerivAt_interactionEnergy hε hΦ hdist).fderiv]
  simp only [neg_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply]
  have hsingle (a : Fin N) : ⟪pairForce K ε Φ' x a, (Pi.single j h : Config3 N) a⟫_ℝ =
      if a = j then ⟪pairForce K ε Φ' x j, h⟫_ℝ else 0 := by
    by_cases ha : a = j <;> simp [ha]
  simp [hsingle]

/-- Koopman pullback / pushforward measure duality `(1.7)`. -/
theorem integral_koopmanPullback_eq_integral_map {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (T : ℝ → α → α) (τ : ℝ) (g : α → ℝ)
    (hT : AEMeasurable (T τ) μ) (hg : AEStronglyMeasurable g (μ.map (T τ))) :
    ∫ p, koopmanPullback T τ g p ∂μ = ∫ p, g p ∂(μ.map (T τ)) := by
  simp_rw [koopmanPullback_apply]; exact (MeasureTheory.integral_map hT hg).symm

private lemma fderiv_phase_split {N : ℕ} {g : Phase3 N → ℝ} {p : Phase3 N}
    (hg : DifferentiableAt ℝ g p) (a b : Config3 N) : fderiv ℝ g p (a, b) =
      ∑ j : Fin N, fderiv ℝ (fun q : Config3 N ↦ g (q, p.2)) p.1 (Pi.single j (a j)) +
      ∑ j : Fin N, fderiv ℝ (fun v : Config3 N ↦ g (p.1, v)) p.2 (Pi.single j (b j)) := by
  have hq := (HasFDerivAt.comp p.1 hg.hasFDerivAt
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)).fderiv
  have hv := (HasFDerivAt.comp p.2 hg.hasFDerivAt
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
  have h1 : ∑ j : Fin N, fderiv ℝ (fun q ↦ g (q, p.2)) p.1 (Pi.single j (a j)) =
      fderiv ℝ g p (a, 0) := by
    simp_rw [fun j ↦ (by rw [show (fun q ↦ g (q, p.2)) = g ∘ fun q ↦ (q, p.2) from rfl, hq]; rfl :
      fderiv ℝ (fun q ↦ g (q, p.2)) p.1 (Pi.single j (a j)) =
        fderiv ℝ g p (Pi.single j (a j), 0)), ← map_sum]
    exact congrArg (fderiv ℝ g p) (Prod.ext (by rw [Prod.fst_sum, Finset.univ_sum_single])
      (by rw [Prod.snd_sum, Finset.sum_const_zero]))
  have h2 : ∑ j : Fin N, fderiv ℝ (fun v ↦ g (p.1, v)) p.2 (Pi.single j (b j)) =
      fderiv ℝ g p (0, b) := by
    simp_rw [fun j ↦ (by rw [show (fun v ↦ g (p.1, v)) = g ∘ fun v ↦ (p.1, v) from rfl, hv]; rfl :
      fderiv ℝ (fun v ↦ g (p.1, v)) p.2 (Pi.single j (b j)) =
        fderiv ℝ g p (0, Pi.single j (b j))), ← map_sum]
    exact congrArg (fderiv ℝ g p) (Prod.ext (by rw [Prod.fst_sum, Finset.sum_const_zero])
      (by rw [Prod.snd_sum, Finset.univ_sum_single]))
  rw [h1, h2, ← map_add]; simp only [Prod.mk_add_mk, add_zero, zero_add]

/-- Time derivative of a differentiable observable along a Newtonian flow equals `liouvilleOp`
`(1.8)`. -/
theorem hasDerivAt_comp_newtonFlow {N : ℕ} {I : Set ℝ} {K ε : ℝ} {Φ' : ℝ → ℝ}
    {x u : ℝ → Config3 N} (hsol : IsNewtonFlowSolution I K ε Φ' x u)
    {t : ℝ} (ht : t ∈ I) {g : Phase3 N → ℝ} (hg : DifferentiableAt ℝ g (x t, u t)) :
    HasDerivAt (fun τ ↦ g (x τ, u τ)) (liouvilleOp K ε Φ' g (x t, u t)) t := by
  obtain ⟨_, hx, hu⟩ := (isNewtonFlowSolution_iff I K ε Φ' x u).mp hsol
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_pi.mpr (hx t ht)).prodMk (hasDerivAt_pi.mpr (hu t ht)))
  rw [fderiv_phase_split hg, ← liouvilleOp_def] at hcomp
  exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- Time derivative of `koopmanPullback T · g p` along a Newtonian flow equals
`liouvilleOp K ε Φ' g (T t p)` `(1.8)`. -/
theorem hasDerivAt_koopmanPullback_of_newtonFlow {N : ℕ} {I : Set ℝ} {K ε : ℝ} {Φ' : ℝ → ℝ}
    {T : ℝ → Phase3 N → Phase3 N}
    (hflow : ∀ p : Phase3 N,
      IsNewtonFlowSolution I K ε Φ' (fun τ ↦ (T τ p).1) (fun τ ↦ (T τ p).2))
    {t : ℝ} (ht : t ∈ I) {g : Phase3 N → ℝ} {p : Phase3 N}
    (hg : DifferentiableAt ℝ g (T t p)) :
    HasDerivAt (fun τ ↦ koopmanPullback T τ g p) (liouvilleOp K ε Φ' g (T t p)) t := by
  simp_rw [koopmanPullback_apply]; exact hasDerivAt_comp_newtonFlow (hflow p) ht hg

/-- Liouville PDE `(1.4)`: `∂_t π + ℒ(π t) = 0` on `I ×ˢ univ`. -/
def IsLiouvilleEquationSolution {N : ℕ} (I : Set ℝ) (K ε : ℝ) (Φ' : ℝ → ℝ)
    (pi : ℝ → Phase3 N → ℝ) : Prop :=
  (∀ t ∈ I, ∀ p : Phase3 N, DifferentiableAt ℝ (Function.uncurry pi) (t, p)) ∧
  (∀ t ∈ I, ∀ p : Phase3 N, deriv (fun τ ↦ pi τ p) t + liouvilleOp K ε Φ' (pi t) p = 0)

@[simp, grind =]
theorem isLiouvilleEquationSolution_iff {N : ℕ} (I : Set ℝ) (K ε : ℝ) (Φ' : ℝ → ℝ)
    (pi : ℝ → Phase3 N → ℝ) :
    IsLiouvilleEquationSolution I K ε Φ' pi ↔
      (∀ t ∈ I, ∀ p : Phase3 N, DifferentiableAt ℝ (Function.uncurry pi) (t, p)) ∧
      (∀ t ∈ I, ∀ p : Phase3 N,
        deriv (fun τ ↦ pi τ p) t + liouvilleOp K ε Φ' (pi t) p = 0) := Iff.rfl

/-- Any solution of Liouville's PDE `(1.4)` has zero time derivative along a Newtonian flow. -/
theorem liouville_const_along_newtonFlow {N : ℕ} {I : Set ℝ} {K ε : ℝ} {Φ' : ℝ → ℝ}
    {pi : ℝ → Phase3 N → ℝ} (hpi : IsLiouvilleEquationSolution I K ε Φ' pi)
    {x u : ℝ → Config3 N} (hsol : IsNewtonFlowSolution I K ε Φ' x u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun τ ↦ pi τ (x τ, u τ)) 0 t := by
  obtain ⟨hdiff, hpde⟩ := (isLiouvilleEquationSolution_iff I K ε Φ' pi).mp hpi
  obtain ⟨_, hx, hu⟩ := (isNewtonFlowSolution_iff I K ε Φ' x u).mp hsol
  have hd : DifferentiableAt ℝ (Function.uncurry pi) (t, (x t, u t)) := hdiff t ht (x t, u t)
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk
    ((hasDerivAt_pi.mpr (hx t ht)).prodMk (hasDerivAt_pi.mpr (hu t ht))))
  have ht_d : HasDerivAt (fun τ ↦ pi τ (x t, u t))
      (fderiv ℝ (Function.uncurry pi) (t, (x t, u t)) (1, 0)) t :=
    (HasFDerivAt.comp_hasDerivAt t hd.hasFDerivAt
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (x t, u t)))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hp_d : HasFDerivAt (pi t) ((fderiv ℝ (Function.uncurry pi) (t, (x t, u t))).comp
      (ContinuousLinearMap.inr ℝ ℝ (Phase3 N))) (x t, u t) :=
    hd.hasFDerivAt.comp (x t, u t) ((hasFDerivAt_const t (x t, u t)).prodMk (hasFDerivAt_id _))
  have hlin : fderiv ℝ (Function.uncurry pi) (t, (x t, u t))
      (1, (u t, fun i ↦ pairForce K ε Φ' (x t) i)) =
      deriv (fun τ ↦ pi τ (x t, u t)) t + liouvilleOp K ε Φ' (pi t) (x t, u t) := by
    have hsplit : (1, (u t, fun i ↦ pairForce K ε Φ' (x t) i)) =
        ((1 : ℝ), (0 : Phase3 N)) + (0, (u t, fun i ↦ pairForce K ε Φ' (x t) i)) := by
      ext <;> simp
    have h0 : fderiv ℝ (Function.uncurry pi) (t, (x t, u t))
        (0, (u t, fun i ↦ pairForce K ε Φ' (x t) i)) =
        fderiv ℝ (pi t) (x t, u t) (u t, fun i ↦ pairForce K ε Φ' (x t) i) := by
      rw [hp_d.fderiv]; rfl
    rw [hsplit, map_add, ht_d.deriv, h0,
      fderiv_phase_split hp_d.differentiableAt (u t) (fun i ↦ pairForce K ε Φ' (x t) i),
      ← liouvilleOp_def]
  rw [hlin, hpde t ht (x t, u t)] at hcomp; exact hcomp

/-! ### 2. Phase Marginals and BBGKY Hierarchy `(1.5)`–`(1.6)` -/

/-- Concatenate `l`-particle and `(N - l)`-particle phase-space states into `Phase3 N`. -/
def joinPhase {N l : ℕ} (hl : l ≤ N) (p : Phase3 l) (rest : Phase3 (N - l)) : Phase3 N :=
  (fun i ↦ if hi : i.1 < l then p.1 ⟨i.1, hi⟩ else rest.1 ⟨i.1 - l, by omega⟩,
   fun i ↦ if hi : i.1 < l then p.2 ⟨i.1, hi⟩ else rest.2 ⟨i.1 - l, by omega⟩)

theorem joinPhase_def {N l : ℕ} (hl : l ≤ N) (p : Phase3 l) (rest : Phase3 (N - l)) :
    joinPhase hl p rest =
      (fun i ↦ if hi : i.1 < l then p.1 ⟨i.1, hi⟩ else rest.1 ⟨i.1 - l, by omega⟩,
       fun i ↦ if hi : i.1 < l then p.2 ⟨i.1, hi⟩ else rest.2 ⟨i.1 - l, by omega⟩) := rfl

/-- Append one particle `(y, w) : Space3 × Space3` as particle `l` to an `l`-particle state. -/
def appendParticle {l : ℕ} (p : Phase3 l) (yw : Space3 × Space3) : Phase3 (l + 1) :=
  (fun i ↦ if hi : i.1 < l then p.1 ⟨i.1, hi⟩ else yw.1,
   fun i ↦ if hi : i.1 < l then p.2 ⟨i.1, hi⟩ else yw.2)

theorem appendParticle_def {l : ℕ} (p : Phase3 l) (yw : Space3 × Space3) :
    appendParticle p yw =
      (fun i ↦ if hi : i.1 < l then p.1 ⟨i.1, hi⟩ else yw.1,
       fun i ↦ if hi : i.1 < l then p.2 ⟨i.1, hi⟩ else yw.2) := rfl

/-- Marginal `l`-particle phase-space density `π_{Nl}` `(1.5)`. -/
def piMarginal {N l : ℕ} (hl : l ≤ N) (pi : Phase3 N → ℝ) (p : Phase3 l) : ℝ :=
  ∫ rest : Phase3 (N - l), pi (joinPhase hl p rest)

theorem piMarginal_def {N l : ℕ} (hl : l ≤ N) (pi : Phase3 N → ℝ) (p : Phase3 l) :
    piMarginal hl pi p = ∫ rest : Phase3 (N - l), pi (joinPhase hl p rest) := rfl

/-- Symmetry of an `N`-particle phase-space function under particle permutations. -/
def IsSymmetricParticles {N : ℕ} (pi : Phase3 N → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (p : Phase3 N), pi (p.1 ∘ σ, p.2 ∘ σ) = pi p

@[simp, grind =]
theorem isSymmetricParticles_iff {N : ℕ} (pi : Phase3 N → ℝ) :
    IsSymmetricParticles pi ↔
      ∀ (σ : Equiv.Perm (Fin N)) (p : Phase3 N), pi (p.1 ∘ σ, p.2 ∘ σ) = pi p := Iff.rfl

private def liftPermPrefix {N l : ℕ} (hl : l ≤ N) (τ : Equiv.Perm (Fin l)) :
    Equiv.Perm (Fin N) where
  toFun i := if hi : i.1 < l then ⟨(τ ⟨i.1, hi⟩).1, lt_of_lt_of_le (τ ⟨i.1, hi⟩).2 hl⟩ else i
  invFun i :=
    if hi : i.1 < l then ⟨(τ.symm ⟨i.1, hi⟩).1, lt_of_lt_of_le (τ.symm ⟨i.1, hi⟩).2 hl⟩ else i
  left_inv i := by by_cases hi : i.1 < l <;> simp [hi, fun h : i.1 < l ↦ (τ ⟨i.1, h⟩).2]
  right_inv i := by by_cases hi : i.1 < l <;> simp [hi, fun h : i.1 < l ↦ (τ.symm ⟨i.1, h⟩).2]

private def liftPermTail {N l : ℕ} (σ' : Equiv.Perm (Fin (N - l))) :
    Equiv.Perm (Fin N) where
  toFun i := if hi : i.1 < l then i else ⟨l + (σ' ⟨i.1 - l, by omega⟩).1, by omega⟩
  invFun i := if hi : i.1 < l then i else ⟨l + (σ'.symm ⟨i.1 - l, by omega⟩).1, by omega⟩
  left_inv i := by
    ext; by_cases hi : i.1 < l
    · simp [hi]
    · have hge : ¬ l + (σ' ⟨i.1 - l, by omega⟩).1 < l := by omega
      simp [hi, hge]; omega
  right_inv i := by
    ext; by_cases hi : i.1 < l
    · simp [hi]
    · have hge : ¬ l + (σ'.symm ⟨i.1 - l, by omega⟩).1 < l := by omega
      simp [hi, hge]; omega

private lemma joinPhase_perm_prefix {N l : ℕ} (hl : l ≤ N) (τ : Equiv.Perm (Fin l))
    (p : Phase3 l) (rest : Phase3 (N - l)) :
    joinPhase hl (p.1 ∘ τ, p.2 ∘ τ) rest =
      ((joinPhase hl p rest).1 ∘ liftPermPrefix hl τ,
       (joinPhase hl p rest).2 ∘ liftPermPrefix hl τ) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
  · dsimp [joinPhase, liftPermPrefix]; by_cases hi : i.1 < l <;>
      simp [hi, fun h : i.1 < l ↦ (τ ⟨i.1, h⟩).2]

private lemma joinPhase_perm_tail {N l : ℕ} (hl : l ≤ N) (σ' : Equiv.Perm (Fin (N - l)))
    (p : Phase3 l) (rest : Phase3 (N - l)) :
    joinPhase hl p (rest.1 ∘ σ', rest.2 ∘ σ') =
      ((joinPhase hl p rest).1 ∘ liftPermTail σ',
       (joinPhase hl p rest).2 ∘ liftPermTail σ') := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
  · dsimp [joinPhase, liftPermTail]; by_cases hi : i.1 < l
    · simp [hi]
    · have hge : ¬ l + (σ' ⟨i.1 - l, by omega⟩).1 < l := by omega
      simp [hi, hge]

/-- Particle-exchange symmetry passes from `pi` to every marginal `piMarginal hl pi`. -/
theorem isSymmetricParticles_piMarginal {N l : ℕ} (hl : l ≤ N) {pi : Phase3 N → ℝ}
    (hsym : IsSymmetricParticles pi) : IsSymmetricParticles (piMarginal hl pi) := by
  intro τ p; simp_rw [piMarginal_def, joinPhase_perm_prefix]
  exact integral_congr_ae (Eventually.of_forall fun rest ↦ hsym (liftPermPrefix hl τ) _)

private noncomputable def splitHeadConfig {N l : ℕ} (hl1 : l + 1 ≤ N) :
    Config3 (N - l) ≃ᵐ Space3 × Config3 (N - (l + 1)) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ Space3)
      (finCongr (by omega : N - (l + 1) + 1 = N - l))).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N - (l + 1) + 1) ↦ Space3) 0)

private lemma measurePreserving_splitHeadConfig {N l : ℕ} (hl1 : l + 1 ≤ N) :
    MeasurePreserving (splitHeadConfig hl1) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (N - (l + 1) + 1) ↦ Space3) 0).comp
    (volume_measurePreserving_piCongrLeft (fun _ ↦ Space3)
      (finCongr (by omega : N - (l + 1) + 1 = N - l))).symm

private lemma splitHeadConfig_symm_zero {N l : ℕ} (hl1 : l + 1 ≤ N)
    (y : Space3) (r' : Config3 (N - (l + 1))) (k : Fin (N - l)) (hk : k.1 = 0) :
    (splitHeadConfig hl1).symm (y, r') k = y := by
  let e := finCongr (by omega : N - (l + 1) + 1 = N - l)
  change MeasurableEquiv.piCongrLeft (fun _ ↦ Space3) e (Fin.insertNth 0 y r') k = y
  conv_lhs => rw [← e.apply_symm_apply k, (Fin.ext hk : e.symm k = 0)]
  rw [MeasurableEquiv.piCongrLeft_apply_apply]; simp

private lemma splitHeadConfig_symm_succ {N l : ℕ} (hl1 : l + 1 ≤ N)
    (y : Space3) (r' : Config3 (N - (l + 1))) (k : Fin (N - l)) (hk : k.1 ≠ 0) :
    (splitHeadConfig hl1).symm (y, r') k = r' ⟨k.1 - 1, by omega⟩ := by
  let e := finCongr (by omega : N - (l + 1) + 1 = N - l)
  have hk' : e.symm k = Fin.succ ⟨k.1 - 1, by omega⟩ := Fin.ext (by dsimp [e]; omega)
  change MeasurableEquiv.piCongrLeft (fun _ ↦ Space3) e (Fin.insertNth 0 y r') k = _
  conv_lhs => rw [← e.apply_symm_apply k, hk']
  rw [MeasurableEquiv.piCongrLeft_apply_apply, Fin.insertNth_zero, Fin.cons_succ]; rfl

private lemma joinPhase_splitHead {N l : ℕ} (hl1 : l + 1 ≤ N) (p : Phase3 l)
    (yw : Space3 × Space3) (rest' : Phase3 (N - (l + 1))) :
    joinPhase (Nat.le_of_succ_le hl1) p
        ((splitHeadConfig hl1).symm (yw.1, rest'.1),
         (splitHeadConfig hl1).symm (yw.2, rest'.2)) =
      joinPhase hl1 (appendParticle p yw) rest' := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
  · dsimp [joinPhase, appendParticle]
    by_cases hi1 : i.1 < l
    · simp [hi1, (by omega : i.1 < l + 1)]
    · by_cases hi2 : i.1 < l + 1
      · simp only [hi1, hi2, ↓reduceDIte]
        exact splitHeadConfig_symm_zero hl1 _ _ _ (by dsimp only; omega)
      · simp only [hi1, hi2, ↓reduceDIte]
        rw [splitHeadConfig_symm_succ hl1 _ _ _ (by dsimp only; omega)]; congr 1

private noncomputable def prodProdProdCommMeas (A B C D : Type*)
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] :
    (A × B) × (C × D) ≃ᵐ (A × C) × (B × D) :=
  (MeasurableEquiv.prodAssoc).trans (((MeasurableEquiv.refl A).prodCongr
    ((MeasurableEquiv.prodAssoc.symm).trans (((MeasurableEquiv.prodComm).prodCongr
      (MeasurableEquiv.refl D)).trans MeasurableEquiv.prodAssoc))).trans
        MeasurableEquiv.prodAssoc.symm)

private lemma mp_prodCongr {A B C D : Type*} [MeasureSpace A] [MeasureSpace B] [MeasureSpace C]
    [MeasureSpace D] [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)]
    (e₁ : A ≃ᵐ C) (e₂ : B ≃ᵐ D)
    (h₁ : MeasurePreserving e₁ volume volume) (h₂ : MeasurePreserving e₂ volume volume) :
    MeasurePreserving (e₁.prodCongr e₂) volume volume := by
  refine ⟨by convert (e₁.prodCongr e₂).measurable, ?_⟩
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]; exact (h₁.prod h₂).map_eq

private lemma measurePreserving_prodProdProdCommMeas (A B C D : Type*)
    [MeasureSpace A] [MeasureSpace B] [MeasureSpace C] [MeasureSpace D]
    [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)]
    [SigmaFinite (volume : Measure C)] [SigmaFinite (volume : Measure D)] :
    MeasurePreserving (prodProdProdCommMeas A B C D) volume volume := by
  have hs : MeasurePreserving (MeasurableEquiv.prodComm : B × C ≃ᵐ C × B) volume volume :=
    ⟨by convert MeasurableEquiv.prodComm.measurable, by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]; exact Measure.prod_swap⟩
  have h2 := volume_preserving_prodAssoc.comp
    ((mp_prodCongr _ (MeasurableEquiv.refl D) hs (MeasurePreserving.id _)).comp
      volume_preserving_prodAssoc.symm)
  exact volume_preserving_prodAssoc.symm.comp
    ((mp_prodCongr (MeasurableEquiv.refl A) _ (MeasurePreserving.id _) h2).comp
      volume_preserving_prodAssoc)

private noncomputable def phaseSplitMeas {N l : ℕ} (hl1 : l + 1 ≤ N) :
    (Space3 × Space3) × Phase3 (N - (l + 1)) ≃ᵐ Phase3 (N - l) :=
  (prodProdProdCommMeas Space3 Space3 (Config3 (N - (l + 1))) (Config3 (N - (l + 1)))).trans
    ((splitHeadConfig hl1).symm.prodCongr (splitHeadConfig hl1).symm)

private lemma measurePreserving_phaseSplitMeas {N l : ℕ} (hl1 : l + 1 ≤ N) :
    MeasurePreserving (phaseSplitMeas hl1) volume volume :=
  (mp_prodCongr _ _ (measurePreserving_splitHeadConfig hl1).symm
    (measurePreserving_splitHeadConfig hl1).symm).comp
    (measurePreserving_prodProdProdCommMeas Space3 Space3 _ _)

private noncomputable def swapHeadEquiv {N l : ℕ} (hl : l < N) (m : Fin (N - l)) :
    Phase3 (N - l) ≃ᵐ Phase3 (N - l) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ Space3) (Equiv.swap ⟨0, by omega⟩ m)).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ ↦ Space3) (Equiv.swap ⟨0, by omega⟩ m))

private lemma measurePreserving_swapHeadEquiv {N l : ℕ} (hl : l < N) (m : Fin (N - l)) :
    MeasurePreserving (swapHeadEquiv hl m) volume volume :=
  mp_prodCongr _ _ (volume_measurePreserving_piCongrLeft (fun _ ↦ Space3)
    (Equiv.swap (⟨0, by omega⟩ : Fin (N - l)) m)) (volume_measurePreserving_piCongrLeft
    (fun _ ↦ Space3) (Equiv.swap (⟨0, by omega⟩ : Fin (N - l)) m))

private lemma swapHeadEquiv_apply {N l : ℕ} (hl : l < N) (m : Fin (N - l))
    (rest : Phase3 (N - l)) : swapHeadEquiv hl m rest =
      (rest.1 ∘ Equiv.swap ⟨0, by omega⟩ m, rest.2 ∘ Equiv.swap ⟨0, by omega⟩ m) := by
  let e := Equiv.swap (⟨0, by omega⟩ : Fin (N - l)) m
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
  · change MeasurableEquiv.piCongrLeft (fun _ ↦ Space3) e _ i = _
    conv_lhs => rw [← e.apply_symm_apply i]
    rw [MeasurableEquiv.piCongrLeft_apply_apply]; simp [e]

private lemma integral_phase_split {N l : ℕ} (hl1 : l + 1 ≤ N)
    (f : Phase3 (N - l) → ℝ) (hf : Integrable f volume) :
    ∫ rest : Phase3 (N - l), f rest =
      ∫ yw : Space3 × Space3, ∫ rest' : Phase3 (N - (l + 1)),
        f (phaseSplitMeas hl1 (yw, rest')) := by
  have hmp := measurePreserving_phaseSplitMeas hl1
  rw [← hmp.integral_comp']
  have hf' : Integrable (fun z ↦ f (phaseSplitMeas hl1 z)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb (phaseSplitMeas hl1).measurableEmbedding).mpr hf
  simpa only [Measure.volume_eq_prod] using integral_prod _ hf'

private def prefixCLM {N l : ℕ} : Config3 l →L[ℝ] Config3 N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i ↦ if hi : i.1 < l then v ⟨i.1, hi⟩ else 0
      map_add' := fun _ _ ↦ funext fun i ↦ by dsimp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ funext fun i ↦ by dsimp; split_ifs <;> simp }

private def tailCLM {N l : ℕ} : Config3 (N - l) →L[ℝ] Config3 N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i ↦ if hi : i.1 < l then 0 else v ⟨i.1 - l, by omega⟩
      map_add' := fun _ _ ↦ funext fun i ↦ by dsimp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ funext fun i ↦ by dsimp; split_ifs <;> simp }

private lemma prefixCLM_single {N l : ℕ} (hl : l ≤ N) (j : Fin l) (h : Space3) :
    prefixCLM (N := N) (Pi.single j h) = Pi.single ⟨j.1, lt_of_lt_of_le j.2 hl⟩ h := by
  funext i; dsimp [prefixCLM]; simp only [Pi.single_apply, Fin.ext_iff]
  split_ifs with hi h1 <;> first | rfl | exact False.elim (by omega)

private lemma tailCLM_single {N l : ℕ} (hl : l ≤ N) (m : Fin (N - l)) (h : Space3) :
    tailCLM (N := N) (l := l) (Pi.single m h) = Pi.single ⟨l + m.1, by omega⟩ h := by
  funext i; dsimp [tailCLM]; simp only [Pi.single_apply, Fin.ext_iff]
  split_ifs with hi h1 <;> first | rfl | exact False.elim (by omega)

private lemma joinPhase_eq_clm {N l : ℕ} (hl : l ≤ N) (p : Phase3 l) (rest : Phase3 (N - l)) :
    joinPhase hl p rest = (prefixCLM p.1 + tailCLM rest.1, prefixCLM p.2 + tailCLM rest.2) :=
  Prod.ext (funext fun _ ↦ by dsimp [joinPhase, prefixCLM, tailCLM]; split_ifs <;> simp)
    (funext fun _ ↦ by dsimp [joinPhase, prefixCLM, tailCLM]; split_ifs <;> simp)

private lemma hasFDerivAt_joinPhase_prefix_fst {N l : ℕ} (hl : l ≤ N) (v₀ : Config3 l)
    (rest : Phase3 (N - l)) (q : Config3 l) :
    HasFDerivAt (fun q' : Config3 l ↦ (joinPhase hl (q', v₀) rest).1) prefixCLM q := by
  simp_rw [joinPhase_eq_clm]; exact (prefixCLM (N := N) (l := l)).hasFDerivAt.add_const _

private lemma hasFDerivAt_joinPhase_prefix_snd {N l : ℕ} (hl : l ≤ N) (x₀ : Config3 l)
    (rest : Phase3 (N - l)) (v : Config3 l) :
    HasFDerivAt (fun v' : Config3 l ↦ (joinPhase hl (x₀, v') rest).2) prefixCLM v := by
  simp_rw [joinPhase_eq_clm]; exact (prefixCLM (N := N) (l := l)).hasFDerivAt.add_const _

private lemma hasFDerivAt_joinPhase_tail_fst {N l : ℕ} (hl : l ≤ N) (p : Phase3 l)
    (ru r : Config3 (N - l)) :
    HasFDerivAt (fun r' : Config3 (N - l) ↦ (joinPhase hl p (r', ru)).1) tailCLM r := by
  simp_rw [joinPhase_eq_clm]; exact (tailCLM (N := N) (l := l)).hasFDerivAt.const_add _

private lemma hasFDerivAt_joinPhase_tail_snd {N l : ℕ} (hl : l ≤ N) (p : Phase3 l)
    (rx w : Config3 (N - l)) :
    HasFDerivAt (fun w' : Config3 (N - l) ↦ (joinPhase hl p (rx, w')).2) tailCLM w := by
  simp_rw [joinPhase_eq_clm]; exact (tailCLM (N := N) (l := l)).hasFDerivAt.const_add _

private lemma continuous_joinPhase_rest {N l : ℕ} (hl : l ≤ N) (p : Phase3 l) :
    Continuous (fun rest : Phase3 (N - l) ↦ joinPhase hl p rest) :=
  Continuous.prodMk
    (continuous_pi fun i ↦ by split_ifs <;> fun_prop)
    (continuous_pi fun i ↦ by split_ifs <;> fun_prop)

private lemma hasFDerivAt_joinPhase_joint {N l : ℕ} (hl : l ≤ N) (rest : Phase3 (N - l))
    (tp : ℝ × Phase3 l) :
    HasFDerivAt (fun tp' : ℝ × Phase3 l ↦ (tp'.1, joinPhase hl tp'.2 rest))
      (ContinuousLinearMap.fst ℝ ℝ (Phase3 l) |>.prod
        ((prefixCLM.comp ((ContinuousLinearMap.fst ℝ (Config3 l) (Config3 l)).comp
          (ContinuousLinearMap.snd ℝ ℝ (Phase3 l)))).prod
         (prefixCLM.comp ((ContinuousLinearMap.snd ℝ (Config3 l) (Config3 l)).comp
          (ContinuousLinearMap.snd ℝ ℝ (Phase3 l)))))) tp := by
  let jL : ℝ × Phase3 l →L[ℝ] ℝ × Phase3 N := ContinuousLinearMap.fst ℝ ℝ (Phase3 l) |>.prod
    ((prefixCLM.comp ((ContinuousLinearMap.fst ℝ (Config3 l) (Config3 l)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Phase3 l)))).prod
     (prefixCLM.comp ((ContinuousLinearMap.snd ℝ (Config3 l) (Config3 l)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Phase3 l)))))
  rw [show (fun tp' : ℝ × Phase3 l ↦ (tp'.1, joinPhase hl tp'.2 rest)) = fun tp' ↦ jL tp' +
    (0, (tailCLM rest.1, tailCLM rest.2)) from funext fun tp' ↦
      by rw [joinPhase_eq_clm]; ext <;> simp [jL]]
  exact jL.hasFDerivAt.add_const _

private lemma hasFDerivAt_piMarginal_joint {N l : ℕ} (hl : l ≤ N) {I : Set ℝ}
    {pi : ℝ → Phase3 N → ℝ}
    (hdiff : ∀ τ ∈ I, ∀ P : Phase3 N, DifferentiableAt ℝ (Function.uncurry pi) (τ, P))
    {t r : ℝ} (hr : 0 < r) (hI : ball t r ⊆ I) (p : Phase3 l)
    (hInt : Integrable (fun rest : Phase3 (N - l) ↦ pi t (joinPhase hl p rest)) volume)
    (hMeas : AEStronglyMeasurable (fun rest : Phase3 (N - l) ↦
      fderiv ℝ (fun tp : ℝ × Phase3 l ↦ pi tp.1 (joinPhase hl tp.2 rest)) (t, p)) volume)
    {bound : Phase3 (N - l) → ℝ} (hb_int : Integrable bound volume)
    (hb : ∀ᵐ rest ∂volume, ∀ tp ∈ ball (t, p) r, ‖fderiv ℝ
      (fun tp' : ℝ × Phase3 l ↦ pi tp'.1 (joinPhase hl tp'.2 rest)) tp‖ ≤ bound rest) :
    HasFDerivAt (fun tp : ℝ × Phase3 l ↦ piMarginal hl (pi tp.1) tp.2)
      (∫ rest : Phase3 (N - l), fderiv ℝ
        (fun tp' : ℝ × Phase3 l ↦ pi tp'.1 (joinPhase hl tp'.2 rest)) (t, p)) (t, p) := by
  have hs : ball (t, p) r ∈ 𝓝 (t, p) := ball_mem_nhds (t, p) hr
  have hF_meas : ∀ᶠ tp in 𝓝 (t, p), AEStronglyMeasurable
      (fun rest : Phase3 (N - l) ↦ pi tp.1 (joinPhase hl tp.2 rest)) volume := by
    filter_upwards [hs] with tp htp
    have hτI : tp.1 ∈ I := hI ((le_max_left (dist tp.1 t) (dist tp.2 p)).trans_lt htp)
    have hcont : Continuous (fun P : Phase3 N ↦ pi tp.1 P) :=
      continuous_iff_continuousAt.mpr fun P ↦ by
        change ContinuousAt ((Function.uncurry pi) ∘ fun Q ↦ (tp.1, Q)) P
        exact ((hdiff tp.1 hτI P).hasFDerivAt.comp P
          ((hasFDerivAt_const tp.1 P).prodMk (hasFDerivAt_id P))).continuousAt
    exact (hcont.comp (continuous_joinPhase_rest hl tp.2)).aestronglyMeasurable
  have hdiff_ae : ∀ᵐ rest ∂volume, ∀ tp ∈ ball (t, p) r, HasFDerivAt
      (fun tp' : ℝ × Phase3 l ↦ pi tp'.1 (joinPhase hl tp'.2 rest))
      (fderiv ℝ (fun tp' : ℝ × Phase3 l ↦ pi tp'.1 (joinPhase hl tp'.2 rest)) tp) tp := by
    refine Eventually.of_forall fun rest tp htp ↦ ?_
    have hτI : tp.1 ∈ I := hI ((le_max_left (dist tp.1 t) (dist tp.2 p)).trans_lt htp)
    change HasFDerivAt ((Function.uncurry pi) ∘ fun tp' ↦ (tp'.1, joinPhase hl tp'.2 rest)) _ tp
    exact ((hdiff tp.1 hτI (joinPhase hl tp.2 rest)).hasFDerivAt.comp tp
      (hasFDerivAt_joinPhase_joint hl rest tp)).differentiableAt.hasFDerivAt
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hInt hMeas hb hb_int hdiff_ae

/-- Joint Fréchet differentiability of `piMarginal` under dominated derivative bounds. -/
theorem differentiableAt_piMarginal {N l : ℕ} (hl : l ≤ N) {I : Set ℝ} {pi : ℝ → Phase3 N → ℝ}
    (hdiff : ∀ τ ∈ I, ∀ P : Phase3 N, DifferentiableAt ℝ (Function.uncurry pi) (τ, P))
    {t r : ℝ} (hr : 0 < r) (hI : ball t r ⊆ I) (p : Phase3 l)
    (hInt : Integrable (fun rest : Phase3 (N - l) ↦ pi t (joinPhase hl p rest)) volume)
    (hMeas : AEStronglyMeasurable (fun rest : Phase3 (N - l) ↦
      fderiv ℝ (fun tp : ℝ × Phase3 l ↦ pi tp.1 (joinPhase hl tp.2 rest)) (t, p)) volume)
    {bound : Phase3 (N - l) → ℝ} (hb_int : Integrable bound volume)
    (hb : ∀ᵐ rest ∂volume, ∀ tp ∈ ball (t, p) r, ‖fderiv ℝ
      (fun tp' : ℝ × Phase3 l ↦ pi tp'.1 (joinPhase hl tp'.2 rest)) tp‖ ≤ bound rest) :
    DifferentiableAt ℝ (fun tp : ℝ × Phase3 l ↦ piMarginal hl (pi tp.1) tp.2) (t, p) :=
  (hasFDerivAt_piMarginal_joint hl hdiff hr hI p hInt hMeas hb_int hb).differentiableAt

private lemma integral_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {g : E → ℝ} {v : E}
    (hg_int : Integrable g volume) (hg'_int : Integrable (fun x ↦ fderiv ℝ g x v) volume)
    (hg_diff : ∀ x : E, DifferentiableAt ℝ g x) : ∫ x : E, fderiv ℝ g x v = 0 := by
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : E ↦ (1 : ℝ)) (g := g) (v := v) (by simp) (by simpa using hg'_int)
    (by simpa using hg_int) (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ hg_diff x)

private lemma fderiv_piMarginal_vel_succ_ae {N l : ℕ} (hl1 : l + 1 ≤ N) {I : Set ℝ}
    {pi : ℝ → Phase3 N → ℝ}
    (hdiff : ∀ τ ∈ I, ∀ P : Phase3 N, DifferentiableAt ℝ (Function.uncurry pi) (τ, P))
    {t r : ℝ} (hr : 0 < r) (hI : ball t r ⊆ I) (p : Phase3 l)
    (hInt : Integrable
      (fun rest : Phase3 (N - l) ↦ pi t (joinPhase (Nat.le_of_succ_le hl1) p rest)) volume)
    (hMeas : AEStronglyMeasurable (fun rest : Phase3 (N - l) ↦
      fderiv ℝ (fun tp : ℝ × Phase3 l ↦
        pi tp.1 (joinPhase (Nat.le_of_succ_le hl1) tp.2 rest)) (t, p)) volume)
    {bound : Phase3 (N - l) → ℝ} (hb_int : Integrable bound volume)
    (hb : ∀ᵐ rest ∂volume, ∀ tp ∈ ball (t, p) r, ‖fderiv ℝ (fun tp' : ℝ × Phase3 l ↦
      pi tp'.1 (joinPhase (Nat.le_of_succ_le hl1) tp'.2 rest)) tp‖ ≤ bound rest) :
    ∀ᵐ yw : Space3 × Space3 ∂volume,
      HasFDerivAt (fun v ↦ piMarginal hl1 (pi t) (appendParticle (p.1, v) yw))
        (∫ rest' : Phase3 (N - (l + 1)),
          fderiv ℝ (fun v' ↦ pi t (joinPhase hl1 (appendParticle (p.1, v') yw) rest')) p.2)
        p.2 := by
  let hlN := Nat.le_of_succ_le hl1
  have htI : t ∈ I := hI (mem_ball_self hr)
  have hpi_diff (P : Phase3 N) : DifferentiableAt ℝ (pi t) P :=
    ((hdiff t htI P).hasFDerivAt.comp P
      ((hasFDerivAt_const t P).prodMk (hasFDerivAt_id P))).differentiableAt
  let Lu : Config3 l →L[ℝ] ℝ × Phase3 l :=
    (ContinuousLinearMap.inr ℝ ℝ (Phase3 l)).comp (ContinuousLinearMap.inr ℝ (Config3 l) _)
  have hslice (rest : Phase3 (N - l)) (v' : Config3 l) :
      fderiv ℝ (fun v'' ↦ pi t (joinPhase hlN (p.1, v'') rest)) v' =
        (fderiv ℝ (fun tp : ℝ × Phase3 l ↦ pi tp.1 (joinPhase hlN tp.2 rest)) (t, (p.1, v'))).comp
          Lu := by
    have htp : DifferentiableAt ℝ
        (fun tp : ℝ × Phase3 l ↦ pi tp.1 (joinPhase hlN tp.2 rest)) (t, (p.1, v')) := by
      change DifferentiableAt ℝ
        ((Function.uncurry pi) ∘ fun tp' ↦ (tp'.1, joinPhase hlN tp'.2 rest)) (t, (p.1, v'))
      exact ((hdiff t htI _).hasFDerivAt.comp (t, (p.1, v'))
        (hasFDerivAt_joinPhase_joint hlN rest (t, (p.1, v')))).differentiableAt
    have hL : HasFDerivAt (fun v'' : Config3 l ↦ (t, (p.1, v''))) Lu v' := by
      rw [show (fun v'' : Config3 l ↦ (t, (p.1, v''))) = fun v'' ↦ Lu v'' + (t, (p.1, 0)) from
        funext fun _ ↦ Prod.ext (by simp [Lu]) (Prod.ext (by simp [Lu]) (by simp [Lu]))]
      exact Lu.hasFDerivAt.add_const _
    exact (htp.hasFDerivAt.comp v' hL).fderiv
  have hMeas_u : AEStronglyMeasurable (fun rest : Phase3 (N - l) ↦
      fderiv ℝ (fun v ↦ pi t (joinPhase hlN (p.1, v) rest)) p.2) volume := by
    simp_rw [hslice _ p.2]
    exact ((ContinuousLinearMap.compL ℝ (Config3 l) (ℝ × Phase3 l) ℝ).flip Lu).continuous
      |>.comp_aestronglyMeasurable hMeas
  have hmp := measurePreserving_phaseSplitMeas hl1
  have hInt' : Integrable (fun z : (Space3 × Space3) × Phase3 (N - (l + 1)) ↦
      pi t (joinPhase hl1 (appendParticle p z.1) z.2)) (volume.prod volume) := by
    simp_rw [← joinPhase_splitHead hl1 p]; rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb (phaseSplitMeas hl1).measurableEmbedding).mpr hInt
  have hb_int' : Integrable (fun z : (Space3 × Space3) × Phase3 (N - (l + 1)) ↦
      bound (phaseSplitMeas hl1 z) * ‖Lu‖) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((hmp.integrable_comp_emb (phaseSplitMeas hl1).measurableEmbedding).mpr hb_int).mul_const
      ‖Lu‖
  have hfn (z : (Space3 × Space3) × Phase3 (N - (l + 1))) :
      (fun v' ↦ pi t (joinPhase hl1 (appendParticle (p.1, v') z.1) z.2)) =
        fun v' ↦ pi t (joinPhase hlN (p.1, v') (phaseSplitMeas hl1 z)) :=
    funext fun v' ↦ congrArg (pi t) (joinPhase_splitHead hl1 (p.1, v') z.1 z.2).symm
  have hMeas' : AEStronglyMeasurable (fun z : (Space3 × Space3) × Phase3 (N - (l + 1)) ↦
      fderiv ℝ (fun v ↦ pi t (joinPhase hl1 (appendParticle (p.1, v) z.1) z.2)) p.2)
      (volume.prod volume) := by
    rw [show (fun z ↦ fderiv ℝ (fun v ↦ pi t (joinPhase hl1 (appendParticle (p.1, v) z.1) z.2))
        p.2) = fun z ↦ fderiv ℝ (fun v ↦ pi t (joinPhase hlN (p.1, v) (phaseSplitMeas hl1 z)))
        p.2 from funext fun z ↦ congrArg (fun f ↦ fderiv ℝ f p.2) (hfn z),
      ← Measure.volume_eq_prod]
    exact hMeas_u.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  have hb' : ∀ᵐ z : (Space3 × Space3) × Phase3 (N - (l + 1)) ∂(volume.prod volume),
      ∀ v ∈ ball p.2 r, ‖fderiv ℝ (fun v' ↦
        pi t (joinPhase hl1 (appendParticle (p.1, v') z.1) z.2)) v‖ ≤
        bound (phaseSplitMeas hl1 z) * ‖Lu‖ := by
    have hb_u : ∀ᵐ rest ∂volume, ∀ v ∈ ball p.2 r,
        ‖fderiv ℝ (fun v' ↦ pi t (joinPhase hlN (p.1, v') rest)) v‖ ≤ bound rest * ‖Lu‖ :=
      hb.mono fun rest hrest v hv ↦ by
        rw [hslice rest v]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hrest _ (mem_ball.mpr ?_)) (norm_nonneg _))
        simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using mem_ball.mp hv
    have hqmp := hmp.quasiMeasurePreserving.ae hb_u
    rw [Measure.volume_eq_prod] at hqmp
    exact hqmp.mono fun z hz v hv ↦ by rw [hfn z]; exact hz v hv
  filter_upwards [hInt'.prod_right_ae, hb_int'.prod_right_ae, hMeas'.prodMk_left,
    Measure.ae_ae_of_ae_prod hb'] with yw hInt_yw hb_int_yw hMeas_yw hb_yw
  have hs : ball p.2 r ∈ 𝓝 p.2 := ball_mem_nhds p.2 hr
  have hF_meas : ∀ᶠ v in 𝓝 p.2, AEStronglyMeasurable (fun rest' : Phase3 (N - (l + 1)) ↦
      pi t (joinPhase hl1 (appendParticle (p.1, v) yw) rest')) volume :=
    Eventually.mono hs fun v _ ↦ ((continuous_iff_continuousAt.mpr fun P ↦
      (hpi_diff P).continuousAt).comp
        (continuous_joinPhase_rest hl1 (appendParticle (p.1, v) yw))).aestronglyMeasurable
  have hdiff_yw : ∀ᵐ rest' ∂volume, ∀ v ∈ ball p.2 r,
      HasFDerivAt (fun v' ↦ pi t (joinPhase hl1 (appendParticle (p.1, v') yw) rest'))
        (fderiv ℝ (fun v' ↦ pi t (joinPhase hl1 (appendParticle (p.1, v') yw) rest')) v) v := by
    refine Eventually.of_forall fun rest' v _ ↦ ?_
    have heq_snd : (fun v' ↦ (joinPhase hl1 (appendParticle (p.1, v') yw) rest').2) =
        fun v' ↦ prefixCLM (N := N) (l := l) v' +
          (joinPhase hl1 (appendParticle (p.1, 0) yw) rest').2 := by
      ext v' i; dsimp [joinPhase, appendParticle, prefixCLM]
      by_cases hi1 : i.1 < l
      · simp [hi1, (by omega : i.1 < l + 1)]
      · by_cases hi2 : i.1 < l + 1 <;> simp [hi1, hi2]
    have h_snd : HasFDerivAt (fun v' ↦ (joinPhase hl1 (appendParticle (p.1, v') yw) rest').2)
        (prefixCLM (N := N) (l := l)) v := by
      rw [heq_snd]; exact (prefixCLM (N := N) (l := l)).hasFDerivAt.add_const _
    change HasFDerivAt (pi t ∘ fun v' ↦ ((joinPhase hl1 (appendParticle (p.1, 0) yw) rest').1,
      (joinPhase hl1 (appendParticle (p.1, v') yw) rest').2)) _ v
    exact ((hpi_diff _).hasFDerivAt.comp v ((hasFDerivAt_const _ v).prodMk h_snd))
      |>.differentiableAt.hasFDerivAt
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hInt_yw hMeas_yw hb_yw hb_int_yw
    hdiff_yw

private lemma bbgky_pi_hierarchy_aux_pairForce_split {N l : ℕ} (hlN : l ≤ N) (K ε : ℝ)
    (Φ' : ℝ → ℝ) (p : Phase3 l) (rest : Phase3 (N - l)) (j : Fin l) :
    pairForce K ε Φ' (joinPhase hlN p rest).1 ⟨j.1, lt_of_lt_of_le j.2 hlN⟩ =
      pairForce K ε Φ' p.1 j + (K / ε) • ∑ m : Fin (N - l),
        (Φ' (‖p.1 j - rest.1 m‖ / ε) / ‖p.1 j - rest.1 m‖) • (rest.1 m - p.1 j) := by
  let xN := (joinPhase hlN p rest).1; let jN : Fin N := ⟨j.1, lt_of_lt_of_le j.2 hlN⟩
  let term (b : Fin N) := (Φ' (‖xN jN - xN b‖ / ε) / ‖xN jN - xN b‖) • (xN jN - xN b)
  have hsum_all : ∑ b ∈ Finset.univ.erase jN, term b = ∑ b : Fin N, term b := by
    have h := Finset.add_sum_erase Finset.univ term (Finset.mem_univ jN)
    rwa [show term jN = 0 from by dsimp [term]; rw [sub_self, smul_zero], zero_add] at h
  let eSum : Fin l ⊕ Fin (N - l) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hlN))
  have hxN_inl (k : Fin l) : xN (eSum (Sum.inl k)) = p.1 k := by simp [xN, joinPhase, eSum, k.2]
  have hxN_inr (m : Fin (N - l)) : xN (eSum (Sum.inr m)) = rest.1 m := by
    simp [xN, joinPhase, eSum]
  have hxN_jN : xN jN = p.1 j := by simp [xN, joinPhase, jN, j.2]
  rw [pairForce_def, pairForce_def]
  change -(K / ε) • ∑ b ∈ Finset.univ.erase jN, term b = _
  rw [hsum_all, ← Equiv.sum_comp eSum, Fintype.sum_sum_type]
  have hleft : ∑ k : Fin l, term (eSum (Sum.inl k)) = ∑ k ∈ Finset.univ.erase j,
      (Φ' (‖p.1 j - p.1 k‖ / ε) / ‖p.1 j - p.1 k‖) • (p.1 j - p.1 k) := by
    let termL (k : Fin l) := (Φ' (‖p.1 j - p.1 k‖ / ε) / ‖p.1 j - p.1 k‖) • (p.1 j - p.1 k)
    have h := Finset.add_sum_erase Finset.univ termL (Finset.mem_univ j)
    rw [show termL j = 0 from by dsimp [termL]; rw [sub_self, smul_zero], zero_add] at h
    exact (Finset.sum_congr rfl fun k _ ↦ by
      dsimp [term, termL]; rw [hxN_jN, hxN_inl]).trans h.symm
  have hright : ∑ m : Fin (N - l), term (eSum (Sum.inr m)) = - ∑ m : Fin (N - l),
      (Φ' (‖p.1 j - rest.1 m‖ / ε) / ‖p.1 j - rest.1 m‖) • (rest.1 m - p.1 j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by
      dsimp [term]; rw [hxN_jN, hxN_inr, ← neg_sub (rest.1 m) (p.1 j), smul_neg]
  rw [hleft, hright]; simp only [smul_add, smul_neg, neg_smul, neg_neg]

private lemma pi_single_space3_expand {l : ℕ} (j : Fin l) (w : Space3) :
    (Pi.single j w : Config3 l) =
      ∑ α : Fin 3, (w α) • Pi.single j (EuclideanSpace.single α (1 : ℝ)) := by
  ext i α; by_cases hi : i = j <;> simp [hi, Finset.sum_apply, Pi.single_apply]

private lemma joinPhase_pos_liouville_split {N l : ℕ} (hlN : l ≤ N) (g : Phase3 N → ℝ)
    (p : Phase3 l) (rest : Phase3 (N - l)) (hg : DifferentiableAt ℝ g (joinPhase hlN p rest)) :
    ∑ j : Fin N, fderiv ℝ (fun qN : Config3 N ↦ g (qN, (joinPhase hlN p rest).2))
        (joinPhase hlN p rest).1 (Pi.single j ((joinPhase hlN p rest).2 j)) =
      ∑ j : Fin l, fderiv ℝ (fun q ↦ g (joinPhase hlN (q, p.2) rest)) p.1
        (Pi.single j (p.2 j)) + ∑ m : Fin (N - l),
        fderiv ℝ (fun r' ↦ g (joinPhase hlN p (r', rest.2))) rest.1 (Pi.single m (rest.2 m)) := by
  let eSum : Fin l ⊕ Fin (N - l) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hlN))
  have hq_diff : DifferentiableAt ℝ (fun qN : Config3 N ↦ g (qN, (joinPhase hlN p rest).2))
      (joinPhase hlN p rest).1 :=
    (HasFDerivAt.comp (joinPhase hlN p rest).1 hg.hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) _ _)).differentiableAt
  rw [← Equiv.sum_comp eSum, Fintype.sum_sum_type]; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hf1 := (hq_diff.hasFDerivAt.comp p.1
      (hasFDerivAt_joinPhase_prefix_fst hlN p.2 rest p.1)).fderiv
    rw [show eSum (Sum.inl j) = ⟨j.1, lt_of_lt_of_le j.2 hlN⟩ from Fin.ext (by simp [eSum]),
      show (joinPhase hlN p rest).2 ⟨j.1, lt_of_lt_of_le j.2 hlN⟩ = p.2 j by simp [joinPhase, j.2],
      ← prefixCLM_single hlN, ← ContinuousLinearMap.comp_apply, ← hf1]; rfl
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hf1 := (hq_diff.hasFDerivAt.comp rest.1
      (hasFDerivAt_joinPhase_tail_fst hlN p rest.2 rest.1)).fderiv
    rw [show eSum (Sum.inr m) = ⟨l + m.1, by omega⟩ from Fin.ext (by simp [eSum]),
      show (joinPhase hlN p rest).2 ⟨l + m.1, by omega⟩ = rest.2 m by simp [joinPhase],
      ← tailCLM_single hlN, ← ContinuousLinearMap.comp_apply, ← hf1]; rfl

private lemma joinPhase_vel_liouville_split {N l : ℕ} (hlN : l ≤ N) (K ε : ℝ) (Φ' : ℝ → ℝ)
    (g : Phase3 N → ℝ) (p : Phase3 l) (rest : Phase3 (N - l))
    (hg : DifferentiableAt ℝ g (joinPhase hlN p rest)) :
    ∑ j : Fin N, fderiv ℝ (fun vN : Config3 N ↦ g ((joinPhase hlN p rest).1, vN))
        (joinPhase hlN p rest).2 (Pi.single j (pairForce K ε Φ' (joinPhase hlN p rest).1 j)) =
      ∑ j : Fin l, fderiv ℝ (fun v ↦ g (joinPhase hlN (p.1, v) rest)) p.2
        (Pi.single j (pairForce K ε Φ' p.1 j)) +
      ∑ j : Fin l, ∑ m : Fin (N - l), ∑ α : Fin 3,
        (K / ε) * (Φ' (‖p.1 j - rest.1 m‖ / ε) / ‖p.1 j - rest.1 m‖) *
          (rest.1 m α - p.1 j α) * fderiv ℝ (fun v ↦ g (joinPhase hlN (p.1, v) rest)) p.2
            (Pi.single j (EuclideanSpace.single α (1 : ℝ))) +
      ∑ m : Fin (N - l), fderiv ℝ (fun w ↦ g (joinPhase hlN p (rest.1, w))) rest.2
        (Pi.single m (pairForce K ε Φ' (joinPhase hlN p rest).1 ⟨l + m.1, by omega⟩)) := by
  let eSum : Fin l ⊕ Fin (N - l) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hlN))
  have hv_diff : DifferentiableAt ℝ (fun vN : Config3 N ↦ g ((joinPhase hlN p rest).1, vN))
      (joinPhase hlN p rest).2 :=
    (HasFDerivAt.comp (joinPhase hlN p rest).2 hg.hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) _ _)).differentiableAt
  rw [← Equiv.sum_comp eSum, Fintype.sum_sum_type]; congr 1
  · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hf10 : HasFDerivAt (fun v ↦ g (joinPhase hlN (p.1, v) rest))
        ((fderiv ℝ (fun vN : Config3 N ↦ g ((joinPhase hlN p rest).1, vN))
          (joinPhase hlN p rest).2).comp prefixCLM) p.2 :=
      (HasFDerivAt.comp p.2 hv_diff.hasFDerivAt
        (hasFDerivAt_joinPhase_prefix_snd hlN p.1 rest p.2)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hf1 := hf10.fderiv
    have h_ss (k : Fin N) (f : Fin (N - l) → Space3) :
        (Pi.single k (∑ m, f m) : Config3 N) = ∑ m, (Pi.single k (f m) : Config3 N) := by
      ext i α; by_cases hi : i = k <;> simp [hi, Finset.sum_apply]
    rw [show eSum (Sum.inl j) = ⟨j.1, lt_of_lt_of_le j.2 hlN⟩ from Fin.ext (by simp [eSum]),
      bbgky_pi_hierarchy_aux_pairForce_split hlN K ε Φ' p rest j, Pi.single_add, map_add,
      ← prefixCLM_single hlN, ← ContinuousLinearMap.comp_apply, ← hf1]
    congr 1; rw [Pi.single_smul, h_ss ⟨j.1, lt_of_lt_of_le j.2 hlN⟩, map_smul, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← prefixCLM_single hlN, ← ContinuousLinearMap.comp_apply, ← hf1, Pi.single_smul,
      map_smul, smul_smul, pi_single_space3_expand, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_smul, smul_eq_mul, smul_eq_mul]; simp only [PiLp.sub_apply]; ring
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hf1 := (hv_diff.hasFDerivAt.comp rest.2
      (hasFDerivAt_joinPhase_tail_snd hlN p rest.1 rest.2)).fderiv
    rw [show eSum (Sum.inr m) = ⟨l + m.1, by omega⟩ from Fin.ext (by simp [eSum]),
      ← tailCLM_single hlN, ← ContinuousLinearMap.comp_apply, ← hf1]; rfl

private lemma hasFDerivAt_tpPos {l : ℕ} (t : ℝ) (p : Phase3 l) (q : Config3 l) :
    HasFDerivAt (fun q' : Config3 l ↦ (t, (q', p.2))) ((ContinuousLinearMap.inr ℝ ℝ (Phase3 l)).comp
      (ContinuousLinearMap.inl ℝ (Config3 l) (Config3 l))) q :=
  ((hasFDerivAt_const (𝕜 := ℝ) t q).prodMk
    ((hasFDerivAt_id q).prodMk (hasFDerivAt_const p.2 q))).congr_fderiv (by ext <;> simp)

private lemma hasFDerivAt_tpVel {l : ℕ} (t : ℝ) (p : Phase3 l) (v : Config3 l) :
    HasFDerivAt (fun v' : Config3 l ↦ (t, (p.1, v'))) ((ContinuousLinearMap.inr ℝ ℝ (Phase3 l)).comp
      (ContinuousLinearMap.inr ℝ (Config3 l) (Config3 l))) v :=
  ((hasFDerivAt_const (𝕜 := ℝ) t v).prodMk
    ((hasFDerivAt_const p.1 v).prodMk (hasFDerivAt_id v))).congr_fderiv (by ext <;> simp)

private lemma bbgky_tail_x_zero {N l : ℕ} (hlN : l ≤ N) {pi_t : Phase3 N → ℝ}
    (hpi_diff : ∀ P : Phase3 N, DifferentiableAt ℝ pi_t P) (p : Phase3 l)
    (hInt_pi : Integrable (fun rest : Phase3 (N - l) ↦ pi_t (joinPhase hlN p rest)) volume)
    {m : Fin (N - l)} (hInt_tail_x : Integrable (fun rest : Phase3 (N - l) ↦
      fderiv ℝ (fun r' ↦ pi_t (joinPhase hlN p (r', rest.2))) rest.1 (Pi.single m (rest.2 m)))
      volume) :
    ∫ rest : Phase3 (N - l), fderiv ℝ (fun r' ↦ pi_t (joinPhase hlN p (r', rest.2))) rest.1
      (Pi.single m (rest.2 m)) = 0 := by
  have h1 : Integrable (fun rest : Config3 (N - l) × Config3 (N - l) ↦ fderiv ℝ (fun r' ↦
      pi_t (joinPhase hlN p (r', rest.2))) rest.1 (Pi.single m (rest.2 m))) (volume.prod volume) :=
    by simpa only [Measure.volume_eq_prod] using hInt_tail_x
  have h2 : Integrable (fun rest : Config3 (N - l) × Config3 (N - l) ↦
      pi_t (joinPhase hlN p rest)) (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hInt_pi
  rw [Measure.volume_eq_prod, integral_prod_symm _ h1]; refine integral_eq_zero_of_ae ?_
  filter_upwards [h2.prod_left_ae, h1.prod_left_ae] with ru hu2 hu1
  refine integral_fderiv_eq_zero hu2 hu1 fun r' ↦ ?_
  exact ((HasFDerivAt.comp r' (hpi_diff (joinPhase hlN p (r', ru))).hasFDerivAt
    ((hasFDerivAt_joinPhase_tail_fst hlN p ru r').prodMk
      (hasFDerivAt_const (joinPhase hlN p (0, ru)).2 r'))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).differentiableAt

private lemma bbgky_tail_u_zero {N l : ℕ} (hlN : l ≤ N) (K ε : ℝ) (Φ' : ℝ → ℝ)
    {pi_t : Phase3 N → ℝ} (hpi_diff : ∀ P : Phase3 N, DifferentiableAt ℝ pi_t P) (p : Phase3 l)
    (hInt_pi : Integrable (fun rest : Phase3 (N - l) ↦ pi_t (joinPhase hlN p rest)) volume)
    {m : Fin (N - l)} (hInt_tail_u : Integrable (fun rest : Phase3 (N - l) ↦
      fderiv ℝ (fun w ↦ pi_t (joinPhase hlN p (rest.1, w))) rest.2 (Pi.single m
        (pairForce K ε Φ' (joinPhase hlN p rest).1 ⟨l + m.1, by omega⟩))) volume) :
    ∫ rest : Phase3 (N - l), fderiv ℝ (fun w ↦ pi_t (joinPhase hlN p (rest.1, w))) rest.2
      (Pi.single m (pairForce K ε Φ' (joinPhase hlN p rest).1 ⟨l + m.1, by omega⟩)) = 0 := by
  have h1 : Integrable (fun rest : Config3 (N - l) × Config3 (N - l) ↦ fderiv ℝ (fun w ↦
      pi_t (joinPhase hlN p (rest.1, w))) rest.2 (Pi.single m (pairForce K ε Φ'
        (joinPhase hlN p rest).1 ⟨l + m.1, by omega⟩))) (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hInt_tail_u
  have h2 : Integrable (fun rest : Config3 (N - l) × Config3 (N - l) ↦
      pi_t (joinPhase hlN p rest)) (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hInt_pi
  rw [Measure.volume_eq_prod, integral_prod _ h1]; refine integral_eq_zero_of_ae ?_
  filter_upwards [h2.prod_right_ae, h1.prod_right_ae] with rx hx2 hx1
  have hfst (w : Config3 (N - l)) : (joinPhase hlN p (rx, w)).1 = (joinPhase hlN p (rx, 0)).1 := rfl
  simp_rw [hfst] at hx1 ⊢
  refine integral_fderiv_eq_zero hx2 hx1 fun w ↦ ?_
  exact ((HasFDerivAt.comp w (hpi_diff (joinPhase hlN p (rx, w))).hasFDerivAt
    ((hasFDerivAt_const (joinPhase hlN p (rx, 0)).1 w).prodMk
      (hasFDerivAt_joinPhase_tail_snd hlN p rx w))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).differentiableAt

/-- BBGKY hierarchy `(1.6)` for the `l`-particle marginal `piMarginal`: integrates Liouville's
equation `(1.4)` over particles `l, …, N - 1`, eliminating self-terms by integration by parts and
reducing the remaining `(N - l)` cross-interactions by particle-exchange symmetry. -/
theorem bbgky_pi_hierarchy {N l : ℕ} (hl : l < N) {I : Set ℝ} {K ε : ℝ} {Φ' : ℝ → ℝ}
    {pi : ℝ → Phase3 N → ℝ} (hpi : IsLiouvilleEquationSolution I K ε Φ' pi)
    {t r : ℝ} (hr : 0 < r) (hI : ball t r ⊆ I) (hsym : IsSymmetricParticles (pi t))
    (p : Phase3 l)
    (hInt_pi : Integrable
      (fun rest : Phase3 (N - l) ↦ pi t (joinPhase (le_of_lt hl) p rest)) volume)
    (hMeas_d : AEStronglyMeasurable (fun rest : Phase3 (N - l) ↦
      fderiv ℝ (fun tp : ℝ × Phase3 l ↦ pi tp.1 (joinPhase (le_of_lt hl) tp.2 rest)) (t, p))
      volume)
    {bound : Phase3 (N - l) → ℝ} (hb_int : Integrable bound volume)
    (hb : ∀ᵐ rest ∂volume, ∀ tp ∈ ball (t, p) r,
      ‖fderiv ℝ (fun tp' : ℝ × Phase3 l ↦ pi tp'.1 (joinPhase (le_of_lt hl) tp'.2 rest)) tp‖ ≤
        bound rest)
    (hInt_tail_x : ∀ m : Fin (N - l), Integrable (fun rest : Phase3 (N - l) ↦
      fderiv ℝ (fun r' ↦ pi t (joinPhase (le_of_lt hl) p (r', rest.2))) rest.1
        (Pi.single m (rest.2 m))) volume)
    (hInt_tail_u : ∀ m : Fin (N - l), Integrable (fun rest : Phase3 (N - l) ↦
      fderiv ℝ (fun w ↦ pi t (joinPhase (le_of_lt hl) p (rest.1, w))) rest.2
        (Pi.single m (pairForce K ε Φ' (joinPhase (le_of_lt hl) p rest).1
          ⟨l + m.1, by omega⟩))) volume)
    (hInt_cross : ∀ (j : Fin l) (α : Fin 3), Integrable (fun rest : Phase3 (N - l) ↦
      (K / ε) * (Φ' (‖p.1 j - rest.1 ⟨0, by omega⟩‖ / ε) / ‖p.1 j - rest.1 ⟨0, by omega⟩‖) *
        (rest.1 ⟨0, by omega⟩ α - p.1 j α) *
        fderiv ℝ (fun v ↦ pi t (joinPhase (le_of_lt hl) (p.1, v) rest)) p.2
          (Pi.single j (EuclideanSpace.single α (1 : ℝ)))) volume) :
    deriv (fun τ ↦ piMarginal (le_of_lt hl) (pi τ) p) t +
        liouvilleOp K ε Φ' (piMarginal (le_of_lt hl) (pi t)) p =
      -((N - l : ℕ) : ℝ) * (K / ε) * ∫ yw : Space3 × Space3,
        ∑ j : Fin l, ∑ α : Fin 3,
          Φ' (‖p.1 j - yw.1‖ / ε) * ((yw.1 α - p.1 j α) / ‖yw.1 - p.1 j‖) *
            fderiv ℝ (fun v ↦ piMarginal hl (pi t) (appendParticle (p.1, v) yw)) p.2
              (Pi.single j (EuclideanSpace.single α (1 : ℝ))) := by
  have hlN : l ≤ N := le_of_lt hl
  obtain ⟨hdiff, hpde⟩ := (isLiouvilleEquationSolution_iff I K ε Φ' pi).mp hpi
  have htI : t ∈ I := hI (mem_ball_self hr)
  have hpi_diff (P : Phase3 N) : DifferentiableAt ℝ (pi t) P :=
    ((hdiff t htI P).hasFDerivAt.comp P
      ((hasFDerivAt_const t P).prodMk (hasFDerivAt_id P))).differentiableAt
  have hJ := hasFDerivAt_piMarginal_joint hlN hdiff hr hI p hInt_pi hMeas_d hb_int hb
  let F (rest : Phase3 (N - l)) (tp : ℝ × Phase3 l) := pi tp.1 (joinPhase hlN tp.2 rest)
  have hF_int : Integrable (fun rest ↦ fderiv ℝ (F rest) (t, p)) volume :=
    hb_int.mono' hMeas_d (hb.mono fun _ h ↦ h (t, p) (mem_ball_self hr))
  have hF_diff (rest) : DifferentiableAt ℝ (F rest) (t, p) := by
    change DifferentiableAt ℝ
      ((Function.uncurry pi) ∘ fun tp' ↦ (tp'.1, joinPhase hlN tp'.2 rest)) (t, p)
    exact ((hdiff t htI _).hasFDerivAt.comp (t, p)
      (hasFDerivAt_joinPhase_joint hlN rest (t, p))).differentiableAt
  have hdt_slice (rest) : deriv (fun τ ↦ pi τ (joinPhase hlN p rest)) t =
      fderiv ℝ (F rest) (t, p) (1, 0) := by
    have hd0 : HasDerivAt (fun τ ↦ pi τ (joinPhase hlN p rest))
        (fderiv ℝ (F rest) (t, p) (1, 0)) t :=
      (HasFDerivAt.comp_hasDerivAt t (hF_diff rest).hasFDerivAt
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    exact hd0.deriv
  have hx_slice (rest) (w : Config3 l) : fderiv ℝ (fun q ↦ pi t (joinPhase hlN (q, p.2) rest))
      p.1 w = fderiv ℝ (F rest) (t, p) (0, (w, 0)) := by
    rw [show (fun q ↦ pi t (joinPhase hlN (q, p.2) rest)) =
      F rest ∘ fun q' ↦ (t, (q', p.2)) from rfl,
      ((hF_diff rest).hasFDerivAt.comp p.1 (hasFDerivAt_tpPos t p p.1)).fderiv]; rfl
  have hu_slice (rest) (w : Config3 l) : fderiv ℝ (fun v ↦ pi t (joinPhase hlN (p.1, v) rest))
      p.2 w = fderiv ℝ (F rest) (t, p) (0, (0, w)) := by
    rw [show (fun v ↦ pi t (joinPhase hlN (p.1, v) rest)) =
      F rest ∘ fun v' ↦ (t, (p.1, v')) from rfl,
      ((hF_diff rest).hasFDerivAt.comp p.2 (hasFDerivAt_tpVel t p p.2)).fderiv]; rfl
  have hdt_eq : deriv (fun τ ↦ piMarginal hlN (pi τ) p) t =
      ∫ rest : Phase3 (N - l), deriv (fun τ ↦ pi τ (joinPhase hlN p rest)) t := by
    have hd1 : HasDerivAt (fun τ ↦ piMarginal hlN (pi τ) p)
        ((∫ rest, fderiv ℝ (F rest) (t, p)) (1, 0)) t :=
      (HasFDerivAt.comp_hasDerivAt t hJ
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [hd1.deriv, ContinuousLinearMap.integral_apply hF_int]
    exact integral_congr_ae (Eventually.of_forall fun rest ↦ (hdt_slice rest).symm)
  have hpre_x_eq (j : Fin l) : (∫ rest : Phase3 (N - l),
      fderiv ℝ (fun q ↦ pi t (joinPhase hlN (q, p.2) rest)) p.1 (Pi.single j (p.2 j))) =
      fderiv ℝ (fun q ↦ piMarginal hlN (pi t) (q, p.2)) p.1 (Pi.single j (p.2 j)) := by
    have hdx0 : HasFDerivAt (fun q ↦ piMarginal hlN (pi t) (q, p.2))
        ((∫ rest, fderiv ℝ (F rest) (t, p)).comp ((ContinuousLinearMap.inr ℝ ℝ (Phase3 l)).comp
          (ContinuousLinearMap.inl ℝ (Config3 l) (Config3 l)))) p.1 :=
      (HasFDerivAt.comp p.1 hJ (hasFDerivAt_tpPos t p p.1)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [hdx0.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.integral_apply hF_int]
    exact integral_congr_ae (Eventually.of_forall fun rest ↦ hx_slice rest _)
  have hpre_u_eq (j : Fin l) (w : Space3) : (∫ rest : Phase3 (N - l),
      fderiv ℝ (fun v ↦ pi t (joinPhase hlN (p.1, v) rest)) p.2 (Pi.single j w)) =
      fderiv ℝ (fun v ↦ piMarginal hlN (pi t) (p.1, v)) p.2 (Pi.single j w) := by
    have hdu0 : HasFDerivAt (fun v ↦ piMarginal hlN (pi t) (p.1, v))
        ((∫ rest, fderiv ℝ (F rest) (t, p)).comp ((ContinuousLinearMap.inr ℝ ℝ (Phase3 l)).comp
          (ContinuousLinearMap.inr ℝ (Config3 l) (Config3 l)))) p.2 :=
      (HasFDerivAt.comp p.2 hJ (hasFDerivAt_tpVel t p p.2)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [hdu0.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.integral_apply hF_int]
    exact integral_congr_ae (Eventually.of_forall fun rest ↦ hu_slice rest _)
  have hInt_dt : Integrable
      (fun rest ↦ deriv (fun τ ↦ pi τ (joinPhase hlN p rest)) t) volume := by
    simp_rw [hdt_slice]; exact (ContinuousLinearMap.apply ℝ ℝ _).integrable_comp hF_int
  have hInt_pre_x (j : Fin l) : Integrable (fun rest ↦
      fderiv ℝ (fun q ↦ pi t (joinPhase hlN (q, p.2) rest)) p.1 (Pi.single j (p.2 j))) volume := by
    simp_rw [hx_slice]; exact (ContinuousLinearMap.apply ℝ ℝ _).integrable_comp hF_int
  have hInt_pre_u (j : Fin l) : Integrable (fun rest ↦ fderiv ℝ
      (fun v ↦ pi t (joinPhase hlN (p.1, v) rest)) p.2 (Pi.single j (pairForce K ε Φ' p.1 j)))
      volume := by
    simp_rw [hu_slice]; exact (ContinuousLinearMap.apply ℝ ℝ _).integrable_comp hF_int
  let e_s (j : Fin l) (α : Fin 3) : Config3 l := Pi.single j (EuclideanSpace.single α (1 : ℝ))
  let cTerm (j : Fin l) (α : Fin 3) (y : Space3) (f : Config3 l → ℝ) : ℝ :=
    (K / ε) * (Φ' (‖p.1 j - y‖ / ε) / ‖p.1 j - y‖) * (y α - p.1 j α) * fderiv ℝ f p.2 (e_s j α)
  let crossFn (j : Fin l) (α : Fin 3) (rest : Phase3 (N - l)) : ℝ :=
    cTerm j α (rest.1 ⟨0, by omega⟩) (fun v ↦ pi t (joinPhase hlN (p.1, v) rest))
  have hcross_eq (j : Fin l) (m : Fin (N - l)) (α : Fin 3) :
      (fun rest ↦ cTerm j α (rest.1 m) (fun v ↦ pi t (joinPhase hlN (p.1, v) rest))) =
      fun rest ↦ crossFn j α (swapHeadEquiv hl m rest) := by
    ext rest; rw [swapHeadEquiv_apply]; dsimp [crossFn, cTerm]
    have hfun : (fun v ↦ pi t (joinPhase hlN (p.1, v)
        (rest.1 ∘ Equiv.swap ⟨0, by omega⟩ m, rest.2 ∘ Equiv.swap ⟨0, by omega⟩ m))) =
        fun v ↦ pi t (joinPhase hlN (p.1, v) rest) := funext fun v ↦ by
      rw [joinPhase_perm_tail hlN (Equiv.swap ⟨0, by omega⟩ m) (p.1, v) rest]; exact hsym _ _
    rw [hfun]; simp [Equiv.swap_apply_left]
  have hInt_cross_m (j : Fin l) (m : Fin (N - l)) (α : Fin 3) : Integrable
      (fun rest ↦ cTerm j α (rest.1 m) (fun v ↦ pi t (joinPhase hlN (p.1, v) rest))) volume := by
    rw [hcross_eq j m α]
    exact (measurePreserving_swapHeadEquiv hl m).integrable_comp_of_integrable (hInt_cross j α)
  have hzero_int : ∫ rest : Phase3 (N - l), (deriv (fun τ ↦ pi τ (joinPhase hlN p rest)) t +
      liouvilleOp K ε Φ' (pi t) (joinPhase hlN p rest)) = 0 := by
    simp_rw [hpde t htI _, integral_zero]
  have hp1 := integrable_finsetSum (Finset.univ : Finset (Fin l)) fun j _ ↦ hInt_pre_x j
  have hp2 := integrable_finsetSum (Finset.univ : Finset (Fin (N - l))) fun m _ ↦ hInt_tail_x m
  have hv1 := integrable_finsetSum (Finset.univ : Finset (Fin l)) fun j _ ↦ hInt_pre_u j
  have hv2 := integrable_finsetSum (Finset.univ : Finset (Fin l)) fun j _ ↦
    integrable_finsetSum (Finset.univ : Finset (Fin (N - l))) fun m _ ↦
      integrable_finsetSum (Finset.univ : Finset (Fin 3)) fun α _ ↦ hInt_cross_m j m α
  have hv3 := integrable_finsetSum (Finset.univ : Finset (Fin (N - l))) fun m _ ↦ hInt_tail_u m
  have hsplit_fun (rest : Phase3 (N - l)) : liouvilleOp K ε Φ' (pi t) (joinPhase hlN p rest) =
      (∑ j, fderiv ℝ (fun q ↦ pi t (joinPhase hlN (q, p.2) rest)) p.1 (Pi.single j (p.2 j)) +
        ∑ m, fderiv ℝ (fun r' ↦ pi t (joinPhase hlN p (r', rest.2))) rest.1
          (Pi.single m (rest.2 m))) +
      (∑ j, fderiv ℝ (fun v ↦ pi t (joinPhase hlN (p.1, v) rest)) p.2
        (Pi.single j (pairForce K ε Φ' p.1 j)) + ∑ j, ∑ m, ∑ α,
        cTerm j α (rest.1 m) (fun v ↦ pi t (joinPhase hlN (p.1, v) rest)) + ∑ m,
        fderiv ℝ (fun w ↦ pi t (joinPhase hlN p (rest.1, w))) rest.2
          (Pi.single m (pairForce K ε Φ' (joinPhase hlN p rest).1 ⟨l + m.1, by omega⟩))) := by
    rw [liouvilleOp_def, joinPhase_pos_liouville_split hlN (pi t) p rest (hpi_diff _),
      joinPhase_vel_liouville_split hlN K ε Φ' (pi t) p rest (hpi_diff _)]
  have hsum_int : deriv (fun τ ↦ piMarginal hlN (pi τ) p) t +
      (∑ j : Fin l, fderiv ℝ (fun q ↦ piMarginal hlN (pi t) (q, p.2)) p.1 (Pi.single j (p.2 j))) +
      (∑ j : Fin l, fderiv ℝ (fun v ↦ piMarginal hlN (pi t) (p.1, v)) p.2
        (Pi.single j (pairForce K ε Φ' p.1 j))) +
      (∑ j : Fin l, ∑ m : Fin (N - l), ∑ α : Fin 3, ∫ rest : Phase3 (N - l),
        cTerm j α (rest.1 m) (fun v ↦ pi t (joinPhase hlN (p.1, v) rest))) = 0 := by
    have h0 := hzero_int; simp_rw [hsplit_fun] at h0
    have h12 := integral_add hInt_dt ((hp1.add hp2).add ((hv1.add hv2).add hv3))
    have h34 := integral_add (hp1.add hp2) ((hv1.add hv2).add hv3)
    have h3 := integral_add hp1 hp2; have h4 := integral_add (hv1.add hv2) hv3
    have h4a := integral_add hv1 hv2; dsimp only [Pi.add_apply] at h12 h34 h3 h4 h4a
    rw [h12, h34, h3, h4, h4a, integral_finsetSum _ (fun j _ ↦ hInt_pre_x j),
      integral_finsetSum _ (fun m _ ↦ hInt_tail_x m),
      integral_finsetSum _ (fun j _ ↦ hInt_pre_u j),
      integral_finsetSum _ (fun m _ ↦ hInt_tail_u m),
      integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ fun m _ ↦
        integrable_finsetSum _ fun α _ ↦ hInt_cross_m j m α)] at h0
    simp_rw [integral_finsetSum _ (fun m _ ↦ integrable_finsetSum _ fun α _ ↦
      hInt_cross_m _ m α), integral_finsetSum _ (fun α _ ↦ hInt_cross_m _ _ α),
      fun m ↦ bbgky_tail_x_zero hlN hpi_diff p hInt_pi (hInt_tail_x m),
      fun m ↦ bbgky_tail_u_zero hlN K ε Φ' hpi_diff p hInt_pi (hInt_tail_u m),
      Finset.sum_const_zero, add_zero, hpre_x_eq, hpre_u_eq, ← hdt_eq] at h0
    linarith
  rw [liouvilleOp_def]
  by_cases hKε : K / ε = 0
  · dsimp only [cTerm] at hsum_int
    simp_rw [hKε, zero_mul, integral_zero, Finset.sum_const_zero, add_zero] at hsum_int
    simp_rw [hKε, mul_zero, zero_mul]; linarith
  · have hmp := measurePreserving_phaseSplitMeas hl
    have hfu_succ := fderiv_piMarginal_vel_succ_ae hl hdiff hr hI p hInt_pi hMeas_d hb_int hb
    have hb_split : ∀ᵐ yw : Space3 × Space3 ∂volume, Integrable (fun rest' : Phase3 (N - (l + 1)) ↦
        fderiv ℝ (fun v ↦ pi t (joinPhase hl (appendParticle (p.1, v) yw) rest')) p.2) volume := by
      let Lu : Config3 l →L[ℝ] ℝ × Phase3 l :=
        (ContinuousLinearMap.inr ℝ ℝ (Phase3 l)).comp (ContinuousLinearMap.inr ℝ (Config3 l) _)
      have hInt_u : Integrable (fun rest ↦
          fderiv ℝ (fun v ↦ pi t (joinPhase hlN (p.1, v) rest)) p.2) volume := by
        rw [show (fun rest ↦ fderiv ℝ (fun v ↦ pi t (joinPhase hlN (p.1, v) rest)) p.2) =
            fun rest ↦ ((ContinuousLinearMap.compL ℝ (Config3 l) (ℝ × Phase3 l) ℝ).flip Lu)
              (fderiv ℝ (F rest) (t, p)) from by ext rest w; rw [hu_slice rest w]; rfl]
        exact ((ContinuousLinearMap.compL ℝ (Config3 l) (ℝ × Phase3 l) ℝ).flip Lu).integrable_comp
          hF_int
      have heq : (fun z : (Space3 × Space3) × Phase3 (N - (l + 1)) ↦
          fderiv ℝ (fun v ↦ pi t (joinPhase hl (appendParticle (p.1, v) z.1) z.2)) p.2) =
          fun z ↦ fderiv ℝ (fun v ↦ pi t (joinPhase hlN (p.1, v) (phaseSplitMeas hl z))) p.2 := by
        ext z v; congr 1; exact congrArg (fun f ↦ fderiv ℝ f p.2)
          (funext fun v' ↦ congrArg (pi t) (joinPhase_splitHead hl (p.1, v') z.1 z.2).symm)
      have hInt_z_u : Integrable (fun z : (Space3 × Space3) × Phase3 (N - (l + 1)) ↦
          fderiv ℝ (fun v ↦ pi t (joinPhase hl (appendParticle (p.1, v) z.1) z.2)) p.2)
          (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact ((hmp.integrable_comp_emb (phaseSplitMeas hl).measurableEmbedding).mpr hInt_u).congr
          (Eventually.of_forall fun z ↦ by rw [heq]; rfl)
      exact hInt_z_u.prod_right_ae
    have hInt_z (j : Fin l) (α : Fin 3) : Integrable (fun z : (Space3 × Space3) ×
        Phase3 (N - (l + 1)) ↦ cTerm j α z.1.1 (fun v ↦
          pi t (joinPhase hl (appendParticle (p.1, v) z.1) z.2))) (volume.prod volume) := by
      have heq : (fun z : (Space3 × Space3) × Phase3 (N - (l + 1)) ↦ cTerm j α z.1.1 (fun v ↦
          pi t (joinPhase hl (appendParticle (p.1, v) z.1) z.2))) =
          fun z ↦ crossFn j α (phaseSplitMeas hl z) := by
        ext z; dsimp [crossFn, cTerm]
        change _ = cTerm j α ((splitHeadConfig hl).symm (z.1.1, z.2.1) ⟨0, _⟩)
          (fun v ↦ pi t (joinPhase hlN (p.1, v)
            ((splitHeadConfig hl).symm (z.1.1, z.2.1),
             (splitHeadConfig hl).symm (z.1.2, z.2.2))))
        rw [splitHeadConfig_symm_zero hl z.1.1 z.2.1 _ rfl, show (fun v ↦ pi t (joinPhase hl
          (appendParticle (p.1, v) z.1) z.2)) = fun v ↦ pi t (joinPhase hlN (p.1, v)
          ((splitHeadConfig hl).symm (z.1.1, z.2.1),
           (splitHeadConfig hl).symm (z.1.2, z.2.2))) from funext fun v ↦ congrArg (pi t)
            (joinPhase_splitHead hl (p.1, v) z.1 z.2).symm]
      rw [heq, ← Measure.volume_eq_prod]
      exact (hmp.integrable_comp_emb (phaseSplitMeas hl).measurableEmbedding).mpr (hInt_cross j α)
    have h_yw_eq (j : Fin l) (α : Fin 3) : (fun yw : Space3 × Space3 ↦
        ∫ rest' : Phase3 (N - (l + 1)),
          cTerm j α yw.1 (fun v ↦ pi t (joinPhase hl (appendParticle (p.1, v) yw) rest')))
        =ᵐ[volume] fun yw : Space3 × Space3 ↦ (K / ε) * (Φ' (‖p.1 j - yw.1‖ / ε) *
          ((yw.1 α - p.1 j α) / ‖yw.1 - p.1 j‖) *
          fderiv ℝ (fun v ↦ piMarginal hl (pi t) (appendParticle (p.1, v) yw)) p.2 (e_s j α)) := by
      filter_upwards [hfu_succ, hb_split] with yw hyw hint_yw
      rw [show (fun rest' : Phase3 (N - (l + 1)) ↦ cTerm j α yw.1 (fun v ↦
          pi t (joinPhase hl (appendParticle (p.1, v) yw) rest'))) = fun rest' ↦
          ((K / ε) * (Φ' (‖p.1 j - yw.1‖ / ε) * ((yw.1 α - p.1 j α) / ‖yw.1 - p.1 j‖))) *
            fderiv ℝ (fun v ↦ pi t (joinPhase hl (appendParticle (p.1, v) yw) rest')) p.2
              (e_s j α) from funext fun _ ↦ by dsimp [cTerm]; rw [norm_sub_rev (p.1 j) yw.1]; ring,
        integral_const_mul, hyw.fderiv, ContinuousLinearMap.integral_apply hint_yw, mul_assoc]
    have hInt_yw_term (j : Fin l) (α : Fin 3) : Integrable (fun yw : Space3 × Space3 ↦
        Φ' (‖p.1 j - yw.1‖ / ε) * ((yw.1 α - p.1 j α) / ‖yw.1 - p.1 j‖) *
          fderiv ℝ (fun v ↦ piMarginal hl (pi t) (appendParticle (p.1, v) yw)) p.2
            (e_s j α)) volume := by
      refine (((hInt_z j α).integral_prod_left.congr (h_yw_eq j α)).const_mul (K / ε)⁻¹).congr
        (Eventually.of_forall fun yw ↦ ?_)
      dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hKε, one_mul]
    have hcross_val (j : Fin l) (m : Fin (N - l)) (α : Fin 3) :
        (∫ rest : Phase3 (N - l),
          cTerm j α (rest.1 m) (fun v ↦ pi t (joinPhase hlN (p.1, v) rest))) =
        (K / ε) * ∫ yw : Space3 × Space3, Φ' (‖p.1 j - yw.1‖ / ε) *
          ((yw.1 α - p.1 j α) / ‖yw.1 - p.1 j‖) *
          fderiv ℝ (fun v ↦ piMarginal hl (pi t) (appendParticle (p.1, v) yw)) p.2 (e_s j α) := by
      rw [hcross_eq j m α, (measurePreserving_swapHeadEquiv hl m).integral_comp' (g := crossFn j α),
        integral_phase_split hl _ (hInt_cross j α)]
      have hrew : (fun yw : Space3 × Space3 ↦
          ∫ rest' : Phase3 (N - (l + 1)), crossFn j α (phaseSplitMeas hl (yw, rest'))) =
          fun yw : Space3 × Space3 ↦ ∫ rest' : Phase3 (N - (l + 1)),
            cTerm j α yw.1 (fun v ↦ pi t (joinPhase hl (appendParticle (p.1, v) yw) rest')) := by
        ext yw; refine integral_congr_ae (Eventually.of_forall fun rest' ↦ ?_); dsimp [crossFn]
        change cTerm j α ((splitHeadConfig hl).symm (yw.1, rest'.1) ⟨0, _⟩)
          (fun v ↦ pi t (joinPhase hlN (p.1, v)
            ((splitHeadConfig hl).symm (yw.1, rest'.1),
             (splitHeadConfig hl).symm (yw.2, rest'.2)))) = _
        rw [splitHeadConfig_symm_zero hl yw.1 rest'.1 _ rfl,
          show (fun v ↦ pi t (joinPhase hlN (p.1, v)
            ((splitHeadConfig hl).symm (yw.1, rest'.1),
             (splitHeadConfig hl).symm (yw.2, rest'.2)))) = fun v ↦ pi t (joinPhase hl
            (appendParticle (p.1, v) yw) rest') from funext fun v ↦
              congrArg (pi t) (joinPhase_splitHead hl (p.1, v) yw rest')]
      rw [hrew, integral_congr_ae (h_yw_eq j α), integral_const_mul]
    simp_rw [hcross_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum_int
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun α _ ↦ hInt_yw_term j α]
    simp_rw [integral_finsetSum _ fun α _ ↦ hInt_yw_term _ α]
    dsimp only [e_s] at hsum_int ⊢; linarith

end

end Papers.arxiv_2608_10612
