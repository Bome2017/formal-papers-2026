module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenqi Jiang, Miranda Holmes-Cerfon, "A
   modified Euler-Maruyama method to simulate a one-dimensional sticky diffusion",
   arXiv:2606.27259v1, https://arxiv.org/abs/2606.27259. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Contraction
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Order.Interval.Set.ProjIcc

import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.Splice

/-!
# Compact Sticky-Reflecting and Wentzell Spatial Operators and Semigroup Generation

This file formalizes the compact-interval spatial generator on `C([0, L], ℝ)` with sticky boundary
condition at `x = 0` and either reflecting or general Wentzell boundary condition at `x = L`,
proving domain density, the Hille--Yosida resolvent bound via an explicit variation-of-parameters
resolvent (`0 ≤ βL` for `M = 1`), and contraction / `(ω, 1)` semigroup generation proved
under standard Lean axioms (`arXiv:2606.27259v1`). Unrestricted `βL, γL : ℝ` generation is
proved in `WentzellSemigroup.lean`.

## Main declarations

* `compactHalfLaplacian`: the half-Laplacian on `C([0, L], ℝ)` with sticky condition at `0`
  and general boundary condition `αL * (1/2) * f''(L) + βL * f'(L) + γL * f(L) = 0` at `L`.
* `wentzellHalfLaplacian`: the general Wentzell specialization (`αL = 1`).
* `sbmCompactOperator`: the sticky-reflecting specialization (`αL = 0, βL = 1, γL = 0`).
* `dense_wentzellHalfLaplacian_domain`, `dense_sbmCompactOperator_domain`: domain density.
* `mem_resolventSet_wentzellHalfLaplacian_of_nonneg`,
  `norm_resolvent_wentzellHalfLaplacian_le_of_nonneg`: sharp `(max 0 (-γL), 1)` resolvent bounds
  when `0 ≤ βL`.
* `exists_semigroup_wentzellHalfLaplacian_of_nonneg`,
  `exists_contractionSemigroup_wentzellHalfLaplacian`,
  `exists_contractionSemigroup_sbmCompactOperator`: semigroup generation via Hille--Yosida.

## Source correspondence

* Section 3.5 of `main.tex` (lines 1357--1515):
  compact-interval operator setup, domain density, resolvent bounds, and semigroup generation
  supporting Proposition 3.10 and the general Wentzell boundary remark.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff NNReal

namespace Papers.arxiv_2606_27259

/-! ## Interval Extensions and Higher Derivatives on `[0, L]` -/

/-- Canonical constant extension of a continuous function on `[0, L]` to `ℝ`. -/
@[expose] def extIcc {L : ℝ} (hL : 0 < L) (f : C(Set.Icc (0 : ℝ) L, ℝ)) (x : ℝ) : ℝ :=
  f (Set.projIcc 0 L hL.le x)

@[simp] theorem extIcc_apply {L : ℝ} (hL : 0 < L) (f : C(Set.Icc (0 : ℝ) L, ℝ)) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) L) : extIcc hL f x = f ⟨x, hx⟩ := by
  simp [extIcc, Set.projIcc_of_mem hL.le hx]

@[simp] theorem extIcc_zero {L : ℝ} (hL : 0 < L) : extIcc hL 0 = 0 := by ext; simp [extIcc]
@[simp] theorem extIcc_add {L : ℝ} (hL : 0 < L) (f g : C(Set.Icc (0 : ℝ) L, ℝ)) :
    extIcc hL (f + g) = extIcc hL f + extIcc hL g := by ext; simp [extIcc]
@[simp] theorem extIcc_sub {L : ℝ} (hL : 0 < L) (f g : C(Set.Icc (0 : ℝ) L, ℝ)) :
    extIcc hL (f - g) = extIcc hL f - extIcc hL g := by ext; simp [extIcc]
@[simp] theorem extIcc_neg {L : ℝ} (hL : 0 < L) (f : C(Set.Icc (0 : ℝ) L, ℝ)) :
    extIcc hL (-f) = -extIcc hL f := by ext; simp [extIcc]
@[simp] theorem extIcc_smul {L : ℝ} (hL : 0 < L) (c : ℝ) (f : C(Set.Icc (0 : ℝ) L, ℝ)) :
    extIcc hL (c • f) = c • extIcc hL f := by ext; simp [extIcc]

private lemma continuous_extIcc {L : ℝ} (hL : 0 < L) (f : C(Set.Icc (0 : ℝ) L, ℝ)) :
    Continuous (extIcc hL f) := f.continuous.comp continuous_projIcc

private lemma completeSpace_continuousMap_Icc (L : ℝ) : CompleteSpace C(Set.Icc (0 : ℝ) L, ℝ) :=
  (ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc (0 : ℝ) L) ℝ).completeSpace

private lemma iteratedDerivWithin_iteratedDerivWithin {f : ℝ → ℝ} {s : Set ℝ} (m k : ℕ)
    (x : ℝ) :
    iteratedDerivWithin m (iteratedDerivWithin k f s) s x = iteratedDerivWithin (m + k) f s x := by
  rw [iteratedDerivWithin_eq_iterate, show iteratedDerivWithin k f s =
      (fun g => derivWithin g s)^[k] f from funext fun _ => iteratedDerivWithin_eq_iterate,
    ← Function.iterate_add_apply, ← iteratedDerivWithin_eq_iterate]

private lemma contDiff_two_of_hasDerivAt {f f' f'' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf'' : Continuous f'') : ContDiff ℝ 2 f := by
  have hd : Differentiable ℝ f := fun x => (hf x).differentiableAt
  have hd' : Differentiable ℝ f' := fun x => (hf' x).differentiableAt
  have h1 : deriv f = f' := funext fun x => (hf x).deriv
  have h2 : deriv f' = f'' := funext fun x => (hf' x).deriv
  rw [show (2 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) from rfl, contDiff_nat_iff_iteratedDeriv]
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · interval_cases m
    · simpa [iteratedDeriv_zero] using hd.continuous
    · simpa [iteratedDeriv_one, h1] using hd'.continuous
    · rwa [show iteratedDeriv 2 f = f'' by rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2]]
  · interval_cases m <;> [simpa [iteratedDeriv_zero] using hd;
      simpa [iteratedDeriv_one, h1] using hd']

private lemma hasDerivWithinAt_Icc_zero_and_one {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 L)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) L) :
    HasDerivWithinAt f (iteratedDerivWithin 1 f (Set.Icc 0 L) x) (Set.Icc 0 L) x ∧
      HasDerivWithinAt (iteratedDerivWithin 1 f (Set.Icc 0 L))
        (iteratedDerivWithin 2 f (Set.Icc 0 L) x) (Set.Icc 0 L) x :=
  ⟨by simpa [iteratedDerivWithin_zero, iteratedDerivWithin_one] using
      ((hf.differentiableOn_iteratedDerivWithin (m := 0) (by norm_num)
        (uniqueDiffOn_Icc hL)) x hx).hasDerivWithinAt,
   by have h := ((hf.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
        (uniqueDiffOn_Icc hL)) x hx).hasDerivWithinAt
      rwa [← iteratedDerivWithin_succ] at h⟩

/-! ## Compact-Interval Spatial Operators -/

/-- The domain of the half-Laplacian on `C([0, L], ℝ)` with sticky condition at `0` and
general boundary condition `αL * (1/2) * f''(L) + βL * f'(L) + γL * f(L) = 0` at `L`. -/
@[expose] def compactHalfLaplacianDomain (L κ αL βL γL : ℝ) (hL : 0 < L) :
    Submodule ℝ C(Set.Icc (0 : ℝ) L, ℝ) where
  carrier := {f | ContDiffOn ℝ 2 (extIcc hL f) (Set.Icc 0 L) ∧
    iteratedDerivWithin 1 (extIcc hL f) (Set.Icc 0 L) 0 =
      κ * iteratedDerivWithin 2 (extIcc hL f) (Set.Icc 0 L) 0 ∧
    αL * ((1 / 2 : ℝ) * iteratedDerivWithin 2 (extIcc hL f) (Set.Icc 0 L) L) +
      βL * iteratedDerivWithin 1 (extIcc hL f) (Set.Icc 0 L) L +
      γL * f ⟨L, Set.right_mem_Icc.mpr hL.le⟩ = 0}
  zero_mem' := ⟨by rw [extIcc_zero]; exact contDiffOn_const (c := (0 : ℝ)), by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨hf, hf0, hfL⟩ ⟨hg, hg0, hgL⟩
    have dadd {m : ℕ} (hm : (m : WithTop ℕ∞) ≤ 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) L) :
        iteratedDerivWithin m (extIcc hL (f + g)) (Set.Icc 0 L) x =
          iteratedDerivWithin m (extIcc hL f) (Set.Icc 0 L) x +
            iteratedDerivWithin m (extIcc hL g) (Set.Icc 0 L) x := by
      rw [extIcc_add]; exact iteratedDerivWithin_add hx (uniqueDiffOn_Icc hL)
        ((hf.contDiffWithinAt hx).of_le hm) ((hg.contDiffWithinAt hx).of_le hm)
    refine ⟨by rw [extIcc_add]; exact hf.add hg, ?_, ?_⟩
    · rw [dadd one_le_two (Set.left_mem_Icc.mpr hL.le),
        dadd le_rfl (Set.left_mem_Icc.mpr hL.le), hf0, hg0]; ring
    · rw [dadd one_le_two (Set.right_mem_Icc.mpr hL.le),
        dadd le_rfl (Set.right_mem_Icc.mpr hL.le), ContinuousMap.add_apply]
      linear_combination hfL + hgL
  smul_mem' := by
    rintro c f ⟨hf, hf0, hfL⟩
    have ds (m : ℕ) (x : ℝ) : iteratedDerivWithin m (extIcc hL (c • f)) (Set.Icc 0 L) x =
        c * iteratedDerivWithin m (extIcc hL f) (Set.Icc 0 L) x := by
      rw [extIcc_smul]; exact iteratedDerivWithin_const_smul_field c (extIcc hL f)
    refine ⟨by rw [extIcc_smul]; exact hf.const_smul c, by rw [ds 1 0, ds 2 0, hf0]; ring,
      by rw [ds 1 L, ds 2 L, ContinuousMap.smul_apply, smul_eq_mul]; linear_combination c * hfL⟩

/-- The half-Laplacian `(1/2) f''` on `C([0, L], ℝ)` with sticky condition at `0` and general
boundary condition `αL * (1/2) * f''(L) + βL * f'(L) + γL * f(L) = 0` at `L`. -/
@[expose] def compactHalfLaplacian (L κ αL βL γL : ℝ) (hL : 0 < L) :
    C(Set.Icc (0 : ℝ) L, ℝ) →ₗ.[ℝ] C(Set.Icc (0 : ℝ) L, ℝ) where
  domain := compactHalfLaplacianDomain L κ αL βL γL hL
  toFun :=
    { toFun := fun f =>
        ⟨fun x => (1 / 2 : ℝ) * iteratedDerivWithin 2 (extIcc hL f.1) (Set.Icc 0 L) x.1,
          (continuousOn_const.mul
            (f.2.1.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL))).comp_continuous
            continuous_subtype_val fun x => x.2⟩
      map_add' := fun f g => by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, Submodule.coe_add, extIcc_add]
        rw [iteratedDerivWithin_add x.2 (uniqueDiffOn_Icc hL) (f.2.1.contDiffWithinAt x.2)
          (g.2.1.contDiffWithinAt x.2)]; ring
      map_smul' := fun c f => by
        ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, SetLike.val_smul,
          extIcc_smul, RingHom.id_apply, smul_eq_mul]
        rw [iteratedDerivWithin_const_smul_field]; ring }

/-- The Wentzell half-Laplacian on `C([0, L], ℝ)` with sticky condition at `0` and general
Wentzell boundary condition `(1/2) * f''(L) + βL * f'(L) + γL * f(L) = 0` at `L`. -/
@[expose] def wentzellHalfLaplacian (L κ βL γL : ℝ) (hL : 0 < L) :
    C(Set.Icc (0 : ℝ) L, ℝ) →ₗ.[ℝ] C(Set.Icc (0 : ℝ) L, ℝ) := compactHalfLaplacian L κ 1 βL γL hL

/-- The sticky-reflecting spatial generator on `C([0, L], ℝ)` with sticky boundary condition
`f'(0) = κ * f''(0)` and reflecting boundary condition `f'(L) = 0`. -/
@[expose] def sbmCompactOperator (L κ : ℝ) (hL : 0 < L) :
    C(Set.Icc (0 : ℝ) L, ℝ) →ₗ.[ℝ] C(Set.Icc (0 : ℝ) L, ℝ) := compactHalfLaplacian L κ 0 1 0 hL

theorem mem_compactHalfLaplacian_domain_iff (L κ αL βL γL : ℝ) (hL : 0 < L)
    (f : C(Set.Icc (0 : ℝ) L, ℝ)) :
    f ∈ (compactHalfLaplacian L κ αL βL γL hL).domain ↔
      ContDiffOn ℝ 2 (extIcc hL f) (Set.Icc 0 L) ∧
        iteratedDerivWithin 1 (extIcc hL f) (Set.Icc 0 L) 0 =
          κ * iteratedDerivWithin 2 (extIcc hL f) (Set.Icc 0 L) 0 ∧
        αL * ((1 / 2 : ℝ) * iteratedDerivWithin 2 (extIcc hL f) (Set.Icc 0 L) L) +
          βL * iteratedDerivWithin 1 (extIcc hL f) (Set.Icc 0 L) L +
          γL * f ⟨L, Set.right_mem_Icc.mpr hL.le⟩ = 0 := Iff.rfl

theorem mem_wentzellHalfLaplacian_domain_iff (L κ βL γL : ℝ) (hL : 0 < L)
    (f : C(Set.Icc (0 : ℝ) L, ℝ)) :
    f ∈ (wentzellHalfLaplacian L κ βL γL hL).domain ↔
      ContDiffOn ℝ 2 (extIcc hL f) (Set.Icc 0 L) ∧
        iteratedDerivWithin 1 (extIcc hL f) (Set.Icc 0 L) 0 =
          κ * iteratedDerivWithin 2 (extIcc hL f) (Set.Icc 0 L) 0 ∧
        (1 / 2 : ℝ) * iteratedDerivWithin 2 (extIcc hL f) (Set.Icc 0 L) L +
          βL * iteratedDerivWithin 1 (extIcc hL f) (Set.Icc 0 L) L +
          γL * f ⟨L, Set.right_mem_Icc.mpr hL.le⟩ = 0 := by
  simp [wentzellHalfLaplacian, mem_compactHalfLaplacian_domain_iff]

theorem mem_sbmCompactOperator_domain_iff (L κ : ℝ) (hL : 0 < L) (f : C(Set.Icc (0 : ℝ) L, ℝ)) :
    f ∈ (sbmCompactOperator L κ hL).domain ↔
      ContDiffOn ℝ 2 (extIcc hL f) (Set.Icc 0 L) ∧
        iteratedDerivWithin 1 (extIcc hL f) (Set.Icc 0 L) 0 =
          κ * iteratedDerivWithin 2 (extIcc hL f) (Set.Icc 0 L) 0 ∧
        iteratedDerivWithin 1 (extIcc hL f) (Set.Icc 0 L) L = 0 := by
  simp [sbmCompactOperator, mem_compactHalfLaplacian_domain_iff]

@[simp] theorem compactHalfLaplacian_apply {L κ αL βL γL : ℝ} {hL : 0 < L}
    (f : (compactHalfLaplacian L κ αL βL γL hL).domain) (x : Set.Icc (0 : ℝ) L) :
    compactHalfLaplacian L κ αL βL γL hL f x =
      (1 / 2 : ℝ) * iteratedDerivWithin 2 (extIcc hL f.1) (Set.Icc 0 L) x.1 := rfl

@[simp] theorem wentzellHalfLaplacian_apply {L κ βL γL : ℝ} {hL : 0 < L}
    (f : (wentzellHalfLaplacian L κ βL γL hL).domain) (x : Set.Icc (0 : ℝ) L) :
    wentzellHalfLaplacian L κ βL γL hL f x =
      (1 / 2 : ℝ) * iteratedDerivWithin 2 (extIcc hL f.1) (Set.Icc 0 L) x.1 := rfl

@[simp] theorem sbmCompactOperator_apply {L κ : ℝ} {hL : 0 < L}
    (f : (sbmCompactOperator L κ hL).domain) (x : Set.Icc (0 : ℝ) L) :
    sbmCompactOperator L κ hL f x =
      (1 / 2 : ℝ) * iteratedDerivWithin 2 (extIcc hL f.1) (Set.Icc 0 L) x.1 := rfl

theorem mem_compactHalfLaplacian_of_contDiffOn {L κ αL βL γL : ℝ} {hL : 0 < L}
    {f : C(Set.Icc (0 : ℝ) L, ℝ)} {g : ℝ → ℝ} (heq : ∀ x ∈ Set.Icc (0 : ℝ) L, extIcc hL f x = g x)
    (hg : ContDiffOn ℝ 2 g (Set.Icc 0 L))
    (h0 : iteratedDerivWithin 1 g (Set.Icc 0 L) 0 = κ * iteratedDerivWithin 2 g (Set.Icc 0 L) 0)
    (hLbc : αL * ((1 / 2 : ℝ) * iteratedDerivWithin 2 g (Set.Icc 0 L) L) +
      βL * iteratedDerivWithin 1 g (Set.Icc 0 L) L + γL * g L = 0) :
    f ∈ (compactHalfLaplacian L κ αL βL γL hL).domain := by
  have d1 := iteratedDerivWithin_congr (n := 1) heq
  have d2 := iteratedDerivWithin_congr (n := 2) heq
  have h0m := Set.left_mem_Icc.mpr hL.le; have hLm := Set.right_mem_Icc.mpr hL.le
  refine ⟨hg.congr heq, by rw [d1 h0m, d2 h0m]; exact h0,
    by rw [d1 hLm, d2 hLm, ← extIcc_apply hL f hLm, heq L hLm]; exact hLbc⟩

/-! ## Domain Density -/

private lemma derivs_sub_taylor_at (P : ℝ → ℝ) (hP : ContDiff ℝ ⊤ P) (x0 a b : ℝ) :
    let q := fun x => a * (x - x0) + (b / 2) * (x - x0) ^ 2
    deriv (fun x => P x - q x) x0 = deriv P x0 - a ∧
      deriv (deriv (fun x => P x - q x)) x0 = deriv (deriv P) x0 - b := by
  intro q
  have hqd : ∀ x, HasDerivAt q (a + b * (x - x0)) x := fun x => by
    have h1 : HasDerivAt (fun t => a * (t - x0)) a x := by
      simpa using ((hasDerivAt_id x).sub_const x0).const_mul a
    have h2 : HasDerivAt (fun t => (b / 2) * (t - x0) ^ 2) (b * (x - x0)) x := by
      refine ((((hasDerivAt_id x).sub_const x0).pow 2).const_mul (b / 2)).congr_deriv ?_
      simp; ring
    exact h1.add h2
  have hPq : ∀ x, HasDerivAt (fun t => P t - q t) (deriv P x - (a + b * (x - x0))) x :=
    fun x => ((hP.differentiable (by simp)).differentiableAt.hasDerivAt).sub (hqd x)
  have hPq' : HasDerivAt (fun x => deriv P x - (a + b * (x - x0))) (deriv (deriv P) x0 - b) x0 := by
    have hPd : HasDerivAt (deriv P) (deriv (deriv P) x0) x0 := by
      have h := ((hP.differentiable_iteratedDeriv 1 (by simp)) x0).hasDerivAt
      rwa [iteratedDeriv_one] at h
    exact hPd.sub (by simpa using (((hasDerivAt_id x0).sub_const x0).const_mul b).const_add a)
  refine ⟨by rw [(hPq x0).deriv]; ring, ?_⟩
  rw [show deriv (fun x => P x - q x) = fun x => deriv P x - (a + b * (x - x0)) from
    funext fun x => (hPq x).deriv]; exact hPq'.deriv

private theorem dense_compactHalfLaplacian_domain {L κ αL βL γL : ℝ} (hL : 0 < L)
    (hbc : αL ≠ 0 ∨ βL ≠ 0) :
    Dense ((compactHalfLaplacian L κ αL βL γL hL).domain : Set C(Set.Icc (0 : ℝ) L, ℝ)) := by
  rw [Metric.dense_iff]; intro g ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 L g (ε / 2) (half_pos hε)
  let P : ℝ → ℝ := fun x => p.eval x
  have hP : ContDiff ℝ ⊤ P := by simpa [P, Polynomial.aeval_def] using p.contDiff_aeval (𝕜 := ℝ) ⊤
  let p0' := deriv P 0; let p0'' := deriv (deriv P) 0
  let pL := P L; let pL' := deriv P L; let pL'' := deriv (deriv P) L
  let c1 : ℝ := if αL = 0 then pL' + (γL / βL) * pL else pL'
  let c2 : ℝ := if αL = 0 then pL'' else pL'' + (2 * γL / αL) * pL
  let q0 : ℝ → ℝ := fun x => p0' * (x - 0) + (p0'' / 2) * (x - 0) ^ 2
  let qL : ℝ → ℝ := fun x => c1 * (x - L) + (c2 / 2) * (x - L) ^ 2
  let M : ℝ := |p0'| + |p0''| / 2 + |c1| + |c2| / 2 + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := min (L / 4) (min 1 (ε / (8 * M)))
  have hδ : 0 < δ := lt_min (by linarith) (lt_min one_pos (by positivity))
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε / (8 * M) := (min_le_right _ _).trans (min_le_right _ _)
  let b : ℝ → ℝ := fun x => TauCeti.spliceCutoff ((2 / δ) * x)
  have hbC : ContDiff ℝ 2 b :=
    (TauCeti.contDiff_spliceCutoff (n := 2)).comp (contDiff_const.mul contDiff_id)
  have hb_one : ∀ x, |x| ≤ δ / 2 → b x = 1 := fun x hx => by
    apply TauCeti.spliceCutoff_eq_one; rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / δ)]
    calc (2 / δ) * |x| ≤ (2 / δ) * (δ / 2) := by gcongr
      _ = 1 := by field_simp
  have hb_zero : ∀ x, δ ≤ |x| → b x = 0 := fun x hx => by
    apply TauCeti.spliceCutoff_eq_zero; rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / δ)]
    calc (2 : ℝ) = (2 / δ) * δ := by field_simp
      _ ≤ (2 / δ) * |x| := by gcongr
  let F : ℝ → ℝ := fun x => P x - q0 x * b x - qL x * b (L - x)
  have hFC : ContDiff ℝ 2 F :=
    (hP.of_le le_top).sub ((by fun_prop : ContDiff ℝ 2 q0).mul hbC) |>.sub
      ((by fun_prop : ContDiff ℝ 2 qL).mul (hbC.comp (contDiff_const.sub contDiff_id)))
  let f : C(Set.Icc (0 : ℝ) L, ℝ) := ⟨fun x => F x.1, hFC.continuous.comp continuous_subtype_val⟩
  have hnhds0 : F =ᶠ[𝓝 0] fun x => P x - q0 x := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ)] with x hx
    rw [Metric.mem_ball, Real.dist_0_eq_abs] at hx
    have := abs_sub_abs_le_abs_sub L x; rw [abs_of_pos hL] at this
    simp [F, hb_one x hx.le,
      hb_zero (L - x) (by linarith [min_le_left (L / 4) (min 1 (ε / (8 * M)))])]
  have hnhdsL : F =ᶠ[𝓝 L] fun x => P x - qL x := by
    filter_upwards [Metric.ball_mem_nhds L (half_pos hδ)] with x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have h1 : |L| - |x| ≤ |x - L| := by have := abs_sub_abs_le_abs_sub L x; rwa [abs_sub_comm]
    rw [abs_of_pos hL] at h1
    simp [F, hb_zero x (by linarith [min_le_left (L / 4) (min 1 (ε / (8 * M)))]),
      hb_one (L - x) (by rw [abs_sub_comm]; exact hx.le)]
  have hs := uniqueDiffOn_Icc hL
  have id_at {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) L) :
      iteratedDerivWithin 1 F (Set.Icc 0 L) x = deriv F x ∧
        iteratedDerivWithin 2 F (Set.Icc 0 L) x = deriv (deriv F) x :=
    ⟨by rw [iteratedDerivWithin_eq_iteratedDeriv hs (hFC.contDiffAt.of_le one_le_two) hx,
        iteratedDeriv_one],
     by rw [iteratedDerivWithin_eq_iteratedDeriv hs hFC.contDiffAt hx,
        iteratedDeriv_succ, iteratedDeriv_one]⟩
  have hf_mem : f ∈ (compactHalfLaplacian L κ αL βL γL hL).domain := by
    refine mem_compactHalfLaplacian_of_contDiffOn (fun x hx => by rw [extIcc_apply hL f hx]; rfl)
      hFC.contDiffOn ?_ ?_
    · have hd0 := derivs_sub_taylor_at P hP 0 p0' p0''
      rw [(id_at (Set.left_mem_Icc.mpr hL.le)).1, (id_at (Set.left_mem_Icc.mpr hL.le)).2,
        hnhds0.deriv_eq, hnhds0.deriv.deriv_eq]; dsimp only [q0] at *; rw [hd0.1, hd0.2]
      simp [p0', p0'']
    · have hdL := derivs_sub_taylor_at P hP L c1 c2
      have hFL : F L = pL := by simpa [qL, pL] using hnhdsL.eq_of_nhds
      rw [(id_at (Set.right_mem_Icc.mpr hL.le)).1, (id_at (Set.right_mem_Icc.mpr hL.le)).2,
        hnhdsL.deriv_eq, hnhdsL.deriv.deriv_eq, hFL]; dsimp only [qL] at *; rw [hdL.1, hdL.2]
      by_cases hα : αL = 0
      · have hβ : βL ≠ 0 := hbc.resolve_left (not_not.mpr hα)
        simp [c1, c2, hα, pL', pL'']; field_simp; ring
      · simp [c1, c2, hα, pL', pL'']; field_simp; ring
  refine ⟨f, ?_, hf_mem⟩
  have hq_bound (a d y s : ℝ) (hs_le : δ ≤ |s| → b s = 0) (hy_eq : |y| = |s|)
      (hMle : |a| + |d| / 2 ≤ M) : |(a * y + (d / 2) * y ^ 2) * b s| ≤ ε / 8 := by
    by_cases hsd : δ ≤ |s|
    · rw [hs_le hsd, mul_zero, abs_zero]; positivity
    · push Not at hsd
      have hy : |y| ≤ δ := hy_eq.symm ▸ hsd.le
      have hy2 : |y| ^ 2 ≤ δ := (pow_le_pow_left₀ (abs_nonneg y) hy 2).trans
        (by rw [sq]; simpa using mul_le_mul_of_nonneg_left hδ1 hδ.le)
      calc |(a * y + (d / 2) * y ^ 2) * b s| = |a * y + (d / 2) * y ^ 2| * |b s| := abs_mul _ _
        _ ≤ (|a| * |y| + |d / 2| * |y| ^ 2) * 1 := by
          gcongr
          · exact (abs_add_le _ _).trans (by simp [abs_mul, abs_pow])
          · rw [abs_of_nonneg (TauCeti.spliceCutoff_nonneg _)]; exact TauCeti.spliceCutoff_le_one _
        _ ≤ (|a| + |d| / 2) * δ := by
          rw [mul_one, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
          nlinarith [abs_nonneg a, abs_nonneg d]
        _ ≤ M * (ε / (8 * M)) := mul_le_mul hMle hδε hδ.le hM.le
        _ = ε / 8 := by field_simp
  have hfp : ‖f - p.toContinuousMapOn (Set.Icc 0 L)‖ ≤ ε / 4 := by
    rw [ContinuousMap.norm_le _ (by positivity)]; rintro ⟨x, hx⟩; change |F x - P x| ≤ ε / 4
    have hq0b : |q0 x * b x| ≤ ε / 8 := by
      simpa [q0, sub_zero] using hq_bound p0' p0'' x x (hb_zero x) rfl
        (by dsimp [M]; linarith [abs_nonneg c1, abs_nonneg c2])
    have hqLb : |qL x * b (L - x)| ≤ ε / 8 := by
      simpa [qL] using hq_bound c1 c2 (x - L) (L - x) (hb_zero (L - x)) (abs_sub_comm x L)
        (by dsimp [M]; linarith [abs_nonneg p0', abs_nonneg p0''])
    rw [show F x - P x = -(q0 x * b x) - qL x * b (L - x) by dsimp [F]; ring]
    calc |-(q0 x * b x) - qL x * b (L - x)| ≤ |q0 x * b x| + |qL x * b (L - x)| := by
          simpa [abs_neg] using abs_sub (-(q0 x * b x)) (qL x * b (L - x))
      _ ≤ ε / 8 + ε / 8 := add_le_add hq0b hqLb
      _ = ε / 4 := by ring
  calc dist f g = ‖f - g‖ := dist_eq_norm f g
    _ ≤ ‖f - p.toContinuousMapOn (Set.Icc 0 L)‖ +
          ‖p.toContinuousMapOn (Set.Icc 0 L) - g‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 4 + ε / 2 := add_lt_add_of_le_of_lt hfp hp
    _ < ε := by linarith

/-- The domain of `wentzellHalfLaplacian` is dense in `C([0, L], ℝ)`. -/
theorem dense_wentzellHalfLaplacian_domain (L κ βL γL : ℝ) (hL : 0 < L) :
    Dense ((wentzellHalfLaplacian L κ βL γL hL).domain : Set C(Set.Icc (0 : ℝ) L, ℝ)) :=
  dense_compactHalfLaplacian_domain hL (Or.inl one_ne_zero)

/-- The domain of `sbmCompactOperator` is dense in `C([0, L], ℝ)`. -/
theorem dense_sbmCompactOperator_domain (L κ : ℝ) (hL : 0 < L) :
    Dense ((sbmCompactOperator L κ hL).domain : Set C(Set.Icc (0 : ℝ) L, ℝ)) :=
  dense_compactHalfLaplacian_domain hL (Or.inr one_ne_zero)

/-! ## Maximum Principle and Explicit Resolvent -/

private lemma secondDeriv_nonpos_of_isMaxOn_left_deriv_zero {L : ℝ} (hL : 0 < L)
    {f f' f'' : ℝ → ℝ} (hmax : IsMaxOn f (Set.Icc 0 L) 0)
    (hf'c : ContinuousOn f' (Set.Icc 0 L)) (hf''c : ContinuousOn f'' (Set.Icc 0 L))
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivWithinAt f (f' x) (Set.Icc 0 L) x ∧
      HasDerivWithinAt f' (f'' x) (Set.Icc 0 L) x) (hf'0 : f' 0 = 0) : f'' 0 ≤ 0 := by
  by_contra hpos; push Not at hpos
  obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (continuousWithinAt_const.eventually_lt (hf''c 0 (Set.left_mem_Icc.mpr hL.le)) hpos)
  let d := min L (δ / 2); have hdpos : 0 < d := lt_min hL (half_pos hδpos)
  have hdL : d ≤ L := min_le_left _ _
  have hdδ : d < δ := (min_le_right _ _).trans_lt (half_lt_self hδpos)
  have hf'pos : ∀ t ∈ Set.Ioc 0 d, 0 < f' t := fun t ⟨ht0, htd⟩ => by
    have hIcc : Set.Icc 0 t ⊆ Set.Icc 0 L := Set.Icc_subset_Icc_right (htd.trans hdL)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f' f'' ht0 (hf'c.mono hIcc) fun c hc =>
      (hd c ⟨hc.1.le, hc.2.le.trans (htd.trans hdL)⟩).2.hasDerivAt
        (Icc_mem_nhds hc.1 (hc.2.trans_le (htd.trans hdL)))
    have hc_pos : 0 < f'' c := hδsub ⟨by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hc.1]
      exact hc.2.trans_le (htd.trans hdδ.le), ⟨hc.1.le, hc.2.le.trans (htd.trans hdL)⟩⟩
    rw [hf'0, sub_zero, sub_zero] at hslope
    have : f' t / t * t = f'' c * t := congrArg (· * t) hslope.symm
    rw [div_mul_cancel₀ _ ht0.ne'] at this; rw [this]; exact mul_pos hc_pos ht0
  have hIcc : Set.Icc 0 d ⊆ Set.Icc 0 L := Set.Icc_subset_Icc_right hdL
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hdpos
    (fun x hx => (hd x (hIcc hx)).1.continuousWithinAt.mono hIcc)
    (fun c hc => (hd c (hIcc (Set.Ioo_subset_Icc_self hc))).1.hasDerivAt
      (Icc_mem_nhds hc.1 (hc.2.trans_le hdL)))
  have hfc := hf'pos c ⟨hc.1, hc.2.le⟩
  have hle : (f d - f 0) / (d - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax ⟨hdpos.le, hdL⟩)) (sub_pos.mpr hdpos).le
  linarith

private lemma secondDeriv_nonpos_of_isMaxOn_right_deriv_zero {L : ℝ} (hL : 0 < L)
    {f f' f'' : ℝ → ℝ} (hmax : IsMaxOn f (Set.Icc 0 L) L)
    (hf'c : ContinuousOn f' (Set.Icc 0 L)) (hf''c : ContinuousOn f'' (Set.Icc 0 L))
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivWithinAt f (f' x) (Set.Icc 0 L) x ∧
      HasDerivWithinAt f' (f'' x) (Set.Icc 0 L) x) (hf'L : f' L = 0) : f'' L ≤ 0 := by
  have hmaps : Set.MapsTo (fun x => L - x) (Set.Icc 0 L) (Set.Icc 0 L) :=
    fun x hx => ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  simpa using secondDeriv_nonpos_of_isMaxOn_left_deriv_zero hL
    (f := fun x => f (L - x)) (f' := fun x => -f' (L - x)) (f'' := fun x => f'' (L - x))
    (fun x hx => by simpa using hmax (hmaps hx))
    (hf'c.comp (continuous_const.sub continuous_id).continuousOn hmaps).neg
    (hf''c.comp (continuous_const.sub continuous_id).continuousOn hmaps) (fun x hx => by
      have hsub := (hasDerivWithinAt_id x (Set.Icc 0 L)).const_sub L
      exact ⟨by simpa [Function.comp_def] using (hd (L - x) (hmaps hx)).1.comp x hsub hmaps,
        ((((hd (L - x) (hmaps hx)).2.comp x hsub hmaps).const_mul (-1 : ℝ)).congr
          (fun _ _ => by dsimp [Function.comp_def]; ring)
          (by dsimp [Function.comp_def]; ring)).congr_deriv (by ring)⟩)
    (by simp [hf'L])

/-- Growth rate parameter for the boundary condition at `L`. -/
@[expose] def compactGrowthRate (αL γL : ℝ) : ℝ := if 0 < αL then max 0 (-γL / αL) else 0

@[simp] lemma compactGrowthRate_nonneg (αL γL : ℝ) : 0 ≤ compactGrowthRate αL γL := by
  unfold compactGrowthRate; split_ifs; exacts [le_max_left _ _, le_rfl]

@[simp] lemma compactGrowthRate_one (γL : ℝ) : compactGrowthRate 1 γL = max 0 (-γL) := by
  simp [compactGrowthRate]

@[simp] lemma compactGrowthRate_zero (γL : ℝ) : compactGrowthRate 0 γL = 0 := by
  simp [compactGrowthRate]

private lemma maxPrinciple_oneSide {L κ αL βL γL : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hα : 0 ≤ αL) (hβ : 0 ≤ βL) (hbc : 0 < αL ∨ (0 < βL ∧ 0 ≤ γL))
    {f : (compactHalfLaplacian L κ αL βL γL hL).domain}
    {lam : ℝ} (hlam : compactGrowthRate αL γL < lam) :
    ∀ x : Set.Icc (0 : ℝ) L,
      (lam - compactGrowthRate αL γL) * f.1 x ≤
        ‖lam • f.1 - compactHalfLaplacian L κ αL βL γL hL f‖ := by
  let gr := compactGrowthRate αL γL
  have hgr : 0 ≤ gr := compactGrowthRate_nonneg αL γL
  have hlw : 0 < lam - gr := sub_pos.mpr hlam
  let F := extIcc hL f.1
  let F' := iteratedDerivWithin 1 F (Set.Icc 0 L)
  let F'' := iteratedDerivWithin 2 F (Set.Icc 0 L)
  have hs := uniqueDiffOn_Icc hL
  have hFc : ContinuousOn F (Set.Icc 0 L) := f.2.1.continuousOn
  have hf'c : ContinuousOn F' (Set.Icc 0 L) := f.2.1.continuousOn_iteratedDerivWithin one_le_two hs
  have hf''c : ContinuousOn F'' (Set.Icc 0 L) := f.2.1.continuousOn_iteratedDerivWithin le_rfl hs
  have hd : ∀ x ∈ Set.Icc (0 : ℝ) L,
      HasDerivWithinAt F (F' x) (Set.Icc 0 L) x ∧ HasDerivWithinAt F' (F'' x) (Set.Icc 0 L) x :=
    fun x hx => hasDerivWithinAt_Icc_zero_and_one hL f.2.1 hx
  obtain ⟨x0, hx0mem, hx0max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hL.le) hFc
  have hmem (x : Set.Icc (0 : ℝ) L) : f.1 x ≤ F x0 := by
    rw [← extIcc_apply hL f.1 x.2]; exact hx0max x.2
  by_cases hx0_pos : 0 < F x0
  swap
  · push Not at hx0_pos
    intro x
    exact (mul_nonpos_of_nonneg_of_nonpos hlw.le ((hmem x).trans hx0_pos)).trans (norm_nonneg _)
  · have hdd_bound : (1 / 2 : ℝ) * F'' x0 ≤ gr * F x0 := by
      rcases eq_or_lt_of_le hx0mem.1 with hx0_zero | hx0_gt0
      · have hx0max0 : IsMaxOn F (Set.Icc 0 L) 0 := hx0_zero ▸ hx0max
        have hF0pos : 0 < F 0 := hx0_zero ▸ hx0_pos
        have hIcc : Set.Icc (0 : ℝ) L ∈ 𝓝[Set.Ici 0] 0 := Icc_mem_nhdsGE hL
        have hmaxIci : IsLocalMaxOn F (Set.Ici 0) 0 :=
          Filter.eventually_of_mem hIcc fun _ hy => hx0max0 hy
        have hf'0 : F' 0 ≤ 0 := hmaxIci.hasDerivWithinAt_Ici_nonpos
          ((hd 0 (Set.left_mem_Icc.mpr hL.le)).1.mono_of_mem_nhdsWithin hIcc)
        have hbc0 : F' 0 = κ * F'' 0 := f.2.2.1
        have hF''0 : F'' 0 ≤ 0 := by
          rcases eq_or_lt_of_le hκ with rfl | hκpos
          · rw [zero_mul] at hbc0
            exact secondDeriv_nonpos_of_isMaxOn_left_deriv_zero hL hx0max0 hf'c hf''c hd hbc0
          · nlinarith
        rw [← hx0_zero]; nlinarith [mul_nonneg hgr hF0pos.le]
      · rcases eq_or_lt_of_le hx0mem.2 with hx0_L | hx0_ltL
        · have hx0maxL : IsMaxOn F (Set.Icc 0 L) L := by simpa [hx0_L] using hx0max
          have hIcc : Set.Icc (0 : ℝ) L ∈ 𝓝[Set.Iic L] L := Icc_mem_nhdsLE hL
          have hmaxIic : IsLocalMaxOn F (Set.Iic L) L :=
            Filter.eventually_of_mem hIcc fun _ hy => hx0maxL hy
          have hf'L : 0 ≤ F' L := hmaxIic.hasDerivWithinAt_Iic_nonneg
            ((hd L (Set.right_mem_Icc.mpr hL.le)).1.mono_of_mem_nhdsWithin hIcc)
          have hbcL : αL * ((1 / 2 : ℝ) * F'' L) + βL * F' L + γL * F L = 0 := by
            simpa [F, F', F'', extIcc_apply hL f.1 (Set.right_mem_Icc.mpr hL.le)] using f.2.2.2
          rw [hx0_L]; have hFLpos : 0 < F L := hx0_L ▸ hx0_pos
          rcases eq_or_lt_of_le hα with rfl | hαpos
          · obtain ⟨hβpos, hγnn⟩ := hbc.resolve_left (lt_irrefl 0)
            have hβf' : βL * F' L = 0 := by
              nlinarith [mul_nonneg hβpos.le hf'L, mul_nonneg hγnn hFLpos.le]
            have hF''L := secondDeriv_nonpos_of_isMaxOn_right_deriv_zero hL hx0maxL hf'c hf''c hd
              ((mul_eq_zero.mp hβf').resolve_left hβpos.ne')
            nlinarith [mul_nonneg hgr hFLpos.le]
          · have h1 : αL * ((1 / 2 : ℝ) * F'' L) ≤ -γL * F L := by nlinarith [mul_nonneg hβ hf'L]
            have hdiv : (1 / 2 : ℝ) * F'' L ≤ (-γL / αL) * F L := by
              rw [show (-γL / αL) * F L = (-γL * F L) / αL by ring]
              exact (le_div_iff₀ hαpos).mpr (by linarith)
            exact hdiv.trans (mul_le_mul_of_nonneg_right
              (by simp [gr, compactGrowthRate, hαpos]) hFLpos.le)
        · have hIcc : Set.Icc 0 L ∈ 𝓝 x0 := Icc_mem_nhds hx0_gt0 hx0_ltL
          have hf_at : ContDiffAt ℝ 2 F x0 := f.2.1.contDiffAt hIcc
          have hdd := TauCeti.deriv_deriv_nonpos_of_isLocalMax hf_at.continuousAt
            (Filter.eventually_of_mem hIcc fun _ hy => hx0max hy)
          rw [show F'' x0 = deriv (deriv F) x0 by
            rw [show F'' x0 = iteratedDerivWithin 2 F (Set.Icc 0 L) x0 from rfl,
              iteratedDerivWithin_eq_iteratedDeriv hs hf_at hx0mem, iteratedDeriv_succ,
              iteratedDeriv_one]]
          nlinarith [mul_nonneg hgr hx0_pos.le]
    have hgx0 : (lam - gr) * F x0 ≤ ‖lam • f.1 - compactHalfLaplacian L κ αL βL γL hL f‖ := by
      have hev : (lam • f.1 - compactHalfLaplacian L κ αL βL γL hL f) ⟨x0, hx0mem⟩ =
          lam * F x0 - (1 / 2 : ℝ) * F'' x0 := by simp [F, F'', extIcc_apply hL f.1 hx0mem]
      have hbd := ContinuousMap.apply_le_norm
        (lam • f.1 - compactHalfLaplacian L κ αL βL γL hL f) ⟨x0, hx0mem⟩
      rw [hev] at hbd; linarith
    exact fun x => (mul_le_mul_of_nonneg_left (hmem x) hlw.le).trans hgx0

private lemma maxPrinciple_compactHalfLaplacian {L κ αL βL γL : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hα : 0 ≤ αL) (hβ : 0 ≤ βL) (hbc : 0 < αL ∨ (0 < βL ∧ 0 ≤ γL))
    {f : (compactHalfLaplacian L κ αL βL γL hL).domain}
    {lam : ℝ} (hlam : compactGrowthRate αL γL < lam) :
    ‖f.1‖ ≤ (lam - compactGrowthRate αL γL)⁻¹ *
      ‖lam • f.1 - compactHalfLaplacian L κ αL βL γL hL f‖ := by
  have hlw : 0 < lam - compactGrowthRate αL γL := sub_pos.mpr hlam
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x; rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, (le_inv_mul_iff₀ hlw).mpr (maxPrinciple_oneSide hL hκ hα hβ hbc hlam x)⟩
  have hneg := maxPrinciple_oneSide hL hκ hα hβ hbc (f := -f) hlam x
  have heq : lam • (-f).1 - compactHalfLaplacian L κ αL βL γL hL (-f) =
      -(lam • f.1 - compactHalfLaplacian L κ αL βL γL hL f) := by
    rw [Submodule.coe_neg, smul_neg, LinearPMap.map_neg]; abel
  rw [heq, norm_neg] at hneg
  exact neg_le.mp ((le_inv_mul_iff₀ hlw).mpr hneg)

private def resInt {L : ℝ} (hL : 0 < L) (trig : ℝ → ℝ) (μ : ℝ)
    (g : C(Set.Icc (0 : ℝ) L, ℝ)) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, trig (μ * t) * extIcc hL g t

private def resFp {L : ℝ} (hL : 0 < L) (μ : ℝ) (g : C(Set.Icc (0 : ℝ) L, ℝ)) (x : ℝ) : ℝ :=
  (2 / μ) * (Real.cosh (μ * x) * resInt hL Real.sinh μ g x -
    Real.sinh (μ * x) * resInt hL Real.cosh μ g x)

private def resFp' {L : ℝ} (hL : 0 < L) (μ : ℝ) (g : C(Set.Icc (0 : ℝ) L, ℝ)) (x : ℝ) : ℝ :=
  2 * (Real.sinh (μ * x) * resInt hL Real.sinh μ g x -
    Real.cosh (μ * x) * resInt hL Real.cosh μ g x)

private lemma hasDerivAt_resInt {L : ℝ} (hL : 0 < L) {trig : ℝ → ℝ} (htrig : Continuous trig)
    (μ : ℝ) (g : C(Set.Icc (0 : ℝ) L, ℝ)) (x : ℝ) :
    HasDerivAt (resInt hL trig μ g) (trig (μ * x) * extIcc hL g x) x := by
  have hc : Continuous (fun t : ℝ => trig (μ * t) * extIcc hL g t) :=
    (htrig.comp (continuous_const.mul continuous_id)).mul (continuous_extIcc hL g)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma hasDerivAt_resFp {L : ℝ} (hL : 0 < L) {μ : ℝ} (hμ : μ ≠ 0)
    (g : C(Set.Icc (0 : ℝ) L, ℝ)) (x : ℝ) : HasDerivAt (resFp hL μ g) (resFp' hL μ g x) x := by
  refine (((((hasDerivAt_id x).const_mul μ).cosh.mul
    (hasDerivAt_resInt hL Real.continuous_sinh μ g x)).sub
    (((hasDerivAt_id x).const_mul μ).sinh.mul
    (hasDerivAt_resInt hL Real.continuous_cosh μ g x))).const_mul (2 / μ)).congr_deriv ?_
  dsimp [resFp']; field_simp [hμ]; ring

private lemma hasDerivAt_resFp' {L : ℝ} (hL : 0 < L) {μ lam : ℝ} (_hμ : μ ≠ 0)
    (hμsq : μ ^ 2 = 2 * lam) (g : C(Set.Icc (0 : ℝ) L, ℝ)) (x : ℝ) :
    HasDerivAt (resFp' hL μ g) (2 * lam * resFp hL μ g x - 2 * extIcc hL g x) x := by
  refine (((((hasDerivAt_id x).const_mul μ).sinh.mul
    (hasDerivAt_resInt hL Real.continuous_sinh μ g x)).sub
    (((hasDerivAt_id x).const_mul μ).cosh.mul
    (hasDerivAt_resInt hL Real.continuous_cosh μ g x))).const_mul 2).congr_deriv ?_
  have hcs' : Real.sinh (μ * x) ^ 2 - Real.cosh (μ * x) ^ 2 = -1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (μ * x)]
  dsimp [resFp]
  calc 2 * (Real.cosh (μ * x) * (μ * 1) * resInt hL Real.sinh μ g x +
          Real.sinh (μ * x) * (Real.sinh (μ * x) * extIcc hL g x) -
        (Real.sinh (μ * x) * (μ * 1) * resInt hL Real.cosh μ g x +
          Real.cosh (μ * x) * (Real.cosh (μ * x) * extIcc hL g x)))
      = μ ^ 2 * ((2 / μ) * (Real.cosh (μ * x) * resInt hL Real.sinh μ g x -
          Real.sinh (μ * x) * resInt hL Real.cosh μ g x)) +
        2 * (Real.sinh (μ * x) ^ 2 - Real.cosh (μ * x) ^ 2) * extIcc hL g x := by
          field_simp [_hμ]; ring
    _ = 2 * lam * ((2 / μ) * (Real.cosh (μ * x) * resInt hL Real.sinh μ g x -
          Real.sinh (μ * x) * resInt hL Real.cosh μ g x)) - 2 * extIcc hL g x := by
          rw [hμsq, hcs']; ring

private lemma resInt_add {L : ℝ} (hL : 0 < L) {trig : ℝ → ℝ} (htrig : Continuous trig) (μ : ℝ)
    (g₁ g₂ : C(Set.Icc (0 : ℝ) L, ℝ)) (x : ℝ) :
    resInt hL trig μ (g₁ + g₂) x = resInt hL trig μ g₁ x + resInt hL trig μ g₂ x := by
  have hi (g : C(Set.Icc (0 : ℝ) L, ℝ)) :
      IntervalIntegrable (fun t => trig (μ * t) * extIcc hL g t) volume 0 x :=
    ((htrig.comp (continuous_const.mul continuous_id)).mul
      (continuous_extIcc hL g)).intervalIntegrable 0 x
  simp only [resInt, extIcc_add, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add (hi g₁) (hi g₂)

private lemma resInt_smul {L : ℝ} (hL : 0 < L) (trig : ℝ → ℝ) (μ c : ℝ)
    (g : C(Set.Icc (0 : ℝ) L, ℝ)) (x : ℝ) :
    resInt hL trig μ (c • g) x = c * resInt hL trig μ g x := by
  simp only [resInt, extIcc_smul, Pi.smul_apply, smul_eq_mul]
  rw [show (fun t => trig (μ * t) * (c * extIcc hL g t)) =
    fun t => c * (trig (μ * t) * extIcc hL g t) from funext fun _ => by ring]
  exact intervalIntegral.integral_const_mul c _

private def resU0 (μ x : ℝ) : ℝ := Real.sinh (μ * x)
private def resU0' (μ x : ℝ) : ℝ := μ * Real.cosh (μ * x)
private def resU1 (κ μ x : ℝ) : ℝ := Real.cosh (μ * x) + κ * μ * Real.sinh (μ * x)
private def resU1' (κ lam μ x : ℝ) : ℝ := μ * Real.sinh (μ * x) + 2 * κ * lam * Real.cosh (μ * x)
private def resDenom (L κ αL βL γL lam : ℝ) : ℝ :=
  let μ := Real.sqrt (2 * lam)
  αL * (lam * resU1 κ μ L) + βL * resU1' κ lam μ L + γL * resU1 κ μ L
private def resF1 {L : ℝ} (hL : 0 < L) (κ lam : ℝ) (g : C(Set.Icc (0 : ℝ) L, ℝ)) (x : ℝ) : ℝ :=
  resFp hL (Real.sqrt (2 * lam)) g x -
    (2 * κ / Real.sqrt (2 * lam)) * g ⟨0, Set.left_mem_Icc.mpr hL.le⟩ *
      resU0 (Real.sqrt (2 * lam)) x
private def resF1' {L : ℝ} (hL : 0 < L) (κ lam : ℝ) (g : C(Set.Icc (0 : ℝ) L, ℝ)) (x : ℝ) : ℝ :=
  resFp' hL (Real.sqrt (2 * lam)) g x -
    (2 * κ / Real.sqrt (2 * lam)) * g ⟨0, Set.left_mem_Icc.mpr hL.le⟩ *
      resU0' (Real.sqrt (2 * lam)) x
private def resNum {L : ℝ} (hL : 0 < L) (κ αL βL γL lam : ℝ)
    (g : C(Set.Icc (0 : ℝ) L, ℝ)) : ℝ :=
  αL * (lam * resF1 hL κ lam g L - g ⟨L, Set.right_mem_Icc.mpr hL.le⟩) +
    βL * resF1' hL κ lam g L + γL * resF1 hL κ lam g L
private def resFun {L : ℝ} (hL : 0 < L) (κ αL βL γL lam : ℝ)
    (g : C(Set.Icc (0 : ℝ) L, ℝ)) (x : ℝ) : ℝ :=
  resF1 hL κ lam g x - (resNum hL κ αL βL γL lam g / resDenom L κ αL βL γL lam) *
    resU1 κ (Real.sqrt (2 * lam)) x
private def resFun' {L : ℝ} (hL : 0 < L) (κ αL βL γL lam : ℝ)
    (g : C(Set.Icc (0 : ℝ) L, ℝ)) (x : ℝ) : ℝ :=
  resF1' hL κ lam g x - (resNum hL κ αL βL γL lam g / resDenom L κ αL βL γL lam) *
    resU1' κ lam (Real.sqrt (2 * lam)) x

private lemma resDenom_pos {L κ αL βL γL lam : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ)
    (hα : 0 ≤ αL) (hβ : 0 ≤ βL) (hbc : 0 < αL ∨ (0 < βL ∧ 0 ≤ γL))
    (hlam : compactGrowthRate αL γL < lam) : 0 < resDenom L κ αL βL γL lam := by
  have hlampos := (compactGrowthRate_nonneg αL γL).trans_lt hlam
  set μ := Real.sqrt (2 * lam); have hμpos : 0 < μ := Real.sqrt_pos.mpr (by positivity)
  have hu1L : 0 < resU1 κ μ L := by
    dsimp [resU1]; linarith [Real.cosh_pos (μ * L),
      mul_nonneg (mul_nonneg hκ hμpos.le) (Real.sinh_nonneg_iff.mpr (mul_pos hμpos hL).le)]
  have hu1'L : 0 < resU1' κ lam μ L := by
    dsimp [resU1']; linarith [mul_pos hμpos (Real.sinh_pos_iff.mpr (mul_pos hμpos hL)),
      mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hκ) hlampos.le) (Real.cosh_pos (μ * L)).le]
  dsimp [resDenom]; rcases hbc with hαpos | ⟨hβpos, hγnn⟩
  · have hωge : -γL / αL ≤ compactGrowthRate αL γL := by simp [compactGrowthRate, hαpos]
    have hαγ : 0 < αL * lam + γL := by
      have := (div_lt_iff₀ hαpos).mp (hωge.trans_lt hlam); linarith
    nlinarith [mul_pos hαγ hu1L, mul_nonneg hβ hu1'L.le]
  · nlinarith [mul_nonneg hα (mul_nonneg hlampos.le hu1L.le),
      mul_nonneg hγnn hu1L.le, mul_pos hβpos hu1'L]

private lemma resFun_add {L : ℝ} (hL : 0 < L) (κ αL βL γL lam : ℝ)
    (g₁ g₂ : C(Set.Icc (0 : ℝ) L, ℝ)) (x : ℝ) :
    resFun hL κ αL βL γL lam (g₁ + g₂) x =
      resFun hL κ αL βL γL lam g₁ x + resFun hL κ αL βL γL lam g₂ x := by
  simp only [resFun, resNum, resF1, resF1', resFp, resFp', resInt_add hL Real.continuous_sinh,
    resInt_add hL Real.continuous_cosh, ContinuousMap.add_apply]; ring

private lemma resFun_smul {L : ℝ} (hL : 0 < L) (κ αL βL γL lam c : ℝ)
    (g : C(Set.Icc (0 : ℝ) L, ℝ)) (x : ℝ) :
    resFun hL κ αL βL γL lam (c • g) x = c * resFun hL κ αL βL γL lam g x := by
  simp only [resFun, resNum, resF1, resF1', resFp, resFp', resInt_smul,
    ContinuousMap.smul_apply, smul_eq_mul]; ring

private lemma resFun_hasDerivAt {L : ℝ} (hL : 0 < L) {κ αL βL γL lam : ℝ}
    (hlampos : 0 < lam) (g : C(Set.Icc (0 : ℝ) L, ℝ)) (x : ℝ) :
    HasDerivAt (resFun hL κ αL βL γL lam g) (resFun' hL κ αL βL γL lam g x) x := by
  set μ := Real.sqrt (2 * lam); have hμpos : 0 < μ := Real.sqrt_pos.mpr (by positivity)
  have hμsq : μ ^ 2 = 2 * lam := Real.sq_sqrt (by positivity)
  have hu0d : HasDerivAt (resU0 μ) (resU0' μ x) x :=
    (((hasDerivAt_id x).const_mul μ).sinh).congr_deriv (by dsimp [resU0']; ring)
  have hu1d : HasDerivAt (resU1 κ μ) (resU1' κ lam μ x) x := by
    refine ((((hasDerivAt_id x).const_mul μ).cosh).add
      ((((hasDerivAt_id x).const_mul μ).sinh).const_mul (κ * μ))).congr_deriv ?_
    dsimp [resU1']
    calc Real.sinh (μ * x) * (μ * 1) + κ * μ * (Real.cosh (μ * x) * (μ * 1))
        = μ * Real.sinh (μ * x) + κ * μ ^ 2 * Real.cosh (μ * x) := by ring
      _ = _ := by rw [hμsq]; ring
  exact ((hasDerivAt_resFp hL hμpos.ne' g x).sub (hu0d.const_mul _)).sub (hu1d.const_mul _)

private lemma resFun'_hasDerivAt {L : ℝ} (hL : 0 < L) {κ αL βL γL lam : ℝ}
    (hlampos : 0 < lam) (g : C(Set.Icc (0 : ℝ) L, ℝ)) (x : ℝ) :
    HasDerivAt (resFun' hL κ αL βL γL lam g)
      (2 * lam * resFun hL κ αL βL γL lam g x - 2 * extIcc hL g x) x := by
  set μ := Real.sqrt (2 * lam); have hμpos : 0 < μ := Real.sqrt_pos.mpr (by positivity)
  have hμsq : μ ^ 2 = 2 * lam := Real.sq_sqrt (by positivity)
  have hu0'd : HasDerivAt (resU0' μ) (2 * lam * resU0 μ x) x := by
    refine ((((hasDerivAt_id x).const_mul μ).cosh).const_mul μ).congr_deriv ?_
    dsimp [resU0]; calc μ * (Real.sinh (μ * x) * (μ * 1)) = μ ^ 2 * Real.sinh (μ * x) := by ring
      _ = _ := by rw [hμsq]
  have hu1'd : HasDerivAt (resU1' κ lam μ) (2 * lam * resU1 κ μ x) x := by
    refine (((((hasDerivAt_id x).const_mul μ).sinh).const_mul μ).add
      ((((hasDerivAt_id x).const_mul μ).cosh).const_mul (2 * κ * lam))).congr_deriv ?_
    dsimp [resU1]
    calc μ * (Real.cosh (μ * x) * (μ * 1)) + 2 * κ * lam * (Real.sinh (μ * x) * (μ * 1))
        = μ ^ 2 * Real.cosh (μ * x) + 2 * lam * (κ * μ * Real.sinh (μ * x)) := by ring
      _ = 2 * lam * (Real.cosh (μ * x) + κ * μ * Real.sinh (μ * x)) := by rw [hμsq]; ring
  have hf1' : HasDerivAt (resF1' hL κ lam g)
      (2 * lam * resF1 hL κ lam g x - 2 * extIcc hL g x) x := by
    refine ((hasDerivAt_resFp' hL hμpos.ne' hμsq g x).sub (hu0'd.const_mul _)).congr_deriv ?_
    dsimp [resF1]; ring
  refine (hf1'.sub (hu1'd.const_mul _)).congr_deriv ?_; dsimp [resFun]; ring

private lemma resFun_contDiff {L : ℝ} (hL : 0 < L) (κ αL βL γL lam : ℝ)
    (hlampos : 0 < lam) (g : C(Set.Icc (0 : ℝ) L, ℝ)) : ContDiff ℝ 2 (resFun hL κ αL βL γL lam g) :=
  contDiff_two_of_hasDerivAt (resFun_hasDerivAt hL hlampos g) (resFun'_hasDerivAt hL hlampos g)
    ((continuous_const.mul (continuous_iff_continuousAt.mpr fun x =>
      (resFun_hasDerivAt hL hlampos g x).continuousAt)).sub
      (continuous_const.mul (continuous_extIcc hL g)))

private def resCM {L : ℝ} (hL : 0 < L) (κ αL βL γL lam : ℝ) (hlampos : 0 < lam)
    (g : C(Set.Icc (0 : ℝ) L, ℝ)) : C(Set.Icc (0 : ℝ) L, ℝ) :=
  ⟨fun x => resFun hL κ αL βL γL lam g x.1,
    (resFun_contDiff hL κ αL βL γL lam hlampos g).continuous.comp continuous_subtype_val⟩

private lemma resFun_iteratedDerivWithin_two {L : ℝ} (hL : 0 < L) (κ αL βL γL lam : ℝ)
    (hlampos : 0 < lam) (g : C(Set.Icc (0 : ℝ) L, ℝ)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) L) :
    iteratedDerivWithin 2 (resFun hL κ αL βL γL lam g) (Set.Icc 0 L) x =
      2 * lam * resFun hL κ αL βL γL lam g x - 2 * extIcc hL g x := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL)
    (resFun_contDiff hL κ αL βL γL lam hlampos g).contDiffAt hx, iteratedDeriv_succ,
    iteratedDeriv_one, show deriv (resFun hL κ αL βL γL lam g) = resFun' hL κ αL βL γL lam g from
      funext fun y => (resFun_hasDerivAt hL hlampos g y).deriv,
    (resFun'_hasDerivAt hL hlampos g x).deriv]

private lemma resCM_mem_domain {L κ αL βL γL lam : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ)
    (hα : 0 ≤ αL) (hβ : 0 ≤ βL) (hbc : 0 < αL ∨ (0 < βL ∧ 0 ≤ γL))
    (hlam : compactGrowthRate αL γL < lam) (g : C(Set.Icc (0 : ℝ) L, ℝ)) :
    resCM hL κ αL βL γL lam ((compactGrowthRate_nonneg αL γL).trans_lt hlam) g ∈
      (compactHalfLaplacian L κ αL βL γL hL).domain := by
  have hlampos := (compactGrowthRate_nonneg αL γL).trans_lt hlam
  have hdenom := resDenom_pos hL hκ hα hβ hbc hlam
  have h0m := Set.left_mem_Icc.mpr hL.le; have hLm := Set.right_mem_Icc.mpr hL.le
  have d1 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) L) :
      iteratedDerivWithin 1 (resFun hL κ αL βL γL lam g) (Set.Icc 0 L) x =
        resFun' hL κ αL βL γL lam g x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL)
      ((resFun_contDiff hL κ αL βL γL lam hlampos g).contDiffAt.of_le one_le_two) hx,
      iteratedDeriv_one, (resFun_hasDerivAt hL hlampos g x).deriv]
  refine mem_compactHalfLaplacian_of_contDiffOn (fun x hx => by rw [extIcc_apply hL _ hx]; rfl)
    (resFun_contDiff hL κ αL βL γL lam hlampos g).contDiffOn ?_ ?_
  · rw [d1 h0m, resFun_iteratedDerivWithin_two hL κ αL βL γL lam hlampos g h0m,
      extIcc_apply hL g h0m]
    set μ := Real.sqrt (2 * lam); have hμne : μ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp [resFun, resFun', resF1, resF1']
    simp only [resFp, resFp', resInt, resU0, resU0', resU1, resU1',
      intervalIntegral.integral_same, mul_zero, sub_zero, Real.sinh_zero, Real.cosh_zero, mul_one]
    field_simp [hμne]; ring
  · rw [d1 hLm, resFun_iteratedDerivWithin_two hL κ αL βL γL lam hlampos g hLm,
      extIcc_apply hL g hLm]
    have h1 : αL * (1 / 2 * (2 * lam * resFun hL κ αL βL γL lam g L - 2 * g ⟨L, hLm⟩)) +
        βL * resFun' hL κ αL βL γL lam g L + γL * resFun hL κ αL βL γL lam g L =
        resNum hL κ αL βL γL lam g - (resNum hL κ αL βL γL lam g / resDenom L κ αL βL γL lam) *
          resDenom L κ αL βL γL lam := by dsimp [resFun, resFun', resNum, resDenom]; ring
    rw [h1, div_mul_cancel₀ _ hdenom.ne', sub_self]

private lemma resCM_rightInv {L κ αL βL γL lam : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ)
    (hα : 0 ≤ αL) (hβ : 0 ≤ βL) (hbc : 0 < αL ∨ (0 < βL ∧ 0 ≤ γL))
    (hlam : compactGrowthRate αL γL < lam) (g : C(Set.Icc (0 : ℝ) L, ℝ)) :
    lam • resCM hL κ αL βL γL lam ((compactGrowthRate_nonneg αL γL).trans_lt hlam) g -
      compactHalfLaplacian L κ αL βL γL hL ⟨_, resCM_mem_domain hL hκ hα hβ hbc hlam g⟩ = g := by
  have hlampos := (compactGrowthRate_nonneg αL γL).trans_lt hlam; ext x
  have heq : Set.EqOn (extIcc hL (resCM hL κ αL βL γL lam hlampos g))
      (resFun hL κ αL βL γL lam g) (Set.Icc 0 L) := fun y hy => by rw [extIcc_apply hL _ hy]; rfl
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
    compactHalfLaplacian_apply]
  rw [iteratedDerivWithin_congr heq x.2,
    resFun_iteratedDerivWithin_two hL κ αL βL γL lam hlampos g x.2, extIcc_apply hL g x.2]
  change lam * resFun hL κ αL βL γL lam g x.1 -
    1 / 2 * (2 * lam * resFun hL κ αL βL γL lam g x.1 - 2 * g x) = g x; ring

private def explicitResolvent {L κ αL βL γL : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hα : 0 ≤ αL) (hβ : 0 ≤ βL) (hbc : 0 < αL ∨ (0 < βL ∧ 0 ≤ γL))
    {lam : ℝ} (hlam : compactGrowthRate αL γL < lam) :
    C(Set.Icc (0 : ℝ) L, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) L, ℝ) :=
  let Lmap : C(Set.Icc (0 : ℝ) L, ℝ) →ₗ[ℝ] C(Set.Icc (0 : ℝ) L, ℝ) :=
    { toFun := resCM hL κ αL βL γL lam ((compactGrowthRate_nonneg αL γL).trans_lt hlam)
      map_add' := fun g₁ g₂ => by ext x; exact resFun_add hL κ αL βL γL lam g₁ g₂ x.1
      map_smul' := fun c g => by ext x; exact resFun_smul hL κ αL βL γL lam c g x.1 }
  LinearMap.mkContinuous Lmap (lam - compactGrowthRate αL γL)⁻¹ fun g => by
    simpa [Lmap, resCM_rightInv hL hκ hα hβ hbc hlam g] using
      maxPrinciple_compactHalfLaplacian hL hκ hα hβ hbc
        (f := ⟨_, resCM_mem_domain hL hκ hα hβ hbc hlam g⟩) hlam

private theorem isResolventAt_compactHalfLaplacian {L κ αL βL γL : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hα : 0 ≤ αL) (hβ : 0 ≤ βL) (hbc : 0 < αL ∨ (0 < βL ∧ 0 ≤ γL))
    {lam : ℝ} (hlam : compactGrowthRate αL γL < lam) :
    LinearPMap.IsResolventAt (compactHalfLaplacian L κ αL βL γL hL) lam
      (explicitResolvent hL hκ hα hβ hbc hlam) := by
  have hmem : ∀ g, explicitResolvent hL hκ hα hβ hbc hlam g ∈
      (compactHalfLaplacian L κ αL βL γL hL).domain := resCM_mem_domain hL hκ hα hβ hbc hlam
  have hright : ∀ g, lam • explicitResolvent hL hκ hα hβ hbc hlam g -
      compactHalfLaplacian L κ αL βL γL hL ⟨_, hmem g⟩ = g := resCM_rightInv hL hκ hα hβ hbc hlam
  refine ⟨hmem, hright, fun f => ?_⟩
  let d : (compactHalfLaplacian L κ αL βL γL hL).domain :=
    ⟨explicitResolvent hL hκ hα hβ hbc hlam
      (lam • f.1 - compactHalfLaplacian L κ αL βL γL hL f), hmem _⟩ - f
  have hdiff : lam • d.1 - compactHalfLaplacian L κ αL βL γL hL d = 0 := by
    have hr := hright (lam • f.1 - compactHalfLaplacian L κ αL βL γL hL f)
    have hmap := (compactHalfLaplacian L κ αL βL γL hL).map_sub
      ⟨_, hmem (lam • f.1 - compactHalfLaplacian L κ αL βL γL hL f)⟩ f
    change lam • (_ - f.1) - _ = 0; rw [hmap, smul_sub]
    calc _ = (lam • _ - compactHalfLaplacian L κ αL βL γL hL ⟨_, hmem _⟩) -
          (lam • f.1 - compactHalfLaplacian L κ αL βL γL hL f) := by abel
      _ = 0 := by rw [hr, sub_self]
  have hnorm := maxPrinciple_compactHalfLaplacian hL hκ hα hβ hbc (f := d) hlam
  rw [hdiff, norm_zero, mul_zero] at hnorm
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))

private theorem norm_resolvent_compactHalfLaplacian_le {L κ αL βL γL : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hα : 0 ≤ αL) (hβ : 0 ≤ βL) (hbc : 0 < αL ∨ (0 < βL ∧ 0 ≤ γL))
    {lam : ℝ} (hlam : compactGrowthRate αL γL < lam) :
    ‖LinearPMap.resolvent (compactHalfLaplacian L κ αL βL γL hL) lam‖ ≤
      (lam - compactGrowthRate αL γL)⁻¹ := by
  rw [LinearPMap.resolvent_eq_of_isResolventAt
    (isResolventAt_compactHalfLaplacian hL hκ hα hβ hbc hlam)]
  dsimp only [explicitResolvent]
  exact LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr (sub_pos.mpr hlam).le) _

/-- Every real `λ > max 0 (-γL)` lies in the resolvent set of `wentzellHalfLaplacian`
when `0 ≤ βL`. -/
theorem mem_resolventSet_wentzellHalfLaplacian_of_nonneg {L κ βL γL : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hβ : 0 ≤ βL) {lam : ℝ} (hlam : max 0 (-γL) < lam) :
    lam ∈ LinearPMap.resolventSet (wentzellHalfLaplacian L κ βL γL hL) :=
  (isResolventAt_compactHalfLaplacian hL hκ zero_le_one hβ (Or.inl one_pos)
    (by simpa using hlam)).mem_resolventSet

/-- Hille--Yosida resolvent bound `(λ - max 0 (-γL))⁻¹` for `wentzellHalfLaplacian`
when `0 ≤ βL`. -/
theorem norm_resolvent_wentzellHalfLaplacian_le_of_nonneg {L κ βL γL : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hβ : 0 ≤ βL) {lam : ℝ} (hlam : max 0 (-γL) < lam) :
    ‖LinearPMap.resolvent (wentzellHalfLaplacian L κ βL γL hL) lam‖ ≤ (lam - max 0 (-γL))⁻¹ := by
  simpa [wentzellHalfLaplacian] using norm_resolvent_compactHalfLaplacian_le hL hκ zero_le_one hβ
    (Or.inl one_pos) (by simpa using hlam)

/-- Every positive `λ` lies in the resolvent set of `sbmCompactOperator`. -/
theorem mem_resolventSet_sbmCompactOperator {L κ : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) {lam : ℝ} (hlam : 0 < lam) :
    lam ∈ LinearPMap.resolventSet (sbmCompactOperator L κ hL) :=
  (isResolventAt_compactHalfLaplacian hL hκ le_rfl zero_le_one (Or.inr ⟨one_pos, le_rfl⟩)
    (by simpa using hlam)).mem_resolventSet

/-- Hille--Yosida contraction resolvent bound for `sbmCompactOperator`. -/
theorem norm_resolvent_sbmCompactOperator_le {L κ : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) {lam : ℝ} (hlam : 0 < lam) :
    ‖LinearPMap.resolvent (sbmCompactOperator L κ hL) lam‖ ≤ lam⁻¹ := by
  simpa [sbmCompactOperator] using norm_resolvent_compactHalfLaplacian_le hL hκ le_rfl zero_le_one
    (Or.inr ⟨one_pos, le_rfl⟩) (by simpa using hlam)

/-! ## Semigroup Generation via Hille--Yosida -/

/-- Existence of a strongly continuous semigroup on `C([0, L], ℝ)` generated by
`compactHalfLaplacian` with growth bound `(compactGrowthRate αL γL, 1)`. -/
theorem exists_semigroup_compactHalfLaplacian {L κ αL βL γL : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hα : 0 ≤ αL) (hβ : 0 ≤ βL) (hbc : 0 < αL ∨ (0 < βL ∧ 0 ≤ γL)) :
    ∃ S : TauCeti.Semigroups.StronglyContinuousSemigroup C(Set.Icc (0 : ℝ) L, ℝ),
      S.generator = compactHalfLaplacian L κ αL βL γL hL ∧
        S.HasGrowthBound (compactGrowthRate αL γL) 1 := by
  let : CompleteSpace C(Set.Icc (0 : ℝ) L, ℝ) := completeSpace_continuousMap_Icc L
  have hne : αL ≠ 0 ∨ βL ≠ 0 := by
    rcases hbc with h | ⟨h, _⟩ <;> [exact Or.inl h.ne'; exact Or.inr h.ne']
  rw [TauCeti.Semigroups.exists_generator_eq_and_hasGrowthBound_one_iff_forall_norm_resolvent_le]
  exact ⟨dense_compactHalfLaplacian_domain hL hne,
    fun _ hlam => (isResolventAt_compactHalfLaplacian hL hκ hα hβ hbc hlam).mem_resolventSet,
    fun _ hlam => norm_resolvent_compactHalfLaplacian_le hL hκ hα hβ hbc hlam⟩

/-- The general Wentzell operator `wentzellHalfLaplacian` generates a strongly continuous
semigroup with growth bound `(max 0 (-γL), 1)` when `0 ≤ κ` and `0 ≤ βL`. -/
theorem exists_semigroup_wentzellHalfLaplacian_of_nonneg {L κ βL γL : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hβ : 0 ≤ βL) :
    ∃ S : TauCeti.Semigroups.StronglyContinuousSemigroup C(Set.Icc (0 : ℝ) L, ℝ),
      S.generator = wentzellHalfLaplacian L κ βL γL hL ∧ S.HasGrowthBound (max 0 (-γL)) 1 := by
  simpa [wentzellHalfLaplacian] using
    exists_semigroup_compactHalfLaplacian hL hκ zero_le_one hβ (Or.inl one_pos)

/-- For `0 ≤ κ`, `0 ≤ βL`, and `0 ≤ γL`, `wentzellHalfLaplacian` generates a contraction
semigroup on `C([0, L], ℝ)`. -/
theorem exists_contractionSemigroup_wentzellHalfLaplacian {L κ βL γL : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hβ : 0 ≤ βL) (hγ : 0 ≤ γL) :
    ∃ S : TauCeti.Semigroups.ContractionSemigroup C(Set.Icc (0 : ℝ) L, ℝ),
      S.toStronglyContinuousSemigroup.generator = wentzellHalfLaplacian L κ βL γL hL := by
  let : CompleteSpace C(Set.Icc (0 : ℝ) L, ℝ) := completeSpace_continuousMap_Icc L
  have hmax : max 0 (-γL) = 0 := max_eq_left (neg_nonpos.mpr hγ)
  rw [TauCeti.Semigroups.exists_contractionSemigroup_generator_eq_iff_forall_norm_resolvent_le]
  refine ⟨dense_wentzellHalfLaplacian_domain L κ βL γL hL,
    fun _ hlam => mem_resolventSet_wentzellHalfLaplacian_of_nonneg hL hκ hβ (by rwa [hmax]),
    fun lam hlam => ?_⟩
  have h := norm_resolvent_wentzellHalfLaplacian_le_of_nonneg hL hκ hβ (by rwa [hmax])
  rwa [hmax, sub_zero] at h

/-- The sticky-reflecting operator `sbmCompactOperator` generates a strongly continuous
contraction semigroup on `C([0, L], ℝ)` for all `0 < L` and `0 ≤ κ`. -/
theorem exists_contractionSemigroup_sbmCompactOperator {L κ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) :
    ∃ S : TauCeti.Semigroups.ContractionSemigroup C(Set.Icc (0 : ℝ) L, ℝ),
      S.toStronglyContinuousSemigroup.generator = sbmCompactOperator L κ hL := by
  let : CompleteSpace C(Set.Icc (0 : ℝ) L, ℝ) := completeSpace_continuousMap_Icc L
  rw [TauCeti.Semigroups.exists_contractionSemigroup_generator_eq_iff_forall_norm_resolvent_le]
  exact ⟨dense_sbmCompactOperator_domain L κ hL,
    fun _ hlam => mem_resolventSet_sbmCompactOperator hL hκ hlam,
    fun _ hlam => norm_resolvent_sbmCompactOperator_le hL hκ hlam⟩

end Papers.arxiv_2606_27259

end
