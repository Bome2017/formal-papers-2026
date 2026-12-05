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

public import Papers.arxiv_2606_27259.SemigroupOperators
public import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
public import TauCeti.Analysis.Semigroups.Generator.SmoothVectors

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2606_27259.WentzellSemigroup

/-!
# Semigroup Regularity for Compact Sticky-Reflecting and Wentzell Backward Equations

This file formalizes the backward PDE regularity results (Proposition 3.10 and the subsequent
Wentzell remark) for the compact-interval sticky-reflecting and general Wentzell backward equations
on `[0, T] × [0, L]`, via the Hille--Yosida semigroups built in `SemigroupOperators.lean` and the
unrestricted-parameter Wentzell semigroups built in `WentzellSemigroup.lean`, proved in Lean under
standard Lean axioms (`arXiv:2606.27259v1`).

## Main declarations

* `IsCompactBackwardSolution`, `IsReflectingStickyBackwardSolution`, `IsWentzellBackwardSolution`:
  classical backward PDE solution predicates on `[0, T] × [0, L]`.
* `prop_sufficient_condition_compact_reflecting`: Proposition 3.10 — `C^4` compatibility
  conditions at `0` and `L` imply uniform bounds on `∂_x^j u` (`j = 1..4`) and `∂_{tt} u`.
* `remark_wentzell_extension_compact`: Wentzell extension — extension to general Wentzell boundary
  conditions at `L` for arbitrary `βL, γL : ℝ`.
* `nonvacuityWitness`, `exists_nondegenerate_compact_reflecting_solution`: explicit non-constant
  polynomial datum and genuine backward PDE solution satisfying all compatibility and regularity
  bounds for every `L > 0`, `κ ≥ 0`, `T > 0`.
* `exists_nondegenerate_wentzell_solution`, `exists_nondegenerate_wentzell_negative_beta_solution`,
  `exists_explicit_wentzell_negative_beta_solution`: non-vacuity of
  `remark_wentzell_extension_compact` for arbitrary `βL, γL : ℝ` and an explicit non-degenerate
  trigonometric-exponential solution with `βL = -1 < 0` and non-vanishing boundary traces.

## Source correspondence

* Section 3.5 of `main.tex` (lines 1357--1515):
  Proposition 3.10 (`prop_sufficient_condition_compact_reflecting`) and the Wentzell remark
  (`remark_wentzell_extension_compact`).
-/

public section

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2606_27259

private lemma completeSpace_continuousMap_Icc (L : ℝ) : CompleteSpace C(Set.Icc (0 : ℝ) L, ℝ) :=
  (ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc (0 : ℝ) L) ℝ).completeSpace

private lemma iteratedDerivWithin_iteratedDerivWithin {f : ℝ → ℝ} {s : Set ℝ} (m k : ℕ)
    (x : ℝ) :
    iteratedDerivWithin m (iteratedDerivWithin k f s) s x = iteratedDerivWithin (m + k) f s x := by
  rw [iteratedDerivWithin_eq_iterate, show iteratedDerivWithin k f s =
      (fun g => derivWithin g s)^[k] f from funext fun _ => iteratedDerivWithin_eq_iterate,
    ← Function.iterate_add_apply, ← iteratedDerivWithin_eq_iterate]

private lemma contDiffOn_four_of_two_of_two {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf2 : ContDiffOn ℝ 2 f (Set.Icc 0 L))
    (hf4 : ContDiffOn ℝ 2 (iteratedDerivWithin 2 f (Set.Icc 0 L)) (Set.Icc 0 L)) :
    ContDiffOn ℝ 4 f (Set.Icc 0 L) := by
  have hs := uniqueDiffOn_Icc hL
  rw [show (4 : WithTop ℕ∞) = ((4 : ℕ) : WithTop ℕ∞) from rfl,
    contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs]
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · rcases le_or_gt m 2 with hm2 | hm2
    · exact hf2.continuousOn_iteratedDerivWithin (by exact_mod_cast hm2) hs
    · rw [show m = (m - 2) + 2 by omega, show iteratedDerivWithin ((m - 2) + 2) f (Set.Icc 0 L) =
          iteratedDerivWithin (m - 2) (iteratedDerivWithin 2 f (Set.Icc 0 L)) (Set.Icc 0 L) from
        funext fun x => (iteratedDerivWithin_iteratedDerivWithin (m - 2) 2 x).symm]
      exact hf4.continuousOn_iteratedDerivWithin (by exact_mod_cast (by omega : m - 2 ≤ 2)) hs
  · rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · exact hf2.differentiableOn_iteratedDerivWithin (by exact_mod_cast hm2) hs
    · rw [show m = (m - 2) + 2 by omega, show iteratedDerivWithin ((m - 2) + 2) f (Set.Icc 0 L) =
          iteratedDerivWithin (m - 2) (iteratedDerivWithin 2 f (Set.Icc 0 L)) (Set.Icc 0 L) from
        funext fun x => (iteratedDerivWithin_iteratedDerivWithin (m - 2) 2 x).symm]
      exact hf4.differentiableOn_iteratedDerivWithin (by exact_mod_cast (by omega : m - 2 < 2)) hs

/-- Characterization of `domainPow 2` for `compactHalfLaplacian`: `f ∈ D(A^2)` iff `f ∈ C^4([0, L])`
and both the first-order and second-order boundary compatibility conditions hold at `0` and `L`. -/
theorem mem_compactHalfLaplacian_domainPow_two_iff (L κ αL βL γL : ℝ) (hL : 0 < L)
    (f : C(Set.Icc (0 : ℝ) L, ℝ)) :
    f ∈ (compactHalfLaplacian L κ αL βL γL hL).domainPow 2 ↔
      ContDiffOn ℝ 4 (extIcc hL f) (Set.Icc 0 L) ∧
        iteratedDerivWithin 1 (extIcc hL f) (Set.Icc 0 L) 0 =
          κ * iteratedDerivWithin 2 (extIcc hL f) (Set.Icc 0 L) 0 ∧
        αL * ((1 / 2 : ℝ) * iteratedDerivWithin 2 (extIcc hL f) (Set.Icc 0 L) L) +
          βL * iteratedDerivWithin 1 (extIcc hL f) (Set.Icc 0 L) L +
          γL * f ⟨L, Set.right_mem_Icc.mpr hL.le⟩ = 0 ∧
        iteratedDerivWithin 3 (extIcc hL f) (Set.Icc 0 L) 0 =
          κ * iteratedDerivWithin 4 (extIcc hL f) (Set.Icc 0 L) 0 ∧
        αL * ((1 / 4 : ℝ) * iteratedDerivWithin 4 (extIcc hL f) (Set.Icc 0 L) L) +
          (βL / 2) * iteratedDerivWithin 3 (extIcc hL f) (Set.Icc 0 L) L +
          (γL / 2) * iteratedDerivWithin 2 (extIcc hL f) (Set.Icc 0 L) L = 0 := by
  have hs := uniqueDiffOn_Icc hL
  have h0m := Set.left_mem_Icc.mpr hL.le; have hLm := Set.right_mem_Icc.mpr hL.le
  conv_lhs => rw [show (2 : ℕ) = 1 + 1 from rfl, LinearPMap.mem_domainPow_succ,
    LinearPMap.domainPow_one]
  constructor
  · rintro ⟨hf1, hAf⟩
    have hAf_congr : Set.EqOn (extIcc hL (compactHalfLaplacian L κ αL βL γL hL ⟨f, hf1⟩))
        (fun x => (1 / 2 : ℝ) * iteratedDerivWithin 2 (extIcc hL f) (Set.Icc 0 L) x)
        (Set.Icc 0 L) := fun x hx => by rw [extIcc_apply hL _ hx, compactHalfLaplacian_apply]
    have hc2 : ContDiffOn ℝ 2 (iteratedDerivWithin 2 (extIcc hL f) (Set.Icc 0 L)) (Set.Icc 0 L) :=
      ((hAf.1.congr hAf_congr.symm).const_smul (2 : ℝ)).congr fun x _ => by simp
    have e_shift (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) L) :
        iteratedDerivWithin k (extIcc hL (compactHalfLaplacian L κ αL βL γL hL ⟨f, hf1⟩))
          (Set.Icc 0 L) x =
          (1 / 2 : ℝ) * iteratedDerivWithin (k + 2) (extIcc hL f) (Set.Icc 0 L) x := by
      rw [iteratedDerivWithin_congr hAf_congr hx, iteratedDerivWithin_const_mul_field,
        iteratedDerivWithin_iteratedDerivWithin]
    have h0' := hAf.2.1; have hL' := hAf.2.2
    change iteratedDerivWithin 1 (extIcc hL (compactHalfLaplacian L κ αL βL γL hL ⟨f, hf1⟩))
        (Set.Icc 0 L) 0 = _ at h0'
    rw [e_shift 1 h0m, e_shift 2 h0m] at h0'
    rw [e_shift 1 hLm, e_shift 2 hLm, compactHalfLaplacian_apply] at hL'
    refine ⟨contDiffOn_four_of_two_of_two hL hf1.1 hc2, hf1.2.1, hf1.2.2, ?_, ?_⟩ <;> linarith
  · rintro ⟨hf4, hf0, hfL, hf0', hfL'⟩
    have hf1 : f ∈ (compactHalfLaplacian L κ αL βL γL hL).domain :=
      ⟨hf4.of_le (by norm_num), hf0, hfL⟩
    have hAf_congr : Set.EqOn (extIcc hL (compactHalfLaplacian L κ αL βL γL hL ⟨f, hf1⟩))
        (fun x => (1 / 2 : ℝ) * iteratedDerivWithin 2 (extIcc hL f) (Set.Icc 0 L) x)
        (Set.Icc 0 L) := fun x hx => by rw [extIcc_apply hL _ hx, compactHalfLaplacian_apply]
    have hc2 : ContDiffOn ℝ 2 (fun x => (1 / 2 : ℝ) * iteratedDerivWithin 2 (extIcc hL f)
        (Set.Icc 0 L) x) (Set.Icc 0 L) := by
      rw [show (2 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) from rfl,
        contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs]
      have hrewrite (m : ℕ) : iteratedDerivWithin m (fun x => (1 / 2 : ℝ) *
          iteratedDerivWithin 2 (extIcc hL f) (Set.Icc 0 L) x) (Set.Icc 0 L) =
          fun x => (1 / 2 : ℝ) * iteratedDerivWithin (m + 2) (extIcc hL f) (Set.Icc 0 L) x :=
        funext fun _ => by
          rw [iteratedDerivWithin_const_mul_field, iteratedDerivWithin_iteratedDerivWithin]
      refine ⟨fun m hm => ?_, fun m hm => ?_⟩
      · rw [hrewrite m]; exact continuousOn_const.mul (hf4.continuousOn_iteratedDerivWithin
          (by exact_mod_cast (by omega : m + 2 ≤ 4)) hs)
      · rw [hrewrite m]; exact (hf4.differentiableOn_iteratedDerivWithin
          (by exact_mod_cast (by omega : m + 2 < 4)) hs).const_mul (1 / 2 : ℝ)
    refine ⟨hf1, mem_compactHalfLaplacian_of_contDiffOn hAf_congr hc2 ?_ ?_⟩ <;>
    · rw [iteratedDerivWithin_const_mul_field, iteratedDerivWithin_const_mul_field,
        iteratedDerivWithin_iteratedDerivWithin, iteratedDerivWithin_iteratedDerivWithin]; linarith

/-! ## Backward PDE Regularity and Semigroup Representation -/

/-- Classical solution predicate for the compact-interval backward heat equation
`∂_t u(t, x) + (1/2) ∂_{xx} u(t, x) = 0` on `[0, T) × [0, L]` with terminal datum `φ`,
sticky condition at `x = 0`, and general boundary condition at `x = L`. -/
@[expose]
def IsCompactBackwardSolution (L κ αL βL γL T_horizon : ℝ) (φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Set.Icc 0 T_horizon ×ˢ Set.Icc 0 L) ∧
  ContinuousOn (Function.uncurry (fun t x => iteratedDerivWithin 2 (u t) (Set.Icc 0 L) x))
    (Set.Ico 0 T_horizon ×ˢ Set.Icc 0 L) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) L, u T_horizon x = φ x) ∧
  (∀ t ∈ Set.Ico (0 : ℝ) T_horizon, ContDiffOn ℝ 2 (u t) (Set.Icc 0 L) ∧
    iteratedDerivWithin 1 (u t) (Set.Icc 0 L) 0 = κ * iteratedDerivWithin 2 (u t) (Set.Icc 0 L) 0 ∧
    αL * ((1 / 2 : ℝ) * iteratedDerivWithin 2 (u t) (Set.Icc 0 L) L) +
      βL * iteratedDerivWithin 1 (u t) (Set.Icc 0 L) L + γL * u t L = 0) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Ico (0 : ℝ) T_horizon,
    HasDerivWithinAt (fun τ => u τ x)
      (-((1 / 2 : ℝ) * iteratedDerivWithin 2 (u t) (Set.Icc 0 L) x)) (Set.Ico 0 T_horizon) t)

/-- Classical solution predicate for the compact sticky-reflecting backward PDE. -/
@[expose] def IsReflectingStickyBackwardSolution (L κ T_horizon : ℝ)
    (φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop := IsCompactBackwardSolution L κ 0 1 0 T_horizon φ u

/-- Classical solution predicate for the compact sticky-Wentzell backward PDE. -/
@[expose] def IsWentzellBackwardSolution (L κ βL γL T_horizon : ℝ)
    (φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop := IsCompactBackwardSolution L κ 1 βL γL T_horizon φ u

theorem isReflectingStickyBackwardSolution_def (L κ T_horizon : ℝ) (φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsReflectingStickyBackwardSolution L κ T_horizon φ u ↔
      IsCompactBackwardSolution L κ 0 1 0 T_horizon φ u := Iff.rfl

theorem isWentzellBackwardSolution_def (L κ βL γL T_horizon : ℝ) (φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsWentzellBackwardSolution L κ βL γL T_horizon φ u ↔
      IsCompactBackwardSolution L κ 1 βL γL T_horizon φ u := Iff.rfl

private def semigroupBackwardSolution {L : ℝ} (hL : 0 < L)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup C(Set.Icc (0 : ℝ) L, ℝ))
    (φ_C : C(Set.Icc (0 : ℝ) L, ℝ)) (T_horizon t x : ℝ) : ℝ :=
  S.realOperator (T_horizon - t) φ_C (Set.projIcc 0 L hL.le x)

private lemma continuous_slice_continuousMap {a b L : ℝ} (hab : a ≤ b)
    (F : ℝ → ℝ → ℝ) (hF : ContinuousOn (Function.uncurry F) (Set.Icc a b ×ˢ Set.Icc 0 L)) :
    Continuous (fun t : ℝ => (⟨fun x : Set.Icc (0 : ℝ) L => F (Set.projIcc a b hab t) x.1,
      hF.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        fun x => ⟨(Set.projIcc a b hab t).2, x.2⟩⟩ : C(Set.Icc (0 : ℝ) L, ℝ))) := by
  let g : ℝ → C(Set.Icc (0 : ℝ) L, ℝ) := fun t =>
    ⟨fun x => F (Set.projIcc a b hab t) x.1,
      hF.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        fun x => ⟨(Set.projIcc a b hab t).2, x.2⟩⟩
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  rw [Metric.continuous_iff]; intro t₀ ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.continuous_iff.mp
    (continuous_projIcc (a := a) (b := b) (h := hab)) t₀ δ hδpos
  refine ⟨δ₁, hδ₁pos, fun t ht => ?_⟩; rw [dist_eq_norm]
  have hle : ‖g t - g t₀‖ ≤ ε / 2 := by
    rw [ContinuousMap.norm_le _ (by positivity)]; intro x
    exact (@hδ ((Set.projIcc a b hab t : ℝ), x.1) ⟨(Set.projIcc a b hab t).2, x.2⟩
      ((Set.projIcc a b hab t₀ : ℝ), x.1) ⟨(Set.projIcc a b hab t₀).2, x.2⟩
      (by simpa [Prod.dist_eq, Subtype.dist_eq] using hδ₁ t ht)).le
  linarith

private lemma evalCLM_hasDerivWithinAt {L : ℝ} {s : Set ℝ} {t : ℝ}
    {f : ℝ → C(Set.Icc (0 : ℝ) L, ℝ)} {f' : C(Set.Icc (0 : ℝ) L, ℝ)}
    (hf : HasDerivWithinAt f f' s t) (x : Set.Icc (0 : ℝ) L) :
    HasDerivWithinAt (fun τ => f τ x) (f' x) s t :=
  ({ toFun := fun g => g x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
     cont := continuous_eval_const x } : C(Set.Icc (0 : ℝ) L, ℝ) →L[ℝ] ℝ).hasFDerivAt
    |>.comp_hasDerivWithinAt t hf

private lemma generator_congr_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A B : X →ₗ.[ℝ] X} (h : A = B) {g : X} (hgA : g ∈ A.domain) (hgB : g ∈ B.domain) :
    A ⟨g, hgA⟩ = B ⟨g, hgB⟩ := by subst h; rfl

private lemma semigroupBackwardSolution_isCompactBackwardSolution {L κ αL βL γL T_horizon : ℝ}
    (hL : 0 < L)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup C(Set.Icc (0 : ℝ) L, ℝ))
    (hS : S.generator = compactHalfLaplacian L κ αL βL γL hL)
    {φ : ℝ → ℝ} {φ_C : C(Set.Icc (0 : ℝ) L, ℝ)}
    (hφ_eq : ∀ x (hx : x ∈ Set.Icc (0 : ℝ) L), φ_C ⟨x, hx⟩ = φ x)
    (hφ1 : φ_C ∈ S.generator.domain) : IsCompactBackwardSolution L κ αL βL γL T_horizon φ
      (semigroupBackwardSolution hL S φ_C T_horizon) := by
  let : CompleteSpace C(Set.Icc (0 : ℝ) L, ℝ) := completeSpace_continuousMap_Icc L
  let Aφ := S.generator ⟨φ_C, hφ1⟩; have hφ_dom : φ_C ∈ S.domain := by rwa [← S.generator_domain]
  have hcont_eval {g : C(Set.Icc (0 : ℝ) L, ℝ)} : Continuous (Function.uncurry (fun t x =>
      S.realOperator (T_horizon - t) g (Set.projIcc 0 L hL.le x))) :=
    continuous_eval.comp (((S.continuous_realOperator_apply g).comp
      (continuous_const.sub continuous_fst)).prodMk
      ((continuous_projIcc (a := (0 : ℝ)) (b := L) (h := hL.le)).comp continuous_snd))
  have hmem (t : ℝ) :
      S.realOperator (T_horizon - t) φ_C ∈ (compactHalfLaplacian L κ αL βL γL hL).domain := by
    rw [← hS, S.generator_domain]; exact S.realOperator_mem_domain hφ_dom
  have hid2 (t : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) L) :
      (1 / 2 : ℝ) * iteratedDerivWithin 2 (semigroupBackwardSolution hL S φ_C T_horizon t)
          (Set.Icc 0 L) x = S.realOperator (T_horizon - t) Aφ ⟨x, hx⟩ := by
    have h1 : (compactHalfLaplacian L κ αL βL γL hL ⟨_, hmem t⟩) ⟨x, hx⟩ =
        (1 / 2 : ℝ) * iteratedDerivWithin 2 (semigroupBackwardSolution hL S φ_C T_horizon t)
          (Set.Icc 0 L) x := by
      have heq : Set.EqOn (extIcc hL (S.realOperator (T_horizon - t) φ_C))
          (semigroupBackwardSolution hL S φ_C T_horizon t) (Set.Icc 0 L) := fun y hy => by
        simp [semigroupBackwardSolution, extIcc_apply hL _ hy, Set.projIcc_of_mem hL.le hy]
      rw [compactHalfLaplacian_apply, iteratedDerivWithin_congr heq hx]
    have h2 := congrArg (fun f : C(Set.Icc (0 : ℝ) L, ℝ) => f ⟨x, hx⟩)
      (S.realOperator_generator_map (s := T_horizon - t) ⟨φ_C, hφ_dom⟩)
    have h3 := congrArg (fun f : C(Set.Icc (0 : ℝ) L, ℝ) => f ⟨x, hx⟩)
      (generator_congr_apply hS (by rw [hS]; exact hmem t) (hmem t))
    change (S.generator ⟨S.realOperator (T_horizon - t) φ_C, _⟩) ⟨x, hx⟩ =
      (S.realOperator (T_horizon - t) Aφ) ⟨x, hx⟩ at h2; linarith [h1, h2, h3]
  refine ⟨hcont_eval.continuousOn, ?_, ?_, ?_, ?_⟩
  · have hcongr : Set.EqOn
        (Function.uncurry (fun t x =>
          iteratedDerivWithin 2 (semigroupBackwardSolution hL S φ_C T_horizon t) (Set.Icc 0 L) x))
        (Function.uncurry (fun t x =>
          2 * S.realOperator (T_horizon - t) Aφ (Set.projIcc 0 L hL.le x)))
        (Set.Ico 0 T_horizon ×ˢ Set.Icc 0 L) := fun ⟨t, x⟩ ⟨_, hx⟩ => by
      simp only [Function.uncurry_apply_pair]
      rw [Set.projIcc_of_mem hL.le hx]; linarith [hid2 t hx]
    exact (continuous_const.mul hcont_eval).continuousOn.congr hcongr
  · intro x hx; simp [semigroupBackwardSolution, Set.projIcc_of_mem hL.le hx, hφ_eq x hx]
  · intro t _; have hdom := hmem t; rw [mem_compactHalfLaplacian_domain_iff] at hdom
    have heq_t : Set.EqOn (semigroupBackwardSolution hL S φ_C T_horizon t)
        (extIcc hL (S.realOperator (T_horizon - t) φ_C)) (Set.Icc 0 L) := fun y hy => by
      simp [semigroupBackwardSolution, extIcc_apply hL _ hy, Set.projIcc_of_mem hL.le hy]
    refine ⟨hdom.1.congr heq_t.symm, ?_, ?_⟩
    · rw [iteratedDerivWithin_congr heq_t (Set.left_mem_Icc.mpr hL.le),
        iteratedDerivWithin_congr heq_t (Set.left_mem_Icc.mpr hL.le)]; exact hdom.2.1
    · rw [iteratedDerivWithin_congr heq_t (Set.right_mem_Icc.mpr hL.le),
        iteratedDerivWithin_congr heq_t (Set.right_mem_Icc.mpr hL.le)]
      simpa [semigroupBackwardSolution, Set.projIcc_of_mem hL.le
        (Set.right_mem_Icc.mpr hL.le)] using hdom.2.2
  · intro x hx t ht
    have hderiv_op : HasDerivWithinAt (fun τ => S.realOperator (T_horizon - τ) φ_C)
        (-(S.realOperator (T_horizon - t) Aφ)) (Set.Ico 0 T_horizon) t := by
      have h1 := S.realOperator_hasDerivWithinAt_Ici ⟨φ_C, hφ_dom⟩
        (show T_horizon - t ∈ Set.Ici (0 : ℝ) from sub_nonneg.mpr ht.2.le)
      rw [S.realOperator_generator_map ⟨φ_C, hφ_dom⟩] at h1
      have hsub : HasDerivWithinAt (fun τ => T_horizon - τ) (-1) (Set.Ico 0 T_horizon) t :=
        (((hasDerivWithinAt_const t (Set.Ico 0 T_horizon) T_horizon).sub
          (hasDerivWithinAt_id t (Set.Ico 0 T_horizon))).congr (fun _ _ => rfl) rfl).congr_deriv
          (by ring)
      simpa [Function.comp_def] using
        h1.scomp t hsub (fun τ hτ => show T_horizon - τ ∈ Set.Ici 0 from sub_nonneg.mpr hτ.2.le)
    have hev := evalCLM_hasDerivWithinAt hderiv_op ⟨x, hx⟩
    rw [ContinuousMap.neg_apply, ← hid2 t hx] at hev
    simpa [semigroupBackwardSolution, Set.projIcc_of_mem hL.le hx] using hev

private lemma hasDerivWithinAt_Icc_continuousMap {L a b : ℝ}
    (w w' : ℝ → C(Set.Icc (0 : ℝ) L, ℝ)) (hw' : Continuous w')
    (hpt : ∀ (y : Set.Icc (0 : ℝ) L) (ρ : ℝ), ρ ∈ Set.Icc a b →
      HasDerivWithinAt (fun σ => w σ y) (w' ρ y) (Set.Icc a b) ρ)
    {r : ℝ} (hr : r ∈ Set.Icc a b) : HasDerivWithinAt w (w' r) (Set.Icc a b) r := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hw'.continuousAt (η / 2) (half_pos hη)
  refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr ⟨δ, hδpos, ?_⟩)
  rintro r' hr'dist ⟨hr'Icc, hr'ne⟩; rw [dist_eq_norm, slope_def_module]
  have hr'ne0 : |r' - r| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hr'ne)
  have hnorm : ‖w r' - w r - (r' - r) • w' r‖ ≤ (η / 2) * |r' - r| := by
    rw [ContinuousMap.norm_le _ (by positivity)]; intro y
    have hsub_uIcc := Set.uIcc_subset_Icc hr hr'Icc
    have hh_deriv : ∀ σ ∈ Set.uIcc r r',
        HasDerivWithinAt (fun σ => w σ y - (σ - r) * w' r y) (w' σ y - w' r y)
          (Set.uIcc r r') σ := fun σ hσ =>
      ((hpt y σ (hsub_uIcc hσ)).mono hsub_uIcc).sub
        ((((hasDerivWithinAt_id σ (Set.uIcc r r')).sub_const r).mul_const (w' r y)).congr_deriv
          (one_mul _))
    have hh_bound : ∀ σ ∈ Set.uIcc r r', ‖w' σ y - w' r y‖ ≤ η / 2 := fun σ hσ => by
      have hdist_σ : dist σ r < δ := by
        rw [Real.dist_eq] at hr'dist ⊢
        rcases Set.mem_uIcc.mp hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (show |σ - r| ≤ |r' - r| by
            rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
            linarith).trans_lt hr'dist
        · exact (show |σ - r| ≤ |r' - r| by
            rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
            linarith).trans_lt hr'dist
      exact ((w' σ - w' r).norm_coe_le_norm y).trans (by rw [← dist_eq_norm]; exact (hδ hdist_σ).le)
    simpa [Real.norm_eq_abs, sub_self, zero_mul, sub_zero, sub_right_comm] using
      (convex_Icc (min r r') (max r r')).norm_image_sub_le_of_norm_hasDerivWithin_le
        hh_deriv hh_bound Set.left_mem_uIcc Set.right_mem_uIcc
  have hrew : (r' - r)⁻¹ • (w r' - w r) - w' r = (r' - r)⁻¹ • (w r' - w r - (r' - r) • w' r) := by
    ext y; simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hr'ne]
  calc ‖(r' - r)⁻¹ • (w r' - w r) - w' r‖
      = |r' - r|⁻¹ * ‖w r' - w r - (r' - r) • w' r‖ := by
        rw [hrew, norm_smul, Real.norm_eq_abs, abs_inv]
    _ ≤ |r' - r|⁻¹ * ((η / 2) * |r' - r|) := by gcongr
    _ = η / 2 := by field_simp [hr'ne0]
    _ < η := half_lt_self hη

private def backwardSlice {a b L : ℝ} (hab : a ≤ b) (F : ℝ → ℝ → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Set.Icc a b ×ˢ Set.Icc 0 L)) (τ : ℝ) :
    C(Set.Icc (0 : ℝ) L, ℝ) :=
  ⟨fun x => F (Set.projIcc a b hab τ) x.1,
    hF.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      fun x => ⟨(Set.projIcc a b hab τ).2, x.2⟩⟩

@[simp] private lemma backwardSlice_apply {a b L : ℝ} {hab : a ≤ b} {F : ℝ → ℝ → ℝ}
    {hF : ContinuousOn (Function.uncurry F) (Set.Icc a b ×ˢ Set.Icc 0 L)}
    {τ : ℝ} (hτ : τ ∈ Set.Icc a b) (x : Set.Icc (0 : ℝ) L) :
    backwardSlice hab F hF τ x = F τ x.1 := by simp [backwardSlice, Set.projIcc_of_mem hab hτ]

private lemma isCompactBackwardSolution_eq_semigroup {L κ αL βL γL T_horizon : ℝ}
    (hL : 0 < L) (hT : 0 < T_horizon)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup C(Set.Icc (0 : ℝ) L, ℝ))
    (hS : S.generator = compactHalfLaplacian L κ αL βL γL hL)
    {φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsCompactBackwardSolution L κ αL βL γL T_horizon φ u)
    {φ_C : C(Set.Icc (0 : ℝ) L, ℝ)}
    (hφ_eq : ∀ x (hx : x ∈ Set.Icc (0 : ℝ) L), φ_C ⟨x, hx⟩ = φ x) :
    ∀ t ∈ Set.Icc (0 : ℝ) T_horizon, ∀ x (hx : x ∈ Set.Icc (0 : ℝ) L),
      u t x = S.realOperator (T_horizon - t) φ_C ⟨x, hx⟩ := by
  let : CompleteSpace C(Set.Icc (0 : ℝ) L, ℝ) := completeSpace_continuousMap_Icc L
  let uC := backwardSlice hT.le u hu.1
  let v : ℝ → C(Set.Icc (0 : ℝ) L, ℝ) := fun s => uC (T_horizon - s)
  have hv_cont : Continuous v :=
    (continuous_slice_continuousMap hT.le u hu.1).comp (continuous_const.sub continuous_id)
  have hv0 : v 0 = φ_C := by
    ext x; simp only [v, uC, sub_zero, backwardSlice_apply (Set.right_mem_Icc.mpr hT.le),
      hu.2.2.1 x.1 x.2, hφ_eq x.1 x.2]
  intro t ht x hx
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · simp [hu.2.2.1 x hx, hφ_eq x hx]
  · have h_eps (ε : ℝ) (hε0 : 0 < ε) (hεT : ε < T_horizon) :
        ∀ r ∈ Set.Icc 0 (T_horizon - ε), v (ε + r) = S.realOperator r (v ε) := by
      let T' := T_horizon - ε; have hT'pos : 0 < T' := sub_pos.mpr hεT; have hT' := hT'pos.le
      have hIcc_sub : Set.Icc 0 T' ⊆ Set.Ico 0 T_horizon :=
        fun r hr => ⟨hr.1, lt_of_le_of_lt hr.2 (sub_lt_self T_horizon hε0)⟩
      let F2 : ℝ → ℝ → ℝ := fun τ y => (1 / 2 : ℝ) * iteratedDerivWithin 2 (u τ) (Set.Icc 0 L) y
      have hF2_cont : ContinuousOn (Function.uncurry F2) (Set.Icc 0 T' ×ˢ Set.Icc 0 L) :=
        (continuousOn_const.mul hu.2.1).mono (Set.prod_mono hIcc_sub Subset.rfl)
      let w : ℝ → C(Set.Icc (0 : ℝ) L, ℝ) := fun r => v (ε + r)
      let w' : ℝ → C(Set.Icc (0 : ℝ) L, ℝ) := fun r => backwardSlice hT' F2 hF2_cont (T' - r)
      have hw'_cont : Continuous w' :=
        (continuous_slice_continuousMap hT' F2 hF2_cont).comp (continuous_const.sub continuous_id)
      have hw_dom (r : ℝ) (hr : r ∈ Set.Icc 0 T') :
          ∃ hwr : w r ∈ S.generator.domain, w' r = S.generator ⟨w r, hwr⟩ := by
        have hτ := hIcc_sub ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩
        have hτ_Icc := Set.Ico_subset_Icc_self hτ
        have hw_eq : w r = uC (T' - r) := by simp only [w, v]; congr 1; ring
        have heq : Set.EqOn (extIcc hL (w r)) (u (T' - r)) (Set.Icc 0 L) := fun y hy => by
          rw [hw_eq, extIcc_apply hL _ hy]; exact backwardSlice_apply hτ_Icc ⟨y, hy⟩
        have hwr : w r ∈ (compactHalfLaplacian L κ αL βL γL hL).domain := by
          rw [mem_compactHalfLaplacian_domain_iff]; have hbc := hu.2.2.2.1 (T' - r) hτ
          refine ⟨hbc.1.congr heq, ?_, ?_⟩
          · rw [iteratedDerivWithin_congr heq (Set.left_mem_Icc.mpr hL.le),
              iteratedDerivWithin_congr heq (Set.left_mem_Icc.mpr hL.le)]; exact hbc.2.1
          · rw [iteratedDerivWithin_congr heq (Set.right_mem_Icc.mpr hL.le),
              iteratedDerivWithin_congr heq (Set.right_mem_Icc.mpr hL.le),
              ← extIcc_apply hL _ (Set.right_mem_Icc.mpr hL.le),
              heq (Set.right_mem_Icc.mpr hL.le)]; exact hbc.2.2
        refine ⟨by rwa [hS], ?_⟩; ext y
        have h1 := congrArg (fun f : C(Set.Icc (0 : ℝ) L, ℝ) => f y)
          (generator_congr_apply hS (by rwa [hS]) hwr)
        rw [h1, compactHalfLaplacian_apply, iteratedDerivWithin_congr heq y.2]
        dsimp only [w', F2]; rw [backwardSlice_apply (⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩ :
          T' - r ∈ Set.Icc 0 T') y]
      have hw_deriv (r : ℝ) (hr : r ∈ Set.Icc 0 T') :
          HasDerivWithinAt w (w' r) (Set.Icc 0 T') r := by
        refine hasDerivWithinAt_Icc_continuousMap w w' hw'_cont (fun y ρ hρ => ?_) hr
        have hτ := hIcc_sub ⟨sub_nonneg.mpr hρ.2, sub_le_self _ hρ.1⟩
        have hcomp := (hu.2.2.2.2 y.1 y.2 (T' - ρ) hτ).comp ρ
          ((hasDerivWithinAt_id ρ (Set.Icc 0 T')).const_sub T')
          (fun σ hσ => hIcc_sub ⟨sub_nonneg.mpr hσ.2, sub_le_self _ hσ.1⟩)
        refine (hcomp.congr (fun σ hσ => ?_) ?_).congr_deriv ?_
        · simp only [w, v, uC, show T_horizon - (ε + σ) = T' - σ by ring,
            backwardSlice_apply (Set.Ico_subset_Icc_self
              (hIcc_sub ⟨sub_nonneg.mpr hσ.2, sub_le_self _ hσ.1⟩)), Function.comp_apply]
        · simp only [w, v, uC, show T_horizon - (ε + ρ) = T' - ρ by ring,
            backwardSlice_apply (Set.Ico_subset_Icc_self hτ), Function.comp_apply]
        · simp only [w', backwardSlice_apply
            (⟨sub_nonneg.mpr hρ.2, sub_le_self _ hρ.1⟩ : T' - ρ ∈ Set.Icc 0 T'), F2]; ring
      obtain ⟨hT'dom, hT'eq⟩ := hw_dom T' ⟨hT', le_rfl⟩
      have hT'domS : w T' ∈ S.domain := by rwa [← S.generator_domain]
      let W : ℝ → C(Set.Icc (0 : ℝ) L, ℝ) :=
        fun r => if r ≤ T' then w r else S.realOperator (r - T') (w T')
      let W' : ℝ → C(Set.Icc (0 : ℝ) L, ℝ) :=
        fun r => if r ≤ T' then w' r else S.realOperator (r - T') (S.generator ⟨w T', hT'dom⟩)
      have hWclass : TauCeti.Semigroups.IsClassicalSolution S.generator (v ε) W := by
        rw [TauCeti.Semigroups.isClassicalSolution_iff]
        refine ⟨by simp [W, w, hT'], W', ?_, fun r hr => ?_⟩
        · have hc1 : ContinuousOn W' (Set.Icc 0 T') :=
            hw'_cont.continuousOn.congr fun r hr => by simp [W', hr.2]
          have hc2 : ContinuousOn W' (Set.Ici T') :=
            ((S.continuous_realOperator_apply (S.generator ⟨w T', hT'dom⟩)).comp
              (continuous_sub_right T')).continuousOn.congr fun r hr => by
              rcases eq_or_lt_of_le hr with rfl | hgt
              · simp [W', hT'eq]
              · simp [W', not_le.mpr hgt]
          simpa [show Set.Icc 0 T' ∪ Set.Ici T' = Set.Ici 0 from Set.Icc_union_Ici_eq_Ici hT']
            using hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Ici
        · by_cases hrT : r ≤ T'
          · obtain ⟨hdom, heq⟩ := hw_dom r ⟨hr, hrT⟩
            refine ⟨by dsimp only [W]; split_ifs; exact hdom, ?_,
              by dsimp only [W, W']; split_ifs; exact heq⟩
            rcases lt_or_eq_of_le hrT with hlt | rfl
            · have hnhds : Set.Icc 0 T' ∈ 𝓝[Set.Ici 0] r := by
                rcases eq_or_lt_of_le hr with rfl | hr0
                · exact Icc_mem_nhdsGE hT'pos
                · exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hr0 hlt)
              refine (((hw_deriv r ⟨hr, hrT⟩).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
                (Filter.eventually_of_mem hnhds fun σ hσ => by
                  dsimp only [W]; split_ifs with h
                  · rfl
                  · exact absurd hσ.2 h)
                (by dsimp only [W]; split_ifs; rfl)).congr_deriv
                (by simp [W', hrT])
            · have hl : HasDerivWithinAt W (W' T') (Set.Iic T') T' := by
                have hnhds : Set.Icc 0 T' ∈ 𝓝[Set.Iic T'] T' := Icc_mem_nhdsLE hT'pos
                refine (((hw_deriv T' ⟨hT', le_rfl⟩).mono_of_mem_nhdsWithin
                  hnhds).congr_of_eventuallyEq (Filter.eventually_of_mem hnhds fun σ hσ => by
                    dsimp only [W]; split_ifs with h
                    · rfl
                    · exact absurd hσ.2 h)
                  (by dsimp only [W]; split_ifs; rfl)).congr_deriv
                  (by simp [W'])
              have hr_der : HasDerivWithinAt W (W' T') (Set.Ici T') T' := by
                have h1 := S.realOperator_hasDerivWithinAt_Ici ⟨w T', hT'domS⟩
                  (sub_nonneg.mpr (le_refl T'))
                have hsub : HasDerivWithinAt (fun σ => σ - T') 1 (Set.Ici T') T' :=
                  (((hasDerivWithinAt_id T' (Set.Ici T')).sub
                    (hasDerivWithinAt_const T' (Set.Ici T') T')).congr (fun _ _ => rfl)
                    rfl).congr_deriv (by ring)
                refine ((h1.scomp (h := fun σ : ℝ => σ - T') T' hsub
                  fun σ hσ => show σ - T' ∈ Set.Ici 0 from sub_nonneg.mpr hσ).congr
                  (fun σ hσ => by
                    rcases eq_or_lt_of_le hσ with rfl | hgt <;> simp [W, not_le.mpr, *])
                  (by simp [W])).congr_deriv (by simp [W', hT'eq])
              exact (hl.union hr_der).mono (by rw [Set.Iic_union_Ici]; exact Set.subset_univ _)
          · push Not at hrT
            have hdom : W r ∈ S.generator.domain := by
              simp only [W, not_le.mpr hrT, S.generator_domain]
              exact S.realOperator_mem_domain hT'domS
            refine ⟨hdom, ?_, ?_⟩
            · have hnhds : Set.Ioi T' ∈ 𝓝[Set.Ici 0] r :=
                mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrT)
              have h1 := S.realOperator_hasDerivWithinAt_Ici ⟨w T', hT'domS⟩ (sub_nonneg.mpr hrT.le)
              have hsub : HasDerivWithinAt (fun σ => σ - T') 1 (Set.Ioi T') r :=
                (((hasDerivWithinAt_id r (Set.Ioi T')).sub
                  (hasDerivWithinAt_const r (Set.Ioi T') T')).congr (fun _ _ => rfl)
                  rfl).congr_deriv (by ring)
              have h2 := h1.scomp r hsub fun σ (hσ : T' < σ) =>
                show σ - T' ∈ Set.Ici 0 from sub_nonneg.mpr hσ.le
              have h3 : HasDerivWithinAt (fun σ => S.realOperator (σ - T') (w T'))
                  (W' r) (Set.Ioi T') r := h2.congr_deriv (by
                simp [W', not_le.mpr hrT, S.realOperator_generator_map ⟨w T', hT'domS⟩])
              exact (h3.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
                (Filter.eventually_of_mem hnhds fun σ (hσ : T' < σ) => by simp [W, not_le.mpr hσ])
                (by simp [W, not_le.mpr hrT])
            · simp only [W, W', not_le.mpr hrT]
              exact (S.realOperator_generator_map ⟨w T', hT'domS⟩).symm
      intro r hr; have h := hWclass.eq_realOperator hr.1
      change (if r ≤ T' then w r else S.realOperator (r - T') (w T')) = S.realOperator r (v ε) at h
      split_ifs at h with hle
      · exact h
      · exact (hle hr.2).elim
    have h_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        S.realOperator (T_horizon - t - ε) (v ε) = v (T_horizon - t) := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht_lt)] with ε hε
      have h1 := h_eps ε hε.1 (hε.2.trans_le (sub_le_self _ ht.1))
        (T_horizon - t - ε) ⟨sub_nonneg.mpr hε.2.le, by linarith [ht.1]⟩
      rw [show ε + (T_horizon - t - ε) = T_horizon - t by ring] at h1; exact h1.symm
    have h_lim : Filter.Tendsto (fun ε => S.realOperator (T_horizon - t - ε) (v ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (S.realOperator (T_horizon - t) φ_C)) :=
      S.tendsto_realOperator_apply
        (by simpa [sub_zero] using ((continuous_sub_left (T_horizon - t)).continuousAt
          (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
        (by rw [← hv0]; exact hv_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [← show (v (T_horizon - t)) ⟨x, hx⟩ = u t x by
      simp [v, uC, sub_sub_cancel, backwardSlice_apply ht],
      ← tendsto_const_nhds_iff.mp (h_lim.congr' h_ev)]

private lemma realOperator_time_deriv2 {L T_horizon : ℝ} (hT : 0 < T_horizon)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup C(Set.Icc (0 : ℝ) L, ℝ))
    {φ_C : C(Set.Icc (0 : ℝ) L, ℝ)} (hφ1 : φ_C ∈ S.generator.domain)
    (hAφ : S.generator ⟨φ_C, hφ1⟩ ∈ S.generator.domain) (x : Set.Icc (0 : ℝ) L) :
    let g₀ : ℝ → ℝ := fun τ => S.realOperator (T_horizon - τ) φ_C x
    let g₂ : ℝ → ℝ := fun τ => S.realOperator (T_horizon - τ) (S.generator ⟨_, hAφ⟩) x
    ContDiffOn ℝ 2 g₀ (Set.Icc 0 T_horizon) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T_horizon, iteratedDerivWithin 2 g₀ (Set.Icc 0 T_horizon) t = g₂ t := by
  let Aφ := S.generator ⟨φ_C, hφ1⟩; let A2φ := S.generator ⟨Aφ, hAφ⟩
  have hφ_dom : φ_C ∈ S.domain := by rwa [← S.generator_domain]
  have hAφ_dom : Aφ ∈ S.domain := by rwa [← S.generator_domain]
  let g₀ : ℝ → ℝ := fun τ => S.realOperator (T_horizon - τ) φ_C x
  let g₁ : ℝ → ℝ := fun τ => -(S.realOperator (T_horizon - τ) Aφ x)
  let g₂ : ℝ → ℝ := fun τ => S.realOperator (T_horizon - τ) A2φ x
  have hsub (τ : ℝ) : HasDerivWithinAt (fun σ => T_horizon - σ) (-1) (Set.Icc 0 T_horizon) τ :=
    (((hasDerivWithinAt_const τ (Set.Icc 0 T_horizon) T_horizon).sub
      (hasDerivWithinAt_id τ (Set.Icc 0 T_horizon))).congr (fun _ _ => rfl) rfl).congr_deriv
      (by ring)
  have hg₀d (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) T_horizon) :
      HasDerivWithinAt g₀ (g₁ τ) (Set.Icc 0 T_horizon) τ := by
    have h1 := (S.realOperator_hasDerivWithinAt_Ici ⟨φ_C, hφ_dom⟩
      (sub_nonneg.mpr hτ.2)).scomp τ (hsub τ)
      (fun σ hσ => show T_horizon - σ ∈ Set.Ici 0 from sub_nonneg.mpr hσ.2)
    rw [S.realOperator_generator_map ⟨φ_C, hφ_dom⟩] at h1
    simpa [g₀, g₁] using evalCLM_hasDerivWithinAt h1 x
  have hg₁d (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) T_horizon) :
      HasDerivWithinAt g₁ (g₂ τ) (Set.Icc 0 T_horizon) τ := by
    have h1 := (S.realOperator_hasDerivWithinAt_Ici ⟨Aφ, hAφ_dom⟩
      (sub_nonneg.mpr hτ.2)).scomp τ (hsub τ)
      (fun σ hσ => show T_horizon - σ ∈ Set.Ici 0 from sub_nonneg.mpr hσ.2)
    rw [S.realOperator_generator_map ⟨Aφ, hAφ_dom⟩] at h1
    simpa [g₁, g₂] using (((evalCLM_hasDerivWithinAt h1 x).const_mul (-1 : ℝ)).congr
      (fun _ _ => by simp) (by simp)).congr_deriv (by simp [A2φ])
  have hsT := uniqueDiffOn_Icc hT
  have hg₁eq : Set.EqOn (iteratedDerivWithin 1 g₀ (Set.Icc 0 T_horizon)) g₁ (Set.Icc 0 T_horizon) :=
    fun τ hτ => by rw [iteratedDerivWithin_one]; exact (hg₀d τ hτ).derivWithin (hsT τ hτ)
  have hg₂eq : Set.EqOn (iteratedDerivWithin 2 g₀ (Set.Icc 0 T_horizon)) g₂ (Set.Icc 0 T_horizon) :=
    fun τ hτ => by
      rw [iteratedDerivWithin_succ, derivWithin_congr (fun σ hσ => hg₁eq hσ) (hg₁eq hτ)]
      exact (hg₁d τ hτ).derivWithin (hsT τ hτ)
  have hg₂c : ContinuousOn g₂ (Set.Icc 0 T_horizon) := ((continuous_eval_const x).comp
    ((S.continuous_realOperator_apply A2φ).comp (continuous_const.sub continuous_id))).continuousOn
  refine ⟨?_, fun t ht => hg₂eq ht⟩
  rw [show (2 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) from rfl,
    contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hsT]
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · interval_cases m
    · exact fun τ hτ => by simpa [iteratedDerivWithin_zero] using (hg₀d τ hτ).continuousWithinAt
    · exact ContinuousOn.congr (fun τ hτ => (hg₁d τ hτ).continuousWithinAt) hg₁eq
    · exact hg₂c.congr hg₂eq
  · interval_cases m
    · exact fun τ hτ => by
        simpa [iteratedDerivWithin_zero] using (hg₀d τ hτ).differentiableWithinAt
    · exact DifferentiableOn.congr (fun τ hτ => (hg₁d τ hτ).differentiableWithinAt) hg₁eq

private lemma compactBackwardSolution_bounds_of_semigroup {L κ αL βL γL T_horizon : ℝ}
    (hL : 0 < L) (hκ : 0 ≤ κ) (hT : 0 < T_horizon)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup C(Set.Icc (0 : ℝ) L, ℝ))
    (hS : S.generator = compactHalfLaplacian L κ αL βL γL hL)
    {φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hφC4 : ContDiffOn ℝ 4 φ (Set.Icc 0 L))
    (hφ0 : iteratedDerivWithin 1 φ (Set.Icc 0 L) 0 = κ * iteratedDerivWithin 2 φ (Set.Icc 0 L) 0)
    (hφL : αL * ((1 / 2 : ℝ) * iteratedDerivWithin 2 φ (Set.Icc 0 L) L) +
      βL * iteratedDerivWithin 1 φ (Set.Icc 0 L) L + γL * φ L = 0)
    (hφ0' : iteratedDerivWithin 3 φ (Set.Icc 0 L) 0 = κ * iteratedDerivWithin 4 φ (Set.Icc 0 L) 0)
    (hφL' : αL * ((1 / 4 : ℝ) * iteratedDerivWithin 4 φ (Set.Icc 0 L) L) +
      (βL / 2) * iteratedDerivWithin 3 φ (Set.Icc 0 L) L +
      (γL / 2) * iteratedDerivWithin 2 φ (Set.Icc 0 L) L = 0)
    (hu : IsCompactBackwardSolution L κ αL βL γL T_horizon φ u) :
    (∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T_horizon,
      ∀ x ∈ Set.Icc (0 : ℝ) L, |iteratedDerivWithin j (u t) (Set.Icc 0 L) x| ≤ C) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) L, ContDiffOn ℝ 2 (fun t => u t x) (Set.Icc 0 T_horizon)) ∧
    ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T_horizon, ∀ x ∈ Set.Icc (0 : ℝ) L,
      |iteratedDerivWithin 2 (fun τ => u τ x) (Set.Icc 0 T_horizon) t| ≤ C := by
  let : CompleteSpace C(Set.Icc (0 : ℝ) L, ℝ) := completeSpace_continuousMap_Icc L
  obtain ⟨omega, M, hb⟩ := S.existsGrowthBound
  let φ_C : C(Set.Icc (0 : ℝ) L, ℝ) := ⟨fun x => φ x.1,
    hφC4.continuousOn.comp_continuous continuous_subtype_val fun x => x.2⟩
  have heq_φ : Set.EqOn (extIcc hL φ_C) φ (Set.Icc 0 L) := fun x hx => by
    simp [φ_C, extIcc_apply hL _ hx]
  have h0m := Set.left_mem_Icc.mpr hL.le; have hLm := Set.right_mem_Icc.mpr hL.le
  have hφ2 : φ_C ∈ S.generator.domainPow 2 := by
    rw [hS, mem_compactHalfLaplacian_domainPow_two_iff]
    refine ⟨hφC4.congr heq_φ, ?_, ?_, ?_, ?_⟩
    · rw [iteratedDerivWithin_congr heq_φ h0m, iteratedDerivWithin_congr heq_φ h0m]; exact hφ0
    · rw [iteratedDerivWithin_congr heq_φ hLm, iteratedDerivWithin_congr heq_φ hLm]; exact hφL
    · rw [iteratedDerivWithin_congr heq_φ h0m, iteratedDerivWithin_congr heq_φ h0m]; exact hφ0'
    · rw [iteratedDerivWithin_congr heq_φ hLm, iteratedDerivWithin_congr heq_φ hLm,
        iteratedDerivWithin_congr heq_φ hLm]; exact hφL'
  have hφ2' := hφ2
  rw [show (2 : ℕ) = 1 + 1 from rfl, LinearPMap.mem_domainPow_succ,
    LinearPMap.domainPow_one] at hφ2'
  obtain ⟨hφ1, hAφ⟩ := hφ2'
  let Aφ := S.generator ⟨φ_C, hφ1⟩; let A2φ := S.generator ⟨Aφ, hAφ⟩
  have hφ_dom : φ_C ∈ S.domain := by rwa [← S.generator_domain]
  have hAφ_dom : Aφ ∈ S.domain := by rwa [← S.generator_domain]
  have hu_eq := isCompactBackwardSolution_eq_semigroup hL hT S hS hu (φ_C := φ_C) (fun _ _ => rfl)
  let MT := M * Real.exp (max omega 0 * T_horizon)
  have hMT (g : C(Set.Icc (0 : ℝ) L, ℝ)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T_horizon) :
      ‖S.realOperator (T_horizon - t) g‖ ≤ MT * ‖g‖ := by
    have h1 := hb.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1)
    exact ((S.realOperator (T_horizon - t)).le_opNorm g).trans
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg g))
  have hC4_t (t : ℝ) :
      S.realOperator (T_horizon - t) φ_C ∈ (compactHalfLaplacian L κ αL βL γL hL).domainPow 2 := by
    rw [← hS]; exact S.realOperator_mem_domainPow hφ2
  have hgen (g : C(Set.Icc (0 : ℝ) L, ℝ)) (hg : g ∈ S.domain) (t : ℝ)
      (hdom : S.realOperator (T_horizon - t) g ∈ (compactHalfLaplacian L κ αL βL γL hL).domain) :
      S.realOperator (T_horizon - t) (S.generator ⟨g, by rwa [S.generator_domain]⟩) =
        compactHalfLaplacian L κ αL βL γL hL ⟨_, hdom⟩ := by
    have h1 := S.realOperator_generator_map (s := T_horizon - t) ⟨g, hg⟩
    change S.generator ⟨S.realOperator (T_horizon - t) g, _⟩ = _ at h1
    rw [← h1]; exact generator_congr_apply hS (by rw [hS]; exact hdom) hdom
  have h2_bound : ∀ t ∈ Set.Icc (0 : ℝ) T_horizon, ∀ x ∈ Set.Icc (0 : ℝ) L,
      |iteratedDerivWithin 2 (u t) (Set.Icc 0 L) x| ≤ 2 * MT * ‖Aφ‖ := fun t ht x hx => by
    have hpow := (mem_compactHalfLaplacian_domainPow_two_iff L κ αL βL γL hL _).mp (hC4_t t)
    have hdom1 : S.realOperator (T_horizon - t) φ_C ∈
        (compactHalfLaplacian L κ αL βL γL hL).domain :=
      ⟨hpow.1.of_le (by norm_num), hpow.2.1, hpow.2.2.1⟩
    have heq_u : Set.EqOn (u t) (extIcc hL (S.realOperator (T_horizon - t) φ_C)) (Set.Icc 0 L) :=
      fun y hy => by rw [hu_eq t ht y hy, extIcc_apply hL _ hy]
    have h1 := congrArg (fun f : C(Set.Icc (0 : ℝ) L, ℝ) => f ⟨x, hx⟩) (hgen φ_C hφ_dom t hdom1)
    rw [compactHalfLaplacian_apply] at h1
    rw [iteratedDerivWithin_congr heq_u hx, show iteratedDerivWithin 2
        (extIcc hL (S.realOperator (T_horizon - t) φ_C)) (Set.Icc 0 L) x =
        2 * (S.realOperator (T_horizon - t) Aφ) ⟨x, hx⟩ by linarith,
      abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), ← Real.norm_eq_abs]
    linarith [((S.realOperator (T_horizon - t) Aφ).norm_coe_le_norm ⟨x, hx⟩).trans (hMT Aφ ht)]
  have h4_bound : ∀ t ∈ Set.Icc (0 : ℝ) T_horizon, ∀ x ∈ Set.Icc (0 : ℝ) L,
      |iteratedDerivWithin 4 (u t) (Set.Icc 0 L) x| ≤ 4 * MT * ‖A2φ‖ := fun t ht x hx => by
    have hpow := (mem_compactHalfLaplacian_domainPow_two_iff L κ αL βL γL hL _).mp (hC4_t t)
    have hdom_A : S.realOperator (T_horizon - t) Aφ ∈
        (compactHalfLaplacian L κ αL βL γL hL).domain := by
      rw [← hS, S.generator_domain]; exact S.realOperator_mem_domain hAφ_dom
    have heq_u : Set.EqOn (u t) (extIcc hL (S.realOperator (T_horizon - t) φ_C)) (Set.Icc 0 L) :=
      fun y hy => by rw [hu_eq t ht y hy, extIcc_apply hL _ hy]
    have hdom1 : S.realOperator (T_horizon - t) φ_C ∈
        (compactHalfLaplacian L κ αL βL γL hL).domain :=
      ⟨hpow.1.of_le (by norm_num), hpow.2.1, hpow.2.2.1⟩
    have heq_A : Set.EqOn (extIcc hL (S.realOperator (T_horizon - t) Aφ))
        (fun y => (1 / 2 : ℝ) * iteratedDerivWithin 2
          (extIcc hL (S.realOperator (T_horizon - t) φ_C)) (Set.Icc 0 L) y) (Set.Icc 0 L) :=
      fun y hy => by
        rw [extIcc_apply hL _ hy, hgen φ_C hφ_dom t hdom1, compactHalfLaplacian_apply]
    have h1 := congrArg (fun f : C(Set.Icc (0 : ℝ) L, ℝ) => f ⟨x, hx⟩) (hgen Aφ hAφ_dom t hdom_A)
    rw [compactHalfLaplacian_apply, iteratedDerivWithin_congr heq_A hx,
      iteratedDerivWithin_const_mul_field, iteratedDerivWithin_iteratedDerivWithin] at h1
    rw [iteratedDerivWithin_congr heq_u hx, show iteratedDerivWithin 4
        (extIcc hL (S.realOperator (T_horizon - t) φ_C)) (Set.Icc 0 L) x =
        4 * (S.realOperator (T_horizon - t) A2φ) ⟨x, hx⟩ by linarith,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← Real.norm_eq_abs]
    linarith [((S.realOperator (T_horizon - t) A2φ).norm_coe_le_norm ⟨x, hx⟩).trans (hMT A2φ ht)]
  have h_odd (k : ℕ) (hk : k = 1 ∨ k = 3) (C_even : ℝ)
      (heven : ∀ t ∈ Set.Icc (0 : ℝ) T_horizon, ∀ x ∈ Set.Icc (0 : ℝ) L,
        |iteratedDerivWithin (k + 1) (u t) (Set.Icc 0 L) x| ≤ C_even) :
      ∀ t ∈ Set.Icc (0 : ℝ) T_horizon, ∀ x ∈ Set.Icc (0 : ℝ) L,
        |iteratedDerivWithin k (u t) (Set.Icc 0 L) x| ≤ (κ + L) * C_even := fun t ht x hx => by
    have hpow := (mem_compactHalfLaplacian_domainPow_two_iff L κ αL βL γL hL _).mp (hC4_t t)
    have heq_u : Set.EqOn (u t) (extIcc hL (S.realOperator (T_horizon - t) φ_C)) (Set.Icc 0 L) :=
      fun y hy => by rw [hu_eq t ht y hy, extIcc_apply hL _ hy]
    have h0_eq : iteratedDerivWithin k (u t) (Set.Icc 0 L) 0 =
        κ * iteratedDerivWithin (k + 1) (u t) (Set.Icc 0 L) 0 := by
      rw [iteratedDerivWithin_congr heq_u h0m, iteratedDerivWithin_congr heq_u h0m]
      rcases hk with rfl | rfl <;> [exact hpow.2.1; exact hpow.2.2.2.1]
    have hd : ∀ y ∈ Set.Icc 0 x, HasDerivWithinAt (iteratedDerivWithin k (u t) (Set.Icc 0 L))
          (iteratedDerivWithin (k + 1) (u t) (Set.Icc 0 L) y) (Set.Icc 0 x) y := fun y hy => by
      have hk_lt : (k : WithTop ℕ∞) < 4 := by rcases hk with rfl | rfl <;> norm_num
      have hdiff := (((hpow.1.congr heq_u).differentiableOn_iteratedDerivWithin hk_lt
        (uniqueDiffOn_Icc hL)) y ⟨hy.1, hy.2.trans hx.2⟩).hasDerivWithinAt
      rw [← iteratedDerivWithin_succ] at hdiff; exact hdiff.mono (Set.Icc_subset_Icc_right hx.2)
    have hmvt := (convex_Icc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun y hy => by simpa [Real.norm_eq_abs] using heven t ht y ⟨hy.1, hy.2.trans hx.2⟩)
      (Set.left_mem_Icc.mpr hx.1) (Set.right_mem_Icc.mpr hx.1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at hmvt
    have h0_bd : |iteratedDerivWithin k (u t) (Set.Icc 0 L) 0| ≤ κ * C_even := by
      rw [h0_eq, abs_mul, abs_of_nonneg hκ]; exact mul_le_mul_of_nonneg_left (heven t ht 0 h0m) hκ
    have htri := abs_add_le (iteratedDerivWithin k (u t) (Set.Icc 0 L) x -
      iteratedDerivWithin k (u t) (Set.Icc 0 L) 0) (iteratedDerivWithin k (u t) (Set.Icc 0 L) 0)
    rw [sub_add_cancel] at htri
    have hC0 : 0 ≤ C_even := (abs_nonneg _).trans (heven t ht x hx)
    calc |iteratedDerivWithin k (u t) (Set.Icc 0 L) x|
        ≤ C_even * x + κ * C_even := htri.trans (add_le_add hmvt h0_bd)
      _ ≤ C_even * L + κ * C_even := add_le_add (mul_le_mul_of_nonneg_left hx.2 hC0) le_rfl
      _ = (κ + L) * C_even := by ring
  refine ⟨fun j hj1 hj4 => ?_, fun x hx => ?_, MT * ‖A2φ‖, fun t ht x hx => ?_⟩
  · interval_cases j
    · exact ⟨(κ + L) * (2 * MT * ‖Aφ‖), h_odd 1 (Or.inl rfl) _ h2_bound⟩
    · exact ⟨2 * MT * ‖Aφ‖, h2_bound⟩
    · exact ⟨(κ + L) * (4 * MT * ‖A2φ‖), h_odd 3 (Or.inr rfl) _ h4_bound⟩
    · exact ⟨4 * MT * ‖A2φ‖, h4_bound⟩
  · exact (realOperator_time_deriv2 hT S hφ1 hAφ ⟨x, hx⟩).1.congr fun τ hτ => hu_eq τ hτ x hx
  · have h2 := realOperator_time_deriv2 hT S hφ1 hAφ ⟨x, hx⟩
    rw [iteratedDerivWithin_congr (fun τ hτ => hu_eq τ hτ x hx) ht, h2.2 t ht, ← Real.norm_eq_abs]
    exact ((S.realOperator (T_horizon - t) A2φ).norm_coe_le_norm ⟨x, hx⟩).trans (hMT A2φ ht)

/-- Sufficient conditions for compact sticky-reflecting backward regularity:
let `φ ∈ C^4([0, L])` satisfy the first- and second-order compatibility conditions
`φ'(0) = κ φ''(0)`, `φ'(L) = 0`, `φ'''(0) = κ φ''''(0)`, `φ'''(L) = 0`, and let `u` solve the
compact sticky-reflecting backward equation on `[0, T] × [0, L]`. Then `∂_x^j u` (`j = 1..4`)
and `∂_{tt} u` are uniformly bounded on `[0, T] × [0, L]`. -/
theorem prop_sufficient_condition_compact_reflecting {L κ T_horizon : ℝ}
    (hL : 0 < L) (hκ : 0 ≤ κ) (hT : 0 < T_horizon)
    {φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hφC4 : ContDiffOn ℝ 4 φ (Set.Icc 0 L))
    (hφ0 : iteratedDerivWithin 1 φ (Set.Icc 0 L) 0 = κ * iteratedDerivWithin 2 φ (Set.Icc 0 L) 0)
    (hφL : iteratedDerivWithin 1 φ (Set.Icc 0 L) L = 0)
    (hφ0' : iteratedDerivWithin 3 φ (Set.Icc 0 L) 0 = κ * iteratedDerivWithin 4 φ (Set.Icc 0 L) 0)
    (hφL' : iteratedDerivWithin 3 φ (Set.Icc 0 L) L = 0)
    (hu : IsReflectingStickyBackwardSolution L κ T_horizon φ u) :
    (∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T_horizon,
      ∀ x ∈ Set.Icc (0 : ℝ) L, |iteratedDerivWithin j (u t) (Set.Icc 0 L) x| ≤ C) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) L, ContDiffOn ℝ 2 (fun t => u t x) (Set.Icc 0 T_horizon)) ∧
    ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T_horizon, ∀ x ∈ Set.Icc (0 : ℝ) L,
      |iteratedDerivWithin 2 (fun τ => u τ x) (Set.Icc 0 T_horizon) t| ≤ C := by
  obtain ⟨S, hS, -⟩ := exists_semigroup_compactHalfLaplacian hL hκ le_rfl zero_le_one
    (Or.inr ⟨one_pos, le_rfl⟩)
  exact compactBackwardSolution_bounds_of_semigroup hL hκ hT S hS
    hφC4 hφ0 (by simpa using hφL) hφ0' (by simpa using hφL') hu

/-- General Wentzell extension on `[0, L]`:
if the reflecting condition at `x = L` is replaced by the general Wentzell boundary condition
`(1/2) ∂_{xx} u(t, L) + βL ∂_x u(t, L) + γL u(t, L) = 0` for arbitrary `βL, γL : ℝ` with the
corresponding first- and second-order Wentzell compatibility conditions on `φ ∈ C^4([0, L])`, then
the same uniform bounds on `∂_x^j u` (`j = 1..4`) and `∂_{tt} u` hold on `[0, T] × [0, L]`. -/
theorem remark_wentzell_extension_compact {L κ βL γL T_horizon : ℝ}
    (hL : 0 < L) (hκ : 0 ≤ κ) (hT : 0 < T_horizon)
    {φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hφC4 : ContDiffOn ℝ 4 φ (Set.Icc 0 L))
    (hφ0 : iteratedDerivWithin 1 φ (Set.Icc 0 L) 0 = κ * iteratedDerivWithin 2 φ (Set.Icc 0 L) 0)
    (hφL : (1 / 2 : ℝ) * iteratedDerivWithin 2 φ (Set.Icc 0 L) L +
      βL * iteratedDerivWithin 1 φ (Set.Icc 0 L) L + γL * φ L = 0)
    (hφ0' : iteratedDerivWithin 3 φ (Set.Icc 0 L) 0 = κ * iteratedDerivWithin 4 φ (Set.Icc 0 L) 0)
    (hφL' : (1 / 4 : ℝ) * iteratedDerivWithin 4 φ (Set.Icc 0 L) L +
      (βL / 2) * iteratedDerivWithin 3 φ (Set.Icc 0 L) L +
      (γL / 2) * iteratedDerivWithin 2 φ (Set.Icc 0 L) L = 0)
    (hu : IsWentzellBackwardSolution L κ βL γL T_horizon φ u) :
    (∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T_horizon,
      ∀ x ∈ Set.Icc (0 : ℝ) L, |iteratedDerivWithin j (u t) (Set.Icc 0 L) x| ≤ C) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) L, ContDiffOn ℝ 2 (fun t => u t x) (Set.Icc 0 T_horizon)) ∧
    ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T_horizon, ∀ x ∈ Set.Icc (0 : ℝ) L,
      |iteratedDerivWithin 2 (fun τ => u τ x) (Set.Icc 0 T_horizon) t| ≤ C := by
  obtain ⟨S, hS⟩ := exists_semigroup_wentzellHalfLaplacian (L := L) (κ := κ) (βL := βL)
    (γL := γL) hL hκ
  exact compactBackwardSolution_bounds_of_semigroup hL hκ hT S hS
    hφC4 hφ0 (by simpa using hφL) hφ0' (by simpa using hφL') hu

/-! ## Non-Vacuity Witness -/

/-- Explicit non-constant `C^∞` polynomial datum `φ(x) = x^5 (x - L)^5` on `[0, L]`. -/
@[expose] def nonvacuityWitness (L x : ℝ) : ℝ := x ^ 5 * (x - L) ^ 5

theorem nonvacuityWitness_ne_zero_midpoint {L : ℝ} (hL : 0 < L) :
    nonvacuityWitness L (L / 2) ≠ 0 := by
  simp only [nonvacuityWitness, ne_eq, mul_eq_zero, pow_eq_zero_iff', not_or, not_and]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

private lemma iteratedDeriv_sub_pow_five_mul_eq_zero (a : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g)
    {j : ℕ} (hj : j ≤ 4) : iteratedDeriv j (fun x => (x - a) ^ 5 * g x) a = 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop : ContDiffAt ℝ j _ a)
    ((hg.of_le (by exact_mod_cast hj)).contDiffAt)]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hij : i < 5 := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (by omega)
  rw [show iteratedDeriv i (fun x : ℝ => (x - a) ^ 5) a = 0 by
    rw [iteratedDeriv_comp_sub_const i (fun y : ℝ => y ^ 5) a]; dsimp only
    rw [sub_self, iteratedDeriv_fun_pow_zero]; split_ifs with h <;> [exact absurd h hij.ne; simp]]
  simp

theorem nonvacuityWitness_iteratedDerivWithin_endpoints {L : ℝ} (hL : 0 < L) {j : ℕ}
    (hj : j ≤ 4) : iteratedDerivWithin j (nonvacuityWitness L) (Set.Icc 0 L) 0 = 0 ∧
      iteratedDerivWithin j (nonvacuityWitness L) (Set.Icc 0 L) L = 0 := by
  have hC : ContDiff ℝ 4 (nonvacuityWitness L) := by unfold nonvacuityWitness; fun_prop
  have hs := uniqueDiffOn_Icc hL; have hL4 : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
  refine ⟨?_, ?_⟩
  · rw [iteratedDerivWithin_eq_iteratedDeriv hs (hC.contDiffAt.of_le hL4)
      (Set.left_mem_Icc.mpr hL.le)]; unfold nonvacuityWitness
    simpa using iteratedDeriv_sub_pow_five_mul_eq_zero 0 (g := fun x => (x - L) ^ 5)
      (by fun_prop) hj
  · rw [iteratedDerivWithin_eq_iteratedDeriv hs (hC.contDiffAt.of_le hL4)
      (Set.right_mem_Icc.mpr hL.le), show nonvacuityWitness L = fun x => (x - L) ^ 5 * x ^ 5 from
        funext fun x => by simp [nonvacuityWitness, mul_comm]]
    exact iteratedDeriv_sub_pow_five_mul_eq_zero L (g := fun x => x ^ 5) (by fun_prop) hj

/-- Non-vacuity of `prop_sufficient_condition_compact_reflecting`: for every `L > 0`, `κ ≥ 0`,
and `T > 0`, there exists a genuine classical backward solution `u` with non-constant terminal
datum `nonvacuityWitness L` satisfying all hypotheses and uniform fourth-order spatial and
second-order time bounds. -/
theorem exists_nondegenerate_compact_reflecting_solution {L κ T_horizon : ℝ}
    (hL : 0 < L) (hκ : 0 ≤ κ) (hT : 0 < T_horizon) :
    ∃ u : ℝ → ℝ → ℝ, IsReflectingStickyBackwardSolution L κ T_horizon (nonvacuityWitness L) u ∧
      u T_horizon (L / 2) ≠ 0 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T_horizon,
        ∀ x ∈ Set.Icc (0 : ℝ) L, |iteratedDerivWithin j (u t) (Set.Icc 0 L) x| ≤ C) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) L, ContDiffOn ℝ 2 (fun t => u t x) (Set.Icc 0 T_horizon)) ∧
      ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T_horizon, ∀ x ∈ Set.Icc (0 : ℝ) L,
        |iteratedDerivWithin 2 (fun τ => u τ x) (Set.Icc 0 T_horizon) t| ≤ C := by
  obtain ⟨S, hS, -⟩ := exists_semigroup_compactHalfLaplacian hL hκ le_rfl zero_le_one
    (Or.inr ⟨one_pos, le_rfl⟩)
  have hC4 : ContDiff ℝ 4 (nonvacuityWitness L) := by unfold nonvacuityWitness; fun_prop
  let φ_C : C(Set.Icc (0 : ℝ) L, ℝ) := ⟨fun x => nonvacuityWitness L x.1,
    hC4.continuous.comp continuous_subtype_val⟩
  have heq : Set.EqOn (extIcc hL φ_C) (nonvacuityWitness L) (Set.Icc 0 L) := fun x hx => by
    simp [φ_C, extIcc_apply hL _ hx]
  have e (j : ℕ) (hj : j ≤ 4) := nonvacuityWitness_iteratedDerivWithin_endpoints hL hj
  have hφ1 : φ_C ∈ S.generator.domain := by
    rw [hS, mem_compactHalfLaplacian_domain_iff]
    refine ⟨(hC4.contDiffOn.of_le (by norm_num)).congr heq, ?_, ?_⟩
    · rw [iteratedDerivWithin_congr heq (Set.left_mem_Icc.mpr hL.le),
        iteratedDerivWithin_congr heq (Set.left_mem_Icc.mpr hL.le),
        (e 1 (by norm_num)).1, (e 2 (by norm_num)).1, mul_zero]
    · simp only [zero_mul, zero_add, add_zero, one_mul]
      rw [iteratedDerivWithin_congr heq (Set.right_mem_Icc.mpr hL.le), (e 1 (by norm_num)).2]
  let u := semigroupBackwardSolution hL S φ_C T_horizon
  have hu : IsReflectingStickyBackwardSolution L κ T_horizon (nonvacuityWitness L) u :=
    semigroupBackwardSolution_isCompactBackwardSolution hL S hS (fun _ _ => rfl) hφ1
  have hbd := prop_sufficient_condition_compact_reflecting hL hκ hT hC4.contDiffOn
    (by rw [(e 1 (by norm_num)).1, (e 2 (by norm_num)).1, mul_zero]) (e 1 (by norm_num)).2
    (by rw [(e 3 (by norm_num)).1, (e 4 (by norm_num)).1, mul_zero]) (e 3 (by norm_num)).2 hu
  exact ⟨u, hu, by rw [hu.2.2.1 (L / 2) ⟨by linarith, by linarith⟩]; exact
    nonvacuityWitness_ne_zero_midpoint hL, hbd.1, hbd.2.1, hbd.2.2⟩

/-- Non-vacuity of `remark_wentzell_extension_compact` for arbitrary `L > 0`, `κ ≥ 0`,
`βL, γL : ℝ`, and `T > 0`: `nonvacuityWitness L` yields a genuine classical Wentzell backward
solution satisfying all compatibility conditions and uniform regularity bounds. -/
theorem exists_nondegenerate_wentzell_solution {L κ βL γL T_horizon : ℝ}
    (hL : 0 < L) (hκ : 0 ≤ κ) (hT : 0 < T_horizon) :
    ∃ u : ℝ → ℝ → ℝ,
      IsWentzellBackwardSolution L κ βL γL T_horizon (nonvacuityWitness L) u ∧
      u T_horizon (L / 2) ≠ 0 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T_horizon,
        ∀ x ∈ Set.Icc (0 : ℝ) L, |iteratedDerivWithin j (u t) (Set.Icc 0 L) x| ≤ C) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) L, ContDiffOn ℝ 2 (fun t => u t x) (Set.Icc 0 T_horizon)) ∧
      ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T_horizon, ∀ x ∈ Set.Icc (0 : ℝ) L,
        |iteratedDerivWithin 2 (fun τ => u τ x) (Set.Icc 0 T_horizon) t| ≤ C := by
  obtain ⟨S, hS⟩ := exists_semigroup_wentzellHalfLaplacian (L := L) (κ := κ) (βL := βL)
    (γL := γL) hL hκ
  have hC4 : ContDiff ℝ 4 (nonvacuityWitness L) := by unfold nonvacuityWitness; fun_prop
  let φ_C : C(Set.Icc (0 : ℝ) L, ℝ) := ⟨fun x => nonvacuityWitness L x.1,
    hC4.continuous.comp continuous_subtype_val⟩
  have heq : Set.EqOn (extIcc hL φ_C) (nonvacuityWitness L) (Set.Icc 0 L) := fun x hx => by
    simp [φ_C, extIcc_apply hL _ hx]
  have e (j : ℕ) (hj : j ≤ 4) := nonvacuityWitness_iteratedDerivWithin_endpoints hL hj
  have hφL_val : nonvacuityWitness L L = 0 := by simp [nonvacuityWitness]
  have hφ1 : φ_C ∈ S.generator.domain := by
    rw [hS, mem_wentzellHalfLaplacian_domain_iff]
    refine ⟨(hC4.contDiffOn.of_le (by norm_num)).congr heq, ?_, ?_⟩
    · rw [iteratedDerivWithin_congr heq (Set.left_mem_Icc.mpr hL.le),
        iteratedDerivWithin_congr heq (Set.left_mem_Icc.mpr hL.le),
        (e 1 (by norm_num)).1, (e 2 (by norm_num)).1, mul_zero]
    · rw [iteratedDerivWithin_congr heq (Set.right_mem_Icc.mpr hL.le),
        iteratedDerivWithin_congr heq (Set.right_mem_Icc.mpr hL.le),
        (e 2 (by norm_num)).2, (e 1 (by norm_num)).2]
      change (1 / 2 : ℝ) * 0 + βL * 0 + γL * nonvacuityWitness L L = 0
      rw [hφL_val]; ring
  let u := semigroupBackwardSolution hL S φ_C T_horizon
  have hu : IsWentzellBackwardSolution L κ βL γL T_horizon (nonvacuityWitness L) u :=
    semigroupBackwardSolution_isCompactBackwardSolution hL S hS (fun _ _ => rfl) hφ1
  have hbd := remark_wentzell_extension_compact hL hκ hT hC4.contDiffOn
    (by rw [(e 1 (by norm_num)).1, (e 2 (by norm_num)).1, mul_zero])
    (by rw [(e 2 (by norm_num)).2, (e 1 (by norm_num)).2, hφL_val]; ring)
    (by rw [(e 3 (by norm_num)).1, (e 4 (by norm_num)).1, mul_zero])
    (by rw [(e 4 (by norm_num)).2, (e 3 (by norm_num)).2, (e 2 (by norm_num)).2]; ring) hu
  exact ⟨u, hu, by rw [hu.2.2.1 (L / 2) ⟨by linarith, by linarith⟩]; exact
    nonvacuityWitness_ne_zero_midpoint hL, hbd.1, hbd.2.1, hbd.2.2⟩

/-- Negative-`βL` non-vacuity of `remark_wentzell_extension_compact` for every `L > 0`, `κ ≥ 0`,
`γL : ℝ`, and `T > 0`. -/
theorem exists_nondegenerate_wentzell_negative_beta_solution {L κ γL T_horizon : ℝ}
    (hL : 0 < L) (hκ : 0 ≤ κ) (hT : 0 < T_horizon) :
    ∃ βL : ℝ, βL < 0 ∧ ∃ u : ℝ → ℝ → ℝ,
      IsWentzellBackwardSolution L κ βL γL T_horizon (nonvacuityWitness L) u ∧
      u T_horizon (L / 2) ≠ 0 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T_horizon,
        ∀ x ∈ Set.Icc (0 : ℝ) L, |iteratedDerivWithin j (u t) (Set.Icc 0 L) x| ≤ C) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) L, ContDiffOn ℝ 2 (fun t => u t x) (Set.Icc 0 T_horizon)) ∧
      ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T_horizon, ∀ x ∈ Set.Icc (0 : ℝ) L,
        |iteratedDerivWithin 2 (fun τ => u τ x) (Set.Icc 0 T_horizon) t| ≤ C :=
  ⟨-1, by norm_num, exists_nondegenerate_wentzell_solution hL hκ hT⟩

private lemma explicitWentzellMode_derivs (κ c : ℝ) :
    let ψ : ℝ → ℝ := fun x => Real.cos x - κ * Real.sin x
    let ψ' : ℝ → ℝ := fun x => -Real.sin x - κ * Real.cos x
    ContDiff ℝ 4 (fun x => c * ψ x) ∧
      (∀ x : ℝ, iteratedDeriv 1 (fun y => c * ψ y) x = c * ψ' x) ∧
      (∀ x : ℝ, iteratedDeriv 2 (fun y => c * ψ y) x = -(c * ψ x)) ∧
      (∀ x : ℝ, iteratedDeriv 3 (fun y => c * ψ y) x = -(c * ψ' x)) ∧
      (∀ x : ℝ, iteratedDeriv 4 (fun y => c * ψ y) x = c * ψ x) := by
  intro ψ ψ'
  have h1 : ∀ x : ℝ, HasDerivAt (fun y => c * ψ y) (c * ψ' x) x := fun x =>
    ((Real.hasDerivAt_cos x).sub ((Real.hasDerivAt_sin x).const_mul κ)).const_mul c
  have h2 : ∀ x : ℝ, HasDerivAt (fun y => c * ψ' y) (-(c * ψ x)) x := fun x =>
    ((((Real.hasDerivAt_sin x).neg).sub
      ((Real.hasDerivAt_cos x).const_mul κ)).const_mul c).congr_deriv (by dsimp [ψ]; ring)
  have hd1 : deriv (fun y => c * ψ y) = fun x => c * ψ' x := funext fun x => (h1 x).deriv
  have hd2 : deriv (fun y => c * ψ' y) = fun x => -(c * ψ x) := funext fun x => (h2 x).deriv
  have hid1 : ∀ x : ℝ, iteratedDeriv 1 (fun y => c * ψ y) x = c * ψ' x := fun x => by
    rw [iteratedDeriv_one, hd1]
  have hid2 : ∀ x : ℝ, iteratedDeriv 2 (fun y => c * ψ y) x = -(c * ψ x) := fun x => by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]
  have hid3 : ∀ x : ℝ, iteratedDeriv 3 (fun y => c * ψ y) x = -(c * ψ' x) := fun x => by
    rw [iteratedDeriv_succ, show iteratedDeriv 2 (fun y => c * ψ y) = fun y => -(c * ψ y) from
      funext hid2]
    exact (h1 x).neg.deriv
  have hid4 : ∀ x : ℝ, iteratedDeriv 4 (fun y => c * ψ y) x = c * ψ x := fun x => by
    rw [iteratedDeriv_succ, show iteratedDeriv 3 (fun y => c * ψ y) = fun y => -(c * ψ' y) from
      funext hid3]
    exact ((h2 x).neg.congr_deriv (neg_neg (c * ψ x))).deriv
  have hdiff0 : Differentiable ℝ (fun y => c * ψ y) := fun x => (h1 x).differentiableAt
  have hdiff1 : Differentiable ℝ (fun y => c * ψ' y) := fun x => (h2 x).differentiableAt
  have hcont4 : ContDiff ℝ 4 (fun y => c * ψ y) := by
    rw [show (4 : WithTop ℕ∞) = ((4 : ℕ) : WithTop ℕ∞) from rfl, contDiff_nat_iff_iteratedDeriv]
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · interval_cases m
      · simpa [iteratedDeriv_zero] using hdiff0.continuous
      · rw [show iteratedDeriv 1 (fun y => c * ψ y) = fun x => c * ψ' x from funext hid1]
        exact hdiff1.continuous
      · rw [show iteratedDeriv 2 (fun y => c * ψ y) = fun x => -(c * ψ x) from funext hid2]
        exact hdiff0.continuous.neg
      · rw [show iteratedDeriv 3 (fun y => c * ψ y) = fun x => -(c * ψ' x) from funext hid3]
        exact hdiff1.continuous.neg
      · rw [show iteratedDeriv 4 (fun y => c * ψ y) = fun x => c * ψ x from funext hid4]
        exact hdiff0.continuous
    · interval_cases m
      · simpa [iteratedDeriv_zero] using hdiff0
      · rw [show iteratedDeriv 1 (fun y => c * ψ y) = fun x => c * ψ' x from funext hid1]
        exact hdiff1
      · rw [show iteratedDeriv 2 (fun y => c * ψ y) = fun x => -(c * ψ x) from funext hid2]
        exact hdiff0.neg
      · rw [show iteratedDeriv 3 (fun y => c * ψ y) = fun x => -(c * ψ' x) from funext hid3]
        exact hdiff1.neg
  exact ⟨hcont4, hid1, hid2, hid3, hid4⟩

/-- Explicit closed-form non-degenerate Wentzell backward solution on `[0, T] × [0, π]` with
strictly negative boundary drift coefficient `βL = -1 < 0`, `γL = 1 / 2 - κ`, and non-vanishing
Wentzell boundary traces `u(T, π) = -exp(T/2) ≠ 0`, `∂_{xx} u(T, π) = exp(T/2) ≠ 0`, and
`∂_x u(T, π) = κ exp(T/2)` (nonzero for `κ > 0`). -/
theorem exists_explicit_wentzell_negative_beta_solution {κ T_horizon : ℝ}
    (hκ : 0 ≤ κ) (hT : 0 < T_horizon) :
    let φ : ℝ → ℝ := fun x => Real.exp (T_horizon / 2) * (Real.cos x - κ * Real.sin x)
    ∃ u : ℝ → ℝ → ℝ,
      (-1 : ℝ) < 0 ∧
      IsWentzellBackwardSolution Real.pi κ (-1) (1 / 2 - κ) T_horizon φ u ∧
      u T_horizon Real.pi ≠ 0 ∧
      iteratedDerivWithin 2 (u T_horizon) (Set.Icc 0 Real.pi) Real.pi ≠ 0 ∧
      (0 < κ → iteratedDerivWithin 1 (u T_horizon) (Set.Icc 0 Real.pi) Real.pi ≠ 0) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T_horizon,
        ∀ x ∈ Set.Icc (0 : ℝ) Real.pi,
          |iteratedDerivWithin j (u t) (Set.Icc 0 Real.pi) x| ≤ C) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) Real.pi,
        ContDiffOn ℝ 2 (fun t => u t x) (Set.Icc 0 T_horizon)) ∧
      ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T_horizon, ∀ x ∈ Set.Icc (0 : ℝ) Real.pi,
        |iteratedDerivWithin 2 (fun τ => u τ x) (Set.Icc 0 T_horizon) t| ≤ C := by
  intro φ
  let ψ : ℝ → ℝ := fun x => Real.cos x - κ * Real.sin x
  let ψ' : ℝ → ℝ := fun x => -Real.sin x - κ * Real.cos x
  let u : ℝ → ℝ → ℝ := fun t x => Real.exp (t / 2) * ψ x
  have hpi := Real.pi_pos
  have hs := uniqueDiffOn_Icc hpi
  have h0m := Set.left_mem_Icc.mpr hpi.le
  have hLm := Set.right_mem_Icc.mpr hpi.le
  have hmode (c : ℝ) := explicitWentzellMode_derivs κ c
  have hid_w (c : ℝ) {j : ℕ} (hj : j ≤ 4) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) Real.pi) :
      iteratedDerivWithin j (fun y => c * ψ y) (Set.Icc 0 Real.pi) x =
        iteratedDeriv j (fun y => c * ψ y) x :=
    iteratedDerivWithin_eq_iteratedDeriv hs
      ((hmode c).1.contDiffAt.of_le (by exact_mod_cast hj)) hx
  have hu2_eq (t : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) Real.pi) :
      iteratedDerivWithin 2 (u t) (Set.Icc 0 Real.pi) x = -(u t x) := by
    change iteratedDerivWithin 2 (fun y => Real.exp (t / 2) * ψ y) (Set.Icc 0 Real.pi) x = _
    rw [hid_w _ (by norm_num) hx, (hmode _).2.2.1 x]
  have hcont_u : Continuous (Function.uncurry u) := by
    have he1 : Continuous (fun p : ℝ × ℝ => Real.exp (p.1 / 2)) :=
      Real.continuous_exp.comp (continuous_fst.div_const 2)
    have he2 : Continuous (fun p : ℝ × ℝ => Real.cos p.2 - κ * Real.sin p.2) :=
      (Real.continuous_cos.comp continuous_snd).sub
        (continuous_const.mul (Real.continuous_sin.comp continuous_snd))
    exact he1.mul he2
  have hu : IsWentzellBackwardSolution Real.pi κ (-1) (1 / 2 - κ) T_horizon φ u := by
    refine ⟨hcont_u.continuousOn, ?_, fun _ _ => rfl, fun t _ => ⟨?_, ?_, ?_⟩, fun x hx t _ => ?_⟩
    · refine hcont_u.neg.continuousOn.congr fun ⟨t, x⟩ ⟨_, hx⟩ => ?_
      change iteratedDerivWithin 2 (u t) (Set.Icc 0 Real.pi) x = -(u t x)
      exact hu2_eq t hx
    · exact ((hmode _).1.of_le (by norm_num)).contDiffOn
    · rw [hid_w _ (by norm_num) h0m, (hmode _).2.1 0, hid_w _ (by norm_num) h0m, (hmode _).2.2.1 0]
      dsimp [ψ, ψ']; simp; ring
    · rw [hid_w _ (by norm_num) hLm, (hmode _).2.2.1 Real.pi,
        hid_w _ (by norm_num) hLm, (hmode _).2.1 Real.pi]
      dsimp [u, ψ, ψ']; simp; ring
    · rw [hu2_eq t hx]
      have hd : HasDerivAt (fun τ => Real.exp (τ / 2) * ψ x)
          (-((1 / 2 : ℝ) * -(Real.exp (t / 2) * ψ x))) t := by
        have ht1 : HasDerivAt (fun τ : ℝ => τ / 2) (1 / 2 : ℝ) t :=
          (hasDerivAt_id' t).div_const 2
        exact ((ht1.exp).mul_const (ψ x)).congr_deriv (by ring)
      exact hd.hasDerivWithinAt
  have hφC4 : ContDiffOn ℝ 4 φ (Set.Icc 0 Real.pi) :=
    (hmode (Real.exp (T_horizon / 2))).1.contDiffOn
  have hφ0 : iteratedDerivWithin 1 φ (Set.Icc 0 Real.pi) 0 =
      κ * iteratedDerivWithin 2 φ (Set.Icc 0 Real.pi) 0 := by
    rw [hid_w _ (by norm_num) h0m, (hmode _).2.1 0, hid_w _ (by norm_num) h0m, (hmode _).2.2.1 0]
    dsimp [ψ, ψ']; simp; ring
  have hφL : (1 / 2 : ℝ) * iteratedDerivWithin 2 φ (Set.Icc 0 Real.pi) Real.pi +
      (-1 : ℝ) * iteratedDerivWithin 1 φ (Set.Icc 0 Real.pi) Real.pi +
      (1 / 2 - κ) * φ Real.pi = 0 := by
    rw [hid_w _ (by norm_num) hLm, (hmode _).2.2.1 Real.pi,
      hid_w _ (by norm_num) hLm, (hmode _).2.1 Real.pi]
    dsimp [φ, ψ, ψ']; simp; ring
  have hφ0' : iteratedDerivWithin 3 φ (Set.Icc 0 Real.pi) 0 =
      κ * iteratedDerivWithin 4 φ (Set.Icc 0 Real.pi) 0 := by
    rw [hid_w _ (by norm_num) h0m, (hmode _).2.2.2.1 0,
      hid_w _ (by norm_num) h0m, (hmode _).2.2.2.2 0]
    dsimp [ψ, ψ']; simp; ring
  have hφL' : (1 / 4 : ℝ) * iteratedDerivWithin 4 φ (Set.Icc 0 Real.pi) Real.pi +
      ((-1 : ℝ) / 2) * iteratedDerivWithin 3 φ (Set.Icc 0 Real.pi) Real.pi +
      ((1 / 2 - κ) / 2) * iteratedDerivWithin 2 φ (Set.Icc 0 Real.pi) Real.pi = 0 := by
    rw [hid_w _ (by norm_num) hLm, (hmode _).2.2.2.2 Real.pi,
      hid_w _ (by norm_num) hLm, (hmode _).2.2.2.1 Real.pi,
      hid_w _ (by norm_num) hLm, (hmode _).2.2.1 Real.pi]
    dsimp [ψ, ψ']; simp; ring
  have hbd := remark_wentzell_extension_compact hpi hκ hT hφC4 hφ0 hφL hφ0' hφL' hu
  have hval_pi : u T_horizon Real.pi ≠ 0 := by dsimp [u, ψ]; simp
  have hd2_pi : iteratedDerivWithin 2 (u T_horizon) (Set.Icc 0 Real.pi) Real.pi ≠ 0 := by
    rw [hu2_eq T_horizon hLm]; exact neg_ne_zero.mpr hval_pi
  have hd1_pi : 0 < κ → iteratedDerivWithin 1 (u T_horizon) (Set.Icc 0 Real.pi) Real.pi ≠ 0 := by
    intro hκpos
    change iteratedDerivWithin 1 (fun y => Real.exp (T_horizon / 2) * ψ y)
      (Set.Icc 0 Real.pi) Real.pi ≠ 0
    rw [hid_w _ (by norm_num) hLm, (hmode _).2.1 Real.pi,
      show Real.exp (T_horizon / 2) * ψ' Real.pi = Real.exp (T_horizon / 2) * κ by
        dsimp [ψ']; simp [Real.sin_pi, Real.cos_pi]]
    exact mul_ne_zero (Real.exp_pos _).ne' hκpos.ne'
  exact ⟨u, by norm_num, hu, hval_pi, hd2_pi, hd1_pi, hbd.1, hbd.2.1, hbd.2.2⟩

end Papers.arxiv_2606_27259

end
