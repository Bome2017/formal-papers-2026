module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaobo Jing, Leiyi Dong, Jia Zhao,
   "High-Order Variable-Scaled Energetic Variational Neural Networks for Phase-Field Gradient
   Flows", arXiv:2609.25489, https://arxiv.org/abs/2609.25489. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2609_25489.MultiStageStability
public import Papers.arxiv_2609_25489.OrderConditions

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Formal One-Step Consistency for High-Order Multi-Stage Variational Schemes

This module formalizes Theorem 3 of Section 3.2 of `arXiv:2609.25489`
(*High-Order Variable-Scaled Energetic Variational Neural Networks for Phase-Field Gradient Flows*
by Xiaobo Jing, Leiyi Dong, and Jia Zhao).

Specifically, it formalizes:
- Derivation of the stage Euler–Lagrange optimality equation
  `stageRowSum γ m • (U m.succ - U 0) =`
  `-τ • gradE (U m.succ) + ∑ i ∈ Iic m with 0 < i, γ m i • (U i.castSucc - U 0)`
  directly from the exact variational minimization predicate `IsExactKStageStep`
  (`stage_euler_lagrange_of_isExactKStageStep`).
- Exact 0th-, 1st-, 2nd-, and 3rd-order Taylor derivatives of the continuous gradient-flow
  trajectory `τ ↦ φ(t_n + τ)` and of smooth stage branches `U m τ` satisfying the stage
  Euler–Lagrange equations.
- Formal one-step consistency (`Theorem 3`, ) at orders 1, 2, and 3:
  - `first_order_consistency` (`O(τ^2)` local truncation error when `β_{1,k} = 1`),
  - `second_order_consistency` (`O(τ^3)` local truncation error when
    `β_{1,k} = 1, β_{2,k} = 1/2`),
  - `third_order_consistency` (`O(τ^4)` local truncation error when
    `β_{1..4,k} = (1, 1/2, 1/6, 1/6)`).
- A concrete non-vacuity witness `exists_gammaOrder2_quadratic_consistency_witness` instantiating
  the 3-stage second-order scheme `secondOrderGamma` (`gammaOrder2`) on `H = ℝ` with quadratic
  energy `E(u) = u^2 / 2` and exact gradient flow `φ(t) = exp(-t)`, constructing explicit smooth
  stage branches `U 0, U 1, U 2, U 3` that globally minimize every stage objective for `τ > 0`
  and satisfy `U 3 τ - φ(t_n + τ) = O(τ^3)`.

## Main declarations

- **Stage Euler–Lagrange optimality**:
  `stage_euler_lagrange_of_isExactKStageStep`.
- **Formal one-step consistency (Theorem 3)**:
  `first_order_consistency`, `second_order_consistency`, `third_order_consistency`.
- **Concrete 3-stage second-order non-vacuity witness**:
  `exists_gammaOrder2_quadratic_consistency_witness`.

## Source correspondence

From `arXiv:2609.25489` (Section 3.2):

- :
  `stage_euler_lagrange_of_isExactKStageStep`, `first_order_consistency`,
  `second_order_consistency`, `third_order_consistency`,
  `exists_gammaOrder2_quadratic_consistency_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25489

open Asymptotics Filter InnerProductSpace Set
open scoped RealInnerProductSpace Topology

/-! ### Stage Euler–Lagrange Equation from Exact Stage Minimization -/

section StageEulerLagrange

variable {k : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma fin_Iic_eq_insert_zero_filter {k : ℕ} (m : Fin k) :
    Finset.Iic m = insert ⟨0, Nat.pos_of_ne_zero (by have := m.isLt; omega)⟩
      (Finset.filter (fun i : Fin k ↦ 0 < i.1) (Finset.Iic m)) := by
  ext i
  simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_filter, Fin.le_def, Fin.ext_iff]
  omega

/-- Discrete stage Euler–Lagrange equation derived directly from `IsExactKStageStep E γ τ U`:
at an unconstrained minimizer `U m.succ` of `stageObj E γ τ U m` with `τ ≠ 0`,
`stageRowSum γ m • (U m.succ - U 0)` equals
`-τ • gradE (U m.succ) + ∑ i ∈ Iic m with 0 < i, γ m i • (U i.castSucc - U 0)`.
-/
theorem stage_euler_lagrange_of_isExactKStageStep {E : H → ℝ} {gradE : H → H}
    {γ : Fin k → Fin k → ℝ} {τ : ℝ} (hτ : τ ≠ 0) {U : Fin (k + 1) → H}
    (hexact : IsExactKStageStep E γ τ U) (m : Fin k)
    (hgrad : HasGradientAt E (gradE (U m.succ)) (U m.succ)) :
    stageRowSum γ m • (U m.succ - U 0) =
      -τ • gradE (U m.succ) +
        ∑ i ∈ Finset.filter (fun i : Fin k ↦ 0 < i.1) (Finset.Iic m),
          γ m i • (U i.castSucc - U 0) := by
  set S_pos := Finset.filter (fun i : Fin k ↦ 0 < i.1) (Finset.Iic m)
  set r : H :=
    stageRowSum γ m • (U m.succ - U 0) + τ • gradE (U m.succ) -
      ∑ i ∈ S_pos, γ m i • (U i.castSucc - U 0)
  have hr_eq :
      ∑ i ∈ Finset.Iic m, γ m i • (U m.succ - U i.castSucc) + τ • gradE (U m.succ) = r := by
    have hsplit :
        ∑ i ∈ Finset.Iic m, γ m i • (U m.succ - U i.castSucc) =
          stageRowSum γ m • (U m.succ - U 0) -
            ∑ i ∈ Finset.Iic m, γ m i • (U i.castSucc - U 0) := by
      rw [stageRowSum_def, Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← smul_sub]
      congr 1
      abel
    have hshift :
        ∑ i ∈ Finset.Iic m, γ m i • (U i.castSucc - U 0) =
          ∑ i ∈ S_pos, γ m i • (U i.castSucc - U 0) := by
      rw [fin_Iic_eq_insert_zero_filter m]
      have hnotmem :
          (⟨0, Nat.pos_of_ne_zero (by have := m.isLt; omega)⟩ : Fin k) ∉ S_pos := by
        simp [S_pos]
      rw [Finset.sum_insert hnotmem]
      have hz :
          (⟨0, Nat.pos_of_ne_zero (by have := m.isLt; omega)⟩ : Fin k).castSucc =
            (0 : Fin (k + 1)) :=
        Fin.ext rfl
      simp [hz]
    rw [hsplit, hshift]
    simp only [r]
    abel
  suffices hr0 : r = 0 by
    have h1 : stageRowSum γ m • (U m.succ - U 0) + τ • gradE (U m.succ) -
        ∑ i ∈ S_pos, γ m i • (U i.castSucc - U 0) = 0 := hr0
    calc
      stageRowSum γ m • (U m.succ - U 0) =
          (stageRowSum γ m • (U m.succ - U 0) + τ • gradE (U m.succ) -
            ∑ i ∈ S_pos, γ m i • (U i.castSucc - U 0)) -
            τ • gradE (U m.succ) +
            ∑ i ∈ S_pos, γ m i • (U i.castSucc - U 0) := by abel
      _ = -τ • gradE (U m.succ) +
            ∑ i ∈ S_pos, γ m i • (U i.castSucc - U 0) := by
          rw [h1, zero_sub, neg_smul]
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  have hline : HasDerivAt (fun s : ℝ ↦ U m.succ + s • r) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const r).const_add (U m.succ)
  have hgrad0 : HasGradientAt E (gradE (U m.succ)) (U m.succ + (0 : ℝ) • r) := by
    simpa using hgrad
  have hE : HasDerivAt (fun s : ℝ ↦ E (U m.succ + s • r)) ⟪gradE (U m.succ), r⟫ 0 := by
    convert (hgrad0.hasFDerivAt.comp (0 : ℝ) hline.hasFDerivAt).hasDerivAt <;> simp
  have hterm_deriv : ∀ i ∈ Finset.Iic m,
      HasDerivAt (fun s : ℝ ↦ (γ m i / (2 * τ)) * ‖(U m.succ + s • r) - U i.castSucc‖ ^ 2)
        ((1 / τ) * ⟪γ m i • (U m.succ - U i.castSucc), r⟫) 0 := by
    intro i _
    have hdiff : HasDerivAt (fun s : ℝ ↦ (U m.succ + s • r) - U i.castSucc) r 0 := by
      simpa [add_sub_right_comm] using hline.sub_const (U i.castSucc)
    have hinner := hdiff.inner ℝ hdiff
    have hrew : (fun s : ℝ ↦ ‖(U m.succ + s • r) - U i.castSucc‖ ^ 2) =
        (fun s : ℝ ↦ ⟪(U m.succ + s • r) - U i.castSucc, (U m.succ + s • r) - U i.castSucc⟫) := by
      ext s
      rw [real_inner_self_eq_norm_sq]
    have hsq : HasDerivAt (fun s : ℝ ↦ ‖(U m.succ + s • r) - U i.castSucc‖ ^ 2)
        (2 * ⟪U m.succ - U i.castSucc, r⟫) 0 := by
      rw [hrew]
      refine hinner.congr_deriv ?_
      simp [real_inner_comm, two_mul]
    refine (hsq.const_mul (γ m i / (2 * τ))).congr_deriv ?_
    rw [inner_smul_left, RCLike.conj_to_real]
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    field_simp [hτ, h2]
  have hpen :
      HasDerivAt (fun s : ℝ ↦ stagePenalty γ τ U m (U m.succ + s • r))
        ((1 / τ) * ⟪∑ i ∈ Finset.Iic m, γ m i • (U m.succ - U i.castSucc), r⟫) 0 := by
    have hsum := HasDerivAt.sum fun i hi ↦ hterm_deriv i hi
    have hfn :
        (∑ i ∈ Finset.Iic m, fun s : ℝ ↦
          (γ m i / (2 * τ)) * ‖(U m.succ + s • r) - U i.castSucc‖ ^ 2) =
        (fun s : ℝ ↦ stagePenalty γ τ U m (U m.succ + s • r)) := by
      ext s
      simp [stagePenalty_def]
    rw [hfn] at hsum
    refine hsum.congr_deriv ?_
    rw [← Finset.mul_sum, sum_inner]
  have hobj :
      HasDerivAt (fun s : ℝ ↦ stageObj E γ τ U m (U m.succ + s • r))
        ((1 / τ) * ⟪r, r⟫) 0 := by
    have htot := hE.add hpen
    have hfn :
        ((fun s : ℝ ↦ E (U m.succ + s • r)) +
          fun s : ℝ ↦ stagePenalty γ τ U m (U m.succ + s • r)) =
        (fun s : ℝ ↦ stageObj E γ τ U m (U m.succ + s • r)) := by
      ext s
      simp [stageObj_def, stagePenalty_def]
    rw [hfn] at htot
    refine htot.congr_deriv ?_
    rw [← hr_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    field_simp [hτ]
    ring
  have hloc : IsLocalMin (fun s : ℝ ↦ stageObj E γ τ U m (U m.succ + s • r)) 0 :=
    Filter.Eventually.of_forall fun s ↦ by
      simpa using (isExactKStageStep_def E γ τ U).mp hexact m (U m.succ + s • r)
  have hzero : (1 / τ) * ⟪r, r⟫ = 0 := hloc.hasDerivAt_eq_zero hobj
  rcases mul_eq_zero.mp hzero with htau0 | hinner0
  · exact absurd htau0 (one_div_ne_zero hτ)
  · exact hinner0

end StageEulerLagrange

/-! ### Formal One-Step Consistency for Exact Stage Solves -/

section OneStepConsistency

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private lemma taylorWithinEval_univ_eq_of_iteratedDeriv_eq {f g : ℝ → H} {p : ℕ}
    (hderiv : ∀ j ≤ p, iteratedDeriv j f 0 = iteratedDeriv j g 0) (τ : ℝ) :
    taylorWithinEval f p univ 0 τ = taylorWithinEval g p univ 0 τ := by
  induction p with
  | zero =>
    simpa [taylorWithinEval_self] using hderiv 0 le_rfl
  | succ p ih =>
    rw [taylorWithinEval_succ, taylorWithinEval_succ]
    rw [ih (fun j hj ↦ hderiv j (Nat.le_succ_of_le hj))]
    rw [iteratedDerivWithin_univ, iteratedDerivWithin_univ, hderiv (p + 1) le_rfl]

private lemma isBigO_sub_taylorWithinEval_univ {f : ℝ → H} {p : ℕ} (hf : ContDiff ℝ (p + 1) f) :
    (fun τ : ℝ ↦ f τ - taylorWithinEval f p univ 0 τ) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ (p + 1)) := by
  have hrem := (taylor_isLittleO_univ (x₀ := (0 : ℝ)) (n := p + 1) hf).isBigO
  simp only [sub_zero] at hrem
  set c : ℝ := ((p + 1 : ℝ) * (Nat.factorial p : ℝ))⁻¹
  have hlast :
      (fun τ : ℝ ↦ (c * τ ^ (p + 1)) • iteratedDeriv (p + 1) f 0) =O[𝓝 0]
        (fun τ : ℝ ↦ τ ^ (p + 1)) := by
    refine IsBigO.of_bound (|c| * ‖iteratedDeriv (p + 1) f 0‖) ?_
    refine Filter.Eventually.of_forall fun τ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have h1 : |c| * |τ ^ (p + 1)| * ‖iteratedDeriv (p + 1) f 0‖ =
        |c| * ‖iteratedDeriv (p + 1) f 0‖ * |τ ^ (p + 1)| := by ring
    exact le_of_eq h1
  have hsum := hrem.add hlast
  have heq_fn :
      (fun x : ℝ ↦ f x - taylorWithinEval f (p + 1) univ 0 x +
        (c * x ^ (p + 1)) • iteratedDeriv (p + 1) f 0) =
        (fun τ : ℝ ↦ f τ - taylorWithinEval f p univ 0 τ) := by
    ext τ
    rw [taylorWithinEval_succ, iteratedDerivWithin_univ]
    simp only [sub_zero, c]
    abel
  rwa [heq_fn] at hsum

private lemma isBigO_sub_of_iteratedDeriv_eq {f g : ℝ → H} {p : ℕ}
    (hf : ContDiff ℝ (p + 1) f) (hg : ContDiff ℝ (p + 1) g)
    (hderiv : ∀ j ≤ p, iteratedDeriv j f 0 = iteratedDeriv j g 0) :
    (fun τ ↦ f τ - g τ) =O[𝓝[>] 0] (fun τ ↦ τ ^ (p + 1)) := by
  have hdiff := (isBigO_sub_taylorWithinEval_univ hf).sub (isBigO_sub_taylorWithinEval_univ hg)
  have hcongr :
      (fun τ ↦ (f τ - taylorWithinEval f p univ 0 τ) - (g τ - taylorWithinEval g p univ 0 τ)) =
        (fun τ ↦ f τ - g τ) := by
    ext τ
    rw [taylorWithinEval_univ_eq_of_iteratedDeriv_eq hderiv τ]
    abel
  rw [hcongr] at hdiff
  exact hdiff.mono nhdsWithin_le_nhds

private lemma iteratedDeriv_eq_of_eventuallyEq_nhdsGT {f g : ℝ → H} {n : ℕ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (heq : f =ᶠ[𝓝[>] 0] g) :
    iteratedDeriv n f 0 = iteratedDeriv n g 0 := by
  induction n generalizing f g with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact tendsto_nhds_unique
      (hf.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm)
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hf' : ContDiff ℝ n (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    have hg' : ContDiff ℝ n (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
    refine ih hf' hg' ?_
    change ∀ᶠ x in 𝓝[>] 0, f x = g x at heq
    change ∀ᶠ x in 𝓝[>] 0, deriv f x = deriv g x
    rw [eventually_nhdsWithin_iff] at heq ⊢
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp heq
    refine Metric.mem_nhds_iff.mpr ⟨ε, hε, fun τ hτ hτpos ↦ ?_⟩
    have hdist : dist τ 0 < ε := hτ
    rw [Real.dist_eq, sub_zero, abs_of_pos hτpos] at hdist
    have hmem : Ioo (0 : ℝ) ε ∈ 𝓝 τ := Ioo_mem_nhds hτpos hdist
    have hev : f =ᶠ[𝓝 τ] g := Filter.eventually_of_mem hmem fun s hs ↦
      hball (Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2)) hs.1
    exact hev.deriv_eq

private lemma iteratedDeriv_comp_const_add_zero {φ : ℝ → H} {n : ℕ} (hφ : ContDiff ℝ n φ)
    (t_n : ℝ) :
    iteratedDeriv n (fun τ ↦ φ (t_n + τ)) 0 = iteratedDeriv n φ t_n := by
  have h : ∀ k : ℕ, ∀ f : ℝ → H, ContDiff ℝ k f → ∀ τ : ℝ,
      iteratedDeriv k (fun s ↦ f (t_n + s)) τ = iteratedDeriv k f (t_n + τ) := by
    intro k
    induction k with
    | zero => intro f _ τ; simp [iteratedDeriv_zero]
    | succ k ih =>
      intro f hf τ
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
      have hf' : ContDiff ℝ k (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
      have hderiv_shift : deriv (fun s ↦ f (t_n + s)) = fun s ↦ deriv f (t_n + s) := by
        ext s
        have hcomp :=
          ((hf1.differentiable one_ne_zero (t_n + s)).hasDerivAt.scomp s
            ((hasDerivAt_id s).const_add t_n))
        simpa [Function.comp_def] using hcomp.deriv
      rw [hderiv_shift]
      exact ih (deriv f) hf' τ
  simpa using h n φ hφ 0

private lemma exact_flow_iteratedDerivs {φ : ℝ → H} {gradE : H → H} {t_n : ℝ} {U₀ : H}
    (hφ : ContDiff ℝ 4 φ) (hgradE : ContDiff ℝ 3 gradE)
    (hode : ∀ t : ℝ, deriv φ t = -gradE (φ t)) (hinit : φ t_n = U₀) :
    let ψ : ℝ → H := fun τ ↦ φ (t_n + τ)
    iteratedDeriv 0 ψ 0 = U₀ ∧
    iteratedDeriv 1 ψ 0 = -gradE U₀ ∧
    iteratedDeriv 2 ψ 0 = fderiv ℝ gradE U₀ (gradE U₀) ∧
    iteratedDeriv 3 ψ 0 =
      -(fderiv ℝ (fderiv ℝ gradE) U₀ (gradE U₀)) (gradE U₀) -
        fderiv ℝ gradE U₀ (fderiv ℝ gradE U₀ (gradE U₀)) := by
  intro ψ
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hgrad1 : ContDiff ℝ 1 gradE := hgradE.of_le (by norm_num)
  have hgrad2 : ContDiff ℝ 2 gradE := hgradE.of_le (by norm_num)
  have hd1 : ∀ t : ℝ, iteratedDeriv 1 φ t = -gradE (φ t) := by
    intro t; rw [iteratedDeriv_one]; exact hode t
  have hd2 : ∀ t : ℝ, iteratedDeriv 2 φ t = fderiv ℝ gradE (φ t) (gradE (φ t)) := by
    intro t
    have hderiv_eq : deriv φ = fun s ↦ -gradE (φ s) := funext hode
    rw [iteratedDeriv_succ', hderiv_eq]
    have h1 : HasFDerivAt gradE (fderiv ℝ gradE (φ t)) (φ t) :=
      (hgrad1.differentiable one_ne_zero (φ t)).hasFDerivAt
    have h2 : HasDerivAt φ (-gradE (φ t)) t := by
      rw [← hode t]; exact (hφ1.differentiable one_ne_zero t).hasDerivAt
    have hcomp : HasDerivAt (fun s ↦ -gradE (φ s)) (-(fderiv ℝ gradE (φ t) (-gradE (φ t)))) t :=
      (h1.comp_hasDerivAt t h2).neg
    rw [iteratedDeriv_one, hcomp.deriv]
    simp [map_neg]
  have hd3 :
      iteratedDeriv 3 φ t_n =
        -(fderiv ℝ (fderiv ℝ gradE) U₀ (gradE U₀)) (gradE U₀) -
          fderiv ℝ gradE U₀ (fderiv ℝ gradE U₀ (gradE U₀)) := by
    rw [iteratedDeriv_succ, funext hd2]
    have hφ_at : HasDerivAt φ (-gradE U₀) t_n := by
      rw [← hinit, ← hode t_n]; exact (hφ1.differentiable one_ne_zero t_n).hasDerivAt
    have hDG_diff : Differentiable ℝ (fderiv ℝ gradE) :=
      (hgrad2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    have hc :
        HasDerivAt (fun s ↦ fderiv ℝ gradE (φ s))
          (fderiv ℝ (fderiv ℝ gradE) U₀ (-gradE U₀)) t_n := by
      have hf := (hDG_diff (φ t_n)).hasFDerivAt.comp_hasDerivAt t_n hφ_at
      rw [hinit] at hf
      exact hf
    have hu :
        HasDerivAt (fun s ↦ gradE (φ s))
          (fderiv ℝ gradE U₀ (-gradE U₀)) t_n := by
      have hf := ((hgrad1.differentiable one_ne_zero (φ t_n)).hasFDerivAt).comp_hasDerivAt t_n hφ_at
      rw [hinit] at hf
      exact hf
    have hclm := hc.clm_apply hu
    rw [hclm.deriv]
    simp only [hinit, map_neg, neg_apply]
    abel
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [iteratedDeriv_comp_const_add_zero (hφ.of_le (by norm_num)), iteratedDeriv_zero, hinit]
  · rw [iteratedDeriv_comp_const_add_zero (hφ.of_le (by norm_num)), hd1 t_n, hinit]
  · rw [iteratedDeriv_comp_const_add_zero (hφ.of_le (by norm_num)), hd2 t_n, hinit]
  · rw [iteratedDeriv_comp_const_add_zero (hφ.of_le (by norm_num)), hd3]

private lemma stage_iteratedDerivs {γ : ℕ → ℕ → ℝ} {k : ℕ} {gradE : H → H} {U₀ : H}
    {U : ℕ → ℝ → H}
    (hS : ∀ m ∈ Finset.Icc 1 k, orderStageRowSum γ m ≠ 0)
    (hgradE : ContDiff ℝ 3 gradE)
    (hU_cd : ∀ m ≤ k, ContDiff ℝ 4 (U m))
    (hU0 : U 0 = fun _ ↦ U₀)
    (hU_init : ∀ m ∈ Finset.Icc 1 k, U m 0 = U₀)
    (hEL : ∀ m ∈ Finset.Icc 1 k, ∀ᶠ τ in 𝓝[>] 0,
      orderStageRowSum γ m • (U m τ - U₀) =
        -τ • gradE (U m τ) + ∑ i ∈ Finset.Ico 1 m, γ m i • (U i τ - U₀)) :
    ∀ m ≤ k,
      iteratedDeriv 0 (U m) 0 = U₀ ∧
      iteratedDeriv 1 (U m) 0 = -orderBeta1 γ m • gradE U₀ ∧
      iteratedDeriv 2 (U m) 0 = (2 * orderBeta2 γ m) • fderiv ℝ gradE U₀ (gradE U₀) ∧
      iteratedDeriv 3 (U m) 0 =
        -(6 * orderBeta4 γ m) • fderiv ℝ (fderiv ℝ gradE) U₀ (gradE U₀) (gradE U₀) -
          (6 * orderBeta3 γ m) • fderiv ℝ gradE U₀ (fderiv ℝ gradE U₀ (gradE U₀)) := by
  have hgrad1 : ContDiff ℝ 1 gradE := hgradE.of_le (by norm_num)
  have hgrad2 : ContDiff ℝ 2 gradE := hgradE.of_le (by norm_num)
  have hDG_diff : Differentiable ℝ (fderiv ℝ gradE) :=
    (hgrad2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmk
    cases m with
    | zero =>
      simp [hU0, iteratedDeriv_const]
    | succ m =>
      have hm_mem : m + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hmk⟩
      have hSm : orderStageRowSum γ (m + 1) ≠ 0 := hS (m + 1) hm_mem
      have hinit_m : U (m + 1) 0 = U₀ := hU_init (m + 1) hm_mem
      have hUm_cd : ContDiff ℝ 4 (U (m + 1)) := hU_cd (m + 1) hmk
      let lhs : ℝ → H := fun τ ↦ orderStageRowSum γ (m + 1) • (U (m + 1) τ - U₀)
      let rhs : ℝ → H := fun τ ↦
        -τ • gradE (U (m + 1) τ) +
          ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i • (U i τ - U₀)
      have hlhs_cd : ContDiff ℝ 3 lhs :=
        ((hUm_cd.sub contDiff_const).const_smul (orderStageRowSum γ (m + 1))).of_le (by norm_num)
      have hrhs_cd : ContDiff ℝ 3 rhs := by
        refine (contDiff_id.neg.smul (hgradE.comp (hUm_cd.of_le (by norm_num)))).add ?_
        refine ContDiff.sum fun i hi ↦ ?_
        have hik : i ≤ k := le_trans (Nat.le_of_lt (Finset.mem_Ico.mp hi).2) hmk
        exact ((hU_cd i hik).of_le (by norm_num) |>.sub contDiff_const).const_smul _
      have heq1 : iteratedDeriv 1 lhs 0 = iteratedDeriv 1 rhs 0 :=
        iteratedDeriv_eq_of_eventuallyEq_nhdsGT
          (hlhs_cd.of_le (by norm_num)) (hrhs_cd.of_le (by norm_num)) (hEL (m + 1) hm_mem)
      have heq2 : iteratedDeriv 2 lhs 0 = iteratedDeriv 2 rhs 0 :=
        iteratedDeriv_eq_of_eventuallyEq_nhdsGT
          (hlhs_cd.of_le (by norm_num)) (hrhs_cd.of_le (by norm_num)) (hEL (m + 1) hm_mem)
      have heq3 : iteratedDeriv 3 lhs 0 = iteratedDeriv 3 rhs 0 :=
        iteratedDeriv_eq_of_eventuallyEq_nhdsGT hlhs_cd hrhs_cd (hEL (m + 1) hm_mem)
      have hlhs_d : ∀ j ∈ ({1, 2, 3} : Finset ℕ),
          iteratedDeriv j lhs 0 = orderStageRowSum γ (m + 1) • iteratedDeriv j (U (m + 1)) 0 := by
        intro j hj
        have hsub_1 : iteratedDeriv 1 (fun τ ↦ U (m + 1) τ - U₀) = iteratedDeriv 1 (U (m + 1)) := by
          ext τ; rw [iteratedDeriv_one, iteratedDeriv_one]; exact deriv_sub_const U₀
        have hsub_2 : iteratedDeriv 2 (fun τ ↦ U (m + 1) τ - U₀) = iteratedDeriv 2 (U (m + 1)) := by
          ext τ; rw [iteratedDeriv_succ, hsub_1, ← iteratedDeriv_succ]
        have hsub_3 : iteratedDeriv 3 (fun τ ↦ U (m + 1) τ - U₀) = iteratedDeriv 3 (U (m + 1)) := by
          ext τ; rw [iteratedDeriv_succ, hsub_2, ← iteratedDeriv_succ]
        change iteratedDeriv j (orderStageRowSum γ (m + 1) • fun τ ↦ U (m + 1) τ - U₀) 0 = _
        fin_cases hj
        · rw [iteratedDeriv_const_smul ((hUm_cd.sub contDiff_const).of_le (by norm_num)).contDiffAt,
            hsub_1]
        · rw [iteratedDeriv_const_smul ((hUm_cd.sub contDiff_const).of_le (by norm_num)).contDiffAt,
            hsub_2]
        · rw [iteratedDeriv_const_smul ((hUm_cd.sub contDiff_const).of_le (by norm_num)).contDiffAt,
            hsub_3]
      let g : ℝ → H := fun τ ↦ gradE (U (m + 1) τ)
      have hg_cd : ContDiff ℝ 3 g := hgradE.comp (hUm_cd.of_le (by norm_num))
      have hg1_cd : ContDiff ℝ 1 g := hg_cd.of_le (by norm_num)
      have hg2_cd : ContDiff ℝ 2 g := hg_cd.of_le (by norm_num)
      have hUm1_cd : ContDiff ℝ 1 (U (m + 1)) := hUm_cd.of_le (by norm_num)
      have hUm2_cd : ContDiff ℝ 2 (U (m + 1)) := hUm_cd.of_le (by norm_num)
      have hg_d1 : ∀ τ : ℝ, deriv g τ = fderiv ℝ gradE (U (m + 1) τ) (deriv (U (m + 1)) τ) := by
        intro τ
        have h1 : HasFDerivAt gradE (fderiv ℝ gradE (U (m + 1) τ)) (U (m + 1) τ) :=
          (hgrad1.differentiable one_ne_zero (U (m + 1) τ)).hasFDerivAt
        have h2 : HasDerivAt (U (m + 1)) (deriv (U (m + 1)) τ) τ :=
          (hUm1_cd.differentiable one_ne_zero τ).hasDerivAt
        exact (h1.comp_hasDerivAt τ h2).deriv
      have hg_d2 :
          iteratedDeriv 2 g 0 =
            fderiv ℝ (fderiv ℝ gradE) U₀ (iteratedDeriv 1 (U (m + 1)) 0)
              (iteratedDeriv 1 (U (m + 1)) 0) +
              fderiv ℝ gradE U₀ (iteratedDeriv 2 (U (m + 1)) 0) := by
        rw [iteratedDeriv_succ', funext hg_d1]
        have hU_at : HasDerivAt (U (m + 1)) (iteratedDeriv 1 (U (m + 1)) 0) 0 := by
          rw [iteratedDeriv_one]; exact (hUm1_cd.differentiable one_ne_zero 0).hasDerivAt
        have hc :
            HasDerivAt (fun τ ↦ fderiv ℝ gradE (U (m + 1) τ))
              (fderiv ℝ (fderiv ℝ gradE) U₀ (iteratedDeriv 1 (U (m + 1)) 0)) 0 := by
          have hf := (hDG_diff (U (m + 1) 0)).hasFDerivAt.comp_hasDerivAt 0 hU_at
          rw [hinit_m] at hf
          exact hf
        have hu : HasDerivAt (deriv (U (m + 1))) (iteratedDeriv 2 (U (m + 1)) 0) 0 := by
          have hUm_d1 : ContDiff ℝ 1 (deriv (U (m + 1))) :=
            (contDiff_succ_iff_deriv.mp hUm2_cd).2.2
          have hd := (hUm_d1.differentiable one_ne_zero 0).hasDerivAt
          have hid2 : deriv (deriv (U (m + 1))) = iteratedDeriv 2 (U (m + 1)) := by
            ext s; rw [iteratedDeriv_succ, iteratedDeriv_one]
          rwa [hid2] at hd
        have hclm := hc.clm_apply hu
        rw [iteratedDeriv_one, hclm.deriv]
        simp [hinit_m, iteratedDeriv_one]
      let h : ℝ → H := fun τ ↦ -τ • g τ
      have hh_d1 : ∀ τ : ℝ, deriv h τ = -g τ - τ • deriv g τ := by
        intro τ
        have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) τ := (hasDerivAt_id τ).neg
        have h2 : HasDerivAt g (deriv g τ) τ := (hg1_cd.differentiable one_ne_zero τ).hasDerivAt
        have hsm := h1.smul h2
        change deriv ((fun s : ℝ ↦ -s) • g) τ = _
        rw [hsm.deriv]
        simp only [neg_smul, one_smul]
        abel
      have hh_d2 :
          ∀ τ : ℝ, iteratedDeriv 2 h τ = -(2 : ℝ) • deriv g τ - τ • iteratedDeriv 2 g τ := by
        intro τ
        rw [iteratedDeriv_succ, iteratedDeriv_one, funext hh_d1]
        have h1 : HasDerivAt g (deriv g τ) τ := (hg1_cd.differentiable one_ne_zero τ).hasDerivAt
        have hg_d1_cd : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg2_cd).2.2
        have hid2 : deriv (deriv g) = iteratedDeriv 2 g := by
          ext s; rw [iteratedDeriv_succ, iteratedDeriv_one]
        have h2 : HasDerivAt (fun s : ℝ ↦ s • deriv g s)
            (τ • iteratedDeriv 2 g τ + (1 : ℝ) • deriv g τ) τ := by
          have hsm : HasDerivAt ((id : ℝ → ℝ) • deriv g)
              (id τ • deriv (deriv g) τ + (1 : ℝ) • deriv g τ) τ :=
            (hasDerivAt_id τ).smul ((hg_d1_cd.differentiable one_ne_zero τ).hasDerivAt)
          rwa [hid2] at hsm
        have hsub := h1.neg.sub h2
        change deriv (-g - fun s ↦ s • deriv g s) τ = _
        rw [hsub.deriv]
        simp only [one_smul]
        module
      have hh_d3 : iteratedDeriv 3 h 0 = -(3 : ℝ) • iteratedDeriv 2 g 0 := by
        rw [iteratedDeriv_succ, funext hh_d2]
        have hg_d1_cd : ContDiff ℝ 2 (deriv g) := (contDiff_succ_iff_deriv.mp hg_cd).2.2
        have hg_d2_cd : ContDiff ℝ 1 (deriv (deriv g)) :=
          (contDiff_succ_iff_deriv.mp hg_d1_cd).2.2
        have hid2 : deriv (deriv g) = iteratedDeriv 2 g := by
          ext s; rw [iteratedDeriv_succ, iteratedDeriv_one]
        have h1 : HasDerivAt (fun s ↦ -(2 : ℝ) • deriv g s)
            (-(2 : ℝ) • iteratedDeriv 2 g 0) 0 := by
          have hd :=
            (((hg_d1_cd.of_le (by norm_num)).differentiable one_ne_zero 0).hasDerivAt).const_smul
              (-(2 : ℝ))
          rwa [hid2] at hd
        have h2 : HasDerivAt (fun s : ℝ ↦ s • iteratedDeriv 2 g s)
            ((0 : ℝ) • deriv (iteratedDeriv 2 g) 0 + (1 : ℝ) • iteratedDeriv 2 g 0) 0 := by
          have hsm : HasDerivAt ((id : ℝ → ℝ) • deriv (deriv g))
              (id (0 : ℝ) • deriv (deriv (deriv g)) 0 + (1 : ℝ) • deriv (deriv g) 0) 0 :=
            (hasDerivAt_id (0 : ℝ)).smul ((hg_d2_cd.differentiable one_ne_zero 0).hasDerivAt)
          rwa [hid2] at hsm
        have hsub := h1.sub h2
        change deriv ((fun s ↦ -(2 : ℝ) • deriv g s) - (fun s ↦ s • iteratedDeriv 2 g s)) 0 = _
        rw [hsub.deriv]
        simp only [zero_smul, zero_add, one_smul]
        module
      have hsum_d : ∀ j ∈ ({1, 2, 3} : Finset ℕ),
          iteratedDeriv j (fun τ ↦ ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i • (U i τ - U₀)) 0 =
            ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i • iteratedDeriv j (U i) 0 := by
        intro j hj
        have hpi :
            (fun τ ↦ ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i • (U i τ - U₀)) =
              ∑ i ∈ Finset.Ico 1 (m + 1), fun τ ↦ γ (m + 1) i • (U i τ - U₀) := by
          ext τ; simp
        rw [hpi]
        have hterm_cd : ∀ i ∈ Finset.Ico 1 (m + 1),
            ContDiff ℝ 3 (fun τ ↦ γ (m + 1) i • (U i τ - U₀)) := by
          intro i hi
          have hik : i ≤ k := le_trans (Nat.le_of_lt (Finset.mem_Ico.mp hi).2) hmk
          exact (((hU_cd i hik).sub (contDiff_const (n := 4))).const_smul _).of_le (by norm_num)
        have hterm_d : ∀ i ∈ Finset.Ico 1 (m + 1), ∀ j' ∈ ({1, 2, 3} : Finset ℕ),
            iteratedDeriv j' (fun τ ↦ γ (m + 1) i • (U i τ - U₀)) 0 =
              γ (m + 1) i • iteratedDeriv j' (U i) 0 := by
          intro i hi j' hj'
          have hik : i ≤ k := le_trans (Nat.le_of_lt (Finset.mem_Ico.mp hi).2) hmk
          have hsub_cd : ContDiff ℝ 3 (fun τ ↦ U i τ - U₀) :=
            ((hU_cd i hik).sub (contDiff_const (n := 4))).of_le (by norm_num)
          have h1 : iteratedDeriv 1 (fun τ ↦ U i τ - U₀) = iteratedDeriv 1 (U i) := by
            ext τ; rw [iteratedDeriv_one, iteratedDeriv_one]; exact deriv_sub_const U₀
          have h2 : iteratedDeriv 2 (fun τ ↦ U i τ - U₀) = iteratedDeriv 2 (U i) := by
            ext τ; rw [iteratedDeriv_succ, h1, ← iteratedDeriv_succ]
          have h3 : iteratedDeriv 3 (fun τ ↦ U i τ - U₀) = iteratedDeriv 3 (U i) := by
            ext τ; rw [iteratedDeriv_succ, h2, ← iteratedDeriv_succ]
          change iteratedDeriv j' (γ (m + 1) i • fun τ ↦ U i τ - U₀) 0 = _
          fin_cases hj'
          · rw [iteratedDeriv_const_smul (hsub_cd.of_le (by norm_num)).contDiffAt]
            exact congrArg (γ (m + 1) i • ·) (congr_fun h1 0)
          · rw [iteratedDeriv_const_smul (hsub_cd.of_le (by norm_num)).contDiffAt]
            exact congrArg (γ (m + 1) i • ·) (congr_fun h2 0)
          · rw [iteratedDeriv_const_smul hsub_cd.contDiffAt]
            exact congrArg (γ (m + 1) i • ·) (congr_fun h3 0)
        fin_cases hj
        · rw [iteratedDeriv_sum (fun i hi ↦ ((hterm_cd i hi).of_le (by norm_num)).contDiffAt)]
          exact Finset.sum_congr rfl fun i hi ↦ hterm_d i hi 1 (by simp)
        · rw [iteratedDeriv_sum (fun i hi ↦ ((hterm_cd i hi).of_le (by norm_num)).contDiffAt)]
          exact Finset.sum_congr rfl fun i hi ↦ hterm_d i hi 2 (by simp)
        · rw [iteratedDeriv_sum (fun i hi ↦ (hterm_cd i hi).contDiffAt)]
          exact Finset.sum_congr rfl fun i hi ↦ hterm_d i hi 3 (by simp)
      have hrhs_d : ∀ j ∈ ({1, 2, 3} : Finset ℕ),
          iteratedDeriv j rhs 0 =
            iteratedDeriv j h 0 +
              ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i • iteratedDeriv j (U i) 0 := by
        intro j hj
        have hh_cd : ContDiff ℝ 3 h := contDiff_id.neg.smul hg_cd
        have hsum_cd : ContDiff ℝ 3
            (fun τ ↦ ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i • (U i τ - U₀)) := by
          refine ContDiff.sum fun i hi ↦ ?_
          have hik : i ≤ k := le_trans (Nat.le_of_lt (Finset.mem_Ico.mp hi).2) hmk
          exact ((hU_cd i hik).of_le (by norm_num) |>.sub contDiff_const).const_smul _
        change iteratedDeriv j
          (h + fun τ ↦ ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i • (U i τ - U₀)) 0 = _
        fin_cases hj
        · rw [iteratedDeriv_add (n := 1)
              (hh_cd.of_le (by norm_num)).contDiffAt
              (hsum_cd.of_le (by norm_num)).contDiffAt,
            hsum_d 1 (by decide)]
        · rw [iteratedDeriv_add (n := 2)
              (hh_cd.of_le (by norm_num)).contDiffAt
              (hsum_cd.of_le (by norm_num)).contDiffAt,
            hsum_d 2 (by decide)]
        · rw [iteratedDeriv_add (n := 3)
              hh_cd.contDiffAt hsum_cd.contDiffAt,
            hsum_d 3 (by decide)]
      have hrhs_d1 : iteratedDeriv 1 rhs 0 =
          -gradE U₀ + ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i • iteratedDeriv 1 (U i) 0 := by
        rw [hrhs_d 1 (by decide), iteratedDeriv_one, hh_d1 0]
        simp [g, hinit_m]
      have hrhs_d2 : iteratedDeriv 2 rhs 0 =
          -(2 : ℝ) • fderiv ℝ gradE U₀ (iteratedDeriv 1 (U (m + 1)) 0) +
            ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i • iteratedDeriv 2 (U i) 0 := by
        rw [hrhs_d 2 (by decide), hh_d2 0, hg_d1 0]
        simp [hinit_m, iteratedDeriv_one]
      have hrhs_d3 : iteratedDeriv 3 rhs 0 =
          -(3 : ℝ) • iteratedDeriv 2 g 0 +
            ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i • iteratedDeriv 3 (U i) 0 := by
        rw [hrhs_d 3 (by decide), hh_d3]
      have hv1 : iteratedDeriv 1 (U (m + 1)) 0 = -orderBeta1 γ (m + 1) • gradE U₀ := by
        have h1 : orderStageRowSum γ (m + 1) • iteratedDeriv 1 (U (m + 1)) 0 =
            -(1 + ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i * orderBeta1 γ i) • gradE U₀ := by
          rw [← hlhs_d 1 (by decide), heq1, hrhs_d1]
          have hsum :
              ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i • iteratedDeriv 1 (U i) 0 =
                -(∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i * orderBeta1 γ i) • gradE U₀ := by
            rw [neg_smul, Finset.sum_smul, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have him : i < m + 1 := (Finset.mem_Ico.mp hi).2
            have hik : i ≤ k := le_trans (Nat.le_of_lt him) hmk
            rw [(ih i him hik).2.1, smul_smul, mul_neg, neg_smul]
          rw [hsum]
          module
        have h2 := congr_arg (fun v ↦ (orderStageRowSum γ (m + 1))⁻¹ • v) h1
        rw [inv_smul_smul₀ hSm, smul_smul] at h2
        rw [h2, orderBeta1_succ, div_eq_inv_mul, mul_neg]
      have hv2 : iteratedDeriv 2 (U (m + 1)) 0 =
          (2 * orderBeta2 γ (m + 1)) • fderiv ℝ gradE U₀ (gradE U₀) := by
        have h1 : orderStageRowSum γ (m + 1) • iteratedDeriv 2 (U (m + 1)) 0 =
            (2 * (orderBeta1 γ (m + 1) +
              ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i * orderBeta2 γ i)) •
              fderiv ℝ gradE U₀ (gradE U₀) := by
          rw [← hlhs_d 2 (by decide), heq2, hrhs_d2, hv1]
          have hsum :
              ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i • iteratedDeriv 2 (U i) 0 =
                (2 * ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i * orderBeta2 γ i) •
                  fderiv ℝ gradE U₀ (gradE U₀) := by
            rw [Finset.mul_sum, Finset.sum_smul]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have him : i < m + 1 := (Finset.mem_Ico.mp hi).2
            have hik : i ≤ k := le_trans (Nat.le_of_lt him) hmk
            rw [(ih i him hik).2.2.1, smul_smul]
            ring_nf
          rw [hsum]
          simp only [map_smul, smul_smul]
          module
        have h2 := congr_arg (fun v ↦ (orderStageRowSum γ (m + 1))⁻¹ • v) h1
        rw [inv_smul_smul₀ hSm, smul_smul] at h2
        rw [h2, orderBeta2_succ]
        congr 1
        ring
      have hv3 : iteratedDeriv 3 (U (m + 1)) 0 =
          -(6 * orderBeta4 γ (m + 1)) • fderiv ℝ (fderiv ℝ gradE) U₀ (gradE U₀) (gradE U₀) -
            (6 * orderBeta3 γ (m + 1)) • fderiv ℝ gradE U₀ (fderiv ℝ gradE U₀ (gradE U₀)) := by
        have hg2_val : iteratedDeriv 2 g 0 =
            (orderBeta1 γ (m + 1) ^ 2) • fderiv ℝ (fderiv ℝ gradE) U₀ (gradE U₀) (gradE U₀) +
              (2 * orderBeta2 γ (m + 1)) • fderiv ℝ gradE U₀ (fderiv ℝ gradE U₀ (gradE U₀)) := by
          rw [hg_d2, hv1, hv2]
          simp only [map_smul, smul_apply, smul_smul]
          congr 1
          ring_nf
        have h1 : orderStageRowSum γ (m + 1) • iteratedDeriv 3 (U (m + 1)) 0 =
            -(6 * (orderBeta1 γ (m + 1) ^ 2 / 2 +
              ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i * orderBeta4 γ i)) •
              fderiv ℝ (fderiv ℝ gradE) U₀ (gradE U₀) (gradE U₀) -
              (6 * (orderBeta2 γ (m + 1) +
                ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i * orderBeta3 γ i)) •
                fderiv ℝ gradE U₀ (fderiv ℝ gradE U₀ (gradE U₀)) := by
          rw [← hlhs_d 3 (by decide), heq3, hrhs_d3, hg2_val]
          have hsum :
              ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i • iteratedDeriv 3 (U i) 0 =
                -(6 * ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i * orderBeta4 γ i) •
                  fderiv ℝ (fderiv ℝ gradE) U₀ (gradE U₀) (gradE U₀) -
                  (6 * ∑ i ∈ Finset.Ico 1 (m + 1), γ (m + 1) i * orderBeta3 γ i) •
                    fderiv ℝ gradE U₀ (fderiv ℝ gradE U₀ (gradE U₀)) := by
            have hterm : ∀ i ∈ Finset.Ico 1 (m + 1),
                γ (m + 1) i • iteratedDeriv 3 (U i) 0 =
                  -(6 * (γ (m + 1) i * orderBeta4 γ i)) •
                    fderiv ℝ (fderiv ℝ gradE) U₀ (gradE U₀) (gradE U₀) -
                    (6 * (γ (m + 1) i * orderBeta3 γ i)) •
                      fderiv ℝ gradE U₀ (fderiv ℝ gradE U₀ (gradE U₀)) := by
              intro i hi
              have him : i < m + 1 := (Finset.mem_Ico.mp hi).2
              have hik : i ≤ k := le_trans (Nat.le_of_lt him) hmk
              rw [(ih i him hik).2.2.2, smul_sub, smul_smul, smul_smul]
              congr 2 <;> ring
            rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
              neg_smul, Finset.mul_sum, Finset.sum_smul, Finset.mul_sum, Finset.sum_smul]
            simp only [neg_smul, Finset.sum_neg_distrib]
          rw [hsum]
          module
        have h2 := congr_arg (fun v ↦ (orderStageRowSum γ (m + 1))⁻¹ • v) h1
        rw [inv_smul_smul₀ hSm, smul_sub, smul_smul, smul_smul] at h2
        rw [h2, orderBeta4_succ, orderBeta3_succ]
        congr 1
        · congr 1; ring
        · congr 1; ring
      exact ⟨by simpa [iteratedDeriv_zero] using hinit_m, hv1, hv2, hv3⟩

/-- **First-order one-step consistency** (Theorem 3, order 1): if `β_{1,k} = 1` and each stage
branch `U m` solves the stage Euler–Lagrange equation for small `τ > 0`, then
`U k τ - φ (t_n + τ) = O(τ^2)` as `τ → 0⁺`. -/
theorem first_order_consistency {γ : ℕ → ℕ → ℝ} {k : ℕ} {φ : ℝ → H} {gradE : H → H}
    {t_n : ℝ} {U₀ : H} {U : ℕ → ℝ → H}
    (hS : ∀ m ∈ Finset.Icc 1 k, orderStageRowSum γ m ≠ 0)
    (hord : IsFirstOrderCoeffs γ k)
    (hφ : ContDiff ℝ 4 φ) (hgradE : ContDiff ℝ 3 gradE)
    (hode : ∀ t : ℝ, deriv φ t = -gradE (φ t)) (hinit : φ t_n = U₀)
    (hU_cd : ∀ m ≤ k, ContDiff ℝ 4 (U m))
    (hU0 : U 0 = fun _ ↦ U₀)
    (hU_init : ∀ m ∈ Finset.Icc 1 k, U m 0 = U₀)
    (hEL : ∀ m ∈ Finset.Icc 1 k, ∀ᶠ τ in 𝓝[>] 0,
      orderStageRowSum γ m • (U m τ - U₀) =
        -τ • gradE (U m τ) + ∑ i ∈ Finset.Ico 1 m, γ m i • (U i τ - U₀)) :
    (fun τ ↦ U k τ - φ (t_n + τ)) =O[𝓝[>] 0] (fun τ ↦ τ ^ 2) := by
  have hexact := exact_flow_iteratedDerivs (t_n := t_n) hφ hgradE hode hinit
  have hstage := stage_iteratedDerivs hS hgradE hU_cd hU0 hU_init hEL k le_rfl
  refine isBigO_sub_of_iteratedDeriv_eq (p := 1)
    ((hU_cd k le_rfl).of_le (by norm_num))
    ((hφ.comp (contDiff_const.add contDiff_id)).of_le (by norm_num)) ?_
  intro j hj
  interval_cases j
  · exact hstage.1.trans hexact.1.symm
  · rw [isFirstOrderCoeffs_def] at hord
    rw [hstage.2.1, hexact.2.1, hord, neg_one_smul]

/-- **Second-order one-step consistency** (Theorem 3, order 2): if `β_{1,k} = 1` and `β_{2,k} = 1/2`
and each stage branch `U m` solves the stage Euler–Lagrange equation for small `τ > 0`, then
`U k τ - φ (t_n + τ) = O(τ^3)` as `τ → 0⁺`. -/
theorem second_order_consistency {γ : ℕ → ℕ → ℝ} {k : ℕ} {φ : ℝ → H} {gradE : H → H}
    {t_n : ℝ} {U₀ : H} {U : ℕ → ℝ → H}
    (hS : ∀ m ∈ Finset.Icc 1 k, orderStageRowSum γ m ≠ 0)
    (hord : IsSecondOrderCoeffs γ k)
    (hφ : ContDiff ℝ 4 φ) (hgradE : ContDiff ℝ 3 gradE)
    (hode : ∀ t : ℝ, deriv φ t = -gradE (φ t)) (hinit : φ t_n = U₀)
    (hU_cd : ∀ m ≤ k, ContDiff ℝ 4 (U m))
    (hU0 : U 0 = fun _ ↦ U₀)
    (hU_init : ∀ m ∈ Finset.Icc 1 k, U m 0 = U₀)
    (hEL : ∀ m ∈ Finset.Icc 1 k, ∀ᶠ τ in 𝓝[>] 0,
      orderStageRowSum γ m • (U m τ - U₀) =
        -τ • gradE (U m τ) + ∑ i ∈ Finset.Ico 1 m, γ m i • (U i τ - U₀)) :
    (fun τ ↦ U k τ - φ (t_n + τ)) =O[𝓝[>] 0] (fun τ ↦ τ ^ 3) := by
  rw [isSecondOrderCoeffs_def] at hord
  have hexact := exact_flow_iteratedDerivs (t_n := t_n) hφ hgradE hode hinit
  have hstage := stage_iteratedDerivs hS hgradE hU_cd hU0 hU_init hEL k le_rfl
  refine isBigO_sub_of_iteratedDeriv_eq (p := 2)
    ((hU_cd k le_rfl).of_le (by norm_num))
    ((hφ.comp (contDiff_const.add contDiff_id)).of_le (by norm_num)) ?_
  intro j hj
  interval_cases j
  · exact hstage.1.trans hexact.1.symm
  · rw [hstage.2.1, hexact.2.1, hord.1, neg_one_smul]
  · rw [hstage.2.2.1, hexact.2.2.1, hord.2]
    norm_num

/-- **Third-order one-step consistency** (Theorem 3, order 3): if `β_{1,k} = 1`, `β_{2,k} = 1/2`,
`β_{3,k} = 1/6`, and `β_{4,k} = 1/6` and each stage branch `U m` solves the stage Euler–Lagrange
equation for small `τ > 0`, then `U k τ - φ (t_n + τ) = O(τ^4)` as `τ → 0⁺`. -/
theorem third_order_consistency {γ : ℕ → ℕ → ℝ} {k : ℕ} {φ : ℝ → H} {gradE : H → H}
    {t_n : ℝ} {U₀ : H} {U : ℕ → ℝ → H}
    (hS : ∀ m ∈ Finset.Icc 1 k, orderStageRowSum γ m ≠ 0)
    (hord : IsThirdOrderCoeffs γ k)
    (hφ : ContDiff ℝ 4 φ) (hgradE : ContDiff ℝ 3 gradE)
    (hode : ∀ t : ℝ, deriv φ t = -gradE (φ t)) (hinit : φ t_n = U₀)
    (hU_cd : ∀ m ≤ k, ContDiff ℝ 4 (U m))
    (hU0 : U 0 = fun _ ↦ U₀)
    (hU_init : ∀ m ∈ Finset.Icc 1 k, U m 0 = U₀)
    (hEL : ∀ m ∈ Finset.Icc 1 k, ∀ᶠ τ in 𝓝[>] 0,
      orderStageRowSum γ m • (U m τ - U₀) =
        -τ • gradE (U m τ) + ∑ i ∈ Finset.Ico 1 m, γ m i • (U i τ - U₀)) :
    (fun τ ↦ U k τ - φ (t_n + τ)) =O[𝓝[>] 0] (fun τ ↦ τ ^ 4) := by
  rw [isThirdOrderCoeffs_def] at hord
  have hexact := exact_flow_iteratedDerivs (t_n := t_n) hφ hgradE hode hinit
  have hstage := stage_iteratedDerivs hS hgradE hU_cd hU0 hU_init hEL k le_rfl
  refine isBigO_sub_of_iteratedDeriv_eq (p := 3)
    (hU_cd k le_rfl)
    (hφ.comp (contDiff_const.add contDiff_id)) ?_
  intro j hj
  interval_cases j
  · exact hstage.1.trans hexact.1.symm
  · rw [hstage.2.1, hexact.2.1, hord.1, neg_one_smul]
  · rw [hstage.2.2.1, hexact.2.2.1, hord.2.1]
    norm_num
  · rw [hstage.2.2.2, hexact.2.2.2, hord.2.2.1, hord.2.2.2]
    norm_num

end OneStepConsistency

/-! ### Non-Vacuity Witness for 3-Stage Second-Order Consistency and Stability -/

section ConsistencyWitness

/-- Concrete non-vacuity witness for Theorem 3 (`second_order_consistency`) and Theorem 2
(`multistage_unconditional_energy_stability`): on `H = ℝ` with quadratic energy
`E(u) = u^2 / 2`, gradient `gradE u = u`, exact flow `φ(t) = exp(-t)`, and the 3-stage
second-order matrix `secondOrderGamma` (`gammaOrder2`), explicit smooth stage branches
`U 0, U 1, U 2, U 3` satisfy `U m 0 = U₀`, minimize every stage variational objective for all
`τ > 0`, dissipate energy, and achieve `U 3 τ - φ(t_n + τ) = O(τ^3)`. -/
theorem exists_gammaOrder2_quadratic_consistency_witness (t_n : ℝ) :
    let E : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    let φ : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let U₀ : ℝ := φ t_n
    let U : ℕ → ℝ → ℝ := fun m τ ↦
      match m with
      | 0 => U₀
      | 1 => (5 / (5 + τ)) * U₀
      | 2 => ((20 - 2 * τ) / ((5 + τ) * (4 + τ))) * U₀
      | _ => ((90 - (59 / 2) * τ - 2 * τ ^ 2) / ((5 + τ) * (4 + τ) * (9 / 2 + τ))) * U₀
    (∀ τ : ℝ, 0 < τ →
      IsExactKStageStep E gammaOrder2 τ
        ![U 0 τ, U 1 τ, U 2 τ, U 3 τ]) ∧
    (fun τ ↦ U 3 τ - φ (t_n + τ)) =O[𝓝[>] 0] (fun τ ↦ τ ^ 3) := by
  intro E φ U₀ U
  have hS1 : orderStageRowSum secondOrderGamma 1 = 5 := by
    simp [orderStageRowSum_def, secondOrderGamma_def]
  have hS2 : orderStageRowSum secondOrderGamma 2 = 4 := by
    simp [orderStageRowSum_def, Finset.sum_range_succ, secondOrderGamma_def]; norm_num
  have hS3 : orderStageRowSum secondOrderGamma 3 = 9 / 2 := by
    simp [orderStageRowSum_def, Finset.sum_range_succ, secondOrderGamma_def]; norm_num
  have hEL1_alg : ∀ τ : ℝ, 5 + τ ≠ 0 →
      5 * (U 1 τ - U₀) = -τ * U 1 τ := by
    intro τ h5
    simp only [U]
    field_simp [h5]
    ring
  have hEL2_alg : ∀ τ : ℝ, 5 + τ ≠ 0 → 4 + τ ≠ 0 →
      4 * (U 2 τ - U₀) = -τ * U 2 τ + 6 * (U 1 τ - U₀) := by
    intro τ h5 h4
    simp only [U]
    field_simp [h5, h4]
    ring
  have hEL3_alg : ∀ τ : ℝ, 5 + τ ≠ 0 → 4 + τ ≠ 0 → 9 / 2 + τ ≠ 0 →
      (9 / 2) * (U 3 τ - U₀) =
        -τ * U 3 τ + (3 / 14) * (U 1 τ - U₀) + (44 / 7) * (U 2 τ - U₀) := by
    intro τ h5 h4 h92
    have h92' : 9 + 2 * τ ≠ 0 := by
      intro h
      apply h92
      linarith
    simp only [U]
    field_simp [h5, h4, h92, h92']
    ring
  refine ⟨?_, ?_⟩
  · intro τ hτ
    rw [isExactKStageStep_def]
    intro m v
    have h5 : 5 + τ ≠ 0 := by linarith
    have h4 : 4 + τ ≠ 0 := by linarith
    have h92 : 9 / 2 + τ ≠ 0 := by linarith
    have hiic0 : (Finset.Iic (0 : Fin 3)) = {0} := by decide
    have hiic1 : (Finset.Iic (1 : Fin 3)) = {0, 1} := by decide
    have hiic2 : (Finset.Iic (2 : Fin 3)) = {0, 1, 2} := by decide
    fin_cases m
    · change stageObj E gammaOrder2 τ ![U 0 τ, U 1 τ, U 2 τ, U 3 τ] 0 (U 1 τ) ≤
        stageObj E gammaOrder2 τ ![U 0 τ, U 1 τ, U 2 τ, U 3 τ] 0 v
      rw [stageObj_def, stageObj_def, hiic0, Finset.sum_singleton, Finset.sum_singleton]
      simp only [E, gammaOrder2_def, Fin.castSucc_zero, Matrix.cons_val_zero,
        Real.norm_eq_abs, sq_abs]
      have h0 : U 0 τ = U₀ := rfl
      rw [h0]
      have h1 := hEL1_alg τ h5
      have hsq : 0 ≤ ((5 + τ) / (2 * τ)) * (v - U 1 τ) ^ 2 := by positivity
      have hid :
          (v ^ 2 / 2 + (5 / (2 * τ)) * (v - U₀) ^ 2) -
            ((U 1 τ) ^ 2 / 2 + (5 / (2 * τ)) * (U 1 τ - U₀) ^ 2) =
          ((5 + τ) / (2 * τ)) * (v - U 1 τ) ^ 2 +
            ((5 * (U 1 τ - U₀) + τ * U 1 τ) / τ) * (v - U 1 τ) := by
        field_simp [hτ.ne']
        ring
      have hzero : 5 * (U 1 τ - U₀) + τ * U 1 τ = 0 := by linarith
      rw [hzero, zero_div, zero_mul, add_zero] at hid
      linarith
    · change stageObj E gammaOrder2 τ ![U 0 τ, U 1 τ, U 2 τ, U 3 τ] 1 (U 2 τ) ≤
        stageObj E gammaOrder2 τ ![U 0 τ, U 1 τ, U 2 τ, U 3 τ] 1 v
      rw [stageObj_def, stageObj_def, hiic1,
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      simp only [E, gammaOrder2_def, Fin.castSucc_zero, Fin.castSucc_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have h0 : U 0 τ = U₀ := rfl
      rw [h0]
      have h2 := hEL2_alg τ h5 h4
      have hsq : 0 ≤ ((4 + τ) / (2 * τ)) * (v - U 2 τ) ^ 2 := by positivity
      have hid :
          (v ^ 2 / 2 + (-2 / (2 * τ)) * (v - U₀) ^ 2 + (6 / (2 * τ)) * (v - U 1 τ) ^ 2) -
            ((U 2 τ) ^ 2 / 2 + (-2 / (2 * τ)) * (U 2 τ - U₀) ^ 2 +
              (6 / (2 * τ)) * (U 2 τ - U 1 τ) ^ 2) =
          ((4 + τ) / (2 * τ)) * (v - U 2 τ) ^ 2 +
            ((4 * (U 2 τ - U₀) + τ * U 2 τ - 6 * (U 1 τ - U₀)) / τ) * (v - U 2 τ) := by
        field_simp [hτ.ne']
        ring
      have hzero : 4 * (U 2 τ - U₀) + τ * U 2 τ - 6 * (U 1 τ - U₀) = 0 := by linarith
      rw [hzero, zero_div, zero_mul, add_zero] at hid
      linarith
    · change stageObj E gammaOrder2 τ ![U 0 τ, U 1 τ, U 2 τ, U 3 τ] 2 (U 3 τ) ≤
        stageObj E gammaOrder2 τ ![U 0 τ, U 1 τ, U 2 τ, U 3 τ] 2 v
      rw [stageObj_def, stageObj_def, hiic2,
        Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
        Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      simp only [E, gammaOrder2_def, Real.norm_eq_abs, sq_abs]
      norm_num at *
      have h3 := hEL3_alg τ h5 h4 h92
      have hsq : 0 ≤ ((9 / 2 + τ) / (2 * τ)) * (v - U 3 τ) ^ 2 := by positivity
      have hid :
          (v ^ 2 / 2 + (-2 / (2 * τ)) * (v - U₀) ^ 2 + (3 / 14 / (2 * τ)) * (v - U 1 τ) ^ 2 +
            (44 / 7 / (2 * τ)) * (v - U 2 τ) ^ 2) -
            ((U 3 τ) ^ 2 / 2 + (-2 / (2 * τ)) * (U 3 τ - U₀) ^ 2 +
              (3 / 14 / (2 * τ)) * (U 3 τ - U 1 τ) ^ 2 +
              (44 / 7 / (2 * τ)) * (U 3 τ - U 2 τ) ^ 2) =
          ((9 / 2 + τ) / (2 * τ)) * (v - U 3 τ) ^ 2 +
            (((9 / 2) * (U 3 τ - U₀) + τ * U 3 τ - (3 / 14) * (U 1 τ - U₀) -
              (44 / 7) * (U 2 τ - U₀)) / τ) * (v - U 3 τ) := by
        field_simp [hτ.ne']
        ring
      have hzero :
          (9 / 2) * (U 3 τ - U₀) + τ * U 3 τ - (3 / 14) * (U 1 τ - U₀) -
            (44 / 7) * (U 2 τ - U₀) = 0 := by linarith
      rw [hzero, zero_div, zero_mul, add_zero] at hid
      have hU0 : U 0 τ = U₀ := rfl
      rw [hU0] at *
      linarith
  · have hS : ∀ m ∈ Finset.Icc 1 3, orderStageRowSum secondOrderGamma m ≠ 0 := by
      intro m hm
      fin_cases hm
      · rw [hS1]; norm_num
      · rw [hS2]; norm_num
      · rw [hS3]; norm_num
    have hφ : ContDiff ℝ 4 φ := Real.contDiff_exp.comp contDiff_neg
    have hgradE : ContDiff ℝ 3 (fun u : ℝ ↦ u) := contDiff_id
    have hode : ∀ t : ℝ, deriv φ t = -φ t := by
      intro t
      simpa using ((hasDerivAt_neg t).exp).deriv
    let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let U_sm : ℕ → ℝ → ℝ := fun m τ ↦
      match m with
      | 0 => U₀
      | _ => χ τ * U m τ
    have hsm_eq : ∀ m : ℕ, U_sm m =ᶠ[𝓝 0] U m := by
      intro m
      cases m with
      | zero => exact Filter.EventuallyEq.rfl
      | succ m =>
        filter_upwards [χ.eventuallyEq_one] with τ hτ
        simp [U_sm, hτ]
    have hU_ball : ∀ m ≤ 3, ∀ τ ∈ Metric.ball (0 : ℝ) 3, ContDiffAt ℝ 4 (U m) τ := by
      intro m hm τ hτ
      have hτ_gt : -3 < τ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hτ
        exact hτ.1
      have h5' : 5 + τ ≠ 0 := by linarith
      have h4' : 4 + τ ≠ 0 := by linarith
      have h92' : 9 / 2 + τ ≠ 0 := by linarith
      interval_cases m
      · exact contDiffAt_const
      · exact ((contDiffAt_const.div (contDiffAt_const.add contDiffAt_id) h5').mul
          contDiffAt_const)
      · have hnum : ContDiffAt ℝ 4 (fun s : ℝ ↦ 20 - 2 * s) τ :=
          contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
        have hden : ContDiffAt ℝ 4 (fun s : ℝ ↦ (5 + s) * (4 + s)) τ :=
          (contDiffAt_const.add contDiffAt_id).mul (contDiffAt_const.add contDiffAt_id)
        exact (hnum.div hden (mul_ne_zero h5' h4')).mul contDiffAt_const
      · have hnum : ContDiffAt ℝ 4 (fun s : ℝ ↦ 90 - (59 / 2) * s - 2 * s ^ 2) τ :=
          (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).sub
            (contDiffAt_const.mul (contDiffAt_id.pow 2))
        have hden : ContDiffAt ℝ 4 (fun s : ℝ ↦ (5 + s) * (4 + s) * (9 / 2 + s)) τ :=
          ((contDiffAt_const.add contDiffAt_id).mul (contDiffAt_const.add contDiffAt_id)).mul
            (contDiffAt_const.add contDiffAt_id)
        exact (hnum.div hden (mul_ne_zero (mul_ne_zero h5' h4') h92')).mul contDiffAt_const
    have hU_cd : ∀ m ≤ 3, ContDiff ℝ 4 (U_sm m) := by
      intro m hm
      cases m with
      | zero => exact contDiff_const
      | succ m =>
        rw [contDiff_iff_contDiffAt]
        intro τ
        by_cases hτ : τ ∈ tsupport χ
        · rw [χ.tsupport_eq] at hτ
          have hτ_ball : τ ∈ Metric.ball (0 : ℝ) 3 :=
            Metric.closedBall_subset_ball (by norm_num) hτ
          exact (χ.contDiffAt).mul (hU_ball (m + 1) hm τ hτ_ball)
        · have hzero : χ =ᶠ[𝓝 τ] 0 := notMem_tsupport_iff_eventuallyEq.mp hτ
          have hev : U_sm (m + 1) =ᶠ[𝓝 τ] 0 := by
            filter_upwards [hzero] with s hs
            simp [U_sm, hs]
          exact contDiffAt_const.congr_of_eventuallyEq hev
    have hU_init : ∀ m ∈ Finset.Icc 1 3, U_sm m 0 = U₀ := by
      intro m hm
      have h0 : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
      fin_cases hm
      · simp [U_sm, h0, U]
      · simp [U_sm, h0, U]; norm_num
      · simp [U_sm, h0, U]; norm_num
    have hEL : ∀ m ∈ Finset.Icc 1 3, ∀ᶠ τ in 𝓝[>] 0,
        orderStageRowSum secondOrderGamma m • (U_sm m τ - U₀) =
          -τ • U_sm m τ + ∑ i ∈ Finset.Ico 1 m, secondOrderGamma m i • (U_sm i τ - U₀) := by
      intro m hm
      have heq0 := hsm_eq 0
      have heq1 := hsm_eq 1
      have heq2 := hsm_eq 2
      have heq3 := hsm_eq 3
      have hpos_nhds : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ := self_mem_nhdsWithin
      filter_upwards [nhdsWithin_le_nhds heq0, nhdsWithin_le_nhds heq1,
        nhdsWithin_le_nhds heq2, nhdsWithin_le_nhds heq3, hpos_nhds] with τ h0 h1 h2 h3 hτ
      have h5 : 5 + τ ≠ 0 := by linarith
      have h4 : 4 + τ ≠ 0 := by linarith
      have h92 : 9 / 2 + τ ≠ 0 := by linarith
      fin_cases hm
      · rw [hS1, h1]
        simp only [Finset.Ico_self, Finset.sum_empty, add_zero, smul_eq_mul]
        exact hEL1_alg τ h5
      · rw [hS2, h2, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, h1]
        simp only [secondOrderGamma_def, smul_eq_mul]
        exact hEL2_alg τ h5 h4
      · rw [hS3, h3, show Finset.Ico 1 3 = {1, 2} by decide,
          Finset.sum_pair (by decide : 1 ≠ 2), h1, h2]
        simp only [secondOrderGamma_def, smul_eq_mul]
        linarith [hEL3_alg τ h5 h4 h92]
    have hcons := second_order_consistency (γ := secondOrderGamma) (k := 3) (φ := φ)
      (gradE := fun u : ℝ ↦ u) (t_n := t_n) (U₀ := U₀) (U := U_sm)
      hS secondOrderGamma_isSecondOrder hφ hgradE hode rfl hU_cd rfl hU_init hEL
    refine hcons.congr' ?_ EventuallyEq.rfl
    filter_upwards [nhdsWithin_le_nhds (hsm_eq 3)] with τ h3
    rw [h3]

end ConsistencyWitness

end Papers.arxiv_2609_25489
