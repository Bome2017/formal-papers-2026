module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuerong Bian, Xu Xu, "Combinatorial Calabi
   flows on infinitely triangulated surfaces", arXiv:2610.25745,
   https://arxiv.org/abs/2610.25745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DiscreteConformal.VertexScaling
public import Papers.arxiv_2610_25745.Surface

import PaperLib.Geometry.DiscreteConformal.EuclideanTriangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Euclidean Angle Variation, Curvature Derivatives, Smoothness, and Calabi Flow

Formalizes the Euclidean vertex-scaling angle variation formula (`Lem: VP`), curvature partial
derivative formulas (`remark:KUVP`, `Eq: evdkdu1`, `Eq: evdkdu2`, `Eq:EVCLBF`), the solution
predicate (`Def:VCLBF`), the time evolution equations (`Prop: TimeEvolution`, `Eq: AngleEv1`,
`Eq: evdkdt1`, `Eq: SecondDer`), uniform curvature, cotangent, and curvature-derivative bounds
(`eq:eukiuj`), and smoothness (`ContDiffAt`) of angles and the Euclidean Calabi flow operator.

## Main declarations

- `Papers.arxiv_2610_25745.eq_angle_ev1`, `hasDerivWithinAt_triAngle_conformalScale`,
  `hasDerivAt_triAngle_conformalScale`, `hasDerivWithinAt_triAngle_conformalScale_ev1`.
- `hasDerivWithinAt_discreteCurvature_conformalScale`, `euclidCurvatureDeriv`,
  `euclidCurvatureDeriv_symm`, `hasDerivWithinAt_discreteCurvature_conformalScale'`,
  `hasDerivAt_discreteCurvature_conformalScale'`, `euclidCurvatureFlowRHS`,
  `euclidCurvatureFlowRHS_eq_neg_sum_deriv`, `euclidCurvatureFlowRHS_eq_half_sum_cot`.
- `IsEuclidCalabiFlowSolution`, `isEuclidCalabiFlowSolution_iff`,
  `hasDerivWithinAt_discreteCurvature_calabiFlow`, `euclidTriAngleTimeDeriv`,
  `euclidCurvatureTimeDeriv`, `hasDerivWithinAt_euclidCurvatureFlowRHS`,
  `hasDerivWithinAt_euclidCurvatureFlowRHS_two_opp`,
  `IsEuclidCalabiFlowSolution.hasDerivWithinAt_euclidCurvatureFlowRHS`.
- `abs_discreteCurvature_le`, `discreteCurvature_bounds`, `abs_cot_triAngle_le_cot`,
  `euclidCurvatureDeriv_bounds`, `contDiffAt_triAngle_conformalScale`,
  `contDiffAt_euclidCurvatureFlowRHS`.

## Source correspondence

Corresponds to Section 1.2 (`Def:VCLBF`) and Section 2.1 (`Lem: VP`, `remark:KUVP`, `Eq: evdkdu1`,
`Eq: evdkdu2`, `Eq:EVCLBF`, `Prop: TimeEvolution`, `Eq: AngleEv1`, `Eq: evdkdt1`, `Eq: SecondDer`)
and the curvature/cotangent/first-derivative bounds in Section 2.2 of Yuerong Bian and Xu Xu,
*Combinatorial Calabi Flows on Infinitely Triangulated Surfaces* (`arXiv:2610.25745v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25745

open DiscreteConformal AbstractSimplicialComplex PreAbstractSimplicialComplex Set
open scoped ContDiff

section EuclideanVariationSection

variable {V : Type*}

/-! ### 1. Single-Triangle Euclidean Angle Variation (`Lem: VP`, `Eq: AngleEv1`) -/

private def rotPerm : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

private lemma rotPerm_eval : rotPerm 0 = 1 ∧ rotPerm 1 = 2 ∧ rotPerm 2 = 0 := by decide

private lemma eta_comp_rotPerm {l : V → V → ℝ} (hl : ∀ a b, l a b = l b a) (i j k : V) :
    ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2] ∘ rotPerm =
      ![l k i ^ 2 / 2, l j i ^ 2 / 2, l j k ^ 2 / 2] := by
  ext m; fin_cases m <;> simp [rotPerm_eval, hl]

private lemma vec_comp_rotPerm {α : Type*} (a b c : α) : ![a, b, c] ∘ rotPerm = ![b, c, a] := by
  ext m; fin_cases m <;> simp [rotPerm_eval]

private lemma isEuclidTriAdmissible_vs_rot {l : V → V → ℝ}
    (hl_symm : ∀ a b, l a b = l b a) {i j k : V} {u : V → ℝ}
    (hadm : IsEuclidTriAdmissible (fun _ ↦ 0)
      ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2] ![u i, u j, u k]) :
    IsEuclidTriAdmissible (fun _ ↦ 0)
      ![l k i ^ 2 / 2, l j i ^ 2 / 2, l j k ^ 2 / 2] ![u j, u k, u i] := by
  rw [← show (fun _ : Fin 3 ↦ (0 : ℝ)) ∘ rotPerm = fun _ ↦ 0 from rfl,
    ← eta_comp_rotPerm hl_symm i j k, ← vec_comp_rotPerm (u i) (u j) (u k)]
  exact (isEuclidTriAdmissible_comp_perm_iff _ _ _ rotPerm).mpr hadm

private lemma isEuclidTriAdmissible_vs_rot' {l : V → V → ℝ}
    (hl_symm : ∀ a b, l a b = l b a) {i j k : V} {u : V → ℝ}
    (hadm : IsEuclidTriAdmissible (fun _ ↦ 0)
      ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2] ![u i, u j, u k]) :
    IsEuclidTriAdmissible (fun _ ↦ 0)
      ![l i j ^ 2 / 2, l k j ^ 2 / 2, l k i ^ 2 / 2] ![u k, u i, u j] :=
  isEuclidTriAdmissible_vs_rot hl_symm (isEuclidTriAdmissible_vs_rot hl_symm hadm)

private lemma triAngle_conformalScale_eq_euclidAngle_one {l : V → V → ℝ}
    (hl_symm : ∀ a b, l a b = l b a) {i j k : V} (hij : 0 ≤ l i j) (hik : 0 ≤ l i k)
    (hjk : 0 ≤ l j k) {u : V → ℝ}
    (hadm : IsEuclidTriAdmissible (fun _ ↦ 0)
      ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2] ![u i, u j, u k]) :
    triAngle (conformalScale u l) j k i = euclidAngle (fun _ ↦ 0)
      ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2] ![u i, u j, u k] 1 := by
  have hperm := euclidAngle_comp_perm (fun _ ↦ 0)
    ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2] ![u i, u j, u k] rotPerm 0
  rw [rotPerm_eval.1, eta_comp_rotPerm hl_symm i j k, vec_comp_rotPerm] at hperm
  exact (triAngle_conformalScale_eq_euclidAngle hjk (hl_symm j i ▸ hij) (hl_symm k i ▸ hik)
    (isEuclidTriAdmissible_vs_rot hl_symm hadm)).trans hperm

private lemma triAngle_conformalScale_eq_euclidAngle_two {l : V → V → ℝ}
    (hl_symm : ∀ a b, l a b = l b a) {i j k : V} (hij : 0 ≤ l i j) (hik : 0 ≤ l i k)
    (hjk : 0 ≤ l j k) {u : V → ℝ}
    (hadm : IsEuclidTriAdmissible (fun _ ↦ 0)
      ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2] ![u i, u j, u k]) :
    triAngle (conformalScale u l) k i j = euclidAngle (fun _ ↦ 0)
      ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2] ![u i, u j, u k] 2 := by
  have h1 := triAngle_conformalScale_eq_euclidAngle_one hl_symm hjk (hl_symm j i ▸ hij)
    (hl_symm k i ▸ hik) (isEuclidTriAdmissible_vs_rot hl_symm hadm)
  have hperm := euclidAngle_comp_perm (fun _ ↦ 0)
    ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2] ![u i, u j, u k] rotPerm 1
  rw [rotPerm_eval.2.1, eta_comp_rotPerm hl_symm i j k, vec_comp_rotPerm] at hperm
  exact h1.trans hperm

/-- Algebraic equivalence between the vertex-difference form of the Euclidean angle variation
(`Lem: VP`) and the separated derivative form in (`Eq: AngleEv1`). -/
theorem eq_angle_ev1 (cotj cotk di dj dk : ℝ) :
    (1 / 2 : ℝ) * cotk * (dj - di) + (1 / 2 : ℝ) * cotj * (dk - di) =
      -(1 / 2 : ℝ) * (cotj + cotk) * di + (1 / 2 : ℝ) * cotk * dj +
        (1 / 2 : ℝ) * cotj * dk := by ring

/-- Single-triangle Euclidean angle variation formula along a curve on `s : Set ℝ` (`Lem: VP`):
`d/dt θ_i^{jk} = (1/2) cot θ_k^{ij} (u'_j - u'_i) + (1/2) cot θ_j^{ik} (u'_k - u'_i)`. -/
theorem hasDerivWithinAt_triAngle_conformalScale {l : V → V → ℝ}
    (hl_symm : ∀ a b, l a b = l b a) {i j k : V} (hij : 0 < l i j) (hik : 0 < l i k)
    (hjk : 0 < l j k) {u : ℝ → V → ℝ} {di dj dk : ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hadm : IsEuclidTriAdmissible (fun _ ↦ 0)
      ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2] ![u t₀ i, u t₀ j, u t₀ k])
    (hdi : HasDerivWithinAt (fun t ↦ u t i) di s t₀)
    (hdj : HasDerivWithinAt (fun t ↦ u t j) dj s t₀)
    (hdk : HasDerivWithinAt (fun t ↦ u t k) dk s t₀) :
    HasDerivWithinAt (fun t ↦ triAngle (conformalScale (u t) l) i j k)
      ((1 / 2 : ℝ) * Real.cot (triAngle (conformalScale (u t₀) l) k i j) * (dj - di) +
        (1 / 2 : ℝ) * Real.cot (triAngle (conformalScale (u t₀) l) j i k) * (dk - di)) s t₀ := by
  let η : Fin 3 → ℝ := ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2]
  let u₀ : Fin 3 → ℝ := ![u t₀ i, u t₀ j, u t₀ k]
  let J := euclidTriJacobian (fun _ ↦ 0) η u₀
  let smul (d : ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d
  have hcurve : HasFDerivWithinAt (fun t : ℝ ↦ (![u t i, u t j, u t k] : Fin 3 → ℝ))
      (ContinuousLinearMap.pi ![smul di, smul dj, smul dk]) s t₀ :=
    hasFDerivWithinAt_pi.mpr fun m ↦ by
      fin_cases m <;> [exact hdi.hasFDerivWithinAt; exact hdj.hasFDerivWithinAt;
        exact hdk.hasFDerivWithinAt]
  refine (((hasFDerivAt_euclidAngle hadm 0).comp_hasFDerivWithinAt t₀
      hcurve).hasDerivWithinAt.congr_of_eventuallyEq ?_
    (triAngle_conformalScale_eq_euclidAngle hij.le hik.le hjk.le hadm)).congr_deriv ?_
  · filter_upwards [hcurve.continuousWithinAt.preimage_mem_nhdsWithin
      ((isOpen_euclidTriAdmissible (fun _ ↦ 0) η).mem_nhds hadm)] with t ht
    exact triAngle_conformalScale_eq_euclidAngle hij.le hik.le hjk.le ht
  have hd_eq : ((-∑ r : Fin 3, J 0 r • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r).comp
      (ContinuousLinearMap.pi ![smul di, smul dj, smul dk])) 1 =
      -(J 0 0 * di + J 0 1 * dj + J 0 2 * dk) := by simp [smul, Fin.sum_univ_three]
  have hrow : J 0 0 + J 0 1 + J 0 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, J] using
      congrFun (euclidTriJacobian_mulVec_one (fun _ ↦ 0) η u₀) 0
  have ha1 := triAngle_conformalScale_eq_euclidAngle_one hl_symm hij.le hik.le hjk.le hadm
  have ha2 := triAngle_conformalScale_eq_euclidAngle_two hl_symm hij.le hik.le hjk.le hadm
  rw [triAngle_swap (conformalScale_symm hl_symm (u t₀) k i)] at ha1
  rw [hd_eq, show J 0 0 = -J 0 1 - J 0 2 by linarith]
  dsimp only [J, u₀]
  rw [euclidTriJacobian_vertexScaling_offDiag hadm (by decide : (0 : Fin 3) ≠ 1),
    euclidTriJacobian_vertexScaling_offDiag hadm (by decide : (0 : Fin 3) ≠ 2),
    show -((0 : Fin 3) + 1) = 2 from rfl, show -((0 : Fin 3) + 2) = 1 from rfl, ← ha1, ← ha2]
  ring

/-- Single-triangle Euclidean angle variation formula (`Lem: VP`). -/
theorem hasDerivAt_triAngle_conformalScale {l : V → V → ℝ}
    (hl_symm : ∀ a b, l a b = l b a) {i j k : V} (hij : 0 < l i j) (hik : 0 < l i k)
    (hjk : 0 < l j k) {u : ℝ → V → ℝ} {di dj dk t₀ : ℝ}
    (hadm : IsEuclidTriAdmissible (fun _ ↦ 0)
      ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2] ![u t₀ i, u t₀ j, u t₀ k])
    (hdi : HasDerivAt (fun t ↦ u t i) di t₀) (hdj : HasDerivAt (fun t ↦ u t j) dj t₀)
    (hdk : HasDerivAt (fun t ↦ u t k) dk t₀) :
    HasDerivAt (fun t ↦ triAngle (conformalScale (u t) l) i j k)
      ((1 / 2 : ℝ) * Real.cot (triAngle (conformalScale (u t₀) l) k i j) * (dj - di) +
        (1 / 2 : ℝ) * Real.cot (triAngle (conformalScale (u t₀) l) j i k) * (dk - di)) t₀ :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_triAngle_conformalScale hl_symm hij hik hjk hadm
    hdi.hasDerivWithinAt hdj.hasDerivWithinAt hdk.hasDerivWithinAt)

/-- Angle evolution equation in the expanded form (`Eq: AngleEv1`). -/
theorem hasDerivWithinAt_triAngle_conformalScale_ev1 {l : V → V → ℝ}
    (hl_symm : ∀ a b, l a b = l b a) {i j k : V} (hij : 0 < l i j) (hik : 0 < l i k)
    (hjk : 0 < l j k) {u : ℝ → V → ℝ} {di dj dk : ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hadm : IsEuclidTriAdmissible (fun _ ↦ 0)
      ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2] ![u t₀ i, u t₀ j, u t₀ k])
    (hdi : HasDerivWithinAt (fun t ↦ u t i) di s t₀)
    (hdj : HasDerivWithinAt (fun t ↦ u t j) dj s t₀)
    (hdk : HasDerivWithinAt (fun t ↦ u t k) dk s t₀) :
    let d := conformalScale (u t₀) l
    HasDerivWithinAt (fun t ↦ triAngle (conformalScale (u t) l) i j k)
      (-(1 / 2 : ℝ) * (Real.cot (triAngle d j i k) + Real.cot (triAngle d k i j)) * di +
        (1 / 2 : ℝ) * Real.cot (triAngle d k i j) * dj +
        (1 / 2 : ℝ) * Real.cot (triAngle d j i k) * dk) s t₀ :=
  (hasDerivWithinAt_triAngle_conformalScale hl_symm hij hik hjk hadm hdi hdj hdk).congr_deriv
    (eq_angle_ev1 _ _ di dj dk)

/-! ### 2. Curvature Variation, Partial Derivatives, and Flow Operator (`remark:KUVP`) -/

private lemma finite_adj_of_isLinkCycle {T : AbstractSimplicialComplex V} {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle) : {j : V | T.oneSkeleton.Adj i j}.Finite := by
  rw [show {j : V | T.oneSkeleton.Adj i j} = (T.vertexLink i).vertices from
    Set.ext fun _ ↦ T.mem_vertices_vertexLink_iff.symm]
  exact (isLinkCycle_iff.mp hlink).1

/-- Curvature derivative along a curve on `s : Set ℝ`:
`d/dt K_i(u(t)) = - ∑_{j ~ i} w_{ij} (u'_j - u'_i)` (`remark:KUVP`). -/
theorem hasDerivWithinAt_discreteCurvature_conformalScale {T : AbstractSimplicialComplex V}
    {l₀ : V → V → ℝ} (hl₀_symm : ∀ a b, l₀ a b = l₀ b a) {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle) {u : ℝ → V → ℝ} {u' : V → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hadm : IsStarAdmissible T l₀ i (u t₀))
    (hdi : HasDerivWithinAt (fun t ↦ u t i) (u' i) s t₀)
    (hdj : ∀ j : V, T.oneSkeleton.Adj i j → HasDerivWithinAt (fun t ↦ u t j) (u' j) s t₀) :
    HasDerivWithinAt (fun t ↦ discreteCurvature T (conformalScale (u t) l₀) i)
      (- ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        cotanWeight T (conformalScale (u t₀) l₀) i j.1 * (u' j.1 - u' i)) s t₀ := by
  classical
  obtain ⟨m, hm, c, hc_inj, hverts, hadj_cyc, hc_adj, htri_c⟩ :=
    exists_cyclic_enum_triangles hlink
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0; let prv := cycPrev hm0
  let cycNextEquiv : Fin m ≃ Fin m := ⟨nxt, prv, cycPrev_cycNext hm0, cycNext_cycPrev hm0⟩
  have hfun : (fun t ↦ discreteCurvature T (conformalScale (u t) l₀) i) = fun t ↦
      2 * Real.pi - ∑ r : Fin m, triAngle (conformalScale (u t) l₀) i (c r) (c (nxt r)) :=
    funext fun t ↦ discreteCurvature_eq_two_pi_sub_sum_cyclic
      (conformalScale_symm hl₀_symm (u t)) hm c hc_inj hverts hadj_cyc
  have hsum_pi := HasDerivWithinAt.fun_sum (u := Finset.univ) fun r _ ↦ by
    obtain ⟨h1, h2, h3, hadm_r⟩ := hadm (c r) (c (nxt r)) (htri_c r)
    exact hasDerivWithinAt_triAngle_conformalScale hl₀_symm h1 h2 h3 hadm_r hdi
      (hdj (c r) (hc_adj r)) (hdj (c (nxt r)) (hc_adj (nxt r)))
  rw [hfun]
  refine ((hasDerivWithinAt_const t₀ s (2 * Real.pi)).sub hsum_pi).congr_deriv ?_
  let d := conformalScale (u t₀) l₀
  rw [zero_sub]; congr 1; rw [Finset.sum_add_distrib]
  have hshift : (∑ r : Fin m, (1 / 2 : ℝ) * Real.cot (triAngle d (c r) i (c (nxt r))) *
        (u' (c (nxt r)) - u' i)) =
      ∑ r : Fin m, (1 / 2 : ℝ) * Real.cot (triAngle d (c (prv r)) i (c r)) *
        (u' (c r) - u' i) := by
    rw [← Equiv.sum_comp cycNextEquiv.symm]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [cycNextEquiv, prv, nxt, cycNext_cycPrev]
  rw [hshift, ← Finset.sum_add_distrib]
  have hsum_w : (∑ r : Fin m, ((1 / 2 : ℝ) * Real.cot (triAngle d (c (nxt r)) i (c r)) *
        (u' (c r) - u' i) +
      (1 / 2 : ℝ) * Real.cot (triAngle d (c (prv r)) i (c r)) * (u' (c r) - u' i))) =
      ∑ r : Fin m, cotanWeight T d i (c r) * (u' (c r) - u' i) :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [cotanWeight_eq_half_add_cyclic d hm c hc_inj hverts hadj_cyc r]; ring
  have hmem (j : V) (hj : T.oneSkeleton.Adj i j) : ∃ r, c r = j :=
    Set.mem_range.mp (hverts ▸ T.mem_vertices_vertexLink_iff.mpr hj)
  let eAdj : Fin m ≃ {j : V // T.oneSkeleton.Adj i j} :=
    ⟨fun r ↦ ⟨c r, hc_adj r⟩, fun j ↦ (hmem j.1 j.2).choose,
     fun r ↦ hc_inj (hmem _ (hc_adj r)).choose_spec,
     fun j ↦ Subtype.ext (hmem j.1 j.2).choose_spec⟩
  rw [hsum_w, ← finsum_comp_equiv eAdj, finsum_eq_sum_of_fintype]; rfl

/-- Partial derivative coefficient `∂K_i/∂u_j` of `discreteCurvature T (conformalScale u l₀) i`
with respect to `u j`, equal to `-w_{ij}` for `j ~ i`, `∑_{k ~ i} w_{ik}` for `j = i`, and `0`
otherwise (`Eq: evdkdu1`, `Eq: evdkdu2`). -/
noncomputable def euclidCurvatureDeriv (T : AbstractSimplicialComplex V) (l₀ : V → V → ℝ)
    (u : V → ℝ) (i j : V) : ℝ := by
  classical
  exact if j = i then ∑ᶠ k : {k : V // T.oneSkeleton.Adj i k},
      cotanWeight T (conformalScale u l₀) i k.1
    else if T.oneSkeleton.Adj i j then -cotanWeight T (conformalScale u l₀) i j else 0

theorem euclidCurvatureDeriv_def (T : AbstractSimplicialComplex V) (l₀ : V → V → ℝ)
    (u : V → ℝ) (i j : V) :
    euclidCurvatureDeriv T l₀ u i j = by
      classical
      exact if j = i then ∑ᶠ k : {k : V // T.oneSkeleton.Adj i k},
          cotanWeight T (conformalScale u l₀) i k.1
        else if T.oneSkeleton.Adj i j then -cotanWeight T (conformalScale u l₀) i j else 0 := by
  rfl

theorem euclidCurvatureDeriv_diag (T : AbstractSimplicialComplex V) (l₀ : V → V → ℝ)
    (u : V → ℝ) (i : V) :
    euclidCurvatureDeriv T l₀ u i i =
      ∑ᶠ k : {k : V // T.oneSkeleton.Adj i k}, cotanWeight T (conformalScale u l₀) i k.1 := by
  classical
  simp only [euclidCurvatureDeriv_def, ↓reduceIte]

theorem euclidCurvatureDeriv_offDiag (T : AbstractSimplicialComplex V) (l₀ : V → V → ℝ)
    (u : V → ℝ) {i j : V} (hij : T.oneSkeleton.Adj i j) :
    euclidCurvatureDeriv T l₀ u i j = -cotanWeight T (conformalScale u l₀) i j := by
  classical
  simp only [euclidCurvatureDeriv_def, hij.ne.symm, ↓reduceIte, hij]

theorem euclidCurvatureDeriv_eq_zero_of_ne_not_adj (T : AbstractSimplicialComplex V)
    (l₀ : V → V → ℝ) (u : V → ℝ) {i j : V} (hne : j ≠ i) (hnadj : ¬ T.oneSkeleton.Adj i j) :
    euclidCurvatureDeriv T l₀ u i j = 0 := by
  classical
  simp only [euclidCurvatureDeriv_def, hne, ↓reduceIte, hnadj]

/-- Symmetry `∂K_i/∂u_j = ∂K_j/∂u_i` whenever `l₀` is symmetric (`Eq: evdkdu1`). -/
theorem euclidCurvatureDeriv_symm (T : AbstractSimplicialComplex V) {l₀ : V → V → ℝ}
    (hl₀ : ∀ a b, l₀ a b = l₀ b a) (u : V → ℝ) (i j : V) :
    euclidCurvatureDeriv T l₀ u i j = euclidCurvatureDeriv T l₀ u j i := by
  by_cases heq : j = i
  · subst heq; rfl
  · by_cases hadj : T.oneSkeleton.Adj i j
    · rw [euclidCurvatureDeriv_offDiag T l₀ u hadj,
        euclidCurvatureDeriv_offDiag T l₀ u hadj.symm,
        cotanWeight_symm T (conformalScale_symm hl₀ u) i j]
    · rw [euclidCurvatureDeriv_eq_zero_of_ne_not_adj T l₀ u heq hadj,
        euclidCurvatureDeriv_eq_zero_of_ne_not_adj T l₀ u (Ne.symm heq) (fun h ↦ hadj h.symm)]

/-- Explicit two-opposite-triangle formula `∂K_i/∂u_j = -(1/2)(cot θ_{k₁}^{ij} + cot θ_{k₂}^{ij})`
for `j ~ i` (`Eq: evdkdu1`). -/
theorem euclidCurvatureDeriv_offDiag_two_opp (T : AbstractSimplicialComplex V) (l₀ : V → V → ℝ)
    (u : V → ℝ) {i j k₁ k₂ : V} (hij : T.oneSkeleton.Adj i j) (hne : k₁ ≠ k₂)
    (hopp : ∀ k : V, IsTriangle T i j k ↔ k = k₁ ∨ k = k₂) :
    euclidCurvatureDeriv T l₀ u i j = -(1 / 2 : ℝ) *
      (Real.cot (triAngle (conformalScale u l₀) k₁ i j) +
        Real.cot (triAngle (conformalScale u l₀) k₂ i j)) := by
  rw [euclidCurvatureDeriv_offDiag T l₀ u hij,
    cotanWeight_eq_half_add_of_two_opp (conformalScale u l₀) hne hopp]; ring

/-- Sum of partial derivatives at `i` vanishes: `∂K_i/∂u_i + ∑_{j ~ i} ∂K_i/∂u_j = 0`. -/
theorem euclidCurvatureDeriv_sum_eq_zero {T : AbstractSimplicialComplex V}
    {i : V} (hlink : (T.vertexLink i).IsLinkCycle) (l₀ : V → V → ℝ) (u : V → ℝ) :
    euclidCurvatureDeriv T l₀ u i i +
      ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, euclidCurvatureDeriv T l₀ u i j.1 = 0 := by
  classical
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (finite_adj_of_isLinkCycle hlink).fintype
  rw [euclidCurvatureDeriv_diag, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    show (∑ j : {j : V // T.oneSkeleton.Adj i j}, euclidCurvatureDeriv T l₀ u i j.1) =
      -∑ j : {j : V // T.oneSkeleton.Adj i j}, cotanWeight T (conformalScale u l₀) i j.1 from by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ euclidCurvatureDeriv_offDiag T l₀ u j.2,
    add_neg_cancel]

/-- Curvature derivative along a curve on `s : Set ℝ` in terms of `euclidCurvatureDeriv`:
`d/dt K_i(u(t)) = (∂K_i/∂u_i) u'_i + ∑_{j ~ i} (∂K_i/∂u_j) u'_j`. -/
theorem hasDerivWithinAt_discreteCurvature_conformalScale' {T : AbstractSimplicialComplex V}
    {l₀ : V → V → ℝ} (hl₀_symm : ∀ a b, l₀ a b = l₀ b a) {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle) {u : ℝ → V → ℝ} {u' : V → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hadm : IsStarAdmissible T l₀ i (u t₀))
    (hdi : HasDerivWithinAt (fun t ↦ u t i) (u' i) s t₀)
    (hdj : ∀ j : V, T.oneSkeleton.Adj i j → HasDerivWithinAt (fun t ↦ u t j) (u' j) s t₀) :
    HasDerivWithinAt (fun t ↦ discreteCurvature T (conformalScale (u t) l₀) i)
      (euclidCurvatureDeriv T l₀ (u t₀) i i * u' i +
        ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          euclidCurvatureDeriv T l₀ (u t₀) i j.1 * u' j.1) s t₀ := by
  classical
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (finite_adj_of_isLinkCycle hlink).fintype
  refine (hasDerivWithinAt_discreteCurvature_conformalScale hl₀_symm hlink hadm hdi hdj)
    |>.congr_deriv ?_
  rw [euclidCurvatureDeriv_diag, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.sum_mul, ← Finset.sum_neg_distrib,
    show (∑ j : {j : V // T.oneSkeleton.Adj i j}, euclidCurvatureDeriv T l₀ (u t₀) i j.1 *
        u' j.1) = ∑ j : {j : V // T.oneSkeleton.Adj i j}, (-cotanWeight T
        (conformalScale (u t₀) l₀) i j.1) * u' j.1 from Finset.sum_congr rfl fun j _ ↦ by
      rw [euclidCurvatureDeriv_offDiag T l₀ (u t₀) j.2], ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Directional derivative `d/dt K_i(u(t)) = ∑_j (∂K_i/∂u_j) u'_j` along a curve `u`. -/
theorem hasDerivAt_discreteCurvature_conformalScale' {T : AbstractSimplicialComplex V}
    {l₀ : V → V → ℝ} (hl₀_symm : ∀ a b, l₀ a b = l₀ b a) {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle) {u : ℝ → V → ℝ} {u' : V → ℝ} {t₀ : ℝ}
    (hadm : IsStarAdmissible T l₀ i (u t₀))
    (hdi : HasDerivAt (fun t ↦ u t i) (u' i) t₀)
    (hdj : ∀ j : V, T.oneSkeleton.Adj i j → HasDerivAt (fun t ↦ u t j) (u' j) t₀) :
    HasDerivAt (fun t ↦ discreteCurvature T (conformalScale (u t) l₀) i)
      (euclidCurvatureDeriv T l₀ (u t₀) i i * u' i +
        ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          euclidCurvatureDeriv T l₀ (u t₀) i j.1 * u' j.1) t₀ :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_discreteCurvature_conformalScale' hl₀_symm hlink hadm
    hdi.hasDerivWithinAt fun j hij ↦ (hdj j hij).hasDerivWithinAt)

/-- Right-hand side of the Euclidean combinatorial Calabi flow (`Eq:EVCLBF`):
`(Δ K)_i = ∑_{j ~ i} w_{ij} (K_j - K_i)`. -/
noncomputable def euclidCurvatureFlowRHS (T : AbstractSimplicialComplex V) (l₀ : V → V → ℝ)
    (u : V → ℝ) (i : V) : ℝ :=
  let l := conformalScale u l₀
  ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
    cotanWeight T l i j.1 * (discreteCurvature T l j.1 - discreteCurvature T l i)

theorem euclidCurvatureFlowRHS_def (T : AbstractSimplicialComplex V) (l₀ : V → V → ℝ)
    (u : V → ℝ) (i : V) :
    euclidCurvatureFlowRHS T l₀ u i =
      ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        cotanWeight T (conformalScale u l₀) i j.1 *
          (discreteCurvature T (conformalScale u l₀) j.1 -
            discreteCurvature T (conformalScale u l₀) i) := by rfl

/-- Rewrites `euclidCurvatureFlowRHS T l₀ u i` as `-∑_{j ∈ V} (∂K_i/∂u_j) K_j` (`Eq:EVCLBF`). -/
theorem euclidCurvatureFlowRHS_eq_neg_sum_deriv {T : AbstractSimplicialComplex V}
    {i : V} (hlink : (T.vertexLink i).IsLinkCycle) (l₀ : V → V → ℝ) (u : V → ℝ) :
    let l := conformalScale u l₀
    euclidCurvatureFlowRHS T l₀ u i =
      -euclidCurvatureDeriv T l₀ u i i * discreteCurvature T l i -
        ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          euclidCurvatureDeriv T l₀ u i j.1 * discreteCurvature T l j.1 := by
  classical
  intro l
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (finite_adj_of_isLinkCycle hlink).fintype
  rw [euclidCurvatureFlowRHS_def, euclidCurvatureDeriv_diag, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    show (∑ j : {j : V // T.oneSkeleton.Adj i j}, euclidCurvatureDeriv T l₀ u i j.1 *
        discreteCurvature T l j.1) = -∑ j : {j : V // T.oneSkeleton.Adj i j},
        cotanWeight T l i j.1 * discreteCurvature T l j.1 from by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [euclidCurvatureDeriv_offDiag T l₀ u j.2]; ring]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring

/-- Rewrites `euclidCurvatureFlowRHS T l₀ u i` as `- ∑_{j ~ i} (∂K_i/∂u_j) (K_j - K_i)`
(`Eq:EVCLBF`). -/
theorem euclidCurvatureFlowRHS_eq_neg_sum_deriv_adj (T : AbstractSimplicialComplex V)
    (l₀ : V → V → ℝ) (u : V → ℝ) (i : V) :
    let l := conformalScale u l₀
    euclidCurvatureFlowRHS T l₀ u i = - ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
      euclidCurvatureDeriv T l₀ u i j.1 *
        (discreteCurvature T l j.1 - discreteCurvature T l i) := by
  intro l; rw [euclidCurvatureFlowRHS_def, ← finsum_neg_distrib]
  exact finsum_congr fun j ↦ by rw [euclidCurvatureDeriv_offDiag T l₀ u j.2]; ring

/-- Rewrites `euclidCurvatureFlowRHS T l₀ u i` in explicit half-sum-cotangent form
`(1/2) * ∑_{j ~ i} (∑_k cot θ_k^{ij}) (K_j - K_i)` (`Eq:EVCLBF`). -/
theorem euclidCurvatureFlowRHS_eq_half_sum_cot {T : AbstractSimplicialComplex V}
    {i : V} (hlink : (T.vertexLink i).IsLinkCycle) (l₀ : V → V → ℝ) (u : V → ℝ) :
    let l := conformalScale u l₀
    euclidCurvatureFlowRHS T l₀ u i = (1 / 2 : ℝ) *
      ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        (∑ᶠ k : {k : V // IsTriangle T i j.1 k}, Real.cot (triAngle l k.1 i j.1)) *
          (discreteCurvature T l j.1 - discreteCurvature T l i) := by
  classical
  intro l
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (finite_adj_of_isLinkCycle hlink).fintype
  rw [euclidCurvatureFlowRHS_def, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [cotanWeight_def, mul_assoc]

/-! ### 3. Euclidean Combinatorial Calabi Flow Solution (`Def:VCLBF`) -/

/-- A solution `u : ℝ → V → ℝ` of the Euclidean combinatorial Calabi flow on `[0, T_end]`
starting from initial PL metric `l₀`:
- `u_i ∈ C^∞([0, T_end])` for each `i ∈ V`,
- `u_i(0) = 0` for each `i ∈ V`,
- `u(t) * l₀` is a PL metric for all `t ∈ [0, T_end]`, and
- `du_i/dt = (Δ K)_i(u(t))` on `[0, T_end]` (`Def:VCLBF`, `Eq:VCLBF`, `Eq:EVCLBF`). -/
def IsEuclidCalabiFlowSolution (T : AbstractSimplicialComplex V) (l₀ : V → V → ℝ)
    (u : ℝ → V → ℝ) (T_end : ℝ) : Prop :=
  (∀ i : V, ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ u t i) (Icc 0 T_end)) ∧
    (∀ i : V, u 0 i = 0) ∧
    (∀ t ∈ Icc 0 T_end, IsPLMetric T (conformalScale (u t) l₀)) ∧
    (∀ t ∈ Icc 0 T_end, ∀ i : V,
      HasDerivWithinAt (fun s ↦ u s i) (euclidCurvatureFlowRHS T l₀ (u t) i) (Icc 0 T_end) t)

theorem isEuclidCalabiFlowSolution_def (T : AbstractSimplicialComplex V) (l₀ : V → V → ℝ)
    (u : ℝ → V → ℝ) (T_end : ℝ) :
    IsEuclidCalabiFlowSolution T l₀ u T_end =
      ((∀ i : V, ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ u t i) (Icc 0 T_end)) ∧ (∀ i : V, u 0 i = 0) ∧
        (∀ t ∈ Icc 0 T_end, IsPLMetric T (conformalScale (u t) l₀)) ∧
        (∀ t ∈ Icc 0 T_end, ∀ i : V, HasDerivWithinAt (fun s ↦ u s i)
          (euclidCurvatureFlowRHS T l₀ (u t) i) (Icc 0 T_end) t)) := by rfl

@[simp, grind =]
theorem isEuclidCalabiFlowSolution_iff {T : AbstractSimplicialComplex V} {l₀ : V → V → ℝ}
    {u : ℝ → V → ℝ} {T_end : ℝ} :
    IsEuclidCalabiFlowSolution T l₀ u T_end ↔
      (∀ i : V, ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ u t i) (Icc 0 T_end)) ∧ (∀ i : V, u 0 i = 0) ∧
        (∀ t ∈ Icc 0 T_end, IsPLMetric T (conformalScale (u t) l₀)) ∧
        (∀ t ∈ Icc 0 T_end, ∀ i : V, HasDerivWithinAt (fun s ↦ u s i)
          (euclidCurvatureFlowRHS T l₀ (u t) i) (Icc 0 T_end) t) := Iff.rfl

theorem IsEuclidCalabiFlowSolution.contDiffOn {T : AbstractSimplicialComplex V} {l₀ : V → V → ℝ}
    {u : ℝ → V → ℝ} {T_end : ℝ} (hu : IsEuclidCalabiFlowSolution T l₀ u T_end) (i : V) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ u t i) (Icc 0 T_end) := hu.1 i

theorem IsEuclidCalabiFlowSolution.continuousOn {T : AbstractSimplicialComplex V} {l₀ : V → V → ℝ}
    {u : ℝ → V → ℝ} {T_end : ℝ} (hu : IsEuclidCalabiFlowSolution T l₀ u T_end) (i : V) :
    ContinuousOn (fun t ↦ u t i) (Icc 0 T_end) := (hu.contDiffOn i).continuousOn

theorem IsEuclidCalabiFlowSolution.init {T : AbstractSimplicialComplex V} {l₀ : V → V → ℝ}
    {u : ℝ → V → ℝ} {T_end : ℝ} (hu : IsEuclidCalabiFlowSolution T l₀ u T_end) (i : V) :
    u 0 i = 0 := hu.2.1 i

theorem IsEuclidCalabiFlowSolution.isPLMetric {T : AbstractSimplicialComplex V} {l₀ : V → V → ℝ}
    {u : ℝ → V → ℝ} {T_end : ℝ} (hu : IsEuclidCalabiFlowSolution T l₀ u T_end)
    {t : ℝ} (ht : t ∈ Icc 0 T_end) : IsPLMetric T (conformalScale (u t) l₀) := hu.2.2.1 t ht

theorem IsEuclidCalabiFlowSolution.hasDerivWithinAt {T : AbstractSimplicialComplex V}
    {l₀ : V → V → ℝ} {u : ℝ → V → ℝ} {T_end : ℝ} (hu : IsEuclidCalabiFlowSolution T l₀ u T_end)
    {t : ℝ} (ht : t ∈ Icc 0 T_end) (i : V) :
    HasDerivWithinAt (fun s ↦ u s i) (euclidCurvatureFlowRHS T l₀ (u t) i) (Icc 0 T_end) t :=
  hu.2.2.2 t ht i

theorem IsEuclidCalabiFlowSolution.isStarAdmissible {T : AbstractSimplicialComplex V}
    {l₀ : V → V → ℝ} {u : ℝ → V → ℝ} {T_end : ℝ} (hl₀ : IsPLMetric T l₀)
    (hu : IsEuclidCalabiFlowSolution T l₀ u T_end) {t : ℝ} (ht : t ∈ Icc 0 T_end) (i : V) :
    IsStarAdmissible T l₀ i (u t) := isStarAdmissible_of_isPLMetric hl₀ (hu.isPLMetric ht) i

/-! ### 4. Time Evolution Equations (`Prop: TimeEvolution`, `Eq: evdkdt1`, `Eq: SecondDer`) -/

/-- Expanded double-sum form of the curvature evolution equation (`Prop: TimeEvolution`,
`Eq: evdkdt1`). -/
theorem hasDerivWithinAt_discreteCurvature_calabiFlow {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {l₀ : V → V → ℝ}
    (hl₀_symm : ∀ a b, l₀ a b = l₀ b a) {i : V} {u : ℝ → V → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hadm : IsStarAdmissible T l₀ i (u t₀))
    (hdi : HasDerivWithinAt (fun t ↦ u t i) (euclidCurvatureFlowRHS T l₀ (u t₀) i) s t₀)
    (hdj : ∀ j : V, T.oneSkeleton.Adj i j →
      HasDerivWithinAt (fun t ↦ u t j) (euclidCurvatureFlowRHS T l₀ (u t₀) j) s t₀) :
    let d := conformalScale (u t₀) l₀
    let K := fun v ↦ discreteCurvature T d v
    HasDerivWithinAt (fun t ↦ discreteCurvature T (conformalScale (u t) l₀) i)
      (-(euclidCurvatureDeriv T l₀ (u t₀) i i *
          (euclidCurvatureDeriv T l₀ (u t₀) i i * K i +
            ∑ᶠ k : {k : V // T.oneSkeleton.Adj i k},
              euclidCurvatureDeriv T l₀ (u t₀) i k.1 * K k.1) +
        ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          euclidCurvatureDeriv T l₀ (u t₀) i j.1 *
            (euclidCurvatureDeriv T l₀ (u t₀) j.1 j.1 * K j.1 +
              ∑ᶠ k : {k : V // T.oneSkeleton.Adj j.1 k},
                euclidCurvatureDeriv T l₀ (u t₀) j.1 k.1 * K k.1))) s t₀ := by
  classical
  refine (hasDerivWithinAt_discreteCurvature_conformalScale' hl₀_symm (hT.linkCycle i)
    hadm hdi hdj).congr_deriv ?_
  let K := fun v ↦ discreteCurvature T (conformalScale (u t₀) l₀) v
  rw [euclidCurvatureFlowRHS_eq_neg_sum_deriv (hT.linkCycle i) l₀ (u t₀),
    show (∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        euclidCurvatureDeriv T l₀ (u t₀) i j.1 * euclidCurvatureFlowRHS T l₀ (u t₀) j.1) =
      -∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, euclidCurvatureDeriv T l₀ (u t₀) i j.1 *
        (euclidCurvatureDeriv T l₀ (u t₀) j.1 j.1 * K j.1 +
          ∑ᶠ k : {k : V // T.oneSkeleton.Adj j.1 k},
            euclidCurvatureDeriv T l₀ (u t₀) j.1 k.1 * K k.1) from by
      rw [← finsum_neg_distrib]; exact finsum_congr fun j ↦ by
        rw [euclidCurvatureFlowRHS_eq_neg_sum_deriv (hT.linkCycle j.1) l₀ (u t₀)]; ring]
  dsimp only [K]; ring

private lemma hasDerivAt_cot {x : ℝ} (hx : Real.sin x ≠ 0) :
    HasDerivAt Real.cot (-(1 / Real.sin x ^ 2)) x := by
  rw [show Real.cot = fun y ↦ Real.cos y / Real.sin y from funext Real.cot_eq_cos_div_sin]
  refine ((Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hx).congr_deriv ?_
  field_simp; linarith [Real.sin_sq_add_cos_sq x]

private lemma sin_triAngle_kij_ne_zero {l₀ : V → V → ℝ} (hl₀_symm : ∀ a b, l₀ a b = l₀ b a)
    {i j k : V} {u : V → ℝ} (h1 : 0 < l₀ i j) (h2 : 0 < l₀ i k) (h3 : 0 < l₀ j k)
    (hadm_tri : IsEuclidTriAdmissible (fun _ ↦ 0)
      ![l₀ j k ^ 2 / 2, l₀ i k ^ 2 / 2, l₀ i j ^ 2 / 2] ![u i, u j, u k]) :
    Real.sin (triAngle (conformalScale u l₀) k i j) ≠ 0 := by
  have hadm_k := isEuclidTriAdmissible_vs_rot' hl₀_symm hadm_tri
  rw [triAngle_conformalScale_eq_euclidAngle (hl₀_symm k i ▸ h2).le
    (hl₀_symm k j ▸ h3).le h1.le hadm_k]
  exact (Real.sin_pos_of_pos_of_lt_pi
    (euclidAngle_pos hadm_k 0) (euclidAngle_lt_pi hadm_k 0)).ne'

/-- Rewrites a `finsum` over the triangles `{k : V // IsTriangle T i j k}` sharing edge `{i, j}`
as the two-term sum `f k₁ + f k₂` when `k₁ ≠ k₂` are the two opposite vertices. -/
theorem finsum_edge_tri_eq_add_of_two_opp {T : AbstractSimplicialComplex V} {i j k₁ k₂ : V}
    (hne : k₁ ≠ k₂) (hopp : ∀ k : V, IsTriangle T i j k ↔ k = k₁ ∨ k = k₂) (f : V → ℝ) :
    (∑ᶠ k : {k : V // IsTriangle T i j k}, f k.1) = f k₁ + f k₂ := by
  classical
  let e : Fin 2 ≃ {k : V // IsTriangle T i j k} :=
    ⟨fun m ↦ if m = 0 then ⟨k₁, (hopp k₁).mpr (Or.inl rfl)⟩ else ⟨k₂, (hopp k₂).mpr (Or.inr rfl)⟩,
     fun k ↦ if k.1 = k₁ then 0 else 1, fun m ↦ by fin_cases m <;> simp [hne.symm],
     fun k ↦ Subtype.ext <| by rcases (hopp k.1).mp k.2 with h | h <;> simp [h, hne.symm]⟩
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fin.sum_univ_two]; simp [e]

/-- First-order time derivative of `triAngle (conformalScale (u t) l₀) i j k` along vertex
speeds `u'` (`Lem: VP`, `Eq: AngleEv1`). -/
noncomputable def euclidTriAngleTimeDeriv (l₀ : V → V → ℝ) (u u' : V → ℝ) (i j k : V) : ℝ :=
  (1 / 2 : ℝ) * Real.cot (triAngle (conformalScale u l₀) k i j) * (u' j - u' i) +
    (1 / 2 : ℝ) * Real.cot (triAngle (conformalScale u l₀) j i k) * (u' k - u' i)

theorem euclidTriAngleTimeDeriv_def (l₀ : V → V → ℝ) (u u' : V → ℝ) :
    euclidTriAngleTimeDeriv l₀ u u' = fun i j k ↦
      (1 / 2 : ℝ) * Real.cot (triAngle (conformalScale u l₀) k i j) * (u' j - u' i) +
        (1 / 2 : ℝ) * Real.cot (triAngle (conformalScale u l₀) j i k) * (u' k - u' i) := by rfl

@[simp, grind =]
theorem euclidTriAngleTimeDeriv_apply (l₀ : V → V → ℝ) (u u' : V → ℝ) (i j k : V) :
    euclidTriAngleTimeDeriv l₀ u u' i j k =
      (1 / 2 : ℝ) * Real.cot (triAngle (conformalScale u l₀) k i j) * (u' j - u' i) +
        (1 / 2 : ℝ) * Real.cot (triAngle (conformalScale u l₀) j i k) * (u' k - u' i) := by rfl

/-- First-order time derivative `d/dt K_i(u(t))` along vertex speeds `u'` (`remark:KUVP`). -/
noncomputable def euclidCurvatureTimeDeriv (T : AbstractSimplicialComplex V) (l₀ : V → V → ℝ)
    (u u' : V → ℝ) (i : V) : ℝ :=
  euclidCurvatureDeriv T l₀ u i i * u' i +
    ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, euclidCurvatureDeriv T l₀ u i j.1 * u' j.1

theorem euclidCurvatureTimeDeriv_def (T : AbstractSimplicialComplex V) (l₀ : V → V → ℝ)
    (u u' : V → ℝ) :
    euclidCurvatureTimeDeriv T l₀ u u' = fun i ↦
      euclidCurvatureDeriv T l₀ u i i * u' i +
        ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          euclidCurvatureDeriv T l₀ u i j.1 * u' j.1 := by rfl

@[simp, grind =]
theorem euclidCurvatureTimeDeriv_apply (T : AbstractSimplicialComplex V) (l₀ : V → V → ℝ)
    (u u' : V → ℝ) (i : V) :
    euclidCurvatureTimeDeriv T l₀ u u' i =
      euclidCurvatureDeriv T l₀ u i i * u' i +
        ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          euclidCurvatureDeriv T l₀ u i j.1 * u' j.1 := by rfl

/-- Time derivative of `t ↦ euclidCurvatureFlowRHS T l₀ (u t) i` along any curve `u`
differentiable on the closed $2$-ball of `i` (`Eq: SecondDer` generalized to arbitrary `u'`). -/
theorem hasDerivWithinAt_euclidCurvatureFlowRHS {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {l₀ : V → V → ℝ}
    (hl₀_symm : ∀ a b, l₀ a b = l₀ b a) {i : V} {u : ℝ → V → ℝ} {u' : V → ℝ}
    {s : Set ℝ} {t₀ : ℝ}
    (hadm_i : IsStarAdmissible T l₀ i (u t₀))
    (hadm_j : ∀ j : V, T.oneSkeleton.Adj i j → IsStarAdmissible T l₀ j (u t₀))
    (hdi : HasDerivWithinAt (fun t ↦ u t i) (u' i) s t₀)
    (hdj : ∀ j : V, T.oneSkeleton.Adj i j → HasDerivWithinAt (fun t ↦ u t j) (u' j) s t₀)
    (hdk : ∀ j : V, T.oneSkeleton.Adj i j → ∀ k : V, T.oneSkeleton.Adj j k →
      HasDerivWithinAt (fun t ↦ u t k) (u' k) s t₀) :
    let d := conformalScale (u t₀) l₀
    let K := fun v ↦ discreteCurvature T d v
    HasDerivWithinAt (fun t ↦ euclidCurvatureFlowRHS T l₀ (u t) i)
      ((1 / 2 : ℝ) * ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        (-(∑ᶠ k : {k : V // IsTriangle T i j.1 k},
            (1 / Real.sin (triAngle d k.1 i j.1) ^ 2) *
              euclidTriAngleTimeDeriv l₀ (u t₀) u' k.1 i j.1) * (K j.1 - K i) +
          (∑ᶠ k : {k : V // IsTriangle T i j.1 k}, Real.cot (triAngle d k.1 i j.1)) *
            (euclidCurvatureTimeDeriv T l₀ (u t₀) u' j.1 -
              euclidCurvatureTimeDeriv T l₀ (u t₀) u' i))) s t₀ := by
  classical
  intro d K
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (hT.adj_finite i).fintype
  let _ : ∀ j : {j : V // T.oneSkeleton.Adj i j}, Fintype {k : V // IsTriangle T i j.1 k} :=
    fun j ↦ (hT.edge_tri_finite i j.1).fintype
  have hK'i : HasDerivWithinAt (fun t ↦ discreteCurvature T (conformalScale (u t) l₀) i)
      (euclidCurvatureTimeDeriv T l₀ (u t₀) u' i) s t₀ :=
    hasDerivWithinAt_discreteCurvature_conformalScale' hl₀_symm (hT.linkCycle i) hadm_i hdi hdj
  have hK'j (j : {j : V // T.oneSkeleton.Adj i j}) :
      HasDerivWithinAt (fun t ↦ discreteCurvature T (conformalScale (u t) l₀) j.1)
        (euclidCurvatureTimeDeriv T l₀ (u t₀) u' j.1) s t₀ :=
    hasDerivWithinAt_discreteCurvature_conformalScale' hl₀_symm (hT.linkCycle j.1)
      (hadm_j j.1 j.2) (hdj j.1 j.2) (hdk j.1 j.2)
  have hcot_k (j : {j : V // T.oneSkeleton.Adj i j}) (k : {k : V // IsTriangle T i j.1 k}) :
      HasDerivWithinAt (fun t ↦ Real.cot (triAngle (conformalScale (u t) l₀) k.1 i j.1))
        (-(1 / Real.sin (triAngle d k.1 i j.1) ^ 2) *
          euclidTriAngleTimeDeriv l₀ (u t₀) u' k.1 i j.1) s t₀ := by
    obtain ⟨h1, h2, h3, hadm_tri⟩ := (isStarAdmissible_iff.mp hadm_i) j.1 k.1 k.2
    have hθ := hasDerivWithinAt_triAngle_conformalScale hl₀_symm (hl₀_symm k.1 i ▸ h2)
      (hl₀_symm k.1 j.1 ▸ h3) h1 (isEuclidTriAdmissible_vs_rot' hl₀_symm hadm_tri)
      (hdj k.1 k.2.adj_13) hdi (hdj j.1 j.2)
    exact (hasDerivAt_cot
      (sin_triAngle_kij_ne_zero hl₀_symm h1 h2 h3 hadm_tri)).comp_hasDerivWithinAt t₀ hθ
  have htotal := (HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦
    (HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ ↦ hcot_k j k).mul
      ((hK'j j).sub hK'i)).const_mul (1 / 2 : ℝ)
  have heq (t : ℝ) : euclidCurvatureFlowRHS T l₀ (u t) i = (1 / 2 : ℝ) *
      ∑ j : {j : V // T.oneSkeleton.Adj i j},
        ((fun y ↦ ∑ k : {k : V // IsTriangle T i j.1 k},
            Real.cot (triAngle (conformalScale (u y) l₀) k.1 i j.1)) *
          ((fun y ↦ discreteCurvature T (conformalScale (u y) l₀) j.1) -
            fun y ↦ discreteCurvature T (conformalScale (u y) l₀) i)) t := by
    rw [euclidCurvatureFlowRHS_eq_half_sum_cot (hT.linkCycle i) l₀ (u t),
      finsum_eq_sum_of_fintype]
    simp [finsum_eq_sum_of_fintype]
  refine (htotal.congr_of_eventuallyEq (Filter.Eventually.of_forall heq) (heq t₀)).congr_deriv ?_
  rw [finsum_eq_sum_of_fintype]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [finsum_eq_sum_of_fintype, neg_mul, ← Finset.sum_neg_distrib]; rfl

/-- Explicit two-opposite-triangle `k₁, k₂` form of `hasDerivWithinAt_euclidCurvatureFlowRHS`
(`Eq: SecondDer`). -/
theorem hasDerivWithinAt_euclidCurvatureFlowRHS_two_opp {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {l₀ : V → V → ℝ}
    (hl₀_symm : ∀ a b, l₀ a b = l₀ b a) {i : V} {u : ℝ → V → ℝ} {u' : V → ℝ}
    {s : Set ℝ} {t₀ : ℝ}
    (hadm_i : IsStarAdmissible T l₀ i (u t₀))
    (hadm_j : ∀ j : V, T.oneSkeleton.Adj i j → IsStarAdmissible T l₀ j (u t₀))
    (hdi : HasDerivWithinAt (fun t ↦ u t i) (u' i) s t₀)
    (hdj : ∀ j : V, T.oneSkeleton.Adj i j → HasDerivWithinAt (fun t ↦ u t j) (u' j) s t₀)
    (hdk : ∀ j : V, T.oneSkeleton.Adj i j → ∀ k : V, T.oneSkeleton.Adj j k →
      HasDerivWithinAt (fun t ↦ u t k) (u' k) s t₀)
    (k₁ k₂ : {j : V // T.oneSkeleton.Adj i j} → V) (hk_ne : ∀ j, k₁ j ≠ k₂ j)
    (hk_opp : ∀ j k, IsTriangle T i j.1 k ↔ k = k₁ j ∨ k = k₂ j) :
    let d := conformalScale (u t₀) l₀
    let K := fun v ↦ discreteCurvature T d v
    HasDerivWithinAt (fun t ↦ euclidCurvatureFlowRHS T l₀ (u t) i)
      ((1 / 2 : ℝ) * ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        (-((1 / Real.sin (triAngle d (k₁ j) i j.1) ^ 2) *
              euclidTriAngleTimeDeriv l₀ (u t₀) u' (k₁ j) i j.1 +
            (1 / Real.sin (triAngle d (k₂ j) i j.1) ^ 2) *
              euclidTriAngleTimeDeriv l₀ (u t₀) u' (k₂ j) i j.1) * (K j.1 - K i) +
          (Real.cot (triAngle d (k₁ j) i j.1) + Real.cot (triAngle d (k₂ j) i j.1)) *
            (euclidCurvatureTimeDeriv T l₀ (u t₀) u' j.1 -
              euclidCurvatureTimeDeriv T l₀ (u t₀) u' i))) s t₀ := by
  intro d K
  refine (hasDerivWithinAt_euclidCurvatureFlowRHS hT hl₀_symm hadm_i hadm_j hdi hdj hdk)
    |>.congr_deriv ?_
  congr 1; refine finsum_congr fun j ↦ ?_
  rw [finsum_edge_tri_eq_add_of_two_opp (hk_ne j) (hk_opp j)
      (fun k ↦ (1 / Real.sin (triAngle d k i j.1) ^ 2) *
        euclidTriAngleTimeDeriv l₀ (u t₀) u' k i j.1),
    finsum_edge_tri_eq_add_of_two_opp (hk_ne j) (hk_opp j)
      (fun k ↦ Real.cot (triAngle d k i j.1))]

/-- Second time derivative of `u_i` along a Euclidean Calabi flow solution (`Prop: TimeEvolution`,
`Eq: SecondDer`). -/
theorem IsEuclidCalabiFlowSolution.hasDerivWithinAt_euclidCurvatureFlowRHS
    {T : AbstractSimplicialComplex V} {D : ℕ} (hT : IsInfiniteSurfaceTriangulation T D)
    {l₀ : V → V → ℝ} (hl₀ : IsPLMetric T l₀) {u : ℝ → V → ℝ} {T_end : ℝ}
    (hu : IsEuclidCalabiFlowSolution T l₀ u T_end) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T_end) (i : V) :
    let u' := fun v ↦ euclidCurvatureFlowRHS T l₀ (u t₀) v
    let d := conformalScale (u t₀) l₀
    let K := fun v ↦ discreteCurvature T d v
    HasDerivWithinAt (fun t ↦ euclidCurvatureFlowRHS T l₀ (u t) i)
      ((1 / 2 : ℝ) * ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        (-(∑ᶠ k : {k : V // IsTriangle T i j.1 k},
            (1 / Real.sin (triAngle d k.1 i j.1) ^ 2) *
              euclidTriAngleTimeDeriv l₀ (u t₀) u' k.1 i j.1) * (K j.1 - K i) +
          (∑ᶠ k : {k : V // IsTriangle T i j.1 k}, Real.cot (triAngle d k.1 i j.1)) *
            (euclidCurvatureTimeDeriv T l₀ (u t₀) u' j.1 -
              euclidCurvatureTimeDeriv T l₀ (u t₀) u' i))) (Icc 0 T_end) t₀ :=
  Papers.arxiv_2610_25745.hasDerivWithinAt_euclidCurvatureFlowRHS hT hl₀.symm
    (hu.isStarAdmissible hl₀ ht₀ i) (fun j _ ↦ hu.isStarAdmissible hl₀ ht₀ j)
    (hu.hasDerivWithinAt ht₀ i) (fun j _ ↦ hu.hasDerivWithinAt ht₀ j)
    (fun _ _ k _ ↦ hu.hasDerivWithinAt ht₀ k)

/-! ### 5. Curvature, Cotangent, and First-Order Derivative Bounds -/

private lemma discreteCurvature_half_sum_bounds {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {l : V → V → ℝ} (hl : IsPLMetric T l) (i : V) :
    0 ≤ (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2}, triAngle l i p.1.1 p.1.2 ∧
      (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2},
        triAngle l i p.1.1 p.1.2 ≤ (D : ℝ) * Real.pi := by
  obtain ⟨m, hm, c, hc_inj, hverts, hadj_cyc, _, htri_c⟩ :=
    exists_cyclic_enum_triangles (hT.linkCycle i)
  have hm0 : 0 < m := by omega
  have hcyc := discreteCurvature_eq_two_pi_sub_sum_cyclic hl.symm hm c hc_inj hverts hadj_cyc
  rw [discreteCurvature_def] at hcyc
  have hm_le : m ≤ D :=
    (by rw [hverts, Set.ncard_range_of_injective hc_inj, Nat.card_fin] :
      m = (T.vertexLink i).vertices.ncard) ▸ hT.degree_le i
  rw [show (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2},
      triAngle l i p.1.1 p.1.2 = ∑ r : Fin m, triAngle l i (c r) (c (cycNext hm0 r)) by linarith]
  refine ⟨Finset.sum_nonneg fun r _ ↦ (triAngle_pos hl (htri_c r)).le, ?_⟩
  calc ∑ r : Fin m, triAngle l i (c r) (c (cycNext hm0 r))
      ≤ ∑ _r : Fin m, Real.pi := Finset.sum_le_sum fun r _ ↦ (triAngle_lt_pi hl (htri_c r)).le
    _ = (m : ℝ) * Real.pi := by simp
    _ ≤ (D : ℝ) * Real.pi := mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) Real.pi_pos.le

/-- Uniform curvature bound `|K_i| ≤ (D + 2) π` for any PL metric on an infinite triangulated
surface of bounded degree `D`. -/
theorem abs_discreteCurvature_le {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {l : V → V → ℝ} (hl : IsPLMetric T l) (i : V) :
    |discreteCurvature T l i| ≤ ((D : ℝ) + 2) * Real.pi := by
  obtain ⟨h0, hle⟩ := discreteCurvature_half_sum_bounds hT hl i
  rw [discreteCurvature_def, abs_le]; constructor <;> linarith [Real.pi_pos]

/-- Uniform curvature bounds `2π - Dπ ≤ K_i ≤ 2π` and `|K_j - K_i| ≤ π D` (`Eq: kicha`). -/
theorem discreteCurvature_bounds {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {l : V → V → ℝ} (hl : IsPLMetric T l) (i j : V) :
    2 * Real.pi - (D : ℝ) * Real.pi ≤ discreteCurvature T l i ∧
      discreteCurvature T l i ≤ 2 * Real.pi ∧
      |discreteCurvature T l j - discreteCurvature T l i| ≤ Real.pi * (D : ℝ) := by
  obtain ⟨h0i, hli⟩ := discreteCurvature_half_sum_bounds hT hl i
  obtain ⟨h0j, hlj⟩ := discreteCurvature_half_sum_bounds hT hl j
  rw [discreteCurvature_def, discreteCurvature_def]
  exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Uniform cotangent bound `|cot θ_i^{jk}| ≤ cot ε` for an `ε`-uniformly nondegenerate PL
metric. -/
theorem abs_cot_triAngle_le_cot {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsPLMetric T l) {ε : ℝ} (hnd : IsUniformlyNondegenerate T l ε)
    {i j k : V} (htri : IsTriangle T i j k) :
    |Real.cot (triAngle l i j k)| ≤ Real.cot ε :=
  abs_cot_le_cot_of_mem_Icc hnd.1 (by
    linarith [hnd.1, triAngle_sum_eq_pi hl htri, hnd.2 j k i htri.rot, hnd.2 k i j htri.rot'])
    (hnd.2 i j k htri)

/-- Uniform cotangent-weight bound `|w_{ij}| ≤ cot ε` for an `ε`-uniformly nondegenerate PL
metric on an infinite triangulated surface. -/
theorem abs_cotanWeight_le_cot {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {l : V → V → ℝ} (hl : IsPLMetric T l) {ε : ℝ}
    (hnd : IsUniformlyNondegenerate T l ε) {i j : V} (hij : T.oneSkeleton.Adj i j) :
    |cotanWeight T l i j| ≤ Real.cot ε := by
  obtain ⟨k₁, k₂, hne, hopp⟩ := hT.exists_two_opp hij
  rw [cotanWeight_eq_half_add_of_two_opp l hne hopp, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have ht1 := abs_cot_triAngle_le_cot hl hnd ((hopp k₁).mpr (Or.inl rfl)).rot'
  have ht2 := abs_cot_triAngle_le_cot hl hnd ((hopp k₂).mpr (Or.inr rfl)).rot'
  linarith [abs_add_le (Real.cot (triAngle l k₁ i j)) (Real.cot (triAngle l k₂ i j))]

/-- Uniform bounds on `|w_{ij}|`, `|∂K_i/∂u_i|`, and `∑_j |∂K_i/∂u_j| ≤ 2 D cot ε` for an
`ε`-uniformly nondegenerate PL metric (`eq:eukiuj`). -/
theorem euclidCurvatureDeriv_bounds {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (l₀ : V → V → ℝ) {u : V → ℝ}
    (hlu : IsPLMetric T (conformalScale u l₀)) {ε : ℝ}
    (hnd : IsUniformlyNondegenerate T (conformalScale u l₀) ε) :
    let l := conformalScale u l₀
    (∀ i j : V, T.oneSkeleton.Adj i j → |cotanWeight T l i j| ≤ Real.cot ε) ∧
      (∀ i : V, |euclidCurvatureDeriv T l₀ u i i| ≤ (D : ℝ) * Real.cot ε) ∧
      (∀ i : V, |euclidCurvatureDeriv T l₀ u i i| +
        ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, |euclidCurvatureDeriv T l₀ u i j.1| ≤
        2 * (D : ℝ) * Real.cot ε) := by
  intro l
  have hW : ∀ i j : V, T.oneSkeleton.Adj i j → |cotanWeight T l i j| ≤ Real.cot ε :=
    fun i j hij ↦ abs_cotanWeight_le_cot hT hlu hnd hij
  have hcot_nn : 0 ≤ Real.cot ε :=
    (cot_pos_of_pos_lt_pi_div_two hnd.1
      (by linarith [hT.epsilon_le_pi_div_three hlu hnd, Real.pi_pos])).le
  have hdiag (i : V) : |euclidCurvatureDeriv T l₀ u i i| ≤ (D : ℝ) * Real.cot ε := by
    rw [euclidCurvatureDeriv_diag]
    exact hT.abs_finsum_adj_le i (fun k ↦ cotanWeight T l i k) hcot_nn (fun k hik ↦ hW i k hik)
  refine ⟨hW, hdiag, fun i ↦ ?_⟩
  have hsum_adj := hT.abs_finsum_adj_le i (fun j ↦ |euclidCurvatureDeriv T l₀ u i j|) hcot_nn
    fun j hij ↦ by
      rw [abs_abs, euclidCurvatureDeriv_offDiag T l₀ u hij, abs_neg]; exact hW i j hij
  rw [abs_of_nonneg (finsum_nonneg fun _ ↦ abs_nonneg _)] at hsum_adj
  linarith [hdiag i]

/-! ### 6. Smoothness (`ContDiffAt ℝ n`) of Angles and Flow RHS -/

/-- Smoothness (`ContDiffAt ℝ n`) of `triAngle (conformalScale (extend w) l₀) a b c`
on `S → ℝ` when `a, b, c ∈ S` and `{a, b, c}` is admissible at `w₀`. -/
theorem contDiffAt_triAngle_conformalScale (l₀ : V → V → ℝ) {a b c : V} {S : Finset V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) {w₀ : S → ℝ}
    (h1 : 0 < l₀ a b) (h2 : 0 < l₀ a c) (h3 : 0 < l₀ b c)
    (hadm : IsEuclidTriAdmissible (fun _ ↦ 0)
      ![l₀ b c ^ 2 / 2, l₀ a c ^ 2 / 2, l₀ a b ^ 2 / 2]
      ![Function.extend Subtype.val w₀ 0 a,
        Function.extend Subtype.val w₀ 0 b, Function.extend Subtype.val w₀ 0 c])
    {n : ℕ∞ω} :
    ContDiffAt ℝ n (fun w : S → ℝ ↦
      triAngle (conformalScale (Function.extend Subtype.val w 0) l₀) a b c) w₀ := by
  have hext (w : S → ℝ) (v : V) (hv : v ∈ S) : Function.extend Subtype.val w 0 v = w ⟨v, hv⟩ :=
    Subtype.val_injective.extend_apply w 0 ⟨v, hv⟩
  let η : Fin 3 → ℝ := ![l₀ b c ^ 2 / 2, l₀ a c ^ 2 / 2, l₀ a b ^ 2 / 2]
  let proj : (S → ℝ) → (Fin 3 → ℝ) := fun w ↦ ![w ⟨a, ha⟩, w ⟨b, hb⟩, w ⟨c, hc⟩]
  have hproj_cd {k : ℕ∞ω} : ContDiff ℝ k proj :=
    contDiff_pi.mpr fun m ↦ by fin_cases m <;> exact contDiff_apply ℝ (fun _ : S ↦ ℝ) _
  have hadm0 : IsEuclidTriAdmissible (fun _ ↦ 0) η (proj w₀) := by
    rwa [hext w₀ a ha, hext w₀ b hb, hext w₀ c hc] at hadm
  refine (((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).contDiffAt.comp (proj w₀)
      ((contDiffOn_euclidAngle (fun _ ↦ 0) η).contDiffAt
        ((isOpen_euclidTriAdmissible (fun _ ↦ 0) η).mem_nhds hadm0))).comp w₀
    hproj_cd.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(hproj_cd (k := 0)).continuous.continuousAt.preimage_mem_nhds
    ((isOpen_euclidTriAdmissible (fun _ ↦ 0) η).mem_nhds hadm0)] with w hw
  have hwa : IsEuclidTriAdmissible (fun _ ↦ 0) η ![Function.extend Subtype.val w 0 a,
      Function.extend Subtype.val w 0 b, Function.extend Subtype.val w 0 c] := by
    rw [hext w a ha, hext w b hb, hext w c hc]; exact hw
  rw [triAngle_conformalScale_eq_euclidAngle h1.le h2.le h3.le hwa,
    hext w a ha, hext w b hb, hext w c hc]; rfl

/-- Smoothness (`ContDiffAt ℝ n`) of `euclidCurvatureFlowRHS` on `S → ℝ` when `i` and its
$2$-ball belong to `S`. -/
theorem contDiffAt_euclidCurvatureFlowRHS {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {l₀ : V → V → ℝ}
    (hl₀_symm : ∀ a b, l₀ a b = l₀ b a) {i : V} {S : Finset V} (hi : i ∈ S)
    (hS : ∀ j : V, T.oneSkeleton.Adj i j → j ∈ S ∧ ∀ k : V, T.oneSkeleton.Adj j k → k ∈ S)
    {w₀ : S → ℝ}
    (hadm_i : IsStarAdmissible T l₀ i (Function.extend Subtype.val w₀ 0))
    (hadm_j : ∀ j : V, T.oneSkeleton.Adj i j →
      IsStarAdmissible T l₀ j (Function.extend Subtype.val w₀ 0))
    {n : ℕ∞ω} :
    ContDiffAt ℝ n
      (fun w : S → ℝ ↦ euclidCurvatureFlowRHS T l₀ (Function.extend Subtype.val w 0) i) w₀ := by
  classical
  let sc (w : S → ℝ) := conformalScale (Function.extend Subtype.val w 0) l₀
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (hT.adj_finite i).fintype
  let _ : ∀ j : {j : V // T.oneSkeleton.Adj i j}, Fintype {k : V // IsTriangle T i j.1 k} :=
    fun j ↦ (hT.edge_tri_finite i j.1).fintype
  have hKi := contDiffAt_discreteCurvature hl₀_symm (hT.linkCycle i) hi (fun j hj ↦ (hS j hj).1)
    hadm_i (n := n)
  have hKj (j : {j : V // T.oneSkeleton.Adj i j}) := contDiffAt_discreteCurvature hl₀_symm
    (hT.linkCycle j.1) (hS j.1 j.2).1 (hS j.1 j.2).2 (hadm_j j.1 j.2) (n := n)
  have hcot_cd {j k : V} (htri : IsTriangle T i j k) :
      ContDiffAt ℝ n (fun w : S → ℝ ↦ Real.cot (triAngle (sc w) k i j)) w₀ := by
    obtain ⟨h1, h2, h3, hadm_tri⟩ := (isStarAdmissible_iff.mp hadm_i) j k htri
    have hθ := contDiffAt_triAngle_conformalScale l₀ (hS k htri.adj_13).1 hi
      (hS j htri.adj_12).1 (hl₀_symm k i ▸ h2) (hl₀_symm k j ▸ h3) h1
      (isEuclidTriAdmissible_vs_rot' hl₀_symm hadm_tri) (n := n)
    rw [show (fun w : S → ℝ ↦ Real.cot (triAngle (sc w) k i j)) =
        fun w : S → ℝ ↦ Real.cos (triAngle (sc w) k i j) / Real.sin (triAngle (sc w) k i j) from
      funext fun _ ↦ Real.cot_eq_cos_div_sin _]
    exact (Real.contDiff_cos.contDiffAt.comp w₀ hθ).div
      (Real.contDiff_sin.contDiffAt.comp w₀ hθ)
      (sin_triAngle_kij_ne_zero hl₀_symm h1 h2 h3 hadm_tri)
  refine ((contDiffAt_const (c := (1 / 2 : ℝ))).mul (ContDiffAt.sum (s := Finset.univ)
    fun (j : {j : V // T.oneSkeleton.Adj i j}) _ ↦
      (ContDiffAt.sum (s := Finset.univ) fun (k : {k : V // IsTriangle T i j.1 k}) _ ↦
        hcot_cd k.2).mul ((hKj j).sub hKi))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [euclidCurvatureFlowRHS_eq_half_sum_cot (hT.linkCycle i) l₀ _, finsum_eq_sum_of_fintype]
  simp [finsum_eq_sum_of_fintype, sc]

end EuclideanVariationSection

end Papers.arxiv_2610_25745
