module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Diao, "Counterexamples for BFGS-type
   methods under arbitrary strong Wolfe constants", arXiv:2609.09686,
   https://arxiv.org/abs/2609.09686v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09686.CutoffAssembly
public import Papers.arxiv_2609_09686.StripHessian
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# Global Objective Extension and Regularity

Formalization of Equation `\label{eq:fdef}` and Lemma `\label{lem:global}` (Section 4.3, lines
983–1101) of Rui Diao, *Counterexamples for BFGS-type methods under arbitrary strong Wolfe
constants* (`main.tex`, `arXiv:2609.09686`).

## Main declarations

- **Global objective**: `globalObj`, `globalObj_def`, `globalObj_eq_add`,
  `globalObj_eq_limitVal_of_not_mem_closure`.
- **Smoothness and polyline agreement (`\label{lem:global}(i)`)**: `contDiff_globalObj`,
  `globalObj_eq_tubeInterpolant_of_mem_orbitPolyline`,
  `fderiv_globalObj_eq_of_mem_orbitPolyline`, `gradient_globalObj_eq_of_mem_orbitPolyline`,
  `globalObj_eq_vertexQuad_of_mem_innerDisk`, `gradient_globalObj_eq_of_mem_innerDisk`,
  `globalObj_orbitPt`, `gradient_globalObj_orbitPt`, `norm_gradient_globalObj_orbitPt`.
- **Global lower bound (`\label{lem:global}(ii)`)**: `limitVal_sub_le_globalObj`,
  `abs_tubeInterpolant_sub_limitVal_le`.
- **Global Hessian bound and Lipschitz gradient (`\label{lem:global}(iii)`)**: `globalHessConst`,
  `globalHessConst_def`, `globalHessConst_pos`, `norm_fderiv_fderiv_globalObj_le`,
  `norm_hessianOperator_globalObj_le`, `lipschitzWith_gradient_globalObj`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.09686`, Section 4.3):
- `\label{eq:fdef}` (`lines 983–990`): `globalObj`, `globalObj_eq_add`.
- `\label{lem:global}` (`lines 992–1101`): `contDiff_globalObj`,
  `globalObj_eq_tubeInterpolant_of_mem_orbitPolyline`, `gradient_globalObj_eq_of_mem_orbitPolyline`,
  `limitVal_sub_le_globalObj`, `globalHessConst`, `norm_fderiv_fderiv_globalObj_le`,
  `norm_hessianOperator_globalObj_le`, `lipschitzWith_gradient_globalObj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09686

noncomputable section

open scoped ContDiff Topology

/-! ### 1. Global Objective Definition -/

/-- Global objective function `f : ℝ² → ℝ`, blending the tubular
interpolant `F` (`tubeInterpolant`) with the asymptotic value `f_∞` (`limitVal`) via the
smooth tubular cutoff `ζ` (`tubeCutoff`). -/
def globalObj (δ : ℝ) (lam : ℕ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let _ := Classical.propDecidable
  if x ∈ tubeDomain δ then
    tubeCutoff δ x * tubeInterpolant δ lam x + (1 - tubeCutoff δ x) * limitVal δ lam
  else
    limitVal δ lam

/-- Definitional unfolding of `globalObj`. -/
theorem globalObj_def (δ : ℝ) (lam : ℕ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    globalObj δ lam x =
      let _ := Classical.propDecidable
      if x ∈ tubeDomain δ then
        tubeCutoff δ x * tubeInterpolant δ lam x + (1 - tubeCutoff δ x) * limitVal δ lam
      else
        limitVal δ lam := by
  rw [globalObj]

/-- Global affine-blending identity `f(x) = f_∞ + ζ(x) (F(x) - f_∞)` valid everywhere on `ℝ²`. -/
theorem globalObj_eq_add {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (lam : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    globalObj δ lam x =
      limitVal δ lam + tubeCutoff δ x * (tubeInterpolant δ lam x - limitVal δ lam) := by
  rw [globalObj_def]
  split_ifs with hx
  · ring
  · have hcut : tubeCutoff δ x = 0 :=
      tubeCutoff_eq_zero_of_not_mem hδ0 hδ20 hx
    rw [hcut, zero_mul, add_zero]

/-- On the open exterior `ℝ² \ closure U`, `globalObj δ lam` is identically `limitVal δ lam`. -/
theorem globalObj_eq_limitVal_of_not_mem_closure {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure (tubeDomain δ)) :
    globalObj δ lam x = limitVal δ lam := by
  rw [globalObj_eq_add hδ0 hδ20,
    tubeCutoff_eq_zero_of_not_mem hδ0 hδ20 (fun hU ↦ hx (subset_closure hU)), zero_mul, add_zero]

/-! ### 2. Smoothness Across Interior, Exterior, and Tube Frontier (`\label{lem:global}(i)`) -/

private lemma exists_smooth_local_model {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ (G : EuclideanSpace ℝ (Fin 2) → ℝ) (V : Set (EuclideanSpace ℝ (Fin 2))),
      ContDiff ℝ ∞ G ∧ IsOpen V ∧ p ∈ V ∧
        ∀ x ∈ V, globalObj δ lam x = limitVal δ lam + tubeCutoff δ x * (G x - limitVal δ lam) := by
  have hopenB : ∀ k, IsOpen (vertexDisk δ k) := fun k ↦ by
    rw [vertexDisk_def]; exact Metric.isOpen_ball
  by_cases hpU : p ∈ tubeDomain δ
  · have hpU' := hpU
    rw [tubeDomain_eq_open_cover hδ0] at hpU'
    rcases hpU' with hpB | hpS
    · rcases Set.mem_iUnion₂.mp hpB with ⟨k, hk, hpk⟩
      refine ⟨vertexQuad δ lam k, vertexDisk δ k, contDiff_vertexQuad δ lam k,
        hopenB k, hpk, fun x hx ↦ ?_⟩
      rw [globalObj_eq_add hδ0 hδ20, tubeInterpolant_eq_vertexQuad hδ20 lam hk hx]
    · rcases Set.mem_iUnion.mp hpS with ⟨k, hpk⟩
      refine ⟨stripExt δ lam k, openSegStrip δ k, contDiff_stripExt δ lam k,
        isOpen_openSegStrip δ k, hpk, fun x hx ↦ ?_⟩
      rw [globalObj_eq_add hδ0 hδ20,
        tubeInterpolant_eq_stripExt hδ0 hδ20 lam k (openSegStrip_subset_segStrip δ k hx)]
  · by_cases hpcl : p ∈ closure (tubeDomain δ)
    · obtain ⟨r, hr, hS_ball, hB_ball⟩ := exists_ball_meets_only_containing_closures hδ20 p
      by_cases hcorner : ∃ k ≥ 1, p ∈ closure (segStrip δ (k - 1)) ∩ closure (segStrip δ k)
      · rcases hcorner with ⟨k, hk, hp_corner⟩
        have hwedge_p :=
          closure_segStrip_inter_succ_not_mem_tubeDomain_subset_wedge hδ0 hδ20 hk hp_corner hpU
        let W : Set (EuclideanSpace ℝ (Fin 2)) :=
          {x | 1 - δ < fermiTau (k - 1) x ∧ fermiTau k x < δ}
        have hW_open : IsOpen W :=
          (isOpen_lt continuous_const (continuous_fermiTau (k - 1))).inter
            (isOpen_lt (continuous_fermiTau k) continuous_const)
        refine ⟨vertexQuad δ lam k, Metric.ball p r ∩ W, contDiff_vertexQuad δ lam k,
          Metric.isOpen_ball.inter hW_open, ⟨Metric.mem_ball_self hr, hwedge_p⟩, fun x hx ↦ ?_⟩
        rw [globalObj_eq_add hδ0 hδ20]
        by_cases hxU : x ∈ tubeDomain δ
        · congr 3
          rw [tubeDomain_def] at hxU
          rcases hxU with hxB | hxS
          · rcases Set.mem_iUnion₂.mp hxB with ⟨m, hm, hxm⟩
            have hpm : p ∈ closure (vertexDisk δ m) :=
              hB_ball m hm ⟨x, hx.1, subset_closure hxm⟩
            have hnot : ¬ (k ≠ m - 1 ∧ k ≠ m) := fun ⟨h1, h2⟩ ↦
              Set.disjoint_left.mp (disjoint_closure_vertexDisk_segStrip hδ20 hm h1 h2)
                hpm hp_corner.2
            have hnot_pred : ¬ (k - 1 ≠ m - 1 ∧ k - 1 ≠ m) := fun ⟨h1, h2⟩ ↦
              Set.disjoint_left.mp (disjoint_closure_vertexDisk_segStrip hδ20 hm h1 h2)
                hpm hp_corner.1
            have hmk : m = k := by omega
            subst m
            exact tubeInterpolant_eq_vertexQuad hδ20 lam hm hxm
          · rcases Set.mem_iUnion.mp hxS with ⟨j, hxj⟩
            have hpj : p ∈ closure (segStrip δ j) :=
              hS_ball j ⟨x, hx.1, subset_closure hxj⟩
            have hgap1 : Int.natAbs ((j : ℤ) - (k - 1)) ≤ 1 := by
              by_contra h2
              exact Set.disjoint_left.mp (disjoint_closure_segStrip hδ20 (by omega))
                hpj hp_corner.1
            have hgap2 : Int.natAbs ((j : ℤ) - k) ≤ 1 := by
              by_contra h2
              exact Set.disjoint_left.mp (disjoint_closure_segStrip hδ20 (by omega))
                hpj hp_corner.2
            have hjk : j = k - 1 ∨ j = k := by omega
            rcases hjk with hj | hj
            · subst j
              rw [tubeInterpolant_eq_stripExt hδ0 hδ20 lam (k - 1) hxj,
                stripExt_eq_vertexQuad_right hδ0 hδ20 lam (k - 1) hx.2.1.le,
                Nat.sub_add_cancel hk]
            · subst j
              rw [tubeInterpolant_eq_stripExt hδ0 hδ20 lam k hxj,
                stripExt_eq_vertexQuad_left hδ0 hδ20 lam k hx.2.2.le]
        · have hcut : tubeCutoff δ x = 0 := tubeCutoff_eq_zero_of_not_mem hδ0 hδ20 hxU
          rw [hcut, zero_mul, zero_mul]
      · by_cases hstrip : ∃ j : ℕ, p ∈ closure (segStrip δ j)
        · rcases hstrip with ⟨j, hpj⟩
          refine ⟨stripExt δ lam j, Metric.ball p r, contDiff_stripExt δ lam j,
            Metric.isOpen_ball, Metric.mem_ball_self hr, fun x hx ↦ ?_⟩
          rw [globalObj_eq_add hδ0 hδ20]
          by_cases hxU : x ∈ tubeDomain δ
          · congr 3
            rw [tubeDomain_def] at hxU
            rcases hxU with hxB | hxS
            · rcases Set.mem_iUnion₂.mp hxB with ⟨m, hm, hxm⟩
              have hpm : p ∈ closure (vertexDisk δ m) :=
                hB_ball m hm ⟨x, hx, subset_closure hxm⟩
              have hnot : ¬ (j ≠ m - 1 ∧ j ≠ m) := fun ⟨h1, h2⟩ ↦
                Set.disjoint_left.mp (disjoint_closure_vertexDisk_segStrip hδ20 hm h1 h2)
                  hpm hpj
              have hwedge := vertexDisk_subset_corner_wedge hm hxm
              rw [tubeInterpolant_eq_vertexQuad hδ20 lam hm hxm]
              by_cases hjm : j = m
              · subst j
                exact (stripExt_eq_vertexQuad_left hδ0 hδ20 lam m hwedge.2.le).symm
              · have hjpred : j = m - 1 := by tauto
                subst j
                have hsr :=
                  (stripExt_eq_vertexQuad_right hδ0 hδ20 lam (m - 1) hwedge.1.le).symm
                rwa [Nat.sub_add_cancel hm] at hsr
            · rcases Set.mem_iUnion.mp hxS with ⟨i, hxi⟩
              have hpi : p ∈ closure (segStrip δ i) :=
                hS_ball i ⟨x, hx, subset_closure hxi⟩
              have hgap : Int.natAbs ((i : ℤ) - j) ≤ 1 := by
                by_contra h2
                exact Set.disjoint_left.mp (disjoint_closure_segStrip hδ20 (by omega))
                  hpi hpj
              have hij : i = j := by
                by_contra hne
                have hcases : i + 1 = j ∨ j + 1 = i := by omega
                rcases hcases with rfl | rfl
                · exact hcorner ⟨i + 1, Nat.succ_pos i, ⟨hpi, hpj⟩⟩
                · exact hcorner ⟨j + 1, Nat.succ_pos j, ⟨hpj, hpi⟩⟩
              subst i
              exact tubeInterpolant_eq_stripExt hδ0 hδ20 lam j hxi
          · have hcut : tubeCutoff δ x = 0 := tubeCutoff_eq_zero_of_not_mem hδ0 hδ20 hxU
            rw [hcut, zero_mul, zero_mul]
        · have hdisk : ∃ k ≥ 1, p ∈ closure (vertexDisk δ k) := by
            by_contra hnodisk
            obtain ⟨y, hyU, hy_dist⟩ := Metric.mem_closure_iff.mp hpcl r hr
            have hy_ball : y ∈ Metric.ball p r :=
              Metric.mem_ball_comm.mp (Metric.mem_ball.mpr hy_dist)
            rw [tubeDomain_def] at hyU
            rcases hyU with hyB | hyS
            · rcases Set.mem_iUnion₂.mp hyB with ⟨k, hk, hyk⟩
              exact hnodisk ⟨k, hk, hB_ball k hk ⟨y, hy_ball, subset_closure hyk⟩⟩
            · rcases Set.mem_iUnion.mp hyS with ⟨j, hyj⟩
              exact hstrip ⟨j, hS_ball j ⟨y, hy_ball, subset_closure hyj⟩⟩
          rcases hdisk with ⟨k, hk, hpk⟩
          refine ⟨vertexQuad δ lam k, Metric.ball p r, contDiff_vertexQuad δ lam k,
            Metric.isOpen_ball, Metric.mem_ball_self hr, fun x hx ↦ ?_⟩
          rw [globalObj_eq_add hδ0 hδ20]
          by_cases hxU : x ∈ tubeDomain δ
          · congr 3
            rw [tubeDomain_def] at hxU
            rcases hxU with hxB | hxS
            · rcases Set.mem_iUnion₂.mp hxB with ⟨m, hm, hxm⟩
              have hpm : p ∈ closure (vertexDisk δ m) :=
                hB_ball m hm ⟨x, hx, subset_closure hxm⟩
              have hmk : m = k := by
                by_contra hne
                exact Set.disjoint_left.mp (disjoint_closure_vertexDisk hδ20 hne) hpm hpk
              subst m
              exact tubeInterpolant_eq_vertexQuad hδ20 lam hm hxm
            · rcases Set.mem_iUnion.mp hxS with ⟨j, hxj⟩
              exact absurd ⟨j, hS_ball j ⟨x, hx, subset_closure hxj⟩⟩ hstrip
          · have hcut : tubeCutoff δ x = 0 := tubeCutoff_eq_zero_of_not_mem hδ0 hδ20 hxU
            rw [hcut, zero_mul, zero_mul]
    · refine ⟨fun _ ↦ limitVal δ lam, (closure (tubeDomain δ))ᶜ, contDiff_const,
        isClosed_closure.isOpen_compl, hpcl, fun x hx ↦ ?_⟩
      rw [globalObj_eq_limitVal_of_not_mem_closure hδ0 hδ20 lam hx, sub_self, mul_zero, add_zero]

/-- Global smoothness `f ∈ C^∞(ℝ²)` (`\label{lem:global}(i)`). -/
theorem contDiff_globalObj {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (lam : ℕ → ℝ)
    {n : ℕ∞} : ContDiff ℝ n (globalObj δ lam) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  obtain ⟨G, V, hG, hV, hpV, hEq⟩ := exists_smooth_local_model hδ0 hδ20 lam p
  have hG_n : ContDiff ℝ n G := hG.of_le (WithTop.coe_le_coe.mpr le_top)
  have hmodel : ContDiff ℝ n
      (fun x ↦ limitVal δ lam + tubeCutoff δ x * (G x - limitVal δ lam)) :=
    contDiff_const.add ((contDiff_tubeCutoff hδ0 hδ20).mul (hG_n.sub contDiff_const))
  exact hmodel.contDiffAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (hV.mem_nhds hpV) fun x hx ↦ hEq x hx)

/-! ### 3. Agreement Along the Polyline and Inner Vertex Disks -/

/-- Along the orbit polyline `P`, `globalObj δ lam x = tubeInterpolant δ lam x`. -/
theorem globalObj_eq_tubeInterpolant_of_mem_orbitPolyline {δ : ℝ} (hδ0 : 0 < δ)
    (hδ20 : δ ≤ 1 / 20) (lam : ℕ → ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ orbitPolyline) :
    globalObj δ lam x = tubeInterpolant δ lam x := by
  rw [globalObj_eq_add hδ0 hδ20, tubeCutoff_eq_one_of_mem_orbitPolyline hδ0 hδ20 hx,
    one_mul, add_sub_cancel]

/-- Along the orbit polyline `P`,
`fderiv ℝ (globalObj δ lam) x = fderiv ℝ (tubeInterpolant δ lam) x` (`\label{lem:global}(i)`). -/
theorem fderiv_globalObj_eq_of_mem_orbitPolyline {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ orbitPolyline) :
    fderiv ℝ (globalObj δ lam) x = fderiv ℝ (tubeInterpolant δ lam) x := by
  have hxU : x ∈ tubeDomain δ := orbitPolyline_subset_tubeDomain hδ0 hx
  have hF_diff : DifferentiableAt ℝ (tubeInterpolant δ lam) x :=
    ((contDiffOn_tubeInterpolant hδ0 hδ20 lam (n := (1 : ℕ∞))).contDiffAt
      ((isOpen_tubeDomain δ).mem_nhds hxU)).differentiableAt one_ne_zero
  have hcut_diff : DifferentiableAt ℝ (tubeCutoff δ) x :=
    (contDiff_tubeCutoff hδ0 hδ20 (n := (1 : ℕ∞))).differentiable one_ne_zero x
  have hmul : HasFDerivAt
      (fun y ↦ tubeCutoff δ y * (tubeInterpolant δ lam y - limitVal δ lam))
      (tubeCutoff δ x • fderiv ℝ (fun y ↦ tubeInterpolant δ lam y - limitVal δ lam) x +
        (tubeInterpolant δ lam x - limitVal δ lam) • fderiv ℝ (tubeCutoff δ) x) x :=
    hcut_diff.hasFDerivAt.fun_mul (hF_diff.sub_const (limitVal δ lam)).hasFDerivAt
  have htot : HasFDerivAt (globalObj δ lam)
      (0 + (tubeCutoff δ x • fderiv ℝ (fun y ↦ tubeInterpolant δ lam y - limitVal δ lam) x +
        (tubeInterpolant δ lam x - limitVal δ lam) • fderiv ℝ (tubeCutoff δ) x)) x := by
    have heq : globalObj δ lam =
        fun y ↦ limitVal δ lam + tubeCutoff δ y * (tubeInterpolant δ lam y - limitVal δ lam) :=
      funext fun y ↦ globalObj_eq_add hδ0 hδ20 lam y
    rw [heq]
    exact (hasFDerivAt_const (limitVal δ lam) x).add hmul
  rw [htot.fderiv, tubeCutoff_eq_one_of_mem_orbitPolyline hδ0 hδ20 hx,
    fderiv_tubeCutoff_eq_zero_of_mem_orbitPolyline hδ0 hδ20 hx, fderiv_sub_const]
  simp

/-- Along the orbit polyline `P`,
`gradient (globalObj δ lam) x = gradient (tubeInterpolant δ lam) x` (`\label{lem:global}(i)`). -/
theorem gradient_globalObj_eq_of_mem_orbitPolyline {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ orbitPolyline) :
    gradient (globalObj δ lam) x = gradient (tubeInterpolant δ lam) x := by
  simp only [gradient, fderiv_globalObj_eq_of_mem_orbitPolyline hδ0 hδ20 lam hx]

/-- On each inner vertex disk `B(x_k, r_∘)` (`k ≥ 1`), `globalObj δ lam = vertexQuad δ lam k`. -/
theorem globalObj_eq_vertexQuad_of_mem_innerDisk {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (orbitPt k) (innerRadius δ)) :
    globalObj δ lam x = vertexQuad δ lam k x := by
  have hxB : x ∈ vertexDisk δ k := by
    rw [vertexDisk_def]
    exact Metric.ball_subset_ball (innerRadius_lt hδ0).le hx
  rw [globalObj_eq_add hδ0 hδ20, tubeCutoff_eq_one_of_mem_innerDisk hδ0 hδ20 hk hx,
    one_mul, add_sub_cancel, tubeInterpolant_eq_vertexQuad hδ20 lam hk hxB]

/-- On each inner vertex disk `B(x_k, r_∘)` (`k ≥ 1`),
`gradient (globalObj δ lam) x = orbitGrad k + vertexCurv k • (x - orbitPt k)`. -/
theorem gradient_globalObj_eq_of_mem_innerDisk {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (orbitPt k) (innerRadius δ)) :
    gradient (globalObj δ lam) x = orbitGrad k + vertexCurv k • (x - orbitPt k) := by
  have hev : globalObj δ lam =ᶠ[𝓝 x] vertexQuad δ lam k :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy ↦
      globalObj_eq_vertexQuad_of_mem_innerDisk hδ0 hδ20 lam hk hy
  have hfd : fderiv ℝ (globalObj δ lam) x = fderiv ℝ (vertexQuad δ lam k) x := hev.fderiv_eq
  calc
    gradient (globalObj δ lam) x
        = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
            (fderiv ℝ (globalObj δ lam) x) := rfl
    _ = gradient (vertexQuad δ lam k) x := by rw [hfd]; rfl
    _ = orbitGrad k + vertexCurv k • (x - orbitPt k) :=
        gradient_vertexQuad_eq δ lam k x

/-- At every orbit vertex `x_k` (`k ≥ 0`), `globalObj δ lam (orbitPt k) = vertexVal δ lam k`. -/
theorem globalObj_orbitPt {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (lam : ℕ → ℝ) (k : ℕ) :
    globalObj δ lam (orbitPt k) = vertexVal δ lam k := by
  cases k with
  | zero =>
    have hpoly : orbitPt 0 ∈ orbitPolyline := by
      rw [orbitPolyline_def]
      exact Set.mem_iUnion.mpr ⟨0, orbitPt_mem_orbitSegment 0⟩
    have hstrip : orbitPt 0 ∈ segStrip δ 0 := by
      rw [mem_segStrip_zero_iff, fermiTau_orbitPt, fermiN_orbitPt, abs_zero]
      exact ⟨⟨by linarith, zero_le_one⟩, hδ0⟩
    rw [globalObj_eq_tubeInterpolant_of_mem_orbitPolyline hδ0 hδ20 lam hpoly,
      tubeInterpolant_eq_stripExt hδ0 hδ20 lam 0 hstrip, stripExt_def,
      fermiTau_orbitPt, fermiN_orbitPt, stripTemplate_def, axialProfile_zero]
    ring
  | succ m =>
    have hm : 1 ≤ m + 1 := Nat.succ_pos m
    rw [globalObj_eq_vertexQuad_of_mem_innerDisk hδ0 hδ20 lam hm
      (Metric.mem_ball_self (innerRadius_pos hδ0)), vertexQuad_def, sub_self,
      inner_zero_right, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, add_zero]

/-- At every orbit vertex `x_k` (`k ≥ 0`),
`gradient (globalObj δ lam) (orbitPt k) = orbitGrad k`. -/
theorem gradient_globalObj_orbitPt {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (lam : ℕ → ℝ)
    (k : ℕ) :
    gradient (globalObj δ lam) (orbitPt k) = orbitGrad k := by
  cases k with
  | zero =>
    have hpoly : orbitPt 0 ∈ orbitPolyline := by
      rw [orbitPolyline_def]
      exact Set.mem_iUnion.mpr ⟨0, orbitPt_mem_orbitSegment 0⟩
    have hev_F : tubeInterpolant δ lam =ᶠ[𝓝 (orbitPt 0)] stripExt δ lam 0 :=
      Filter.eventually_of_mem ((isOpen_openSegStrip δ 0).mem_nhds (by
        rw [mem_openSegStrip_zero_iff, fermiTau_orbitPt, fermiN_orbitPt, abs_zero]
        exact ⟨⟨by linarith, zero_lt_one⟩, hδ0⟩)) fun y hy ↦
          tubeInterpolant_eq_stripExt hδ0 hδ20 lam 0
            (openSegStrip_subset_segStrip δ 0 hy)
    have hev_S : stripExt δ lam 0 =ᶠ[𝓝 (orbitPt 0)] fun y ↦ -fermiTau 0 y := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | fermiTau 0 y < δ} :=
        isOpen_lt (continuous_fermiTau 0) continuous_const
      have hmem : orbitPt 0 ∈ {y : EuclideanSpace ℝ (Fin 2) | fermiTau 0 y < δ} := by
        change fermiTau 0 (orbitPt 0) < δ
        rw [fermiTau_orbitPt]
        exact hδ0
      filter_upwards [hopen.mem_nhds hmem] with y hy
      exact stripExt_zero_eq_neg_fermiTau hδ0 hδ20 lam hy.le
    rw [gradient_globalObj_eq_of_mem_orbitPolyline hδ0 hδ20 lam hpoly]
    simp only [gradient, hev_F.fderiv_eq, hev_S.fderiv_eq, fderiv_fun_neg,
      (hasGradientAt_fermiTau 0 (orbitPt 0)).hasFDerivAt.fderiv, map_neg,
      LinearIsometryEquiv.symm_apply_apply, orbitGrad_zero_eq_neg_stepDir]
  | succ m =>
    have hm : 1 ≤ m + 1 := Nat.succ_pos m
    rw [gradient_globalObj_eq_of_mem_innerDisk hδ0 hδ20 lam hm
      (Metric.mem_ball_self (innerRadius_pos hδ0)), sub_self, smul_zero, add_zero]

/-- At every orbit vertex `x_k` (`k ≥ 0`), `‖gradient (globalObj δ lam) (orbitPt k)‖ = 1`. -/
theorem norm_gradient_globalObj_orbitPt {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (lam : ℕ → ℝ)
    (k : ℕ) :
    ‖gradient (globalObj δ lam) (orbitPt k)‖ = 1 := by
  rw [gradient_globalObj_orbitPt hδ0 hδ20 lam k, norm_orbitGrad]

/-! ### 4. Global Lower Bound (`\label{lem:global}(ii)`) -/

/-- Global lower bound `f_∞ - 2 δ ≤ f(x)` for all `x ∈ ℝ²` (`\label{lem:global}(ii)`). -/
theorem limitVal_sub_le_globalObj {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (lam : ℕ → ℝ)
    (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    limitVal δ lam - 2 * δ ≤ globalObj δ lam x := by
  rw [globalObj_def]
  split_ifs with hx
  · have hF := tubeInterpolant_ge_limitVal_sub hδ0 hδ20 lam hlam hx
    have h0 := tubeCutoff_nonneg δ x
    have h1 := tubeCutoff_le_one δ x
    nlinarith
  · linarith

/-- Uniform amplitude bound `|F(x) - f_∞| ≤ π + 2 δ` on `tubeDomain δ`. -/
theorem abs_tubeInterpolant_sub_limitVal_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ tubeDomain δ) :
    |tubeInterpolant δ lam x - limitVal δ lam| ≤ Real.pi + 2 * δ := by
  have hlo := tubeInterpolant_ge_limitVal_sub hδ0 hδ20 lam hlam hx
  have hhi := tubeInterpolant_le_two_mul_delta hδ0 hδ20 lam hlam hx
  have hlim_lo := limitVal_ge_neg_pi hδ0 hδ20 lam hlam
  have hlim_hi : limitVal δ lam ≤ 0 := by
    have h0 := limitVal_le_vertexVal hδ0 hδ20 lam hlam 0
    rwa [vertexVal_zero] at h0
  rw [abs_le]
  constructor <;> linarith

/-! ### 5. Global Hessian Bound and Lipschitz Gradient (`\label{lem:global}(iii)`) -/

/-- Universal dimensionless constant `K > 0` in the global Hessian bound `‖∇²f‖ ≤ K / δ²`
(`\label{lem:global}(iii)`). -/
def globalHessConst : ℝ :=
  stripHessConst * (1 / 20 : ℝ) +
    2 * ((25 / 2 : ℝ) * smoothSwitchDerivBound 1 ^ 2) *
      (3 + 2 * smoothSwitchDerivBound 1) * (1 / 20 : ℝ) +
    (Real.pi + 1 / 10 : ℝ) *
      ((625 / 4 : ℝ) * smoothSwitchDerivBound 2 * smoothSwitchDerivBound 1 ^ 2 +
        (125 / 4 : ℝ) * smoothSwitchDerivBound 1 * smoothSwitchDerivBound 2 +
        (25 / 3 : ℝ) * smoothSwitchDerivBound 1 ^ 2 +
        25 * smoothSwitchDerivBound 1 ^ 3) + 1

/-- Definitional unfolding of `globalHessConst`. -/
theorem globalHessConst_def :
    globalHessConst =
      stripHessConst * (1 / 20 : ℝ) +
        2 * ((25 / 2 : ℝ) * smoothSwitchDerivBound 1 ^ 2) *
          (3 + 2 * smoothSwitchDerivBound 1) * (1 / 20 : ℝ) +
        (Real.pi + 1 / 10 : ℝ) *
          ((625 / 4 : ℝ) * smoothSwitchDerivBound 2 * smoothSwitchDerivBound 1 ^ 2 +
            (125 / 4 : ℝ) * smoothSwitchDerivBound 1 * smoothSwitchDerivBound 2 +
            (25 / 3 : ℝ) * smoothSwitchDerivBound 1 ^ 2 +
            25 * smoothSwitchDerivBound 1 ^ 3) + 1 := by
  rw [globalHessConst]

/-- Strict positivity `0 < globalHessConst`. -/
theorem globalHessConst_pos : 0 < globalHessConst := by
  have hC1 : 0 ≤ smoothSwitchDerivBound 1 := smoothSwitchDerivBound_nonneg 1
  have hC2 : 0 ≤ smoothSwitchDerivBound 2 := smoothSwitchDerivBound_nonneg 2
  have hS : 0 < stripHessConst := stripHessConst_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [globalHessConst_def]
  positivity

private lemma norm_fderiv_fderiv_globalObj_le_on_tubeDomain {δ : ℝ} (hδ0 : 0 < δ)
    (hδ20 : δ ≤ 1 / 20) (lam : ℕ → ℝ) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ tubeDomain δ) :
    ‖fderiv ℝ (fderiv ℝ (globalObj δ lam)) x‖ ≤ globalHessConst / δ ^ 2 := by
  have hC1 : 0 ≤ smoothSwitchDerivBound 1 := smoothSwitchDerivBound_nonneg 1
  have hC2 : 0 ≤ smoothSwitchDerivBound 2 := smoothSwitchDerivBound_nonneg 2
  have hS : 0 < stripHessConst := stripHessConst_pos
  have hcut_cd : ContDiffAt ℝ (2 : ℕ∞) (tubeCutoff δ) x :=
    (contDiff_tubeCutoff hδ0 hδ20).contDiffAt
  have hF_cd : ContDiffAt ℝ (2 : ℕ∞) (fun y ↦ tubeInterpolant δ lam y - limitVal δ lam) x :=
    ((contDiffOn_tubeInterpolant hδ0 hδ20 lam).contDiffAt
      ((isOpen_tubeDomain δ).mem_nhds hx)).sub contDiffAt_const
  have heq : globalObj δ lam =
      fun y ↦ limitVal δ lam + tubeCutoff δ y * (tubeInterpolant δ lam y - limitVal δ lam) :=
    funext fun y ↦ globalObj_eq_add hδ0 hδ20 lam y
  have hfd_add : fderiv ℝ (fderiv ℝ (globalObj δ lam)) x =
      fderiv ℝ (fderiv ℝ
        (fun y ↦ tubeCutoff δ y * (tubeInterpolant δ lam y - limitVal δ lam))) x := by
    rw [heq]
    have h1 : fderiv ℝ
        (fun y ↦ limitVal δ lam + tubeCutoff δ y * (tubeInterpolant δ lam y - limitVal δ lam)) =
        fderiv ℝ (fun y ↦ tubeCutoff δ y * (tubeInterpolant δ lam y - limitVal δ lam)) := by
      funext y
      exact fderiv_const_add (limitVal δ lam)
    rw [h1]
  rw [hfd_add]
  have hprod := norm_fderiv_fderiv_mul_le hcut_cd hF_cd
  have hF_fd1 : fderiv ℝ (fun y ↦ tubeInterpolant δ lam y - limitVal δ lam) x =
      fderiv ℝ (tubeInterpolant δ lam) x := fderiv_sub_const (limitVal δ lam)
  have hF_fd2 : fderiv ℝ (fderiv ℝ (fun y ↦ tubeInterpolant δ lam y - limitVal δ lam)) x =
      fderiv ℝ (fderiv ℝ (tubeInterpolant δ lam)) x := by
    have h1 : fderiv ℝ (fun y ↦ tubeInterpolant δ lam y - limitVal δ lam) =
        fderiv ℝ (tubeInterpolant δ lam) := by
      funext y; exact fderiv_sub_const (limitVal δ lam)
    rw [h1]
  rw [hF_fd1, hF_fd2] at hprod
  have hinv_le : (1 : ℝ) / δ ≤ (1 / 20 : ℝ) / δ ^ 2 := by
    rw [div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]
    nlinarith [sq_nonneg δ]
  have ht1 : |tubeCutoff δ x| * ‖fderiv ℝ (fderiv ℝ (tubeInterpolant δ lam)) x‖ ≤
      stripHessConst * (1 / 20 : ℝ) / δ ^ 2 := by
    rw [abs_of_nonneg (tubeCutoff_nonneg δ x)]
    have hb := mul_le_mul (tubeCutoff_le_one δ x)
      (norm_fderiv_fderiv_tubeInterpolant_le hδ0 hδ20 lam hlam hx)
      (norm_nonneg _) zero_le_one
    rw [one_mul] at hb
    calc
      tubeCutoff δ x * ‖fderiv ℝ (fderiv ℝ (tubeInterpolant δ lam)) x‖
          ≤ stripHessConst / δ := hb
      _ = stripHessConst * ((1 : ℝ) / δ) := by ring
      _ ≤ stripHessConst * ((1 / 20 : ℝ) / δ ^ 2) :=
          mul_le_mul_of_nonneg_left hinv_le hS.le
      _ = stripHessConst * (1 / 20 : ℝ) / δ ^ 2 := by ring
  let Gζ := (25 / 2 : ℝ) * smoothSwitchDerivBound 1 ^ 2
  let GF := 3 + 2 * smoothSwitchDerivBound 1
  have ht2 : 2 * ‖fderiv ℝ (tubeCutoff δ) x‖ * ‖fderiv ℝ (tubeInterpolant δ lam) x‖ ≤
      2 * Gζ * GF * (1 / 20 : ℝ) / δ ^ 2 := by
    have hb1 : 2 * ‖fderiv ℝ (tubeCutoff δ) x‖ ≤ 2 * (Gζ / δ) :=
      mul_le_mul_of_nonneg_left (norm_fderiv_tubeCutoff_le hδ0 hδ20 x) (by norm_num)
    have hb2 := mul_le_mul hb1 (norm_fderiv_tubeInterpolant_le hδ0 hδ20 lam hlam hx)
      (norm_nonneg _) (by positivity)
    calc
      2 * ‖fderiv ℝ (tubeCutoff δ) x‖ * ‖fderiv ℝ (tubeInterpolant δ lam) x‖
          ≤ 2 * (Gζ / δ) * GF := hb2
      _ = (2 * Gζ * GF) * ((1 : ℝ) / δ) := by ring
      _ ≤ (2 * Gζ * GF) * ((1 / 20 : ℝ) / δ ^ 2) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = 2 * Gζ * GF * (1 / 20 : ℝ) / δ ^ 2 := by ring
  let Hζ := (625 / 4 : ℝ) * smoothSwitchDerivBound 2 * smoothSwitchDerivBound 1 ^ 2 +
    (125 / 4 : ℝ) * smoothSwitchDerivBound 1 * smoothSwitchDerivBound 2 +
    (25 / 3 : ℝ) * smoothSwitchDerivBound 1 ^ 2 +
    25 * smoothSwitchDerivBound 1 ^ 3
  have ht3 : |tubeInterpolant δ lam x - limitVal δ lam| *
      ‖fderiv ℝ (fderiv ℝ (tubeCutoff δ)) x‖ ≤
      (Real.pi + 1 / 10 : ℝ) * Hζ / δ ^ 2 := by
    have hamp : |tubeInterpolant δ lam x - limitVal δ lam| ≤ Real.pi + 1 / 10 :=
      (abs_tubeInterpolant_sub_limitVal_le hδ0 hδ20 lam hlam hx).trans (by linarith)
    have hb := mul_le_mul hamp (norm_fderiv_fderiv_tubeCutoff_le hδ0 hδ20 x)
      (norm_nonneg _) (by linarith [Real.pi_pos])
    refine hb.trans_eq ?_
    ring
  refine hprod.trans ?_
  rw [globalHessConst_def]
  have hsum := add_le_add (add_le_add ht1 ht2) ht3
  refine hsum.trans ?_
  dsimp only [Gζ, GF, Hζ]
  field_simp [hδ0.ne']
  linarith

/-- Global second-derivative norm bound `‖fderiv ℝ (fderiv ℝ (globalObj δ lam)) x‖ ≤ K / δ²`
for every `x ∈ ℝ²` (`\label{lem:global}(iii)`). -/
theorem norm_fderiv_fderiv_globalObj_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (fderiv ℝ (globalObj δ lam)) x‖ ≤ globalHessConst / δ ^ 2 := by
  by_cases hxcl : x ∈ closure (tubeDomain δ)
  · have hcd2 : ContDiff ℝ (2 : ℕ∞) (globalObj δ lam) := contDiff_globalObj hδ0 hδ20 lam
    have hcont : Continuous
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖fderiv ℝ (fderiv ℝ (globalObj δ lam)) y‖) :=
      ((hcd2.fderiv_right (m := (1 : ℕ∞)) le_rfl).continuous_fderiv
        (by norm_num : ((1 : ℕ∞) : WithTop ℕ∞) ≠ 0)).norm
    have hclosed : IsClosed
        {y : EuclideanSpace ℝ (Fin 2) |
          ‖fderiv ℝ (fderiv ℝ (globalObj δ lam)) y‖ ≤ globalHessConst / δ ^ 2} :=
      isClosed_le hcont continuous_const
    exact closure_minimal
      (fun y hy ↦ norm_fderiv_fderiv_globalObj_le_on_tubeDomain hδ0 hδ20 lam hlam hy)
      hclosed hxcl
  · have hev : fderiv ℝ (globalObj δ lam) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxcl] with y hy
      have hev_y : globalObj δ lam =ᶠ[𝓝 y] fun _ ↦ limitVal δ lam :=
        Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hy) fun z hz ↦
          globalObj_eq_limitVal_of_not_mem_closure hδ0 hδ20 lam hz
      rw [hev_y.fderiv_eq, fderiv_const_apply]
    rw [hev.fderiv_eq, fderiv_const_apply (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
      norm_zero (E := EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)]
    exact div_nonneg globalHessConst_pos.le (sq_nonneg δ)

/-- Global TauCeti Hessian operator bound `‖TauCeti.hessianOperator (globalObj δ lam) x‖ ≤ K / δ²`
for every `x ∈ ℝ²` (`\label{lem:global}(iii)`). -/
theorem norm_hessianOperator_globalObj_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖TauCeti.hessianOperator (globalObj δ lam) x‖ ≤ globalHessConst / δ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg globalHessConst_pos.le (sq_nonneg δ)) fun v ↦ ?_
  by_cases hv : TauCeti.hessianOperator (globalObj δ lam) x v = 0
  · rw [hv, norm_zero]
    exact mul_nonneg (div_nonneg globalHessConst_pos.le (sq_nonneg δ)) (norm_nonneg v)
  · have hpos : 0 < ‖TauCeti.hessianOperator (globalObj δ lam) x v‖ := norm_pos_iff.mpr hv
    have hbd := norm_fderiv_fderiv_globalObj_le hδ0 hδ20 lam hlam x
    have hsq : ‖TauCeti.hessianOperator (globalObj δ lam) x v‖ ^ 2 ≤
        globalHessConst / δ ^ 2 * ‖v‖ * ‖TauCeti.hessianOperator (globalObj δ lam) x v‖ := by
      rw [← real_inner_self_eq_norm_sq, TauCeti.inner_hessianOperator_left]
      have hop := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ (globalObj δ lam)) x) v
        (TauCeti.hessianOperator (globalObj δ lam) x v)
      rw [Real.norm_eq_abs] at hop
      exact (le_abs_self _).trans (hop.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbd (norm_nonneg v))
          (norm_nonneg _)))
    rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq hpos

/-- Global Lipschitz continuity of `gradient (globalObj δ lam)` with constant `K / δ²`
(`\label{lem:global}(iii)`). -/
theorem lipschitzWith_gradient_globalObj {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) :
    LipschitzWith ⟨globalHessConst / δ ^ 2, div_nonneg globalHessConst_pos.le (sq_nonneg δ)⟩
      (gradient (globalObj δ lam)) := by
  have hcd2 : ContDiff ℝ (2 : ℕ∞) (globalObj δ lam) := contDiff_globalObj hδ0 hδ20 lam
  have hdiff_fd : Differentiable ℝ (fderiv ℝ (globalObj δ lam)) :=
    (hcd2.fderiv_right (m := (1 : ℕ∞)) le_rfl).differentiable
      (by norm_num : ((1 : ℕ∞) : WithTop ℕ∞) ≠ 0)
  have hdiff_grad : Differentiable ℝ (gradient (globalObj δ lam)) := fun y ↦
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap.differentiableAt.comp y (hdiff_fd y)
  refine lipschitzWith_of_nnNorm_fderiv_le hdiff_grad fun x ↦ NNReal.coe_le_coe.mp ?_
  rw [coe_nnNorm]
  change ‖fderiv ℝ (gradient (globalObj δ lam)) x‖ ≤ globalHessConst / δ ^ 2
  have hfg : fderiv ℝ (gradient (globalObj δ lam)) x =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ (globalObj δ lam)) x) := by
    have hgrad : gradient (globalObj δ lam) =
        fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
          (fderiv ℝ (globalObj δ lam) y) := rfl
    rw [hgrad]
    exact ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap.hasFDerivAt.comp
        x (hdiff_fd x).hasFDerivAt).fderiv
  rw [hfg]
  refine ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg globalHessConst_pos.le (sq_nonneg δ)) fun v ↦ ?_
  change ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
    (fderiv ℝ (fderiv ℝ (globalObj δ lam)) x v)‖ ≤ globalHessConst / δ ^ 2 * ‖v‖
  rw [LinearIsometryEquiv.norm_map]
  exact (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_fderiv_globalObj_le hδ0 hδ20 lam hlam x)
      (norm_nonneg v))

end

end Papers.arxiv_2609_09686
