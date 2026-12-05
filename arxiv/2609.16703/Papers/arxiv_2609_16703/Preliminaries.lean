module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. H. Hai, V. S. T. Long, N. M. Nam, and
   N. D. Yen, "Stability Analysis of Generalized Multi-Source Weber Problems",
   arXiv:2609.16703 (v1), https://arxiv.org/abs/2609.16703v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Dynamics.HybridSystem.BasicCondition
public import PaperLib.Geometry.Convex.Polar
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Auxiliary Results, Set-Valued Semicontinuity, and Generalized Multi-Source Weber Problems

Convex-analytic preliminaries, set-valued semicontinuity definitions, parametric optimization upper
semicontinuity criteria, and the generalized multi-source Weber problem (GMWP) formulation from
N. H. Hai, V. S. T. Long, N. M. Nam, and N. D. Yen, *Stability Analysis of Generalized
Multi-Source Weber Problems* (`arXiv:2609.16703v1`).

## Main declarations

- `MultiSourceWeber.setNorm`, `MultiSourceWeber.gauge_eq_sInf_nonneg`,
  `MultiSourceWeber.mem_oneSidedPolar_iff_inner_left`, `MultiSourceWeber.gauge_smul_nonneg`,
  `MultiSourceWeber.gauge_add_le_of_zero_mem_interior`,
  `MultiSourceWeber.gauge_eq_zero_iff_of_isCompact`,
  `MultiSourceWeber.lipschitzWith_gauge_of_isCompact`,
  `MultiSourceWeber.mem_frontier_iff_gauge_eq_one`,
  `MultiSourceWeber.isGreatest_inner_eq_gauge_oneSidedPolar`,
  `MultiSourceWeber.gauge_div_setNorm_polar_le_norm_and_norm_le`,
  `MultiSourceWeber.gauge_le_setNorm_mul_polar_mul_gauge_neg`: Minkowski gauge, polar, and set norm.
- `MultiSourceWeber.genClosedBall`, `MultiSourceWeber.isCompact_genClosedBall`,
  `MultiSourceWeber.piLpSet`, `MultiSourceWeber.isCompact_piLpSet`: generalized closed balls and
  product compactness.
- `MultiSourceWeber.setValuedDom`, `MultiSourceWeber.setValuedGraph`,
  `MultiSourceWeber.IsUpperSemicontinuousAt`, `MultiSourceWeber.IsLowerSemicontinuousAt`,
  `MultiSourceWeber.IsContinuousSetValuedMapAt`, `MultiSourceWeber.IsInnerSemicontinuousAt`,
  `MultiSourceWeber.IsSeqClosedAt`, `MultiSourceWeber.paramOptValEReal`,
  `MultiSourceWeber.paramGlobalSol`, `MultiSourceWeber.isUpperSemicontinuousAt_paramGlobalSol`,
  `MultiSourceWeber.isUpperSemicontinuousAt_paramGlobalSol_of_continuous_optVal`: set-valued
  semicontinuity and parametric global optimization.
- `MultiSourceWeber.minFacilityGauge`, `MultiSourceWeber.gmwpObj`, `MultiSourceWeber.gmwpDCFirst`,
  `MultiSourceWeber.gmwpDCSecond`, `MultiSourceWeber.gmwpOptVal`, `MultiSourceWeber.gmwpGlobalSol`,
  `MultiSourceWeber.IsGMWPLocalMin`, `MultiSourceWeber.IsGMWPStrictLocalMin`,
  `MultiSourceWeber.gmwpLocalSol`, `MultiSourceWeber.attractionSet`,
  `MultiSourceWeber.IsAttractive`, `MultiSourceWeber.naturalCluster`,
  `MultiSourceWeber.removeFacility`: GMWP and natural clustering.

## Source correspondence

Source preprint: `arXiv:2609.16703v1` (`HLNY-GMWP-260915.tex`, Section 2 and Section 4).

- `\label{Minkowski_f}`, `\label{gauge}`: `gauge_eq_sInf_nonneg`,
  `mem_oneSidedPolar_iff_inner_left`, `setNorm`, `setNorm_nonneg`, `norm_le_setNorm`,
  `setNorm_le_iff`, `zero_mem_of_zero_mem_interior`, `nonempty_of_zero_mem_interior`,
  `isCompact_oneSidedPolar_of_zero_mem_interior`, `zero_mem_interior_oneSidedPolar`,
  `setNorm_nonneg_of_zero_mem_interior`, `setNorm_oneSidedPolar_nonneg`, `setNorm_pos`,
  `setNorm_oneSidedPolar_pos`.
- `\label{lemmarho0}`: `gauge_smul_nonneg`, `gauge_add_le_of_zero_mem_interior`,
  `gauge_sub_le_gauge_sub`, `convexOn_univ_gauge`, `gauge_eq_zero_iff_of_isCompact`,
  `gauge_pos_iff_of_isCompact`, `lipschitzWith_gauge_of_isCompact`, `abs_gauge_sub_gauge_le`,
  `continuous_gauge_of_isCompact`, `mem_frontier_iff_gauge_eq_one`, `mem_iff_gauge_le_one`,
  `mem_interior_iff_gauge_lt_one`, `isGreatest_inner_eq_gauge_oneSidedPolar`,
  `gauge_oneSidedPolar_eq_sSup_inner`, `gauge_le_setNorm_polar_mul_norm`,
  `norm_le_setNorm_mul_gauge`, `gauge_div_setNorm_polar_le_norm_and_norm_le`,
  `gauge_le_setNorm_mul_polar_mul_gauge_neg`, `one_le_setNorm_mul_setNorm_polar`.
- `\label{geneball}`, `\label{lm2}`, `\label{remarkcompact}`: `genClosedBall`,
  `self_mem_genClosedBall`, `genClosedBall_subset_closedBall`, `isClosed_genClosedBall`,
  `isCompact_genClosedBall`, `piLpSet`, `piLpSet_mono`, `isCompact_piLpSet`.
- `\label{defusclsc}`, `\label{reinner}`: `setValuedDom`, `setValuedGraph`,
  `IsUpperSemicontinuousAt`, `IsLowerSemicontinuousAt`, `isLowerSemicontinuousAt_iff_dynamics`,
  `IsContinuousSetValuedMapAt`, `IsInnerSemicontinuousAt`, `isInnerSemicontinuousAt_iff_nhds`,
  `IsSeqClosedAt`, `isSeqClosedAt_iff_dynamics`,
  `isLowerSemicontinuousAt_iff_forall_isInnerSemicontinuousAt`.
- `\label{(P)}`, `\label{upper}`: `paramOptValEReal`, `paramOptValEReal_le`,
  `paramOptValEReal_eq_coe_ciInf`, `paramGlobalSol`, `mem_paramGlobalSol_iff_eq_ciInf`,
  `isUpperSemicontinuousAt_paramGlobalSol`,
  `isUpperSemicontinuousAt_paramGlobalSol_of_continuous_optVal`.
- `\label{subsec3}`, `\label{maxminn}`, `\label{deflocalsolution}`, `\label{localsolution}`,
  `\label{global_sols_W}`, `\label{valuefunctionwp}`, `\label{solutionfunctionwp}`,
  `\label{localsolutionfunction}`: `minFacilityGauge`, `gmwpObj`, `gmwpObj_closedBall_one`,
  `gmwpDCFirst`, `gmwpDCSecond`, `gmwpObj_eq_dc_sub`, `convexOn_gmwpDCFirst`,
  `convexOn_gmwpDCSecond`, `gmwpOptVal`, `gmwpGlobalSol`, `IsGMWPLocalMin`,
  `isGMWPLocalMin_iff_isLocalMin`, `IsGMWPStrictLocalMin`,
  `isGMWPStrictLocalMin_iff_eventually_nhdsNE`, `gmwpLocalSol`.
- `\label{Aj}`, `\label{attraction_1}`, `\label{attraction}`: `attractionSet`, `IsAttractive`,
  `naturalCluster`, `naturalCluster_eq_sdiff`, `pairwise_disjoint_naturalCluster`,
  `iUnion_naturalCluster_eq_range`, `removeFacility`, `gmwpObj_removeFacility_eq`,
  `unitClosedBall_finTwo_benchmark`.
-/

@[expose] public section

open Filter Set
open scoped Pointwise Topology

namespace Papers.arxiv_2609_16703.MultiSourceWeber

/-! ### Minkowski gauge, one-sided polar set, and set norm -/

/-- For nonempty $F$, $\rho_F(x) = \inf \{ t \ge 0 \mid x \in t F \}$. -/
theorem gauge_eq_sInf_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E] {F : Set E}
    (hF : F.Nonempty) (x : E) : gauge F x = sInf {t : ℝ | 0 ≤ t ∧ x ∈ t • F} := by
  by_cases hx : x = 0
  · subst hx; rw [gauge_zero]
    have h0 : IsLeast {t : ℝ | 0 ≤ t ∧ (0 : E) ∈ t • F} 0 :=
      ⟨⟨le_rfl, by rw [zero_smul_set hF]; exact mem_singleton 0⟩, fun _ ht ↦ ht.1⟩
    exact h0.csInf_eq.symm
  · rw [gauge_def]; congr 1; ext t; simp only [mem_Ioi, mem_ofPred_eq]
    refine ⟨fun ⟨ht, hxt⟩ ↦ ⟨ht.le, hxt⟩, fun ⟨ht, hxt⟩ ↦ ⟨ht.lt_of_ne' fun ht0 ↦ hx ?_, hxt⟩⟩
    subst ht0; rw [zero_smul_set hF] at hxt; exact mem_singleton_iff.mp hxt

/-- Left-inner-product polar membership: $v \in F^\circ \iff \forall x \in F,\; \langle v, x
\rangle \le 1$. -/
theorem mem_oneSidedPolar_iff_inner_left {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : Set E} {v : E} :
    v ∈ InnerProductSpace.oneSidedPolar F ↔ ∀ x ∈ F, inner ℝ v x ≤ 1 := by
  rw [InnerProductSpace.mem_oneSidedPolar]; exact forall₂_congr fun _ _ ↦ by rw [real_inner_comm]

/-- Supremum norm $\|S\| = \sup \{ \|x\| \mid x \in S \}$ of a subset $S$ of a normed type. -/
noncomputable def setNorm {E : Type*} [Norm E] (S : Set E) : ℝ := sSup (norm '' S)
theorem setNorm_def {E : Type*} [Norm E] (S : Set E) : setNorm S = sSup (norm '' S) := rfl
@[simp, grind =] theorem setNorm_empty {E : Type*} [Norm E] : setNorm (∅ : Set E) = 0 := by
  simp [setNorm_def]
@[simp, grind =] theorem setNorm_singleton {E : Type*} [Norm E] (x : E) :
    setNorm ({x} : Set E) = ‖x‖ := by simp [setNorm_def]
private lemma setNorm_nonneg_all {E : Type*} [SeminormedAddCommGroup E] (S : Set E) :
    0 ≤ setNorm S := Real.sSup_nonneg fun _ ⟨x, _, hx⟩ ↦ hx ▸ norm_nonneg x
/-- For any nonempty subset $S$ of a seminormed group, $0 \le \|S\|$. -/
theorem setNorm_nonneg {E : Type*} [SeminormedAddCommGroup E] {S : Set E} (hS : S.Nonempty) :
    0 ≤ setNorm S := by
  obtain ⟨x, hx⟩ := hS
  by_cases hbdd : BddAbove (norm '' S)
  · exact (norm_nonneg x).trans (le_csSup hbdd (mem_image_of_mem norm hx))
  · rw [setNorm_def, Real.sSup_of_not_bddAbove hbdd]
/-- Every element $x$ of a bounded subset $S$ satisfies $\|x\| \le \|S\|$. -/
theorem norm_le_setNorm {E : Type*} [SeminormedAddCommGroup E] {S : Set E}
    (hS : Bornology.IsBounded S) {x : E} (hx : x ∈ S) : ‖x‖ ≤ setNorm S := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hS
  exact le_csSup ⟨C, by rintro _ ⟨y, hy, rfl⟩; exact hC y hy⟩ (mem_image_of_mem norm hx)
/-- For nonempty bounded $S$, $\|S\| \le c \iff \forall x \in S,\; \|x\| \le c$. -/
theorem setNorm_le_iff {E : Type*} [SeminormedAddCommGroup E] {S : Set E} {c : ℝ}
    (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S) : setNorm S ≤ c ↔ ∀ x ∈ S, ‖x‖ ≤ c := by
  rw [setNorm_def]
  refine ⟨fun hc x hx ↦ (norm_le_setNorm hS_bdd hx).trans hc, fun hc ↦ csSup_le (hS_ne.image _) ?_⟩
  rintro _ ⟨x, hx, rfl⟩; exact hc x hx

section EuclideanGauge
variable {n : ℕ}

section ImplicitF
variable {F : Set (EuclideanSpace ℝ (Fin n))}
/-- If $0 \in \mathrm{int}(F)$ in $\mathbb{R}^n$, then $0 \in F$. -/
theorem zero_mem_of_zero_mem_interior (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ F := interior_subset hF_int
/-- If $0 \in \mathrm{int}(F)$ in $\mathbb{R}^n$, then $F$ is nonempty. -/
theorem nonempty_of_zero_mem_interior (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F) :
    F.Nonempty := ⟨0, zero_mem_of_zero_mem_interior hF_int⟩
private def toConvexBody (hF_cpt : IsCompact F) (hF_conv : Convex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  ⟨F, hF_conv, hF_cpt, nonempty_of_zero_mem_interior hF_int⟩
/-- If $0 \in \mathrm{int}(F)$ in $\mathbb{R}^n$, then the one-sided polar $F^\circ$ is compact. -/
theorem isCompact_oneSidedPolar_of_zero_mem_interior
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F) :
    IsCompact (InnerProductSpace.oneSidedPolar F) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hF_int)
  have hsub := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hpol := (InnerProductSpace.oneSidedPolar_antitone hsub).trans_eq
    (InnerProductSpace.oneSidedPolar_closedBall (half_pos hε))
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (ε / 2)⁻¹).of_isClosed_subset
    (InnerProductSpace.isClosed_oneSidedPolar F) hpol
/-- If $F \subseteq \mathbb{R}^n$ is compact, then $0 \in \mathrm{int}(F^\circ)$. -/
theorem zero_mem_interior_oneSidedPolar (hF_cpt : IsCompact F) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (InnerProductSpace.oneSidedPolar F) := by
  obtain ⟨R, hR_pos, hF_sub⟩ := hF_cpt.isBounded.exists_pos_norm_le
  have hball_pol : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R⁻¹ ⊆
      InnerProductSpace.oneSidedPolar F := by
    rw [← InnerProductSpace.oneSidedPolar_closedBall hR_pos]
    exact InnerProductSpace.oneSidedPolar_antitone fun x hx ↦
      mem_closedBall_zero_iff.mpr (hF_sub x hx)
  exact interior_mono hball_pol
    (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 (inv_pos.mpr hR_pos)))
/-- Nonnegativity of $\|F\|$ when $0 \in \mathrm{int}(F)$. -/
theorem setNorm_nonneg_of_zero_mem_interior
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F) : 0 ≤ setNorm F :=
  setNorm_nonneg (nonempty_of_zero_mem_interior hF_int)
end ImplicitF

/-- Nonnegativity of $\|F^\circ\|$ for any subset $F \subseteq \mathbb{R}^n$. -/
theorem setNorm_oneSidedPolar_nonneg (F : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ setNorm (InnerProductSpace.oneSidedPolar F) :=
  setNorm_nonneg ⟨0, InnerProductSpace.zero_mem_oneSidedPolar F⟩
/-- In positive dimension $n \ge 1$, compact $F$ with $0 \in \mathrm{int}(F)$ has $0 < \|F\|$. -/
theorem setNorm_pos (hn : 1 ≤ n) {F : Set (EuclideanSpace ℝ (Fin n))} (hF_cpt : IsCompact F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F) : 0 < setNorm F := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hF_int)
  let v : EuclideanSpace ℝ (Fin n) := (ε / 2) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have hv_norm : ‖v‖ = ε / 2 := by rw [norm_smul, Real.norm_of_nonneg (half_pos hε).le]; simp
  have hv_mem : v ∈ F := hball (by rw [Metric.mem_ball, dist_zero_right, hv_norm]; linarith)
  exact (half_pos hε).trans_le (hv_norm ▸ norm_le_setNorm hF_cpt.isBounded hv_mem)
/-- For $n \ge 1$, compact $F$ with $0 \in \mathrm{int}(F)$ satisfies $0 < \|F^\circ\|$. -/
theorem setNorm_oneSidedPolar_pos (hn : 1 ≤ n) {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF_cpt : IsCompact F) (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F) :
    0 < setNorm (InnerProductSpace.oneSidedPolar F) :=
  setNorm_pos hn (isCompact_oneSidedPolar_of_zero_mem_interior hF_int)
    (zero_mem_interior_oneSidedPolar hF_cpt)

/-! ### Fundamental properties of the Minkowski functional -/

/-- Positive homogeneity: $\rho_F(\alpha x) = \alpha \rho_F(x)$ for $\alpha \ge 0$. -/
theorem gauge_smul_nonneg (F : Set (EuclideanSpace ℝ (Fin n))) {α : ℝ} (hα : 0 ≤ α)
    (x : EuclideanSpace ℝ (Fin n)) : gauge F (α • x) = α * gauge F x := by
  simpa only [smul_eq_mul] using gauge_smul_of_nonneg (s := F) hα x

section GaugeProps
variable {F : Set (EuclideanSpace ℝ (Fin n))}
/-- Subadditivity: $\rho_F(x_1 + x_2) \le \rho_F(x_1) + \rho_F(x_2)$. -/
theorem gauge_add_le_of_zero_mem_interior (hF_conv : Convex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    gauge F (x₁ + x₂) ≤ gauge F x₁ + gauge F x₂ :=
  gauge_add_le hF_conv (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hF_int)) x₁ x₂
/-- Reverse triangle inequality: $\rho_F(x) - \rho_F(y) \le \rho_F(x - y)$. -/
theorem gauge_sub_le_gauge_sub (hF_conv : Convex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F) (x y : EuclideanSpace ℝ (Fin n)) :
    gauge F x - gauge F y ≤ gauge F (x - y) := by
  have h := gauge_add_le_of_zero_mem_interior hF_conv hF_int (x - y) y
  rw [sub_add_cancel] at h; linarith
/-- Convexity of $\rho_F$ on $\mathbb{R}^n$ when $F$ is convex and $0 \in \mathrm{int}(F)$. -/
theorem convexOn_univ_gauge (hF_conv : Convex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F) : ConvexOn ℝ univ (gauge F) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul, ← gauge_smul_nonneg F ha x, ← gauge_smul_nonneg F hb y]
  exact gauge_add_le_of_zero_mem_interior hF_conv hF_int (a • x) (b • y)
/-- Point-separating zero criterion: $\rho_F(x) = 0 \iff x = 0$. -/
theorem gauge_eq_zero_iff_of_isCompact (hF_cpt : IsCompact F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F) (x : EuclideanSpace ℝ (Fin n)) :
    gauge F x = 0 ↔ x = 0 :=
  gauge_eq_zero (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hF_int))
    ((NormedSpace.isVonNBounded_iff ℝ).mpr hF_cpt.isBounded)
/-- Strict positivity away from $0$: $0 < \rho_F(x) \iff x \ne 0$. -/
theorem gauge_pos_iff_of_isCompact (hF_cpt : IsCompact F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F) (x : EuclideanSpace ℝ (Fin n)) :
    0 < gauge F x ↔ x ≠ 0 :=
  gauge_pos (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hF_int))
    ((NormedSpace.isVonNBounded_iff ℝ).mpr hF_cpt.isBounded)
/-- Boundary characterization: $x \in \mathrm{bd}(F) \iff \rho_F(x) = 1$. -/
theorem mem_frontier_iff_gauge_eq_one (hF_conv : Convex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ frontier F ↔ gauge F x = 1 :=
  (gauge_eq_one_iff_mem_frontier hF_conv (mem_interior_iff_mem_nhds.mp hF_int)).symm
/-- Membership characterization: $x \in F \iff \rho_F(x) \le 1$ for closed convex $F$. -/
theorem mem_iff_gauge_le_one (hF_cl : IsClosed F) (hF_conv : Convex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ F ↔ gauge F x ≤ 1 := by
  rw [gauge_le_one_iff_mem_closure hF_conv (mem_interior_iff_mem_nhds.mp hF_int), hF_cl.closure_eq]
/-- Interior characterization: $x \in \mathrm{int}(F) \iff \rho_F(x) < 1$. -/
theorem mem_interior_iff_gauge_lt_one (hF_conv : Convex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ interior F ↔ gauge F x < 1 :=
  (gauge_lt_one_iff_mem_interior hF_conv (mem_interior_iff_mem_nhds.mp hF_int)).symm

section CompactConvexBody
variable (hF_cpt : IsCompact F) (hF_conv : Convex ℝ F)
  (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F)
include hF_cpt hF_conv hF_int
/-- Attainment of the polar gauge: $\rho_{F^\circ}(v) = \max_{u \in F} \langle v, u \rangle$. -/
theorem isGreatest_inner_eq_gauge_oneSidedPolar (v : EuclideanSpace ℝ (Fin n)) :
    IsGreatest ((fun u ↦ inner ℝ v u) '' F) (gauge (InnerProductSpace.oneSidedPolar F) v) := by
  let K := toConvexBody hF_cpt hF_conv hF_int
  have hpol : InnerProductSpace.oneSidedPolar F = (K.polarBody hF_int : Set _) :=
    (K.coe_polarBody hF_int).symm
  rw [hpol, K.gauge_polarBody_eq_innerSupportFun hF_int v]
  obtain ⟨u₀, hu₀, hmax⟩ := K.exists_mem_inner_eq_innerSupportFun v
  refine ⟨⟨u₀, hu₀, by dsimp only; rw [real_inner_comm, hmax]⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩; dsimp only; rw [real_inner_comm]; exact K.inner_le_innerSupportFun v hu
/-- Support-function formula $\rho_{F^\circ}(v) = \sup_{u \in F} \langle v, u \rangle$. -/
theorem gauge_oneSidedPolar_eq_sSup_inner (v : EuclideanSpace ℝ (Fin n)) :
    gauge (InnerProductSpace.oneSidedPolar F) v = sSup ((fun u ↦ inner ℝ v u) '' F) :=
  (isGreatest_inner_eq_gauge_oneSidedPolar hF_cpt hF_conv hF_int v).csSup_eq.symm
/-- Upper bound $\rho_F(x) \le \|F^\circ\| \|x\|$. -/
theorem gauge_le_setNorm_polar_mul_norm (x : EuclideanSpace ℝ (Fin n)) :
    gauge F x ≤ setNorm (InnerProductSpace.oneSidedPolar F) * ‖x‖ := by
  let K := toConvexBody hF_cpt hF_conv hF_int
  have hgx : gauge F x = (K.polarBody hF_int).innerSupportFun x :=
    K.gauge_eq_innerSupportFun_polarBody hF_int x
  obtain ⟨v₀, hv₀, hv₀_eq⟩ := (K.polarBody hF_int).exists_mem_inner_eq_innerSupportFun x
  have hv₀_pol : v₀ ∈ InnerProductSpace.oneSidedPolar F :=
    InnerProductSpace.mem_oneSidedPolar.mpr (ConvexBody.mem_polarBody.mp hv₀)
  have hv₀_norm := norm_le_setNorm
    (isCompact_oneSidedPolar_of_zero_mem_interior hF_int).isBounded hv₀_pol
  rw [hgx, ← hv₀_eq]
  exact (real_inner_le_norm v₀ x).trans (mul_le_mul_of_nonneg_right hv₀_norm (norm_nonneg x))
/-- Norm bound $\|x\| \le \|F\| \rho_F(x)$. -/
theorem norm_le_setNorm_mul_gauge (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ ≤ setNorm F * gauge F x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hg_pos : 0 < gauge F x := (gauge_pos_iff_of_isCompact hF_cpt hF_int x).mpr hx
    let K := toConvexBody hF_cpt hF_conv hF_int
    obtain ⟨u, hu, hux⟩ := (ConvexBody.gauge_le_iff_mem_smul (K := K) hF_int hg_pos).mp le_rfl
    have hnorm_x : ‖x‖ = gauge F x * ‖u‖ := by
      simpa only [norm_smul, Real.norm_of_nonneg hg_pos.le] using congr_arg norm hux.symm
    rw [hnorm_x, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_le_setNorm hF_cpt.isBounded hu) hg_pos.le
/-- Explicit Lipschitz inequality $|\rho_F(x) - \rho_F(y)| \le \|F^\circ\| \|x - y\|$. -/
theorem abs_gauge_sub_gauge_le (x y : EuclideanSpace ℝ (Fin n)) :
    |gauge F x - gauge F y| ≤ setNorm (InnerProductSpace.oneSidedPolar F) * ‖x - y‖ := by
  rw [abs_sub_le_iff]
  refine ⟨(gauge_sub_le_gauge_sub hF_conv hF_int x y).trans
    (gauge_le_setNorm_polar_mul_norm hF_cpt hF_conv hF_int (x - y)), ?_⟩
  simpa only [norm_sub_rev] using (gauge_sub_le_gauge_sub hF_conv hF_int y x).trans
    (gauge_le_setNorm_polar_mul_norm hF_cpt hF_conv hF_int (y - x))
/-- The Minkowski gauge $\rho_F$ is $\|F^\circ\|$-Lipschitz continuous on $\mathbb{R}^n$. -/
theorem lipschitzWith_gauge_of_isCompact :
    LipschitzWith (Real.toNNReal (setNorm (InnerProductSpace.oneSidedPolar F))) (gauge F) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (setNorm_oneSidedPolar_nonneg F)]
  exact abs_gauge_sub_gauge_le hF_cpt hF_conv hF_int x y
/-- Continuity of $\rho_F$ on $\mathbb{R}^n$ for compact convex $F$ with $0 \in \mathrm{int}(F)$. -/
theorem continuous_gauge_of_isCompact : Continuous (gauge F) :=
  (lipschitzWith_gauge_of_isCompact hF_cpt hF_conv hF_int).continuous
/-- Asymmetry bound $\rho_F(x) \le \|F\| \|F^\circ\| \rho_F(-x)$. -/
theorem gauge_le_setNorm_mul_polar_mul_gauge_neg (x : EuclideanSpace ℝ (Fin n)) :
    gauge F x ≤ setNorm F * setNorm (InnerProductSpace.oneSidedPolar F) * gauge F (-x) := by
  calc gauge F x ≤ setNorm (InnerProductSpace.oneSidedPolar F) * ‖x‖ :=
        gauge_le_setNorm_polar_mul_norm hF_cpt hF_conv hF_int x
    _ = setNorm (InnerProductSpace.oneSidedPolar F) * ‖-x‖ := by rw [norm_neg]
    _ ≤ setNorm (InnerProductSpace.oneSidedPolar F) * (setNorm F * gauge F (-x)) :=
        mul_le_mul_of_nonneg_left (norm_le_setNorm_mul_gauge hF_cpt hF_conv hF_int (-x))
          (setNorm_oneSidedPolar_nonneg F)
    _ = setNorm F * setNorm (InnerProductSpace.oneSidedPolar F) * gauge F (-x) := by ring
end CompactConvexBody
end GaugeProps

/-- Two-sided norm comparison $\rho_F(x) / \|F^\circ\| \le \|x\| \le \|F\| \rho_F(x)$. -/
theorem gauge_div_setNorm_polar_le_norm_and_norm_le (hn : 1 ≤ n)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF_cpt : IsCompact F) (hF_conv : Convex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F) (x : EuclideanSpace ℝ (Fin n)) :
    gauge F x / setNorm (InnerProductSpace.oneSidedPolar F) ≤ ‖x‖ ∧
      ‖x‖ ≤ setNorm F * gauge F x := by
  refine ⟨(div_le_iff₀ (setNorm_oneSidedPolar_pos hn hF_cpt hF_int)).mpr ?_,
    norm_le_setNorm_mul_gauge hF_cpt hF_conv hF_int x⟩
  rw [mul_comm]; exact gauge_le_setNorm_polar_mul_norm hF_cpt hF_conv hF_int x
/-- For $n \ge 1$, $\|F\| \|F^\circ\| \ge 1$ for compact convex $F$ with $0 \in \mathrm{int}(F)$. -/
theorem one_le_setNorm_mul_setNorm_polar (hn : 1 ≤ n) {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF_cpt : IsCompact F) (hF_conv : Convex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F) :
    1 ≤ setNorm F * setNorm (InnerProductSpace.oneSidedPolar F) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  calc (1 : ℝ) = ‖e₀‖ := he₀.symm
    _ ≤ setNorm F * gauge F e₀ := norm_le_setNorm_mul_gauge hF_cpt hF_conv hF_int e₀
    _ ≤ setNorm F * (setNorm (InnerProductSpace.oneSidedPolar F) * ‖e₀‖) :=
        mul_le_mul_of_nonneg_left (gauge_le_setNorm_polar_mul_norm hF_cpt hF_conv hF_int e₀)
          (setNorm_nonneg_all F)
    _ = setNorm F * setNorm (InnerProductSpace.oneSidedPolar F) := by rw [he₀, mul_one]

/-! ### Generalized closed balls and product compactness -/

/-- Generalized closed ball $\mathbb{B}_F[c; r] = \{ x \in \mathbb{R}^n \mid \rho_F(x - c) \le
r \}$. -/
noncomputable def genClosedBall (F : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | gauge F (x - c) ≤ r}
theorem genClosedBall_def (F : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) : genClosedBall F c r = {x | gauge F (x - c) ≤ r} := rfl
@[simp, grind =] theorem mem_genClosedBall_iff {F : Set (EuclideanSpace ℝ (Fin n))}
    {c x : EuclideanSpace ℝ (Fin n)} {r : ℝ} : x ∈ genClosedBall F c r ↔ gauge F (x - c) ≤ r :=
  Iff.rfl
/-- For $r \ge 0$, the center $c$ belongs to $\mathbb{B}_F[c; r]$. -/
theorem self_mem_genClosedBall (F : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) : c ∈ genClosedBall F c r := by
  simpa only [mem_genClosedBall_iff, sub_self, gauge_zero] using hr

section GenBallProps
variable {F : Set (EuclideanSpace ℝ (Fin n))} (hF_cpt : IsCompact F) (hF_conv : Convex ℝ F)
  (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
include hF_cpt hF_conv hF_int
/-- Every generalized closed ball $\mathbb{B}_F[c; r]$ lies in $\mathbb{B}[c; r \|F\|]$. -/
theorem genClosedBall_subset_closedBall :
    genClosedBall F c r ⊆ Metric.closedBall c (r * setNorm F) := fun x hx ↦ by
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (norm_le_setNorm_mul_gauge hF_cpt hF_conv hF_int (x - c)).trans
    ((mul_le_mul_of_nonneg_left hx (setNorm_nonneg_all F)).trans_eq (mul_comm _ _))
/-- Closedness of the generalized closed ball $\mathbb{B}_F[c; r]$. -/
theorem isClosed_genClosedBall : IsClosed (genClosedBall F c r) :=
  isClosed_le ((continuous_gauge_of_isCompact hF_cpt hF_conv hF_int).comp
    (continuous_id.sub continuous_const)) continuous_const
/-- Compactness of $\mathbb{B}_F[c; r]$ for compact convex $F$ with $0 \in \mathrm{int}(F)$. -/
theorem isCompact_genClosedBall : IsCompact (genClosedBall F c r) :=
  (isCompact_closedBall c (r * setNorm F)).of_isClosed_subset
    (isClosed_genClosedBall hF_cpt hF_conv hF_int c r)
    (genClosedBall_subset_closedBall hF_cpt hF_conv hF_int c r)
end GenBallProps
end EuclideanGauge

/-- The $k$-fold product subset $Q^k \subseteq \mathrm{PiLp}\,2\,(\mathrm{Fin}\,k \to E)$. -/
def piLpSet {E : Type*} (k : ℕ) (Q : Set E) : Set (PiLp 2 (fun _ : Fin k ↦ E)) :=
  {x | ∀ j : Fin k, x j ∈ Q}
theorem piLpSet_def {E : Type*} (k : ℕ) (Q : Set E) :
    piLpSet k Q = {x | ∀ j : Fin k, x j ∈ Q} := rfl
@[simp, grind =] theorem mem_piLpSet_iff {E : Type*} {k : ℕ} {Q : Set E}
    {x : PiLp 2 (fun _ : Fin k ↦ E)} : x ∈ piLpSet k Q ↔ ∀ j : Fin k, x j ∈ Q := Iff.rfl
/-- Monotonicity of `piLpSet` with respect to set inclusion. -/
theorem piLpSet_mono {E : Type*} (k : ℕ) {Q₁ Q₂ : Set E} (hQ : Q₁ ⊆ Q₂) :
    piLpSet k Q₁ ⊆ piLpSet k Q₂ := fun _ hx j ↦ hQ (hx j)
/-- By Tychonoff's theorem, if $Q$ is compact then $Q^k$ is compact in `PiLp 2`. -/
theorem isCompact_piLpSet {E : Type*} [TopologicalSpace E] (k : ℕ) {Q : Set E} (hQ : IsCompact Q) :
    IsCompact (piLpSet k Q) := by
  have heq : piLpSet k Q =
      (PiLp.homeomorph 2 (fun _ : Fin k ↦ E)).symm '' (univ.pi fun _ : Fin k ↦ Q) := by
    ext x; simp only [mem_piLpSet_iff, mem_image, mem_univ_pi]
    exact ⟨fun hx ↦ ⟨PiLp.homeomorph 2 _ x, hx, Homeomorph.symm_apply_apply _ _⟩,
      fun ⟨y, hy, hx⟩ j ↦ hx ▸ hy j⟩
  rw [heq]; exact (isCompact_univ_pi fun _ ↦ hQ).image (PiLp.homeomorph 2 _).symm.continuous

/-! ### Set-valued mappings and semicontinuity -/

section SetValued
variable {X Y : Type*}
/-- Effective domain $\mathrm{dom}(G) = \{ a \in X \mid G(a) \ne \emptyset \}$. -/
def setValuedDom (G : X → Set Y) : Set X := {a | (G a).Nonempty}
theorem setValuedDom_def (G : X → Set Y) : setValuedDom G = {a | (G a).Nonempty} := rfl
@[simp, grind =] theorem mem_setValuedDom_iff {G : X → Set Y} {a : X} :
    a ∈ setValuedDom G ↔ (G a).Nonempty := Iff.rfl
/-- Graph $\mathrm{gph}(G) = \{ (a, x) \in X \times Y \mid x \in G(a) \}$. -/
def setValuedGraph (G : X → Set Y) : Set (X × Y) := {p | p.2 ∈ G p.1}
theorem setValuedGraph_def (G : X → Set Y) : setValuedGraph G = {p | p.2 ∈ G p.1} := rfl
@[simp, grind =] theorem mem_setValuedGraph_iff {G : X → Set Y} {p : X × Y} :
    p ∈ setValuedGraph G ↔ p.2 ∈ G p.1 := Iff.rfl

section Topological
variable [TopologicalSpace X] [TopologicalSpace Y]
/-- Topological upper semicontinuity of $G \colon X \to \mathrm{Set}\,Y$ at $a_0$. -/
def IsUpperSemicontinuousAt (G : X → Set Y) (a₀ : X) : Prop :=
  ∀ ⦃V : Set Y⦄, IsOpen V → G a₀ ⊆ V → ∃ U ∈ 𝓝 a₀, ∀ a ∈ U, G a ⊆ V
theorem isUpperSemicontinuousAt_def (G : X → Set Y) (a₀ : X) : IsUpperSemicontinuousAt G a₀ =
    (∀ ⦃V : Set Y⦄, IsOpen V → G a₀ ⊆ V → ∃ U ∈ 𝓝 a₀, ∀ a ∈ U, G a ⊆ V) := rfl
/-- Lower semicontinuity of $G \colon X \to \mathrm{Set}\,Y$ at $a_0$. -/
def IsLowerSemicontinuousAt (G : X → Set Y) (a₀ : X) : Prop :=
  ∀ ⦃V : Set Y⦄, IsOpen V → (G a₀ ∩ V).Nonempty → ∃ U ∈ 𝓝 a₀, ∀ a ∈ U, (G a ∩ V).Nonempty
theorem isLowerSemicontinuousAt_def (G : X → Set Y) (a₀ : X) : IsLowerSemicontinuousAt G a₀ =
    (∀ ⦃V : Set Y⦄, IsOpen V → (G a₀ ∩ V).Nonempty → ∃ U ∈ 𝓝 a₀, ∀ a ∈ U, (G a ∩ V).Nonempty) := rfl
/-- Continuity of $G \colon X \to \mathrm{Set}\,Y$ at $a_0$: both upper and lower semicontinuous. -/
def IsContinuousSetValuedMapAt (G : X → Set Y) (a₀ : X) : Prop :=
  IsUpperSemicontinuousAt G a₀ ∧ IsLowerSemicontinuousAt G a₀
theorem isContinuousSetValuedMapAt_def (G : X → Set Y) (a₀ : X) : IsContinuousSetValuedMapAt G a₀ =
    (IsUpperSemicontinuousAt G a₀ ∧ IsLowerSemicontinuousAt G a₀) := rfl
/-- Inner semicontinuity of $G \colon X \to \mathrm{Set}\,Y$ at $(a_0, x_0)$. -/
def IsInnerSemicontinuousAt (G : X → Set Y) (a₀ : X) (x₀ : Y) : Prop :=
  ∀ ⦃V : Set Y⦄, IsOpen V → x₀ ∈ V → ∃ U ∈ 𝓝 a₀, ∀ a ∈ U, (V ∩ G a).Nonempty
theorem isInnerSemicontinuousAt_def (G : X → Set Y) (a₀ : X) (x₀ : Y) :
    IsInnerSemicontinuousAt G a₀ x₀ =
      (∀ ⦃V : Set Y⦄, IsOpen V → x₀ ∈ V → ∃ U ∈ 𝓝 a₀, ∀ a ∈ U, (V ∩ G a).Nonempty) := rfl
/-- Sequential closedness of $G \colon X \to \mathrm{Set}\,Y$ at $a_0$. -/
def IsSeqClosedAt (G : X → Set Y) (a₀ : X) : Prop :=
  ∀ ⦃aSeq : ℕ → X⦄ ⦃xSeq : ℕ → Y⦄ ⦃x₀ : Y⦄, (∀ ℓ, (aSeq ℓ, xSeq ℓ) ∈ setValuedGraph G) →
    Tendsto aSeq atTop (𝓝 a₀) → Tendsto xSeq atTop (𝓝 x₀) → x₀ ∈ G a₀
theorem isSeqClosedAt_def (G : X → Set Y) (a₀ : X) : IsSeqClosedAt G a₀ =
    (∀ ⦃aSeq : ℕ → X⦄ ⦃xSeq : ℕ → Y⦄ ⦃x₀ : Y⦄, (∀ ℓ, (aSeq ℓ, xSeq ℓ) ∈ setValuedGraph G) →
      Tendsto aSeq atTop (𝓝 a₀) → Tendsto xSeq atTop (𝓝 x₀) → x₀ ∈ G a₀) := rfl

section TopologicalIffs
variable {G : X → Set Y} {a₀ : X} {x₀ : Y}
@[simp, grind =] theorem isUpperSemicontinuousAt_iff : IsUpperSemicontinuousAt G a₀ ↔
    ∀ ⦃V : Set Y⦄, IsOpen V → G a₀ ⊆ V → ∃ U ∈ 𝓝 a₀, ∀ a ∈ U, G a ⊆ V := Iff.rfl
@[simp, grind =] theorem isLowerSemicontinuousAt_iff : IsLowerSemicontinuousAt G a₀ ↔
    ∀ ⦃V : Set Y⦄, IsOpen V → (G a₀ ∩ V).Nonempty → ∃ U ∈ 𝓝 a₀, ∀ a ∈ U, (G a ∩ V).Nonempty :=
  Iff.rfl
@[simp, grind =] theorem isContinuousSetValuedMapAt_iff : IsContinuousSetValuedMapAt G a₀ ↔
    IsUpperSemicontinuousAt G a₀ ∧ IsLowerSemicontinuousAt G a₀ := Iff.rfl
@[simp, grind =] theorem isInnerSemicontinuousAt_iff : IsInnerSemicontinuousAt G a₀ x₀ ↔
    ∀ ⦃V : Set Y⦄, IsOpen V → x₀ ∈ V → ∃ U ∈ 𝓝 a₀, ∀ a ∈ U, (V ∩ G a).Nonempty := Iff.rfl
@[simp, grind =] theorem isSeqClosedAt_iff : IsSeqClosedAt G a₀ ↔
    ∀ ⦃aSeq : ℕ → X⦄ ⦃xSeq : ℕ → Y⦄ ⦃y : Y⦄, (∀ ℓ, (aSeq ℓ, xSeq ℓ) ∈ setValuedGraph G) →
      Tendsto aSeq atTop (𝓝 a₀) → Tendsto xSeq atTop (𝓝 y) → y ∈ G a₀ := Iff.rfl
/-- Bridge between `IsLowerSemicontinuousAt` and `Dynamics.IsLowerSemicontinuousSetValuedAt`. -/
theorem isLowerSemicontinuousAt_iff_dynamics :
    IsLowerSemicontinuousAt G a₀ ↔ Dynamics.IsLowerSemicontinuousSetValuedAt G a₀ := by
  rw [isLowerSemicontinuousAt_iff, Dynamics.isLowerSemicontinuousSetValuedAt_iff]
  exact forall₃_congr fun _ _ _ ↦ Filter.eventually_iff_exists_mem.symm
/-- Neighborhood characterization of `IsInnerSemicontinuousAt`. -/
theorem isInnerSemicontinuousAt_iff_nhds :
    IsInnerSemicontinuousAt G a₀ x₀ ↔ ∀ V ∈ 𝓝 x₀, ∃ U ∈ 𝓝 a₀, ∀ a ∈ U, (V ∩ G a).Nonempty := by
  refine ⟨fun h V hV ↦ ?_, fun h V hV hx₀V ↦ h V (hV.mem_nhds hx₀V)⟩
  obtain ⟨W, hWV, hW_open, hx₀W⟩ := mem_nhds_iff.mp hV; obtain ⟨U, hU, hUW⟩ := h hW_open hx₀W
  exact ⟨U, hU, fun a ha ↦ (hUW a ha).mono (inter_subset_inter_left _ hWV)⟩
/-- Bridge between `IsSeqClosedAt` and `Dynamics.IsOuterSemicontinuousAt`. -/
theorem isSeqClosedAt_iff_dynamics :
    IsSeqClosedAt G a₀ ↔ Dynamics.IsOuterSemicontinuousAt G a₀ := by
  rw [isSeqClosedAt_iff, Dynamics.isOuterSemicontinuousAt_iff]
  exact ⟨fun h _ _ _ ha hmem hx ↦ h hmem ha hx, fun h _ _ _ hmem ha hx ↦ h ha hmem hx⟩
/-- Lower semicontinuity at $a_0$ equals inner semicontinuity at $(a_0, y)$ for all $y \in
G(a_0)$. -/
theorem isLowerSemicontinuousAt_iff_forall_isInnerSemicontinuousAt :
    IsLowerSemicontinuousAt G a₀ ↔ ∀ y ∈ G a₀, IsInnerSemicontinuousAt G a₀ y := by
  refine ⟨fun h y hyG V hV hyV ↦ ?_, fun h V hV ⟨y, hyG, hyV⟩ ↦ ?_⟩
  · obtain ⟨U, hU, hUV⟩ := h hV ⟨y, hyG, hyV⟩
    exact ⟨U, hU, fun a ha ↦ inter_comm (G a) V ▸ hUV a ha⟩
  · obtain ⟨U, hU, hUV⟩ := h y hyG hV hyV
    exact ⟨U, hU, fun a ha ↦ inter_comm V (G a) ▸ hUV a ha⟩
end TopologicalIffs
end Topological
end SetValued

/-! ### Parametric optimization and upper semicontinuity -/

/-- Extended-real optimal value function $v(a) = \inf_{x \in X} g(x, a)$. -/
noncomputable def paramOptValEReal {X P : Type*} (g : X → P → ℝ) (a : P) : EReal :=
  ⨅ x : X, (g x a : EReal)
theorem paramOptValEReal_def {X P : Type*} (g : X → P → ℝ) (a : P) :
    paramOptValEReal g a = ⨅ x : X, (g x a : EReal) := rfl
/-- Every point $x \in X$ satisfies $v(a) \le g(x, a)$ in `EReal`. -/
theorem paramOptValEReal_le {X P : Type*} (g : X → P → ℝ) (x : X) (a : P) :
    paramOptValEReal g a ≤ (g x a : EReal) := iInf_le _ x
/-- For nonempty $X$ and bounded-below $g(\cdot, a)$, `paramOptValEReal g a = ↑(⨅ x, g x a)`. -/
theorem paramOptValEReal_eq_coe_ciInf {X P : Type*} [Nonempty X] {g : X → P → ℝ} {a : P}
    (hbdd : BddBelow (range fun x ↦ g x a)) :
    paramOptValEReal g a = ((⨅ x : X, g x a : ℝ) : EReal) := by
  have hle : (((⨅ x : X, g x a : ℝ) : EReal)) ≤ paramOptValEReal g a :=
    le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr (ciInf_le hbdd x)
  have hne_bot : paramOptValEReal g a ≠ ⊥ := ne_bot_of_gt ((EReal.bot_lt_coe _).trans_le hle)
  let x₀ : X := Classical.arbitrary X
  have hne_top : paramOptValEReal g a ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top (g x₀ a)) (paramOptValEReal_le g x₀ a)
  refine le_antisymm ?_ hle; rw [← EReal.coe_toReal hne_top hne_bot]
  exact EReal.coe_le_coe_iff.mpr (le_ciInf fun x ↦ by
    have hx := paramOptValEReal_le g x a
    rw [← EReal.coe_toReal hne_top hne_bot] at hx; exact EReal.coe_le_coe_iff.mp hx)
/-- Global solution mapping $S(a) = \{ x_0 \in X \mid g(x_0, a) = v(a) \}$. -/
def paramGlobalSol {X P : Type*} (g : X → P → ℝ) (a : P) : Set X :=
  {x₀ : X | (g x₀ a : EReal) = paramOptValEReal g a}
theorem paramGlobalSol_def {X P : Type*} (g : X → P → ℝ) (a : P) :
    paramGlobalSol g a = {x₀ : X | (g x₀ a : EReal) = paramOptValEReal g a} := rfl
@[simp, grind =] theorem mem_paramGlobalSol_iff {X P : Type*} {g : X → P → ℝ} {a : P} {x₀ : X} :
    x₀ ∈ paramGlobalSol g a ↔ ∀ x : X, g x₀ a ≤ g x a := by
  rw [paramGlobalSol_def, mem_ofPred_eq]
  refine ⟨fun h x ↦ EReal.coe_le_coe_iff.mp (h ▸ paramOptValEReal_le g x a), fun h ↦ ?_⟩
  exact le_antisymm (le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr (h x)) (paramOptValEReal_le g x₀ a)
/-- For nonempty $X$ and bounded-below $g(\cdot, a)$, $x_0 \in S(a) \iff g(x_0, a) = \inf_x g(x,
a)$. -/
theorem mem_paramGlobalSol_iff_eq_ciInf {X P : Type*} [Nonempty X] {g : X → P → ℝ} {a : P}
    (hbdd : BddBelow (range fun x ↦ g x a)) {x₀ : X} :
    x₀ ∈ paramGlobalSol g a ↔ g x₀ a = ⨅ x : X, g x a := by
  rw [paramGlobalSol_def, mem_ofPred_eq, paramOptValEReal_eq_coe_ciInf hbdd, EReal.coe_eq_coe_iff]
/-- Topological upper semicontinuity of `paramGlobalSol` under continuity of $g$ and local compact
containment of $S(a)$. -/
theorem isUpperSemicontinuousAt_paramGlobalSol {X P : Type*}
    [TopologicalSpace X] [TopologicalSpace P] {g : X → P → ℝ} {a₀ : P}
    (hg : Continuous (Function.uncurry g))
    (hW : ∃ U ∈ 𝓝 a₀, ∃ W : Set X, IsCompact W ∧ ∀ a ∈ U, paramGlobalSol g a ⊆ W) :
    IsUpperSemicontinuousAt (paramGlobalSol g) a₀ := by
  classical
  obtain ⟨U, hU, W, hW_cpt, hUW⟩ := hW; intro V hV hSV
  have hK_cpt : IsCompact (W ∩ Vᶜ) := hW_cpt.inter_right hV.isClosed_compl
  have hex : ∀ y : X, ∃ O : Set X, ∃ U' : Set P, y ∈ W ∩ Vᶜ →
      IsOpen O ∧ y ∈ O ∧ IsOpen U' ∧ a₀ ∈ U' ∧
        ∀ y' ∈ O, ∀ a ∈ U', y' ∉ paramGlobalSol g a := fun y ↦ by
    by_cases hy : y ∈ W ∩ Vᶜ
    · have hyS : y ∉ paramGlobalSol g a₀ := fun h ↦ hy.2 (hSV h)
      rw [mem_paramGlobalSol_iff] at hyS; push Not at hyS; obtain ⟨z, hzy⟩ := hyS
      have hψ_open : IsOpen ((fun q : X × P ↦ g z q.2 - g q.1 q.2) ⁻¹' Iio 0) :=
        isOpen_Iio.preimage ((hg.comp (continuous_const.prodMk continuous_snd)).sub hg)
      obtain ⟨O, U', hO, hU', hyO, ha₀U', hprod⟩ :=
        isOpen_prod_iff.mp hψ_open y a₀ (sub_neg.mpr hzy)
      refine ⟨O, U', fun _ ↦ ⟨hO, hyO, hU', ha₀U', fun y' hy' a ha hy'S ↦ ?_⟩⟩
      have hmem := hprod (mk_mem_prod hy' ha); rw [mem_preimage, mem_Iio] at hmem
      exact (sub_neg.mp hmem).not_ge (mem_paramGlobalSol_iff.mp hy'S z)
    · exact ⟨univ, univ, fun h ↦ (hy h).elim⟩
  choose O U' hOU' using hex
  obtain ⟨t, ht_sub, ht_fin, hcover⟩ := hK_cpt.elim_finite_subcover_image
    (fun y hy ↦ (hOU' y hy).1) (fun y hy ↦ mem_biUnion hy (hOU' y hy).2.1)
  refine ⟨U ∩ ⋂ y ∈ t, U' y, Filter.inter_mem hU ((biInter_mem ht_fin).mpr fun y hy ↦
    (hOU' y (ht_sub hy)).2.2.1.mem_nhds (hOU' y (ht_sub hy)).2.2.2.1), fun a ha y' hy'S ↦ ?_⟩
  by_contra hy'V
  obtain ⟨y, hyt, hy'O⟩ := mem_iUnion₂.mp (hcover ⟨hUW a ha.1 hy'S, hy'V⟩)
  exact (hOU' y (ht_sub hyt)).2.2.2.2 y' hy'O a (mem_iInter₂.mp ha.2 y hyt) hy'S
/-- Sequential upper semicontinuity of `paramGlobalSol` on Euclidean spaces under continuity of $g$
and $v$ and local compact containment of $S(a)$. -/
theorem isUpperSemicontinuousAt_paramGlobalSol_of_continuous_optVal {k m : ℕ}
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m) → ℝ} {a₀ : EuclideanSpace ℝ (Fin m)}
    (hg : Continuous (Function.uncurry g)) (hv : Continuous (paramOptValEReal g))
    (hW : ∃ U ∈ 𝓝 a₀, ∃ W : Set (EuclideanSpace ℝ (Fin k)),
      IsCompact W ∧ ∀ a ∈ U, paramGlobalSol g a ⊆ W) :
    IsUpperSemicontinuousAt (paramGlobalSol g) a₀ := by
  classical
  by_contra hnot; rw [isUpperSemicontinuousAt_iff] at hnot; push Not at hnot
  obtain ⟨V, hV_open, hSV, hfail⟩ := hnot; obtain ⟨U, hU, W, hW_cpt, hUW⟩ := hW
  have hstep : ∀ ℓ : ℕ, ∃ a ∈ Metric.ball a₀ (1 / ((ℓ : ℝ) + 1)) ∩ U,
      ∃ x ∈ paramGlobalSol g a, x ∉ V := fun ℓ ↦ by
    obtain ⟨a, ha, hnsub⟩ := hfail (Metric.ball a₀ (1 / ((ℓ : ℝ) + 1)) ∩ U)
      (Filter.inter_mem (Metric.ball_mem_nhds a₀ (by positivity)) hU)
    exact ⟨a, ha, not_subset.mp hnsub⟩
  choose aSeq haSeq xSeq hxSeqS hxSeqV using hstep
  have ha_tendsto : Tendsto aSeq atTop (𝓝 a₀) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun ℓ hℓ ↦ (Metric.mem_ball.mp (haSeq ℓ).1).trans ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have hNℓ : 1 / ε < (ℓ : ℝ) + 1 := hN.trans_le ((Nat.cast_le.mpr hℓ).trans (lt_add_one _).le)
    exact (mul_one_div_cancel hε.ne').symm.trans_lt (mul_lt_mul_of_pos_left hNℓ hε)
  obtain ⟨x₀, _, φ, hφ_mono, hx_tendsto⟩ :=
    hW_cpt.isSeqCompact fun ℓ ↦ hUW (aSeq ℓ) (haSeq ℓ).2 (hxSeqS ℓ)
  have haφ_tendsto : Tendsto (aSeq ∘ φ) atTop (𝓝 a₀) := ha_tendsto.comp hφ_mono.tendsto_atTop
  have hg_tendsto : Tendsto (fun ℓ ↦ ((g (xSeq (φ ℓ)) (aSeq (φ ℓ)) : ℝ) : EReal))
      atTop (𝓝 ((g x₀ a₀ : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp hg).continuousAt.tendsto.comp
      (hx_tendsto.prodMk_nhds haφ_tendsto)
  have hv_tendsto : Tendsto (fun ℓ ↦ paramOptValEReal g (aSeq (φ ℓ)))
      atTop (𝓝 (paramOptValEReal g a₀)) := hv.continuousAt.tendsto.comp haφ_tendsto
  have heq_seq : (fun ℓ ↦ ((g (xSeq (φ ℓ)) (aSeq (φ ℓ)) : ℝ) : EReal)) =
      fun ℓ ↦ paramOptValEReal g (aSeq (φ ℓ)) := funext fun ℓ ↦ hxSeqS (φ ℓ)
  rw [heq_seq] at hg_tendsto
  have hx₀_notV : x₀ ∈ Vᶜ :=
    hV_open.isClosed_compl.mem_of_tendsto hx_tendsto (Eventually.of_forall fun ℓ ↦ hxSeqV (φ ℓ))
  exact hx₀_notV (hSV (tendsto_nhds_unique hg_tendsto hv_tendsto))

/-! ### Generalized multi-source Weber problem (GMWP) formulation -/

section GMWP
variable {n k m : ℕ}

section MinFacility
variable (F : Set (EuclideanSpace ℝ (Fin n)))
  (x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n))
/-- Minimum Minkowski gauge $\min_{j \in J} \rho_F(x^j - p)$ from facilities $x$ to $p$. -/
noncomputable def minFacilityGauge : ℝ :=
  if h : (Finset.univ : Finset (Fin k)).Nonempty then
    Finset.univ.inf' h (fun j ↦ gauge F (x j - p)) else 0
theorem minFacilityGauge_def : minFacilityGauge F x p =
    if h : (Finset.univ : Finset (Fin k)).Nonempty then
      Finset.univ.inf' h (fun j ↦ gauge F (x j - p)) else 0 := rfl
private lemma minFacilityGauge_eq_inf'_of_nonempty (h : (Finset.univ : Finset (Fin k)).Nonempty) :
    minFacilityGauge F x p = Finset.univ.inf' h (fun j ↦ gauge F (x j - p)) := by
  simp only [minFacilityGauge_def, h, ↓reduceDIte]
/-- For $k \ge 1$, `minFacilityGauge F x p` equals the finite infimum over `Finset.univ`. -/
theorem minFacilityGauge_eq_inf' (hk : 1 ≤ k) : minFacilityGauge F x p =
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      (fun j ↦ gauge F (x j - p)) :=
  minFacilityGauge_eq_inf'_of_nonempty F x p (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
/-- Facility index bound $\min_{s \in J} \rho_F(x^s - p) \le \rho_F(x^j - p)$. -/
theorem minFacilityGauge_le (j : Fin k) : minFacilityGauge F x p ≤ gauge F (x j - p) := by
  rw [minFacilityGauge_eq_inf'_of_nonempty F x p (Finset.univ_nonempty_iff.mpr ⟨j⟩)]
  exact Finset.inf'_le _ (Finset.mem_univ j)
/-- When $k \ge 1$, `minFacilityGauge F x p` is attained at some facility index $j \in J$. -/
theorem exists_eq_minFacilityGauge (hk : 1 ≤ k) :
    ∃ j : Fin k, gauge F (x j - p) = minFacilityGauge F x p := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  rw [minFacilityGauge_eq_inf'_of_nonempty F x p hne]
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' hne (fun j : Fin k ↦ gauge F (x j - p))
  exact ⟨j, hj.symm⟩
/-- Nonnegativity of `minFacilityGauge F x p`. -/
theorem minFacilityGauge_nonneg : 0 ≤ minFacilityGauge F x p := by
  rw [minFacilityGauge_def]; split_ifs with h
  · exact (Finset.le_inf'_iff _ _).mpr fun _ _ ↦ gauge_nonneg _
  · exact le_rfl
end MinFacility

/-- Greatest-lower-bound property of `minFacilityGauge` when $k \ge 1$. -/
theorem le_minFacilityGauge {F : Set (EuclideanSpace ℝ (Fin n))}
    {x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hk : 1 ≤ k) (hc : ∀ j : Fin k, c ≤ gauge F (x j - p)) : c ≤ minFacilityGauge F x p := by
  rw [minFacilityGauge_eq_inf' F x p hk, Finset.le_inf'_iff]; exact fun j _ ↦ hc j

section Objective
variable (F : Set (EuclideanSpace ℝ (Fin n)))
  (x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)))
  (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)))
/-- Objective function $f(x, a) = \sum_{i \in I} \min_{j \in J} \rho_F(x^j - a^i)$ of GMWP. -/
noncomputable def gmwpObj : ℝ := ∑ i : Fin m, minFacilityGauge F x (a i)
theorem gmwpObj_def : gmwpObj F x a = ∑ i : Fin m, minFacilityGauge F x (a i) := rfl
/-- Nonnegativity of the GMWP objective $f(x, a) \ge 0$. -/
theorem gmwpObj_nonneg : 0 ≤ gmwpObj F x a :=
  Finset.sum_nonneg fun i _ ↦ minFacilityGauge_nonneg F x (a i)
/-- For $k \ge 1$, $f(x, a) = \sum_{i \in I} \min_{j \in J} \rho_F(x^j - a^i)$. -/
theorem gmwpObj_eq_sum_inf' (hk : 1 ≤ k) : gmwpObj F x a =
    ∑ i : Fin m, Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      (fun j ↦ gauge F (x j - a i)) :=
  Finset.sum_congr rfl fun i _ ↦ minFacilityGauge_eq_inf' F x (a i) hk
/-- For $F = \mathbb{B}[0; 1]$ and $n, k \ge 1$, $f(x, a) = \sum_{i \in I} \min_{j \in J} \|x^j -
a^i\|$. -/
theorem gmwpObj_closedBall_one (hn : 1 ≤ n) (hk : 1 ≤ k) :
    gmwpObj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) x a =
      ∑ i : Fin m, Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun j ↦ ‖x j - a i‖) := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1
  have hB_cpt : IsCompact B := isCompact_closedBall 0 1
  have h1 : (1 : ℝ) = setNorm B := le_antisymm
    (by
      let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      exact he₀ ▸ norm_le_setNorm hB_cpt.isBounded (by rw [mem_closedBall_zero_iff, he₀]))
    ((setNorm_le_iff ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hB_cpt.isBounded).mpr
      fun _ hx ↦ mem_closedBall_zero_iff.mp hx)
  have hr : (0 : ℝ) ≤ 1 := h1.symm ▸ (setNorm_pos hn hB_cpt
    (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 zero_lt_one))).le
  rw [gmwpObj_eq_sum_inf' _ x a hk]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; ext j; rw [gauge_closedBall hr, div_one]
/-- First DC component $g_1(x, a) = \sum_{i \in I} \sum_{j \in J} \rho_F(x^j - a^i)$. -/
noncomputable def gmwpDCFirst : ℝ := ∑ i : Fin m, ∑ j : Fin k, gauge F (x j - a i)
theorem gmwpDCFirst_def : gmwpDCFirst F x a = ∑ i : Fin m, ∑ j : Fin k, gauge F (x j - a i) := rfl
/-- Second DC component $g_2(x, a) = \sum_{i \in I} \max_{j \in J} \sum_{s \ne j} \rho_F(x^s -
a^i)$. -/
noncomputable def gmwpDCSecond : ℝ :=
  ∑ i : Fin m, if h : (Finset.univ : Finset (Fin k)).Nonempty then
    Finset.univ.sup' h (fun j ↦ ∑ s ∈ Finset.univ.erase j, gauge F (x s - a i)) else 0
theorem gmwpDCSecond_def : gmwpDCSecond F x a =
    ∑ i : Fin m, if h : (Finset.univ : Finset (Fin k)).Nonempty then
      Finset.univ.sup' h (fun j ↦ ∑ s ∈ Finset.univ.erase j, gauge F (x s - a i)) else 0 := rfl
/-- Difference-of-convex decomposition $f(x, a) = g_1(x, a) - g_2(x, a)$ when $k \ge 1$. -/
theorem gmwpObj_eq_dc_sub (hk : 1 ≤ k) :
    gmwpObj F x a = gmwpDCFirst F x a - gmwpDCSecond F x a := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  rw [gmwpObj_def, gmwpDCFirst_def, gmwpDCSecond_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [minFacilityGauge_eq_inf'_of_nonempty F x (a i) hne]; simp only [hne, ↓reduceDIte]
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' hne (fun j : Fin k ↦ gauge F (x j - a i))
  refine le_antisymm ?_ ?_
  · rw [le_sub_comm, Finset.sup'_le_iff]; intro j _
    have hsplit :=
      (Finset.sum_erase_add Finset.univ (fun s ↦ gauge F (x s - a i)) (Finset.mem_univ j)).symm
    have hj_le := Finset.inf'_le (fun s ↦ gauge F (x s - a i)) (Finset.mem_univ j)
    linarith
  · have hsup := Finset.le_sup' (fun j ↦ ∑ s ∈ Finset.univ.erase j, gauge F (x s - a i))
      (Finset.mem_univ j₀)
    have hsplit :=
      (Finset.sum_erase_add Finset.univ (fun s ↦ gauge F (x s - a i)) (Finset.mem_univ j₀)).symm
    linarith
end Objective

private lemma convexOn_univ_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) {φ : ι → E → ℝ} (hφ : ∀ i ∈ s, ConvexOn ℝ univ (φ i)) :
    ConvexOn ℝ univ (fun x ↦ ∑ i ∈ s, φ i x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only; rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ (hφ i hi).2 trivial trivial ha hb hab
private lemma convexOn_univ_coord_gauge_sub {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF_conv : Convex ℝ F) (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F)
    (j : Fin k) (p : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ univ (fun x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦
      gauge F (x j - p)) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩; dsimp only
  have hlin : (α • x + β • y) j - p = α • (x j - p) + β • (y j - p) := by
    calc (α • x + β • y) j - p = α • x j + β • y j - (1 : ℝ) • p := by simp
      _ = α • x j + β • y j - (α + β) • p := by rw [hαβ]
      _ = α • (x j - p) + β • (y j - p) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hlin]; exact (convexOn_univ_gauge hF_conv hF_int).2 trivial trivial hα hβ hαβ
private lemma convexOn_univ_finset_sup' {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Finset ι} (hs : s.Nonempty) {φ : ι → E → ℝ} (hφ : ∀ j ∈ s, ConvexOn ℝ univ (φ j)) :
    ConvexOn ℝ univ (fun x ↦ s.sup' hs (fun j ↦ φ j x)) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ (Finset.sup'_le_iff _ _).mpr fun j hj ↦ ?_⟩
  exact ((hφ j hj).2 trivial trivial hα hβ hαβ).trans (add_le_add
    (smul_le_smul_of_nonneg_left (Finset.le_sup' (fun q ↦ φ q x) hj) hα)
    (smul_le_smul_of_nonneg_left (Finset.le_sup' (fun q ↦ φ q y) hj) hβ))
/-- Convexity of the first DC component $x \mapsto g_1(x, a)$ on $(\mathbb{R}^n)^k$. -/
theorem convexOn_gmwpDCFirst {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF_conv : Convex ℝ F) (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F)
    (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) :
    ConvexOn ℝ univ (fun x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦
      gmwpDCFirst F x a) :=
  convexOn_univ_sum Finset.univ fun i _ ↦ convexOn_univ_sum Finset.univ fun j _ ↦
    convexOn_univ_coord_gauge_sub hF_conv hF_int j (a i)
/-- Convexity of the second DC component $x \mapsto g_2(x, a)$ on $(\mathbb{R}^n)^k$. -/
theorem convexOn_gmwpDCSecond {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF_conv : Convex ℝ F) (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F)
    (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) :
    ConvexOn ℝ univ (fun x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦
      gmwpDCSecond F x a) :=
  convexOn_univ_sum Finset.univ fun i _ ↦ by
    split_ifs with h
    · exact convexOn_univ_finset_sup' h fun j _ ↦ convexOn_univ_sum (Finset.univ.erase j)
        fun s _ ↦ convexOn_univ_coord_gauge_sub hF_conv hF_int s (a i)
    · exact convexOn_const 0 convex_univ
end GMWP

/-! ### Optimal value, global solutions, and local solutions of GMWP -/

section OptValExplicit
variable {n m : ℕ} (F : Set (EuclideanSpace ℝ (Fin n))) {k : ℕ}
  (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)))
/-- Optimal value function $\mathcal{V}(a) = \inf_{x \in (\mathbb{R}^n)^k} f(x, a)$ of GMWP. -/
noncomputable def gmwpOptVal : ℝ :=
  ⨅ x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)), gmwpObj F x a
theorem gmwpOptVal_def : gmwpOptVal (k := k) F a =
    ⨅ x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)), gmwpObj F x a := rfl
/-- Boundedness below of the range of $x \mapsto f(x, a)$ in $\mathbb{R}$. -/
theorem bddBelow_range_gmwpObj :
    BddBelow (range fun x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ gmwpObj F x a) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact gmwpObj_nonneg F x a⟩
/-- Nonnegativity of the GMWP optimal value $\mathcal{V}(a) \ge 0$. -/
theorem gmwpOptVal_nonneg : 0 ≤ gmwpOptVal (k := k) F a :=
  Real.iInf_nonneg fun x ↦ gmwpObj_nonneg F x a
/-- Identification of `paramOptValEReal (gmwpObj F) a` with `(gmwpOptVal F a : EReal)`. -/
theorem paramOptValEReal_gmwpObj :
    paramOptValEReal (gmwpObj (k := k) F) a = (gmwpOptVal (k := k) F a : EReal) :=
  paramOptValEReal_eq_coe_ciInf (bddBelow_range_gmwpObj (k := k) F a)
end OptValExplicit

/-- Every facility configuration $x$ satisfies $\mathcal{V}(a) \le f(x, a)$. -/
theorem gmwpOptVal_le {n k m : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)))
    (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) :
    gmwpOptVal (k := k) F a ≤ gmwpObj F x a :=
  ciInf_le (bddBelow_range_gmwpObj (k := k) F a) x
/-- Greatest-lower-bound property of `gmwpOptVal F a`. -/
theorem le_gmwpOptVal {n k m : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    {a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))} {c : ℝ}
    (hc : ∀ x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)), c ≤ gmwpObj F x a) :
    c ≤ gmwpOptVal (k := k) F a := le_ciInf hc

section GMWPSolutions
variable {n k m : ℕ}

section ExplicitSolutionDefs
variable (F : Set (EuclideanSpace ℝ (Fin n)))
  (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)))
  (x₀ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)))
/-- Global optimal solution set $S(a) = \{ y \in (\mathbb{R}^n)^k \mid f(y, a) = \mathcal{V}(a)
\}$. -/
def gmwpGlobalSol : Set (PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))) :=
  {y | gmwpObj F y a = gmwpOptVal (k := k) F a}
theorem gmwpGlobalSol_def :
    gmwpGlobalSol (k := k) F a = {y | gmwpObj F y a = gmwpOptVal (k := k) F a} := rfl
/-- Agreement between `gmwpGlobalSol F` and `paramGlobalSol (gmwpObj F)`. -/
theorem gmwpGlobalSol_eq_paramGlobalSol :
    gmwpGlobalSol (k := k) F a = paramGlobalSol (gmwpObj (k := k) F) a := by
  ext y
  rw [gmwpGlobalSol_def, mem_ofPred_eq,
    mem_paramGlobalSol_iff_eq_ciInf (bddBelow_range_gmwpObj (k := k) F a), gmwpOptVal_def]
/-- Local optimal solution predicate for GMWP at $a$. -/
def IsGMWPLocalMin : Prop := ∃ ε > 0, ∀ x ∈ Metric.ball x₀ ε, gmwpObj F x₀ a ≤ gmwpObj F x a
theorem isGMWPLocalMin_def :
    IsGMWPLocalMin F a x₀ = (∃ ε > 0, ∀ x ∈ Metric.ball x₀ ε, gmwpObj F x₀ a ≤ gmwpObj F x a) :=
  rfl
/-- Strict local optimal solution predicate for GMWP at $a$. -/
def IsGMWPStrictLocalMin : Prop :=
  ∃ ε > 0, ∀ x ∈ Metric.ball x₀ ε, x ≠ x₀ → gmwpObj F x₀ a < gmwpObj F x a
theorem isGMWPStrictLocalMin_def : IsGMWPStrictLocalMin F a x₀ =
    (∃ ε > 0, ∀ x ∈ Metric.ball x₀ ε, x ≠ x₀ → gmwpObj F x₀ a < gmwpObj F x a) := rfl
/-- Local optimal solution set $S_{\mathrm{loc}}(a)$ of GMWP. -/
def gmwpLocalSol : Set (PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))) :=
  {y | IsGMWPLocalMin F a y}
theorem gmwpLocalSol_def : gmwpLocalSol (k := k) F a = {y | IsGMWPLocalMin F a y} := rfl
end ExplicitSolutionDefs

section ImplicitSolutionVars
variable {F : Set (EuclideanSpace ℝ (Fin n))}
  {a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))}
  {x₀ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))}
@[simp, grind =] theorem mem_gmwpGlobalSol_iff : x₀ ∈ gmwpGlobalSol F a ↔
    ∀ x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)), gmwpObj F x₀ a ≤ gmwpObj F x a := by
  rw [gmwpGlobalSol_eq_paramGlobalSol, mem_paramGlobalSol_iff]
/-- Every global optimal solution $x_0 \in S(a)$ attains $f(x_0, a) = \mathcal{V}(a)$. -/
theorem gmwpObj_eq_gmwpOptVal_of_mem (hx₀ : x₀ ∈ gmwpGlobalSol F a) :
    gmwpObj F x₀ a = gmwpOptVal (k := k) F a := hx₀
@[simp, grind =] theorem isGMWPLocalMin_iff :
    IsGMWPLocalMin F a x₀ ↔ ∃ ε > 0, ∀ x ∈ Metric.ball x₀ ε, gmwpObj F x₀ a ≤ gmwpObj F x a :=
  Iff.rfl
/-- Equivalence between `IsGMWPLocalMin F a x₀` and `IsLocalMin (fun x ↦ gmwpObj F x a) x₀`. -/
theorem isGMWPLocalMin_iff_isLocalMin :
    IsGMWPLocalMin F a x₀ ↔ IsLocalMin (fun x ↦ gmwpObj F x a) x₀ := by
  rw [isGMWPLocalMin_iff, IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
  simp only [Metric.mem_ball]
@[simp, grind =] theorem isGMWPStrictLocalMin_iff : IsGMWPStrictLocalMin F a x₀ ↔
    ∃ ε > 0, ∀ x ∈ Metric.ball x₀ ε, x ≠ x₀ → gmwpObj F x₀ a < gmwpObj F x a := Iff.rfl
/-- Punctured-neighborhood filter characterization of `IsGMWPStrictLocalMin F a x₀`. -/
theorem isGMWPStrictLocalMin_iff_eventually_nhdsNE :
    IsGMWPStrictLocalMin F a x₀ ↔ ∀ᶠ x in 𝓝[≠] x₀, gmwpObj F x₀ a < gmwpObj F x a := by
  rw [isGMWPStrictLocalMin_iff, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  simp only [Metric.mem_ball, mem_compl_iff, mem_singleton_iff]
/-- Every strict local optimal solution of GMWP is a local optimal solution. -/
theorem IsGMWPStrictLocalMin.isGMWPLocalMin (h : IsGMWPStrictLocalMin F a x₀) :
    IsGMWPLocalMin F a x₀ := by
  obtain ⟨ε, hε, hlt⟩ := h
  exact ⟨ε, hε, fun x hx ↦ if hxx : x = x₀ then hxx ▸ le_rfl else (hlt x hx hxx).le⟩
@[simp, grind =] theorem mem_gmwpLocalSol_iff : x₀ ∈ gmwpLocalSol F a ↔ IsGMWPLocalMin F a x₀ :=
  Iff.rfl
end ImplicitSolutionVars

/-- Global optimal solutions are local optimal solutions: $S(a) \subseteq S_{\mathrm{loc}}(a)$. -/
theorem gmwpGlobalSol_subset_gmwpLocalSol (F : Set (EuclideanSpace ℝ (Fin n)))
    (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) :
    gmwpGlobalSol (k := k) F a ⊆ gmwpLocalSol (k := k) F a :=
  fun _ hx₀ ↦ ⟨1, zero_lt_one, fun x _ ↦ mem_gmwpGlobalSol_iff.mp hx₀ x⟩

/-! ### Attraction sets, natural clustering, and facility removal -/

section ExplicitClusterDefs
variable (F : Set (EuclideanSpace ℝ (Fin n)))
  (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)))
  (x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))) (j : Fin k)
/-- Attraction set $A[x^j]$ of facility $j$ with respect to $A = \mathrm{range}(a)$. -/
def attractionSet : Set (EuclideanSpace ℝ (Fin n)) :=
  {p ∈ range a | gauge F (x j - p) = minFacilityGauge F x p}
theorem attractionSet_def :
    attractionSet F a x j = {p ∈ range a | gauge F (x j - p) = minFacilityGauge F x p} := rfl
/-- Every attraction set $A[x^j]$ is contained in $\mathrm{range}(a)$. -/
theorem attractionSet_subset_range : attractionSet F a x j ⊆ range a := fun _ hp ↦ hp.1
/-- Every attraction set $A[x^j]$ is finite. -/
theorem attractionSet_finite : (attractionSet F a x j).Finite :=
  (finite_range a).subset (attractionSet_subset_range F a x j)
/-- Facility $x^j$ is attractive with respect to $A = \mathrm{range}(a)$ if $A[x^j]$ is nonempty. -/
def IsAttractive : Prop := (attractionSet F a x j).Nonempty
theorem isAttractive_def : IsAttractive F a x j = (attractionSet F a x j).Nonempty := rfl
end ExplicitClusterDefs

/-- Natural clustering $\{A^1, \dots, A^k\}$ of $A = \mathrm{range}(a)$ associated with $x$. -/
noncomputable def naturalCluster (F : Set (EuclideanSpace ℝ (Fin n)))
    (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)))
    (x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)))
    (j : Fin k) : Set (EuclideanSpace ℝ (Fin n)) :=
  {p ∈ range a \ ⋃ (q : Fin k) (_ : q < j), naturalCluster F a x q |
    gauge F (x j - p) = minFacilityGauge F x p}
termination_by j.val
theorem naturalCluster_def (F : Set (EuclideanSpace ℝ (Fin n)))
    (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)))
    (x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))) (j : Fin k) :
    naturalCluster F a x j =
      {p ∈ range a \ ⋃ (q : Fin k) (_ : q < j), naturalCluster F a x q |
        gauge F (x j - p) = minFacilityGauge F x p} := by rw [naturalCluster]

section ImplicitClusterVars
variable {F : Set (EuclideanSpace ℝ (Fin n))}
  {a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))}
  {x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))} {j : Fin k}
@[simp, grind =] theorem mem_attractionSet_iff {p : EuclideanSpace ℝ (Fin n)} :
    p ∈ attractionSet F a x j ↔ p ∈ range a ∧ gauge F (x j - p) = minFacilityGauge F x p := Iff.rfl
@[simp, grind =] theorem isAttractive_iff :
    IsAttractive F a x j ↔ (attractionSet F a x j).Nonempty := Iff.rfl
/-- Index characterization of attractiveness. -/
theorem isAttractive_iff_exists_index :
    IsAttractive F a x j ↔ ∃ i : Fin m, gauge F (x j - a i) = minFacilityGauge F x (a i) :=
  ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨a i, mem_range_self i, hi⟩⟩
end ImplicitClusterVars

section ExplicitClusterProps
variable (F : Set (EuclideanSpace ℝ (Fin n)))
  (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)))
  (x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)))
/-- Set-difference identity $A^j = A[x^j] \setminus \bigcup_{q < j} A^q$. -/
theorem naturalCluster_eq_sdiff (j : Fin k) : naturalCluster F a x j =
    attractionSet F a x j \ ⋃ (q : Fin k) (_ : q < j), naturalCluster F a x q := by
  ext p; rw [naturalCluster_def]; simp only [mem_ofPred_eq, Set.mem_sdiff, mem_attractionSet_iff]
  tauto
/-- Every natural cluster $A^j$ is contained in $A[x^j]$. -/
theorem naturalCluster_subset_attractionSet (j : Fin k) :
    naturalCluster F a x j ⊆ attractionSet F a x j :=
  naturalCluster_eq_sdiff F a x j ▸ Set.sdiff_subset
end ExplicitClusterProps

@[simp, grind =] theorem mem_naturalCluster_iff {F : Set (EuclideanSpace ℝ (Fin n))}
    {a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))}
    {x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))}
    {j : Fin k} {p : EuclideanSpace ℝ (Fin n)} :
    p ∈ naturalCluster F a x j ↔
      p ∈ attractionSet F a x j ∧ ∀ q : Fin k, q < j → p ∉ attractionSet F a x q := by
  classical
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [naturalCluster_eq_sdiff, Set.mem_sdiff, mem_iUnion₂]
    refine and_congr_right fun _ ↦ ?_; push Not
    refine ⟨fun h q hqj hpq ↦ ?_, fun h q hqj hpq ↦ h q hqj ((ih q hqj).mp hpq).1⟩
    let S : Finset (Fin k) := Finset.univ.filter fun r ↦ r < j ∧ p ∈ attractionSet F a x r
    have hSne : S.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqj, hpq⟩⟩
    let q₀ : Fin k := S.min' hSne
    obtain ⟨_, hq₀_lt, hq₀_att⟩ := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    refine h q₀ hq₀_lt ((ih q₀ hq₀_lt).mpr ⟨hq₀_att, fun r hrq₀ hr_att ↦ ?_⟩)
    exact (Finset.min'_le S r
      (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrq₀.trans hq₀_lt, hr_att⟩)).not_gt hrq₀
/-- The natural clusters $\{A^1, \dots, A^k\}$ are pairwise disjoint. -/
theorem pairwise_disjoint_naturalCluster (F : Set (EuclideanSpace ℝ (Fin n)))
    (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)))
    (x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))) :
    Pairwise (Function.onFun Disjoint (naturalCluster F a x)) := by
  intro j₁ j₂ hj; dsimp only [Function.onFun]; rw [Set.disjoint_left]
  intro p hp₁ hp₂; rw [mem_naturalCluster_iff] at hp₁ hp₂
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · exact hp₂.2 j₁ hlt hp₁.1
  · exact hp₁.2 j₂ hgt hp₂.1
/-- For $k \ge 1$, $\bigcup_{j \in J} A^j = \mathrm{range}(a)$. -/
theorem iUnion_naturalCluster_eq_range (F : Set (EuclideanSpace ℝ (Fin n)))
    (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)))
    (x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))) (hk : 1 ≤ k) :
    (⋃ j : Fin k, naturalCluster F a x j) = range a := by
  classical
  refine Subset.antisymm (iUnion_subset fun j ↦ (naturalCluster_subset_attractionSet F a x j).trans
    (attractionSet_subset_range F a x j)) fun p hp ↦ ?_
  obtain ⟨j, hj⟩ := exists_eq_minFacilityGauge F x p hk
  let S : Finset (Fin k) := Finset.univ.filter fun q ↦ p ∈ attractionSet F a x q
  have hSne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp, hj⟩⟩
  let j₀ : Fin k := S.min' hSne
  have hj₀_att : p ∈ attractionSet F a x j₀ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  refine mem_iUnion.mpr ⟨j₀, mem_naturalCluster_iff.mpr ⟨hj₀_att, fun q hqj₀ hq_att ↦ ?_⟩⟩
  exact (Finset.min'_le S q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq_att⟩)).not_gt hqj₀
/-- Facility-removal operator $x^{-j} \in (\mathbb{R}^n)^k$ deleting the $j$-th center. -/
def removeFacility (j : Fin (k + 1))
    (x : PiLp 2 (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin n))) :
    PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) := WithLp.toLp 2 (j.removeNth x)
theorem removeFacility_def (j : Fin (k + 1))
    (x : PiLp 2 (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin n))) :
    removeFacility j x = WithLp.toLp 2 (j.removeNth x) := rfl
@[simp, grind =] theorem removeFacility_apply (j : Fin (k + 1))
    (x : PiLp 2 (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin n))) (q : Fin k) :
    removeFacility j x q = x (j.succAbove q) := rfl
/-- Deleting a non-attractive facility $x^j$ from $k + 1 \ge 2$ facilities leaves $f(x, a)$
unchanged: $f(x^{-j}, a) = f(x, a)$. -/
theorem gmwpObj_removeFacility_eq {F : Set (EuclideanSpace ℝ (Fin n))}
    {a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))}
    {x : PiLp 2 (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin n))}
    {j : Fin (k + 1)} (hk : 1 ≤ k) (hnatt : ¬ IsAttractive F a x j) :
    gmwpObj F (removeFacility j x) a = gmwpObj F x a := by
  rw [gmwpObj_def, gmwpObj_def]
  refine Finset.sum_congr rfl fun i _ ↦ le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := exists_eq_minFacilityGauge F x (a i) (by omega)
    have hsj : s ≠ j := fun h_eq ↦ hnatt ⟨a i, mem_range_self i, h_eq ▸ hs⟩
    obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hsj
    exact (minFacilityGauge_le F _ (a i) q).trans_eq hs
  · exact le_minFacilityGauge hk fun q ↦ minFacilityGauge_le F x (a i) (j.succAbove q)
end GMWPSolutions

/-! ### Two-dimensional Euclidean non-vacuity benchmark -/

/-- Concrete intended-domain sanity check in $\mathbb{R}^2$: $\mathbb{B}[0; 1] \subseteq
\mathbb{R}^2$ simultaneously satisfies compactness, convexity, $0 \in \mathrm{int}(\mathbb{B}[0;
1])$, $\|\mathbb{B}[0; 1]\| = 1$, and $\|(\mathbb{B}[0; 1])^\circ\| = 1$. -/
theorem unitClosedBall_finTwo_benchmark :
    let F : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    IsCompact F ∧ Convex ℝ F ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior F ∧
      setNorm F = 1 ∧ setNorm (InnerProductSpace.oneSidedPolar F) = 1 := by
  dsimp only
  have h_cpt := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have h_conv := convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have h_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 zero_lt_one)
  have h_norm : setNorm (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = 1 := by
    refine le_antisymm ((setNorm_le_iff (nonempty_of_zero_mem_interior h_int)
      h_cpt.isBounded).mpr fun _ hx ↦ mem_closedBall_zero_iff.mp hx) ?_
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have he₀_mem : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_closedBall_zero_iff, he₀_norm]
    exact he₀_norm ▸ norm_le_setNorm h_cpt.isBounded he₀_mem
  have h_pol : setNorm (InnerProductSpace.oneSidedPolar
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) = 1 := by
    rw [InnerProductSpace.oneSidedPolar_closedBall zero_lt_one, inv_one]; exact h_norm
  exact ⟨h_cpt, h_conv, h_int, h_norm, h_pol⟩

end Papers.arxiv_2609_16703.MultiSourceWeber
