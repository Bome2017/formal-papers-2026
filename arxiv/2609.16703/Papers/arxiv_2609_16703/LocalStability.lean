module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. H. Hai, V. S. T. Long, N. M. Nam, and
   N. D. Yen, "Stability Analysis of Generalized Multi-Source Weber Problems",
   arXiv:2609.16703 (v1), https://arxiv.org/abs/2609.16703v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2609_16703.GlobalStability

/-!
# Stability Analysis of Local Solution Mappings for Generalized Multi-Source Weber Problems

Inner semicontinuity criteria for the local optimal solution mapping of the generalized
multi-source Weber problem (GMWP), non-necessity of strict local optimality on one-dimensional
interval solutions, strict convexity of sums of Minkowski gauges at non-collinear demand points,
and clustering-based inner semicontinuity under pairwise disjoint attraction sets from N. H. Hai,
V. S. T. Long, N. M. Nam, and N. D. Yen, *Stability Analysis of Generalized Multi-Source Weber
Problems* (`arXiv:2609.16703v1`).

## Main declarations

- `MultiSourceWeber.mem_setValuedGraph_gmwpLocalSol_iff`,
  `MultiSourceWeber.exists_nhds_ball_isMinOn_closedBall_of_strictLocalMin`,
  `MultiSourceWeber.isInnerSemicontinuousAt_localSol_of_strictLocalMin`,
  `MultiSourceWeber.isInnerSemicontinuousAt_gmwpLocalSol_of_isGMWPStrictLocalMin`: graph
  characterization of $S_{\mathrm{loc}}$, parametric perturbation of strict local minimizers on
  proper metric spaces, and inner semicontinuity at strict local optimal solutions of GMWP.
- `MultiSourceWeber.ex53BaseData`, `MultiSourceWeber.ex53Witness`,
  `MultiSourceWeber.gmwpObj_ex53_twoPoint_eq`, `MultiSourceWeber.gmwpOptVal_ex53_twoPoint_eq`,
  `MultiSourceWeber.gmwpGlobalSol_ex53_twoPoint_eq`, `MultiSourceWeber.gmwpOptVal_ex53BaseData`,
  `MultiSourceWeber.gmwpGlobalSol_ex53BaseData_eq`,
  `MultiSourceWeber.not_isGMWPStrictLocalMin_of_mem_ex53BaseData`,
  `MultiSourceWeber.ex53Witness_mem_gmwpLocalSol`,
  `MultiSourceWeber.not_isGMWPStrictLocalMin_ex53Witness`,
  `MultiSourceWeber.isInnerSemicontinuousAt_gmwpLocalSol_ex53`: $1$-dimensional $2$-demand
  benchmark showing strict local optimality is not necessary for inner semicontinuity.
- `MultiSourceWeber.strictConvexOn_iff_Ioo`, `MultiSourceWeber.strictConvex_iff_Ioo`,
  `MultiSourceWeber.exists_pos_smul_eq_of_gauge_add_eq`,
  `MultiSourceWeber.strictConvexOn_finset_sum_gauge_sub`,
  `MultiSourceWeber.strictConvexOn_sum_gauge_sub`,
  `MultiSourceWeber.strictConvexOn_finset_point_sum_gauge_sub`: strict convexity characterizations,
  positive-ray alignment under gauge additivity, and strict convexity of sums of Minkowski gauges.
- `MultiSourceWeber.activeFacilities`,
  `MultiSourceWeber.isInnerSemicontinuousAt_gmwpLocalSol_of_disjoint_nonCollinear_or_singleton`,
  `MultiSourceWeber.isInnerSemicontinuousAt_gmwpLocalSol_of_disjoint_nonCollinear`,
  `MultiSourceWeber.isGMWPStrictLocalMin_of_disjoint_nonCollinear_of_forall_isAttractive`: active
  facility set $\widehat{J}$, clustering inner semicontinuity, and strict local optimality when
  $\widehat{J} = J$.

## Source correspondence

Source preprint: `arXiv:2609.16703v1` (`HLNY-GMWP-260915.tex`, Section 5, `\label{sec5}`).

- `\label{deflocalsolutionmapping}`, `\label{localsolutionfunction}`, `\label{thm:LSC_local}`:
  `mem_setValuedGraph_gmwpLocalSol_iff`, `exists_nhds_ball_isMinOn_closedBall_of_strictLocalMin`,
  `isInnerSemicontinuousAt_localSol_of_strictLocalMin`,
  `isInnerSemicontinuousAt_gmwpLocalSol_of_isGMWPStrictLocalMin`.
- `\label{ex:ISC_non_strict}`: `ex53BaseData`, `ex53Witness`, `gmwpObj_ex53_twoPoint_eq`,
  `gmwpOptVal_ex53_twoPoint_eq`, `gmwpGlobalSol_ex53_twoPoint_eq`, `gmwpOptVal_ex53BaseData`,
  `gmwpGlobalSol_ex53BaseData_eq`, `not_isGMWPStrictLocalMin_of_mem_ex53BaseData`,
  `ex53Witness_mem_gmwpLocalSol`, `not_isGMWPStrictLocalMin_ex53Witness`,
  `isInnerSemicontinuousAt_gmwpLocalSol_ex53`.
- `\label{strictlyconvexfuntion}`, `\label{lemmaNam}`, `\label{phi_z}`: `strictConvexOn_iff_Ioo`,
  `strictConvex_iff_Ioo`, `exists_pos_smul_eq_of_gauge_add_eq`,
  `strictConvexOn_finset_sum_gauge_sub`, `strictConvexOn_sum_gauge_sub`,
  `strictConvexOn_finset_point_sum_gauge_sub`.
- `\label{main_result_3}`, `\label{ineq:strict_attraction}`, `\label{ineq:strict_attraction1}`:
  `activeFacilities`,
  `isInnerSemicontinuousAt_gmwpLocalSol_of_disjoint_nonCollinear_or_singleton`,
  `isInnerSemicontinuousAt_gmwpLocalSol_of_disjoint_nonCollinear`,
  `isGMWPStrictLocalMin_of_disjoint_nonCollinear_of_forall_isAttractive`.
-/

@[expose] public section

open Filter Set
open scoped Pointwise Topology

namespace Papers.arxiv_2609_16703.MultiSourceWeber

/-! ### Local solution mapping and parametric perturbation of strict local minimizers -/

/-- Graph membership characterization for the local optimal solution mapping $S_{\mathrm{loc}}$. -/
@[grind =] theorem mem_setValuedGraph_gmwpLocalSol_iff {n k m : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))}
    {x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))} :
    (a, x) ∈ setValuedGraph (gmwpLocalSol F) ↔ IsGMWPLocalMin F a x := Iff.rfl

/-- Parametric perturbation on a proper metric space: if $g \colon X \times P \to \mathbb{R}$ is
jointly continuous and $x_0$ is a strict minimizer of $g(\cdot, a_0)$ on $\mathbb{B}(x_0;
\varepsilon)$, then for $r \in (0, \varepsilon)$ and $a$ near $a_0$, $g(\cdot, a)$ attains a
minimum on $\mathbb{B}[x_0; r]$ inside $\mathbb{B}(x_0; r)$. -/
theorem exists_nhds_ball_isMinOn_closedBall_of_strictLocalMin {X P : Type*}
    [MetricSpace X] [ProperSpace X] [TopologicalSpace P] {g : X → P → ℝ} {a₀ : P} {x₀ : X}
    (hg : Continuous (Function.uncurry g)) {ε r : ℝ} (hr_pos : 0 < r) (hr_lt : r < ε)
    (hstrict : ∀ x ∈ Metric.ball x₀ ε, x ≠ x₀ → g x₀ a₀ < g x a₀) :
    ∃ U ∈ 𝓝 a₀, ∀ a ∈ U,
      ∃ x ∈ Metric.ball x₀ r, IsMinOn (fun y ↦ g y a) (Metric.closedBall x₀ r) x := by
  classical
  let K : Set X := Metric.closedBall x₀ r \ Metric.ball x₀ r
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall x₀ r).inter_right Metric.isOpen_ball.isClosed_compl
  have hpsi_open : IsOpen ((fun q : X × P ↦ g x₀ q.2 - g q.1 q.2) ⁻¹' Iio 0) :=
    isOpen_Iio.preimage ((hg.comp (continuous_const.prodMk continuous_snd)).sub hg)
  have hex : ∀ y : X, ∃ O : Set X, ∃ U' : Set P, y ∈ K →
      IsOpen O ∧ y ∈ O ∧ IsOpen U' ∧ a₀ ∈ U' ∧ ∀ y' ∈ O, ∀ a ∈ U', g x₀ a < g y' a := fun y ↦ by
    by_cases hy : y ∈ K
    · have hy_ne : y ≠ x₀ := fun h_eq ↦ hy.2 (h_eq ▸ Metric.mem_ball_self hr_pos)
      obtain ⟨O, U', hO, hU', hyO, ha₀U', hprod⟩ := isOpen_prod_iff.mp hpsi_open y a₀
        (sub_neg.mpr (hstrict y (Metric.closedBall_subset_ball hr_lt hy.1) hy_ne))
      exact ⟨O, U', fun _ ↦ ⟨hO, hyO, hU', ha₀U',
        fun y' hy' a ha ↦ sub_neg.mp (hprod (mk_mem_prod hy' ha))⟩⟩
    · exact ⟨univ, univ, fun h ↦ (hy h).elim⟩
  choose O U' hOU' using hex
  obtain ⟨t, ht_sub, ht_fin, hcover⟩ := hK_cpt.elim_finite_subcover_image
    (fun y hy ↦ (hOU' y hy).1) (fun y hy ↦ mem_biUnion hy (hOU' y hy).2.1)
  refine ⟨⋂ y ∈ t, U' y, (biInter_mem ht_fin).mpr fun y hy ↦
    (hOU' y (ht_sub hy)).2.2.1.mem_nhds (hOU' y (ht_sub hy)).2.2.2.1, fun a ha ↦ ?_⟩
  obtain ⟨x_a, hx_a_cb, hx_a_min⟩ := (isCompact_closedBall x₀ r).exists_isMinOn
    ⟨x₀, Metric.mem_closedBall_self hr_pos.le⟩
    (hg.comp (continuous_id.prodMk continuous_const)).continuousOn
  refine ⟨x_a, by_contra fun hx_a_not_ball ↦ ?_, hx_a_min⟩
  obtain ⟨y, hyt, hx_a_O⟩ := mem_iUnion₂.mp (hcover ⟨hx_a_cb, hx_a_not_ball⟩)
  exact ((hOU' y (ht_sub hyt)).2.2.2.2 x_a hx_a_O a (mem_iInter₂.mp ha y hyt)).not_ge
    (hx_a_min (Metric.mem_closedBall_self hr_pos.le))

/-- Parametric inner semicontinuity of the local minimizer mapping on a proper metric space at a
strict local minimizer $(a_0, x_0)$. -/
theorem isInnerSemicontinuousAt_localSol_of_strictLocalMin {X P : Type*}
    [MetricSpace X] [ProperSpace X] [TopologicalSpace P] {g : X → P → ℝ} {a₀ : P} {x₀ : X}
    (hg : Continuous (Function.uncurry g))
    (hstrict : ∃ ε > 0, ∀ x ∈ Metric.ball x₀ ε, x ≠ x₀ → g x₀ a₀ < g x a₀) :
    IsInnerSemicontinuousAt (fun a ↦ {x | IsLocalMin (fun y ↦ g y a) x}) a₀ x₀ := by
  obtain ⟨ε, hε, hstrict_ε⟩ := hstrict
  rw [isInnerSemicontinuousAt_iff]; intro V hV hx₀V
  obtain ⟨δ, hδ, hball_V⟩ := Metric.isOpen_iff.mp hV x₀ hx₀V
  obtain ⟨U, hU, hmin⟩ := exists_nhds_ball_isMinOn_closedBall_of_strictLocalMin hg
    (lt_min (half_pos hε) (half_pos hδ)) ((min_le_left _ _).trans_lt (half_lt_self hε)) hstrict_ε
  refine ⟨U, hU, fun a ha ↦ ?_⟩
  obtain ⟨x_a, hx_a_ball, hx_a_min⟩ := hmin a ha
  exact ⟨x_a, hball_V (Metric.ball_subset_ball ((min_le_right _ _).trans (half_lt_self hδ).le)
    hx_a_ball), hx_a_min.isLocalMin (Metric.closedBall_mem_nhds_of_mem hx_a_ball)⟩

/-- If $x_0$ is a strict local optimal solution of GMWP at $a_0$ for compact convex $F \subseteq
\mathbb{R}^n$ with $0 \in \mathrm{int}(F)$, then $S_{\mathrm{loc}}$ is inner semicontinuous at
$(a_0, x_0)$. -/
theorem isInnerSemicontinuousAt_gmwpLocalSol_of_isGMWPStrictLocalMin {n k m : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF_cpt : IsCompact F) (hF_conv : Convex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F)
    {a₀ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))}
    {x₀ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))}
    (hx₀ : IsGMWPStrictLocalMin F a₀ x₀) :
    IsInnerSemicontinuousAt (gmwpLocalSol (k := k) F) a₀ x₀ := by
  have heq : gmwpLocalSol (k := k) (m := m) F =
      fun a ↦ {x | IsLocalMin (fun y ↦ gmwpObj F y a) x} := by
    ext a x; rw [mem_gmwpLocalSol_iff, isGMWPLocalMin_iff_isLocalMin, mem_ofPred_eq]
  rw [heq]
  exact isInnerSemicontinuousAt_localSol_of_strictLocalMin
    (continuous_uncurry_gmwpObj hF_cpt hF_conv hF_int) (isGMWPStrictLocalMin_iff.mp hx₀)

/-! ### Non-necessity of strict local optimality for inner semicontinuity -/

/-- Base $2$-point demand configuration $\bar{a} = (-1, 1)$ in $(\mathbb{R}^1)^2$. -/
def ex53BaseData : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) :=
  WithLp.toLp 2 ![euc1 (-1), euc1 1]
theorem ex53BaseData_def : ex53BaseData = WithLp.toLp 2 ![euc1 (-1), euc1 1] := rfl
@[simp, grind =] theorem ex53BaseData_zero : ex53BaseData 0 = euc1 (-1) := rfl
@[simp, grind =] theorem ex53BaseData_one : ex53BaseData 1 = euc1 1 := rfl
/-- Boundary local solution witness $\bar{x} = 1$ in $(\mathbb{R}^1)^1$. -/
def ex53Witness : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)) := WithLp.toLp 2 ![euc1 1]
theorem ex53Witness_def : ex53Witness = WithLp.toLp 2 ![euc1 1] := rfl
@[simp, grind =] theorem ex53Witness_zero : ex53Witness 0 = euc1 1 := rfl

private lemma norm_fin1_eq_abs' (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [← sq_eq_sq₀ (norm_nonneg v) (abs_nonneg (v 0)), PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_one, Real.norm_eq_abs]
private lemma norm_piLp_fin1_fin1 (x : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1))) :
    ‖x‖ = |x 0 0| := by
  rw [← sq_eq_sq₀ (norm_nonneg x) (abs_nonneg (x 0 0)), PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_one, norm_fin1_eq_abs']

/-- Formula $f(x, a) = |x - a^1| + |x - a^2|$ for $1$-facility, $2$-demand $1$-dimensional GMWP. -/
theorem gmwpObj_ex53_twoPoint_eq (x : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)))
    (a : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))) :
    gmwpObj ex44UnitBall x a = |x 0 0 - a 0 0| + |x 0 0 - a 1 0| := by
  rw [ex44UnitBall_def, gmwpObj_closedBall_one x a (by decide) (by decide), Fin.sum_univ_two]
  have hu : (Finset.univ : Finset (Fin 1)) = {0} := rfl
  simp only [hu, Finset.inf'_singleton, norm_fin1_eq_abs', PiLp.sub_apply]

private lemma abs_sub_add_abs_sub_eq_iff {t u v : ℝ} (huv : u ≤ v) :
    |t - u| + |t - v| = v - u ↔ t ∈ Icc u v := by
  refine ⟨fun heq ↦ ⟨by_contra fun htu ↦ ?_, by_contra fun htv ↦ ?_⟩, fun ⟨hu, hv⟩ ↦ ?_⟩
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at heq; linarith
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at heq; linarith
  · rw [abs_of_nonneg (by linarith), abs_sub_comm t v, abs_of_nonneg (by linarith)]; ring

/-- Optimal value $\mathcal{V}(a) = |a^1 - a^2|$ for $1$-facility, $2$-demand $1$-dimensional
GMWP. -/
theorem gmwpOptVal_ex53_twoPoint_eq (a : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))) :
    gmwpOptVal (k := 1) ex44UnitBall a = |a 0 0 - a 1 0| := by
  refine le_antisymm ?_ (le_gmwpOptVal fun x ↦ ?_)
  · refine (gmwpOptVal_le ex44UnitBall (WithLp.toLp 2 ![a 0]) a).trans_eq ?_
    rw [gmwpObj_ex53_twoPoint_eq]; change |a 0 0 - a 0 0| + |a 0 0 - a 1 0| = _
    rw [sub_self, abs_zero, zero_add]
  · rw [gmwpObj_ex53_twoPoint_eq]
    simpa only [sub_add_sub_cancel, abs_sub_comm (a 0 0) (x 0 0)] using
      abs_add_le (a 0 0 - x 0 0) (x 0 0 - a 1 0)

/-- For $a^1 \le a^2$, the global solution set of $1$-facility, $2$-demand $1$-dimensional GMWP is
$[a^1, a^2]$. -/
theorem gmwpGlobalSol_ex53_twoPoint_eq
    {a : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))} (ha : a 0 0 ≤ a 1 0)
    (x : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1))) :
    x ∈ gmwpGlobalSol (k := 1) ex44UnitBall a ↔ x 0 0 ∈ Icc (a 0 0) (a 1 0) := by
  rw [gmwpGlobalSol_def, mem_ofPred_eq, gmwpObj_ex53_twoPoint_eq, gmwpOptVal_ex53_twoPoint_eq,
    abs_sub_comm (a 0 0) (a 1 0), abs_of_nonneg (sub_nonneg.mpr ha), abs_sub_add_abs_sub_eq_iff ha]

/-- Optimal value $\mathcal{V}(\bar{a}) = 2$ for $\bar{a} = (-1, 1)$. -/
theorem gmwpOptVal_ex53BaseData : gmwpOptVal (k := 1) ex44UnitBall ex53BaseData = 2 := by
  rw [gmwpOptVal_ex53_twoPoint_eq, ex53BaseData_zero, ex53BaseData_one, euc1_apply, euc1_apply]
  norm_num

/-- Global optimal solution set $S(\bar{a}) = [-1, 1]$ at $\bar{a} = (-1, 1)$. -/
theorem gmwpGlobalSol_ex53BaseData_eq (x : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1))) :
    x ∈ gmwpGlobalSol (k := 1) ex44UnitBall ex53BaseData ↔ x 0 0 ∈ Icc (-1 : ℝ) 1 :=
  gmwpGlobalSol_ex53_twoPoint_eq (by simp) x

/-- Every $x \in [-1, 1]$ belongs to $S_{\mathrm{loc}}(\bar{a})$ and is not a strict local optimal
solution at $\bar{a} = (-1, 1)$. -/
theorem not_isGMWPStrictLocalMin_of_mem_ex53BaseData
    {x : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1))} (hx : x 0 0 ∈ Icc (-1 : ℝ) 1) :
    x ∈ gmwpLocalSol (k := 1) ex44UnitBall ex53BaseData ∧
      ¬ IsGMWPStrictLocalMin ex44UnitBall ex53BaseData x := by
  have hx_glob := (gmwpGlobalSol_ex53BaseData_eq x).mpr hx
  refine ⟨gmwpGlobalSol_subset_gmwpLocalSol ex44UnitBall ex53BaseData hx_glob, fun hstrict ↦ ?_⟩
  obtain ⟨ε, hε, hlt⟩ := isGMWPStrictLocalMin_iff.mp hstrict
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  let t : ℝ := if x 0 0 ≤ 0 then x 0 0 + δ else x 0 0 - δ
  let y : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)) := WithLp.toLp 2 ![euc1 t]
  have hy_val : y 0 0 = t := rfl
  have hy_mem_Icc : y 0 0 ∈ Icc (-1 : ℝ) 1 := by
    rw [hy_val]; dsimp only [t]; split_ifs with hx0
    · exact ⟨by linarith [hx.1], by linarith⟩
    · exact ⟨by linarith, by linarith [hx.2]⟩
  have hy_diff : |y 0 0 - x 0 0| = δ := by
    rw [hy_val]; dsimp only [t]; split_ifs with hx0
    · rw [add_sub_cancel_left, abs_of_pos hδ_pos]
    · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, norm_piLp_fin1_fin1, PiLp.sub_apply, PiLp.sub_apply, hy_diff]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hy_ne : y ≠ x := fun h_eq ↦ by
    have h0 : |y 0 0 - x 0 0| = 0 := by rw [h_eq, sub_self, abs_zero]
    linarith [hy_diff]
  have heq_obj : gmwpObj ex44UnitBall y ex53BaseData = gmwpObj ex44UnitBall x ex53BaseData := by
    rw [gmwpObj_eq_gmwpOptVal_of_mem ((gmwpGlobalSol_ex53BaseData_eq y).mpr hy_mem_Icc),
      gmwpObj_eq_gmwpOptVal_of_mem hx_glob]
  exact (hlt y hy_ball hy_ne).ne heq_obj.symm

/-- Local optimality $\bar{x} = 1 \in S_{\mathrm{loc}}(\bar{a})$ at $\bar{a} = (-1, 1)$. -/
theorem ex53Witness_mem_gmwpLocalSol :
    ex53Witness ∈ gmwpLocalSol (k := 1) ex44UnitBall ex53BaseData :=
  (not_isGMWPStrictLocalMin_of_mem_ex53BaseData ⟨by simp, by simp⟩).1
/-- Non-strictness of the local minimizer $\bar{x} = 1$ at $\bar{a} = (-1, 1)$. -/
theorem not_isGMWPStrictLocalMin_ex53Witness :
    ¬ IsGMWPStrictLocalMin ex44UnitBall ex53BaseData ex53Witness :=
  (not_isGMWPStrictLocalMin_of_mem_ex53BaseData ⟨by simp, by simp⟩).2

/-- Inner semicontinuity of $S_{\mathrm{loc}}$ at $(\bar{a}, \bar{x}) = ((-1, 1), 1)$, despite
$\bar{x}$ not being a strict local optimal solution. -/
theorem isInnerSemicontinuousAt_gmwpLocalSol_ex53 :
    IsInnerSemicontinuousAt (gmwpLocalSol (k := 1) ex44UnitBall) ex53BaseData ex53Witness := by
  rw [isInnerSemicontinuousAt_iff]; intro V hV hxV
  obtain ⟨ε, hε, hball_V⟩ := Metric.isOpen_iff.mp hV ex53Witness hxV
  let δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  let U : Set (PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))) :=
    {a | a 0 0 ∈ Ioo (-1 - δ) (-1 + δ) ∧ a 1 0 ∈ Ioo (1 - δ) (1 + δ)}
  have hc0 : Continuous (fun a : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) ↦ a 0 0) :=
    (PiLp.continuous_apply 2 _ 0).comp (PiLp.continuous_apply 2 _ 0)
  have hc1 : Continuous (fun a : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) ↦ a 1 0) :=
    (PiLp.continuous_apply 2 _ 0).comp (PiLp.continuous_apply 2 _ 1)
  have hU_open : IsOpen U := (isOpen_Ioo.preimage hc0).inter (isOpen_Ioo.preimage hc1)
  have ha₀U : ex53BaseData ∈ U :=
    ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  refine ⟨U, hU_open.mem_nhds ha₀U, fun a ha ↦ ?_⟩
  let y : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)) := WithLp.toLp 2 ![euc1 (a 1 0)]
  have hy_val : y 0 0 = a 1 0 := rfl
  have ha_ord : a 0 0 ≤ a 1 0 := by linarith [ha.1.2, ha.2.1, hδ_le_one]
  have hy_glob : y ∈ gmwpGlobalSol (k := 1) ex44UnitBall a :=
    (gmwpGlobalSol_ex53_twoPoint_eq ha_ord y).mpr ⟨by rw [hy_val]; exact ha_ord, by rw [hy_val]⟩
  refine ⟨y, hball_V ?_, gmwpGlobalSol_subset_gmwpLocalSol ex44UnitBall a hy_glob⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_piLp_fin1_fin1, PiLp.sub_apply, PiLp.sub_apply, hy_val,
    ex53Witness_zero, euc1_apply, abs_lt]
  exact ⟨by linarith [ha.2.1, hδ_lt_ε], by linarith [ha.2.2, hδ_lt_ε]⟩

/-! ### Strict convexity characterizations and sums of Minkowski gauges -/

/-- Open-interval characterization of `StrictConvexOn ℝ Ω φ` on a convex set $\Omega$. -/
theorem strictConvexOn_iff_Ioo {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {Ω : Set E} (hΩ : Convex ℝ Ω) {φ : E → ℝ} :
    StrictConvexOn ℝ Ω φ ↔ ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → ∀ t ∈ Ioo (0 : ℝ) 1,
      φ (t • x + (1 - t) • y) < t * φ x + (1 - t) * φ y := by
  refine ⟨fun h x hx y hy hxy t ht ↦ ?_, fun h ↦ ⟨hΩ, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩⟩
  · simpa only [smul_eq_mul] using h.2 hx hy hxy ht.1 (sub_pos.mpr ht.2) (add_sub_cancel t 1)
  · have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    subst hb_eq; simpa only [smul_eq_mul] using h x hx y hy hxy a ⟨ha, by linarith⟩

/-- Open-interval characterization of `StrictConvex ℝ Ω`. -/
theorem strictConvex_iff_Ioo {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {Ω : Set E} :
    StrictConvex ℝ Ω ↔
      ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → ∀ t ∈ Ioo (0 : ℝ) 1, t • x + (1 - t) • y ∈ interior Ω := by
  refine ⟨fun h x hx y hy hxy t ht ↦ h hx hy hxy ht.1 (sub_pos.mpr ht.2) (add_sub_cancel t 1),
    fun h x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
  subst hb_eq; exact h x hx y hy hxy a ⟨ha, by linarith⟩

/-- Positive-ray alignment under Minkowski gauge additivity: for compact strictly convex
$F \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(F)$, if $u \ne 0$, $v \ne 0$, and
$\rho_F(u + v) = \rho_F(u) + \rho_F(v)$, then $\alpha u = v$ for some $\alpha > 0$. -/
theorem exists_pos_smul_eq_of_gauge_add_eq {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF_cpt : IsCompact F) (hF_strict : StrictConvex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (hv : v ≠ 0)
    (hadd : gauge F (u + v) = gauge F u + gauge F v) : ∃ α : ℝ, 0 < α ∧ α • u = v := by
  have hF_conv : Convex ℝ F := hF_strict.convex
  have hru : 0 < gauge F u := (gauge_pos_iff_of_isCompact hF_cpt hF_int u).mpr hu
  have hrv : 0 < gauge F v := (gauge_pos_iff_of_isCompact hF_cpt hF_int v).mpr hv
  have hsum_pos : 0 < gauge F u + gauge F v := add_pos hru hrv
  let u' : EuclideanSpace ℝ (Fin n) := (gauge F u)⁻¹ • u
  let v' : EuclideanSpace ℝ (Fin n) := (gauge F v)⁻¹ • v
  have hu'_mem : u' ∈ F := (mem_iff_gauge_le_one hF_cpt.isClosed hF_conv hF_int u').mpr
    (by rw [gauge_smul_nonneg F (inv_nonneg.mpr hru.le), inv_mul_cancel₀ hru.ne'])
  have hv'_mem : v' ∈ F := (mem_iff_gauge_le_one hF_cpt.isClosed hF_conv hF_int v').mpr
    (by rw [gauge_smul_nonneg F (inv_nonneg.mpr hrv.le), inv_mul_cancel₀ hrv.ne'])
  let a : ℝ := gauge F u / (gauge F u + gauge F v)
  let b : ℝ := gauge F v / (gauge F u + gauge F v)
  have hab : a + b = 1 := by dsimp only [a, b]; rw [← add_div, div_self hsum_pos.ne']
  have hcombo : a • u' + b • v' = (gauge F u + gauge F v)⁻¹ • (u + v) := by
    have hau' : a • u' = (gauge F u + gauge F v)⁻¹ • u := by
      dsimp only [a, u']; rw [smul_smul]; congr 1; field_simp [hru.ne']
    have hbv' : b • v' = (gauge F u + gauge F v)⁻¹ • v := by
      dsimp only [b, v']; rw [smul_smul]; congr 1; field_simp [hrv.ne']
    rw [hau', hbv', ← smul_add]
  have hnot_int : a • u' + b • v' ∉ interior F := by
    rw [mem_interior_iff_gauge_lt_one hF_conv hF_int, hcombo,
      gauge_smul_nonneg F (inv_nonneg.mpr hsum_pos.le), hadd, inv_mul_cancel₀ hsum_pos.ne']
    exact lt_irrefl 1
  have heq_uv' :=
    hF_strict.eq hu'_mem hv'_mem (div_pos hru hsum_pos) (div_pos hrv hsum_pos) hab hnot_int
  refine ⟨gauge F v * (gauge F u)⁻¹, mul_pos hrv (inv_pos.mpr hru), ?_⟩
  rw [mul_smul, show (gauge F u)⁻¹ • u = u' from rfl, heq_uv', smul_inv_smul₀ hrv.ne' v]

/-- Finset-indexed strict convexity of sums of Minkowski gauges for non-collinear points. -/
theorem strictConvexOn_finset_sum_gauge_sub {n : ℕ} {ι : Type*} (s : Finset ι)
    {Ω F : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Convex ℝ Ω) (hF_cpt : IsCompact F)
    (hF_strict : StrictConvex ℝ F) (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F)
    {a : ι → EuclideanSpace ℝ (Fin n)} (hna : ¬ Collinear ℝ (a '' (s : Set ι))) :
    StrictConvexOn ℝ Ω (fun z ↦ ∑ i ∈ s, gauge F (z - a i)) := by
  have hF_conv : Convex ℝ F := hF_strict.convex
  rw [strictConvexOn_iff_Ioo hΩ]; intro x hx y hy hxy t ht
  have hlin_eq : ∀ p : EuclideanSpace ℝ (Fin n),
      (t • x + (1 - t) • y) - p = t • (x - p) + (1 - t) • (y - p) := fun p ↦ by
    calc (t • x + (1 - t) • y) - p = t • x + (1 - t) • y - (t + (1 - t)) • p := by
          rw [add_sub_cancel, one_smul]
      _ = t • (x - p) + (1 - t) • (y - p) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hterm_le : ∀ i ∈ s, gauge F ((t • x + (1 - t) • y) - a i) ≤
      t * gauge F (x - a i) + (1 - t) * gauge F (y - a i) := fun i _ ↦ by
    rw [hlin_eq (a i), ← gauge_smul_nonneg F ht.1.le, ← gauge_smul_nonneg F (sub_pos.mpr ht.2).le]
    exact gauge_add_le_of_zero_mem_interior hF_conv hF_int _ _
  have hsum_le : ∑ i ∈ s, gauge F ((t • x + (1 - t) • y) - a i) ≤
      t * ∑ i ∈ s, gauge F (x - a i) + (1 - t) * ∑ i ∈ s, gauge F (y - a i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum hterm_le
  refine hsum_le.lt_of_ne fun heq_sum ↦ hna ?_
  have heq_all : ∀ i ∈ s, gauge F ((t • x + (1 - t) • y) - a i) =
      t * gauge F (x - a i) + (1 - t) * gauge F (y - a i) := by
    by_contra hnot_all; push Not at hnot_all; obtain ⟨i₀, hi₀, hne₀⟩ := hnot_all
    have hlt_sum := Finset.sum_lt_sum hterm_le ⟨i₀, hi₀, (hterm_le i₀ hi₀).lt_of_ne hne₀⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hlt_sum
    exact hlt_sum.ne heq_sum
  rw [collinear_iff_exists_forall_eq_smul_vadd]; refine ⟨y, x - y, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  by_cases hxi : x = a i
  · exact ⟨1, by rw [← hxi, one_smul, vadd_eq_add, sub_add_cancel]⟩
  · by_cases hyi : y = a i
    · exact ⟨0, by rw [← hyi, zero_smul, zero_vadd]⟩
    · have hu_ne : t • (x - a i) ≠ 0 := smul_ne_zero ht.1.ne' (sub_ne_zero.mpr hxi)
      have hv_ne : (1 - t) • (y - a i) ≠ 0 :=
        smul_ne_zero (sub_pos.mpr ht.2).ne' (sub_ne_zero.mpr hyi)
      have hadd_i : gauge F (t • (x - a i) + (1 - t) • (y - a i)) =
          gauge F (t • (x - a i)) + gauge F ((1 - t) • (y - a i)) := by
        rw [← hlin_eq (a i), gauge_smul_nonneg F ht.1.le,
          gauge_smul_nonneg F (sub_pos.mpr ht.2).le]
        exact heq_all i (Finset.mem_coe.mp hi)
      obtain ⟨α, hα_pos, hα_eq⟩ :=
        exists_pos_smul_eq_of_gauge_add_eq hF_cpt hF_strict hF_int hu_ne hv_ne hadd_i
      let γ : ℝ := (1 - t) / (α * t)
      have hγ_pos : 0 < α * t := mul_pos hα_pos ht.1
      have hγ_rel : x - a i = γ • (y - a i) := by
        calc x - a i = (α * t)⁻¹ • ((α * t) • (x - a i)) := (inv_smul_smul₀ hγ_pos.ne' _).symm
          _ = (α * t)⁻¹ • ((1 - t) • (y - a i)) := by rw [mul_smul, hα_eq]
          _ = γ • (y - a i) := by rw [smul_smul]; congr 1; dsimp only [γ]; ring
      have hγ_ne_one : 1 - γ ≠ 0 := fun h0 ↦ hxy (by
        rw [(sub_eq_zero.mp h0).symm, one_smul] at hγ_rel; exact sub_left_inj.mp hγ_rel)
      have hcomb : (1 - γ) • a i = (x - y) + (1 - γ) • y := by
        rw [sub_smul, sub_smul, one_smul, one_smul, eq_add_of_sub_eq hγ_rel, smul_sub]; abel
      exact ⟨(1 - γ)⁻¹, by
        rw [← inv_smul_smul₀ hγ_ne_one (a i), hcomb, smul_add, inv_smul_smul₀ hγ_ne_one,
          vadd_eq_add]⟩

/-- For convex $\Omega \subseteq \mathbb{R}^n$, compact strictly convex $F \subseteq \mathbb{R}^n$
with $0 \in \mathrm{int}(F)$, and non-collinear $\{a^1, \dots, a^q\} \subseteq \mathbb{R}^n$, the
sum $\phi(z) = \sum_{i=1}^q \rho_F(z - a^i)$ is strictly convex on $\Omega$. -/
theorem strictConvexOn_sum_gauge_sub {n q : ℕ} {Ω F : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Convex ℝ Ω) (hF_cpt : IsCompact F) (hF_strict : StrictConvex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F)
    {a : Fin q → EuclideanSpace ℝ (Fin n)} (hna : ¬ Collinear ℝ (range a)) :
    StrictConvexOn ℝ Ω (fun z ↦ ∑ i : Fin q, gauge F (z - a i)) :=
  strictConvexOn_finset_sum_gauge_sub Finset.univ hΩ hF_cpt hF_strict hF_int
    (by simpa only [Finset.coe_univ, image_univ] using hna)

/-- Finset-of-points strict convexity of $z \mapsto \sum_{p \in A} \rho_F(z - p)$ on $\Omega$. -/
theorem strictConvexOn_finset_point_sum_gauge_sub {n : ℕ}
    (A : Finset (EuclideanSpace ℝ (Fin n))) {Ω F : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Convex ℝ Ω) (hF_cpt : IsCompact F) (hF_strict : StrictConvex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F)
    (hna : ¬ Collinear ℝ (A : Set (EuclideanSpace ℝ (Fin n)))) :
    StrictConvexOn ℝ Ω (fun z ↦ ∑ p ∈ A, gauge F (z - p)) :=
  strictConvexOn_finset_sum_gauge_sub A hΩ hF_cpt hF_strict hF_int (a := id)
    (by simpa only [image_id] using hna)

/-! ### Clustering sufficient condition for inner semicontinuity of local solutions -/

/-- Set $\widehat{J} = \{ j \in J \mid A[x^j] \ne \emptyset \}$ of active facility indices. -/
def activeFacilities {n k m : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)))
    (x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))) : Set (Fin k) :=
  {j | (attractionSet F a x j).Nonempty}
theorem activeFacilities_def {n k m : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)))
    (x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))) :
    activeFacilities F a x = {j | (attractionSet F a x j).Nonempty} := rfl
@[simp, grind =] theorem mem_activeFacilities_iff {n k m : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))}
    {x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))} {j : Fin k} :
    j ∈ activeFacilities F a x ↔ (attractionSet F a x j).Nonempty := Iff.rfl

private lemma norm_coord_sub_le_piLp {n r : ℕ}
    (u v : PiLp 2 (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin n))) (q : Fin r) :
    ‖u q - v q‖ ≤ ‖u - v‖ := by
  rw [← PiLp.sub_apply, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2 _ (u - v)]
  exact Finset.single_le_sum (fun s _ ↦ sq_nonneg ‖(u - v) s‖) (Finset.mem_univ q)

private lemma norm_piLp_lt_of_coord_lt {n k : ℕ}
    {u : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))} {r : ℝ} (hr : 0 < r)
    (hc : ∀ j : Fin k, ‖u j‖ < r) : ‖u‖ < ((k : ℝ) + 1) * r := by
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [PiLp.norm_sq_eq_of_L2]
  have hle : ∀ j : Fin k, ‖u j‖ ^ 2 ≤ r ^ 2 := fun j ↦
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hr]; exact (hc j).le)
  calc ∑ j : Fin k, ‖u j‖ ^ 2 ≤ ∑ _j : Fin k, r ^ 2 := Finset.sum_le_sum fun j _ ↦ hle j
    _ = (k : ℝ) * r ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ < (((k : ℝ) + 1) * r) ^ 2 := by
      rw [mul_pow]
      exact mul_lt_mul_of_pos_right (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) (sq_pos_of_pos hr)

section ClusteringHelpers
variable {n k m : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
  {a₀ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))}
  {x₀ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))}

private lemma exists_cluster_decomposition_of_localMin (hk : 1 ≤ k)
    (hF_cpt : IsCompact F) (hF_conv : Convex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F)
    (hx₀ : (a₀, x₀) ∈ setValuedGraph (gmwpLocalSol F))
    (hdisj : Pairwise (Function.onFun Disjoint (attractionSet F a₀ x₀))) :
    ∃ (owner : Fin m → Fin k) (δ ε₀ : ℝ), 0 < δ ∧ 0 < ε₀ ∧ ε₀ ≤ 2 * δ ∧
      (∀ i : Fin m, a₀ i ∈ attractionSet F a₀ x₀ (owner i)) ∧
      (∀ x ∈ Metric.ball x₀ (2 * δ), ∀ a ∈ Metric.ball a₀ δ,
        gmwpObj F x a = ∑ j : Fin k, ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ owner i = j),
          gauge F (x j - a i)) ∧
      (∀ j : Fin k, ∀ z ∈ Metric.ball (x₀ j) ε₀,
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ owner i = j), gauge F (x₀ j - a₀ i) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ owner i = j), gauge F (z - a₀ i)) := by
  classical
  have hex_owner : ∀ i : Fin m, ∃ j : Fin k, a₀ i ∈ attractionSet F a₀ x₀ j := fun i ↦ by
    obtain ⟨j, hj⟩ := exists_eq_minFacilityGauge F x₀ (a₀ i) hk
    exact ⟨j, mem_attractionSet_iff.mpr ⟨mem_range_self i, hj⟩⟩
  choose owner howner using hex_owner
  have hg_cont : Continuous (gauge F) := continuous_gauge_of_isCompact hF_cpt hF_conv hF_int
  let S : Set (PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) :=
    ⋂ (i : Fin m) (l : Fin k) (_ : l ≠ owner i),
      {q | gauge F (q.1 (owner i) - q.2 i) < gauge F (q.1 l - q.2 i)}
  have hS_nhds : S ∈ 𝓝 (x₀, a₀) :=
    iInter_mem.mpr fun i ↦ iInter_mem.mpr fun l ↦ iInter_mem.mpr fun hl ↦
      (isOpen_lt
        (hg_cont.comp (((PiLp.continuous_apply 2 _ (owner i)).comp continuous_fst).sub
          ((PiLp.continuous_apply 2 _ i).comp continuous_snd)))
        (hg_cont.comp (((PiLp.continuous_apply 2 _ l).comp continuous_fst).sub
          ((PiLp.continuous_apply 2 _ i).comp continuous_snd)))).mem_nhds <| by
        have hle : gauge F (x₀ (owner i) - a₀ i) ≤ gauge F (x₀ l - a₀ i) := by
          rw [(mem_attractionSet_iff.mp (howner i)).2]; exact minFacilityGauge_le F x₀ (a₀ i) l
        exact hle.lt_of_ne fun heq ↦ Set.disjoint_left.mp (hdisj hl)
          (mem_attractionSet_iff.mpr ⟨mem_range_self i,
            heq.symm.trans (mem_attractionSet_iff.mp (howner i)).2⟩) (howner i)
  obtain ⟨U₁, hU₁, U₂, hU₂, hprod_sub⟩ := mem_nhds_prod_iff.mp hS_nhds
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp hU₂
  let δ : ℝ := min (r₁ / 2) r₂
  have hδ : 0 < δ := lt_min (half_pos hr₁) hr₂
  have hrep : ∀ x ∈ Metric.ball x₀ (2 * δ), ∀ a ∈ Metric.ball a₀ δ,
      gmwpObj F x a = ∑ j : Fin k, ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ owner i = j),
        gauge F (x j - a i) := fun x hx a ha ↦ by
    have hx_r₁ : x ∈ Metric.ball x₀ r₁ :=
      Metric.ball_subset_ball (by dsimp only [δ]; linarith [min_le_left (r₁ / 2) r₂]) hx
    have hqS : (x, a) ∈ S := hprod_sub
      (mk_mem_prod (hball₁ hx_r₁) (hball₂ (Metric.ball_subset_ball (min_le_right _ _) ha)))
    have hmin_eq : ∀ i : Fin m, minFacilityGauge F x (a i) = gauge F (x (owner i) - a i) :=
      fun i ↦ le_antisymm (minFacilityGauge_le F x (a i) (owner i))
        (le_minFacilityGauge hk fun l ↦ if hl : l = owner i then hl ▸ le_rfl else
          (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hqS i) l) hl).le)
    rw [gmwpObj_def, Finset.sum_congr rfl fun i _ ↦ hmin_eq i,
      ← Finset.sum_fiberwise Finset.univ owner (fun i ↦ gauge F (x (owner i) - a i))]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2]
  obtain ⟨ε₁, hε₁, hloc₁⟩ := isGMWPLocalMin_iff.mp (mem_setValuedGraph_gmwpLocalSol_iff.mp hx₀)
  let ε₀ : ℝ := min ε₁ (2 * δ)
  refine ⟨owner, δ, ε₀, hδ, lt_min hε₁ (by linarith), min_le_right _ _, howner, hrep,
    fun j z hz ↦ ?_⟩
  let ψ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s w ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ owner i = s), gauge F (w - a₀ i)
  let xUpd : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) :=
    WithLp.toLp 2 (Function.update x₀.ofLp j z)
  have hxUpd_norm : ‖xUpd - x₀‖ = ‖z - x₀ j‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      Finset.sum_eq_single j (fun s _ hsj ↦ by simp [xUpd, hsj])
        (fun hj_not ↦ (hj_not (Finset.mem_univ j)).elim)]
    simp [xUpd]
  have hxUpd_dist : dist xUpd x₀ < ε₀ := by
    simpa only [Metric.mem_ball, dist_eq_norm, hxUpd_norm] using hz
  have hle_obj := hloc₁ xUpd (Metric.mem_ball.mpr (hxUpd_dist.trans_le (min_le_left _ _)))
  rw [hrep x₀ (Metric.mem_ball_self (by linarith)) a₀ (Metric.mem_ball_self hδ),
    hrep xUpd (Metric.mem_ball.mpr (hxUpd_dist.trans_le (min_le_right _ _)))
      a₀ (Metric.mem_ball_self hδ)] at hle_obj
  have hsplit₀ :=
    (Finset.add_sum_erase Finset.univ (fun s ↦ ψ s (x₀ s)) (Finset.mem_univ j)).symm
  have hsplit_upd :=
    (Finset.add_sum_erase Finset.univ (fun s ↦ ψ s (xUpd s)) (Finset.mem_univ j)).symm
  have herase_eq : ∑ s ∈ Finset.univ.erase j, ψ s (xUpd s) =
      ∑ s ∈ Finset.univ.erase j, ψ s (x₀ s) :=
    Finset.sum_congr rfl fun s hs ↦ by simp [ψ, xUpd, (Finset.mem_erase.mp hs).1]
  have hj_upd : ψ j (xUpd j) = ψ j z := by simp [ψ, xUpd]
  dsimp only [ψ] at hsplit₀ hsplit_upd herase_eq hj_upd; linarith

private lemma strict_local_min_cluster_sum
    (hF_cpt : IsCompact F) (hF_strict : StrictConvex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F)
    (hdisj : Pairwise (Function.onFun Disjoint (attractionSet F a₀ x₀)))
    (owner : Fin m → Fin k) (howner : ∀ i : Fin m, a₀ i ∈ attractionSet F a₀ x₀ (owner i))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hmin_coord : ∀ j : Fin k, ∀ z ∈ Metric.ball (x₀ j) ε₀,
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ owner i = j), gauge F (x₀ j - a₀ i) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ owner i = j), gauge F (z - a₀ i))
    {j : Fin k} (hj : j ∈ activeFacilities F a₀ x₀)
    (hnc : ¬ Collinear ℝ (attractionSet F a₀ x₀ j) ∨ attractionSet F a₀ x₀ j = {x₀ j}) :
    ∀ z ∈ Metric.ball (x₀ j) ε₀, z ≠ x₀ j →
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ owner i = j), gauge F (x₀ j - a₀ i) <
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ owner i = j), gauge F (z - a₀ i) := by
  classical
  let I_j : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ owner i = j)
  have himg_eq : a₀ '' (I_j : Set (Fin m)) = attractionSet F a₀ x₀ j := by
    ext p; simp only [I_j, mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi, hp⟩ ↦ hp ▸ hi ▸ howner i, fun hp ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hp.1
    exact ⟨i, by_contra fun hne ↦ Set.disjoint_left.mp (hdisj hne) (howner i) hp, rfl⟩
  rcases hnc with hnot_coll | hsing
  · have hstrict_conv := strictConvexOn_finset_sum_gauge_sub I_j (convex_ball (x₀ j) ε₀)
      hF_cpt hF_strict hF_int (himg_eq.symm ▸ hnot_coll)
    intro z hz hzne
    have hmid_mem : (1 / 2 : ℝ) • x₀ j + (1 - 1 / 2 : ℝ) • z ∈ Metric.ball (x₀ j) ε₀ :=
      (convex_ball (x₀ j) ε₀) (Metric.mem_ball_self hε₀) hz (by norm_num) (by norm_num)
        (by norm_num)
    have hlt_mid := (strictConvexOn_iff_Ioo (convex_ball (x₀ j) ε₀)).mp hstrict_conv
      (x₀ j) (Metric.mem_ball_self hε₀) z hz hzne.symm (1 / 2) ⟨by norm_num, by norm_num⟩
    linarith [hmin_coord j _ hmid_mem]
  · obtain ⟨p₀, hp₀⟩ := mem_activeFacilities_iff.mp hj
    rw [← himg_eq] at hp₀; obtain ⟨i₀, hi₀_mem, _⟩ := hp₀
    have hi₀_fin : i₀ ∈ I_j := Finset.mem_coe.mp hi₀_mem
    have ha₀_eq : ∀ i ∈ I_j, a₀ i = x₀ j := fun i hi ↦ by
      have hmem : a₀ i ∈ attractionSet F a₀ x₀ j :=
        himg_eq ▸ mem_image_of_mem a₀ (Finset.mem_coe.mpr hi)
      rwa [hsing, mem_singleton_iff] at hmem
    intro z _ hzne
    have hbase_zero : ∑ i ∈ I_j, gauge F (x₀ j - a₀ i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [ha₀_eq i hi, sub_self, gauge_zero]
    change ∑ i ∈ I_j, gauge F (x₀ j - a₀ i) < ∑ i ∈ I_j, gauge F (z - a₀ i)
    rw [hbase_zero]
    have hi₀_pos : 0 < gauge F (z - a₀ i₀) := by
      rw [ha₀_eq i₀ hi₀_fin, gauge_pos_iff_of_isCompact hF_cpt hF_int]; exact sub_ne_zero.mpr hzne
    exact hi₀_pos.trans_le
      (Finset.single_le_sum (f := fun i ↦ gauge F (z - a₀ i)) (fun _ _ ↦ gauge_nonneg _) hi₀_fin)
end ClusteringHelpers

/-- Sharpened clustering sufficient condition for inner semicontinuity of $S_{\mathrm{loc}}$: if
the attraction sets $A_0[x_0^j]$ at $(a_0, x_0) \in \mathrm{gph}(S_{\mathrm{loc}})$ are pairwise
disjoint and every active attraction set ($j \in \widehat{J}$) is either non-collinear or equal to
$\{x_0^j\}$, then $S_{\mathrm{loc}}$ is inner semicontinuous at $(a_0, x_0)$. -/
theorem isInnerSemicontinuousAt_gmwpLocalSol_of_disjoint_nonCollinear_or_singleton {n k m : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF_cpt : IsCompact F) (hF_strict : StrictConvex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F)
    {a₀ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))}
    {x₀ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))}
    (hx₀ : (a₀, x₀) ∈ setValuedGraph (gmwpLocalSol F))
    (hdisj : Pairwise (Function.onFun Disjoint (attractionSet F a₀ x₀)))
    (hnc : ∀ j ∈ activeFacilities F a₀ x₀,
      ¬ Collinear ℝ (attractionSet F a₀ x₀ j) ∨ attractionSet F a₀ x₀ j = {x₀ j}) :
    IsInnerSemicontinuousAt (gmwpLocalSol (k := k) F) a₀ x₀ := by
  classical
  have hF_conv : Convex ℝ F := hF_strict.convex
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [isInnerSemicontinuousAt_iff]; intro V _ hx₀V
    refine ⟨univ, univ_mem, fun a _ ↦ ⟨x₀, hx₀V, mem_gmwpLocalSol_iff.mpr ⟨1, zero_lt_one, ?_⟩⟩⟩
    intro x _; have hx_eq : x = x₀ := PiLp.ext fun j ↦ j.elim0
    rw [hx_eq]
  · obtain ⟨owner, δ, ε₀, hδ, hε₀, _, howner, hrep, hmin_coord⟩ :=
      exists_cluster_decomposition_of_localMin hk hF_cpt hF_conv hF_int hx₀ hdisj
    let I_cl : Fin k → Finset (Fin m) := fun j ↦ Finset.univ.filter (fun i : Fin m ↦ owner i = j)
    let ψ : Fin k → EuclideanSpace ℝ (Fin n) →
        PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun j z a ↦ ∑ i ∈ I_cl j, gauge F (z - a i)
    have hψ_cont : ∀ j : Fin k, Continuous (Function.uncurry (ψ j)) := fun j ↦
      continuous_finsetSum _ fun i _ ↦ (continuous_gauge_of_isCompact hF_cpt hF_conv hF_int).comp
        (continuous_fst.sub ((PiLp.continuous_apply 2 _ i).comp continuous_snd))
    rw [isInnerSemicontinuousAt_iff]; intro V hV hx₀V
    obtain ⟨r_V, hr_V, hball_V⟩ := Metric.isOpen_iff.mp hV x₀ hx₀V
    let r : ℝ := min (ε₀ / 2) (min δ r_V / ((k : ℝ) + 1))
    have hr_pos : 0 < r := lt_min (half_pos hε₀) (div_pos (lt_min hδ hr_V) (by positivity))
    have hr_lt_ε₀ : r < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
    have hr_mul_le : ((k : ℝ) + 1) * r ≤ min δ r_V :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    have hex_U : ∀ j : Fin k, ∃ U_j ∈ 𝓝 a₀, ∀ a ∈ U_j, ∃ z ∈ Metric.ball (x₀ j) r,
        j ∈ activeFacilities F a₀ x₀ →
          IsMinOn (fun y ↦ ψ j y a) (Metric.closedBall (x₀ j) r) z := fun j ↦ by
      by_cases hj : j ∈ activeFacilities F a₀ x₀
      · obtain ⟨U_j, hU_j, hmin_j⟩ := exists_nhds_ball_isMinOn_closedBall_of_strictLocalMin
          (hψ_cont j) hr_pos hr_lt_ε₀
          (strict_local_min_cluster_sum hF_cpt hF_strict hF_int hdisj owner howner hε₀ hmin_coord
            hj (hnc j hj))
        exact ⟨U_j, hU_j, fun a ha ↦ let ⟨z, hzb, hzm⟩ := hmin_j a ha; ⟨z, hzb, fun _ ↦ hzm⟩⟩
      · exact ⟨univ, univ_mem, fun _ _ ↦ ⟨x₀ j, Metric.mem_ball_self hr_pos, fun h ↦ (hj h).elim⟩⟩
    choose U_j hU_j hmin_U using hex_U
    refine ⟨Metric.ball a₀ δ ∩ ⋂ j : Fin k, U_j j,
      Filter.inter_mem (Metric.ball_mem_nhds a₀ hδ) (iInter_mem.mpr hU_j), fun a ha ↦ ?_⟩
    choose z_coord hz_ball hz_min using fun j ↦ hmin_U j a (mem_iInter.mp ha.2 j)
    let xStar : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) := WithLp.toLp 2 z_coord
    have hxStar_lt : ‖xStar - x₀‖ < min δ r_V :=
      (norm_piLp_lt_of_coord_lt hr_pos fun j ↦ by
        simpa only [Metric.mem_ball, dist_eq_norm, PiLp.sub_apply, xStar] using
          hz_ball j).trans_le hr_mul_le
    have hxStar_δ : ‖xStar - x₀‖ < δ := hxStar_lt.trans_le (min_le_left _ _)
    have hxStar_V : xStar ∈ V := hball_V (Metric.mem_ball.mpr (by
      rw [dist_eq_norm]; exact hxStar_lt.trans_le (min_le_right _ _)))
    have hne_univ : (Finset.univ : Finset (Fin k)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
    let η₁ : ℝ := Finset.univ.inf' hne_univ (fun j ↦ r - ‖xStar j - x₀ j‖)
    have hη₁_pos : 0 < η₁ := (Finset.lt_inf'_iff hne_univ).mpr fun j _ ↦ by
      have hj_lt : ‖xStar j - x₀ j‖ < r := by
        simpa only [Metric.mem_ball, dist_eq_norm] using hz_ball j
      linarith
    let η : ℝ := min η₁ δ
    refine ⟨xStar, hxStar_V, mem_gmwpLocalSol_iff.mpr ⟨η, lt_min hη₁_pos hδ, fun x hx ↦ ?_⟩⟩
    have hx_norm_η : ‖x - xStar‖ < η := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
    have hx_2δ : x ∈ Metric.ball x₀ (2 * δ) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hvec : x - x₀ = (x - xStar) + (xStar - x₀) := by abel
      have htri := norm_add_le (x - xStar) (xStar - x₀)
      rw [← hvec] at htri; linarith [min_le_right η₁ δ]
    have hxStar_2δ : xStar ∈ Metric.ball x₀ (2 * δ) := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith
    rw [hrep xStar hxStar_2δ a ha.1, hrep x hx_2δ a ha.1]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j ∈ activeFacilities F a₀ x₀
    · refine hz_min j hj ?_
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hvec : x j - x₀ j = (x j - xStar j) + (xStar j - x₀ j) := by abel
      have htri := norm_add_le (x j - xStar j) (xStar j - x₀ j)
      rw [← hvec] at htri
      have hη_le₁ : η ≤ r - ‖xStar j - x₀ j‖ :=
        (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
      linarith [norm_coord_sub_le_piLp x xStar j]
    · have hemp : I_cl j = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
        hj (mem_activeFacilities_iff.mpr ⟨a₀ i, (Finset.mem_filter.mp hi).2 ▸ howner i⟩)
      change ψ j (xStar j) a ≤ ψ j (x j) a; simp [ψ, hemp]

/-- For compact strictly convex $F \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(F)$ and
$(a_0, x_0) \in \mathrm{gph}(S_{\mathrm{loc}})$, if the attraction sets $A_0[x_0^j]$ are pairwise
disjoint and for every $j \in \widehat{J}$ the points of $A_0[x_0^j]$ are not collinear, then
$S_{\mathrm{loc}}$ is inner semicontinuous at $(a_0, x_0)$. -/
theorem isInnerSemicontinuousAt_gmwpLocalSol_of_disjoint_nonCollinear {n k m : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF_cpt : IsCompact F) (hF_strict : StrictConvex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F)
    {a₀ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))}
    {x₀ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))}
    (hx₀ : (a₀, x₀) ∈ setValuedGraph (gmwpLocalSol F))
    (hdisj : Pairwise (Function.onFun Disjoint (attractionSet F a₀ x₀)))
    (hnc : ∀ j ∈ activeFacilities F a₀ x₀, ¬ Collinear ℝ (attractionSet F a₀ x₀ j)) :
    IsInnerSemicontinuousAt (gmwpLocalSol (k := k) F) a₀ x₀ :=
  isInnerSemicontinuousAt_gmwpLocalSol_of_disjoint_nonCollinear_or_singleton
    hF_cpt hF_strict hF_int hx₀ hdisj fun j hj ↦ Or.inl (hnc j hj)

/-- When all facilities are attractive ($\widehat{J} = J$), pairwise disjoint attraction sets and
non-collinear active attraction sets at $(a_0, x_0) \in \mathrm{gph}(S_{\mathrm{loc}})$ imply that
$x_0$ is a strict local optimal solution of GMWP at $a_0$. -/
theorem isGMWPStrictLocalMin_of_disjoint_nonCollinear_of_forall_isAttractive {n k m : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF_cpt : IsCompact F) (hF_strict : StrictConvex ℝ F)
    (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F)
    {a₀ : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))}
    {x₀ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))}
    (hx₀ : (a₀, x₀) ∈ setValuedGraph (gmwpLocalSol F))
    (hdisj : Pairwise (Function.onFun Disjoint (attractionSet F a₀ x₀)))
    (hnc : ∀ j ∈ activeFacilities F a₀ x₀, ¬ Collinear ℝ (attractionSet F a₀ x₀ j))
    (hatt : ∀ j : Fin k, IsAttractive F a₀ x₀ j) :
    IsGMWPStrictLocalMin F a₀ x₀ := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact isGMWPStrictLocalMin_iff.mpr
      ⟨1, zero_lt_one, fun x _ hne ↦ (hne (PiLp.ext fun j ↦ j.elim0)).elim⟩
  · obtain ⟨owner, δ, ε₀, hδ, hε₀, hε₀_le, howner, hrep, hmin_coord⟩ :=
      exists_cluster_decomposition_of_localMin hk hF_cpt hF_strict.convex hF_int hx₀ hdisj
    refine isGMWPStrictLocalMin_iff.mpr ⟨ε₀, hε₀, fun x hx hne ↦ ?_⟩
    have hx_norm : ‖x - x₀‖ < ε₀ := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
    rw [hrep x₀ (Metric.mem_ball_self (by linarith)) a₀ (Metric.mem_ball_self hδ),
      hrep x (Metric.ball_subset_ball hε₀_le hx) a₀ (Metric.mem_ball_self hδ)]
    have hex_j : ∃ j₀ : Fin k, x j₀ ≠ x₀ j₀ := by
      by_contra h_all; push Not at h_all; exact hne (PiLp.ext h_all)
    obtain ⟨j₀, hj₀_ne⟩ := hex_j
    have hj₀_act : j₀ ∈ activeFacilities F a₀ x₀ :=
      mem_activeFacilities_iff.mpr (isAttractive_iff.mp (hatt j₀))
    have hcoord_ball : ∀ j : Fin k, x j ∈ Metric.ball (x₀ j) ε₀ := fun j ↦ Metric.mem_ball.mpr
      (by rw [dist_eq_norm]; exact (norm_coord_sub_le_piLp x x₀ j).trans_lt hx_norm)
    exact Finset.sum_lt_sum (fun j _ ↦ hmin_coord j (x j) (hcoord_ball j))
      ⟨j₀, Finset.mem_univ j₀, strict_local_min_cluster_sum hF_cpt hF_strict hF_int hdisj owner
        howner hε₀ hmin_coord hj₀_act (Or.inl (hnc j₀ hj₀_act)) (x j₀) (hcoord_ball j₀) hj₀_ne⟩


end Papers.arxiv_2609_16703.MultiSourceWeber
