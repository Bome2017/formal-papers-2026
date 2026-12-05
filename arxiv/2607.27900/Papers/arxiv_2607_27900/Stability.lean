module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. S. T. Long, N. M. Nam, T. H. Tai, C.
   Tammer, "The Existence and Stability of Generalized Multi-Source Weber Problems",
   arXiv:2607.27900, https://arxiv.org/abs/2607.27900. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27900.LocalSolutions
public import PaperLib.Optimization.VariationalAnalysis.BergeContinuity

/-!
# Lipschitz Continuity and Stability of Solution Mappings

Global Lipschitz continuity of the component minimal time functions, cluster minimal time
functions, multi-source Weber objective, and optimal value function with respect to both center
locations and Hausdorff perturbations of compact targets, together with closedness, upper
semicontinuity, local compactness persistence, and inner semicontinuity of the global and local
solution mappings, formalized from Sections 5 and 6 of V. S. T. Long, N. M. Nam, T. H. Tai, and
C. Tammer, *The Existence and Stability of Generalized Multi-Source Weber Problems*
(`arXiv:2607.27900`).

## Main declarations

- `Papers.arxiv_2607_27900.paramSpaceDist`: sum metric $d_{\mathcal{X}}((x, \Omega), (\widehat{x},
  \widehat{\Omega})) = \|x - \widehat{x}\| + d_{\mathcal{K}^m}(\Omega, \widehat{\Omega})$ on
  $(\mathbb{R}^d)^k \times \mathcal{K}^m$ (`\eqref{dX}`).
- `Papers.arxiv_2607_27900.componentTime`,
  `Papers.arxiv_2607_27900.abs_componentTime_sub_le`,
  `Papers.arxiv_2607_27900.lipschitzWith_componentTime`: global $\|F^\circ\|$-Lipschitz
  continuity of $\varphi_{i,j}(x, \Omega) = T_F(x^j, \Omega^i)$.
- `Papers.arxiv_2607_27900.clusterMinTime`,
  `Papers.arxiv_2607_27900.abs_clusterMinTime_sub_le`,
  `Papers.arxiv_2607_27900.lipschitzWith_clusterMinTime`: global $\|F^\circ\|$-Lipschitz
  continuity of $\psi_i(x, \Omega) = \min_{j \in J_k} T_F(x^j, \Omega^i)$.
- `Papers.arxiv_2607_27900.abs_weberObj_sub_le`,
  `Papers.arxiv_2607_27900.lipschitzWith_weberObj`: global $m\|F^\circ\|$-Lipschitz continuity
  of $f_k(x, \Omega)$.
- `Papers.arxiv_2607_27900.abs_optimalValue_sub_le`,
  `Papers.arxiv_2607_27900.lipschitzWith_optimalValue`: global $m\|F^\circ\|$-Lipschitz
  continuity of $v_k(\Omega)$.
- `Papers.arxiv_2607_27900.IsClosedMapAt`,
  `Papers.arxiv_2607_27900.IsInnerSemicontinuousAt`,
  `Papers.arxiv_2607_27900.globalSolMap`,
  `Papers.arxiv_2607_27900.isGraphClosed_globalSolMap`,
  `Papers.arxiv_2607_27900.isClosedMapAt_globalSolMap`,
  `Papers.arxiv_2607_27900.isUpperContinuousAt_globalSolMap`,
  `Papers.arxiv_2607_27900.eventually_isCompact_globalSolSet`: closedness, upper
  semicontinuity, and local compactness persistence of the global solution mapping $S_k$.
- `Papers.arxiv_2607_27900.localSolMap`,
  `Papers.arxiv_2607_27900.isInnerSemicontinuousAt_localSolMap`,
  `Papers.arxiv_2607_27900.isLowerContinuousAt_localSolMap`: inner semicontinuity and lower
  semicontinuity of the local solution mapping $S_k^{\mathrm{loc}}$ at a strict local optimal
  solution.

## Source correspondence

Anchored to `LNTT-Weber_problem-260423.tex` (`arXiv:2607.27900`),
Sections 5 and 6:
- `\eqref{dk}`, `\eqref{dkm}`, `\eqref{dX}`: `paramSpaceDist`, `paramSpaceDist_def`,
  `paramSpaceDist_le_two_mul_dist`.
- Proposition `\label{O.V.F_Lipschitz_1}`: `componentTime`, `componentTime_def`,
  `abs_componentTime_sub_le`, `lipschitzWith_componentTime`.
- Proposition `\label{O.V.F_Lipschitz_2}`: `clusterMinTime`, `clusterMinTime_def`,
  `abs_clusterMinTime_sub_le`, `lipschitzWith_clusterMinTime`.
- Theorem `\label{O.V.F_Lipschitz_3}`: `abs_weberObj_sub_le`, `lipschitzWith_weberObj`.
- Theorem `\label{O.V.F_Lipschitz_4}`: `abs_optimalValue_sub_le`, `lipschitzWith_optimalValue`.
- Section 6.1: `IsClosedMapAt`, `IsInnerSemicontinuousAt`, `globalSolMap`,
  `globalSolMap_def`, `isGraphClosed_globalSolMap`, `isClosedMapAt_globalSolMap`,
  `isUpperContinuousAt_globalSolMap`, `eventually_isCompact_globalSolSet`.
- Section 6.2: `localSolMap`,
  `localSolMap_def`, `isInnerSemicontinuousAt_localSolMap`, `isLowerContinuousAt_localSolMap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_27900

open Filter Set Topology
open scoped Pointwise NNReal

/-! ### 1. Product Metric and Component Minimal Time Lipschitz Continuity (Section 5) -/

/-- The sum metric $d_{\mathcal{X}}((x, \Omega), (\widehat{x}, \widehat{\Omega})) =
\|x - \widehat{x}\| + d_{\mathcal{K}^m}(\Omega, \widehat{\Omega})$ on
$\mathcal{X} = (\mathbb{R}^d)^k \times \mathcal{K}^m$ (`\eqref{dX}`). -/
noncomputable def paramSpaceDist {d m k : ℕ}
    (p q : CenterSpace d k × (Fin m → CompactTarget d)) : ℝ :=
  ‖p.1 - q.1‖ + dist p.2 q.2

/-- Definitional unfolding of `paramSpaceDist`. -/
theorem paramSpaceDist_def {d m k : ℕ}
    (p q : CenterSpace d k × (Fin m → CompactTarget d)) :
    paramSpaceDist p q = ‖p.1 - q.1‖ + dist p.2 q.2 := rfl

theorem paramSpaceDist_nonneg {d m k : ℕ}
    (p q : CenterSpace d k × (Fin m → CompactTarget d)) :
    0 ≤ paramSpaceDist p q :=
  add_nonneg (norm_nonneg _) dist_nonneg

theorem paramSpaceDist_comm {d m k : ℕ}
    (p q : CenterSpace d k × (Fin m → CompactTarget d)) :
    paramSpaceDist p q = paramSpaceDist q p := by
  simp only [paramSpaceDist_def, norm_sub_rev, dist_comm]

theorem paramSpaceDist_le_two_mul_dist {d m k : ℕ}
    (p q : CenterSpace d k × (Fin m → CompactTarget d)) :
    paramSpaceDist p q ≤ 2 * dist p q := by
  rw [paramSpaceDist_def, Prod.dist_eq, dist_eq_norm]
  linarith [le_max_left ‖p.1 - q.1‖ (dist p.2 q.2), le_max_right ‖p.1 - q.1‖ (dist p.2 q.2)]

/-- Coordinate-wise bound in the product Hausdorff metric $d_{\mathcal{K}^m}$ (`\eqref{dkm}`). -/
theorem dist_target_le_dist_targetFamily {d m : ℕ} (Ω Ω' : Fin m → CompactTarget d) (i : Fin m) :
    dist (Ω i) (Ω' i) ≤ dist Ω Ω' :=
  dist_le_pi_dist Ω Ω' i

/-- The component minimal time function $\varphi_{i,j}(x, \Omega) = T_F(x^j, \Omega^i)$ on
$\mathcal{X} = (\mathbb{R}^d)^k \times \mathcal{K}^m$ (Proposition `\label{O.V.F_Lipschitz_1}`). -/
noncomputable def componentTime {d m k : ℕ} (F : Set (Euclid d)) (i : Fin m) (j : Fin k)
    (p : CenterSpace d k × (Fin m → CompactTarget d)) : ℝ :=
  minTime F (p.2 i) (p.1.ofLp j)

/-- Definitional unfolding of `componentTime`. -/
theorem componentTime_def {d m k : ℕ} (F : Set (Euclid d)) (i : Fin m) (j : Fin k)
    (p : CenterSpace d k × (Fin m → CompactTarget d)) :
    componentTime F i j p = minTime F (p.2 i) (p.1.ofLp j) := rfl

private theorem componentTime_sub_le_aux {d m k : ℕ} [NeZero d] {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (i : Fin m) (j : Fin k)
    (p q : CenterSpace d k × (Fin m → CompactTarget d)) :
    componentTime F i j p - componentTime F i j q ≤
      setNorm (polarSet F) * paramSpaceDist p q := by
  have hPpos : 0 < setNorm (polarSet F) := setNorm_polarSet_pos hF
  obtain ⟨ωhat, hωhat_mem, hωhat_eq⟩ := exists_mem_minTime_eq hF (q.2 i) (q.1.ofLp j)
  obtain ⟨ω, hω_mem, hω_min⟩ :=
    (p.2 i).isCompact.exists_isMinOn (p.2 i).nonempty
      (continuous_const.dist continuous_id).continuousOn
  have : Nonempty (p.2 i : Set (Euclid d)) := (p.2 i).nonempty.to_subtype
  have h_infDist_eq : dist ωhat ω = Metric.infDist ωhat (p.2 i : Set (Euclid d)) := by
    refine le_antisymm ?_ (Metric.infDist_le_dist_of_mem hω_mem)
    rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun y ↦ hω_min y.2
  have h_edist_ne_top :
      Metric.hausdorffEDist (q.2 i : Set (Euclid d)) (p.2 i : Set (Euclid d)) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (q.2 i).nonempty (p.2 i).nonempty
      (q.2 i).isCompact.isBounded (p.2 i).isCompact.isBounded
  have h_dist_ω : dist ωhat ω ≤ dist (p.2 i) (q.2 i) := by
    calc dist ωhat ω = Metric.infDist ωhat (p.2 i : Set (Euclid d)) := h_infDist_eq
      _ ≤ Metric.hausdorffDist (q.2 i : Set (Euclid d)) (p.2 i : Set (Euclid d)) :=
          Metric.infDist_le_hausdorffDist_of_mem hωhat_mem h_edist_ne_top
      _ = dist (q.2 i) (p.2 i) := (TopologicalSpace.NonemptyCompacts.dist_eq).symm
      _ = dist (p.2 i) (q.2 i) := dist_comm _ _
  have h_min_le_pt : minTime F (p.2 i) (p.1.ofLp j) ≤ minTimePt F ω (p.1.ofLp j) := by
    rw [minTime_eq_sInf_minTimePt hF (p.2 i) (p.1.ofLp j)]
    refine csInf_le ⟨0, ?_⟩ ⟨ω, hω_mem, rfl⟩
    rintro _ ⟨w, _, rfl⟩
    exact minTime_nonneg F ⟨⟨{w}, isCompact_singleton⟩, Set.singleton_nonempty w⟩ (p.1.ofLp j)
  have htri1 : minTimePt F ω (p.1.ofLp j) ≤
      minTimePt F (q.1.ofLp j) (p.1.ofLp j) + minTimePt F ω (q.1.ofLp j) :=
    minTimePt_triangle hF (p.1.ofLp j) ω (q.1.ofLp j)
  have htri2 : minTimePt F ω (q.1.ofLp j) ≤
      minTimePt F ωhat (q.1.ofLp j) + minTimePt F ω ωhat :=
    minTimePt_triangle hF (q.1.ofLp j) ω ωhat
  have hbound_x : minTimePt F (q.1.ofLp j) (p.1.ofLp j) ≤
      setNorm (polarSet F) * ‖p.1 - q.1‖ := by
    have h1 := minTimePt_div_setNorm_polarSet_le hF (p.1.ofLp j) (q.1.ofLp j)
    have h2 : minTimePt F (q.1.ofLp j) (p.1.ofLp j) ≤
        setNorm (polarSet F) * ‖p.1.ofLp j - q.1.ofLp j‖ :=
      ((div_le_iff₀ hPpos).1 h1).trans_eq (mul_comm _ _)
    have h3 : ‖p.1.ofLp j - q.1.ofLp j‖ ≤ ‖p.1 - q.1‖ := PiLp.norm_apply_le (p.1 - q.1) j
    exact h2.trans (mul_le_mul_of_nonneg_left h3 hPpos.le)
  have hbound_ω : minTimePt F ω ωhat ≤ setNorm (polarSet F) * dist p.2 q.2 := by
    have h1 := minTimePt_div_setNorm_polarSet_le hF ωhat ω
    have h2 : minTimePt F ω ωhat ≤ setNorm (polarSet F) * ‖ωhat - ω‖ :=
      ((div_le_iff₀ hPpos).1 h1).trans_eq (mul_comm _ _)
    rw [← dist_eq_norm] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left
      (h_dist_ω.trans (dist_target_le_dist_targetFamily p.2 q.2 i)) hPpos.le)
  dsimp only [componentTime]
  rw [hωhat_eq, paramSpaceDist_def]
  have hmul : setNorm (polarSet F) * (‖p.1 - q.1‖ + dist p.2 q.2) =
      setNorm (polarSet F) * ‖p.1 - q.1‖ + setNorm (polarSet F) * dist p.2 q.2 := by ring
  linarith

/-- **Proposition (`\label{O.V.F_Lipschitz_1}`, inequality form)**:
$|\varphi_{i,j}(x, \Omega) - \varphi_{i,j}(\widehat{x}, \widehat{\Omega})| \le
\|F^\circ\|\, d_{\mathcal{X}}((x, \Omega), (\widehat{x}, \widehat{\Omega}))$. -/
theorem abs_componentTime_sub_le {d m k : ℕ} [NeZero d] {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (i : Fin m) (j : Fin k)
    (p q : CenterSpace d k × (Fin m → CompactTarget d)) :
    |componentTime F i j p - componentTime F i j q| ≤
      setNorm (polarSet F) * paramSpaceDist p q := by
  refine abs_sub_le_iff.2 ⟨componentTime_sub_le_aux hF i j p q, ?_⟩
  rw [paramSpaceDist_comm]
  exact componentTime_sub_le_aux hF i j q p

/-- **Proposition (`\label{O.V.F_Lipschitz_1}`, `LipschitzWith` form)**:
$\varphi_{i,j}$ is Lipschitz continuous on $\mathcal{X}$ (with constant $2\|F^\circ\|$ in the
product `max` metric, corresponding to $\|F^\circ\|$ in the sum metric `\eqref{dX}`). -/
theorem lipschitzWith_componentTime {d m k : ℕ} [NeZero d] {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (i : Fin m) (j : Fin k) :
    LipschitzWith ⟨2 * setNorm (polarSet F),
      mul_nonneg two_pos.le (setNorm_polarSet_pos hF).le⟩
      (componentTime F i j) := by
  refine LipschitzWith.of_le_add_mul _ fun p q ↦ ?_
  have hPpos := (setNorm_polarSet_pos hF).le
  have h1 : componentTime F i j p - componentTime F i j q ≤
      2 * setNorm (polarSet F) * dist p q := by
    calc componentTime F i j p - componentTime F i j q
        ≤ |componentTime F i j p - componentTime F i j q| := le_abs_self _
      _ ≤ setNorm (polarSet F) * paramSpaceDist p q := abs_componentTime_sub_le hF i j p q
      _ ≤ setNorm (polarSet F) * (2 * dist p q) :=
          mul_le_mul_of_nonneg_left (paramSpaceDist_le_two_mul_dist p q) hPpos
      _ = 2 * setNorm (polarSet F) * dist p q := by ring
  change _ ≤ _ + 2 * setNorm (polarSet F) * dist p q
  linarith

/-! ### 2. Lipschitz Continuity of Cluster Distances, Objective, and Value Function -/

/-- The minimum time $\psi_i(x, \Omega) = \min_{j \in J_k} \varphi_{i,j}(x, \Omega)$ from target
$\Omega^i$ to the center tuple $x = (x^1, \dots, x^k)$
(Proposition `\label{O.V.F_Lipschitz_2}`). -/
noncomputable def clusterMinTime {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d)) (i : Fin m)
    (p : CenterSpace d k × (Fin m → CompactTarget d)) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
    (fun j : Fin k ↦ componentTime F i j p)

/-- Definitional unfolding of `clusterMinTime`. -/
theorem clusterMinTime_def {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d)) (i : Fin m)
    (p : CenterSpace d k × (Fin m → CompactTarget d)) :
    clusterMinTime hk F i p =
      Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
        (fun j : Fin k ↦ componentTime F i j p) := rfl

private theorem clusterMinTime_sub_le_aux {d m k : ℕ} [NeZero d] (hk : 0 < k)
    {F : Set (Euclid d)} (hF : VariationalAnalysis.IsAdmissibleDynamics F) (i : Fin m)
    (p q : CenterSpace d k × (Fin m → CompactTarget d)) :
    clusterMinTime hk F i p - clusterMinTime hk F i q ≤
      setNorm (polarSet F) * paramSpaceDist p q := by
  obtain ⟨r, _, hr_eq⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) (fun j : Fin k ↦ componentTime F i j q)
  have hle_p : clusterMinTime hk F i p ≤ componentTime F i r p :=
    Finset.inf'_le (f := fun j : Fin k ↦ componentTime F i j p) (Finset.mem_univ r)
  have hdiff : componentTime F i r p - componentTime F i r q ≤
      setNorm (polarSet F) * paramSpaceDist p q :=
    (le_abs_self _).trans (abs_componentTime_sub_le hF i r p q)
  dsimp only [clusterMinTime] at hle_p ⊢
  rw [hr_eq]
  linarith

/-- **Proposition (`\label{O.V.F_Lipschitz_2}`, inequality form)**:
$|\psi_i(x, \Omega) - \psi_i(\widehat{x}, \widehat{\Omega})| \le
\|F^\circ\|\, d_{\mathcal{X}}((x, \Omega), (\widehat{x}, \widehat{\Omega}))$. -/
theorem abs_clusterMinTime_sub_le {d m k : ℕ} [NeZero d] (hk : 0 < k) {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (i : Fin m)
    (p q : CenterSpace d k × (Fin m → CompactTarget d)) :
    |clusterMinTime hk F i p - clusterMinTime hk F i q| ≤
      setNorm (polarSet F) * paramSpaceDist p q := by
  refine abs_sub_le_iff.2 ⟨clusterMinTime_sub_le_aux hk hF i p q, ?_⟩
  rw [paramSpaceDist_comm]
  exact clusterMinTime_sub_le_aux hk hF i q p

/-- **Proposition (`\label{O.V.F_Lipschitz_2}`, `LipschitzWith` form)**:
$\psi_i$ is Lipschitz continuous on $\mathcal{X}$. -/
theorem lipschitzWith_clusterMinTime {d m k : ℕ} [NeZero d] (hk : 0 < k) {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (i : Fin m) :
    LipschitzWith ⟨2 * setNorm (polarSet F),
      mul_nonneg two_pos.le (setNorm_polarSet_pos hF).le⟩
      (clusterMinTime hk F i) := by
  refine LipschitzWith.of_le_add_mul _ fun p q ↦ ?_
  have hPpos := (setNorm_polarSet_pos hF).le
  have h1 : clusterMinTime hk F i p - clusterMinTime hk F i q ≤
      2 * setNorm (polarSet F) * dist p q := by
    calc clusterMinTime hk F i p - clusterMinTime hk F i q
        ≤ |clusterMinTime hk F i p - clusterMinTime hk F i q| := le_abs_self _
      _ ≤ setNorm (polarSet F) * paramSpaceDist p q := abs_clusterMinTime_sub_le hk hF i p q
      _ ≤ setNorm (polarSet F) * (2 * dist p q) :=
          mul_le_mul_of_nonneg_left (paramSpaceDist_le_two_mul_dist p q) hPpos
      _ = 2 * setNorm (polarSet F) * dist p q := by ring
  change _ ≤ _ + 2 * setNorm (polarSet F) * dist p q
  linarith

/-- **Theorem (`\label{O.V.F_Lipschitz_3}`, inequality form)**: The objective function $f_k$ is
$m\|F^\circ\|$-Lipschitz continuous on $\mathcal{X}$. -/
theorem abs_weberObj_sub_le {d m k : ℕ} [NeZero d] (hk : 0 < k) {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F)
    (p q : CenterSpace d k × (Fin m → CompactTarget d)) :
    |weberObj hk F p.2 p.1 - weberObj hk F q.2 q.1| ≤
      (m : ℝ) * setNorm (polarSet F) * paramSpaceDist p q := by
  have heq_p : weberObj hk F p.2 p.1 = ∑ i : Fin m, clusterMinTime hk F i p := rfl
  have heq_q : weberObj hk F q.2 q.1 = ∑ i : Fin m, clusterMinTime hk F i q := rfl
  rw [heq_p, heq_q, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin m, (clusterMinTime hk F i p - clusterMinTime hk F i q)|
      ≤ ∑ i : Fin m, |clusterMinTime hk F i p - clusterMinTime hk F i q| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin m, setNorm (polarSet F) * paramSpaceDist p q :=
        Finset.sum_le_sum fun i _ ↦ abs_clusterMinTime_sub_le hk hF i p q
    _ = (m : ℝ) * setNorm (polarSet F) * paramSpaceDist p q := by
        simp [mul_assoc]

/-- **Theorem (`\label{O.V.F_Lipschitz_3}`, `LipschitzWith` form)**:
$(x, \Omega) \mapsto f_k(x, \Omega)$ is Lipschitz continuous on $\mathcal{X}$. -/
theorem lipschitzWith_weberObj {d m k : ℕ} [NeZero d] (hk : 0 < k) {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) :
    LipschitzWith ⟨2 * ((m : ℝ) * setNorm (polarSet F)),
      mul_nonneg two_pos.le (mul_nonneg (Nat.cast_nonneg m) (setNorm_polarSet_pos hF).le)⟩
      (fun p : CenterSpace d k × (Fin m → CompactTarget d) ↦ weberObj hk F p.2 p.1) := by
  refine LipschitzWith.of_le_add_mul _ fun p q ↦ ?_
  have hconst_nn : 0 ≤ (m : ℝ) * setNorm (polarSet F) :=
    mul_nonneg (Nat.cast_nonneg m) (setNorm_polarSet_pos hF).le
  have h1 : weberObj hk F p.2 p.1 - weberObj hk F q.2 q.1 ≤
      2 * ((m : ℝ) * setNorm (polarSet F)) * dist p q := by
    calc weberObj hk F p.2 p.1 - weberObj hk F q.2 q.1
        ≤ |weberObj hk F p.2 p.1 - weberObj hk F q.2 q.1| := le_abs_self _
      _ ≤ (m : ℝ) * setNorm (polarSet F) * paramSpaceDist p q := abs_weberObj_sub_le hk hF p q
      _ ≤ (m : ℝ) * setNorm (polarSet F) * (2 * dist p q) :=
          mul_le_mul_of_nonneg_left (paramSpaceDist_le_two_mul_dist p q) hconst_nn
      _ = 2 * ((m : ℝ) * setNorm (polarSet F)) * dist p q := by ring
  change _ ≤ _ + 2 * ((m : ℝ) * setNorm (polarSet F)) * dist p q
  linarith

private theorem optimalValue_sub_le_aux {d m k : ℕ} [NeZero d] (hk : 0 < k) {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (Ω Ω' : Fin m → CompactTarget d) :
    optimalValue hk F Ω - optimalValue hk F Ω' ≤
      (m : ℝ) * setNorm (polarSet F) * dist Ω Ω' := by
  by_cases hm : m = 0
  · subst hm
    have h0 : ∀ Θ : Fin 0 → CompactTarget d, optimalValue hk F Θ = 0 := by
      intro Θ
      have hfn : ∀ x : CenterSpace d k, weberObj hk F Θ x = 0 := fun x ↦ by simp [weberObj_def]
      rw [optimalValue_def]
      have hrng : Set.range (weberObj hk F Θ) = {0} := by
        ext r
        simp [hfn, eq_comm]
      rw [hrng, csInf_singleton]
    simp [h0]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    obtain ⟨y, hy⟩ := nonempty_globalSolSet hm_pos hk hF Ω'
    rw [mem_globalSolSet_iff] at hy
    have hle1 : optimalValue hk F Ω ≤ weberObj hk F Ω y := optimalValue_le_weberObj hk F Ω y
    have hdiff : weberObj hk F Ω y - weberObj hk F Ω' y ≤
        (m : ℝ) * setNorm (polarSet F) * dist Ω Ω' := by
      have h := (le_abs_self _).trans (abs_weberObj_sub_le hk hF (y, Ω) (y, Ω'))
      simpa [paramSpaceDist_def] using h
    linarith

/-- **Theorem (`\label{O.V.F_Lipschitz_4}`, inequality form)**: The optimal value function
$v_k : \mathcal{K}^m \to \mathbb{R}$ is $m\|F^\circ\|$-Lipschitz continuous on $\mathcal{K}^m$:
$|v_k(\Omega) - v_k(\widehat{\Omega})| \le m\|F^\circ\|\, d_{\mathcal{K}^m}(\Omega,
\widehat{\Omega})$. -/
theorem abs_optimalValue_sub_le {d m k : ℕ} [NeZero d] (hk : 0 < k) {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (Ω Ω' : Fin m → CompactTarget d) :
    |optimalValue hk F Ω - optimalValue hk F Ω'| ≤
      (m : ℝ) * setNorm (polarSet F) * dist Ω Ω' := by
  refine abs_sub_le_iff.2 ⟨optimalValue_sub_le_aux hk hF Ω Ω', ?_⟩
  rw [dist_comm]
  exact optimalValue_sub_le_aux hk hF Ω' Ω

/-- **Theorem (`\label{O.V.F_Lipschitz_4}`, `LipschitzWith` form)**:
$v_k$ is $m\|F^\circ\|$-Lipschitz continuous on $\mathcal{K}^m$. -/
theorem lipschitzWith_optimalValue {d k : ℕ} (m : ℕ) [NeZero d] (hk : 0 < k) {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) :
    LipschitzWith ⟨(m : ℝ) * setNorm (polarSet F),
      mul_nonneg (Nat.cast_nonneg m) (setNorm_polarSet_pos hF).le⟩
      (optimalValue (m := m) hk F) := by
  refine LipschitzWith.of_le_add_mul _ fun Ω Ω' ↦ ?_
  have h1 := (le_abs_self _).trans (abs_optimalValue_sub_le hk hF Ω Ω')
  change _ ≤ _ + (m : ℝ) * setNorm (polarSet F) * dist Ω Ω'
  linarith

/-! ### 3. Stability of Global Solution Mappings (Section 6.1) -/

/-- A set-valued mapping $G : (\mathcal{K}^m, d_{\mathcal{K}^m}) \rightrightarrows
(\mathbb{R}^d)^k$ is *closed* at $\widehat{\Omega}$ if for every sequence
$(\Omega_n, x_n) \in \mathrm{gph}(G)$ with $\Omega_n \to \widehat{\Omega}$ and
$x_n \to \overline{x}$, one has $\overline{x} \in G(\widehat{\Omega})$ (Section 6.1). -/
def IsClosedMapAt {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (G : X → Set Z) (xhat : X) : Prop :=
  ∀ (u : ℕ → X) (z : ℕ → Z) (zbar : Z),
    (∀ n, z n ∈ G (u n)) → Tendsto u atTop (𝓝 xhat) → Tendsto z atTop (𝓝 zbar) → zbar ∈ G xhat

/-- Definitional unfolding of `IsClosedMapAt`. -/
theorem isClosedMapAt_def {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (G : X → Set Z) (xhat : X) :
    IsClosedMapAt G xhat =
      (∀ (u : ℕ → X) (z : ℕ → Z) (zbar : Z),
        (∀ n, z n ∈ G (u n)) → Tendsto u atTop (𝓝 xhat) → Tendsto z atTop (𝓝 zbar) →
        zbar ∈ G xhat) := rfl

namespace SetValuedOptimization

abbrev IsGraphClosed {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (G : X → Set Z) : Prop :=
  PaperLib.VariationalAnalysis.IsGraphClosed G

abbrev IsUpperContinuousAt {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (S : Set X) (G : X → Set Z) (x₀ : X) : Prop :=
  PaperLib.VariationalAnalysis.IsUpperContinuousAt S G x₀

abbrev IsLowerContinuousAt {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (S : Set X) (G : X → Set Z) (x₀ : X) : Prop :=
  PaperLib.VariationalAnalysis.IsLowerContinuousAt S G x₀

end SetValuedOptimization

/-- Any globally graph-closed correspondence (`SetValuedOptimization.IsGraphClosed`) is sequentially
closed at every point. -/
theorem isClosedMapAt_of_isGraphClosed {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {G : X → Set Z} (hG : SetValuedOptimization.IsGraphClosed G) (xhat : X) :
    IsClosedMapAt G xhat :=
  fun _ _ _ hz htu htz ↦ PaperLib.VariationalAnalysis.IsGraphClosed.mem_of_tendsto hG htu hz htz

/-- A set-valued mapping $G : (\mathcal{K}^m, d_{\mathcal{K}^m}) \rightrightarrows
(\mathbb{R}^d)^k$ is *inner semicontinuous* at $(\widehat{\Omega}, \overline{x}) \in
\mathrm{gph}(G)$ if for every open set $V \subseteq (\mathbb{R}^d)^k$ with
$\overline{x} \in V$, there exists a neighborhood $U \in \mathcal{N}(\widehat{\Omega})$ such that
$G(\Omega) \cap V \ne \emptyset$ for all $\Omega \in U$ (Section 6.1). -/
def IsInnerSemicontinuousAt {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (G : X → Set Z) (xhat : X) (zbar : Z) : Prop :=
  zbar ∈ G xhat ∧ ∀ V : Set Z, IsOpen V → zbar ∈ V →
    ∃ U ∈ 𝓝 xhat, ∀ u ∈ U, (G u ∩ V).Nonempty

/-- Definitional unfolding of `IsInnerSemicontinuousAt`. -/
theorem isInnerSemicontinuousAt_def {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (G : X → Set Z) (xhat : X) (zbar : Z) :
    IsInnerSemicontinuousAt G xhat zbar =
      (zbar ∈ G xhat ∧ ∀ V : Set Z, IsOpen V → zbar ∈ V →
        ∃ U ∈ 𝓝 xhat, ∀ u ∈ U, (G u ∩ V).Nonempty) := rfl

/-- If $G$ is inner semicontinuous at every point $(\widehat{x}, \overline{z}) \in
\mathrm{gph}(G)$, then $G$ is lower semicontinuous at $\widehat{x}$
(`SetValuedOptimization.IsLowerContinuousAt`). -/
theorem isLowerContinuousAt_of_forall_isInnerSemicontinuousAt {X Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] {G : X → Set Z} {xhat : X}
    (h : ∀ zbar ∈ G xhat, IsInnerSemicontinuousAt G xhat zbar) :
    SetValuedOptimization.IsLowerContinuousAt Set.univ G xhat := by
  refine ⟨Set.mem_univ xhat, fun V hV ⟨zbar, hzbarG, hzbarV⟩ ↦ ?_⟩
  obtain ⟨U, hU, hinter⟩ := (h zbar hzbarG).2 V hV hzbarV
  exact ⟨U, hU, fun u hu ↦ hinter u hu.1⟩

/-- The global optimal solution mapping $S_k : (\mathcal{K}^m, d_{\mathcal{K}^m})
\rightrightarrows (\mathbb{R}^d)^k$. -/
def globalSolMap {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d)) :
    (Fin m → CompactTarget d) → Set (CenterSpace d k) :=
  globalSolSet hk F

/-- Definitional unfolding of `globalSolMap`. -/
theorem globalSolMap_def {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) :
    globalSolMap hk F Ω = globalSolSet hk F Ω := rfl

/-- Joint continuity of `(Ω, x) ↦ weberObj hk F Ω x`. -/
private theorem continuous_uncurry_weberObj {d m k : ℕ} [NeZero d] (hk : 0 < k)
    {F : Set (Euclid d)} (hF : VariationalAnalysis.IsAdmissibleDynamics F) :
    Continuous (fun p : (Fin m → CompactTarget d) × CenterSpace d k ↦ weberObj hk F p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  let L : ℝ := (m : ℝ) * setNorm (polarSet F) + 1
  have hL_pos : 0 < L := by
    have : 0 ≤ (m : ℝ) * setNorm (polarSet F) :=
      mul_nonneg (Nat.cast_nonneg m) (setNorm_polarSet_pos hF).le
    linarith
  refine ⟨ε / (2 * L), div_pos hε (by positivity), fun q hq ↦ ?_⟩
  rw [Real.dist_eq]
  have hbound := abs_weberObj_sub_le hk hF (q.2, q.1) (p.2, p.1)
  have hdist : paramSpaceDist (q.2, q.1) (p.2, p.1) ≤ 2 * dist q p := by
    rw [paramSpaceDist_def, Prod.dist_eq, dist_eq_norm]
    linarith [le_max_left (dist q.1 p.1) ‖q.2 - p.2‖, le_max_right (dist q.1 p.1) ‖q.2 - p.2‖]
  have hL_le : (m : ℝ) * setNorm (polarSet F) ≤ L := by dsimp only [L]; linarith
  have hstep : |weberObj hk F q.1 q.2 - weberObj hk F p.1 p.2| ≤ L * (2 * dist q p) := by
    calc |weberObj hk F q.1 q.2 - weberObj hk F p.1 p.2|
        ≤ (m : ℝ) * setNorm (polarSet F) * paramSpaceDist (q.2, q.1) (p.2, p.1) := hbound
      _ ≤ L * paramSpaceDist (q.2, q.1) (p.2, p.1) :=
          mul_le_mul_of_nonneg_right hL_le (paramSpaceDist_nonneg _ _)
      _ ≤ L * (2 * dist q p) := mul_le_mul_of_nonneg_left hdist hL_pos.le
  have hlt : L * (2 * dist q p) < ε := by
    calc L * (2 * dist q p) < L * (2 * (ε / (2 * L))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hq two_pos) hL_pos
      _ = ε := by field_simp [hL_pos.ne']
  exact hstep.trans_lt hlt

/-- The global solution mapping $S_k$ has closed graph in
$\mathcal{K}^m \times (\mathbb{R}^d)^k$ (Proposition `\label{G.S.Mapping_3}`). -/
theorem isGraphClosed_globalSolMap {d k : ℕ} (m : ℕ) [NeZero d] (hk : 0 < k)
    {F : Set (Euclid d)} (hF : VariationalAnalysis.IsAdmissibleDynamics F) :
    SetValuedOptimization.IsGraphClosed (globalSolMap (m := m) hk F) := by
  dsimp only [SetValuedOptimization.IsGraphClosed]
  rw [PaperLib.VariationalAnalysis.isGraphClosed_def]
  have hgraph : SetValuedMap.graph (globalSolMap (m := m) hk F) =
      {p : (Fin m → CompactTarget d) × CenterSpace d k |
        weberObj hk F p.1 p.2 - optimalValue hk F p.1 = 0} := by
    ext ⟨Ω, x⟩
    simp [SetValuedMap.mem_graph_iff, globalSolMap_def, mem_globalSolSet_iff, sub_eq_zero]
  rw [hgraph]
  have hcont_f := continuous_uncurry_weberObj (m := m) hk hF
  have hcont_v : Continuous (fun p : (Fin m → CompactTarget d) × CenterSpace d k ↦
      optimalValue hk F p.1) :=
    (lipschitzWith_optimalValue m hk hF).continuous.comp continuous_fst
  exact isClosed_singleton.preimage (hcont_f.sub hcont_v)

/-- **Proposition**: $S_k$ is closed at any $\Omega \in \mathcal{K}^m$. -/
theorem isClosedMapAt_globalSolMap {d m k : ℕ} [NeZero d] (hk : 0 < k) {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (Ω : Fin m → CompactTarget d) :
    IsClosedMapAt (globalSolMap hk F) Ω :=
  isClosedMapAt_of_isGraphClosed (isGraphClosed_globalSolMap m hk hF) Ω

/-- **Theorem**: Let $\widehat{\Omega} \in \mathcal{K}^m$ and let $U_0$
be a neighborhood of $\widehat{\Omega}$. Suppose there exists a compact set
$W \subseteq (\mathbb{R}^d)^k$ such that $S_k(\Omega) \subseteq W$ for all $\Omega \in U_0$. Then
the global solution mapping $S_k$ is upper semicontinuous at $\widehat{\Omega}$. -/
theorem isUpperContinuousAt_globalSolMap {d m k : ℕ} [NeZero d] (hk : 0 < k)
    {F : Set (Euclid d)} (hF : VariationalAnalysis.IsAdmissibleDynamics F)
    (Ωhat : Fin m → CompactTarget d) {U₀ : Set (Fin m → CompactTarget d)} (hU₀ : U₀ ∈ 𝓝 Ωhat)
    {W : Set (CenterSpace d k)} (hW_comp : IsCompact W)
    (hsub : ∀ Ω ∈ U₀, globalSolMap hk F Ω ⊆ W) :
    SetValuedOptimization.IsUpperContinuousAt Set.univ (globalSolMap hk F) Ωhat := by
  have hloc_bdd :
      PaperLib.VariationalAnalysis.IsLocallyBoundedAt Set.univ (globalSolMap hk F) Ωhat := by
    refine ⟨Set.mem_univ Ωhat, U₀, hU₀, hW_comp.isBounded.subset ?_⟩
    simp only [Set.iUnion_subset_iff, Set.mem_inter_iff, Set.mem_univ, and_true]
    exact hsub
  have hseq_comp :
      PaperLib.VariationalAnalysis.IsSeqCompactMapAt Set.univ (globalSolMap hk F) Ωhat :=
    PaperLib.VariationalAnalysis.isSeqCompactMapAt_of_isLocallyBoundedAt_of_isGraphClosed
      hloc_bdd (isGraphClosed_globalSolMap m hk hF)
  exact (PaperLib.VariationalAnalysis.isSeqCompactMapAt_iff_isUpperContinuousAt_and_isCompact.1
    hseq_comp).1

/-- **Proposition**: Let $\widehat{\Omega} \in \mathcal{K}^m$
($m \ge 1$, $k \ge 2$). If $S_k(\widehat{\Omega})$ is compact, then there exists a neighborhood
$U \in \mathcal{N}(\widehat{\Omega})$ such that $S_k(\Omega)$ is compact for every
$\Omega \in U$. -/
theorem eventually_isCompact_globalSolSet {d m k : ℕ} [NeZero d] (hm : 0 < m) (hk : 2 ≤ k)
    {F : Set (Euclid d)} (hF : VariationalAnalysis.IsAdmissibleDynamics F)
    (Ωhat : Fin m → CompactTarget d)
    (hcomp : IsCompact (globalSolMap (by omega : 0 < k) F Ωhat)) :
    ∃ U ∈ 𝓝 Ωhat, ∀ Ω ∈ U, IsCompact (globalSolMap (by omega : 0 < k) F Ω) := by
  have hk_pos : 0 < k := by omega
  have hk1_pos : 0 < k - 1 := by omega
  let v : (Fin m → CompactTarget d) → ℝ :=
    fun Θ ↦ optimalValue hk1_pos F Θ - optimalValue hk_pos F Θ
  have hv_cont : Continuous v :=
    (lipschitzWith_optimalValue m hk1_pos hF).continuous.sub
      (lipschitzWith_optimalValue m hk_pos hF).continuous
  have hv_pos : 0 < v Ωhat := by
    have hlt := (isCompact_globalSolSet_iff hm hk hF Ωhat).1 hcomp
    dsimp only [v]
    linarith
  refine ⟨{Θ : Fin m → CompactTarget d | 0 < v Θ},
    (isOpen_lt continuous_const hv_cont).mem_nhds hv_pos, fun Ω hΩ ↦ ?_⟩
  rw [globalSolMap_def, isCompact_globalSolSet_iff hm hk hF Ω]
  dsimp only [v, Set.mem_ofPred_eq] at hΩ
  linarith

/-! ### 4. Stability of Local Solution Mappings (Section 6.2) -/

/-- The local optimal solution mapping $S_k^{\mathrm{loc}} : (\mathcal{K}^m, d_{\mathcal{K}^m})
\rightrightarrows (\mathbb{R}^d)^k$. -/
def localSolMap {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d)) :
    (Fin m → CompactTarget d) → Set (CenterSpace d k) :=
  localSolSet hk F

/-- Definitional unfolding of `localSolMap`. -/
theorem localSolMap_def {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) :
    localSolMap hk F Ω = localSolSet hk F Ω := rfl

/-- **Proposition**: Let $\widehat{x} \in
S_k^{\mathrm{loc}}(\widehat{\Omega})$ be a strict local optimal solution of the generalized
multi-source Weber problem at $\widehat{\Omega} \in \mathcal{K}^m$. Then the local solution
mapping $S_k^{\mathrm{loc}}$ is inner semicontinuous at $(\widehat{\Omega}, \widehat{x})$. -/
theorem isInnerSemicontinuousAt_localSolMap {d m k : ℕ} [NeZero d] (hk : 0 < k)
    {F : Set (Euclid d)} (hF : VariationalAnalysis.IsAdmissibleDynamics F)
    (Ωhat : Fin m → CompactTarget d) (xhat : CenterSpace d k)
    (hstrict : IsStrictLocalOptimalSol hk F Ωhat xhat) :
    IsInnerSemicontinuousAt (localSolMap hk F) Ωhat xhat := by
  refine ⟨hstrict.isLocalOptimalSol, fun V hV hxhatV ↦ ?_⟩
  by_contra! hnot
  have hex_seq : ∀ n : ℕ, ∃ Ω : Fin m → CompactTarget d,
      Ω ∈ Metric.ball Ωhat ((1 : ℝ) / ((n : ℝ) + 1)) ∧ localSolMap hk F Ω ∩ V = ∅ := by
    intro n
    exact hnot (Metric.ball Ωhat ((1 : ℝ) / ((n : ℝ) + 1)))
      (Metric.ball_mem_nhds Ωhat (by positivity))
  choose Ω_seq hΩ_ball hΩ_empty using hex_seq
  have hΩ_tendsto : Tendsto Ω_seq atTop (𝓝 Ωhat) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (Metric.mem_ball.1 (hΩ_ball n)).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨ε₀, hε₀, hmin₀⟩ := hstrict
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 hV xhat hxhatV
  let ε₁ : ℝ := min (ε₀ / 2) (δ / 2)
  have hε₁ : 0 < ε₁ := lt_min (half_pos hε₀) (half_pos hδ)
  have hball_sub_V : Metric.closedBall xhat ε₁ ⊆ V := by
    intro x hx
    refine hδ_sub (Metric.mem_ball.2 ?_)
    have h1 : dist x xhat ≤ ε₁ := Metric.mem_closedBall.1 hx
    have h2 : ε₁ ≤ δ / 2 := min_le_right _ _
    linarith
  have hball_sub_ε₀ : Metric.closedBall xhat ε₁ ⊆ Metric.ball xhat ε₀ := by
    intro x hx
    rw [Metric.mem_ball]
    have h1 : dist x xhat ≤ ε₁ := Metric.mem_closedBall.1 hx
    have h2 : ε₁ ≤ ε₀ / 2 := min_le_left _ _
    linarith
  have hcomp_cb : IsCompact (Metric.closedBall xhat ε₁) := isCompact_closedBall xhat ε₁
  have hne_cb : (Metric.closedBall xhat ε₁).Nonempty := Metric.nonempty_closedBall.2 hε₁.le
  have hex_min_n : ∀ n : ℕ, ∃ x ∈ Metric.closedBall xhat ε₁,
      ∀ y ∈ Metric.closedBall xhat ε₁, weberObj hk F (Ω_seq n) x ≤ weberObj hk F (Ω_seq n) y := by
    intro n
    obtain ⟨x, hx_mem, hx_min⟩ :=
      hcomp_cb.exists_isMinOn hne_cb (continuous_weberObj hk hF (Ω_seq n)).continuousOn
    exact ⟨x, hx_mem, fun y hy ↦ hx_min hy⟩
  choose x_seq hx_mem hx_min using hex_min_n
  obtain ⟨xbar, hxbar_cb, φ, hφ_mono, hx_tendsto⟩ := hcomp_cb.tendsto_subseq hx_mem
  have h_lim_min : ∀ y ∈ Metric.closedBall xhat ε₁,
      weberObj hk F Ωhat xbar ≤ weberObj hk F Ωhat y := by
    intro y hy
    have hΩ_sub : Tendsto (Ω_seq ∘ φ) atTop (𝓝 Ωhat) := hΩ_tendsto.comp hφ_mono.tendsto_atTop
    have h_tendsto_f : ∀ (u : ℕ → CenterSpace d k) (ubar : CenterSpace d k),
        Tendsto u atTop (𝓝 ubar) →
        Tendsto (fun n ↦ weberObj hk F (Ω_seq (φ n)) (u n)) atTop
          (𝓝 (weberObj hk F Ωhat ubar)) := by
      intro u ubar htu
      rw [Metric.tendsto_atTop] at htu hΩ_sub ⊢
      intro η hη
      let L : ℝ := (m : ℝ) * setNorm (polarSet F) + 1
      have hL_pos : 0 < L := by
        have : 0 ≤ (m : ℝ) * setNorm (polarSet F) :=
          mul_nonneg (Nat.cast_nonneg m) (setNorm_polarSet_pos hF).le
        linarith
      obtain ⟨N₁, hN₁⟩ := htu (η / (2 * L)) (div_pos hη (by positivity))
      obtain ⟨N₂, hN₂⟩ := hΩ_sub (η / (2 * L)) (div_pos hη (by positivity))
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      have h1 := hN₁ n (le_trans (le_max_left N₁ N₂) hn)
      have h2 := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
      rw [dist_eq_norm] at h1
      have hbound := abs_weberObj_sub_le hk hF (u n, Ω_seq (φ n)) (ubar, Ωhat)
      have hL_le : (m : ℝ) * setNorm (polarSet F) ≤ L := by dsimp only [L]; linarith
      calc |weberObj hk F (Ω_seq (φ n)) (u n) - weberObj hk F Ωhat ubar|
          ≤ (m : ℝ) * setNorm (polarSet F) * paramSpaceDist (u n, Ω_seq (φ n)) (ubar, Ωhat) :=
            hbound
        _ ≤ L * paramSpaceDist (u n, Ω_seq (φ n)) (ubar, Ωhat) :=
            mul_le_mul_of_nonneg_right hL_le (paramSpaceDist_nonneg _ _)
        _ < L * (η / (2 * L) + η / (2 * L)) := by
            apply mul_lt_mul_of_pos_left _ hL_pos
            rw [paramSpaceDist_def]
            dsimp only
            dsimp only [Function.comp_apply] at h2
            linarith
        _ = η := by
            field_simp [hL_pos.ne']
            ring
    exact le_of_tendsto_of_tendsto (h_tendsto_f _ xbar hx_tendsto)
      (h_tendsto_f _ y tendsto_const_nhds)
      (Eventually.of_forall fun n ↦ hx_min (φ n) y hy)
  have hxbar_eq : xbar = xhat := by
    by_contra hne
    have hlt := hmin₀ xbar ⟨hball_sub_ε₀ hxbar_cb, hne⟩
    have hle := h_lim_min xhat (Metric.mem_closedBall_self hε₁.le)
    linarith
  rw [hxbar_eq] at hx_tendsto
  have hev_ball : ∀ᶠ n in atTop, x_seq (φ n) ∈ Metric.ball xhat ε₁ :=
    hx_tendsto (Metric.ball_mem_nhds xhat hε₁)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev_ball
  have hxN_ball : x_seq (φ N) ∈ Metric.ball xhat ε₁ := hN N le_rfl
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball (x_seq (φ N)) hxN_ball
  have hxN_loc : x_seq (φ N) ∈ localSolMap hk F (Ω_seq (φ N)) := by
    refine ⟨r, hr_pos, fun y hy ↦ ?_⟩
    exact hx_min (φ N) y (Metric.ball_subset_closedBall (hr_sub hy))
  have hxN_V : x_seq (φ N) ∈ V := hball_sub_V (Metric.ball_subset_closedBall hxN_ball)
  have hne_inter : (localSolMap hk F (Ω_seq (φ N)) ∩ V).Nonempty := ⟨x_seq (φ N), hxN_loc, hxN_V⟩
  rw [hΩ_empty (φ N)] at hne_inter
  exact Set.not_nonempty_empty hne_inter

/-- Corollary of Proposition `\label{L.S.Mapping_2}`: if every point of
$S_k^{\mathrm{loc}}(\widehat{\Omega})$ is a strict local optimal solution, then
$S_k^{\mathrm{loc}}$ is lower semicontinuous at $\widehat{\Omega}$
(`SetValuedOptimization.IsLowerContinuousAt`). -/
theorem isLowerContinuousAt_localSolMap {d m k : ℕ} [NeZero d] (hk : 0 < k)
    {F : Set (Euclid d)} (hF : VariationalAnalysis.IsAdmissibleDynamics F)
    (Ωhat : Fin m → CompactTarget d)
    (hstrict_all : ∀ x ∈ localSolMap hk F Ωhat, IsStrictLocalOptimalSol hk F Ωhat x) :
    SetValuedOptimization.IsLowerContinuousAt Set.univ (localSolMap hk F) Ωhat := by
  refine ⟨Set.mem_univ Ωhat, fun V hV ⟨xhat, hxhat_sol, hxhat_V⟩ ↦ ?_⟩
  obtain ⟨U, hU, hinter⟩ := (isInnerSemicontinuousAt_localSolMap hk hF Ωhat xhat
    (hstrict_all xhat hxhat_sol)).2 V hV hxhat_V
  refine ⟨U, hU, fun Ω hΩ ↦ hinter Ω hΩ.1⟩

end Papers.arxiv_2607_27900
