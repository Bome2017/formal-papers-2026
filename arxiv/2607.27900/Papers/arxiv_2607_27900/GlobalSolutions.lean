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

public import Papers.arxiv_2607_27900.Basic
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Global Optimal Solutions of the Generalized Multi-Source Weber Problem

Existence, closedness, compactness criteria, natural clustering, attraction sets, and unboundedness
vs. boundedness characterizations for global optimal solutions of the generalized multi-source
Weber problem with set-valued targets, formalized from Section 4.1 of V. S. T. Long, N. M. Nam,
T. H. Tai, and C. Tammer, *The Existence and Stability of Generalized Multi-Source Weber Problems*
(`arXiv:2607.27900`).

## Main declarations

- `Papers.arxiv_2607_27900.continuous_weberObj`: joint continuity of $x \mapsto f_k(x, \Omega)$.
- `Papers.arxiv_2607_27900.nonempty_globalSolSet`,
  `Papers.arxiv_2607_27900.isClosed_globalSolSet`: nonemptiness and closedness of the global
  optimal solution set $S_k$.
- `Papers.arxiv_2607_27900.isCompact_globalSolSet_one`,
  `Papers.arxiv_2607_27900.convexOn_weberObj_one`,
  `Papers.arxiv_2607_27900.convex_globalSolSet_one`: compactness of $S_1$ and convexity under
  convex targets.
- `Papers.arxiv_2607_27900.exampleUnboundedSolSet_unbounded`,
  `Papers.arxiv_2607_27900.exampleUnboundedSolSet_not_isCompact`: explicit $d = m = k = 2$
  counterexample showing $S_2$ can be unbounded.
- `Papers.arxiv_2607_27900.isCompact_globalSolSet_iff`: equivalence between compactness of $S_k$
  ($k \ge 2$) and strict optimal-value drop $v_k(\Omega) < v_{k-1}(\Omega)$.
- `Papers.arxiv_2607_27900.attractionSet`, `Papers.arxiv_2607_27900.IsAttractive`,
  `Papers.arxiv_2607_27900.naturalCluster`: attraction sets $A_{x^j}$ and natural clustering
  $\{A^1, \dots, A^k\}$.
- `Papers.arxiv_2607_27900.drop_far_center_mem_globalSolSet`,
  `Papers.arxiv_2607_27900.unbounded_globalSolSet_of_far_center`: removal of an outlying optimal
  center $\overline{x}^j \notin \Omega^{i_0}[r^{i_0}]$ preserves optimality in $S_{k-1}$ and forces
  $S_k$ to be unbounded.
- `Papers.arxiv_2607_27900.isCompact_globalSolSet_of_pairwiseDisjoint`,
  `Papers.arxiv_2607_27900.mem_enlargement_of_mem_globalSolSet_of_pairwiseDisjoint`: compactness
  of $S_k$ and explicit enlargement localization under pairwise disjoint targets.

## Source correspondence

Anchored to `LNTT-Weber_problem-260423.tex` (`arXiv:2607.27900`),
Section 4.1:
- `\label{G.O.Solution_2}`: `continuous_weberObj`, `nonempty_globalSolSet`, `isClosed_globalSolSet`.
- `\label{temp_label_1}` and subsequent convex remark: `isCompact_globalSolSet_one`,
  `convexOn_weberObj_one`, `convex_globalSolSet_one`.
- `\label{G.O.Solutions_4}`: `exampleDynamicsSet`, `exampleTargetOne`, `exampleTargetTwo`,
  `isAdmissibleDynamics_exampleDynamicsSet`, `exampleUnboundedSolSet_optimalValue_eq_zero`,
  `exampleUnboundedSolSet_ray_subset`, `exampleUnboundedSolSet_unbounded`,
  `exampleUnboundedSolSet_not_isCompact`.
- `\label{G.O.Solutions_5}`: `optimalValue_le_optimalValue_pred`, `isCompact_globalSolSet_iff`.
- `\label{G.O.Solutions_7}`, `\eqref{A^j_A_x^j_relationship}`:
  `attractionSet`, `attractionSet_def`, `mem_attractionSet_iff`, `IsAttractive`,
  `isAttractive_def`, `isAttractive_iff`, `naturalCluster`, `naturalCluster_def`,
  `naturalCluster_eq_sdiff`.
- `\label{G.O.Solutions_9}` (`\eqref{ri0}`): `outlierRadius`, `outlierRadius_def`,
  `drop_far_center_mem_globalSolSet`, `unbounded_globalSolSet_of_far_center`.
- `\label{G.O.Solutions_11}` (`\eqref{key999}`):
  `isCompact_globalSolSet_of_pairwiseDisjoint`,
  `mem_enlargement_of_mem_globalSolSet_of_pairwiseDisjoint`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_27900

open Filter Set Topology
open scoped Pointwise NNReal

/-! ### 1. Continuity of the Objective and Existence / Closedness of Global Solutions -/

/-- The objective function $x \mapsto f_k(x, \Omega)$ is continuous on $(\mathbb{R}^d)^k$. -/
theorem continuous_weberObj {d m k : ℕ} (hk : 0 < k) {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (Ω : Fin m → CompactTarget d) :
    Continuous (weberObj hk F Ω) := by
  classical
  have hfn : weberObj hk F Ω = fun x : CenterSpace d k ↦
      ∑ i : Fin m, Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
        (fun j : Fin k ↦ minTime F (Ω i) (x.ofLp j)) := by
    ext x
    exact weberObj_def hk F Ω x
  rw [hfn]
  have hterm : ∀ i : Fin m, Continuous fun x : CenterSpace d k ↦
      Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
        (fun j : Fin k ↦ minTime F (Ω i) (x.ofLp j)) := by
    intro i
    suffices hsub : ∀ (s : Finset (Fin k)) (hs : s.Nonempty),
        Continuous fun x : CenterSpace d k ↦ s.inf' hs (fun j : Fin k ↦ minTime F (Ω i) (x.ofLp j))
      from hsub Finset.univ (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      exact absurd hs (by simp)
    | @insert a s ha ih =>
      by_cases hs' : s.Nonempty
      · simp only [Finset.inf'_insert hs']
        exact ((VariationalAnalysis.continuous_minimalTime hF (Ω i).nonempty).comp
          (PiLp.continuous_apply 2 _ a)).min (ih hs')
      · rw [Finset.not_nonempty_iff_eq_empty] at hs'
        subst hs'
        simp only
        exact (VariationalAnalysis.continuous_minimalTime hF (Ω i).nonempty).comp
          (PiLp.continuous_apply 2 _ a)
  refine Finset.induction_on (Finset.univ : Finset (Fin m)) (by simp [continuous_const]) ?_
  intro i s hi ih
  simp only [Finset.sum_insert hi]
  exact (hterm i).add ih

/-- Index injection skipping `j₀ : Fin k`. -/
def skipIdx {k : ℕ} (j₀ : Fin k) (j : Fin (k - 1)) : Fin k :=
  ⟨if j.1 < j₀.1 then j.1 else j.1 + 1, by
    have hj := j.2
    have hj₀ := j₀.2
    split_ifs <;> omega⟩

theorem skipIdx_ne {k : ℕ} (j₀ : Fin k) (j : Fin (k - 1)) : skipIdx j₀ j ≠ j₀ := by
  intro h
  have hv : (skipIdx j₀ j).1 = j₀.1 := congrArg Fin.val h
  dsimp only [skipIdx] at hv
  split_ifs at hv with hlt <;> omega

theorem exists_skipIdx_eq {k : ℕ} {j₀ r : Fin k} (hr : r ≠ j₀) :
    ∃ j : Fin (k - 1), skipIdx j₀ j = r := by
  have hne : r.1 ≠ j₀.1 := Fin.val_ne_of_ne hr
  have hr2 := r.2
  have hj₀2 := j₀.2
  by_cases hlt : r.1 < j₀.1
  · refine ⟨⟨r.1, by omega⟩, Fin.ext ?_⟩
    simp [skipIdx, hlt]
  · refine ⟨⟨r.1 - 1, by omega⟩, Fin.ext ?_⟩
    have hnot : ¬ (r.1 - 1 < j₀.1) := by omega
    simp only [skipIdx, hnot, ↓reduceIte]
    omega

/-- Drop coordinate `j₀ : Fin k` from `x : CenterSpace d k`. -/
noncomputable def dropCoord {d k : ℕ} (j₀ : Fin k) (x : CenterSpace d k) :
    CenterSpace d (k - 1) :=
  WithLp.toLp 2 fun j : Fin (k - 1) ↦ x (skipIdx j₀ j)

@[simp]
theorem dropCoord_apply {d k : ℕ} (j₀ : Fin k) (x : CenterSpace d k) (j : Fin (k - 1)) :
    (dropCoord j₀ x).ofLp j = x.ofLp (skipIdx j₀ j) := rfl

/-- Append a point `y : Euclid d` at the end of `x : CenterSpace d (k - 1)`. -/
noncomputable def appendCoord {d k : ℕ} (x : CenterSpace d (k - 1)) (y : Euclid d) :
    CenterSpace d k :=
  WithLp.toLp 2 fun j : Fin k ↦ if h : j.1 < k - 1 then x ⟨j.1, h⟩ else y

@[simp]
theorem appendCoord_apply_of_lt {d k : ℕ} (x : CenterSpace d (k - 1)) (y : Euclid d)
    {j : Fin k} (hj : j.1 < k - 1) :
    (appendCoord x y).ofLp j = x.ofLp ⟨j.1, hj⟩ := by
  change (if h : j.1 < k - 1 then x.ofLp ⟨j.1, h⟩ else y) = x.ofLp ⟨j.1, hj⟩
  exact dite_eq_left_of_eq_true (eq_true hj)

@[simp]
theorem appendCoord_apply_last {d k : ℕ} (hk : 2 ≤ k) (x : CenterSpace d (k - 1)) (y : Euclid d) :
    (appendCoord x y).ofLp ⟨k - 1, by omega⟩ = y := by
  change (if h : k - 1 < k - 1 then x.ofLp ⟨k - 1, h⟩ else y) = y
  exact dite_eq_right_of_eq_false (eq_false (lt_irrefl _))

/-- Monotonicity of the objective when appending a center:
$f_k(x^1, \dots, x^{k-1}, y^*) \le f_{k-1}(x^1, \dots, x^{k-1})$. -/
theorem weberObj_appendCoord_le {d m k : ℕ} (hk : 2 ≤ k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (x : CenterSpace d (k - 1)) (y : Euclid d) :
    weberObj (by omega : 0 < k) F Ω (appendCoord x y) ≤
      weberObj (by omega : 0 < k - 1) F Ω x := by
  rw [weberObj_def, weberObj_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.le_inf'_iff]
  intro j _
  have hlt : (⟨j.1, by omega⟩ : Fin k).1 < k - 1 := j.2
  have hle := Finset.inf'_le (f := fun r : Fin k ↦ minTime F (Ω i) ((appendCoord x y).ofLp r))
    (Finset.mem_univ ⟨j.1, by omega⟩)
  rwa [appendCoord_apply_of_lt x y hlt] at hle

/-- Monotonicity of the optimal value in the number of centers: $v_k(\Omega) \le v_{k-1}(\Omega)$
for all $k \ge 2$. -/
theorem optimalValue_le_optimalValue_pred {d m k : ℕ} (hk : 2 ≤ k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) :
    optimalValue (by omega : 0 < k) F Ω ≤ optimalValue (by omega : 0 < k - 1) F Ω := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  exact (optimalValue_le_weberObj (by omega : 0 < k) F Ω (appendCoord x 0)).trans
    (weberObj_appendCoord_le hk F Ω x 0)

/-- **Theorem (`\label{G.O.Solution_2}`, part 1)**: For any admissible dynamics set $F$, nonempty
family of compact targets $\{\Omega^i\}_{i \in I}$ ($m \ge 1$), and $k \ge 1$, the set of global
optimal solutions $S_k$ is nonempty. -/
theorem nonempty_globalSolSet {d m k : ℕ} (hm : 0 < m) (hk : 0 < k) {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (Ω : Fin m → CompactTarget d) :
    (globalSolSet hk F Ω).Nonempty := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let i₀ : Fin m := ⟨0, hm⟩
  obtain ⟨ω₀, hω₀⟩ := (Ω i₀).nonempty
  let t₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ minTime F (Ω i) ω₀)
  let U_set : Set (Euclid d) := ⋃ i : Fin m, (Ω i : Set (Euclid d))
  have hU_ne : U_set.Nonempty := ⟨ω₀, Set.mem_iUnion.2 ⟨i₀, hω₀⟩⟩
  have hU_comp : IsCompact U_set := isCompact_iUnion fun i ↦ (Ω i).isCompact
  let g : Euclid d → ℝ := fun ω ↦ minTimePt F ω₀ ω
  have hg_cont : Continuous g := by
    have heq : g = fun ω ↦ gauge F (ω₀ - ω) := by
      ext ω
      rw [show g ω = minTimePt F ω₀ ω from rfl, minTimePt_eq_gauge hF, minkowskiGauge_def]
    rw [heq]
    obtain ⟨C, hC⟩ := VariationalAnalysis.exists_lipschitzWith_gauge hF
    exact hC.continuous.comp (continuous_const.sub continuous_id)
  obtain ⟨ω_max, _, hω_max⟩ := hU_comp.exists_isMaxOn hU_ne hg_cont.continuousOn
  let r₀ : ℝ := t₀ + g ω_max
  let E_box : Set (CenterSpace d k) :=
    {x : CenterSpace d k | ∀ j : Fin k, x j ∈ enlargement F (Ω i₀) r₀}
  have hE_eq : E_box =
      (WithLp.equiv 2 (∀ _ : Fin k, Euclid d)) ⁻¹'
        Set.pi Set.univ (fun _ ↦ enlargement F (Ω i₀) r₀) := by
    ext x
    simp [E_box]
  have hE_comp : IsCompact E_box := by
    rw [hE_eq]
    exact (PiLp.homeomorph 2 (fun _ : Fin k ↦ Euclid d)).isCompact_preimage.2
      (isCompact_univ_pi fun _ ↦ isCompact_enlargement hF (Ω i₀) r₀)
  have hω₀_enlarge : ω₀ ∈ enlargement F (Ω i₀) r₀ := by
    rw [mem_enlargement_iff, (minTime_eq_zero_iff hF (Ω i₀) ω₀).2 hω₀]
    have ht₀_nn : 0 ≤ t₀ :=
      (minTime_nonneg F (Ω i₀) ω₀).trans (Finset.le_sup' (fun i ↦ minTime F (Ω i) ω₀)
        (Finset.mem_univ i₀))
    have hg_nn : 0 ≤ g ω_max := minTime_nonneg F ⟨⟨{ω₀}, isCompact_singleton⟩,
      Set.singleton_nonempty ω₀⟩ ω_max
    linarith
  have hE_ne : E_box.Nonempty := ⟨WithLp.toLp 2 (fun _ ↦ ω₀), fun _ ↦ hω₀_enlarge⟩
  obtain ⟨xbar, _, hxbar_min⟩ :=
    hE_comp.exists_isMinOn hE_ne (continuous_weberObj hk hF Ω).continuousOn
  refine ⟨xbar, mem_globalSolSet_iff_forall_le.2 fun x ↦ ?_⟩
  classical
  let y : CenterSpace d k :=
    WithLp.toLp 2 fun j ↦ if x j ∈ enlargement F (Ω i₀) r₀ then x j else ω₀
  have hy_apply : ∀ j : Fin k,
      y.ofLp j = if x.ofLp j ∈ enlargement F (Ω i₀) r₀ then x.ofLp j else ω₀ := fun _ ↦ rfl
  have hy_mem : y ∈ E_box := by
    intro j
    rw [hy_apply j]
    split_ifs with hj
    · exact hj
    · exact hω₀_enlarge
  have hxbar_le_y : weberObj hk F Ω xbar ≤ weberObj hk F Ω y := hxbar_min hy_mem
  have hy_le_x : weberObj hk F Ω y ≤ weberObj hk F Ω x := by
    rw [weberObj_def, weberObj_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.le_inf'_iff]
    intro j _
    refine (Finset.inf'_le (f := fun r : Fin k ↦ minTime F (Ω i) (y.ofLp r))
      (Finset.mem_univ j)).trans ?_
    rw [hy_apply j]
    split_ifs with hj
    · exact le_rfl
    · rw [mem_enlargement_iff, not_le] at hj
      obtain ⟨ωi, hωi_mem, hωi_eq⟩ := exists_mem_minTime_eq hF (Ω i) (x.ofLp j)
      have hωi_U : ωi ∈ U_set := Set.mem_iUnion.2 ⟨i, hωi_mem⟩
      have h1 : minTime F (Ω i) ω₀ ≤ t₀ :=
        Finset.le_sup' (fun p : Fin m ↦ minTime F (Ω p) ω₀) (Finset.mem_univ i)
      have h2 : minTime F (Ω i₀) (x.ofLp j) ≤ minTimePt F ω₀ (x.ofLp j) := by
        rw [minTime_eq_sInf_minTimePt hF (Ω i₀) (x.ofLp j)]
        refine csInf_le ⟨0, ?_⟩ ⟨ω₀, hω₀, rfl⟩
        rintro _ ⟨w, _, rfl⟩
        exact minTime_nonneg F ⟨⟨{w}, isCompact_singleton⟩, Set.singleton_nonempty w⟩ (x.ofLp j)
      have h3 : minTimePt F ω₀ (x.ofLp j) ≤ minTimePt F ωi (x.ofLp j) + minTimePt F ω₀ ωi :=
        minTimePt_triangle hF (x.ofLp j) ω₀ ωi
      have h4 : minTimePt F ω₀ ωi ≤ g ω_max := hω_max hωi_U
      linarith
  exact hxbar_le_y.trans hy_le_x

/-- **Theorem (`\label{G.O.Solution_2}`, part 2)**: The global optimal solution set $S_k$ is
closed in $(\mathbb{R}^d)^k$. -/
theorem isClosed_globalSolSet {d m k : ℕ} (hk : 0 < k) {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (Ω : Fin m → CompactTarget d) :
    IsClosed (globalSolSet hk F Ω) :=
  isClosed_singleton.preimage (continuous_weberObj hk hF Ω)

/-! ### 2. Single-Center Compactness, Convexity, and the Unbounded 2-Center Example -/

/-- **Proposition**: When $k = 1$, the set of global optimal solutions
$S_1$ is compact. -/
theorem isCompact_globalSolSet_one {d m : ℕ} (hm : 0 < m) {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (Ω : Fin m → CompactTarget d) :
    IsCompact (globalSolSet Nat.one_pos F Ω) := by
  by_cases hd : d = 0
  · subst hd
    exact Set.toFinite _ |>.isCompact
  · have : NeZero d := ⟨hd⟩
    rw [Metric.isCompact_iff_isClosed_bounded]
    refine ⟨isClosed_globalSolSet Nat.one_pos hF Ω, ?_⟩
    have hFpos : 0 < setNorm F := setNorm_pos hF
    let U_set : Set (Euclid d) := ⋃ i : Fin m, (Ω i : Set (Euclid d))
    have hU_comp : IsCompact U_set := isCompact_iUnion fun i ↦ (Ω i).isCompact
    let R_U : ℝ := setNorm U_set
    let α : ℝ := optimalValue Nat.one_pos F Ω
    let B : ℝ := setNorm F * (α + R_U / setNorm F + 2)
    refine (Metric.isBounded_iff_subset_closedBall (0 : CenterSpace d 1)).2 ⟨max B 0, fun y hy ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    by_contra! hgt
    have hB_lt : B < ‖y‖ := (le_max_left B 0).trans_lt hgt
    have hy_norm : ‖y.ofLp 0‖ = ‖y‖ := by
      simp [PiLp.norm_eq_of_L2, Finset.univ_unique]
    let i₀ : Fin m := ⟨0, hm⟩
    obtain ⟨ω₀, hω₀_mem, hω₀_eq⟩ := exists_mem_minTime_eq hF (Ω i₀) (y.ofLp 0)
    have hω₀_norm : ‖ω₀‖ ≤ R_U :=
      norm_le_setNorm hU_comp.isBounded (Set.mem_iUnion.2 ⟨i₀, hω₀_mem⟩)
    have h_upper : ‖y.ofLp 0 - ω₀‖ ≤ setNorm F * minTimePt F ω₀ (y.ofLp 0) :=
      norm_sub_le_setNorm_mul_minTimePt hF (y.ofLp 0) ω₀
    have h_rev : ‖y.ofLp 0‖ - ‖ω₀‖ ≤ ‖y.ofLp 0 - ω₀‖ := norm_sub_norm_le (y.ofLp 0) ω₀
    have h_obj : minTime F (Ω i₀) (y.ofLp 0) ≤ weberObj Nat.one_pos F Ω y := by
      rw [weberObj_def]
      have h0 : Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.one_pos⟩⟩)
          (fun j : Fin 1 ↦ minTime F (Ω i₀) (y.ofLp j)) = minTime F (Ω i₀) (y.ofLp 0) := by
        simp [Finset.univ_unique]
      rw [← h0]
      exact Finset.single_le_sum
        (fun i _ ↦ Finset.le_inf' _ _ fun j _ ↦ minTime_nonneg F (Ω i) (y.ofLp j))
        (Finset.mem_univ i₀)
    have hy_val : weberObj Nat.one_pos F Ω y = α := mem_globalSolSet_iff.1 hy
    have hF_mul : setNorm F * (α + R_U / setNorm F + 2) =
        setNorm F * α + R_U + 2 * setNorm F := by
      field_simp [hFpos.ne']
    nlinarith

/-- Convexity of the single-center objective $f_1(\cdot, \Omega)$ when each target $\Omega^i$ is
convex (Remark following Proposition `\ref{temp_label_1}`). -/
theorem convexOn_weberObj_one {d m : ℕ} {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) {Ω : Fin m → CompactTarget d}
    (hΩconv : ∀ i : Fin m, Convex ℝ (Ω i : Set (Euclid d))) :
    ConvexOn ℝ Set.univ (weberObj Nat.one_pos F Ω) := by
  classical
  have heq : weberObj Nat.one_pos F Ω =
      fun x : CenterSpace d 1 ↦ ∑ i : Fin m, minTime F (Ω i) (x.ofLp 0) := by
    ext x
    rw [weberObj_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Finset.univ_unique]
  rw [heq]
  have hterm : ∀ i : Fin m,
      ConvexOn ℝ Set.univ (fun x : CenterSpace d 1 ↦ minTime F (Ω i) (x.ofLp 0)) := by
    intro i
    let proj0 : CenterSpace d 1 →ₗ[ℝ] Euclid d :=
      { toFun := fun x ↦ x.ofLp 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact (convexOn_minTime hF (hΩconv i)).comp_linearMap proj0
  refine Finset.induction_on (Finset.univ : Finset (Fin m)) ?_ ?_
  · simpa using (convexOn_const (0 : ℝ) convex_univ :
      ConvexOn ℝ Set.univ fun _ : CenterSpace d 1 ↦ (0 : ℝ))
  · intro i s hi ih
    simp only [Finset.sum_insert hi]
    exact (hterm i).add ih

/-- When each target $\Omega^i$ is convex, the single-center global optimal solution set $S_1$ is
convex (and compact by `isCompact_globalSolSet_one`). -/
theorem convex_globalSolSet_one {d m : ℕ} {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) {Ω : Fin m → CompactTarget d}
    (hΩconv : ∀ i : Fin m, Convex ℝ (Ω i : Set (Euclid d))) :
    Convex ℝ (globalSolSet Nat.one_pos F Ω) := by
  intro x hx y hy a b ha hb hab
  rw [mem_globalSolSet_iff] at hx hy ⊢
  refine le_antisymm ?_ (optimalValue_le_weberObj Nat.one_pos F Ω _)
  have hconv := (convexOn_weberObj_one hF hΩconv).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  rw [smul_eq_mul, smul_eq_mul] at hconv
  have hlin : a * weberObj Nat.one_pos F Ω x + b * weberObj Nat.one_pos F Ω y =
      optimalValue Nat.one_pos F Ω := by
    rw [hx, hy, ← add_mul, hab, one_mul]
  exact hconv.trans_eq hlin

/-- Helper point $(x_1, x_2) \in \mathbb{R}^2$ for Example `\ref{G.O.Solutions_4}`. -/
noncomputable def pt2 (a b : ℝ) : Euclid 2 :=
  WithLp.toLp 2 ![a, b]

@[simp]
theorem pt2_apply_zero (a b : ℝ) : (pt2 a b).ofLp 0 = a := rfl

@[simp]
theorem pt2_apply_one (a b : ℝ) : (pt2 a b).ofLp 1 = b := rfl

theorem norm_pt2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    ‖pt2 a₁ b₁ - pt2 a₂ b₂‖ = Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  simp [Fin.sum_univ_two]

/-- Dynamics set $F = \mathbb{B}[(\frac{1}{2}, 0); 1]$ in Example `\ref{G.O.Solutions_4}`. -/
noncomputable def exampleDynamicsSet : Set (Euclid 2) :=
  Metric.closedBall (pt2 (1 / 2) 0) 1

/-- First target $\Omega^1 = \mathbb{B}[(4, 0); 2]$ in Example `\ref{G.O.Solutions_4}`. -/
noncomputable def exampleTargetOne : CompactTarget 2 :=
  ⟨⟨Metric.closedBall (pt2 4 0) 2, isCompact_closedBall _ _⟩,
    Metric.nonempty_closedBall.2 (by norm_num)⟩

/-- Second target $\Omega^2 = \mathbb{B}[(6, 0); 2]$ in Example `\ref{G.O.Solutions_4}`. -/
noncomputable def exampleTargetTwo : CompactTarget 2 :=
  ⟨⟨Metric.closedBall (pt2 6 0) 2, isCompact_closedBall _ _⟩,
    Metric.nonempty_closedBall.2 (by norm_num)⟩

/-- Target family $(\Omega^1, \Omega^2)$ in Example `\ref{G.O.Solutions_4}`. -/
noncomputable def exampleTargets : Fin 2 → CompactTarget 2 :=
  ![exampleTargetOne, exampleTargetTwo]

/-- $F = \mathbb{B}[(\frac{1}{2}, 0); 1]$ is an admissible dynamics set. -/
theorem isAdmissibleDynamics_exampleDynamicsSet :
    VariationalAnalysis.IsAdmissibleDynamics exampleDynamicsSet := by
  refine ⟨Metric.isClosed_closedBall, Metric.isBounded_closedBall, convex_closedBall _ _, ?_⟩
  refine mem_interior.2 ⟨Metric.ball (pt2 (1 / 2) 0) 1, Metric.ball_subset_closedBall,
    Metric.isOpen_ball, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have h0 : (0 : Euclid 2) = pt2 0 0 := by
    ext i
    fin_cases i <;> rfl
  rw [h0, norm_pt2_sub]
  have hsq : Real.sqrt ((0 - 1 / 2 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2) = 1 / 2 := by
    have : (0 - 1 / 2 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  norm_num

/-- **Example**: For $d = m = k = 2$,
$F = \mathbb{B}[(\frac{1}{2}, 0); 1]$, $\Omega^1 = \mathbb{B}[(4, 0); 2]$, and
$\Omega^2 = \mathbb{B}[(6, 0); 2]$, the optimal value is $0$ and
$\{((5, 0), z) \mid z \in \mathbb{R}^2\} \subseteq S_2$, so $S_2$ is unbounded and non-compact. -/
theorem exampleUnboundedSolSet_optimalValue_eq_zero :
    optimalValue (by decide : 0 < 2) exampleDynamicsSet exampleTargets = 0 := by
  let x₀ : CenterSpace 2 2 := WithLp.toLp 2 ![pt2 5 0, pt2 5 0]
  have hmem1 : pt2 5 0 ∈ (exampleTargetOne : Set (Euclid 2)) := by
    change pt2 5 0 ∈ Metric.closedBall (pt2 4 0) 2
    rw [Metric.mem_closedBall, dist_eq_norm, norm_pt2_sub]
    norm_num
  have hmem2 : pt2 5 0 ∈ (exampleTargetTwo : Set (Euclid 2)) := by
    change pt2 5 0 ∈ Metric.closedBall (pt2 6 0) 2
    rw [Metric.mem_closedBall, dist_eq_norm, norm_pt2_sub]
    norm_num
  have hne2 : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty_iff.2 ⟨0⟩
  have hval0 : weberObj (by decide : 0 < 2) exampleDynamicsSet exampleTargets x₀ = 0 := by
    rw [weberObj_def, Fin.sum_univ_two]
    have h0 : minTime exampleDynamicsSet (exampleTargets 0) (x₀.ofLp 0) = 0 :=
      (minTime_eq_zero_iff isAdmissibleDynamics_exampleDynamicsSet exampleTargetOne
        (pt2 5 0)).2 hmem1
    have h1 : minTime exampleDynamicsSet (exampleTargets 1) (x₀.ofLp 0) = 0 :=
      (minTime_eq_zero_iff isAdmissibleDynamics_exampleDynamicsSet exampleTargetTwo
        (pt2 5 0)).2 hmem2
    have hle0 : Finset.univ.inf' hne2
        (fun j : Fin 2 ↦ minTime exampleDynamicsSet (exampleTargets 0) (x₀.ofLp j)) ≤ 0 :=
      (Finset.inf'_le (f := fun j : Fin 2 ↦
        minTime exampleDynamicsSet (exampleTargets 0) (x₀.ofLp j)) (Finset.mem_univ 0)).trans h0.le
    have hge0 : 0 ≤ Finset.univ.inf' hne2
        (fun j : Fin 2 ↦ minTime exampleDynamicsSet (exampleTargets 0) (x₀.ofLp j)) :=
      Finset.le_inf' _ _ fun j _ ↦ minTime_nonneg _ _ _
    have hle1 : Finset.univ.inf' hne2
        (fun j : Fin 2 ↦ minTime exampleDynamicsSet (exampleTargets 1) (x₀.ofLp j)) ≤ 0 :=
      (Finset.inf'_le (f := fun j : Fin 2 ↦
        minTime exampleDynamicsSet (exampleTargets 1) (x₀.ofLp j)) (Finset.mem_univ 0)).trans h1.le
    have hge1 : 0 ≤ Finset.univ.inf' hne2
        (fun j : Fin 2 ↦ minTime exampleDynamicsSet (exampleTargets 1) (x₀.ofLp j)) :=
      Finset.le_inf' _ _ fun j _ ↦ minTime_nonneg _ _ _
    linarith
  exact le_antisymm (hval0 ▸ optimalValue_le_weberObj _ _ _ x₀)
    (optimalValue_nonneg _ _ _)

theorem exampleUnboundedSolSet_ray_subset (z : Euclid 2) :
    (WithLp.toLp 2 ![pt2 5 0, z]) ∈
      globalSolSet (by decide : 0 < 2) exampleDynamicsSet exampleTargets := by
  rw [mem_globalSolSet_iff, exampleUnboundedSolSet_optimalValue_eq_zero]
  let x : CenterSpace 2 2 := WithLp.toLp 2 ![pt2 5 0, z]
  have hmem1 : pt2 5 0 ∈ (exampleTargetOne : Set (Euclid 2)) := by
    change pt2 5 0 ∈ Metric.closedBall (pt2 4 0) 2
    rw [Metric.mem_closedBall, dist_eq_norm, norm_pt2_sub]
    norm_num
  have hmem2 : pt2 5 0 ∈ (exampleTargetTwo : Set (Euclid 2)) := by
    change pt2 5 0 ∈ Metric.closedBall (pt2 6 0) 2
    rw [Metric.mem_closedBall, dist_eq_norm, norm_pt2_sub]
    norm_num
  have hne2 : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty_iff.2 ⟨0⟩
  rw [weberObj_def, Fin.sum_univ_two]
  have h0 : minTime exampleDynamicsSet (exampleTargets 0) (x.ofLp 0) = 0 :=
    (minTime_eq_zero_iff isAdmissibleDynamics_exampleDynamicsSet exampleTargetOne
      (pt2 5 0)).2 hmem1
  have h1 : minTime exampleDynamicsSet (exampleTargets 1) (x.ofLp 0) = 0 :=
    (minTime_eq_zero_iff isAdmissibleDynamics_exampleDynamicsSet exampleTargetTwo
      (pt2 5 0)).2 hmem2
  have hle0 : Finset.univ.inf' hne2
      (fun j : Fin 2 ↦ minTime exampleDynamicsSet (exampleTargets 0) (x.ofLp j)) ≤ 0 :=
    (Finset.inf'_le (f := fun j : Fin 2 ↦
      minTime exampleDynamicsSet (exampleTargets 0) (x.ofLp j)) (Finset.mem_univ 0)).trans h0.le
  have hge0 : 0 ≤ Finset.univ.inf' hne2
      (fun j : Fin 2 ↦ minTime exampleDynamicsSet (exampleTargets 0) (x.ofLp j)) :=
    Finset.le_inf' _ _ fun j _ ↦ minTime_nonneg _ _ _
  have hle1 : Finset.univ.inf' hne2
      (fun j : Fin 2 ↦ minTime exampleDynamicsSet (exampleTargets 1) (x.ofLp j)) ≤ 0 :=
    (Finset.inf'_le (f := fun j : Fin 2 ↦
      minTime exampleDynamicsSet (exampleTargets 1) (x.ofLp j)) (Finset.mem_univ 0)).trans h1.le
  have hge1 : 0 ≤ Finset.univ.inf' hne2
      (fun j : Fin 2 ↦ minTime exampleDynamicsSet (exampleTargets 1) (x.ofLp j)) :=
    Finset.le_inf' _ _ fun j _ ↦ minTime_nonneg _ _ _
  linarith

theorem exampleUnboundedSolSet_unbounded :
    ¬ Bornology.IsBounded (globalSolSet (by decide : 0 < 2) exampleDynamicsSet exampleTargets) := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : CenterSpace 2 2)
  let r : ℝ := max R 0 + 1
  let z : Euclid 2 := pt2 r 0
  let x : CenterSpace 2 2 := WithLp.toLp 2 ![pt2 5 0, z]
  have hx_norm : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 (hR (exampleUnboundedSolSet_ray_subset z))
  have hz_le : ‖z‖ ≤ ‖x‖ := by
    have := PiLp.norm_apply_le x 1
    simpa [x] using this
  have hz_eq : ‖z‖ = r := by
    have hz_sub : z = pt2 r 0 - pt2 0 0 := by
      ext i
      fin_cases i <;> simp [z]
    rw [hz_sub, norm_pt2_sub]
    have hr_nonneg : 0 ≤ r := by positivity
    simp [Real.sqrt_sq hr_nonneg]
  have : r ≤ max R 0 := by linarith [le_max_left R 0]
  linarith

theorem exampleUnboundedSolSet_not_isCompact :
    ¬ IsCompact (globalSolSet (by decide : 0 < 2) exampleDynamicsSet exampleTargets) :=
  fun hcomp ↦ exampleUnboundedSolSet_unbounded hcomp.isBounded

/-! ### 3. Compactness Criterion for $k \ge 2$ Centers -/

/-- **Theorem**: For $k \ge 2$ in $\mathbb{R}^d$ (`[NeZero d]`),
the global optimal solution set $S_k$ is compact if and only if
$$v_k(\Omega) < v_{k-1}(\Omega).$$ -/
theorem isCompact_globalSolSet_iff {d m k : ℕ} [NeZero d] (hm : 0 < m) (hk : 2 ≤ k)
    {F : Set (Euclid d)} (hF : VariationalAnalysis.IsAdmissibleDynamics F)
    (Ω : Fin m → CompactTarget d) :
    IsCompact (globalSolSet (by omega : 0 < k) F Ω) ↔
      optimalValue (by omega : 0 < k) F Ω < optimalValue (by omega : 0 < k - 1) F Ω := by
  have hk_pos : 0 < k := by omega
  have hk1_pos : 0 < k - 1 := by omega
  have hle_opt : optimalValue hk_pos F Ω ≤ optimalValue hk1_pos F Ω :=
    optimalValue_le_optimalValue_pred hk F Ω
  have hclosed : IsClosed (globalSolSet hk_pos F Ω) := isClosed_globalSolSet hk_pos hF Ω
  suffices h_eq : ¬ Bornology.IsBounded (globalSolSet hk_pos F Ω) ↔
      optimalValue hk_pos F Ω = optimalValue hk1_pos F Ω by
    rw [Metric.isCompact_iff_isClosed_bounded, and_iff_right hclosed]
    refine ⟨fun hbdd ↦ lt_of_le_of_ne hle_opt (fun heq ↦ h_eq.2 heq hbdd), fun hlt ↦ ?_⟩
    by_contra hunbdd
    exact (ne_of_lt hlt) (h_eq.1 hunbdd)
  constructor
  · intro hunbdd
    have hFpos : 0 < setNorm F := setNorm_pos hF
    let U_set : Set (Euclid d) := ⋃ i : Fin m, (Ω i : Set (Euclid d))
    have hU_comp : IsCompact U_set := isCompact_iUnion fun i ↦ (Ω i).isCompact
    let R_U : ℝ := setNorm U_set
    let α : ℝ := optimalValue hk_pos F Ω
    let B : ℝ := setNorm F * (α + R_U / setNorm F + 2)
    have hB_pos : 0 < B := by
      have hα_nn : 0 ≤ α := optimalValue_nonneg hk_pos F Ω
      have hR_nn : 0 ≤ R_U :=
        setNorm_nonneg ⟨_, Set.mem_iUnion.2 ⟨⟨0, hm⟩, (Ω ⟨0, hm⟩).nonempty.some_mem⟩⟩
      have : 0 < α + R_U / setNorm F + 2 := by positivity
      exact mul_pos hFpos this
    have hex_far : ∃ y ∈ globalSolSet hk_pos F Ω, ∃ j₀ : Fin k, B ≤ ‖y.ofLp j₀‖ := by
      by_contra! hall
      have hsub : globalSolSet hk_pos F Ω ⊆
          Metric.closedBall (0 : CenterSpace d k) (Real.sqrt k * B) := by
        intro y hy
        rw [mem_closedBall_zero_iff, PiLp.norm_eq_of_L2]
        have hsum : ∑ j : Fin k, ‖y.ofLp j‖ ^ 2 ≤ k * B ^ 2 := by
          calc ∑ j : Fin k, ‖y.ofLp j‖ ^ 2 ≤ ∑ _ : Fin k, B ^ 2 :=
                Finset.sum_le_sum fun j _ ↦ sq_le_sq.2 (by
                  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hB_pos.le]
                  exact (hall y hy j).le)
            _ = k * B ^ 2 := by simp
        calc Real.sqrt (∑ j : Fin k, ‖y.ofLp j‖ ^ 2)
            ≤ Real.sqrt (k * B ^ 2) := Real.sqrt_le_sqrt hsum
          _ = Real.sqrt k * B := by
              rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq hB_pos.le]
      exact hunbdd (Metric.isBounded_closedBall.subset hsub)
    obtain ⟨y, hy_mem, j₀, hj₀_far⟩ := hex_far
    have hy_val : weberObj hk_pos F Ω y = α := mem_globalSolSet_iff.1 hy_mem
    have hstrict : ∀ i : Fin m,
        Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk_pos⟩⟩)
          (fun j : Fin k ↦ minTime F (Ω i) (y.ofLp j)) < minTime F (Ω i) (y.ofLp j₀) := by
      intro i
      obtain ⟨ωi, hωi_mem, hωi_eq⟩ := exists_mem_minTime_eq hF (Ω i) (y.ofLp j₀)
      have hωi_norm : ‖ωi‖ ≤ R_U :=
        norm_le_setNorm hU_comp.isBounded (Set.mem_iUnion.2 ⟨i, hωi_mem⟩)
      have h_upper : ‖y.ofLp j₀ - ωi‖ ≤ setNorm F * minTimePt F ωi (y.ofLp j₀) :=
        norm_sub_le_setNorm_mul_minTimePt hF (y.ofLp j₀) ωi
      have h_rev : ‖y.ofLp j₀‖ - ‖ωi‖ ≤ ‖y.ofLp j₀ - ωi‖ := norm_sub_norm_le (y.ofLp j₀) ωi
      have hF_mul : setNorm F * (α + R_U / setNorm F + 2) =
          setNorm F * α + R_U + 2 * setNorm F := by
        field_simp [hFpos.ne']
      have hgt_α : α < minTime F (Ω i) (y.ofLp j₀) := by nlinarith
      have hle_α : Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk_pos⟩⟩)
          (fun j : Fin k ↦ minTime F (Ω i) (y.ofLp j)) ≤ α := by
        rw [← hy_val, weberObj_def]
        exact Finset.single_le_sum
          (fun p _ ↦ Finset.le_inf' _ _ fun j _ ↦ minTime_nonneg F (Ω p) (y.ofLp j))
          (Finset.mem_univ i)
      linarith
    have hdrop_eq : weberObj hk1_pos F Ω (dropCoord j₀ y) = weberObj hk_pos F Ω y := by
      rw [weberObj_def, weberObj_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine le_antisymm ?_ ?_
      · obtain ⟨r, _, hr_eq⟩ := Finset.exists_mem_eq_inf'
          (Finset.univ_nonempty_iff.2 ⟨⟨0, hk_pos⟩⟩)
          (fun r : Fin k ↦ minTime F (Ω i) (y.ofLp r))
        have hr_ne : r ≠ j₀ := by
          intro hreq
          subst hreq
          exact (ne_of_lt (hstrict i)) hr_eq
        obtain ⟨r', hr'⟩ := exists_skipIdx_eq hr_ne
        rw [hr_eq, ← hr', ← dropCoord_apply j₀ y r']
        exact Finset.inf'_le (f := fun q : Fin (k - 1) ↦ minTime F (Ω i) ((dropCoord j₀ y).ofLp q))
          (Finset.mem_univ r')
      · rw [Finset.le_inf'_iff]
        intro j _
        rw [dropCoord_apply j₀ y j]
        exact Finset.inf'_le (f := fun r : Fin k ↦ minTime F (Ω i) (y.ofLp r))
          (Finset.mem_univ (skipIdx j₀ j))
    have hge_opt : optimalValue hk1_pos F Ω ≤ optimalValue hk_pos F Ω := by
      calc optimalValue hk1_pos F Ω ≤ weberObj hk1_pos F Ω (dropCoord j₀ y) :=
            optimalValue_le_weberObj hk1_pos F Ω (dropCoord j₀ y)
        _ = weberObj hk_pos F Ω y := hdrop_eq
        _ = optimalValue hk_pos F Ω := hy_val
    exact le_antisymm hle_opt hge_opt
  · intro heq hbdd
    obtain ⟨y_pred, hy_pred⟩ := nonempty_globalSolSet hm hk1_pos hF Ω
    rw [mem_globalSolSet_iff] at hy_pred
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : CenterSpace d k)
    let v : Euclid d := EuclideanSpace.single 0 (max R 0 + 1)
    let y_ext : CenterSpace d k := appendCoord y_pred v
    have hy_ext_sol : y_ext ∈ globalSolSet hk_pos F Ω := by
      rw [mem_globalSolSet_iff]
      refine le_antisymm ?_ (optimalValue_le_weberObj hk_pos F Ω y_ext)
      calc weberObj hk_pos F Ω y_ext ≤ weberObj hk1_pos F Ω y_pred :=
            weberObj_appendCoord_le hk F Ω y_pred v
        _ = optimalValue hk1_pos F Ω := hy_pred
        _ = optimalValue hk_pos F Ω := heq.symm
    have hy_ext_norm : ‖y_ext‖ ≤ R := mem_closedBall_zero_iff.1 (hR hy_ext_sol)
    have hv_le : ‖v‖ ≤ ‖y_ext‖ := by
      have := PiLp.norm_apply_le y_ext ⟨k - 1, by omega⟩
      rwa [appendCoord_apply_last hk] at this
    have hv_eq : ‖v‖ = max R 0 + 1 := by
      simp [v, abs_of_nonneg (by positivity : 0 ≤ max R 0 + 1)]
    have : max R 0 + 1 ≤ max R 0 := by linarith [le_max_left R 0]
    linarith

/-! ### 4. Natural Clustering, Attraction Sets, and Outlying Centers -/

/-- The attraction set $A_{x^j}$ of center $x^j$ with respect to $\{\Omega^i\}_{i \in I}$
(Definition `\label{G.O.Solutions_8}`). -/
def attractionSet {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (x : CenterSpace d k) (j : Fin k) : Set (CompactTarget d) :=
  {K : CompactTarget d | ∃ i : Fin m, Ω i = K ∧
    minTime F (Ω i) (x.ofLp j) =
      Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
        (fun r : Fin k ↦ minTime F (Ω i) (x.ofLp r))}

/-- Definitional unfolding of `attractionSet`. -/
theorem attractionSet_def {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (x : CenterSpace d k) (j : Fin k) :
    attractionSet hk F Ω x j = {K : CompactTarget d | ∃ i : Fin m, Ω i = K ∧
      minTime F (Ω i) (x.ofLp j) =
        Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
          (fun r : Fin k ↦ minTime F (Ω i) (x.ofLp r))} := rfl

/-- Membership characterization for `attractionSet`. -/
@[simp, grind =]
theorem mem_attractionSet_iff {d m k : ℕ} {hk : 0 < k} {F : Set (Euclid d)}
    {Ω : Fin m → CompactTarget d} {x : CenterSpace d k} {j : Fin k} {K : CompactTarget d} :
    K ∈ attractionSet hk F Ω x j ↔ ∃ i : Fin m, Ω i = K ∧
      minTime F (Ω i) (x.ofLp j) =
        Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
          (fun r : Fin k ↦ minTime F (Ω i) (x.ofLp r)) := Iff.rfl

/-- Component $x^j$ is *attractive* with respect to $\{\Omega^i\}_{i \in I}$ if
$A_{x^j} \ne \emptyset$ (Definition `\label{G.O.Solutions_8}`). -/
def IsAttractive {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (x : CenterSpace d k) (j : Fin k) : Prop :=
  (attractionSet hk F Ω x j).Nonempty

/-- Definitional unfolding of `IsAttractive`. -/
theorem isAttractive_def {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (x : CenterSpace d k) (j : Fin k) :
    IsAttractive hk F Ω x j = (attractionSet hk F Ω x j).Nonempty := rfl

/-- Characterization of `IsAttractive`. -/
@[simp, grind =]
theorem isAttractive_iff {d m k : ℕ} {hk : 0 < k} {F : Set (Euclid d)}
    {Ω : Fin m → CompactTarget d} {x : CenterSpace d k} {j : Fin k} :
    IsAttractive hk F Ω x j ↔ (attractionSet hk F Ω x j).Nonempty := Iff.rfl

/-- The natural clustering $\{A^1, \dots, A^k\}$ associated with $x = (x^1, \dots, x^k)$
(Definition `\label{G.O.Solutions_7}`): $A^j$ consists of those targets attracted to $x^j$ that
were not already assigned to an earlier cluster $A^q$ ($q < j$). -/
def naturalCluster {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (x : CenterSpace d k) (j : Fin k) : Set (CompactTarget d) :=
  attractionSet hk F Ω x j \ ⋃ (q : Fin k) (_ : q < j), attractionSet hk F Ω x q

/-- Definitional unfolding of `naturalCluster`. -/
theorem naturalCluster_def {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (x : CenterSpace d k) (j : Fin k) :
    naturalCluster hk F Ω x j =
      attractionSet hk F Ω x j \ ⋃ (q : Fin k) (_ : q < j), attractionSet hk F Ω x q := rfl

/-- Relationship `\eqref{A^j_A_x^j_relationship}`: $A^j = A_{x^j} \setminus \bigcup_{q < j} A^q$. -/
theorem naturalCluster_eq_sdiff {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (x : CenterSpace d k) (j : Fin k) :
    naturalCluster hk F Ω x j =
      attractionSet hk F Ω x j \ ⋃ (q : Fin k) (_ : q < j), naturalCluster hk F Ω x q := by
  ext K
  simp only [naturalCluster, Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and]
  refine and_congr_right fun _ ↦ ⟨fun h q hq hKq _ ↦ h q hq hKq, fun h q hq hKq ↦ ?_⟩
  suffices hall : ∀ (n : ℕ) (q : Fin k), q.1 = n → q < j →
      K ∈ attractionSet hk F Ω x q → False from
    hall q.1 q rfl hq hKq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hqn hq hKq
    refine h q hq hKq fun r hr hKr ↦ ?_
    exact ih r.1 (hqn ▸ hr) r rfl (hr.trans hq) hKr

/-- Threshold radius $r^{i_0}$ from `\eqref{ri0}` in Theorem `\ref{G.O.Solutions_9}`. -/
noncomputable def outlierRadius {d m : ℕ} (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (ω₀ : Euclid d) : ℝ :=
  (setNorm F * setNorm (polarSet F)) ^ 2 *
    ((∑ p : Fin m, minTime F (Ω p) ω₀) +
      sSup ((fun ω : Euclid d ↦ minTimePt F ω ω₀) ''
        (⋃ p : Fin m, (Ω p : Set (Euclid d)))) /
        (setNorm F * setNorm (polarSet F)))

/-- Definitional unfolding of `outlierRadius`. -/
theorem outlierRadius_def {d m : ℕ} (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (ω₀ : Euclid d) :
    outlierRadius F Ω ω₀ =
      (setNorm F * setNorm (polarSet F)) ^ 2 *
        ((∑ p : Fin m, minTime F (Ω p) ω₀) +
          sSup ((fun ω : Euclid d ↦ minTimePt F ω ω₀) ''
            (⋃ p : Fin m, (Ω p : Set (Euclid d)))) /
            (setNorm F * setNorm (polarSet F))) := rfl

/-- Helper bound for Theorem `\ref{G.O.Solutions_9}`: if
$\overline{x}^j \notin \Omega^{i_0}[r^{i_0}]$, then
$T_F(\overline{x}^j, \Omega^i) > \sum_{p \in I} T_F(\omega^{i_0}, \Omega^p)$ for every $i \in I$. -/
private theorem sum_minTime_lt_of_notMem_enlargement {d m : ℕ} [NeZero d]
    {F : Set (Euclid d)} (hF : VariationalAnalysis.IsAdmissibleDynamics F)
    (Ω : Fin m → CompactTarget d) {i₀ : Fin m} {ω₀ : Euclid d} (hω₀ : ω₀ ∈ (Ω i₀ : Set (Euclid d)))
    {z : Euclid d} (hz : z ∉ enlargement F (Ω i₀) (outlierRadius F Ω ω₀)) (i : Fin m) :
    (∑ p : Fin m, minTime F (Ω p) ω₀) < minTime F (Ω i) z := by
  have hFpos : 0 < setNorm F := setNorm_pos hF
  have hPpos : 0 < setNorm (polarSet F) := setNorm_polarSet_pos hF
  let C : ℝ := setNorm F * setNorm (polarSet F)
  have hCpos : 0 < C := mul_pos hFpos hPpos
  rw [mem_enlargement_iff, not_le, outlierRadius_def] at hz
  obtain ⟨ωi, hωi_mem, hωi_eq⟩ := exists_mem_minTime_eq hF (Ω i) z
  let U_set : Set (Euclid d) := ⋃ p : Fin m, (Ω p : Set (Euclid d))
  have hU_comp : IsCompact U_set := isCompact_iUnion fun p ↦ (Ω p).isCompact
  have hg_cont : Continuous (fun ω : Euclid d ↦ minTimePt F ω ω₀) := by
    have heq : (fun ω : Euclid d ↦ minTimePt F ω ω₀) = fun ω ↦ gauge F (ω - ω₀) := by
      ext ω; rw [minTimePt_eq_gauge hF, minkowskiGauge_def]
    rw [heq]
    obtain ⟨L, hL⟩ := VariationalAnalysis.exists_lipschitzWith_gauge hF
    exact hL.continuous.comp (continuous_id.sub continuous_const)
  have hbdd_sup : BddAbove ((fun ω : Euclid d ↦ minTimePt F ω ω₀) '' U_set) :=
    (hU_comp.image hg_cont).bddAbove
  have h_sup_ge : minTimePt F ωi ω₀ ≤ sSup ((fun ω : Euclid d ↦ minTimePt F ω ω₀) '' U_set) :=
    le_csSup hbdd_sup ⟨ωi, Set.mem_iUnion.2 ⟨i, hωi_mem⟩, rfl⟩
  have hq1 : minTimePt F z ωi ≤ C * minTimePt F ωi z := minTimePt_le_mul_minTimePt hF ωi z
  have hq2 : minTimePt F ω₀ z ≤ C * minTimePt F z ω₀ := minTimePt_le_mul_minTimePt hF z ω₀
  have htri : minTimePt F z ω₀ ≤ minTimePt F ωi ω₀ + minTimePt F z ωi :=
    minTimePt_triangle hF ω₀ z ωi
  have h_i₀ : minTime F (Ω i₀) z ≤ minTimePt F ω₀ z := by
    rw [minTime_eq_sInf_minTimePt hF (Ω i₀) z]
    refine csInf_le ⟨0, ?_⟩ ⟨ω₀, hω₀, rfl⟩
    rintro _ ⟨w, _, rfl⟩
    exact minTime_nonneg F ⟨⟨{w}, isCompact_singleton⟩, Set.singleton_nonempty w⟩ z
  have h_chain : minTime F (Ω i₀) z ≤ C * minTimePt F ωi ω₀ + C ^ 2 * minTimePt F ωi z := by
    calc minTime F (Ω i₀) z ≤ minTimePt F ω₀ z := h_i₀
      _ ≤ C * minTimePt F z ω₀ := hq2
      _ ≤ C * (minTimePt F ωi ω₀ + minTimePt F z ωi) :=
          mul_le_mul_of_nonneg_left htri hCpos.le
      _ = C * minTimePt F ωi ω₀ + C * minTimePt F z ωi := by ring
      _ ≤ C * minTimePt F ωi ω₀ + C * (C * minTimePt F ωi z) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hq1 hCpos.le) _
      _ = C * minTimePt F ωi ω₀ + C ^ 2 * minTimePt F ωi z := by ring
  have hC_expand : C ^ 2 * ((∑ p : Fin m, minTime F (Ω p) ω₀) +
      sSup ((fun ω : Euclid d ↦ minTimePt F ω ω₀) '' U_set) / C) =
      C ^ 2 * (∑ p : Fin m, minTime F (Ω p) ω₀) +
        C * sSup ((fun ω : Euclid d ↦ minTimePt F ω ω₀) '' U_set) := by
    field_simp [hCpos.ne']
  change C ^ 2 * ((∑ p : Fin m, minTime F (Ω p) ω₀) +
    sSup ((fun ω : Euclid d ↦ minTimePt F ω ω₀) '' U_set) / C) < minTime F (Ω i₀) z at hz
  rw [hωi_eq]
  have hC2_pos : 0 < C ^ 2 := sq_pos_of_pos hCpos
  have : C ^ 2 * (∑ p : Fin m, minTime F (Ω p) ω₀) < C ^ 2 * minTimePt F ωi z := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hC2_pos.le

private theorem weberObj_dropCoord_eq_of_far {d m k : ℕ} [NeZero d] (hk : 2 ≤ k)
    {F : Set (Euclid d)} (hF : VariationalAnalysis.IsAdmissibleDynamics F)
    (Ω : Fin m → CompactTarget d) {xbar : CenterSpace d k}
    (hxbar : xbar ∈ globalSolSet (by omega : 0 < k) F Ω) {i₀ : Fin m} {ω₀ : Euclid d}
    (hω₀ : ω₀ ∈ (Ω i₀ : Set (Euclid d))) {j₀ : Fin k}
    (hfar : xbar.ofLp j₀ ∉ enlargement F (Ω i₀) (outlierRadius F Ω ω₀)) :
    weberObj (by omega : 0 < k - 1) F Ω (dropCoord j₀ xbar) =
      weberObj (by omega : 0 < k) F Ω xbar := by
  have hk_pos : 0 < k := by omega
  have hk1_pos : 0 < k - 1 := by omega
  have h_gt : ∀ i : Fin m, (∑ p : Fin m, minTime F (Ω p) ω₀) < minTime F (Ω i) (xbar.ofLp j₀) :=
    sum_minTime_lt_of_notMem_enlargement hF Ω hω₀ hfar
  have hattr_empty : attractionSet hk_pos F Ω xbar j₀ = ∅ := by
    ext K
    simp only [mem_attractionSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro i _ heq
    let ωstar : CenterSpace d k := WithLp.toLp 2 fun _ ↦ ω₀
    have h_obj_ωstar : weberObj hk_pos F Ω ωstar = ∑ p : Fin m, minTime F (Ω p) ω₀ := by
      rw [weberObj_def]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hconst : (fun r : Fin k ↦ minTime F (Ω p) (ωstar.ofLp r)) =
          fun _ ↦ minTime F (Ω p) ω₀ := rfl
      rw [hconst, Finset.inf'_const]
    have h_le_obj : minTime F (Ω i) (xbar.ofLp j₀) ≤ weberObj hk_pos F Ω xbar := by
      rw [heq, weberObj_def]
      exact Finset.single_le_sum
        (fun p _ ↦ Finset.le_inf' _ _ fun r _ ↦ minTime_nonneg F (Ω p) (xbar.ofLp r))
        (Finset.mem_univ i)
    have hopt : weberObj hk_pos F Ω xbar ≤ weberObj hk_pos F Ω ωstar :=
      (mem_globalSolSet_iff_forall_le.1 hxbar) ωstar
    linarith [h_gt i]
  rw [weberObj_def, weberObj_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine le_antisymm ?_ ?_
  · obtain ⟨r, _, hr_eq⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty_iff.2 ⟨⟨0, hk_pos⟩⟩)
      (fun r : Fin k ↦ minTime F (Ω i) (xbar.ofLp r))
    have hr_ne : r ≠ j₀ := by
      intro hreq
      subst hreq
      have : Ω i ∈ attractionSet hk_pos F Ω xbar r := ⟨i, rfl, hr_eq.symm⟩
      rw [hattr_empty] at this
      exact this
    obtain ⟨r', hr'⟩ := exists_skipIdx_eq hr_ne
    rw [hr_eq, ← hr', ← dropCoord_apply j₀ xbar r']
    exact Finset.inf'_le (f := fun q : Fin (k - 1) ↦ minTime F (Ω i) ((dropCoord j₀ xbar).ofLp q))
      (Finset.mem_univ r')
  · rw [Finset.le_inf'_iff]
    intro j _
    rw [dropCoord_apply j₀ xbar j]
    exact Finset.inf'_le (f := fun r : Fin k ↦ minTime F (Ω i) (xbar.ofLp r))
      (Finset.mem_univ (skipIdx j₀ j))

/-- **Theorem (`\label{G.O.Solutions_9}`, part 1)**: If $\overline{x} = (\overline{x}^1, \dots,
\overline{x}^k) \in S_k$ ($k \ge 2$) has a component $\overline{x}^j \notin \Omega^{i_0}[r^{i_0}]$
for some $i_0 \in I$ and $\omega^{i_0} \in \Omega^{i_0}$, then dropping $\overline{x}^j$ produces a
global optimal solution $\overline{x}^{-j} \in S_{k-1}$. -/
theorem drop_far_center_mem_globalSolSet {d m k : ℕ} [NeZero d] (hk : 2 ≤ k)
    {F : Set (Euclid d)} (hF : VariationalAnalysis.IsAdmissibleDynamics F)
    (Ω : Fin m → CompactTarget d) {xbar : CenterSpace d k}
    (hxbar : xbar ∈ globalSolSet (by omega : 0 < k) F Ω) {i₀ : Fin m} {ω₀ : Euclid d}
    (hω₀ : ω₀ ∈ (Ω i₀ : Set (Euclid d))) {j₀ : Fin k}
    (hfar : xbar.ofLp j₀ ∉ enlargement F (Ω i₀) (outlierRadius F Ω ω₀)) :
    dropCoord j₀ xbar ∈ globalSolSet (by omega : 0 < k - 1) F Ω := by
  have hk_pos : 0 < k := by omega
  have hk1_pos : 0 < k - 1 := by omega
  have hdrop_obj := weberObj_dropCoord_eq_of_far hk hF Ω hxbar hω₀ hfar
  rw [mem_globalSolSet_iff] at hxbar ⊢
  refine le_antisymm ?_ (optimalValue_le_weberObj hk1_pos F Ω _)
  calc weberObj hk1_pos F Ω (dropCoord j₀ xbar) = weberObj hk_pos F Ω xbar := hdrop_obj
    _ = optimalValue hk_pos F Ω := hxbar
    _ ≤ optimalValue hk1_pos F Ω := optimalValue_le_optimalValue_pred hk F Ω

/-- **Theorem (`\label{G.O.Solutions_9}`, part 2)**: Under the hypotheses of
`drop_far_center_mem_globalSolSet`, the global optimal solution set $S_k$ is unbounded (and hence
not compact). -/
theorem unbounded_globalSolSet_of_far_center {d m k : ℕ} [NeZero d] (hm : 0 < m) (hk : 2 ≤ k)
    {F : Set (Euclid d)} (hF : VariationalAnalysis.IsAdmissibleDynamics F)
    (Ω : Fin m → CompactTarget d) {xbar : CenterSpace d k}
    (hxbar : xbar ∈ globalSolSet (by omega : 0 < k) F Ω) {i₀ : Fin m} {ω₀ : Euclid d}
    (hω₀ : ω₀ ∈ (Ω i₀ : Set (Euclid d))) {j₀ : Fin k}
    (hfar : xbar.ofLp j₀ ∉ enlargement F (Ω i₀) (outlierRadius F Ω ω₀)) :
    ¬ Bornology.IsBounded (globalSolSet (by omega : 0 < k) F Ω) := by
  have hk_pos : 0 < k := by omega
  have hk1_pos : 0 < k - 1 := by omega
  have hdrop := drop_far_center_mem_globalSolSet hk hF Ω hxbar hω₀ hfar
  have hdrop_obj := weberObj_dropCoord_eq_of_far hk hF Ω hxbar hω₀ hfar
  rw [mem_globalSolSet_iff] at hxbar hdrop
  have h1 : optimalValue hk_pos F Ω ≤ optimalValue hk1_pos F Ω :=
    optimalValue_le_optimalValue_pred hk F Ω
  have h2 : optimalValue hk1_pos F Ω ≤ optimalValue hk_pos F Ω :=
    (hdrop.symm.trans (hdrop_obj.trans hxbar)).le
  have heq_opt : optimalValue hk_pos F Ω = optimalValue hk1_pos F Ω := le_antisymm h1 h2
  intro hbdd
  have hcomp : IsCompact (globalSolSet hk_pos F Ω) :=
    Metric.isCompact_iff_isClosed_bounded.2 ⟨isClosed_globalSolSet hk_pos hF Ω, hbdd⟩
  exact (ne_of_lt ((isCompact_globalSolSet_iff hm hk hF Ω).1 hcomp)) heq_opt

/-! ### 5. Compactness and Localization Under Pairwise Disjoint Targets -/

/-- **Theorem (`\label{G.O.Solutions_11}`, part 1)**: Assume $2 \le k \le m$ in $\mathbb{R}^d$
(`[NeZero d]`) and the target sets $\Omega^1, \dots, \Omega^m$ are pairwise disjoint. Then the
global optimal solution set $S_k$ is compact. -/
theorem isCompact_globalSolSet_of_pairwiseDisjoint {d m k : ℕ} [NeZero d] (hk : 2 ≤ k)
    (hkm : k ≤ m) {F : Set (Euclid d)} (hF : VariationalAnalysis.IsAdmissibleDynamics F)
    {Ω : Fin m → CompactTarget d}
    (hdisj : Pairwise fun i p : Fin m ↦ Disjoint (Ω i : Set (Euclid d)) (Ω p : Set (Euclid d))) :
    IsCompact (globalSolSet (by omega : 0 < k) F Ω) := by
  have hm : 0 < m := by omega
  have hk_pos : 0 < k := by omega
  have hk1_pos : 0 < k - 1 := by omega
  have huniv_k : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨0, hk_pos⟩⟩
  have huniv_k1 : (Finset.univ : Finset (Fin (k - 1))).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨0, hk1_pos⟩⟩
  let j_last : Fin k := ⟨k - 1, by omega⟩
  rw [isCompact_globalSolSet_iff hm hk hF Ω]
  obtain ⟨xbar, hxbar⟩ := nonempty_globalSolSet hm hk1_pos hF Ω
  rw [mem_globalSolSet_iff] at hxbar
  have hex_pos : ∃ i_star : Fin m,
      0 < Finset.univ.inf' huniv_k1
        (fun j : Fin (k - 1) ↦ minTime F (Ω i_star) (xbar.ofLp j)) := by
    by_contra! hall
    have hhit : ∀ i : Fin m, ∃ j : Fin (k - 1), xbar.ofLp j ∈ (Ω i : Set (Euclid d)) := by
      intro i
      obtain ⟨j, _, hj_eq⟩ := Finset.exists_mem_eq_inf' huniv_k1
        (fun j : Fin (k - 1) ↦ minTime F (Ω i) (xbar.ofLp j))
      have hle0 : minTime F (Ω i) (xbar.ofLp j) ≤ 0 := hj_eq ▸ hall i
      have h0 : minTime F (Ω i) (xbar.ofLp j) = 0 := le_antisymm hle0 (minTime_nonneg _ _ _)
      exact ⟨j, (minTime_eq_zero_iff hF (Ω i) (xbar.ofLp j)).1 h0⟩
    choose j_of hj_of using hhit
    have hinj : Function.Injective j_of := by
      intro i p hip
      by_contra hne
      have h1 := hj_of i
      have h2 := hj_of p
      rw [hip] at h1
      exact Set.disjoint_left.1 (hdisj hne) h1 h2
    have hcard := Fintype.card_le_of_injective j_of hinj
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨i_star, hi_star⟩ := hex_pos
  obtain ⟨ω_star, hω_star⟩ := (Ω i_star).nonempty
  obtain ⟨x_hat, hx_hat⟩ : ∃ x_hat : CenterSpace d k,
      weberObj hk_pos F Ω x_hat < weberObj hk1_pos F Ω xbar := by
    refine ⟨appendCoord xbar ω_star, ?_⟩
    have h_le_all : ∀ i : Fin m,
        Finset.univ.inf' huniv_k
          (fun j : Fin k ↦ minTime F (Ω i) ((appendCoord xbar ω_star).ofLp j)) ≤
        Finset.univ.inf' huniv_k1
          (fun j : Fin (k - 1) ↦ minTime F (Ω i) (xbar.ofLp j)) := by
      intro i
      rw [Finset.le_inf'_iff]
      intro j _
      let j' : Fin k := ⟨j.1, by omega⟩
      have hlt : j'.1 < k - 1 := j.2
      have hle := Finset.inf'_le
        (f := fun r : Fin k ↦ minTime F (Ω i) ((appendCoord xbar ω_star).ofLp r))
        (Finset.mem_univ j')
      rwa [appendCoord_apply_of_lt xbar ω_star hlt] at hle
    have h_lt_star :
        Finset.univ.inf' huniv_k
          (fun j : Fin k ↦ minTime F (Ω i_star) ((appendCoord xbar ω_star).ofLp j)) <
        Finset.univ.inf' huniv_k1
          (fun j : Fin (k - 1) ↦ minTime F (Ω i_star) (xbar.ofLp j)) := by
      have h0 : minTime F (Ω i_star) ((appendCoord xbar ω_star).ofLp j_last) = 0 := by
        rw [appendCoord_apply_last hk]
        exact (minTime_eq_zero_iff hF (Ω i_star) ω_star).2 hω_star
      have hle0 : Finset.univ.inf' huniv_k
          (fun j : Fin k ↦ minTime F (Ω i_star) ((appendCoord xbar ω_star).ofLp j)) ≤ 0 :=
        (Finset.inf'_le
          (f := fun j : Fin k ↦ minTime F (Ω i_star) ((appendCoord xbar ω_star).ofLp j))
          (Finset.mem_univ j_last)).trans h0.le
      linarith
    rw [weberObj_def, weberObj_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_star),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_star)]
    exact add_lt_add_of_lt_of_le h_lt_star
      (Finset.sum_le_sum fun i _ ↦ h_le_all i)
  exact lt_of_le_of_lt (optimalValue_le_weberObj hk_pos F Ω x_hat)
    (hx_hat.trans_eq hxbar)

/-- **Theorem (`\label{G.O.Solutions_11}`, part 2)**: Under pairwise disjointness of targets
($2 \le k \le m$), every global optimal solution $x = (x^1, \dots, x^k) \in S_k$ satisfies
$x^j \in \Omega^i[r^i]$ for all $i \in I$, $\omega^i \in \Omega^i$, and $j \in J_k$. -/
theorem mem_enlargement_of_mem_globalSolSet_of_pairwiseDisjoint {d m k : ℕ} [NeZero d]
    (hk : 2 ≤ k) (hkm : k ≤ m) {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) {Ω : Fin m → CompactTarget d}
    (hdisj : Pairwise fun i p : Fin m ↦ Disjoint (Ω i : Set (Euclid d)) (Ω p : Set (Euclid d)))
    {x : CenterSpace d k} (hx : x ∈ globalSolSet (by omega : 0 < k) F Ω) (i : Fin m)
    {ωi : Euclid d} (hωi : ωi ∈ (Ω i : Set (Euclid d))) (j : Fin k) :
    x.ofLp j ∈ enlargement F (Ω i) (outlierRadius F Ω ωi) := by
  have hm_pos : 0 < m := by omega
  by_contra hnot
  have hcomp := isCompact_globalSolSet_of_pairwiseDisjoint hk hkm hF hdisj
  have hunbdd := unbounded_globalSolSet_of_far_center hm_pos hk hF Ω hx hωi hnot
  exact hunbdd hcomp.isBounded

end Papers.arxiv_2607_27900
