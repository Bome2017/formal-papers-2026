module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaojun Chen, Jian Guo, Xin Guo, and Guan Wang, "Stability of Differential Stochastic
Variational Inequalities with History-Dependent Responses and Transfer Learning",
arXiv:2608.06923v1 (2026-08-07), https://arxiv.org/abs/2608.06923v1.
Original paper copyright (c) 2026 Xiaojun Chen, Jian Guo, Xin Guo, and Guan Wang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.GameTheory.ParametricVariationalInequality
public import PaperLib.Optimization.VariationalAnalysis.NormalCone

import Mathlib.Analysis.Convex.Join

/-!
# Moving-Set Parametric VI Counterexample to Lipschitz Stability

Formalizes a reusable Hausdorff-distance nearest-point lemma together with the two-dimensional
moving-set strongly monotone variational inequality counterexample of Chen, Guo, Guo, and Wang
(`arXiv:2608.06923`, Section 4.2):

1. **Hausdorff-distance nearest-point attainment**:
   `exists_mem_norm_sub_le_hausdorffDist` shows that for nonempty compact sets `K₁, K₂` in any
   real normed additive commutative group and any `y ∈ K₁`, there exists `z ∈ K₂` with
   `‖y - z‖ ≤ Metric.hausdorffDist K₁ K₂`.
2. **Moving feasible sets and exact Hausdorff distance**: for $p = (1, 0)$,
   $K_0 = [-1, 0] \times [0, 2]$, $q_\varepsilon = (\varepsilon, \sqrt{\varepsilon})$, and
   $K_\varepsilon = \mathrm{co}(K_0 \cup \{q_\varepsilon\})$, we establish compactness, convexity,
   nonemptiness, the exact Hausdorff distance $d_H(K_\varepsilon, K_0) = \varepsilon$ for
   $0 \le \varepsilon \le 4$, and the exact regime $d_H(K_\varepsilon, K_0) =
   \sqrt{\varepsilon^2 + (\sqrt{\varepsilon} - 2)^2} > \varepsilon$ for $\varepsilon > 4$
   (with explicit witness at $\varepsilon = 9$).
3. **Exact VI, normal-cone, and metric-projection solution**: for $\varepsilon \ge 0$, the unique
   solution of $0 \in y_\varepsilon - p + N_{K_\varepsilon}(y_\varepsilon)$ (equivalently
   $y_\varepsilon = \Pi_{K_\varepsilon}(p)$) is
   $y_\varepsilon = (1 + \varepsilon)^{-1} q_\varepsilon$, with $y_0 = (0, 0)$.
4. **Sharp $1/2$-Hölder bound and failure of Lipschitz stability**:
   $\|y_\varepsilon - y_0\| = \sqrt{\varepsilon / (1 + \varepsilon)} \le \sqrt{\varepsilon}$ for
   all $\varepsilon \ge 0$, yet for every $L \in \mathbb{R}$ there exists $\varepsilon \in (0, 4]$
   with $L \cdot d_H(K_\varepsilon, K_0) < \|y_\varepsilon - y_0\|$.

## Main declarations

- `exists_mem_norm_sub_le_hausdorffDist`
- `movingSetTarget`, `movingSetBase`, `movingSetApex`, `movingSet`, `movingSetSol`
- `isCompact_movingSetBase`, `convex_movingSetBase`, `nonempty_movingSetBase`, `movingSet_zero`,
  `movingSetBase_subset_movingSet`, `isCompact_movingSet`, `isClosed_movingSet`,
  `convex_movingSet`, `nonempty_movingSet`
- `hausdorffDist_movingSet_zero_eq`, `hausdorffDist_movingSet_zero_eq_of_four_lt`,
  `lt_hausdorffDist_movingSet_zero_of_four_lt`, `hausdorffDist_movingSet_nine_ne_nine`
- `isStronglyMonotoneOperatorOn_movingSetOp`, `isVariationalInequalitySol_movingSet_iff`,
  `hilbertProjection_movingSet_eq`, `neg_sub_mem_frechetNormalCone_movingSetSol`,
  `movingSetSol_zero`
- `norm_movingSetSol_sub_zero_eq`, `norm_movingSetSol_sub_zero_le_sqrt`,
  `not_lipschitz_movingSetSol_at_zero`

## Source correspondence

- Section 4.2 (`ex:hausdorff_not_lipschitz`): `movingSetTarget`, `movingSetBase`,
  `movingSetApex`, `movingSet`, `movingSetSol`, `hausdorffDist_movingSet_zero_eq`,
  `isStronglyMonotoneOperatorOn_movingSetOp`, `isVariationalInequalitySol_movingSet_iff`,
  `hilbertProjection_movingSet_eq`, `neg_sub_mem_frechetNormalCone_movingSetSol`,
  `movingSetSol_zero`, `norm_movingSetSol_sub_zero_eq`, `norm_movingSetSol_sub_zero_le_sqrt`,
  `not_lipschitz_movingSetSol_at_zero`.

## Formalization Notes

In `ex:hausdorff_not_lipschitz`, the identity $d_H(K_\varepsilon, K_0) = \varepsilon$ holds for
$0 \le \varepsilon \le 4$ (where $0 \le \sqrt{\varepsilon} \le 2$, so the nearest point in
$K_0 = [-1, 0] \times [0, 2]$ to $q_\varepsilon = (\varepsilon, \sqrt{\varepsilon})$ is
$(0, \sqrt{\varepsilon})$). For $\varepsilon > 4$, $\sqrt{\varepsilon} > 2$ and the nearest point
in $K_0$ to $q_\varepsilon$ is $(0, 2)$, giving
$d_H(K_\varepsilon, K_0) = \sqrt{\varepsilon^2 + (\sqrt{\varepsilon} - 2)^2} > \varepsilon$
(for example, $d_H(K_9, K_0) = \sqrt{82} \ne 9$). This does not affect local Hausdorff-Lipschitz
continuity at $\varepsilon = 0$ or the failure of Lipschitz continuity of $y_\varepsilon$ at
$\varepsilon = 0$.
-/

public section

open Set

namespace Papers.arxiv_2608_06923

/-! ### Hausdorff-Distance Nearest-Point Helper -/

section HausdorffNearestPoint

/-- For nonempty compact sets `K₁` and `K₂` in a normed additive commutative group and any
`y ∈ K₁`, there exists `z ∈ K₂` satisfying `‖y - z‖ ≤ Metric.hausdorffDist K₁ K₂`. -/
theorem exists_mem_norm_sub_le_hausdorffDist {E : Type*} [NormedAddCommGroup E]
    {K₁ K₂ : Set E} (hK₁_ne : K₁.Nonempty) (hK₁_comp : IsCompact K₁)
    (hK₂_ne : K₂.Nonempty) (hK₂_comp : IsCompact K₂) {y : E} (hy : y ∈ K₁) :
    ∃ z ∈ K₂, ‖y - z‖ ≤ Metric.hausdorffDist K₁ K₂ := by
  obtain ⟨z, hz, hdist⟩ := hK₂_comp.exists_infDist_eq_dist hK₂_ne y
  have hfin : Metric.hausdorffEDist K₁ K₂ ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hK₁_ne hK₂_ne
      hK₁_comp.isBounded hK₂_comp.isBounded
  refine ⟨z, hz, ?_⟩
  rw [← dist_eq_norm, ← hdist]
  exact Metric.infDist_le_hausdorffDist_of_mem hy hfin

end HausdorffNearestPoint

/-! ### Definitions for the Moving-Set Counterexample -/

section MovingSetDefs

/-- Target point $p = (1, 0) \in \mathbb{R}^2$ in the moving-set VI counterexample. -/
noncomputable def movingSetTarget : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Definitional unfolding of `movingSetTarget`. -/
lemma movingSetTarget_def :
    movingSetTarget = WithLp.toLp 2 ![1, 0] := by
  rfl

@[simp, grind =]
lemma movingSetTarget_apply_zero : movingSetTarget 0 = 1 := by
  rfl

@[simp, grind =]
lemma movingSetTarget_apply_one : movingSetTarget 1 = 0 := by
  rfl

/-- Base rectangle $K_0 = [-1, 0] \times [0, 2] \subset \mathbb{R}^2$. -/
def movingSetBase : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Set.Icc (-1) 0 ∧ y 1 ∈ Set.Icc 0 2}

/-- Definitional unfolding of `movingSetBase`. -/
lemma movingSetBase_def :
    movingSetBase = {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Set.Icc (-1) 0 ∧ y 1 ∈ Set.Icc 0 2} := by
  rfl

@[simp, grind =]
lemma mem_movingSetBase_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ movingSetBase ↔ y 0 ∈ Set.Icc (-1) 0 ∧ y 1 ∈ Set.Icc 0 2 := by
  rfl

/-- Perturbed apex point $q_\varepsilon = (\varepsilon, \sqrt{\varepsilon}) \in \mathbb{R}^2$. -/
noncomputable def movingSetApex (ε : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ε, Real.sqrt ε]

/-- Definitional unfolding of `movingSetApex`. -/
lemma movingSetApex_def (ε : ℝ) :
    movingSetApex ε = WithLp.toLp 2 ![ε, Real.sqrt ε] := by
  rfl

@[simp, grind =]
lemma movingSetApex_apply_zero (ε : ℝ) : movingSetApex ε 0 = ε := by
  rfl

@[simp, grind =]
lemma movingSetApex_apply_one (ε : ℝ) : movingSetApex ε 1 = Real.sqrt ε := by
  rfl

/-- Perturbed feasible set $K_\varepsilon = \mathrm{co}(K_0 \cup \{q_\varepsilon\})$. -/
noncomputable def movingSet (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (movingSetBase ∪ {movingSetApex ε})

/-- Definitional unfolding of `movingSet`. -/
lemma movingSet_def (ε : ℝ) :
    movingSet ε = convexHull ℝ (movingSetBase ∪ {movingSetApex ε}) := by
  rfl

/-- Explicit parametric VI solution $y_\varepsilon = (1 + \varepsilon)^{-1} q_\varepsilon$. -/
noncomputable def movingSetSol (ε : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 / (1 + ε)) • movingSetApex ε

/-- Definitional unfolding of `movingSetSol`. -/
lemma movingSetSol_def (ε : ℝ) :
    movingSetSol ε = (1 / (1 + ε)) • movingSetApex ε := by
  rfl

@[simp, grind =]
lemma movingSetSol_apply_zero (ε : ℝ) : movingSetSol ε 0 = ε / (1 + ε) := by
  simp [movingSetSol_def, div_eq_mul_inv, mul_comm]

@[simp, grind =]
lemma movingSetSol_apply_one (ε : ℝ) : movingSetSol ε 1 = Real.sqrt ε / (1 + ε) := by
  simp [movingSetSol_def, div_eq_mul_inv, mul_comm]

/-- At $\varepsilon = 0$, the explicit solution is the origin $y_0 = (0, 0)$. -/
@[simp]
lemma movingSetSol_zero : movingSetSol 0 = 0 := by
  ext i; fin_cases i <;> simp

end MovingSetDefs

/-! ### Geometric Structure of the Moving Feasible Sets -/

section MovingSetGeometry

/-- The origin belongs to `movingSetBase`. -/
lemma zero_mem_movingSetBase : (0 : EuclideanSpace ℝ (Fin 2)) ∈ movingSetBase := by simp

/-- `movingSetBase` is nonempty. -/
lemma nonempty_movingSetBase : movingSetBase.Nonempty := ⟨0, zero_mem_movingSetBase⟩

/-- `movingSetBase` is convex over `ℝ`. -/
lemma convex_movingSetBase : Convex ℝ movingSetBase := by
  intro u hu v hv a b ha hb hab
  refine ⟨?_, ?_⟩
  · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      convex_Icc (-1 : ℝ) 0 hu.1 hv.1 ha hb hab
  · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      convex_Icc (0 : ℝ) 2 hu.2 hv.2 ha hb hab

/-- `movingSetBase` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
lemma isCompact_movingSetBase : IsCompact movingSetBase := by
  let e : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
  have himg :
      e '' Set.pi Set.univ (fun i : Fin 2 ↦ if i = 0 then Set.Icc (-1) 0 else Set.Icc 0 2) =
        movingSetBase := by
    ext y
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const, mem_movingSetBase_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨by simpa using hf 0, by simpa using hf 1⟩
    · rintro ⟨h0, h1⟩
      refine ⟨WithLp.ofLp y, fun i ↦ ?_, rfl⟩
      fin_cases i
      · simpa using h0
      · simpa using h1
  rw [← himg]
  refine (isCompact_univ_pi fun i ↦ ?_).image (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ))
  fin_cases i <;> exact isCompact_Icc

private lemma movingSet_eq_image (ε : ℝ) :
    movingSet ε =
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (1 - p.1) • p.2 + p.1 • movingSetApex ε) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ movingSetBase) := by
  rw [movingSet_def,
    convex_movingSetBase.convexHull_union (convex_singleton _) nonempty_movingSetBase
      (singleton_nonempty _)]
  ext y
  simp only [mem_convexJoin, mem_singleton_iff, Set.mem_image, Set.mem_prod, Set.mem_Icc]
  constructor
  · rintro ⟨z, hz, q, rfl, a, b, ha, hb, hab, rfl⟩
    refine ⟨(b, z), ⟨⟨hb, by linarith⟩, hz⟩, ?_⟩
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
  · rintro ⟨⟨t, z⟩, ⟨⟨ht0, ht1⟩, hz⟩, rfl⟩
    exact ⟨z, hz, movingSetApex ε, rfl, 1 - t, t, sub_nonneg.mpr ht1, ht0, by ring, rfl⟩

/-- At $\varepsilon = 0$, $K_0$ is unchanged: `movingSet 0 = movingSetBase`. -/
@[simp]
lemma movingSet_zero : movingSet 0 = movingSetBase := by
  have hq0 : movingSetApex 0 = 0 := by ext i; fin_cases i <;> simp
  rw [movingSet_def, hq0,
    Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr zero_mem_movingSetBase)]
  exact convex_movingSetBase.convexHull_eq

/-- For every $\varepsilon \in \mathbb{R}$, `movingSetBase ⊆ movingSet ε`. -/
lemma movingSetBase_subset_movingSet (ε : ℝ) : movingSetBase ⊆ movingSet ε :=
  Set.subset_union_left.trans (subset_convexHull ℝ _)

/-- For every $\varepsilon \in \mathbb{R}$, `movingSetApex ε ∈ movingSet ε`. -/
lemma movingSetApex_mem_movingSet (ε : ℝ) : movingSetApex ε ∈ movingSet ε :=
  subset_convexHull ℝ _ (Set.mem_union_right _ (Set.mem_singleton _))

/-- `movingSet ε` is nonempty for every $\varepsilon \in \mathbb{R}$. -/
lemma nonempty_movingSet (ε : ℝ) : (movingSet ε).Nonempty :=
  nonempty_movingSetBase.mono (movingSetBase_subset_movingSet ε)

/-- `movingSet ε` is convex over `ℝ` for every $\varepsilon \in \mathbb{R}$. -/
lemma convex_movingSet (ε : ℝ) : Convex ℝ (movingSet ε) :=
  convex_convexHull ℝ _

/-- `movingSet ε` is compact for every $\varepsilon \in \mathbb{R}$. -/
lemma isCompact_movingSet (ε : ℝ) : IsCompact (movingSet ε) := by
  rw [movingSet_eq_image]
  refine (isCompact_Icc.prod isCompact_movingSetBase).image ?_
  exact ((continuous_const.sub continuous_fst).smul continuous_snd).add
    (continuous_fst.smul continuous_const)

/-- `movingSet ε` is closed for every $\varepsilon \in \mathbb{R}$. -/
lemma isClosed_movingSet (ε : ℝ) : IsClosed (movingSet ε) :=
  (isCompact_movingSet ε).isClosed

end MovingSetGeometry

/-! ### Exact Hausdorff Distance Formula -/

section MovingSetHausdorff

private lemma norm_sq_eucl2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_eucl2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg v), norm_sq_eucl2]

private lemma dist_eucl2 (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v = Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
  rw [dist_eq_norm, norm_eucl2]
  rfl

private lemma hausdorffDist_movingSet_le_of_dist_apex {ε r : ℝ} (hr : 0 ≤ r)
    (hq : ∃ w ∈ movingSetBase, dist (movingSetApex ε) w ≤ r) :
    Metric.hausdorffDist (movingSet ε) movingSetBase ≤ r := by
  rcases hq with ⟨w, hw, hdist_w⟩
  refine Metric.hausdorffDist_le_of_mem_dist hr ?_ ?_
  · intro y hy
    rw [movingSet_eq_image] at hy
    rcases hy with ⟨⟨t, z⟩, ⟨⟨ht0, ht1⟩, hz⟩, rfl⟩
    refine ⟨(1 - t) • z + t • w, convex_movingSetBase hz hw (sub_nonneg.mpr ht1) ht0 (by ring), ?_⟩
    have hsub : ((1 - t) • z + t • movingSetApex ε) - ((1 - t) • z + t • w) =
        t • (movingSetApex ε - w) := by
      rw [smul_sub]
      abel
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm]
    calc t * dist (movingSetApex ε) w ≤ 1 * dist (movingSetApex ε) w :=
          mul_le_mul_of_nonneg_right ht1 dist_nonneg
      _ = dist (movingSetApex ε) w := one_mul _
      _ ≤ r := hdist_w
  · intro z hz
    exact ⟨z, movingSetBase_subset_movingSet ε hz, by simp [hr]⟩

/-- For $0 \le \varepsilon \le 4$, the Hausdorff distance between $K_\varepsilon$ and $K_0$ is
exact: $d_H(K_\varepsilon, K_0) = \varepsilon$. -/
theorem hausdorffDist_movingSet_zero_eq {ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : ε ≤ 4) :
    Metric.hausdorffDist (movingSet ε) movingSetBase = ε := by
  have hsqrt_le : Real.sqrt ε ≤ 2 := by
    calc Real.sqrt ε ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := Real.sqrt_sq (by norm_num)
  refine le_antisymm ?_ ?_
  · let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, Real.sqrt ε]
    have hw0 : w 0 = 0 := rfl
    have hw1 : w 1 = Real.sqrt ε := rfl
    have hw : w ∈ movingSetBase := by
      rw [mem_movingSetBase_iff, hw0, hw1]
      exact ⟨⟨by norm_num, le_rfl⟩, ⟨Real.sqrt_nonneg ε, hsqrt_le⟩⟩
    refine hausdorffDist_movingSet_le_of_dist_apex hε0 ⟨w, hw, ?_⟩
    rw [dist_eucl2, movingSetApex_apply_zero, movingSetApex_apply_one, hw0, hw1]
    simp [Real.sqrt_sq hε0]
  · obtain ⟨z, hz, hnorm⟩ := exists_mem_norm_sub_le_hausdorffDist
      (nonempty_movingSet ε) (isCompact_movingSet ε)
      nonempty_movingSetBase isCompact_movingSetBase (movingSetApex_mem_movingSet ε)
    have hε_le : ε ≤ ‖movingSetApex ε - z‖ := by
      rw [norm_eucl2]
      have hz0 : z 0 ≤ 0 := hz.1.2
      have hsq : ε ^ 2 ≤ (movingSetApex ε 0 - z 0) ^ 2 + (movingSetApex ε 1 - z 1) ^ 2 := by
        rw [movingSetApex_apply_zero]
        nlinarith [sq_nonneg (movingSetApex ε 1 - z 1)]
      calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε0).symm
        _ ≤ Real.sqrt ((movingSetApex ε 0 - z 0) ^ 2 + (movingSetApex ε 1 - z 1) ^ 2) :=
          Real.sqrt_le_sqrt hsq
    exact hε_le.trans hnorm

/-- For $\varepsilon > 4$, the nearest point in $K_0 = [-1, 0] \times [0, 2]$ to
$q_\varepsilon = (\varepsilon, \sqrt{\varepsilon})$ is $(0, 2)$, giving the exact Hausdorff
distance $d_H(K_\varepsilon, K_0) = \sqrt{\varepsilon^2 + (\sqrt{\varepsilon} - 2)^2}$. -/
theorem hausdorffDist_movingSet_zero_eq_of_four_lt {ε : ℝ} (hε : 4 < ε) :
    Metric.hausdorffDist (movingSet ε) movingSetBase =
      Real.sqrt (ε ^ 2 + (Real.sqrt ε - 2) ^ 2) := by
  have hε0 : 0 ≤ ε := by linarith
  have hsqrt_gt : 2 < Real.sqrt ε := by
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt ε := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  refine le_antisymm ?_ ?_
  · let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
    have hw0 : w 0 = 0 := rfl
    have hw1 : w 1 = 2 := rfl
    have hw : w ∈ movingSetBase := by
      rw [mem_movingSetBase_iff, hw0, hw1]
      exact ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩
    refine hausdorffDist_movingSet_le_of_dist_apex (Real.sqrt_nonneg _) ⟨w, hw, ?_⟩
    rw [dist_eucl2, movingSetApex_apply_zero, movingSetApex_apply_one, hw0, hw1]
    simp
  · obtain ⟨z, hz, hnorm⟩ := exists_mem_norm_sub_le_hausdorffDist
      (nonempty_movingSet ε) (isCompact_movingSet ε)
      nonempty_movingSetBase isCompact_movingSetBase (movingSetApex_mem_movingSet ε)
    have hle : Real.sqrt (ε ^ 2 + (Real.sqrt ε - 2) ^ 2) ≤ ‖movingSetApex ε - z‖ := by
      rw [norm_eucl2]
      refine Real.sqrt_le_sqrt ?_
      have hz0 : z 0 ≤ 0 := hz.1.2
      have hz1 : z 1 ≤ 2 := hz.2.2
      change ε ^ 2 + (Real.sqrt ε - 2) ^ 2 ≤
        (movingSetApex ε 0 - z 0) ^ 2 + (movingSetApex ε 1 - z 1) ^ 2
      rw [movingSetApex_apply_zero, movingSetApex_apply_one]
      have h1 : ε ^ 2 ≤ (ε - z 0) ^ 2 := by nlinarith
      have h2 : (Real.sqrt ε - 2) ^ 2 ≤ (Real.sqrt ε - z 1) ^ 2 := by nlinarith
      linarith
    exact hle.trans hnorm

/-- For $\varepsilon > 4$, $d_H(K_\varepsilon, K_0)$ strictly exceeds $\varepsilon$. -/
theorem lt_hausdorffDist_movingSet_zero_of_four_lt {ε : ℝ} (hε : 4 < ε) :
    ε < Metric.hausdorffDist (movingSet ε) movingSetBase := by
  rw [hausdorffDist_movingSet_zero_eq_of_four_lt hε]
  have hε0 : 0 ≤ ε := by linarith
  have hsqrt_gt : 2 < Real.sqrt ε := by
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt ε := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε0).symm
    _ < Real.sqrt (ε ^ 2 + (Real.sqrt ε - 2) ^ 2) :=
      Real.sqrt_lt_sqrt (sq_nonneg ε) (by nlinarith)

/-- Explicit witness that $d_H(K_\varepsilon, K_0) = \varepsilon$ fails beyond $\varepsilon = 4$:
at $\varepsilon = 9$, $d_H(K_9, K_0) = \sqrt{82} \ne 9$. -/
theorem hausdorffDist_movingSet_nine_ne_nine :
    Metric.hausdorffDist (movingSet 9) movingSetBase ≠ 9 :=
  ne_of_gt (lt_hausdorffDist_movingSet_zero_of_four_lt (by norm_num))

end MovingSetHausdorff

/-! ### Exact VI, Normal-Cone, and Metric-Projection Solution -/

section MovingSetVI

private lemma inner_eucl2 (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- The operator $A(y) = y - p$ is $1$-strongly monotone on all of $\mathbb{R}^2$. -/
theorem isStronglyMonotoneOperatorOn_movingSetOp :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ 1 (fun y ↦ y - movingSetTarget) := by
  intro u _ v _
  rw [show (u - movingSetTarget) - (v - movingSetTarget) = u - v by abel,
    real_inner_self_eq_norm_sq, one_mul]

/-- For every $\varepsilon \ge 0$, `movingSetSol ε` belongs to `movingSet ε`. -/
lemma movingSetSol_mem_movingSet {ε : ℝ} (hε : 0 ≤ ε) :
    movingSetSol ε ∈ movingSet ε := by
  rw [movingSet_eq_image]
  have hden : 0 < 1 + ε := by linarith
  refine ⟨(1 / (1 + ε), 0), ⟨⟨by positivity, div_le_one_of_le₀ (by linarith) hden.le⟩,
    zero_mem_movingSetBase⟩, ?_⟩
  simp [movingSetSol_def]

private lemma inner_movingSetOp_nonneg {ε : ℝ} (hε : 0 ≤ ε)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ movingSet ε) :
    0 ≤ inner ℝ (movingSetSol ε - movingSetTarget) (z - movingSetSol ε) := by
  have hden : 0 < 1 + ε := by linarith
  have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε
  have hcoord : ∀ w : EuclideanSpace ℝ (Fin 2),
      inner ℝ (movingSetSol ε - movingSetTarget) (w - movingSetSol ε) =
        (-1 / (1 + ε)) * w 0 + (Real.sqrt ε / (1 + ε)) * w 1 := by
    intro w
    rw [inner_eucl2]
    change (movingSetSol ε 0 - movingSetTarget 0) * (w 0 - movingSetSol ε 0) +
        (movingSetSol ε 1 - movingSetTarget 1) * (w 1 - movingSetSol ε 1) = _
    rw [movingSetSol_apply_zero, movingSetSol_apply_one, movingSetTarget_apply_zero,
      movingSetTarget_apply_one]
    have hne : (1 + ε) ≠ 0 := hden.ne'
    field_simp [hne]
    nlinarith [hsq]
  rw [hcoord]
  rw [movingSet_eq_image] at hz
  rcases hz with ⟨⟨t, u⟩, ⟨⟨ht0, ht1⟩, hu⟩, rfl⟩
  have hu0 : u 0 ≤ 0 := hu.1.2
  have hu1 : 0 ≤ u 1 := hu.2.1
  have hbase : 0 ≤ (-1 / (1 + ε)) * u 0 + (Real.sqrt ε / (1 + ε)) * u 1 := by
    have h1 : 0 ≤ (-1 / (1 + ε)) * u 0 :=
      mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by norm_num) hden.le) hu0
    have h2 : 0 ≤ (Real.sqrt ε / (1 + ε)) * u 1 :=
      mul_nonneg (div_nonneg (Real.sqrt_nonneg ε) hden.le) hu1
    linarith
  have hapex : (-1 / (1 + ε)) * movingSetApex ε 0 +
      (Real.sqrt ε / (1 + ε)) * movingSetApex ε 1 = 0 := by
    rw [movingSetApex_apply_zero, movingSetApex_apply_one]
    have hne : (1 + ε) ≠ 0 := hden.ne'
    field_simp [hne]
    nlinarith [hsq]
  have hlin : (-1 / (1 + ε)) * (((1 - t) • u + t • movingSetApex ε) 0) +
      (Real.sqrt ε / (1 + ε)) * (((1 - t) • u + t • movingSetApex ε) 1) =
      (1 - t) * ((-1 / (1 + ε)) * u 0 + (Real.sqrt ε / (1 + ε)) * u 1) +
        t * ((-1 / (1 + ε)) * movingSetApex ε 0 +
          (Real.sqrt ε / (1 + ε)) * movingSetApex ε 1) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hlin, hapex, mul_zero, add_zero]
  exact mul_nonneg (sub_nonneg.mpr ht1) hbase

/-- For $\varepsilon \ge 0$, `movingSetSol ε` is the unique solution of the variational inequality
`VI(movingSet ε, fun y ↦ y - movingSetTarget)`. -/
theorem isVariationalInequalitySol_movingSet_iff {ε : ℝ} (hε : 0 ≤ ε)
    {y : EuclideanSpace ℝ (Fin 2)} :
    GameTheory.IsVariationalInequalitySol (movingSet ε) (fun z ↦ z - movingSetTarget) y ↔
      y = movingSetSol ε := by
  have hsol : GameTheory.IsVariationalInequalitySol (movingSet ε)
      (fun z ↦ z - movingSetTarget) (movingSetSol ε) :=
    ⟨movingSetSol_mem_movingSet hε, fun z hz ↦ inner_movingSetOp_nonneg hε hz⟩
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hsol⟩
  have hstrict : GameTheory.IsStrictlyMonotoneOperatorOn (movingSet ε)
      (fun z ↦ z - movingSetTarget) := by
    intro u _ v _ huv
    exact (isStronglyMonotoneOperatorOn_movingSetOp.isStrictlyMonotoneOperatorOn zero_lt_one)
      u trivial v trivial huv
  exact GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
    hstrict hy hsol

/-- For $\varepsilon \ge 0$, the Hilbert metric projection of $p = (1, 0)$ onto $K_\varepsilon$
equals $y_\varepsilon = (1 + \varepsilon)^{-1} q_\varepsilon$. -/
theorem hilbertProjection_movingSet_eq {ε : ℝ} (hε : 0 ≤ ε) :
    GameTheory.hilbertProjection (movingSet ε) (nonempty_movingSet ε)
      (isClosed_movingSet ε).isComplete (convex_movingSet ε) movingSetTarget =
      movingSetSol ε := by
  symm
  rw [GameTheory.eq_hilbertProjection_iff (nonempty_movingSet ε)
    (isClosed_movingSet ε).isComplete (convex_movingSet ε)]
  refine ⟨movingSetSol_mem_movingSet hε, fun z hz ↦ ?_⟩
  have hvi := inner_movingSetOp_nonneg hε hz
  rw [show movingSetTarget - movingSetSol ε = -(movingSetSol ε - movingSetTarget) by abel,
    inner_neg_left]
  linarith

/-- For $\varepsilon \ge 0$, the normal-cone inclusion
$0 \in y_\varepsilon - p + N_{K_\varepsilon}(y_\varepsilon)$ holds in the Fréchet normal cone
(`VariationalAnalysis.frechetNormalCone`). -/
theorem neg_sub_mem_frechetNormalCone_movingSetSol {ε : ℝ} (hε : 0 ≤ ε) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (-(movingSetSol ε - movingSetTarget)) ∈
      VariationalAnalysis.frechetNormalCone (movingSet ε) (movingSetSol ε) := by
  rw [VariationalAnalysis.mem_frechetNormalCone_iff_of_convex (convex_movingSet ε)
    (movingSetSol_mem_movingSet hε)]
  intro z hz
  rw [InnerProductSpace.toDual_apply_apply, inner_neg_left, neg_nonpos]
  exact inner_movingSetOp_nonneg hε hz

end MovingSetVI

/-! ### Exact $1/2$-Hölder Norm Formula and Failure of Lipschitz Continuity -/

section MovingSetHolder

/-- For $\varepsilon \ge 0$, $\|y_\varepsilon - y_0\| = \sqrt{\varepsilon / (1 + \varepsilon)}$. -/
theorem norm_movingSetSol_sub_zero_eq {ε : ℝ} (hε : 0 ≤ ε) :
    ‖movingSetSol ε - movingSetSol 0‖ = Real.sqrt (ε / (1 + ε)) := by
  rw [movingSetSol_zero, sub_zero, norm_eucl2, movingSetSol_apply_zero, movingSetSol_apply_one]
  congr 1
  have hden : (1 + ε) ≠ 0 := by linarith
  have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε
  field_simp [hden]
  nlinarith [hsq]

/-- For $\varepsilon \ge 0$, $\|y_\varepsilon - y_0\| \le \sqrt{\varepsilon}$, witnessing
$1/2$-Hölder continuity at $\varepsilon = 0$. -/
theorem norm_movingSetSol_sub_zero_le_sqrt {ε : ℝ} (hε : 0 ≤ ε) :
    ‖movingSetSol ε - movingSetSol 0‖ ≤ Real.sqrt ε := by
  rw [norm_movingSetSol_sub_zero_eq hε]
  exact Real.sqrt_le_sqrt (div_le_self hε (by linarith))

/-- Failure of Lipschitz continuity at $\varepsilon = 0$: for every $L \in \mathbb{R}$, there
exists $\varepsilon \in (0, 4]$ such that $L \cdot d_H(K_\varepsilon, K_0) <
\|y_\varepsilon - y_0\|$. -/
theorem not_lipschitz_movingSetSol_at_zero (L : ℝ) :
    ∃ ε ∈ Set.Ioc (0 : ℝ) 4,
      L * Metric.hausdorffDist (movingSet ε) movingSetBase <
        ‖movingSetSol ε - movingSetSol 0‖ := by
  let M : ℝ := max L 0
  have hM : 0 ≤ M := le_max_right L 0
  have hLM : L ≤ M := le_max_left L 0
  let ε : ℝ := 1 / (2 * (M ^ 2 + 1))
  have hden_pos : 0 < 2 * (M ^ 2 + 1) := by positivity
  have hε_pos : 0 < ε := by positivity
  have hε_le_one : ε ≤ 1 := by
    dsimp [ε]; rw [div_le_one hden_pos]; nlinarith [sq_nonneg M]
  have hε_le_four : ε ≤ 4 := hε_le_one.trans (by norm_num)
  refine ⟨ε, ⟨hε_pos, hε_le_four⟩, ?_⟩
  rw [hausdorffDist_movingSet_zero_eq hε_pos.le hε_le_four,
    norm_movingSetSol_sub_zero_eq hε_pos.le]
  have hMε_lt : (M * ε) ^ 2 < ε / (1 + ε) := by
    have h1 : 1 + ε ≤ 2 := by linarith
    have h2 : M ^ 2 * ε < 1 / 2 := by
      dsimp [ε]; rw [mul_one_div, div_lt_div_iff₀ hden_pos (by norm_num)]; nlinarith
    have h3 : (M * ε) ^ 2 = (M ^ 2 * ε) * ε := by ring
    rw [h3]
    calc (M ^ 2 * ε) * ε < (1 / 2) * ε := mul_lt_mul_of_pos_right h2 hε_pos
      _ = ε / 2 := by ring
      _ ≤ ε / (1 + ε) := div_le_div_of_nonneg_left hε_pos.le (by linarith) h1
  calc L * ε ≤ M * ε := mul_le_mul_of_nonneg_right hLM hε_pos.le
    _ = Real.sqrt ((M * ε) ^ 2) := (Real.sqrt_sq (mul_nonneg hM hε_pos.le)).symm
    _ < Real.sqrt (ε / (1 + ε)) := Real.sqrt_lt_sqrt (sq_nonneg _) hMε_lt

end MovingSetHolder

end Papers.arxiv_2608_06923
