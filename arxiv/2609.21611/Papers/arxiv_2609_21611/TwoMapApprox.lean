module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Vejnar, "The circle as a
   topological fractal", arXiv:2609.21611, https://arxiv.org/abs/2609.21611. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.GeneralizedAttractor
public import PaperLib.Dynamics.Circle.ExpandingMap
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.Normed.Group.Quotient

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Two-Map Scale-Dependent Approximation on the Circle

Formalization of Section 2 (Proposition 2.1 and Remark 2.2) of Benjamin Vejnar,
*The circle as a topological fractal* (`arXiv:2609.21611v1`), together with an explicit three-map
contractive witnessing system on `UnitAddCircle` (Corollary 1.3).

## Main declarations
- `dist_coe_unitAddCircle_le`, `dist_coe_unitAddCircle_eq_abs`, `diam_coe_Icc_unitAddCircle`,
  `diam_unitAddCircle_univ`: normalized intrinsic metric
  $d_{\mathbb{T}}([x],[y]) = \min_{k \in \mathbb{Z}} |x - y - k|$ on `UnitAddCircle`
  (Section 2, `lines 137--144`).
- `piecewiseReal`, `approxMapF`, `approxMapG`: the piecewise-linear circle maps
  $f_L, g_L : \mathbb{T} \to \mathbb{T}$ for $L \ge 3$ (Section 2, `lines 164--181`).
- `diam_approxMapF_image_le`, `diam_approxMapG_image_le`, `diam_evalUnaryWord_approxMaps_le`:
  one-step subarc contraction (Eq. (2.1)) and level-$n$ cylinder diameter bound
  (Eq. (2.2)).
- `prop_two_map_approx`: for every $\varepsilon > 0$ there exist continuous
  $f, g : \mathbb{T} \to \mathbb{T}$ with $g = f + \tfrac{1}{2} \pmod{1}$,
  $f(\mathbb{T}) \cup g(\mathbb{T}) = \mathbb{T}$, and $N \ge 1$ such that every $N$-fold
  composition has image diameter less than $\varepsilon$ (Proposition 2.1).
- `invariantSubarc`, `approxMapG_image_invariantSubarc`, `not_contractive_approxMaps`: the
  $g_L$-invariant subarc $E_L = [\tfrac{1}{2}, \tfrac{1}{2} + \tfrac{1}{L}]$ showing that no
  fixed pair $\{f_L, g_L\}$ is topologically contractive (Remark 2.2).
- `circleWitnessMaps`, `lipschitzWith_circleWitnessMaps`, `iUnion_range_circleWitnessMaps`:
  explicit $(2/3)$-Lipschitz three-map covering system on `UnitAddCircle`.

## Axioms
Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence
- `main.tex`:
  - Section 2 (`lines 137--144`): `dist_coe_unitAddCircle_le`, `dist_coe_unitAddCircle_eq_abs`,
    `diam_coe_Icc_unitAddCircle`, `diam_unitAddCircle_univ`.
  - Section 2 (`lines 164--185`): `piecewiseReal`, `approxMapF`, `approxMapG`,
    `continuous_approxMapF`, `continuous_approxMapG`, `range_approxMapF`, `range_approxMapG`,
    `range_approxMapF_union_range_approxMapG`.
  - Eq. (2.1), Eq. (2.2), Proposition 2.1: `diam_approxMapF_image_le`,
    `diam_approxMapG_image_le`, `diam_evalUnaryWord_approxMaps_le`, `prop_two_map_approx`.
  - Remark 2.2: `invariantSubarc`, `approxMapG_image_invariantSubarc`,
    `not_contractive_approxMaps`.
  - Corollary 1.3 (3-map upper bound): `circleWitnessMaps`, `lipschitzWith_circleWitnessMaps`,
    `iUnion_range_circleWitnessMaps`, `exists_word_diam_lt_circleWitnessMaps`.
-/

public section

namespace Papers.arxiv_2609_21611

noncomputable section

open Set Filter
open scoped NNReal

section IntrinsicMetric

/-- The normalized intrinsic distance on `UnitAddCircle = AddCircle (1 : ℝ)` is bounded above by
the Euclidean distance of real representatives. -/
theorem dist_coe_unitAddCircle_le (x y : ℝ) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) ≤ |x - y| := by
  simpa using UnitAddCircle.dist_coe_le_abs_add_int_sub x y 0

/-- For real representatives at distance at most $1/2$, the intrinsic distance on `UnitAddCircle`
equals $|x - y|$. -/
theorem dist_coe_unitAddCircle_eq_abs {x y : ℝ} (h : |x - y| ≤ 1 / 2) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) = |x - y| :=
  UnitAddCircle.dist_coe_eq_abs_of_le_half h

/-- A closed arc on `UnitAddCircle` of length $b - a \le 1/2$ has diameter $b - a$. -/
theorem diam_coe_Icc_unitAddCircle {a b : ℝ} (hab : a ≤ b) (hba : b - a ≤ 1 / 2) :
    Metric.diam (((↑) : ℝ → UnitAddCircle) '' Set.Icc a b) = b - a :=
  Dynamics.diam_circleIcc_of_le_half hab hba

/-- The unit circle `UnitAddCircle` has diameter $1/2$ in the normalized intrinsic metric. -/
theorem diam_unitAddCircle_univ :
    Metric.diam (Set.univ : Set UnitAddCircle) = 1 / 2 :=
  Dynamics.diam_univ_unitAddCircle

private lemma diam_coe_image_eq_real_diam {a b : ℝ} (hba : b - a ≤ 1 / 2)
    {A : Set ℝ} (hA : A ⊆ Set.Icc a b) :
    Metric.diam (((↑) : ℝ → UnitAddCircle) '' A) = Metric.diam A := by
  have hB_real : Bornology.IsBounded A := (Metric.isBounded_Icc a b).subset hA
  have hB_circ : Bornology.IsBounded (((↑) : ℝ → UnitAddCircle) '' A) :=
    isCompact_univ.isBounded.subset (Set.subset_univ _)
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (dist_coe_unitAddCircle_le x y).trans (Real.dist_eq x y ▸
      Metric.dist_le_diam_of_mem hB_real hx hy)
  · refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg fun x hx y hy ↦ ?_
    have hxy : |x - y| ≤ 1 / 2 := abs_sub_le_iff.mpr
      ⟨by linarith [(hA hx).2, (hA hy).1], by linarith [(hA hy).2, (hA hx).1]⟩
    rw [Real.dist_eq, ← dist_coe_unitAddCircle_eq_abs hxy]
    exact Metric.dist_le_diam_of_mem hB_circ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

end IntrinsicMetric

section PiecewiseMaps

/-- The four-piece continuous lift $\tilde{f}_L : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$
defining $f_L$ for an integer $L \ge 3$ (Section 2, `lines 164--173`). -/
@[expose, nolint defsWithUnderscore]
def piecewiseReal (L : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 1 / (2 * (L : ℝ)) then
    1 / 2 - 1 / (L : ℝ) + 2 * x
  else if x ≤ 1 / 2 then
    1 / 2 - (((L : ℝ) - 2) / ((L : ℝ) - 1)) * (x - 1 / (2 * (L : ℝ)))
  else if x ≤ 1 / 2 + 1 / (2 * (L : ℝ)) then
    1 / (L : ℝ) - 2 * (x - 1 / 2)
  else
    (((L : ℝ) - 2) / ((L : ℝ) - 1)) * (x - 1 / 2 - 1 / (2 * (L : ℝ)))

/-- Definitional equation for `piecewiseReal`. -/
theorem piecewiseReal_def (L : ℕ) :
    piecewiseReal L = fun x : ℝ ↦
      if x ≤ 1 / (2 * (L : ℝ)) then
        1 / 2 - 1 / (L : ℝ) + 2 * x
      else if x ≤ 1 / 2 then
        1 / 2 - (((L : ℝ) - 2) / ((L : ℝ) - 1)) * (x - 1 / (2 * (L : ℝ)))
      else if x ≤ 1 / 2 + 1 / (2 * (L : ℝ)) then
        1 / (L : ℝ) - 2 * (x - 1 / 2)
      else
        (((L : ℝ) - 2) / ((L : ℝ) - 1)) * (x - 1 / 2 - 1 / (2 * (L : ℝ))) := rfl

private lemma natCast_ge_three {L : ℕ} (hL : 3 ≤ L) : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL

private lemma natCast_ge_three_bounds {L : ℕ} (hL : 3 ≤ L) :
    (3 : ℝ) ≤ (L : ℝ) ∧ (0 : ℝ) < (L : ℝ) ∧ (0 : ℝ) < (L : ℝ) - 1 ∧ (0 : ℝ) < (L : ℝ) - 2 := by
  have hL3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  exact ⟨hL3, by linarith, by linarith, by linarith⟩

private lemma approx_params_bounds {L : ℕ} (hL : 3 ≤ L) :
    (3 : ℝ) ≤ (L : ℝ) ∧ (0 : ℝ) < (L : ℝ) ∧ (0 : ℝ) < (L : ℝ) - 1 ∧
      (0 : ℝ) < (L : ℝ) - 2 ∧ 0 < 1 / (2 * (L : ℝ)) ∧
      2 * (1 / (2 * (L : ℝ))) = 1 / (L : ℝ) ∧
      0 < (((L : ℝ) - 2) / ((L : ℝ) - 1)) ∧ (((L : ℝ) - 2) / ((L : ℝ) - 1)) < 1 ∧
      0 < 1 / (L : ℝ) ∧ 1 / (L : ℝ) < 1 / 2 := by
  have hL3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hL2 : (0 : ℝ) < (L : ℝ) - 2 := by linarith
  refine ⟨hL3, hLpos, hL1, hL2, by positivity, by field_simp, by positivity, ?_, by positivity, ?_⟩
  · rw [div_lt_one hL1]; linarith
  · rw [div_lt_div_iff₀ hLpos (by norm_num)]; linarith

private lemma piecewiseReal_branch1 {L : ℕ} {x : ℝ} (hx : x ≤ 1 / (2 * (L : ℝ))) :
    piecewiseReal L x = 1 / 2 - 1 / (L : ℝ) + 2 * x := by
  rw [piecewiseReal_def]; dsimp only; split_ifs; rfl

private lemma piecewiseReal_branch2 {L : ℕ} (hL : 3 ≤ L) {x : ℝ}
    (hx1 : 1 / (2 * (L : ℝ)) ≤ x) (hx2 : x ≤ 1 / 2) :
    piecewiseReal L x = 1 / 2 - (((L : ℝ) - 2) / ((L : ℝ) - 1)) * (x - 1 / (2 * (L : ℝ))) := by
  have hL3 := natCast_ge_three hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  rw [piecewiseReal_def]; dsimp only
  split_ifs with h1
  · have hxeq : x = 1 / (2 * (L : ℝ)) := le_antisymm h1 hx1
    subst hxeq; field_simp; ring
  · rfl

private lemma piecewiseReal_branch3 {L : ℕ} (hL : 3 ≤ L) {x : ℝ}
    (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 1 / 2 + 1 / (2 * (L : ℝ))) :
    piecewiseReal L x = 1 / (L : ℝ) - 2 * (x - 1 / 2) := by
  have hL3 := natCast_ge_three hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hδlt : 1 / (2 * (L : ℝ)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [piecewiseReal_def]; dsimp only
  split_ifs with h1 h2
  · linarith
  · have hxeq : x = 1 / 2 := le_antisymm h2 hx1
    subst hxeq; field_simp; ring
  · rfl

private lemma piecewiseReal_branch4 {L : ℕ} (hL : 3 ≤ L) {x : ℝ}
    (hx1 : 1 / 2 + 1 / (2 * (L : ℝ)) ≤ x) :
    piecewiseReal L x = (((L : ℝ) - 2) / ((L : ℝ) - 1)) * (x - 1 / 2 - 1 / (2 * (L : ℝ))) := by
  have hL3 := natCast_ge_three hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hδpos : 0 < 1 / (2 * (L : ℝ)) := by positivity
  have hδlt : 1 / (2 * (L : ℝ)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [piecewiseReal_def]; dsimp only
  split_ifs with h1 h2 h3
  · linarith
  · linarith
  · have hxeq : x = 1 / 2 + 1 / (2 * (L : ℝ)) := le_antisymm h3 hx1
    subst hxeq; field_simp; ring
  · rfl

private lemma piecewiseReal_zero {L : ℕ} (hL : 3 ≤ L) :
    piecewiseReal L 0 = 1 / 2 - 1 / (L : ℝ) := by
  have hL3 := natCast_ge_three hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  rw [piecewiseReal_branch1 (by positivity)]; ring

private lemma piecewiseReal_one {L : ℕ} (hL : 3 ≤ L) :
    piecewiseReal L 1 = 1 / 2 - 1 / (L : ℝ) := by
  have hL3 := natCast_ge_three hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hle : 1 / 2 + 1 / (2 * (L : ℝ)) ≤ 1 := by
    have : 1 / (2 * (L : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  rw [piecewiseReal_branch4 hL hle]; field_simp; ring

private lemma piecewiseReal_half {L : ℕ} (hL : 3 ≤ L) :
    piecewiseReal L (1 / 2) = 1 / (L : ℝ) := by
  have hL3 := natCast_ge_three hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hδpos : (0 : ℝ) < 1 / (2 * (L : ℝ)) := by positivity
  rw [piecewiseReal_branch3 hL le_rfl (by linarith)]; ring

private lemma piecewiseReal_delta {L : ℕ} (hL : 3 ≤ L) :
    piecewiseReal L (1 / (2 * (L : ℝ))) = 1 / 2 := by
  have hL3 := natCast_ge_three hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  rw [piecewiseReal_branch1 le_rfl]; field_simp; ring

private lemma piecewiseReal_half_add_delta {L : ℕ} (hL : 3 ≤ L) :
    piecewiseReal L (1 / 2 + 1 / (2 * (L : ℝ))) = 0 := by
  have hL3 := natCast_ge_three hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hδpos : (0 : ℝ) < 1 / (2 * (L : ℝ)) := by positivity
  rw [piecewiseReal_branch3 hL (by linarith) le_rfl]; field_simp; ring

private lemma continuousOn_piecewiseReal {L : ℕ} (hL : 3 ≤ L) :
    ContinuousOn (piecewiseReal L) (Set.Icc (0 : ℝ) 1) := by
  have hL3 := natCast_ge_three hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  set δ : ℝ := 1 / (2 * (L : ℝ))
  have hδpos : 0 < δ := by positivity
  have hδhalf : δ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hc1 : ContinuousOn (piecewiseReal L) (Set.Icc 0 δ) :=
    (Continuous.continuousOn (by fun_prop)).congr fun x hx ↦ piecewiseReal_branch1 hx.2
  have hc2 : ContinuousOn (piecewiseReal L) (Set.Icc δ (1 / 2)) :=
    (Continuous.continuousOn (by fun_prop)).congr fun x hx ↦ piecewiseReal_branch2 hL hx.1 hx.2
  have hc3 : ContinuousOn (piecewiseReal L) (Set.Icc (1 / 2) (1 / 2 + δ)) :=
    (Continuous.continuousOn (by fun_prop)).congr fun x hx ↦ piecewiseReal_branch3 hL hx.1 hx.2
  have hc4 : ContinuousOn (piecewiseReal L) (Set.Icc (1 / 2 + δ) 1) :=
    (Continuous.continuousOn (by fun_prop)).congr fun x hx ↦ piecewiseReal_branch4 hL hx.1
  have h12 : Set.Icc (0 : ℝ) δ ∪ Set.Icc δ (1 / 2) = Set.Icc (0 : ℝ) (1 / 2) :=
    Set.Icc_union_Icc_eq_Icc hδpos.le hδhalf
  have h34 : Set.Icc (1 / 2 : ℝ) (1 / 2 + δ) ∪ Set.Icc (1 / 2 + δ) 1 = Set.Icc (1 / 2 : ℝ) 1 :=
    Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)
  have h1234 : Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 / 2) 1 = Set.Icc (0 : ℝ) 1 :=
    Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  rw [← h1234, ← h12, ← h34]
  exact (hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc).union_of_isClosed
    (hc3.union_of_isClosed hc4 isClosed_Icc isClosed_Icc)
    (isClosed_Icc.union isClosed_Icc) (isClosed_Icc.union isClosed_Icc)

/-- The first approximating circle map $f_L : \mathbb{T} \to \mathbb{T}$ (Section 2). -/
@[expose, nolint defsWithUnderscore]
def approxMapF (L : ℕ) : UnitAddCircle → UnitAddCircle :=
  AddCircle.liftIco 1 0 (fun x ↦ (piecewiseReal L x : UnitAddCircle))

/-- Definitional equation for `approxMapF`. -/
theorem approxMapF_def (L : ℕ) :
    approxMapF L = AddCircle.liftIco 1 0 (fun x ↦ (piecewiseReal L x : UnitAddCircle)) := rfl

/-- Evaluation of `approxMapF` on representatives in $[0, 1)$. -/
@[simp] theorem approxMapF_coe_of_mem_Ico (L : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    approxMapF L (x : UnitAddCircle) = (piecewiseReal L x : UnitAddCircle) := by
  rw [approxMapF_def]
  exact AddCircle.liftIco_zero_coe_apply (by simp [hx.1, hx.2])

/-- The second approximating circle map $g_L(u) = f_L(u) + \tfrac{1}{2} \pmod{1}$. -/
@[expose, nolint defsWithUnderscore]
def approxMapG (L : ℕ) (u : UnitAddCircle) : UnitAddCircle :=
  approxMapF L u + ((1 / 2 : ℝ) : UnitAddCircle)

/-- Definitional equation for `approxMapG`. -/
theorem approxMapG_def (L : ℕ) :
    approxMapG L = fun u ↦ approxMapF L u + ((1 / 2 : ℝ) : UnitAddCircle) := rfl

/-- Pointwise formula for `approxMapG`. -/
@[simp] theorem approxMapG_apply (L : ℕ) (u : UnitAddCircle) :
    approxMapG L u = approxMapF L u + ((1 / 2 : ℝ) : UnitAddCircle) := rfl

private lemma approxMapF_coe_of_mem_Icc {L : ℕ} (hL : 3 ≤ L) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    approxMapF L (x : UnitAddCircle) = (piecewiseReal L x : UnitAddCircle) := by
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · exact approxMapF_coe_of_mem_Ico L ⟨hx.1, hlt⟩
  · have h10 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by simp
    rw [h10, approxMapF_coe_of_mem_Ico L ⟨le_rfl, zero_lt_one⟩,
      piecewiseReal_zero hL, piecewiseReal_one hL]

/-- Continuity of $f_L : \mathbb{T} \to \mathbb{T}$ for every $L \ge 3$. -/
theorem continuous_approxMapF {L : ℕ} (hL : 3 ≤ L) : Continuous (approxMapF L) := by
  rw [approxMapF_def]
  refine AddCircle.liftIco_zero_continuous ?_
    ((AddCircle.continuous_mk' 1).comp_continuousOn (continuousOn_piecewiseReal hL))
  simp [piecewiseReal_zero hL, piecewiseReal_one hL]

/-- Continuity of $g_L : \mathbb{T} \to \mathbb{T}$ for every $L \ge 3$. -/
theorem continuous_approxMapG {L : ℕ} (hL : 3 ≤ L) : Continuous (approxMapG L) :=
  (continuous_approxMapF hL).add continuous_const

private lemma piecewiseReal_mem_Icc_zero_half {L : ℕ} (hL : 3 ≤ L) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : piecewiseReal L x ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  obtain ⟨hL3, hLpos, hL1, _, hδpos, h2δ, hrpos, hrlt, hinvL_pos, hinvL_lt⟩ :=
    approx_params_bounds hL
  set δ := 1 / (2 * (L : ℝ))
  by_cases h1 : x ≤ δ
  · rw [piecewiseReal_branch1 h1]
    exact ⟨by nlinarith [hx.1], by nlinarith⟩
  · push Not at h1
    by_cases h2 : x ≤ 1 / 2
    · rw [piecewiseReal_branch2 hL h1.le h2]
      have hdiff : x - δ ≤ (1 / 2) - δ := by linarith
      have hprod : ((L : ℝ) - 2) / ((L : ℝ) - 1) * (x - δ) ≤ 1 / 2 - 1 / (L : ℝ) := by
        have hval : ((L : ℝ) - 2) / ((L : ℝ) - 1) * ((1 / 2) - δ) = 1 / 2 - 1 / (L : ℝ) := by
          dsimp [δ]; field_simp
        nlinarith
      exact ⟨by linarith, by nlinarith [h1]⟩
    · push Not at h2
      by_cases h3 : x ≤ 1 / 2 + δ
      · rw [piecewiseReal_branch3 hL h2.le h3]
        exact ⟨by nlinarith, by nlinarith⟩
      · push Not at h3
        rw [piecewiseReal_branch4 hL h3.le]
        have hdiff : x - 1 / 2 - δ ≤ 1 - 1 / 2 - δ := by linarith [hx.2]
        have hval : ((L : ℝ) - 2) / ((L : ℝ) - 1) * (1 - 1 / 2 - δ) = 1 / 2 - 1 / (L : ℝ) := by
          dsimp [δ]; field_simp; ring
        exact ⟨by nlinarith, by nlinarith⟩

/-- The image of $f_L$ is the lower semicircle $[0, 1/2] \pmod{1}$. -/
theorem range_approxMapF {L : ℕ} (hL : 3 ≤ L) :
    Set.range (approxMapF L) = ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 (1 / 2) := by
  have hL3 := natCast_ge_three hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    let x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 u : ℝ)
    have hx : x ∈ Set.Ico 0 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 u).2
    have hxu : (x : UnitAddCircle) = u := AddCircle.coe_equivIco
    rw [← hxu, approxMapF_coe_of_mem_Ico L hx]
    exact ⟨piecewiseReal L x, piecewiseReal_mem_Icc_zero_half hL (Set.Ico_subset_Icc_self hx), rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hinvL : 0 < 1 / (L : ℝ) ∧ 1 / (L : ℝ) < 1 / 2 :=
      ⟨by positivity, by rw [div_lt_div_iff₀ hLpos (by norm_num)]; linarith⟩
    set δ := 1 / (2 * (L : ℝ))
    have hδpos : 0 < δ := by positivity
    have hδhalf : δ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    by_cases hy1 : y ≤ 1 / (L : ℝ)
    · have hsub : Set.Icc (1 / 2) (1 / 2 + δ) ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hmem : y ∈ Set.Icc (piecewiseReal L (1 / 2 + δ)) (piecewiseReal L (1 / 2)) := by
        rw [piecewiseReal_half_add_delta hL, piecewiseReal_half hL]; exact ⟨hy.1, hy1⟩
      obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc' (by linarith : (1 / 2 : ℝ) ≤ 1 / 2 + δ)
        ((continuousOn_piecewiseReal hL).mono hsub) hmem
      exact ⟨(x : UnitAddCircle), by rw [approxMapF_coe_of_mem_Icc hL (hsub hx), hxy]⟩
    · push Not at hy1
      have hsub : Set.Icc δ (1 / 2) ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hmem : y ∈ Set.Icc (piecewiseReal L (1 / 2)) (piecewiseReal L δ) := by
        rw [piecewiseReal_half hL, piecewiseReal_delta hL]; exact ⟨hy1.le, hy.2⟩
      obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc' hδhalf
        ((continuousOn_piecewiseReal hL).mono hsub) hmem
      exact ⟨(x : UnitAddCircle), by rw [approxMapF_coe_of_mem_Icc hL (hsub hx), hxy]⟩

/-- The image of $g_L$ is the upper semicircle $[1/2, 1] \pmod{1}$. -/
theorem range_approxMapG {L : ℕ} (hL : 3 ≤ L) :
    Set.range (approxMapG L) = ((↑) : ℝ → UnitAddCircle) '' Set.Icc (1 / 2) 1 := by
  ext z
  simp only [Set.mem_range, approxMapG_apply, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨u, rfl⟩
    have hu : approxMapF L u ∈ Set.range (approxMapF L) := ⟨u, rfl⟩
    rw [range_approxMapF hL] at hu
    obtain ⟨y, hy, hfy⟩ := hu
    refine ⟨y + 1 / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    rw [← hfy, AddCircle.coe_add]
  · rintro ⟨y, hy, rfl⟩
    have hy' : ((y - 1 / 2 : ℝ) : UnitAddCircle) ∈
        ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 (1 / 2) :=
      ⟨y - 1 / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩
    rw [← range_approxMapF hL] at hy'
    obtain ⟨u, hu⟩ := hy'
    refine ⟨u, ?_⟩
    rw [hu, ← AddCircle.coe_add]
    congr 1; ring

/-- The ranges of $f_L$ and $g_L$ cover `UnitAddCircle`. -/
theorem range_approxMapF_union_range_approxMapG {L : ℕ} (hL : 3 ≤ L) :
    Set.range (approxMapF L) ∪ Set.range (approxMapG L) = Set.univ := by
  rw [range_approxMapF hL, range_approxMapG hL, ← Set.image_union,
    Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  exact Dynamics.circleIcc_eq_univ_of_one_le (by norm_num)

end PiecewiseMaps

section ScaleContraction

private lemma abs_sub_le_max_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ max a b :=
  abs_sub_le_iff.mpr ⟨le_trans (by linarith) (le_max_left a b),
    le_trans (by linarith) (le_max_right a b)⟩

private lemma piecewiseReal_dist_lower {L : ℕ} (hL : 3 ≤ L) {A : Set ℝ}
    (hA : A ⊆ Set.Icc 0 (1 / 2)) {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) :
    |piecewiseReal L x - piecewiseReal L y| ≤
      max (1 / (L : ℝ)) ((((L : ℝ) - 2) / ((L : ℝ) - 1)) * Metric.diam A) := by
  obtain ⟨hL3, hLpos, hL1, hL2⟩ := natCast_ge_three_bounds hL
  set δ := 1 / (2 * (L : ℝ))
  set r := ((L : ℝ) - 2) / ((L : ℝ) - 1)
  have hrpos : 0 ≤ r := by positivity
  have h2δ : 2 * δ = 1 / (L : ℝ) := by dsimp [δ]; field_simp
  have hB : Bornology.IsBounded A := (Metric.isBounded_Icc 0 (1 / 2)).subset hA
  have hdiam : |x - y| ≤ Metric.diam A := Real.dist_eq x y ▸ Metric.dist_le_diam_of_mem hB hx hy
  have hcase : ∀ u ∈ A, ∀ v ∈ A, u ≤ δ → δ ≤ v →
      |piecewiseReal L u - piecewiseReal L v| ≤ max (1 / (L : ℝ)) (r * Metric.diam A) := by
    intro u hu v hv huδ hvδ
    rw [piecewiseReal_branch1 huδ, piecewiseReal_branch2 hL hvδ (hA hv).2]
    have ha : 0 ≤ 1 / (L : ℝ) - 2 * u := by nlinarith [(hA hu).1]
    have hb : 0 ≤ r * (v - δ) := mul_nonneg hrpos (by linarith)
    have heq : (1 / 2 - 1 / (L : ℝ) + 2 * u) - (1 / 2 - r * (v - δ)) =
        r * (v - δ) - (1 / (L : ℝ) - 2 * u) := by ring
    rw [heq]
    refine (abs_sub_le_max_of_nonneg hb ha).trans ?_
    rw [max_comm]
    refine max_le_max (by nlinarith [(hA hu).1]) ?_
    have hvd : v - δ ≤ Metric.diam A := by
      have : |u - v| ≤ Metric.diam A := Real.dist_eq u v ▸ Metric.dist_le_diam_of_mem hB hu hv
      linarith [(abs_sub_le_iff.mp this).2]
    exact mul_le_mul_of_nonneg_left hvd hrpos
  by_cases hxδ : x ≤ δ <;> by_cases hyδ : y ≤ δ
  · rw [piecewiseReal_branch1 hxδ, piecewiseReal_branch1 hyδ]
    have heq : |(1 / 2 - 1 / (L : ℝ) + 2 * x) - (1 / 2 - 1 / (L : ℝ) + 2 * y)| = 2 * |x - y| := by
      have : (1 / 2 - 1 / (L : ℝ) + 2 * x) - (1 / 2 - 1 / (L : ℝ) + 2 * y) = 2 * (x - y) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [heq]
    have hxyδ : |x - y| ≤ δ := abs_sub_le_iff.mpr
      ⟨by linarith [(hA hy).1], by linarith [(hA hx).1]⟩
    exact le_trans (by nlinarith) (le_max_left _ _)
  · push Not at hyδ; exact hcase x hx y hy hxδ hyδ.le
  · push Not at hxδ; rw [abs_sub_comm]; exact hcase y hy x hx hyδ hxδ.le
  · push Not at hxδ hyδ
    rw [piecewiseReal_branch2 hL hxδ.le (hA hx).2, piecewiseReal_branch2 hL hyδ.le (hA hy).2]
    have heq : |(1 / 2 - r * (x - δ)) - (1 / 2 - r * (y - δ))| = r * |x - y| := by
      have : (1 / 2 - r * (x - δ)) - (1 / 2 - r * (y - δ)) = -(r * (x - y)) := by ring
      rw [this, abs_neg, abs_mul, abs_of_nonneg hrpos]
    rw [heq]
    exact le_trans (mul_le_mul_of_nonneg_left hdiam hrpos) (le_max_right _ _)

private lemma piecewiseReal_dist_upper {L : ℕ} (hL : 3 ≤ L) {A : Set ℝ}
    (hA : A ⊆ Set.Icc (1 / 2) 1) {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) :
    |piecewiseReal L x - piecewiseReal L y| ≤
      max (1 / (L : ℝ)) ((((L : ℝ) - 2) / ((L : ℝ) - 1)) * Metric.diam A) := by
  obtain ⟨hL3, hLpos, hL1, hL2⟩ := natCast_ge_three_bounds hL
  set δ := 1 / (2 * (L : ℝ))
  set r := ((L : ℝ) - 2) / ((L : ℝ) - 1)
  have hrpos : 0 ≤ r := by positivity
  have h2δ : 2 * δ = 1 / (L : ℝ) := by dsimp [δ]; field_simp
  have hB : Bornology.IsBounded A := (Metric.isBounded_Icc (1 / 2) 1).subset hA
  have hdiam : |x - y| ≤ Metric.diam A := Real.dist_eq x y ▸ Metric.dist_le_diam_of_mem hB hx hy
  have hcase : ∀ u ∈ A, ∀ v ∈ A, u ≤ 1 / 2 + δ → 1 / 2 + δ ≤ v →
      |piecewiseReal L u - piecewiseReal L v| ≤ max (1 / (L : ℝ)) (r * Metric.diam A) := by
    intro u hu v hv huδ hvδ
    rw [piecewiseReal_branch3 hL (hA hu).1 huδ, piecewiseReal_branch4 hL hvδ]
    have ha : 0 ≤ 1 / (L : ℝ) - 2 * (u - 1 / 2) := by nlinarith
    have hb : 0 ≤ r * (v - 1 / 2 - δ) := mul_nonneg hrpos (by linarith)
    refine (abs_sub_le_max_of_nonneg ha hb).trans (max_le_max (by nlinarith [(hA hu).1]) ?_)
    have hvd : v - 1 / 2 - δ ≤ Metric.diam A := by
      have : |u - v| ≤ Metric.diam A := Real.dist_eq u v ▸ Metric.dist_le_diam_of_mem hB hu hv
      linarith [(abs_sub_le_iff.mp this).2]
    exact mul_le_mul_of_nonneg_left hvd hrpos
  by_cases hxδ : x ≤ 1 / 2 + δ <;> by_cases hyδ : y ≤ 1 / 2 + δ
  · rw [piecewiseReal_branch3 hL (hA hx).1 hxδ, piecewiseReal_branch3 hL (hA hy).1 hyδ]
    have heq : |(1 / (L : ℝ) - 2 * (x - 1 / 2)) - (1 / (L : ℝ) - 2 * (y - 1 / 2))| =
        2 * |x - y| := by
      have : (1 / (L : ℝ) - 2 * (x - 1 / 2)) - (1 / (L : ℝ) - 2 * (y - 1 / 2)) =
          -(2 * (x - y)) := by ring
      rw [this, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [heq]
    have hxyδ : |x - y| ≤ δ := abs_sub_le_iff.mpr
      ⟨by linarith [(hA hy).1], by linarith [(hA hx).1]⟩
    exact le_trans (by nlinarith) (le_max_left _ _)
  · push Not at hyδ; exact hcase x hx y hy hxδ hyδ.le
  · push Not at hxδ; rw [abs_sub_comm]; exact hcase y hy x hx hyδ hxδ.le
  · push Not at hxδ hyδ
    rw [piecewiseReal_branch4 hL hxδ.le, piecewiseReal_branch4 hL hyδ.le]
    have heq : |r * (x - 1 / 2 - δ) - r * (y - 1 / 2 - δ)| = r * |x - y| := by
      have : r * (x - 1 / 2 - δ) - r * (y - 1 / 2 - δ) = r * (x - y) := by ring
      rw [this, abs_mul, abs_of_nonneg hrpos]
    rw [heq]
    exact le_trans (mul_le_mul_of_nonneg_left hdiam hrpos) (le_max_right _ _)

/-- One-step diameter bound (Eq. (2.1)) for $f_L$ on subsets of either semicircle. -/
theorem diam_approxMapF_image_le {L : ℕ} (hL : 3 ≤ L) {J : Set UnitAddCircle}
    (hJ : J ⊆ ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 (1 / 2) ∨
          J ⊆ ((↑) : ℝ → UnitAddCircle) '' Set.Icc (1 / 2) 1) :
    Metric.diam (approxMapF L '' J) ≤
      max (1 / (L : ℝ)) ((((L : ℝ) - 2) / ((L : ℝ) - 1)) * Metric.diam J) := by
  have hL3 := natCast_ge_three hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hnonneg : 0 ≤ max (1 / (L : ℝ)) ((((L : ℝ) - 2) / ((L : ℝ) - 1)) * Metric.diam J) :=
    le_trans (by positivity) (le_max_left _ _)
  refine Metric.diam_le_of_forall_dist_le hnonneg ?_
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  rcases hJ with hJ1 | hJ2
  · obtain ⟨x, hx, rfl⟩ := hJ1 hu
    obtain ⟨y, hy, rfl⟩ := hJ1 hv
    let A : Set ℝ := {t ∈ Set.Icc 0 (1 / 2) | (t : UnitAddCircle) ∈ J}
    have hA : A ⊆ Set.Icc 0 (1 / 2) := fun _ ht ↦ ht.1
    have hAJ : ((↑) : ℝ → UnitAddCircle) '' A = J := by
      ext z; refine ⟨by rintro ⟨t, ht, rfl⟩; exact ht.2, fun hz ↦ ?_⟩
      obtain ⟨t, ht, rfl⟩ := hJ1 hz; exact ⟨t, ⟨ht, hz⟩, rfl⟩
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1, by linarith [hy.2]⟩
    rw [approxMapF_coe_of_mem_Icc hL hxIcc, approxMapF_coe_of_mem_Icc hL hyIcc, ← hAJ,
      diam_coe_image_eq_real_diam (by norm_num) hA]
    exact (dist_coe_unitAddCircle_le _ _).trans (piecewiseReal_dist_lower hL hA ⟨hx, hu⟩ ⟨hy, hv⟩)
  · obtain ⟨x, hx, rfl⟩ := hJ2 hu
    obtain ⟨y, hy, rfl⟩ := hJ2 hv
    let A : Set ℝ := {t ∈ Set.Icc (1 / 2) 1 | (t : UnitAddCircle) ∈ J}
    have hA : A ⊆ Set.Icc (1 / 2) 1 := fun _ ht ↦ ht.1
    have hAJ : ((↑) : ℝ → UnitAddCircle) '' A = J := by
      ext z; refine ⟨by rintro ⟨t, ht, rfl⟩; exact ht.2, fun hz ↦ ?_⟩
      obtain ⟨t, ht, rfl⟩ := hJ2 hz; exact ⟨t, ⟨ht, hz⟩, rfl⟩
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
    rw [approxMapF_coe_of_mem_Icc hL hxIcc, approxMapF_coe_of_mem_Icc hL hyIcc, ← hAJ,
      diam_coe_image_eq_real_diam (by norm_num) hA]
    exact (dist_coe_unitAddCircle_le _ _).trans (piecewiseReal_dist_upper hL hA ⟨hx, hu⟩ ⟨hy, hv⟩)

/-- One-step diameter bound (Eq. (2.1)) for $g_L$ on subsets of either semicircle. -/
theorem diam_approxMapG_image_le {L : ℕ} (hL : 3 ≤ L) {J : Set UnitAddCircle}
    (hJ : J ⊆ ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 (1 / 2) ∨
          J ⊆ ((↑) : ℝ → UnitAddCircle) '' Set.Icc (1 / 2) 1) :
    Metric.diam (approxMapG L '' J) ≤
      max (1 / (L : ℝ)) ((((L : ℝ) - 2) / ((L : ℝ) - 1)) * Metric.diam J) := by
  have hshift : approxMapG L '' J =
      (IsometryEquiv.addRight ((1 / 2 : ℝ) : UnitAddCircle)) '' (approxMapF L '' J) := by
    ext z
    simp only [Set.mem_image, approxMapG_apply]
    exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨approxMapF L u, ⟨u, hu, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩⟩
  rw [hshift, (IsometryEquiv.addRight ((1 / 2 : ℝ) : UnitAddCircle)).isometry.diam_image]
  exact diam_approxMapF_image_le hL hJ

private lemma evalUnaryWord_approxMaps_bound {L : ℕ} (hL : 3 ≤ L) :
    ∀ (n : ℕ) (w : Fin (n + 1) → Fin 2),
      let J := Dynamics.evalUnaryWord ![approxMapF L, approxMapG L] w '' Set.univ
      (J ⊆ ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 (1 / 2) ∨
       J ⊆ ((↑) : ℝ → UnitAddCircle) '' Set.Icc (1 / 2) 1) ∧
      Metric.diam J ≤
        max (1 / (L : ℝ)) ((1 / 2 : ℝ) * (((L : ℝ) - 2) / ((L : ℝ) - 1)) ^ n)
  | 0, w => by
    dsimp only
    have himg : Dynamics.evalUnaryWord ![approxMapF L, approxMapG L] w '' Set.univ =
        Set.range (![approxMapF L, approxMapG L] (w 0)) := by
      ext z; simp [Dynamics.evalUnaryWord_succ, Dynamics.evalUnaryWord_zero]
    rw [himg]
    rcases (by omega : (w 0).1 = 0 ∨ (w 0).1 = 1) with h0 | h0
    · have hw0 : w 0 = 0 := Fin.ext h0
      rw [hw0, Matrix.cons_val_zero, range_approxMapF hL]
      refine ⟨Or.inl Subset.rfl, ?_⟩
      rw [diam_coe_Icc_unitAddCircle (by norm_num) (by norm_num)]
      norm_num
    · have hw0 : w 0 = 1 := Fin.ext h0
      rw [hw0, Matrix.cons_val_one, Matrix.cons_val_fin_one, range_approxMapG hL]
      refine ⟨Or.inr Subset.rfl, ?_⟩
      rw [diam_coe_Icc_unitAddCircle (by norm_num) (by norm_num)]
      norm_num
  | n + 1, w => by
    dsimp only
    obtain ⟨hsub, hdiam⟩ := evalUnaryWord_approxMaps_bound hL n (Fin.tail w)
    set J := Dynamics.evalUnaryWord ![approxMapF L, approxMapG L] (Fin.tail w) '' Set.univ
    have himg : Dynamics.evalUnaryWord ![approxMapF L, approxMapG L] w '' Set.univ =
        ![approxMapF L, approxMapG L] (w 0) '' J := by
      ext z; simp [J, Dynamics.evalUnaryWord_succ]
    rw [himg]
    have hL3 := natCast_ge_three hL
    have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
    have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
    have hL2 : (0 : ℝ) < (L : ℝ) - 2 := by linarith
    set r := ((L : ℝ) - 2) / ((L : ℝ) - 1)
    have hrnonneg : 0 ≤ r := by positivity
    have hrle : r ≤ 1 := (div_le_one hL1).mpr (by linarith)
    have hstep : max (1 / (L : ℝ)) (r * Metric.diam J) ≤
        max (1 / (L : ℝ)) ((1 / 2 : ℝ) * r ^ (n + 1)) := by
      refine max_le (le_max_left _ _) ?_
      refine (mul_le_mul_of_nonneg_left hdiam hrnonneg).trans ?_
      rcases le_total (1 / (L : ℝ)) ((1 / 2 : ℝ) * r ^ n) with hle | hle
      · rw [max_eq_right hle]
        have hrpow : r * ((1 / 2 : ℝ) * r ^ n) = (1 / 2 : ℝ) * r ^ (n + 1) := by
          rw [pow_succ']; ring
        rw [hrpow]; exact le_max_right _ _
      · rw [max_eq_left hle]
        exact le_trans (mul_le_of_le_one_left (by positivity) hrle) (le_max_left _ _)
    rcases (by omega : (w 0).1 = 0 ∨ (w 0).1 = 1) with h0 | h0
    · have hw0 : w 0 = 0 := Fin.ext h0
      rw [hw0, Matrix.cons_val_zero]
      refine ⟨Or.inl ?_, (diam_approxMapF_image_le hL hsub).trans hstep⟩
      exact (Set.image_mono (Set.subset_univ J)).trans
        (by rw [Set.image_univ]; exact (range_approxMapF hL).subset)
    · have hw0 : w 0 = 1 := Fin.ext h0
      rw [hw0, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine ⟨Or.inr ?_, (diam_approxMapG_image_le hL hsub).trans hstep⟩
      exact (Set.image_mono (Set.subset_univ J)).trans
        (by rw [Set.image_univ]; exact (range_approxMapG hL).subset)

/-- Level-$n$ cylinder diameter estimate (Eq. (2.2)): for $L \ge 3$ and $n \ge 1$,
every $n$-fold composition of $f_L$ and $g_L$ has image diameter at most
$\max(1/L, \tfrac{1}{2}((L-2)/(L-1))^{n-1})$. -/
theorem diam_evalUnaryWord_approxMaps_le {L : ℕ} (hL : 3 ≤ L) {n : ℕ} (hn : 1 ≤ n)
    (w : Fin n → Fin 2) :
    Metric.diam (Dynamics.evalUnaryWord ![approxMapF L, approxMapG L] w '' Set.univ) ≤
      max (1 / (L : ℝ)) ((1 / 2 : ℝ) * (((L : ℝ) - 2) / ((L : ℝ) - 1)) ^ (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa using (evalUnaryWord_approxMaps_bound hL m w).2

/-- **Proposition 2.1**: For every $\varepsilon > 0$ there exist
continuous self-maps $f, g : \mathbb{T} \to \mathbb{T}$ with $g = f + \tfrac{1}{2} \pmod{1}$,
$f(\mathbb{T}) \cup g(\mathbb{T}) = \mathbb{T}$, and an integer $N \ge 1$ such that every
word $w$ of length $N$ in $\{f, g\}$ satisfies
$\mathrm{diam}_{d_{\mathbb{T}}}(w(\mathbb{T})) < \varepsilon$. -/
theorem prop_two_map_approx :
    ∀ ε : ℝ, 0 < ε → ∃ (f g : UnitAddCircle → UnitAddCircle) (N : ℕ),
      Continuous f ∧ Continuous g ∧ (∀ u, g u = f u + ((1 / 2 : ℝ) : UnitAddCircle)) ∧
      Set.range f ∪ Set.range g = Set.univ ∧ 1 ≤ N ∧
      ∀ w : Fin N → Fin 2, Metric.diam (Dynamics.evalUnaryWord ![f, g] w '' Set.univ) < ε := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  let L : ℕ := max 3 K
  have hL : 3 ≤ L := le_max_left 3 K
  obtain ⟨hL3, hLpos, hL1, hL2⟩ := natCast_ge_three_bounds hL
  have hKL : (K : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_max_right 3 K
  have hinvL : 1 / (L : ℝ) < ε := by
    rw [div_lt_iff₀ hLpos]
    have h1 : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
    nlinarith
  set r := ((L : ℝ) - 2) / ((L : ℝ) - 1)
  have hrnonneg : 0 ≤ r := by positivity
  have hrlt : r < 1 := (div_lt_one hL1).mpr (by linarith)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hrlt
  refine ⟨approxMapF L, approxMapG L, m + 1, continuous_approxMapF hL, continuous_approxMapG hL,
    fun u ↦ rfl, range_approxMapF_union_range_approxMapG hL, by omega, fun w ↦ ?_⟩
  refine (diam_evalUnaryWord_approxMaps_le hL (by omega) w).trans_lt ?_
  simp only [Nat.add_sub_cancel]
  refine max_lt hinvL ?_
  have hrpow : 0 ≤ r ^ m := pow_nonneg hrnonneg m
  nlinarith

end ScaleContraction

section InvariantSubarc

/-- The $g_L$-invariant closed arc $E_L = [\tfrac{1}{2}, \tfrac{1}{2} + \tfrac{1}{L}] \pmod{1}$
from Remark 2.2. -/
@[expose, nolint defsWithUnderscore]
def invariantSubarc (L : ℕ) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' Set.Icc (1 / 2 : ℝ) (1 / 2 + 1 / (L : ℝ))

/-- Definitional equation for `invariantSubarc`. -/
theorem invariantSubarc_def (L : ℕ) :
    invariantSubarc L =
      ((↑) : ℝ → UnitAddCircle) '' Set.Icc (1 / 2 : ℝ) (1 / 2 + 1 / (L : ℝ)) := rfl

/-- For every $L \ge 3$, $g_L(E_L) = E_L$ (Remark 2.2). -/
theorem approxMapG_image_invariantSubarc {L : ℕ} (hL : 3 ≤ L) :
    approxMapG L '' invariantSubarc L = invariantSubarc L := by
  obtain ⟨hL3, hLpos, hL1, hL2⟩ := natCast_ge_three_bounds hL
  set δ := 1 / (2 * (L : ℝ))
  have hδpos : 0 < δ := by positivity
  have hinvL : 1 / (L : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hLpos (by norm_num)]; linarith
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [approxMapG_apply, approxMapF_coe_of_mem_Icc hL hxIcc, ← AddCircle.coe_add]
    refine ⟨piecewiseReal L x + 1 / 2, ?_, rfl⟩
    by_cases h1 : x ≤ 1 / 2 + δ
    · rw [piecewiseReal_branch3 hL hx.1 h1]
      have h2δ : 2 * δ = 1 / (L : ℝ) := by dsimp [δ]; field_simp
      exact ⟨by nlinarith, by nlinarith [hx.1]⟩
    · push Not at h1
      rw [piecewiseReal_branch4 hL h1.le]
      set r := ((L : ℝ) - 2) / ((L : ℝ) - 1)
      have hrpos : 0 ≤ r := by positivity
      have hrlt : r ≤ 1 := (div_le_one hL1).mpr (by linarith)
      have hdiff : x - 1 / 2 - δ ≤ 1 / (L : ℝ) := by linarith [hx.2]
      exact ⟨by nlinarith, by nlinarith⟩
  · rintro _ ⟨y, hy, rfl⟩
    let x : ℝ := 1 / 2 + (1 / 2 + 1 / (L : ℝ) - y) / 2
    have hx1 : 1 / 2 ≤ x := by dsimp [x]; linarith [hy.2]
    have hx2 : x ≤ 1 / 2 + δ := by
      dsimp [x, δ]
      have : 1 / (L : ℝ) = 2 * (1 / (2 * (L : ℝ))) := by field_simp
      linarith [hy.1]
    have hxE : x ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + 1 / (L : ℝ)) := by
      refine ⟨hx1, ?_⟩
      have : δ ≤ 1 / (L : ℝ) := by
        dsimp [δ]; rw [div_le_div_iff₀ (by positivity) hLpos]; linarith
      linarith
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hxE.1], by linarith [hxE.2]⟩
    refine ⟨(x : UnitAddCircle), ⟨x, hxE, rfl⟩, ?_⟩
    rw [approxMapG_apply, approxMapF_coe_of_mem_Icc hL hxIcc, ← AddCircle.coe_add,
      piecewiseReal_branch3 hL hx1 hx2]
    congr 1; dsimp [x]; ring

private lemma invariantSubarc_subset_iterate_approxMapG {L : ℕ} (hL : 3 ≤ L) :
    ∀ n : ℕ, invariantSubarc L ⊆
      Dynamics.evalUnaryWord ![approxMapF L, approxMapG L] (fun _ : Fin (n + 1) ↦ (1 : Fin 2)) ''
        Set.univ
  | 0 => by
    have himg : Dynamics.evalUnaryWord ![approxMapF L, approxMapG L]
        (fun _ : Fin 1 ↦ (1 : Fin 2)) '' Set.univ = Set.range (approxMapG L) := by
      ext z; simp [Dynamics.evalUnaryWord_succ, Dynamics.evalUnaryWord_zero]
    rw [himg, range_approxMapG hL, invariantSubarc_def]
    have hL3 := natCast_ge_three hL
    have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
    refine Set.image_mono (Set.Icc_subset_Icc_right ?_)
    have : 1 / (L : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
    linarith
  | n + 1 => by
    have ih := invariantSubarc_subset_iterate_approxMapG hL n
    have htail : Fin.tail (fun _ : Fin (n + 2) ↦ (1 : Fin 2)) =
        fun _ : Fin (n + 1) ↦ (1 : Fin 2) := rfl
    have himg : Dynamics.evalUnaryWord ![approxMapF L, approxMapG L]
        (fun _ : Fin (n + 2) ↦ (1 : Fin 2)) '' Set.univ =
        approxMapG L '' (Dynamics.evalUnaryWord ![approxMapF L, approxMapG L]
          (fun _ : Fin (n + 1) ↦ (1 : Fin 2)) '' Set.univ) := by
      ext z
      simp only [Set.mem_image, Set.mem_univ, true_and, Dynamics.evalUnaryWord_succ,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, htail]
      exact ⟨by rintro ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, rfl⟩,
        by rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩⟩
    rw [himg, ← approxMapG_image_invariantSubarc hL]
    exact Set.image_mono ih

/-- **Remark 2.2**: For any fixed $L \ge 3$, the pair $\{f_L, g_L\}$ is
not topologically contractive because $g_L(E_L) = E_L$ keeps diameter at least $1/L$ at every
level. -/
theorem not_contractive_approxMaps {L : ℕ} (hL : 3 ≤ L) :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 1 ≤ n ∧
      ∀ w : Fin n → Fin 2,
        Metric.diam (Dynamics.evalUnaryWord ![approxMapF L, approxMapG L] w '' Set.univ) < ε := by
  have hL3 := natCast_ge_three hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  intro hcontr
  obtain ⟨n, hn, hw⟩ := hcontr (1 / (L : ℝ)) (by positivity)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hsub := invariantSubarc_subset_iterate_approxMapG hL m
  have hB : Bornology.IsBounded (Dynamics.evalUnaryWord ![approxMapF L, approxMapG L]
      (fun _ : Fin (m + 1) ↦ (1 : Fin 2)) '' Set.univ) :=
    isCompact_univ.isBounded.subset (Set.subset_univ _)
  have hinvL_pos : (0 : ℝ) < 1 / (L : ℝ) := by positivity
  have hdiamE : Metric.diam (invariantSubarc L) = 1 / (L : ℝ) := by
    rw [invariantSubarc_def, diam_coe_Icc_unitAddCircle (by linarith) ?_]
    · ring
    · have : 1 / (L : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
      linarith
  have hle : 1 / (L : ℝ) ≤ Metric.diam (Dynamics.evalUnaryWord ![approxMapF L, approxMapG L]
      (fun _ : Fin (m + 1) ↦ (1 : Fin 2)) '' Set.univ) :=
    hdiamE ▸ Metric.diam_mono hsub hB
  linarith [hw (fun _ : Fin (m + 1) ↦ (1 : Fin 2))]

end InvariantSubarc

section ThreeMapWitness

/-- Explicit three-map witnessing system $h_i(u) = \tfrac{2}{3}\|u\| + \tfrac{i}{3} \pmod{1}$
($i \in \{0, 1, 2\}$) on `UnitAddCircle`. -/
@[expose, nolint defsWithUnderscore]
def circleWitnessMaps (i : Fin 3) (u : UnitAddCircle) : UnitAddCircle :=
  (((2 / 3 : ℝ) * ‖u‖ : ℝ) : UnitAddCircle) + ((((i : ℕ) : ℝ) / 3 : ℝ) : UnitAddCircle)

/-- Definitional equation for `circleWitnessMaps`. -/
theorem circleWitnessMaps_def (i : Fin 3) :
    circleWitnessMaps i =
      fun u : UnitAddCircle ↦
        (((2 / 3 : ℝ) * ‖u‖ : ℝ) : UnitAddCircle) +
          ((((i : ℕ) : ℝ) / 3 : ℝ) : UnitAddCircle) := rfl

/-- Pointwise formula for `circleWitnessMaps`. -/
@[simp] theorem circleWitnessMaps_apply (i : Fin 3) (u : UnitAddCircle) :
    circleWitnessMaps i u =
      (((2 / 3 : ℝ) * ‖u‖ : ℝ) : UnitAddCircle) +
        ((((i : ℕ) : ℝ) / 3 : ℝ) : UnitAddCircle) := rfl

/-- Each map in `circleWitnessMaps` is $(2/3)$-Lipschitz on `UnitAddCircle`. -/
theorem lipschitzWith_circleWitnessMaps (i : Fin 3) :
    LipschitzWith (2 / 3) (circleWitnessMaps i) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [circleWitnessMaps_apply, circleWitnessMaps_apply, dist_eq_norm, add_sub_add_right_eq_sub,
    ← AddCircle.coe_sub]
  have hsub : (2 / 3 : ℝ) * ‖u‖ - (2 / 3 : ℝ) * ‖v‖ = (2 / 3 : ℝ) * (‖u‖ - ‖v‖) := by ring
  have hnorm_le : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ ≤ |t| := fun t ↦ by
    have h := dist_coe_unitAddCircle_le t 0
    rwa [AddCircle.coe_zero, dist_zero_right, sub_zero] at h
  rw [hsub]
  refine (hnorm_le _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
  have hcoe : ((2 / 3 : ℝ≥0) : ℝ) = 2 / 3 := by norm_num
  rw [hcoe, dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) (by norm_num)

/-- The ranges of the three maps in `circleWitnessMaps` cover `UnitAddCircle`. -/
theorem iUnion_range_circleWitnessMaps :
    (⋃ i : Fin 3, Set.range (circleWitnessMaps i)) = Set.univ := by
  refine Set.eq_univ_of_forall fun z ↦ ?_
  let x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
  have hx : x ∈ Set.Ico 0 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 z).2
  have hxz : (x : UnitAddCircle) = z := AddCircle.coe_equivIco
  have hnorm_eq : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ‖(t : UnitAddCircle)‖ = t := by
    intro t ht
    rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
      (by rw [abs_of_nonneg ht.1]; simpa using ht.2), abs_of_nonneg ht.1]
  rw [Set.mem_iUnion]
  by_cases h1 : x ≤ 1 / 3
  · refine ⟨0, ⟨((3 / 2 : ℝ) * x : UnitAddCircle), ?_⟩⟩
    rw [circleWitnessMaps_apply, hnorm_eq _ ⟨by linarith [hx.1], by linarith⟩, Fin.val_zero,
      Nat.cast_zero, zero_div, AddCircle.coe_zero, add_zero, ← hxz]
    congr 1; ring
  · push Not at h1
    by_cases h2 : x ≤ 2 / 3
    · refine ⟨1, ⟨((3 / 2 : ℝ) * (x - 1 / 3) : UnitAddCircle), ?_⟩⟩
      rw [circleWitnessMaps_apply, hnorm_eq _ ⟨by linarith, by linarith⟩, Fin.val_one,
        Nat.cast_one, ← AddCircle.coe_add, ← hxz]
      congr 1; ring
    · push Not at h2
      refine ⟨2, ⟨((3 / 2 : ℝ) * (x - 2 / 3) : UnitAddCircle), ?_⟩⟩
      have h2val : (((2 : Fin 3) : ℕ) : ℝ) = 2 := rfl
      rw [circleWitnessMaps_apply, hnorm_eq _ ⟨by linarith, by linarith [hx.2]⟩, h2val,
        ← AddCircle.coe_add, ← hxz]
      congr 1; ring

/-- For every $\varepsilon > 0$ there exists $N \ge 1$ such that every $N$-fold composition of
`circleWitnessMaps` has image diameter less than $\varepsilon$. -/
theorem exists_word_diam_lt_circleWitnessMaps :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧
      ∀ w : Fin N → Fin 3,
        Metric.diam (Dynamics.evalUnaryWord circleWitnessMaps w '' Set.univ) < ε := by
  have hlip_word : ∀ (n : ℕ) (w : Fin n → Fin 3),
      LipschitzWith ((2 / 3 : ℝ≥0) ^ n) (Dynamics.evalUnaryWord circleWitnessMaps w) := by
    intro n
    induction n with
    | zero =>
      intro w
      rw [Dynamics.evalUnaryWord_zero_def]
      exact LipschitzWith.id
    | succ n ih =>
      intro w
      have heq : Dynamics.evalUnaryWord circleWitnessMaps w =
          circleWitnessMaps (w 0) ∘ Dynamics.evalUnaryWord circleWitnessMaps (Fin.tail w) := by
        ext u; simp [Dynamics.evalUnaryWord_succ]
      rw [heq, pow_succ']
      exact (lipschitzWith_circleWitnessMaps (w 0)).comp (ih (Fin.tail w))
  intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 / 3 : ℝ) < 1)
  refine ⟨m + 1, by omega, fun w ↦ ?_⟩
  refine ((hlip_word (m + 1) w).diam_image_le Set.univ isCompact_univ.isBounded).trans_lt ?_
  rw [diam_unitAddCircle_univ]
  have hcoe : (((2 / 3 : ℝ≥0) ^ (m + 1) : ℝ≥0) : ℝ) = (2 / 3 : ℝ) ^ (m + 1) := by norm_num
  rw [hcoe, pow_succ']
  have hpow : 0 ≤ (2 / 3 : ℝ) ^ m := pow_nonneg (by norm_num) m
  nlinarith

end ThreeMapWitness

end

end Papers.arxiv_2609_21611
