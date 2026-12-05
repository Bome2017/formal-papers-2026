module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinghua Deng, Jianfeng Hou, "Fixed-density
   profiles for the semi-induced 4-vertex star", arXiv:2606.23351,
   https://arxiv.org/abs/2606.23351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.ImplicitFunction2D
public import PaperLib.Combinatorics.SimpleGraph.ThresholdDomination
public import Papers.arxiv_2606_23351.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.Compact

/-!
# Section 2 Preliminaries and Finite Staircase Approximations

Formalization of Section 2 of `arXiv:2606.23351` (*Fixed-density profiles for
the semi-induced 4-vertex star* by Jinghua Deng and Jianfeng Hou) under standard Lean axioms,
together with attainment, endpoint, and continuity properties of the upper split profile $s(\beta)$
and lower profile $M(\beta)$, the single-edge transfer identity, threshold twin-class
decompositions, and explicit $O(1/n)$ staircase approximations for finite threshold graphs.

## Main declarations

* `Papers.arxiv_2606_23351.isCompact_splitFeasibleSet`,
  `exists_mem_splitFeasibleSet_eq_splitProfile`, `le_splitProfile_of_mem`,
  `splitProfile_le_of_forall`, `quasiCliqueProfile_le_splitProfile`, `splitProfile_zero`:
  compactness, attainment, and basic bounds for `splitProfile`.
* `Papers.arxiv_2606_23351.fact_ift`: planar $C^1$ implicit function theorem at $(0, 0)$.
* `Papers.arxiv_2606_23351.zBeta`, `hBeta_bounds_of_mem_jBeta`, `continuousOn_cBeta`,
  `exists_mem_jBeta_eq_mBeta`, `isLeast_cBeta_jBeta`, `fact_qs_endpoint`,
  `mBeta_le_quasiStarProfile`, `quasiStarProfile_le_sq_div_four`, `fact_qc_endpoint`,
  `mBeta_le_quasiCliqueProfile`, `continuousOn_mBeta`: endpoint evaluations, square bound,
  attainment, and continuity of $M(\beta)$ on $[0, 1]$.
* `Papers.arxiv_2606_23351.swapEdge`, `card_edgeFinset_swapEdge`, `s21Count_swapEdge_sub`,
  `degreeSqSum_swapEdge_sub`, `lemma_transfer`: single-edge transfer operation $G - uw + vw$ and
  exact difference formulas for $N(S_{2,1}, G)$ and $\|G\|_2$.
* `Papers.arxiv_2606_23351.threshold_equal_degree_twins`, `threshold_lt_degree_ssubset`,
  `threshold_classes_decomposition`, `thresholdEndpoint`,
  `isStrictStaircase_thresholdEndpoint`, `isWeakStaircase_thresholdEndpoint`,
  `abs_two_edges_div_sq_sub_staircaseBeta_le`, `abs_s21Density_sub_staircaseF_le`:
  threshold twin-class structure and finite $O(1/n)$ staircase approximations.

## Source correspondence

* `main.tex`:
  * Section 2:
    * Fact 2.1: `fact_ift`.
    * Fact 2.2 (`\label{fact:qs-endpoint}`, `\eqref{eq:M-le-cc}`): `zBeta`, `fact_qs_endpoint`,
      `mBeta_le_quasiStarProfile`.
    * Fact 2.3: `quasiStarProfile_le_sq_div_four`.
    * Fact 2.4: `fact_qc_endpoint`, `mBeta_le_quasiCliqueProfile`.
    * Lemma 2.5: `swapEdge`, `s21Count_swapEdge_sub`,
      `degreeSqSum_swapEdge_sub`, `lemma_transfer`.
    * Observation 2.7: `threshold_equal_degree_twins`,
      `threshold_lt_degree_ssubset`.
    * Lemma 2.8 (`\label{prop:threshold-classes}`, `\eqref{eq:threshold-degree}`):
      `threshold_classes_decomposition`.
    * Equations `\eqref{eq:threshold-beta-asymp}`, `\eqref{eq:threshold-F-asymp}`, and Section 4.3
      `\eqref{eq:finite-beta}`, `\eqref{eq:finite-F}`: `thresholdEndpoint`,
      `isStrictStaircase_thresholdEndpoint`, `isWeakStaircase_thresholdEndpoint`,
      `abs_two_edges_div_sq_sub_staircaseBeta_le`, `abs_s21Density_sub_staircaseF_le`.
  * Section 4 (`main.tex` lines 1743, 2139): `continuousOn_mBeta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23351

open Filter Topology

/-! ### 1. Split-Profile Compactness, Attainment, and Basic Bounds -/

/-- The quasi-clique parameter pair $(0, \sqrt{\beta})$ lies in `splitFeasibleSet β` for every
$\beta \in [0, 1]$. -/
theorem zero_sqrt_mem_splitFeasibleSet {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    ((0 : ℝ), √β) ∈ splitFeasibleSet β := by
  rw [mem_splitFeasibleSet_iff]
  have hs0 : 0 ≤ √β := Real.sqrt_nonneg β
  have hs1 : √β ≤ 1 := by
    nlinarith [Real.sq_sqrt hβ.1, hβ.2]
  exact ⟨le_rfl, hs0, by linarith, by simp [Real.sq_sqrt hβ.1]⟩

/-- `splitFeasibleSet β` is nonempty for every $\beta \in [0, 1]$. -/
theorem splitFeasibleSet_nonempty {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    (splitFeasibleSet β).Nonempty :=
  ⟨(0, √β), zero_sqrt_mem_splitFeasibleSet hβ⟩

private lemma splitFeasibleSet_subset_unit_square (β : ℝ) :
    splitFeasibleSet β ⊆ Set.Icc 0 1 ×ˢ Set.Icc 0 1 := by
  intro p hp
  rw [mem_splitFeasibleSet_iff] at hp
  exact ⟨⟨hp.1, by linarith⟩, ⟨hp.2.1, by linarith⟩⟩

/-- `splitFeasibleSet β` is a compact subset of $\mathbb{R} \times \mathbb{R}$ for every
$\beta \in \mathbb{R}$. -/
theorem isCompact_splitFeasibleSet (β : ℝ) : IsCompact (splitFeasibleSet β) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc) ?_
    (splitFeasibleSet_subset_unit_square β)
  rw [splitFeasibleSet_def]
  have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
  have h3 : IsClosed {p : ℝ × ℝ | p.1 + p.2 ≤ 1} :=
    isClosed_le (continuous_fst.add continuous_snd) continuous_const
  have h4 : IsClosed {p : ℝ × ℝ | 2 * p.1 * p.2 + p.2 ^ 2 = β} :=
    isClosed_eq (((continuous_const.mul continuous_fst).mul continuous_snd).add
      (continuous_snd.pow 2)) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

private lemma continuous_splitObj_uncurry :
    Continuous (fun p : ℝ × ℝ ↦ splitObj p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ splitObj p.1 p.2) =
      fun p : ℝ × ℝ ↦ p.1 * p.2 ^ 2 * (1 - p.2) + p.2 * (p.1 + p.2) ^ 2 * (1 - p.1 - p.2) := by
    funext p
    exact splitObj_apply p.1 p.2
  rw [heq]
  fun_prop

private lemma bddAbove_image_splitObj (β : ℝ) :
    BddAbove ((fun p : ℝ × ℝ ↦ splitObj p.1 p.2) '' splitFeasibleSet β) :=
  ((isCompact_splitFeasibleSet β).image continuous_splitObj_uncurry).bddAbove

/-- For every $\beta \in [0, 1]$, the supremum `splitProfile β` is attained at some feasible point
$p \in \mathrm{splitFeasibleSet}(\beta)$. -/
theorem exists_mem_splitFeasibleSet_eq_splitProfile {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    ∃ p ∈ splitFeasibleSet β, splitObj p.1 p.2 = splitProfile β := by
  rw [splitProfile_def]
  exact ((isCompact_splitFeasibleSet β).image continuous_splitObj_uncurry).sSup_mem
    ((splitFeasibleSet_nonempty hβ).image _)

/-- Any feasible pair $p \in \mathrm{splitFeasibleSet}(\beta)$ gives a lower bound on
`splitProfile β`. -/
theorem le_splitProfile_of_mem {β : ℝ} {p : ℝ × ℝ} (hp : p ∈ splitFeasibleSet β) :
    splitObj p.1 p.2 ≤ splitProfile β := by
  rw [splitProfile_def]
  exact le_csSup (bddAbove_image_splitObj β) ⟨p, hp, rfl⟩

/-- Upper bound criterion for `splitProfile β` on $\beta \in [0, 1]$. -/
theorem splitProfile_le_of_forall {β c : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hc : ∀ p ∈ splitFeasibleSet β, splitObj p.1 p.2 ≤ c) :
    splitProfile β ≤ c := by
  obtain ⟨p, hp, hpeq⟩ := exists_mem_splitFeasibleSet_eq_splitProfile hβ
  exact hpeq ▸ hc p hp

/-- The quasi-clique profile $c(\beta)$ is bounded above by the split profile $s(\beta)$ for every
$\beta \in [0, 1]$. -/
theorem quasiCliqueProfile_le_splitProfile {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    quasiCliqueProfile β ≤ splitProfile β := by
  have hval : splitObj 0 (√β) = quasiCliqueProfile β := by
    rw [splitObj_apply, quasiCliqueProfile_apply]
    ring
  exact hval ▸ le_splitProfile_of_mem (zero_sqrt_mem_splitFeasibleSet hβ)

/-- At $\beta = 0$, the split profile vanishes: $s(0) = 0$. -/
theorem splitProfile_zero : splitProfile 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  refine le_antisymm (splitProfile_le_of_forall h0 fun p hp ↦ ?_) ?_
  · rw [mem_splitFeasibleSet_iff] at hp
    obtain ⟨hx0, hy0, _, hsum⟩ := hp
    have hy_eq : p.2 = 0 := by nlinarith [sq_nonneg p.2, mul_nonneg hx0 hy0]
    rw [splitObj_apply, hy_eq]
    norm_num
  · have hqc : quasiCliqueProfile 0 = 0 := by simp [quasiCliqueProfile_apply]
    exact hqc.symm.le.trans (quasiCliqueProfile_le_splitProfile h0)

/-! ### 2. Fact 2.1: Planar $C^1$ Implicit Function Theorem at $(0, 0)$ -/

/-- Planar $C^1$ implicit function theorem at the origin $(0, 0)$. -/
theorem fact_ift
    {U : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (h0 : (0, 0) ∈ U)
    (hF : ContDiffOn ℝ 1 F U)
    (hF0 : F (0, 0) = 0)
    (hFy : deriv (fun y ↦ F (0, y)) 0 ≠ 0) :
    ∃ (ε δ : ℝ) (η : ℝ → ℝ),
      0 < ε ∧ 0 < δ ∧
      Set.Ioo (-ε) ε ×ˢ Set.Ioo (-δ) δ ⊆ U ∧
      ContDiffOn ℝ 1 η (Set.Ioo (-ε) ε) ∧
      η 0 = 0 ∧
      (∀ x ∈ Set.Ioo (-ε) ε, η x ∈ Set.Ioo (-δ) δ ∧ F (x, η x) = 0) ∧
      (∀ x ∈ Set.Ioo (-ε) ε, ∀ y ∈ Set.Ioo (-δ) δ, F (x, y) = 0 → y = η x) ∧
      (∀ x ∈ Set.Ioo (-ε) ε,
        deriv (fun y ↦ F (x, y)) (η x) ≠ 0 ∧
        deriv η x =
          - deriv (fun t ↦ F (t, η x)) x / deriv (fun y ↦ F (x, y)) (η x)) :=
  ContDiff.exists_implicitFunction_r2 hU h0 hF hF0 hFy

/-! ### 3. Facts 2.2–2.4 and Attainment / Continuity of $M(\beta)$ -/

/-- Left endpoint $z_\beta = 1 - \sqrt{1 - \beta}$ of $J_\beta$. -/
noncomputable def zBeta (β : ℝ) : ℝ :=
  1 - √(1 - β)

theorem zBeta_def : zBeta = fun β : ℝ ↦ 1 - √(1 - β) := by rfl

@[simp, grind =]
theorem zBeta_apply (β : ℝ) : zBeta β = 1 - √(1 - β) := by rfl

private lemma zBeta_le_sqrt {β : ℝ} (hβ : β ∈ Set.Icc 0 1) : zBeta β ≤ √β := by
  rw [zBeta_apply]
  have hs0 : 0 ≤ √β := Real.sqrt_nonneg β
  have hsq : (√β) ^ 2 = β := Real.sq_sqrt hβ.1
  have hs1 : √β ≤ 1 := by nlinarith [hβ.2]
  have hle : (1 - √β) ^ 2 ≤ 1 - β := by nlinarith
  have hsqrt : 1 - √β ≤ √(1 - β) := Real.le_sqrt_of_sq_le hle
  linarith

/-- For every $\beta \in [0, 1]$, the interval $J_\beta = [1 - \sqrt{1 - \beta}, \sqrt{\beta}]$ is
nonempty. -/
theorem jBeta_nonempty {β : ℝ} (hβ : β ∈ Set.Icc 0 1) : (jBeta β).Nonempty := by
  rw [jBeta_def, Set.nonempty_Icc]
  exact zBeta_le_sqrt hβ

/-- The interval $J_\beta$ is compact for every $\beta \in \mathbb{R}$. -/
theorem isCompact_jBeta (β : ℝ) : IsCompact (jBeta β) := by
  rw [jBeta_def]
  exact isCompact_Icc

private lemma jBeta_one : jBeta 1 = {1} := by
  rw [jBeta_def]
  simp

/-- Feasibility bounds and quadratic constraint for $h_\beta(z)$ when $0 \le \beta < 1$ and
$z \in J_\beta$. -/
theorem hBeta_bounds_of_mem_jBeta {β z : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hz : z ∈ jBeta β) :
    0 ≤ hBeta β z ∧ hBeta β z ≤ z ∧ z < 1 ∧ 2 * hBeta β z * (1 - z) + z ^ 2 = β := by
  rw [mem_jBeta_iff] at hz
  obtain ⟨hz_lo, hz_hi⟩ := hz
  have hsq_b : (√β) ^ 2 = β := Real.sq_sqrt hβ0
  have hsq_1b : (√(1 - β)) ^ 2 = 1 - β := Real.sq_sqrt (by linarith)
  have hs_lt1 : √β < 1 := by
    by_contra! hge
    nlinarith
  have hz_lt1 : z < 1 := lt_of_le_of_lt hz_hi hs_lt1
  have hz_ne1 : z ≠ 1 := hz_lt1.ne
  have hs1b_le1 : √(1 - β) ≤ 1 := by
    nlinarith [Real.sqrt_nonneg (1 - β)]
  have hz_nonneg : 0 ≤ z := by linarith
  have hz_sq_le : z ^ 2 ≤ β := by nlinarith
  have h1z_sq_le : (1 - z) ^ 2 ≤ 1 - β := by
    have h1z_le : 1 - z ≤ √(1 - β) := by linarith
    have h1z_nn : 0 ≤ 1 - z := by linarith
    nlinarith
  rw [hBeta_of_ne_one hz_ne1]
  have hden_pos : 0 < 2 * (1 - z) := by linarith
  have hden_ne : 1 - z ≠ 0 := by linarith
  refine ⟨div_nonneg (by linarith) hden_pos.le, ?_, hz_lt1, ?_⟩
  · rw [div_le_iff₀ hden_pos]
    nlinarith
  · field_simp
    ring

/-- For every $\beta \in [0, 1]$, the three-class objective $C_\beta$ is continuous on $J_\beta$. -/
theorem continuousOn_cBeta {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    ContinuousOn (cBeta β) (jBeta β) := by
  rcases eq_or_lt_of_le hβ.2 with rfl | hβ1
  · rw [jBeta_one]
    exact continuousOn_singleton _ _
  · let hFun : ℝ → ℝ := fun z ↦ (β - z ^ 2) / (2 * (1 - z))
    let gFun : ℝ → ℝ := fun z ↦
      (z - hFun z) * z ^ 2 * (1 - z) + (1 - z) * hFun z ^ 2 * (1 - hFun z)
    have hne : ∀ z ∈ jBeta β, 2 * (1 - z) ≠ 0 := by
      intro z hz
      have hz_lt1 := (hBeta_bounds_of_mem_jBeta hβ.1 hβ1 hz).2.2.1
      linarith
    have hh_cont : ContinuousOn hFun (jBeta β) :=
      (continuousOn_const.sub (continuousOn_id.pow 2)).div
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)) hne
    have hg_cont : ContinuousOn gFun (jBeta β) :=
      (((continuousOn_id.sub hh_cont).mul (continuousOn_id.pow 2)).mul
        (continuousOn_const.sub continuousOn_id)).add
        (((continuousOn_const.sub continuousOn_id).mul (hh_cont.pow 2)).mul
          (continuousOn_const.sub hh_cont))
    refine hg_cont.congr fun z hz ↦ ?_
    have hz_ne1 : z ≠ 1 := (hBeta_bounds_of_mem_jBeta hβ.1 hβ1 hz).2.2.1.ne
    rw [cBeta_of_ne_one hz_ne1, hBeta_of_ne_one hz_ne1]

/-- For every $\beta \in [0, 1]$, `mBeta β` is the least element of $C_\beta(J_\beta)$. -/
theorem isLeast_cBeta_jBeta {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    IsLeast (cBeta β '' jBeta β) (mBeta β) := by
  rw [mBeta_def]
  exact ((isCompact_jBeta β).image_of_continuousOn (continuousOn_cBeta hβ)).isLeast_sInf
    ((jBeta_nonempty hβ).image _)

/-- For every $\beta \in [0, 1]$, there exists $z \in J_\beta$ attaining $C_\beta(z) = M(\beta)$. -/
theorem exists_mem_jBeta_eq_mBeta {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    ∃ z ∈ jBeta β, cBeta β z = mBeta β :=
  (isLeast_cBeta_jBeta hβ).1

/-- Pointwise upper bound $M(\beta) \le C_\beta(z)$ for $z \in J_\beta$ and $\beta \in [0, 1]$. -/
theorem mBeta_le_of_mem_jBeta {β z : ℝ} (hβ : β ∈ Set.Icc 0 1) (hz : z ∈ jBeta β) :
    mBeta β ≤ cBeta β z :=
  (isLeast_cBeta_jBeta hβ).2 ⟨z, hz, rfl⟩

/-- Greatest-lower-bound criterion for $M(\beta)$ on $\beta \in [0, 1]$. -/
theorem le_mBeta_of_forall {β c : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hc : ∀ z ∈ jBeta β, c ≤ cBeta β z) :
    c ≤ mBeta β := by
  obtain ⟨z, hz, hzeq⟩ := exists_mem_jBeta_eq_mBeta hβ
  exact hzeq ▸ hc z hz

/-- Boundary value $M(1) = 0$. -/
theorem mBeta_one : mBeta 1 = 0 := by
  rw [mBeta_def, jBeta_one, Set.image_singleton, cBeta_one, csInf_singleton]

/-- Nonnegativity $0 \le M(\beta)$ for $\beta \in [0, 1]$. -/
theorem mBeta_nonneg {β : ℝ} (hβ : β ∈ Set.Icc 0 1) : 0 ≤ mBeta β := by
  rcases eq_or_lt_of_le hβ.2 with rfl | hβ1
  · simp [mBeta_one]
  · refine le_mBeta_of_forall hβ fun z hz ↦ ?_
    obtain ⟨hh0, hhz, hz1, _⟩ := hBeta_bounds_of_mem_jBeta hβ.1 hβ1 hz
    rw [cBeta_of_ne_one hz1.ne]
    have hzh : 0 ≤ z - hBeta β z := by linarith
    have h1z : 0 ≤ 1 - z := by linarith
    have h1h : 0 ≤ 1 - hBeta β z := by linarith
    positivity

/-- Left-endpoint evaluation at $z_\beta = 1 - \sqrt{1 - \beta}$ for $0 \le \beta < 1$: $z_\beta
\in J_\beta$, $h_\beta(z_\beta) = z_\beta$, and
$C_\beta(z_\beta) = \mathrm{cc}(\beta)$. -/
theorem fact_qs_endpoint {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    zBeta β ∈ jBeta β ∧
      hBeta β (zBeta β) = zBeta β ∧
      cBeta β (zBeta β) = quasiStarProfile β := by
  have hz_mem : zBeta β ∈ jBeta β := by
    rw [mem_jBeta_iff, zBeta_apply]
    exact ⟨le_rfl, by simpa only [zBeta_apply] using zBeta_le_sqrt ⟨hβ0, hβ1.le⟩⟩
  have hs_pos : 0 < √(1 - β) := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : (√(1 - β)) ^ 2 = 1 - β := Real.sq_sqrt (by linarith)
  have hz_ne1 : zBeta β ≠ 1 := by
    rw [zBeta_apply]
    linarith
  have h1z : 1 - zBeta β = √(1 - β) := by
    rw [zBeta_apply]
    ring
  have hbeta_eq : β = 2 * zBeta β - zBeta β ^ 2 := by
    have : (1 - zBeta β) ^ 2 = 1 - β := by rw [h1z, hs_sq]
    linarith [show (1 - zBeta β) ^ 2 = 1 - 2 * zBeta β + zBeta β ^ 2 by ring]
  have hh_eq : hBeta β (zBeta β) = zBeta β := by
    rw [hBeta_of_ne_one hz_ne1]
    have hden_ne : 1 - zBeta β ≠ 0 := by linarith [h1z, hs_pos]
    field_simp
    linarith
  refine ⟨hz_mem, hh_eq, ?_⟩
  rw [cBeta_of_ne_one hz_ne1, hh_eq, quasiStarProfile_apply]
  calc
    (zBeta β - zBeta β) * zBeta β ^ 2 * (1 - zBeta β) +
        (1 - zBeta β) * zBeta β ^ 2 * (1 - zBeta β)
      = (1 - zBeta β) ^ 2 * zBeta β ^ 2 := by ring
    _ = (√(1 - β)) ^ 2 * (1 - √(1 - β)) ^ 2 := by rw [h1z, zBeta_apply]
    _ = (1 - β) * (1 - √(1 - β)) ^ 2 := by rw [hs_sq]

/-- For every $\beta \in [0, 1]$, $M(\beta) \le \mathrm{cc}(\beta)$ (`\eqref{eq:M-le-cc}`). -/
theorem mBeta_le_quasiStarProfile {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    mBeta β ≤ quasiStarProfile β := by
  rcases eq_or_lt_of_le hβ.2 with rfl | hβ1
  · simp [mBeta_one, quasiStarProfile_apply]
  · obtain ⟨hz, _, hc⟩ := fact_qs_endpoint hβ.1 hβ1
    exact hc ▸ mBeta_le_of_mem_jBeta hβ hz

/-- Quadratic upper bound $\mathrm{cc}(\beta) \le \beta^2 / 4$ on $[0, 1]$. -/
theorem quasiStarProfile_le_sq_div_four {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    quasiStarProfile β ≤ β ^ 2 / 4 := by
  let s : ℝ := √(1 - β)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg (1 - β)
  have hs_sq : s ^ 2 = 1 - β := Real.sq_sqrt (by linarith [hβ.2])
  have hs1 : s ≤ 1 := by nlinarith [hβ.1]
  have h1s : 0 ≤ 1 - s := by linarith
  have hbeta : β = 1 - s ^ 2 := by linarith
  rw [quasiStarProfile_apply]
  change (1 - β) * (1 - s) ^ 2 ≤ β ^ 2 / 4
  rw [← hs_sq, hbeta]
  have hdiff : (1 - s ^ 2) ^ 2 / 4 - s ^ 2 * (1 - s) ^ 2 =
      (1 - s) ^ 3 * (1 + 3 * s) / 4 := by ring
  have hnn : 0 ≤ (1 - s) ^ 3 * (1 + 3 * s) / 4 := by positivity
  linarith

/-- Right-endpoint evaluation at $\sqrt{\beta}$ for $\beta \in [0, 1]$:
$\sqrt{\beta} \in J_\beta$, $C_\beta(\sqrt{\beta}) = c(\beta)$, and $M(\beta) \le c(\beta)$. -/
theorem fact_qc_endpoint {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    √β ∈ jBeta β ∧
      cBeta β (√β) = quasiCliqueProfile β ∧
      mBeta β ≤ quasiCliqueProfile β := by
  have hz_mem : √β ∈ jBeta β := by
    rw [mem_jBeta_iff]
    exact ⟨by simpa only [zBeta_apply] using zBeta_le_sqrt hβ, le_rfl⟩
  have hc_eq : cBeta β (√β) = quasiCliqueProfile β := by
    rcases eq_or_lt_of_le hβ.2 with rfl | hβ1
    · simp [quasiCliqueProfile_apply]
    · have hs_sq : (√β) ^ 2 = β := Real.sq_sqrt hβ.1
      have hs_lt1 : √β < 1 := by
        by_contra! hge
        nlinarith
      have hh0 : hBeta β (√β) = 0 := by
        rw [hBeta_of_ne_one hs_lt1.ne, hs_sq, sub_self, zero_div]
      rw [cBeta_of_ne_one hs_lt1.ne, hh0, quasiCliqueProfile_apply]
      ring
  exact ⟨hz_mem, hc_eq, hc_eq ▸ mBeta_le_of_mem_jBeta hβ hz_mem⟩

/-- For every $\beta \in [0, 1]$, $M(\beta) \le c(\beta)$. -/
theorem mBeta_le_quasiCliqueProfile {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    mBeta β ≤ quasiCliqueProfile β :=
  (fact_qc_endpoint hβ).2.2

/-- Boundary value $M(0) = 0$. -/
theorem mBeta_zero : mBeta 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hqc0 : quasiCliqueProfile 0 = 0 := by simp [quasiCliqueProfile_apply]
  exact le_antisymm ((mBeta_le_quasiCliqueProfile h0).trans hqc0.le) (mBeta_nonneg h0)

private lemma image_param_eq_jBeta {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    (fun t : ℝ ↦ (1 - t) * zBeta β + t * √β) '' Set.Icc 0 1 = jBeta β := by
  have hle : zBeta β ≤ √β := zBeta_le_sqrt hβ
  ext z
  simp only [Set.mem_image, Set.mem_Icc, mem_jBeta_iff]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [zBeta_apply] at hle ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hz_lo, hz_hi⟩
    rw [← zBeta_apply] at hz_lo
    rcases eq_or_lt_of_le hle with heq | hlt
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      linarith
    · refine ⟨(z - zBeta β) / (√β - zBeta β), ?_, ?_⟩
      · have hpos : 0 < √β - zBeta β := by linarith
        exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
      · have hne : √β - zBeta β ≠ 0 := by linarith
        field_simp
        ring

private lemma continuousOn_mBeta_Icc_of_lt_one {b : ℝ} (hb1 : b < 1) :
    ContinuousOn mBeta (Set.Icc 0 b) := by
  let zt : ℝ × ℝ → ℝ := fun p ↦ (1 - p.2) * zBeta p.1 + p.2 * √p.1
  let hFun : ℝ × ℝ → ℝ := fun p ↦ (p.1 - zt p ^ 2) / (2 * (1 - zt p))
  let F : ℝ × ℝ → ℝ := fun p ↦
    (zt p - hFun p) * zt p ^ 2 * (1 - zt p) + (1 - zt p) * hFun p ^ 2 * (1 - hFun p)
  let K : Set (ℝ × ℝ) := Set.Icc 0 b ×ˢ Set.Icc 0 1
  have hzt_mem : ∀ p ∈ K, zt p ∈ jBeta p.1 := by
    intro p ⟨hp1, hp2⟩
    have hp1' : p.1 ∈ Set.Icc 0 1 := ⟨hp1.1, hp1.2.trans hb1.le⟩
    rw [← image_param_eq_jBeta hp1']
    exact ⟨p.2, hp2, rfl⟩
  have hF_eq : ∀ p ∈ K, F p = cBeta p.1 (zt p) := by
    intro p hp
    have hz_lt1 : zt p < 1 :=
      (hBeta_bounds_of_mem_jBeta hp.1.1 (lt_of_le_of_lt hp.1.2 hb1) (hzt_mem p hp)).2.2.1
    rw [cBeta_of_ne_one hz_lt1.ne, hBeta_of_ne_one hz_lt1.ne]
  have hden_ne : ∀ p ∈ K, 2 * (1 - zt p) ≠ 0 := by
    intro p hp
    have hz_lt1 : zt p < 1 :=
      (hBeta_bounds_of_mem_jBeta hp.1.1 (lt_of_le_of_lt hp.1.2 hb1) (hzt_mem p hp)).2.2.1
    linarith
  have hzt_cont : Continuous zt := by
    have heq : zt = fun p : ℝ × ℝ ↦ (1 - p.2) * (1 - √(1 - p.1)) + p.2 * √p.1 := by
      funext p
      simp [zt, zBeta_apply]
    rw [heq]
    fun_prop
  have hh_cont : ContinuousOn hFun K :=
    (continuousOn_fst.sub (hzt_cont.continuousOn.pow 2)).div
      (continuousOn_const.mul (continuousOn_const.sub hzt_cont.continuousOn)) hden_ne
  have hF_cont : ContinuousOn F K :=
    (((hzt_cont.continuousOn.sub hh_cont).mul (hzt_cont.continuousOn.pow 2)).mul
      (continuousOn_const.sub hzt_cont.continuousOn)).add
      (((continuousOn_const.sub hzt_cont.continuousOn).mul (hh_cont.pow 2)).mul
        (continuousOn_const.sub hh_cont))
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hF_uc : UniformContinuousOn F K := hK_comp.uniformContinuousOn_of_continuous hF_cont
  rw [Metric.continuousOn_iff]
  intro β₁ hβ₁ ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hF_uc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun β₂ hβ₂ hdist ↦ ?_⟩
  have hstep : ∀ {u v : ℝ}, u ∈ Set.Icc 0 b → v ∈ Set.Icc 0 b → dist u v < δ →
      mBeta u - ε / 2 ≤ mBeta v := by
    intro u v hu hv huv
    have hu' : u ∈ Set.Icc 0 1 := ⟨hu.1, hu.2.trans hb1.le⟩
    have hv' : v ∈ Set.Icc 0 1 := ⟨hv.1, hv.2.trans hb1.le⟩
    refine le_mBeta_of_forall hv' fun z hz ↦ ?_
    rw [← image_param_eq_jBeta hv'] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have hpu : (u, t) ∈ K := ⟨hu, ht⟩
    have hpv : (v, t) ∈ K := ⟨hv, ht⟩
    have hd_prod : dist (u, t) (v, t) < δ := by
      simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using huv
    have hclose : dist (F (u, t)) (F (v, t)) < ε / 2 := huc (u, t) hpu (v, t) hpv hd_prod
    rw [hF_eq (u, t) hpu, hF_eq (v, t) hpv, Real.dist_eq] at hclose
    have hm_le : mBeta u ≤ cBeta u (zt (u, t)) := mBeta_le_of_mem_jBeta hu' (hzt_mem (u, t) hpu)
    linarith [abs_lt.mp hclose]
  have h1 : mBeta β₂ - ε / 2 ≤ mBeta β₁ := hstep hβ₂ hβ₁ hdist
  have h2 : mBeta β₁ - ε / 2 ≤ mBeta β₂ := hstep hβ₁ hβ₂ (by rwa [dist_comm])
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- The lower profile function $M(\beta) = \min_{z \in J_\beta} C_\beta(z)$ is continuous on
$[0, 1]$. -/
theorem continuousOn_mBeta : ContinuousOn mBeta (Set.Icc 0 1) := by
  intro β₀ hβ₀
  rcases eq_or_lt_of_le hβ₀.2 with rfl | hβ₀_lt
  · rw [ContinuousWithinAt, mBeta_one]
    have hqs_cont : Continuous quasiStarProfile := by
      have heq : quasiStarProfile = fun β : ℝ ↦ (1 - β) * (1 - √(1 - β)) ^ 2 := by
        funext β
        exact quasiStarProfile_apply β
      rw [heq]
      fun_prop
    have hqs_lim : Tendsto quasiStarProfile (𝓝[Set.Icc 0 1] 1) (𝓝 0) := by
      have h1 : quasiStarProfile 1 = 0 := by simp [quasiStarProfile_apply]
      exact h1 ▸ hqs_cont.continuousWithinAt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hqs_lim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      exact mBeta_nonneg hβ
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      exact mBeta_le_quasiStarProfile hβ
  · have hb1 : (β₀ + 1) / 2 < 1 := by linarith
    have hβ₀_b : β₀ ∈ Set.Icc 0 ((β₀ + 1) / 2) := ⟨hβ₀.1, by linarith⟩
    have hcont_b := continuousOn_mBeta_Icc_of_lt_one hb1 β₀ hβ₀_b
    refine hcont_b.mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio ((β₀ + 1) / 2), isOpen_Iio, Set.mem_Iio.mpr (by linarith), ?_⟩
    rintro x ⟨hx_lt, hx_icc⟩
    exact ⟨hx_icc.1, le_of_lt hx_lt⟩

/-! ### 4. Single-Edge Swap and Lemma 2.5 -/

/-- Single-edge swap graph $G' = G - uw + vw$ removing the unordered pair $\{u, w\}$ and inserting
$\{v, w\}$. -/
def swapEdge {V : Type*} (G : SimpleGraph V) (u v w : V) (hvw : v ≠ w) : SimpleGraph V where
  Adj x y :=
    (G.Adj x y ∧ ¬ ((x = u ∧ y = w) ∨ (x = w ∧ y = u))) ∨
      (x = v ∧ y = w) ∨ (x = w ∧ y = v)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hadj, hnot⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Or.inl ⟨hadj.symm, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnot (Or.inr ⟨rfl, rfl⟩)
      · exact hnot (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨hadj, _⟩ | ⟨rfl, heq⟩ | ⟨heq, rfl⟩
    · exact G.loopless.irrefl x hadj
    · exact hvw heq
    · exact hvw heq⟩

theorem swapEdge_adj_def {V : Type*} (G : SimpleGraph V) (u v w : V) (hvw : v ≠ w) (x y : V) :
    (swapEdge G u v w hvw).Adj x y =
      ((G.Adj x y ∧ ¬ ((x = u ∧ y = w) ∨ (x = w ∧ y = u))) ∨
        (x = v ∧ y = w) ∨ (x = w ∧ y = v)) := by rfl

@[simp, grind =]
theorem swapEdge_adj {V : Type*} (G : SimpleGraph V) (u v w : V) (hvw : v ≠ w) {x y : V} :
    (swapEdge G u v w hvw).Adj x y ↔
      (G.Adj x y ∧ ¬ ((x = u ∧ y = w) ∨ (x = w ∧ y = u))) ∨
        (x = v ∧ y = w) ∨ (x = w ∧ y = v) := Iff.rfl

/-- Decidability of adjacency in `swapEdge G u v w hvw`. -/
instance instDecidableRelSwapEdgeAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v w : V) (hvw : v ≠ w) :
    DecidableRel (swapEdge G u v w hvw).Adj :=
  fun _ _ ↦ decidable_of_iff' _ (swapEdge_adj G u v w hvw)

/-- Under $u \neq v$, $v \neq w$, $uw \in E(G)$, and $vw \notin E(G)$, removing $uw$ and adding
$vw$ decreases the degree of $u$ by $1$. -/
theorem degree_swapEdge_u {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v w : V} (huv : u ≠ v) (hvw : v ≠ w)
    (huw : G.Adj u w) :
    (swapEdge G u v w hvw).degree u = G.degree u - 1 := by
  have huw_ne : u ≠ w := G.ne_of_adj huw
  have hset : (swapEdge G u v w hvw).neighborFinset u = (G.neighborFinset u).erase w := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, swapEdge_adj, Finset.mem_erase, huv, huw_ne,
      false_and, or_false]
    tauto
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset,
    Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u w).mpr huw),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- Under $u \neq v$, $v \neq w$, $uw \in E(G)$, and $vw \notin E(G)$, removing $uw$ and adding
$vw$ increases the degree of $v$ by $1$. -/
theorem degree_swapEdge_v {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v w : V} (huv : u ≠ v) (hvw : v ≠ w)
    (hnvw : ¬ G.Adj v w) :
    (swapEdge G u v w hvw).degree v = G.degree v + 1 := by
  have hvu : v ≠ u := huv.symm
  have hset : (swapEdge G u v w hvw).neighborFinset v = insert w (G.neighborFinset v) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, swapEdge_adj, Finset.mem_insert, hvu, hvw,
      false_and, true_and, or_false]
    tauto
  have hnotMem : w ∉ G.neighborFinset v := fun hm ↦
    hnvw ((SimpleGraph.mem_neighborFinset G v w).mp hm)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hnotMem,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- Under $u \neq v$, $v \neq w$, $uw \in E(G)$, and $vw \notin E(G)$, every vertex $x \notin
\{u, v\}$ has unchanged degree in `swapEdge G u v w hvw`. -/
theorem degree_swapEdge_of_ne {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v w x : V} (hvw : v ≠ w)
    (huw : G.Adj u w) (hnvw : ¬ G.Adj v w) (hxu : x ≠ u) (hxv : x ≠ v) :
    (swapEdge G u v w hvw).degree x = G.degree x := by
  by_cases hxw : x = w
  · subst hxw
    have hwu : x ≠ u := hxu
    have hwv : x ≠ v := hxv
    have hset : (swapEdge G u v x hvw).neighborFinset x =
        insert v ((G.neighborFinset x).erase u) := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, swapEdge_adj, Finset.mem_insert,
        Finset.mem_erase, hwu, hwv, false_and, true_and]
      tauto
    have hu_mem : u ∈ G.neighborFinset x :=
      (SimpleGraph.mem_neighborFinset G x u).mpr huw.symm
    have hv_nmem : v ∉ (G.neighborFinset x).erase u := by
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      exact fun h ↦ hnvw h.2.symm
    have hpos : 1 ≤ (G.neighborFinset x).card := Finset.card_pos.mpr ⟨u, hu_mem⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hset,
      Finset.card_insert_of_notMem hv_nmem, Finset.card_erase_of_mem hu_mem,
      SimpleGraph.card_neighborFinset_eq_degree]
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hpos
    omega
  · have hset : (swapEdge G u v w hvw).neighborFinset x = G.neighborFinset x := by
      ext y
      simp [SimpleGraph.mem_neighborFinset, swapEdge_adj, hxu, hxv, hxw]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hset,
      SimpleGraph.card_neighborFinset_eq_degree]

private lemma sum_swapEdge_pair_sub {V : Type*} [Fintype V] {u v : V}
    (huv : u ≠ v) (f g : V → ℤ) (hfg : ∀ x : V, x ≠ u → x ≠ v → f x = g x) :
    (∑ x : V, f x) - (∑ x : V, g x) = (f u - g u) + (f v - g v) := by
  classical
  rw [← Finset.sum_sub_distrib]
  have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair huv]
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [hfg x hx.1 hx.2, sub_self]

/-- Single-edge swap preserves the number of edges: $e(G - uw + vw) = e(G)$. -/
theorem card_edgeFinset_swapEdge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v w : V} (huv : u ≠ v) (hvw : v ≠ w)
    (huw : G.Adj u w) (hnvw : ¬ G.Adj v w) :
    (swapEdge G u v w hvw).edgeFinset.card = G.edgeFinset.card := by
  let G' := swapEdge G u v w hvw
  have hdu_pos : 1 ≤ G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G u w).mpr huw⟩
  have hsum : (∑ x : V, (G'.degree x : ℤ)) - (∑ x : V, (G.degree x : ℤ)) = 0 := by
    rw [sum_swapEdge_pair_sub huv (fun x ↦ (G'.degree x : ℤ)) (fun x ↦ (G.degree x : ℤ))
      (fun x hxu hxv ↦ by rw [degree_swapEdge_of_ne G hvw huw hnvw hxu hxv])]
    rw [degree_swapEdge_u G huv hvw huw, degree_swapEdge_v G huv hvw hnvw]
    omega
  have hsum_nat : ∑ x : V, G'.degree x = ∑ x : V, G.degree x := by
    exact_mod_cast sub_eq_zero.mp hsum
  rw [G'.sum_degrees_eq_twice_card_edges, G.sum_degrees_eq_twice_card_edges] at hsum_nat
  exact Nat.mul_left_cancel two_pos hsum_nat

/-- Exact change in $N(S_{2,1}, G)$ under a single-edge swap (`\label{lem:transfer}`(i)):
$N(S_{2,1}, G') - N(S_{2,1}, G) = (d(u) - d(v) - 1)(3 d(u) + 3 d(v) - 2n)$. -/
theorem s21Count_swapEdge_sub {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v w : V} (huv : u ≠ v) (hvw : v ≠ w)
    (huw : G.Adj u w) (hnvw : ¬ G.Adj v w) :
    (s21Count (swapEdge G u v w hvw) : ℤ) - (s21Count G : ℤ) =
      ((G.degree u : ℤ) - (G.degree v : ℤ) - 1) *
        (3 * (G.degree u : ℤ) + 3 * (G.degree v : ℤ) - 2 * (Fintype.card V : ℤ)) := by
  let G' := swapEdge G u v w hvw
  let n : ℤ := (Fintype.card V : ℤ)
  have hdu_pos : 1 ≤ G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G u w).mpr huw⟩
  have hdu_cast : (G'.degree u : ℤ) = (G.degree u : ℤ) - 1 := by
    have := degree_swapEdge_u G huv hvw huw
    change G'.degree u = G.degree u - 1 at this
    omega
  have hdv_cast : (G'.degree v : ℤ) = (G.degree v : ℤ) + 1 := by
    have := degree_swapEdge_v G huv hvw hnvw
    change G'.degree v = G.degree v + 1 at this
    omega
  rw [s21Count_eq_sum_phiInt G', s21Count_eq_sum_phiInt G]
  rw [sum_swapEdge_pair_sub huv
    (fun x ↦ phiInt n (G'.degree x : ℤ))
    (fun x ↦ phiInt n (G.degree x : ℤ))
    (fun x hxu hxv ↦ by rw [degree_swapEdge_of_ne G hvw huw hnvw hxu hxv])]
  rw [hdu_cast, hdv_cast]
  have hu_diff : phiInt n ((G.degree u : ℤ) - 1) - phiInt n (G.degree u : ℤ) =
      - mInt n ((G.degree u : ℤ) - 1) := by
    have h := phiInt_add_one_sub n ((G.degree u : ℤ) - 1)
    rw [sub_add_cancel] at h
    linarith
  have hv_diff : phiInt n ((G.degree v : ℤ) + 1) - phiInt n (G.degree v : ℤ) =
      mInt n (G.degree v : ℤ) :=
    phiInt_add_one_sub n (G.degree v : ℤ)
  rw [hu_diff, hv_diff, mInt_apply, mInt_apply]
  ring

/-- Exact change in $\|G\|_2 = \sum_x d(x)^2$ under a single-edge swap (`\label{lem:transfer}`(ii)):
$\|G'\|_2 - \|G\|_2 = 2(d(v) - d(u) + 1)$. -/
theorem degreeSqSum_swapEdge_sub {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v w : V} (huv : u ≠ v) (hvw : v ≠ w)
    (huw : G.Adj u w) (hnvw : ¬ G.Adj v w) :
    (degreeSqSum (swapEdge G u v w hvw) : ℤ) - (degreeSqSum G : ℤ) =
      2 * ((G.degree v : ℤ) - (G.degree u : ℤ) + 1) := by
  let G' := swapEdge G u v w hvw
  have hdu_pos : 1 ≤ G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G u w).mpr huw⟩
  have hdu_cast : (G'.degree u : ℤ) = (G.degree u : ℤ) - 1 := by
    have := degree_swapEdge_u G huv hvw huw
    change G'.degree u = G.degree u - 1 at this
    omega
  have hdv_cast : (G'.degree v : ℤ) = (G.degree v : ℤ) + 1 := by
    have := degree_swapEdge_v G huv hvw hnvw
    change G'.degree v = G.degree v + 1 at this
    omega
  simp only [degreeSqSum_apply, Nat.cast_sum, Nat.cast_pow]
  rw [sum_swapEdge_pair_sub huv
    (fun x ↦ (G'.degree x : ℤ) ^ 2)
    (fun x ↦ (G.degree x : ℤ) ^ 2)
    (fun x hxu hxv ↦ by rw [degree_swapEdge_of_ne G hvw huw hnvw hxu hxv])]
  rw [hdu_cast, hdv_cast]
  ring

/-- Bundled single-edge transfer lemma: edge preservation together with
the exact difference identities for $N(S_{2,1}, G)$ and $\|G\|_2$. -/
theorem lemma_transfer {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v w : V} (huv : u ≠ v) (hvw : v ≠ w)
    (huw : G.Adj u w) (hnvw : ¬ G.Adj v w) :
    (swapEdge G u v w hvw).edgeFinset.card = G.edgeFinset.card ∧
    (s21Count (swapEdge G u v w hvw) : ℤ) - (s21Count G : ℤ) =
      ((G.degree u : ℤ) - (G.degree v : ℤ) - 1) *
        (3 * (G.degree u : ℤ) + 3 * (G.degree v : ℤ) - 2 * (Fintype.card V : ℤ)) ∧
    (degreeSqSum (swapEdge G u v w hvw) : ℤ) - (degreeSqSum G : ℤ) =
      2 * ((G.degree v : ℤ) - (G.degree u : ℤ) + 1) :=
  ⟨card_edgeFinset_swapEdge G huv hvw huw hnvw,
   s21Count_swapEdge_sub G huv hvw huw hnvw,
   degreeSqSum_swapEdge_sub G huv hvw huw hnvw⟩

/-! ### 5. Observation 2.7, Lemma 2.8, and Finite Staircase $O(1/n)$ Bounds -/

/-- In a threshold graph, distinct vertices of equal degree are twins. -/
theorem threshold_equal_degree_twins {V : Type*} {G : SimpleGraph V} {u v : V}
    [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    (hG : G.IsThresholdGraph) (hne : u ≠ v) (hdeg : G.degree u = G.degree v) :
    G.AreTwins u v :=
  hG.areTwins_of_degree_eq hne hdeg

/-- In a threshold graph, strict degree inequality $d(u) < d(v)$ implies strict
deleted-neighborhood inclusion $N(u) \setminus \{v\} \subset N(v) \setminus \{u\}$. -/
theorem threshold_lt_degree_ssubset {V : Type*} {G : SimpleGraph V} {u v : V}
    [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    (hG : G.IsThresholdGraph) (hdeg : G.degree u < G.degree v) :
    G.neighborSet u \ {v} ⊂ G.neighborSet v \ {u} :=
  hG.ssubset_neighborSet_of_degree_lt hdeg

/-- Maximal positive-degree twin-class decomposition $V_1, \dots, V_r$ of a finite threshold graph
$G$, giving clique-or-independent-set structure on each $V_i$,
complete-or-anticomplete cross-class adjacency, the anti-diagonal adjacency cutoff
$i + j \le r + 1$ (`i.1 + j.1 + 1 ≤ r`) and diagonal clique/independent cutoff $2i \le r + 1$
(`2 * i.1 + 1 ≤ r`), and the exact staircase degree identity
$d(v) = S_{r+1-i} - \mathbf{1}_{\{2i \le r + 1\}}$ (`\eqref{eq:threshold-degree}`). -/
theorem threshold_classes_decomposition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsThresholdGraph) :
    (∀ i : Fin G.numActiveClasses,
      G.IsClique (G.activeClass i : Set V) ∨ G.IsIndepSet (G.activeClass i : Set V)) ∧
    (∀ {i j : Fin G.numActiveClasses}, i ≠ j →
      (∀ u ∈ G.activeClass i, ∀ v ∈ G.activeClass j, G.Adj u v) ∨
        (∀ u ∈ G.activeClass i, ∀ v ∈ G.activeClass j, ¬ G.Adj u v)) ∧
    (∀ {i j : Fin G.numActiveClasses}, i ≠ j →
      ∀ u ∈ G.activeClass i, ∀ v ∈ G.activeClass j,
        (G.Adj u v ↔ i.1 + j.1 + 1 ≤ G.numActiveClasses)) ∧
    (∀ i : Fin G.numActiveClasses,
      2 * i.1 + 1 ≤ G.numActiveClasses → G.IsClique (G.activeClass i : Set V)) ∧
    (∀ i : Fin G.numActiveClasses,
      G.numActiveClasses < 2 * i.1 + 1 → G.IsIndepSet (G.activeClass i : Set V)) ∧
    (∀ (i : Fin G.numActiveClasses) {v : V}, v ∈ G.activeClass i →
      G.degree v = G.activeClassPartialSum (G.numActiveClasses - i.1) -
        (if 2 * i.1 + 1 ≤ G.numActiveClasses then 1 else 0)) := by
  refine ⟨fun i ↦ hG.activeClass_isClique_or_isIndepSet i, ?_,
    fun hij u hu v hv ↦ hG.activeClass_adj_iff_of_ne hij hu hv,
    fun i hi ↦ hG.activeClass_isClique_of_le i hi,
    fun i hi ↦ hG.activeClass_isIndepSet_of_gt i hi,
    fun i _ hv ↦ hG.degree_of_mem_activeClass i hv⟩
  intro i j hij
  by_cases hcut : i.1 + j.1 + 1 ≤ G.numActiveClasses
  · exact Or.inl fun u hu v hv ↦ (hG.activeClass_adj_iff_of_ne hij hu hv).mpr hcut
  · exact Or.inr fun u hu v hv hadj ↦ hcut ((hG.activeClass_adj_iff_of_ne hij hu hv).mp hadj)

/-- Normalized cumulative active twin-class endpoints $x_i^{(n)} = S_i / |V|$ of a finite simple
graph $G$. -/
noncomputable def thresholdEndpoint {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Fin (G.numActiveClasses + 1) → ℝ :=
  fun i ↦ (G.activeClassPartialSum i.1 : ℝ) / (Fintype.card V : ℝ)

theorem thresholdEndpoint_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    thresholdEndpoint G =
      fun i : Fin (G.numActiveClasses + 1) ↦
        (G.activeClassPartialSum i.1 : ℝ) / (Fintype.card V : ℝ) := by rfl

@[simp, grind =]
theorem thresholdEndpoint_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : Fin (G.numActiveClasses + 1)) :
    thresholdEndpoint G i = (G.activeClassPartialSum i.1 : ℝ) / (Fintype.card V : ℝ) := by rfl

private lemma thresholdEndpoint_succ_sub {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : Fin G.numActiveClasses) :
    thresholdEndpoint G i.succ - thresholdEndpoint G i.castSucc =
      ((G.activeClass i).card : ℝ) / (Fintype.card V : ℝ) := by
  simp only [thresholdEndpoint_apply, Fin.val_succ, Fin.val_castSucc]
  rw [G.activeClassPartialSum_succ i.isLt, Fin.eta i i.isLt, Nat.cast_add]
  ring

/-- When $|V| > 0$, `thresholdEndpoint G` is a strict closed staircase pattern:
$0 = x_0 < x_1 < \dots < x_r \le 1$. -/
theorem isStrictStaircase_thresholdEndpoint {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) :
    IsStrictStaircase G.numActiveClasses (thresholdEndpoint G) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn
  rw [isStrictStaircase_iff]
  refine ⟨by simp [thresholdEndpoint_apply], Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_, ?_⟩
  · have hcard_pos : (0 : ℝ) < ((G.activeClass i).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (G.activeClass_nonempty i))
    have hdiff := thresholdEndpoint_succ_sub G i
    have hquot : 0 < ((G.activeClass i).card : ℝ) / (Fintype.card V : ℝ) :=
      div_pos hcard_pos hn_pos
    linarith
  · simp only [thresholdEndpoint_apply, Fin.val_last]
    rw [G.activeClassPartialSum_eq_sum le_rfl]
    refine (div_le_one hn_pos).mpr ?_
    exact_mod_cast G.sum_card_activeClass_le

/-- `thresholdEndpoint G` is a weak closed staircase pattern for every finite vertex type $V$. -/
theorem isWeakStaircase_thresholdEndpoint {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsWeakStaircase G.numActiveClasses (thresholdEndpoint G) := by
  by_cases hn : 0 < Fintype.card V
  · exact (isStrictStaircase_thresholdEndpoint G hn).isWeakStaircase
  · have hn0 : Fintype.card V = 0 := Nat.eq_zero_of_not_pos hn
    rw [isWeakStaircase_iff]
    refine ⟨by simp [thresholdEndpoint_apply], fun i j _ ↦ ?_, ?_⟩
    · simp [thresholdEndpoint_apply, hn0]
    · simp [thresholdEndpoint_apply, hn0]

private lemma sum_univ_eq_sum_activeClass {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℝ) (hf0 : ∀ v : V, G.degree v = 0 → f v = 0) :
    ∑ v : V, f v = ∑ i : Fin G.numActiveClasses, ∑ v ∈ G.activeClass i, f v := by
  classical
  have hsplit : ∑ v : V, f v =
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ 0 < G.degree v), f v := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hnot
    exact hf0 v hnot
  rw [hsplit, ← G.biUnion_activeClass_eq_filter_degree_pos,
    Finset.sum_biUnion (fun i _ j _ hij ↦ G.activeClass_pairwiseDisjoint hij)]

private lemma degree_div_card_sub_thresholdEndpoint {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsThresholdGraph) (hn : 0 < Fintype.card V)
    (i : Fin G.numActiveClasses) {v : V} (hv : v ∈ G.activeClass i) :
    let z := thresholdEndpoint G ⟨G.numActiveClasses - i.1, by omega⟩
    let y := (G.degree v : ℝ) / (Fintype.card V : ℝ)
    0 ≤ y ∧ y ≤ z ∧ z ≤ 1 ∧ z - y ≤ 1 / (Fintype.card V : ℝ) := by
  intro z y
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn
  have hd_pos : 0 < G.degree v := G.degree_pos_of_mem_activeClass hv
  have hd_eq := hG.degree_of_mem_activeClass i hv
  set S : ℕ := G.activeClassPartialSum (G.numActiveClasses - i.1)
  set e : ℕ := if 2 * i.1 + 1 ≤ G.numActiveClasses then 1 else 0
  have he_le1 : e ≤ 1 := by
    dsimp only [e]
    split_ifs <;> omega
  have he_le_S : e ≤ S := by
    change G.degree v = S - e at hd_eq
    omega
  have hd_cast : (G.degree v : ℝ) = (S : ℝ) - (e : ℝ) := by
    change G.degree v = S - e at hd_eq
    rw [hd_eq, Nat.cast_sub he_le_S]
  have hz_eq : z = (S : ℝ) / (Fintype.card V : ℝ) := by
    simp [z, S, thresholdEndpoint_apply]
  have hdiff : z - y = (e : ℝ) / (Fintype.card V : ℝ) := by
    dsimp only [y]
    rw [hz_eq, hd_cast]
    ring
  have hweak := isWeakStaircase_thresholdEndpoint G
  rw [isWeakStaircase_iff] at hweak
  have hz_le1 : z ≤ 1 :=
    (hweak.2.1 (Fin.le_last ⟨G.numActiveClasses - i.1, by omega⟩)).trans hweak.2.2
  have he_cast_le1 : (e : ℝ) ≤ 1 := by exact_mod_cast he_le1
  refine ⟨by positivity, ?_, hz_le1, ?_⟩
  · have : 0 ≤ z - y := by rw [hdiff]; positivity
    linarith
  · rw [hdiff]
    exact div_le_div_of_nonneg_right he_cast_le1 hn_pos.le

/-- Explicit $O(1/n)$ edge-density approximation (`\eqref{eq:finite-beta}`) for any finite
threshold graph $G$ on $|V| > 0$ vertices:
$\left|\frac{2 e(G)}{|V|^2} - \beta_r(\mathbf{x}^{(n)})\right| \le \frac{1}{|V|}$. -/
theorem abs_two_edges_div_sq_sub_staircaseBeta_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsThresholdGraph) (hn : 0 < Fintype.card V) :
    |(2 * (G.edgeFinset.card : ℝ)) / ((Fintype.card V : ℝ) ^ 2) -
        staircaseBeta G.numActiveClasses (thresholdEndpoint G)| ≤
      1 / (Fintype.card V : ℝ) := by
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hcard_le : ((∑ i : Fin G.numActiveClasses, (G.activeClass i).card : ℕ) : ℝ) ≤ n := by
    rw [hn_def]
    exact Nat.cast_le.mpr G.sum_card_activeClass_le
  have hedges : (2 * (G.edgeFinset.card : ℝ)) / (n ^ 2) =
      ∑ i : Fin G.numActiveClasses, ∑ v ∈ G.activeClass i,
        (1 / n) * ((G.degree v : ℝ) / n) := by
    have hdeg_sum : (2 * (G.edgeFinset.card : ℝ)) = ∑ v : V, (G.degree v : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges.symm
    rw [hdeg_sum, sum_univ_eq_sum_activeClass G (fun v ↦ (G.degree v : ℝ))
      (fun v hv ↦ by simp [hv]), div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  have hbeta : staircaseBeta G.numActiveClasses (thresholdEndpoint G) =
      ∑ i : Fin G.numActiveClasses, ∑ _v ∈ G.activeClass i,
        (1 / n) * thresholdEndpoint G ⟨G.numActiveClasses - i.1, by omega⟩ := by
    rw [staircaseBeta_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [thresholdEndpoint_succ_sub G i, ← hn_def, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [abs_sub_comm, hedges, hbeta, ← Finset.sum_sub_distrib]
  have hinner :
      (∑ i : Fin G.numActiveClasses,
        ((∑ _v ∈ G.activeClass i,
            (1 / n) * thresholdEndpoint G ⟨G.numActiveClasses - i.1, by omega⟩) -
          ∑ v ∈ G.activeClass i, (1 / n) * ((G.degree v : ℝ) / n))) =
      ∑ i : Fin G.numActiveClasses, ∑ v ∈ G.activeClass i,
        (1 / n) * (thresholdEndpoint G ⟨G.numActiveClasses - i.1, by omega⟩ -
          (G.degree v : ℝ) / n) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hinner]
  have hnn : 0 ≤ ∑ i : Fin G.numActiveClasses, ∑ v ∈ G.activeClass i,
      (1 / n) * (thresholdEndpoint G ⟨G.numActiveClasses - i.1, by omega⟩ -
        (G.degree v : ℝ) / n) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun v hv ↦ ?_
    have hdeg_bd := degree_div_card_sub_thresholdEndpoint hG hn i hv
    dsimp only at hdeg_bd
    rw [← hn_def] at hdeg_bd
    exact mul_nonneg (by positivity) (by linarith [hdeg_bd.2.1])
  rw [abs_of_nonneg hnn]
  calc
    (∑ i : Fin G.numActiveClasses, ∑ v ∈ G.activeClass i,
        (1 / n) * (thresholdEndpoint G ⟨G.numActiveClasses - i.1, by omega⟩ -
          (G.degree v : ℝ) / n))
      ≤ ∑ i : Fin G.numActiveClasses, ∑ _v ∈ G.activeClass i, (1 / n) * (1 / n) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun v hv ↦ ?_
        have hdeg_bd := degree_div_card_sub_thresholdEndpoint hG hn i hv
        dsimp only at hdeg_bd
        rw [← hn_def] at hdeg_bd
        exact mul_le_mul_of_nonneg_left hdeg_bd.2.2.2 (by positivity)
    _ = ((∑ i : Fin G.numActiveClasses, (G.activeClass i).card : ℕ) : ℝ) * (1 / n ^ 2) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ n * (1 / n ^ 2) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = 1 / n := by field_simp

/-- Explicit $O(1/n)$ $S_{2,1}$-density approximation (`\eqref{eq:finite-F}`) for any finite
threshold graph $G$ on $|V| > 0$ vertices:
$\left|p(S_{2,1}, G) - F_r(\mathbf{x}^{(n)})\right| \le \frac{6}{|V|}$. -/
theorem abs_s21Density_sub_staircaseF_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsThresholdGraph) (hn : 0 < Fintype.card V) :
    |s21Density G - staircaseF G.numActiveClasses (thresholdEndpoint G)| ≤
      6 / (Fintype.card V : ℝ) := by
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hn_ge1 : (1 : ℝ) ≤ n := by
    rw [hn_def]
    exact Nat.one_le_cast.mpr hn
  have hcard_le : ((∑ i : Fin G.numActiveClasses, (G.activeClass i).card : ℕ) : ℝ) ≤ n := by
    rw [hn_def]
    exact Nat.cast_le.mpr G.sum_card_activeClass_le
  have hdens : s21Density G =
      ∑ i : Fin G.numActiveClasses, ∑ v ∈ G.activeClass i,
        (1 / n) * ((phiNat (Fintype.card V) (G.degree v) : ℝ) / n ^ 3) := by
    rw [s21Density_eq_div, ← hn_def, s21Count_eq_sum_phiNat, Nat.cast_sum]
    rw [sum_univ_eq_sum_activeClass G
      (fun v ↦ (phiNat (Fintype.card V) (G.degree v) : ℝ))
      (fun v hv ↦ by simp [phiNat_apply, hv]), div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  have hF : staircaseF G.numActiveClasses (thresholdEndpoint G) =
      ∑ i : Fin G.numActiveClasses, ∑ _v ∈ G.activeClass i,
        (1 / n) * psi (thresholdEndpoint G ⟨G.numActiveClasses - i.1, by omega⟩) := by
    rw [staircaseF_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [thresholdEndpoint_succ_sub G i, ← hn_def, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hdens, hF, ← Finset.sum_sub_distrib]
  have hterm_bound : ∀ (i : Fin G.numActiveClasses), ∀ v ∈ G.activeClass i,
      |(phiNat (Fintype.card V) (G.degree v) : ℝ) / n ^ 3 -
        psi (thresholdEndpoint G ⟨G.numActiveClasses - i.1, by omega⟩)| ≤ 2 / n := by
    intro i v hv
    let z : ℝ := thresholdEndpoint G ⟨G.numActiveClasses - i.1, by omega⟩
    let y : ℝ := (G.degree v : ℝ) / n
    have hdeg_bd := degree_div_card_sub_thresholdEndpoint hG hn i hv
    change 0 ≤ y ∧ y ≤ z ∧ z ≤ 1 ∧ z - y ≤ 1 / n at hdeg_bd
    obtain ⟨hy0, hyz, hz1, hzy_bd⟩ := hdeg_bd
    have hy1 : y ≤ 1 := hyz.trans hz1
    have hd_pos : 1 ≤ G.degree v := G.degree_pos_of_mem_activeClass hv
    have hd_lt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
    have hd_le_pred : G.degree v ≤ Fintype.card V - 1 := by omega
    have hphi_cast : (phiNat (Fintype.card V) (G.degree v) : ℝ) =
        (G.degree v : ℝ) * ((G.degree v : ℝ) - 1) * (n - 1 - (G.degree v : ℝ)) := by
      rw [phiNat_apply, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd_pos,
        Nat.cast_sub hd_le_pred, Nat.cast_sub hn, ← hn_def, Nat.cast_one]
    have hphi_div : (phiNat (Fintype.card V) (G.degree v) : ℝ) / n ^ 3 =
        y * (y - 1 / n) * (1 - 1 / n - y) := by
      rw [hphi_cast]
      dsimp only [y]
      field_simp
    have hinv_le1 : 1 / n ≤ 1 := div_le_one_of_le₀ hn_ge1 hn_pos.le
    have hinv_nn : 0 ≤ 1 / n := by positivity
    have hpart1 : |y * (y - 1 / n) * (1 - 1 / n - y) - psi y| ≤ 1 / n := by
      have hid : psi y - y * (y - 1 / n) * (1 - 1 / n - y) =
          y * (1 / n) * (1 - 1 / n) := by
        rw [psi_apply]
        ring
      have h1_nn : 0 ≤ 1 - 1 / n := sub_nonneg.mpr hinv_le1
      have hprod_nn : 0 ≤ y * (1 / n) * (1 - 1 / n) :=
        mul_nonneg (mul_nonneg hy0 hinv_nn) h1_nn
      have hy1_mul : y * (1 - 1 / n) ≤ 1 := by nlinarith
      rw [abs_sub_comm, hid, abs_of_nonneg hprod_nn]
      calc
        y * (1 / n) * (1 - 1 / n) = (y * (1 - 1 / n)) * (1 / n) := by ring
        _ ≤ 1 * (1 / n) := mul_le_mul_of_nonneg_right hy1_mul hinv_nn
        _ = 1 / n := one_mul _
    have hpart2 : |psi y - psi z| ≤ 1 / n := by
      rw [abs_sub_comm, psi_sub_psi, abs_mul, abs_of_nonneg (by linarith)]
      have hsec_lo : -1 ≤ secantA y z := by
        rw [secantA_apply]
        have hy_prod : 0 ≤ y * (1 - y) := by nlinarith
        have hz_prod : 0 ≤ z * (1 - z) := by nlinarith
        have hyz_le1 : y * z ≤ 1 := by nlinarith
        linarith
      have hsec_hi : secantA y z ≤ 1 := by
        rw [secantA_apply]
        have h1yz : 0 ≤ (1 - y) * (1 - z) := by nlinarith
        nlinarith [sq_nonneg y, sq_nonneg z]
      have hsec_abs : |secantA y z| ≤ 1 := abs_le.mpr ⟨hsec_lo, hsec_hi⟩
      nlinarith
    rw [hphi_div]
    calc
      |y * (y - 1 / n) * (1 - 1 / n - y) - psi z|
        ≤ |y * (y - 1 / n) * (1 - 1 / n - y) - psi y| + |psi y - psi z| :=
          abs_sub_le _ _ _
      _ ≤ 1 / n + 1 / n := add_le_add hpart1 hpart2
      _ = 2 / n := by ring
  calc
    |∑ i : Fin G.numActiveClasses,
        ((∑ v ∈ G.activeClass i,
            (1 / n) * ((phiNat (Fintype.card V) (G.degree v) : ℝ) / n ^ 3)) -
          ∑ _v ∈ G.activeClass i,
            (1 / n) * psi (thresholdEndpoint G ⟨G.numActiveClasses - i.1, by omega⟩))|
      ≤ ∑ i : Fin G.numActiveClasses,
          |(∑ v ∈ G.activeClass i,
              (1 / n) * ((phiNat (Fintype.card V) (G.degree v) : ℝ) / n ^ 3)) -
            ∑ _v ∈ G.activeClass i,
              (1 / n) * psi (thresholdEndpoint G ⟨G.numActiveClasses - i.1, by omega⟩)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin G.numActiveClasses, ∑ _v ∈ G.activeClass i, (1 / n) * (2 / n) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v hv ↦ ?_)
        have hmul :
            (1 / n) * ((phiNat (Fintype.card V) (G.degree v) : ℝ) / n ^ 3) -
              (1 / n) * psi (thresholdEndpoint G ⟨G.numActiveClasses - i.1, by omega⟩) =
            (1 / n) * (((phiNat (Fintype.card V) (G.degree v) : ℝ) / n ^ 3) -
              psi (thresholdEndpoint G ⟨G.numActiveClasses - i.1, by omega⟩)) := by ring
        rw [hmul, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hterm_bound i v hv) (by positivity)
    _ = ((∑ i : Fin G.numActiveClasses, (G.activeClass i).card : ℕ) : ℝ) * (2 / n ^ 2) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ n * (2 / n ^ 2) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = 2 / n := by field_simp
    _ ≤ 6 / n := div_le_div_of_nonneg_right (by norm_num) hn_pos.le

end Papers.arxiv_2606_23351

end
