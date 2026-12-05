module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismat Beg, Muhammad Aslam Javed, "Nadler
   Theorem on Generalized Metric Spaces with Weighted Graphs", arXiv:2610.32240,
   https://arxiv.org/abs/2610.32240. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32240.AdaptiveAndTradeoff

/-!
# Quadratic $b$-Metric Interval Model and Interior Optimal Threshold

This module formalizes Example `\label{ex:interval}` and Table `\label{tab:convergence}` in
Beg and Javed (`arXiv:2610.32240`):

- $K = [0, 4/5] \subseteq \mathbb{R}$ equipped with the quadratic $b$-metric
  $d(x, y) = |x - y|^2$ ($M = 2$),
- set-valued mapping $F(x) = [x^2/4, x^2/2]$,
- edge-grade function $w(x, y) = 1 - (x + y)/2$ on the complete digraph on $K$,
- rate profile $\lambda_\alpha = (1 - \alpha)^2$ with contractive regime
  $2\lambda_\alpha < 1 \iff \alpha > 1 - 1/\sqrt{2}$,
- closed-form admissible initial set $X_F^\alpha = [0, \min(4/5, 2\sqrt{3 - 2\alpha} - 2)]$,
- interior optimal threshold $\alpha^\ast(0.4) = 0.78$ attaining the supremum of
  $\mathcal{A}(0.4)$, and
- grade-adaptive acceleration along the left-endpoint orbit $x_{n+1} = x_n^2 / 4$.

## Main declarations

- `intervalSet`, `intervalDigraph`, `intervalMap`, `intervalRate`, `intervalOrbit`
- `intervalEx_isGradedContraction`
- `intervalEx_hyp_iff`
- `intervalEx_admissibleInitSet_eq`
- `intervalEx_optimalThreshold`
- `intervalEx_orbit_adaptive`

## Source correspondence

- `Beg.tex`:
  - `\label{ex:interval}`, `\label{tab:convergence}`: `intervalEx_isGradedContraction`,
    `intervalEx_hyp_iff`, `intervalEx_admissibleInitSet_eq`, `intervalEx_optimalThreshold`,
    `intervalEx_orbit_adaptive`.

## Formalization Notes

None.
-/

public section

open Filter Function Set
open scoped Topology Uniformity

namespace Papers.arxiv_2610_32240

/-! ### Example `ex:interval`: Quadratic $b$-Metric Interval Model -/

section ExampleInterval

/-- Compact interval $K = [0, 4/5] \subseteq \mathbb{R}$ in Example `\label{ex:interval}`. -/
noncomputable def intervalSet : Set ℝ := Set.Icc 0 (4 / 5)

private noncomputable def intervalGrade (x y : ℝ) : ℝ := by
  classical
  exact if x ∈ intervalSet ∧ y ∈ intervalSet then 1 - (x + y) / 2 else 1

private lemma intervalGrade_mem_Ioc (x y : ℝ) : intervalGrade x y ∈ Set.Ioc 0 1 := by
  dsimp only [intervalGrade]
  split_ifs with h
  · constructor <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
  · exact ⟨zero_lt_one, le_rfl⟩

/-- Complete weighted digraph on $\mathbb{R}$ with edge grade $w(x, y) = 1 - (x + y)/2$ on
$K = [0, 4/5]$ in Example `\label{ex:interval}`. -/
noncomputable def intervalDigraph : WeightedDigraph ℝ :=
  WeightedDigraph.ofGrade ⊤ Digraph.isReflexive_top intervalGrade
    (fun x y _ ↦ intervalGrade_mem_Ioc x y)

private lemma intervalDigraph_grade_of_mem {x y : ℝ} (hx : x ∈ intervalSet) (hy : y ∈ intervalSet) :
    intervalDigraph.grade x y = 1 - (x + y) / 2 := by
  unfold intervalDigraph
  rw [WeightedDigraph.ofGrade_grade_of_adj _ _ _ _ trivial]
  dsimp only [intervalGrade]
  split_ifs with h
  · rfl
  · exact absurd ⟨hx, hy⟩ h

/-- Set-valued mapping $F(x) = [x^2/4, x^2/2]$ on $K = [0, 4/5]$ in
Example `\label{ex:interval}`. -/
noncomputable def intervalMap (x : ℝ) : Set ℝ := by
  classical
  exact if x ∈ intervalSet then Set.Icc (x ^ 2 / 4) (x ^ 2 / 2) else ({0} : Set ℝ)

private lemma intervalMap_of_mem {x : ℝ} (hx : x ∈ intervalSet) :
    intervalMap x = Set.Icc (x ^ 2 / 4) (x ^ 2 / 2) := by
  dsimp only [intervalMap]
  split_ifs
  rfl

/-- Rate profile $\lambda_\alpha = (1 - \alpha)^2$ on $(0, 1]$ in Example `\label{ex:interval}`. -/
noncomputable def intervalRate (α : ℝ) : ℝ := by
  classical
  exact if α ≤ 0 then 1 else if α ≤ 1 then (1 - α) ^ 2 else 0

private lemma intervalRate_of_mem_Ioc {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    intervalRate α = (1 - α) ^ 2 := by
  dsimp only [intervalRate]
  split_ifs with h1 h2
  · linarith [hα.1]
  · rfl
  · exact absurd hα.2 h2

private lemma intervalMap_isClosedBoundedMapOn :
    IsClosedBoundedMapOn BMetric.sqDist intervalSet intervalMap := by
  intro x hx
  rw [intervalMap_of_mem hx]
  have hx0 : 0 ≤ x := hx.1
  have hx45 : x ≤ 4 / 5 := hx.2
  have hle_ends : x ^ 2 / 4 ≤ x ^ 2 / 2 := by nlinarith
  have hcomp : IsCompact (Set.Icc (x ^ 2 / 4) (x ^ 2 / 2)) := isCompact_Icc
  refine ⟨fun u hu ↦ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩,
    ⟨x ^ 2 / 4, Set.left_mem_Icc.mpr hle_ends⟩, hcomp.isClosed,
    isGeneralizedMetric_sqDist.isBoundedSet_of_isCompact isRelaxedTriangleWith_two_sqDist hcomp⟩

private lemma intervalRate_isRateProfile : IsRateProfile intervalRate := by
  refine ⟨fun α hα ↦ ?_, fun α hα β hβ hαβ ↦ ?_⟩
  · rw [intervalRate_of_mem_Ioc hα]
    constructor
    · exact sq_nonneg _
    · have h0 : 0 ≤ 1 - α := by linarith [hα.2]
      have h1 : 1 - α < 1 := by linarith [hα.1]
      nlinarith
  · rw [intervalRate_of_mem_Ioc hα, intervalRate_of_mem_Ioc hβ]
    have h1 : 0 ≤ 1 - β := by linarith [hβ.2]
    have h2 : 1 - β ≤ 1 - α := by linarith
    nlinarith

private lemma intervalDigraph_hasPropertyA (α : ℝ) :
    HasPropertyA intervalDigraph intervalSet α := by
  intro x x_star hxK hx_star hadj htend
  have hsum_le : ∀ n, x n + x (n + 1) ≤ 2 * (1 - α) := by
    intro n
    have hgr := ((WeightedDigraph.levelCut_adj intervalDigraph α (x n) (x (n + 1))).mp (hadj n)).2
    rw [intervalDigraph_grade_of_mem (hxK n) (hxK (n + 1))] at hgr
    linarith
  have hx_star_le : x_star ≤ 1 - α := by
    have hlim : Tendsto (fun n ↦ x n + x (n + 1)) atTop (nhds (x_star + x_star)) :=
      htend.add (htend.comp (tendsto_add_atTop_nat 1))
    have h2 : x_star + x_star ≤ 2 * (1 - α) :=
      le_of_tendsto' hlim hsum_le
    linarith
  have hfreq : ∃ᶠ n in atTop, x n ≤ 1 - α := by
    rw [Filter.frequently_atTop]
    intro N
    by_cases hN : x N ≤ 1 - α
    · exact ⟨N, le_rfl, hN⟩
    · push Not at hN
      refine ⟨N + 1, Nat.le_succ N, ?_⟩
      linarith [hsum_le N]
  rcases extraction_of_frequently_atTop hfreq with ⟨φ, hφ_mono, hφ_le⟩
  refine ⟨φ, hφ_mono, fun k ↦ ?_⟩
  rw [WeightedDigraph.levelCut_adj]
  refine ⟨trivial, ?_⟩
  rw [intervalDigraph_grade_of_mem (hxK (φ k)) hx_star]
  linarith [hφ_le k]

/-- **Example `\label{ex:interval}` graded contraction verification**: $F(x) = [x^2/4, x^2/2]$ on
$K = [0, 4/5]$ with $d(x, y) = |x - y|^2$ ($M = 2$), $w(x, y) = 1 - (x + y)/2$, and
$\lambda_\alpha = (1 - \alpha)^2$ is a graded set-valued contraction. -/
theorem intervalEx_isGradedContraction :
    IsGradedContraction BMetric.sqDist intervalDigraph intervalSet intervalRate intervalMap := by
  have hcb := intervalMap_isClosedBoundedMapOn
  refine ⟨⟨hcb, fun x y hx hy _ hyF γ hγ v hv hdist ↦ ?_⟩, intervalRate_isRateProfile,
    fun x y hx hy _ ↦ ?_⟩
  · refine ⟨trivial, ?_⟩
    rw [intervalDigraph_grade_of_mem hx hy, intervalDigraph_grade_of_mem hy (hcb.subset hy hv)]
    rw [intervalMap_of_mem hx] at hyF
    rw [intervalMap_of_mem hy] at hv
    have hx0 : 0 ≤ x := hx.1
    have hx45 : x ≤ 4 / 5 := hx.2
    have hy0 : 0 ≤ y := hy.1
    have hy45 : y ≤ 4 / 5 := hy.2
    have hyx : y ≤ x := by nlinarith [hyF.2]
    have hvy : v ≤ y := by nlinarith [hv.2]
    linarith
  · rw [intervalDigraph_grade_of_mem hx hy]
    have hgr_mem : 1 - (x + y) / 2 ∈ Set.Ioc 0 1 := by
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    rw [intervalRate_of_mem_Ioc hgr_mem]
    have hsub_id : 1 - (1 - (x + y) / 2) = (x + y) / 2 := by ring
    rw [hsub_id, BMetric.sqDist_apply]
    have hAne : (intervalMap x).Nonempty := (hcb hx).nonempty
    have hAbdd : BMetric.IsBoundedSet BMetric.sqDist (intervalMap x) := (hcb hx).isBoundedSet
    have hBne : (intervalMap y).Nonempty := (hcb hy).nonempty
    have hsq_nonneg : ∀ a b : ℝ, 0 ≤ BMetric.sqDist a b := fun a b ↦ by
      rw [BMetric.sqDist_apply]; exact sq_nonneg _
    rw [excess_le_iff hsq_nonneg isRelaxedTriangleWith_two_sqDist hAne hAbdd hBne]
    intro u hu
    rw [intervalMap_of_mem hx] at hu
    rw [intervalMap_of_mem hy]
    have hx0 : 0 ≤ x := hx.1
    have hy0 : 0 ≤ y := hy.1
    have hy_ends : y ^ 2 / 4 ≤ y ^ 2 / 2 := by nlinarith
    rcases le_total u (y ^ 2 / 4) with hu_lo | hu_hi
    · refine (ptSetDist_le_of_mem_of_nonneg hsq_nonneg u
        (Set.left_mem_Icc.mpr hy_ends)).trans ?_
      rw [BMetric.sqDist_apply]
      have hdiff1 : 0 ≤ y ^ 2 / 4 - u := by linarith
      have hdiff2 : y ^ 2 / 4 - u ≤ (x + y) / 2 * |x - y| := by
        have hxy : x ≤ y := by nlinarith [hu.1]
        have habs : |x - y| = y - x := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        rw [habs]
        nlinarith [hu.1]
      have hsq : (u - y ^ 2 / 4) ^ 2 ≤ ((x + y) / 2 * |x - y|) ^ 2 := by
        nlinarith
      calc
        (u - y ^ 2 / 4) ^ 2 ≤ ((x + y) / 2 * |x - y|) ^ 2 := hsq
        _ = ((x + y) / 2) ^ 2 * (x - y) ^ 2 := by rw [mul_pow, sq_abs]
    · rcases le_total u (y ^ 2 / 2) with hu_in | hu_above
      · have hu_mem : u ∈ Set.Icc (y ^ 2 / 4) (y ^ 2 / 2) := ⟨hu_hi, hu_in⟩
        have hBne_icc : (Set.Icc (y ^ 2 / 4) (y ^ 2 / 2)).Nonempty :=
          ⟨y ^ 2 / 4, Set.left_mem_Icc.mpr hy_ends⟩
        have h0 : BMetric.ptSetDist BMetric.sqDist u (Set.Icc (y ^ 2 / 4) (y ^ 2 / 2)) = 0 := by
          refine le_antisymm ?_ (ptSetDist_nonneg_of_nonneg hsq_nonneg u hBne_icc)
          exact (ptSetDist_le_of_mem_of_nonneg hsq_nonneg u hu_mem).trans_eq
            (by rw [BMetric.sqDist_apply]; norm_num)
        rw [h0]
        positivity
      · refine (ptSetDist_le_of_mem_of_nonneg hsq_nonneg u
          (Set.right_mem_Icc.mpr hy_ends)).trans ?_
        rw [BMetric.sqDist_apply]
        have hxy : y ≤ x := by nlinarith [hu.2]
        have habs : |x - y| = x - y := abs_of_nonneg (by linarith)
        have hdiff1 : 0 ≤ u - y ^ 2 / 2 := by linarith
        have hdiff2 : u - y ^ 2 / 2 ≤ (x + y) / 2 * |x - y| := by
          rw [habs]; nlinarith [hu.2]
        have hsq : (u - y ^ 2 / 2) ^ 2 ≤ ((x + y) / 2 * |x - y|) ^ 2 := by nlinarith
        calc
          (u - y ^ 2 / 2) ^ 2 ≤ ((x + y) / 2 * |x - y|) ^ 2 := hsq
          _ = ((x + y) / 2) ^ 2 * (x - y) ^ 2 := by rw [mul_pow, sq_abs]

/-- **Contractive regime $2(1 - \alpha)^2 < 1 \iff \alpha > 1 - 1/\sqrt{2}$** in
Example `\label{ex:interval}`. -/
theorem intervalEx_hyp_iff {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    2 * intervalRate α < 1 ↔ 1 - 1 / Real.sqrt 2 < α := by
  rw [intervalRate_of_mem_Ioc hα]
  have h1α : 0 ≤ 1 - α := by linarith [hα.2]
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro hlt
    have hsq : (1 - α) ^ 2 < (1 / Real.sqrt 2) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have habs : 1 - α < 1 / Real.sqrt 2 := by
      nlinarith [one_div_nonneg.mpr hsqrt2.le]
    linarith
  · intro hgt
    have hlt1 : 1 - α < 1 / Real.sqrt 2 := by linarith
    have hsq : (1 - α) ^ 2 < (1 / Real.sqrt 2) ^ 2 := by nlinarith
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
    linarith

/-- **Closed-form admissible initial set $X_F^\alpha$** in Example `\label{ex:interval}`:
$X_F^\alpha = [0, \min(4/5, 2\sqrt{3 - 2\alpha} - 2)]$ for $\alpha \in (0, 1]$. -/
theorem intervalEx_admissibleInitSet_eq {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    admissibleInitSet intervalDigraph intervalSet intervalMap α =
      Set.Icc 0 (min (4 / 5) (2 * Real.sqrt (3 - 2 * α) - 2)) := by
  ext x
  simp only [mem_admissibleInitSet_iff, WeightedDigraph.levelCut_adj, Set.mem_Icc, le_min_iff]
  have h3α : 0 ≤ 3 - 2 * α := by linarith [hα.2]
  constructor
  · rintro ⟨hx, u, huF, _, hgr⟩
    rw [intervalMap_of_mem hx] at huF
    have huK : u ∈ intervalSet :=
      intervalMap_isClosedBoundedMapOn.subset hx (intervalMap_of_mem hx ▸ huF)
    rw [intervalDigraph_grade_of_mem hx huK] at hgr
    have hquad : (x + 2) ^ 2 ≤ (2 * Real.sqrt (3 - 2 * α)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h3α]
      nlinarith [huF.1]
    have hx2_nonneg : 0 ≤ x + 2 := by linarith [hx.1]
    have hsqrt_nonneg : 0 ≤ 2 * Real.sqrt (3 - 2 * α) := by positivity
    have hx2_le : x + 2 ≤ 2 * Real.sqrt (3 - 2 * α) := by nlinarith
    exact ⟨hx.1, hx.2, by linarith⟩
  · rintro ⟨hx0, hx45, hx_bd⟩
    have hx : x ∈ intervalSet := ⟨hx0, hx45⟩
    have hle_ends : x ^ 2 / 4 ≤ x ^ 2 / 2 := by nlinarith
    refine ⟨hx, x ^ 2 / 4, ?_, trivial, ?_⟩
    · rw [intervalMap_of_mem hx]
      exact Set.left_mem_Icc.mpr hle_ends
    · have huK : x ^ 2 / 4 ∈ intervalSet :=
        intervalMap_isClosedBoundedMapOn.subset hx
          (intervalMap_of_mem hx ▸ Set.left_mem_Icc.mpr hle_ends)
      rw [intervalDigraph_grade_of_mem hx huK]
      have hx2_le : x + 2 ≤ 2 * Real.sqrt (3 - 2 * α) := by linarith
      have hx2_nonneg : 0 ≤ x + 2 := by linarith
      have hsq : (x + 2) ^ 2 ≤ (2 * Real.sqrt (3 - 2 * α)) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt h3α] at hsq
      linarith

/-- **Interior optimal threshold $\alpha^\ast(0.4) = 0.78$** in Example `\label{ex:interval}`:
at $x_0 = 2/5 = 0.4$, $\alpha^\ast(x_0) = 39/50 = 0.78$ lies in the interior of the admissible
interval $(1 - 1/\sqrt{2}, 1]$ and attains the supremum of $\mathcal{A}(x_0)$. -/
theorem intervalEx_optimalThreshold :
    optimalThreshold 2 intervalDigraph intervalSet intervalRate intervalMap (2 / 5) = 39 / 50 ∧
    (39 / 50 : ℝ) ∈
      admissibleThresholds 2 intervalDigraph intervalSet intervalRate intervalMap (2 / 5) := by
  have hx₀ : (2 / 5 : ℝ) ∈ intervalSet := ⟨by norm_num, by norm_num⟩
  have hmem78 : (39 / 50 : ℝ) ∈
      admissibleThresholds 2 intervalDigraph intervalSet intervalRate intervalMap (2 / 5) := by
    rw [mem_admissibleThresholds_iff]
    have hα78 : (39 / 50 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
    refine ⟨hα78, ?_, intervalDigraph_hasPropertyA (39 / 50), ?_⟩
    · rw [intervalRate_of_mem_Ioc hα78]; norm_num
    · rw [mem_admissibleInitSet_iff]
      refine ⟨hx₀, 1 / 25, ?_, ?_⟩
      · rw [intervalMap_of_mem hx₀]; constructor <;> norm_num
      · rw [WeightedDigraph.levelCut_adj]
        have hu1 : (1 / 25 : ℝ) ∈ intervalSet := ⟨by norm_num, by norm_num⟩
        refine ⟨trivial, ?_⟩
        rw [intervalDigraph_grade_of_mem hx₀ hu1]; norm_num
  have hub : ∀ α ∈
      admissibleThresholds 2 intervalDigraph intervalSet intervalRate intervalMap (2 / 5),
      α ≤ 39 / 50 := by
    intro α hα
    rw [mem_admissibleThresholds_iff, mem_admissibleInitSet_iff] at hα
    rcases hα with ⟨_, _, _, _, u, huF, hadj⟩
    rw [intervalMap_of_mem hx₀] at huF
    have huK : u ∈ intervalSet :=
      intervalMap_isClosedBoundedMapOn.subset hx₀ (intervalMap_of_mem hx₀ ▸ huF)
    rw [WeightedDigraph.levelCut_adj, intervalDigraph_grade_of_mem hx₀ huK] at hadj
    linarith [hadj.2, huF.1]
  have hbdd : BddAbove
      (admissibleThresholds 2 intervalDigraph intervalSet intervalRate intervalMap (2 / 5)) :=
    ⟨1, fun _ hα ↦ by rw [mem_admissibleThresholds_iff] at hα; exact hα.1.2⟩
  refine ⟨le_antisymm (csSup_le ⟨39 / 50, hmem78⟩ hub) (le_csSup hbdd hmem78), hmem78⟩

/-- Left-endpoint orbit $x_0 = 2/5$, $x_{n+1} = x_n^2 / 4$ in Example `\label{ex:interval}`. -/
noncomputable def intervalOrbit : ℕ → ℝ
  | 0 => 2 / 5
  | n + 1 => (intervalOrbit n) ^ 2 / 4

/-- **Grade-adaptive acceleration in Example `\label{ex:interval}`**: along the left-endpoint
selection orbit $x_0 = 0.4$, $x_{n+1} = x_n^2 / 4$, the realized grades ascend from
$g_1 = 0.78$ to $g_2 = 0.9798$, making the grade-adaptive envelope strictly sharper than the
single-threshold envelope at $\alpha^\ast = 0.78$. -/
theorem intervalEx_orbit_adaptive :
    (∀ n, intervalOrbit n ∈ intervalSet) ∧
    (∀ n, intervalOrbit (n + 1) ∈ intervalMap (intervalOrbit n)) ∧
    (∀ n, (intervalDigraph.levelCut (39 / 50)).Adj (intervalOrbit n) (intervalOrbit (n + 1))) ∧
    intervalDigraph.grade (intervalOrbit 0) (intervalOrbit 1) = 39 / 50 ∧
    intervalDigraph.grade (intervalOrbit 1) (intervalOrbit 2) = 4899 / 5000 ∧
    (∏ k ∈ Finset.Icc 1 2,
      intervalRate (intervalDigraph.grade (intervalOrbit (k - 1)) (intervalOrbit k))) *
      BMetric.sqDist (intervalOrbit 0) (intervalOrbit 1) <
      intervalRate (39 / 50) ^ 2 * BMetric.sqDist (intervalOrbit 0) (intervalOrbit 1) := by
  have hxK : ∀ n, intervalOrbit n ∈ intervalSet := by
    intro n
    induction n with
    | zero =>
      change (2 / 5 : ℝ) ∈ intervalSet
      exact ⟨by norm_num, by norm_num⟩
    | succ n ih =>
      have h0 : 0 ≤ intervalOrbit n := ih.1
      have h45 : intervalOrbit n ≤ 4 / 5 := ih.2
      change (intervalOrbit n) ^ 2 / 4 ∈ intervalSet
      exact ⟨by nlinarith, by nlinarith⟩
  have hx_decr : ∀ n, intervalOrbit (n + 1) ≤ intervalOrbit n := by
    intro n
    have h0 := (hxK n).1
    have h45 := (hxK n).2
    change (intervalOrbit n) ^ 2 / 4 ≤ intervalOrbit n
    nlinarith
  have hxF : ∀ n, intervalOrbit (n + 1) ∈ intervalMap (intervalOrbit n) := fun n ↦ by
    rw [intervalMap_of_mem (hxK n)]
    have h0 := (hxK n).1
    change (intervalOrbit n) ^ 2 / 4 ∈
      Set.Icc ((intervalOrbit n) ^ 2 / 4) ((intervalOrbit n) ^ 2 / 2)
    exact Set.left_mem_Icc.mpr (by nlinarith)
  have hadj : ∀ n, (intervalDigraph.levelCut (39 / 50)).Adj
      (intervalOrbit n) (intervalOrbit (n + 1)) := by
    intro n
    rw [WeightedDigraph.levelCut_adj, intervalDigraph_grade_of_mem (hxK n) (hxK (n + 1))]
    refine ⟨trivial, ?_⟩
    induction n with
    | zero =>
      have h0 : intervalOrbit 0 = 2 / 5 := rfl
      have h1 : intervalOrbit 1 = (2 / 5) ^ 2 / 4 := rfl
      linarith
    | succ n ih =>
      have h1 := hx_decr (n + 1)
      have h2 := hx_decr n
      linarith
  have hg1 : intervalDigraph.grade (intervalOrbit 0) (intervalOrbit 1) = 39 / 50 := by
    rw [intervalDigraph_grade_of_mem (hxK 0) (hxK 1)]
    have h0 : intervalOrbit 0 = 2 / 5 := rfl
    have h1 : intervalOrbit 1 = (2 / 5) ^ 2 / 4 := rfl
    linarith
  have hg2 : intervalDigraph.grade (intervalOrbit 1) (intervalOrbit 2) = 4899 / 5000 := by
    rw [intervalDigraph_grade_of_mem (hxK 1) (hxK 2)]
    have h0 : intervalOrbit 0 = 2 / 5 := rfl
    have h1 : intervalOrbit 1 = (2 / 5) ^ 2 / 4 := rfl
    have h2 : intervalOrbit 2 = (intervalOrbit 1) ^ 2 / 4 := rfl
    rw [h2, h1]
    norm_num
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  refine ⟨hxK, hxF, hadj, hg1, hg2, ?_⟩
  rw [hIcc2]
  simp only [Finset.mem_singleton, OfNat.one_ne_ofNat,
    not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
  rw [hg1, hg2, intervalRate_of_mem_Ioc ⟨by norm_num, by norm_num⟩,
    intervalRate_of_mem_Ioc ⟨by norm_num, by norm_num⟩, BMetric.sqDist_apply]
  have h0 : intervalOrbit 0 = 2 / 5 := rfl
  have h1 : intervalOrbit 1 = (2 / 5) ^ 2 / 4 := rfl
  rw [h0, h1]
  norm_num

end ExampleInterval

end Papers.arxiv_2610_32240
