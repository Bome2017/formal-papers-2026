module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Chen, Jie Bian, Yulian Wu, Vincent Y.
   F. Tan, "Asymptotically Optimal Best Arm Identification with Fixed-Budget under Differential
   Privacy", arXiv:2610.04600 (v1), https://arxiv.org/abs/2610.04600v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04600.AoPriRun
public import Papers.arxiv_2610_04600.Divergence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Independence.Basic

/-!
# Concentration Radii and Good Events 1, 3, 4, and 5 for `AO-Pri-BAI`

This module formalizes, under standard Lean axioms, the private empirical-mean confidence radii
and Good Events 1, 3, 4, and 5 (together with Corollary I.6) in Appendix I of
`arXiv:2610.04600v1`:

1. **Confidence radii**: `rhoRadius` ($\rho_T(x, \delta)$) and `estRadius` ($r_T(x, \delta)$),
   together with nonnegativity and antitonicity in the pull-count argument $x \ge 0$.
2. **Lemma I.1 — Good Event 1**: uniform concentration of `runPrivMean` around
   the true mean $\theta^*$ across all arms and rounds with probability at least $1 - \delta$ via
   product Bernoulli Hoeffding bounds and dyadic Laplace forest tail bounds.
3. **Lemma I.3 — Good Event 3**: martingale Azuma–Hoeffding concentration of
   arm pull counts around cumulative played weights with probability at least $1 - \delta$, plus
   the forced-exploration $\Omega(t^{1 - \alpha})$ pull-count lower bound past `thresholdT3`.
4. **Lemma I.4 — Good Event 4**: deterministic inclusion
   `goodEvent1 ∩ goodEvent3 ⊆ goodEvent4` showing that the private empirical leader equals
   `bestArm θ_star` for all rounds $t \in \{T_4(T, \delta) + 1, \dots, T\}$.
5. **Lemma I.5 & Corollary I.6 — Good Event 5**: uniform
   log-density-ratio approximation for `finalGibbsDensity` on `paramSpace K` and interior margin
   containment $m_{a, t} \in [3 \xi_{\theta^*}, 1 - 3 \xi_{\theta^*}]$ past `thresholdT5`.

## Main declarations

- `Papers.arxiv_2610_04600.rhoRadius`, `Papers.arxiv_2610_04600.estRadius`,
  `Papers.arxiv_2610_04600.estRadius_nonneg`, `Papers.arxiv_2610_04600.antitoneOn_estRadius`.
- `Papers.arxiv_2610_04600.goodEvent1`, `Papers.arxiv_2610_04600.aoPriMeasure_goodEvent1`,
  `Papers.arxiv_2610_04600.abs_runPrivMean_sub_le_of_goodEvent1`.
- `Papers.arxiv_2610_04600.vRadius`, `Papers.arxiv_2610_04600.goodEvent3`,
  `Papers.arxiv_2610_04600.aoPriMeasure_goodEvent3`, `Papers.arxiv_2610_04600.thresholdT3`,
  `Papers.arxiv_2610_04600.runPullCount_ge_of_goodEvent3`.
- `Papers.arxiv_2610_04600.thresholdN4`, `Papers.arxiv_2610_04600.thresholdT4`,
  `Papers.arxiv_2610_04600.goodEvent4`,
  `Papers.arxiv_2610_04600.goodEvent1_inter_goodEvent3_subset_goodEvent4`.
- `Papers.arxiv_2610_04600.thresholdN5`, `Papers.arxiv_2610_04600.thresholdT5`,
  `Papers.arxiv_2610_04600.goodEvent5`,
  `Papers.arxiv_2610_04600.goodEvent1_inter_goodEvent3_subset_goodEvent5`,
  `Papers.arxiv_2610_04600.goodEvent1_inter_goodEvent3_subset_goodEvent5_of_thresholdT5_le`,
  `Papers.arxiv_2610_04600.runPrivMean_mem_Icc_of_goodEvent1_inter_goodEvent3`,
  `Papers.arxiv_2610_04600.col_goodEvent5`.

## Source correspondence

From `arXiv:2610.04600v1`, `Appendix/good_events_proof.tex` (Appendix I),
lines 690–1183:
- Lemma I.1 (`\label{lem:GE1}`, lines 693–813): `rhoRadius`, `estRadius`, `goodEvent1`,
  `aoPriMeasure_goodEvent1`.
- Lemma I.3 (`\label{lem:GE3}`, lines 834–906): `vRadius`, `goodEvent3`,
  `aoPriMeasure_goodEvent3`, `thresholdT3`, `runPullCount_ge_of_goodEvent3`.
- Lemma I.4 (`\label{lem:GE4}`, lines 909–1010): `thresholdN4`, `thresholdT4`, `goodEvent4`,
  `goodEvent1_inter_goodEvent3_subset_goodEvent4`.
- Lemma I.5 (`\label{lem:GE5}`, lines 1013–1155): `thresholdN5`, `goodEvent5`,
  `goodEvent1_inter_goodEvent3_subset_goodEvent5`.
- Corollary I.6 (`\label{col:GE5}`, lines 1158–1182): `thresholdT5`,
  `runPrivMean_mem_Icc_of_goodEvent1_inter_goodEvent3`, `col_goodEvent5`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_04600

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Confidence Radii (`rhoRadius` and `estRadius`) -/

/-- Clipped empirical-mean confidence radius
$\rho_T(x, \delta) = \sqrt{\frac{\log(4 K T / \delta)}{2 (x + 1)}} +
\frac{\frac{m_T^2}{\varepsilon} \log\bigl(\frac{2 K (2 L_T - 1)}{\delta}\bigr) + 1}{x + 1}$. -/
noncomputable def rhoRadius (K : ℕ) (ε : ℝ) (T : ℕ) (x δ : ℝ) : ℝ :=
  Real.sqrt (Real.log (4 * K * T / δ) / (2 * (x + 1))) +
    (((treeHeight T : ℝ) ^ 2 / ε) *
      Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ) + 1) / (x + 1)

lemma rhoRadius_def (K : ℕ) (ε : ℝ) (T : ℕ) (x δ : ℝ) :
    rhoRadius K ε T x δ =
      Real.sqrt (Real.log (4 * K * T / δ) / (2 * (x + 1))) +
        (((treeHeight T : ℝ) ^ 2 / ε) *
          Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ) + 1) / (x + 1) := rfl

/-- Smoothed private-mean confidence radius
$r_T(x, \delta) = \rho_T(x, \delta) + \frac{1}{x + 2}$. -/
noncomputable def estRadius (K : ℕ) (ε : ℝ) (T : ℕ) (x δ : ℝ) : ℝ :=
  rhoRadius K ε T x δ + 1 / (x + 2)

lemma estRadius_def (K : ℕ) (ε : ℝ) (T : ℕ) (x δ : ℝ) :
    estRadius K ε T x δ = rhoRadius K ε T x δ + 1 / (x + 2) := rfl

private lemma one_le_two_mul_treeLeaves_sub_one (T : ℕ) :
    (1 : ℝ) ≤ 2 * (treeLeaves T : ℝ) - 1 := by
  have hpos : (1 : ℝ) ≤ (treeLeaves T : ℝ) := by exact_mod_cast treeLeaves_pos T
  linarith

private lemma log_four_mul_pos {K T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) : 0 < Real.log (4 * K * T / δ) := by
  have hK' : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hT' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  exact Real.log_pos ((lt_div_iff₀ hδ0).mpr (by nlinarith))

private lemma log_two_mul_pos {K T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) : 0 < Real.log (2 * K * T / δ) := by
  have hK' : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hT' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  exact Real.log_pos ((lt_div_iff₀ hδ0).mpr (by nlinarith))

private lemma log_forest_pos {K : ℕ} (hK : 2 ≤ K) (T : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ) := by
  have hK' : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hL := one_le_two_mul_treeLeaves_sub_one T
  exact Real.log_pos ((lt_div_iff₀ hδ0).mpr (by nlinarith))

private lemma laplaceTerm_nonneg {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) (T : ℕ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ ((treeHeight T : ℝ) ^ 2 / ε) * Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ) :=
  mul_nonneg (div_nonneg (sq_nonneg _) hε.le) (log_forest_pos hK T hδ0 hδ1).le

/-- Lower bound `1 / (x + 1) ≤ rhoRadius K ε T x δ` for $x \ge 0$. -/
theorem one_div_le_rhoRadius {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) (T : ℕ) {x δ : ℝ}
    (hx : 0 ≤ x) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 / (x + 1) ≤ rhoRadius K ε T x δ := by
  rw [rhoRadius_def]
  have hx1 : 0 < x + 1 := by linarith
  have hdiv : 1 / (x + 1) ≤
      (((treeHeight T : ℝ) ^ 2 / ε) *
        Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ) + 1) / (x + 1) :=
    div_le_div_of_nonneg_right (by linarith [laplaceTerm_nonneg hK hε T hδ0 hδ1]) hx1.le
  linarith [Real.sqrt_nonneg (Real.log (4 * K * T / δ) / (2 * (x + 1)))]

/-- Nonnegativity of `rhoRadius K ε T x δ` for $K \ge 2$, $\varepsilon > 0$, $x \ge 0$, and
$\delta \in (0, 1]$. -/
theorem rhoRadius_nonneg {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) (T : ℕ) {x δ : ℝ}
    (hx : 0 ≤ x) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ rhoRadius K ε T x δ :=
  (div_nonneg zero_le_one (by linarith)).trans (one_div_le_rhoRadius hK hε T hx hδ0 hδ1)

/-- Nonnegativity of `estRadius K ε T x δ` for $K \ge 2$, $\varepsilon > 0$, $x \ge 0$, and
$\delta \in (0, 1]$. -/
theorem estRadius_nonneg {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) (T : ℕ) {x δ : ℝ}
    (hx : 0 ≤ x) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ estRadius K ε T x δ := by
  rw [estRadius_def]
  exact add_nonneg (rhoRadius_nonneg hK hε T hx hδ0 hδ1) (div_nonneg zero_le_one (by linarith))

/-- Antitonicity of $x \mapsto \rho_T(x, \delta)$ on $[0, \infty)$. -/
theorem antitoneOn_rhoRadius {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) {T : ℕ} (hT : 1 ≤ T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    AntitoneOn (fun x ↦ rhoRadius K ε T x δ) (Set.Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  rw [Set.mem_Ici] at hx₁ hx₂
  dsimp only
  rw [rhoRadius_def, rhoRadius_def]
  have h1 : Real.sqrt (Real.log (4 * K * T / δ) / (2 * (x₂ + 1))) ≤
      Real.sqrt (Real.log (4 * K * T / δ) / (2 * (x₁ + 1))) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (log_four_mul_pos hK hT hδ0 hδ1).le
      (by linarith) (by linarith))
  have h2 :
      (((treeHeight T : ℝ) ^ 2 / ε) *
        Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ) + 1) / (x₂ + 1) ≤
      (((treeHeight T : ℝ) ^ 2 / ε) *
        Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ) + 1) / (x₁ + 1) :=
    div_le_div_of_nonneg_left (by linarith [laplaceTerm_nonneg hK hε T hδ0 hδ1])
      (by linarith) (by linarith)
  exact add_le_add h1 h2

/-- Antitonicity of $x \mapsto r_T(x, \delta)$ on $[0, \infty)$. -/
theorem antitoneOn_estRadius {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) {T : ℕ} (hT : 1 ≤ T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    AntitoneOn (fun x ↦ estRadius K ε T x δ) (Set.Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  dsimp only
  rw [estRadius_def, estRadius_def]
  have h3 : 1 / (x₂ + 2) ≤ 1 / (x₁ + 2) :=
    div_le_div_of_nonneg_left zero_le_one (by linarith [Set.mem_Ici.mp hx₁]) (by linarith)
  exact add_le_add (antitoneOn_rhoRadius hK hε hT hδ0 hδ1 hx₁ hx₂ hx₁₂) h3

/-! ### 2. Lemma I.1 — Good Event 1 -/

/-- Good Event 1: across all arms $a \in [K]$ and rounds $t \in [T]$,
$|m_{a, t} - \theta^*_a| \le r_T(N_{a, t}, \delta)$. -/
def goodEvent1 (K : ℕ) (ε : ℝ) (θ_star : Fin K → ℝ) (T : ℕ) (δ : ℝ) : Set (AoPriRun K T) :=
  {ω | ∀ a : Fin K, ∀ t ∈ Set.Icc 1 T,
    |runPrivMean ω t a - θ_star a| ≤ estRadius K ε T (runPullCount ω a t) δ}

lemma goodEvent1_def (K : ℕ) (ε : ℝ) (θ_star : Fin K → ℝ) (T : ℕ) (δ : ℝ) :
    goodEvent1 K ε θ_star T δ =
      {ω | ∀ a : Fin K, ∀ t ∈ Set.Icc 1 T,
        |runPrivMean ω t a - θ_star a| ≤ estRadius K ε T (runPullCount ω a t) δ} := rfl

lemma mem_goodEvent1_iff {K : ℕ} {ε : ℝ} {θ_star : Fin K → ℝ} {T : ℕ} {δ : ℝ}
    {ω : AoPriRun K T} :
    ω ∈ goodEvent1 K ε θ_star T δ ↔
      ∀ a : Fin K, ∀ t ∈ Set.Icc 1 T,
        |runPrivMean ω t a - θ_star a| ≤ estRadius K ε T (runPullCount ω a t) δ := Iff.rfl

theorem measurableSet_goodEvent1 (K : ℕ) (ε : ℝ) (θ_star : Fin K → ℝ) (T : ℕ) (δ : ℝ) :
    MeasurableSet (goodEvent1 K ε θ_star T δ) := by
  have heq : goodEvent1 K ε θ_star T δ =
      ⋂ a : Fin K, ⋂ t ∈ Finset.Icc 1 T,
        {ω : AoPriRun K T |
          |runPrivMean ω t a - θ_star a| ≤ estRadius K ε T (runPullCount ω a t) δ} := by
    ext ω; simp only [goodEvent1_def, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc,
      Set.mem_Icc]
  rw [heq]
  refine MeasurableSet.iInter fun a ↦ (Finset.Icc 1 T).measurableSet_biInter fun t _ ↦ ?_
  have hl : Measurable fun ω : AoPriRun K T ↦ |runPrivMean ω t a - θ_star a| :=
    ((measurable_runPrivMean t a).sub measurable_const).norm
  have hr : Measurable fun ω : AoPriRun K T ↦ estRadius K ε T (runPullCount ω a t) δ :=
    (Measurable.of_discrete (f := fun n : ℕ ↦ estRadius K ε T (n : ℝ) δ)).comp
      (measurable_runPullCount a t)
  exact measurableSet_le hl hr

/-- At round $t = 0$, $|m_{a, 0} - \theta^*_a| \le r_T(N_{a, 0}, \delta)$ holds
deterministically. -/
theorem abs_runPrivMean_zero_sub_le {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε)
    {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K) (T : ℕ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (ω : AoPriRun K T) (a : Fin K) :
    |runPrivMean ω 0 a - θ_star a| ≤ estRadius K ε T (runPullCount ω a 0) δ := by
  rw [runPrivMean_zero, runPullCount_zero, Nat.cast_zero, estRadius_def]
  have hθa := mem_paramSpace_iff.mp hθ a
  have habs : |(1 / 2 : ℝ) - θ_star a| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [hθa.2], by linarith [hθa.1]⟩
  linarith [one_div_le_rhoRadius hK hε T le_rfl hδ0 hδ1]

/-- On `goodEvent1`, $|m_{a, t} - \theta^*_a| \le r_T(N_{a, t}, \delta)$ holds for all $t \le T$
(including $t = 0$). -/
theorem abs_runPrivMean_sub_le_of_goodEvent1 {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε)
    {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K) (T : ℕ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) {ω : AoPriRun K T} (hω : ω ∈ goodEvent1 K ε θ_star T δ) {t : ℕ} (ht : t ≤ T)
    (a : Fin K) :
    |runPrivMean ω t a - θ_star a| ≤ estRadius K ε T (runPullCount ω a t) δ := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · exact abs_runPrivMean_zero_sub_le hK hε hθ T hδ0 hδ1 ω a
  · exact mem_goodEvent1_iff.mp hω a t ⟨ht_pos, ht⟩

private def tablePrefixSum {K T : ℕ} (r : RewardTable K T) (a : Fin K) (n : ℕ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < n),
    if r (tableCell a s) then 1 else 0

private lemma card_filter_lt_eq {T n : ℕ} (hn : n ≤ T) :
    (Finset.univ.filter (fun s : Fin T ↦ s.val < n)).card = n :=
  (Finset.card_bij (fun (s : Fin T) _ ↦ s.val)
    (fun _ hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans_le hn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
    (Finset.card_range n)

private lemma runRawSum_mem_Icc {K T : ℕ} (ω : AoPriRun K T) (a : Fin K) (t : ℕ) :
    runRawSum ω a t ∈ Set.Icc 0 (runPullCount ω a t : ℝ) := by
  rw [runRawSum_def]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num, ?_⟩
  calc (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < runPullCount ω a t),
        if runTable ω (tableCell a s) then (1 : ℝ) else 0)
      ≤ ∑ _ ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < runPullCount ω a t), (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    _ = ((Finset.univ.filter (fun s : Fin T ↦ s.val < runPullCount ω a t)).card : ℝ) := by simp
    _ = (runPullCount ω a t : ℝ) := by
        rw [card_filter_lt_eq (runPullCount_le_horizon ω a t)]

private lemma hasSubgaussianMGF_bernoulli_centered {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    HasSubgaussianMGF (fun b : Bool ↦ (if b then (1 : ℝ) else 0) - p) (1 / 4 : ℝ≥0)
      (bernoulliMeasure true false ⟨p, hp⟩) := by
  have hm : AEMeasurable (fun b : Bool ↦ (if b then (1 : ℝ) else 0) - p)
      (bernoulliMeasure true false ⟨p, hp⟩) := Measurable.of_discrete.aemeasurable
  have hbdd : ∀ᵐ b ∂bernoulliMeasure true false ⟨p, hp⟩,
      (if b then (1 : ℝ) else 0) - p ∈ Set.Icc (-p) (1 - p) :=
    ae_of_all _ fun b ↦ by cases b <;> simp
  have hint : ∫ b, ((if b then (1 : ℝ) else 0) - p) ∂bernoulliMeasure true false ⟨p, hp⟩ = 0 := by
    rw [integral_bernoulliMeasure]; simp; ring
  have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm hbdd hint
  have hpar : ((‖(1 - p) - (-p)‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
    ext; simp; norm_num
  rwa [hpar] at hsub

private lemma measureReal_abs_gt_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ)
    {v : ℝ} (hv : 0 ≤ v) :
    μ.real {ω | v < |X ω|} ≤ 2 * Real.exp (-v ^ 2 / (2 * (c : ℝ))) := by
  have hsub : {ω | v < |X ω|} ⊆ {ω | v ≤ X ω} ∪ {ω | v ≤ -X ω} := fun ω (hω : v < |X ω|) ↦ by
    rcases le_abs.mp hω.le with h | h
    · exact Or.inl h
    · exact Or.inr h
  have h1 := hX.measure_ge_le hv
  have h2 : μ.real {ω | v ≤ -X ω} ≤ Real.exp (-v ^ 2 / (2 * (c : ℝ))) := hX.neg.measure_ge_le hv
  calc μ.real {ω | v < |X ω|}
      ≤ μ.real ({ω | v ≤ X ω} ∪ {ω | v ≤ -X ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | v ≤ X ω} + μ.real {ω | v ≤ -X ω} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-v ^ 2 / (2 * (c : ℝ))) := by linarith

private lemma badTable_prob_le {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K) {T : ℕ} (hT : 1 ≤ T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (aoPriMeasure hK ε α β θ_star T).real
      {ω | ¬ ∀ a : Fin K, ∀ n ∈ Finset.Icc 1 T,
        |tablePrefixSum (runTable ω) a n - (n : ℝ) * θ_star a| ≤
          Real.sqrt ((n : ℝ) / 2 * Real.log (4 * K * T / δ))} ≤ δ / 2 := by
  have hθ_Icc : ∀ a, θ_star a ∈ Set.Icc (0 : ℝ) 1 := mem_Icc_of_mem_paramSpace hθ
  let μ_i : Fin (K * T) → Measure Bool := fun idx ↦
    bernoulliMeasure true false ⟨θ_star (finProdFinEquiv.symm idx).1, hθ_Icc _⟩
  let μ_tab : Measure (RewardTable K T) := Measure.pi μ_i
  let g : Fin (K * T) → Bool → ℝ := fun idx b ↦
    (if b then (1 : ℝ) else 0) - θ_star (finProdFinEquiv.symm idx).1
  let X : Fin (K * T) → RewardTable K T → ℝ := fun idx r ↦ g idx (r idx)
  have hindep : iIndepFun X μ_tab := iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable
  have hX_sub : ∀ idx : Fin (K * T), HasSubgaussianMGF (X idx) (1 / 4 : ℝ≥0) μ_tab := fun idx ↦ by
    have hmap : μ_tab.map (Function.eval idx) = μ_i idx := (measurePreserving_eval μ_i idx).map_eq
    have h1 : HasSubgaussianMGF (g idx) (1 / 4 : ℝ≥0) (μ_i idx) :=
      hasSubgaussianMGF_bernoulli_centered (hθ_Icc (finProdFinEquiv.symm idx).1)
    rw [← hmap] at h1
    exact h1.of_map (measurePreserving_eval μ_i idx).measurable.aemeasurable
  let bad : Set (RewardTable K T) :=
    ⋃ a : Fin K, ⋃ n ∈ Finset.Icc 1 T,
      {r | Real.sqrt ((n : ℝ) / 2 * Real.log (4 * K * T / δ)) <
        |tablePrefixSum r a n - (n : ℝ) * θ_star a|}
  have hpre : {ω : AoPriRun K T | ¬ ∀ a : Fin K, ∀ n ∈ Finset.Icc 1 T,
      |tablePrefixSum (runTable ω) a n - (n : ℝ) * θ_star a| ≤
        Real.sqrt ((n : ℝ) / 2 * Real.log (4 * K * T / δ))} = runTable ⁻¹' bad := by
    ext ω; simp only [bad, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc,
      not_forall, not_le, exists_prop]
  rw [hpre, measureReal_def,
    ← Measure.map_apply measurable_runTable bad.toFinite.measurableSet, ← measureReal_def,
    aoPriMeasure_map_runTable hK ε α β hθ_Icc T]
  change μ_tab.real bad ≤ δ / 2
  have hcell : ∀ (a : Fin K) {n : ℕ}, n ∈ Finset.Icc 1 T →
      μ_tab.real {r | Real.sqrt ((n : ℝ) / 2 * Real.log (4 * K * T / δ)) <
        |tablePrefixSum r a n - (n : ℝ) * θ_star a|} ≤ δ / (2 * K * T) := by
    intro a n hn
    obtain ⟨hn1, hnT⟩ := Finset.mem_Icc.mp hn
    let S : Finset (Fin (K * T)) :=
      (Finset.univ.filter (fun s : Fin T ↦ s.val < n)).map
        ⟨tableCell a, fun _ _ h ↦ (tableCell_inj.mp h).2⟩
    have hScard : S.card = n := (Finset.card_map _).trans (card_filter_lt_eq hnT)
    have hsum_eq : ∀ r : RewardTable K T,
        ∑ idx ∈ S, X idx r = tablePrefixSum r a n - (n : ℝ) * θ_star a := fun r ↦ by
      rw [Finset.sum_map]
      change ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < n),
          ((if r (tableCell a s) then (1 : ℝ) else 0) -
            θ_star (finProdFinEquiv.symm (tableCell a s)).1) = _
      simp_rw [finProdFinEquiv_symm_tableCell]
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_filter_lt_eq hnT, nsmul_eq_mul]
      rfl
    have hsum_sub := HasSubgaussianMGF.sum_of_iIndepFun hindep (s := S) fun idx _ ↦ hX_sub idx
    have hc_eq : (∑ _ ∈ S, (1 / 4 : ℝ≥0)) = (n : ℝ≥0) * (1 / 4 : ℝ≥0) := by
      simp [hScard]
    rw [hc_eq] at hsum_sub
    have htail := measureReal_abs_gt_le_of_hasSubgaussianMGF hsum_sub
      (v := Real.sqrt ((n : ℝ) / 2 * Real.log (4 * K * T / δ))) (Real.sqrt_nonneg _)
    simp_rw [hsum_eq] at htail
    refine htail.trans_eq ?_
    have hlog := log_four_mul_pos hK hT hδ0 hδ1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsq : (Real.sqrt ((n : ℝ) / 2 * Real.log (4 * K * T / δ))) ^ 2 =
        (n : ℝ) / 2 * Real.log (4 * K * T / δ) :=
      Real.sq_sqrt (mul_nonneg (by positivity) hlog.le)
    have hden : 2 * (((n : ℝ≥0) * (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ) = (n : ℝ) / 2 := by
      push_cast; ring
    have harg : -((n : ℝ) / 2 * Real.log (4 * K * T / δ)) / ((n : ℝ) / 2) =
        -Real.log (4 * K * T / δ) := by
      field_simp [hn_pos.ne']
    have h4KT_pos : (0 : ℝ) < 4 * K * T / δ := by positivity
    rw [hsq, hden, harg, Real.exp_neg, Real.exp_log h4KT_pos, inv_div]
    ring
  calc μ_tab.real bad
      ≤ ∑ a : Fin K, μ_tab.real (⋃ n ∈ Finset.Icc 1 T,
          {r | Real.sqrt ((n : ℝ) / 2 * Real.log (4 * K * T / δ)) <
            |tablePrefixSum r a n - (n : ℝ) * θ_star a|}) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin K, ∑ n ∈ Finset.Icc 1 T, (δ / (2 * K * T)) :=
        Finset.sum_le_sum fun a _ ↦ (measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun n hn ↦ hcell a hn)
    _ = δ / 2 := by
        have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcard : (Finset.Icc 1 T).card = T := by simp [Nat.card_Icc]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard, nsmul_eq_mul]
        field_simp [hK0, hT0]

private lemma badNoise_prob_le {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε)
    (α : ℝ) (β : ℕ → ℝ) (θ_star : Fin K → ℝ) (T : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (aoPriMeasure hK ε α β θ_star T).real
      {ω | ¬ ∀ p : ForestIdx K T,
        |runNoise ω p| ≤
          laplaceScale ε T * Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ)} ≤ δ / 2 := by
  set L := Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ)
  set τ := laplaceScale ε T * L
  have hb : 0 < laplaceScale ε T := laplaceScale_pos hε T
  have hL : 0 < L := log_forest_pos hK T hδ0 hδ1
  have hτ : 0 < τ := mul_pos hb hL
  let bad : Set (ForestIdx K T → ℝ) := ⋃ p : ForestIdx K T, {z | τ < |z p|}
  have hbad_meas : MeasurableSet bad :=
    MeasurableSet.iUnion fun p ↦ measurableSet_lt measurable_const (measurable_pi_apply p).norm
  have hpre : {ω : AoPriRun K T | ¬ ∀ p : ForestIdx K T, |runNoise ω p| ≤ τ} =
      runNoise ⁻¹' bad := by ext ω; simp [bad]
  rw [hpre, measureReal_def, ← Measure.map_apply measurable_runNoise hbad_meas, ← measureReal_def,
    aoPriMeasure_map_runNoise hK hε α β θ_star T]
  let ν := InformationTheory.laplacePiMeasure (0 : ForestIdx K T → ℝ) (laplaceScale ε T)
  have hprob_lap : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 (laplaceScale ε T)) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have hnode : ∀ p : ForestIdx K T,
      ν.real {z | τ < |z p|} ≤ δ / (2 * K * (2 * (treeLeaves T : ℝ) - 1)) := fun p ↦ by
    have hp_eq : {z : ForestIdx K T → ℝ | τ < |z p|} = (Function.eval p) ⁻¹' {x : ℝ | τ < |x|} :=
      rfl
    have hmeas_x : MeasurableSet {x : ℝ | τ < |x|} :=
      measurableSet_lt measurable_const measurable_id.norm
    rw [hp_eq, measureReal_def, ← Measure.map_apply (measurable_pi_apply p) hmeas_x,
      ← measureReal_def, InformationTheory.laplacePiMeasure_map_eval hb 0 p]
    have hsub : {x : ℝ | τ < |x|} ⊆ Set.Ioi τ ∪ Set.Iic (-τ) := fun x (hx : τ < |x|) ↦ by
      rcases lt_abs.mp hx with h | h
      · exact Or.inl h
      · exact Or.inr (Set.mem_Iic.mpr (by linarith))
    have hIoi := TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb (μ := 0) hτ.le
    have hIic := TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hb (μ := 0)
      (x := -τ) (by linarith)
    have harg1 : -(τ - 0) / laplaceScale ε T = -L := by
      dsimp only [τ]; field_simp [hb.ne']; ring
    have harg2 : (-τ - 0) / laplaceScale ε T = -L := by
      dsimp only [τ]; field_simp [hb.ne']; ring
    have hpos_arg : 0 < 2 * (K : ℝ) * (2 * (treeLeaves T : ℝ) - 1) / δ := by
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have := one_le_two_mul_treeLeaves_sub_one T
      positivity
    calc (TauCeti.Probability.laplaceMeasure 0 (laplaceScale ε T)).real {x : ℝ | τ < |x|}
        ≤ (TauCeti.Probability.laplaceMeasure 0 (laplaceScale ε T)).real
            (Set.Ioi τ ∪ Set.Iic (-τ)) := measureReal_mono hsub
      _ ≤ (TauCeti.Probability.laplaceMeasure 0 (laplaceScale ε T)).real (Set.Ioi τ) +
          (TauCeti.Probability.laplaceMeasure 0 (laplaceScale ε T)).real (Set.Iic (-τ)) :=
            measureReal_union_le _ _
      _ = Real.exp (-L) := by rw [hIoi, hIic, harg1, harg2]; ring
      _ = δ / (2 * K * (2 * (treeLeaves T : ℝ) - 1)) := by
            dsimp only [L]
            rw [Real.exp_neg, Real.exp_log hpos_arg, inv_div]
  calc ν.real bad
      ≤ ∑ p : ForestIdx K T, ν.real {z | τ < |z p|} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : ForestIdx K T, (δ / (2 * K * (2 * (treeLeaves T : ℝ) - 1))) :=
        Finset.sum_le_sum fun p _ ↦ hnode p
    _ = δ / 2 := by
        have hL_pos : 1 ≤ treeLeaves T := treeLeaves_pos T
        have hcard : (Fintype.card (ForestIdx K T) : ℝ) =
            (K : ℝ) * (2 * (treeLeaves T : ℝ) - 1) := by
          rw [Fintype.card_prod, Fintype.card_fin, card_treeNode_treeDepth, Nat.cast_mul,
            Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hL0 : 2 * (treeLeaves T : ℝ) - 1 ≠ 0 := by
          linarith [one_le_two_mul_treeLeaves_sub_one T]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        field_simp [hK0, hL0]

/-- Under `aoPriMeasure hK ε α β θ_star T`, `goodEvent1 K ε θ_star T δ` holds with probability at
least $1 - \delta$. -/
theorem aoPriMeasure_goodEvent1 {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε)
    (α : ℝ) (β : ℕ → ℝ) {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K) (T : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (aoPriMeasure hK ε α β θ_star T).real (goodEvent1 K ε θ_star T δ) := by
  by_cases hδ1 : 1 ≤ δ
  · linarith [measureReal_nonneg (μ := aoPriMeasure hK ε α β θ_star T)
      (s := goodEvent1 K ε θ_star T δ)]
  push Not at hδ1
  rcases Nat.eq_zero_or_pos T with hT0 | hT_pos
  · have huniv : goodEvent1 K ε θ_star T δ = Set.univ := by
      ext ω; simp [goodEvent1_def, hT0]
    rw [huniv, probReal_univ]; linarith
  have hT : 1 ≤ T := hT_pos
  let B₁ : Set (AoPriRun K T) :=
    {ω | ¬ ∀ a : Fin K, ∀ n ∈ Finset.Icc 1 T,
      |tablePrefixSum (runTable ω) a n - (n : ℝ) * θ_star a| ≤
        Real.sqrt ((n : ℝ) / 2 * Real.log (4 * K * T / δ))}
  let B₂ : Set (AoPriRun K T) :=
    {ω | ¬ ∀ p : ForestIdx K T,
      |runNoise ω p| ≤
        laplaceScale ε T * Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ)}
  have hcompl_sub : (goodEvent1 K ε θ_star T δ)ᶜ ⊆ B₁ ∪ B₂ := by
    intro ω hnot
    by_contra hgood
    rw [Set.mem_union, not_or] at hgood
    obtain ⟨h1, h2⟩ := hgood
    rw [Set.mem_ofPred_eq, not_not] at h1 h2
    refine hnot (mem_goodEvent1_iff.mpr fun a t ht ↦ ?_)
    set n := runPullCount ω a t
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · rw [runPrivMean_eq_privMeanEst ω ht.2 a]
      change |privMeanEst (runNoisySum ω a t) n - θ_star a| ≤ estRadius K ε T (n : ℝ) δ
      rw [hn0, privMeanEst_def, ite_eq_left rfl, Nat.cast_zero, estRadius_def]
      have hθa := mem_paramSpace_iff.mp hθ a
      have habs : |(1 / 2 : ℝ) - θ_star a| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [hθa.2], by linarith [hθa.1]⟩
      linarith [one_div_le_rhoRadius hK hε T le_rfl hδ hδ1.le]
    · have hn_mem : n ∈ Finset.Icc 1 T :=
        Finset.mem_Icc.mpr ⟨hn_pos, runPullCount_le_horizon ω a t⟩
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hraw_conc : |runRawSum ω a t - (n : ℝ) * θ_star a| / ((n : ℝ) + 1) ≤
          Real.sqrt (Real.log (4 * K * T / δ) / (2 * ((n : ℝ) + 1))) := by
        have htable := h1 a n hn_mem
        have hraw_eq : tablePrefixSum (runTable ω) a n = runRawSum ω a t := rfl
        rw [hraw_eq] at htable
        have hlog_nn := (log_four_mul_pos hK hT hδ hδ1.le).le
        calc |runRawSum ω a t - (n : ℝ) * θ_star a| / ((n : ℝ) + 1)
            ≤ Real.sqrt ((n : ℝ) / 2 * Real.log (4 * K * T / δ)) / ((n : ℝ) + 1) :=
              div_le_div_of_nonneg_right htable hn1_pos.le
          _ = Real.sqrt (((n : ℝ) / 2 * Real.log (4 * K * T / δ)) / ((n : ℝ) + 1) ^ 2) := by
              rw [Real.sqrt_div (mul_nonneg (by positivity) hlog_nn), Real.sqrt_sq hn1_pos.le]
          _ ≤ Real.sqrt (Real.log (4 * K * T / δ) / (2 * ((n : ℝ) + 1))) := by
              refine Real.sqrt_le_sqrt ?_
              rw [show ((n : ℝ) / 2 * Real.log (4 * K * T / δ)) / ((n : ℝ) + 1) ^ 2 =
                (Real.log (4 * K * T / δ) / (2 * ((n : ℝ) + 1))) * ((n : ℝ) / ((n : ℝ) + 1)) by
                  field_simp [hn1_pos.ne']]
              exact mul_le_of_le_one_right (div_nonneg hlog_nn (by positivity))
                ((div_le_one hn1_pos).mpr (by linarith))
      have hnoise_conc : |clipToCount (runNoisySum ω a t) n - runRawSum ω a t| ≤
          ((treeHeight T : ℝ) ^ 2 / ε) *
            Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ) := by
        have hclip_raw : clipToCount (runRawSum ω a t) n = runRawSum ω a t :=
          clipToCount_of_mem_Icc (runRawSum_mem_Icc ω a t)
        have hdiff : runNoisySum ω a t - runRawSum ω a t =
            ∑ u ∈ prefixNodes (treeDepth T) n, runNoise ω (a, u) := by
          linarith [runNoisySum_eq_runRawSum_add_noise ω a t]
        have hτ_nn : 0 ≤ laplaceScale ε T *
            Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ) :=
          mul_nonneg (laplaceScale_pos hε T).le (log_forest_pos hK T hδ hδ1.le).le
        have hcard_le : ((prefixNodes (treeDepth T) n).card : ℝ) ≤ (treeHeight T : ℝ) := by
          exact_mod_cast card_prefixNodes_treeDepth_le T n
        calc |clipToCount (runNoisySum ω a t) n - runRawSum ω a t|
            = |clipToCount (runNoisySum ω a t) n - clipToCount (runRawSum ω a t) n| := by
              rw [hclip_raw]
          _ ≤ |runNoisySum ω a t - runRawSum ω a t| := abs_clipToCount_sub_le _ _ n
          _ = |∑ u ∈ prefixNodes (treeDepth T) n, runNoise ω (a, u)| := by rw [hdiff]
          _ ≤ ∑ u ∈ prefixNodes (treeDepth T) n, |runNoise ω (a, u)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ prefixNodes (treeDepth T) n,
              laplaceScale ε T * Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ) :=
              Finset.sum_le_sum fun u _ ↦ h2 (a, u)
          _ = ((prefixNodes (treeDepth T) n).card : ℝ) *
              (laplaceScale ε T * Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ)) := by simp
          _ ≤ (treeHeight T : ℝ) *
              (laplaceScale ε T * Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ)) :=
              mul_le_mul_of_nonneg_right hcard_le hτ_nn
          _ = ((treeHeight T : ℝ) ^ 2 / ε) *
              Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ) := by
              rw [laplaceScale_def]; ring
      have hclipped : |clippedPrivEmpMean (runNoisySum ω a t) n - θ_star a| ≤
          rhoRadius K ε T (n : ℝ) δ := by
        have hdecomp : clippedPrivEmpMean (runNoisySum ω a t) n - θ_star a =
            (clipToCount (runNoisySum ω a t) n - runRawSum ω a t) / ((n : ℝ) + 1) +
              ((runRawSum ω a t - (n : ℝ) * θ_star a) / ((n : ℝ) + 1) -
                θ_star a / ((n : ℝ) + 1)) := by
          rw [clippedPrivEmpMean_def]; field_simp [hn1_pos.ne']; ring
        have hθa := mem_paramSpace_iff.mp hθ a
        have hbias : |-(θ_star a / ((n : ℝ) + 1))| ≤ 1 / ((n : ℝ) + 1) := by
          rw [abs_neg, abs_of_pos (div_pos hθa.1 hn1_pos)]
          exact div_le_div_of_nonneg_right hθa.2.le hn1_pos.le
        have htri1 := abs_add_le
          ((clipToCount (runNoisySum ω a t) n - runRawSum ω a t) / ((n : ℝ) + 1))
          ((runRawSum ω a t - (n : ℝ) * θ_star a) / ((n : ℝ) + 1) - θ_star a / ((n : ℝ) + 1))
        have htri2 := abs_add_le ((runRawSum ω a t - (n : ℝ) * θ_star a) / ((n : ℝ) + 1))
          (-(θ_star a / ((n : ℝ) + 1)))
        rw [← sub_eq_add_neg] at htri2
        rw [abs_div, abs_of_pos hn1_pos] at htri1 htri2
        have hlap_div :
            (|clipToCount (runNoisySum ω a t) n - runRawSum ω a t| + 1) / ((n : ℝ) + 1) ≤
            (((treeHeight T : ℝ) ^ 2 / ε) *
              Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ) + 1) / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right (by linarith) hn1_pos.le
        rw [hdecomp, rhoRadius_def]
        linarith [show |clipToCount (runNoisySum ω a t) n - runRawSum ω a t| / ((n : ℝ) + 1) +
            1 / ((n : ℝ) + 1) =
            (|clipToCount (runNoisySum ω a t) n - runRawSum ω a t| + 1) / ((n : ℝ) + 1) by ring]
      rw [runPrivMean_eq_privMeanEst ω ht.2 a, estRadius_def]
      have hsm := abs_privMeanEst_sub_clippedPrivEmpMean_le (runNoisySum ω a t) n
      linarith [abs_sub_le (privMeanEst (runNoisySum ω a t) n)
        (clippedPrivEmpMean (runNoisySum ω a t) n) (θ_star a)]
  have hcompl_le : (aoPriMeasure hK ε α β θ_star T).real (goodEvent1 K ε θ_star T δ)ᶜ ≤ δ := by
    calc (aoPriMeasure hK ε α β θ_star T).real (goodEvent1 K ε θ_star T δ)ᶜ
        ≤ (aoPriMeasure hK ε α β θ_star T).real (B₁ ∪ B₂) := measureReal_mono hcompl_sub
      _ ≤ (aoPriMeasure hK ε α β θ_star T).real B₁ +
          (aoPriMeasure hK ε α β θ_star T).real B₂ := measureReal_union_le _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add (badTable_prob_le hK ε α β hθ hT hδ hδ1.le)
            (badNoise_prob_le hK hε α β θ_star T hδ hδ1.le)
      _ = δ := by ring
  have hprob := probReal_compl_eq_one_sub (μ := aoPriMeasure hK ε α β θ_star T)
    (measurableSet_goodEvent1 K ε θ_star T δ)
  linarith

/-! ### 3. Lemma I.3 — Good Event 3 -/

/-- Martingale pull-count concentration radius
$v_T(t, \delta) = \sqrt{\frac{t}{2} \log\bigl(\frac{2 K T}{\delta}\bigr)}$. -/
noncomputable def vRadius (K T t : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt ((t : ℝ) / 2 * Real.log (2 * K * T / δ))

lemma vRadius_def (K T t : ℕ) (δ : ℝ) :
    vRadius K T t δ = Real.sqrt ((t : ℝ) / 2 * Real.log (2 * K * T / δ)) := rfl

theorem vRadius_nonneg (K T t : ℕ) (δ : ℝ) : 0 ≤ vRadius K T t δ := Real.sqrt_nonneg _

/-- Good Event 3: across all arms $a \in [K]$ and rounds $t \in [T]$,
$|N_{a, t} - \sum_{s = 1}^t \hat{\lambda}_{s, a}| \le v_T(t, \delta)$. -/
def goodEvent3 (K : ℕ) [NeZero K] (ε α : ℝ) (T : ℕ) (δ : ℝ) : Set (AoPriRun K T) :=
  {ω | ∀ a : Fin K, ∀ t ∈ Set.Icc 1 T,
    |(runPullCount ω a t : ℝ) - ∑ s ∈ Finset.range t, runPlayedWeight ε α ω s a| ≤
      vRadius K T t δ}

lemma goodEvent3_def (K : ℕ) [NeZero K] (ε α : ℝ) (T : ℕ) (δ : ℝ) :
    goodEvent3 K ε α T δ =
      {ω | ∀ a : Fin K, ∀ t ∈ Set.Icc 1 T,
        |(runPullCount ω a t : ℝ) - ∑ s ∈ Finset.range t, runPlayedWeight ε α ω s a| ≤
          vRadius K T t δ} := rfl

lemma mem_goodEvent3_iff {K : ℕ} [NeZero K] {ε α : ℝ} {T : ℕ} {δ : ℝ} {ω : AoPriRun K T} :
    ω ∈ goodEvent3 K ε α T δ ↔
      ∀ a : Fin K, ∀ t ∈ Set.Icc 1 T,
        |(runPullCount ω a t : ℝ) - ∑ s ∈ Finset.range t, runPlayedWeight ε α ω s a| ≤
          vRadius K T t δ := Iff.rfl

theorem measurableSet_goodEvent3 (K : ℕ) [NeZero K] (ε α : ℝ) (T : ℕ) (δ : ℝ) :
    MeasurableSet (goodEvent3 K ε α T δ) := by
  have heq : goodEvent3 K ε α T δ =
      ⋂ a : Fin K, ⋂ t ∈ Finset.Icc 1 T,
        {ω : AoPriRun K T |
          |(runPullCount ω a t : ℝ) - ∑ s ∈ Finset.range t, runPlayedWeight ε α ω s a| ≤
            vRadius K T t δ} := by
    ext ω; simp only [goodEvent3_def, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc,
      Set.mem_Icc]
  rw [heq]
  refine MeasurableSet.iInter fun a ↦ (Finset.Icc 1 T).measurableSet_biInter fun t _ ↦ ?_
  have hl : Measurable fun ω : AoPriRun K T ↦
      |(runPullCount ω a t : ℝ) - ∑ s ∈ Finset.range t, runPlayedWeight ε α ω s a| :=
    (((measurable_from_top (α := ℕ)).comp (measurable_runPullCount a t)).sub
      (Finset.measurable_sum _ fun s _ ↦ measurable_runPlayedWeight ε α s a)).norm
  exact measurableSet_le hl measurable_const

/-- Under `aoPriMeasure hK ε α β θ_star T`, `goodEvent3 K ε α T δ` holds with probability at
least $1 - \delta$. -/
theorem aoPriMeasure_goodEvent3 {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (θ_star : Fin K → ℝ) (T : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (aoPriMeasure hK ε α β θ_star T).real (goodEvent3 K ε α T δ) := by
  by_cases hδ1 : 1 ≤ δ
  · linarith [measureReal_nonneg (μ := aoPriMeasure hK ε α β θ_star T)
      (s := goodEvent3 K ε α T δ)]
  push Not at hδ1
  rcases Nat.eq_zero_or_pos T with hT0 | hT_pos
  · have huniv : goodEvent3 K ε α T δ = Set.univ := by ext ω; simp [goodEvent3_def, hT0]
    rw [huniv, probReal_univ]; linarith
  have hT : 1 ≤ T := hT_pos
  set P := aoPriMeasure hK ε α β θ_star T
  have hcell : ∀ (a : Fin K) {t : ℕ}, t ∈ Finset.Icc 1 T →
      P.real {ω | vRadius K T t δ <
        |(runPullCount ω a t : ℝ) - ∑ s ∈ Finset.range t, runPlayedWeight ε α ω s a|} ≤
          δ / (K * T) := by
    intro a t ht
    obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
    have hsub := hasSubgaussianMGF_pullCount_sub_playedWeight hK ε α β θ_star htT a
    have htail := measureReal_abs_gt_le_of_hasSubgaussianMGF hsub (vRadius_nonneg K T t δ)
    refine htail.trans_eq ?_
    have hlog := log_two_mul_pos hK hT hδ hδ1.le
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    have hsq : (vRadius K T t δ) ^ 2 = (t : ℝ) / 2 * Real.log (2 * K * T / δ) := by
      rw [vRadius_def]; exact Real.sq_sqrt (mul_nonneg (by positivity) hlog.le)
    have hden : 2 * (((t : ℝ≥0) * (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ) = (t : ℝ) / 2 := by
      push_cast; ring
    have harg : -((t : ℝ) / 2 * Real.log (2 * K * T / δ)) / ((t : ℝ) / 2) =
        -Real.log (2 * K * T / δ) := by
      field_simp [ht_pos.ne']
    have h2KT_pos : (0 : ℝ) < 2 * K * T / δ := by positivity
    rw [hsq, hden, harg, Real.exp_neg, Real.exp_log h2KT_pos, inv_div]
    ring
  have hcompl_eq : (goodEvent3 K ε α T δ)ᶜ =
      ⋃ a : Fin K, ⋃ t ∈ Finset.Icc 1 T,
        {ω | vRadius K T t δ <
          |(runPullCount ω a t : ℝ) - ∑ s ∈ Finset.range t, runPlayedWeight ε α ω s a|} := by
    ext ω; simp only [goodEvent3_def, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_Icc, Set.mem_Icc, not_forall, not_le, exists_prop]
  have hcompl_le : P.real (goodEvent3 K ε α T δ)ᶜ ≤ δ := by
    rw [hcompl_eq]
    calc P.real (⋃ a : Fin K, ⋃ t ∈ Finset.Icc 1 T,
            {ω | vRadius K T t δ <
              |(runPullCount ω a t : ℝ) - ∑ s ∈ Finset.range t, runPlayedWeight ε α ω s a|})
        ≤ ∑ a : Fin K, P.real (⋃ t ∈ Finset.Icc 1 T,
            {ω | vRadius K T t δ <
              |(runPullCount ω a t : ℝ) - ∑ s ∈ Finset.range t, runPlayedWeight ε α ω s a|}) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin K, ∑ t ∈ Finset.Icc 1 T, (δ / (K * T)) :=
          Finset.sum_le_sum fun a _ ↦ (measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun t ht ↦ hcell a ht)
      _ = δ := by
          have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hcard : (Finset.Icc 1 T).card = T := by simp [Nat.card_Icc]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard, nsmul_eq_mul]
          field_simp [hK0, hT0]
  have hprob := probReal_compl_eq_one_sub (μ := P) (measurableSet_goodEvent3 K ε α T δ)
  linarith

/-- Burn-in threshold
$T_3(T, \delta) =
\max\bigl\{4, \bigl\lceil (8 K^2 (1 - \alpha)^2 \log(2 K T / \delta))^{1 / (1 - 2\alpha)}
\bigr\rceil\bigr\}$. -/
noncomputable def thresholdT3 (K : ℕ) (α : ℝ) (T : ℕ) (δ : ℝ) : ℕ :=
  max 4 ⌈(8 * (K : ℝ) ^ 2 * (1 - α) ^ 2 * Real.log (2 * K * T / δ)) ^ (1 / (1 - 2 * α))⌉₊

lemma thresholdT3_def (K : ℕ) (α : ℝ) (T : ℕ) (δ : ℝ) :
    thresholdT3 K α T δ =
      max 4 ⌈(8 * (K : ℝ) ^ 2 * (1 - α) ^ 2 * Real.log (2 * K * T / δ)) ^ (1 / (1 - 2 * α))⌉₊ :=
  rfl

theorem four_le_thresholdT3 (K : ℕ) (α : ℝ) (T : ℕ) (δ : ℝ) :
    4 ≤ thresholdT3 K α T δ := le_max_left _ _

private lemma rpow_one_sub_sub_one_div_le_sum_rpow_neg {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (t : ℕ) :
    ((t : ℝ) ^ (1 - α) - 1) / (1 - α) ≤ ∑ s ∈ Finset.range t, ((s : ℝ) + 1) ^ (-α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hstep : ∀ s : ℕ,
      (((s + 1 : ℕ) : ℝ) + 1) ^ (1 - α) - ((s : ℝ) + 1) ^ (1 - α) ≤
        (1 - α) * ((s : ℝ) + 1) ^ (-α) := fun s ↦ by
    set a := (s : ℝ) + 1
    have ha : 1 ≤ a := by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) s]
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - α)) (Set.Icc a (a + 1)) := fun x hx ↦
      (Real.hasDerivAt_rpow_const (p := 1 - α)
        (Or.inl (by linarith [hx.1] : x ≠ 0))).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo a (a + 1),
        HasDerivAt (fun x : ℝ ↦ x ^ (1 - α)) ((1 - α) * x ^ (-α)) x := fun x hx ↦ by
      simpa [show 1 - α - 1 = -α by ring] using
        Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl (by linarith [hx.1] : x ≠ 0))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 - α))
      (fun x : ℝ ↦ (1 - α) * x ^ (-α)) (by linarith) hcont hderiv
    have hc_le : c ^ (-α) ≤ a ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hc.1.le (neg_nonpos.mpr hα.1.le)
    have hdiff : (a + 1) ^ (1 - α) - a ^ (1 - α) = (1 - α) * c ^ (-α) := by
      have : (a + 1) - a = 1 := by ring
      rw [this, div_one] at hslope
      exact hslope.symm
    have hcast : ((s + 1 : ℕ) : ℝ) + 1 = a + 1 := by dsimp only [a]; push_cast; ring
    rw [hcast, hdiff]
    exact mul_le_mul_of_nonneg_left hc_le h1α.le
  have htel := Finset.sum_range_sub (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (1 - α)) t
  have hsum_le : ((t : ℝ) + 1) ^ (1 - α) - 1 ≤
      (1 - α) * ∑ s ∈ Finset.range t, ((s : ℝ) + 1) ^ (-α) := by
    calc ((t : ℝ) + 1) ^ (1 - α) - 1
        = ((t : ℝ) + 1) ^ (1 - α) - ((0 : ℕ) + 1 : ℝ) ^ (1 - α) := by simp
      _ = ∑ s ∈ Finset.range t,
            ((((s + 1 : ℕ) : ℝ) + 1) ^ (1 - α) - ((s : ℝ) + 1) ^ (1 - α)) := htel.symm
      _ ≤ ∑ s ∈ Finset.range t, (1 - α) * ((s : ℝ) + 1) ^ (-α) :=
            Finset.sum_le_sum fun s _ ↦ hstep s
      _ = (1 - α) * ∑ s ∈ Finset.range t, ((s : ℝ) + 1) ^ (-α) := (Finset.mul_sum _ _ _).symm
  have ht_le : (t : ℝ) ^ (1 - α) ≤ ((t : ℝ) + 1) ^ (1 - α) :=
    Real.rpow_le_rpow (Nat.cast_nonneg t) (by linarith) h1α.le
  exact (div_le_iff₀ h1α).mpr (by linarith)

/-- For $\alpha \in (0, 1 / 2)$, on `goodEvent3`, every round $t \in \{T_3(T, \delta), \dots, T\}$
satisfies $N_{a, t} \ge \frac{t^{1 - \alpha} - 1}{2 K (1 - \alpha)}$. -/
theorem runPullCount_ge_of_goodEvent3 {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) {ω : AoPriRun K T} (hω : ω ∈ goodEvent3 K ε α T δ) {t : ℕ}
    (ht : t ∈ Set.Icc (thresholdT3 K α T δ) T) (a : Fin K) :
    ((t : ℝ) ^ (1 - α) - 1) / (2 * K * (1 - α)) ≤ (runPullCount ω a t : ℝ) := by
  have ht4 : 4 ≤ t := (four_le_thresholdT3 K α T δ).trans ht.1
  have ht1 : 1 ≤ t := by omega
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have h12α : 0 < 1 - 2 * α := by linarith [hα.2]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hconc := mem_goodEvent3_iff.mp hω a t ⟨ht1, ht.2⟩
  have hplay_ge : ((t : ℝ) ^ (1 - α) - 1) / ((K : ℝ) * (1 - α)) ≤
      ∑ s ∈ Finset.range t, runPlayedWeight ε α ω s a := by
    have hterm : ∀ s ∈ Finset.range t,
        ((s : ℝ) + 1) ^ (-α) / (K : ℝ) ≤ runPlayedWeight ε α ω s a := fun s _ ↦ by
      rw [runPlayedWeight_def]
      have hgam := explorationGamma_div_le_playedWeight α (s + 1)
        (isProbDist_runAdaWeight ε ω s).nonneg a
      rwa [explorationGamma_eq_rpow hα.1.le (Nat.le_add_left 1 s), Nat.cast_add, Nat.cast_one]
        at hgam
    calc ((t : ℝ) ^ (1 - α) - 1) / ((K : ℝ) * (1 - α))
        = (((t : ℝ) ^ (1 - α) - 1) / (1 - α)) / (K : ℝ) := by rw [mul_comm (K : ℝ), ← div_div]
      _ ≤ (∑ s ∈ Finset.range t, ((s : ℝ) + 1) ^ (-α)) / (K : ℝ) :=
            div_le_div_of_nonneg_right
              (rpow_one_sub_sub_one_div_le_sum_rpow_neg ⟨hα.1, by linarith [hα.2]⟩ t) hK_pos.le
      _ = ∑ s ∈ Finset.range t, ((s : ℝ) + 1) ^ (-α) / (K : ℝ) := Finset.sum_div _ _ _
      _ ≤ ∑ s ∈ Finset.range t, runPlayedWeight ε α ω s a := Finset.sum_le_sum hterm
  have htwo_le : (2 : ℝ) ≤ (t : ℝ) ^ (1 - α) := by
    have h4_eq : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := h4_eq
      _ ≤ (4 : ℝ) ^ (1 - α) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hα.2])
      _ ≤ (t : ℝ) ^ (1 - α) := Real.rpow_le_rpow (by norm_num) (Nat.ofNat_le_cast.mpr ht4) h1α.le
  set A := 8 * (K : ℝ) ^ 2 * (1 - α) ^ 2 * Real.log (2 * K * T / δ)
  have hlog : 0 < Real.log (2 * K * T / δ) := log_two_mul_pos hK hT hδ0 hδ1
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  have hceil : A ^ (1 / (1 - 2 * α)) ≤ (t : ℝ) := by
    have hle : ⌈A ^ (1 / (1 - 2 * α))⌉₊ ≤ t := (le_max_right _ _).trans ht.1
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hle)
  have hA_le : A ≤ (t : ℝ) ^ (1 - 2 * α) := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hA_nn _) hceil h12α.le
    rwa [← Real.rpow_mul hA_nn, one_div_mul_cancel h12α.ne', Real.rpow_one] at hr
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hsq_le : (2 * vRadius K T t δ * (2 * (K : ℝ) * (1 - α))) ^ 2 ≤
      ((t : ℝ) ^ (1 - α)) ^ 2 := by
    have hlhs : (2 * vRadius K T t δ * (2 * (K : ℝ) * (1 - α))) ^ 2 = (t : ℝ) * A := by
      have hv2 : (vRadius K T t δ) ^ 2 = (t : ℝ) / 2 * Real.log (2 * K * T / δ) := by
        rw [vRadius_def]; exact Real.sq_sqrt (mul_nonneg (by positivity) hlog.le)
      calc (2 * vRadius K T t δ * (2 * (K : ℝ) * (1 - α))) ^ 2
          = (vRadius K T t δ) ^ 2 * (16 * (K : ℝ) ^ 2 * (1 - α) ^ 2) := by ring
        _ = (t : ℝ) * A := by rw [hv2]; dsimp only [A]; ring
    have hrhs : (t : ℝ) * (t : ℝ) ^ (1 - 2 * α) = ((t : ℝ) ^ (1 - α)) ^ 2 := by
      calc (t : ℝ) * (t : ℝ) ^ (1 - 2 * α)
          = (t : ℝ) ^ (1 : ℝ) * (t : ℝ) ^ (1 - 2 * α) := by rw [Real.rpow_one]
        _ = (t : ℝ) ^ (1 + (1 - 2 * α)) := (Real.rpow_add ht_pos _ _).symm
        _ = (t : ℝ) ^ ((1 - α) * (2 : ℕ)) := by push_cast; ring_nf
        _ = ((t : ℝ) ^ (1 - α)) ^ 2 := Real.rpow_mul ht_pos.le (1 - α) 2 |>.trans
              (Real.rpow_natCast _ 2)
    rw [hlhs, ← hrhs]
    exact mul_le_mul_of_nonneg_left hA_le ht_pos.le
  have hprod_le : 2 * vRadius K T t δ * (2 * (K : ℝ) * (1 - α)) ≤ (t : ℝ) ^ (1 - α) := by
    have hnn1 : 0 ≤ 2 * vRadius K T t δ * (2 * (K : ℝ) * (1 - α)) :=
      mul_nonneg (mul_nonneg (by norm_num) (vRadius_nonneg K T t δ)) (by positivity)
    exact (sq_le_sq₀ hnn1 (Real.rpow_nonneg ht_pos.le _)).mp hsq_le
  have hv_le : vRadius K T t δ ≤ ((t : ℝ) ^ (1 - α) - 1) / (2 * (K : ℝ) * (1 - α)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlow : ∑ s ∈ Finset.range t, runPlayedWeight ε α ω s a - vRadius K T t δ ≤
      (runPullCount ω a t : ℝ) := by
    linarith [(abs_le.mp hconc).1]
  have hhalf : ((t : ℝ) ^ (1 - α) - 1) / ((K : ℝ) * (1 - α)) =
      2 * (((t : ℝ) ^ (1 - α) - 1) / (2 * (K : ℝ) * (1 - α))) := by
    field_simp [hK_pos.ne', h1α.ne']
  linarith

/-! ### 4. Shared Threshold & Confidence-Radius Helpers for Lemmas I.4 and I.5 -/

private lemma estRadius_le_of_bounds {K : ℕ} {ε : ℝ} {T : ℕ} {x δ η : ℝ} (hx : 0 ≤ x)
    (hη : 0 < η) (hb1 : 9 / (2 * η ^ 2) * Real.log (4 * K * T / δ) ≤ x)
    (hb2 : 3 * (((treeHeight T : ℝ) ^ 2 / ε) *
        Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ) + 1) / η ≤ x)
    (hb3 : 3 / η ≤ x) :
    estRadius K ε T x δ ≤ η := by
  have hx1 : 0 < x + 1 := by linarith
  have hx2 : 0 < x + 2 := by linarith
  have h1 : Real.sqrt (Real.log (4 * K * T / δ) / (2 * (x + 1))) ≤ η / 3 := by
    rw [← Real.sqrt_sq (div_pos hη (by norm_num)).le]
    refine Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity)).mpr ?_)
    have hmul : 9 * Real.log (4 * K * T / δ) ≤ 2 * η ^ 2 * x := by
      have h := mul_le_mul_of_nonneg_right hb1 (show (0 : ℝ) ≤ 2 * η ^ 2 by positivity)
      have h' : 9 / (2 * η ^ 2) * Real.log (4 * K * T / δ) * (2 * η ^ 2) =
          9 * Real.log (4 * K * T / δ) := by field_simp [hη.ne']
      linarith
    nlinarith [sq_nonneg η]
  have h2 : (((treeHeight T : ℝ) ^ 2 / ε) *
      Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ) + 1) / (x + 1) ≤ η / 3 := by
    rw [div_le_iff₀ hx1]
    have h := (div_le_iff₀ hη).mp hb2
    nlinarith
  have h3 : 1 / (x + 2) ≤ η / 3 := by
    rw [div_le_iff₀ hx2]
    have h := (div_le_iff₀ hη).mp hb3
    nlinarith
  rw [estRadius_def, rhoRadius_def]
  linarith

private lemma le_rpow_div_of_ceil_le {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {N t : ℕ} (ht : ⌈(1 + 2 * (K : ℝ) * (1 - α) * (N : ℝ)) ^ (1 / (1 - α))⌉₊ ≤ t) :
    (N : ℝ) ≤ ((t : ℝ) ^ (1 - α) - 1) / (2 * K * (1 - α)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  set B := 1 + 2 * (K : ℝ) * (1 - α) * (N : ℝ)
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hceil : B ^ (1 / (1 - α)) ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)
  have hB_le : B ≤ (t : ℝ) ^ (1 - α) := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hB_nn _) hceil h1α.le
    rwa [← Real.rpow_mul hB_nn, one_div_mul_cancel h1α.ne', Real.rpow_one] at hr
  rw [le_div_iff₀ (by positivity)]
  dsimp only [B] at hB_le
  linarith

/-- On `goodEvent1 ∩ goodEvent3`, for every $t \in \{T_3(T, \delta), \dots, T\}$ and $a \in [K]$,
$|m_{a, t} - \theta^*_a| \le r_T\bigl(\frac{t^{1 - \alpha} - 1}{2 K (1 - \alpha)}, \delta\bigr)$. -/
theorem abs_runPrivMean_sub_le_of_goodEvent1_inter_goodEvent3 {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {ε α : ℝ} (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) {θ_star : Fin K → ℝ}
    {T : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ω : AoPriRun K T} (hω : ω ∈ goodEvent1 K ε θ_star T δ ∩ goodEvent3 K ε α T δ)
    {t : ℕ} (ht : t ∈ Set.Icc (thresholdT3 K α T δ) T) (a : Fin K) :
    |runPrivMean ω t a - θ_star a| ≤
      estRadius K ε T (((t : ℝ) ^ (1 - α) - 1) / (2 * K * (1 - α))) δ := by
  have ht4 : 4 ≤ t := (four_le_thresholdT3 K α T δ).trans ht.1
  have hT : 1 ≤ T := by have := ht.2; omega
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have hpulls := runPullCount_ge_of_goodEvent3 hK hα hT hδ0 hδ1 hω.2 ht a
  have hx_nn : 0 ≤ ((t : ℝ) ^ (1 - α) - 1) / (2 * K * (1 - α)) := by
    have h1 : (1 : ℝ) ≤ (t : ℝ) ^ (1 - α) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) h1α.le
    exact div_nonneg (by linarith) (by positivity)
  have h1 := mem_goodEvent1_iff.mp hω.1 a t ⟨by omega, ht.2⟩
  exact h1.trans (antitoneOn_estRadius hK hε hT hδ0 hδ1 hx_nn (Nat.cast_nonneg _) hpulls)

/-! ### 5. Lemma I.4 — Good Event 4 -/

/-- Pull-count threshold $N_4(T, \delta)$ guaranteeing private mean estimation accuracy at most
$\Delta_{\min}(\theta^*) / 4$. -/
noncomputable def thresholdN4 (K : ℕ) [NeZero K] (ε : ℝ) (θ_star : Fin K → ℝ) (T : ℕ)
    (δ : ℝ) : ℕ :=
  max ⌈72 / (minGap θ_star) ^ 2 * Real.log (4 * K * T / δ)⌉₊
    (max ⌈12 * (((treeHeight T : ℝ) ^ 2 / ε) *
        Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ) + 1) / minGap θ_star⌉₊
      ⌈12 / minGap θ_star⌉₊)

lemma thresholdN4_def (K : ℕ) [NeZero K] (ε : ℝ) (θ_star : Fin K → ℝ) (T : ℕ) (δ : ℝ) :
    thresholdN4 K ε θ_star T δ =
      max ⌈72 / (minGap θ_star) ^ 2 * Real.log (4 * K * T / δ)⌉₊
        (max ⌈12 * (((treeHeight T : ℝ) ^ 2 / ε) *
            Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ) + 1) / minGap θ_star⌉₊
          ⌈12 / minGap θ_star⌉₊) := rfl

/-- Leader-identification burn-in round $T_4(T, \delta)$. -/
noncomputable def thresholdT4 (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ)
    (δ : ℝ) : ℕ :=
  max (thresholdT3 K α T δ)
    ⌈(1 + 2 * (K : ℝ) * (1 - α) * (thresholdN4 K ε θ_star T δ : ℝ)) ^ (1 / (1 - α))⌉₊

lemma thresholdT4_def (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ) (δ : ℝ) :
    thresholdT4 K ε α θ_star T δ =
      max (thresholdT3 K α T δ)
        ⌈(1 + 2 * (K : ℝ) * (1 - α) * (thresholdN4 K ε θ_star T δ : ℝ)) ^ (1 / (1 - α))⌉₊ := rfl

theorem thresholdT3_le_thresholdT4 (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ)
    (δ : ℝ) : thresholdT3 K α T δ ≤ thresholdT4 K ε α θ_star T δ := le_max_left _ _

/-- Good Event 4: for all rounds $t \in \{T_4(T, \delta) + 1, \dots, T\}$, the private empirical
leader $\hat{a}_t$ equals `bestArm θ_star`. -/
def goodEvent4 (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ) (δ : ℝ) :
    Set (AoPriRun K T) :=
  {ω | ∀ t ∈ Set.Icc (thresholdT4 K ε α θ_star T δ + 1) T, runEmpLeader ω t = bestArm θ_star}

lemma goodEvent4_def (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ) (δ : ℝ) :
    goodEvent4 K ε α θ_star T δ =
      {ω | ∀ t ∈ Set.Icc (thresholdT4 K ε α θ_star T δ + 1) T,
        runEmpLeader ω t = bestArm θ_star} := rfl

lemma mem_goodEvent4_iff {K : ℕ} [NeZero K] {ε α : ℝ} {θ_star : Fin K → ℝ} {T : ℕ} {δ : ℝ}
    {ω : AoPriRun K T} :
    ω ∈ goodEvent4 K ε α θ_star T δ ↔
      ∀ t ∈ Set.Icc (thresholdT4 K ε α θ_star T δ + 1) T,
        runEmpLeader ω t = bestArm θ_star := Iff.rfl

theorem measurableSet_goodEvent4 (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ)
    (δ : ℝ) : MeasurableSet (goodEvent4 K ε α θ_star T δ) := by
  have heq : goodEvent4 K ε α θ_star T δ =
      ⋂ t ∈ Finset.Icc (thresholdT4 K ε α θ_star T δ + 1) T,
        {ω : AoPriRun K T | runEmpLeader ω t = bestArm θ_star} := by
    ext ω; simp [goodEvent4_def]
  rw [heq]
  exact (Finset.Icc _ T).measurableSet_biInter fun t _ ↦
    (MeasurableSet.singleton (bestArm θ_star)).preimage (measurable_runEmpLeader t)

private lemma estRadius_thresholdN4_le {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε : ℝ)
    {θ_star : Fin K → ℝ} (huniq : HasUniqueBestArm θ_star) (T : ℕ) (δ : ℝ) :
    estRadius K ε T (thresholdN4 K ε θ_star T δ : ℝ) δ ≤ minGap θ_star / 4 := by
  have hgap : 0 < minGap θ_star := minGap_pos hK huniq
  refine estRadius_le_of_bounds (Nat.cast_nonneg _) (by positivity) ?_ ?_ ?_
  · have h1 : ⌈72 / (minGap θ_star) ^ 2 * Real.log (4 * K * T / δ)⌉₊ ≤
        thresholdN4 K ε θ_star T δ := le_max_left _ _
    have h2 := (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
    rwa [show 9 / (2 * (minGap θ_star / 4) ^ 2) = 72 / (minGap θ_star) ^ 2 by ring]
  · have h1 : ⌈12 * (((treeHeight T : ℝ) ^ 2 / ε) *
        Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ) + 1) / minGap θ_star⌉₊ ≤
        thresholdN4 K ε θ_star T δ := (le_max_left _ _).trans (le_max_right _ _)
    have h2 := (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
    rwa [show 3 * (((treeHeight T : ℝ) ^ 2 / ε) *
          Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ) + 1) / (minGap θ_star / 4) =
        12 * (((treeHeight T : ℝ) ^ 2 / ε) *
          Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ) + 1) / minGap θ_star by ring]
  · have h1 : ⌈12 / minGap θ_star⌉₊ ≤ thresholdN4 K ε θ_star T δ :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h2 := (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
    rwa [show 3 / (minGap θ_star / 4) = 12 / minGap θ_star by ring]

/-- For $\alpha \in (0, 1 / 2)$ and $\theta^*$ with a unique best arm,
`goodEvent1 ∩ goodEvent3 ⊆ goodEvent4`. -/
theorem goodEvent1_inter_goodEvent3_subset_goodEvent4 {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {ε α : ℝ} (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) {θ_star : Fin K → ℝ}
    (huniq : HasUniqueBestArm θ_star) (T : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    goodEvent1 K ε θ_star T δ ∩ goodEvent3 K ε α T δ ⊆ goodEvent4 K ε α θ_star T δ := by
  intro ω hω
  refine mem_goodEvent4_iff.mpr fun t ht ↦ ?_
  have hT : 1 ≤ T := by have := ht.1; have := ht.2; omega
  set s := t - 1
  have hs_ge_t4 : thresholdT4 K ε α θ_star T δ ≤ s := by have := ht.1; omega
  have hs_t3 : s ∈ Set.Icc (thresholdT3 K α T δ) T :=
    ⟨(thresholdT3_le_thresholdT4 K ε α θ_star T δ).trans hs_ge_t4, by have := ht.2; omega⟩
  have hN4_le : (thresholdN4 K ε θ_star T δ : ℝ) ≤
      ((s : ℝ) ^ (1 - α) - 1) / (2 * K * (1 - α)) :=
    le_rpow_div_of_ceil_le hK ⟨hα.1, by linarith [hα.2]⟩ ((le_max_right _ _).trans hs_ge_t4)
  have hacc : ∀ a : Fin K, |runPrivMean ω s a - θ_star a| ≤ minGap θ_star / 4 := fun a ↦
    (abs_runPrivMean_sub_le_of_goodEvent1_inter_goodEvent3 hK hε hα hδ0 hδ1 hω hs_t3 a).trans
      ((antitoneOn_estRadius hK hε hT hδ0 hδ1 (Nat.cast_nonneg _)
        ((Nat.cast_nonneg _).trans hN4_le) hN4_le).trans
        (estRadius_thresholdN4_le hK ε huniq T δ))
  rw [runEmpLeader_def]
  refine HasUniqueBestArm.bestArm_eq fun b hb ↦ ?_
  have ha_star := (abs_le.mp (hacc (bestArm θ_star))).1
  have hb_acc := (abs_le.mp (hacc b)).2
  have hb_gap := le_bestArm_sub_minGap hb
  have hgap_pos := minGap_pos hK huniq
  linarith

/-! ### 6. Lemma I.5 & Corollary I.6 — Good Event 5 -/

/-- Pull-count threshold $N_5(T, \delta)$ guaranteeing private mean estimation accuracy at most
$\xi_{\theta^*}$. -/
noncomputable def thresholdN5 (K : ℕ) [NeZero K] (ε : ℝ) (θ_star : Fin K → ℝ) (T : ℕ)
    (δ : ℝ) : ℕ :=
  max ⌈9 / (2 * (marginXi θ_star) ^ 2) * Real.log (4 * K * T / δ)⌉₊
    (max ⌈3 * (((treeHeight T : ℝ) ^ 2 / ε) *
        Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ) + 1) / marginXi θ_star⌉₊
      ⌈3 / marginXi θ_star⌉₊)

lemma thresholdN5_def (K : ℕ) [NeZero K] (ε : ℝ) (θ_star : Fin K → ℝ) (T : ℕ) (δ : ℝ) :
    thresholdN5 K ε θ_star T δ =
      max ⌈9 / (2 * (marginXi θ_star) ^ 2) * Real.log (4 * K * T / δ)⌉₊
        (max ⌈3 * (((treeHeight T : ℝ) ^ 2 / ε) *
            Real.log (2 * K * (2 * (treeLeaves T : ℝ) - 1) / δ) + 1) / marginXi θ_star⌉₊
          ⌈3 / marginXi θ_star⌉₊) := rfl

/-- Margin-containment burn-in round $T_5(T, \delta)$. -/
noncomputable def thresholdT5 (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ)
    (δ : ℝ) : ℕ :=
  max (thresholdT3 K α T δ)
    ⌈(1 + 2 * (K : ℝ) * (1 - α) * (thresholdN5 K ε θ_star T δ : ℝ)) ^ (1 / (1 - α))⌉₊

lemma thresholdT5_def (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ) (δ : ℝ) :
    thresholdT5 K ε α θ_star T δ =
      max (thresholdT3 K α T δ)
        ⌈(1 + 2 * (K : ℝ) * (1 - α) * (thresholdN5 K ε θ_star T δ : ℝ)) ^ (1 / (1 - α))⌉₊ := rfl

theorem thresholdT3_le_thresholdT5 (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ)
    (δ : ℝ) : thresholdT3 K α T δ ≤ thresholdT5 K ε α θ_star T δ := le_max_left _ _

/-- Good Event 5: uniform approximation of the normalized log-density ratio
$\frac{1}{T} \log(q_{\mathrm{Final}}(\theta) / q_{\mathrm{Final}}(\theta^*))$ by
$-\sum_a \bar{e}_{a, T} d_\varepsilon^{\mathrm{Ber}}(\theta_a, \theta^*_a)$ across all
$\theta \in \Theta$. -/
def goodEvent5 (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ) (δ : ℝ) :
    Set (AoPriRun K T) :=
  {ω | ∀ θ ∈ paramSpace K,
    |(1 / (T : ℝ)) * Real.log (finalGibbsDensity ε (fun a ↦ runPullCount ω a T)
        (runPrivMean ω T) θ /
      finalGibbsDensity ε (fun a ↦ runPullCount ω a T) (runPrivMean ω T) θ_star) +
      ∑ a : Fin K, runEmpDesign ω a * bernoulliDiv ε (θ a) (θ_star a)| ≤
    2 * lipschitzConst θ_star *
      estRadius K ε T (((T : ℝ) ^ (1 - α) - 1) / (2 * K * (1 - α))) δ}

lemma goodEvent5_def (K : ℕ) [NeZero K] (ε α : ℝ) (θ_star : Fin K → ℝ) (T : ℕ) (δ : ℝ) :
    goodEvent5 K ε α θ_star T δ =
      {ω | ∀ θ ∈ paramSpace K,
        |(1 / (T : ℝ)) * Real.log (finalGibbsDensity ε (fun a ↦ runPullCount ω a T)
            (runPrivMean ω T) θ /
          finalGibbsDensity ε (fun a ↦ runPullCount ω a T) (runPrivMean ω T) θ_star) +
          ∑ a : Fin K, runEmpDesign ω a * bernoulliDiv ε (θ a) (θ_star a)| ≤
        2 * lipschitzConst θ_star *
          estRadius K ε T (((T : ℝ) ^ (1 - α) - 1) / (2 * K * (1 - α))) δ} := rfl

lemma mem_goodEvent5_iff {K : ℕ} [NeZero K] {ε α : ℝ} {θ_star : Fin K → ℝ} {T : ℕ} {δ : ℝ}
    {ω : AoPriRun K T} :
    ω ∈ goodEvent5 K ε α θ_star T δ ↔
      ∀ θ ∈ paramSpace K,
        |(1 / (T : ℝ)) * Real.log (finalGibbsDensity ε (fun a ↦ runPullCount ω a T)
            (runPrivMean ω T) θ /
          finalGibbsDensity ε (fun a ↦ runPullCount ω a T) (runPrivMean ω T) θ_star) +
          ∑ a : Fin K, runEmpDesign ω a * bernoulliDiv ε (θ a) (θ_star a)| ≤
        2 * lipschitzConst θ_star *
          estRadius K ε T (((T : ℝ) ^ (1 - α) - 1) / (2 * K * (1 - α))) δ := Iff.rfl

/-- Supremum (`sSup`) form of the Good Event 5 bound over $\theta \in \Theta$. -/
theorem sSup_le_of_goodEvent5 {K : ℕ} [NeZero K] {ε α : ℝ} {θ_star : Fin K → ℝ} {T : ℕ} {δ : ℝ}
    {ω : AoPriRun K T} (hω : ω ∈ goodEvent5 K ε α θ_star T δ) :
    sSup ((fun θ ↦
      |(1 / (T : ℝ)) * Real.log (finalGibbsDensity ε (fun a ↦ runPullCount ω a T)
          (runPrivMean ω T) θ /
        finalGibbsDensity ε (fun a ↦ runPullCount ω a T) (runPrivMean ω T) θ_star) +
        ∑ a : Fin K, runEmpDesign ω a * bernoulliDiv ε (θ a) (θ_star a)|) '' paramSpace K) ≤
      2 * lipschitzConst θ_star *
        estRadius K ε T (((T : ℝ) ^ (1 - α) - 1) / (2 * K * (1 - α))) δ := by
  have hne : (paramSpace K).Nonempty := ⟨fun _ ↦ 1 / 2, mem_paramSpace_iff.mpr fun _ ↦ by norm_num⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact mem_goodEvent5_iff.mp hω θ hθ

private lemma estRadius_thresholdN5_le {K : ℕ} [NeZero K] (ε : ℝ)
    {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K) (T : ℕ) (δ : ℝ) :
    estRadius K ε T (thresholdN5 K ε θ_star T δ : ℝ) δ ≤ marginXi θ_star := by
  refine estRadius_le_of_bounds (Nat.cast_nonneg _) (marginXi_pos hθ) ?_ ?_ ?_
  · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
  · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))

private lemma mem_Icc_marginXi_of_abs_sub_le {K : ℕ} [NeZero K] {θ_star : Fin K → ℝ}
    {q : ℝ} {a : Fin K} (hq : |q - θ_star a| ≤ marginXi θ_star) :
    q ∈ Set.Icc (3 * marginXi θ_star) (1 - 3 * marginXi θ_star) :=
  ⟨by linarith [(abs_le.mp hq).1, four_mul_marginXi_le θ_star a],
   by linarith [(abs_le.mp hq).2, le_one_sub_four_mul_marginXi θ_star a]⟩

/-- When $T \ge T_3(T, \delta)$ and
$\frac{T^{1 - \alpha} - 1}{2 K (1 - \alpha)} \ge N_5(T, \delta)$,
`goodEvent1 ∩ goodEvent3 ⊆ goodEvent5`. -/
theorem goodEvent1_inter_goodEvent3_subset_goodEvent5 {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {ε α : ℝ} (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) {θ_star : Fin K → ℝ}
    (hθ : θ_star ∈ paramSpace K) {T : ℕ} {δ : ℝ} (ht3 : thresholdT3 K α T δ ≤ T)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hN5 : (thresholdN5 K ε θ_star T δ : ℝ) ≤ ((T : ℝ) ^ (1 - α) - 1) / (2 * K * (1 - α))) :
    goodEvent1 K ε θ_star T δ ∩ goodEvent3 K ε α T δ ⊆ goodEvent5 K ε α θ_star T δ := by
  have hT4 : 4 ≤ T := (four_le_thresholdT3 K α T δ).trans ht3
  have hT : 1 ≤ T := by omega
  set xT := ((T : ℝ) ^ (1 - α) - 1) / (2 * K * (1 - α))
  have hxT_nn : 0 ≤ xT := (Nat.cast_nonneg _).trans hN5
  have hr_xi : estRadius K ε T xT δ ≤ marginXi θ_star :=
    (antitoneOn_estRadius hK hε hT hδ0 hδ1 (Nat.cast_nonneg _) hxT_nn hN5).trans
      (estRadius_thresholdN5_le ε hθ T δ)
  intro ω hω
  have hm_acc : ∀ a : Fin K, |runPrivMean ω T a - θ_star a| ≤ estRadius K ε T xT δ := fun a ↦
    abs_runPrivMean_sub_le_of_goodEvent1_inter_goodEvent3 hK hε hα hδ0 hδ1 hω ⟨ht3, le_rfl⟩ a
  have hm_Icc : ∀ a : Fin K,
      runPrivMean ω T a ∈ Set.Icc (3 * marginXi θ_star) (1 - 3 * marginXi θ_star) := fun a ↦
    mem_Icc_marginXi_of_abs_sub_le ((hm_acc a).trans hr_xi)
  have hθ_margin : ∀ a : Fin K,
      θ_star a ∈ Set.Icc (3 * marginXi θ_star) (1 - 3 * marginXi θ_star) := fun a ↦
    ⟨by linarith [four_mul_marginXi_le θ_star a, marginXi_pos hθ],
     by linarith [le_one_sub_four_mul_marginXi θ_star a, marginXi_pos hθ]⟩
  refine mem_goodEvent5_iff.mpr fun θ hθ_mem ↦ ?_
  have hdiv := finalGibbsDensity_div_finalGibbsDensity hε.le (fun a ↦ runPullCount ω a T)
    (runPrivMean_mem_paramSpace ω T) hθ_mem hθ
  have hident : (1 / (T : ℝ)) * Real.log (finalGibbsDensity ε (fun a ↦ runPullCount ω a T)
        (runPrivMean ω T) θ /
      finalGibbsDensity ε (fun a ↦ runPullCount ω a T) (runPrivMean ω T) θ_star) +
      ∑ a : Fin K, runEmpDesign ω a * bernoulliDiv ε (θ a) (θ_star a) =
      ∑ a : Fin K, runEmpDesign ω a *
        ((bernoulliDiv ε (θ a) (θ_star a) - bernoulliDiv ε (θ a) (runPrivMean ω T a)) +
          bernoulliDiv ε (θ_star a) (runPrivMean ω T a)) := by
    rw [hdiv, Real.log_exp, mul_neg]
    have hsum : (1 / (T : ℝ)) *
        ∑ a : Fin K, (runPullCount ω a T : ℝ) *
          (bernoulliDiv ε (θ a) (runPrivMean ω T a) -
            bernoulliDiv ε (θ_star a) (runPrivMean ω T a)) =
        ∑ a : Fin K, runEmpDesign ω a *
          (bernoulliDiv ε (θ a) (runPrivMean ω T a) -
            bernoulliDiv ε (θ_star a) (runPrivMean ω T a)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [runEmpDesign_def]; ring
    rw [hsum, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hident]
  have hC_pos := lipschitzConst_pos hθ
  have hprob := isProbDist_runEmpDesign ω hT
  have harm : ∀ a : Fin K,
      |(bernoulliDiv ε (θ a) (θ_star a) - bernoulliDiv ε (θ a) (runPrivMean ω T a)) +
        bernoulliDiv ε (θ_star a) (runPrivMean ω T a)| ≤
        2 * lipschitzConst θ_star * estRadius K ε T xT δ := fun a ↦ by
    have h1 := abs_bernoulliDiv_sub_le_lipschitzConst hε.le hθ (θ a) (hθ_margin a) (hm_Icc a)
    rw [abs_sub_comm (θ_star a)] at h1
    have h2 := abs_bernoulliDiv_sub_le_lipschitzConst hε.le hθ (θ_star a) (hm_Icc a) (hθ_margin a)
    rw [bernoulliDiv_self hε.le (mem_paramSpace_iff.mp hθ a), sub_zero] at h2
    have h1' : |bernoulliDiv ε (θ a) (θ_star a) - bernoulliDiv ε (θ a) (runPrivMean ω T a)| ≤
        lipschitzConst θ_star * estRadius K ε T xT δ :=
      h1.trans (mul_le_mul_of_nonneg_left (hm_acc a) hC_pos.le)
    have h2' : |bernoulliDiv ε (θ_star a) (runPrivMean ω T a)| ≤
        lipschitzConst θ_star * estRadius K ε T xT δ :=
      h2.trans (mul_le_mul_of_nonneg_left (hm_acc a) hC_pos.le)
    exact (abs_add_le _ _).trans (by linarith)
  calc |∑ a : Fin K, runEmpDesign ω a *
          ((bernoulliDiv ε (θ a) (θ_star a) - bernoulliDiv ε (θ a) (runPrivMean ω T a)) +
            bernoulliDiv ε (θ_star a) (runPrivMean ω T a))|
      ≤ ∑ a : Fin K, |runEmpDesign ω a *
          ((bernoulliDiv ε (θ a) (θ_star a) - bernoulliDiv ε (θ a) (runPrivMean ω T a)) +
            bernoulliDiv ε (θ_star a) (runPrivMean ω T a))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin K, runEmpDesign ω a *
          (2 * lipschitzConst θ_star * estRadius K ε T xT δ) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hprob.nonneg a)]
          exact mul_le_mul_of_nonneg_left (harm a) (hprob.nonneg a)
    _ = 2 * lipschitzConst θ_star * estRadius K ε T xT δ := by
          rw [← Finset.sum_mul, hprob.sum_eq_one, one_mul]

/-- Inclusion `goodEvent1 ∩ goodEvent3 ⊆ goodEvent5` whenever `thresholdT5 K ε α θ_star T δ ≤ T`. -/
theorem goodEvent1_inter_goodEvent3_subset_goodEvent5_of_thresholdT5_le {K : ℕ} [NeZero K]
    (hK : 2 ≤ K) {ε α : ℝ} (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K) {T : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (ht5 : thresholdT5 K ε α θ_star T δ ≤ T) :
    goodEvent1 K ε θ_star T δ ∩ goodEvent3 K ε α T δ ⊆ goodEvent5 K ε α θ_star T δ :=
  goodEvent1_inter_goodEvent3_subset_goodEvent5 hK hε hα hθ
    ((thresholdT3_le_thresholdT5 K ε α θ_star T δ).trans ht5) hδ0 hδ1
    (le_rpow_div_of_ceil_le hK ⟨hα.1, by linarith [hα.2]⟩ ((le_max_right _ _).trans ht5))

/-- On `goodEvent1 ∩ goodEvent3`, for every round $t \in \{T_5(T, \delta), \dots, T\}$ and arm
$a \in [K]$, the private empirical mean satisfies
$m_{a, t} \in [3 \xi_{\theta^*}, 1 - 3 \xi_{\theta^*}]$. -/
theorem runPrivMean_mem_Icc_of_goodEvent1_inter_goodEvent3 {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {ε α : ℝ} (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) {θ_star : Fin K → ℝ}
    (hθ : θ_star ∈ paramSpace K) {T : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ω : AoPriRun K T} (hω : ω ∈ goodEvent1 K ε θ_star T δ ∩ goodEvent3 K ε α T δ)
    {t : ℕ} (ht : t ∈ Set.Icc (thresholdT5 K ε α θ_star T δ) T) (a : Fin K) :
    runPrivMean ω t a ∈ Set.Icc (3 * marginXi θ_star) (1 - 3 * marginXi θ_star) := by
  have ht3 : thresholdT3 K α T δ ≤ t := (thresholdT3_le_thresholdT5 K ε α θ_star T δ).trans ht.1
  have hT : 1 ≤ T := by
    have := four_le_thresholdT3 K α T δ
    have := ht.2
    omega
  have hN5 : (thresholdN5 K ε θ_star T δ : ℝ) ≤ ((t : ℝ) ^ (1 - α) - 1) / (2 * K * (1 - α)) :=
    le_rpow_div_of_ceil_le hK ⟨hα.1, by linarith [hα.2]⟩ ((le_max_right _ _).trans ht.1)
  have hacc := abs_runPrivMean_sub_le_of_goodEvent1_inter_goodEvent3 hK hε hα hδ0 hδ1 hω
    ⟨ht3, ht.2⟩ a
  have hr_xi : estRadius K ε T (((t : ℝ) ^ (1 - α) - 1) / (2 * K * (1 - α))) δ ≤
      marginXi θ_star :=
    (antitoneOn_estRadius hK hε hT hδ0 hδ1 (Nat.cast_nonneg _)
      ((Nat.cast_nonneg _).trans hN5) hN5).trans (estRadius_thresholdN5_le ε hθ T δ)
  exact mem_Icc_marginXi_of_abs_sub_le (hacc.trans hr_xi)

/-- On `goodEvent1 ∩ goodEvent3`, for all rounds $t \in (T_5(T, \delta), T]$ and arms $a \in [K]$,
$m_{a, t} \in [3 \xi_{\theta^*}, 1 - 3 \xi_{\theta^*}]$. -/
theorem col_goodEvent5 {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε α : ℝ} (hε : 0 < ε)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K)
    {T : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {ω : AoPriRun K T}
    (hω : ω ∈ goodEvent1 K ε θ_star T δ ∩ goodEvent3 K ε α T δ) {t : ℕ}
    (ht : t ∈ Set.Ioc (thresholdT5 K ε α θ_star T δ) T) (a : Fin K) :
    runPrivMean ω t a ∈ Set.Icc (3 * marginXi θ_star) (1 - 3 * marginXi θ_star) :=
  runPrivMean_mem_Icc_of_goodEvent1_inter_goodEvent3 hK hε hα hθ hδ0 hδ1 hω ⟨ht.1.le, ht.2⟩ a

end Papers.arxiv_2610_04600
