module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Andreis, Luca Avena, Rajat Subhra
   Hazra, Elena Matteini, "Inhomogeneous random graphs: how heavy tails reshape connectivity",
   arXiv:2610.29564, https://arxiv.org/abs/2610.29564v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2610_29564.EmpiricalPointProcess
public import Papers.arxiv_2610_29564.ExpectedDegree
public import Papers.arxiv_2610_29564.PointProcessFunctionals

import Papers.arxiv_2610_29564.BinomialShiftConcentration
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Degree Order Statistics and Uniform Degree Concentration

This module formalizes the rescaled degree point process $\Psi_n$ on $(0, 1]$, order statistics of
vertex weights and degrees ($W_{(u)}$, $v_u$, $\Delta_{(u)}$), identification of extreme rescaled
weights with the atoms $Z_{(u)}(\Pi_n)$, and uniform exponential concentration of vertex degrees
around $h(\varepsilon_n W_i)$ in the infinite-mean regime $\alpha \in (0, 1)$ under standard Lean
axioms.

## Main declarations

- **Rescaled degree point process $\Psi_n$**:
  `Papers.arxiv_2610_29564.degreeUnitIoc`,
  `Papers.arxiv_2610_29564.coe_degreeUnitIoc`,
  `Papers.arxiv_2610_29564.empiricalDegreeMeasure`,
  `Papers.arxiv_2610_29564.isIntegerValued_empiricalDegreeMeasure`,
  `Papers.arxiv_2610_29564.measurable_empiricalDegreeMeasure`,
  `Papers.arxiv_2610_29564.integral_empiricalDegreeMeasure`.
- **Extreme weights and degrees**:
  `Papers.arxiv_2610_29564.kthLargestWeight`,
  `Papers.arxiv_2610_29564.kthLargestWeightVertex`,
  `Papers.arxiv_2610_29564.kthLargestDegree`,
  `Papers.arxiv_2610_29564.kthLargestWeight_eq_kthLargestAtom`.
- **Uniform degree concentration**:
  `Papers.arxiv_2610_29564.binomial_real_abs_div_sub_gt_le_exp_hoeffding`,
  `Papers.arxiv_2610_29564.modelLaw_real_degreeRV_event`,
  `Papers.arxiv_2610_29564.modelLaw_real_abs_degreeRV_div_pred_sub_gt_le`,
  `Papers.arxiv_2610_29564.modelLaw_real_exists_abs_degreeRV_div_sub_gt_le`,
  `Papers.arxiv_2610_29564.tendsto_prob_sup_abs_degree_div_sub_degreeProfile_gt_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_prob_sup_abs_degree_div_sub_degreeProfile_gt`,
  `Papers.arxiv_2610_29564.tendsto_prob_abs_degree_vertex_div_sub_degreeProfile_gt_of_tendsto`.

## Source correspondence

`Arxiv_version_FINAL.tex`:
- Section 1.2.3: Definition 1.5 (`\label{Psi_n}`, lines 763–769).
- Section 6: Definitions 6.1–6.2 (lines 1839–1857) and Lemma 6.3
  (`\label{lem:uniform_concentration}`, lines 1872–1905).
-/

public section

noncomputable section

open Filter Function MeasureTheory Measure ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2610_29564

open scoped Papers.arxiv_2610_29564

/-! ### Common helpers -/

private lemma integrable_of_measurable_norm_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

private lemma measurable_coe_condEdgeProbUnit (α ε : ℝ) :
    Measurable (fun x : ℝ ↦ (condEdgeProbUnit α ε x : ℝ)) := by
  simp_rw [coe_condEdgeProbUnit]
  exact (measurable_subtype_coe.comp (measurable_uncurry_edgeProbUnit ε)).stronglyMeasurable
    |>.integral_prod_right'.measurable

private lemma binomial_real_eq_sum_Iic (m : ℕ) (p : unitInterval) (Q : ℕ → Prop)
    [DecidablePred Q] :
    (Bin(m, p)).real {k : ℕ | Q k} =
      ∑ k ∈ Finset.Iic m,
        if Q k then (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) else 0 := by
  rw [← integral_indicator_one (MeasurableSet.of_discrete : MeasurableSet _)]
  have hind : ({k : ℕ | Q k}).indicator (1 : ℕ → ℝ) =
      fun k ↦ if Q k then (1 : ℝ) else 0 := by
    ext k; by_cases h : Q k <;> simp [h]
  rw [hind, integral_binomial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : Q k <;> simp [h, smul_eq_mul]

private lemma tendsto_nat_mul_canonicalEps_rpow {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (canonicalEps α lam n) ^ α) atTop (𝓝 lam) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [canonicalEps_rpow_alpha hα hlam hn, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

private lemma card_le_of_lt_sortDesc {n : ℕ} (w : Fin n → ℝ) (r₀ : Fin n) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, w (Tuple.sortDesc w r₀) < w i) : S.card ≤ r₀.1 := by
  let σ := Tuple.sortDesc w
  have hsub : S ⊆ (Finset.Iio r₀).image σ := by
    intro i hi
    have hr : σ.symm i < r₀ := by
      by_contra hnlt
      have hanti := Tuple.antitone_sortDesc w (not_lt.mp hnlt)
      simp only [Function.comp_apply, Equiv.apply_symm_apply, σ] at hanti
      exact not_lt_of_ge hanti (hS i hi)
    exact Finset.mem_image.mpr ⟨σ.symm i, Finset.mem_Iio.mpr hr, σ.apply_symm_apply i⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Fin.card_Iio r₀))

/-! ### 1. Rescaled degree point process $\Psi_n$ (Definition 1.5) -/

/-- Canonical embedding of a positive vertex degree $1 \le d \le n - 1$ into `UnitIoc = (0, 1]`. -/
@[expose]
def degreeUnitIoc {n : ℕ} (i : Fin n) (d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ n - 1) : UnitIoc :=
  ⟨(d : ℝ) / (n : ℝ),
    ⟨div_pos (Nat.cast_pos.mpr hd1) (Nat.cast_pos.mpr (Fin.pos i)),
      div_le_one_of_le₀ (Nat.cast_le.mpr (hdn.trans (Nat.pred_le n))) (Nat.cast_nonneg n)⟩⟩

/-- Underlying real coordinate of `degreeUnitIoc`. -/
@[simp, grind =]
theorem coe_degreeUnitIoc {n : ℕ} (i : Fin n) (d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ n - 1) :
    (degreeUnitIoc i d hd1 hdn : ℝ) = (d : ℝ) / (n : ℝ) := rfl

/-- Rescaled degree point process $\Psi_n = \sum_{i \in [n],\, D_n(i) \ge 1} \delta_{D_n(i)/n}$ in
`LocallyFiniteMeasure UnitIoc` (Definition 1.5 `\label{Psi_n}`). -/
@[expose]
def empiricalDegreeMeasure (n : ℕ) (ω : SampleSpace n) : LocallyFiniteMeasure UnitIoc :=
  ∑ i : Fin n,
    if h : 1 ≤ degreeRV n i ω then
      LocallyFiniteMeasure.dirac (degreeUnitIoc i (degreeRV n i ω) h (degreeRV_le_pred i ω))
    else 0

/-- Definitional unfolding of `empiricalDegreeMeasure`. -/
theorem empiricalDegreeMeasure_def (n : ℕ) (ω : SampleSpace n) :
    empiricalDegreeMeasure n ω =
      ∑ i : Fin n,
        if h : 1 ≤ degreeRV n i ω then
          LocallyFiniteMeasure.dirac (degreeUnitIoc i (degreeRV n i ω) h (degreeRV_le_pred i ω))
        else 0 := rfl

/-- Underlying `Measure UnitIoc` of `empiricalDegreeMeasure n ω`. -/
theorem toMeasure_empiricalDegreeMeasure (n : ℕ) (ω : SampleSpace n) :
    (empiricalDegreeMeasure n ω : Measure UnitIoc) =
      ∑ i : Fin n,
        if h : 1 ≤ degreeRV n i ω then
          Measure.dirac (degreeUnitIoc i (degreeRV n i ω) h (degreeRV_le_pred i ω))
        else 0 := by
  rw [empiricalDegreeMeasure_def, LocallyFiniteMeasure.toMeasure_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · exact LocallyFiniteMeasure.toMeasure_dirac _
  · exact LocallyFiniteMeasure.toMeasure_zero

/-- Every realization of `empiricalDegreeMeasure` is an integer-valued point measure. -/
theorem isIntegerValued_empiricalDegreeMeasure (n : ℕ) (ω : SampleSpace n) :
    (empiricalDegreeMeasure n ω : Measure UnitIoc).IsIntegerValued := by
  rw [toMeasure_empiricalDegreeMeasure]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]; refine Measure.IsIntegerValued.add ?_ ih
    split_ifs
    · exact Measure.isIntegerValued_dirac _
    · exact Measure.isIntegerValued_zero

/-- Measurability of `empiricalDegreeMeasure n` on `SampleSpace n`. -/
@[fun_prop]
theorem measurable_empiricalDegreeMeasure (n : ℕ) : Measurable (empiricalDegreeMeasure n) := by
  rw [LocallyFiniteMeasure.measurable_iff_toMeasure]
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  rw [show (fun ω : SampleSpace n ↦ (empiricalDegreeMeasure n ω : Measure UnitIoc) B) =
      fun ω ↦ ∑ i : Fin n, ∑ d ∈ Finset.Icc 1 (n - 1),
        if degreeRV n i ω = d then
          if hd : 1 ≤ d ∧ d ≤ n - 1 then B.indicator 1 (degreeUnitIoc i d hd.1 hd.2) else 0
        else 0 by
    ext ω
    rw [toMeasure_empiricalDegreeMeasure, ← Measure.sum_fintype, Measure.sum_apply _ hB,
      tsum_fintype]
    refine Finset.sum_congr rfl fun (i : Fin n) _ ↦ ?_
    by_cases h1 : 1 ≤ degreeRV n i ω
    · rw [dite_eq_left h1, Measure.dirac_apply' _ hB, Finset.sum_eq_single (degreeRV n i ω)]
      · rw [ite_eq_left rfl, dite_eq_left ⟨h1, degreeRV_le_pred i ω⟩]
      · intro d _ hd; rw [ite_eq_right hd.symm]
      · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨h1, degreeRV_le_pred i ω⟩)).elim
    · rw [dite_eq_right h1, FunLike.coe_zero, Pi.zero_apply]; symm
      exact Finset.sum_eq_zero fun d hd ↦
        ite_eq_right (by intro heq_d; exact h1 (heq_d ▸ (Finset.mem_Icc.mp hd).1))]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum (Finset.Icc 1 (n - 1)) fun d _ ↦
      Measurable.ite ((measurableSet_singleton d).preimage (measurable_degreeRV n i))
        measurable_const measurable_const

/-- Integral of a measurable function against `empiricalDegreeMeasure n ω`. -/
theorem integral_empiricalDegreeMeasure (n : ℕ) (ω : SampleSpace n)
    {f : UnitIoc → ℝ} (hf : Measurable f) :
    ∫ y, f y ∂(empiricalDegreeMeasure n ω : Measure UnitIoc) =
      ∑ i : Fin n,
        if h : 1 ≤ degreeRV n i ω then
          f (degreeUnitIoc i (degreeRV n i ω) h (degreeRV_le_pred i ω))
        else 0 := by
  rw [toMeasure_empiricalDegreeMeasure]
  have hint (i : Fin n) :
      Integrable f (if h : 1 ≤ degreeRV n i ω then
        Measure.dirac (degreeUnitIoc i (degreeRV n i ω) h (degreeRV_le_pred i ω)) else 0) := by
    split_ifs with h
    · exact ⟨hf.aestronglyMeasurable, by
        rw [HasFiniteIntegral, lintegral_dirac' _ hf.eNorm]; exact eNorm_lt_top⟩
    · simp
  have hsum : ∀ s : Finset (Fin n),
      Integrable f (∑ i ∈ s, if h : 1 ≤ degreeRV n i ω then
        Measure.dirac (degreeUnitIoc i (degreeRV n i ω) h (degreeRV_le_pred i ω)) else 0) ∧
      (∫ y, f y ∂(∑ i ∈ s, if h : 1 ≤ degreeRV n i ω then
        Measure.dirac (degreeUnitIoc i (degreeRV n i ω) h (degreeRV_le_pred i ω)) else 0)) =
        ∑ i ∈ s, if h : 1 ≤ degreeRV n i ω then
          f (degreeUnitIoc i (degreeRV n i ω) h (degreeRV_le_pred i ω)) else 0 := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨(hint a).add_measure ih.1, ?_⟩
      rw [integral_add_measure (hint a) ih.1, ih.2]; congr 1
      split_ifs with h
      · exact integral_dirac' f _ hf.stronglyMeasurable
      · simp
  exact (hsum Finset.univ).2

/-! ### 2. Extreme weights, weight-ordered vertices, and extreme degrees (Definitions 6.1–6.2) -/

/-- The $u$-th largest vertex weight $W_{(u)}$ (1-indexed for $1 \le u \le n$, totalized to $0$
when $u = 0$ or $n < u$) from Definition 6.1 (line 1842). -/
@[expose]
def kthLargestWeight {n : ℕ} (u : ℕ) (w : Fin n → ℝ) : ℝ :=
  if h : 1 ≤ u ∧ u ≤ n then w (Tuple.sortDesc w ⟨u - 1, by omega⟩) else 0

/-- Definitional unfolding of `kthLargestWeight`. -/
theorem kthLargestWeight_def {n : ℕ} (u : ℕ) (w : Fin n → ℝ) :
    kthLargestWeight u w =
      if h : 1 ≤ u ∧ u ≤ n then w (Tuple.sortDesc w ⟨u - 1, by omega⟩) else 0 := rfl

/-- Totalized value of `kthLargestWeight` outside $\{1, \dots, n\}$. -/
@[simp]
theorem kthLargestWeight_of_not_mem {n : ℕ} {u : ℕ} (h : ¬ (1 ≤ u ∧ u ≤ n)) (w : Fin n → ℝ) :
    kthLargestWeight u w = 0 := by rw [kthLargestWeight_def, dite_eq_right h]

/-- Nonnegativity of `kthLargestWeight` when all vertex weights are nonnegative. -/
theorem kthLargestWeight_nonneg_of_nonneg {n : ℕ} (u : ℕ) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ kthLargestWeight u w := by
  rw [kthLargestWeight_def]; split_ifs
  · exact hw _
  · exact le_rfl

/-- Antitonicity of $u \mapsto W_{(u)}$ on $\{1, \dots, n\}$. -/
theorem kthLargestWeight_antitone {n u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) (hvn : v ≤ n)
    (w : Fin n → ℝ) : kthLargestWeight v w ≤ kthLargestWeight u w := by
  rw [kthLargestWeight_def, dite_eq_left ⟨hu.trans huv, hvn⟩,
    kthLargestWeight_def, dite_eq_left ⟨hu, huv.trans hvn⟩]
  exact Tuple.antitone_sortDesc w (Fin.mk_le_mk.mpr (by omega))

/-- Unconditional antitonicity of $u \mapsto W_{(u)}$ for $1 \le u \le v$ when weights are
nonnegative. -/
theorem kthLargestWeight_antitone_of_nonneg {n u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) : kthLargestWeight v w ≤ kthLargestWeight u w := by
  by_cases hvn : v ≤ n
  · exact kthLargestWeight_antitone hu huv hvn w
  · rw [kthLargestWeight_of_not_mem (by omega)]; exact kthLargestWeight_nonneg_of_nonneg u hw

/-- The vertex $v_u \in \mathrm{Fin}\,n$ realizing the $u$-th largest weight $W_{(u)}$ for
$1 \le u \le n$ (Definition 6.1, line 1843). -/
@[expose]
def kthLargestWeightVertex {n : ℕ} (hn : 1 ≤ n) (u : ℕ) (w : Fin n → ℝ) : Fin n :=
  Tuple.sortDesc w ⟨min (u - 1) (n - 1), by omega⟩

/-- Definitional unfolding of `kthLargestWeightVertex`. -/
theorem kthLargestWeightVertex_def {n : ℕ} (hn : 1 ≤ n) (u : ℕ) (w : Fin n → ℝ) :
    kthLargestWeightVertex hn u w = Tuple.sortDesc w ⟨min (u - 1) (n - 1), by omega⟩ := rfl

/-- For $1 \le u \le n$, $W_{v_u} = W_{(u)}$ (Definition 6.1, line 1843). -/
theorem weight_kthLargestWeightVertex {n : ℕ} (hn : 1 ≤ n) {u : ℕ} (hu1 : 1 ≤ u) (hun : u ≤ n)
    (w : Fin n → ℝ) : w (kthLargestWeightVertex hn u w) = kthLargestWeight u w := by
  rw [kthLargestWeightVertex_def, kthLargestWeight_def, dite_eq_left ⟨hu1, hun⟩]
  congr 1; apply congrArg; ext; dsimp only; omega

/-- The ordered-vertex map $u \mapsto v_u$ is injective on $\{1, \dots, n\}$. -/
theorem kthLargestWeightVertex_injective {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℝ) :
    Set.InjOn (fun u ↦ kthLargestWeightVertex hn u w) (Set.Icc 1 n) := by
  intro u hu v hv heq
  have hval := congrArg Fin.val ((Tuple.sortDesc w).injective heq)
  simp only [Set.mem_Icc] at hu hv; dsimp only at hval; omega

/-- The $u$-th largest degree $\Delta_{(u)}$ of `G : SimpleGraph (Fin n)` (1-indexed for
$1 \le u \le n$, totalized to $0$ when $u = 0$ or $n < u$) from Definition 6.2 (line 1855). -/
@[expose]
def kthLargestDegree {n : ℕ} (u : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  let deg : Fin n → ℕ := fun i ↦ degreeRV n i (fun _ ↦ 0, G)
  if h : 1 ≤ u ∧ u ≤ n then deg (Tuple.sortDesc deg ⟨u - 1, by omega⟩) else 0

/-- Definitional unfolding of `kthLargestDegree`. -/
theorem kthLargestDegree_def {n : ℕ} (u : ℕ) (G : SimpleGraph (Fin n)) :
    kthLargestDegree u G =
      let deg : Fin n → ℕ := fun i ↦ degreeRV n i (fun _ ↦ 0, G)
      if h : 1 ≤ u ∧ u ≤ n then deg (Tuple.sortDesc deg ⟨u - 1, by omega⟩) else 0 := rfl

/-- Totalized value of `kthLargestDegree` outside $\{1, \dots, n\}$. -/
@[simp]
theorem kthLargestDegree_of_not_mem {n : ℕ} {u : ℕ} (h : ¬ (1 ≤ u ∧ u ≤ n))
    (G : SimpleGraph (Fin n)) : kthLargestDegree u G = 0 := by
  rw [kthLargestDegree_def, dite_eq_right h]

/-- Antitonicity $\Delta_{(v)} \le \Delta_{(u)}$ for all $1 \le u \le v$. -/
theorem kthLargestDegree_antitone {n u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v)
    (G : SimpleGraph (Fin n)) : kthLargestDegree v G ≤ kthLargestDegree u G := by
  by_cases hvn : v ≤ n
  · rw [kthLargestDegree_def, dite_eq_left ⟨hu.trans huv, hvn⟩,
      kthLargestDegree_def, dite_eq_left ⟨hu, huv.trans hvn⟩]
    dsimp only
    exact Tuple.antitone_sortDesc (fun i ↦ degreeRV n i (fun _ ↦ 0, G))
      (Fin.mk_le_mk.mpr (by omega))
  · rw [kthLargestDegree_of_not_mem (by omega)]; exact Nat.zero_le _

/-- Identification of rescaled extreme weights $\varepsilon W_{(u)}$ above the weak-hub threshold
with the $u$-th largest atom $Z_{(u)}(\Pi_n)$ of `empiricalHubWeightMeasure`. -/
theorem kthLargestWeight_eq_kthLargestAtom {n u : ℕ} {α δ ε : ℝ} {w : Fin n → ℝ}
    (hε : 0 < ε) (hw : ∀ i, 1 ≤ w i) (hu1 : 1 ≤ u) (hun : u ≤ n)
    (hthr : (n : ℝ) ^ ((1 - δ) / α) < kthLargestWeight u w) :
    ε * kthLargestWeight u w = kthLargestAtom u (empiricalHubWeightMeasure n α δ ε w) := by
  let μ := empiricalHubWeightMeasure n α δ ε w
  have hμ_int := isIntegerValued_empiricalHubWeightMeasure n α δ ε w
  have hpos_j (j : Fin n) : 0 < ε * w j := mul_pos hε (zero_lt_one.trans_le (hw j))
  let t0 : PosENNReal := ⟨⊤, ENNReal.zero_lt_top⟩
  have hμ_top : (μ : Measure PosENNReal) {t0} = 0 := by
    change (empiricalHubWeightMeasure n α δ ε w : Measure PosENNReal) {t0} = 0
    rw [empiricalHubWeightMeasure_def, LocallyFiniteMeasure.toMeasure_sum,
      ← Measure.sum_coe_finset, Measure.sum_apply _ (measurableSet_singleton t0), tsum_fintype]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [LocallyFiniteMeasure.toMeasure_dirac, Measure.dirac_apply' _ (measurableSet_singleton t0),
      posENNRealOfRealOrTop_of_pos (hpos_j j.1),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (posENNRealOfReal_ne_top _ _))]
  have hcard_eq (x : ℝ) (hx : 0 < x) :
      (μ : Measure PosENNReal) (Set.Ici (posENNRealOfReal x hx)) =
        (((weakHubsWeight n α δ w).filter (fun j : Fin n ↦ x ≤ ε * w j)).card : ℝ≥0∞) := by
    classical
    change (empiricalHubWeightMeasure n α δ ε w : Measure PosENNReal)
      (Set.Ici (posENNRealOfReal x hx)) = _
    rw [empiricalHubWeightMeasure_def, LocallyFiniteMeasure.toMeasure_sum,
      ← Measure.sum_coe_finset, Measure.sum_apply _ measurableSet_Ici, tsum_fintype,
      Finset.card_filter, Nat.cast_sum, ← Finset.sum_coe_sort (weakHubsWeight n α δ w)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LocallyFiniteMeasure.toMeasure_dirac, Measure.dirac_apply' _ measurableSet_Ici,
      posENNRealOfRealOrTop_of_pos (hpos_j j.1)]
    by_cases hxle : x ≤ ε * w j.1
    · rw [Set.indicator_of_mem ((posENNRealOfReal_le_iff hx (hpos_j j.1)).mpr hxle),
        ite_eq_left hxle, Pi.one_apply, Nat.cast_one]
    · have hnmem :
          posENNRealOfReal (ε * w j.1) (hpos_j j.1) ∉ Set.Ici (posENNRealOfReal x hx) := by
        rw [Set.mem_Ici, posENNRealOfReal_le_iff hx (hpos_j j.1)]; exact hxle
      rw [Set.indicator_of_notMem hnmem, ite_eq_right hxle, Nat.cast_zero]
  let σ := Tuple.sortDesc w; let r₀ : Fin n := ⟨u - 1, by omega⟩
  have hwu_eq : kthLargestWeight u w = w (σ r₀) := by
    rw [kthLargestWeight_def, dite_eq_left ⟨hu1, hun⟩]
  let x₀ := ε * kthLargestWeight u w
  have hx₀ : 0 < x₀ := by
    dsimp only [x₀]; rw [hwu_eq]; exact mul_pos hε (zero_lt_one.trans_le (hw _))
  refine le_antisymm ?_ ?_
  · by_contra hlt
    have hlt' := (kthLargestAtom_lt_iff_of_isIntegerValued hu1 hμ_int hμ_top hx₀).mp (not_le.mp hlt)
    rw [hcard_eq x₀ hx₀] at hlt'
    have hcard_lt : ((weakHubsWeight n α δ w).filter (fun j : Fin n ↦ x₀ ≤ ε * w j)).card < u := by
      exact_mod_cast hlt'
    let S := (Finset.Iic r₀).image σ
    have hS_card : S.card = u := by
      rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iic]; dsimp only [r₀]; omega
    have hS_sub : S ⊆ (weakHubsWeight n α δ w).filter (fun j : Fin n ↦ x₀ ≤ ε * w j) := by
      intro j hj; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
      have hw_ge : kthLargestWeight u w ≤ w (σ r) :=
        hwu_eq ▸ Tuple.antitone_sortDesc w (Finset.mem_Iic.mp hr)
      exact Finset.mem_filter.mpr ⟨mem_weakHubsWeight_iff.mpr (hthr.trans_le hw_ge),
        mul_le_mul_of_nonneg_left hw_ge hε.le⟩
    exact not_lt_of_ge (hS_card ▸ Finset.card_le_card hS_sub) hcard_lt
  · refine le_of_forall_gt fun x hgt ↦ ?_
    have hx : 0 < x := hx₀.trans hgt
    rw [kthLargestAtom_lt_iff_of_isIntegerValued hu1 hμ_int hμ_top hx, hcard_eq x hx]
    have hcard_le := card_le_of_lt_sortDesc w r₀
      ((weakHubsWeight n α δ w).filter (fun j : Fin n ↦ x ≤ ε * w j)) fun j hj ↦
        lt_of_mul_lt_mul_left
          (by rw [← hwu_eq]; exact hgt.trans_le (Finset.mem_filter.mp hj).2) hε.le
    exact_mod_cast (hcard_le.trans_lt (by dsimp only [r₀]; omega))

/-- Measurability of $w \mapsto W_{(u)}(w)$. -/
@[fun_prop]
theorem measurable_kthLargestWeight {n : ℕ} (u : ℕ) : Measurable (kthLargestWeight (n := n) u) := by
  by_cases hu : 1 ≤ u ∧ u ≤ n
  · refine measurable_of_Ici fun c ↦ ?_
    change MeasurableSet {w : Fin n → ℝ | c ≤ kthLargestWeight u w}
    rw [show {w : Fin n → ℝ | c ≤ kthLargestWeight u w} =
        ⋃ (S : Finset (Fin n)) (_ : S.card = u), ⋂ i ∈ S, {w : Fin n → ℝ | c ≤ w i} by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
      let r₀ : Fin n := ⟨u - 1, by omega⟩
      rw [kthLargestWeight_def, dite_eq_left hu]
      refine ⟨fun hc ↦ ⟨(Finset.Iic r₀).image (Tuple.sortDesc w), by
          rw [Finset.card_image_of_injective _ (Tuple.sortDesc w).injective, Fin.card_Iic]
          dsimp only [r₀]; omega,
        fun i hi ↦ ?_⟩, fun ⟨S, hScard, hS⟩ ↦ ?_⟩
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
        exact hc.trans (Tuple.antitone_sortDesc w (Finset.mem_Iic.mp hr))
      · by_contra hlt
        have hle := card_le_of_lt_sortDesc w r₀ S fun i hi ↦ (not_le.mp hlt).trans_le (hS i hi)
        dsimp only [r₀] at hle; omega]
    exact MeasurableSet.iUnion fun S ↦ MeasurableSet.iUnion fun _ ↦
      Finset.measurableSet_biInter S fun i _ ↦
        measurableSet_le measurable_const (measurable_pi_apply i)
  · rw [show kthLargestWeight (n := n) u = fun _ ↦ 0 from
      funext fun w ↦ kthLargestWeight_of_not_mem hu w]
    exact measurable_const

/-- Measurability of $w \mapsto v_u(w)$ on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_kthLargestWeightVertex {n : ℕ} (hn : 1 ≤ n) (u : ℕ) :
    Measurable (kthLargestWeightVertex hn u) := by
  refine measurable_to_countable' fun v ↦ ?_
  let r₀ : Fin n := ⟨min (u - 1) (n - 1), by omega⟩
  have hperm (σ : Equiv.Perm (Fin n)) :
      MeasurableSet {w : Fin n → ℝ | Tuple.sortDesc w = σ} := by
    rw [show {w : Fin n → ℝ | Tuple.sortDesc w = σ} =
        (⋂ (a : Fin n) (b : Fin n) (_ : a ≤ b), {w : Fin n → ℝ | w (σ b) ≤ w (σ a)}) ∩
        (⋂ (a : Fin n) (b : Fin n) (_ : a ≤ b) (_ : σ b < σ a),
          {w : Fin n → ℝ | w (σ a) ≠ w (σ b)}) by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      rw [eq_comm, Tuple.eq_sortDesc_iff]
      refine ⟨fun ⟨ha, hs⟩ ↦ ⟨fun a b hab ↦ ha hab, fun a b hab hlt heq ↦
        not_le_of_gt hlt (hs hab heq)⟩, fun ⟨ha, hs⟩ ↦ ⟨fun a b hab ↦ ha a b hab,
          fun a b hab heq ↦ by_contra fun hnot ↦ hs a b hab (not_le.mp hnot) heq⟩⟩]
    exact (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_pi_apply (σ b)) (measurable_pi_apply (σ a))).inter
      (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun _ ↦
          (measurableSet_eq_fun (measurable_pi_apply (σ a)) (measurable_pi_apply (σ b))).compl)
  rw [show kthLargestWeightVertex hn u ⁻¹' ({v} : Set (Fin n)) =
      ⋃ (σ : Equiv.Perm (Fin n)) (_ : σ r₀ = v), {w : Fin n → ℝ | Tuple.sortDesc w = σ} by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, kthLargestWeightVertex_def, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    exact ⟨fun hv ↦ ⟨Tuple.sortDesc w, hv, rfl⟩, fun ⟨σ, hσ, hEq⟩ ↦ hEq ▸ hσ⟩]
  exact MeasurableSet.iUnion fun σ ↦ MeasurableSet.iUnion fun _ ↦ hperm σ

/-- Measurability of $G \mapsto \Delta_{(u)}(G)$ on `SimpleGraph (Fin n)`. -/
@[fun_prop]
theorem measurable_kthLargestDegree {n : ℕ} (u : ℕ) :
    Measurable (kthLargestDegree (n := n) u) :=
  Measurable.of_discrete

/-! ### 3. Uniform degree concentration (Lemma 6.3) -/

/-- Two-sided Hoeffding inequality for a binomial random variable $\mathrm{Bin}(m, p)$: for
$\eta \ge 0$, $\mathbb{P}(|\mathrm{Bin}(m, p) / m - p| > \eta) \le 2 \exp(-2 m \eta^2)$. -/
theorem binomial_real_abs_div_sub_gt_le_exp_hoeffding (m : ℕ) (p : unitInterval)
    {η : ℝ} (hη : 0 ≤ η) :
    (Bin(m, p)).real {k : ℕ | η < |(k : ℝ) / (m : ℝ) - (p : ℝ)|} ≤
      2 * Real.exp (-2 * (m : ℝ) * η ^ 2) := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
  · simp only [Nat.cast_zero, div_zero, zero_sub, abs_neg, mul_zero, zero_mul, Real.exp_zero,
      mul_one]
    rcases lt_or_ge η |(p : ℝ)| with _ | hge
    · exact measureReal_le_one.trans (by norm_num)
    · rw [show {k : ℕ | η < |(p : ℝ)|} = ∅ by ext k; simp [not_lt_of_ge hge], measureReal_empty]
      norm_num
  · have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    let ν : Fin m → Measure ℕ := fun _ ↦ Ber((1 : ℕ), 0, p)
    let μ : Measure (Fin m → ℕ) := Measure.pi ν
    have hcoord (i : Fin m) : HasLaw (fun ω : Fin m → ℕ ↦ ω i) (ν i) μ :=
      (measurePreserving_eval ν i).hasLaw
    have hsum_law : HasLaw (fun ω : Fin m → ℕ ↦ ∑ i : Fin m, ω i) Bin(m, p) μ := by
      simpa [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
        (iIndepFun_pi (μ := ν) (fun _ ↦ aemeasurable_id)) hcoord
    have hone_side (s : ℝ) (hs1 : s = 1 ∨ s = -1) :
        μ.real {ω : Fin m → ℕ | (m : ℝ) * η ≤ ∑ i : Fin m, (s * (ω i : ℝ) - s * (p : ℝ))} ≤
          Real.exp (-2 * (m : ℝ) * η ^ 2) := by
      let X : Fin m → (Fin m → ℕ) → ℝ := fun i ω ↦ s * (ω i : ℝ) - s * (p : ℝ)
      have hIndep : iIndepFun X μ :=
        (iIndepFun_pi (μ := ν) (fun _ ↦ aemeasurable_id)).comp
          (fun _ k ↦ s * (k : ℝ) - s * (p : ℝ)) (fun _ ↦ Measurable.of_discrete)
      have hmean (i : Fin m) : μ[fun ω : Fin m → ℕ ↦ s * (ω i : ℝ)] = s * (p : ℝ) := by
        rw [integral_const_mul]; congr 1
        exact TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
          (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin m ↦ p) i)
      have hsubG (i : Fin m) : HasSubgaussianMGF (X i) ((1 / 2 : ℝ≥0) ^ 2) μ := by
        have hae_01 : ∀ᵐ ω ∂μ, ω i = 0 ∨ ω i = 1 := by
          rw [ae_iff, show {ω : Fin m → ℕ | ¬ (ω i = 0 ∨ ω i = 1)} =
              (fun ω : Fin m → ℕ ↦ ω i) ⁻¹' ({0, 1} : Set ℕ)ᶜ by ext ω; simp,
            ← Measure.map_apply (measurable_pi_apply i) MeasurableSet.of_discrete,
            (hcoord i).map_eq]
          exact bernoulliMeasure_apply_of_notMem_of_notMem p MeasurableSet.of_discrete
            (by simp) (by simp)
        have hae01 : ∀ᵐ ω ∂μ, (ω i : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
          hae_01.mono fun ω hω ↦ by rcases hω with h0 | h0 <;> simp [h0]
        have hae_s : ∀ᵐ ω ∂μ, s * (ω i : ℝ) ∈ Set.Icc (min 0 s) (max 0 s) := by
          filter_upwards [hae01] with ω hω
          rcases hs1 with rfl | rfl
          · simpa using hω
          · simp only [neg_one_mul, Set.mem_Icc, min_eq_right (by norm_num : (-1 : ℝ) ≤ 0),
              max_eq_left (by norm_num : (-1 : ℝ) ≤ 0)]
            exact ⟨by linarith [hω.2], by linarith [hω.1]⟩
        have hlen : ‖max 0 s - min 0 s‖₊ = 1 := by rcases hs1 with rfl | rfl <;> ext <;> norm_num
        simpa [X, hmean i, hlen] using
          hasSubgaussianMGF_of_mem_Icc Measurable.of_discrete.aemeasurable hae_s
      calc μ.real {ω : Fin m → ℕ | (m : ℝ) * η ≤ ∑ i : Fin m, X i ω}
          ≤ Real.exp (-((m : ℝ) * η) ^ 2 /
              (2 * ↑(∑ _i ∈ (Finset.univ : Finset (Fin m)), ((1 / 2 : ℝ≥0) ^ 2)))) :=
            HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndep (s := Finset.univ)
              (fun i _ ↦ hsubG i) (mul_nonneg hm_real.le hη)
        _ = Real.exp (-2 * (m : ℝ) * η ^ 2) := by
            congr 1; simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            field_simp [hm_real.ne']
    have hsplit :
        {k : ℕ | η < |(k : ℝ) / (m : ℝ) - (p : ℝ)|} ⊆
          {k : ℕ | (m : ℝ) * η ≤ 1 * (k : ℝ) - 1 * ((m : ℝ) * (p : ℝ))} ∪
            {k : ℕ | (m : ℝ) * η ≤ (-1) * (k : ℝ) - (-1) * ((m : ℝ) * (p : ℝ))} := by
      intro k hk; rw [Set.mem_ofPred_eq, lt_abs] at hk
      rcases hk with hgt | hlt
      · left; have h1 : η + (p : ℝ) < (k : ℝ) / (m : ℝ) := by linarith
        have := (lt_div_iff₀ hm_real).mp h1
        simp only [Set.mem_ofPred_eq]; linarith
      · right; have h2 : (k : ℝ) / (m : ℝ) < (p : ℝ) - η := by linarith
        have := (div_lt_iff₀ hm_real).mp h2
        simp only [Set.mem_ofPred_eq]; linarith
    have hlaw_side (s : ℝ) :
        (Bin(m, p)).real {k : ℕ | (m : ℝ) * η ≤ s * (k : ℝ) - s * ((m : ℝ) * (p : ℝ))} =
          μ.real {ω : Fin m → ℕ | (m : ℝ) * η ≤ ∑ i : Fin m, (s * (ω i : ℝ) - s * (p : ℝ))} := by
      rw [← hsum_law.measureReal_eq
        (p := fun k : ℕ ↦ (m : ℝ) * η ≤ s * (k : ℝ) - s * ((m : ℝ) * (p : ℝ))) .of_discrete]
      congr 1; ext ω
      simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, Nat.cast_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (Bin(m, p)).real {k : ℕ | η < |(k : ℝ) / (m : ℝ) - (p : ℝ)|}
        ≤ (Bin(m, p)).real {k : ℕ | (m : ℝ) * η ≤ 1 * (k : ℝ) - 1 * ((m : ℝ) * (p : ℝ))} +
            (Bin(m, p)).real {k : ℕ | (m : ℝ) * η ≤ (-1) * (k : ℝ) - (-1) * ((m : ℝ) * (p : ℝ))} :=
          (measureReal_mono hsplit (measure_ne_top Bin(m, p) _)).trans (measureReal_union_le _ _)
      _ ≤ 2 * Real.exp (-2 * (m : ℝ) * η ^ 2) := by
          rw [hlaw_side 1, hlaw_side (-1)]
          linarith [hone_side 1 (Or.inl rfl), hone_side (-1) (Or.inr rfl)]

/-- Disintegration of the joint event `P(ω.1 i, degreeRV n i ω)` under `modelLaw n α ε` as the
Pareto expectation of the conditional `Bin(n - 1, condEdgeProbUnit α ε x)` probability. -/
theorem modelLaw_real_degreeRV_event {n : ℕ} (α ε : ℝ) (i : Fin n) {P : ℝ → ℕ → Prop}
    (hP : ∀ k : ℕ, MeasurableSet {x : ℝ | P x k}) :
    (modelLaw n α ε).real {ω : SampleSpace n | P (ω.1 i) (degreeRV n i ω)} =
      ∫ x : ℝ, (Bin(n - 1, condEdgeProbUnit α ε x)).real {k : ℕ | P x k} ∂paretoLaw α := by
  classical
  have hmeas_evt : MeasurableSet {ω : SampleSpace n | P (ω.1 i) (degreeRV n i ω)} := by
    rw [show {ω : SampleSpace n | P (ω.1 i) (degreeRV n i ω)} =
        ⋃ k ∈ Finset.Iic (n - 1),
          {ω : SampleSpace n | P (ω.1 i) k} ∩ {ω : SampleSpace n | degreeRV n i ω = k} by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_Iic]
      exact ⟨fun h ↦ ⟨degreeRV n i ω, degreeRV_le_pred i ω, h, rfl⟩,
        fun ⟨k, _, h1, hk⟩ ↦ hk.symm ▸ h1⟩]
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
      ((hP k).preimage ((measurable_pi_apply i).comp measurable_fst)).inter
        (measurableSet_eq_fun (measurable_degreeRV n i) measurable_const)
  rw [← integral_indicator_one hmeas_evt]
  have hsum_lhs :
      (fun ω : SampleSpace n ↦
        ({ω' : SampleSpace n | P (ω'.1 i) (degreeRV n i ω')}).indicator
          (1 : SampleSpace n → ℝ) ω) =
        fun ω ↦ ∑ m ∈ Finset.Iic (n - 1),
          (if P (ω.1 i) m then (1 : ℝ) else 0) * (if degreeRV n i ω = m then (1 : ℝ) else 0) := by
    ext ω
    by_cases hω : P (ω.1 i) (degreeRV n i ω)
    · rw [Set.indicator_of_mem hω, Pi.one_apply, Finset.sum_eq_single (degreeRV n i ω)]
      · simp [hω]
      · intro m _ hm; simp [hm.symm]
      · intro hnot; exact (hnot (Finset.mem_Iic.mpr (degreeRV_le_pred i ω))).elim
    · rw [Set.indicator_of_notMem hω]; symm
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hm : degreeRV n i ω = m
      · rw [hm] at hω; simp [hω]
      · simp [hm]
  have hrhs_eq :
      (fun x : ℝ ↦ (Bin(n - 1, condEdgeProbUnit α ε x)).real {k : ℕ | P x k}) =
        fun x : ℝ ↦ ∑ m ∈ Finset.Iic (n - 1),
          if P x m then ((n - 1).choose m : ℝ) * (condEdgeProbUnit α ε x : ℝ) ^ m *
            (1 - (condEdgeProbUnit α ε x : ℝ)) ^ (n - 1 - m) else 0 :=
    funext fun x ↦ binomial_real_eq_sum_Iic (n - 1) (condEdgeProbUnit α ε x) (P x)
  rw [hsum_lhs, hrhs_eq]
  have hint_lhs (m : ℕ) :
      Integrable (fun ω : SampleSpace n ↦
        (if P (ω.1 i) m then (1 : ℝ) else 0) * (if degreeRV n i ω = m then (1 : ℝ) else 0))
        (modelLaw n α ε) :=
    integrable_of_measurable_norm_le
      ((Measurable.ite ((hP m).preimage ((measurable_pi_apply i).comp measurable_fst))
        (measurable_const (a := (1 : ℝ))) (measurable_const (a := (0 : ℝ)))).mul
        (Measurable.ite (measurableSet_eq_fun (measurable_degreeRV n i) measurable_const)
          (measurable_const (a := (1 : ℝ))) (measurable_const (a := (0 : ℝ)))))
      (C := 1) fun ω ↦ by
        split_ifs <;> norm_num
  have hint_rhs (m : ℕ) :
      Integrable (fun x : ℝ ↦
        if P x m then ((n - 1).choose m : ℝ) * (condEdgeProbUnit α ε x : ℝ) ^ m *
          (1 - (condEdgeProbUnit α ε x : ℝ)) ^ (n - 1 - m) else 0) (paretoLaw α) := by
    have hm_c := measurable_coe_condEdgeProbUnit α ε
    refine integrable_of_measurable_norm_le
      (Measurable.ite (hP m) ((measurable_const.mul (hm_c.pow_const m)).mul
        ((measurable_const.sub hm_c).pow_const (n - 1 - m))) measurable_const)
      (C := ((n - 1).choose m : ℝ)) fun x ↦ ?_
    have hp0 := (condEdgeProbUnit α ε x).2.1; have hp1 := (condEdgeProbUnit α ε x).2.2
    have hfac0 : 0 ≤ ((n - 1).choose m : ℝ) * (condEdgeProbUnit α ε x : ℝ) ^ m *
        (1 - (condEdgeProbUnit α ε x : ℝ)) ^ (n - 1 - m) := by positivity
    have hpow1 : (condEdgeProbUnit α ε x : ℝ) ^ m *
        (1 - (condEdgeProbUnit α ε x : ℝ)) ^ (n - 1 - m) ≤ 1 :=
      (mul_le_mul (pow_le_one₀ hp0 hp1) (pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith))
        (pow_nonneg (sub_nonneg.mpr hp1) _) zero_le_one).trans_eq (mul_one 1)
    have hfac_le : ((n - 1).choose m : ℝ) * (condEdgeProbUnit α ε x : ℝ) ^ m *
        (1 - (condEdgeProbUnit α ε x : ℝ)) ^ (n - 1 - m) ≤ ((n - 1).choose m : ℝ) := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg _)).trans_eq (mul_one _)
    split_ifs <;> simp only [abs_zero, Nat.cast_nonneg, abs_of_nonneg hfac0, hfac_le]
  rw [integral_finsetSum _ fun m _ ↦ hint_lhs m, integral_finsetSum _ fun m _ ↦ hint_rhs m]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hψm : Integrable (fun x : ℝ ↦ if P x m then (1 : ℝ) else 0) (paretoLaw α) :=
    integrable_of_measurable_norm_le
      (Measurable.ite (hP m) measurable_const measurable_const)
      (C := 1) fun x ↦ by split_ifs <;> norm_num
  rw [integral_mul_degreeRV_modelLaw n α ε i hψm (fun k : ℕ ↦ if k = m then (1 : ℝ) else 0)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [integral_binomial, Finset.sum_eq_single m]
  · simp [smul_eq_mul]
  · intro k _ hk; simp [hk]
  · intro hnot; exact (hnot hm).elim

private lemma coe_condEdgeProbUnit_eq_degreeProfile {α ε x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 ≤ ε) (hx : 1 ≤ x) :
    (condEdgeProbUnit α ε x : ℝ) = degreeProfile α (ε * x) := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · rw [coe_condEdgeProbUnit, zero_mul, degreeProfile_def, ite_eq_left ⟨hα0, hα1⟩,
      ite_eq_left (le_refl (0 : ℝ))]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [Pi.zero_apply, coe_edgeProbUnit, zero_mul, zero_mul,
      min_eq_left zero_le_one, max_self]
  · have hx_pos : 0 < x := zero_lt_one.trans_le hx
    rw [coe_condEdgeProbUnit_eq hα0 hε_pos hx_pos]
    by_cases hle : x ≤ 1 / ε
    · have hex_le : ε * x ≤ 1 := (le_div_iff₀' hε_pos).mp hle
      rw [ite_eq_left hle, ite_eq_left hα1.ne]
      have hne : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
      have hne' : α - 1 ≠ 0 := sub_ne_zero.mpr hα1.ne
      rcases eq_or_lt_of_le hex_le with hex1 | hex_lt1
      · rw [hex1, degreeProfile_of_ge_one hα0 hα1 le_rfl, Real.one_rpow, mul_one]
        field_simp [hne, hne']; ring
      · rw [degreeProfile_of_mem_Ioo hα0 hα1 (mul_pos hε_pos hx_pos) hex_lt1]
        field_simp [hne, hne']; ring
    · rw [ite_eq_right hle, degreeProfile_of_ge_one hα0 hα1
        ((div_lt_iff₀' hε_pos).mp (not_le.mp hle)).le]

private def absDegreeDenPred (d : ℕ) (α ε η x : ℝ) (k : ℕ) : Prop :=
  η < |(k : ℝ) / (d : ℝ) - degreeProfile α (ε * x)|

private lemma modelLaw_real_abs_degreeRV_div_den_sub_gt_le {n : ℕ} (d : ℕ)
    {α ε η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 ≤ ε)
    (hbin : ∀ p : unitInterval,
      (Bin(n - 1, p)).real {k : ℕ | η < |(k : ℝ) / (d : ℝ) - (p : ℝ)|} ≤
        2 * Real.exp (-2 * ((n - 1 : ℕ) : ℝ) * η ^ 2)) (i : Fin n) :
    (modelLaw n α ε).real
        {ω : SampleSpace n |
          η < |(degreeRV n i ω : ℝ) / (d : ℝ) - degreeProfile α (ε * ω.1 i)|} ≤
      2 * Real.exp (-2 * ((n - 1 : ℕ) : ℝ) * η ^ 2) := by
  classical
  have hP_meas (k : ℕ) : MeasurableSet {x : ℝ | absDegreeDenPred d α ε η x k} :=
    measurableSet_lt measurable_const
      ((measurable_const.sub ((continuous_degreeProfile hα0 hα1).measurable.comp
        (measurable_const.mul measurable_id))).norm)
  change (modelLaw n α ε).real
    {ω : SampleSpace n | absDegreeDenPred d α ε η (ω.1 i) (degreeRV n i ω)} ≤ _
  rw [modelLaw_real_degreeRV_event α ε i hP_meas]
  have hae_le :
      ∀ᵐ x ∂paretoLaw α,
        (Bin(n - 1, condEdgeProbUnit α ε x)).real {k : ℕ | absDegreeDenPred d α ε η x k} ≤
          2 * Real.exp (-2 * ((n - 1 : ℕ) : ℝ) * η ^ 2) := by
    filter_upwards [ae_one_le_paretoLaw α] with x hx
    unfold absDegreeDenPred; rw [← coe_condEdgeProbUnit_eq_degreeProfile hα0 hα1 hε hx]
    exact hbin (condEdgeProbUnit α ε x)
  have hint_lhs :
      Integrable (fun x : ℝ ↦
        (Bin(n - 1, condEdgeProbUnit α ε x)).real {k : ℕ | absDegreeDenPred d α ε η x k})
        (paretoLaw α) := by
    have hm_c := measurable_coe_condEdgeProbUnit α ε
    refine integrable_of_measurable_norm_le ?_ (C := 1) fun _ ↦ by
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    rw [funext fun x ↦
      binomial_real_eq_sum_Iic (n - 1) (condEdgeProbUnit α ε x) (absDegreeDenPred d α ε η x)]
    exact Finset.measurable_sum (Finset.Iic (n - 1)) fun k _ ↦
      Measurable.ite (hP_meas k)
        ((measurable_const.mul (hm_c.pow_const k)).mul ((measurable_const.sub hm_c).pow_const _))
        measurable_const
  exact (integral_mono_ae hint_lhs (integrable_const _) hae_le).trans_eq (by simp)

/-- Single-vertex exponential tail concentration around $h(\varepsilon W_i)$ with denominator
$n - 1$ (Lemma 6.3, eq. (1898)). -/
theorem modelLaw_real_abs_degreeRV_div_pred_sub_gt_le {n : ℕ} (_hn : 2 ≤ n)
    {α ε η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 ≤ ε) (hη : 0 ≤ η) (i : Fin n) :
    (modelLaw n α ε).real
        {ω : SampleSpace n |
          η < |(degreeRV n i ω : ℝ) / ((n - 1 : ℕ) : ℝ) - degreeProfile α (ε * ω.1 i)|} ≤
      2 * Real.exp (-2 * ((n - 1 : ℕ) : ℝ) * η ^ 2) :=
  modelLaw_real_abs_degreeRV_div_den_sub_gt_le (n - 1) hα0 hα1 hε
    (fun p ↦ binomial_real_abs_div_sub_gt_le_exp_hoeffding (n - 1) p hη) i

private lemma modelLaw_real_abs_degreeRV_div_sub_gt_le {n : ℕ} (hn : 2 ≤ n)
    {α ε η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 ≤ ε) (hη : 0 ≤ η) (i : Fin n) :
    (modelLaw n α ε).real
        {ω : SampleSpace n |
          η < |(degreeRV n i ω : ℝ) / (n : ℝ) - degreeProfile α (ε * ω.1 i)|} ≤
      2 * Real.exp (-2 * ((n - 1 : ℕ) : ℝ) * η ^ 2) := by
  refine modelLaw_real_abs_degreeRV_div_den_sub_gt_le n hα0 hα1 hε (fun p ↦ ?_) i
  rw [← show ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) by rw [Nat.sub_add_cancel (by omega)]]
  exact binomial_real_abs_div_succ_sub_gt_le_exp (by omega) p hη

/-- Uniform exponential concentration across all $n$ vertices (Lemma 6.3, eq. (1876)). -/
theorem modelLaw_real_exists_abs_degreeRV_div_sub_gt_le {n : ℕ} (hn : 2 ≤ n)
    {α ε η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    (modelLaw n α ε).real
        {ω : SampleSpace n |
          ∃ i : Fin n, η < |(degreeRV n i ω : ℝ) / (n : ℝ) - degreeProfile α (ε * ω.1 i)|} ≤
      2 * (n : ℝ) * Real.exp (-2 * ((n - 1 : ℕ) : ℝ) * η ^ 2) := by
  have hsub :
      {ω : SampleSpace n |
        ∃ i : Fin n, η < |(degreeRV n i ω : ℝ) / (n : ℝ) - degreeProfile α (ε * ω.1 i)|} ⊆
      ⋃ i : Fin n,
        {ω : SampleSpace n |
          η < |(degreeRV n i ω : ℝ) / (n : ℝ) - degreeProfile α (ε * ω.1 i)|} := by
    intro ω ⟨i, hi⟩; exact Set.mem_iUnion.mpr ⟨i, hi⟩
  calc (modelLaw n α ε).real
          {ω : SampleSpace n |
            ∃ i : Fin n, η < |(degreeRV n i ω : ℝ) / (n : ℝ) - degreeProfile α (ε * ω.1 i)|}
      ≤ ∑ i : Fin n,
          (modelLaw n α ε).real
            {ω : SampleSpace n |
              η < |(degreeRV n i ω : ℝ) / (n : ℝ) - degreeProfile α (ε * ω.1 i)|} :=
        (measureReal_mono hsub (measure_ne_top (modelLaw n α ε) _)).trans
          (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ _i : Fin n, 2 * Real.exp (-2 * ((n - 1 : ℕ) : ℝ) * η ^ 2) :=
        Finset.sum_le_sum fun i _ ↦
          modelLaw_real_abs_degreeRV_div_sub_gt_le hn hα0 hα1 hε hη i
    _ = 2 * (n : ℝ) * Real.exp (-2 * ((n - 1 : ℕ) : ℝ) * η ^ 2) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma tendsto_nat_mul_exp_neg_sub_one (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * Real.exp (-c * ((n - 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 := h1.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hev :
      (fun n : ℕ ↦ 2 * (n : ℝ) * Real.exp (-c * ((n - 1 : ℕ) : ℝ))) =ᶠ[atTop]
        fun n : ℕ ↦ (2 * Real.exp c / c) * ((c * (n : ℝ)) * Real.exp (-(c * (n : ℝ)))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Nat.cast_sub hn, Nat.cast_one, show -c * ((n : ℝ) - 1) = c + -(c * (n : ℝ)) by ring,
      Real.exp_add]
    field_simp [hc.ne']
  simpa using ((tendsto_const_nhds (x := 2 * Real.exp c / c)).mul h2).congr' hev.symm

/-- Uniform concentration of rescaled vertex degrees around $h(\varepsilon_n W_i)$ in probability
as $n \to \infty$ (Lemma 6.3, eq. (1876)). -/
theorem tendsto_prob_sup_abs_degree_div_sub_degreeProfile_gt_of_tendsto {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {ε : ℕ → ℝ} (hε : ∀ᶠ n in atTop, 0 ≤ ε n)
    {η : ℝ} (hη : 0 < η) :
    Tendsto
      (fun n : ℕ ↦
        (modelLaw n α (ε n)).real
          {ω : SampleSpace n |
            ∃ i : Fin n,
              η < |(degreeRV n i ω : ℝ) / (n : ℝ) - degreeProfile α (ε n * ω.1 i)|})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nat_mul_exp_neg_sub_one (2 * η ^ 2) (by positivity))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2, hε] with n hn hεn
  have hbound := modelLaw_real_exists_abs_degreeRV_div_sub_gt_le hn hα0 hα1 hεn hη.le
  simpa only [show -2 * ((n - 1 : ℕ) : ℝ) * η ^ 2 = -(2 * η ^ 2) * ((n - 1 : ℕ) : ℝ)
    by ring] using hbound

/-- Uniform degree concentration under canonical scaling
$\varepsilon_n = (\lambda / n)^{1 / \alpha}$ (Lemma 6.3). -/
theorem tendsto_prob_sup_abs_degree_div_sub_degreeProfile_gt {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) {η : ℝ} (hη : 0 < η) :
    Tendsto
      (fun n : ℕ ↦
        (modelLaw n α (canonicalEps α lam n)).real
          {ω : SampleSpace n |
            ∃ i : Fin n,
              η < |(degreeRV n i ω : ℝ) / (n : ℝ) -
                degreeProfile α (canonicalEps α lam n * ω.1 i)|})
      atTop (𝓝 0) :=
  tendsto_prob_sup_abs_degree_div_sub_degreeProfile_gt_of_tendsto hα0 hα1
    (Eventually.of_forall fun n ↦ (canonicalEps_pos α hlam n).le) hη

/-- Concentration of $D_n(v_u) / n - h(\varepsilon_n W_{(u)}) \xrightarrow{\mathbb{P}} 0$ for the
$u$-th heaviest vertex $v_u$ (Lemma 6.3, eq. (1880)). -/
theorem tendsto_prob_abs_degree_vertex_div_sub_degreeProfile_gt_of_tendsto {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {ε : ℕ → ℝ} (hε : ∀ᶠ n in atTop, 0 ≤ ε n)
    {u : ℕ} (hu : 1 ≤ u) {η : ℝ} (hη : 0 < η) :
    Tendsto
      (fun n : ℕ ↦
        (modelLaw n α (ε n)).real
          {ω : SampleSpace n |
            if hn : 1 ≤ n then
              η < |(degreeRV n (kthLargestWeightVertex hn u ω.1) ω : ℝ) / (n : ℝ) -
                degreeProfile α (ε n * kthLargestWeight u ω.1)|
            else False})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_prob_sup_abs_degree_div_sub_degreeProfile_gt_of_tendsto hα0 hα1 hε hη)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop u] with n hun
  have hn : 1 ≤ n := hu.trans hun
  refine measureReal_mono fun ω hω ↦ ?_
  dsimp only [Set.mem_ofPred_eq] at hω ⊢
  rw [dite_eq_left hn, ← weight_kthLargestWeightVertex hn hu hun ω.1] at hω
  exact ⟨kthLargestWeightVertex hn u ω.1, hω⟩

end Papers.arxiv_2610_29564
