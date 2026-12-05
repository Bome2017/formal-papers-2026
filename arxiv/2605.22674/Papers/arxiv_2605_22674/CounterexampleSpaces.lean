module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Björn and Jana Björn,
   "Quasicontinuity of N^{1,\infty} functions and the Vitali-Carathéodory property on general
   metric spaces", arXiv:2605.22674 (v1), https://arxiv.org/abs/2605.22674v1. Original paper
   copyright (c) 2026 Anders Björn and Jana Björn, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/
public import Papers.arxiv_2605_22674.Defs

/-!
# Concrete Counterexample and Benchmark Metric Measure Spaces for $N^{1,\infty}$

This module constructs the concrete countable metric measure spaces witnessing the sharpness and
non-implication statements for Newtonian spaces $N^{1,\infty}(\mathcal{P})$, the Sobolev
$C_\infty$-capacity, (weak) quasicontinuity, and the Vitali--Carathéodory property on $L^\infty$,
following Anders Björn and Jana Björn, *Quasicontinuity of $N^{1,\infty}$ functions and the
Vitali--Carathéodory property on general metric spaces* (`arXiv:2605.22674v1`).

## Main declarations

- `Papers.arxiv_2605_22674.dyadicSeqSet`, `Papers.arxiv_2605_22674.DyadicSeqSpace`,
  `Papers.arxiv_2605_22674.dyadicZero`, `Papers.arxiv_2605_22674.dyadicPt`: the compact countable
  dyadic sequence space $\mathcal{P} = \{0\} \cup \{2^{-n} : n \in \mathbb{Z}^+\} \subset
  \mathbb{R}$, with isolated dyadic points, non-isolated limit point $0$, and discrete punctured
  complement $\mathcal{P} \setminus \{0\}$.
- `Papers.arxiv_2605_22674.dyadicVCMeasure`, `Papers.arxiv_2605_22674.dyadicZeroIndicator`,
  `Papers.arxiv_2605_22674.hasVitaliCaratheodoryInfty_dyadicVCMeasure`,
  `Papers.arxiv_2605_22674.isOuterInftyCapacity_dyadicVCMeasure`,
  `Papers.arxiv_2605_22674.not_isWeaklyQuasicontinuous_dyadicZeroIndicator`,
  `Papers.arxiv_2605_22674.not_exists_isQuasicontinuous_repr_dyadicZeroIndicator`,
  `Papers.arxiv_2605_22674.not_continuous_approx_dyadicZeroIndicator`: the positive-point-mass
  measure $\mu = \delta_0 + \sum_{n=1}^\infty 2^{-n} \delta_{2^{-n}}$ on `DyadicSeqSpace`
  satisfying all standing assumptions, the Vitali--Carathéodory property, and outer capacity (B),
  while failing (A), (F), (G), and density of continuous functions at $\chi_{\{0\}}$.
- `Papers.arxiv_2605_22674.puncturedDyadicMeasure`,
  `Papers.arxiv_2605_22674.sobolevInftyCapacity_punctured_singleton_zero`,
  `Papers.arxiv_2605_22674.not_isOuterInftyCapacity_puncturedDyadicMeasure`,
  `Papers.arxiv_2605_22674.allNewtonianWeaklyQuasicontinuous_puncturedDyadicMeasure`,
  `Papers.arxiv_2605_22674.isWeaklyQuasicontinuous_and_not_continuous_punctured`,
  `Papers.arxiv_2605_22674.not_allNewtonianHaveQuasicontinuousRepr_puncturedDyadicMeasure`: the
  punctured dyadic measure $\sum_{n=1}^\infty 2^{-n} \delta_{2^{-n}}$ on `DyadicSeqSpace`
  satisfying (G) while failing the Vitali--Carathéodory property, (A), (B), and (F), and
  exhibiting a weakly quasicontinuous function in $N^{1,\infty}$ that is not continuous.
- `Papers.arxiv_2605_22674.TwoLimitDyadicSpace`, `Papers.arxiv_2605_22674.twoLimitDyadicMeasure`,
  `Papers.arxiv_2605_22674.not_isOuterInftyCapacity_twoLimitDyadicMeasure`,
  `Papers.arxiv_2605_22674.not_allNewtonianWeaklyQuasicontinuous_twoLimitDyadicMeasure`,
  `Papers.arxiv_2605_22674.not_allNewtonianHaveQuasicontinuousRepr_twoLimitDyadicMeasure`,
  `Papers.arxiv_2605_22674.not_allNewtonianQuasicontinuous_twoLimitDyadicMeasure`: the two-branch
  compact dyadic metric measure space where all four properties (A), (B), (F), and (G) fail
  simultaneously.
- `Papers.arxiv_2605_22674.DiscretePairSpace`, `Papers.arxiv_2605_22674.discretePairMeasure`,
  `Papers.arxiv_2605_22674.WeightedNatSpace`, `Papers.arxiv_2605_22674.weightedNatMeasure`: finite
  compact and countably infinite discrete metric measure spaces satisfying all standing assumptions,
  the Vitali--Carathéodory property, and all four properties (A), (B), (F), and (G).

## Source correspondence

- Weakly quasicontinuous non-continuous witness (`noteLinfty.tex`, Section 1, line 498):
  `Papers.arxiv_2605_22674.isWeaklyQuasicontinuous_and_not_continuous_punctured`.
- Sharpness witnesses for `\label{thm-main}` (`noteLinfty.tex`, Theorem 1.2, lines 525--526 and
  771--775): `Papers.arxiv_2605_22674.DyadicSeqSpace` with
  `Papers.arxiv_2605_22674.dyadicVCMeasure` (failing (A), (F), (G) under Vitali--Carathéodory) and
  `Papers.arxiv_2605_22674.DiscretePairSpace` / `Papers.arxiv_2605_22674.WeightedNatSpace`
  (satisfying (A), (B), (F), (G) under Vitali--Carathéodory).
- Negated implications and joint failure witness in `\label{thm-qcont-char-Linfty}`
  (`noteLinfty.tex`, Theorem 2.2, lines 678--693): `Papers.arxiv_2605_22674.puncturedDyadicMeasure`
  (`(G) \not\Rightarrow (B)` and `(G) \not\Rightarrow (F)`),
  `Papers.arxiv_2605_22674.dyadicVCMeasure` (`(B) \not\Rightarrow (G)`,
  `(B) \not\Rightarrow (F)`, `(B) \not\Rightarrow (A)`), and
  `Papers.arxiv_2605_22674.twoLimitDyadicMeasure` (simultaneous failure of (A), (B), (F), (G)).
- Remark `\label{rmk-1.4}` and Example `\label{ex-2^{-n}-VC}` (`noteLinfty.tex`, Section 3,
  lines 777--818): `Papers.arxiv_2605_22674.DyadicSeqSpace`,
  `Papers.arxiv_2605_22674.dyadicVCMeasure`, `Papers.arxiv_2605_22674.puncturedDyadicMeasure`,
  `Papers.arxiv_2605_22674.dyadicZeroIndicator`,
  `Papers.arxiv_2605_22674.hasVitaliCaratheodoryInfty_dyadicVCMeasure`,
  `Papers.arxiv_2605_22674.isOuterInftyCapacity_dyadicVCMeasure`,
  `Papers.arxiv_2605_22674.not_isWeaklyQuasicontinuous_dyadicZeroIndicator`,
  `Papers.arxiv_2605_22674.not_exists_isQuasicontinuous_repr_dyadicZeroIndicator`,
  `Papers.arxiv_2605_22674.not_continuous_approx_dyadicZeroIndicator`.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_22674

/-! ### Private helpers for countable Borel metric measure spaces -/

section CountableBorelHelpers

@[simp]
private lemma ereal_abs_one : (1 : EReal).abs = 1 := by
  rw [← EReal.coe_one, EReal.abs_def]; simp

private lemma ereal_abs_coe_ennreal (a : ℝ≥0∞) : (a : EReal).abs = a := by
  cases a with
  | top => simp
  | coe r =>
    change ((r : ℝ) : EReal).abs = (r : ℝ≥0∞)
    rw [EReal.abs_def, abs_of_nonneg r.coe_nonneg, ENNReal.ofReal_coe_nnreal]

private lemma measurableSet_of_countable_borel {X : Type*} [Countable X] [TopologicalSpace X]
    [T1Space X] [MeasurableSpace X] [BorelSpace X] (s : Set X) : MeasurableSet s :=
  MeasurableSet.of_discrete

private lemma isComplete_of_countable_borel {X : Type*} [Countable X] [TopologicalSpace X]
    [T1Space X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) : μ.IsComplete :=
  Measure.isComplete_iff.mpr fun _ _ ↦ measurableSet_of_countable_borel _

private lemma isOpenPosMeasure_of_forall_singleton_pos {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} (hpos : ∀ x : X, 0 < μ {x}) : μ.IsOpenPosMeasure :=
  ⟨fun _ _ ⟨x, hx⟩ ↦ ((hpos x).trans_le (measure_mono (singleton_subset_iff.mpr hx))).ne'⟩

private lemma abs_le_linftyENorm_of_singleton_pos {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {x : X} (hx : 0 < μ {x}) (u : X → EReal) : (u x).abs ≤ linftyENorm μ u := by
  by_contra! hlt
  have hzero : μ {y | ¬ (u y).abs ≤ linftyENorm μ u} = 0 :=
    ae_iff.mp (ae_abs_le_linftyENorm μ u)
  exact hx.ne' (measure_mono_null (singleton_subset_iff.mpr (not_le_of_gt hlt)) hzero)

private lemma sobolevInftyCapacity_eq_one_of_forall_singleton_pos {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hpos : ∀ x : X, 0 < μ {x}) {E : Set X}
    (hE : E.Nonempty) : sobolevInftyCapacity μ E = 1 := by
  obtain ⟨x, hx⟩ := hE
  exact sobolevInftyCapacity_eq_one_of_measure_pos μ
    ((hpos x).trans_le (measure_mono (singleton_subset_iff.mpr hx)))

private lemma isOuterInftyCapacity_of_forall_singleton_pos {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hpos : ∀ x : X, 0 < μ {x}) :
    IsOuterInftyCapacity μ := by
  rw [isOuterInftyCapacity_iff]
  intro E
  refine le_antisymm (sobolevInftyCapacity_le_iInf_isOpen μ E) ?_
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact (iInf₂_le ∅ isOpen_empty).trans ((iInf_le _ Subset.rfl).trans (by simp))
  · rw [sobolevInftyCapacity_eq_one_of_forall_singleton_pos hpos hne]
    exact (iInf₂_le Set.univ isOpen_univ).trans
      ((iInf_le _ (subset_univ E)).trans (sobolevInftyCapacity_le_one μ Set.univ))

private lemma hasVitaliCaratheodoryInfty_of_forall_singleton_pos {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} (hpos : ∀ x : X, 0 < μ {x}) :
    HasVitaliCaratheodoryInfty μ := by
  rw [hasVitaliCaratheodoryInfty_iff]
  intro u _
  refine le_antisymm (linftyENorm_le_iInf_lowerSemicontinuous μ u) ?_
  let c : EReal := (linftyENorm μ u : EReal)
  have hmaj : ∀ x, ((u x).abs : EReal) ≤ c := fun x ↦
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr (abs_le_linftyENorm_of_singleton_pos (hpos x) u)
  refine (iInf₂_le (fun _ ↦ c) continuous_const.lowerSemicontinuous).trans
    ((iInf_le _ hmaj).trans ?_)
  exact (linftyENorm_const_le μ c).trans_eq (ereal_abs_coe_ennreal (linftyENorm μ u))

private lemma not_hasVitaliCaratheodoryInfty_of_singleton_eq_zero {X : Type*} [Countable X]
    [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [μ.IsOpenPosMeasure] {x₀ : X} (hx₀ : μ {x₀} = 0) : ¬ HasVitaliCaratheodoryInfty μ := by
  intro hvc
  let u : X → EReal := ({x₀} : Set X).indicator fun _ ↦ (1 : EReal)
  have h0 : linftyENorm μ u = 0 := by
    rw [linftyENorm_def]
    have hcongr : (fun x ↦ (u x).abs) = ({x₀} : Set X).indicator fun _ ↦ (1 : ℝ≥0∞) := by
      ext x; by_cases hx : x = x₀ <;> simp [u, hx]
    rw [hcongr]
    exact essSup_indicator_of_measure_zero μ hx₀ _
  have heq := hasVitaliCaratheodoryInfty_iff.mp hvc (Measurable.of_discrete (f := u))
  rw [h0] at heq
  have hge : (1 / 2 : ℝ≥0∞) ≤ ⨅ (v : X → EReal) (_ : LowerSemicontinuous v)
      (_ : ∀ x, ((u x).abs : EReal) ≤ v x), linftyENorm μ v := by
    refine le_iInf₂ fun v hv_lsc ↦ le_iInf fun hmaj ↦ ?_
    have hv0 : (((1 / 2 : ℝ) : EReal)) < v x₀ := by
      have h1 : (1 : EReal) ≤ v x₀ := by simpa [u] using hmaj x₀
      exact (EReal.coe_lt_coe_iff.mpr (by norm_num : (1 / 2 : ℝ) < 1)).trans_le h1
    let G : Set X := {x | (((1 / 2 : ℝ) : EReal)) < v x}
    have hG_pos : 0 < μ G := (hv_lsc.isOpen_preimage _).measure_pos μ ⟨x₀, hv0⟩
    by_contra! hlt
    have hsub : G ⊆ {x | ¬ (v x).abs ≤ linftyENorm μ v} := fun x hx ↦ by
      refine not_le_of_gt (hlt.trans_le ?_)
      have hx' : (((1 / 2 : ℝ) : EReal)) ≤ v x := le_of_lt hx
      induction hvx : v x with
      | bot => rw [hvx] at hx'; exact absurd hx' (not_le_of_gt (EReal.bot_lt_coe _))
      | coe r =>
        rw [hvx] at hx'
        have hr : (1 / 2 : ℝ) ≤ r := EReal.coe_le_coe_iff.mp hx'
        rw [EReal.abs_def, show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) by
          rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]]
        exact ENNReal.ofReal_le_ofReal (hr.trans (le_abs_self r))
      | top => simp
    exact hG_pos.ne' (measure_mono_null hsub (ae_iff.mp (ae_abs_le_linftyENorm _ v)))
  rw [← heq] at hge
  exact (by simp : ¬ ((1 / 2 : ℝ≥0∞) ≤ 0)) hge

private lemma continuous_of_isQuasicontinuous {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {v : X → EReal} (hv : IsQuasicontinuous μ v) :
    Continuous v := by
  obtain ⟨E, hE_open, hE_cap, hE_cont⟩ :=
    isQuasicontinuous_iff.mp hv (by norm_num : (0 : ℝ) < 1 / 2)
  have hE_empty : E = ∅ := by
    by_contra hne
    rw [sobolevInftyCapacity_eq_one_of_isOpen_nonempty μ hE_open (nonempty_iff_ne_empty.mpr hne)]
      at hE_cap
    have hlt : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact (hE_cap.trans hlt).false
  subst hE_empty
  rw [compl_empty] at hE_cont
  exact continuousOn_univ.mp (continuousOn_iff_continuous_domRestrict.mpr hE_cont)

private lemma memNewtonianInfty_indicator_one_of_countable {X : Type*} [Countable X]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (s : Set X) :
    MemNewtonianInfty μ (s.indicator fun _ ↦ (1 : EReal)) := by
  rw [(hasAlmostNoRectifiableCurvesInfty_of_countable μ).memNewtonianInfty_iff, memLinfty_iff]
  refine ⟨Measurable.of_discrete, ?_⟩
  rw [linftyENorm_def]
  refine (essSup_le_of_ae_le (1 : ℝ≥0∞) (Eventually.of_forall fun x ↦ ?_)).trans_lt
    ENNReal.one_lt_top
  by_cases hx : x ∈ s <;> simp [hx]

private lemma sobolevInftyCapacity_singleton_eq_zero_of_measure_zero {X : Type*} [Countable X]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {x₀ : X}
    (hx₀ : μ {x₀} = 0) : sobolevInftyCapacity μ {x₀} = 0 := by
  let u : X → EReal := ({x₀} : Set X).indicator fun _ ↦ (1 : EReal)
  have hu : MemNewtonianInfty μ u := memNewtonianInfty_indicator_one_of_countable μ {x₀}
  have hle := sobolevInftyCapacity_le_of_memNewtonianInfty (E := {x₀}) hu fun x hx ↦ by
    rw [mem_singleton_iff.mp hx]; simp [u]
  rw [(hasAlmostNoRectifiableCurvesInfty_of_countable μ).newtonianInftyNorm_eq,
    linftyENorm_def] at hle
  have hcongr : (fun x ↦ (u x).abs) = ({x₀} : Set X).indicator fun _ ↦ (1 : ℝ≥0∞) := by
    ext x; by_cases hx : x = x₀ <;> simp [u, hx]
  rw [hcongr, essSup_indicator_of_measure_zero μ hx₀] at hle
  exact nonpos_iff_eq_zero.mp hle

private lemma tsum_half_pow_succ : ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1) = 1 := by
  have hsub : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 :=
    ENNReal.sub_eq_of_eq_add (by simp) (ENNReal.add_halves 1).symm
  calc ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1)
    _ = ∑' n : ℕ, (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n := by congr 1 with n; rw [pow_succ']
    _ = (1 / 2 : ℝ≥0∞) * ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n := ENNReal.tsum_mul_left
    _ = (1 / 2 : ℝ≥0∞) * (1 - 1 / 2)⁻¹ := by rw [ENNReal.tsum_geometric]
    _ = (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)⁻¹ := by rw [hsub]
    _ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)

end CountableBorelHelpers

/-! ### Underlying compact dyadic sequence space `DyadicSeqSpace` -/

/-- Underlying real subset $\mathcal{P} = \{0\} \cup \{2^{-(n+1)} : n \in \mathbb{N}\} \subset
\mathbb{R}$ consisting of $0$ and the positive integer powers $2^{-k}$ ($k \in \mathbb{Z}^+$). -/
noncomputable def dyadicSeqSet : Set ℝ := insert 0 (Set.range fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1))

lemma dyadicSeqSet_def :
    dyadicSeqSet = insert 0 (Set.range fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := rfl

@[simp, grind =]
lemma mem_dyadicSeqSet_iff {x : ℝ} :
    x ∈ dyadicSeqSet ↔ x = 0 ∨ ∃ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = x := Iff.rfl

/-- Compact countable dyadic-limit metric space $\mathcal{P} = \{0\} \cup \{2^{-n} : n \in
\mathbb{Z}^+\}$ equipped with the Euclidean subspace metric from $\mathbb{R}$. -/
@[ext]
structure DyadicSeqSpace where
  /-- Real coordinate in `MeasureTheory.dyadicSeqSet`. -/
  val : ℝ
  /-- Membership witness `val ∈ MeasureTheory.dyadicSeqSet`. -/
  property : val ∈ dyadicSeqSet

/-- Euclidean subspace metric on `MeasureTheory.DyadicSeqSpace` induced by `DyadicSeqSpace.val`. -/
noncomputable instance instMetricSpaceDyadicSeqSpace : MetricSpace DyadicSeqSpace :=
  MetricSpace.induced DyadicSeqSpace.val (fun _ _ ↦ DyadicSeqSpace.ext) inferInstance

@[simp]
lemma dist_dyadicSeqSpace (x y : DyadicSeqSpace) : dist x y = |x.val - y.val| := rfl

/-- `DyadicSeqSpace.val` is an isometric embedding into $\mathbb{R}$. -/
theorem isometry_dyadicSeqSpace_val : Isometry DyadicSeqSpace.val :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- Borel $\sigma$-algebra on `MeasureTheory.DyadicSeqSpace`. -/
noncomputable instance instMeasurableSpaceDyadicSeqSpace : MeasurableSpace DyadicSeqSpace :=
  borel DyadicSeqSpace
/-- `MeasureTheory.DyadicSeqSpace` carries its Borel $\sigma$-algebra. -/
instance instBorelSpaceDyadicSeqSpace : BorelSpace DyadicSeqSpace := ⟨rfl⟩
/-- Open sets in `MeasureTheory.DyadicSeqSpace` are measurable. -/
instance instOpensMeasurableSpaceDyadicSeqSpace : OpensMeasurableSpace DyadicSeqSpace :=
  BorelSpace.opensMeasurable

/-- The limit point $0 \in \mathcal{P}$ of `MeasureTheory.DyadicSeqSpace`. -/
def dyadicZero : DyadicSeqSpace := ⟨0, mem_insert 0 _⟩
lemma dyadicZero_def : dyadicZero = ⟨0, mem_insert 0 _⟩ := rfl
@[simp, grind =] lemma val_dyadicZero : dyadicZero.val = 0 := rfl

/-- The $n$-th dyadic point $2^{-(n+1)} \in \mathcal{P}$ ($n \in \mathbb{N}$, enumerating
$\{2^{-k} : k \in \mathbb{Z}^+\}$). -/
noncomputable def dyadicPt (n : ℕ) : DyadicSeqSpace :=
  ⟨(1 / 2 : ℝ) ^ (n + 1), mem_insert_of_mem 0 ⟨n, rfl⟩⟩
lemma dyadicPt_def (n : ℕ) :
    dyadicPt n = ⟨(1 / 2 : ℝ) ^ (n + 1), mem_insert_of_mem 0 ⟨n, rfl⟩⟩ := rfl
@[simp, grind =] lemma val_dyadicPt (n : ℕ) : (dyadicPt n).val = (1 / 2 : ℝ) ^ (n + 1) := rfl

/-- Every point of `MeasureTheory.DyadicSeqSpace` is either `dyadicZero` or `dyadicPt n` for some
$n \in \mathbb{N}$. -/
theorem eq_dyadicZero_or_exists_dyadicPt (x : DyadicSeqSpace) :
    x = dyadicZero ∨ ∃ n : ℕ, x = dyadicPt n := by
  rcases x.property with h0 | ⟨n, hn⟩
  · exact Or.inl (DyadicSeqSpace.ext h0)
  · exact Or.inr ⟨n, DyadicSeqSpace.ext hn.symm⟩

/-- Every dyadic point $2^{-(n+1)}$ is distinct from the limit point $0$. -/
theorem dyadicPt_ne_zero (n : ℕ) : dyadicPt n ≠ dyadicZero := fun h ↦
  (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1)).ne' (congrArg DyadicSeqSpace.val h)

/-- The enumeration `MeasureTheory.dyadicPt` of $\{2^{-(n+1)} : n \in \mathbb{N}\}$ is injective. -/
theorem dyadicPt_injective : Function.Injective dyadicPt := fun _ _ h ↦
  Nat.succ.inj <| (pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).injective (congrArg DyadicSeqSpace.val h)

/-- The sequence `dyadicPt n` converges to `dyadicZero` as $n \to \infty$. -/
theorem tendsto_dyadicPt : Tendsto dyadicPt atTop (𝓝 dyadicZero) := by
  have hreal : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  exact Metric.tendsto_nhds.mpr fun ε hε ↦ Metric.tendsto_nhds.mp hreal ε hε

/-- `MeasureTheory.DyadicSeqSpace` is nonempty, witnessed by `dyadicZero`. -/
instance instNonemptyDyadicSeqSpace : Nonempty DyadicSeqSpace := ⟨dyadicZero⟩

/-- `MeasureTheory.DyadicSeqSpace` is countable. -/
instance instCountableDyadicSeqSpace : Countable DyadicSeqSpace := by
  refine Function.Surjective.countable (f := fun o : Option ℕ ↦ o.elim dyadicZero dyadicPt)
    fun x ↦ ?_
  rcases eq_dyadicZero_or_exists_dyadicPt x with rfl | ⟨n, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some n, rfl⟩

/-- The underlying subset `MeasureTheory.dyadicSeqSet` is compact in $\mathbb{R}$. -/
theorem isCompact_dyadicSeqSet : IsCompact dyadicSeqSet :=
  ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)).isCompact_insert_range

/-- `MeasureTheory.DyadicSeqSpace` is a compact metric space. -/
instance instCompactSpaceDyadicSeqSpace : CompactSpace DyadicSeqSpace := by
  have : CompactSpace dyadicSeqSet := isCompact_iff_compactSpace.mp isCompact_dyadicSeqSet
  let f : dyadicSeqSet → DyadicSeqSpace := fun r ↦ ⟨r.1, r.2⟩
  have hf_cont : Continuous f := (Isometry.of_dist_eq (f := f) fun _ _ ↦ rfl).continuous
  have hf_surj : Function.Surjective f := fun x ↦ ⟨⟨x.val, x.property⟩, rfl⟩
  rw [← isCompact_univ_iff, ← hf_surj.range_eq]
  exact isCompact_range hf_cont

/-- The singleton `{dyadicZero}` is not open in `MeasureTheory.DyadicSeqSpace`. -/
theorem not_isOpen_singleton_dyadicZero : ¬ IsOpen ({dyadicZero} : Set DyadicSeqSpace) := by
  intro hopen
  obtain ⟨n, hn⟩ := (tendsto_dyadicPt.eventually (hopen.mem_nhds rfl)).exists
  exact dyadicPt_ne_zero n hn

/-- Every dyadic singleton `{dyadicPt n}` is isolated (open) in `MeasureTheory.DyadicSeqSpace`. -/
theorem isOpen_singleton_dyadicPt (n : ℕ) : IsOpen ({dyadicPt n} : Set DyadicSeqSpace) := by
  suffices hball : Metric.ball (dyadicPt n) ((1 / 2 : ℝ) ^ (n + 2)) = {dyadicPt n} by
    rw [← hball]; exact Metric.isOpen_ball
  ext x
  simp only [Metric.mem_ball, mem_singleton_iff]
  refine ⟨fun hlt ↦ ?_, fun h ↦ by subst h; simp⟩
  rw [dist_dyadicSeqSpace, val_dyadicPt] at hlt
  rcases eq_dyadicZero_or_exists_dyadicPt x with rfl | ⟨m, rfl⟩
  · rw [val_dyadicZero, zero_sub, abs_neg, abs_of_pos (by positivity)] at hlt
    have htwo : (1 / 2 : ℝ) ^ (n + 1) = 2 * (1 / 2 : ℝ) ^ (n + 2) := by ring
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) by positivity]
  · rw [val_dyadicPt] at hlt
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (m + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hmn)
      have hge : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) - (1 / 2 : ℝ) ^ (n + 1) := by
        have : (1 / 2 : ℝ) ^ n = 2 * (1 / 2 : ℝ) ^ (n + 1) := by ring
        linarith
      have htwo : (1 / 2 : ℝ) ^ (n + 1) = 2 * (1 / 2 : ℝ) ^ (n + 2) := by ring
      linarith [le_abs_self ((1 / 2 : ℝ) ^ (m + 1) - (1 / 2 : ℝ) ^ (n + 1)),
        show (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) by positivity]
    · rfl
    · have hpow : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (n + 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ hnm)
      have htwo : (1 / 2 : ℝ) ^ (n + 1) = 2 * (1 / 2 : ℝ) ^ (n + 2) := by ring
      linarith [neg_le_abs ((1 / 2 : ℝ) ^ (m + 1) - (1 / 2 : ℝ) ^ (n + 1))]

/-- Every singleton in the punctured subspace `{dyadicZero}ᶜ` is open. -/
theorem isOpen_singleton_compl_dyadicZero (x : ({dyadicZero}ᶜ : Set DyadicSeqSpace)) :
    IsOpen ({x} : Set ({dyadicZero}ᶜ : Set DyadicSeqSpace)) := by
  rcases eq_dyadicZero_or_exists_dyadicPt x.1 with h0 | ⟨n, hn⟩
  · exact (x.2 h0).elim
  · have hpre : (Subtype.val ⁻¹' ({dyadicPt n} : Set DyadicSeqSpace) :
        Set ({dyadicZero}ᶜ : Set DyadicSeqSpace)) = {x} := by
      ext y; simp [← hn, Subtype.ext_iff]
    rw [← hpre]
    exact (isOpen_singleton_dyadicPt n).preimage continuous_subtype_val

/-- The punctured dyadic complement `{dyadicZero}ᶜ` carries the discrete topology. -/
instance instDiscreteTopologyComplDyadicZero :
    DiscreteTopology ({dyadicZero}ᶜ : Set DyadicSeqSpace) :=
  discreteTopology_iff_isOpen_singleton.mpr isOpen_singleton_compl_dyadicZero

/-! ### Positive-point-mass dyadic space (`dyadicVCMeasure`) -/

/-- Weighted atomic measure $\mu = \delta_0 + \sum_{n=0}^\infty 2^{-(n+1)} \delta_{2^{-(n+1)}}$ on
`MeasureTheory.DyadicSeqSpace`, charging every singleton strictly positively. -/
noncomputable def dyadicVCMeasure : Measure DyadicSeqSpace :=
  Measure.dirac dyadicZero +
    Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac (dyadicPt n)

lemma dyadicVCMeasure_def : dyadicVCMeasure =
    Measure.dirac dyadicZero +
      Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac (dyadicPt n) := rfl

/-- `MeasureTheory.dyadicVCMeasure` assigns unit mass to `{dyadicZero}`. -/
@[simp]
theorem dyadicVCMeasure_singleton_zero : dyadicVCMeasure {dyadicZero} = 1 := by
  rw [dyadicVCMeasure_def, add_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.sum_apply _ MeasurableSet.of_discrete]
  have hterm (n : ℕ) :
      (((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac (dyadicPt n)) {dyadicZero} = 0 := by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      indicator_of_notMem (dyadicPt_ne_zero n), mul_zero]
  simp_rw [hterm, tsum_zero]
  simp

/-- `MeasureTheory.dyadicVCMeasure` assigns mass $2^{-(n+1)}$ to `{dyadicPt n}`. -/
@[simp]
theorem dyadicVCMeasure_singleton_dyadicPt (n : ℕ) :
    dyadicVCMeasure {dyadicPt n} = (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
  rw [dyadicVCMeasure_def, add_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    indicator_of_notMem (Ne.symm (dyadicPt_ne_zero n)), zero_add,
    Measure.sum_apply _ MeasurableSet.of_discrete]
  have hterm (m : ℕ) : (((1 / 2 : ℝ≥0∞) ^ (m + 1)) • Measure.dirac (dyadicPt m)) {dyadicPt n} =
      if m = n then (1 / 2 : ℝ≥0∞) ^ (n + 1) else 0 := by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [hmn, dyadicPt_injective.ne hmn]
  simp_rw [hterm]
  exact tsum_ite_eq n _

/-- Every singleton in `MeasureTheory.DyadicSeqSpace` has strictly positive `dyadicVCMeasure`. -/
theorem dyadicVCMeasure_singleton_pos (x : DyadicSeqSpace) : 0 < dyadicVCMeasure {x} := by
  rcases eq_dyadicZero_or_exists_dyadicPt x with rfl | ⟨n, rfl⟩
  · simp
  · rw [dyadicVCMeasure_singleton_dyadicPt]
    exact ENNReal.pow_pos (by simp) _

/-- Total mass of `MeasureTheory.dyadicVCMeasure` equals $2$. -/
theorem dyadicVCMeasure_univ : dyadicVCMeasure Set.univ = 2 := by
  rw [dyadicVCMeasure_def, add_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.sum_apply _ MeasurableSet.of_discrete]
  simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    indicator_univ, Pi.one_apply, mul_one, tsum_half_pow_succ]
  norm_num

/-- `MeasureTheory.dyadicVCMeasure` is a complete measure. -/
instance instIsCompleteDyadicVCMeasure : dyadicVCMeasure.IsComplete :=
  isComplete_of_countable_borel dyadicVCMeasure
/-- `MeasureTheory.dyadicVCMeasure` is a finite measure. -/
instance instIsFiniteMeasureDyadicVCMeasure : IsFiniteMeasure dyadicVCMeasure :=
  ⟨by rw [dyadicVCMeasure_univ]; exact ENNReal.ofNat_lt_top⟩
/-- `MeasureTheory.dyadicVCMeasure` is outer regular. -/
instance instOuterRegularDyadicVCMeasure : dyadicVCMeasure.OuterRegular := inferInstance
/-- `MeasureTheory.dyadicVCMeasure` assigns strictly positive mass to every nonempty open set. -/
instance instIsOpenPosMeasureDyadicVCMeasure : dyadicVCMeasure.IsOpenPosMeasure :=
  isOpenPosMeasure_of_forall_singleton_pos dyadicVCMeasure_singleton_pos
/-- `MeasureTheory.dyadicVCMeasure` is finite on all metric balls. -/
instance instIsFiniteMeasureOnBallsDyadicVCMeasure : IsFiniteMeasureOnBalls dyadicVCMeasure :=
  inferInstance

/-- Extended-real characteristic function $\chi_{\{0\}} : \mathcal{P} \to \overline{\mathbb{R}}$ of
the limit singleton `{dyadicZero}` on `MeasureTheory.DyadicSeqSpace`. -/
noncomputable def dyadicZeroIndicator : DyadicSeqSpace → EReal :=
  ({dyadicZero} : Set DyadicSeqSpace).indicator fun _ ↦ (1 : EReal)

lemma dyadicZeroIndicator_def :
    dyadicZeroIndicator = ({dyadicZero} : Set DyadicSeqSpace).indicator fun _ ↦ (1 : EReal) := rfl
@[simp, grind =] lemma dyadicZeroIndicator_zero : dyadicZeroIndicator dyadicZero = 1 := by
  simp [dyadicZeroIndicator_def]
@[simp, grind =] lemma dyadicZeroIndicator_dyadicPt (n : ℕ) :
    dyadicZeroIndicator (dyadicPt n) = 0 := indicator_of_notMem (dyadicPt_ne_zero n) _

/-- Every nonempty subset of `MeasureTheory.DyadicSeqSpace` has Sobolev $C_\infty$-capacity $1$
with respect to `dyadicVCMeasure`. -/
theorem sobolevInftyCapacity_dyadicVCMeasure_of_nonempty {E : Set DyadicSeqSpace}
    (hE : E.Nonempty) : sobolevInftyCapacity dyadicVCMeasure E = 1 :=
  sobolevInftyCapacity_eq_one_of_forall_singleton_pos dyadicVCMeasure_singleton_pos hE

/-- `L^\infty` on `(DyadicSeqSpace, dyadicVCMeasure)` satisfies the Vitali--Carathéodory
property. -/
theorem hasVitaliCaratheodoryInfty_dyadicVCMeasure : HasVitaliCaratheodoryInfty dyadicVCMeasure :=
  hasVitaliCaratheodoryInfty_of_forall_singleton_pos dyadicVCMeasure_singleton_pos

/-- Under `MeasureTheory.dyadicVCMeasure`, the Sobolev capacity $C_\infty$ is an outer capacity
(property (B) holds). -/
theorem isOuterInftyCapacity_dyadicVCMeasure : IsOuterInftyCapacity dyadicVCMeasure :=
  isOuterInftyCapacity_of_forall_singleton_pos dyadicVCMeasure_singleton_pos

/-- The singleton indicator `dyadicZeroIndicator` belongs to $N^{1,\infty}(\mathcal{P})$ with
respect to `dyadicVCMeasure`. -/
theorem memNewtonianInfty_dyadicZeroIndicator :
    MemNewtonianInfty dyadicVCMeasure dyadicZeroIndicator :=
  memNewtonianInfty_indicator_one_of_countable dyadicVCMeasure {dyadicZero}

/-- The singleton indicator `dyadicZeroIndicator` is not continuous on
`MeasureTheory.DyadicSeqSpace`. -/
theorem not_continuous_dyadicZeroIndicator : ¬ Continuous dyadicZeroIndicator := by
  intro hc
  have ht := (hc.tendsto dyadicZero).comp tendsto_dyadicPt
  simp only [Function.comp_def, dyadicZeroIndicator_dyadicPt, dyadicZeroIndicator_zero] at ht
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)

/-- The singleton indicator `dyadicZeroIndicator` is not weakly quasicontinuous with respect to
`dyadicVCMeasure`. -/
theorem not_isWeaklyQuasicontinuous_dyadicZeroIndicator :
    ¬ IsWeaklyQuasicontinuous dyadicVCMeasure dyadicZeroIndicator := by
  intro hw
  obtain ⟨E, hE_cap, hE_cont⟩ :=
    isWeaklyQuasicontinuous_iff.mp hw (by norm_num : (0 : ℝ) < 1 / 2)
  have hE_empty : E = ∅ := by
    by_contra hne
    rw [sobolevInftyCapacity_dyadicVCMeasure_of_nonempty (nonempty_iff_ne_empty.mpr hne)] at hE_cap
    have hlt : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact (hE_cap.trans hlt).false
  subst hE_empty
  rw [compl_empty] at hE_cont
  exact not_continuous_dyadicZeroIndicator
    (continuousOn_univ.mp (continuousOn_iff_continuous_domRestrict.mpr hE_cont))

/-- The singleton indicator `dyadicZeroIndicator` admits no quasicontinuous representative modulo
sets of zero $C_\infty$-capacity under `dyadicVCMeasure`. -/
theorem not_exists_isQuasicontinuous_repr_dyadicZeroIndicator :
    ¬ ∃ v : DyadicSeqSpace → EReal, IsQuasicontinuous dyadicVCMeasure v ∧
      sobolevInftyCapacity dyadicVCMeasure {x | v x ≠ dyadicZeroIndicator x} = 0 := by
  rintro ⟨v, hv_qc, hv_cap⟩
  have hempty : {x | v x ≠ dyadicZeroIndicator x} = ∅ := by
    by_contra hne
    rw [sobolevInftyCapacity_dyadicVCMeasure_of_nonempty (nonempty_iff_ne_empty.mpr hne)] at hv_cap
    exact one_ne_zero hv_cap
  have hveq : v = dyadicZeroIndicator := by
    ext x
    by_contra hne
    exact absurd (show x ∈ {y | v y ≠ dyadicZeroIndicator y} from hne) (by simp [hempty])
  rw [hveq] at hv_qc
  exact not_isWeaklyQuasicontinuous_dyadicZeroIndicator hv_qc.isWeaklyQuasicontinuous

/-- Property (G) fails on `(DyadicSeqSpace, dyadicVCMeasure)`. -/
theorem not_allNewtonianWeaklyQuasicontinuous_dyadicVCMeasure :
    ¬ AllNewtonianWeaklyQuasicontinuous dyadicVCMeasure := fun h ↦
  not_isWeaklyQuasicontinuous_dyadicZeroIndicator
    (allNewtonianWeaklyQuasicontinuous_iff.mp h memNewtonianInfty_dyadicZeroIndicator)

/-- Property (F) fails on `(DyadicSeqSpace, dyadicVCMeasure)`. -/
theorem not_allNewtonianHaveQuasicontinuousRepr_dyadicVCMeasure :
    ¬ AllNewtonianHaveQuasicontinuousRepr dyadicVCMeasure := fun h ↦
  not_exists_isQuasicontinuous_repr_dyadicZeroIndicator
    (allNewtonianHaveQuasicontinuousRepr_iff.mp h memNewtonianInfty_dyadicZeroIndicator)

/-- Property (A) fails on `(DyadicSeqSpace, dyadicVCMeasure)`. -/
theorem not_allNewtonianQuasicontinuous_dyadicVCMeasure :
    ¬ AllNewtonianQuasicontinuous dyadicVCMeasure := fun h ↦
  not_isWeaklyQuasicontinuous_dyadicZeroIndicator
    ((allNewtonianQuasicontinuous_iff.mp h
      memNewtonianInfty_dyadicZeroIndicator).isWeaklyQuasicontinuous)

/-- Continuous real-valued functions cannot approximate `dyadicZeroIndicator` within distance
$1 / 2$ in the $N^{1,\infty}$ norm under `dyadicVCMeasure`. -/
theorem not_continuous_approx_dyadicZeroIndicator (f : DyadicSeqSpace → ℝ) (hf : Continuous f) :
    (1 / 2 : ℝ≥0∞) ≤
      newtonianInftyNorm dyadicVCMeasure (fun x ↦ dyadicZeroIndicator x - (f x : EReal)) := by
  let u : DyadicSeqSpace → EReal := fun x ↦ dyadicZeroIndicator x - (f x : EReal)
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  refine le_trans ?_ (linftyENorm_le_newtonianInftyNorm dyadicVCMeasure u)
  by_cases h0 : (1 / 2 : ℝ) ≤ |1 - f dyadicZero|
  · refine le_trans ?_ (abs_le_linftyENorm_of_singleton_pos
      (dyadicVCMeasure_singleton_pos dyadicZero) u)
    have hu0 : u dyadicZero = ((1 - f dyadicZero : ℝ) : EReal) := by
      simp [u, ← EReal.coe_one, ← EReal.coe_sub]
    rw [hu0, EReal.abs_def, hhalf]
    exact ENNReal.ofReal_le_ofReal h0
  · push Not at h0
    have hf0 : (1 / 2 : ℝ) < f dyadicZero := by linarith [(abs_lt.mp h0).2]
    have htend : Tendsto (fun n ↦ f (dyadicPt n)) atTop (𝓝 (f dyadicZero)) :=
      (hf.tendsto dyadicZero).comp tendsto_dyadicPt
    obtain ⟨n, hn⟩ := (htend.eventually (isOpen_Ioi.mem_nhds hf0)).exists
    refine le_trans ?_ (abs_le_linftyENorm_of_singleton_pos
      (dyadicVCMeasure_singleton_pos (dyadicPt n)) u)
    have hun : u (dyadicPt n) = ((-f (dyadicPt n) : ℝ) : EReal) := by
      simp [u, ← EReal.coe_zero, ← EReal.coe_sub]
    rw [hun, EReal.abs_def, abs_neg, hhalf]
    exact ENNReal.ofReal_le_ofReal ((le_of_lt hn).trans (le_abs_self _))

/-! ### Punctured-mass dyadic space (`puncturedDyadicMeasure`) -/

/-- Punctured atomic measure $\sum_{n=0}^\infty 2^{-(n+1)} \delta_{2^{-(n+1)}}$ on
`MeasureTheory.DyadicSeqSpace`, giving zero mass to `dyadicZero` and positive mass to every
isolated point `dyadicPt n`. -/
noncomputable def puncturedDyadicMeasure : Measure DyadicSeqSpace :=
  Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac (dyadicPt n)

lemma puncturedDyadicMeasure_def : puncturedDyadicMeasure =
    Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac (dyadicPt n) := rfl

/-- `MeasureTheory.puncturedDyadicMeasure` assigns zero mass to `{dyadicZero}`. -/
@[simp]
theorem puncturedDyadicMeasure_singleton_zero : puncturedDyadicMeasure {dyadicZero} = 0 := by
  rw [puncturedDyadicMeasure_def, Measure.sum_apply _ MeasurableSet.of_discrete]
  have hterm (n : ℕ) :
      (((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac (dyadicPt n)) {dyadicZero} = 0 := by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      indicator_of_notMem (dyadicPt_ne_zero n), mul_zero]
  simp_rw [hterm, tsum_zero]

/-- `MeasureTheory.puncturedDyadicMeasure` assigns mass $2^{-(n+1)}$ to `{dyadicPt n}`. -/
@[simp]
theorem puncturedDyadicMeasure_singleton_dyadicPt (n : ℕ) :
    puncturedDyadicMeasure {dyadicPt n} = (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
  rw [puncturedDyadicMeasure_def, Measure.sum_apply _ MeasurableSet.of_discrete]
  have hterm (m : ℕ) : (((1 / 2 : ℝ≥0∞) ^ (m + 1)) • Measure.dirac (dyadicPt m)) {dyadicPt n} =
      if m = n then (1 / 2 : ℝ≥0∞) ^ (n + 1) else 0 := by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [hmn, dyadicPt_injective.ne hmn]
  simp_rw [hterm]
  exact tsum_ite_eq n _

/-- Every isolated point `dyadicPt n` has strictly positive `puncturedDyadicMeasure`. -/
theorem puncturedDyadicMeasure_singleton_dyadicPt_pos (n : ℕ) :
    0 < puncturedDyadicMeasure {dyadicPt n} := by
  rw [puncturedDyadicMeasure_singleton_dyadicPt]
  exact ENNReal.pow_pos (by simp) _

/-- Total mass of `MeasureTheory.puncturedDyadicMeasure` equals $1$. -/
theorem puncturedDyadicMeasure_univ : puncturedDyadicMeasure Set.univ = 1 := by
  rw [puncturedDyadicMeasure_def, Measure.sum_apply _ MeasurableSet.of_discrete]
  simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    indicator_univ, Pi.one_apply, mul_one, tsum_half_pow_succ]

/-- `MeasureTheory.puncturedDyadicMeasure` is a complete measure. -/
instance instIsCompletePuncturedDyadicMeasure : puncturedDyadicMeasure.IsComplete :=
  isComplete_of_countable_borel puncturedDyadicMeasure
/-- `MeasureTheory.puncturedDyadicMeasure` is a finite measure. -/
instance instIsFiniteMeasurePuncturedDyadicMeasure : IsFiniteMeasure puncturedDyadicMeasure :=
  ⟨by rw [puncturedDyadicMeasure_univ]; exact ENNReal.one_lt_top⟩
/-- `MeasureTheory.puncturedDyadicMeasure` is outer regular. -/
instance instOuterRegularPuncturedDyadicMeasure : puncturedDyadicMeasure.OuterRegular :=
  inferInstance

/-- `MeasureTheory.puncturedDyadicMeasure` assigns strictly positive mass to every nonempty open
set, since any open neighborhood of `dyadicZero` contains `dyadicPt n` for large $n$. -/
instance instIsOpenPosMeasurePuncturedDyadicMeasure : puncturedDyadicMeasure.IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ ↦ ?_⟩
  rcases eq_dyadicZero_or_exists_dyadicPt x with rfl | ⟨n, rfl⟩
  · obtain ⟨n, hn⟩ := (tendsto_dyadicPt.eventually (hU.mem_nhds hx)).exists
    exact ((puncturedDyadicMeasure_singleton_dyadicPt_pos n).trans_le
      (measure_mono (singleton_subset_iff.mpr hn))).ne'
  · exact ((puncturedDyadicMeasure_singleton_dyadicPt_pos n).trans_le
      (measure_mono (singleton_subset_iff.mpr hx))).ne'

/-- `MeasureTheory.puncturedDyadicMeasure` is finite on all metric balls. -/
instance instIsFiniteMeasureOnBallsPuncturedDyadicMeasure :
    IsFiniteMeasureOnBalls puncturedDyadicMeasure := inferInstance

/-- Under `MeasureTheory.puncturedDyadicMeasure`, the limit singleton `{dyadicZero}` has zero
Sobolev $C_\infty$-capacity. -/
theorem sobolevInftyCapacity_punctured_singleton_zero :
    sobolevInftyCapacity puncturedDyadicMeasure {dyadicZero} = 0 :=
  sobolevInftyCapacity_singleton_eq_zero_of_measure_zero puncturedDyadicMeasure_singleton_zero

/-- The Vitali--Carathéodory property fails for $L^\infty$ under
`MeasureTheory.puncturedDyadicMeasure`. -/
theorem not_hasVitaliCaratheodoryInfty_puncturedDyadicMeasure :
    ¬ HasVitaliCaratheodoryInfty puncturedDyadicMeasure :=
  not_hasVitaliCaratheodoryInfty_of_singleton_eq_zero puncturedDyadicMeasure_singleton_zero

/-- Under `MeasureTheory.puncturedDyadicMeasure`, the Sobolev capacity $C_\infty$ is not an outer
capacity (property (B) fails). -/
theorem not_isOuterInftyCapacity_puncturedDyadicMeasure :
    ¬ IsOuterInftyCapacity puncturedDyadicMeasure := by
  intro houter
  have heq := isOuterInftyCapacity_iff.mp houter {dyadicZero}
  rw [sobolevInftyCapacity_punctured_singleton_zero] at heq
  have hge : (1 : ℝ≥0∞) ≤
      ⨅ (G : Set DyadicSeqSpace) (_ : IsOpen G) (_ : {dyadicZero} ⊆ G),
        sobolevInftyCapacity puncturedDyadicMeasure G :=
    le_iInf₂ fun G hG ↦ le_iInf fun hsub ↦
      (sobolevInftyCapacity_eq_one_of_isOpen_nonempty puncturedDyadicMeasure hG
        ⟨dyadicZero, hsub rfl⟩).ge
  rw [← heq] at hge
  exact (by simp : ¬ ((1 : ℝ≥0∞) ≤ 0)) hge

/-- Every extended-real function on `MeasureTheory.DyadicSeqSpace` is weakly quasicontinuous with
respect to `puncturedDyadicMeasure`. -/
theorem isWeaklyQuasicontinuous_puncturedDyadicMeasure (u : DyadicSeqSpace → EReal) :
    IsWeaklyQuasicontinuous puncturedDyadicMeasure u := by
  rw [isWeaklyQuasicontinuous_iff]
  intro ε hε
  refine ⟨{dyadicZero}, ?_, continuous_of_discreteTopology⟩
  rw [sobolevInftyCapacity_punctured_singleton_zero]
  exact ENNReal.ofReal_pos.mpr hε

/-- Property (G) holds on `(DyadicSeqSpace, puncturedDyadicMeasure)`: every function in
$N^{1,\infty}$ is weakly quasicontinuous. -/
theorem allNewtonianWeaklyQuasicontinuous_puncturedDyadicMeasure :
    AllNewtonianWeaklyQuasicontinuous puncturedDyadicMeasure :=
  allNewtonianWeaklyQuasicontinuous_iff.mpr fun u _ ↦
    isWeaklyQuasicontinuous_puncturedDyadicMeasure u

/-- Explicit witness on `(DyadicSeqSpace, puncturedDyadicMeasure)` of a function in $N^{1,\infty}$
that is weakly quasicontinuous yet not continuous. -/
theorem isWeaklyQuasicontinuous_and_not_continuous_punctured :
    MemNewtonianInfty puncturedDyadicMeasure dyadicZeroIndicator ∧
      IsWeaklyQuasicontinuous puncturedDyadicMeasure dyadicZeroIndicator ∧
      ¬ Continuous dyadicZeroIndicator :=
  ⟨memNewtonianInfty_indicator_one_of_countable puncturedDyadicMeasure {dyadicZero},
    isWeaklyQuasicontinuous_puncturedDyadicMeasure dyadicZeroIndicator,
    not_continuous_dyadicZeroIndicator⟩

/-- Property (F) fails on `(DyadicSeqSpace, puncturedDyadicMeasure)`: the indicator of even-indexed
dyadic points belongs to $N^{1,\infty}$ but admits no quasicontinuous representative. -/
theorem not_allNewtonianHaveQuasicontinuousRepr_puncturedDyadicMeasure :
    ¬ AllNewtonianHaveQuasicontinuousRepr puncturedDyadicMeasure := by
  intro hrepr
  let S : Set DyadicSeqSpace := Set.range fun k : ℕ ↦ dyadicPt (2 * k)
  let u : DyadicSeqSpace → EReal := S.indicator fun _ ↦ (1 : EReal)
  have hu : MemNewtonianInfty puncturedDyadicMeasure u :=
    memNewtonianInfty_indicator_one_of_countable puncturedDyadicMeasure S
  obtain ⟨v, hv_qc, hv_cap⟩ := allNewtonianHaveQuasicontinuousRepr_iff.mp hrepr hu
  have hv_cont : Continuous v := continuous_of_isQuasicontinuous hv_qc
  have hveq (n : ℕ) : v (dyadicPt n) = u (dyadicPt n) := by
    by_contra hne
    have hpos : 0 < puncturedDyadicMeasure {x | v x ≠ u x} :=
      (puncturedDyadicMeasure_singleton_dyadicPt_pos n).trans_le
        (measure_mono (singleton_subset_iff.mpr hne))
    rw [sobolevInftyCapacity_eq_one_of_measure_pos puncturedDyadicMeasure hpos] at hv_cap
    exact one_ne_zero hv_cap
  have heven (k : ℕ) : v (dyadicPt (2 * k)) = 1 := by
    rw [hveq]; exact indicator_of_mem (s := S) ⟨k, rfl⟩ _
  have hodd (k : ℕ) : v (dyadicPt (2 * k + 1)) = 0 := by
    rw [hveq]
    refine indicator_of_notMem (s := S) ?_ _
    rintro ⟨m, hm⟩
    have := dyadicPt_injective hm
    omega
  have hev_top : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have hod_top : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have ht_even : Tendsto (fun k : ℕ ↦ v (dyadicPt (2 * k))) atTop (𝓝 (v dyadicZero)) :=
    (hv_cont.tendsto dyadicZero).comp (tendsto_dyadicPt.comp hev_top)
  have ht_odd : Tendsto (fun k : ℕ ↦ v (dyadicPt (2 * k + 1))) atTop (𝓝 (v dyadicZero)) :=
    (hv_cont.tendsto dyadicZero).comp (tendsto_dyadicPt.comp hod_top)
  simp only [heven] at ht_even
  simp only [hodd] at ht_odd
  have h1 : (1 : EReal) = v dyadicZero := tendsto_nhds_unique tendsto_const_nhds ht_even
  have h0 : (0 : EReal) = v dyadicZero := tendsto_nhds_unique tendsto_const_nhds ht_odd
  exact one_ne_zero (h1.trans h0.symm)

/-- Property (A) fails on `(DyadicSeqSpace, puncturedDyadicMeasure)`. -/
theorem not_allNewtonianQuasicontinuous_puncturedDyadicMeasure :
    ¬ AllNewtonianQuasicontinuous puncturedDyadicMeasure := by
  intro hall
  have hqc := allNewtonianQuasicontinuous_iff.mp hall
    (memNewtonianInfty_indicator_one_of_countable puncturedDyadicMeasure {dyadicZero})
  exact not_continuous_dyadicZeroIndicator (continuous_of_isQuasicontinuous hqc)

/-! ### Two-limit compact dyadic space (`TwoLimitDyadicSpace`, `twoLimitDyadicMeasure`) -/

/-- Compact countable metric space formed by two separated copies of
`MeasureTheory.DyadicSeqSpace` indexed by `Bool`. -/
@[ext]
structure TwoLimitDyadicSpace where
  /-- Branch selector (`false` for the positive-mass limit branch, `true` for the punctured-mass
  limit branch). -/
  branch : Bool
  /-- Underlying point in `MeasureTheory.DyadicSeqSpace`. -/
  pt : DyadicSeqSpace

/-- Metric space structure on `MeasureTheory.TwoLimitDyadicSpace` induced via
`(if x.branch then 1 else 0, x.pt) ∈ ℝ × DyadicSeqSpace`. -/
noncomputable instance instMetricSpaceTwoLimitDyadicSpace : MetricSpace TwoLimitDyadicSpace :=
  MetricSpace.induced (fun x : TwoLimitDyadicSpace ↦ (if x.branch then (1 : ℝ) else 0, x.pt))
    (fun x y h ↦ by
      have h1 : (if x.branch then (1 : ℝ) else 0) = if y.branch then 1 else 0 :=
        congrArg Prod.fst h
      refine TwoLimitDyadicSpace.ext ?_ (congrArg Prod.snd h)
      cases hx : x.branch <;> cases hy : y.branch <;> simp_all)
    inferInstance

/-- Borel $\sigma$-algebra on `MeasureTheory.TwoLimitDyadicSpace`. -/
noncomputable instance instMeasurableSpaceTwoLimitDyadicSpace :
    MeasurableSpace TwoLimitDyadicSpace := borel TwoLimitDyadicSpace
/-- `MeasureTheory.TwoLimitDyadicSpace` carries its Borel $\sigma$-algebra. -/
instance instBorelSpaceTwoLimitDyadicSpace : BorelSpace TwoLimitDyadicSpace := ⟨rfl⟩
/-- Open sets in `MeasureTheory.TwoLimitDyadicSpace` are measurable. -/
instance instOpensMeasurableSpaceTwoLimitDyadicSpace :
    OpensMeasurableSpace TwoLimitDyadicSpace := BorelSpace.opensMeasurable
/-- `MeasureTheory.TwoLimitDyadicSpace` is nonempty. -/
instance instNonemptyTwoLimitDyadicSpace : Nonempty TwoLimitDyadicSpace := ⟨⟨false, dyadicZero⟩⟩
/-- `MeasureTheory.TwoLimitDyadicSpace` is countable. -/
instance instCountableTwoLimitDyadicSpace : Countable TwoLimitDyadicSpace :=
  Function.Injective.countable (f := fun x : TwoLimitDyadicSpace ↦ (x.branch, x.pt))
    fun _ _ h ↦ TwoLimitDyadicSpace.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- `MeasureTheory.TwoLimitDyadicSpace` is compact. -/
instance instCompactSpaceTwoLimitDyadicSpace : CompactSpace TwoLimitDyadicSpace := by
  let e : Bool × DyadicSeqSpace → TwoLimitDyadicSpace := fun p ↦ ⟨p.1, p.2⟩
  have he_cont : Continuous e := by
    refine continuous_iff_continuousAt.mpr fun ⟨b, x⟩ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hmem : (({b} : Set Bool) ×ˢ Metric.ball x ε) ∈ 𝓝 (b, x) :=
      ((isOpen_discrete {b}).prod Metric.isOpen_ball).mem_nhds ⟨rfl, Metric.mem_ball_self hε⟩
    filter_upwards [hmem] with ⟨b', y⟩ ⟨hb', hy⟩
    have hbb : b' = b := hb'
    rw [hbb]
    change dist ((if b then (1 : ℝ) else 0, y) : ℝ × DyadicSeqSpace)
      (if b then 1 else 0, x) < ε
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact Metric.mem_ball.mp hy
  have he_surj : Function.Surjective e := fun x ↦ ⟨(x.branch, x.pt), rfl⟩
  rw [← isCompact_univ_iff, ← he_surj.range_eq]
  exact isCompact_range he_cont

/-- Left-branch isometric inclusion `x ↦ ⟨false, x⟩` into `MeasureTheory.TwoLimitDyadicSpace`. -/
def twoLimitLeft (x : DyadicSeqSpace) : TwoLimitDyadicSpace := ⟨false, x⟩
/-- Right-branch isometric inclusion `x ↦ ⟨true, x⟩` into `MeasureTheory.TwoLimitDyadicSpace`. -/
def twoLimitRight (x : DyadicSeqSpace) : TwoLimitDyadicSpace := ⟨true, x⟩

/-- `MeasureTheory.twoLimitLeft` is an isometry. -/
theorem isometry_twoLimitLeft : Isometry twoLimitLeft :=
  Isometry.of_dist_eq fun x y ↦ by
    change dist ((0 : ℝ), x) ((0 : ℝ), y) = dist x y
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]

/-- `MeasureTheory.twoLimitRight` is an isometry. -/
theorem isometry_twoLimitRight : Isometry twoLimitRight :=
  Isometry.of_dist_eq fun x y ↦ by
    change dist ((1 : ℝ), x) ((1 : ℝ), y) = dist x y
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]

/-- Combined measure on `MeasureTheory.TwoLimitDyadicSpace` placing `dyadicVCMeasure` on the
`false` branch and `puncturedDyadicMeasure` on the `true` branch. -/
noncomputable def twoLimitDyadicMeasure : Measure TwoLimitDyadicSpace :=
  Measure.map twoLimitLeft dyadicVCMeasure + Measure.map twoLimitRight puncturedDyadicMeasure

lemma twoLimitDyadicMeasure_def : twoLimitDyadicMeasure =
    Measure.map twoLimitLeft dyadicVCMeasure +
      Measure.map twoLimitRight puncturedDyadicMeasure := rfl

/-- Evaluation of `MeasureTheory.twoLimitDyadicMeasure` on any subset via its two branches. -/
theorem twoLimitDyadicMeasure_apply (s : Set TwoLimitDyadicSpace) :
    twoLimitDyadicMeasure s =
      dyadicVCMeasure (twoLimitLeft ⁻¹' s) + puncturedDyadicMeasure (twoLimitRight ⁻¹' s) := by
  rw [twoLimitDyadicMeasure_def, add_apply,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]

/-- Mass of a left-branch singleton `{⟨false, x⟩}` under `twoLimitDyadicMeasure`. -/
@[simp]
theorem twoLimitDyadicMeasure_singleton_false (x : DyadicSeqSpace) :
    twoLimitDyadicMeasure {⟨false, x⟩} = dyadicVCMeasure {x} := by
  rw [twoLimitDyadicMeasure_apply]
  have h1 : twoLimitLeft ⁻¹' ({⟨false, x⟩} : Set TwoLimitDyadicSpace) = {x} := by
    ext y; simp [twoLimitLeft]
  have h2 : twoLimitRight ⁻¹' ({⟨false, x⟩} : Set TwoLimitDyadicSpace) = ∅ := by
    ext y; simp [twoLimitRight]
  simp [h1, h2]

/-- Mass of a right-branch singleton `{⟨true, x⟩}` under `twoLimitDyadicMeasure`. -/
@[simp]
theorem twoLimitDyadicMeasure_singleton_true (x : DyadicSeqSpace) :
    twoLimitDyadicMeasure {⟨true, x⟩} = puncturedDyadicMeasure {x} := by
  rw [twoLimitDyadicMeasure_apply]
  have h1 : twoLimitLeft ⁻¹' ({⟨true, x⟩} : Set TwoLimitDyadicSpace) = ∅ := by
    ext y; simp [twoLimitLeft]
  have h2 : twoLimitRight ⁻¹' ({⟨true, x⟩} : Set TwoLimitDyadicSpace) = {x} := by
    ext y; simp [twoLimitRight]
  simp [h1, h2]

/-- Total mass of `MeasureTheory.twoLimitDyadicMeasure` equals $3$. -/
theorem twoLimitDyadicMeasure_univ : twoLimitDyadicMeasure Set.univ = 3 := by
  rw [twoLimitDyadicMeasure_apply, preimage_univ, preimage_univ, dyadicVCMeasure_univ,
    puncturedDyadicMeasure_univ]
  norm_num

/-- `MeasureTheory.twoLimitDyadicMeasure` is a complete measure. -/
instance instIsCompleteTwoLimitDyadicMeasure : twoLimitDyadicMeasure.IsComplete :=
  isComplete_of_countable_borel twoLimitDyadicMeasure
/-- `MeasureTheory.twoLimitDyadicMeasure` is a finite measure. -/
instance instIsFiniteMeasureTwoLimitDyadicMeasure : IsFiniteMeasure twoLimitDyadicMeasure :=
  ⟨by rw [twoLimitDyadicMeasure_univ]; exact ENNReal.ofNat_lt_top⟩
/-- `MeasureTheory.twoLimitDyadicMeasure` is outer regular. -/
instance instOuterRegularTwoLimitDyadicMeasure : twoLimitDyadicMeasure.OuterRegular :=
  inferInstance

/-- `MeasureTheory.twoLimitDyadicMeasure` assigns strictly positive mass to every nonempty open
set. -/
instance instIsOpenPosMeasureTwoLimitDyadicMeasure :
    twoLimitDyadicMeasure.IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨⟨b, x⟩, hx⟩ ↦ ?_⟩
  rw [twoLimitDyadicMeasure_apply]
  cases b
  · have hpos : 0 < dyadicVCMeasure (twoLimitLeft ⁻¹' U) :=
      (hU.preimage isometry_twoLimitLeft.continuous).measure_pos dyadicVCMeasure ⟨x, hx⟩
    exact (hpos.trans_le le_self_add).ne'
  · have hpos : 0 < puncturedDyadicMeasure (twoLimitRight ⁻¹' U) :=
      (hU.preimage isometry_twoLimitRight.continuous).measure_pos puncturedDyadicMeasure ⟨x, hx⟩
    exact (hpos.trans_le le_add_self).ne'

/-- `MeasureTheory.twoLimitDyadicMeasure` is finite on all metric balls. -/
instance instIsFiniteMeasureOnBallsTwoLimitDyadicMeasure :
    IsFiniteMeasureOnBalls twoLimitDyadicMeasure := inferInstance

/-- The Vitali--Carathéodory property fails for $L^\infty$ under `twoLimitDyadicMeasure`. -/
theorem not_hasVitaliCaratheodoryInfty_twoLimitDyadicMeasure :
    ¬ HasVitaliCaratheodoryInfty twoLimitDyadicMeasure :=
  not_hasVitaliCaratheodoryInfty_of_singleton_eq_zero (x₀ := ⟨true, dyadicZero⟩) (by simp)

/-- The punctured-branch limit point `⟨true, dyadicZero⟩` has zero Sobolev $C_\infty$-capacity
under `twoLimitDyadicMeasure`. -/
theorem sobolevInftyCapacity_twoLimit_true_zero :
    sobolevInftyCapacity twoLimitDyadicMeasure {⟨true, dyadicZero⟩} = 0 :=
  sobolevInftyCapacity_singleton_eq_zero_of_measure_zero (by simp)

/-- Property (B) fails on `(TwoLimitDyadicSpace, twoLimitDyadicMeasure)`: $C_\infty$ is not an
outer capacity. -/
theorem not_isOuterInftyCapacity_twoLimitDyadicMeasure :
    ¬ IsOuterInftyCapacity twoLimitDyadicMeasure := by
  intro houter
  have heq := isOuterInftyCapacity_iff.mp houter {⟨true, dyadicZero⟩}
  rw [sobolevInftyCapacity_twoLimit_true_zero] at heq
  have hge : (1 : ℝ≥0∞) ≤
      ⨅ (G : Set TwoLimitDyadicSpace) (_ : IsOpen G) (_ : {⟨true, dyadicZero⟩} ⊆ G),
        sobolevInftyCapacity twoLimitDyadicMeasure G :=
    le_iInf₂ fun G hG ↦ le_iInf fun hsub ↦
      (sobolevInftyCapacity_eq_one_of_isOpen_nonempty twoLimitDyadicMeasure hG
        ⟨⟨true, dyadicZero⟩, hsub rfl⟩).ge
  rw [← heq] at hge
  exact (by simp : ¬ ((1 : ℝ≥0∞) ≤ 0)) hge

/-- Property (G) fails on `(TwoLimitDyadicSpace, twoLimitDyadicMeasure)`: the indicator of the
positive-mass limit point `⟨false, dyadicZero⟩` is not weakly quasicontinuous. -/
theorem not_allNewtonianWeaklyQuasicontinuous_twoLimitDyadicMeasure :
    ¬ AllNewtonianWeaklyQuasicontinuous twoLimitDyadicMeasure := by
  intro hall
  let u : TwoLimitDyadicSpace → EReal :=
    ({⟨false, dyadicZero⟩} : Set TwoLimitDyadicSpace).indicator fun _ ↦ (1 : EReal)
  have hu : MemNewtonianInfty twoLimitDyadicMeasure u :=
    memNewtonianInfty_indicator_one_of_countable twoLimitDyadicMeasure {⟨false, dyadicZero⟩}
  obtain ⟨E, hE_cap, hE_cont⟩ :=
    isWeaklyQuasicontinuous_iff.mp (allNewtonianWeaklyQuasicontinuous_iff.mp hall hu)
      (by norm_num : (0 : ℝ) < 1 / 2)
  have hnotMem (x : DyadicSeqSpace) : ⟨false, x⟩ ∈ Eᶜ := by
    intro hxE
    have hpos : 0 < twoLimitDyadicMeasure E := by
      refine (?_ : 0 < twoLimitDyadicMeasure {⟨false, x⟩}).trans_le
        (measure_mono (singleton_subset_iff.mpr hxE))
      rw [twoLimitDyadicMeasure_singleton_false]
      exact dyadicVCMeasure_singleton_pos x
    rw [sobolevInftyCapacity_eq_one_of_measure_pos twoLimitDyadicMeasure hpos] at hE_cap
    have hlt : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact (hE_cap.trans hlt).false
  let φ : DyadicSeqSpace → (Eᶜ : Set TwoLimitDyadicSpace) := fun x ↦ ⟨twoLimitLeft x, hnotMem x⟩
  have hφ_cont : Continuous φ := isometry_twoLimitLeft.continuous.subtype_mk hnotMem
  have hcomp_cont : Continuous ((Eᶜ.domRestrict u) ∘ φ) := hE_cont.comp hφ_cont
  have hcomp_eq : (Eᶜ.domRestrict u) ∘ φ = dyadicZeroIndicator := by
    ext x
    by_cases hx : x = dyadicZero <;> simp [φ, twoLimitLeft, u, dyadicZeroIndicator_def, hx]
  rw [hcomp_eq] at hcomp_cont
  exact not_continuous_dyadicZeroIndicator hcomp_cont

/-- Property (F) fails on `(TwoLimitDyadicSpace, twoLimitDyadicMeasure)`. -/
theorem not_allNewtonianHaveQuasicontinuousRepr_twoLimitDyadicMeasure :
    ¬ AllNewtonianHaveQuasicontinuousRepr twoLimitDyadicMeasure := by
  intro hrepr
  let u : TwoLimitDyadicSpace → EReal :=
    ({⟨false, dyadicZero⟩} : Set TwoLimitDyadicSpace).indicator fun _ ↦ (1 : EReal)
  have hu : MemNewtonianInfty twoLimitDyadicMeasure u :=
    memNewtonianInfty_indicator_one_of_countable twoLimitDyadicMeasure {⟨false, dyadicZero⟩}
  obtain ⟨v, hv_qc, hv_cap⟩ := allNewtonianHaveQuasicontinuousRepr_iff.mp hrepr hu
  have hv_cont : Continuous v := continuous_of_isQuasicontinuous hv_qc
  have hveq (x : DyadicSeqSpace) : v ⟨false, x⟩ = dyadicZeroIndicator x := by
    have hux : u ⟨false, x⟩ = dyadicZeroIndicator x := by
      by_cases hx : x = dyadicZero <;> simp [u, dyadicZeroIndicator_def, hx]
    rw [← hux]
    by_contra hne
    have hpos : 0 < twoLimitDyadicMeasure {z | v z ≠ u z} := by
      refine (?_ : 0 < twoLimitDyadicMeasure {⟨false, x⟩}).trans_le
        (measure_mono (singleton_subset_iff.mpr hne))
      rw [twoLimitDyadicMeasure_singleton_false]
      exact dyadicVCMeasure_singleton_pos x
    rw [sobolevInftyCapacity_eq_one_of_measure_pos twoLimitDyadicMeasure hpos] at hv_cap
    exact one_ne_zero hv_cap
  have hcomp : v ∘ twoLimitLeft = dyadicZeroIndicator := funext hveq
  exact not_continuous_dyadicZeroIndicator (hcomp ▸ hv_cont.comp isometry_twoLimitLeft.continuous)

/-- Property (A) fails on `(TwoLimitDyadicSpace, twoLimitDyadicMeasure)`. -/
theorem not_allNewtonianQuasicontinuous_twoLimitDyadicMeasure :
    ¬ AllNewtonianQuasicontinuous twoLimitDyadicMeasure := fun h ↦
  not_allNewtonianWeaklyQuasicontinuous_twoLimitDyadicMeasure
    (allNewtonianWeaklyQuasicontinuous_iff.mpr fun _ hu ↦
      (allNewtonianQuasicontinuous_iff.mp h hu).isWeaklyQuasicontinuous)

/-! ### Discrete positive-example spaces (`DiscretePairSpace` and `WeightedNatSpace`) -/

section DiscreteHelpers

private lemma discrete_positive_properties {X : Type*} [MetricSpace X] [DiscreteTopology X]
    [MeasurableSpace X] {μ : Measure X} (hpos : ∀ x : X, 0 < μ {x}) :
    HasVitaliCaratheodoryInfty μ ∧ AllNewtonianQuasicontinuous μ ∧ IsOuterInftyCapacity μ ∧
      AllNewtonianHaveQuasicontinuousRepr μ ∧ AllNewtonianWeaklyQuasicontinuous μ :=
  ⟨hasVitaliCaratheodoryInfty_of_forall_singleton_pos hpos,
    allNewtonianQuasicontinuous_iff.mpr fun _ _ ↦
      Continuous.isQuasicontinuous μ continuous_of_discreteTopology,
    isOuterInftyCapacity_of_forall_singleton_pos hpos,
    allNewtonianHaveQuasicontinuousRepr_iff.mpr fun u _ ↦
      ⟨u, Continuous.isQuasicontinuous μ continuous_of_discreteTopology, by simp⟩,
    allNewtonianWeaklyQuasicontinuous_iff.mpr fun _ _ ↦
      (Continuous.isQuasicontinuous μ continuous_of_discreteTopology).isWeaklyQuasicontinuous⟩

end DiscreteHelpers

/-- Two-point compact discrete metric space $\{0, 1\}$ with unit separation between its two
points. -/
@[ext]
structure DiscretePairSpace where
  /-- Boolean coordinate (`false` for $0$, `true` for $1$). -/
  flag : Bool

/-- Metric space structure on `MeasureTheory.DiscretePairSpace` with distance $1$ between distinct
points. -/
noncomputable instance instMetricSpaceDiscretePairSpace : MetricSpace DiscretePairSpace :=
  MetricSpace.induced (fun x : DiscretePairSpace ↦ if x.flag then (1 : ℝ) else 0)
    (fun x y h ↦ by
      ext
      cases hx : x.flag <;> cases hy : y.flag <;> simp_all)
    inferInstance

/-- First point (`false`) of `MeasureTheory.DiscretePairSpace`. -/
def discretePairZero : DiscretePairSpace := ⟨false⟩
/-- Second point (`true`) of `MeasureTheory.DiscretePairSpace`. -/
def discretePairOne : DiscretePairSpace := ⟨true⟩

/-- `MeasureTheory.DiscretePairSpace` has at least two distinct points. -/
instance instNontrivialDiscretePairSpace : Nontrivial DiscretePairSpace :=
  ⟨⟨discretePairZero, discretePairOne, fun h ↦
    Bool.false_ne_true (congrArg DiscretePairSpace.flag h)⟩⟩
/-- `MeasureTheory.DiscretePairSpace` is finite. -/
instance instFiniteDiscretePairSpace : Finite DiscretePairSpace :=
  Finite.of_injective DiscretePairSpace.flag fun _ _ ↦ DiscretePairSpace.ext
/-- `MeasureTheory.DiscretePairSpace` is countable. -/
instance instCountableDiscretePairSpace : Countable DiscretePairSpace := inferInstance

/-- `MeasureTheory.DiscretePairSpace` carries the discrete topology. -/
instance instDiscreteTopologyDiscretePairSpace : DiscreteTopology DiscretePairSpace := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  suffices hball : Metric.ball x (1 / 2 : ℝ) = {x} by rw [← hball]; exact Metric.isOpen_ball
  ext y
  simp only [Metric.mem_ball, mem_singleton_iff]
  refine ⟨fun hlt ↦ ?_, fun h ↦ by subst h; simp⟩
  change dist (if y.flag then (1 : ℝ) else 0) (if x.flag then 1 else 0) < 1 / 2 at hlt
  rw [Real.dist_eq] at hlt
  ext
  cases hx : x.flag <;> cases hy : y.flag <;> simp_all <;> norm_num at hlt

/-- `MeasureTheory.DiscretePairSpace` is compact. -/
instance instCompactSpaceDiscretePairSpace : CompactSpace DiscretePairSpace := inferInstance
/-- Borel $\sigma$-algebra on `MeasureTheory.DiscretePairSpace`. -/
noncomputable instance instMeasurableSpaceDiscretePairSpace : MeasurableSpace DiscretePairSpace :=
  borel DiscretePairSpace
/-- `MeasureTheory.DiscretePairSpace` carries its Borel $\sigma$-algebra. -/
instance instBorelSpaceDiscretePairSpace : BorelSpace DiscretePairSpace := ⟨rfl⟩
/-- Open sets in `MeasureTheory.DiscretePairSpace` are measurable. -/
instance instOpensMeasurableSpaceDiscretePairSpace : OpensMeasurableSpace DiscretePairSpace :=
  BorelSpace.opensMeasurable

/-- Counting measure $\delta_0 + \delta_1$ on `MeasureTheory.DiscretePairSpace`. -/
noncomputable def discretePairMeasure : Measure DiscretePairSpace :=
  Measure.dirac discretePairZero + Measure.dirac discretePairOne

lemma discretePairMeasure_def :
    discretePairMeasure = Measure.dirac discretePairZero + Measure.dirac discretePairOne := rfl

/-- Every singleton in `MeasureTheory.DiscretePairSpace` has strictly positive
`discretePairMeasure`. -/
theorem discretePairMeasure_singleton_pos (x : DiscretePairSpace) :
    0 < discretePairMeasure {x} := by
  rw [discretePairMeasure_def, add_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]
  rcases x with ⟨_ | _⟩
  · have : discretePairZero ∈ ({⟨false⟩} : Set DiscretePairSpace) := rfl
    simp [this]
  · have : discretePairOne ∈ ({⟨true⟩} : Set DiscretePairSpace) := rfl
    simp [this]

/-- Total mass of `MeasureTheory.discretePairMeasure` equals $2$. -/
theorem discretePairMeasure_univ : discretePairMeasure Set.univ = 2 := by
  rw [discretePairMeasure_def, add_apply]
  norm_num

/-- `MeasureTheory.discretePairMeasure` is a complete measure. -/
instance instIsCompleteDiscretePairMeasure : discretePairMeasure.IsComplete :=
  isComplete_of_countable_borel discretePairMeasure
/-- `MeasureTheory.discretePairMeasure` is a finite measure. -/
instance instIsFiniteMeasureDiscretePairMeasure : IsFiniteMeasure discretePairMeasure :=
  ⟨by rw [discretePairMeasure_univ]; exact ENNReal.ofNat_lt_top⟩
/-- `MeasureTheory.discretePairMeasure` is outer regular. -/
instance instOuterRegularDiscretePairMeasure : discretePairMeasure.OuterRegular := inferInstance
/-- `MeasureTheory.discretePairMeasure` assigns strictly positive mass to every nonempty open
set. -/
instance instIsOpenPosMeasureDiscretePairMeasure : discretePairMeasure.IsOpenPosMeasure :=
  isOpenPosMeasure_of_forall_singleton_pos discretePairMeasure_singleton_pos
/-- `MeasureTheory.discretePairMeasure` is finite on all metric balls. -/
instance instIsFiniteMeasureOnBallsDiscretePairMeasure :
    IsFiniteMeasureOnBalls discretePairMeasure := inferInstance

/-- The Vitali--Carathéodory property and all four properties (A), (B), (F), and (G) hold on the
compact nontrivial discrete space `(DiscretePairSpace, discretePairMeasure)`. -/
theorem all_properties_discretePairMeasure :
    HasVitaliCaratheodoryInfty discretePairMeasure ∧
      AllNewtonianQuasicontinuous discretePairMeasure ∧
      IsOuterInftyCapacity discretePairMeasure ∧
      AllNewtonianHaveQuasicontinuousRepr discretePairMeasure ∧
      AllNewtonianWeaklyQuasicontinuous discretePairMeasure :=
  discrete_positive_properties discretePairMeasure_singleton_pos

/-- `L^\infty` on `(DiscretePairSpace, discretePairMeasure)` satisfies the Vitali--Carathéodory
property. -/
theorem hasVitaliCaratheodoryInfty_discretePairMeasure :
    HasVitaliCaratheodoryInfty discretePairMeasure := all_properties_discretePairMeasure.1
/-- Property (A) holds on `(DiscretePairSpace, discretePairMeasure)`. -/
theorem allNewtonianQuasicontinuous_discretePairMeasure :
    AllNewtonianQuasicontinuous discretePairMeasure := all_properties_discretePairMeasure.2.1
/-- Property (B) holds on `(DiscretePairSpace, discretePairMeasure)`. -/
theorem isOuterInftyCapacity_discretePairMeasure :
    IsOuterInftyCapacity discretePairMeasure := all_properties_discretePairMeasure.2.2.1
/-- Property (F) holds on `(DiscretePairSpace, discretePairMeasure)`. -/
theorem allNewtonianHaveQuasicontinuousRepr_discretePairMeasure :
    AllNewtonianHaveQuasicontinuousRepr discretePairMeasure :=
  all_properties_discretePairMeasure.2.2.2.1
/-- Property (G) holds on `(DiscretePairSpace, discretePairMeasure)`. -/
theorem allNewtonianWeaklyQuasicontinuous_discretePairMeasure :
    AllNewtonianWeaklyQuasicontinuous discretePairMeasure :=
  all_properties_discretePairMeasure.2.2.2.2

/-- Countably infinite discrete metric space $\mathbb{N}$ equipped with the Euclidean distance
$d(m, n) = |m - n|$. -/
@[ext]
structure WeightedNatSpace where
  /-- Natural-number coordinate. -/
  val : ℕ

/-- Euclidean metric on `MeasureTheory.WeightedNatSpace` induced by `n ↦ (n : ℝ)`. -/
noncomputable instance instMetricSpaceWeightedNatSpace : MetricSpace WeightedNatSpace :=
  MetricSpace.induced (fun x : WeightedNatSpace ↦ (x.val : ℝ))
    (fun _ _ h ↦ WeightedNatSpace.ext (Nat.cast_injective h)) inferInstance

/-- `MeasureTheory.WeightedNatSpace` is nonempty. -/
instance instNonemptyWeightedNatSpace : Nonempty WeightedNatSpace := ⟨⟨0⟩⟩
/-- `MeasureTheory.WeightedNatSpace` is infinite. -/
instance instInfiniteWeightedNatSpace : Infinite WeightedNatSpace :=
  Infinite.of_injective (fun n : ℕ ↦ (⟨n⟩ : WeightedNatSpace))
    fun _ _ h ↦ congrArg WeightedNatSpace.val h
/-- `MeasureTheory.WeightedNatSpace` is countable. -/
instance instCountableWeightedNatSpace : Countable WeightedNatSpace :=
  Function.Injective.countable (f := WeightedNatSpace.val) fun _ _ ↦ WeightedNatSpace.ext

/-- `MeasureTheory.WeightedNatSpace` carries the discrete topology. -/
instance instDiscreteTopologyWeightedNatSpace : DiscreteTopology WeightedNatSpace := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  suffices hball : Metric.ball x (1 / 2 : ℝ) = {x} by rw [← hball]; exact Metric.isOpen_ball
  ext y
  simp only [Metric.mem_ball, mem_singleton_iff]
  refine ⟨fun hlt ↦ ?_, fun h ↦ by subst h; simp⟩
  change dist (y.val : ℝ) (x.val : ℝ) < 1 / 2 at hlt
  rw [Real.dist_eq] at hlt
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt_nat | hgt_nat
  · have hle : (y.val : ℝ) + 1 ≤ (x.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt_nat
    linarith [neg_le_abs ((y.val : ℝ) - (x.val : ℝ))]
  · have hle : (x.val : ℝ) + 1 ≤ (y.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt_nat
    linarith [le_abs_self ((y.val : ℝ) - (x.val : ℝ))]

/-- Borel $\sigma$-algebra on `MeasureTheory.WeightedNatSpace`. -/
noncomputable instance instMeasurableSpaceWeightedNatSpace : MeasurableSpace WeightedNatSpace :=
  borel WeightedNatSpace
/-- `MeasureTheory.WeightedNatSpace` carries its Borel $\sigma$-algebra. -/
instance instBorelSpaceWeightedNatSpace : BorelSpace WeightedNatSpace := ⟨rfl⟩
/-- Open sets in `MeasureTheory.WeightedNatSpace` are measurable. -/
instance instOpensMeasurableSpaceWeightedNatSpace : OpensMeasurableSpace WeightedNatSpace :=
  BorelSpace.opensMeasurable

/-- Finite weighted atomic measure $\sum_{n=0}^\infty 2^{-(n+1)} \delta_n$ on
`MeasureTheory.WeightedNatSpace`. -/
noncomputable def weightedNatMeasure : Measure WeightedNatSpace :=
  Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac ⟨n⟩

lemma weightedNatMeasure_def : weightedNatMeasure =
    Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac ⟨n⟩ := rfl

/-- `MeasureTheory.weightedNatMeasure` assigns mass $2^{-(x+1)}$ to `{x}`. -/
@[simp]
theorem weightedNatMeasure_singleton (x : WeightedNatSpace) :
    weightedNatMeasure {x} = (1 / 2 : ℝ≥0∞) ^ (x.val + 1) := by
  rw [weightedNatMeasure_def, Measure.sum_apply _ MeasurableSet.of_discrete]
  have hterm (m : ℕ) : (((1 / 2 : ℝ≥0∞) ^ (m + 1)) • Measure.dirac ⟨m⟩) {x} =
      if m = x.val then (1 / 2 : ℝ≥0∞) ^ (x.val + 1) else 0 := by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    by_cases hm : m = x.val
    · subst hm; simp
    · have hne : (⟨m⟩ : WeightedNatSpace) ≠ x := fun h ↦ hm (congrArg WeightedNatSpace.val h)
      simp [hm, hne]
  simp_rw [hterm]
  exact tsum_ite_eq x.val _

/-- Every singleton in `MeasureTheory.WeightedNatSpace` has strictly positive
`weightedNatMeasure`. -/
theorem weightedNatMeasure_singleton_pos (x : WeightedNatSpace) :
    0 < weightedNatMeasure {x} := by
  rw [weightedNatMeasure_singleton]
  exact ENNReal.pow_pos (by simp) _

/-- Total mass of `MeasureTheory.weightedNatMeasure` equals $1$. -/
theorem weightedNatMeasure_univ : weightedNatMeasure Set.univ = 1 := by
  rw [weightedNatMeasure_def, Measure.sum_apply _ MeasurableSet.of_discrete]
  simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    indicator_univ, Pi.one_apply, mul_one, tsum_half_pow_succ]

/-- `MeasureTheory.weightedNatMeasure` is a complete measure. -/
instance instIsCompleteWeightedNatMeasure : weightedNatMeasure.IsComplete :=
  isComplete_of_countable_borel weightedNatMeasure
/-- `MeasureTheory.weightedNatMeasure` is a finite measure. -/
instance instIsFiniteMeasureWeightedNatMeasure : IsFiniteMeasure weightedNatMeasure :=
  ⟨by rw [weightedNatMeasure_univ]; exact ENNReal.one_lt_top⟩
/-- `MeasureTheory.weightedNatMeasure` is outer regular. -/
instance instOuterRegularWeightedNatMeasure : weightedNatMeasure.OuterRegular := inferInstance
/-- `MeasureTheory.weightedNatMeasure` assigns strictly positive mass to every nonempty open
set. -/
instance instIsOpenPosMeasureWeightedNatMeasure : weightedNatMeasure.IsOpenPosMeasure :=
  isOpenPosMeasure_of_forall_singleton_pos weightedNatMeasure_singleton_pos
/-- `MeasureTheory.weightedNatMeasure` is finite on all metric balls. -/
instance instIsFiniteMeasureOnBallsWeightedNatMeasure :
    IsFiniteMeasureOnBalls weightedNatMeasure := inferInstance

/-- The Vitali--Carathéodory property and all four properties (A), (B), (F), and (G) hold on the
countably infinite discrete space `(WeightedNatSpace, weightedNatMeasure)`. -/
theorem all_properties_weightedNatMeasure :
    HasVitaliCaratheodoryInfty weightedNatMeasure ∧
      AllNewtonianQuasicontinuous weightedNatMeasure ∧
      IsOuterInftyCapacity weightedNatMeasure ∧
      AllNewtonianHaveQuasicontinuousRepr weightedNatMeasure ∧
      AllNewtonianWeaklyQuasicontinuous weightedNatMeasure :=
  discrete_positive_properties weightedNatMeasure_singleton_pos

/-- `L^\infty` on `(WeightedNatSpace, weightedNatMeasure)` satisfies the Vitali--Carathéodory
property. -/
theorem hasVitaliCaratheodoryInfty_weightedNatMeasure :
    HasVitaliCaratheodoryInfty weightedNatMeasure := all_properties_weightedNatMeasure.1
/-- Property (A) holds on `(WeightedNatSpace, weightedNatMeasure)`. -/
theorem allNewtonianQuasicontinuous_weightedNatMeasure :
    AllNewtonianQuasicontinuous weightedNatMeasure := all_properties_weightedNatMeasure.2.1
/-- Property (B) holds on `(WeightedNatSpace, weightedNatMeasure)`. -/
theorem isOuterInftyCapacity_weightedNatMeasure :
    IsOuterInftyCapacity weightedNatMeasure := all_properties_weightedNatMeasure.2.2.1
/-- Property (F) holds on `(WeightedNatSpace, weightedNatMeasure)`. -/
theorem allNewtonianHaveQuasicontinuousRepr_weightedNatMeasure :
    AllNewtonianHaveQuasicontinuousRepr weightedNatMeasure :=
  all_properties_weightedNatMeasure.2.2.2.1
/-- Property (G) holds on `(WeightedNatSpace, weightedNatMeasure)`. -/
theorem allNewtonianWeaklyQuasicontinuous_weightedNatMeasure :
    AllNewtonianWeaklyQuasicontinuous weightedNatMeasure :=
  all_properties_weightedNatMeasure.2.2.2.2

end Papers.arxiv_2605_22674
