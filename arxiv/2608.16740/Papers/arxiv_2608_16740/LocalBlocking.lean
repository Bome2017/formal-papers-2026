module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunqiu Fang, Rongxing Xu, "Codegree
   Thresholds for $\lambda$-Choosability of Graphs", arXiv:2608.16740 (v1),
   https://arxiv.org/abs/2608.16740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2608_16740.ArrayInequalities
public import Papers.arxiv_2608_16740.BlockingStates
public import Papers.arxiv_2608_16740.Defs

/-!
# Product Probability Space, Factoring, and Candidate Exposure

This module formalizes under standard Lean axioms the finite product probability space for the
deferred-exposure random list and layer experiment, together with binomial, Markov, upper-layer
invariance, uniform pool-list union-bound tools, and the Step-2 candidate-set lower-tail estimate
used in the local blocking and final-exposure arguments.

## Main declarations

- `Papers.arxiv_2608_16740.SampleSpace`, `Papers.arxiv_2608_16740.sampleWeight`,
  `Papers.arxiv_2608_16740.expPMF`, `Papers.arxiv_2608_16740.expMeasure`,
  `Papers.arxiv_2608_16740.expMeasure_real_eq_sum`: finite product probability model for random
  vertex labels and uniform per-pool color lists.
- `Papers.arxiv_2608_16740.expMeasure_real_card_ge_le_div`,
  `Papers.arxiv_2608_16740.expMeasure_real_label_nonempty`: Markov inequality and nonempty-label
  marginal probability under `expMeasure`.
- `Papers.arxiv_2608_16740.isSurroundedAt_congr_of_upperLayer`,
  `Papers.arxiv_2608_16740.exists_lists_blocking_all_layerColorings`: upper-layer invariance of
  surroundedness and deterministic pool-list patching union bound.
- `Papers.arxiv_2608_16740.failSurrSet`, `Papers.arxiv_2608_16740.candSet`:
  failed-surroundedness and candidate sets for deferred-exposure local blocking.

## Source correspondence

- `20260818.tex`:
  - Section 3 (lines 451–473): `SampleSpace`, `sampleWeight`, `expPMF`, `expMeasure`,
    `expMeasure_real_eq_sum`, `expMeasure_real_label_nonempty`.
  - Section 3.2 (lines 693–880): `expMeasure_real_card_ge_le_div`,
    `isSurroundedAt_congr_of_upperLayer`, `exists_lists_blocking_all_layerColorings`,
    `failSurrSet`, `candSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16740

open Finset Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

universe u

/-! ### Finite product probability model -/

section ProbabilityModel

/-- Sample space for the random experiment: vertex labels `V → Finset (Fin q)` paired with
per-vertex per-pool $k_i$-element color lists `∀ v i, PoolList k i`. -/
abbrev SampleSpace (V : Type u) {q : ℕ} (k : Fin q → ℕ) : Type u :=
  (V → Finset (Fin q)) × (∀ (_ : V) (i : Fin q), PoolList k i)

/-- Discrete measurable space on `SampleSpace V k`. -/
scoped instance instMeasurableSpaceSampleSpace (V : Type u) {q : ℕ} (k : Fin q → ℕ) :
    MeasurableSpace (SampleSpace V k) := ⊤

/-- Discrete measurable space property on `SampleSpace V k`. -/
scoped instance instDiscreteMeasurableSpaceSampleSpace (V : Type u) {q : ℕ} (k : Fin q → ℕ) :
    DiscreteMeasurableSpace (SampleSpace V k) := ⟨fun _ ↦ trivial⟩

/-- Finite type instance on `SampleSpace V k` for any `[Fintype V]`. -/
noncomputable scoped instance instFintypeSampleSpace (V : Type u) [Fintype V] {q : ℕ}
    (k : Fin q → ℕ) : Fintype (SampleSpace V k) := by
  classical
  infer_instance

/-- Per-label probability weight $c_I / \sqrt{d}$ for $I \ne \varnothing$ and
$1 - \widetilde{c} / \sqrt{d}$ for $I = \varnothing$. -/
noncomputable def labelProb {q : ℕ} (k : Fin q → ℕ) (d : ℕ) (I : Finset (Fin q)) : ℝ :=
  if I.Nonempty then layerConst k I / Real.sqrt d else 1 - totalLayerConst k / Real.sqrt d

theorem labelProb_def {q : ℕ} (k : Fin q → ℕ) (d : ℕ) : labelProb k d =
    fun I ↦ if I.Nonempty then layerConst k I / Real.sqrt d
      else 1 - totalLayerConst k / Real.sqrt d := by unfold labelProb; rfl

@[simp]
theorem labelProb_apply {q : ℕ} (k : Fin q → ℕ) (d : ℕ) (I : Finset (Fin q)) :
    labelProb k d I = if I.Nonempty then layerConst k I / Real.sqrt d
      else 1 - totalLayerConst k / Real.sqrt d := by unfold labelProb; rfl

/-- Outcome weight on `SampleSpace V k` assigning each vertex `v` label probability
$c_I / \sqrt{d}$ (for $I \ne \varnothing$) or $1 - \widetilde{c} / \sqrt{d}$ (for
$I = \varnothing$) and uniform independent weight $\binom{k_i^2}{k_i}^{-1}$ on each pool list. -/
noncomputable def sampleWeight {V : Type u} [Fintype V] {q : ℕ} (k : Fin q → ℕ) (d : ℕ)
    (ω : SampleSpace V k) : ℝ :=
  ∏ v : V,
    ((if (ω.1 v).Nonempty then layerConst k (ω.1 v) / Real.sqrt d
      else 1 - totalLayerConst k / Real.sqrt d) *
      ∏ i : Fin q, ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹)

theorem sampleWeight_def {V : Type u} [Fintype V] {q : ℕ} (k : Fin q → ℕ) (d : ℕ) :
    sampleWeight (V := V) k d = fun ω ↦
      ∏ v : V,
        ((if (ω.1 v).Nonempty then layerConst k (ω.1 v) / Real.sqrt d
          else 1 - totalLayerConst k / Real.sqrt d) *
          ∏ i : Fin q, ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹) := by
  unfold sampleWeight; rfl

@[simp]
theorem sampleWeight_apply {V : Type u} [Fintype V] {q : ℕ} (k : Fin q → ℕ) (d : ℕ)
    (ω : SampleSpace V k) :
    sampleWeight k d ω =
      ∏ v : V,
        ((if (ω.1 v).Nonempty then layerConst k (ω.1 v) / Real.sqrt d
          else 1 - totalLayerConst k / Real.sqrt d) *
          ∏ i : Fin q, ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹) := by
  unfold sampleWeight; rfl

private theorem card_poolList_subset {q : ℕ} (k : Fin q → ℕ) (i : Fin q)
    {T : Finset (PoolColor k)} (hT : T ⊆ colorPool k i) :
    (Finset.univ.filter (fun A : PoolList k i ↦ A.1 ⊆ T)).card = Nat.choose T.card (k i) := by
  classical
  let e : {A : PoolList k i // A.1 ⊆ T} ≃ {A : Finset T // A.card = k i} :=
    { toFun := fun ⟨⟨A, _, hc⟩, hAT⟩ ↦
        ⟨A.subtype (· ∈ T), by
          rwa [Finset.card_subtype, Finset.filter_mem_eq_inter, Finset.inter_eq_left.mpr hAT]⟩
      invFun := fun ⟨A, hc⟩ ↦
        ⟨⟨A.map ⟨Subtype.val, Subtype.val_injective⟩,
          fun x hx ↦ hT (by obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact y.2),
          by simpa using hc⟩,
          fun x hx ↦ by obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact y.2⟩
      left_inv := fun ⟨⟨A, _, _⟩, hAT⟩ ↦ by
        ext x; simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun hx ↦ ⟨hAT hx, hx⟩⟩
      right_inv := fun ⟨A, _⟩ ↦ by
        ext ⟨x, hx⟩; simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coeFn_mk,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩ }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_finset_len, Fintype.card_coe]

private theorem card_poolList {q : ℕ} (k : Fin q → ℕ) (i : Fin q) :
    Fintype.card (PoolList k i) = Nat.choose (k i ^ 2) (k i) := by
  classical
  have h := card_poolList_subset k i (Finset.Subset.refl (colorPool k i))
  rwa [Finset.filter_true_of_mem (fun A _ ↦ A.2.1), Finset.card_univ, card_colorPool] at h

theorem labelProb_nonneg {q : ℕ} {k : Fin q → ℕ} {d : ℕ}
    (hk : ∀ i, 1 ≤ k i) (hd1 : totalLayerConst k / Real.sqrt d ≤ 1)
    (I : Finset (Fin q)) : 0 ≤ labelProb k d I := by
  rw [labelProb_apply]
  split_ifs with hI
  · exact div_nonneg (layerConst_nonneg hk I) (Real.sqrt_nonneg d)
  · exact sub_nonneg.mpr hd1

theorem sum_labelProb_eq_one {q : ℕ} {k : Fin q → ℕ} {d : ℕ} (hd_pos : 1 ≤ d) :
    (∑ I : Finset (Fin q), labelProb k d I) = 1 := by
  classical
  have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)).ne'
  have hsplit : (Finset.univ : Finset (Finset (Fin q))) =
      insert ∅ (Finset.univ.filter fun I : Finset (Fin q) ↦ I.Nonempty) := by
    ext I; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter,
      Finset.nonempty_iff_ne_empty, true_and, true_iff]; exact eq_or_ne I ∅
  rw [hsplit, Finset.sum_insert (by simp)]
  have hcongr :
      (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin q) ↦ I.Nonempty), labelProb k d I) =
        totalLayerConst k / Real.sqrt d := by
    rw [totalLayerConst_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun I hI ↦ by simp [(Finset.mem_filter.mp hI).2]
  rw [hcongr]; simp only [labelProb_apply, Finset.not_nonempty_empty, ↓reduceIte]
  field_simp [hsqrt_ne]; ring

theorem sum_poolList_inv_eq_one {q : ℕ} (k : Fin q → ℕ) (i : Fin q) :
    (∑ _A : PoolList k i, ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, card_poolList, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (by nlinarith)).ne')

theorem sampleWeight_nonneg {V : Type u} [Fintype V] {q : ℕ} {k : Fin q → ℕ} {d : ℕ}
    (hk : ∀ i, 1 ≤ k i) (hd1 : totalLayerConst k / Real.sqrt d ≤ 1)
    (ω : SampleSpace V k) : 0 ≤ sampleWeight k d ω := by
  rw [sampleWeight_apply]
  exact Finset.prod_nonneg fun v _ ↦ by
    rw [← labelProb_apply]
    exact mul_nonneg (labelProb_nonneg hk hd1 (ω.1 v)) (Finset.prod_nonneg fun _ _ ↦ by positivity)

theorem sum_sampleWeight_eq_one {V : Type u} [Fintype V] {q : ℕ} (k : Fin q → ℕ) {d : ℕ}
    (hd_pos : 1 ≤ d) : (∑ ω : SampleSpace V k, sampleWeight k d ω) = 1 := by
  classical
  have huniv : (@Finset.univ (SampleSpace V k) (instFintypeSampleSpace V k)) = Finset.univ :=
    congr_arg (@Finset.univ _) (Subsingleton.elim _ _)
  rw [huniv]
  have hfact : ∀ ω : SampleSpace V k, sampleWeight k d ω =
      (∏ v : V, labelProb k d (ω.1 v)) *
        ∏ _v : V, ∏ i : Fin q, ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹ :=
    fun ω ↦ by rw [sampleWeight_apply, Finset.prod_mul_distrib]; rfl
  simp_rw [hfact]; rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h1 : (∑ label : V → Finset (Fin q), ∏ v : V, labelProb k d (label v)) = 1 := by
    rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ ↦ sum_labelProb_eq_one hd_pos
  have h2 : (∑ _L : ∀ (_ : V) (i : Fin q), PoolList k i,
      ∏ _v : V, ∏ i : Fin q, ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : V) (_ : ∀ i : Fin q, PoolList k i) ↦
      ∏ i : Fin q, ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹)]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    rw [← Fintype.prod_sum (fun (i : Fin q) (_ : PoolList k i) ↦
      ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹)]
    exact Finset.prod_eq_one fun i _ ↦ sum_poolList_inv_eq_one k i
  rw [h1, h2, one_mul]

/-- Probability mass function on `SampleSpace V k` for the random list and layer experiment. -/
noncomputable def expPMF (V : Type u) [Fintype V] {q : ℕ} (k : Fin q → ℕ) (d : ℕ)
    (hd_pos : 1 ≤ d) (hk : ∀ i, 1 ≤ k i) (hd1 : totalLayerConst k / Real.sqrt d ≤ 1) :
    PMF (SampleSpace V k) :=
  PMF.ofFintype (fun ω : SampleSpace V k ↦ ENNReal.ofReal (sampleWeight k d ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ sampleWeight_nonneg hk hd1 ω),
      sum_sampleWeight_eq_one k hd_pos, ENNReal.ofReal_one])

theorem expPMF_def (V : Type u) [Fintype V] {q : ℕ} (k : Fin q → ℕ) (d : ℕ)
    (hd_pos : 1 ≤ d) (hk : ∀ i, 1 ≤ k i) (hd1 : totalLayerConst k / Real.sqrt d ≤ 1) :
    expPMF V k d hd_pos hk hd1 =
      PMF.ofFintype (fun ω : SampleSpace V k ↦ ENNReal.ofReal (sampleWeight k d ω)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ sampleWeight_nonneg hk hd1 ω),
          sum_sampleWeight_eq_one k hd_pos, ENNReal.ofReal_one]) := by
  unfold expPMF; rfl

@[simp] theorem expPMF_apply {V : Type u} [Fintype V] {q : ℕ} (k : Fin q → ℕ) (d : ℕ)
    (hd_pos : 1 ≤ d) (hk : ∀ i, 1 ≤ k i) (hd1 : totalLayerConst k / Real.sqrt d ≤ 1)
    (ω : SampleSpace V k) :
    expPMF V k d hd_pos hk hd1 ω = ENNReal.ofReal (sampleWeight k d ω) := by
  rw [expPMF_def, PMF.ofFintype_apply]

/-- Probability measure on `SampleSpace V k` induced by `expPMF`. -/
noncomputable def expMeasure (V : Type u) [Fintype V] {q : ℕ} (k : Fin q → ℕ) (d : ℕ)
    (hd_pos : 1 ≤ d) (hk : ∀ i, 1 ≤ k i) (hd1 : totalLayerConst k / Real.sqrt d ≤ 1) :
    Measure (SampleSpace V k) := (expPMF V k d hd_pos hk hd1).toMeasure

theorem expMeasure_def (V : Type u) [Fintype V] {q : ℕ} (k : Fin q → ℕ) (d : ℕ)
    (hd_pos : 1 ≤ d) (hk : ∀ i, 1 ≤ k i) (hd1 : totalLayerConst k / Real.sqrt d ≤ 1) :
    expMeasure V k d hd_pos hk hd1 = (expPMF V k d hd_pos hk hd1).toMeasure := by
  unfold expMeasure; rfl

/-- `expMeasure` is a probability measure on `SampleSpace V k`. -/
scoped instance instIsProbabilityMeasureExpMeasure {V : Type u} [Fintype V] {q : ℕ}
    (k : Fin q → ℕ) (d : ℕ) (hd_pos : 1 ≤ d) (hk : ∀ i, 1 ≤ k i)
    (hd1 : totalLayerConst k / Real.sqrt d ≤ 1) :
    IsProbabilityMeasure (expMeasure V k d hd_pos hk hd1) := by
  rw [expMeasure_def]; exact PMF.toMeasure.isProbabilityMeasure _

/-- Real-valued probability of any event `E : Set (SampleSpace V k)` equals the finite sum of
`sampleWeight k d ω` over outcomes `ω ∈ E`. -/
theorem expMeasure_real_eq_sum {V : Type u} [Fintype V] {q : ℕ} (k : Fin q → ℕ) (d : ℕ)
    (hd_pos : 1 ≤ d) (hk : ∀ i, 1 ≤ k i) (hd1 : totalLayerConst k / Real.sqrt d ≤ 1)
    (E : Set (SampleSpace V k)) [DecidablePred (· ∈ E)] :
    (expMeasure V k d hd_pos hk hd1).real E =
      ∑ ω ∈ Finset.univ.filter (· ∈ E), sampleWeight k d ω := by
  rw [Measure.real, expMeasure_def, PMF.toMeasure_apply_fintype]
  have hsum : (∑ ω : SampleSpace V k, E.indicator (expPMF V k d hd_pos hk hd1) ω) =
      ∑ ω ∈ Finset.univ.filter (· ∈ E), ENNReal.ofReal (sampleWeight k d ω) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : ω ∈ E <;> simp [hω]
  rw [hsum, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun ω _ ↦ ENNReal.toReal_ofReal (sampleWeight_nonneg hk hd1 ω)

/-! ### Product factoring, binomial reduction, Markov bound, and coordinate splitting -/

/-- Single-vertex outcome in the random experiment: a label `Finset (Fin q)` paired with per-pool
lists `∀ i, PoolList k i`. -/
abbrev VertexOutcome {q : ℕ} (k : Fin q → ℕ) : Type :=
  Finset (Fin q) × (∀ i : Fin q, PoolList k i)

/-- Single-vertex outcome weight in `SampleSpace V k`. -/
noncomputable def vertexWeight {q : ℕ} (k : Fin q → ℕ) (d : ℕ) (x : VertexOutcome k) : ℝ :=
  labelProb k d x.1 * ∏ i : Fin q, ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹

theorem vertexWeight_def {q : ℕ} (k : Fin q → ℕ) (d : ℕ) : vertexWeight k d =
    fun x ↦ labelProb k d x.1 * ∏ i : Fin q, ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹ := by
  unfold vertexWeight; rfl

@[simp] theorem vertexWeight_apply {q : ℕ} (k : Fin q → ℕ) (d : ℕ) (x : VertexOutcome k) :
    vertexWeight k d x = labelProb k d x.1 * ∏ i : Fin q, ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹ := by
  unfold vertexWeight; rfl

/-- Coordinatewise equivalence between `SampleSpace V k` and `V → VertexOutcome k`. -/
def sampleEquiv (V : Type u) {q : ℕ} (k : Fin q → ℕ) :
    SampleSpace V k ≃ (V → VertexOutcome k) where
  toFun ω v := (ω.1 v, ω.2 v)
  invFun f := (fun v ↦ (f v).1, fun v ↦ (f v).2)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem sampleEquiv_symm_fst {V : Type u} {q : ℕ} {k : Fin q → ℕ}
    (f : V → VertexOutcome k) : ((sampleEquiv V k).symm f).1 = fun v ↦ (f v).1 := by
  unfold sampleEquiv; rfl

@[simp] theorem sampleEquiv_symm_snd {V : Type u} {q : ℕ} {k : Fin q → ℕ}
    (f : V → VertexOutcome k) : ((sampleEquiv V k).symm f).2 = fun v ↦ (f v).2 := by
  unfold sampleEquiv; rfl

theorem vertexWeight_nonneg {q : ℕ} {k : Fin q → ℕ} {d : ℕ}
    (hk : ∀ i, 1 ≤ k i) (hd1 : totalLayerConst k / Real.sqrt d ≤ 1)
    (x : VertexOutcome k) : 0 ≤ vertexWeight k d x := by
  rw [vertexWeight_apply]
  exact mul_nonneg (labelProb_nonneg hk hd1 x.1) (Finset.prod_nonneg fun _ _ ↦ by positivity)

theorem sum_vertexWeight_eq_one {q : ℕ} (k : Fin q → ℕ) {d : ℕ} (hd_pos : 1 ≤ d) :
    (∑ x : VertexOutcome k, vertexWeight k d x) = 1 := by
  simp_rw [vertexWeight_apply]; rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hp : (∑ _f : ∀ i : Fin q, PoolList k i,
      ∏ i : Fin q, ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹) = 1 := by
    rw [← Fintype.prod_sum (fun (i : Fin q) (_ : PoolList k i) ↦
      ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹)]
    exact Finset.prod_eq_one fun i _ ↦ sum_poolList_inv_eq_one k i
  rw [sum_labelProb_eq_one hd_pos, hp, one_mul]

theorem sum_sampleWeight_filter_eq {V : Type u} [Fintype V] [DecidableEq V] {q : ℕ}
    (k : Fin q → ℕ) (d : ℕ) (P : SampleSpace V k → Prop) [DecidablePred P] :
    (∑ ω ∈ Finset.univ.filter P, sampleWeight k d ω) =
      ∑ f ∈ Finset.univ.filter (fun f : V → VertexOutcome k ↦ P ((sampleEquiv V k).symm f)),
        ∏ v : V, vertexWeight k d (f v) := by
  have huniv : (@Finset.univ (SampleSpace V k) (instFintypeSampleSpace V k)) = Finset.univ :=
    congr_arg (@Finset.univ _) (Subsingleton.elim _ _)
  rw [huniv, Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (sampleEquiv V k) _ _ fun ω ↦ ?_
  have hsw : sampleWeight k d ω = ∏ v : V, vertexWeight k d (sampleEquiv V k ω v) := by
    rw [sampleWeight_apply]; rfl
  rw [hsw]; by_cases hP : P ω <;> simp [sampleEquiv, hP]

private theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) {w : β → ℝ} (hw : ∀ b, 0 ≤ w b) :
    (∑ b ∈ s.biUnion t, w b) ≤ ∑ a ∈ s, ∑ b ∈ t a, w b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := w)
    have hint : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, w b := Finset.sum_nonneg fun b _ ↦ hw b
    linarith [ih]

theorem one_sub_pow_le_exp_neg_mul {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ Real.exp (-(m : ℝ) * x) := by
  calc (1 - x) ^ m ≤ (Real.exp (-x)) ^ m :=
        pow_le_pow_left₀ (sub_nonneg.mpr hx1) (by linarith [Real.add_one_le_exp (-x)]) m
    _ = Real.exp ((m : ℝ) * (-x)) := (Real.exp_nat_mul (-x) m).symm
    _ = Real.exp (-(m : ℝ) * x) := by ring_nf

theorem prod_weight_forall_mem_eq {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (w : α → ℝ) (hw1 : (∑ a : α, w a) = 1) (U : Finset ι) (Q : ι → α → Prop)
    [∀ u, DecidablePred (Q u)] [DecidablePred (fun f : ι → α ↦ ∀ u ∈ U, Q u (f u))] :
    (∑ f ∈ Finset.univ.filter (fun f : ι → α ↦ ∀ u ∈ U, Q u (f u)), ∏ v : ι, w (f v)) =
      ∏ u ∈ U, ∑ a ∈ Finset.univ.filter (Q u), w a := by
  have hlhs :
      (∑ f ∈ Finset.univ.filter (fun f : ι → α ↦ ∀ u ∈ U, Q u (f u)), ∏ v : ι, w (f v)) =
      ∑ f : ι → α, ∏ v : ι, (if v ∈ U → Q v (f v) then w (f v) else 0) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs with hf
    · exact Finset.prod_congr rfl fun v _ ↦
        (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot fun hU ↦ hf v hU)).symm
    · push Not at hf; obtain ⟨u, huU, hnu⟩ := hf
      exact (Finset.prod_eq_zero (Finset.mem_univ u) (by simp [huU, hnu])).symm
  rw [hlhs, ← Fintype.prod_sum (fun (v : ι) (a : α) ↦ if v ∈ U → Q v a then w a else 0),
    ← Finset.prod_sdiff (Finset.subset_univ U)]
  have hcomp : (∏ v ∈ Finset.univ \ U, ∑ a : α, (if v ∈ U → Q v a then w a else 0)) = 1 :=
    Finset.prod_eq_one fun v hv ↦ by simp [(Finset.mem_sdiff.mp hv).2, hw1]
  rw [hcomp, one_mul]
  exact Finset.prod_congr rfl fun u hu ↦ by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun a _ ↦ by simp [hu]

private theorem binomial_real_eq_sum_filter (n : ℕ) (p : unitInterval) (M : ℕ → Prop)
    [DecidablePred M] :
    Bin(n, p).real {k : ℕ | M k} =
      ∑ k ∈ (Finset.Iic n).filter M,
        (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  let g : ℕ → Measure ℕ := fun k ↦
    ENNReal.ofReal ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) • Measure.dirac k
  have hsum_apply : ∀ s : Finset ℕ, (∑ k ∈ s, g k) {m : ℕ | M m} = ∑ k ∈ s, g k {m : ℕ | M m} := by
    intro s; classical
    induction s using Finset.induction with | empty => simp | insert a s ha ih => simp [ha, ih]
  rw [Measure.real, ProbabilityTheory.binomial_eq_sum_dirac]
  change ((∑ k ∈ Finset.Iic n, g k) {m : ℕ | M m}).toReal = _; rw [hsum_apply]
  have hcongr : (∑ k ∈ Finset.Iic n, g k {m : ℕ | M m}) = ∑ k ∈ (Finset.Iic n).filter M,
      ENNReal.ofReal ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g]; rw [smul_apply, smul_eq_mul, Measure.dirac_apply' k MeasurableSet.of_discrete]
    by_cases hk : M k <;> simp [Set.indicator, hk]
  rw [hcongr, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_ofReal ProbabilityTheory.binomial_nonneg

theorem prod_weight_card_filter_eq_binomial_real {ι α : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype α] (w : α → ℝ) (hw1 : (∑ a : α, w a) = 1)
    (U : Finset ι) (Q : α → Prop) [DecidablePred Q] (p : unitInterval)
    (hp : (∑ a ∈ Finset.univ.filter Q, w a) = (p : ℝ)) (M : ℕ → Prop)
    [DecidablePred (fun f : ι → α ↦ M ((U.filter (fun u ↦ Q (f u))).card))] :
    (∑ f ∈ Finset.univ.filter (fun f : ι → α ↦ M ((U.filter (fun u ↦ Q (f u))).card)),
      ∏ v : ι, w (f v)) = Bin(U.card, p).real {k : ℕ | M k} := by
  classical
  rw [Finset.filter_congr_decidable Finset.univ _ _]
  have hp_compl : (∑ a ∈ Finset.univ.filter (fun a ↦ ¬ Q a), w a) = 1 - (p : ℝ) := by
    have hadd := Finset.sum_filter_add_sum_filter_not Finset.univ Q w; linarith
  have hmaps₁ : ∀ f ∈ Finset.univ.filter (fun f : ι → α ↦ M ((U.filter (fun u ↦ Q (f u))).card)),
      U.filter (fun u ↦ Q (f u)) ∈ U.powerset.filter (fun R ↦ M R.card) :=
    fun _ hf ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), (Finset.mem_filter.mp hf).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps₁]
  have hfiber₁ : ∀ R ∈ U.powerset.filter (fun R ↦ M R.card),
      (∑ f ∈ (Finset.univ.filter (fun f : ι → α ↦ M ((U.filter (fun u ↦ Q (f u))).card))).filter
          (fun f ↦ U.filter (fun u ↦ Q (f u)) = R), ∏ v : ι, w (f v)) =
        (p : ℝ) ^ R.card * (1 - (p : ℝ)) ^ (U.card - R.card) := by
    intro R hR
    have hR_sub : R ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1
    have hRM : M R.card := (Finset.mem_filter.mp hR).2
    let Q_R : ι → α → Prop := fun u a ↦ if u ∈ R then Q a else ¬ Q a
    have hset_eq : (Finset.univ.filter
          (fun f : ι → α ↦ M ((U.filter (fun u ↦ Q (f u))).card))).filter
          (fun f ↦ U.filter (fun u ↦ Q (f u)) = R) =
        Finset.univ.filter (fun f : ι → α ↦ ∀ u ∈ U, Q_R u (f u)) := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q_R]
      refine ⟨fun ⟨_, hEq⟩ u huU ↦ ?_, fun hall ↦ ?_⟩
      · split_ifs with huR
        · have huF : u ∈ U.filter (fun v ↦ Q (f v)) := hEq ▸ huR
          exact (Finset.mem_filter.mp huF).2
        · exact fun hQ ↦ huR (hEq ▸ Finset.mem_filter.mpr ⟨huU, hQ⟩)
      · have hEq : U.filter (fun u ↦ Q (f u)) = R := by
          ext u; simp only [Finset.mem_filter]
          refine ⟨fun ⟨huU, hQ⟩ ↦ by_contra fun huR ↦ ?_, fun huR ↦ ?_⟩
          · have h := hall u huU; simp only [huR, ↓reduceIte] at h; exact h hQ
          · have h := hall u (hR_sub huR); simp only [huR, ↓reduceIte] at h; exact ⟨hR_sub huR, h⟩
        exact ⟨hEq ▸ hRM, hEq⟩
    rw [hset_eq, prod_weight_forall_mem_eq w hw1 U Q_R, ← Finset.prod_sdiff hR_sub]
    have hpR : (∏ u ∈ R, ∑ a ∈ Finset.univ.filter (Q_R u), w a) = (p : ℝ) ^ R.card := by
      rw [Finset.prod_congr rfl fun u hu ↦ by
        rw [show Finset.univ.filter (Q_R u) = Finset.univ.filter Q by ext a; simp [Q_R, hu], hp],
        Finset.prod_const]
    have hpC : (∏ u ∈ U \ R, ∑ a ∈ Finset.univ.filter (Q_R u), w a) =
        (1 - (p : ℝ)) ^ (U.card - R.card) := by
      rw [Finset.prod_congr rfl fun u hu ↦ by
        have huR : u ∉ R := (Finset.mem_sdiff.mp hu).2
        rw [show Finset.univ.filter (Q_R u) = Finset.univ.filter (fun a ↦ ¬ Q a) by
          ext a; simp [Q_R, huR], hp_compl], Finset.prod_const, Finset.card_sdiff_of_subset hR_sub]
    rw [hpR, hpC, mul_comm]
  rw [Finset.sum_congr rfl hfiber₁]
  have hmaps₂ : ∀ R ∈ U.powerset.filter (fun R ↦ M R.card),
      R.card ∈ (Finset.Iic U.card).filter M := fun _ hR ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_Iic.mpr (Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1)),
      (Finset.mem_filter.mp hR).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps₂, binomial_real_eq_sum_filter]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkM : M k := (Finset.mem_filter.mp hk).2
  have hpowEq : (U.powerset.filter (fun R ↦ M R.card)).filter (fun R ↦ R.card = k) =
      U.powersetCard k := by
    ext R; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨hs, _⟩, hc⟩ ↦ ⟨hs, hc⟩, fun ⟨hs, hc⟩ ↦ ⟨⟨hs, hc ▸ hkM⟩, hc⟩⟩
  rw [hpowEq, Finset.sum_congr rfl fun R hR ↦ by rw [(Finset.mem_powersetCard.mp hR).2],
    Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_assoc]

/-- Markov's inequality for the count of bad elements in a finset `U` under `expMeasure`. -/
theorem expMeasure_real_card_ge_le_div {V : Type u} [Fintype V] {β : Type*} {q : ℕ}
    (k : Fin q → ℕ) (d : ℕ) (hd_pos : 1 ≤ d) (hk : ∀ i, 1 ≤ k i)
    (hd1 : totalLayerConst k / Real.sqrt d ≤ 1)
    (U : Finset β) (Bad : β → SampleSpace V k → Prop) [∀ u, DecidablePred (Bad u)]
    {t : ℝ} (ht : 0 < t) :
    (expMeasure V k d hd_pos hk hd1).real
        {ω | t ≤ ((U.filter (fun u ↦ Bad u ω)).card : ℝ)} ≤
      (∑ u ∈ U, (expMeasure V k d hd_pos hk hd1).real {ω | Bad u ω}) / t := by
  classical
  rw [expMeasure_real_eq_sum, le_div_iff₀ ht, Finset.sum_mul]
  have hrhs : (∑ u ∈ U, (expMeasure V k d hd_pos hk hd1).real {ω | Bad u ω}) =
      ∑ u ∈ U, ∑ ω ∈ Finset.univ.filter (Bad u), sampleWeight k d ω :=
    Finset.sum_congr rfl fun u _ ↦ by rw [expMeasure_real_eq_sum]; congr 1
  rw [hrhs]; have hw0 := sampleWeight_nonneg (V := V) hk hd1
  calc (∑ ω ∈ Finset.univ.filter (fun ω ↦ ω ∈ {ω | t ≤ ((U.filter (fun u ↦ Bad u ω)).card : ℝ)}),
          sampleWeight k d ω * t)
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω ↦ ω ∈ {ω | t ≤ ((U.filter (fun u ↦ Bad u ω)).card : ℝ)}),
          ∑ u ∈ U, (if Bad u ω then sampleWeight k d ω else 0) := by
        refine Finset.sum_le_sum fun ω hω ↦ ?_
        have hle : t ≤ ((U.filter (fun u ↦ Bad u ω)).card : ℝ) := (Finset.mem_filter.mp hω).2
        calc sampleWeight k d ω * t
            ≤ sampleWeight k d ω * ((U.filter (fun u ↦ Bad u ω)).card : ℝ) :=
              mul_le_mul_of_nonneg_left hle (hw0 ω)
          _ = ∑ u ∈ U, (if Bad u ω then sampleWeight k d ω else 0) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ ω : SampleSpace V k, ∑ u ∈ U, (if Bad u ω then sampleWeight k d ω else 0) :=
        Finset.sum_le_univ_sum_of_nonneg fun ω ↦
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact hw0 ω; exact le_rfl]
    _ = ∑ u ∈ U, ∑ ω ∈ Finset.univ.filter (Bad u), sampleWeight k d ω := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ ↦ by rw [Finset.sum_filter]

/-- Split a dependent function on `ι` into its restrictions to `S` and `Finset.univ \ S`. -/
noncomputable def splitDepFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) (S : Finset ι) :
    (∀ x : ι, β x) ≃ (∀ x : S, β x.1) × (∀ x : (Finset.univ \ S : Finset ι), β x.1) where
  toFun f := (fun x ↦ f x.1, fun x ↦ f x.1)
  invFun p x := if hx : x ∈ S then p.1 ⟨x, hx⟩
    else p.2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
  left_inv f := by ext x; by_cases hx : x ∈ S <;> simp [hx]
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩; ext x <;> [simp [x.2]; simp [(Finset.mem_sdiff.mp x.2).2]]

@[simp] theorem splitDepFun_fst_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} (S : Finset ι) (f : ∀ x : ι, β x) (x : S) :
    (splitDepFun β S f).1 x = f x.1 := by unfold splitDepFun; rfl

@[simp] theorem splitDepFun_snd_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} (S : Finset ι) (f : ∀ x : ι, β x) (x : (Finset.univ \ S : Finset ι)) :
    (splitDepFun β S f).2 x = f x.1 := by unfold splitDepFun; rfl

@[simp] theorem splitDepFun_symm_apply_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} {S : Finset ι}
    (p : (∀ x : S, β x.1) × (∀ x : (Finset.univ \ S : Finset ι), β x.1)) {x : ι} (hx : x ∈ S) :
    (splitDepFun β S).symm p x = p.1 ⟨x, hx⟩ := by unfold splitDepFun; simp [hx]

@[simp] theorem splitDepFun_symm_apply_notMem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} {S : Finset ι}
    (p : (∀ x : S, β x.1) × (∀ x : (Finset.univ \ S : Finset ι), β x.1)) {x : ι} (hx : x ∉ S) :
    (splitDepFun β S).symm p x = p.2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩ := by
  unfold splitDepFun; simp [hx]

theorem prod_splitDepFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} (S : Finset ι) (g : (x : ι) → β x → ℝ) (f : ∀ x : ι, β x) :
    (∏ x : ι, g x (f x)) = (∏ x : S, g x.1 ((splitDepFun β S f).1 x)) *
        (∏ x : (Finset.univ \ S : Finset ι), g x.1 ((splitDepFun β S f).2 x)) := by
  rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
  exact congr_arg₂ (· * ·) (Finset.prod_coe_sort S _).symm
    (Finset.prod_coe_sort (Finset.univ \ S) _).symm

theorem sum_prod_filter_le_of_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ x, Fintype (β x)] (w : (x : ι) → β x → ℝ)
    (hw0 : ∀ x b, 0 ≤ w x b) (hw1 : ∀ x, (∑ b : β x, w x b) = 1) (S : Finset ι)
    (P₁ : (∀ x : S, β x.1) → Prop)
    (P₂ : (∀ x : S, β x.1) → (∀ x : (Finset.univ \ S : Finset ι), β x.1) → Prop)
    [DecidablePred (fun f : ∀ x : ι, β x ↦
      P₁ (splitDepFun β S f).1 ∧ P₂ (splitDepFun β S f).1 (splitDepFun β S f).2)]
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ f₁, P₁ f₁ → (∑ f₂ ∈ @Finset.filter _ (P₂ f₁) (Classical.decPred _) Finset.univ,
        ∏ x : (Finset.univ \ S : Finset ι), w x.1 (f₂ x)) ≤ B) :
    (∑ f ∈ Finset.univ.filter (fun f : ∀ x : ι, β x ↦
        P₁ (splitDepFun β S f).1 ∧ P₂ (splitDepFun β S f).1 (splitDepFun β S f).2),
      ∏ x : ι, w x (f x)) ≤ B := by
  classical
  rw [Finset.filter_congr_decidable Finset.univ _ _]
  have hlhs : (∑ f ∈ Finset.univ.filter (fun f : ∀ x : ι, β x ↦
      P₁ (splitDepFun β S f).1 ∧ P₂ (splitDepFun β S f).1 (splitDepFun β S f).2),
      ∏ x : ι, w x (f x)) = ∑ f₁ ∈ Finset.univ.filter P₁, (∏ x : S, w x.1 (f₁ x)) *
        ∑ f₂ ∈ Finset.univ.filter (P₂ f₁), ∏ x : (Finset.univ \ S : Finset ι), w x.1 (f₂ x) := by
    rw [Finset.sum_filter]
    refine (Fintype.sum_equiv (splitDepFun β S) _
      (fun p ↦ if P₁ p.1 ∧ P₂ p.1 p.2 then
        (∏ x : S, w x.1 (p.1 x)) * ∏ x : (Finset.univ \ S : Finset ι), w x.1 (p.2 x) else 0)
      fun f ↦ by rw [prod_splitDepFun S]; split_ifs <;> rfl).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_filter]; refine Finset.sum_congr rfl fun f₁ _ ↦ ?_
    split_ifs with hf₁
    · rw [Finset.mul_sum, Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [hf₁]
    · exact Finset.sum_eq_zero fun _ _ ↦ by simp [hf₁]
  rw [hlhs]
  have hsum1 : (∑ f₁ : (∀ x : S, β x.1), ∏ x : S, w x.1 (f₁ x)) = 1 := by
    rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun x _ ↦ hw1 x.1
  calc (∑ f₁ ∈ Finset.univ.filter P₁, (∏ x : S, w x.1 (f₁ x)) *
          ∑ f₂ ∈ Finset.univ.filter (P₂ f₁), ∏ x : (Finset.univ \ S : Finset ι), w x.1 (f₂ x))
      ≤ ∑ f₁ ∈ Finset.univ.filter P₁, (∏ x : S, w x.1 (f₁ x)) * B :=
        Finset.sum_le_sum fun f₁ hf₁ ↦ mul_le_mul_of_nonneg_left
          (by rw [Finset.filter_congr_decidable Finset.univ _ _]
              exact hB f₁ (Finset.mem_filter.mp hf₁).2)
          (Finset.prod_nonneg fun x _ ↦ hw0 x.1 (f₁ x))
    _ = (∑ f₁ ∈ Finset.univ.filter P₁, ∏ x : S, w x.1 (f₁ x)) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ f₁ : (∀ x : S, β x.1), ∏ x : S, w x.1 (f₁ x)) * B := mul_le_mul_of_nonneg_right
        (Finset.sum_le_univ_sum_of_nonneg fun f₁ ↦ Finset.prod_nonneg fun x _ ↦ hw0 x.1 (f₁ x)) hB0
    _ = B := by rw [hsum1, one_mul]

/-! ### Single-vertex marginal sums, upper-layer invariance, and uniform list patching -/

private theorem sum_poolList_subset_eq {q : ℕ} (k : Fin q → ℕ) (i : Fin q)
    {T : Finset (PoolColor k)} (hT : T ⊆ colorPool k i) :
    (∑ _A ∈ Finset.univ.filter (fun A : PoolList k i ↦ A.1 ⊆ T),
        ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹) =
      (Nat.choose T.card (k i) : ℝ) / (Nat.choose (k i ^ 2) (k i) : ℝ) := by
  classical
  rw [Finset.sum_const, card_poolList_subset k i hT, nsmul_eq_mul, div_eq_mul_inv]

theorem sum_vertexWeight_ssubset_eq {q : ℕ} (k : Fin q → ℕ) (d : ℕ) (I : Finset (Fin q)) :
    (∑ x ∈ Finset.univ.filter (fun x : VertexOutcome k ↦ I ⊂ x.1), vertexWeight k d x) =
      layerUpperConst k I / Real.sqrt d := by
  classical
  rw [Finset.sum_filter]; simp_rw [vertexWeight_apply]; rw [Fintype.sum_prod_type]
  have hp : (∑ _f : ∀ i : Fin q, PoolList k i,
      ∏ i : Fin q, ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹) = 1 := by
    rw [← Fintype.prod_sum (fun (i : Fin q) (_ : PoolList k i) ↦
      ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹)]
    exact Finset.prod_eq_one fun i _ ↦ sum_poolList_inv_eq_one k i
  have hinner : ∀ L : Finset (Fin q), (∑ _f : ∀ i : Fin q, PoolList k i,
      if I ⊂ L then labelProb k d L * ∏ i : Fin q, ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹
      else 0) = if I ⊂ L then layerConst k L / Real.sqrt d else 0 := fun L ↦ by
    split_ifs with hIL
    · rw [← Finset.mul_sum, hp, mul_one]; obtain ⟨x, hxL, _⟩ := Finset.exists_of_ssubset hIL
      simp [show L.Nonempty from ⟨x, hxL⟩]
    · simp
  simp_rw [hinner, ← Finset.sum_filter, ← Finset.sum_div, ← layerUpperConst_def]

/-- Probability that a fixed vertex `v` receives a nonempty label equals
$\widetilde{c} / \sqrt{d}$. -/
theorem expMeasure_real_label_nonempty {V : Type u} [Fintype V] {q : ℕ}
    (k : Fin q → ℕ) (d : ℕ) (hd_pos : 1 ≤ d) (hk : ∀ i, 1 ≤ k i)
    (hd1 : totalLayerConst k / Real.sqrt d ≤ 1) (v : V) :
    (expMeasure V k d hd_pos hk hd1).real {ω | (ω.1 v).Nonempty} =
      totalLayerConst k / Real.sqrt d := by
  classical
  rw [expMeasure_real_eq_sum, sum_sampleWeight_filter_eq]
  have hset : Finset.univ.filter (fun f : V → VertexOutcome k ↦
      (sampleEquiv V k).symm f ∈ {ω : SampleSpace V k | (ω.1 v).Nonempty}) =
      Finset.univ.filter (fun f : V → VertexOutcome k ↦ ∀ u ∈ ({v} : Finset V), ∅ ⊂ (f u).1) := by
    ext f; simp [Finset.ssubset_iff_subset_ne, Finset.nonempty_iff_ne_empty, eq_comm]
  rw [hset, prod_weight_forall_mem_eq (vertexWeight k d) (sum_vertexWeight_eq_one k hd_pos)
    {v} (fun _ x ↦ ∅ ⊂ x.1), Finset.prod_singleton, sum_vertexWeight_ssubset_eq,
    totalLayerConst_eq_layerUpperConst_empty]

theorem sum_vertexWeight_label_eq_and_subset_halfSets {q : ℕ} (k : Fin q → ℕ) (d : ℕ)
    {I : Finset (Fin q)} (hI : I.Nonempty) (halfSets : (i : I) → HalfSet k i.1) :
    (∑ x ∈ Finset.univ.filter
        (fun x : VertexOutcome k ↦ x.1 = I ∧ ∀ i : I, (x.2 i.1).1 ⊆ (halfSets i).1),
        vertexWeight k d x) = layerConst k I * rhoSetParam k I / Real.sqrt d := by
  classical
  rw [Finset.sum_filter]; simp_rw [vertexWeight_apply]; rw [Fintype.sum_prod_type]
  have hL : (∑ L : Finset (Fin q), ∑ f : ∀ i : Fin q, PoolList k i,
        if L = I ∧ ∀ i : I, (f i.1).1 ⊆ (halfSets i).1 then
          labelProb k d L * ∏ i : Fin q, ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹ else 0) =
      (layerConst k I / Real.sqrt d) * ∑ f : ∀ i : Fin q, PoolList k i,
        if ∀ i : I, (f i.1).1 ⊆ (halfSets i).1 then
          ∏ i : Fin q, ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹ else 0 := by
    rw [Finset.sum_eq_single I]
    · simp only [true_and, labelProb_apply, hI, ↓reduceIte]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    · exact fun _ _ hLI ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hLI]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ I))
  let term : (i : Fin q) → PoolList k i → ℝ := fun i A ↦
    if hi : i ∈ I then
      if A.1 ⊆ (halfSets ⟨i, hi⟩).1 then ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹ else 0
    else ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹
  have hf_prod : (∑ f : ∀ i : Fin q, PoolList k i,
      if ∀ i : I, (f i.1).1 ⊆ (halfSets i).1 then
        ∏ i : Fin q, ((Nat.choose (k i ^ 2) (k i) : ℝ))⁻¹ else 0) =
      ∏ i : Fin q, ∑ A : PoolList k i, term i A := by
    rw [Fintype.prod_sum term]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs with hall
    · exact Finset.prod_congr rfl fun i _ ↦ by
        by_cases hi : i ∈ I <;> [simp [term, hi, hall ⟨i, hi⟩]; simp [term, hi]]
    · push Not at hall; obtain ⟨⟨i, hi⟩, hnot⟩ := hall
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [term, hi, hnot])).symm
  rw [hL, hf_prod, ← Finset.prod_sdiff (Finset.subset_univ I)]
  have hcomp : (∏ i ∈ Finset.univ \ I, ∑ A : PoolList k i, term i A) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      simp [term, (Finset.mem_sdiff.mp hi).2, sum_poolList_inv_eq_one k i]
  have hmain : (∏ i ∈ I, ∑ A : PoolList k i, term i A) = rhoSetParam k I := by
    rw [rhoSetParam_def]; refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [term, hi, ↓reduceDIte, ← Finset.sum_filter]
    rw [sum_poolList_subset_eq k i (halfSets ⟨i, hi⟩).2.1, (halfSets ⟨i, hi⟩).2.2]
  rw [hcomp, one_mul, hmain, div_mul_eq_mul_div]

private theorem blockingEvent_imp_of_upperLayer {V : Type u} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    {G : SimpleGraph V} {L₁ L₂ : V → (i : Fin q) → PoolList k i}
    {lbl₁ lbl₂ : V → Finset (Fin q)} {I₀ : Finset (Fin q)}
    (hH : upperLayer lbl₁ I₀ = upperLayer lbl₂ I₀)
    (hV : ∀ v ∈ upperLayer lbl₁ I₀, lbl₁ v = lbl₂ v ∧ L₁ v = L₂ v)
    {st' : BlockingState V k} (hst' : I₀ ⊂ st'.I)
    (hblk : BlockingEvent G L₁ lbl₁ st') : BlockingEvent G L₂ lbl₂ st' := by
  have hmem_H : ∀ {v : V}, st'.I ⊆ lbl₁ v ∨ st'.I ⊆ lbl₂ v → v ∈ upperLayer lbl₁ I₀ := by
    intro v hor; rcases hor with h1 | h2
    · exact mem_upperLayer.mpr (lt_of_lt_of_le hst' h1)
    · rw [hH]; exact mem_upperLayer.mpr (lt_of_lt_of_le hst' h2)
  have hdom : layerDom G lbl₁ st'.S st'.I = layerDom G lbl₂ st'.S st'.I := by
    ext v; simp only [mem_layerDom]
    exact ⟨fun ⟨h1, hn⟩ ↦ ⟨(hV v (hmem_H (Or.inl h1.le))).1 ▸ h1, hn⟩,
      fun ⟨h2, hn⟩ ↦ ⟨(hV v (hmem_H (Or.inr h2.le))).1.symm ▸ h2, hn⟩⟩
  rw [blockingEvent_def] at hblk ⊢
  intro ϕ₂ havoid₂
  rw [avoidsPools_def] at havoid₂
  let emb : layerDom G lbl₁ st'.S st'.I → layerDom G lbl₂ st'.S st'.I := fun v ↦ ⟨v.1, hdom ▸ v.2⟩
  let ϕ₁ : LayerColoring G L₁ lbl₁ st'.S st'.I :=
    ⟨SimpleGraph.Coloring.mk (fun v ↦ ϕ₂.1 (emb v))
      (fun {a b} hab heq ↦ ϕ₂.1.valid
        (show (G.induce (layerDom G lbl₂ st'.S st'.I : Set V)).Adj (emb a) (emb b) from hab) heq),
      fun v ↦ by
        have hv : v.1 ∈ upperLayer lbl₁ I₀ := hmem_H (Or.inl (mem_layerDom.mp v.2).1.le)
        rw [fullList_def, (hV v.1 hv).2, ← fullList_def]; exact ϕ₂.2 (emb v)⟩
  obtain ⟨u, hu_lbl, hu_nbr, hu_pres, hu_blk⟩ :=
    hblk ϕ₁ ((avoidsPools_def st'.halfSets ϕ₁).mpr fun v i ↦ havoid₂ (emb v) i)
  have hu_eq : lbl₁ u = st'.I := mem_layerSet.mp hu_lbl
  rcases hV u (hmem_H (Or.inl hu_eq.symm.le)) with ⟨hlbl_u, hL_u⟩
  refine ⟨u, mem_layerSet.mpr (hlbl_u.symm.trans hu_eq), hu_nbr,
    fun i ↦ hL_u ▸ hu_pres i, fun j hj ↦ ?_⟩
  rw [← hL_u]; refine (hu_blk j hj).trans fun c hc ↦ ?_
  rw [mem_useColors] at hc ⊢; rcases hc with ⟨hc_pool, v, hadj, hcol⟩
  exact ⟨hc_pool, emb v, hadj, hcol⟩

/-- Whether a vertex `u` is surrounded at `st` depends only on `upperLayer label st.I` and the
labels and lists of vertices inside `upperLayer label st.I`. -/
theorem isSurroundedAt_congr_of_upperLayer {V : Type u} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    {G : SimpleGraph V} {L₁ L₂ : V → (i : Fin q) → PoolList k i}
    {lbl₁ lbl₂ : V → Finset (Fin q)} {st : BlockingState V k}
    (hH : upperLayer lbl₁ st.I = upperLayer lbl₂ st.I)
    (hV : ∀ v ∈ upperLayer lbl₁ st.I, lbl₁ v = lbl₂ v ∧ L₁ v = L₂ v) (u : V) :
    IsSurroundedAt G L₁ lbl₁ st u ↔ IsSurroundedAt G L₂ lbl₂ st u := by
  have hst_ss : ∀ {u' : V} (huS : u' ∉ st.S) {j : Fin q} (hj : j ∉ st.I) (Pj : HalfSet k j),
      st.I ⊂ (st.extend huS hj Pj).I := fun {_} huS {_} hj Pj ↦
    (extend_I_eq st huS hj Pj) ▸ Finset.ssubset_insert hj
  have hV_symm : ∀ v ∈ upperLayer lbl₂ st.I, lbl₂ v = lbl₁ v ∧ L₂ v = L₁ v := fun v hv ↦ by
    rcases hV v (hH.symm ▸ hv) with ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
  simp only [isSurroundedAt_def, hH]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun j ↦ forall_congr' fun hj ↦ forall_congr' fun Pj ↦
      forall_congr' fun huS ↦
        ⟨blockingEvent_imp_of_upperLayer hH hV (hst_ss huS hj Pj),
          blockingEvent_imp_of_upperLayer hH.symm hV_symm (hst_ss huS hj Pj)⟩

/-- Failure predicate for Step-3 / final-exposure free pool-list patching on `R`. -/
def BadPatch {V : Type u} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    (G : SimpleGraph V) (label : V → Finset (Fin q))
    (L_base : ∀ (_ : V) (i : Fin q), PoolList k i) (st : BlockingState V k) (R : Finset V)
    (L_free : ∀ (_ : R) (j : (Finset.univ \ st.I : Finset (Fin q))), PoolList k j.1) : Prop :=
  ∃ ϕ : LayerColoring G L_base label st.S st.I, AvoidsPools st.halfSets ϕ ∧
    ∀ u : R, ¬ (∀ j : (Finset.univ \ st.I : Finset (Fin q)), (L_free u j).1 ⊆ useColors ϕ u.1 j.1)

theorem badPatch_def {V : Type u} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    (G : SimpleGraph V) (label : V → Finset (Fin q))
    (L_base : ∀ (_ : V) (i : Fin q), PoolList k i) (st : BlockingState V k) (R : Finset V)
    (L_free : ∀ (_ : R) (j : (Finset.univ \ st.I : Finset (Fin q))), PoolList k j.1) :
    BadPatch G label L_base st R L_free =
      ∃ ϕ : LayerColoring G L_base label st.S st.I, AvoidsPools st.halfSets ϕ ∧
        ∀ u : R, ¬ (∀ j : (Finset.univ \ st.I : Finset (Fin q)),
          (L_free u j).1 ⊆ useColors ϕ u.1 j.1) := by
  unfold BadPatch; rfl

theorem sum_freeWeight_badPatch_le {V : Type u} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 1 ≤ q) {k : Fin q → ℕ} (hk : ∀ i, 1 ≤ k i)
    (G : SimpleGraph V) (label : V → Finset (Fin q))
    (L_base : ∀ (_ : V) (i : Fin q), PoolList k i) (st : BlockingState V k) (R : Finset V)
    (hR_surr : ∀ u ∈ R, IsSurroundedAt G L_base label st u)
    [DecidablePred (BadPatch G label L_base st R)] :
    (∑ _L_free ∈ Finset.univ.filter (BadPatch G label L_base st R),
        (∏ _u : R, ∏ j : (Finset.univ \ st.I : Finset (Fin q)),
          ((Nat.choose (k j.1 ^ 2) (k j.1) : ℝ))⁻¹)) ≤
      Real.exp (((layerDom G label st.S st.I).card : ℝ) * Real.log (∑ i, k i : ℝ) -
        (R.card : ℝ) * ∏ j ∈ Finset.univ \ st.I, alphaParam k j) := by
  classical
  let J_set : Finset (Fin q) := Finset.univ \ st.I
  let CompType := ∀ j : J_set, PoolList k j.1
  let w_g : CompType → ℝ := fun _ ↦ ∏ j : J_set, ((Nat.choose (k j.1 ^ 2) (k j.1) : ℝ))⁻¹
  have hw_g_one : (∑ g : CompType, w_g g) = 1 := by
    rw [← Fintype.prod_sum (fun (j : J_set) (_ : PoolList k j.1) ↦
      ((Nat.choose (k j.1 ^ 2) (k j.1) : ℝ))⁻¹)]
    exact Finset.prod_eq_one fun j _ ↦ sum_poolList_inv_eq_one k j.1
  let Dom := layerDom G label st.S st.I
  let ValidFuns : Finset (Dom → PoolColor k) :=
    (Fintype.piFinset (fun v : Dom ↦ fullList L_base v.1)).filter fun f ↦
      ∃ ϕ : LayerColoring G L_base label st.S st.I,
        AvoidsPools st.halfSets ϕ ∧ ∀ v : Dom, ϕ.1 v = f v
  let useFn : (Dom → PoolColor k) → V → Fin q → Finset (PoolColor k) :=
    fun f u j ↦ (Finset.univ.filter (fun v : Dom ↦ G.Adj u v.1)).image f ∩ colorPool k j
  have hValid_card : ValidFuns.card ≤ (∑ i, k i) ^ Dom.card := by
    refine (Finset.card_filter_le _ _).trans ?_; rw [Fintype.card_piFinset]
    calc (∏ v : Dom, (fullList L_base v.1).card) ≤ ∏ _v : Dom, (∑ i, k i) :=
            Finset.prod_le_prod fun v _ ↦ by
              rw [fullList_def]; exact Finset.card_biUnion_le.trans
                (le_of_eq (Finset.sum_congr rfl fun i _ ↦ (L_base v.1 i).2.2))
      _ = (∑ i, k i) ^ Dom.card := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have huse_eq_of : ∀ (ϕ : LayerColoring G L_base label st.S st.I) (f : Dom → PoolColor k),
      (∀ v : Dom, ϕ.1 v = f v) → ∀ u j, useColors ϕ u j = useFn f u j := fun ϕ f hf u j ↦ by
    ext c; rw [mem_useColors]; simp only [useFn, Finset.mem_inter, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, mem_colorPool, ← hf, and_comm]; exact Iff.rfl
  have hcover : Finset.univ.filter (BadPatch G label L_base st R) ⊆
      ValidFuns.biUnion fun f ↦ Finset.univ.filter fun L_free : R → CompType ↦
        ∀ u ∈ (Finset.univ : Finset R), ¬ (∀ j : J_set, (L_free u j).1 ⊆ useFn f u.1 j.1) := by
    intro L_free hmem; obtain ⟨ϕ, havoid, hfail⟩ := (Finset.mem_filter.mp hmem).2
    refine Finset.mem_biUnion.mpr ⟨fun v ↦ ϕ.1 v, Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun v ↦ ϕ.2 v, ϕ, havoid, fun _ ↦ rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u _ hall ↦
        hfail u fun j ↦ (huse_eq_of ϕ _ (fun _ ↦ rfl) u.1 j.1).symm ▸ hall j⟩⟩
  have hfw_nn : 0 ≤ (∏ _u : R, ∏ j : J_set, ((Nat.choose (k j.1 ^ 2) (k j.1) : ℝ))⁻¹) :=
    Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
  have hper_f : ∀ f ∈ ValidFuns, (∑ L_free ∈ Finset.univ.filter (fun L_free : R → CompType ↦
      ∀ u ∈ (Finset.univ : Finset R), ¬ (∀ j : J_set, (L_free u j).1 ⊆ useFn f u.1 j.1)),
      ∏ u : R, w_g (L_free u)) ≤ Real.exp (-(R.card : ℝ) * ∏ j ∈ J_set, alphaParam k j) := by
    intro f hf; obtain ⟨ϕ, havoid, hϕf⟩ := (Finset.mem_filter.mp hf).2
    have huse_f := huse_eq_of ϕ f hϕf
    rw [prod_weight_forall_mem_eq w_g hw_g_one (Finset.univ : Finset R)
      (fun (u : R) (g : CompType) ↦ ¬ ∀ j : J_set, (g j).1 ⊆ useFn f u.1 j.1)]
    have halpha_le : (∏ j ∈ J_set, alphaParam k j) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ ↦ (alphaParam_pos hk j).le) (fun j _ ↦ alphaParam_le_one hk j)
    have hfactor : ∀ u : R, (∑ g ∈ Finset.univ.filter (fun g : CompType ↦
        ¬ (∀ j : J_set, (g j).1 ⊆ useFn f u.1 j.1)), w_g g) ≤
        1 - ∏ j ∈ J_set, alphaParam k j := fun u ↦ by
      have hhit : (∏ j ∈ J_set, alphaParam k j) ≤ ∑ g ∈ Finset.univ.filter
          (fun g : CompType ↦ ∀ j : J_set, (g j).1 ⊆ useFn f u.1 j.1), w_g g := by
        have hprod_g : (∑ g ∈ Finset.univ.filter (fun g : CompType ↦
            ∀ j : J_set, (g j).1 ⊆ useFn f u.1 j.1), w_g g) = ∏ j : J_set,
              ∑ A ∈ Finset.univ.filter (fun A : PoolList k j.1 ↦ A.1 ⊆ useColors ϕ u.1 j.1),
                ((Nat.choose (k j.1 ^ 2) (k j.1) : ℝ))⁻¹ := by
          rw [Finset.sum_filter]
          have hlhs : (∑ g : CompType,
                if ∀ j : J_set, (g j).1 ⊆ useFn f u.1 j.1 then w_g g else 0) =
              ∑ g : CompType, ∏ j : J_set, if (g j).1 ⊆ useColors ϕ u.1 j.1 then
                ((Nat.choose (k j.1 ^ 2) (k j.1) : ℝ))⁻¹ else 0 := by
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            have heq_p : (∀ j : J_set, (g j).1 ⊆ useFn f u.1 j.1) ↔
                (∀ j : J_set, (g j).1 ⊆ useColors ϕ u.1 j.1) :=
              forall_congr' fun j ↦ by rw [huse_f u.1 j.1]
            rw [if_congr heq_p rfl rfl]
            split_ifs with hall
            · exact Finset.prod_congr rfl fun j _ ↦ by simp [hall j]
            · push Not at hall; obtain ⟨j, hj⟩ := hall
              exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
          rw [hlhs, ← Fintype.prod_sum (fun (j : J_set) (A : PoolList k j.1) ↦
            if A.1 ⊆ useColors ϕ u.1 j.1 then ((Nat.choose (k j.1 ^ 2) (k j.1) : ℝ))⁻¹ else 0)]
          exact Finset.prod_congr rfl fun j _ ↦ by rw [Finset.sum_filter]
        rw [hprod_g, ← Finset.prod_coe_sort J_set (fun j ↦ alphaParam k j)]
        refine Finset.prod_le_prod₀ (fun j _ ↦ (alphaParam_pos hk j.1).le) fun j _ ↦ ?_
        rw [sum_poolList_subset_eq k j.1 (useColors_subset_colorPool ϕ u.1 j.1), alphaParam_def]
        have hcard_ge := half_sq_add_one_le_card_useColors (hR_surr u.1 u.2) havoid
          (Finset.mem_sdiff.mp j.2).2
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose (k j.1) hcard_ge)
          (Nat.cast_nonneg _)
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun g : CompType ↦ ∀ j : J_set, (g j).1 ⊆ useFn f u.1 j.1) w_g
      linarith [hw_g_one]
    calc (∏ u : R, ∑ g ∈ Finset.univ.filter (fun g : CompType ↦
          ¬ (∀ j : J_set, (g j).1 ⊆ useFn f u.1 j.1)), w_g g)
        ≤ ∏ _u : R, (1 - ∏ j ∈ J_set, alphaParam k j) := Finset.prod_le_prod₀
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
            (fun u _ ↦ hfactor u)
      _ = (1 - ∏ j ∈ J_set, alphaParam k j) ^ R.card := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      _ ≤ Real.exp (-(R.card : ℝ) * ∏ j ∈ J_set, alphaParam k j) :=
            one_sub_pow_le_exp_neg_mul halpha_le R.card
  have hsum_pos : 0 < (∑ i, k i : ℝ) := by
    have h1 : 1 ≤ ∑ i, k i :=
      calc 1 ≤ q := hq
        _ = ∑ _i : Fin q, 1 := by simp
        _ ≤ ∑ i, k i := Finset.sum_le_sum fun i _ ↦ hk i
    exact_mod_cast h1
  have hpow_exp : ((∑ i, k i : ℝ) ^ Dom.card) =
      Real.exp ((Dom.card : ℝ) * Real.log (∑ i, k i : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hsum_pos, mul_comm]
  rw [Finset.filter_congr_decidable Finset.univ _ _]
  calc (∑ L_free ∈ Finset.univ.filter (BadPatch G label L_base st R), ∏ u : R, w_g (L_free u))
      ≤ ∑ L_free ∈ ValidFuns.biUnion (fun f ↦ Finset.univ.filter fun L_free : R → CompType ↦
          ∀ u ∈ (Finset.univ : Finset R), ¬ (∀ j : J_set, (L_free u j).1 ⊆ useFn f u.1 j.1)),
          ∏ u : R, w_g (L_free u) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ ↦ hfw_nn)
    _ ≤ ∑ f ∈ ValidFuns, ∑ L_free ∈ Finset.univ.filter (fun L_free : R → CompType ↦
          ∀ u ∈ (Finset.univ : Finset R), ¬ (∀ j : J_set, (L_free u j).1 ⊆ useFn f u.1 j.1)),
          ∏ u : R, w_g (L_free u) := sum_biUnion_le_of_nonneg ValidFuns _ (fun _ ↦ hfw_nn)
    _ ≤ ∑ _f ∈ ValidFuns, Real.exp (-(R.card : ℝ) * ∏ j ∈ J_set, alphaParam k j) :=
        Finset.sum_le_sum hper_f
    _ = (ValidFuns.card : ℝ) * Real.exp (-(R.card : ℝ) * ∏ j ∈ J_set, alphaParam k j) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((∑ i, k i : ℝ) ^ Dom.card) * Real.exp (-(R.card : ℝ) * ∏ j ∈ J_set, alphaParam k j) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hValid_card) (Real.exp_nonneg _)
    _ = Real.exp (((layerDom G label st.S st.I).card : ℝ) * Real.log (∑ i, k i : ℝ) -
          (R.card : ℝ) * ∏ j ∈ J_set, alphaParam k j) := by
        rw [hpow_exp, ← Real.exp_add]; congr 1; ring

/-- If `R` is disjoint from `upperLayer label st.I`, every `u ∈ R` is surrounded at `st` under
`L_base`, and the union-bound exponent $|D| \ln |\lambda| - |R| \prod_{j \notin I} \alpha_j < 0$,
then modifying `L_base` only on `(u ∈ R, j ∉ st.I)` yields a list assignment `L'` under which
every `st.halfSets`-avoiding proper layer coloring is blocked on `R`. -/
theorem exists_lists_blocking_all_layerColorings {V : Type u} [Fintype V]
    {q : ℕ} (hq : 1 ≤ q) {k : Fin q → ℕ} (hk : ∀ i, 1 ≤ k i)
    (G : SimpleGraph V) (label : V → Finset (Fin q))
    (L_base : ∀ (_ : V) (i : Fin q), PoolList k i) (st : BlockingState V k) (R : Finset V)
    (hR_disj : Disjoint R (upperLayer label st.I))
    (hR_surr : ∀ u ∈ R, IsSurroundedAt G L_base label st u)
    (hexp : ((layerDom G label st.S st.I).card : ℝ) * Real.log (∑ i, k i : ℝ) -
        (R.card : ℝ) * (∏ j ∈ Finset.univ \ st.I, alphaParam k j) < 0) :
    ∃ L' : ∀ (_ : V) (i : Fin q), PoolList k i,
      (∀ v ∉ R, L' v = L_base v) ∧ (∀ (v : V) (i : st.I), L' v i.1 = L_base v i.1) ∧
      ∀ ϕ : LayerColoring G L' label st.S st.I, AvoidsPools st.halfSets ϕ →
          ∃ u ∈ R, ∀ j ∉ st.I, (L' u j).1 ⊆ useColors ϕ u j := by
  classical
  let J_set : Finset (Fin q) := Finset.univ \ st.I
  let FreeType := ∀ (_ : R) (j : J_set), PoolList k j.1
  let freeWeight : ℝ := ∏ _u : R, ∏ j : J_set, ((Nat.choose (k j.1 ^ 2) (k j.1) : ℝ))⁻¹
  have htot : (∑ _L_free : FreeType, freeWeight) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : R) (_ : ∀ j : J_set, PoolList k j.1) ↦
      ∏ j : J_set, ((Nat.choose (k j.1 ^ 2) (k j.1) : ℝ))⁻¹)]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    rw [← Fintype.prod_sum (fun (j : J_set) (_ : PoolList k j.1) ↦
      ((Nat.choose (k j.1 ^ 2) (k j.1) : ℝ))⁻¹)]
    exact Finset.prod_eq_one fun j _ ↦ sum_poolList_inv_eq_one k j.1
  have hbad_lt : (∑ _L_free ∈ Finset.univ.filter (BadPatch G label L_base st R), freeWeight) < 1 :=
    (sum_freeWeight_badPatch_le hq hk G label L_base st R hR_surr).trans_lt
      (Real.exp_lt_one_iff.mpr hexp)
  have hex : ∃ L_free : FreeType, ¬ BadPatch G label L_base st R L_free := by
    by_contra hall; push Not at hall
    rw [Finset.filter_true_of_mem fun x _ ↦ hall x, htot] at hbad_lt; exact lt_irrefl _ hbad_lt
  obtain ⟨L_free, hgood⟩ := hex
  let L' : ∀ (_ : V) (i : Fin q), PoolList k i := fun v i ↦
    if hv : v ∈ R then
      if hi : i ∉ st.I then L_free ⟨v, hv⟩ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
      else L_base v i
    else L_base v i
  have hL'_out : ∀ v ∉ R, L' v = L_base v := fun v hv ↦ by ext i; simp [L', hv]
  refine ⟨L', hL'_out, fun v i ↦ by simp [L', i.2], fun ϕ' havoid' ↦ ?_⟩
  let ϕ : LayerColoring G L_base label st.S st.I :=
    ⟨ϕ'.1, fun v ↦ by
      have hvR : v.1 ∉ R :=
        Finset.disjoint_right.mp hR_disj (mem_upperLayer.mpr (mem_layerDom.mp v.2).1)
      rw [fullList_def, ← hL'_out v.1 hvR, ← fullList_def]; exact ϕ'.2 v⟩
  have havoid : AvoidsPools st.halfSets ϕ :=
    (avoidsPools_def st.halfSets ϕ).mpr ((avoidsPools_def st.halfSets ϕ').mp havoid')
  rw [badPatch_def] at hgood
  have hnot_all : ¬ ∀ u : R, ¬ (∀ j : J_set, (L_free u j).1 ⊆ useColors ϕ u.1 j.1) :=
    fun h ↦ hgood ⟨ϕ, havoid, h⟩
  push Not at hnot_all; obtain ⟨⟨u, huR⟩, hall⟩ := hnot_all
  refine ⟨u, huR, fun j hj ↦ ?_⟩
  have hpatch : L' u j = L_free ⟨u, huR⟩ ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩ := by
    simp [L', huR, hj]
  have huse_eq : useColors ϕ u j = useColors ϕ' u j := by
    ext c; simp only [mem_useColors]; exact Iff.rfl
  rw [hpatch, ← huse_eq]; exact hall ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩

/-! ### Failed-surroundedness set, candidate set, and Step-2 lower-tail bound -/

/-- Set $F \subseteq N_G(S) \setminus \hat{B}_I$ of vertices failing to be surrounded at `st`. -/
noncomputable def failSurrSet {V : Type u} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    (G : SimpleGraph V) (label : V → Finset (Fin q))
    (L_part : V → (i : Fin q) → PoolList k i) (st : BlockingState V k) : Finset V := by
  classical
  exact (G.commonNeighborsFinset st.S \ upperLayer label st.I).filter
    (fun u ↦ ¬ IsSurroundedAt G L_part label st u)

theorem mem_failSurrSet {V : Type u} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    {G : SimpleGraph V} {label : V → Finset (Fin q)}
    {L_part : V → (i : Fin q) → PoolList k i} {st : BlockingState V k} {u : V} :
    u ∈ failSurrSet G label L_part st ↔
      u ∈ G.commonNeighborsOf (st.S : Set V) ∧ u ∉ upperLayer label st.I ∧
        ¬ IsSurroundedAt G L_part label st u := by
  classical
  simp [failSurrSet, G.mem_commonNeighborsFinset, SimpleGraph.mem_commonNeighborsOf, and_assoc]

theorem failSurrSet_congr_of_upperLayer {V : Type u} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    {G : SimpleGraph V} {L₁ L₂ : V → (i : Fin q) → PoolList k i}
    {lbl₁ lbl₂ : V → Finset (Fin q)} {st : BlockingState V k}
    (hH : upperLayer lbl₁ st.I = upperLayer lbl₂ st.I)
    (hV : ∀ v ∈ upperLayer lbl₁ st.I, lbl₁ v = lbl₂ v ∧ L₁ v = L₂ v) :
    failSurrSet G lbl₁ L₁ st = failSurrSet G lbl₂ L₂ st := by
  ext u; rw [mem_failSurrSet, mem_failSurrSet, hH, isSurroundedAt_congr_of_upperLayer hH hV u]

/-- Set $R \subseteq (N_G(S) \setminus \hat{B}_I) \setminus F$ of surrounded candidates on layer
`st.I` whose prescribed pool lists lie inside `st.halfSets`. -/
noncomputable def candSet {V : Type u} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    (G : SimpleGraph V) (label : V → Finset (Fin q))
    (L_part : V → (i : Fin q) → PoolList k i) (st : BlockingState V k) : Finset V := by
  classical
  exact ((G.commonNeighborsFinset st.S \ upperLayer label st.I) \
    failSurrSet G label L_part st).filter
    (fun u ↦ label u = st.I ∧ ∀ i : st.I, (L_part u i.1).1 ⊆ (st.halfSets i).1)

theorem mem_candSet {V : Type u} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    {G : SimpleGraph V} {label : V → Finset (Fin q)}
    {L_part : V → (i : Fin q) → PoolList k i} {st : BlockingState V k} {u : V} :
    u ∈ candSet G label L_part st ↔
      u ∈ G.commonNeighborsOf (st.S : Set V) ∧ u ∉ upperLayer label st.I ∧
        IsSurroundedAt G L_part label st u ∧
        label u = st.I ∧ ∀ i : st.I, (L_part u i.1).1 ⊆ (st.halfSets i).1 := by
  classical
  simp only [candSet, Finset.mem_filter, Finset.mem_sdiff, mem_failSurrSet,
    G.mem_commonNeighborsFinset, SimpleGraph.mem_commonNeighborsOf]
  tauto

/-- Arbitrary valid $k_i$-subset of `colorPool k i`, used as a dummy coordinate outside exposed
layers. -/
noncomputable def defaultPoolList {q : ℕ} {k : Fin q → ℕ} (_hk : ∀ i, 1 ≤ k i)
    (i : Fin q) : PoolList k i :=
  have hle : k i ≤ (colorPool k i).card := by rw [card_colorPool]; nlinarith [_hk i]
  let h := Finset.exists_subset_card_eq hle
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩

/-- Step-2 lower-tail bound on the candidate set `candSet` conditioned on the upper layer. -/
theorem measureReal_step2_bad_le {V : Type u} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    {d : ℕ} (hd_pos : 1 ≤ d) (hk : ∀ i, 1 ≤ k i)
    (hd8 : totalLayerConst k / Real.sqrt d ≤ 1 / 8)
    (G : SimpleGraph V) (st : BlockingState V k) (hI : st.I.Nonempty)
    (hd_nbr : d ≤ (G.commonNeighborsOf (st.S : Set V)).ncard) :
    (expMeasure V k d hd_pos hk (by linarith)).real
      {ω | ((layerDom G ω.1 st.S st.I).card : ℝ) ≤
            2 * layerUpperConst k st.I *
              ((G.commonNeighborsOf (st.S : Set V)).ncard : ℝ) / Real.sqrt d ∧
          ((failSurrSet G ω.1 ω.2 st).card : ℝ) ≤
            ((G.commonNeighborsOf (st.S : Set V)).ncard : ℝ) / 4 ∧
          ((candSet G ω.1 ω.2 st).card : ℝ) <
            layerConst k st.I * rhoSetParam k st.I *
              ((G.commonNeighborsOf (st.S : Set V)).ncard : ℝ) / (4 * Real.sqrt d)} ≤
      Real.exp (-layerConst k st.I * rhoSetParam k st.I * Real.sqrt d / 16) := by
  classical
  have hd1 : totalLayerConst k / Real.sqrt d ≤ 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
  let N := G.commonNeighborsFinset st.S
  have hN_card : (G.commonNeighborsOf (st.S : Set V)).ncard = N.card :=
    (card_commonNeighborsFinset_eq_ncard G st.S).symm
  simp_rw [hN_card] at hd_nbr ⊢
  let cHat := layerUpperConst k st.I
  let cI := layerConst k st.I; let rhoI := rhoSetParam k st.I
  have hcHat_nn : 0 ≤ cHat := by
    dsimp only [cHat]; rw [layerUpperConst_def]
    exact Finset.sum_nonneg fun J _ ↦ layerConst_nonneg hk J
  have hcHat_div : cHat / Real.sqrt d ≤ 1 / 8 :=
    (div_le_div_of_nonneg_right (layerUpperConst_le_totalLayerConst hk st.I) hsqrt_pos.le).trans hd8
  have hden_pos : 0 < 1 - cHat / Real.sqrt d := by linarith
  let condVal : ℝ := (cI * rhoI / Real.sqrt d) / (1 - cHat / Real.sqrt d)
  have hcr_nn : 0 ≤ cI * rhoI / Real.sqrt d :=
    div_nonneg (mul_nonneg (layerConst_nonneg hk st.I) (rhoSetParam_pos hk st.I).le) hsqrt_pos.le
  have hcond_nn : 0 ≤ condVal := div_nonneg hcr_nn hden_pos.le
  have hcond_ge : cI * rhoI / Real.sqrt d ≤ condVal :=
    le_div_self hcr_nn hden_pos (by linarith [div_nonneg hcHat_nn hsqrt_pos.le])
  let NonUpper := {x : VertexOutcome k // ¬ (st.I ⊂ x.1)}
  let w_non : NonUpper → ℝ := fun x ↦ vertexWeight k d x.1 / (1 - cHat / Real.sqrt d)
  have hw_non_nn : ∀ x : NonUpper, 0 ≤ w_non x :=
    fun x ↦ div_nonneg (vertexWeight_nonneg hk hd1 x.1) hden_pos.le
  have hsub_sum : ∀ g : VertexOutcome k → ℝ, (∑ x : NonUpper, g x.1) =
      ∑ x ∈ Finset.univ.filter (fun x : VertexOutcome k ↦ ¬ st.I ⊂ x.1), g x :=
    fun g ↦ (Finset.sum_subtype _ (fun _ ↦ by simp) g).symm
  have hnon_wt : (∑ x ∈ Finset.univ.filter (fun x : VertexOutcome k ↦ ¬ st.I ⊂ x.1),
      vertexWeight k d x) = 1 - cHat / Real.sqrt d := by
    have hadd := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : VertexOutcome k ↦ st.I ⊂ x.1) (vertexWeight k d)
    linarith [sum_vertexWeight_ssubset_eq k d st.I, sum_vertexWeight_eq_one k hd_pos]
  have hw_non_sum : (∑ x : NonUpper, w_non x) = 1 := by
    dsimp only [w_non]; rw [← Finset.sum_div, hsub_sum (vertexWeight k d), hnon_wt,
      div_self hden_pos.ne']
  let Q_cand : NonUpper → Prop :=
    fun x ↦ x.1.1 = st.I ∧ ∀ i : st.I, (x.1.2 i.1).1 ⊆ (st.halfSets i).1
  have hQ_sum : (∑ x ∈ Finset.univ.filter Q_cand, w_non x) = condVal := by
    dsimp only [w_non]; rw [← Finset.sum_div]; congr 1
    rw [← sum_vertexWeight_label_eq_and_subset_halfSets k d hI st.halfSets, Finset.sum_filter,
      Finset.sum_filter]
    exact (hsub_sum (fun y : VertexOutcome k ↦
      if y.1 = st.I ∧ ∀ i : st.I, (y.2 i.1).1 ⊆ (st.halfSets i).1 then vertexWeight k d y
      else 0)).trans (by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hss : st.I ⊂ y.1 <;> [simp [hss, hss.ne']; simp [hss]])
  have hcond_le1 : condVal ≤ 1 := by
    rw [← hQ_sum, ← hw_non_sum]; exact Finset.sum_le_univ_sum_of_nonneg hw_non_nn
  let p_cond : unitInterval := ⟨condVal, hcond_nn, hcond_le1⟩
  let Bad2 : (V → VertexOutcome k) → Prop := fun f ↦
    ((layerDom G (fun v ↦ (f v).1) st.S st.I).card : ℝ) ≤ 2 * cHat * (N.card : ℝ) / Real.sqrt d ∧
      ((failSurrSet G (fun v ↦ (f v).1) (fun v ↦ (f v).2) st).card : ℝ) ≤ (N.card : ℝ) / 4 ∧
      ((candSet G (fun v ↦ (f v).1) (fun v ↦ (f v).2) st).card : ℝ) <
        cI * rhoI * (N.card : ℝ) / (4 * Real.sqrt d)
  rw [expMeasure_real_eq_sum, sum_sampleWeight_filter_eq]
  have hfilter_eq : Finset.univ.filter (fun f : V → VertexOutcome k ↦ (sampleEquiv V k).symm f ∈
      {ω : SampleSpace V k |
        ((layerDom G ω.1 st.S st.I).card : ℝ) ≤ 2 * cHat * (N.card : ℝ) / Real.sqrt d ∧
          ((failSurrSet G ω.1 ω.2 st).card : ℝ) ≤ (N.card : ℝ) / 4 ∧
          ((candSet G ω.1 ω.2 st).card : ℝ) < cI * rhoI * (N.card : ℝ) / (4 * Real.sqrt d)}) =
      Finset.univ.filter Bad2 := by ext f; simp [Bad2]
  rw [hfilter_eq]
  have hmaps_H : ∀ f ∈ Finset.univ.filter Bad2,
      upperLayer (fun v ↦ (f v).1) st.I ∈ (Finset.univ : Finset (Finset V)) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_H]
  have hper_H : ∀ H₀ ∈ (Finset.univ : Finset (Finset V)),
      (∑ f ∈ (Finset.univ.filter Bad2).filter (fun f ↦ upperLayer (fun v ↦ (f v).1) st.I = H₀),
        ∏ v : V, vertexWeight k d (f v)) ≤
      (∑ f ∈ Finset.univ.filter (fun f : V → VertexOutcome k ↦
          upperLayer (fun v ↦ (f v).1) st.I = H₀), ∏ v : V, vertexWeight k d (f v)) *
      Real.exp (-cI * rhoI * Real.sqrt d / 16) := by
    intro H₀ _; let Hc : Finset V := Finset.univ \ H₀
    let extendF₁ : (H₀ → VertexOutcome k) → (V → VertexOutcome k) :=
      fun f₁ v ↦ if hv : v ∈ H₀ then f₁ ⟨v, hv⟩ else (∅, defaultPoolList hk)
    have hext_upper : ∀ (f₁ : H₀ → VertexOutcome k), (∀ x : H₀, st.I ⊂ (f₁ x).1) →
        upperLayer (fun v ↦ (extendF₁ f₁ v).1) st.I = H₀ := fun f₁ hf₁ ↦ by
      ext v; simp only [mem_upperLayer, extendF₁]; split_ifs with hv
      · exact iff_of_true (hf₁ ⟨v, hv⟩) hv
      · exact iff_of_false (Finset.not_ssubset_empty st.I) hv
    let W_of : (H₀ → VertexOutcome k) → Finset V := fun f₁ ↦
      (N \ H₀) \ failSurrSet G (fun v ↦ (extendF₁ f₁ v).1) (fun v ↦ (extendF₁ f₁ v).2) st
    let P₁ : (H₀ → VertexOutcome k) → Prop := fun f₁ ↦
      (∀ x : H₀, st.I ⊂ (f₁ x).1) ∧ (((H₀ ∩ N).card : ℝ) ≤ 2 * cHat * (N.card : ℝ) / Real.sqrt d) ∧
        ((failSurrSet G (fun v ↦ (extendF₁ f₁ v).1) (fun v ↦ (extendF₁ f₁ v).2) st).card : ℝ) ≤
          (N.card : ℝ) / 4
    let P₂ : (H₀ → VertexOutcome k) → (Hc → VertexOutcome k) → Prop := fun f₁ f₂ ↦
      (∀ y : Hc, ¬ (st.I ⊂ (f₂ y).1)) ∧
        (((Finset.univ.filter (fun y : Hc ↦ y.1 ∈ W_of f₁ ∧
          (f₂ y).1 = st.I ∧ ∀ i : st.I, ((f₂ y).2 i.1).1 ⊆ (st.halfSets i).1)).card : ℝ) <
          cI * rhoI * (N.card : ℝ) / (4 * Real.sqrt d))
    have hH_iff_of : ∀ f : V → VertexOutcome k, upperLayer (fun v ↦ (f v).1) st.I = H₀ ↔
        (∀ x : H₀, st.I ⊂ ((splitDepFun (fun _ : V ↦ VertexOutcome k) H₀ f).1 x).1) ∧
          (∀ y : Hc, ¬ (st.I ⊂ ((splitDepFun (fun _ : V ↦ VertexOutcome k) H₀ f).2 y).1)) := by
      intro f; simp only [splitDepFun_fst_apply, splitDepFun_snd_apply]
      refine ⟨fun hEq ↦ ⟨fun x ↦ @mem_upperLayer V _ q (fun v ↦ (f v).1) st.I x.1 |>.mp (hEq ▸ x.2),
        fun y hy ↦ (Finset.mem_sdiff.mp y.2).2 (hEq ▸ mem_upperLayer.mpr hy)⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
      ext v; rw [mem_upperLayer]; by_cases hv : v ∈ H₀
      · exact iff_of_true (hx ⟨v, hv⟩) hv
      · exact iff_of_false (hy ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩) hv
    have hsplit_eq : (Finset.univ.filter Bad2).filter
          (fun f ↦ upperLayer (fun v ↦ (f v).1) st.I = H₀) =
        Finset.univ.filter (fun f : V → VertexOutcome k ↦
          P₁ (splitDepFun (fun _ : V ↦ VertexOutcome k) H₀ f).1 ∧
          P₂ (splitDepFun (fun _ : V ↦ VertexOutcome k) H₀ f).1
            (splitDepFun (fun _ : V ↦ VertexOutcome k) H₀ f).2) := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad2, P₁, P₂]
      let f₁ := (splitDepFun (fun _ : V ↦ VertexOutcome k) H₀ f).1
      let f₂ := (splitDepFun (fun _ : V ↦ VertexOutcome k) H₀ f).2
      have hcommon : ∀ (hEq : upperLayer (fun v ↦ (f v).1) st.I = H₀)
          (hx : ∀ x : H₀, st.I ⊂ (f₁ x).1),
          layerDom G (fun v ↦ (f v).1) st.S st.I = H₀ ∩ N ∧
          failSurrSet G (fun v ↦ (f v).1) (fun v ↦ (f v).2) st =
            failSurrSet G (fun v ↦ (extendF₁ f₁ v).1) (fun v ↦ (extendF₁ f₁ v).2) st ∧
          (candSet G (fun v ↦ (f v).1) (fun v ↦ (f v).2) st).card =
            (Finset.univ.filter (fun y : Hc ↦ y.1 ∈ W_of f₁ ∧
              (f₂ y).1 = st.I ∧ ∀ i : st.I, ((f₂ y).2 i.1).1 ⊆ (st.halfSets i).1)).card := by
        intro hEq hx
        have hdom_eq : layerDom G (fun v ↦ (f v).1) st.S st.I = H₀ ∩ N := by
          ext v; rw [mem_layerDom, Finset.mem_inter,
            ← @mem_upperLayer V _ q (fun w ↦ (f w).1) st.I v, hEq,
            ← G.coe_commonNeighborsFinset st.S, Finset.mem_coe]
        have hfail_eq : failSurrSet G (fun v ↦ (f v).1) (fun v ↦ (f v).2) st =
            failSurrSet G (fun v ↦ (extendF₁ f₁ v).1) (fun v ↦ (extendF₁ f₁ v).2) st :=
          failSurrSet_congr_of_upperLayer (hEq.trans (hext_upper f₁ hx).symm) fun v hv ↦ by
            have hvH : v ∈ H₀ := hEq ▸ hv; simp [extendF₁, hvH, f₁]
        have hcand_eq : (candSet G (fun v ↦ (f v).1) (fun v ↦ (f v).2) st).card =
            (Finset.univ.filter (fun y : Hc ↦ y.1 ∈ W_of f₁ ∧
              (f₂ y).1 = st.I ∧ ∀ i : st.I, ((f₂ y).2 i.1).1 ⊆ (st.halfSets i).1)).card := by
          let S_sub := Finset.univ.filter (fun y : Hc ↦ y.1 ∈ W_of f₁ ∧
            (f₂ y).1 = st.I ∧ ∀ i : st.I, ((f₂ y).2 i.1).1 ⊆ (st.halfSets i).1)
          have himg : S_sub.image Subtype.val =
              candSet G (fun v ↦ (f v).1) (fun v ↦ (f v).2) st := by
            ext u; simp only [S_sub, f₂, splitDepFun_snd_apply, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and, Subtype.exists, candSet, hEq, hfail_eq]
            exact ⟨fun ⟨_, _, ⟨hmemW, hl, hp⟩, rfl⟩ ↦ ⟨hmemW, hl, hp⟩, fun ⟨hmemW, hl, hp⟩ ↦
              ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u,
                (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hmemW).1).2⟩, ⟨hmemW, hl, hp⟩, rfl⟩⟩
          rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
        exact ⟨hdom_eq, hfail_eq, hcand_eq⟩
      refine ⟨fun ⟨⟨hdom, hfail, hcand⟩, hEq⟩ ↦ ?_, fun ⟨⟨hx, hdom, hfail⟩, hy, hcand⟩ ↦ ?_⟩
      · rcases (hH_iff_of f).mp hEq with ⟨hx, hy⟩; rcases hcommon hEq hx with ⟨hd_e, hf_e, hc_e⟩
        exact ⟨⟨hx, hd_e ▸ hdom, hf_e ▸ hfail⟩, hy, hc_e ▸ hcand⟩
      · have hEq := (hH_iff_of f).mpr ⟨hx, hy⟩; rcases hcommon hEq hx with ⟨hd_e, hf_e, hc_e⟩
        exact ⟨⟨hd_e.symm ▸ hdom, hf_e.symm ▸ hfail, hc_e.symm ▸ hcand⟩, hEq⟩
    have hlhs_prod : (∑ f ∈ (Finset.univ.filter Bad2).filter
          (fun f ↦ upperLayer (fun v ↦ (f v).1) st.I = H₀), ∏ v : V, vertexWeight k d (f v)) =
        ∑ f₁ ∈ Finset.univ.filter P₁, (∏ x : H₀, vertexWeight k d (f₁ x)) *
          ∑ f₂ ∈ Finset.univ.filter (P₂ f₁), ∏ y : Hc, vertexWeight k d (f₂ y) := by
      rw [hsplit_eq, Finset.sum_filter]
      refine (Fintype.sum_equiv (splitDepFun (fun _ : V ↦ VertexOutcome k) H₀) _
        (fun p ↦ if P₁ p.1 ∧ P₂ p.1 p.2 then
          (∏ x : H₀, vertexWeight k d (p.1 x)) * ∏ y : Hc, vertexWeight k d (p.2 y) else 0)
        fun f ↦ by rw [prod_splitDepFun H₀ (fun _ ↦ vertexWeight k d) f]).trans ?_
      rw [Fintype.sum_prod_type]; simp_rw [ite_and]; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun f₁ _ ↦ by
        split_ifs with hf₁
        · rw [Finset.mul_sum, Finset.sum_filter]
        · exact Finset.sum_eq_zero fun _ _ ↦ by simp
    have hrhs_prod : (∑ f ∈ Finset.univ.filter (fun f : V → VertexOutcome k ↦
          upperLayer (fun v ↦ (f v).1) st.I = H₀), ∏ v : V, vertexWeight k d (f v)) =
        (∑ f₁ ∈ Finset.univ.filter (fun f₁ : H₀ → VertexOutcome k ↦ ∀ x : H₀, st.I ⊂ (f₁ x).1),
          ∏ x : H₀, vertexWeight k d (f₁ x)) * ((1 - cHat / Real.sqrt d) ^ Hc.card) := by
      have hH_set : Finset.univ.filter (fun f : V → VertexOutcome k ↦
            upperLayer (fun v ↦ (f v).1) st.I = H₀) =
          Finset.univ.filter (fun f : V → VertexOutcome k ↦
            (∀ x : H₀, st.I ⊂ ((splitDepFun (fun _ : V ↦ VertexOutcome k) H₀ f).1 x).1) ∧
            (∀ y : Hc, ¬ (st.I ⊂ ((splitDepFun (fun _ : V ↦ VertexOutcome k) H₀ f).2 y).1))) := by
        ext f; simp [hH_iff_of f]
      rw [hH_set, Finset.sum_filter]
      have hstep : (∑ f : V → VertexOutcome k,
            if (∀ x : H₀, st.I ⊂ ((splitDepFun (fun _ : V ↦ VertexOutcome k) H₀ f).1 x).1) ∧
                (∀ y : Hc, ¬ (st.I ⊂ ((splitDepFun (fun _ : V ↦ VertexOutcome k) H₀ f).2 y).1))
              then ∏ v : V, vertexWeight k d (f v) else 0) =
          ∑ p : (H₀ → VertexOutcome k) × (Hc → VertexOutcome k),
            if (∀ x : H₀, st.I ⊂ (p.1 x).1) ∧ (∀ y : Hc, ¬ (st.I ⊂ (p.2 y).1)) then
              (∏ x : H₀, vertexWeight k d (p.1 x)) * ∏ y : Hc, vertexWeight k d (p.2 y) else 0 :=
        Fintype.sum_equiv (splitDepFun (fun _ : V ↦ VertexOutcome k) H₀) _ _ fun f ↦ by
          rw [prod_splitDepFun H₀ (fun _ ↦ vertexWeight k d) f]
      rw [hstep, Fintype.sum_prod_type]; simp_rw [ite_and]
      have hsum2 : (∑ f₂ : Hc → VertexOutcome k,
          if ∀ y : Hc, ¬ (st.I ⊂ (f₂ y).1) then ∏ y : Hc, vertexWeight k d (f₂ y) else 0) =
          (1 - cHat / Real.sqrt d) ^ Hc.card := by
        rw [← Finset.sum_filter, show Finset.univ.filter (fun f₂ : Hc → VertexOutcome k ↦
            ∀ y : Hc, ¬ (st.I ⊂ (f₂ y).1)) = Finset.univ.filter (fun f₂ : Hc → VertexOutcome k ↦
              ∀ y ∈ (Finset.univ : Finset Hc), ¬ (st.I ⊂ (f₂ y).1)) by ext; simp,
          prod_weight_forall_mem_eq (vertexWeight k d) (sum_vertexWeight_eq_one k hd_pos)
            (Finset.univ : Finset Hc) (fun _ x ↦ ¬ st.I ⊂ x.1)]
        simp_rw [hnon_wt]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      have hpull₁ : (∑ f₁ : H₀ → VertexOutcome k, ∑ f₂ : Hc → VertexOutcome k,
          if ∀ x : H₀, st.I ⊂ (f₁ x).1 then
            if ∀ y : Hc, ¬ (st.I ⊂ (f₂ y).1) then
              (∏ x : H₀, vertexWeight k d (f₁ x)) * ∏ y : Hc, vertexWeight k d (f₂ y)
            else 0 else 0) =
          ∑ f₁ ∈ Finset.univ.filter (fun f₁ : H₀ → VertexOutcome k ↦ ∀ x : H₀, st.I ⊂ (f₁ x).1),
            (∏ x : H₀, vertexWeight k d (f₁ x)) * ∑ f₂ : Hc → VertexOutcome k,
              if ∀ y : Hc, ¬ (st.I ⊂ (f₂ y).1) then ∏ y : Hc, vertexWeight k d (f₂ y) else 0 := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun f₁ _ ↦ ?_
        split_ifs with hf₁
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        · simp
      rw [hpull₁]; simp_rw [hsum2, ← Finset.sum_mul]
    have hinner_le : ∀ f₁ : H₀ → VertexOutcome k, P₁ f₁ →
        (∑ f₂ ∈ Finset.univ.filter (P₂ f₁), ∏ y : Hc, vertexWeight k d (f₂ y)) ≤
          ((1 - cHat / Real.sqrt d) ^ Hc.card) * Real.exp (-cI * rhoI * Real.sqrt d / 16) := by
      intro f₁ ⟨_, hdom, hfail⟩
      let W_sub : Finset Hc := Finset.univ.filter (fun y : Hc ↦ y.1 ∈ W_of f₁)
      have hW_card_eq : W_sub.card = (W_of f₁).card := by
        have himg : W_sub.image Subtype.val = W_of f₁ := by
          ext u; simp only [W_sub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Subtype.exists]
          exact ⟨fun ⟨_, _, hw, heq⟩ ↦ heq ▸ hw, fun hw ↦
            ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u,
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2⟩, hw, rfl⟩⟩
        rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
      have hW_ge : (N.card : ℝ) / 2 ≤ (W_sub.card : ℝ) := by
        rw [hW_card_eq]
        let F₁ := failSurrSet G (fun v ↦ (extendF₁ f₁ v).1) (fun v ↦ (extendF₁ f₁ v).2) st
        have hN_cover : N ⊆ (H₀ ∩ N) ∪ (F₁ ∪ W_of f₁) := fun u huN ↦ by
          by_cases huH : u ∈ H₀
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huH, huN⟩)
          · by_cases huF : u ∈ F₁
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ huF)
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨huN, huH⟩, huF⟩))
        have hcard_le : N.card ≤ (H₀ ∩ N).card + F₁.card + (W_of f₁).card := by
          have h1 := (Finset.card_le_card hN_cover).trans (Finset.card_union_le _ _)
          have h2 := Finset.card_union_le F₁ (W_of f₁); omega
        have hcard_real : (N.card : ℝ) ≤ ((H₀ ∩ N).card : ℝ) + (F₁.card : ℝ) +
            ((W_of f₁).card : ℝ) := by exact_mod_cast hcard_le
        have hdom_q : 2 * cHat * (N.card : ℝ) / Real.sqrt d ≤ (N.card : ℝ) / 4 := by
          have : 2 * (cHat / Real.sqrt d) * (N.card : ℝ) ≤ 2 * (1 / 8) * (N.card : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
          linarith [show 2 * cHat * (N.card : ℝ) / Real.sqrt d =
            2 * (cHat / Real.sqrt d) * (N.card : ℝ) by ring]
        linarith
      let embNon : (Hc → NonUpper) ↪ (Hc → VertexOutcome k) :=
        ⟨fun g y ↦ (g y).1, fun g₁ g₂ h ↦ funext fun y ↦ Subtype.ext (congr_fun h y)⟩
      have himg_P₂ : Finset.univ.filter (P₂ f₁) =
          (Finset.univ.filter (fun g : Hc → NonUpper ↦
            ((W_sub.filter (fun y ↦ Q_cand (g y))).card : ℝ) <
              cI * rhoI * (N.card : ℝ) / (4 * Real.sqrt d))).map embNon := by
        ext f₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, P₂, W_sub,
          Q_cand]
        refine ⟨fun ⟨hy, hlt⟩ ↦ ⟨fun y ↦ ⟨f₂ y, hy y⟩, by simpa [Finset.filter_filter] using hlt,
          rfl⟩, ?_⟩
        rintro ⟨g, hlt, rfl⟩; refine ⟨fun y ↦ (g y).2, ?_⟩
        change (((Finset.univ.filter (fun y : Hc ↦ y.1 ∈ W_of f₁ ∧
            (g y).1.1 = st.I ∧ ∀ i : st.I, ((g y).1.2 i.1).1 ⊆ (st.halfSets i).1)).card : ℝ) < _)
        simpa [Finset.filter_filter] using hlt
      rw [himg_P₂, Finset.sum_map]
      have hfactor_g : ∀ g : Hc → NonUpper, (∏ y : Hc, vertexWeight k d (embNon g y)) =
          ((1 - cHat / Real.sqrt d) ^ Hc.card) * ∏ y : Hc, w_non (g y) := fun g ↦ by
        simp_rw [show ∀ y : Hc, embNon g y = (g y).1 from fun _ ↦ rfl,
          show ∀ y : Hc, vertexWeight k d (g y).1 = (1 - cHat / Real.sqrt d) * w_non (g y) from
            fun _ ↦ (mul_div_cancel₀ _ hden_pos.ne').symm]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      simp_rw [hfactor_g, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hden_pos.le _)
      rw [prod_weight_card_filter_eq_binomial_real w_non hw_non_sum W_sub Q_cand p_cond hQ_sum
        (fun m : ℕ ↦ (m : ℝ) < cI * rhoI * (N.card : ℝ) / (4 * Real.sqrt d))]
      have hmean_ge : cI * rhoI * (N.card : ℝ) / (2 * Real.sqrt d) ≤
          (W_sub.card : ℝ) * (p_cond : ℝ) :=
        calc cI * rhoI * (N.card : ℝ) / (2 * Real.sqrt d)
            = ((N.card : ℝ) / 2) * (cI * rhoI / Real.sqrt d) := by ring
          _ ≤ (W_sub.card : ℝ) * condVal := mul_le_mul hW_ge hcond_ge hcr_nn (Nat.cast_nonneg _)
          _ = (W_sub.card : ℝ) * (p_cond : ℝ) := rfl
      have hmean_d : cI * rhoI * Real.sqrt d / 2 ≤
          cI * rhoI * (N.card : ℝ) / (2 * Real.sqrt d) := by
        have hd_real : (d : ℝ) ≤ (N.card : ℝ) := by exact_mod_cast hd_nbr
        have hcI_rho_nn : 0 ≤ cI * rhoI :=
          mul_nonneg (layerConst_nonneg hk st.I) (rhoSetParam_pos hk st.I).le
        rw [le_div_iff₀ (by positivity)]
        calc (cI * rhoI * Real.sqrt d / 2) * (2 * Real.sqrt d)
            = cI * rhoI * (Real.sqrt d * Real.sqrt d) := by ring
          _ = cI * rhoI * (d : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]
          _ ≤ cI * rhoI * (N.card : ℝ) := mul_le_mul_of_nonneg_left hd_real hcI_rho_nn
      calc Bin(W_sub.card, p_cond).real
            {m : ℕ | (m : ℝ) < cI * rhoI * (N.card : ℝ) / (4 * Real.sqrt d)}
          ≤ Bin(W_sub.card, p_cond).real
              {m : ℕ | (m : ℝ) < (W_sub.card : ℝ) * (p_cond : ℝ) / 2} :=
            MeasureTheory.measureReal_mono fun m hm ↦ by
              simp only [Set.mem_ofPred_eq] at hm ⊢
              linarith [show cI * rhoI * (N.card : ℝ) / (4 * Real.sqrt d) =
                (cI * rhoI * (N.card : ℝ) / (2 * Real.sqrt d)) / 2 by ring]
        _ ≤ Real.exp (-((W_sub.card : ℝ) * (p_cond : ℝ)) / 8) :=
            binomial_real_lt_half_mul_le_exp W_sub.card p_cond
        _ ≤ Real.exp (-cI * rhoI * Real.sqrt d / 16) := Real.exp_le_exp.mpr (by linarith)
    rw [hlhs_prod, hrhs_prod]
    calc (∑ f₁ ∈ Finset.univ.filter P₁, (∏ x : H₀, vertexWeight k d (f₁ x)) *
            ∑ f₂ ∈ Finset.univ.filter (P₂ f₁), ∏ y : Hc, vertexWeight k d (f₂ y))
        ≤ ∑ f₁ ∈ Finset.univ.filter P₁, (∏ x : H₀, vertexWeight k d (f₁ x)) *
            (((1 - cHat / Real.sqrt d) ^ Hc.card) * Real.exp (-cI * rhoI * Real.sqrt d / 16)) :=
          Finset.sum_le_sum fun f₁ hf₁ ↦ mul_le_mul_of_nonneg_left
            (hinner_le f₁ (Finset.mem_filter.mp hf₁).2)
            (Finset.prod_nonneg fun x _ ↦ vertexWeight_nonneg hk hd1 (f₁ x))
      _ = (∑ f₁ ∈ Finset.univ.filter P₁, ∏ x : H₀, vertexWeight k d (f₁ x)) *
            (((1 - cHat / Real.sqrt d) ^ Hc.card) * Real.exp (-cI * rhoI * Real.sqrt d / 16)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ f₁ ∈ Finset.univ.filter (fun f₁ : H₀ → VertexOutcome k ↦ ∀ x : H₀, st.I ⊂ (f₁ x).1),
            ∏ x : H₀, vertexWeight k d (f₁ x)) *
            (((1 - cHat / Real.sqrt d) ^ Hc.card) * Real.exp (-cI * rhoI * Real.sqrt d / 16)) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg
              (fun f₁ hf₁ ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf₁).2.1⟩)
              (fun f₁ _ _ ↦ Finset.prod_nonneg fun x _ ↦ vertexWeight_nonneg hk hd1 (f₁ x)))
            (mul_nonneg (pow_nonneg hden_pos.le _) (Real.exp_nonneg _))
      _ = _ := by ring
  have htot_H : (∑ H₀ : Finset V, ∑ f ∈ Finset.univ.filter (fun f : V → VertexOutcome k ↦
      upperLayer (fun v ↦ (f v).1) st.I = H₀), ∏ v : V, vertexWeight k d (f v)) = 1 := by
    have hmaps_all : ∀ f ∈ (Finset.univ : Finset (V → VertexOutcome k)),
        upperLayer (fun v ↦ (f v).1) st.I ∈ (Finset.univ : Finset (Finset V)) :=
      fun _ _ ↦ Finset.mem_univ _
    rw [Finset.sum_fiberwise_of_maps_to hmaps_all
      (fun f : V → VertexOutcome k ↦ ∏ v : V, vertexWeight k d (f v)), ← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ ↦ sum_vertexWeight_eq_one k hd_pos
  calc (∑ H₀ : Finset V, ∑ f ∈ (Finset.univ.filter Bad2).filter
          (fun f ↦ upperLayer (fun v ↦ (f v).1) st.I = H₀), ∏ v : V, vertexWeight k d (f v))
      ≤ ∑ H₀ : Finset V, (∑ f ∈ Finset.univ.filter (fun f : V → VertexOutcome k ↦
            upperLayer (fun v ↦ (f v).1) st.I = H₀), ∏ v : V, vertexWeight k d (f v)) *
          Real.exp (-cI * rhoI * Real.sqrt d / 16) := Finset.sum_le_sum hper_H
    _ = (∑ H₀ : Finset V, ∑ f ∈ Finset.univ.filter (fun f : V → VertexOutcome k ↦
            upperLayer (fun v ↦ (f v).1) st.I = H₀), ∏ v : V, vertexWeight k d (f v)) *
          Real.exp (-cI * rhoI * Real.sqrt d / 16) := (Finset.sum_mul _ _ _).symm
    _ = Real.exp (-cI * rhoI * Real.sqrt d / 16) := by rw [htot_H, one_mul]

end ProbabilityModel

end Papers.arxiv_2608_16740
