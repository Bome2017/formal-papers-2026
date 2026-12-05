module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ottavio Khalifa, "Consistency of Optimal
   Matching-based Clustering for Mixtures of Markov Chains", arXiv:2609.21985 (v1),
   https://arxiv.org/abs/2609.21985. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21985.HierarchicalClustering
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Azuma

/-!
# Mixture Probability Space and Finite-Sample Cluster Concentration Bounds

This module constructs the canonical i.i.d. finite-sequence mixture probability space
`mixtureMeasure` on `(Fin K × Ω)^N`, establishes pairwise conditional independence given component
labels (`prob_pair_given_labels`), and proves Hoeffding's concentration bound for empirical cluster
weights (`prob_labelFreqEvent_compl_le`) as well as finite-sample empty-cluster and small-cluster
tail bounds (`prob_exists_empty_cluster_le`, `prob_exists_card_lt_two_le`).

## Main declarations

- `singleSamplePMF`, `singleSampleMeasure`, `mixtureMeasure`: canonical single-draw and `N`-fold
  product probability space for i.i.d. mixture draws `(Z_i, X_i)_{i=1}^N`.
- `prob_pair_given_labels`: exact conditional product law `\mathbb{P}(Z_i = k, Z_j = k',
  (X_i, X_j) \in E) = w_k w_{k'} (\mu_k \otimes \mu_{k'})(E)` for `i \neq j`.
- `labelFreqEvent`, `prob_labelFreqEvent_compl_le`: empirical mixture weight event
  `\mathcal{W}_N(\delta_0)` and Hoeffding union bound `\mathbb{P}(\mathcal{W}_N(\delta_0)^c) \le
  2 K \exp(-2 N \delta_0^2)` (`\eqref{eq:Wevent}`, `\eqref{eq:Wbound}`).
- `prob_exists_empty_cluster_le`, `prob_exists_card_lt_two_le`: finite-sample union bounds
  `K (1 - w_{\min})^N` and `K ((1 - w_{\min})^N + N (1 - w_{\min})^{N - 1})`.

## Source correspondence

- `main.tex` (Sections 3.1, 3.2, 3.3, and 3.4):
  - `lem:uniform` pairwise conditioning: `prob_pair_given_labels`.
  - `thm:SL` empty-cluster bound: `prob_exists_empty_cluster_le`.
  - Equations `\eqref{eq:Wevent}` and `\eqref{eq:Wbound}`: `labelFreqEvent`,
    `prob_labelFreqEvent_compl_le`.
  - `thm:K-selection` small-cluster bound: `prob_exists_card_lt_two_le`.

-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2609_21985

/-! ### 1. Mixture Concentration and Finite-Sample Cluster Bounds -/

section MixtureConcentration

/-- Single-sample mixture probability mass function on `\mathrm{Fin}\,K \times \Omega` with
mixture weights `w` (`ProbabilityTheory.IsProbDist w`) and component laws `compPMF`. -/
noncomputable def singleSamplePMF {K : ℕ} {Ω : Type*} [Fintype Ω]
    (w : Fin K → ℝ) (hw : ProbabilityTheory.IsProbDist w)
    (compPMF : Fin K → PMF Ω) : PMF (Fin K × Ω) :=
  PMF.ofFintype (fun p : Fin K × Ω ↦ ENNReal.ofReal (w p.1) * compPMF p.1 p.2) (by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ k : Fin K, ∑ x : Ω, ENNReal.ofReal (w k) * compPMF k x = ENNReal.ofReal (w k) :=
      fun k ↦ by
        rw [← Finset.mul_sum, show ∑ x : Ω, compPMF k x = 1 by simpa using (compPMF k).tsum_coe,
          mul_one]
    simp_rw [h1]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hw.nonneg k), hw.sum_eq_one, ENNReal.ofReal_one])

/-- Single-sample probability measure on `\mathrm{Fin}\,K \times \Omega` induced by
`singleSamplePMF`. -/
noncomputable def singleSampleMeasure {K : ℕ} {Ω : Type*}
    [Fintype Ω] [MeasurableSpace Ω]
    (w : Fin K → ℝ) (hw : ProbabilityTheory.IsProbDist w)
    (compPMF : Fin K → PMF Ω) : MeasureTheory.Measure (Fin K × Ω) :=
  (singleSamplePMF w hw compPMF).toMeasure

/-- Canonical i.i.d. mixture probability measure `\mathbb{P} = \nu^{\otimes N}` on `N`
independent pairs `(Z_i, X_i)_{i=1}^N \in (\mathrm{Fin}\,K \times \Omega)^N`. -/
noncomputable def mixtureMeasure (N : ℕ) {K : ℕ} {Ω : Type*}
    [Fintype Ω] [MeasurableSpace Ω]
    (w : Fin K → ℝ) (hw : ProbabilityTheory.IsProbDist w)
    (compPMF : Fin K → PMF Ω) : MeasureTheory.Measure (Fin N → Fin K × Ω) :=
  MeasureTheory.Measure.pi (fun _ : Fin N ↦ singleSampleMeasure w hw compPMF)

lemma mixtureMeasure_def (N : ℕ) {K : ℕ} {Ω : Type*}
    [Fintype Ω] [MeasurableSpace Ω]
    (w : Fin K → ℝ) (hw : ProbabilityTheory.IsProbDist w)
    (compPMF : Fin K → PMF Ω) : mixtureMeasure N w hw compPMF =
      MeasureTheory.Measure.pi (fun _ : Fin N ↦ singleSampleMeasure w hw compPMF) := rfl

lemma singleSamplePMF_apply {K : ℕ} {Ω : Type*} [Fintype Ω]
    (w : Fin K → ℝ) (hw : ProbabilityTheory.IsProbDist w)
    (compPMF : Fin K → PMF Ω) (k : Fin K) (x : Ω) :
    singleSamplePMF w hw compPMF (k, x) = ENNReal.ofReal (w k) * compPMF k x := by
  simp [singleSamplePMF]

lemma singleSampleMeasure_singleton {K : ℕ} {Ω : Type*}
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (w : Fin K → ℝ) (hw : ProbabilityTheory.IsProbDist w)
    (compPMF : Fin K → PMF Ω) (k : Fin K) (x : Ω) :
    singleSampleMeasure w hw compPMF {(k, x)} = ENNReal.ofReal (w k) * compPMF k x := by
  rw [singleSampleMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    singleSamplePMF_apply]

lemma singleSampleMeasure_fst_eq {K : ℕ} {Ω : Type*}
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (w : Fin K → ℝ) (hw : ProbabilityTheory.IsProbDist w)
    (compPMF : Fin K → PMF Ω) (k : Fin K) :
    singleSampleMeasure w hw compPMF {s : Fin K × Ω | s.1 = k} = ENNReal.ofReal (w k) := by
  rw [singleSampleMeasure, PMF.toMeasure_apply_fintype, Fintype.sum_prod_type,
    Finset.sum_eq_single k _ (by simp)]
  · have hpt : ∀ x : Ω,
        ({s : Fin K × Ω | s.1 = k}.indicator (singleSamplePMF w hw compPMF)) (k, x) =
          ENNReal.ofReal (w k) * compPMF k x := fun x ↦ by
      rw [Set.indicator_of_mem (show (k, x).1 = k from rfl), singleSamplePMF_apply]
    have hsum1 : ∑ x : Ω,
        ({s : Fin K × Ω | s.1 = k}.indicator (singleSamplePMF w hw compPMF)) (k, x) =
        ∑ x : Ω, ENNReal.ofReal (w k) * compPMF k x :=
      Finset.sum_congr rfl fun x _ ↦ hpt x
    have hts : ∑ x : Ω, compPMF k x = 1 := by simpa using (compPMF k).tsum_coe
    rw [hsum1, ← Finset.mul_sum, hts, mul_one]
  · intro k' _ hk'; exact Finset.sum_eq_zero fun x _ ↦ by simp [hk']

lemma singleSampleMeasure_fst_ne {K : ℕ} {Ω : Type*}
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (w : Fin K → ℝ) (hw : ProbabilityTheory.IsProbDist w)
    (compPMF : Fin K → PMF Ω) (k : Fin K) :
    singleSampleMeasure w hw compPMF {s : Fin K × Ω | s.1 ≠ k} = ENNReal.ofReal (1 - w k) := by
  have : MeasureTheory.IsProbabilityMeasure (singleSampleMeasure w hw compPMF) :=
    PMF.toMeasure.isProbabilityMeasure _
  have hpre : {s : Fin K × Ω | s.1 = k} = Prod.fst ⁻¹' ({k} : Set (Fin K)) := by ext; simp
  have hmeas : MeasurableSet {s : Fin K × Ω | s.1 = k} :=
    hpre ▸ measurable_fst (measurableSet_singleton k)
  rw [show {s : Fin K × Ω | s.1 ≠ k} = ({s : Fin K × Ω | s.1 = k})ᶜ from rfl,
    MeasureTheory.prob_compl_eq_one_sub hmeas, singleSampleMeasure_fst_eq,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (hw.nonneg k)]

private lemma pi_map_eval {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, MeasureTheory.Measure (α i))
    [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)] (i : ι) :
    (MeasureTheory.Measure.pi μ).map (Function.eval i) = μ i := by
  have hmp : MeasureTheory.MeasurePreserving (Function.eval i) (MeasureTheory.Measure.pi μ) (μ i) :=
    MeasureTheory.measurePreserving_eval μ i
  exact hmp.map_eq

/-- **Pairwise conditional product law**: for distinct indices `i \neq j`, labels `k, k'`, and
any event `E \subseteq \Omega \times \Omega`,
`\mathbb{P}(Z_i = k, Z_j = k', (X_i, X_j) \in E) = w_k w_{k'} (\mu_k \otimes \mu_{k'})(E)`. -/
theorem prob_pair_given_labels {N K : ℕ} {Ω : Type*}
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (w : Fin K → ℝ) (hw : ProbabilityTheory.IsProbDist w)
    (compPMF : Fin K → PMF Ω) {i j : Fin N} (hij : i ≠ j) (k k' : Fin K)
    (E : Set (Ω × Ω)) :
    mixtureMeasure N w hw compPMF
        {ω | (ω i).1 = k ∧ (ω j).1 = k' ∧ ((ω i).2, (ω j).2) ∈ E} =
      ENNReal.ofReal (w k * w k') *
        ((compPMF k).toMeasure.prod (compPMF k').toMeasure) E := by
  have : MeasureTheory.IsProbabilityMeasure (singleSampleMeasure w hw compPMF) :=
    PMF.toMeasure.isProbabilityMeasure _
  have : MeasureTheory.IsProbabilityMeasure (compPMF k).toMeasure :=
    PMF.toMeasure.isProbabilityMeasure _
  have : MeasureTheory.IsProbabilityMeasure (compPMF k').toMeasure :=
    PMF.toMeasure.isProbabilityMeasure _
  let B : Ω → Ω → Fin N → Set (Fin K × Ω) := fun x y m ↦ if m = i then {(k, x)} else {(k', y)}
  have hBi : ∀ x y : Ω, B x y i = {(k, x)} := fun x y ↦ by simp [B]
  have hBj : ∀ x y : Ω, B x y j = {(k', y)} := fun x y ↦ by simp [B, hij.symm]
  have hbox : ∀ x y : Ω,
      {ω : Fin N → Fin K × Ω | (ω i).1 = k ∧ (ω j).1 = k' ∧ (ω i).2 = x ∧ (ω j).2 = y} =
        (({i, j} : Finset (Fin N)) : Set (Fin N)).pi (B x y) := by
    intro x y; ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨h1, h2, h3, h4⟩ m (rfl | rfl)
      · rw [hBi, Set.mem_singleton_iff]; exact Prod.ext h1 h3
      · rw [hBj, Set.mem_singleton_iff]; exact Prod.ext h2 h4
    · have hi := h i (Or.inl rfl); have hj := h j (Or.inr rfl)
      rw [hBi, Set.mem_singleton_iff] at hi
      rw [hBj, Set.mem_singleton_iff] at hj
      exact ⟨congrArg Prod.fst hi, congrArg Prod.fst hj, congrArg Prod.snd hi, congrArg Prod.snd hj⟩
  have hpt : ∀ x y : Ω,
      mixtureMeasure N w hw compPMF
          ((({i, j} : Finset (Fin N)) : Set (Fin N)).pi (B x y)) =
        ENNReal.ofReal (w k * w k') *
          ((compPMF k).toMeasure.prod (compPMF k').toMeasure) {(x, y)} := by
    intro x y
    rw [mixtureMeasure_def]
    have hpi : MeasureTheory.Measure.pi (fun _ : Fin N ↦ singleSampleMeasure w hw compPMF)
        ((({i, j} : Finset (Fin N)) : Set (Fin N)).pi (B x y)) =
        ∏ m ∈ ({i, j} : Finset (Fin N)), singleSampleMeasure w hw compPMF (B x y m) :=
      MeasureTheory.Measure.pi_pi_finset
        (fun _ : Fin N ↦ singleSampleMeasure w hw compPMF) (B x y) {i, j}
    rw [hpi, Finset.prod_pair hij, hBi, hBj, singleSampleMeasure_singleton,
      singleSampleMeasure_singleton, ← Set.singleton_prod_singleton,
      MeasureTheory.Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y),
      ENNReal.ofReal_mul (hw.nonneg k)]
    ring
  let S := (Set.toFinite E).toFinset
  have hE_eq : E = ⋃ p ∈ S, ({p} : Set (Ω × Ω)) := by ext p; simp [S]
  have hLHS_eq : {ω : Fin N → Fin K × Ω | (ω i).1 = k ∧ (ω j).1 = k' ∧ ((ω i).2, (ω j).2) ∈ E} =
      ⋃ p ∈ S, (({i, j} : Finset (Fin N)) : Set (Fin N)).pi (B p.1 p.2) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.Finite.mem_toFinset, ← hbox, S]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨((ω i).2, (ω j).2), h3, h1, h2, rfl, rfl⟩, ?_⟩
    rintro ⟨p, hp, h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_⟩
    rw [h3, h4]; exact hp
  have hdisj₁ : Set.PairwiseDisjoint (S : Set (Ω × Ω))
      (fun p ↦ (({i, j} : Finset (Fin N)) : Set (Fin N)).pi (B p.1 p.2)) := by
    intro p₁ _ p₂ _ hp12; rw [Function.onFun, Set.disjoint_left]; intro ω hω₁ hω₂
    rw [← hbox] at hω₁ hω₂
    exact hp12 (Prod.ext (hω₁.2.2.1.symm.trans hω₂.2.2.1) (hω₁.2.2.2.symm.trans hω₂.2.2.2))
  have hmeas₁ : ∀ p ∈ S, MeasurableSet
      ((({i, j} : Finset (Fin N)) : Set (Fin N)).pi (B p.1 p.2)) := fun p _ ↦
    MeasurableSet.pi (Finset.countable_toSet _) fun m _ ↦ by
      dsimp [B]; split_ifs <;> exact measurableSet_singleton _
  rw [hLHS_eq, MeasureTheory.measure_biUnion_finset hdisj₁ hmeas₁]
  conv_rhs => rw [hE_eq, MeasureTheory.measure_biUnion_finset
    (fun p₁ _ p₂ _ hp12 ↦ Set.disjoint_singleton.mpr hp12)
    (fun p _ ↦ measurableSet_singleton p), Finset.mul_sum]
  exact Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ hpt x y

/-- Empirical label-frequency event `\mathcal{W}_N(\delta_0) =
\bigl\{\forall \ell \in \mathrm{Fin}\,K : |\hat{w}_\ell - w_\ell| \le \delta_0\bigr\}`. -/
def labelFreqEvent {N K : ℕ} (Z : Fin N → Fin K) (w : Fin K → ℝ) (δ₀ : ℝ) : Prop :=
  ∀ ℓ : Fin K, |(clusterClass Z ℓ).card / (N : ℝ) - w ℓ| ≤ δ₀

/-- **Hoeffding bound for empirical mixture weights**: for `N \ge 1` and `\delta_0 \ge 0`,
`\mathbb{P}\bigl(\mathcal{W}_N(\delta_0)^c\bigr) \le 2 K \exp(-2 N \delta_0^2)`. -/
theorem prob_labelFreqEvent_compl_le {N K : ℕ} {Ω : Type*}
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (w : Fin K → ℝ) (hw : ProbabilityTheory.IsProbDist w)
    (compPMF : Fin K → PMF Ω) (hN : 1 ≤ N) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) :
    (mixtureMeasure N w hw compPMF).real
        {ω | ¬ labelFreqEvent (fun i ↦ (ω i).1) w δ₀} ≤
      2 * (K : ℝ) * Real.exp (-2 * (N : ℝ) * δ₀ ^ 2) := by
  let μ := mixtureMeasure N w hw compPMF
  have : MeasureTheory.IsProbabilityMeasure (singleSampleMeasure w hw compPMF) :=
    PMF.toMeasure.isProbabilityMeasure _
  have : MeasureTheory.IsProbabilityMeasure μ := MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  have hN_pos : (0 : ℝ) < N := by positivity
  have hcompl : {ω : Fin N → Fin K × Ω | ¬ labelFreqEvent (fun i ↦ (ω i).1) w δ₀} =
      ⋃ ℓ ∈ (Finset.univ : Finset (Fin K)),
        {ω : Fin N → Fin K × Ω |
          δ₀ < |(clusterClass (fun i ↦ (ω i).1) ℓ).card / (N : ℝ) - w ℓ|} := by
    ext ω; simp [labelFreqEvent]
  have hper_label : ∀ ℓ : Fin K,
      μ.real {ω | δ₀ < |(clusterClass (fun i ↦ (ω i).1) ℓ).card / (N : ℝ) - w ℓ|} ≤
        2 * Real.exp (-2 * (N : ℝ) * δ₀ ^ 2) := by
    intro ℓ
    let g : Fin K × Ω → ℝ := fun s ↦ (if s.1 = ℓ then (1 : ℝ) else 0) - w ℓ
    let Y : Fin N → (Fin N → Fin K × Ω) → ℝ := fun i ω ↦ g (ω i)
    have hg_meas : Measurable g :=
      (Measurable.ite (measurable_fst (measurableSet_singleton ℓ))
        measurable_const measurable_const).sub measurable_const
    have hY_indep : ProbabilityTheory.iIndepFun Y μ :=
      (ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).comp
        (fun _ ↦ g) (fun _ ↦ hg_meas)
    have hY_int : ∀ i : Fin N, ∫ ω, Y i ω ∂μ = 0 := by
      intro i; change ∫ ω, g (ω i) ∂μ = 0
      rw [← MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
        hg_meas.aestronglyMeasurable]
      have hmap := pi_map_eval (fun _ : Fin N ↦ singleSampleMeasure w hw compPMF) i
      change ∫ s, g s ∂((MeasureTheory.Measure.pi
        (fun _ : Fin N ↦ singleSampleMeasure w hw compPMF)).map (Function.eval i)) = 0
      rw [hmap, MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
      simp only [MeasureTheory.Measure.real_def, smul_eq_mul, Fintype.sum_prod_type,
        singleSampleMeasure_singleton, g]
      have hinner : ∀ k : Fin K,
          (∑ x : Ω, (ENNReal.ofReal (w k) * compPMF k x).toReal *
            ((if k = ℓ then (1 : ℝ) else 0) - w ℓ)) =
            w k * ((if k = ℓ then (1 : ℝ) else 0) - w ℓ) := fun k ↦ by
        have hsum_pmf : ∑ x : Ω, compPMF k x = 1 :=
          (tsum_eq_sum (s := Finset.univ) (f := compPMF k)
            fun x hx ↦ absurd (Finset.mem_univ x) hx).symm.trans (compPMF k).tsum_coe
        simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw.nonneg k), mul_assoc,
          ← Finset.mul_sum, ← Finset.sum_mul,
          ← ENNReal.toReal_sum (fun x _ ↦ (compPMF k).apply_ne_top x),
          hsum_pmf, ENNReal.toReal_one, one_mul]
      simp_rw [hinner, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.sum_eq_one, one_mul]
      simp
    have hY_subG : ∀ i : Fin N,
        ProbabilityTheory.HasSubgaussianMGF (Y i) ((1 / 2 : ℝ≥0) ^ 2) μ := by
      intro i
      have hae : ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (-w ℓ) (1 - w ℓ) :=
        MeasureTheory.ae_of_all _ fun ω ↦ by
          dsimp [Y, g]; split_ifs <;> constructor <;> linarith
      have hmeas_eval : Measurable (fun ω : Fin N → Fin K × Ω ↦ Y i ω) :=
        hg_meas.comp (measurable_pi_apply i)
      have h := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        hmeas_eval.aemeasurable hae (hY_int i)
      have hc : (‖(1 - w ℓ) - (-w ℓ)‖₊ / 2 : ℝ≥0) ^ 2 = (1 / 2 : ℝ≥0) ^ 2 := by
        congr 2; ext; simp
      rwa [hc] at h
    have hexp : -((N : ℝ) * δ₀) ^ 2 /
        (2 * ↑(∑ _i ∈ (Finset.univ : Finset (Fin N)), (1 / 2 : ℝ≥0) ^ 2)) =
        -2 * (N : ℝ) * δ₀ ^ 2 := by
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat]
      field_simp
    have hpos_tail := (ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun hY_indep
      (c := fun _ ↦ (1 / 2 : ℝ≥0) ^ 2) (s := Finset.univ) (fun i _ ↦ hY_subG i)).measure_ge_le
      (mul_nonneg (Nat.cast_nonneg N) hδ₀)
    have hneg_tail := (ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun
      (hY_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg))
      (c := fun _ ↦ (1 / 2 : ℝ≥0) ^ 2) (s := Finset.univ)
      (fun i _ ↦ (hY_subG i).neg)).measure_ge_le (mul_nonneg (Nat.cast_nonneg N) hδ₀)
    rw [hexp] at hpos_tail hneg_tail
    have hsub : {ω : Fin N → Fin K × Ω |
        δ₀ < |(clusterClass (fun i ↦ (ω i).1) ℓ).card / (N : ℝ) - w ℓ|} ⊆
        {ω | (N : ℝ) * δ₀ ≤ ∑ i : Fin N, Y i ω} ∪
          {ω | (N : ℝ) * δ₀ ≤ ∑ i : Fin N, -Y i ω} := by
      intro ω hω; rw [Set.mem_ofPred_eq, ← mul_lt_mul_iff_right₀ hN_pos] at hω
      have hcard_eq : ((clusterClass (fun i ↦ (ω i).1) ℓ).card : ℝ) =
          ∑ i : Fin N, if (ω i).1 = ℓ then (1 : ℝ) else 0 := by
        rw [clusterClass_def, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
      have hsum_Y : (∑ i : Fin N, Y i ω) =
          (N : ℝ) * ((clusterClass (fun i ↦ (ω i).1) ℓ).card / (N : ℝ) - w ℓ) := by
        have hsum_sub : (∑ i : Fin N, Y i ω) =
            (∑ i : Fin N, if (ω i).1 = ℓ then (1 : ℝ) else 0) - (N : ℝ) * w ℓ := by
          simp only [Y, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        rw [hsum_sub, ← hcard_eq]
        have hN0 : (N : ℝ) ≠ 0 := by positivity
        field_simp
      have hω' : |(N : ℝ)| * δ₀ <
          |(N : ℝ) * ((clusterClass (fun i ↦ (ω i).1) ℓ).card / (N : ℝ) - w ℓ)| := by
        rw [abs_mul, abs_of_pos hN_pos]; exact hω
      rw [← hsum_Y, abs_of_pos hN_pos] at hω'
      rcases le_or_gt 0 (∑ i : Fin N, Y i ω) with hge | hlt
      · exact Or.inl (by rw [abs_of_nonneg hge] at hω'; exact hω'.le)
      · exact Or.inr (by rw [abs_of_neg hlt] at hω'; simpa [Finset.sum_neg_distrib] using hω'.le)
    refine (MeasureTheory.measureReal_mono hsub).trans
      ((MeasureTheory.measureReal_union_le _ _).trans ?_)
    have hneg_eq : {ω | (N : ℝ) * δ₀ ≤ ∑ i : Fin N, -Y i ω} =
        {ω | (N : ℝ) * δ₀ ≤ ∑ i : Fin N, (fun j ω' ↦ -Y j ω') i ω} := rfl
    have hneg_tail' : μ.real {ω | (N : ℝ) * δ₀ ≤ ∑ i : Fin N, (fun j ω' ↦ -Y j ω') i ω} ≤
        Real.exp (-2 * (N : ℝ) * δ₀ ^ 2) := by
      simpa [Function.comp_def] using hneg_tail
    rw [hneg_eq]; linarith
  rw [hcompl]
  refine (MeasureTheory.measureReal_biUnion_finset_le _ _).trans ?_
  calc ∑ ℓ ∈ (Finset.univ : Finset (Fin K)),
        μ.real {ω | δ₀ < |(clusterClass (fun i ↦ (ω i).1) ℓ).card / (N : ℝ) - w ℓ|}
    _ ≤ ∑ _ℓ ∈ (Finset.univ : Finset (Fin K)), 2 * Real.exp (-2 * (N : ℝ) * δ₀ ^ 2) :=
        Finset.sum_le_sum fun ℓ _ ↦ hper_label ℓ
    _ = 2 * (K : ℝ) * Real.exp (-2 * (N : ℝ) * δ₀ ^ 2) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/-- **Empty-cluster probability bound**: when `\min_k w_k \ge w_{\min}`,
`\mathbb{P}(\exists k : G_k = \emptyset) \le K (1 - w_{\min})^N`. -/
theorem prob_exists_empty_cluster_le {N K : ℕ} {Ω : Type*}
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (w : Fin K → ℝ) (hw : ProbabilityTheory.IsProbDist w)
    (compPMF : Fin K → PMF Ω) {wMin : ℝ} (hwMin : ∀ k : Fin K, wMin ≤ w k) :
    (mixtureMeasure N w hw compPMF).real
        {ω | ∃ k : Fin K, clusterClass (fun i ↦ (ω i).1) k = ∅} ≤
      (K : ℝ) * (1 - wMin) ^ N := by
  let μ := mixtureMeasure N w hw compPMF
  have : MeasureTheory.IsProbabilityMeasure (singleSampleMeasure w hw compPMF) :=
    PMF.toMeasure.isProbabilityMeasure _
  have : MeasureTheory.IsProbabilityMeasure μ := MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  have heq : {ω : Fin N → Fin K × Ω | ∃ k : Fin K, clusterClass (fun i ↦ (ω i).1) k = ∅} =
      ⋃ k ∈ (Finset.univ : Finset (Fin K)),
        Set.univ.pi (fun _ : Fin N ↦ {s : Fin K × Ω | s.1 ≠ k}) := by
    ext ω; simp [clusterClass_def, Finset.eq_empty_iff_forall_notMem]
  rw [heq]
  refine (MeasureTheory.measureReal_biUnion_finset_le _ _).trans ?_
  have hterm : ∀ k : Fin K,
      μ.real (Set.univ.pi (fun _ : Fin N ↦ {s : Fin K × Ω | s.1 ≠ k})) ≤ (1 - wMin) ^ N := by
    intro k
    have hpi : μ (Set.univ.pi (fun _ : Fin N ↦ {s : Fin K × Ω | s.1 ≠ k})) =
        ∏ _i : Fin N, singleSampleMeasure w hw compPMF {s : Fin K × Ω | s.1 ≠ k} :=
      MeasureTheory.Measure.pi_pi (fun _ : Fin N ↦ singleSampleMeasure w hw compPMF)
        (fun _ : Fin N ↦ {s : Fin K × Ω | s.1 ≠ k})
    rw [MeasureTheory.measureReal_def, hpi]
    simp only [singleSampleMeasure_fst_ne, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr (hw.le_one k)),
      ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr (hw.le_one k)) N)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (hw.le_one k)) (by linarith [hwMin k]) N
  calc ∑ k ∈ (Finset.univ : Finset (Fin K)),
        μ.real (Set.univ.pi (fun _ : Fin N ↦ {s : Fin K × Ω | s.1 ≠ k}))
    _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin K)), (1 - wMin) ^ N :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (K : ℝ) * (1 - wMin) ^ N := by simp

/-- **Small-cluster probability bound**: when `\min_k w_k \ge w_{\min}`,
`\mathbb{P}(\exists k : |G_k| < 2) \le K \bigl((1 - w_{\min})^N + N (1 - w_{\min})^{N - 1}\bigr)`.
-/
theorem prob_exists_card_lt_two_le {N K : ℕ} {Ω : Type*}
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (w : Fin K → ℝ) (hw : ProbabilityTheory.IsProbDist w)
    (compPMF : Fin K → PMF Ω) {wMin : ℝ} (hwMin : ∀ k : Fin K, wMin ≤ w k) :
    (mixtureMeasure N w hw compPMF).real
        {ω | ∃ k : Fin K, (clusterClass (fun i ↦ (ω i).1) k).card < 2} ≤
      (K : ℝ) * ((1 - wMin) ^ N + (N : ℝ) * (1 - wMin) ^ (N - 1)) := by
  let μ := mixtureMeasure N w hw compPMF
  have : MeasureTheory.IsProbabilityMeasure (singleSampleMeasure w hw compPMF) :=
    PMF.toMeasure.isProbabilityMeasure _
  have : MeasureTheory.IsProbabilityMeasure μ := MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  have heq : {ω : Fin N → Fin K × Ω | ∃ k : Fin K, (clusterClass (fun i ↦ (ω i).1) k).card < 2} =
      ⋃ k ∈ (Finset.univ : Finset (Fin K)),
        {ω : Fin N → Fin K × Ω | (clusterClass (fun i ↦ (ω i).1) k).card < 2} := by
    ext ω; simp
  have hper_k : ∀ k : Fin K,
      μ.real {ω : Fin N → Fin K × Ω | (clusterClass (fun i ↦ (ω i).1) k).card < 2} ≤
        (1 - wMin) ^ N + (N : ℝ) * (1 - wMin) ^ (N - 1) := by
    intro k
    let E0 : Set (Fin N → Fin K × Ω) := Set.univ.pi (fun _ : Fin N ↦ {s | s.1 ≠ k})
    let E1 : Fin N → Set (Fin N → Fin K × Ω) :=
      fun i₀ ↦ Set.univ.pi (fun i ↦ if i = i₀ then {s | s.1 = k} else {s | s.1 ≠ k})
    have hsub : {ω : Fin N → Fin K × Ω | (clusterClass (fun i ↦ (ω i).1) k).card < 2} ⊆
        E0 ∪ ⋃ i₀ ∈ (Finset.univ : Finset (Fin N)), E1 i₀ := by
      intro ω hω
      have hcard_lt : (clusterClass (fun i ↦ (ω i).1) k).card < 2 := hω
      have hlt2 : (clusterClass (fun i ↦ (ω i).1) k).card = 0 ∨
          (clusterClass (fun i ↦ (ω i).1) k).card = 1 := by omega
      rcases hlt2 with h0 | h1
      · refine Or.inl (fun i _ ↦ ?_)
        change (ω i).1 ≠ k
        have hemp : clusterClass (fun i ↦ (ω i).1) k = ∅ := Finset.card_eq_zero.mp h0
        intro hi
        have hmem : i ∈ clusterClass (fun i ↦ (ω i).1) k := (mem_clusterClass _ k i).mpr hi
        rw [hemp] at hmem; exact Finset.notMem_empty i hmem
      · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
        refine Or.inr (Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_univ i₀, fun i _ ↦ ?_⟩)
        dsimp only [E1]
        by_cases hii : i = i₀
        · simp only [hii, ↓reduceIte]
          subst hii; exact (mem_clusterClass _ k i).mp (hi₀ ▸ Finset.mem_singleton_self i)
        · simp only [hii, ↓reduceIte]
          intro hi; have hmem : i ∈ ({i₀} : Finset (Fin N)) := hi₀ ▸ (mem_clusterClass _ k i).mpr hi
          exact hii (Finset.mem_singleton.mp hmem)
    have hE0 : μ.real E0 ≤ (1 - wMin) ^ N := by
      have hpi : μ E0 =
          ∏ _i : Fin N, singleSampleMeasure w hw compPMF {s : Fin K × Ω | s.1 ≠ k} :=
        MeasureTheory.Measure.pi_pi (fun _ : Fin N ↦ singleSampleMeasure w hw compPMF)
          (fun _ : Fin N ↦ {s : Fin K × Ω | s.1 ≠ k})
      rw [MeasureTheory.measureReal_def, hpi]
      simp only [singleSampleMeasure_fst_ne, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (sub_nonneg.mpr (hw.le_one k)),
        ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr (hw.le_one k)) N)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (hw.le_one k)) (by linarith [hwMin k]) N
    have hE1 : ∀ i₀ : Fin N, μ.real (E1 i₀) ≤ (1 - wMin) ^ (N - 1) := by
      intro i₀
      have hpi : μ (E1 i₀) = ∏ i : Fin N, singleSampleMeasure w hw compPMF
          (if i = i₀ then {s : Fin K × Ω | s.1 = k} else {s : Fin K × Ω | s.1 ≠ k}) :=
        MeasureTheory.Measure.pi_pi (fun _ : Fin N ↦ singleSampleMeasure w hw compPMF)
          (fun i : Fin N ↦ if i = i₀ then {s : Fin K × Ω | s.1 = k} else {s : Fin K × Ω | s.1 ≠ k})
      rw [MeasureTheory.measureReal_def, hpi]
      have hprod : (∏ i : Fin N, singleSampleMeasure w hw compPMF
          (if i = i₀ then {s | s.1 = k} else {s | s.1 ≠ k})) =
          ENNReal.ofReal (w k * (1 - w k) ^ (N - 1)) := by
        have hf : ∀ i : Fin N, singleSampleMeasure w hw compPMF
            (if i = i₀ then {s | s.1 = k} else {s | s.1 ≠ k}) =
            if i = i₀ then ENNReal.ofReal (w k) else ENNReal.ofReal (1 - w k) := fun i ↦ by
          by_cases hii : i = i₀
          · simp only [hii, ↓reduceIte, singleSampleMeasure_fst_eq]
          · simp only [hii, ↓reduceIte, singleSampleMeasure_fst_ne]
        simp_rw [hf]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hrest : ∏ i ∈ Finset.univ.erase i₀,
            (if i = i₀ then ENNReal.ofReal (w k) else ENNReal.ofReal (1 - w k)) =
            ENNReal.ofReal ((1 - w k) ^ (N - 1)) := by
          have hconst : ∀ i ∈ (Finset.univ.erase i₀ : Finset (Fin N)),
              (if i = i₀ then ENNReal.ofReal (w k) else ENNReal.ofReal (1 - w k)) =
                ENNReal.ofReal (1 - w k) := fun i hi ↦ by
            have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
            simp only [hne, ↓reduceIte]
          rw [Finset.prod_congr rfl hconst, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
            Fintype.card_fin, ← ENNReal.ofReal_pow (sub_nonneg.mpr (hw.le_one k))]
        simp only [↓reduceIte, hrest, ← ENNReal.ofReal_mul (hw.nonneg k)]
      rw [hprod, ENNReal.toReal_ofReal
        (mul_nonneg (hw.nonneg k) (pow_nonneg (sub_nonneg.mpr (hw.le_one k)) _))]
      have hpow : (1 - w k) ^ (N - 1) ≤ (1 - wMin) ^ (N - 1) :=
        pow_le_pow_left₀ (sub_nonneg.mpr (hw.le_one k)) (by linarith [hwMin k]) (N - 1)
      nlinarith [hw.le_one k, pow_nonneg (sub_nonneg.mpr (hw.le_one k)) (N - 1)]
    refine (MeasureTheory.measureReal_mono hsub).trans
      ((MeasureTheory.measureReal_union_le _ _).trans (add_le_add hE0 ?_))
    refine (MeasureTheory.measureReal_biUnion_finset_le _ _).trans ?_
    calc ∑ i₀ ∈ (Finset.univ : Finset (Fin N)), μ.real (E1 i₀)
      _ ≤ ∑ _i₀ ∈ (Finset.univ : Finset (Fin N)), (1 - wMin) ^ (N - 1) :=
          Finset.sum_le_sum fun i₀ _ ↦ hE1 i₀
      _ = (N : ℝ) * (1 - wMin) ^ (N - 1) := by simp
  rw [heq]
  refine (MeasureTheory.measureReal_biUnion_finset_le _ _).trans ?_
  calc ∑ k ∈ (Finset.univ : Finset (Fin K)),
        μ.real {ω : Fin N → Fin K × Ω | (clusterClass (fun i ↦ (ω i).1) k).card < 2}
    _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin K)),
        ((1 - wMin) ^ N + (N : ℝ) * (1 - wMin) ^ (N - 1)) :=
        Finset.sum_le_sum fun k _ ↦ hper_k k
    _ = (K : ℝ) * ((1 - wMin) ^ N + (N : ℝ) * (1 - wMin) ^ (N - 1)) := by simp [mul_add]

end MixtureConcentration

end Papers.arxiv_2609_21985
