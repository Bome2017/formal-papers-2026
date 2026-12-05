module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Papamichalis, Regina Ruane, "Which
   Question Is Your Attention Metric Answering? Attention Rows as Compositional Data",
   arXiv:2608.14712 (v1), https://arxiv.org/abs/2608.14712. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Kernel.Basic
public import PaperLib.Statistics.Clustering.SingleLinkage
public import PaperLib.Statistics.Hierarchical.Basic
public import Papers.arxiv_2608_14712.ClassicalMetrics
public import Papers.arxiv_2608_14712.SimplexGeometry
public import Papers.arxiv_2608_14712.SinkDecomposition
public import Papers.arxiv_2608_14712.TripleSimplexMeasure

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Basic.Real.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Stability of Content-Subspace Taxonomies and Instability of Classical Head Taxonomies

Formalizes exact stability of head taxonomies built from conditional-content Aitchison distance
$d_A^\perp$ (deterministic and measurable randomized clustering rules, plus common-randomness
coupling) versus positive-measure instability of $K = 2$ single-linkage and complete-linkage head
taxonomies under cosine dissimilarity, Jensen–Shannon divergence, and Euclidean distance before and
after sink removal, proved under standard Lean axioms.

## Main declarations

* `contentDistMatrix`, `explicitDropDistMatrix`, `contentDistMatrix_eq_explicitDropDistMatrix`,
  `deterministicClustering_content_eq_explicitDrop`, `randomizedClustering_law_eq`,
  `randomizedClustering_event_eq_lintegral`, `randomizedClustering_prob_eq_integral`,
  `commonRandomnessCoupling`, `ae_eq_commonRandomness`: stability of $d_A^\perp$ taxonomies.
* `IsUniqueClosestPair02`, `IsUniqueClosestPair01`, `singleLinkPartition_fin3_pair02`,
  `singleLinkPartition_fin3_pair01`, `completeTree02`, `completeTree01`,
  `cutClusters_completeTree02`, `cutClusters_completeTree01`, `IsClustered02AtK2`,
  `IsClustered01AtK2`: canonical $K = 2$ single-linkage and complete-linkage clustering flip.
* `taxonomyFlipSet`, `isOpen_taxonomyFlipSet`, `isOpen_taxonomyFlipSet_in_affineHull`,
  `taxonomyFlipSet_nonempty`, `pos_hausdorffMeasure_taxonomyFlipSet`,
  `taxonomy_flip_on_taxonomyFlipSet`, `taxonomyWitnessP`, `taxonomyWitnessQ`, `taxonomyWitnessR`,
  `taxonomyWitness_mem_taxonomyFlipSet`: positive-measure flip locus and exact $D = 3$ witness.

## Source correspondence

Formalizes `prop:taxonomy` (`main.tex:222-225`, `appendix.tex:2295-2665`) in `arXiv:2608.14712v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_14712

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Topology NNReal ENNReal

/-! ### Part (i): Stability of `dAc` taxonomies (`prop:taxonomy` (i)) -/

/-- Content-distance matrix $\Delta^{\mathrm{content}}_{ij} := d_A^\perp(h_i, h_j)$ on stored
heads. -/
noncomputable def contentDistMatrix {D : ℕ} (hD : 2 ≤ D) {ι : Type*} (h : ι → OpenSimplex D) :
    Matrix ι ι ℝ := Matrix.of fun i j ↦ dAc hD (h i) (h j)
theorem contentDistMatrix_def {D : ℕ} (hD : 2 ≤ D) {ι : Type*} (h : ι → OpenSimplex D) :
    contentDistMatrix hD h = Matrix.of fun i j ↦ dAc hD (h i) (h j) := by rw [contentDistMatrix]
@[simp] theorem contentDistMatrix_apply {D : ℕ} (hD : 2 ≤ D) {ι : Type*} (h : ι → OpenSimplex D)
    (i j : ι) : contentDistMatrix hD h i j = dAc hD (h i) (h j) := by
  rw [contentDistMatrix_def, Matrix.of_apply]

/-- Explicit sink-drop distance matrix $\Delta^{\mathrm{explicit\text{-}drop}}_{ij} :=
d_A(h_i', h_j')$ after sink removal $h_i' = R_0(h_i)$. -/
noncomputable def explicitDropDistMatrix {D : ℕ} (hD : 2 ≤ D) {ι : Type*} (h : ι → OpenSimplex D) :
    Matrix ι ι ℝ := Matrix.of fun i j ↦ dA (sinkDrop hD (h i)) (sinkDrop hD (h j))
theorem explicitDropDistMatrix_def {D : ℕ} (hD : 2 ≤ D) {ι : Type*} (h : ι → OpenSimplex D) :
    explicitDropDistMatrix hD h = Matrix.of fun i j ↦ dA (sinkDrop hD (h i)) (sinkDrop hD (h j)) :=
  by rw [explicitDropDistMatrix]
@[simp] theorem explicitDropDistMatrix_apply {D : ℕ} (hD : 2 ≤ D) {ι : Type*}
    (h : ι → OpenSimplex D) (i j : ι) :
    explicitDropDistMatrix hD h i j = dA (sinkDrop hD (h i)) (sinkDrop hD (h j)) := by
  rw [explicitDropDistMatrix_def, Matrix.of_apply]

/-- **Matrix identity** (`prop:taxonomy` (i)):
$\Delta^{\mathrm{content}} = \Delta^{\mathrm{explicit\text{-}drop}}$. -/
theorem contentDistMatrix_eq_explicitDropDistMatrix {D : ℕ} (hD : 2 ≤ D) {ι : Type*}
    (h : ι → OpenSimplex D) : contentDistMatrix hD h = explicitDropDistMatrix hD h := by
  ext i j; simp [dAc_def]

/-- **Deterministic clustering rule invariance** (`prop:taxonomy` (i)). -/
theorem deterministicClustering_content_eq_explicitDrop {D : ℕ} (hD : 2 ≤ D) {ι Η Out : Type*}
    (A : Matrix ι ι ℝ → Η → Out) (h : ι → OpenSimplex D) (η : Η) :
    A (contentDistMatrix hD h) η = A (explicitDropDistMatrix hD h) η := by
  rw [contentDistMatrix_eq_explicitDropDistMatrix]

/-- **Randomized clustering output-law identity** (`prop:taxonomy` (i)). -/
theorem randomizedClustering_law_eq {D : ℕ} (hD : 2 ≤ D) {ι Η U Out : Type*}
    [MeasurableSpace (Matrix ι ι ℝ)] [MeasurableSpace Η] [MeasurableSpace U] [MeasurableSpace Out]
    (K : Kernel (Matrix ι ι ℝ × Η) U) (A : Matrix ι ι ℝ → U → Η → Out)
    (h : ι → OpenSimplex D) (η : Η) :
    (K (contentDistMatrix hD h, η)).map (fun u ↦ A (contentDistMatrix hD h) u η) =
      (K (explicitDropDistMatrix hD h, η)).map (fun u ↦ A (explicitDropDistMatrix hD h) u η) := by
  rw [contentDistMatrix_eq_explicitDropDistMatrix]

/-- **Displayed indicator-integral event identity** (`prop:taxonomy` (i),
`appendix.tex:2324-2329`). -/
theorem randomizedClustering_event_eq_lintegral {D : ℕ} (hD : 2 ≤ D) {ι Η U Out : Type*}
    [MeasurableSpace (Matrix ι ι ℝ)] [MeasurableSpace Η] [MeasurableSpace U] [MeasurableSpace Out]
    (K : Kernel (Matrix ι ι ℝ × Η) U) (A : Matrix ι ι ℝ → U → Η → Out)
    (h : ι → OpenSimplex D) (η : Η) (hA : ∀ Δ, Measurable fun u ↦ A Δ u η)
    {B : Set Out} (hB : MeasurableSet B) :
    let μc := (K (contentDistMatrix hD h, η)).map (fun u ↦ A (contentDistMatrix hD h) u η)
    let μd := (K (explicitDropDistMatrix hD h, η)).map
      (fun u ↦ A (explicitDropDistMatrix hD h) u η)
    let rhs := ∫⁻ u, B.indicator (1 : Out → ℝ≥0∞) (A (explicitDropDistMatrix hD h) u η)
      ∂(K (explicitDropDistMatrix hD h, η))
    μc B = rhs ∧ μd B = rhs := by
  have heq := contentDistMatrix_eq_explicitDropDistMatrix hD h
  have hval : ((K (explicitDropDistMatrix hD h, η)).map
      (fun u ↦ A (explicitDropDistMatrix hD h) u η)) B =
      ∫⁻ u, B.indicator (1 : Out → ℝ≥0∞) (A (explicitDropDistMatrix hD h) u η)
        ∂(K (explicitDropDistMatrix hD h, η)) := by
    rw [Measure.map_apply (hA _) hB, ← lintegral_indicator_one (hB.preimage (hA _))]; rfl
  exact ⟨by simpa [heq] using hval, hval⟩

/-- Real-valued probability form of the displayed indicator-integral formula when `K` is a Markov
kernel (`prop:taxonomy` (i)). -/
theorem randomizedClustering_prob_eq_integral {D : ℕ} (hD : 2 ≤ D) {ι Η U Out : Type*}
    [MeasurableSpace (Matrix ι ι ℝ)] [MeasurableSpace Η] [MeasurableSpace U] [MeasurableSpace Out]
    (K : Kernel (Matrix ι ι ℝ × Η) U) [IsMarkovKernel K] (A : Matrix ι ι ℝ → U → Η → Out)
    (h : ι → OpenSimplex D) (η : Η) (hA : ∀ Δ, Measurable fun u ↦ A Δ u η)
    {B : Set Out} (hB : MeasurableSet B) :
    ((K (contentDistMatrix hD h, η)).map (fun u ↦ A (contentDistMatrix hD h) u η)).real B =
        ∫ u, B.indicator (1 : Out → ℝ) (A (explicitDropDistMatrix hD h) u η)
          ∂(K (explicitDropDistMatrix hD h, η)) ∧
      ((K (explicitDropDistMatrix hD h, η)).map
          (fun u ↦ A (explicitDropDistMatrix hD h) u η)).real B =
        ∫ u, B.indicator (1 : Out → ℝ) (A (explicitDropDistMatrix hD h) u η)
          ∂(K (explicitDropDistMatrix hD h, η)) ∧
      IsProbabilityMeasure
        ((K (contentDistMatrix hD h, η)).map (fun u ↦ A (contentDistMatrix hD h) u η)) := by
  have heq := contentDistMatrix_eq_explicitDropDistMatrix hD h
  have hval : ((K (explicitDropDistMatrix hD h, η)).map
      (fun u ↦ A (explicitDropDistMatrix hD h) u η)).real B =
      ∫ u, B.indicator (1 : Out → ℝ) (A (explicitDropDistMatrix hD h) u η)
        ∂(K (explicitDropDistMatrix hD h, η)) := by
    rw [measureReal_def, Measure.map_apply (hA _) hB, ← measureReal_def,
      ← integral_indicator_one (hB.preimage (hA _))]
    rfl
  exact ⟨by rw [heq]; exact hval, hval,
    ⟨by rw [Measure.map_apply (hA _) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩

/-- Diagonal **common-randomness coupling** drawing one shared $U \sim K(\cdot \mid \Delta, \eta)$
for both analyses (`prop:taxonomy` (i)). -/
noncomputable def commonRandomnessCoupling {D : ℕ} (hD : 2 ≤ D) {ι Η U Out : Type*}
    [MeasurableSpace (Matrix ι ι ℝ)] [MeasurableSpace Η] [MeasurableSpace U] [MeasurableSpace Out]
    (K : Kernel (Matrix ι ι ℝ × Η) U) (A : Matrix ι ι ℝ → U → Η → Out)
    (h : ι → OpenSimplex D) (η : Η) : Measure (Out × Out) :=
  (K (contentDistMatrix hD h, η)).map
    fun u ↦ (A (contentDistMatrix hD h) u η, A (explicitDropDistMatrix hD h) u η)

/-- **Common-randomness coupling theorem** (`prop:taxonomy` (i), `appendix.tex:2330-2333`). -/
theorem ae_eq_commonRandomness {D : ℕ} (hD : 2 ≤ D) {ι Η U Out : Type*}
    [MeasurableSpace (Matrix ι ι ℝ)] [MeasurableSpace Η] [MeasurableSpace U] [MeasurableSpace Out]
    (K : Kernel (Matrix ι ι ℝ × Η) U) (A : Matrix ι ι ℝ → U → Η → Out)
    (h : ι → OpenSimplex D) (η : Η) (hA : ∀ Δ, Measurable fun u ↦ A Δ u η) :
    (commonRandomnessCoupling hD K A h η).map Prod.fst =
        (K (contentDistMatrix hD h, η)).map (fun u ↦ A (contentDistMatrix hD h) u η) ∧
      (commonRandomnessCoupling hD K A h η).map Prod.snd =
        (K (explicitDropDistMatrix hD h, η)).map (fun u ↦ A (explicitDropDistMatrix hD h) u η) ∧
      (∀ᵐ u ∂(K (contentDistMatrix hD h, η)),
        A (contentDistMatrix hD h) u η = A (explicitDropDistMatrix hD h) u η) := by
  have hm := (hA (contentDistMatrix hD h)).prodMk (hA (explicitDropDistMatrix hD h))
  refine ⟨by rw [commonRandomnessCoupling, Measure.map_map measurable_fst hm]; rfl, ?_,
    Eventually.of_forall fun _ ↦ by rw [contentDistMatrix_eq_explicitDropDistMatrix]⟩
  rw [commonRandomnessCoupling, Measure.map_map measurable_snd hm,
    contentDistMatrix_eq_explicitDropDistMatrix]; rfl

/-! ### Unique-closest-pair predicates and canonical $K = 2$ clustering on `Fin 3` -/

/-- Pair `(p, r)` (indices `0, 2`) is the unique closest pair among `(p, q, r)` under `δ`. -/
def IsUniqueClosestPair02 {α : Type*} (δ : α → α → ℝ) (p q r : α) : Prop :=
  δ p r < δ p q ∧ δ p r < δ q r
theorem isUniqueClosestPair02_def {α : Type*} (δ : α → α → ℝ) (p q r : α) :
    IsUniqueClosestPair02 δ p q r = (δ p r < δ p q ∧ δ p r < δ q r) := by
  rw [IsUniqueClosestPair02]
@[simp] theorem isUniqueClosestPair02_iff {α : Type*} (δ : α → α → ℝ) (p q r : α) :
    IsUniqueClosestPair02 δ p q r ↔ δ p r < δ p q ∧ δ p r < δ q r := by rw [IsUniqueClosestPair02]

/-- Pair `(p, q)` (indices `0, 1`) is the unique closest pair among `(p, q, r)` under `δ`. -/
def IsUniqueClosestPair01 {α : Type*} (δ : α → α → ℝ) (p q r : α) : Prop :=
  δ p q < δ p r ∧ δ p q < δ q r
theorem isUniqueClosestPair01_def {α : Type*} (δ : α → α → ℝ) (p q r : α) :
    IsUniqueClosestPair01 δ p q r = (δ p q < δ p r ∧ δ p q < δ q r) := by
  rw [IsUniqueClosestPair01]
@[simp] theorem isUniqueClosestPair01_iff {α : Type*} (δ : α → α → ℝ) (p q r : α) :
    IsUniqueClosestPair01 δ p q r ↔ δ p q < δ p r ∧ δ p q < δ q r := by rw [IsUniqueClosestPair01]

/-- Three-head indexing `0 ↦ p, 1 ↦ q, 2 ↦ r` on `Fin 3`. -/
def tripleHead {α : Type*} (p q r : α) : Fin 3 → α | 0 => p | 1 => q | 2 => r
@[simp] theorem tripleHead_zero {α : Type*} (p q r : α) : tripleHead p q r 0 = p := by
  rw [tripleHead]
@[simp] theorem tripleHead_one {α : Type*} (p q r : α) : tripleHead p q r 1 = q := by
  rw [tripleHead]
@[simp] theorem tripleHead_two {α : Type*} (p q r : α) : tripleHead p q r 2 = r := by
  rw [tripleHead]

/-- Pairwise dissimilarity on `Fin 3` induced by `δ` on `(p, q, r)`. -/
def tripleDissim {α : Type*} (δ : α → α → ℝ) (p q r : α) (i j : Fin 3) : ℝ :=
  δ (tripleHead p q r i) (tripleHead p q r j)
@[simp] theorem tripleDissim_apply {α : Type*} (δ : α → α → ℝ) (p q r : α) (i j : Fin 3) :
    tripleDissim δ p q r i j = δ (tripleHead p q r i) (tripleHead p q r j) := by rw [tripleDissim]

private lemma fin3_exhaust {j k : Fin 3} (hj0 : j ≠ 0) (hk0 : k ≠ 0) (hjk : j ≠ k) (x : Fin 3) :
    x = 0 ∨ x = j ∨ x = k := by fin_cases j <;> fin_cases k <;> fin_cases x <;> simp_all

private lemma singleLinkPartition_fin3_pair {d : Fin 3 → Fin 3 → ℝ} (hsym : ∀ i j, d i j = d j i)
    {j k : Fin 3} (hj0 : j ≠ 0) (hk0 : k ≠ 0) (hjk : j ≠ k) (h0k : d 0 j < d 0 k)
    (hjk_lt : d 0 j < d j k) :
    (∀ τ ∈ Set.Ico (d 0 j) (min (d 0 k) (d j k)),
      singleLinkPartition Finset.univ d τ = {{0, j}, {k}} ∧ singleLinkCount Finset.univ d τ = 2) ∧
    (∀ τ : ℝ, singleLinkCount Finset.univ d τ = 2 →
      singleLinkPartition Finset.univ d τ = {{0, j}, {k}}) := by
  have hk0' : (0 : Fin 3) ≠ k := hk0.symm
  have hpart : ∀ τ ∈ Set.Ico (d 0 j) (min (d 0 k) (d j k)),
      singleLinkPartition Finset.univ d τ = {{0, j}, {k}} ∧
        singleLinkCount Finset.univ d τ = 2 := by
    rintro τ ⟨hlo, hhi⟩; rcases lt_min_iff.mp hhi with ⟨hτ0k, hτjk⟩
    have hstep_iso : ∀ x y : Fin 3, SingleLinkStep Finset.univ d τ x y → (x = k ↔ y = k) := by
      intro x y hs; have hle := hs.2.2
      rcases fin3_exhaust hj0 hk0 hjk x with hx | hx | hx <;>
        rcases fin3_exhaust hj0 hk0 hjk y with hy | hy | hy <;>
        simp only [hx, hy, hk0', hjk] at hle ⊢ <;> first | tauto | linarith [hsym k 0, hsym k j]
    have hrel_iso : ∀ x y : Fin 3, SingleLinkRel Finset.univ d τ x y → (x = k ↔ y = k) := by
      rintro x y ⟨-, -, hrt⟩
      induction hrt with | refl => rfl | tail _ hbc ih => exact ih.trans (hstep_iso _ _ hbc)
    have hc0 : singleLinkCluster Finset.univ d τ 0 = {0, j} := by
      ext y; simp only [mem_singleLinkCluster, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h ↦ ?_, fun h ↦ h.elim
        (fun hy ↦ hy ▸ SingleLinkRel.refl_of_mem (Finset.mem_univ y))
        (· ▸ SingleLinkRel.of_step ⟨Finset.mem_univ _, Finset.mem_univ _, hlo⟩)⟩
      have hyk : y ≠ k := fun hy ↦ hk0 (((hrel_iso 0 y h).mpr hy).symm)
      rcases fin3_exhaust hj0 hk0 hjk y with hy | hy | hy <;> tauto
    have hck : singleLinkCluster Finset.univ d τ k = {k} := by
      ext y; simp only [mem_singleLinkCluster, Finset.mem_singleton]
      exact ⟨fun h ↦ (hrel_iso k y h).mp rfl,
        fun hy ↦ hy ▸ SingleLinkRel.refl_of_mem (Finset.mem_univ y)⟩
    have hcj : singleLinkCluster Finset.univ d τ j = {0, j} := hc0 ▸
      ((mem_singleLinkCluster_iff_eq (fun a _ b _ ↦ hsym a b) (Finset.mem_univ 0)).mp
        (by rw [hc0]; simp)).symm
    have hp : singleLinkPartition Finset.univ d τ = {{0, j}, {k}} := by
      ext C; simp only [mem_singleLinkPartition, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hC ↦ hC.elim (· ▸ ⟨0, hc0⟩) (· ▸ ⟨k, hck⟩)⟩
      rcases fin3_exhaust hj0 hk0 hjk x with h | h | h <;> simp [← hx, h, hc0, hcj, hck]
    exact ⟨hp, by rw [singleLinkCount_apply, hp, Finset.card_pair
      (fun heq ↦ hk0 (Finset.mem_singleton.mp (heq ▸ by simp : (0 : Fin 3) ∈ {k})).symm)]⟩
  refine ⟨hpart, fun τ hcnt ↦ ?_⟩
  by_cases hlo : d 0 j ≤ τ
  · by_cases hhi : τ < min (d 0 k) (d j k)
    · exact (hpart τ ⟨hlo, hhi⟩).1
    · have hall : singleLinkCluster Finset.univ d τ 0 = Finset.univ := by
        have h0j := SingleLinkRel.of_step (S := Finset.univ)
          ⟨Finset.mem_univ 0, Finset.mem_univ j, hlo⟩
        have h0k_rel : SingleLinkRel Finset.univ d τ 0 k := by
          rcases le_total (d 0 k) (d j k) with hle | hle
          · exact SingleLinkRel.of_step ⟨Finset.mem_univ _, Finset.mem_univ _,
              by linarith [min_eq_left hle]⟩
          · exact h0j.trans (SingleLinkRel.of_step ⟨Finset.mem_univ _, Finset.mem_univ _,
              by linarith [min_eq_right hle]⟩)
        ext y; simp only [mem_singleLinkCluster, Finset.mem_univ, iff_true]
        rcases fin3_exhaust hj0 hk0 hjk y with hy | hy | hy <;> rw [hy]
        exacts [SingleLinkRel.refl_of_mem (Finset.mem_univ 0), h0j, h0k_rel]
      have hp1 : singleLinkPartition Finset.univ d τ = {Finset.univ} := by
        ext C; simp only [mem_singleLinkPartition, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hC ↦ ⟨0, hC ▸ hall⟩⟩
        rw [← hx, ← (mem_singleLinkCluster_iff_eq (fun a _ b _ ↦ hsym a b)
          (Finset.mem_univ 0)).mp (by rw [hall]; exact Finset.mem_univ x), hall]
      rw [singleLinkCount_apply, hp1, Finset.card_singleton] at hcnt; omega
  · have hcnt3 : singleLinkCount Finset.univ d τ = 3 := by
      simpa using singleLinkCount_eq_card (S := (Finset.univ : Finset (Fin 3))) (d := d) (δ := τ)
        fun x _ y _ hne ↦ by
          rcases fin3_exhaust hj0 hk0 hjk x with hx | hx | hx <;>
            rcases fin3_exhaust hj0 hk0 hjk y with hy | hy | hy <;>
            simp only [hx, hy] at hne ⊢ <;>
            first | exact absurd rfl hne | linarith [hsym 0 j, hsym 0 k, hsym j k]
    omega

/-- **Single-linkage $K = 2$ partition for unique closest pair `(0, 2)`**. -/
theorem singleLinkPartition_fin3_pair02 {d : Fin 3 → Fin 3 → ℝ}
    (hsym : ∀ i j, d i j = d j i) (hcl : IsUniqueClosestPair02 d 0 1 2) :
    (∀ τ ∈ Set.Ico (d 0 2) (min (d 0 1) (d 1 2)),
      singleLinkPartition Finset.univ d τ = {{0, 2}, {1}} ∧ singleLinkCount Finset.univ d τ = 2) ∧
    (∀ τ : ℝ, singleLinkCount Finset.univ d τ = 2 →
      singleLinkPartition Finset.univ d τ = {{0, 2}, {1}}) := by
  rcases (isUniqueClosestPair02_iff d 0 1 2).mp hcl with ⟨h01, h12⟩
  simpa [hsym 2 1] using singleLinkPartition_fin3_pair hsym (j := 2) (k := 1)
    (by decide) (by decide) (by decide) h01 (by rwa [hsym 2 1])

/-- **Single-linkage $K = 2$ partition for unique closest pair `(0, 1)`**. -/
theorem singleLinkPartition_fin3_pair01 {d : Fin 3 → Fin 3 → ℝ}
    (hsym : ∀ i j, d i j = d j i) (hcl : IsUniqueClosestPair01 d 0 1 2) :
    (∀ τ ∈ Set.Ico (d 0 1) (min (d 0 2) (d 1 2)),
      singleLinkPartition Finset.univ d τ = {{0, 1}, {2}} ∧ singleLinkCount Finset.univ d τ = 2) ∧
    (∀ τ : ℝ, singleLinkCount Finset.univ d τ = 2 →
      singleLinkPartition Finset.univ d τ = {{0, 1}, {2}}) := by
  rcases (isUniqueClosestPair01_iff d 0 1 2).mp hcl with ⟨h02, h12⟩
  exact singleLinkPartition_fin3_pair hsym (j := 1) (k := 2) (by decide) (by decide) (by decide)
    h02 h12

/-- Canonical 3-leaf complete-linkage dendrogram merging `(0, 2)` first at height `d 0 2`. -/
def completeTree02 (d : Fin 3 → Fin 3 → ℝ) : LinkageTree (Fin 3) :=
  .merge (max (d 0 1) (d 1 2)) (.merge (d 0 2) (.leaf 0) (.leaf 2)) (.leaf 1)
/-- Canonical 3-leaf complete-linkage dendrogram merging `(0, 1)` first at height `d 0 1`. -/
def completeTree01 (d : Fin 3 → Fin 3 → ℝ) : LinkageTree (Fin 3) :=
  .merge (max (d 0 2) (d 1 2)) (.merge (d 0 1) (.leaf 0) (.leaf 1)) (.leaf 2)

private lemma cutClusters_completeTree_pair {d : Fin 3 → Fin 3 → ℝ} (hdiag : ∀ i, d i i = 0)
    (hnn : ∀ i j, 0 ≤ d i j) (hsym : ∀ i j, d i j = d j i) {j k : Fin 3}
    (hj0 : j ≠ 0) (hk0 : k ≠ 0) (hjk : j ≠ k) (h0k : d 0 j < d 0 k) :
    let tree : LinkageTree (Fin 3) :=
      .merge (max (d 0 k) (d j k)) (.merge (d 0 j) (.leaf 0) (.leaf j)) (.leaf k)
    tree.leaves = Finset.univ ∧ tree.IsCompleteLinkageTree d ∧
      (∀ τ ∈ Set.Ico (d 0 j) (max (d 0 k) (d j k)), cutClusters tree τ = [{0, j}, {k}]) ∧
      (∀ (t : LinkageTree (Fin 3)), t.leaves = Finset.univ → t.IsCompleteLinkageTree d →
        ∀ τ ∈ Set.Ico (d 0 j) (min (d 0 k) (d j k)), (cutClusters t τ).length = 2 →
          (cutClusters t τ).toFinset = {{0, j}, {k}}) := by
  dsimp only
  have hleaves : (LinkageTree.merge (max (d 0 k) (d j k))
      (.merge (d 0 j) (.leaf 0) (.leaf j)) (.leaf k)).leaves = Finset.univ := by
    ext x; simp only [LinkageTree.leaves_merge, LinkageTree.leaves_leaf, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_univ, iff_true]
    rcases fin3_exhaust hj0 hk0 hjk x with rfl | rfl | rfl <;> tauto
  have htree : (LinkageTree.merge (max (d 0 k) (d j k))
      (.merge (d 0 j) (.leaf 0) (.leaf j)) (.leaf k)).IsCompleteLinkageTree d := by
    rw [LinkageTree.isCompleteLinkageTree_merge_iff]
    have hsub : (LinkageTree.merge (d 0 j) (.leaf 0) (.leaf j)).IsCompleteLinkageTree d :=
      (LinkageTree.isCompleteLinkageTree_merge_iff d _ _ _).mpr
        ⟨by simp [LinkageTree.leaves_leaf, hj0.symm], hnn 0 j,
          by simp [LinkageTree.nodeHeight_leaf, hnn 0 j],
          by simp [LinkageTree.nodeHeight_leaf, hnn 0 j],
          by simp [LinkageTree.leaves_leaf, completeLinkageDist_singleton],
          LinkageTree.isCompleteLinkageTree_leaf d 0, LinkageTree.isCompleteLinkageTree_leaf d j⟩
    have h0_le : 0 ≤ max (d 0 k) (d j k) := le_trans (hnn 0 j) (le_trans h0k.le (le_max_left _ _))
    refine ⟨by simp only [LinkageTree.leaves_merge, LinkageTree.leaves_leaf,
        Finset.disjoint_union_left, Finset.disjoint_singleton]; exact ⟨hk0.symm, hjk⟩,
      h0_le, by simp only [LinkageTree.nodeHeight_merge, le_max_iff, h0k.le, true_or],
      by simp only [LinkageTree.nodeHeight_leaf, h0_le], ?_, hsub,
      LinkageTree.isCompleteLinkageTree_leaf d k⟩
    simp only [LinkageTree.leaves_merge, LinkageTree.leaves_leaf]
    rw [completeLinkageDist_union_left d (by simp) (by simp) (by simp),
      completeLinkageDist_singleton, completeLinkageDist_singleton]
  have hcut : ∀ τ ∈ Set.Ico (d 0 j) (max (d 0 k) (d j k)),
      cutClusters (LinkageTree.merge (max (d 0 k) (d j k))
        (.merge (d 0 j) (.leaf 0) (.leaf j)) (.leaf k)) τ = [{0, j}, {k}] := fun τ ⟨hlo, hhi⟩ ↦ by
    rw [cutClusters_merge_of_lt _ _ hhi,
      cutClusters_of_le (by simpa [LinkageTree.nodeHeight_merge] using hlo), cutClusters_leaf]
    simp [LinkageTree.leaves_merge, LinkageTree.leaves_leaf]
  refine ⟨hleaves, htree, hcut, fun t htl ht τ ⟨hlo, hhi⟩ hlen ↦ ?_⟩
  rcases lt_min_iff.mp hhi with ⟨hτ0k, hτjk⟩
  have hnok : ∀ C ∈ cutClusters t τ, k ∈ C → C = {k} := fun C hC hkC ↦ by
    ext x; simp only [Finset.mem_singleton]
    refine ⟨fun hxC ↦ by_contra fun hne ↦ ?_, fun hx ↦ hx ▸ hkC⟩
    have hle := mem_cutClusters_diam_le hdiag hsym ht (le_trans (hnn 0 j) hlo) hC k hkC x hxC
    rcases fin3_exhaust hj0 hk0 hjk x with hx | hx | hx <;> simp only [hx] at hle
    exacts [by linarith [hsym k 0], by linarith [hsym k j], hne hx]
  obtain ⟨Ck, hCk_mem, hk_in⟩ := (mem_leaves_iff_exists_mem_cutClusters t τ k).mp (by simp [htl])
  have hCk_eq : Ck = {k} := hnok Ck hCk_mem hk_in
  obtain ⟨A, B, hAB⟩ : ∃ A B, cutClusters t τ = [A, B] := by
    rcases h : cutClusters t τ with _ | ⟨A, _ | ⟨B, _ | _⟩⟩ <;> simp [h] at hlen; exact ⟨A, B, rfl⟩
  have hnodup := pairwise_disjoint_cutClusters ht.isDendrogram τ
  rw [hAB, List.pairwise_cons] at hnodup
  have hdisj : Disjoint A B := hnodup.1 B (by simp)
  have hunion : A ∪ B = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    obtain ⟨C, hC, hx⟩ := (mem_leaves_iff_exists_mem_cutClusters t τ x).mp (by simp [htl])
    rw [hAB] at hC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;> [exact Or.inl hx; exact Or.inr hx]
  have hcomp : ∀ S : Finset (Fin 3), {k} ∪ S = Finset.univ → k ∉ S → S = {0, j} := by
    intro S hU hnot; ext x; have hxU : x ∈ ({k} ∪ S : Finset (Fin 3)) := hU ▸ Finset.mem_univ x
    rcases fin3_exhaust hj0 hk0 hjk x with hx | hx | hx <;>
      simp only [hx, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxU ⊢ <;> tauto
  rw [hAB] at hCk_mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hCk_mem
  rcases hCk_mem with hCA | hCB
  · have hA : A = {k} := hCA ▸ hCk_eq
    rw [hAB, hA, hcomp B (hA ▸ hunion) (Finset.disjoint_singleton_left.mp (hA ▸ hdisj))]
    ext C; simp [or_comm]
  · have hB : B = {k} := hCB ▸ hCk_eq
    rw [hAB, hB, hcomp A (by rw [Finset.union_comm, ← hB, hunion])
      (Finset.disjoint_singleton_right.mp (hB ▸ hdisj))]; ext C; simp

/-- **Complete-linkage $K = 2$ cut for unique closest pair `(0, 2)`**. -/
theorem cutClusters_completeTree02 {d : Fin 3 → Fin 3 → ℝ} (hdiag : ∀ i, d i i = 0)
    (hnn : ∀ i j, 0 ≤ d i j) (hsym : ∀ i j, d i j = d j i) (hcl : IsUniqueClosestPair02 d 0 1 2) :
    (completeTree02 d).leaves = Finset.univ ∧ (completeTree02 d).IsCompleteLinkageTree d ∧
      (∀ τ ∈ Set.Ico (d 0 2) (max (d 0 1) (d 1 2)),
        cutClusters (completeTree02 d) τ = [{0, 2}, {1}]) ∧
      (∀ (t : LinkageTree (Fin 3)), t.leaves = Finset.univ → t.IsCompleteLinkageTree d →
        ∀ τ ∈ Set.Ico (d 0 2) (min (d 0 1) (d 1 2)), (cutClusters t τ).length = 2 →
          (cutClusters t τ).toFinset = {{0, 2}, {1}}) := by
  rcases (isUniqueClosestPair02_iff d 0 1 2).mp hcl with ⟨h01, _⟩
  simpa [completeTree02, hsym 2 1] using cutClusters_completeTree_pair hdiag hnn hsym
    (j := 2) (k := 1) (by decide) (by decide) (by decide) h01

/-- **Complete-linkage $K = 2$ cut for unique closest pair `(0, 1)`**. -/
theorem cutClusters_completeTree01 {d : Fin 3 → Fin 3 → ℝ} (hdiag : ∀ i, d i i = 0)
    (hnn : ∀ i j, 0 ≤ d i j) (hsym : ∀ i j, d i j = d j i) (hcl : IsUniqueClosestPair01 d 0 1 2) :
    (completeTree01 d).leaves = Finset.univ ∧ (completeTree01 d).IsCompleteLinkageTree d ∧
      (∀ τ ∈ Set.Ico (d 0 1) (max (d 0 2) (d 1 2)),
        cutClusters (completeTree01 d) τ = [{0, 1}, {2}]) ∧
      (∀ (t : LinkageTree (Fin 3)), t.leaves = Finset.univ → t.IsCompleteLinkageTree d →
        ∀ τ ∈ Set.Ico (d 0 1) (min (d 0 2) (d 1 2)), (cutClusters t τ).length = 2 →
          (cutClusters t τ).toFinset = {{0, 1}, {2}}) := by
  rcases (isUniqueClosestPair01_iff d 0 1 2).mp hcl with ⟨h02, _⟩
  simpa [completeTree01] using cutClusters_completeTree_pair hdiag hnn hsym
    (j := 1) (k := 2) (by decide) (by decide) (by decide) h02

/-- Both single-linkage (`singleLinkCount = 2`) and complete-linkage (`completeTree02`) return
partition `{{0, 2}, {1}}` (`{{p, r}, {q}}`) at $K = 2$. -/
def IsClustered02AtK2 (d : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ τ, singleLinkCount Finset.univ d τ = 2 →
    singleLinkPartition Finset.univ d τ = {{0, 2}, {1}}) ∧
  (completeTree02 d).IsCompleteLinkageTree d ∧
    cutClusters (completeTree02 d) (d 0 2) = [{0, 2}, {1}]

/-- Both single-linkage (`singleLinkCount = 2`) and complete-linkage (`completeTree01`) return
partition `{{0, 1}, {2}}` (`{{p, q}, {r}}`) at $K = 2$. -/
def IsClustered01AtK2 (d : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ τ, singleLinkCount Finset.univ d τ = 2 →
    singleLinkPartition Finset.univ d τ = {{0, 1}, {2}}) ∧
  (completeTree01 d).IsCompleteLinkageTree d ∧
    cutClusters (completeTree01 d) (d 0 1) = [{0, 1}, {2}]

/-! ### Part (ii): Taxonomy flip locus $\mathcal{U}_D$, openness, nonemptiness, and measure -/

/-- The taxonomy flip locus $\mathcal{U}_D \subset (\mathcal{S}^D)^3$ (`prop:taxonomy` (ii),
`appendix.tex:2452-2465`). -/
def taxonomyFlipSet {D : ℕ} (hD : 2 ≤ D) :
    Set (OpenSimplex D × OpenSimplex D × OpenSimplex D) :=
  { t |
    IsUniqueClosestPair02 (fun x y : OpenSimplex D ↦ cosineDist x.1 y.1) t.1 t.2.1 t.2.2 ∧
    IsUniqueClosestPair01 (fun x y : OpenSimplex (D - 1) ↦ cosineDist x.1 y.1)
      (sinkDrop hD t.1) (sinkDrop hD t.2.1) (sinkDrop hD t.2.2) ∧
    IsUniqueClosestPair02 (fun x y : OpenSimplex D ↦ jsDiv x.toClosedSimplex y.toClosedSimplex)
      t.1 t.2.1 t.2.2 ∧
    IsUniqueClosestPair01
      (fun x y : OpenSimplex (D - 1) ↦ jsDiv x.toClosedSimplex y.toClosedSimplex)
      (sinkDrop hD t.1) (sinkDrop hD t.2.1) (sinkDrop hD t.2.2) ∧
    IsUniqueClosestPair02 (fun x y : OpenSimplex D ↦ euclidDist x.1 y.1) t.1 t.2.1 t.2.2 ∧
    IsUniqueClosestPair01 (fun x y : OpenSimplex (D - 1) ↦ euclidDist x.1 y.1)
      (sinkDrop hD t.1) (sinkDrop hD t.2.1) (sinkDrop hD t.2.2) }

@[simp] theorem mem_taxonomyFlipSet_iff {D : ℕ} (hD : 2 ≤ D)
    {t : OpenSimplex D × OpenSimplex D × OpenSimplex D} :
    t ∈ taxonomyFlipSet hD ↔
      IsUniqueClosestPair02 (fun x y : OpenSimplex D ↦ cosineDist x.1 y.1) t.1 t.2.1 t.2.2 ∧
      IsUniqueClosestPair01 (fun x y : OpenSimplex (D - 1) ↦ cosineDist x.1 y.1)
        (sinkDrop hD t.1) (sinkDrop hD t.2.1) (sinkDrop hD t.2.2) ∧
      IsUniqueClosestPair02 (fun x y : OpenSimplex D ↦ jsDiv x.toClosedSimplex y.toClosedSimplex)
        t.1 t.2.1 t.2.2 ∧
      IsUniqueClosestPair01
        (fun x y : OpenSimplex (D - 1) ↦ jsDiv x.toClosedSimplex y.toClosedSimplex)
        (sinkDrop hD t.1) (sinkDrop hD t.2.1) (sinkDrop hD t.2.2) ∧
      IsUniqueClosestPair02 (fun x y : OpenSimplex D ↦ euclidDist x.1 y.1) t.1 t.2.1 t.2.2 ∧
      IsUniqueClosestPair01 (fun x y : OpenSimplex (D - 1) ↦ euclidDist x.1 y.1)
        (sinkDrop hD t.1) (sinkDrop hD t.2.1) (sinkDrop hD t.2.2) := by
  rw [taxonomyFlipSet]; rfl

private lemma continuous_open_toClosed {m : ℕ} :
    Continuous (OpenSimplex.toClosedSimplex (D := m)) := by
  rw [continuous_induced_rng, show Subtype.val ∘ OpenSimplex.toClosedSimplex (D := m) = Subtype.val
    by ext p i; simp [OpenSimplex.coe_toClosedSimplex]]
  exact continuous_subtype_val

private lemma continuous_cosineDist_closed {m : ℕ} :
    Continuous (fun pq : ClosedSimplex m × ClosedSimplex m ↦ cosineDist pq.1.1 pq.2.1) :=
  (show (fun pq : ClosedSimplex m × ClosedSimplex m ↦ cosineDist pq.1.1 pq.2.1) =
      fun pq ↦ 1 - cosineSim pq.1.1 pq.2.1 by ext pq; exact cosineDist_def _ _) ▸
    continuous_const.sub continuous_cosineSim_closed

private lemma isOpen_flipPair {D : ℕ} (hD : 2 ≤ D)
    (δ : ∀ {m}, ClosedSimplex m → ClosedSimplex m → ℝ)
    (hδ : ∀ m, Continuous fun ab : ClosedSimplex m × ClosedSimplex m ↦ δ ab.1 ab.2) :
    IsOpen { t : OpenSimplex D × OpenSimplex D × OpenSimplex D |
      IsUniqueClosestPair02 (fun x y ↦ δ x.toClosedSimplex y.toClosedSimplex) t.1 t.2.1 t.2.2 ∧
      IsUniqueClosestPair01 (fun x y ↦ δ x.toClosedSimplex y.toClosedSimplex)
        (sinkDrop hD t.1) (sinkDrop hD t.2.1) (sinkDrop hD t.2.2) } := by
  have hc : ∀ m, Continuous fun xy : OpenSimplex m × OpenSimplex m ↦
      δ xy.1.toClosedSimplex xy.2.toClosedSimplex :=
    fun m ↦ (hδ m).comp (continuous_open_toClosed.prodMap continuous_open_toClosed)
  have p1 : Continuous (fun t : OpenSimplex D × OpenSimplex D × OpenSimplex D ↦ t.1) :=
    continuous_fst
  have p2 : Continuous (fun t : OpenSimplex D × OpenSimplex D × OpenSimplex D ↦ t.2.1) :=
    continuous_fst.comp continuous_snd
  have p3 : Continuous (fun t : OpenSimplex D × OpenSimplex D × OpenSimplex D ↦ t.2.2) :=
    continuous_snd.comp continuous_snd
  have d1 := (continuous_sinkDrop hD).comp p1
  have d2 := (continuous_sinkDrop hD).comp p2
  have d3 := (continuous_sinkDrop hD).comp p3
  exact ((isOpen_lt ((hc D).comp (p1.prodMk p3)) ((hc D).comp (p1.prodMk p2))).inter
    (isOpen_lt ((hc D).comp (p1.prodMk p3)) ((hc D).comp (p2.prodMk p3)))).inter
    ((isOpen_lt ((hc (D - 1)).comp (d1.prodMk d2)) ((hc (D - 1)).comp (d1.prodMk d3))).inter
      (isOpen_lt ((hc (D - 1)).comp (d1.prodMk d2)) ((hc (D - 1)).comp (d2.prodMk d3))))

/-- `taxonomyFlipSet hD` is open in `(OpenSimplex D)³`. -/
theorem isOpen_taxonomyFlipSet {D : ℕ} (hD : 2 ≤ D) : IsOpen (taxonomyFlipSet hD) := by
  have h1 := isOpen_flipPair hD (fun x y ↦ cosineDist x.1 y.1) fun _ ↦ continuous_cosineDist_closed
  have h2 := isOpen_flipPair hD jsDiv fun _ ↦ continuous_jsDiv
  have h3 := isOpen_flipPair hD (fun x y ↦ euclidDist x.1 y.1) fun _ ↦
    continuous_euclidDist.comp (continuous_subtype_val.prodMap continuous_subtype_val)
  convert h1.inter (h2.inter h3) using 1
  ext t; simp [OpenSimplex.coe_toClosedSimplex, and_assoc]

/-- `taxonomyFlipSet hD` embeds as an open subset of `(simplexAffineHull D)³`. -/
theorem isOpen_taxonomyFlipSet_in_affineHull {D : ℕ} (hD : 2 ≤ D) :
    IsOpen { x : simplexAffineHull D × simplexAffineHull D × simplexAffineHull D |
      ∃ t ∈ taxonomyFlipSet hD, (t.1.1, t.2.1.1, t.2.2.1) = (x.1.1, x.2.1.1, x.2.2.1) } := by
  have hind : Topology.IsInducing (fun t : OpenSimplex D × OpenSimplex D × OpenSimplex D ↦
      (t.1.1, t.2.1.1, t.2.2.1)) :=
    Topology.IsInducing.prodMap ⟨rfl⟩ (Topology.IsInducing.prodMap ⟨rfl⟩ ⟨rfl⟩)
  obtain ⟨W, hW_open, hW_eq⟩ := hind.isOpen_iff.mp (isOpen_taxonomyFlipSet hD)
  let posE : Set (EuclideanSpace ℝ (Fin D)) := ⋂ i : Fin D, { v | 0 < v i }
  have hpos : IsOpen posE :=
    isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (EuclideanSpace.proj i).continuous
  let f : simplexAffineHull D × simplexAffineHull D × simplexAffineHull D → _ :=
    fun x ↦ (x.1.1, x.2.1.1, x.2.2.1)
  have hf : Continuous f :=
    continuous_subtype_val.prodMap (continuous_subtype_val.prodMap continuous_subtype_val)
  convert (hW_open.inter (hpos.prod (hpos.prod hpos))).preimage hf using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, posE,
    Set.mem_iInter, f]
  constructor
  · rintro ⟨t, ht, htx⟩
    have htx1 : t.1.1 = x.1.1 := congrArg Prod.fst htx
    have htx2 : t.2.1.1 = x.2.1.1 := congrArg (Prod.fst ∘ Prod.snd) htx
    have htx3 : t.2.2.1 = x.2.2.1 := congrArg (Prod.snd ∘ Prod.snd) htx
    refine ⟨?_, fun i ↦ htx1 ▸ t.1.pos i, fun i ↦ htx2 ▸ t.2.1.pos i,
      fun i ↦ htx3 ▸ t.2.2.pos i⟩
    rw [← htx]
    change t ∈ (fun u : OpenSimplex D × OpenSimplex D × OpenSimplex D ↦
      (u.1.1, u.2.1.1, u.2.2.1)) ⁻¹' W
    rwa [hW_eq]
  · rintro ⟨hxW, hp1, hp2, hp3⟩
    exact ⟨(⟨x.1.1, hp1, (mem_simplexAffineHull_iff (by omega) x.1.1).mp x.1.2⟩,
      ⟨x.2.1.1, hp2, (mem_simplexAffineHull_iff (by omega) x.2.1.1).mp x.2.1.2⟩,
      ⟨x.2.2.1, hp3, (mem_simplexAffineHull_iff (by omega) x.2.2.1).mp x.2.2.2⟩),
      by rw [← hW_eq]; exact hxW, rfl⟩

/-- **Nonemptiness of `taxonomyFlipSet`** (`prop:taxonomy` (ii), `appendix.tex:2400-2468`):
for every $D \ge 3$, $\mathcal{U}_D$ is nonempty. -/
theorem taxonomyFlipSet_nonempty {D : ℕ} (hD : 3 ≤ D) :
    (taxonomyFlipSet (D := D) (by omega)).Nonempty := by
  have hD2 : 2 ≤ D := by omega
  have hD1 : 2 ≤ D - 1 := by omega
  let u₀ := uniformComp (D - 2) (by omega)
  let π := sinkEmbed hD1 (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num) u₀
  let π_sw := permuteComp (Equiv.swap (⟨0, by omega⟩ : Fin (D - 1)) ⟨1, by omega⟩) π
  have hπ_ne : π ≠ π_sw := fun heq ↦ by
    have h0 := congrArg (fun x : OpenSimplex (D - 1) ↦ x.1 ⟨0, by omega⟩) heq
    have hu := Finset.single_le_sum (fun i _ ↦ u₀.nonneg i) (Finset.mem_univ ⟨0, by omega⟩)
    have hc : contentIdx hD1 ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by rw [val_contentIdx])
    have h1 : π.1 ⟨1, by omega⟩ = (1 - 4 / 5) * u₀.1 ⟨0, by omega⟩ :=
      hc ▸ sinkEmbed_content hD1 _ _ u₀ ⟨0, by omega⟩
    simp only [π_sw, permuteComp_apply, Equiv.swap_inv, Equiv.swap_apply_left] at h0
    linarith [u₀.sum_eq_one, show π.1 ⟨0, by omega⟩ = 4 / 5 by simp [π]]
  let q := sinkEmbed hD2 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) π
  let I := Set.Ioo (1 / 2 : ℝ) 1
  let ps : I → OpenSimplex D := fun s ↦ sinkEmbed hD2 (by linarith [s.2.1]) s.2.2 π
  let rs : I → OpenSimplex D := fun s ↦ sinkEmbed hD2 (by linarith [s.2.1]) s.2.2 π_sw
  let e₀ : ClosedSimplex D := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1,
    ⟨fun i ↦ by simp [PiLp.single_apply]; split_ifs <;> norm_num, by simp [PiLp.single_apply]⟩⟩
  have hq_ne : q.toClosedSimplex ≠ e₀ := fun heq ↦ by
    have := congrArg (fun x : ClosedSimplex D ↦ x.1 ⟨0, by omega⟩) heq; simp [q, e₀] at this
  let L : Filter I := Filter.comap Subtype.val (𝓝 1)
  have _ : L.NeBot := Filter.comap_neBot_iff.mpr fun U hU ↦ by
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
    have hxI : max (3 / 4) (1 - r / 2) ∈ I :=
      ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
    refine ⟨⟨_, hxI⟩, hsub ?_⟩; rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hxI.2)]
    linarith [le_max_right (3 / 4) (1 - r / 2)]
  have htend_e₀ : ∀ u : OpenSimplex (D - 1),
      Tendsto (fun s : I ↦ (sinkEmbed hD2 (by linarith [s.2.1]) s.2.2 u).toClosedSimplex)
        L (𝓝 e₀) := fun u ↦ by
    let eqv := EuclideanSpace.equiv (Fin D) ℝ
    rw [tendsto_subtype_rng, ← eqv.symm_apply_apply e₀.1]
    refine (eqv.symm.continuous.tendsto _).comp (tendsto_pi_nhds.mpr fun i ↦ ?_)
    change Tendsto (fun s : I ↦ (sinkEmbed hD2 (by linarith [s.2.1]) s.2.2 u).toClosedSimplex.1 i)
      L (𝓝 (e₀.1 i))
    simp only [OpenSimplex.coe_toClosedSimplex]
    have hs : Tendsto (fun s : I ↦ (s : ℝ)) L (𝓝 1) := tendsto_comap
    by_cases hi0 : i.1 = 0
    · rw [(Fin.ext hi0 : i = ⟨0, by omega⟩)]; simpa [e₀] using hs
    · let j : Fin (D - 1) := ⟨i.1 - 1, by omega⟩
      have hj : contentIdx hD2 j = i := Fin.ext (by simp [j]; omega)
      rw [show (fun s : I ↦ (sinkEmbed hD2 (by linarith [s.2.1]) s.2.2 u).1 i) =
          fun s : I ↦ (1 - (s : ℝ)) * u.1 j by ext s; rw [← hj, sinkEmbed_content],
        show e₀.1 i = 0 by simp [e₀, Fin.ext_iff, hi0]]
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hs).mul (tendsto_const_nhds (x := u.1 j))
  have hev02 : ∀ (F : ClosedSimplex D → ClosedSimplex D → ℝ),
      Continuous (fun ab : ClosedSimplex D × ClosedSimplex D ↦ F ab.1 ab.2) →
      (∀ x y, 0 ≤ F x y) → (∀ x y, F x y = 0 ↔ x = y) →
      ∀ᶠ s in L, IsUniqueClosestPair02 (fun x y : OpenSimplex D ↦
        F x.toClosedSimplex y.toClosedSimplex) (ps s) q (rs s) := fun F hcont hnn hzero ↦ by
    have hpr : Tendsto (fun s : I ↦ F (ps s).toClosedSimplex (rs s).toClosedSimplex) L (𝓝 0) :=
      (show F e₀ e₀ = 0 from (hzero e₀ e₀).mpr rfl) ▸
        (hcont.tendsto _).comp ((htend_e₀ π).prodMk_nhds (htend_e₀ π_sw))
    have hpq_pos : 0 < F e₀ q.toClosedSimplex :=
      lt_of_le_of_ne (hnn _ _) (Ne.symm fun h ↦ hq_ne ((hzero _ _).mp h).symm)
    have hqr_pos : 0 < F q.toClosedSimplex e₀ :=
      lt_of_le_of_ne (hnn _ _) (Ne.symm fun h ↦ hq_ne ((hzero _ _).mp h))
    filter_upwards [hpr.eventually (Iio_mem_nhds (half_pos hpq_pos)),
      ((hcont.tendsto _).comp ((htend_e₀ π).prodMk_nhds tendsto_const_nhds)).eventually
        (Ioi_mem_nhds (half_lt_self hpq_pos)),
      hpr.eventually (Iio_mem_nhds (half_pos hqr_pos)),
      ((hcont.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (htend_e₀ π_sw))).eventually
        (Ioi_mem_nhds (half_lt_self hqr_pos))] with s h1 h2 h3 h4
    exact ⟨lt_trans h1 h2, lt_trans h3 h4⟩
  have hdrop01 : ∀ (G : ClosedSimplex (D - 1) → ClosedSimplex (D - 1) → ℝ),
      (∀ x y, 0 ≤ G x y) → (∀ x y, G x y = 0 ↔ x = y) → ∀ s : I,
      IsUniqueClosestPair01 (fun x y : OpenSimplex (D - 1) ↦
        G x.toClosedSimplex y.toClosedSimplex)
        (sinkDrop hD2 (ps s)) (sinkDrop hD2 q) (sinkDrop hD2 (rs s)) := fun G hnn hzero s ↦ by
    have hpos : 0 < G π.toClosedSimplex π_sw.toClosedSimplex := lt_of_le_of_ne (hnn _ _)
      (Ne.symm fun h ↦ hπ_ne (OpenSimplex.toClosedSimplex_injective ((hzero _ _).mp h)))
    simp only [ps, q, rs, sinkDrop_sinkEmbed, isUniqueClosestPair01_iff,
      (hzero π.toClosedSimplex π.toClosedSimplex).mpr rfl]; exact ⟨hpos, hpos⟩
  have heuc_zero : ∀ {m : ℕ} (x y : ClosedSimplex m), euclidDist x.1 y.1 = 0 ↔ x = y :=
    fun x y ↦ by rw [euclidDist_def, norm_sub_eq_zero_iff, Subtype.ext_iff]
  have heuc_nn : ∀ {m : ℕ} (x y : ClosedSimplex m), 0 ≤ euclidDist x.1 y.1 :=
    fun _ _ ↦ by rw [euclidDist_def]; exact norm_nonneg _
  obtain ⟨s, hs_cos, hs_js, hs_euc⟩ :=
    ((hev02 (fun x y ↦ cosineDist x.1 y.1) continuous_cosineDist_closed
      (fun x y ↦ cosineDist_nonneg x.val_ne_zero y.val_ne_zero)
      cosineDist_eq_zero_iff_closedSimplex).and <|
    (hev02 jsDiv continuous_jsDiv jsDiv_nonneg jsDiv_eq_zero_iff).and <|
      hev02 (fun x y ↦ euclidDist x.1 y.1)
        (continuous_euclidDist.comp (continuous_subtype_val.prodMap continuous_subtype_val))
        heuc_nn heuc_zero).exists
  exact ⟨(ps s, q, rs s), (mem_taxonomyFlipSet_iff hD2).mpr
    ⟨by simpa [OpenSimplex.coe_toClosedSimplex] using hs_cos,
     by simpa [OpenSimplex.coe_toClosedSimplex] using
        hdrop01 (fun (x y : ClosedSimplex (D - 1)) ↦ cosineDist x.1 y.1)
          (fun x y ↦ cosineDist_nonneg x.val_ne_zero y.val_ne_zero)
          cosineDist_eq_zero_iff_closedSimplex s,
     hs_js, hdrop01 jsDiv jsDiv_nonneg jsDiv_eq_zero_iff s,
     by simpa [OpenSimplex.coe_toClosedSimplex] using hs_euc,
     by simpa [OpenSimplex.coe_toClosedSimplex] using
        hdrop01 (fun (x y : ClosedSimplex (D - 1)) ↦ euclidDist x.1 y.1) heuc_nn heuc_zero s⟩⟩

/-- **Positive $3(D - 1)$-dimensional Hausdorff measure of `taxonomyFlipSet`**
(`prop:taxonomy` (ii), `appendix.tex:2356-2358, 2472-2476`). -/
theorem pos_hausdorffMeasure_taxonomyFlipSet {D : ℕ} (hD : 3 ≤ D) :
    0 < Measure.euclideanHausdorffMeasure (3 * (D - 1))
      (tripleEmbed '' taxonomyFlipSet (D := D) (by omega)) :=
  pos_euclideanHausdorffMeasure_of_isOpen_triple (by omega)
    (isOpen_taxonomyFlipSet (by omega)) (taxonomyFlipSet_nonempty hD)

private lemma isClustered02AtK2_of_unique {α : Type*} (δ : α → α → ℝ) {a b c : α}
    (h0 : ∀ x, δ x x = 0) (hnn : ∀ x y, 0 ≤ δ x y) (hsym : ∀ x y, δ x y = δ y x)
    (hcl : IsUniqueClosestPair02 δ a b c) : IsClustered02AtK2 (tripleDissim δ a b c) := by
  have hcl3 : IsUniqueClosestPair02 (tripleDissim δ a b c) 0 1 2 := by
    simpa [isUniqueClosestPair02_iff] using hcl
  have hclt := cutClusters_completeTree02 (fun i ↦ by simp [h0]) (fun i j ↦ by simp [hnn])
    (fun i j ↦ by simp [hsym]) hcl3
  exact ⟨(singleLinkPartition_fin3_pair02 (fun i j ↦ by simp [hsym]) hcl3).2, hclt.2.1,
    hclt.2.2.1 _ ⟨le_refl _, lt_of_lt_of_le ((isUniqueClosestPair02_iff _ _ _ _).mp hcl3).1
      (le_max_left _ _)⟩⟩

private lemma isClustered01AtK2_of_unique {α : Type*} (δ : α → α → ℝ) {a b c : α}
    (h0 : ∀ x, δ x x = 0) (hnn : ∀ x y, 0 ≤ δ x y) (hsym : ∀ x y, δ x y = δ y x)
    (hcl : IsUniqueClosestPair01 δ a b c) : IsClustered01AtK2 (tripleDissim δ a b c) := by
  have hcl3 : IsUniqueClosestPair01 (tripleDissim δ a b c) 0 1 2 := by
    simpa [isUniqueClosestPair01_iff] using hcl
  have hclt := cutClusters_completeTree01 (fun i ↦ by simp [h0]) (fun i j ↦ by simp [hnn])
    (fun i j ↦ by simp [hsym]) hcl3
  exact ⟨(singleLinkPartition_fin3_pair01 (fun i j ↦ by simp [hsym]) hcl3).2, hclt.2.1,
    hclt.2.2.1 _ ⟨le_refl _, lt_of_lt_of_le ((isUniqueClosestPair01_iff _ _ _ _).mp hcl3).1
      (le_max_left _ _)⟩⟩

/-- **Instantiation of the $K = 2$ single-linkage and complete-linkage flip on `taxonomyFlipSet`**
(`prop:taxonomy` (ii), `appendix.tex:2361-2373`). -/
theorem taxonomy_flip_on_taxonomyFlipSet {D : ℕ} (hD : 2 ≤ D)
    {p q r : OpenSimplex D} (ht : (p, q, r) ∈ taxonomyFlipSet hD) :
    IsClustered02AtK2 (tripleDissim (fun x y : OpenSimplex D ↦ cosineDist x.1 y.1) p q r) ∧
    IsClustered01AtK2 (tripleDissim (fun x y : OpenSimplex (D - 1) ↦ cosineDist x.1 y.1)
      (sinkDrop hD p) (sinkDrop hD q) (sinkDrop hD r)) ∧
    IsClustered02AtK2 (tripleDissim
      (fun x y : OpenSimplex D ↦ jsDiv x.toClosedSimplex y.toClosedSimplex) p q r) ∧
    IsClustered01AtK2 (tripleDissim
      (fun x y : OpenSimplex (D - 1) ↦ jsDiv x.toClosedSimplex y.toClosedSimplex)
      (sinkDrop hD p) (sinkDrop hD q) (sinkDrop hD r)) ∧
    IsClustered02AtK2 (tripleDissim (fun x y : OpenSimplex D ↦ euclidDist x.1 y.1) p q r) ∧
    IsClustered01AtK2 (tripleDissim (fun x y : OpenSimplex (D - 1) ↦ euclidDist x.1 y.1)
      (sinkDrop hD p) (sinkDrop hD q) (sinkDrop hD r)) := by
  rcases (mem_taxonomyFlipSet_iff hD).mp ht with ⟨hc02, hc01, hj02, hj01, he02, he01⟩
  have he0 : ∀ {m} (x : OpenSimplex m), euclidDist x.1 x.1 = 0 := fun _ ↦ by simp [euclidDist_def]
  have henn : ∀ {m} (x y : OpenSimplex m), 0 ≤ euclidDist x.1 y.1 :=
    fun _ _ ↦ by rw [euclidDist_def]; exact norm_nonneg _
  exact ⟨isClustered02AtK2_of_unique _ (fun x ↦ cosineDist_self x.val_ne_zero)
      (fun x y ↦ cosineDist_nonneg x.val_ne_zero y.val_ne_zero)
      (fun x y ↦ cosineDist_symm x.1 y.1) hc02,
    isClustered01AtK2_of_unique _ (fun x ↦ cosineDist_self x.val_ne_zero)
      (fun x y ↦ cosineDist_nonneg x.val_ne_zero y.val_ne_zero)
      (fun x y ↦ cosineDist_symm x.1 y.1) hc01,
    isClustered02AtK2_of_unique _ (fun _ ↦ jsDiv_self _) (fun _ _ ↦ jsDiv_nonneg _ _)
      (fun _ _ ↦ jsDiv_comm _ _) hj02,
    isClustered01AtK2_of_unique _ (fun _ ↦ jsDiv_self _) (fun _ _ ↦ jsDiv_nonneg _ _)
      (fun _ _ ↦ jsDiv_comm _ _) hj01,
    isClustered02AtK2_of_unique _ he0 henn (fun x y ↦ euclidDist_symm x.1 y.1) he02,
    isClustered01AtK2_of_unique _ he0 henn (fun x y ↦ euclidDist_symm x.1 y.1) he01⟩

/-! ### Exact $D = 3$ rational witness (`prop:taxonomy` (ii), `appendix.tex:2477-2659`) -/

/-- Exact $D = 3$ rational composition $p = \frac{1}{50}(45, 4, 1) \in \mathcal{S}^3$. -/
noncomputable def taxonomyWitnessP : OpenSimplex 3 :=
  ⟨WithLp.toLp 2 ![45 / 50, 4 / 50, 1 / 50], ⟨fun i ↦ by fin_cases i <;> simp,
    by simp [Fin.sum_univ_three]; norm_num⟩⟩
/-- Exact $D = 3$ rational composition $q = \frac{1}{50}(35, 12, 3) \in \mathcal{S}^3$. -/
noncomputable def taxonomyWitnessQ : OpenSimplex 3 :=
  ⟨WithLp.toLp 2 ![35 / 50, 12 / 50, 3 / 50], ⟨fun i ↦ by fin_cases i <;> simp,
    by simp [Fin.sum_univ_three]; norm_num⟩⟩
/-- Exact $D = 3$ rational composition $r = \frac{1}{50}(45, 1, 4) \in \mathcal{S}^3$. -/
noncomputable def taxonomyWitnessR : OpenSimplex 3 :=
  ⟨WithLp.toLp 2 ![45 / 50, 1 / 50, 4 / 50], ⟨fun i ↦ by fin_cases i <;> simp,
    by simp [Fin.sum_univ_three]; norm_num⟩⟩

private noncomputable def binaryOpen {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : OpenSimplex 2 :=
  ⟨WithLp.toLp 2 ![s, 1 - s], ⟨fun i ↦ by fin_cases i <;> simp <;> linarith,
    by simp [Fin.sum_univ_two]⟩⟩

private lemma jsDiv_sinkEmbed_same_sink {D : ℕ} (hD : 2 ≤ D) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (u v : OpenSimplex (D - 1)) :
    jsDiv (sinkEmbed hD hs0 hs1 u).toClosedSimplex (sinkEmbed hD hs0 hs1 v).toClosedSimplex =
      (1 - s) * jsDiv u.toClosedSimplex v.toClosedSimplex := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hss : 2 * s / (s + s) = 1 := by field_simp [(add_pos hs0 hs0).ne']; ring
  rw [jsDiv_eq_half_sum_kl_open, jsDiv_eq_half_sum_kl_open, sum_fin_eq_zero_add_content hD]
  simp only [sinkEmbed_zero, sinkEmbed_content, hss, Real.log_one, mul_zero, add_zero, zero_add]
  have hterm : ∀ j : Fin (D - 1),
      (1 - s) * u.1 j * Real.log (2 * ((1 - s) * u.1 j) / ((1 - s) * u.1 j + (1 - s) * v.1 j)) +
        (1 - s) * v.1 j * Real.log (2 * ((1 - s) * v.1 j) / ((1 - s) * u.1 j + (1 - s) * v.1 j)) =
      (1 - s) * (u.1 j * Real.log (2 * u.1 j / (u.1 j + v.1 j)) +
        v.1 j * Real.log (2 * v.1 j / (u.1 j + v.1 j))) := fun j ↦ by
    have huv : 0 < u.1 j + v.1 j := add_pos (u.pos j) (v.pos j)
    rw [show 2 * ((1 - s) * u.1 j) / ((1 - s) * u.1 j + (1 - s) * v.1 j) =
        2 * u.1 j / (u.1 j + v.1 j) by field_simp [h1s.ne', huv.ne'],
      show 2 * ((1 - s) * v.1 j) / ((1 - s) * u.1 j + (1 - s) * v.1 j) =
        2 * v.1 j / (u.1 j + v.1 j) by field_simp [h1s.ne', huv.ne']]; ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

private lemma jsDiv_sinkEmbed_same_content {D : ℕ} (hD : 2 ≤ D) {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) (u : OpenSimplex (D - 1)) :
    jsDiv (sinkEmbed hD hs0 hs1 u).toClosedSimplex (sinkEmbed hD ht0 ht1 u).toClosedSimplex =
      jsDiv (binaryOpen hs0 hs1).toClosedSimplex (binaryOpen ht0 ht1).toClosedSimplex := by
  have hden : 0 < (1 - s) + (1 - t) := by linarith
  rw [jsDiv_eq_half_sum_kl_open, jsDiv_eq_half_sum_kl_open, sum_fin_eq_zero_add_content hD,
    Fin.sum_univ_two]
  simp only [sinkEmbed_zero, sinkEmbed_content, binaryOpen, Matrix.cons_val_zero,
    Matrix.cons_val_one, PiLp.toLp_apply]
  have hterm : ∀ j : Fin (D - 1),
      (1 - s) * u.1 j * Real.log (2 * ((1 - s) * u.1 j) / ((1 - s) * u.1 j + (1 - t) * u.1 j)) +
        (1 - t) * u.1 j * Real.log (2 * ((1 - t) * u.1 j) / ((1 - s) * u.1 j + (1 - t) * u.1 j)) =
      u.1 j * ((1 - s) * Real.log (2 * (1 - s) / (1 - s + (1 - t))) +
        (1 - t) * Real.log (2 * (1 - t) / (1 - s + (1 - t)))) := fun j ↦ by
    have huj : 0 < u.1 j := u.pos j
    rw [show 2 * ((1 - s) * u.1 j) / ((1 - s) * u.1 j + (1 - t) * u.1 j) =
        2 * (1 - s) / (1 - s + (1 - t)) by field_simp [huj.ne', hden.ne'],
      show 2 * ((1 - t) * u.1 j) / ((1 - s) * u.1 j + (1 - t) * u.1 j) =
        2 * (1 - t) / (1 - s + (1 - t)) by field_simp [huj.ne', hden.ne']]; ring
  simp_rw [hterm, ← Finset.sum_mul, u.sum_eq_one, one_mul]

private lemma log_8192_div_3125_lt_one : Real.log (8192 / 3125) < 1 := by
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
  have hsum : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (i.factorial : ℝ)) = 65 / 24 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  simpa using Real.log_lt_log (by norm_num) (show (8192 / 3125 : ℝ) < Real.exp 1 by linarith)

private lemma jsDiv_binary_45_15 :
    jsDiv (binaryOpen (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num)).toClosedSimplex
      (binaryOpen (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num)).toClosedSimplex =
      (1 / 5) * Real.log (8192 / 3125) := by
  rw [jsDiv_eq_half_sum_kl_open, Fin.sum_univ_two]
  simp only [binaryOpen, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have h85 := Real.log_div (by norm_num : (8 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)
  have h25 := Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)
  have hbig : Real.log (8192 / 3125) = 13 * Real.log 2 - 5 * Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (8192 : ℝ) = (2 : ℝ) ^ 13 by norm_num, show (3125 : ℝ) = (5 : ℝ) ^ 5 by norm_num,
      Real.log_pow, Real.log_pow]; norm_num
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_num
  linarith

private lemma one_div_50_le_jsDiv_binary_910_710 :
    1 / 50 ≤ jsDiv (binaryOpen (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num)).toClosedSimplex
      (binaryOpen (by norm_num : (0 : ℝ) < 7 / 10) (by norm_num)).toClosedSimplex := by
  let b9 := (binaryOpen (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num)).toClosedSimplex
  let b7 := (binaryOpen (by norm_num : (0 : ℝ) < 7 / 10) (by norm_num)).toClosedSimplex
  let μ₁ := b9.toPMF.toMeasure; let μ₂ := b7.toPMF.toMeasure
  let ν : Measure (Fin 2) := (2⁻¹ : ℝ≥0) • μ₁ + (2⁻¹ : ℝ≥0) • μ₂
  have _ : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
    rw [← ENNReal.coe_add]; norm_num⟩
  have h0_meas : MeasurableSet ({(0 : Fin 2)} : Set (Fin 2)) := MeasurableSet.singleton 0
  have hμ₁0 : μ₁.real {0} = 9 / 10 := by
    rw [measureReal_def, b9.toPMF.toMeasure_apply_singleton 0 h0_meas,
      ClosedSimplex.toReal_toPMF_apply]
    simp [b9, binaryOpen, OpenSimplex.coe_toClosedSimplex]
  have hμ₂0 : μ₂.real {0} = 7 / 10 := by
    rw [measureReal_def, b7.toPMF.toMeasure_apply_singleton 0 h0_meas,
      ClosedSimplex.toReal_toPMF_apply]
    simp [b7, binaryOpen, OpenSimplex.coe_toClosedSimplex]
  have hν0 : ν.real {0} = 4 / 5 := by
    rw [measureReal_def]
    simp only [ν, μ₁, μ₂, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
    rw [b9.toPMF.toMeasure_apply_singleton 0 h0_meas, b7.toPMF.toMeasure_apply_singleton 0 h0_meas,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ClosedSimplex.toReal_toPMF_apply, ClosedSimplex.toReal_toPMF_apply]
    simp [b9, b7, binaryOpen, OpenSimplex.coe_toClosedSimplex]; norm_num
  have hp1 := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := μ₁) (ν := ν) h0_meas
  have hp2 := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := μ₂) (ν := ν) h0_meas
  rw [hμ₁0, hν0, show (2 : ℝ) * (9 / 10 - 4 / 5) ^ 2 = 1 / 50 by norm_num] at hp1
  rw [hμ₂0, hν0, show (2 : ℝ) * (7 / 10 - 4 / 5) ^ 2 = 1 / 50 by norm_num] at hp2
  have hjs_enn : ENNReal.ofReal (1 / 50) ≤ InformationTheory.jensenShannonDiv μ₁ μ₂ := by
    rw [InformationTheory.jensenShannonDiv_def]
    calc ENNReal.ofReal (1 / 50)
      _ = ↑(2⁻¹ : ℝ≥0) * ENNReal.ofReal (1 / 50) + ↑(2⁻¹ : ℝ≥0) * ENNReal.ofReal (1 / 50) := by
          rw [← right_distrib, ← ENNReal.coe_add]; norm_num
      _ ≤ ↑(2⁻¹ : ℝ≥0) * InformationTheory.klDiv μ₁ ν +
            ↑(2⁻¹ : ℝ≥0) * InformationTheory.klDiv μ₂ ν :=
          add_le_add (mul_le_mul_right hp1 _) (mul_le_mul_right hp2 _)
  rw [jsDiv_def]
  simpa using ENNReal.toReal_mono InformationTheory.jensenShannonDiv_ne_top hjs_enn

private lemma fin3_witness_embed_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {u : OpenSimplex 2} {x : OpenSimplex 3} (hx0 : x.1 0 = s)
    (hx1 : x.1 1 = (1 - s) * u.1 0) (hx2 : x.1 2 = (1 - s) * u.1 1) :
    x = sinkEmbed (D := 3) (by omega) hs0 hs1 u := by
  ext i; fin_cases i
  · simpa [Fin.zero_eta] using hx0.trans (sinkEmbed_zero (D := 3) (by omega) hs0 hs1 u).symm
  · have hc1 : contentIdx (D := 3) (by omega) 0 = 1 := Fin.ext (by simp [val_contentIdx])
    rw [Fin.mk_one, hx1, ← hc1, sinkEmbed_content]
  · have hc2 : contentIdx (D := 3) (by omega) 1 = 2 := Fin.ext (by simp [val_contentIdx])
    change x.1 2 = (sinkEmbed (D := 3) (by omega) hs0 hs1 u).1 2
    rw [hx2, ← hc2, sinkEmbed_content]

/-- **Exact $D = 3$ witness verification** (`prop:taxonomy` (ii), `appendix.tex:2374-2379,
2477-2659`): the rational triple `((45,4,1)/50, (35,12,3)/50, (45,1,4)/50)` belongs to
`taxonomyFlipSet` and satisfies the exact dropped dissimilarities $d_{\cos}(p', r') = 9 / 17$,
$\mathrm{JS}(p', r') = \frac{1}{5} \log(8192 / 3125)$, and $d_{\mathrm{E}}(p', r') = 3\sqrt{2}/5$.
-/
theorem taxonomyWitness_mem_taxonomyFlipSet :
    (taxonomyWitnessP, taxonomyWitnessQ, taxonomyWitnessR) ∈
        taxonomyFlipSet (D := 3) (by omega) ∧
      cosineDist (sinkDrop (by omega) taxonomyWitnessP).1
          (sinkDrop (by omega) taxonomyWitnessR).1 = 9 / 17 ∧
      jsDiv (sinkDrop (by omega) taxonomyWitnessP).toClosedSimplex
          (sinkDrop (by omega) taxonomyWitnessR).toClosedSimplex =
        (1 / 5) * Real.log (8192 / 3125) ∧
      euclidDist (sinkDrop (by omega) taxonomyWitnessP).1
          (sinkDrop (by omega) taxonomyWitnessR).1 = 3 * Real.sqrt 2 / 5 := by
  let hD : 2 ≤ 3 := by omega
  let πp := binaryOpen (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num)
  let πm := binaryOpen (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num)
  have hp_eq := fin3_witness_embed_eq (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num)
    (u := πp) (x := taxonomyWitnessP) (by simp [taxonomyWitnessP]; norm_num)
    (by simp [taxonomyWitnessP, πp, binaryOpen]; norm_num)
    (by simp [taxonomyWitnessP, πp, binaryOpen]; norm_num)
  have hq_eq := fin3_witness_embed_eq (by norm_num : (0 : ℝ) < 7 / 10) (by norm_num)
    (u := πp) (x := taxonomyWitnessQ) (by simp [taxonomyWitnessQ]; norm_num)
    (by simp [taxonomyWitnessQ, πp, binaryOpen]; norm_num)
    (by simp [taxonomyWitnessQ, πp, binaryOpen]; norm_num)
  have hr_eq := fin3_witness_embed_eq (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num)
    (u := πm) (x := taxonomyWitnessR) (by simp [taxonomyWitnessR]; norm_num)
    (by simp [taxonomyWitnessR, πm, binaryOpen]; norm_num)
    (by simp [taxonomyWitnessR, πm, binaryOpen]; norm_num)
  have hdp : sinkDrop hD taxonomyWitnessP = πp := by rw [hp_eq, sinkDrop_sinkEmbed]
  have hdq : sinkDrop hD taxonomyWitnessQ = πp := by rw [hq_eq, sinkDrop_sinkEmbed]
  have hdr : sinkDrop hD taxonomyWitnessR = πm := by rw [hr_eq, sinkDrop_sinkEmbed]
  have hcos_drop : cosineDist πp.1 πm.1 = 9 / 17 := by
    have hn1 : ‖πp.1‖ = Real.sqrt (17 / 25) := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [πp, binaryOpen, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hn2 : ‖πm.1‖ = Real.sqrt (17 / 25) := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [πm, binaryOpen, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [cosineDist_def, cosineSim_def, hn1, hn2, Real.mul_self_sqrt (by norm_num),
      PiLp.inner_apply, Fin.sum_univ_two]
    simp [πp, πm, binaryOpen]; norm_num
  have hjs_drop : jsDiv πp.toClosedSimplex πm.toClosedSimplex =
      (1 / 5) * Real.log (8192 / 3125) := jsDiv_binary_45_15
  have heuc_drop : euclidDist πp.1 πm.1 = 3 * Real.sqrt 2 / 5 := by
    have hsq : euclidDist πp.1 πm.1 ^ 2 = (3 * Real.sqrt 2 / 5) ^ 2 := by
      rw [euclidDist_sq, Fin.sum_univ_two, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      simp [πp, πm, binaryOpen]; norm_num
    have hnn : 0 ≤ euclidDist πp.1 πm.1 := by rw [euclidDist_def]; exact norm_nonneg _
    nlinarith [Real.sqrt_nonneg 2]
  have heuc02 : IsUniqueClosestPair02 (fun x y : OpenSimplex 3 ↦ euclidDist x.1 y.1)
      taxonomyWitnessP taxonomyWitnessQ taxonomyWitnessR := by
    have hpr : euclidDist taxonomyWitnessP.1 taxonomyWitnessR.1 ^ 2 = 18 / 2500 := by
      rw [euclidDist_sq, Fin.sum_univ_three]; simp [taxonomyWitnessP, taxonomyWitnessR]; norm_num
    have hpq : euclidDist taxonomyWitnessP.1 taxonomyWitnessQ.1 ^ 2 = 168 / 2500 := by
      rw [euclidDist_sq, Fin.sum_univ_three]; simp [taxonomyWitnessP, taxonomyWitnessQ]; norm_num
    have hqr : euclidDist taxonomyWitnessQ.1 taxonomyWitnessR.1 ^ 2 = 222 / 2500 := by
      rw [euclidDist_sq, Fin.sum_univ_three]; simp [taxonomyWitnessQ, taxonomyWitnessR]; norm_num
    have hnn : ∀ x y : OpenSimplex 3, 0 ≤ euclidDist x.1 y.1 :=
      fun x y ↦ by rw [euclidDist_def]; exact norm_nonneg _
    exact (isUniqueClosestPair02_iff _ _ _ _).mpr
      ⟨by nlinarith [hnn taxonomyWitnessP taxonomyWitnessR,
          hnn taxonomyWitnessP taxonomyWitnessQ],
       by nlinarith [hnn taxonomyWitnessP taxonomyWitnessR,
          hnn taxonomyWitnessQ taxonomyWitnessR]⟩
  have hcos02 : IsUniqueClosestPair02 (fun x y : OpenSimplex 3 ↦ cosineDist x.1 y.1)
      taxonomyWitnessP taxonomyWitnessQ taxonomyWitnessR := by
    have hn3 : ∀ x : OpenSimplex 3, ‖x.1‖ = Real.sqrt (∑ i : Fin 3, (x.1 i) ^ 2) := fun x ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    have hnp : ‖taxonomyWitnessP.1‖ = Real.sqrt (2042 / 2500) := by
      rw [hn3, Fin.sum_univ_three]; congr 1; simp [taxonomyWitnessP]; norm_num
    have hnq : ‖taxonomyWitnessQ.1‖ = Real.sqrt (1378 / 2500) := by
      rw [hn3, Fin.sum_univ_three]; congr 1; simp [taxonomyWitnessQ]; norm_num
    have hnr : ‖taxonomyWitnessR.1‖ = Real.sqrt (2042 / 2500) := by
      rw [hn3, Fin.sum_univ_three]; congr 1; simp [taxonomyWitnessR]; norm_num
    have hpr : cosineSim taxonomyWitnessP.1 taxonomyWitnessR.1 = 2033 / 2042 := by
      rw [cosineSim_def, hnp, hnr, Real.mul_self_sqrt (by norm_num), PiLp.inner_apply,
        Fin.sum_univ_three]; simp [taxonomyWitnessP, taxonomyWitnessR]; norm_num
    have hpq : cosineSim taxonomyWitnessP.1 taxonomyWitnessQ.1 =
        (1626 / 2500) / (Real.sqrt (2042 / 2500) * Real.sqrt (1378 / 2500)) := by
      rw [cosineSim_def, hnp, hnq, PiLp.inner_apply, Fin.sum_univ_three]
      simp [taxonomyWitnessP, taxonomyWitnessQ]; norm_num
    have hqr : cosineSim taxonomyWitnessQ.1 taxonomyWitnessR.1 =
        (1599 / 2500) / (Real.sqrt (2042 / 2500) * Real.sqrt (1378 / 2500)) := by
      rw [cosineSim_def, hnq, hnr, mul_comm (Real.sqrt (1378 / 2500)), PiLp.inner_apply,
        Fin.sum_univ_three]; simp [taxonomyWitnessQ, taxonomyWitnessR]; norm_num
    have hqr_lt_pq : cosineSim taxonomyWitnessQ.1 taxonomyWitnessR.1 <
        cosineSim taxonomyWitnessP.1 taxonomyWitnessQ.1 := by
      rw [hqr, hpq]; exact div_lt_div_of_pos_right (by norm_num) (by positivity)
    have hpq_lt_pr : cosineSim taxonomyWitnessP.1 taxonomyWitnessQ.1 <
        cosineSim taxonomyWitnessP.1 taxonomyWitnessR.1 := by
      have hsq : cosineSim taxonomyWitnessP.1 taxonomyWitnessQ.1 ^ 2 < (2033 / 2042 : ℝ) ^ 2 := by
        rw [hpq, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hpr]; nlinarith [show 0 ≤ cosineSim taxonomyWitnessP.1 taxonomyWitnessQ.1 by
        rw [hpq]; positivity]
    rw [isUniqueClosestPair02_iff, cosineDist_def, cosineDist_def, cosineDist_def]
    exact ⟨by linarith, by linarith⟩
  have hjs02 : IsUniqueClosestPair02
      (fun x y : OpenSimplex 3 ↦ jsDiv x.toClosedSimplex y.toClosedSimplex)
      taxonomyWitnessP taxonomyWitnessQ taxonomyWitnessR := by
    have hpr : jsDiv taxonomyWitnessP.toClosedSimplex
        taxonomyWitnessR.toClosedSimplex < 1 / 50 := by
      rw [hp_eq, hr_eq, jsDiv_sinkEmbed_same_sink, hjs_drop]; linarith [log_8192_div_3125_lt_one]
    let cg : Fin 3 → Fin 2 := fun i ↦ if i.1 = 0 then 0 else 1
    let b9 := (binaryOpen (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num)).toClosedSimplex
    let b7 := (binaryOpen (by norm_num : (0 : ℝ) < 7 / 10) (by norm_num)).toClosedSimplex
    have hpq_eq : jsDiv taxonomyWitnessP.toClosedSimplex taxonomyWitnessQ.toClosedSimplex =
        jsDiv b9 b7 := by rw [hp_eq, hq_eq, jsDiv_sinkEmbed_same_content]
    have hpq : 1 / 50 ≤
        jsDiv taxonomyWitnessP.toClosedSimplex taxonomyWitnessQ.toClosedSimplex :=
      hpq_eq ▸ one_div_50_le_jsDiv_binary_910_710
    have hmap : ∀ (w : OpenSimplex 3) (b : ClosedSimplex 2),
        w.1 0 = b.1 0 → w.1 1 + w.1 2 = b.1 1 →
        w.toClosedSimplex.toPMF.toMeasure.map cg = b.toPMF.toMeasure := by
      intro w b h0 h12
      rw [PMF.toMeasure_map (f := cg) w.toClosedSimplex.toPMF (measurable_of_finite cg)]
      congr 1; ext j
      refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ j) (PMF.apply_ne_top _ j)).mp ?_
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun i _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]),
        Fin.sum_univ_three, ClosedSimplex.toReal_toPMF_apply]
      fin_cases j
      · simpa [cg, ClosedSimplex.toReal_toPMF_apply, OpenSimplex.coe_toClosedSimplex] using h0
      · simpa [cg, ClosedSimplex.toReal_toPMF_apply, OpenSimplex.coe_toClosedSimplex] using h12
    have hmap_q := hmap taxonomyWitnessQ b7
      (by simp [taxonomyWitnessQ, b7, binaryOpen, OpenSimplex.coe_toClosedSimplex]; norm_num)
      (by simp [taxonomyWitnessQ, b7, binaryOpen, OpenSimplex.coe_toClosedSimplex]; norm_num)
    have hmap_r := hmap taxonomyWitnessR b9
      (by simp [taxonomyWitnessR, b9, binaryOpen, OpenSimplex.coe_toClosedSimplex]; norm_num)
      (by simp [taxonomyWitnessR, b9, binaryOpen, OpenSimplex.coe_toClosedSimplex]; norm_num)
    have hdpi : jsDiv b9 b7 ≤
        jsDiv taxonomyWitnessQ.toClosedSimplex taxonomyWitnessR.toClosedSimplex := by
      have hle := InformationTheory.jensenShannonDiv_map_le
        (μ := taxonomyWitnessQ.toClosedSimplex.toPMF.toMeasure)
        (ν := taxonomyWitnessR.toClosedSimplex.toPMF.toMeasure) (measurable_of_finite cg)
      rw [hmap_q, hmap_r, InformationTheory.jensenShannonDiv_comm] at hle
      rw [jsDiv_def, jsDiv_def]
      exact ENNReal.toReal_mono InformationTheory.jensenShannonDiv_ne_top hle
    exact ⟨lt_of_lt_of_le hpr hpq, lt_of_lt_of_le hpr (hpq.trans (hpq_eq.trans_le hdpi))⟩
  have hlog_pos : 0 < (1 / 5 : ℝ) * Real.log (8192 / 3125) :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have heuc_pos : 0 < 3 * Real.sqrt 2 / 5 := by positivity
  refine ⟨(mem_taxonomyFlipSet_iff hD).mpr ⟨hcos02, ?_, hjs02, ?_, heuc02, ?_⟩,
    by rw [hdp, hdr, hcos_drop], by rw [hdp, hdr, hjs_drop], by rw [hdp, hdr, heuc_drop]⟩
  · rw [hdp, hdq, hdr, isUniqueClosestPair01_iff, cosineDist_self πp.val_ne_zero, hcos_drop]
    norm_num
  · rw [hdp, hdq, hdr, isUniqueClosestPair01_iff, jsDiv_self, hjs_drop]
    exact ⟨hlog_pos, hlog_pos⟩
  · rw [hdp, hdq, hdr, isUniqueClosestPair01_iff, show euclidDist πp.1 πp.1 = 0 by
      simp [euclidDist_def], heuc_drop]
    exact ⟨heuc_pos, heuc_pos⟩

end Papers.arxiv_2608_14712
end
