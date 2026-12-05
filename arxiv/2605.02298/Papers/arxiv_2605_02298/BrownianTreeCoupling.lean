module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Maga, "On the approximation of
   permutons", arXiv:2605.02298 (v1), https://arxiv.org/abs/2605.02298. Original paper copyright
   (c) 2026 Balázs Maga, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Permuton.Maazoun
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.Probability.Distributions.Dirichlet.Moments

/-!
# Maazoun Binary-Tree Coupling and Subsquare Localization for Brownian Separable Permutons

This module constructs the infinite binary-tree Maazoun self-similar coupling and almost-sure
subsquare localization for the biased Brownian separable permuton `μ^p` (`p : unitInterval`) from
Section 6 of Balázs Maga, *"On the approximation of permutons"*, `arXiv:2605.02298v1`:

1. **Distributional self-similarity**: exports Maazoun's three-piece rescaling invariance for
   `ProbabilityTheory.biasedBrownianSeparablePermutonLaw p`.
2. **Infinite binary-tree square coupling (under standard Lean axioms from Maazoun's
   self-similarity)**: constructs the i.i.d. innovation space `TreeSpace` over finite binary words
   `List Bool` (`treeMeasure p`), recursive subsquares `treeSquare ω w` of side length
   `treeSide ω w`, finite-depth approximations `approxTreePermuton ω N` and coupled random-leaf
   permutons `coupledTreePermuton ω ξ N` (each having exact law
   `biasedBrownianSeparablePermutonLaw p`), proves `∫ ω, ∑_{|w| = N} treeSide ω w = (2 / 3) ^ N`,
   and constructs the measurable almost-sure weak limit `limitTreePermuton ω : Permuton` with exact
   law `biasedBrownianSeparablePermutonLaw p` and exact vertical-strip localization on every
   `treeSquare ω w`.

## Main declarations

* `Papers.«arxiv-2605.02298».maazoun_self_similarity`,
  `Papers.«arxiv-2605.02298».hasLaw_maazoun_self_similarity`: distributional self-similarity of
  `biasedBrownianSeparablePermutonLaw p`.
* `Papers.«arxiv-2605.02298».NodeInnovation`, `Papers.«arxiv-2605.02298».nodeMeasure`,
  `Papers.«arxiv-2605.02298».TreeSpace`, `Papers.«arxiv-2605.02298».treeMeasure`,
  `Papers.«arxiv-2605.02298».wordsOfLength`, `Papers.«arxiv-2605.02298».treeSide`,
  `Papers.«arxiv-2605.02298».treeLeft`, `Papers.«arxiv-2605.02298».treeRight`,
  `Papers.«arxiv-2605.02298».treeBottom`, `Papers.«arxiv-2605.02298».treeTop`,
  `Papers.«arxiv-2605.02298».treeSquare`, `Papers.«arxiv-2605.02298».approxTreePermuton`,
  `Papers.«arxiv-2605.02298».coupledTreePermuton`, `Papers.«arxiv-2605.02298».limitTreePermuton`:
  infinite binary-tree square coupling and limit permuton.
* `Papers.«arxiv-2605.02298».hasLaw_coupledTreePermuton`,
  `Papers.«arxiv-2605.02298».integral_sum_treeSide_wordsOfLength`,
  `Papers.«arxiv-2605.02298».hasLaw_limitTreePermuton`,
  `Papers.«arxiv-2605.02298».ae_limitTreePermuton_subsquares`: exact laws, `(2 / 3) ^ N` side-sum
  moment decay, and almost-sure subsquare localization for `limitTreePermuton`.

## Source correspondence

* Section 6, Theorem 6.1 (`\label{thm:maazoun}`): `maazoun_self_similarity`,
  `hasLaw_maazoun_self_similarity`.
* Section 6, recursive subsquare coupling (`Q_{i_1, ..., i_n}`): `nodeMeasure`, `treeMeasure`,
  `treeSquare`, `approxTreePermuton`, `coupledTreePermuton`, `limitTreePermuton`,
  `hasLaw_limitTreePermuton`, `ae_limitTreePermuton_subsquares`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2605_02298

/-! ### 1. Topological and Borel Instances on `Permuton` and Distributional Self-Similarity -/

private instance : SecondCountableTopology Permuton :=
  Permuton.isClosedEmbedding_toProbMeasure.isInducing.secondCountableTopology

private instance : PseudoMetrizableSpace Permuton :=
  let _ : PseudoMetricSpace (ProbabilityMeasure (ℝ × ℝ)) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure (ℝ × ℝ))
  let _ : PseudoMetricSpace Permuton :=
    PseudoMetricSpace.induced Permuton.toProbMeasure inferInstance
  inferInstance

private lemma measurableSpace_permuton_eq_comap :
    Permuton.instMeasurableSpace =
      MeasurableSpace.comap Permuton.toProbMeasure inferInstance := by
  have hm1 : Measurable Permuton.toProbMeasure := by
    rw [show Permuton.toProbMeasure = fun ν : Permuton ↦ ⟨ν.toMeasure, inferInstance⟩ from
      funext fun ν ↦ Subtype.ext (Permuton.toMeasure_toProbMeasure ν)]
    exact Permuton.measurable_toMeasure.subtype_mk
  have hid : @Measurable Permuton Permuton
      (MeasurableSpace.comap Permuton.toProbMeasure inferInstance)
      Permuton.instMeasurableSpace _root_.id := by
    rw [@Permuton.measurable_iff Permuton
      (MeasurableSpace.comap Permuton.toProbMeasure inferInstance)]
    change @Measurable Permuton (Measure (ℝ × ℝ))
      (MeasurableSpace.comap Permuton.toProbMeasure inferInstance) _ Permuton.toMeasure
    rw [show Permuton.toMeasure = Subtype.val ∘ Permuton.toProbMeasure from
      funext fun ν ↦ (Permuton.toMeasure_toProbMeasure ν).symm]
    exact @Measurable.comp _ _ _ (MeasurableSpace.comap Permuton.toProbMeasure inferInstance) _ _
      _ _ measurable_subtype_coe ((@measurable_iff_comap_le _ _
        (MeasurableSpace.comap Permuton.toProbMeasure inferInstance) _ _).mpr le_rfl)
  exact le_antisymm (MeasurableSpace.comap_id.symm.trans_le hid.comap_le) hm1.comap_le

private instance : BorelSpace Permuton :=
  Permuton.isClosedEmbedding_toProbMeasure.isInducing.borelSpace_probabilityMeasure
    measurableSpace_permuton_eq_comap

/-- Maazoun's three-piece distributional self-similarity identity for the biased Brownian separable
permuton law `biasedBrownianSeparablePermutonLaw p`. -/
theorem maazoun_self_similarity (p : unitInterval) :
    maazounTransformLaw p (biasedBrownianSeparablePermutonLaw p) =
      biasedBrownianSeparablePermutonLaw p :=
  maazoun_self_similar_biasedBrownianSeparable p

/-- Random-variable `HasLaw` formulation of Maazoun's distributional self-similarity for the biased
Brownian separable permuton law `biasedBrownianSeparablePermutonLaw p`. -/
theorem hasLaw_maazoun_self_similarity (p : unitInterval) :
    HasLaw
      (fun s : EuclideanSpace ℝ (Fin 3) ×
          ((Permuton × (ℝ × ℝ)) × (Permuton × (Permuton × Bool))) ↦
        maazounRescalePermuton s.1.ofLp s.2.1.2 s.2.2.2.2 s.2.1.1 s.2.2.1 s.2.2.2.1)
      (biasedBrownianSeparablePermutonLaw p)
      (maazounSourceMeasure p (biasedBrownianSeparablePermutonLaw p)) :=
  hasLaw_maazounRescale_biasedBrownianSeparable p

/-! ### 2. Infinite Binary-Tree Innovation Space and Recursive Subsquares -/

/-- Single-node innovation tuple `(Δ, ((μ₀, (X₀, Y₀)), β))` for the recursive Maazoun tree. -/
abbrev NodeInnovation : Type :=
  EuclideanSpace ℝ (Fin 3) × ((Permuton × (ℝ × ℝ)) × Bool)

/-- Single-node innovation probability law `Dirichlet(1/2, 1/2, 1/2) ⊗ ((μ^p ⊗ₘ sampleKernel) ⊗
Bernoulli(p))` on `NodeInnovation`. -/
def nodeMeasure (p : unitInterval) : Measure NodeInnovation :=
  (TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ))).prod
    (((biasedBrownianSeparablePermutonLaw p) ⊗ₘ Permuton.sampleKernel).prod
      (bernoulliSignMeasure p))

/-- Definitional unfolding of `nodeMeasure`. -/
theorem nodeMeasure_def (p : unitInterval) :
    nodeMeasure p =
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ))).prod
        (((biasedBrownianSeparablePermutonLaw p) ⊗ₘ Permuton.sampleKernel).prod
          (bernoulliSignMeasure p)) := by rfl

private instance instIsProbabilityMeasureDirichletHalf :
    IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ))) :=
  TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (fun _ ↦ by norm_num)

/-- `nodeMeasure p` is a probability measure for every `p : unitInterval`. -/
instance instIsProbabilityMeasureNodeMeasure (p : unitInterval) :
    IsProbabilityMeasure (nodeMeasure p) := by
  rw [nodeMeasure_def]; infer_instance

/-- Infinite binary-tree innovation configuration space indexed by finite words `List Bool`. -/
abbrev TreeSpace : Type :=
  List Bool → NodeInnovation

/-- Product innovation probability law on `TreeSpace = List Bool → NodeInnovation`. -/
def treeMeasure (p : unitInterval) : Measure TreeSpace :=
  Measure.infinitePi (fun _ : List Bool ↦ nodeMeasure p)

/-- Definitional unfolding of `treeMeasure`. -/
theorem treeMeasure_def (p : unitInterval) :
    treeMeasure p = Measure.infinitePi (fun _ : List Bool ↦ nodeMeasure p) := by rfl

/-- `treeMeasure p` is a probability measure on `TreeSpace`. -/
instance instIsProbabilityMeasureTreeMeasure (p : unitInterval) :
    IsProbabilityMeasure (treeMeasure p) := by
  rw [treeMeasure_def]; infer_instance

private def subtree (ω : TreeSpace) (v : List Bool) : TreeSpace :=
  fun u ↦ ω (v ++ u)

private lemma measurable_subtree (v : List Bool) : Measurable fun ω : TreeSpace ↦ subtree ω v :=
  Measurable.of_eval fun u ↦ measurable_pi_apply (v ++ u)

private def IsValidNode (s : NodeInnovation) : Prop :=
  (∀ i : Fin 3, 0 < s.1 i) ∧
    (∑ i : Fin 3, s.1 i = 1) ∧
    s.2.1.2 ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1

private lemma IsValidNode.nonneg {s : NodeInnovation} (hs : IsValidNode s) (i : Fin 3) :
    0 ≤ s.1.ofLp i :=
  (hs.1 i).le

private lemma IsValidNode.mem_Icc {s : NodeInnovation} (hs : IsValidNode s) :
    s.2.1.2 ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
  ⟨Set.Ioo_subset_Icc_self hs.2.2.1, Set.Ioo_subset_Icc_self hs.2.2.2⟩

private lemma measurableSet_isValidNode : MeasurableSet {s : NodeInnovation | IsValidNode s} := by
  have hm_lp : Measurable (fun s : NodeInnovation ↦ s.1.ofLp) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).continuous.measurable.comp measurable_fst
  have h1 : MeasurableSet {s : NodeInnovation | ∀ i : Fin 3, 0 < s.1 i} := by
    rw [show {s : NodeInnovation | ∀ i : Fin 3, 0 < s.1 i} =
        ⋂ i : Fin 3, {s : NodeInnovation | 0 < s.1.ofLp i} by ext; simp]
    exact .iInter fun i ↦ measurableSet_Ioi.preimage ((measurable_pi_apply i).comp hm_lp)
  have h2 : MeasurableSet {s : NodeInnovation | ∑ i : Fin 3, s.1 i = 1} :=
    (measurableSet_singleton (1 : ℝ)).preimage
      (Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).comp hm_lp)
  have h3 : MeasurableSet {s : NodeInnovation | s.2.1.2 ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1} :=
    (measurableSet_Ioo.prod measurableSet_Ioo).preimage
      (measurable_snd.comp (measurable_fst.comp measurable_snd))
  exact h1.inter (h2.inter h3)

private lemma ae_isValidNode_nodeMeasure (p : unitInterval) :
    ∀ᵐ s ∂nodeMeasure p, IsValidNode s := by
  have hz : ∀ᵐ q ∂(biasedBrownianSeparablePermutonLaw p ⊗ₘ Permuton.sampleKernel),
      q.2 ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
    refine Measure.ae_compProd_of_ae_ae
      ((measurableSet_Ioo.prod measurableSet_Ioo).preimage measurable_snd) ?_
    exact .of_forall fun μ ↦ by rw [Permuton.sampleKernel_apply]; exact μ.ae_mem_Ioo
  rw [nodeMeasure_def]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae TauCeti.Probability.ae_pos_dirichletMeasure,
    Measure.quasiMeasurePreserving_fst.ae TauCeti.Probability.ae_sum_eq_one_dirichletMeasure,
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hz)]
    with s hpos hsum hmem
  exact ⟨hpos, hsum, hmem⟩

private lemma ae_forall_isValidNode_treeMeasure (p : unitInterval) :
    ∀ᵐ ω ∂treeMeasure p, ∀ w : List Bool, IsValidNode (ω w) := by
  rw [ae_all_iff]
  intro w
  have hmp : MeasurePreserving (Function.eval w) (treeMeasure p) (nodeMeasure p) := by
    rw [treeMeasure_def]; exact measurePreserving_eval_infinitePi _ w
  exact hmp.quasiMeasurePreserving.ae (ae_isValidNode_nodeMeasure p)

/-- Under `nodeMeasure p`, the pair `(Δ, X₀)` has product law
`Dirichlet(1/2, 1/2, 1/2) ⊗ unitUniformMeasure`. -/
theorem map_delta_fstSample_nodeMeasure (p : unitInterval) :
    (nodeMeasure p).map (fun s ↦ (s.1, s.2.1.2.1)) =
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ))).prod
        unitUniformMeasure := by
  have hm_proj : Measurable (fun r : (Permuton × (ℝ × ℝ)) × Bool ↦ r.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hcomp : (fun s : NodeInnovation ↦ (s.1, s.2.1.2.1)) =
      Prod.map _root_.id (fun r ↦ r.1.2.1) := rfl
  rw [nodeMeasure_def, hcomp, ← Measure.map_prod_map _ _ measurable_id hm_proj, Measure.map_id]
  congr 1
  have hcomp2 : (fun r : (Permuton × (ℝ × ℝ)) × Bool ↦ r.1.2.1) =
      (fun q : Permuton × (ℝ × ℝ) ↦ q.2.1) ∘ Prod.fst := rfl
  rw [hcomp2, ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul, Permuton.map_compProd_sampleKernel_fst]

/-- Finite set of all binary words `w : List Bool` of length `N`. -/
def wordsOfLength : ℕ → Finset (List Bool)
  | 0 => {[]}
  | N + 1 =>
    (wordsOfLength N).biUnion fun u ↦ {false :: u, true :: u}

/-- Definitional unfolding of `wordsOfLength` at `0`. -/
@[simp, grind =]
theorem wordsOfLength_zero : wordsOfLength 0 = {[]} := by rfl

/-- Membership characterization for `wordsOfLength N`. -/
@[simp, grind =]
theorem mem_wordsOfLength {N : ℕ} {w : List Bool} :
    w ∈ wordsOfLength N ↔ w.length = N := by
  induction N generalizing w with
  | zero => simp [wordsOfLength]
  | succ N ih =>
    simp only [wordsOfLength, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨by rintro ⟨u, hu, rfl | rfl⟩ <;> simp [ih.mp hu], fun hlen ↦ ?_⟩
    cases w with
    | nil => simp at hlen
    | cons b u =>
      refine ⟨u, ih.mpr (by simpa using hlen), ?_⟩; cases b <;> simp

/-- There are `2 ^ N` binary words of length `N`. -/
@[simp]
theorem card_wordsOfLength (N : ℕ) : (wordsOfLength N).card = 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [wordsOfLength, Finset.card_biUnion]
    · simp only [Finset.mem_singleton, List.cons.injEq, Bool.false_eq_true, false_and,
        not_false_eq_true, Finset.card_insert_of_notMem, Finset.card_singleton, Finset.sum_const,
        smul_eq_mul, ih]; ring
    · intro u₁ _ u₂ _ hne
      simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
      rintro w (rfl | rfl) (h | h) <;> cases h <;> exact hne rfl

private lemma sum_wordsOfLength_succ {M : Type*} [AddCommMonoid M] (N : ℕ) (f : List Bool → M) :
    ∑ w ∈ wordsOfLength (N + 1), f w =
      (∑ u ∈ wordsOfLength N, f (false :: u)) + (∑ u ∈ wordsOfLength N, f (true :: u)) := by
  rw [wordsOfLength, Finset.sum_biUnion]
  · simp only [Finset.mem_singleton, List.cons.injEq, Bool.false_eq_true, false_and,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Finset.sum_add_distrib]
  · intro u₁ _ u₂ _ hne
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    rintro w (rfl | rfl) (h | h) <;> cases h <;> exact hne rfl

private def childScale (s : NodeInnovation) (b : Bool) : ℝ := by
  classical exact if IsValidNode s then (if b then s.1 2 else s.1 1) else 0

private def childShiftX (s : NodeInnovation) (b : Bool) : ℝ := by
  classical exact if IsValidNode s then
    (if b then s.1 0 * s.2.1.2.1 + s.1 1 else s.1 0 * s.2.1.2.1) else 0

private def childShiftY (s : NodeInnovation) (b : Bool) : ℝ := by
  classical exact if IsValidNode s then
    (if b then s.1 0 * s.2.1.2.2 + s.1 1 * (if s.2.2 then 0 else 1)
     else s.1 0 * s.2.1.2.2 + s.1 2 * (if s.2.2 then 1 else 0)) else 0

private lemma childScale_mem_Icc (s : NodeInnovation) (b : Bool) :
    childScale s b ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold childScale
  split_ifs with hv hb
  · have hsum3 : s.1 0 + s.1 1 + s.1 2 = 1 := by simpa [Fin.sum_univ_three] using hv.2.1
    exact ⟨(hv.1 2).le, by linarith [hv.1 0, hv.1 1]⟩
  · have hsum3 : s.1 0 + s.1 1 + s.1 2 = 1 := by simpa [Fin.sum_univ_three] using hv.2.1
    exact ⟨(hv.1 1).le, by linarith [hv.1 0, hv.1 2]⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma childScale_pos {s : NodeInnovation} (hs : IsValidNode s) (b : Bool) :
    0 < childScale s b := by
  classical
  simp only [childScale, hs, ↓reduceIte]
  cases b <;> simp [hs.1 1, hs.1 2]

private lemma measurable_childScale (b : Bool) : Measurable fun s ↦ childScale s b := by
  classical
  have hm : Measurable (fun s : NodeInnovation ↦ if b then s.1.ofLp 2 else s.1.ofLp 1) := by
    cases b <;> exact (measurable_pi_apply _).comp
      ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.measurable.comp measurable_fst)
  have heq : (fun s ↦ childScale s b) =
      Set.piecewise {s | IsValidNode s} (fun s ↦ if b then s.1.ofLp 2 else s.1.ofLp 1)
        (fun _ ↦ 0) := by
    funext s; simp [childScale, Set.piecewise]
  rw [heq]
  exact Measurable.piecewise measurableSet_isValidNode hm measurable_const

/-- Side length `s_w` of the recursive Maazoun square `treeSquare ω w` at word `w : List Bool`. -/
def treeSide (ω : TreeSpace) : List Bool → ℝ
  | [] => 1
  | b :: u => childScale (ω []) b * treeSide (subtree ω [b]) u

/-- Definitional unfolding of `treeSide` at the root `[]`. -/
@[simp, grind =]
theorem treeSide_nil (ω : TreeSpace) : treeSide ω [] = 1 := by rfl

private lemma treeSide_cons (ω : TreeSpace) (b : Bool) (u : List Bool) :
    treeSide ω (b :: u) = childScale (ω []) b * treeSide (subtree ω [b]) u := rfl

/-- Left horizontal endpoint `a_w` of the recursive Maazoun square `treeSquare ω w`. -/
def treeLeft (ω : TreeSpace) : List Bool → ℝ
  | [] => 0
  | b :: u => childShiftX (ω []) b + childScale (ω []) b * treeLeft (subtree ω [b]) u

/-- Definitional unfolding of `treeLeft` at `[]`. -/
@[simp, grind =]
theorem treeLeft_nil (ω : TreeSpace) : treeLeft ω [] = 0 := by rfl

private lemma treeLeft_cons (ω : TreeSpace) (b : Bool) (u : List Bool) :
    treeLeft ω (b :: u) =
      childShiftX (ω []) b + childScale (ω []) b * treeLeft (subtree ω [b]) u := rfl

/-- Right horizontal endpoint `b_w = a_w + s_w` of `treeSquare ω w`. -/
def treeRight (ω : TreeSpace) (w : List Bool) : ℝ :=
  treeLeft ω w + treeSide ω w

/-- Definitional unfolding of `treeRight`. -/
@[simp, grind =]
theorem treeRight_def (ω : TreeSpace) (w : List Bool) :
    treeRight ω w = treeLeft ω w + treeSide ω w := by rfl

/-- Bottom vertical endpoint `c_w` of the recursive Maazoun square `treeSquare ω w`. -/
def treeBottom (ω : TreeSpace) : List Bool → ℝ
  | [] => 0
  | b :: u => childShiftY (ω []) b + childScale (ω []) b * treeBottom (subtree ω [b]) u

/-- Definitional unfolding of `treeBottom` at `[]`. -/
@[simp, grind =]
theorem treeBottom_nil (ω : TreeSpace) : treeBottom ω [] = 0 := by rfl

private lemma treeBottom_cons (ω : TreeSpace) (b : Bool) (u : List Bool) :
    treeBottom ω (b :: u) =
      childShiftY (ω []) b + childScale (ω []) b * treeBottom (subtree ω [b]) u := rfl

/-- Top vertical endpoint `d_w = c_w + s_w` of `treeSquare ω w`. -/
def treeTop (ω : TreeSpace) (w : List Bool) : ℝ :=
  treeBottom ω w + treeSide ω w

/-- Definitional unfolding of `treeTop`. -/
@[simp, grind =]
theorem treeTop_def (ω : TreeSpace) (w : List Bool) :
    treeTop ω w = treeBottom ω w + treeSide ω w := by rfl

/-- Recursive Maazoun square `treeSquare ω w = [a_w, b_w] ×ˢ [c_w, d_w] ⊆ [0, 1] × [0, 1]`
associated with finite binary word `w : List Bool`. -/
def treeSquare (ω : TreeSpace) (w : List Bool) : Set (ℝ × ℝ) :=
  Set.Icc (treeLeft ω w) (treeRight ω w) ×ˢ Set.Icc (treeBottom ω w) (treeTop ω w)

/-- Definitional unfolding of `treeSquare`. -/
theorem treeSquare_def (ω : TreeSpace) (w : List Bool) :
    treeSquare ω w =
      Set.Icc (treeLeft ω w) (treeRight ω w) ×ˢ Set.Icc (treeBottom ω w) (treeTop ω w) := by rfl

/-- At the root `[]`, `treeSquare ω []` is the unit square `[0, 1] × [0, 1]`. -/
@[simp, grind =]
theorem treeSquare_nil (ω : TreeSpace) :
    treeSquare ω [] = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  simp [treeSquare_def]

private lemma treeSide_append_singleton (ω : TreeSpace) (w : List Bool) (b : Bool) :
    treeSide ω (w ++ [b]) = treeSide ω w * childScale (ω w) b := by
  induction w generalizing ω with
  | nil => simp [treeSide_cons]
  | cons a u ih =>
    rw [List.cons_append, treeSide_cons, ih (subtree ω [a]), treeSide_cons]
    simp [subtree, mul_assoc]

private lemma treeLeft_append_singleton (ω : TreeSpace) (w : List Bool) (b : Bool) :
    treeLeft ω (w ++ [b]) = treeLeft ω w + treeSide ω w * childShiftX (ω w) b := by
  induction w generalizing ω with
  | nil => simp [treeLeft_cons]
  | cons a u ih =>
    rw [List.cons_append, treeLeft_cons, ih (subtree ω [a]), treeLeft_cons, treeSide_cons]
    dsimp only [subtree]; rw [List.singleton_append]; ring

private lemma treeBottom_append_singleton (ω : TreeSpace) (w : List Bool) (b : Bool) :
    treeBottom ω (w ++ [b]) = treeBottom ω w + treeSide ω w * childShiftY (ω w) b := by
  induction w generalizing ω with
  | nil => simp [treeBottom_cons]
  | cons a u ih =>
    rw [List.cons_append, treeBottom_cons, ih (subtree ω [a]), treeBottom_cons, treeSide_cons]
    dsimp only [subtree]; rw [List.singleton_append]; ring

private lemma treeSide_mem_Icc (ω : TreeSpace) (w : List Bool) :
    treeSide ω w ∈ Set.Icc (0 : ℝ) 1 := by
  induction w generalizing ω with
  | nil => exact ⟨zero_le_one, le_rfl⟩
  | cons b u ih =>
    have hc := childScale_mem_Icc (ω []) b
    have hu := ih (subtree ω [b])
    rw [treeSide_cons]
    exact ⟨mul_nonneg hc.1 hu.1, by nlinarith [hc.1, hc.2, hu.1, hu.2]⟩

private lemma treeSide_pos {ω : TreeSpace} (hω : ∀ w, IsValidNode (ω w)) (w : List Bool) :
    0 < treeSide ω w := by
  induction w generalizing ω with
  | nil => exact one_pos
  | cons b u ih =>
    exact mul_pos (childScale_pos (hω []) b) (ih (fun v ↦ hω (b :: v)))

private lemma measurable_treeSide (w : List Bool) : Measurable fun ω ↦ treeSide ω w := by
  induction w with
  | nil => exact measurable_const
  | cons b u ih =>
    exact ((measurable_childScale b).comp (measurable_pi_apply [])).mul
      (ih.comp (measurable_subtree [b]))

private lemma child_interval_bounds (s : NodeInnovation) (b : Bool) :
    0 ≤ childShiftX s b ∧ childShiftX s b + childScale s b ≤ 1 ∧
      0 ≤ childShiftY s b ∧ childShiftY s b + childScale s b ≤ 1 := by
  classical
  by_cases hs : IsValidNode s
  · have hsum3 : s.1.ofLp 0 + s.1.ofLp 1 + s.1.ofLp 2 = 1 := by
      simpa [Fin.sum_univ_three] using hs.2.1
    have hd0 := (hs.1 0).le; have hd1 := (hs.1 1).le; have hd2 := (hs.1 2).le
    obtain ⟨hx0, hx1⟩ := hs.mem_Icc.1
    obtain ⟨hy0, hy1⟩ := hs.mem_Icc.2
    cases b <;> cases hβ : s.2.2 <;>
      simp only [childShiftX, childShiftY, childScale, hs, hβ, ↓reduceIte, Bool.false_eq_true,
        mul_zero, mul_one, add_zero] <;>
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · simp [childShiftX, childShiftY, childScale, hs]

/-- Every `treeSquare ω w` is nested in its parent square and contained in `[0, 1] × [0, 1]`. -/
theorem treeSquare_nested_and_unit (ω : TreeSpace) (w : List Bool) :
    0 ≤ treeLeft ω w ∧ treeRight ω w ≤ 1 ∧
      0 ≤ treeBottom ω w ∧ treeTop ω w ≤ 1 ∧
      ∀ b : Bool,
        treeLeft ω w ≤ treeLeft ω (w ++ [b]) ∧
        treeRight ω (w ++ [b]) ≤ treeRight ω w ∧
        treeBottom ω w ≤ treeBottom ω (w ++ [b]) ∧
        treeTop ω (w ++ [b]) ≤ treeTop ω w := by
  have hunit : ∀ (ω' : TreeSpace) (u : List Bool),
      0 ≤ treeLeft ω' u ∧ treeRight ω' u ≤ 1 ∧ 0 ≤ treeBottom ω' u ∧ treeTop ω' u ≤ 1 := by
    intro ω' u
    induction u generalizing ω' with
    | nil => simp
    | cons b v ih =>
      obtain ⟨hl, hr, hb, ht⟩ := ih (subtree ω' [b])
      obtain ⟨cx0, cx1, cy0, cy1⟩ := child_interval_bounds (ω' []) b
      have hsc := (childScale_mem_Icc (ω' []) b).1
      rw [treeRight_def] at hr ⊢
      rw [treeTop_def] at ht ⊢
      rw [treeLeft_cons, treeBottom_cons, treeSide_cons]
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨hl, hr, hb, ht⟩ := hunit ω w
  refine ⟨hl, hr, hb, ht, fun b ↦ ?_⟩
  obtain ⟨cx0, cx1, cy0, cy1⟩ := child_interval_bounds (ω w) b
  have hsw := (treeSide_mem_Icc ω w).1
  rw [treeRight_def, treeRight_def, treeTop_def, treeTop_def, treeLeft_append_singleton,
    treeBottom_append_singleton, treeSide_append_singleton]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-! ### 3. Three-Way Root Splitting of `Measure.infinitePi` Over `List Bool` -/

private abbrev rootChildIdx : Fin 3 → Type
  | 0 => Unit | 1 => List Bool | 2 => List Bool

private def rootChildEquiv : ((i : Fin 3) × rootChildIdx i) ≃ List Bool where
  toFun | ⟨0, ()⟩ => [] | ⟨1, u⟩ => false :: u | ⟨2, u⟩ => true :: u
  invFun | [] => ⟨0, ()⟩ | false :: u => ⟨1, u⟩ | true :: u => ⟨2, u⟩
  left_inv | ⟨0, ()⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  right_inv | [] => rfl | false :: _ => rfl | true :: _ => rfl

/-- Splitting `Measure.infinitePi` over `List Bool` into root `[]`, left subtree `false :: ·`,
and right subtree `true :: ·` yields the independent product `μ ⊗ (μ^ℕ ⊗ μ^ℕ)`. -/
theorem map_rootSplit_infinitePi {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    (Measure.infinitePi (fun _ : List Bool ↦ μ)).map
        (fun x : List Bool → α ↦
          (x [], (fun u : List Bool ↦ x (false :: u), fun u : List Bool ↦ x (true :: u)))) =
      μ.prod ((Measure.infinitePi (fun _ : List Bool ↦ μ)).prod
        (Measure.infinitePi (fun _ : List Bool ↦ μ))) := by
  let X : (i : Fin 3) → rootChildIdx i → Type _ := fun _ _ ↦ α
  let ν : (i : Fin 3) → Measure (rootChildIdx i → α) :=
    fun i ↦ Measure.infinitePi (fun _ : rootChildIdx i ↦ μ)
  let φ : ((i : Fin 3) → rootChildIdx i → α) → α × ((List Bool → α) × (List Bool → α)) :=
    fun f ↦ (f 0 (), (f 1, f 2))
  have hmφ : Measurable φ :=
    ((measurable_pi_apply ()).comp (measurable_pi_apply (0 : Fin 3))).prodMk
      ((measurable_pi_apply (1 : Fin 3)).prodMk (measurable_pi_apply (2 : Fin 3)))
  have hcomp :
      (fun x : List Bool → α ↦
          (x [], (fun u : List Bool ↦ x (false :: u), fun u : List Bool ↦ x (true :: u)))) =
        φ ∘ MeasurableEquiv.piCurry X ∘
          (MeasurableEquiv.piCongrLeft (fun _ : List Bool ↦ α) rootChildEquiv).symm := by
    funext x
    change (x [], (fun u ↦ x (false :: u), fun u ↦ x (true :: u))) =
      ((Equiv.piCongrLeft (fun _ : List Bool ↦ α) rootChildEquiv).symm x ⟨0, ()⟩,
        (fun u ↦ (Equiv.piCongrLeft (fun _ : List Bool ↦ α) rootChildEquiv).symm x ⟨1, u⟩,
         fun u ↦ (Equiv.piCongrLeft (fun _ : List Bool ↦ α) rootChildEquiv).symm x ⟨2, u⟩))
    simp [Equiv.piCongrLeft_symm_apply, rootChildEquiv]
  have hpi : (Measure.pi ν).map φ = μ.prod ((ν 1).prod (ν 2)) := by
    have hind : iIndepFun (fun i (f : (j : Fin 3) → rootChildIdx j → α) ↦ f i) (Measure.pi ν) := by
      rw [← Measure.infinitePi_eq_pi]
      exact iIndepFun_infinitePi (P := ν) (X := fun _ g ↦ g) fun _ ↦ measurable_id
    have h12 : (Measure.pi ν).map (fun f ↦ (f 1, f 2)) = (ν 1).prod (ν 2) := by
      rw [← Measure.infinitePi_eq_pi]
      simpa [ν] using Measure.infinitePi_map_eval_prod (P := ν) (i := (1 : Fin 3))
        (j := (2 : Fin 3)) (by decide)
    have hind0 : IndepFun (fun f : (j : Fin 3) → rootChildIdx j → α ↦ f 0 ())
        (fun f ↦ (f 1, f 2)) (Measure.pi ν) := by
      have hfin := hind.indepFun_finset ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3))
        (by decide) fun i ↦ measurable_pi_apply i
      exact hfin.comp
        (by fun_prop : Measurable fun h : Π i : ({0} : Finset (Fin 3)), rootChildIdx i → α ↦
          h ⟨0, by simp⟩ ())
        (by fun_prop : Measurable fun h : Π i : ({1, 2} : Finset (Fin 3)), rootChildIdx i → α ↦
          (h ⟨1, by simp⟩, h ⟨2, by simp⟩))
    have hm_f0 : Measurable fun f : (j : Fin 3) → rootChildIdx j → α ↦ f 0 () :=
      (measurable_pi_apply ()).comp (measurable_pi_apply (0 : Fin 3))
    have hm_f12 : Measurable fun f : (j : Fin 3) → rootChildIdx j → α ↦ (f 1, f 2) :=
      (measurable_pi_apply (1 : Fin 3)).prodMk (measurable_pi_apply (2 : Fin 3))
    rw [show φ = fun f ↦ (f 0 (), (f 1, f 2)) from rfl,
      hind0.map_prod_eq_prod_map_map hm_f0.aemeasurable hm_f12.aemeasurable, h12]
    congr 1
    have hev0 : (Measure.pi ν).map (fun f ↦ f 0) = ν 0 :=
      (measurePreserving_eval ν 0).map_eq
    have h0 : (ν 0).map (fun g : Unit → α ↦ g ()) = μ :=
      Measure.infinitePi_map_eval (fun _ : Unit ↦ μ) ()
    rw [show (fun f : (j : Fin 3) → rootChildIdx j → α ↦ f 0 ()) =
        (fun g : Unit → α ↦ g ()) ∘ (fun f ↦ f 0) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), hev0, h0]
  have h1' : (Measure.infinitePi (fun _ : List Bool ↦ μ)).map
      (MeasurableEquiv.piCongrLeft (fun _ : List Bool ↦ α) rootChildEquiv).symm =
      Measure.infinitePi (fun _ : (i : Fin 3) × rootChildIdx i ↦ μ) := by
    symm; rw [← MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]
    exact Measure.infinitePi_map_piCongrLeft (fun _ : List Bool ↦ μ) rootChildEquiv
  rw [hcomp, ← Measure.map_map hmφ (by fun_prop), ← Measure.map_map (by fun_prop) (by fun_prop),
    h1', Measure.infinitePi_map_piCurry (X := X) (fun _ _ ↦ μ), Measure.infinitePi_eq_pi, hpi]

/-! ### 4. Side-Length Moment Decay `(2 / 3) ^ N` and Almost-Sure Convergence -/

private lemma integral_childScale_nodeMeasure (p : unitInterval) (b : Bool) :
    ∫ s, childScale s b ∂nodeMeasure p = 1 / 3 := by
  have ha : ∀ _ : Fin 3, (0 : ℝ) < 1 / 2 := fun _ ↦ by norm_num
  have hae : (fun s : NodeInnovation ↦ childScale s b) =ᵐ[nodeMeasure p]
      (fun s : NodeInnovation ↦ if b then s.1 2 else s.1 1) := by
    filter_upwards [ae_isValidNode_nodeMeasure p] with s hs
    simp [childScale, hs]
  rw [integral_congr_ae hae]
  have hfst : (nodeMeasure p).map Prod.fst =
      TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) := by
    rw [nodeMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
  have hcoord : ∀ i : Fin 3, ∫ s : NodeInnovation, s.1 i ∂nodeMeasure p = 1 / 3 := fun i ↦ by
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) :=
      (measurable_pi_apply i).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous.measurable
    have hmap := integral_map (μ := nodeMeasure p) (φ := Prod.fst)
      (f := fun x : EuclideanSpace ℝ (Fin 3) ↦ x i)
      measurable_fst.aemeasurable hm.aestronglyMeasurable
    rw [hfst, TauCeti.Probability.integral_eval_dirichletMeasure ha i, Fin.sum_univ_three] at hmap
    exact hmap.symm.trans (by norm_num)
  cases b
  · simpa using hcoord 1
  · simpa using hcoord 2

private lemma integrable_treeSide (p : unitInterval) (w : List Bool) :
    Integrable (fun ω ↦ treeSide ω w) (treeMeasure p) :=
  Integrable.of_bound (measurable_treeSide w).aestronglyMeasurable 1
    (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (treeSide_mem_Icc ω w).1]
      exact (treeSide_mem_Icc ω w).2)

/-- For any binary word `w` of length `N`, the expected side length of `treeSquare ω w` under
`treeMeasure p` equals `(1 / 3) ^ w.length`. -/
theorem integral_treeSide (p : unitInterval) (w : List Bool) :
    ∫ ω, treeSide ω w ∂treeMeasure p = (1 / 3 : ℝ) ^ w.length := by
  induction w with
  | nil => simp
  | cons b u ih =>
    let splitMap : TreeSpace → NodeInnovation × (TreeSpace × TreeSpace) :=
      fun ω ↦ (ω [], (subtree ω [false], subtree ω [true]))
    have hm_split : Measurable splitMap := (measurable_pi_apply []).prodMk
      ((measurable_subtree [false]).prodMk (measurable_subtree [true]))
    have hsplit : (treeMeasure p).map splitMap =
        (nodeMeasure p).prod ((treeMeasure p).prod (treeMeasure p)) := by
      rw [treeMeasure_def p]; exact map_rootSplit_infinitePi (nodeMeasure p)
    have hmar : ∀ c : Bool, ((treeMeasure p).prod (treeMeasure p)).map
        (fun r : TreeSpace × TreeSpace ↦ if c then r.2 else r.1) = treeMeasure p := fun c ↦ by
      cases c <;> simp [Measure.map_fst_prod, Measure.map_snd_prod]
    let F : NodeInnovation × (TreeSpace × TreeSpace) → ℝ :=
      fun q ↦ childScale q.1 b * treeSide (if b then q.2.2 else q.2.1) u
    have hm_ch : Measurable (fun r : TreeSpace × TreeSpace ↦ if b then r.2 else r.1) := by
      cases b <;> dsimp <;> fun_prop
    have hmF : Measurable F := ((measurable_childScale b).comp measurable_fst).mul
      ((measurable_treeSide u).comp (hm_ch.comp measurable_snd))
    have heq : (fun ω : TreeSpace ↦ treeSide ω (b :: u)) = fun ω ↦ F (splitMap ω) := by
      funext ω; cases b <;> rfl
    rw [heq, ← integral_map hm_split.aemeasurable hmF.aestronglyMeasurable, hsplit,
      integral_prod_mul (f := fun s ↦ childScale s b)
        (g := fun r : TreeSpace × TreeSpace ↦ treeSide (if b then r.2 else r.1) u),
      integral_childScale_nodeMeasure]
    change (1 / 3 : ℝ) * ∫ r : TreeSpace × TreeSpace,
        (fun ω' ↦ treeSide ω' u) (if b then r.2 else r.1)
          ∂((treeMeasure p).prod (treeMeasure p)) = _
    rw [← integral_map hm_ch.aemeasurable (measurable_treeSide u).aestronglyMeasurable,
      hmar b, ih, List.length_cons, pow_succ']

/-- Expected total side length of all `2 ^ N` squares at depth `N` equals `(2 / 3) ^ N`. -/
theorem integral_sum_treeSide_wordsOfLength (p : unitInterval) (N : ℕ) :
    ∫ ω, (∑ w ∈ wordsOfLength N, treeSide ω w) ∂treeMeasure p = (2 / 3 : ℝ) ^ N := by
  rw [integral_finsetSum _ fun w _ ↦ integrable_treeSide p w]
  have hterm : ∀ w ∈ wordsOfLength N,
      ∫ ω, treeSide ω w ∂treeMeasure p = (1 / 3 : ℝ) ^ N := by
    intro w hw
    rw [integral_treeSide, mem_wordsOfLength.mp hw]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_wordsOfLength, nsmul_eq_mul]
  push_cast
  rw [← mul_pow]
  norm_num

/-- Almost surely under `treeMeasure p`, the total side length `∑_{|w| = N} treeSide ω w` at depth
`N` converges to `0` as `N → ∞`. -/
theorem ae_tendsto_sum_treeSide_zero (p : unitInterval) :
    ∀ᵐ ω ∂treeMeasure p,
      Tendsto (fun N : ℕ ↦ ∑ w ∈ wordsOfLength N, treeSide ω w) atTop (𝓝 0) := by
  let S : ℕ → TreeSpace → ℝ := fun N ω ↦ ∑ w ∈ wordsOfLength N, treeSide ω w
  have hS_nn : ∀ N ω, 0 ≤ S N ω := fun N ω ↦ Finset.sum_nonneg fun w _ ↦ (treeSide_mem_Icc ω w).1
  have hS_meas : ∀ N, Measurable (S N) := fun N ↦
    Finset.measurable_sum _ fun w _ ↦ measurable_treeSide w
  have hlin : ∀ N, ∫⁻ ω, ENNReal.ofReal (S N ω) ∂treeMeasure p =
      ENNReal.ofReal ((2 / 3 : ℝ) ^ N) := fun N ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_finsetSum _ fun w _ ↦ integrable_treeSide p w) (.of_forall (hS_nn N)),
      integral_sum_treeSide_wordsOfLength]
  have htsum : ∫⁻ ω, (∑' N : ℕ, ENNReal.ofReal (S N ω)) ∂treeMeasure p ≠ ⊤ := by
    rw [lintegral_tsum (f := fun N ω ↦ ENNReal.ofReal (S N ω))
      fun N ↦ (ENNReal.measurable_ofReal.comp (hS_meas N)).aemeasurable]
    simp_rw [hlin]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun N ↦ by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  have hm_tsum : Measurable (fun ω ↦ ∑' N : ℕ, ENNReal.ofReal (S N ω)) := by
    simp_rw [tsum_eq_iSup_sum]
    exact .iSup fun s ↦ s.measurable_fun_sum fun i _ ↦ ENNReal.measurable_ofReal.comp (hS_meas i)
  filter_upwards [ae_lt_top hm_tsum htsum] with ω hfin
  have hlim : Tendsto (fun N : ℕ ↦ (ENNReal.ofReal (S N ω)).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin.ne)
  simpa [ENNReal.toReal_ofReal (hS_nn _ ω)] using hlim

/-! ### 5. Finite-Depth Approximations, Coupled Exact-Law Leaves, and Weak Limit Permuton -/

private def foldTree (ω : TreeSpace) (leaves : List Bool → Permuton) :
    ℕ → List Bool → Permuton
  | 0, w => leaves w
  | N + 1, w =>
    maazounRescalePermuton (ω w).1.ofLp (ω w).2.1.2 (ω w).2.2
      (ω w).2.1.1 (foldTree ω leaves N (w ++ [false])) (foldTree ω leaves N (w ++ [true]))

private lemma foldTree_subtree (ω : TreeSpace) (leaves : List Bool → Permuton)
    (N : ℕ) (v w : List Bool) :
    foldTree ω leaves N (v ++ w) =
      foldTree (subtree ω v) (fun u ↦ leaves (v ++ u)) N w := by
  induction N generalizing w with
  | zero => rfl
  | succ N ih =>
    dsimp only [foldTree, subtree]
    rw [List.append_assoc, List.append_assoc, ih (w ++ [false]), ih (w ++ [true])]

private lemma foldTree_add (ω : TreeSpace) (leaves : List Bool → Permuton)
    (N K : ℕ) (w : List Bool) :
    foldTree ω leaves (N + K) w =
      foldTree ω (fun u ↦ foldTree ω leaves K u) N w := by
  induction N generalizing w with
  | zero => simp [foldTree]
  | succ N ih =>
    rw [Nat.succ_add]
    dsimp only [foldTree]
    rw [ih (w ++ [false]), ih (w ++ [true])]

/-- Deterministic depth-`N` self-similar tree approximation `approxTreePermuton ω N : Permuton`,
placing `Permuton.id` at depth `N` and folding `maazounRescalePermuton` up to the root `[]`. -/
def approxTreePermuton (ω : TreeSpace) (N : ℕ) : Permuton :=
  foldTree ω (fun _ ↦ Permuton.id) N []

/-- Definitional unfolding of `approxTreePermuton` at depth `0`. -/
@[simp, grind =]
theorem approxTreePermuton_zero (ω : TreeSpace) :
    approxTreePermuton ω 0 = Permuton.id := by rfl

/-- Coupled depth-`N` tree permuton `coupledTreePermuton ω ξ N : Permuton`, placing random leaf
permutons `ξ w` at depth `N` and folding `maazounRescalePermuton` up to the root `[]`. -/
def coupledTreePermuton (ω : TreeSpace) (ξ : List Bool → Permuton) (N : ℕ) : Permuton :=
  foldTree ω ξ N []

/-- Definitional unfolding of `coupledTreePermuton` at depth `0`. -/
@[simp, grind =]
theorem coupledTreePermuton_zero (ω : TreeSpace) (ξ : List Bool → Permuton) :
    coupledTreePermuton ω ξ 0 = ξ [] := by rfl

private lemma measurable_foldTree_uncurry (N : ℕ) (w : List Bool) :
    Measurable fun q : TreeSpace × (List Bool → Permuton) ↦ foldTree q.1 q.2 N w := by
  induction N generalizing w with
  | zero => exact (measurable_pi_apply w).comp measurable_snd
  | succ N ih =>
    have hev : Measurable (fun q : TreeSpace × (List Bool → Permuton) ↦ q.1 w) :=
      (measurable_pi_apply w).comp measurable_fst
    exact Measurable.maazounRescalePermuton
      ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.measurable.comp (measurable_fst.comp hev))
      (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp hev)))
      (measurable_snd.comp (measurable_snd.comp hev))
      (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp hev)))
      (ih (w ++ [false]))
      (ih (w ++ [true]))

/-- `approxTreePermuton · N` is measurable for every `N : ℕ`. -/
@[fun_prop]
theorem measurable_approxTreePermuton (N : ℕ) :
    Measurable fun ω : TreeSpace ↦ approxTreePermuton ω N :=
  (measurable_foldTree_uncurry N []).comp (measurable_id.prodMk measurable_const)

/-- `coupledTreePermuton` is jointly measurable on `TreeSpace × (List Bool → Permuton)` for every
`N : ℕ`. -/
@[fun_prop]
theorem measurable_coupledTreePermuton (N : ℕ) :
    Measurable fun q : TreeSpace × (List Bool → Permuton) ↦ coupledTreePermuton q.1 q.2 N :=
  measurable_foldTree_uncurry N []

private def equivProdProdProdComm (A B C D : Type*) [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] : (A × B) × C × D ≃ᵐ (A × C) × B × D where
  toEquiv := Equiv.prodProdProdComm A B C D
  measurable_toFun := by
    change Measurable fun x : (A × B) × C × D ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2)); fun_prop
  measurable_invFun := by
    change Measurable fun x : (A × C) × B × D ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2)); fun_prop

private lemma map_prodAssoc_symm {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (mX : Measure X) (mY : Measure Y) (mZ : Measure Z)
    [IsProbabilityMeasure mX] [IsProbabilityMeasure mY] [IsProbabilityMeasure mZ] :
    (mX.prod (mY.prod mZ)).map (MeasurableEquiv.prodAssoc (α := X) (β := Y) (γ := Z)).symm =
      (mX.prod mY).prod mZ := by
  symm; rw [← MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]; exact Measure.prodAssoc_prod

private lemma map_prodProdProdComm {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (mA : Measure A) (mB : Measure B) (mC : Measure C)
    (mD : Measure D) [IsProbabilityMeasure mA] [IsProbabilityMeasure mB]
    [IsProbabilityMeasure mC] [IsProbabilityMeasure mD] :
    ((mA.prod mB).prod (mC.prod mD)).map (equivProdProdProdComm A B C D) =
      (mA.prod mC).prod (mB.prod mD) := by
  have hswap : (mB.prod (mC.prod mD)).map (fun x : B × (C × D) ↦ (x.2.1, (x.1, x.2.2))) =
      mC.prod (mB.prod mD) := by
    have hc : (fun x : B × (C × D) ↦ (x.2.1, (x.1, x.2.2))) = MeasurableEquiv.prodAssoc ∘
        Prod.map Prod.swap _root_.id ∘
          (MeasurableEquiv.prodAssoc (α := B) (β := C) (γ := D)).symm := rfl
    rw [hc, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable (by fun_prop),
      ← Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.symm.measurable,
      map_prodAssoc_symm mB mC mD, ← Measure.map_prod_map _ _ measurable_swap measurable_id,
      Measure.map_id, Measure.prod_swap, Measure.prodAssoc_prod]
  have hc : ⇑(equivProdProdProdComm A B C D) =
      (MeasurableEquiv.prodAssoc (α := A) (β := C) (γ := B × D)).symm ∘
        Prod.map _root_.id (fun x : B × (C × D) ↦ (x.2.1, (x.1, x.2.2))) ∘
        MeasurableEquiv.prodAssoc := rfl
  rw [hc, ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (by fun_prop),
    ← Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod,
    ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, hswap,
    map_prodAssoc_symm mA mC (mB.prod mD)]

private lemma map_regroup_five {A T L : Type*} [MeasurableSpace A] [MeasurableSpace T]
    [MeasurableSpace L] (mA : Measure A) (mT : Measure T) (mL : Measure L)
    [IsProbabilityMeasure mA] [IsProbabilityMeasure mT] [IsProbabilityMeasure mL] :
    ((mA.prod (mT.prod mT)).prod (mL.prod mL)).map
        (fun x : (A × (T × T)) × (L × L) ↦ (x.1.1, ((x.1.2.1, x.2.1), (x.1.2.2, x.2.2)))) =
      mA.prod ((mT.prod mL).prod (mT.prod mL)) := by
  let e₁ := MeasurableEquiv.prodAssoc (α := A) (β := T × T) (γ := L × L)
  let e₂ := (MeasurableEquiv.refl A).prodCongr (equivProdProdProdComm T T L L)
  have hcomp : (fun x : (A × (T × T)) × (L × L) ↦
      (x.1.1, ((x.1.2.1, x.2.1), (x.1.2.2, x.2.2)))) = e₂ ∘ e₁ := rfl
  rw [hcomp, ← Measure.map_map e₂.measurable e₁.measurable, Measure.prodAssoc_prod]
  change (mA.prod ((mT.prod mT).prod (mL.prod mL))).map
      (Prod.map _root_.id (equivProdProdProdComm T T L L)) = _
  rw [← Measure.map_prod_map _ _ measurable_id (equivProdProdProdComm T T L L).measurable,
    Measure.map_id, map_prodProdProdComm]

private lemma map_swap_prodAssoc {B P : Type*} [MeasurableSpace B] [MeasurableSpace P]
    (mB : Measure B) (mP : Measure P) [IsProbabilityMeasure mB] [IsProbabilityMeasure mP] :
    (mB.prod (mP.prod mP)).map (fun q : B × (P × P) ↦ (q.2.1, (q.2.2, q.1))) =
      mP.prod (mP.prod mB) := by
  have hcomp : (fun q : B × (P × P) ↦ (q.2.1, (q.2.2, q.1))) =
      MeasurableEquiv.prodAssoc ∘ Prod.swap := rfl
  rw [hcomp, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable measurable_swap,
    Measure.prod_swap, Measure.prodAssoc_prod]

/-- For every `N : ℕ`, the coupled depth-`N` tree permuton `coupledTreePermuton ω ξ N` (with
i.i.d. `biasedBrownianSeparablePermutonLaw p` leaves `ξ w`) has exact law
`biasedBrownianSeparablePermutonLaw p`. -/
theorem hasLaw_coupledTreePermuton (p : unitInterval) (N : ℕ) :
    HasLaw
      (fun q : TreeSpace × (List Bool → Permuton) ↦ coupledTreePermuton q.1 q.2 N)
      (biasedBrownianSeparablePermutonLaw p)
      ((treeMeasure p).prod (Measure.infinitePi fun _ : List Bool ↦
        biasedBrownianSeparablePermutonLaw p)) := by
  refine ⟨(measurable_coupledTreePermuton N).aemeasurable, ?_⟩
  let P := biasedBrownianSeparablePermutonLaw p
  let L := Measure.infinitePi (fun _ : List Bool ↦ P)
  have hL : IsProbabilityMeasure L := by dsimp [L]; infer_instance
  induction N with
  | zero =>
    rw [show (fun q : TreeSpace × (List Bool → Permuton) ↦ coupledTreePermuton q.1 q.2 0) =
        (fun ξ : List Bool → Permuton ↦ ξ []) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply []) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul]
    exact Measure.infinitePi_map_eval _ []
  | succ N ih =>
    let splitT : TreeSpace → NodeInnovation × (TreeSpace × TreeSpace) :=
      fun ω ↦ (ω [], (subtree ω [false], subtree ω [true]))
    let splitL : (List Bool → Permuton) →
        Permuton × ((List Bool → Permuton) × (List Bool → Permuton)) :=
      fun ξ ↦ (ξ [], (fun u ↦ ξ (false :: u), fun u ↦ ξ (true :: u)))
    let stripL : (List Bool → Permuton) → (List Bool → Permuton) × (List Bool → Permuton) :=
      fun ξ ↦ (fun u ↦ ξ (false :: u), fun u ↦ ξ (true :: u))
    have hsplitT : (treeMeasure p).map splitT =
        (nodeMeasure p).prod ((treeMeasure p).prod (treeMeasure p)) := by
      rw [treeMeasure_def]; exact map_rootSplit_infinitePi (nodeMeasure p)
    have hsplitL : L.map splitL = P.prod (L.prod L) := by
      simpa [L] using map_rootSplit_infinitePi P
    have hstripL : L.map stripL = L.prod L := by
      rw [show stripL = Prod.snd ∘ splitL from rfl, ← Measure.map_map measurable_snd (by fun_prop),
        hsplitL, Measure.map_snd_prod, measure_univ, one_smul]
    have hm1 : Measurable splitT :=
      (measurable_pi_apply []).prodMk
        ((measurable_subtree [false]).prodMk (measurable_subtree [true]))
    have hm2 : Measurable stripL :=
      (Measurable.of_eval fun u ↦ measurable_pi_apply (false :: u)).prodMk
        (Measurable.of_eval fun u ↦ measurable_pi_apply (true :: u))
    have hm_pair : Measurable (fun q : TreeSpace × (List Bool → Permuton) ↦
        (q.1 [], ((subtree q.1 [false], fun u ↦ q.2 (false :: u)),
          (subtree q.1 [true], fun u ↦ q.2 (true :: u))))) := by
      have hsubF : Measurable fun q : TreeSpace × (List Bool → Permuton) ↦ subtree q.1 [false] :=
        (measurable_subtree [false]).comp measurable_fst
      have hsubT : Measurable fun q : TreeSpace × (List Bool → Permuton) ↦ subtree q.1 [true] :=
        (measurable_subtree [true]).comp measurable_fst
      have hsF : Measurable fun q : TreeSpace × (List Bool → Permuton) ↦ fun u ↦ q.2 (false :: u) :=
        Measurable.of_eval fun u ↦ (measurable_pi_apply (false :: u)).comp measurable_snd
      have hsT : Measurable fun q : TreeSpace × (List Bool → Permuton) ↦ fun u ↦ q.2 (true :: u) :=
        Measurable.of_eval fun u ↦ (measurable_pi_apply (true :: u)).comp measurable_snd
      exact ((measurable_pi_apply []).comp measurable_fst).prodMk
        ((hsubF.prodMk hsF).prodMk (hsubT.prodMk hsT))
    have hstep : ((treeMeasure p).prod L).map
        (fun q : TreeSpace × (List Bool → Permuton) ↦
          (q.1 [], ((subtree q.1 [false], fun u ↦ q.2 (false :: u)),
            (subtree q.1 [true], fun u ↦ q.2 (true :: u))))) =
        (nodeMeasure p).prod (((treeMeasure p).prod L).prod ((treeMeasure p).prod L)) := by
      have hm3 : Measurable (fun x : (NodeInnovation × (TreeSpace × TreeSpace)) ×
          ((List Bool → Permuton) × (List Bool → Permuton)) ↦
          (x.1.1, ((x.1.2.1, x.2.1), (x.1.2.2, x.2.2)))) := by fun_prop
      calc _ = (((treeMeasure p).prod L).map (Prod.map splitT stripL)).map
              (fun x ↦ (x.1.1, ((x.1.2.1, x.2.1), (x.1.2.2, x.2.2)))) := by
            rw [Measure.map_map hm3 (hm1.prodMap hm2)]; rfl
        _ = (((nodeMeasure p).prod ((treeMeasure p).prod (treeMeasure p))).prod (L.prod L)).map
              (fun x ↦ (x.1.1, ((x.1.2.1, x.2.1), (x.1.2.2, x.2.2)))) := by
            rw [← Measure.map_prod_map _ _ hm1 hm2, hsplitT, hstripL]
        _ = _ := map_regroup_five (nodeMeasure p) (treeMeasure p) L
    let foldN : TreeSpace × (List Bool → Permuton) → Permuton :=
      fun q ↦ coupledTreePermuton q.1 q.2 N
    have hm_foldN : Measurable foldN := measurable_coupledTreePermuton N
    let comb : NodeInnovation × ((TreeSpace × (List Bool → Permuton)) ×
        (TreeSpace × (List Bool → Permuton))) →
        EuclideanSpace ℝ (Fin 3) × ((Permuton × (ℝ × ℝ)) × (Permuton × (Permuton × Bool))) :=
      fun z ↦ (z.1.1, (z.1.2.1, (foldN z.2.1, (foldN z.2.2, z.1.2.2))))
    have hm_comb : Measurable comb := (measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        ((hm_foldN.comp (measurable_fst.comp measurable_snd)).prodMk
          ((hm_foldN.comp (measurable_snd.comp measurable_snd)).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
    have hlaw_comb :
        ((nodeMeasure p).prod (((treeMeasure p).prod L).prod ((treeMeasure p).prod L))).map
          comb = maazounSourceMeasure p P := by
      let ψ : NodeInnovation × (Permuton × Permuton) →
          EuclideanSpace ℝ (Fin 3) × ((Permuton × (ℝ × ℝ)) × (Permuton × (Permuton × Bool))) :=
        fun y ↦ (y.1.1, (y.1.2.1, (y.2.1, (y.2.2, y.1.2.2))))
      rw [show comb = ψ ∘ Prod.map _root_.id (Prod.map foldN foldN) from rfl,
        ← Measure.map_map (by fun_prop) (measurable_id.prodMap (hm_foldN.prodMap hm_foldN)),
        ← Measure.map_prod_map _ _ measurable_id (hm_foldN.prodMap hm_foldN), Measure.map_id,
        ← Measure.map_prod_map _ _ hm_foldN hm_foldN, ih]
      let gB : Bool × (Permuton × Permuton) → Permuton × (Permuton × Bool) :=
        fun q ↦ (q.2.1, (q.2.2, q.1))
      let gK : ((Permuton × (ℝ × ℝ)) × Bool) × (Permuton × Permuton) →
          (Permuton × (ℝ × ℝ)) × (Permuton × (Permuton × Bool)) :=
        fun q ↦ (q.1.1, (q.2.1, (q.2.2, q.1.2)))
      have hgB : Measurable gB := by fun_prop
      have hgK : Measurable gK := by fun_prop
      have hK_eq : (((P ⊗ₘ Permuton.sampleKernel).prod (bernoulliSignMeasure p)).prod
            (P.prod P)).map gK =
          (P ⊗ₘ Permuton.sampleKernel).prod (P.prod (P.prod (bernoulliSignMeasure p))) := by
        rw [show gK = Prod.map _root_.id gB ∘ MeasurableEquiv.prodAssoc from rfl,
          ← Measure.map_map (measurable_id.prodMap hgB) MeasurableEquiv.prodAssoc.measurable,
          Measure.prodAssoc_prod, ← Measure.map_prod_map _ _ measurable_id hgB, Measure.map_id,
          map_swap_prodAssoc]
      rw [nodeMeasure_def, maazounSourceMeasure_def,
        show ψ = Prod.map _root_.id gK ∘ MeasurableEquiv.prodAssoc from rfl,
        ← Measure.map_map (measurable_id.prodMap hgK) MeasurableEquiv.prodAssoc.measurable,
        Measure.prodAssoc_prod, ← Measure.map_prod_map _ _ measurable_id hgK, Measure.map_id, hK_eq]
    have hcomp_main : (fun q : TreeSpace × (List Bool → Permuton) ↦
          coupledTreePermuton q.1 q.2 (N + 1)) = (fun s : EuclideanSpace ℝ (Fin 3) ×
            ((Permuton × (ℝ × ℝ)) × (Permuton × (Permuton × Bool))) ↦
          maazounRescalePermuton s.1.ofLp s.2.1.2 s.2.2.2.2 s.2.1.1 s.2.2.1 s.2.2.2.1) ∘ comb ∘
        (fun q : TreeSpace × (List Bool → Permuton) ↦ (q.1 [],
          ((subtree q.1 [false], fun u ↦ q.2 (false :: u)),
            (subtree q.1 [true], fun u ↦ q.2 (true :: u))))) := funext fun ⟨ω, ξ⟩ ↦ by
      simp only [Function.comp_apply, coupledTreePermuton, foldTree, comb, foldN, List.nil_append]
      rw [show foldTree (subtree ω [false]) (fun u ↦ ξ (false :: u)) N [] =
          foldTree ω ξ N [false] by simpa using (foldTree_subtree ω ξ N [false] []).symm,
        show foldTree (subtree ω [true]) (fun u ↦ ξ (true :: u)) N [] = foldTree ω ξ N [true] by
          simpa using (foldTree_subtree ω ξ N [true] []).symm]
    have hm_res : Measurable (fun s : EuclideanSpace ℝ (Fin 3) ×
          ((Permuton × (ℝ × ℝ)) × (Permuton × (Permuton × Bool))) ↦
        maazounRescalePermuton s.1.ofLp s.2.1.2 s.2.2.2.2 s.2.1.1 s.2.2.1 s.2.2.2.1) :=
      Measurable.maazounRescalePermuton
        ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.measurable.comp measurable_fst)
        (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    rw [hcomp_main, ← Measure.map_map hm_res (hm_comb.comp hm_pair),
      ← Measure.map_map hm_comb hm_pair, hstep, hlaw_comb, maazounSourceMeasure_def,
      ← maazounTransformLaw_def p P, maazoun_self_similar_biasedBrownianSeparable]

/-! ### 6. Almost-Sure Weak Convergence to `limitTreePermuton`, Exact Law, and Subsquares -/

private lemma integrable_bcf_comp {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {g : α → ℝ × ℝ} (hg : Measurable g) (f : (ℝ × ℝ) →ᵇ ℝ) :
    Integrable (fun z ↦ f (g z)) ν :=
  Integrable.of_bound (f.continuous.measurable.comp hg).aestronglyMeasurable ‖f‖
    (.of_forall fun z ↦ f.norm_coe_le_norm (g z))

private lemma integral_maazounRescalePermuton_bcf {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    (hΔ_nn : ∀ i, 0 ≤ Δ i) (hΔ_sum : ∑ i, Δ i = 1)
    (hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (β : Bool)
    (μ₀ μ₁ μ₂ : Permuton) (f : (ℝ × ℝ) →ᵇ ℝ) :
    ∫ z, f z ∂(maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure =
      Δ 0 * ∫ z, f (maazounTheta0 Δ z₀ z) ∂μ₀.toMeasure +
        Δ 1 * ∫ z, f (maazounTheta1 Δ z₀ β z) ∂μ₁.toMeasure +
        Δ 2 * ∫ z, f (maazounTheta2 Δ z₀ β z) ∂μ₂.toMeasure := by
  have hm0 := measurable_maazounTheta0 Δ z₀
  have hm1 := measurable_maazounTheta1 Δ z₀ β
  have hm2 := measurable_maazounTheta2 Δ z₀ β
  have hint : ∀ {g : ℝ × ℝ → ℝ × ℝ} (_ : Measurable g) (μ : Permuton) (c : ℝ),
      Integrable f (ENNReal.ofReal c • μ.toMeasure.map g) := fun {g} hg μ c ↦
    ((integrable_map_measure f.continuous.aestronglyMeasurable hg.aemeasurable).mpr
      (integrable_bcf_comp _ hg f)).smul_measure ENNReal.ofReal_ne_top
  rw [toMeasure_maazounRescalePermuton_of_valid hΔ_nn hΔ_sum hz₀, maazounRescaleMeasure_def,
    integral_add_measure ((hint hm0 μ₀ (Δ 0)).add_measure (hint hm1 μ₁ (Δ 1))) (hint hm2 μ₂ (Δ 2)),
    integral_add_measure (hint hm0 μ₀ (Δ 0)) (hint hm1 μ₁ (Δ 1)),
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (hΔ_nn 0), ENNReal.toReal_ofReal (hΔ_nn 1),
    ENNReal.toReal_ofReal (hΔ_nn 2),
    integral_map hm0.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hm1.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hm2.aemeasurable f.continuous.aestronglyMeasurable]
  simp only [smul_eq_mul]

private lemma maazounTheta1_mem_subsquare {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ} {β : Bool} {x y : ℝ} :
    maazounTheta1 Δ z₀ β (x, y) =
      (Δ 0 * z₀.1 + Δ 1 * x, Δ 0 * z₀.2 + Δ 2 * (if β then 1 else 0) + Δ 1 * y) := by
  ext <;> simp [maazounTheta1_apply] <;> ring

private lemma maazounTheta2_mem_subsquare {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ} {β : Bool} {x y : ℝ} :
    maazounTheta2 Δ z₀ β (x, y) =
      (Δ 0 * z₀.1 + Δ 1 + Δ 2 * x, Δ 0 * z₀.2 + Δ 1 * (if β then 0 else 1) + Δ 2 * y) := by
  ext <;> simp [maazounTheta2_apply] <;> ring

private lemma continuous_maazounTheta1 (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) :
    Continuous (maazounTheta1 Δ z₀ β) := by
  rw [show maazounTheta1 Δ z₀ β = fun q : ℝ × ℝ ↦
      (Δ 0 * z₀.1 + Δ 1 * q.1, Δ 0 * z₀.2 + Δ 2 * (if β then 1 else 0) + Δ 1 * q.2) from
      funext fun ⟨_, _⟩ ↦ maazounTheta1_mem_subsquare]
  fun_prop

private lemma continuous_maazounTheta2 (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) :
    Continuous (maazounTheta2 Δ z₀ β) := by
  rw [show maazounTheta2 Δ z₀ β = fun q : ℝ × ℝ ↦
      (Δ 0 * z₀.1 + Δ 1 + Δ 2 * q.1, Δ 0 * z₀.2 + Δ 1 * (if β then 0 else 1) + Δ 2 * q.2) from
      funext fun ⟨_, _⟩ ↦ maazounTheta2_mem_subsquare]
  fun_prop

private lemma abs_integral_foldTree_sub_le {ω : TreeSpace} (hω : ∀ w, IsValidNode (ω w))
    (N : ℕ) (leaves₁ leaves₂ : List Bool → Permuton) (f : (ℝ × ℝ) →ᵇ ℝ) :
    |∫ z, f z ∂(foldTree ω leaves₁ N []).toMeasure -
        ∫ z, f z ∂(foldTree ω leaves₂ N []).toMeasure| ≤
      2 * ‖f‖ * ∑ w ∈ wordsOfLength N, treeSide ω w := by
  induction N generalizing ω leaves₁ leaves₂ f with
  | zero =>
    simp only [foldTree, wordsOfLength_zero, Finset.sum_singleton, treeSide_nil, mul_one]
    have hbd : ∀ μ : Permuton, |∫ z, f z ∂μ.toMeasure| ≤ ‖f‖ := fun μ ↦
      (norm_integral_le_integral_norm _).trans <|
        (integral_mono (integrable_bcf_comp _ measurable_id f).norm (integrable_const _)
          fun z ↦ f.norm_coe_le_norm z).trans_eq (by simp)
    exact (abs_sub _ _).trans (by linarith [hbd (leaves₁ []), hbd (leaves₂ [])])
  | succ N ih =>
    have hs := hω []
    let f₁ : (ℝ × ℝ) →ᵇ ℝ := f.compContinuous
      ⟨maazounTheta1 (ω []).1.ofLp (ω []).2.1.2 (ω []).2.2, continuous_maazounTheta1 _ _ _⟩
    let f₂ : (ℝ × ℝ) →ᵇ ℝ := f.compContinuous
      ⟨maazounTheta2 (ω []).1.ofLp (ω []).2.1.2 (ω []).2.2, continuous_maazounTheta2 _ _ _⟩
    have ih₁ := ih (fun u ↦ hω (false :: u))
      (fun u ↦ leaves₁ (false :: u)) (fun u ↦ leaves₂ (false :: u)) f₁
    have ih₂ := ih (fun u ↦ hω (true :: u))
      (fun u ↦ leaves₁ (true :: u)) (fun u ↦ leaves₂ (true :: u)) f₂
    have hfold_eq : ∀ (leaves : List Bool → Permuton) (b : Bool),
        foldTree (subtree ω [b]) (fun u ↦ leaves (b :: u)) N [] =
          foldTree ω leaves N [b] := fun leaves b ↦ by
      simpa [List.singleton_append] using (foldTree_subtree ω leaves N [b] []).symm
    change |∫ z, f₁ z ∂(foldTree (subtree ω [false]) _ N []).toMeasure -
        ∫ z, f₁ z ∂(foldTree (subtree ω [false]) _ N []).toMeasure| ≤
      2 * ‖f₁‖ * ∑ u ∈ wordsOfLength N, treeSide (subtree ω [false]) u at ih₁
    change |∫ z, f₂ z ∂(foldTree (subtree ω [true]) _ N []).toMeasure -
        ∫ z, f₂ z ∂(foldTree (subtree ω [true]) _ N []).toMeasure| ≤
      2 * ‖f₂‖ * ∑ u ∈ wordsOfLength N, treeSide (subtree ω [true]) u at ih₂
    rw [hfold_eq leaves₁ false, hfold_eq leaves₂ false] at ih₁
    rw [hfold_eq leaves₁ true, hfold_eq leaves₂ true] at ih₂
    have hsum_split : ∑ w ∈ wordsOfLength (N + 1), treeSide ω w =
        (ω []).1.ofLp 1 * ∑ u ∈ wordsOfLength N, treeSide (subtree ω [false]) u +
          (ω []).1.ofLp 2 * ∑ u ∈ wordsOfLength N, treeSide (subtree ω [true]) u := by
      rw [sum_wordsOfLength_succ]
      simp only [treeSide_cons, childScale, hs, ↓reduceIte, Bool.false_eq_true, Finset.mul_sum]
    have hd1 := hs.nonneg 1; have hd2 := hs.nonneg 2
    have hS1 : 0 ≤ ∑ u ∈ wordsOfLength N, treeSide (subtree ω [false]) u :=
      Finset.sum_nonneg fun u _ ↦ (treeSide_mem_Icc _ u).1
    have hS2 : 0 ≤ ∑ u ∈ wordsOfLength N, treeSide (subtree ω [true]) u :=
      Finset.sum_nonneg fun u _ ↦ (treeSide_mem_Icc _ u).1
    dsimp only [foldTree]
    rw [List.nil_append, List.nil_append,
      integral_maazounRescalePermuton_bcf hs.nonneg hs.2.1 hs.mem_Icc
        (ω []).2.2 (ω []).2.1.1 (foldTree ω leaves₁ N [false]) (foldTree ω leaves₁ N [true]) f,
      integral_maazounRescalePermuton_bcf hs.nonneg hs.2.1 hs.mem_Icc (ω []).2.2
        (ω []).2.1.1 (foldTree ω leaves₂ N [false]) (foldTree ω leaves₂ N [true]) f]
    have hc_diff :
        ((ω []).1.ofLp 0 * ∫ z, f (maazounTheta0 (ω []).1.ofLp (ω []).2.1.2 z)
              ∂(ω []).2.1.1.toMeasure +
            (ω []).1.ofLp 1 * ∫ z, f₁ z ∂(foldTree ω leaves₁ N [false]).toMeasure +
            (ω []).1.ofLp 2 * ∫ z, f₂ z ∂(foldTree ω leaves₁ N [true]).toMeasure) -
          ((ω []).1.ofLp 0 * ∫ z, f (maazounTheta0 (ω []).1.ofLp (ω []).2.1.2 z)
              ∂(ω []).2.1.1.toMeasure +
            (ω []).1.ofLp 1 * ∫ z, f₁ z ∂(foldTree ω leaves₂ N [false]).toMeasure +
            (ω []).1.ofLp 2 * ∫ z, f₂ z ∂(foldTree ω leaves₂ N [true]).toMeasure) =
          (ω []).1.ofLp 1 * (∫ z, f₁ z ∂(foldTree ω leaves₁ N [false]).toMeasure -
              ∫ z, f₁ z ∂(foldTree ω leaves₂ N [false]).toMeasure) +
            (ω []).1.ofLp 2 * (∫ z, f₂ z ∂(foldTree ω leaves₁ N [true]).toMeasure -
              ∫ z, f₂ z ∂(foldTree ω leaves₂ N [true]).toMeasure) := by ring
    change |(_ + (ω []).1.ofLp 1 * ∫ z, f₁ z ∂_ + (ω []).1.ofLp 2 * ∫ z, f₂ z ∂_) -
      (_ + (ω []).1.ofLp 1 * ∫ z, f₁ z ∂_ + (ω []).1.ofLp 2 * ∫ z, f₂ z ∂_)| ≤ _
    rw [hc_diff, hsum_split]
    have hnf1 : ‖f₁‖ ≤ ‖f‖ := f.norm_compContinuous_le _
    have hnf2 : ‖f₂‖ ≤ ‖f‖ := f.norm_compContinuous_le _
    have hm1 : (ω []).1.ofLp 1 *
          (2 * ‖f₁‖ * ∑ u ∈ wordsOfLength N, treeSide (subtree ω [false]) u) ≤
        (ω []).1.ofLp 1 *
          (2 * ‖f‖ * ∑ u ∈ wordsOfLength N, treeSide (subtree ω [false]) u) := by gcongr
    have hm2 : (ω []).1.ofLp 2 *
          (2 * ‖f₂‖ * ∑ u ∈ wordsOfLength N, treeSide (subtree ω [true]) u) ≤
        (ω []).1.ofLp 2 *
          (2 * ‖f‖ * ∑ u ∈ wordsOfLength N, treeSide (subtree ω [true]) u) := by gcongr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hd1, abs_of_nonneg hd2]
    exact (add_le_add ((mul_le_mul_of_nonneg_left ih₁ hd1).trans hm1)
      ((mul_le_mul_of_nonneg_left ih₂ hd2).trans hm2)).trans_eq (by ring)

private def IsGoodTree (ω : TreeSpace) : Prop :=
  (∀ w : List Bool, IsValidNode (ω w)) ∧
    Tendsto (fun N : ℕ ↦ ∑ w ∈ wordsOfLength N, treeSide ω w) atTop (𝓝 0)

private lemma measurableSet_isGoodTree : MeasurableSet {ω : TreeSpace | IsGoodTree ω} := by
  have h1 : MeasurableSet {ω : TreeSpace | ∀ w : List Bool, IsValidNode (ω w)} := by
    rw [show {ω : TreeSpace | ∀ w : List Bool, IsValidNode (ω w)} =
        ⋂ w : List Bool, (Function.eval w) ⁻¹' {s | IsValidNode s} by ext; simp]
    exact .iInter fun w ↦ measurableSet_isValidNode.preimage (measurable_pi_apply w)
  let S : ℕ → TreeSpace → ℝ := fun N ω ↦ ∑ w ∈ wordsOfLength N, treeSide ω w
  have hS_nn : ∀ N ω, 0 ≤ S N ω := fun N ω ↦ Finset.sum_nonneg fun w _ ↦ (treeSide_mem_Icc ω w).1
  have heq : {ω : TreeSpace | Tendsto (fun N : ℕ ↦ S N ω) atTop (𝓝 0)} =
      ⋂ k : ℕ, ⋃ M : ℕ, ⋂ N : ℕ, ⋂ (_ : M ≤ N), (S N) ⁻¹' Set.Iio ((1 : ℝ) / ((k : ℝ) + 1)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage, Set.mem_Iio,
      Metric.tendsto_atTop, Real.dist_eq, sub_zero]
    refine ⟨fun ht k ↦ ?_, fun h ε hε ↦ ?_⟩
    · obtain ⟨M, hM⟩ := ht (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨M, fun N hMN ↦ by simpa [abs_of_nonneg (hS_nn N ω)] using hM N hMN⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; obtain ⟨M, hM⟩ := h k
      exact ⟨M, fun N hMN ↦ lt_trans (by simpa [abs_of_nonneg (hS_nn N ω)] using hM N hMN) hk⟩
  refine h1.inter (heq ▸ MeasurableSet.iInter fun k ↦ .iUnion fun M ↦ .iInter fun N ↦ ?_)
  exact MeasurableSet.iInter fun _ ↦
    measurableSet_Iio.preimage (Finset.measurable_sum _ fun w _ ↦ measurable_treeSide w)

private lemma ae_isGoodTree (p : unitInterval) :
    ∀ᵐ ω ∂treeMeasure p, IsGoodTree ω :=
  (ae_forall_isValidNode_treeMeasure p).and (ae_tendsto_sum_treeSide_zero p)

private lemma exists_limit_of_isGoodTree {ω : TreeSpace} (hω : IsGoodTree ω) :
    ∃ μ : Permuton, Tendsto (fun N ↦ approxTreePermuton ω N) atTop (𝓝 μ) := by
  obtain ⟨μ, -, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.isSeqCompact (x := fun N ↦ approxTreePermuton ω N) fun _ ↦ Set.mem_univ _
  refine ⟨μ, ?_⟩
  rw [Permuton.isClosedEmbedding_toProbMeasure.tendsto_nhds_iff,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hprob_lim :
      Tendsto (fun k ↦ ∫ z, f z ∂(approxTreePermuton ω (φ k)).toMeasure) atTop
        (𝓝 (∫ z, f z ∂μ.toMeasure)) := by
    have hp := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (Permuton.isClosedEmbedding_toProbMeasure.continuous.tendsto μ |>.comp hφ_lim) f
    simpa [Function.comp_def, Permuton.toMeasure_toProbMeasure] using hp
  have hbound : ∀ N : ℕ,
      |∫ z, f z ∂(approxTreePermuton ω N).toMeasure - ∫ z, f z ∂μ.toMeasure| ≤
        2 * ‖f‖ * ∑ w ∈ wordsOfLength N, treeSide ω w := fun N ↦ by
    have hsub : ∀ k : ℕ, N ≤ φ k →
        |∫ z, f z ∂(approxTreePermuton ω N).toMeasure -
            ∫ z, f z ∂(approxTreePermuton ω (φ k)).toMeasure| ≤
          2 * ‖f‖ * ∑ w ∈ wordsOfLength N, treeSide ω w := fun k hNk ↦ by
      have hadd : approxTreePermuton ω (φ k) =
          foldTree ω (fun u ↦ foldTree ω (fun _ ↦ Permuton.id) (φ k - N) u) N [] := by
        simpa [approxTreePermuton, Nat.add_sub_cancel' hNk] using
          foldTree_add ω (fun _ ↦ Permuton.id) N (φ k - N) []
      rw [hadd]
      exact abs_integral_foldTree_sub_le hω.1 N _ _ f
    have hcont : Continuous fun y : ℝ ↦
        |∫ z, f z ∂(approxTreePermuton ω N).toMeasure - y| :=
      continuous_abs.comp (continuous_const.sub continuous_id)
    exact le_of_tendsto ((hcont.tendsto _).comp hprob_lim)
      (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ hsub k (hk.trans (hφ_mono.id_le k))⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (by simpa using (tendsto_const_nhds (x := 2 * ‖f‖)).mul hω.2) ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have h0 : 0 ≤ 2 * ‖f‖ * ∑ w ∈ wordsOfLength N, treeSide ω w :=
    mul_nonneg (mul_nonneg (by positivity) (norm_nonneg f))
      (Finset.sum_nonneg fun w _ ↦ (treeSide_mem_Icc ω w).1)
  have hN' := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at hN'
  simpa [Function.comp_apply, Permuton.toMeasure_toProbMeasure, Real.dist_eq] using
    (hbound N).trans_lt hN'

/-- Limit permuton `limitTreePermuton ω : Permuton` of `approxTreePermuton ω N` on the full-measure
good event `IsGoodTree ω` (defaulting to `Permuton.id` off the null exceptional set). -/
def limitTreePermuton (ω : TreeSpace) : Permuton := by
  classical
  exact if h : IsGoodTree ω then (exists_limit_of_isGoodTree h).choose else Permuton.id

private lemma tendsto_approxTreePermuton_of_isGood {ω : TreeSpace} (hω : IsGoodTree ω) :
    Tendsto (fun N : ℕ ↦ approxTreePermuton ω N) atTop (𝓝 (limitTreePermuton ω)) := by
  classical
  simpa [limitTreePermuton, hω] using (exists_limit_of_isGoodTree hω).choose_spec

/-- Almost surely under `treeMeasure p`, `approxTreePermuton ω N` converges weakly to
`limitTreePermuton ω`. -/
theorem ae_tendsto_approxTreePermuton (p : unitInterval) :
    ∀ᵐ ω ∂treeMeasure p,
      Tendsto (fun N : ℕ ↦ approxTreePermuton ω N) atTop (𝓝 (limitTreePermuton ω)) := by
  filter_upwards [ae_isGoodTree p] with ω hω
  exact tendsto_approxTreePermuton_of_isGood hω

/-- `limitTreePermuton : TreeSpace → Permuton` is Borel measurable everywhere on `TreeSpace`. -/
@[fun_prop]
theorem measurable_limitTreePermuton : Measurable limitTreePermuton := by
  let S : Set TreeSpace := {ω | IsGoodTree ω}
  have hm_sub : Measurable (S.domRestrict limitTreePermuton) := by
    refine measurable_of_tendsto_metrizable' atTop
      (fun N ↦ (measurable_approxTreePermuton N).comp measurable_subtype_coe) ?_
    rw [tendsto_pi_nhds]; exact fun ⟨_, hω⟩ ↦ tendsto_approxTreePermuton_of_isGood hω
  have hm_compl : Measurable (Sᶜ.domRestrict limitTreePermuton) := by
    have heq : Sᶜ.domRestrict limitTreePermuton = fun _ ↦ Permuton.id := by
      classical
      funext ⟨ω, hω⟩
      change limitTreePermuton ω = Permuton.id
      simp [limitTreePermuton, show ¬ IsGoodTree ω from hω]
    rw [heq]; exact measurable_const
  exact measurable_of_restrict_of_restrict_compl measurableSet_isGoodTree hm_sub hm_compl

private lemma tendsto_coupledTreePermuton_of_isGood {ω : TreeSpace} (hω : IsGoodTree ω)
    (ξ : List Bool → Permuton) :
    Tendsto (fun N : ℕ ↦ coupledTreePermuton ω ξ N) atTop (𝓝 (limitTreePermuton ω)) := by
  have ha := tendsto_approxTreePermuton_of_isGood hω
  rw [Permuton.isClosedEmbedding_toProbMeasure.tendsto_nhds_iff,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at ha ⊢
  intro f
  have hfa := ha f
  simp only [Function.comp_def, Permuton.toMeasure_toProbMeasure] at hfa ⊢
  have hdiff :
      Tendsto (fun N ↦ ∫ z, f z ∂(coupledTreePermuton ω ξ N).toMeasure -
        ∫ z, f z ∂(approxTreePermuton ω N).toMeasure) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N ↦ abs_integral_foldTree_sub_le hω.1 N ξ _ f)
      (by simpa using (tendsto_const_nhds (x := 2 * ‖f‖)).mul hω.2)
  simpa using hdiff.add hfa

/-- **Exact law of `limitTreePermuton`**: pushing `treeMeasure p` forward by `limitTreePermuton`
yields `biasedBrownianSeparablePermutonLaw p`. -/
theorem hasLaw_limitTreePermuton (p : unitInterval) :
    HasLaw limitTreePermuton (biasedBrownianSeparablePermutonLaw p) (treeMeasure p) := by
  refine ⟨measurable_limitTreePermuton.aemeasurable, ?_⟩
  let P := biasedBrownianSeparablePermutonLaw p
  let L := Measure.infinitePi (fun _ : List Bool ↦ P)
  have hL : IsProbabilityMeasure L := by dsimp [L]; infer_instance
  let pm₁ : FiniteMeasure Permuton := ⟨(treeMeasure p).map limitTreePermuton, inferInstance⟩
  let pm₂ : FiniteMeasure Permuton := ⟨P, inferInstance⟩
  have hpm_eq : pm₁ = pm₂ := by
    refine FiniteMeasure.ext_of_forall_integral_eq fun g : Permuton →ᵇ ℝ ↦ ?_
    have hint_lim : ∫ q : TreeSpace × (List Bool → Permuton), g (limitTreePermuton q.1)
        ∂((treeMeasure p).prod L) = ∫ μ, g μ ∂pm₁ := by
      change ∫ q : TreeSpace × (List Bool → Permuton),
          (⇑g ∘ limitTreePermuton) (Prod.fst q) ∂((treeMeasure p).prod L) = _
      rw [← integral_map measurable_fst.aemeasurable
          (g.continuous.measurable.comp measurable_limitTreePermuton).aestronglyMeasurable,
        Measure.map_fst_prod, measure_univ, one_smul]
      change ∫ y : TreeSpace, g (limitTreePermuton y) ∂treeMeasure p =
        ∫ μ : Permuton, g μ ∂((treeMeasure p).map limitTreePermuton)
      rw [integral_map measurable_limitTreePermuton.aemeasurable g.continuous.aestronglyMeasurable]
    have hconst : ∀ N : ℕ, ∫ q : TreeSpace × (List Bool → Permuton),
        g (coupledTreePermuton q.1 q.2 N) ∂((treeMeasure p).prod L) = ∫ μ, g μ ∂pm₂ := fun N ↦ by
      rw [← integral_map (measurable_coupledTreePermuton N).aemeasurable
          g.continuous.aestronglyMeasurable, (hasLaw_coupledTreePermuton p N).map_eq]
      rfl
    have hae_lim : ∀ᵐ q ∂((treeMeasure p).prod L),
        Tendsto (fun N ↦ g (coupledTreePermuton q.1 q.2 N)) atTop
          (𝓝 (g (limitTreePermuton q.1))) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_isGoodTree p)] with ⟨ω, ξ⟩ hω
      exact (g.continuous.tendsto _).comp (tendsto_coupledTreePermuton_of_isGood hω ξ)
    have hconv := (tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
      (fun N ↦ (g.continuous.measurable.comp
          (measurable_coupledTreePermuton N)).aestronglyMeasurable)
      (integrable_const ‖g‖) (fun _ ↦ .of_forall fun _ ↦ g.norm_coe_le_norm _) hae_lim).congr
      hconst
    rw [← hint_lim]
    exact tendsto_nhds_unique hconv tendsto_const_nhds
  exact congrArg FiniteMeasure.toMeasure hpm_eq

private lemma measure_strip_compl_foldTree {ω : TreeSpace} (hω : ∀ u, IsValidNode (ω u))
    (w : List Bool) (N : ℕ) (hwN : w.length ≤ N) (leaves : List Bool → Permuton) :
    (foldTree ω leaves N []).toMeasure
        (Set.Icc (treeLeft ω w) (treeRight ω w) ×ˢ
          (Set.Icc (treeBottom ω w) (treeTop ω w))ᶜ) = 0 := by
  induction w generalizing ω N leaves with
  | nil =>
    simp only [treeLeft_nil, treeRight_def, treeSide_nil, zero_add, treeBottom_nil, treeTop_def]
    exact measure_mono_null (t := (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ)
      (fun _ hq hmem ↦ hq.2 hmem.2)
      (foldTree ω leaves N []).isPermuton.measure_compl_Icc_prod_Icc
  | cons b u ih =>
    cases N with
    | zero => simp at hwN
    | succ N =>
      have hw' : u.length ≤ N := by simpa using hwN
      have hs := hω []
      let a := treeLeft ω (b :: u); let c := treeBottom ω (b :: u); let s := treeSide ω (b :: u)
      let Xb := if b then maazounIntervalX2 (ω []).1.ofLp (ω []).2.1.2
        else maazounIntervalX1 (ω []).1.ofLp (ω []).2.1.2
      let θb := if b then maazounTheta2 (ω []).1.ofLp (ω []).2.1.2 (ω []).2.2
        else maazounTheta1 (ω []).1.ofLp (ω []).2.1.2 (ω []).2.2
      have hmθ : Measurable θb := by
        cases b <;> dsimp [θb]
        · exact measurable_maazounTheta1 _ _ _
        · exact measurable_maazounTheta2 _ _ _
      have hsub := treeSquare_nested_and_unit (subtree ω [b]) u
      have hr := hsub.2.1; rw [treeRight_def] at hr
      have hab : Set.Icc a (a + s) ⊆ Xb := fun x hx ↦ by
        dsimp only [a, s] at hx; rw [treeLeft_cons, treeSide_cons] at hx
        obtain ⟨hx1, hx2⟩ := hx
        cases b <;> dsimp [Xb]
        · have hsc := hs.nonneg 1
          simp only [maazounIntervalX1_def, Set.mem_Icc]
          simp only [childShiftX, childScale, hs, Bool.false_eq_true, ↓reduceIte] at hx1 hx2
          exact ⟨by nlinarith [hsub.1, hsc], by nlinarith [hsub.1, hr, hsc]⟩
        · have hsc := hs.nonneg 2
          simp only [maazounIntervalX2_def, Set.mem_Icc]
          simp only [childShiftX, childScale, hs, ↓reduceIte] at hx1 hx2
          exact ⟨by nlinarith [hsub.1, hsc], by nlinarith [hsub.1, hr, hsc]⟩
      have hmeasS : MeasurableSet (Set.Icc a (a + s) ×ˢ (Set.Icc c (c + s))ᶜ) :=
        measurableSet_Icc.prod measurableSet_Icc.compl
      have hrest :
          (foldTree ω leaves (N + 1) []).toMeasure.restrict (Xb ×ˢ Set.univ) =
            ENNReal.ofReal (childScale (ω []) b) •
              (foldTree ω leaves N [b]).toMeasure.map θb := by
        dsimp only [foldTree, Xb, θb]
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, childScale, hs]
        · exact restrict_strip1_maazounRescalePermuton hs.nonneg hs.2.1 hs.mem_Icc
            (ω []).2.2 (ω []).2.1.1 (foldTree ω leaves N [false]) (foldTree ω leaves N [true])
        · exact restrict_strip2_maazounRescalePermuton hs.nonneg hs.2.1 hs.mem_Icc
            (ω []).2.2 (ω []).2.1.1 (foldTree ω leaves N [false]) (foldTree ω leaves N [true])
      have happly := congrArg (fun ν : Measure (ℝ × ℝ) ↦
        ν (Set.Icc a (a + s) ×ˢ (Set.Icc c (c + s))ᶜ)) hrest
      rw [Measure.restrict_apply hmeasS,
        Set.inter_eq_left.mpr (Set.prod_mono hab (Set.subset_univ _)),
        smul_apply, smul_eq_mul, Measure.map_apply hmθ hmeasS] at happly
      have hpre : θb ⁻¹' (Set.Icc a (a + s) ×ˢ (Set.Icc c (c + s))ᶜ) =
          Set.Icc (treeLeft (subtree ω [b]) u) (treeRight (subtree ω [b]) u) ×ˢ
            (Set.Icc (treeBottom (subtree ω [b]) u) (treeTop (subtree ω [b]) u))ᶜ := by
        ext ⟨x, y⟩
        dsimp only [a, c, s, θb]
        rw [treeLeft_cons, treeBottom_cons, treeSide_cons, treeRight_def, treeTop_def]
        cases b
        · have hd1 := hs.1 1
          simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_preimage, Set.mem_prod, Set.mem_Icc,
            Set.mem_compl_iff, maazounTheta1_mem_subsquare, childShiftX, childShiftY, childScale,
            hs]
          constructor <;> rintro ⟨⟨hx1, hx2⟩, hy⟩ <;> refine ⟨⟨?_, ?_⟩, fun hy' ↦ hy ⟨?_, ?_⟩⟩ <;>
            nlinarith
        · have hd2 := hs.1 2
          simp only [↓reduceIte, Set.mem_preimage, Set.mem_prod, Set.mem_Icc, Set.mem_compl_iff,
            maazounTheta2_mem_subsquare, childShiftX, childShiftY, childScale, hs]
          constructor <;> rintro ⟨⟨hx1, hx2⟩, hy⟩ <;> refine ⟨⟨?_, ?_⟩, fun hy' ↦ hy ⟨?_, ?_⟩⟩ <;>
            nlinarith
      have hfoldb : foldTree ω leaves N [b] =
          foldTree (subtree ω [b]) (fun v ↦ leaves (b :: v)) N [] := by
        simpa [List.singleton_append] using foldTree_subtree ω leaves N [b] []
      dsimp only [a, c, s] at happly hpre
      rw [← treeRight_def, ← treeTop_def] at happly hpre
      have hih := ih (fun v ↦ hω (b :: v)) N hw' (fun v ↦ leaves (b :: v))
      change (foldTree (subtree ω [b]) (fun v ↦ leaves (b :: v)) N []).toMeasure
          (Set.Icc (treeLeft (subtree ω [b]) u) (treeRight (subtree ω [b]) u) ×ˢ
            (Set.Icc (treeBottom (subtree ω [b]) u) (treeTop (subtree ω [b]) u))ᶜ) = 0 at hih
      rw [happly, hpre, hfoldb, hih, mul_zero]

private lemma strip_localization_limitTreePermuton {ω : TreeSpace} (hω : IsGoodTree ω)
    (w : List Bool) :
    (limitTreePermuton ω).toMeasure
        (Set.Icc (treeLeft ω w) (treeRight ω w) ×ˢ
          (Set.Icc (treeBottom ω w) (treeTop ω w))ᶜ) = 0 ∧
      (limitTreePermuton ω).toMeasure (treeSquare ω w) = ENNReal.ofReal (treeSide ω w) := by
  have hlim := tendsto_approxTreePermuton_of_isGood hω
  rw [Permuton.isClosedEmbedding_toProbMeasure.tendsto_nhds_iff] at hlim
  let G : Set (ℝ × ℝ) :=
    Set.Ioo (treeLeft ω w) (treeRight ω w) ×ˢ (Set.Icc (treeBottom ω w) (treeTop ω w))ᶜ
  have hlim_G : ((limitTreePermuton ω).toProbMeasure : Measure (ℝ × ℝ)) G ≤
      Filter.atTop.liminf fun N : ℕ ↦
        ((approxTreePermuton ω N).toProbMeasure : Measure (ℝ × ℝ)) G :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim
      (isOpen_Ioo.prod isClosed_Icc.isOpen_compl)
  have hzero_ev : ∀ᶠ N : ℕ in Filter.atTop,
      ((approxTreePermuton ω N).toProbMeasure : Measure (ℝ × ℝ)) G = 0 :=
    Filter.eventually_atTop.mpr ⟨w.length, fun N hN ↦ by
      rw [Permuton.toMeasure_toProbMeasure]
      exact measure_mono_null (Set.prod_mono_left Set.Ioo_subset_Icc_self)
        (measure_strip_compl_foldTree hω.1 w N hN _)⟩
  have hG_zero : (limitTreePermuton ω).toMeasure G = 0 := by
    rw [← Permuton.toMeasure_toProbMeasure (limitTreePermuton ω)]
    exact le_antisymm (hlim_G.trans_eq ((Filter.Tendsto.liminf_eq
      (tendsto_const_nhds.congr' (hzero_ev.mono fun _ h ↦ h.symm))).trans rfl)) bot_le
  have hsing : ∀ x : ℝ, (limitTreePermuton ω).toMeasure ({x} ×ˢ Set.univ) = 0 := fun x ↦ by
    have _ := (limitTreePermuton ω).isPermuton.nullSingletonClass_fst
    rw [(limitTreePermuton ω).isPermuton.isCoupling.measure_prod_univ (measurableSet_singleton x),
      measure_singleton]
  have hcompl_zero : (limitTreePermuton ω).toMeasure
      (Set.Icc (treeLeft ω w) (treeRight ω w) ×ˢ
        (Set.Icc (treeBottom ω w) (treeTop ω w))ᶜ) = 0 := by
    refine measure_mono_null
      (t := (G ∪ ({treeLeft ω w} ×ˢ Set.univ)) ∪ ({treeRight ω w} ×ˢ Set.univ))
      (fun ⟨x, y⟩ ⟨⟨hx1, hx2⟩, hy⟩ ↦ ?_) (by simp [measure_union_null, hG_zero, hsing])
    rcases eq_or_lt_of_le hx1 with rfl | hx1'; · exact Or.inl (Or.inr ⟨rfl, trivial⟩)
    rcases eq_or_lt_of_le hx2 with rfl | hx2'; · exact Or.inr ⟨rfl, trivial⟩
    exact Or.inl (Or.inl ⟨⟨hx1', hx2'⟩, hy⟩)
  refine ⟨hcompl_zero, ?_⟩
  have hunit := treeSquare_nested_and_unit ω w
  have hsnn := (treeSide_mem_Icc ω w).1
  have hle_ab : treeLeft ω w ≤ treeRight ω w := by rw [treeRight_def]; linarith
  have hstrip_mass : (limitTreePermuton ω).toMeasure
      (Set.Icc (treeLeft ω w) (treeRight ω w) ×ˢ Set.Icc (0 : ℝ) 1) =
      ENNReal.ofReal (treeSide ω w) := by
    have hr :=
      (limitTreePermuton ω).isPermuton.measureReal_Icc_prod_Icc_fst hunit.1 hle_ab hunit.2.1
    rw [treeRight_def, add_sub_cancel_left] at hr
    rw [← hr, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), treeRight_def]
  have hle1 : (limitTreePermuton ω).toMeasure (treeSquare ω w) ≤ (limitTreePermuton ω).toMeasure
      (Set.Icc (treeLeft ω w) (treeRight ω w) ×ˢ Set.Icc (0 : ℝ) 1) :=
    measure_mono fun _ ⟨hx, hy⟩ ↦ ⟨hx, ⟨le_trans hunit.2.2.1 hy.1, le_trans hy.2 hunit.2.2.2.1⟩⟩
  have hle2 : (limitTreePermuton ω).toMeasure
      (Set.Icc (treeLeft ω w) (treeRight ω w) ×ˢ Set.Icc (0 : ℝ) 1) ≤
      (limitTreePermuton ω).toMeasure (treeSquare ω w) := by
    have hsub : Set.Icc (treeLeft ω w) (treeRight ω w) ×ˢ Set.Icc (0 : ℝ) 1 ⊆
        treeSquare ω w ∪ (Set.Icc (treeLeft ω w) (treeRight ω w) ×ˢ
          (Set.Icc (treeBottom ω w) (treeTop ω w))ᶜ) := fun p ⟨hx, _⟩ ↦ by
      by_cases hy : p.2 ∈ Set.Icc (treeBottom ω w) (treeTop ω w)
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hy⟩
    exact (measure_mono hsub).trans
      ((measure_union_le _ _).trans_eq (by rw [hcompl_zero, add_zero]))
  exact (le_antisymm hle1 hle2).trans hstrip_mass

/-- **Open-strip topological support localization**: for any permuton `μ` whose vertical strip
`[a, b] × [c, d]ᶜ` has zero mass, any point `q ∈ μ.toMeasure.support` with `q.1 ∈ Set.Ioo a b`
satisfies `q.2 ∈ Set.Icc c d`. -/
theorem mem_Icc_of_mem_support_strip_compl_zero {μ : Permuton} {a b c d : ℝ}
    (hcompl : μ.toMeasure (Set.Icc a b ×ˢ (Set.Icc c d)ᶜ) = 0) {q : ℝ × ℝ}
    (hq : q ∈ μ.toMeasure.support) (hqx : q.1 ∈ Set.Ioo a b) : q.2 ∈ Set.Icc c d := by
  by_contra hnot
  have hpos : 0 < μ.toMeasure (Set.Ioo a b ×ˢ (Set.Icc c d)ᶜ) := by
    rw [Measure.support_eq_forall_isOpen] at hq
    exact hq _ ⟨hqx, hnot⟩ (isOpen_Ioo.prod isClosed_Icc.isOpen_compl)
  exact hpos.ne' (measure_mono_null (Set.prod_mono_left Set.Ioo_subset_Icc_self) hcompl)

/-- Almost surely under `treeMeasure p`, `limitTreePermuton ω` satisfies node positivity, vanishing
depth-`N` side sum, exact mass `treeSide ω w` on every `treeSquare ω w`, and zero mass on every
vertical strip complement. -/
theorem ae_limitTreePermuton_subsquares (p : unitInterval) :
    ∀ᵐ ω ∂treeMeasure p,
      (∀ w : List Bool, (∀ i : Fin 3, 0 < (ω w).1 i) ∧ (∑ i : Fin 3, (ω w).1 i = 1) ∧
          (ω w).2.1.2 ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ∧
        Tendsto (fun N : ℕ ↦ ∑ w ∈ wordsOfLength N, treeSide ω w) atTop (𝓝 0) ∧
        ∀ w : List Bool,
          (limitTreePermuton ω).toMeasure
              (Set.Icc (treeLeft ω w) (treeRight ω w) ×ˢ
                (Set.Icc (treeBottom ω w) (treeTop ω w))ᶜ) = 0 ∧
            (limitTreePermuton ω).toMeasure (treeSquare ω w) = ENNReal.ofReal (treeSide ω w) := by
  filter_upwards [ae_isGoodTree p] with ω hω
  exact ⟨fun w ↦ ⟨(hω.1 w).1, (hω.1 w).2.1, (hω.1 w).2.2⟩, hω.2,
    fun w ↦ strip_localization_limitTreePermuton hω w⟩

/-- Almost surely under `nodeMeasure p`, Dirichlet weights are positive and `z₀ ∈ (0, 1)^2`. -/
theorem ae_validNode_nodeMeasure (p : unitInterval) :
    ∀ᵐ s ∂nodeMeasure p, (∀ i : Fin 3, 0 < s.1 i) ∧ (∑ i : Fin 3, s.1 i = 1) ∧
      s.2.1.2 ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 :=
  (ae_isValidNode_nodeMeasure p).mono fun _ hs ↦ ⟨hs.1, hs.2.1, hs.2.2⟩

/-- Strict positivity of `treeSide ω w` on valid trees. -/
theorem treeSide_pos_of_valid {ω : TreeSpace}
    (hω : ∀ w, (∀ i : Fin 3, 0 < (ω w).1 i) ∧ (∑ i : Fin 3, (ω w).1 i = 1) ∧
      (ω w).2.1.2 ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (w : List Bool) :
    0 < treeSide ω w := treeSide_pos (fun u ↦ ⟨(hω u).1, (hω u).2.1, (hω u).2.2⟩) w

/-- Recursive side-length update at a valid node `ω w`. -/
theorem treeSide_append_singleton_of_valid {ω : TreeSpace} {w : List Bool}
    (h1 : ∀ i : Fin 3, 0 < (ω w).1 i) (h2 : ∑ i : Fin 3, (ω w).1 i = 1)
    (h3 : (ω w).2.1.2 ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (b : Bool) :
    treeSide ω (w ++ [b]) = treeSide ω w * (if b then (ω w).1 2 else (ω w).1 1) := by
  rw [treeSide_append_singleton]; simp [childScale, IsValidNode, h1, h2, h3]

/-- Recursive left-endpoint update at a valid node `ω w`. -/
theorem treeLeft_append_singleton_of_valid {ω : TreeSpace} {w : List Bool}
    (h1 : ∀ i : Fin 3, 0 < (ω w).1 i) (h2 : ∑ i : Fin 3, (ω w).1 i = 1)
    (h3 : (ω w).2.1.2 ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (b : Bool) :
    treeLeft ω (w ++ [b]) = treeLeft ω w + treeSide ω w *
      (if b then (ω w).1 0 * (ω w).2.1.2.1 + (ω w).1 1 else (ω w).1 0 * (ω w).2.1.2.1) := by
  rw [treeLeft_append_singleton]; simp [childShiftX, IsValidNode, h1, h2, h3]

end Papers.arxiv_2605_02298
