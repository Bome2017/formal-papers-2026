module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan X. Fang, Junwei Lu, Eran Nevo, Yuan
   Yao, Hailun Zheng, "Unimodality of Independence Polynomials for Sufficiently Large Forests",
   arXiv:2609.20961, https://arxiv.org/abs/2609.20961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import Papers.arxiv_2609_20961.FourierBound

import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Connected Component Decomposition of the Hard-Core Model

Connected-component decomposition of finite graphs and forests under the hard-core model:
component vertex finsets, partition-function/mean/variance factorization, characteristic-function
factorization into the product measure of independent component size distributions, support
boundedness, and variance bounds when all components have bounded size.

## Main declarations

- `Papers.arxiv_2609_20961.hasSmallComponents`: predicate requiring every connected component of
  a graph to have at most `b` vertices.
- `Papers.arxiv_2609_20961.componentFinset`: finite vertex finset supporting a connected
  component.
- `Papers.arxiv_2609_20961.acyclic_induce_component_isTree`: every connected component of an
  acyclic graph induces a tree.
- `Papers.arxiv_2609_20961.partitionFun_eq_prod_components`,
  `Papers.arxiv_2609_20961.hardCoreMean_eq_sum_components`,
  `Papers.arxiv_2609_20961.hardCoreVar_eq_sum_components`,
  `Papers.arxiv_2609_20961.hardCoreSizeLaw_eq_map_sum_pi_components`: component factorization
  of the partition function, mean, variance, and size law into independent component laws.
- `Papers.arxiv_2609_20961.ae_mem_Icc_hardCoreSizeLaw`,
  `Papers.arxiv_2609_20961.hardCoreVar_le_of_hasSmallComponents`,
  `Papers.arxiv_2609_20961.hardCoreVar_le_of_hasSmallComponents_one`: bounded support of
  `hardCoreSizeLaw` and component-size variance bounds, including $\sigma^2 \le n / 4$ when
  every component has size at most $1$.

## Source correspondence

- `tree_unimodality_edited.tex` (`arXiv:2609.20961`), Section 5, component independence and the
  terminal variance bound $S \le n / 4$ for
  $b = 1$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20961

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal

/-! ### 1. Connected Component Decomposition and Independent Size-Law Factorization -/

section ComponentDecomposition

/-- Every connected component of `G` has vertex cardinality at most `b`. -/
noncomputable def hasSmallComponents {V : Type*} (G : SimpleGraph V) (b : ℕ) : Prop :=
  ∀ c : G.ConnectedComponent, c.supp.ncard ≤ b

/-- Definitional unfolding of `hasSmallComponents`. -/
lemma hasSmallComponents_def {V : Type*} (G : SimpleGraph V) (b : ℕ) :
    hasSmallComponents G b = ∀ c : G.ConnectedComponent, c.supp.ncard ≤ b := by rfl

/-- The finite vertex subset supporting a connected component `c` of `G`. -/
noncomputable def componentFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) : Finset V := setToFinset c.supp

/-- Definitional unfolding of `componentFinset`. -/
lemma componentFinset_def {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) : componentFinset c = setToFinset c.supp := by rfl

/-- Membership characterization for `componentFinset`. -/
@[simp]
lemma mem_componentFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : G.ConnectedComponent} {v : V} : v ∈ componentFinset c ↔ v ∈ c.supp := by
  rw [componentFinset_def, mem_setToFinset]

/-- Cardinality of `componentFinset c` equals `c.supp.ncard`. -/
lemma card_componentFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) : (componentFinset c).card = c.supp.ncard := by
  rw [componentFinset_def, card_setToFinset]

/-- Every connected component has positive vertex cardinality. -/
lemma card_componentFinset_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) : 0 < (componentFinset c).card :=
  let ⟨v, hv⟩ := c.nonempty_supp; Finset.card_pos.mpr ⟨v, mem_componentFinset.mpr hv⟩

/-- Graph isomorphism between induced subgraphs on extensionally equal finsets. -/
def induceFinsetEqIso {V : Type*} (G : SimpleGraph V) {U W : Finset V}
    (h : (U : Set V) = (W : Set V)) : G.induce (U : Set V) ≃g G.induce (W : Set V) :=
  { toFun := fun x ↦ ⟨x.1, h ▸ x.2⟩, invFun := fun x ↦ ⟨x.1, h.symm ▸ x.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

private def componentInduceIso {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) : G.induce (componentFinset c : Set V) ≃g c.toSimpleGraph :=
  { toFun := fun x ↦ ⟨x.1, mem_componentFinset.mp (Finset.mem_coe.mp x.2)⟩,
    invFun := fun x ↦ ⟨x.1, Finset.mem_coe.mpr (mem_componentFinset.mpr x.2)⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

/-- Graph isomorphism between `G.induce (Finset.univ : Set V)` and `G`. -/
def induceUnivIso {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
  { toFun := fun x ↦ x.1, invFun := fun x ↦ ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

/-- Every connected component of an acyclic graph induces a tree. -/
theorem acyclic_induce_component_isTree {V : Type*} [Fintype V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) (c : F.ConnectedComponent) :
    (F.induce (componentFinset c : Set V)).IsTree :=
  (componentInduceIso c).isTree_iff.mpr (hF.isTree_connectedComponent c)

/-- Component finsets of a graph are pairwise disjoint. -/
lemma pairwiseDisjoint_componentFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    ((Finset.univ : Finset G.ConnectedComponent) : Set G.ConnectedComponent).PairwiseDisjoint
      (componentFinset (G := G)) := by
  intro c _ d _ hcd
  rw [Function.onFun, ← Finset.disjoint_coe, componentFinset_def, componentFinset_def,
    coe_setToFinset, coe_setToFinset]
  exact G.pairwise_disjoint_supp_connectedComponent hcd

/-- Vertices in distinct connected components of `G` are non-adjacent. -/
lemma noAdj_componentFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c d : G.ConnectedComponent) (hcd : c ≠ d) {u w : V}
    (hu : u ∈ componentFinset c) (hw : w ∈ componentFinset d) : ¬ G.Adj u w := fun hadj ↦
  hcd ((mem_componentFinset.mp hu).symm.trans
    ((ConnectedComponent.connectedComponentMk_eq_of_adj hadj).trans (mem_componentFinset.mp hw)))

/-- All component finsets of `G` partition `Finset.univ`. -/
lemma biUnion_componentFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    (Finset.univ : Finset G.ConnectedComponent).biUnion componentFinset = Finset.univ := by
  ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, mem_componentFinset, true_and, iff_true]
  exact ⟨G.connectedComponentMk v, ConnectedComponent.connectedComponentMk_mem⟩

private lemma set_univ_eq_biUnion_componentFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    ((Finset.univ : Finset V) : Set V) =
      (((Finset.univ : Finset G.ConnectedComponent).biUnion componentFinset : Finset V) :
        Set V) := by rw [Finset.coe_inj, biUnion_componentFinset]

/-- Sum of component sizes equals `Fintype.card V`. -/
lemma sum_card_componentFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    ∑ c : G.ConnectedComponent, (componentFinset c).card = Fintype.card V := by
  classical
  rw [← Finset.card_biUnion (fun c hc d hd hcd ↦ pairwiseDisjoint_componentFinset G hc hd hcd),
    biUnion_componentFinset G, Finset.card_univ]

/-- Component count is at most `Fintype.card V`. -/
lemma card_connectedComponent_le_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] : Fintype.card G.ConnectedComponent ≤ Fintype.card V := by
  classical
  have hle : ∑ _c : G.ConnectedComponent, (1 : ℕ) ≤
      ∑ c : G.ConnectedComponent, (componentFinset c).card :=
    Finset.sum_le_sum fun c _ ↦ card_componentFinset_pos c
  simpa [sum_card_componentFinset G] using hle

/-- Partition function factors as a product over connected components. -/
theorem partitionFun_eq_prod_components {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] (lam : ℝ) :
    partitionFun G lam =
      ∏ c : G.ConnectedComponent, partitionFun (G.induce (componentFinset c : Set V)) lam := by
  classical
  rw [← partitionFun_iso (induceUnivIso G) lam,
    partitionFun_iso (induceFinsetEqIso G (set_univ_eq_biUnion_componentFinset G)) lam]
  exact partitionFun_biUnion_eq_prod G Finset.univ componentFinset
    (pairwiseDisjoint_componentFinset G)
    (fun c _ d _ hcd u hu w hw ↦ noAdj_componentFinset G c d hcd hu hw) lam

/-- Hard-core mean splits as a sum over connected components. -/
theorem hardCoreMean_eq_sum_components {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreMean G lam =
      ∑ c : G.ConnectedComponent, hardCoreMean (G.induce (componentFinset c : Set V)) lam := by
  classical
  rw [← hardCoreMean_iso (induceUnivIso G) hlam,
    hardCoreMean_iso (induceFinsetEqIso G (set_univ_eq_biUnion_componentFinset G)) hlam]
  exact hardCoreMean_biUnion_eq_sum G Finset.univ componentFinset
    (pairwiseDisjoint_componentFinset G)
    (fun c _ d _ hcd u hu w hw ↦ noAdj_componentFinset G c d hcd hu hw) hlam

/-- Hard-core variance splits as a sum over connected components. -/
theorem hardCoreVar_eq_sum_components {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreVar G lam =
      ∑ c : G.ConnectedComponent, hardCoreVar (G.induce (componentFinset c : Set V)) lam := by
  classical
  rw [← hardCoreVar_iso (induceUnivIso G) hlam,
    hardCoreVar_iso (induceFinsetEqIso G (set_univ_eq_biUnion_componentFinset G)) hlam]
  exact hardCoreVar_biUnion_eq_sum G Finset.univ componentFinset
    (pairwiseDisjoint_componentFinset G)
    (fun c _ d _ hcd u hu w hw ↦ noAdj_componentFinset G c d hcd hu hw) hlam

/-- Characteristic function of `hardCoreSizeLaw H lam` expressed via `H.independencePolynomial`. -/
lemma charFun_hardCoreSizeLaw_eq_aeval {W : Type*} [Fintype W] (H : SimpleGraph W)
    {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    charFun (hardCoreSizeLaw H lam) t = ((partitionFun H lam : ℝ) : ℂ)⁻¹ *
      Polynomial.aeval ((lam : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
        H.independencePolynomial := by
  rw [charFun_hardCoreSizeLaw H hlam t, H.independencePolynomial_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hexp : Complex.exp ((J.card : ℝ) * t * Complex.I) =
      (Complex.exp ((t : ℂ) * Complex.I)) ^ J.card := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [Polynomial.aeval_X_pow, mul_pow, ← Complex.ofReal_pow, hexp]; push_cast; ring

private lemma charFun_induce_biUnion_eq_prod {V ι : Type*} [DecidableEq V]
    (G : SimpleGraph V) (s : Finset ι) (U : ι → Finset V)
    (hdisj : (s : Set ι).PairwiseDisjoint U)
    (hnoadj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ U i, ∀ w ∈ U j, ¬ G.Adj u w)
    {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    charFun (hardCoreSizeLaw (G.induce ((s.biUnion U : Finset V) : Set V)) lam) t =
      ∏ i ∈ s, charFun (hardCoreSizeLaw (G.induce (U i : Set V)) lam) t := by
  rw [charFun_hardCoreSizeLaw_eq_aeval _ hlam t,
    independencePolynomial_biUnion_eq_prod G s U hdisj hnoadj, map_prod,
    partitionFun_biUnion_eq_prod G s U hdisj hnoadj lam, Complex.ofReal_prod,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (charFun_hardCoreSizeLaw_eq_aeval _ hlam t).symm

/-- Under `hardCoreSizeLaw G lam`, the size distribution equals the law of the sum of
independent component size variables on the product measure over connected components. -/
theorem hardCoreSizeLaw_eq_map_sum_pi_components {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreSizeLaw G lam =
      (Measure.pi fun c : G.ConnectedComponent ↦
          hardCoreSizeLaw (G.induce (componentFinset c : Set V)) lam).map
        (fun ω : G.ConnectedComponent → ℝ ↦ ∑ c : G.ConnectedComponent, ω c) := by
  classical
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [← hardCoreSizeLaw_iso (induceUnivIso G) hlam,
    hardCoreSizeLaw_iso (induceFinsetEqIso G (set_univ_eq_biUnion_componentFinset G)) hlam,
    charFun_induce_biUnion_eq_prod G Finset.univ componentFinset
      (pairwiseDisjoint_componentFinset G)
      (fun c _ d _ hcd u hu w hw ↦ noAdj_componentFinset G c d hcd hu hw) hlam t,
    charFun_map_sum_pi_eq_prod, Finset.prod_apply]

/-- Every independent-set size outcome in `hardCoreSizeLaw G lam` lies in `[0, Fintype.card V]`. -/
lemma ae_mem_Icc_hardCoreSizeLaw {V : Type*} [Fintype V] (G : SimpleGraph V) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ∀ᵐ x ∂(hardCoreSizeLaw G lam), x ∈ Set.Icc (0 : ℝ) (Fintype.card V : ℝ) := by
  rw [ae_iff, hardCoreSizeLaw_eq_sum_dirac G hlam]
  classical
  have hsum : ∀ (u : Finset (Finset V)) (s : Set ℝ),
      (∑ J ∈ u, ENNReal.ofReal (lam ^ J.card / partitionFun G lam) • Measure.dirac (J.card : ℝ))
        s = ∑ J ∈ u, (ENNReal.ofReal (lam ^ J.card / partitionFun G lam) •
          Measure.dirac (J.card : ℝ)) s := fun u s ↦ by
    induction u using Finset.induction with
    | empty => simp | @insert J u hJu ih => simp [Finset.sum_insert hJu, ih]
  rw [hsum]; refine Finset.sum_eq_zero fun J _ ↦ ?_
  have hnot : (J.card : ℝ) ∉ {x : ℝ | ¬ x ∈ Set.Icc (0 : ℝ) (Fintype.card V : ℝ)} :=
    not_not.mpr ⟨Nat.cast_nonneg J.card, Nat.cast_le.mpr (Finset.card_le_univ J)⟩
  have hms : MeasurableSet {x : ℝ | ¬ x ∈ Set.Icc (0 : ℝ) (Fintype.card V : ℝ)} :=
    measurableSet_Icc.compl
  rw [smul_apply, Measure.dirac_apply' _ hms, Set.indicator_of_notMem hnot, smul_zero]

/-- When every connected component has at most `b` vertices, `hardCoreVar G lam ≤ n * b ^ 2 / 4`. -/
theorem hardCoreVar_le_of_hasSmallComponents {V : Type*} [Fintype V] (G : SimpleGraph V)
    {b : ℕ} (hb : hasSmallComponents G b) {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreVar G lam ≤ (Fintype.card V : ℝ) * (b : ℝ) ^ 2 / 4 := by
  classical
  rw [hardCoreVar_eq_sum_components G hlam]
  have hcomp : ∀ c : G.ConnectedComponent,
      hardCoreVar (G.induce (componentFinset c : Set V)) lam ≤ (b : ℝ) ^ 2 / 4 := fun c ↦ by
    rw [← variance_id_hardCoreSizeLaw _ hlam]
    have hae : ∀ᵐ x ∂(hardCoreSizeLaw (G.induce (componentFinset c : Set V)) lam),
        (id x) ∈ Set.Icc (0 : ℝ) (b : ℝ) := by
      filter_upwards [ae_mem_Icc_hardCoreSizeLaw (G.induce (componentFinset c : Set V)) hlam]
        with x hx
      exact ⟨hx.1, hx.2.trans (Nat.cast_le.mpr (by
        simpa only [Finset.coe_sort_coe, Fintype.card_coe] using
          (card_componentFinset c).symm ▸ hb c))⟩
    exact (variance_le_sq_of_bounded hae aemeasurable_id).trans_eq (by ring)
  calc ∑ c : G.ConnectedComponent, hardCoreVar (G.induce (componentFinset c : Set V)) lam
      ≤ ∑ _c : G.ConnectedComponent, ((b : ℝ) ^ 2 / 4) := Finset.sum_le_sum fun c _ ↦ hcomp c
    _ = (Fintype.card G.ConnectedComponent : ℝ) * ((b : ℝ) ^ 2 / 4) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card V : ℝ) * (b : ℝ) ^ 2 / 4 := by
        rw [← mul_div_assoc]; gcongr; exact_mod_cast card_connectedComponent_le_card G

/-- When every connected component has at most `1` vertex, `hardCoreVar G lam ≤ n / 4`. -/
theorem hardCoreVar_le_of_hasSmallComponents_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hb : hasSmallComponents G 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreVar G lam ≤ (Fintype.card V : ℝ) / 4 := by
  simpa using hardCoreVar_le_of_hasSmallComponents G hb hlam

end ComponentDecomposition

end Papers.arxiv_2609_20961
