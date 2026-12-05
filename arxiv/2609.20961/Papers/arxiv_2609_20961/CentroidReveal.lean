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

public import Papers.arxiv_2609_20961.ComponentDecomp
public import Papers.arxiv_2609_20961.RootMoments

/-!
# Deterministic Centroid Reveal Process and Moment-Mixture Decomposition

Formalization of the deterministic centroid reveal decision tree on finite forests, terminal
outcome weights and active vertex subsets, single-step component isolation for root moments, exact
conditional mixture decomposition of `hardCoreSizeLaw`, and the total-variance decomposition
$\sigma^2 = \mathbb{E}[S] + \mathrm{Var}(M)$.

## Main declarations

- `Papers.arxiv_2609_20961.revealAbsentSet`,
  `Papers.arxiv_2609_20961.revealOccupiedSet`: active vertex subsets remaining after revealing
  a centroid absent or occupied.
- `Papers.arxiv_2609_20961.RevealOutcome`, `Papers.arxiv_2609_20961.outcomeMean`,
  `Papers.arxiv_2609_20961.outcomeVar`: terminal reveal history record, conditional mean, and
  conditional variance.
- `Papers.arxiv_2609_20961.RevealTree`, `Papers.arxiv_2609_20961.buildRevealTree`,
  `Papers.arxiv_2609_20961.RevealTree.outcomes`,
  `Papers.arxiv_2609_20961.RevealTree.pathSizes`: binary centroid reveal decision tree and its
  terminal outcomes and split-size paths.
- `Papers.arxiv_2609_20961.root_quantities_induce_component`: single-step component isolation
  for `hardCoreOccProb`, `rootMeanDiff`, and `rootVarDiff`.
- `Papers.arxiv_2609_20961.hardCoreSizeLaw_eq_sum_revealOutcomes`,
  `Papers.arxiv_2609_20961.hardCoreMean_eq_sum_revealOutcomes`,
  `Papers.arxiv_2609_20961.hardCoreVar_eq_expected_terminal_add_meanVar`: exact conditional
  mixture, expectation, and total-variance identities across terminal outcomes.

## Source correspondence

- `tree_unimodality_edited.tex` (`arXiv:2609.20961`), Section 5, Equations  and the
  deterministic centroid reveal
  decomposition setup.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20961

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal

/-! ### 1. Active Subset Updates, Reveal Outcomes, and Centroid Reveal Tree -/

section RevealProcess

/-- Active vertex subset remaining after revealing vertex `v` to be absent: `U \ {v}`. -/
noncomputable def revealAbsentSet {V : Type*} [Fintype V] (U : Finset V) (v : V) : Finset V :=
  setToFinset ((U : Set V) \ {v})

/-- Definitional unfolding of `revealAbsentSet`. -/
lemma revealAbsentSet_def {V : Type*} [Fintype V] (U : Finset V) (v : V) :
    revealAbsentSet U v = setToFinset ((U : Set V) \ {v}) := by rfl

/-- Membership characterization for `revealAbsentSet`. -/
@[simp]
lemma mem_revealAbsentSet {V : Type*} [Fintype V] {U : Finset V} {v w : V} :
    w ∈ revealAbsentSet U v ↔ w ∈ U ∧ w ≠ v := by rw [revealAbsentSet_def, mem_setToFinset]; simp

/-- Active vertex subset remaining after revealing vertex `v` to be occupied: `U \ N_F[v]`. -/
noncomputable def revealOccupiedSet {V : Type*} [Fintype V] (F : SimpleGraph V) (U : Finset V)
    (v : V) : Finset V := setToFinset ((U : Set V) \ F.closedNeighborSet v)

/-- Definitional unfolding of `revealOccupiedSet`. -/
lemma revealOccupiedSet_def {V : Type*} [Fintype V] (F : SimpleGraph V) (U : Finset V) (v : V) :
    revealOccupiedSet F U v = setToFinset ((U : Set V) \ F.closedNeighborSet v) := by rfl

/-- Membership characterization for `revealOccupiedSet`. -/
@[simp]
lemma mem_revealOccupiedSet {V : Type*} [Fintype V] {F : SimpleGraph V} {U : Finset V}
    {v w : V} : w ∈ revealOccupiedSet F U v ↔ w ∈ U ∧ w ≠ v ∧ ¬ F.Adj v w := by
  rw [revealOccupiedSet_def, mem_setToFinset, Set.mem_sdiff, Finset.mem_coe,
    F.mem_closedNeighborSet, not_or]

/-- `revealAbsentSet U v` is a subset of `U`. -/
lemma revealAbsentSet_subset {V : Type*} [Fintype V] (U : Finset V) (v : V) :
    revealAbsentSet U v ⊆ U := fun _ hw ↦ (mem_revealAbsentSet.mp hw).1

private lemma revealOccupiedSet_subset_absent {V : Type*} [Fintype V] (F : SimpleGraph V)
    (U : Finset V) (v : V) : revealOccupiedSet F U v ⊆ revealAbsentSet U v := fun _ hw ↦
  let h := mem_revealOccupiedSet.mp hw; mem_revealAbsentSet.mpr ⟨h.1, h.2.1⟩

/-- `revealOccupiedSet F U v` is a subset of `U`. -/
lemma revealOccupiedSet_subset {V : Type*} [Fintype V] (F : SimpleGraph V) (U : Finset V)
    (v : V) : revealOccupiedSet F U v ⊆ U :=
  (revealOccupiedSet_subset_absent F U v).trans (revealAbsentSet_subset U v)

private lemma card_revealAbsentSet_lt {V : Type*} [Fintype V] {U : Finset V} {v : V}
    (hv : v ∈ U) : (revealAbsentSet U v).card < U.card :=
  Finset.card_lt_card
    ⟨revealAbsentSet_subset U v, fun h ↦ (mem_revealAbsentSet.mp (h hv)).2 rfl⟩

private lemma card_revealOccupiedSet_lt {V : Type*} [Fintype V] (F : SimpleGraph V)
    {U : Finset V} {v : V} (hv : v ∈ U) : (revealOccupiedSet F U v).card < U.card :=
  (Finset.card_le_card (revealOccupiedSet_subset_absent F U v)).trans_lt
    (card_revealAbsentSet_lt hv)

/-- Terminal outcome of a centroid reveal history, recording its probability weight `prob`, the
deterministic count `occupiedOffset` of revealed occupied centroids, and the remaining active
vertex subset `active`. -/
structure RevealOutcome (V : Type*) where
  /-- Probability weight of this reveal history. -/
  prob : ℝ
  /-- Number of centroids revealed to be occupied along this history. -/
  occupiedOffset : ℕ
  /-- Remaining active vertex subset whose connected components each have size at most `b`. -/
  active : Finset V

/-- Conditional expected independent-set size `M(o) = k_o + μ(F[U_o])` given outcome `o`. -/
noncomputable def outcomeMean {V : Type*} (F : SimpleGraph V) (o : RevealOutcome V)
    (lam : ℝ) : ℝ :=
  (o.occupiedOffset : ℝ) + hardCoreMean (F.induce (o.active : Set V)) lam

/-- Definitional unfolding of `outcomeMean`. -/
lemma outcomeMean_def {V : Type*} (F : SimpleGraph V) (o : RevealOutcome V) (lam : ℝ) :
    outcomeMean F o lam =
      (o.occupiedOffset : ℝ) + hardCoreMean (F.induce (o.active : Set V)) lam := by rfl

/-- Conditional independent-set size variance `S(o) = σ²(F[U_o])` given outcome `o`. -/
noncomputable def outcomeVar {V : Type*} (F : SimpleGraph V) (o : RevealOutcome V)
    (lam : ℝ) : ℝ := hardCoreVar (F.induce (o.active : Set V)) lam

/-- Definitional unfolding of `outcomeVar`. -/
lemma outcomeVar_def {V : Type*} (F : SimpleGraph V) (o : RevealOutcome V) (lam : ℝ) :
    outcomeVar F o lam = hardCoreVar (F.induce (o.active : Set V)) lam := by rfl

/-- Conditional outcome variance is nonnegative for nonnegative fugacity. -/
lemma outcomeVar_nonneg {V : Type*} (F : SimpleGraph V) (o : RevealOutcome V)
    {lam : ℝ} (hlam : 0 ≤ lam) : 0 ≤ outcomeVar F o lam := by
  rw [outcomeVar_def]; exact hardCoreVar_nonneg _ hlam

/-- Centroid halving condition for vertex `v ∈ U`: every branch component after deleting `v`
from its connected component of `F[U]` has size at most half the component size. -/
def CentroidCond {V : Type*} (F : SimpleGraph V) (U : Finset V) (v : V) (hv : v ∈ U) : Prop :=
  ∀ C : (((F.induce (U : Set V)).induce
      (componentFinset ((F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩) : Set ↥U)).induce
      ({⟨⟨v, hv⟩,
        mem_componentFinset.mpr ConnectedComponent.connectedComponentMk_mem⟩}ᶜ :
          Set _)).ConnectedComponent,
    C.supp.ncard ≤ ((F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩).supp.ncard / 2

/-- Definitional unfolding of `CentroidCond`. -/
lemma centroidCond_def {V : Type*} (F : SimpleGraph V) (U : Finset V) (v : V) (hv : v ∈ U) :
    CentroidCond F U v hv =
      ∀ C : (((F.induce (U : Set V)).induce
          (componentFinset
            ((F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩) : Set ↥U)).induce
          ({⟨⟨v, hv⟩,
            mem_componentFinset.mpr ConnectedComponent.connectedComponentMk_mem⟩}ᶜ :
              Set _)).ConnectedComponent,
        C.supp.ncard ≤ ((F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩).supp.ncard / 2 := by
  rfl

/-- Binary decision tree representing the deterministic centroid reveal process on an active
vertex finset `U` of `F` with component threshold `b`. -/
inductive RevealTree {V : Type*} [Fintype V] (F : SimpleGraph V) (b : ℕ) :
    Finset V → Type _ where
  /-- Terminal leaf when all connected components of `F[U]` have size at most `b`. -/
  | leaf (U : Finset V) (hsmall : hasSmallComponents (F.induce (U : Set V)) b) :
      RevealTree F b U
  /-- Branching on a centroid `v ∈ U` of a component of size strictly greater than `b`. -/
  | node (U : Finset V) (v : V) (hv : v ∈ U)
      (hlarge : b < ((F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩).supp.ncard)
      (hcent : CentroidCond F U v hv)
      (left : RevealTree F b (revealAbsentSet U v))
      (right : RevealTree F b (revealOccupiedSet F U v)) :
      RevealTree F b U

private lemma exists_pivot_of_not_hasSmallComponents {V : Type*}
    {F : SimpleGraph V} (hF : F.IsAcyclic) {b : ℕ} {U : Finset V}
    (hnot : ¬ hasSmallComponents (F.induce (U : Set V)) b) :
    ∃ (v : V) (hv : v ∈ U),
      b < ((F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩).supp.ncard ∧
        CentroidCond F U v hv := by
  let G := F.induce (U : Set V)
  rw [hasSmallComponents_def] at hnot
  obtain ⟨c, hc⟩ : ∃ c : G.ConnectedComponent, b < c.supp.ncard := by
    by_contra hno; push Not at hno; exact hnot hno
  have hG_acyc : G.IsAcyclic := hF.comap (Embedding.induce (G := F) (U : Set V)).toHom
    (Embedding.induce (G := F) (U : Set V)).injective
  obtain ⟨v_c, hv_c⟩ := (acyclic_induce_component_isTree hG_acyc c).exists_centroid_branch_le_half
  let vU : ↥U := v_c.1
  have hvU_c : G.connectedComponentMk vU = c := mem_componentFinset.mp (Finset.mem_coe.mp v_c.2)
  refine ⟨vU.1, vU.2, by simpa [G, hvU_c] using hc, ?_⟩
  have haux : ∀ {c₁ c₂ : G.ConnectedComponent} (_ : c₁ = c₂)
      (v₁ : ↥(componentFinset c₁ : Set ↥U)) (v₂ : ↥(componentFinset c₂ : Set ↥U)), v₁.1 = v₂.1 →
      (∀ C : ((G.induce (componentFinset c₂ : Set ↥U)).induce ({v₂}ᶜ : Set _)).ConnectedComponent,
        C.supp.ncard ≤ c₂.supp.ncard / 2) →
      (∀ C : ((G.induce (componentFinset c₁ : Set ↥U)).induce ({v₁}ᶜ : Set _)).ConnectedComponent,
        C.supp.ncard ≤ c₁.supp.ncard / 2) := by rintro c₁ c₂ rfl ⟨x, hx⟩ ⟨y, hy⟩ rfl h; exact h
  rw [centroidCond_def]
  exact haux hvU_c
    ⟨⟨vU.1, vU.2⟩, mem_componentFinset.mpr ConnectedComponent.connectedComponentMk_mem⟩
    v_c rfl fun C ↦ by
      have hcard : Fintype.card ↥(componentFinset c : Set ↥U) = c.supp.ncard := by
        simpa only [Finset.coe_sort_coe, Fintype.card_coe] using card_componentFinset c
      simpa only [hcard] using hv_c C

/-- Deterministic construction of the centroid reveal tree on an active finset `U` of an acyclic
graph `F` with component threshold `b`. -/
noncomputable def buildRevealTree {V : Type*} [Fintype V] (F : SimpleGraph V) (hF : F.IsAcyclic)
    (b : ℕ) (U : Finset V) : RevealTree F b U := by
  classical
  exact if hsmall : hasSmallComponents (F.induce (U : Set V)) b then RevealTree.leaf U hsmall
  else
    let hpiv := exists_pivot_of_not_hasSmallComponents hF hsmall
    let hv : Classical.choose hpiv ∈ U := Classical.choose (Classical.choose_spec hpiv)
    let hpiv2 := Classical.choose_spec (Classical.choose_spec hpiv)
    RevealTree.node U (Classical.choose hpiv) hv hpiv2.1 hpiv2.2
      (buildRevealTree F hF b (revealAbsentSet U (Classical.choose hpiv)))
      (buildRevealTree F hF b (revealOccupiedSet F U (Classical.choose hpiv)))
termination_by U.card
decreasing_by
  · exact card_revealAbsentSet_lt hv
  · exact card_revealOccupiedSet_lt F hv

/-- Weighted list of terminal reveal outcomes generated by a `RevealTree` at fugacity `lam`. -/
noncomputable def RevealTree.outcomes {V : Type*} [Fintype V] {F : SimpleGraph V} {b : ℕ} :
    {U : Finset V} → RevealTree F b U → ℝ → List (RevealOutcome V)
  | U, .leaf _ _, _ => [{ prob := 1, occupiedOffset := 0, active := U }]
  | U, .node _ v hv _ _ left right, lam =>
      let q := hardCoreOccProb (F.induce (U : Set V)) lam ⟨v, hv⟩
      (left.outcomes lam).map (fun o ↦ { o with prob := (1 - q) * o.prob }) ++
        (right.outcomes lam).map (fun o ↦
          { o with prob := q * o.prob, occupiedOffset := o.occupiedOffset + 1 })

/-- Sequence of split component sizes along every root-to-leaf reveal history in `t`. -/
noncomputable def RevealTree.pathSizes {V : Type*} [Fintype V] {F : SimpleGraph V} {b : ℕ} :
    {U : Finset V} → RevealTree F b U → List (List ℕ)
  | _, .leaf _ _ => [[]]
  | U, .node _ v hv _ _ left right =>
      let m₀ := ((F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩).supp.ncard
      left.pathSizes.map (m₀ :: ·) ++ right.pathSizes.map (m₀ :: ·)

/-- Unfolding `RevealTree.outcomes` at a leaf node. -/
@[simp]
lemma RevealTree.outcomes_leaf {V : Type*} [Fintype V] {F : SimpleGraph V} {b : ℕ}
    (U : Finset V) (hsmall : hasSmallComponents (F.induce (U : Set V)) b) (lam : ℝ) :
    (RevealTree.leaf U hsmall).outcomes lam =
      [{ prob := 1, occupiedOffset := 0, active := U }] := by rfl

/-- Unfolding `RevealTree.outcomes` at an internal branch node. -/
@[simp]
lemma RevealTree.outcomes_node {V : Type*} [Fintype V] {F : SimpleGraph V} {b : ℕ}
    (U : Finset V) (v : V) (hv : v ∈ U)
    (hlarge : b < ((F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩).supp.ncard)
    (hcent : CentroidCond F U v hv) (left : RevealTree F b (revealAbsentSet U v))
    (right : RevealTree F b (revealOccupiedSet F U v)) (lam : ℝ) :
    (RevealTree.node U v hv hlarge hcent left right).outcomes lam =
      let q := hardCoreOccProb (F.induce (U : Set V)) lam ⟨v, hv⟩
      (left.outcomes lam).map (fun o ↦ { o with prob := (1 - q) * o.prob }) ++
        (right.outcomes lam).map (fun o ↦
          { o with prob := q * o.prob, occupiedOffset := o.occupiedOffset + 1 }) := by rfl

/-- Unfolding `RevealTree.pathSizes` at a leaf node. -/
@[simp]
lemma RevealTree.pathSizes_leaf {V : Type*} [Fintype V] {F : SimpleGraph V} {b : ℕ}
    (U : Finset V) (hsmall : hasSmallComponents (F.induce (U : Set V)) b) :
    (RevealTree.leaf U hsmall).pathSizes = [[]] := by rfl

/-- Unfolding `RevealTree.pathSizes` at an internal branch node. -/
@[simp]
lemma RevealTree.pathSizes_node {V : Type*} [Fintype V] {F : SimpleGraph V} {b : ℕ}
    (U : Finset V) (v : V) (hv : v ∈ U)
    (hlarge : b < ((F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩).supp.ncard)
    (hcent : CentroidCond F U v hv) (left : RevealTree F b (revealAbsentSet U v))
    (right : RevealTree F b (revealOccupiedSet F U v)) :
    (RevealTree.node U v hv hlarge hcent left right).pathSizes =
      let m₀ := ((F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩).supp.ncard
      left.pathSizes.map (m₀ :: ·) ++ right.pathSizes.map (m₀ :: ·) := by rfl

private lemma list_sum_map_mul_left {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun a ↦ c * f a).sum = c * (l.map f).sum := by
  induction l with | nil => simp | cons a l ih => simp [ih, mul_add]

private lemma list_sum_map_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun a ↦ f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with | nil => simp | cons a l ih => simp [ih]; ring

private lemma list_sum_map_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun a ↦ f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with | nil => simp | cons a l ih => simp [ih]; ring

private lemma list_sum_mul_sub_eq_zero {γ : Type*} (l : List γ) (w x : γ → ℝ) (mv : ℝ)
    (hw : (l.map w).sum = 1) (hm : (l.map fun a ↦ w a * x a).sum = mv) :
    (l.map fun a ↦ w a * (x a - mv)).sum = 0 := by
  rw [show (fun a ↦ w a * (x a - mv)) = fun a ↦ w a * x a - mv * w a by ext a; ring,
    list_sum_map_sub, list_sum_map_mul_left, hm, hw]; ring

private lemma outcomeMean_with {V : Type*} (F : SimpleGraph V) (o : RevealOutcome V)
    (p lam : ℝ) :
    outcomeMean F { prob := p, occupiedOffset := o.occupiedOffset, active := o.active } lam =
      outcomeMean F o lam := rfl

private lemma outcomeMean_succ {V : Type*} (F : SimpleGraph V) (o : RevealOutcome V)
    (p lam : ℝ) :
    outcomeMean F { prob := p, occupiedOffset := o.occupiedOffset + 1, active := o.active } lam =
      outcomeMean F o lam + 1 := by simp [outcomeMean_def, Nat.cast_add]; ring

private lemma outcomeVar_with {V : Type*} (F : SimpleGraph V) (o : RevealOutcome V)
    (p : ℝ) (k : ℕ) (lam : ℝ) :
    outcomeVar F { prob := p, occupiedOffset := k, active := o.active } lam =
      outcomeVar F o lam := rfl

/-- Every terminal reveal outcome has nonnegative probability weight when `0 ≤ lam`. -/
lemma prob_nonneg_of_mem_outcomes {V : Type*} [Fintype V] {F : SimpleGraph V} {b : ℕ}
    {U : Finset V} (t : RevealTree F b U) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ o ∈ t.outcomes lam, 0 ≤ o.prob := by
  induction t with
  | leaf U _ =>
    intro o ho; simp only [RevealTree.outcomes, List.mem_singleton] at ho; subst ho; norm_num
  | node U v hv _ _ left right ihl ihr =>
    intro o ho; simp only [RevealTree.outcomes, List.mem_append, List.mem_map] at ho
    rcases ho with ⟨o', ho', rfl⟩ | ⟨o', ho', rfl⟩
    · exact mul_nonneg (one_sub_hardCoreOccProb_nonneg _ _ hlam) (ihl o' ho')
    · exact mul_nonneg (hardCoreOccProb_nonneg _ _ hlam) (ihr o' ho')

/-- Terminal outcome weights of any `RevealTree` sum to `1`. -/
lemma sum_prob_outcomes_eq_one {V : Type*} [Fintype V] {F : SimpleGraph V} {b : ℕ}
    {U : Finset V} (t : RevealTree F b U) (lam : ℝ) :
    ((t.outcomes lam).map (·.prob)).sum = 1 := by
  induction t with
  | leaf U _ => simp [RevealTree.outcomes]
  | node U v hv _ _ left right ihl ihr =>
    simp only [RevealTree.outcomes, List.map_append, List.sum_append, List.map_map,
      Function.comp_def]
    rw [list_sum_map_mul_left, list_sum_map_mul_left, ihl, ihr]; ring

/-- Every terminal outcome of a `RevealTree` leaves an active set with components of size at most
`b`. -/
lemma hasSmallComponents_of_mem_outcomes {V : Type*} [Fintype V] {F : SimpleGraph V}
    {b : ℕ} {U : Finset V} (t : RevealTree F b U) (lam : ℝ) :
    ∀ o ∈ t.outcomes lam, hasSmallComponents (F.induce (o.active : Set V)) b := by
  induction t with
  | leaf U hsmall =>
    intro o ho; simp only [RevealTree.outcomes, List.mem_singleton] at ho; subst ho; exact hsmall
  | node U v hv _ _ left right ihl ihr =>
    intro o ho; simp only [RevealTree.outcomes, List.mem_append, List.mem_map] at ho
    rcases ho with ⟨o', ho', rfl⟩ | ⟨o', ho', rfl⟩
    · exact ihl o' ho'
    · exact ihr o' ho'

/-- The active vertex finset of every terminal outcome is a subset of the root active finset
`U`. -/
lemma active_subset_of_mem_outcomes {V : Type*} [Fintype V] {F : SimpleGraph V} {b : ℕ}
    {U : Finset V} (t : RevealTree F b U) (lam : ℝ) :
    ∀ o ∈ t.outcomes lam, o.active ⊆ U := by
  induction t with
  | leaf U _ => intro o ho; simp only [RevealTree.outcomes, List.mem_singleton] at ho; subst ho; rfl
  | node U v hv _ _ left right ihl ihr =>
    intro o ho; simp only [RevealTree.outcomes, List.mem_append, List.mem_map] at ho
    rcases ho with ⟨o', ho', rfl⟩ | ⟨o', ho', rfl⟩
    · exact (ihl o' ho').trans (revealAbsentSet_subset U v)
    · exact (ihr o' ho').trans (revealOccupiedSet_subset F U v)

private noncomputable def deleteVertexInduceIso {V : Type*} [Fintype V] (F : SimpleGraph V)
    (U : Finset V) (v : V) (hv : v ∈ U) :
    deleteVertex (F.induce (U : Set V)) ⟨v, hv⟩ ≃g F.induce (revealAbsentSet U v : Set V) :=
  { toFun := fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (mem_revealAbsentSet.mpr ⟨x.1.2, fun h ↦
      Set.mem_compl_singleton_iff.mp (mem_setToFinset.mp x.2) (Subtype.ext h)⟩)⟩,
    invFun := fun y ↦ let hy := mem_revealAbsentSet.mp (Finset.mem_coe.mp y.2)
      ⟨⟨y.1, hy.1⟩, mem_setToFinset.mpr fun h ↦ hy.2 (congrArg Subtype.val h)⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

private noncomputable def deleteClosedNhbdInduceIso {V : Type*} [Fintype V] (F : SimpleGraph V)
    (U : Finset V) (v : V) (hv : v ∈ U) :
    deleteClosedNhbd (F.induce (U : Set V)) ⟨v, hv⟩ ≃g
      F.induce (revealOccupiedSet F U v : Set V) :=
  { toFun := fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (mem_revealOccupiedSet.mpr (by
      have hx := mem_setToFinset.mp x.2
      rw [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet, not_or] at hx
      exact ⟨x.1.2, fun h ↦ hx.1 (Subtype.ext h), fun hadj ↦ hx.2 hadj⟩))⟩,
    invFun := fun y ↦ let hy := mem_revealOccupiedSet.mp (Finset.mem_coe.mp y.2)
      ⟨⟨y.1, hy.1⟩, mem_setToFinset.mpr (by
        rw [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet, not_or]
        exact ⟨fun h ↦ hy.2.1 (congrArg Subtype.val h), fun hadj ↦ hy.2.2 hadj⟩)⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

private lemma split_component_factorization {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c₀ : G.ConnectedComponent) (A : Finset V) (hA : A ⊆ componentFinset c₀)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    let B : Finset V := by
      classical exact (Finset.univ.erase c₀).biUnion (componentFinset (G := G))
    partitionFun (G.induce ((A ∪ B : Finset V) : Set V)) lam =
      partitionFun (G.induce (A : Set V)) lam * partitionFun (G.induce (B : Set V)) lam ∧
    hardCoreMean (G.induce ((A ∪ B : Finset V) : Set V)) lam =
      hardCoreMean (G.induce (A : Set V)) lam + hardCoreMean (G.induce (B : Set V)) lam ∧
    hardCoreVar (G.induce ((A ∪ B : Finset V) : Set V)) lam =
      hardCoreVar (G.induce (A : Set V)) lam + hardCoreVar (G.induce (B : Set V)) lam := by
  classical
  let B : Finset V := (Finset.univ.erase c₀).biUnion (componentFinset (G := G))
  let U : Bool → Finset V := Bool.rec A B
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_biUnion_right]
    exact fun c hc ↦ (pairwiseDisjoint_componentFinset G (Finset.mem_univ c₀) (Finset.mem_univ c)
      (Finset.mem_erase.mp hc).1.symm).mono_left hA
  have hdisj : ((Finset.univ : Finset Bool) : Set Bool).PairwiseDisjoint U := by
    rintro (_ | _) _ (_ | _) _ hne <;> simp_all [Function.onFun, U, hdisjAB.symm]
  have hnoadj : ∀ b₁ ∈ (Finset.univ : Finset Bool), ∀ b₂ ∈ (Finset.univ : Finset Bool),
      b₁ ≠ b₂ → ∀ u ∈ U b₁, ∀ w ∈ U b₂, ¬ G.Adj u w := by
    have hAB : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := fun x hx y hy ↦ by
      rcases Finset.mem_biUnion.mp hy with ⟨c, hc, hyc⟩
      exact noAdj_componentFinset G c₀ c (Finset.mem_erase.mp hc).1.symm (hA hx) hyc
    rintro (_ | _) _ (_ | _) _ hne u hu w hw
    · exact absurd rfl hne
    · exact hAB u hu w hw
    · exact fun h ↦ hAB w hw u hu h.symm
    · exact absurd rfl hne
  have hunion : ((Finset.univ : Finset Bool).biUnion U : Finset V) = A ∪ B := by
    ext x; simp [U, or_comm]
  have hp := partitionFun_biUnion_eq_prod G Finset.univ U hdisj hnoadj lam
  have hm := hardCoreMean_biUnion_eq_sum G Finset.univ U hdisj hnoadj hlam
  have hv := hardCoreVar_biUnion_eq_sum G Finset.univ U hdisj hnoadj hlam
  rw [hunion] at hp hm hv; simp only [Fintype.prod_bool, Fintype.sum_bool] at hp hm hv
  exact ⟨by rw [hp, mul_comm], by rw [hm, add_comm], by rw [hv, add_comm]⟩

/-- Single-step component isolation for `hardCoreOccProb`, `rootMeanDiff`, and `rootVarDiff`:
at any vertex `v`, the remaining connected components cancel out, leaving the tree quantities on
the component containing `v`. -/
lemma root_quantities_induce_component {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    let c₀ := G.connectedComponentMk v
    let T₀ := G.induce (componentFinset c₀ : Set V)
    let v₀ : ↥(componentFinset c₀ : Set V) :=
      ⟨v, Finset.mem_coe.mpr (mem_componentFinset.mpr ConnectedComponent.connectedComponentMk_mem)⟩
    hardCoreOccProb G lam v = hardCoreOccProb T₀ lam v₀ ∧
      rootMeanDiff G v lam = rootMeanDiff T₀ v₀ lam ∧
      rootVarDiff G v lam = rootVarDiff T₀ v₀ lam := by
  classical
  intro c₀ T₀ v₀
  let B : Finset V := (Finset.univ.erase c₀).biUnion (componentFinset (G := G))
  have hv_mem : v ∈ componentFinset c₀ :=
    mem_componentFinset.mpr ConnectedComponent.connectedComponentMk_mem
  have hS_eq : ∀ (S : Set V), (∀ x ∈ S, x ∈ componentFinset c₀) →
      ((setToFinset ((componentFinset c₀ : Set V) \ S) ∪ B : Finset V) : Set V) =
        (setToFinset Sᶜ : Set V) := fun S hS ↦ by
    rw [Finset.coe_inj]; ext x
    simp only [B, Finset.mem_union, mem_setToFinset, Set.mem_sdiff, Finset.mem_coe,
      Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_compl_iff]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro (⟨_, h⟩ | ⟨c, hc, hxc⟩)
      · exact h
      · exact fun hxS ↦
          hc ((mem_componentFinset.mp (hS x hxS)).symm.trans (mem_componentFinset.mp hxc)).symm
    · by_cases hxc : G.connectedComponentMk x = c₀
      · exact Or.inl ⟨mem_componentFinset.mpr hxc, hx⟩
      · exact Or.inr ⟨G.connectedComponentMk x, hxc, mem_componentFinset.mpr rfl⟩
  let A₁ := setToFinset ((componentFinset c₀ : Set V) \ (∅ : Set V))
  let A₂ := revealAbsentSet (componentFinset c₀) v
  let A₃ := revealOccupiedSet G (componentFinset c₀) v
  have hU₁ : ((A₁ ∪ B : Finset V) : Set V) = ((Finset.univ : Finset V) : Set V) := by
    rw [hS_eq ∅ (fun _ h ↦ h.elim), Finset.coe_inj]; ext x; simp
  have hU₂ : ((A₂ ∪ B : Finset V) : Set V) = (setToFinset ({v}ᶜ : Set V) : Set V) :=
    hS_eq {v} fun _ hx ↦ (Set.mem_singleton_iff.mp hx) ▸ hv_mem
  have hU₃ : ((A₃ ∪ B : Finset V) : Set V) = (setToFinset (G.closedNeighborSet v)ᶜ : Set V) :=
    hS_eq (G.closedNeighborSet v) fun x hx ↦ mem_componentFinset.mpr (by
      rcases (G.mem_closedNeighborSet v x).mp hx with rfl | hadj
      · exact ConnectedComponent.connectedComponentMk_mem
      · exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm)
  have hf₁ := split_component_factorization G c₀ A₁
    (fun _ hx ↦ Finset.mem_coe.mp (mem_setToFinset.mp hx).1) hlam
  have hf₂ := split_component_factorization G c₀ A₂ (revealAbsentSet_subset _ _) hlam
  have hf₃ := split_component_factorization G c₀ A₃ (revealOccupiedSet_subset _ _ _) hlam
  have hT₀_iso := induceFinsetEqIso G (show (A₁ : Set V) = (componentFinset c₀ : Set V) by
    ext x; simp [A₁])
  dsimp only [A₁, A₂, A₃] at hf₁ hf₂ hf₃
  have hZB := (partitionFun_pos (G.induce (B : Set V)) hlam).ne'; dsimp only [B] at hZB
  let iso₁ := induceFinsetEqIso G hU₁.symm; let iso₂ := induceFinsetEqIso G hU₂.symm
  let iso₃ := induceFinsetEqIso G hU₃.symm
  let dv := deleteVertexInduceIso G (componentFinset c₀) v hv_mem
  let dn := deleteClosedNhbdInduceIso G (componentFinset c₀) v hv_mem
  refine ⟨?_, ?_, ?_⟩
  · rw [hardCoreOccProb_eq_div, hardCoreOccProb_eq_div, partitionFun_iso iso₃ lam,
      partitionFun_iso dn lam, hf₃.1, ← partitionFun_iso (induceUnivIso G) lam,
      partitionFun_iso iso₁ lam, hf₁.1, partitionFun_iso hT₀_iso lam]; field_simp [hZB]; rfl
  · rw [rootMeanDiff_def, rootMeanDiff_def, hardCoreMean_iso iso₃ hlam, hardCoreMean_iso dn hlam,
      hf₃.2.1, hardCoreMean_iso iso₂ hlam, hardCoreMean_iso dv hlam, hf₂.2.1]; ring
  · rw [rootVarDiff_def, rootVarDiff_def, hardCoreVar_iso iso₃ hlam, hardCoreVar_iso dn hlam,
      hf₃.2.2, hardCoreVar_iso iso₂ hlam, hardCoreVar_iso dv hlam, hf₂.2.2]; ring

/-- Single-step root conditioning updates for the mean, variance, `rootMeanDiff`, and
`rootVarDiff` on an induced active finset `U`. -/
lemma step_moments_induce {V : Type*} [Fintype V] (F : SimpleGraph V) (U : Finset V)
    (v : V) (hv : v ∈ U) {lam : ℝ} (hlam : 0 ≤ lam) :
    let G := F.induce (U : Set V); let vU : ↥U := ⟨v, hv⟩; let q := hardCoreOccProb G lam vU
    let μ₀ := hardCoreMean (F.induce (revealAbsentSet U v : Set V)) lam
    let μ₁ := hardCoreMean (F.induce (revealOccupiedSet F U v : Set V)) lam
    let σ₀ := hardCoreVar (F.induce (revealAbsentSet U v : Set V)) lam
    let σ₁ := hardCoreVar (F.induce (revealOccupiedSet F U v : Set V)) lam
    rootMeanDiff G vU lam = 1 + μ₁ - μ₀ ∧ rootVarDiff G vU lam = σ₁ - σ₀ ∧
      hardCoreMean G lam = μ₀ + q * rootMeanDiff G vU lam ∧
      hardCoreVar G lam = (1 - q) * σ₀ + q * σ₁ + q * (1 - q) * rootMeanDiff G vU lam ^ 2 := by
  intro G vU q μ₀ μ₁ σ₀ σ₁
  have hm0 := hardCoreMean_iso (deleteVertexInduceIso F U v hv) hlam
  have hm1 := hardCoreMean_iso (deleteClosedNhbdInduceIso F U v hv) hlam
  have hv0 := hardCoreVar_iso (deleteVertexInduceIso F U v hv) hlam
  have hv1 := hardCoreVar_iso (deleteClosedNhbdInduceIso F U v hv) hlam
  have hδ : rootMeanDiff G vU lam = 1 + μ₁ - μ₀ := by rw [rootMeanDiff_def, hm0, hm1]
  have hm := hardCoreMean_eq_deleteVertex_add G vU hlam
  have hs := hardCoreVar_eq_deleteVertex_add G vU hlam
  rw [hm0, hm1] at hm; rw [hv0, hv1, hm0, hm1] at hs
  exact ⟨hδ, by rw [rootVarDiff_def, hv0, hv1], by rw [hδ]; exact hm,
    by dsimp only [q]; rw [hδ]; linarith⟩

private lemma hardCoreSizeLaw_eq_deleteVertex_add {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreSizeLaw G lam =
      ENNReal.ofReal (1 - hardCoreOccProb G lam v) • hardCoreSizeLaw (deleteVertex G v) lam +
        ENNReal.ofReal (hardCoreOccProb G lam v) •
          (hardCoreSizeLaw (deleteClosedNhbd G v) lam).map (· + 1) := by
  let q := hardCoreOccProb G lam v; let μ₀ := hardCoreSizeLaw (deleteVertex G v) lam
  let μ₁ := hardCoreSizeLaw (deleteClosedNhbd G v) lam
  let ν : Measure ℝ := ENNReal.ofReal (1 - q) • μ₀ + ENNReal.ofReal q • μ₁.map (· + 1)
  have hq0 := hardCoreOccProb_nonneg G v hlam; have hq1 := one_sub_hardCoreOccProb_nonneg G v hlam
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    dsimp only [ν, q]; simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add hq1 hq0, sub_add_cancel, ENNReal.ofReal_one]⟩
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hcf_int : ∀ (m : Measure ℝ) [IsFiniteMeasure m],
      Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * x * Complex.I)) m := fun m _ ↦
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
  have hcf_smul : ∀ (c : ℝ) (hc : 0 ≤ c) (m : Measure ℝ),
      charFun (ENNReal.ofReal c • m) t = (c : ℂ) * charFun m t := fun c hc m ↦ by
    simp only [charFun_apply_real, integral_smul_measure,
      ENNReal.toReal_ofReal hc, Complex.real_smul]
  have hcf_map : charFun (μ₁.map (· + 1)) t = Complex.exp ((t : ℂ) * Complex.I) * charFun μ₁ t := by
    simp only [charFun_apply_real]
    rw [integral_map (measurable_add_const 1).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop)), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    push_cast; rw [← Complex.exp_add]; congr 1; ring
  have : IsFiniteMeasure (ENNReal.ofReal (1 - q) • μ₀) := ⟨by simp [smul_apply, measure_univ]⟩
  have : IsFiniteMeasure (ENNReal.ofReal q • μ₁.map (· + 1)) :=
    ⟨by simp [smul_apply, measure_univ]⟩
  have hadd : charFun ν t = charFun (ENNReal.ofReal (1 - q) • μ₀) t +
      charFun (ENNReal.ofReal q • μ₁.map (· + 1)) t := by
    simp only [ν, charFun_apply_real]; exact integral_add_measure (hcf_int _) (hcf_int _)
  rw [hadd, hcf_smul (1 - q) hq1 μ₀, hcf_smul q hq0 (μ₁.map (· + 1)), hcf_map]
  dsimp only [μ₀, μ₁, q]
  rw [charFun_hardCoreSizeLaw_eq_aeval G hlam t, independencePolynomial_eq_deleteVertex_add G v,
    map_add, map_mul, Polynomial.aeval_X,
    charFun_hardCoreSizeLaw_eq_aeval (deleteVertex G v) hlam t,
    charFun_hardCoreSizeLaw_eq_aeval (deleteClosedNhbd G v) hlam t,
    one_sub_hardCoreOccProb_eq_div G v hlam, hardCoreOccProb_eq_div]
  have hZG : ((partitionFun G lam : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (partitionFun_pos G hlam).ne'
  have hZ0 : ((partitionFun (deleteVertex G v) lam : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (partitionFun_pos (deleteVertex G v) hlam).ne'
  have hZ1 : ((partitionFun (deleteClosedNhbd G v) lam : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (partitionFun_pos (deleteClosedNhbd G v) hlam).ne'
  push_cast; field_simp [hZG, hZ0, hZ1]

private lemma list_sum_measure_add {α : Type*} [MeasurableSpace α] (l₁ l₂ : List (Measure α)) :
    (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
  induction l₁ with | nil => simp | cons a l₁ ih => simp [ih, add_assoc]

private lemma list_sum_measure_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (l : List (Measure α)) :
    (l.map (Measure.map f)).sum = l.sum.map f := by
  induction l with | nil => simp | cons a l ih => simp [ih, Measure.map_add _ _ hf]

private lemma list_sum_measure_smul (c : ℝ≥0∞) {α : Type*} [MeasurableSpace α]
    (l : List (Measure α)) : (l.map (c • ·)).sum = c • l.sum := by
  induction l with | nil => simp | cons a l ih => simp [ih, smul_add]

private lemma hardCoreSizeLaw_induce_eq_sum_revealOutcomes {V : Type*} [Fintype V]
    (F : SimpleGraph V) (b : ℕ) {U : Finset V} (t : RevealTree F b U) {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreSizeLaw (F.induce (U : Set V)) lam =
      ((t.outcomes lam).map fun o ↦ ENNReal.ofReal o.prob •
        (hardCoreSizeLaw (F.induce (o.active : Set V)) lam).map
          (· + (o.occupiedOffset : ℝ))).sum := by
  induction t with
  | leaf U _ =>
    simp only [RevealTree.outcomes, List.map_singleton, List.sum_singleton, ENNReal.ofReal_one,
      one_smul, Nat.cast_zero, add_zero, Measure.map_id']
  | node U v hv _ _ left right ihl ihr =>
    let q := hardCoreOccProb (F.induce (U : Set V)) lam ⟨v, hv⟩
    have hq0 := hardCoreOccProb_nonneg (F.induce (U : Set V)) ⟨v, hv⟩ hlam
    have hq1 := one_sub_hardCoreOccProb_nonneg (F.induce (U : Set V)) ⟨v, hv⟩ hlam
    have hstep := hardCoreSizeLaw_eq_deleteVertex_add (F.induce (U : Set V)) ⟨v, hv⟩ hlam
    rw [hardCoreSizeLaw_iso (deleteVertexInduceIso F U v hv) hlam,
      hardCoreSizeLaw_iso (deleteClosedNhbdInduceIso F U v hv) hlam, ihl, ihr] at hstep
    rw [hstep]
    simp only [RevealTree.outcomes, List.map_append, list_sum_measure_add, List.map_map,
      Function.comp_def]
    congr 1
    · rw [← list_sum_measure_smul (ENNReal.ofReal (1 - q)), List.map_map]
      congr 2; ext o; simp only [Function.comp_def]; rw [smul_smul, ENNReal.ofReal_mul hq1]
    · rw [← list_sum_measure_map (measurable_add_const 1),
        ← list_sum_measure_smul (ENNReal.ofReal q), List.map_map, List.map_map]
      congr 2; ext o; simp only [Function.comp_def]
      rw [Measure.map_smul _ (measurable_add_const 1).aemeasurable, smul_smul,
        ENNReal.ofReal_mul hq0, Measure.map_map (measurable_add_const 1) (measurable_add_const _)]
      congr 2; ext x; simp [Nat.cast_add]

/-- Exact conditional mixture decomposition of `hardCoreSizeLaw F lam` across all terminal
outcomes of a centroid reveal tree `t : RevealTree F b Finset.univ`. -/
theorem hardCoreSizeLaw_eq_sum_revealOutcomes {V : Type*} [Fintype V] (F : SimpleGraph V) (b : ℕ)
    (t : RevealTree F b Finset.univ) {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreSizeLaw F lam =
      ((t.outcomes lam).map fun o ↦ ENNReal.ofReal o.prob •
        (hardCoreSizeLaw (F.induce (o.active : Set V)) lam).map
          (· + (o.occupiedOffset : ℝ))).sum := by
  rw [← hardCoreSizeLaw_iso (induceUnivIso F) hlam]
  exact hardCoreSizeLaw_induce_eq_sum_revealOutcomes F b t hlam

private lemma hardCoreMean_induce_eq_sum_revealOutcomes {V : Type*} [Fintype V]
    (F : SimpleGraph V) (b : ℕ) {U : Finset V} (t : RevealTree F b U) {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreMean (F.induce (U : Set V)) lam =
      ((t.outcomes lam).map fun o ↦ o.prob * outcomeMean F o lam).sum := by
  induction t with
  | leaf U _ => simp [RevealTree.outcomes, outcomeMean_def]
  | node U v hv _ _ left right ihl ihr =>
    let q := hardCoreOccProb (F.induce (U : Set V)) lam ⟨v, hv⟩
    have hm := hardCoreMean_eq_deleteVertex_add (F.induce (U : Set V)) ⟨v, hv⟩ hlam
    rw [hardCoreMean_iso (deleteVertexInduceIso F U v hv) hlam,
      hardCoreMean_iso (deleteClosedNhbdInduceIso F U v hv) hlam] at hm
    simp only [RevealTree.outcomes, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, outcomeMean_with, outcomeMean_succ]
    rw [show (fun o : RevealOutcome V ↦ (1 - q) * o.prob * outcomeMean F o lam) =
          fun o ↦ (1 - q) * (o.prob * outcomeMean F o lam) by ext o; ring,
      show (fun o : RevealOutcome V ↦ q * o.prob * (outcomeMean F o lam + 1)) =
          fun o ↦ q * (o.prob * outcomeMean F o lam + o.prob) by ext o; ring,
      list_sum_map_mul_left, list_sum_map_mul_left, list_sum_map_add,
      sum_prob_outcomes_eq_one right lam, ← ihl, ← ihr, hm]; ring

/-- Conditional expectation identity $\mu = \mathbb{E}[M]$ across terminal outcomes of `t`. -/
theorem hardCoreMean_eq_sum_revealOutcomes {V : Type*} [Fintype V] (F : SimpleGraph V) (b : ℕ)
    (t : RevealTree F b Finset.univ) {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreMean F lam = ((t.outcomes lam).map fun o ↦ o.prob * outcomeMean F o lam).sum := by
  rw [← hardCoreMean_iso (induceUnivIso F) hlam]
  exact hardCoreMean_induce_eq_sum_revealOutcomes F b t hlam

private lemma list_sum_centered_sq_shift {α : Type*} (l : List α) (w x : α → ℝ) (c : ℝ) :
    (l.map fun a ↦ w a * (x a + c) ^ 2).sum =
      (l.map fun a ↦ w a * x a ^ 2).sum + 2 * c * (l.map fun a ↦ w a * x a).sum +
        c ^ 2 * (l.map w).sum := by
  induction l with | nil => simp | cons a l ih => simp [ih]; ring

/-- Variance decomposition across a binary mixture of weighted lists. -/
lemma split_centered_sq_sum {α β : Type*} (l₀ : List α) (l₁ : List β)
    (w₀ : α → ℝ) (w₁ : β → ℝ) (x₀ : α → ℝ) (x₁ : β → ℝ) (q m₀ m₁ m s₀ s₁ d : ℝ)
    (hw₀ : (l₀.map w₀).sum = 1) (hw₁ : (l₁.map w₁).sum = 1)
    (hm₀ : (l₀.map fun a ↦ w₀ a * x₀ a).sum = m₀)
    (hm₁ : (l₁.map fun b ↦ w₁ b * x₁ b).sum = m₁)
    (hshift₀ : m₀ + s₀ - m = -q * d) (hshift₁ : m₁ + s₁ - m = (1 - q) * d) :
    (l₀.map fun a ↦ (1 - q) * w₀ a * (x₀ a + s₀ - m) ^ 2).sum +
        (l₁.map fun b ↦ q * w₁ b * (x₁ b + s₁ - m) ^ 2).sum =
      (1 - q) * (l₀.map fun a ↦ w₀ a * (x₀ a - m₀) ^ 2).sum +
        q * (l₁.map fun b ↦ w₁ b * (x₁ b - m₁) ^ 2).sum + q * (1 - q) * d ^ 2 := by
  have h₀ : (l₀.map fun a ↦ (1 - q) * w₀ a * (x₀ a + s₀ - m) ^ 2).sum =
      (1 - q) * ((l₀.map fun a ↦ w₀ a * (x₀ a - m₀) ^ 2).sum + (-q * d) ^ 2) := by
    rw [show (fun a ↦ (1 - q) * w₀ a * (x₀ a + s₀ - m) ^ 2) =
          fun a ↦ (1 - q) * (w₀ a * ((x₀ a - m₀) + (-q * d)) ^ 2) by
        ext a; rw [← hshift₀]; ring_nf,
      list_sum_map_mul_left, list_sum_centered_sq_shift,
      list_sum_mul_sub_eq_zero l₀ w₀ x₀ m₀ hw₀ hm₀, hw₀]; ring
  have h₁ : (l₁.map fun b ↦ q * w₁ b * (x₁ b + s₁ - m) ^ 2).sum =
      q * ((l₁.map fun b ↦ w₁ b * (x₁ b - m₁) ^ 2).sum + ((1 - q) * d) ^ 2) := by
    rw [show (fun b ↦ q * w₁ b * (x₁ b + s₁ - m) ^ 2) =
          fun b ↦ q * (w₁ b * ((x₁ b - m₁) + (1 - q) * d) ^ 2) by
        ext b; rw [← hshift₁]; ring_nf,
      list_sum_map_mul_left, list_sum_centered_sq_shift,
      list_sum_mul_sub_eq_zero l₁ w₁ x₁ m₁ hw₁ hm₁, hw₁]; ring
  rw [h₀, h₁]; ring

/-- Conditional mean squared deviation $\mathbb{E}[(M - \mu)^2]$ for a reveal tree `t`. -/
noncomputable def meanSqDev {V : Type*} [Fintype V] {F : SimpleGraph V} {b : ℕ}
    {U : Finset V} (t : RevealTree F b U) (lam : ℝ) : ℝ :=
  ((t.outcomes lam).map fun o ↦
    o.prob * (outcomeMean F o lam - hardCoreMean (F.induce (U : Set V)) lam) ^ 2).sum

/-- Definitional unfolding of `meanSqDev`. -/
lemma meanSqDev_def {V : Type*} [Fintype V] {F : SimpleGraph V} {b : ℕ}
    {U : Finset V} (t : RevealTree F b U) (lam : ℝ) :
    meanSqDev t lam = ((t.outcomes lam).map fun o ↦
      o.prob * (outcomeMean F o lam - hardCoreMean (F.induce (U : Set V)) lam) ^ 2).sum := by rfl

/-- Single-step recursive update of `meanSqDev` at a node of `RevealTree`. -/
lemma meanSqDev_node {V : Type*} [Fintype V] (F : SimpleGraph V) (b : ℕ)
    (U : Finset V) (v : V) (hv : v ∈ U)
    (hlarge : b < ((F.induce (U : Set V)).connectedComponentMk ⟨v, hv⟩).supp.ncard)
    (hcent : CentroidCond F U v hv) (left : RevealTree F b (revealAbsentSet U v))
    (right : RevealTree F b (revealOccupiedSet F U v)) {lam : ℝ} (hlam : 0 ≤ lam) :
    let q := hardCoreOccProb (F.induce (U : Set V)) lam ⟨v, hv⟩
    let δ := rootMeanDiff (F.induce (U : Set V)) ⟨v, hv⟩ lam
    meanSqDev (RevealTree.node U v hv hlarge hcent left right) lam =
      (1 - q) * meanSqDev left lam + q * meanSqDev right lam + q * (1 - q) * δ ^ 2 := by
  let q := hardCoreOccProb (F.induce (U : Set V)) lam ⟨v, hv⟩
  let μ := hardCoreMean (F.induce (U : Set V)) lam
  let μ₀ := hardCoreMean (F.induce (revealAbsentSet U v : Set V)) lam
  let μ₁ := hardCoreMean (F.induce (revealOccupiedSet F U v : Set V)) lam
  let δ := rootMeanDiff (F.induce (U : Set V)) ⟨v, hv⟩ lam
  obtain ⟨hδ, _, hμ_eq, _⟩ := step_moments_induce F U v hv hlam
  simp only [meanSqDev, RevealTree.outcomes, List.map_append, List.sum_append, List.map_map,
    Function.comp_def, outcomeMean_with, outcomeMean_succ]
  simpa only [add_zero] using split_centered_sq_sum (left.outcomes lam) (right.outcomes lam)
    (·.prob) (·.prob) (fun o ↦ outcomeMean F o lam) (fun o ↦ outcomeMean F o lam)
    q μ₀ μ₁ μ 0 1 δ (sum_prob_outcomes_eq_one left lam) (sum_prob_outcomes_eq_one right lam)
    (hardCoreMean_induce_eq_sum_revealOutcomes F b left hlam).symm
    (hardCoreMean_induce_eq_sum_revealOutcomes F b right hlam).symm
    (by dsimp only [μ, μ₀, q, δ] at hμ_eq ⊢; rw [hμ_eq]; ring)
    (by dsimp only [μ, μ₀, μ₁, q, δ] at hμ_eq hδ ⊢; rw [hμ_eq, hδ]; ring)

private lemma hardCoreVar_induce_eq_expected_terminal_add_meanVar {V : Type*} [Fintype V]
    (F : SimpleGraph V) (b : ℕ) {U : Finset V} (t : RevealTree F b U) {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreVar (F.induce (U : Set V)) lam =
      ((t.outcomes lam).map fun o ↦ o.prob * outcomeVar F o lam).sum + meanSqDev t lam := by
  induction t with
  | leaf U _ => simp [meanSqDev, RevealTree.outcomes, outcomeVar_def, outcomeMean_def]
  | node U v hv hlarge hcent left right ihl ihr =>
    let q := hardCoreOccProb (F.induce (U : Set V)) lam ⟨v, hv⟩
    obtain ⟨_, _, _, hv_eq⟩ := step_moments_induce F U v hv hlam
    rw [meanSqDev_node F b U v hv hlarge hcent left right hlam]
    simp only [RevealTree.outcomes, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, outcomeVar_with]
    rw [show (fun o : RevealOutcome V ↦ (1 - q) * o.prob * outcomeVar F o lam) =
          fun o ↦ (1 - q) * (o.prob * outcomeVar F o lam) by ext o; ring,
      show (fun o : RevealOutcome V ↦ q * o.prob * outcomeVar F o lam) =
          fun o ↦ q * (o.prob * outcomeVar F o lam) by ext o; ring,
      list_sum_map_mul_left, list_sum_map_mul_left, hv_eq, ihl, ihr]; ring

/-- Total-variance decomposition $\sigma^2 = \mathbb{E}[S] + \mathrm{Var}(M)$ across terminal
outcomes of a centroid reveal tree `t : RevealTree F b Finset.univ`. -/
theorem hardCoreVar_eq_expected_terminal_add_meanVar {V : Type*} [Fintype V] (F : SimpleGraph V)
    (b : ℕ) (t : RevealTree F b Finset.univ) {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreVar F lam =
      ((t.outcomes lam).map fun o ↦ o.prob * outcomeVar F o lam).sum +
        ((t.outcomes lam).map fun o ↦
          o.prob * (outcomeMean F o lam - hardCoreMean F lam) ^ 2).sum := by
  rw [← hardCoreVar_iso (induceUnivIso F) hlam, ← hardCoreMean_iso (induceUnivIso F) hlam]
  exact hardCoreVar_induce_eq_expected_terminal_add_meanVar F b t hlam

end RevealProcess

end Papers.arxiv_2609_20961
