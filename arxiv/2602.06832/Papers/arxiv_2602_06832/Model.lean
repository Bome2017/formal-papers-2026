module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Fraiman, Michael Nisenzon, "Exact
   recovery for seeded graph matching", arXiv:2602.06832, https://arxiv.org/abs/2602.06832.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Optimization.BipartiteAssignment
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Sym.Card
import Mathlib.Topology.Instances.Matrix
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Seeded Correlated Stochastic Block Model, Equivariance, and Matching Algorithms

Formalization of the Seeded Correlated Stochastic Block Model (`SCSBM`), equivariance framework,
and the four seeded graph matching algorithms from Nicolas Fraiman and Michael Nisenzon,
*Exact recovery for seeded graph matching* (`arXiv:2602.06832`):

1. **Combinatorial setup**: unordered non-diagonal vertex pairs `EdgeIndex V`, unit-interval
   clamping `clampUnit`, balanced community labelings `IsBalancedCommunities`, balanced seed sets
   `IsBalancedSeeds`, unrevealed vertex sets `unrevealedSet`, seed images `revealedTarget`, and
   unrevealed target sets `unrevealedTarget`.
2. **Generative probability model**: edge connection probabilities `edgeProb`, finite product
   configuration space `SCBMOmega V` of independent triples `(G_e, X_e, Y_e)`, product measure
   `scbmBaseMeasure` / `scbmModelMeasure`, parent graph `parentGraph`, subsampled graphs `graphA`
   and `graphBPrime`, anonymized observed graph `graphB`, observed joint law `scbmObservedLaw`,
   disjoint-block mutual independence (`iIndepFun_disjointBlocks_scbmBaseMeasure`), and exact
   single-edge marginal formulas.
3. **Seed overlap scores and equivariance**: `seedNeighborsA`, `seedNeighborsB`, `overlapScore`,
   seed-fixing and seed-extending predicates `FixesSeeds` and `ExtendsSeeds`, and permutation/label
   equivariance (`IsPermEquivariant`, `IsLabelEquivariant`, `IsEquivariant`).
4. **Seeded graph matching algorithms**:
   - Hungarian neighborhood-overlap matching (`IsHungarianOutput`, `hungarianEstimator`, dual
     potentials `exists_dualPotentials_isHungarianOutput`, and permutation/label equivariance);
   - Greedy neighborhood-overlap matching (`IsGreedyOrder`, `greedyMatchPairs`,
     `greedyMatchingOfOrder`, `greedyEstimator`, and the cycle-step score inequality
     `overlapScore_le_of_greedyMatchPairs_first`);
   - Bistochastic `ℓ₁` LP relaxation + Hungarian projection (`IsSeedFixedDoublyStochastic`,
     `lpMatchingObj`, `IsLPMatchingMinimizer`, `IsLPMatchingOutput`, compactness attainment
     `exists_isLPMatchingMinimizer`, and `lpMatchingEstimator`);
   - Frank–Wolfe `ℓ₁` relaxation (`fwResidualRU`, `fwResidualUR`, `fwResidualUU`, `fwGradient`,
     `fwStep`, `fwIterate`, `fwEstimator`, and doubly stochastic iterate invariance).
5. **Admissible asymptotic sequences and non-vacuity**: `IsAdmissibleSCBMSeq` for sequences with
   `|U_n| / n^{1 - α} → 1`, explicit canonical witness construction `exists_admissibleSCBMSeq`,
   and finite `Fin 4` non-vacuity checks across all four algorithms.

## Main declarations

- `EdgeIndex`, `clampUnit`, `IsBalancedCommunities`, `IsBalancedSeeds`, `unrevealedSet`,
  `revealedTarget`, `unrevealedTarget`, `StabilizesSeeds`.
- `edgeProb`, `SCBMOmega`, `scbmBaseMeasure`, `scbmModelMeasure`, `scbmObservedLaw`,
  `parentGraph`, `graphA`, `graphBPrime`, `graphB`, `iIndepFun_disjointBlocks_scbmBaseMeasure`.
- `seedNeighborsA`, `seedNeighborsB`, `overlapScore`, `MatchingEstimator`, `FixesSeeds`,
  `ExtendsSeeds`, `IsPermEquivariant`, `IsLabelEquivariant`, `IsEquivariant`.
- `IsHungarianOutput`, `hungarianEstimator`, `IsGreedyOrder`, `greedyMatchPairs`,
  `greedyMatchingOfOrder`, `greedyEstimator`, `overlapScore_le_of_greedyMatchPairs_first`.
- `IsSeedFixedDoublyStochastic`, `lpMatchingObj`, `IsLPMatchingMinimizer`,
  `IsLPMatchingOutput`, `exists_isLPMatchingMinimizer`, `lpMatchingEstimator`.
- `fwIterate`, `fwEstimator`, `isDoublyStochasticBlock_fwIterate`, `IsAdmissibleSCBMSeq`,
  `exists_admissibleSCBMSeq`.

## Source correspondence

- `graph_matching.tex`, Section 2 (`def:plSBM`, Exact Graph Matching, Equivariance):
  `IsBalancedCommunities`, `IsBalancedSeeds`, `edgeProb`, `scbmBaseMeasure`,
  `scbmModelMeasure`, `scbmObservedLaw`, `parentGraph`, `graphA`, `graphBPrime`, `graphB`,
  `IsPermEquivariant`, `IsLabelEquivariant`, `IsEquivariant`.
- `graph_matching.tex`, Section 3 (`alg:seeded_matching`, `alg:greedy_matching`,
  `alg:lp_matching`, `alg:fw_linear_matching`):
  `hungarianEstimator`, `greedyEstimator`, `lpMatchingEstimator`, `fwEstimator`.
- `graph_matching.tex`, Section 4 (`th:greedy_SBM` cycle step):
  `overlapScore_le_of_greedyMatchPairs_first`.

## Formalization Notes

See `README.md#formalization-notes` for compiled discrepancies regarding seed-set
stabilization and transposition labeling.
-/

@[expose] public section

namespace Papers.arxiv_2602_06832

open MeasureTheory ProbabilityTheory unitInterval Filter
open scoped ENNReal NNReal

/-! ### 1. Edge indices, unit clamping, communities, and seed partitions -/

section SetupAndPartitions

/-- Unordered pair of distinct vertices `{u, v}` (`u ≠ v`), indexing undirected edge slots. -/
abbrev EdgeIndex (V : Type*) : Type _ := {e : Sym2 V // ¬ e.IsDiag}

/-- Construct an `EdgeIndex V` from distinct vertices `u ≠ v`. -/
def mkEdgeIndex {V : Type*} {u v : V} (h : u ≠ v) : EdgeIndex V :=
  ⟨s(u, v), by simpa using h⟩

@[simp, grind =]
lemma mkEdgeIndex_val {V : Type*} {u v : V} (h : u ≠ v) :
    (mkEdgeIndex h).1 = s(u, v) := rfl

lemma mkEdgeIndex_comm {V : Type*} {u v : V} (h : u ≠ v) :
    mkEdgeIndex h = mkEdgeIndex h.symm :=
  Subtype.ext (Sym2.eq_swap)

lemma mkEdgeIndex_eq_iff {V : Type*} {u₁ v₁ u₂ v₂ : V} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) :
    mkEdgeIndex h₁ = mkEdgeIndex h₂ ↔
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  simp only [mkEdgeIndex, Subtype.ext_iff, Sym2.eq_iff]

lemma card_edgeIndex {V : Type*} [Fintype V] [DecidableEq V] :
    Fintype.card (EdgeIndex V) = (Fintype.card V).choose 2 :=
  Sym2.card_subtype_not_diag

/-- Equivalence on `EdgeIndex V` induced by a vertex permutation `π : Equiv.Perm V`. -/
def equivEdgeIndex {V : Type*} (π : Equiv.Perm V) : EdgeIndex V ≃ EdgeIndex V where
  toFun e := ⟨e.1.map π, fun hd ↦ e.2 ((Sym2.isDiag_map π.injective).mp hd)⟩
  invFun e := ⟨e.1.map π.symm, fun hd ↦ e.2 ((Sym2.isDiag_map π.symm.injective).mp hd)⟩
  left_inv e := Subtype.ext (by simp [Sym2.map_map])
  right_inv e := Subtype.ext (by simp [Sym2.map_map])

@[simp, grind =]
lemma equivEdgeIndex_mkEdgeIndex {V : Type*} (π : Equiv.Perm V) {u v : V} (h : u ≠ v) :
    equivEdgeIndex π (mkEdgeIndex h) = mkEdgeIndex (π.injective.ne h) :=
  Subtype.ext rfl

@[simp, grind =]
lemma equivEdgeIndex_symm_mkEdgeIndex {V : Type*} (π : Equiv.Perm V) {u v : V} (h : u ≠ v) :
    (equivEdgeIndex π).symm (mkEdgeIndex h) = mkEdgeIndex (π.symm.injective.ne h) :=
  Subtype.ext rfl

/-- Projection of `ℝ` onto `unitInterval` `[0, 1]`. -/
noncomputable def clampUnit (x : ℝ) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one x

lemma clampUnit_def (x : ℝ) :
    clampUnit x = Set.projIcc (0 : ℝ) 1 zero_le_one x := rfl

lemma clampUnit_of_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    clampUnit x = ⟨x, hx0, hx1⟩ :=
  Set.projIcc_of_mem zero_le_one ⟨hx0, hx1⟩

@[simp]
lemma coe_clampUnit_of_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (clampUnit x : ℝ) = x := by
  rw [clampUnit_of_mem hx0 hx1]

@[simp]
lemma clampUnit_of_le_zero {x : ℝ} (hx : x ≤ 0) : clampUnit x = 0 :=
  Set.projIcc_of_le_left zero_le_one hx

@[simp]
lemma clampUnit_of_one_le {x : ℝ} (hx : 1 ≤ x) : clampUnit x = 1 :=
  Set.projIcc_of_right_le zero_le_one hx

/-- A community labeling `lab : V → Bool` is balanced if both communities have equal size. -/
def IsBalancedCommunities (V : Type*) [Fintype V] (lab : V → Bool) : Prop :=
  (Finset.univ.filter fun v ↦ lab v = true).card =
    (Finset.univ.filter fun v ↦ lab v = false).card

lemma isBalancedCommunities_def (V : Type*) [Fintype V] (lab : V → Bool) :
    IsBalancedCommunities V lab ↔
      (Finset.univ.filter fun v ↦ lab v = true).card =
        (Finset.univ.filter fun v ↦ lab v = false).card := Iff.rfl

@[simp, grind =]
lemma isBalancedCommunities_iff (V : Type*) [Fintype V] (lab : V → Bool) :
    IsBalancedCommunities V lab ↔
      (Finset.univ.filter fun v ↦ lab v = true).card =
        (Finset.univ.filter fun v ↦ lab v = false).card := Iff.rfl

private lemma card_filter_true_add_false {V : Type*} (s : Finset V) (lab : V → Bool) :
    (s.filter fun v ↦ lab v = true).card + (s.filter fun v ↦ lab v = false).card = s.card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := s) (p := fun v ↦ lab v = true)
  simpa [Bool.not_eq_true] using hpart

lemma card_filter_eq_half_of_isBalancedCommunities {V : Type*} [Fintype V] {lab : V → Bool}
    (hlab : IsBalancedCommunities V lab) (b : Bool) :
    2 * (Finset.univ.filter fun v ↦ lab v = b).card = Fintype.card V := by
  have hsum := card_filter_true_add_false (Finset.univ : Finset V) lab
  rw [Finset.card_univ] at hsum
  rw [isBalancedCommunities_iff] at hlab
  cases b <;> omega

lemma card_filter_eq_div_two_of_isBalancedCommunities {V : Type*} [Fintype V] {lab : V → Bool}
    (hlab : IsBalancedCommunities V lab) (b : Bool) :
    (Finset.univ.filter fun v ↦ lab v = b).card = Fintype.card V / 2 := by
  have h := card_filter_eq_half_of_isBalancedCommunities hlab b
  omega

lemma even_card_of_isBalancedCommunities {V : Type*} [Fintype V] {lab : V → Bool}
    (hlab : IsBalancedCommunities V lab) : Even (Fintype.card V) := by
  refine ⟨(Finset.univ.filter fun v ↦ lab v = true).card, ?_⟩
  have h := card_filter_eq_half_of_isBalancedCommunities hlab true
  omega

lemma isBalancedCommunities_comp_perm {V : Type*} [Fintype V] {lab : V → Bool}
    (hlab : IsBalancedCommunities V lab) (π : Equiv.Perm V) :
    IsBalancedCommunities V (lab ∘ π) := by
  have hcard : ∀ b : Bool,
      (Finset.univ.filter fun v ↦ (lab ∘ π) v = b).card =
        (Finset.univ.filter fun v ↦ lab v = b).card := fun b ↦ by
    refine Finset.card_bij (fun v _ ↦ π v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hv ⊢
      exact hv
    · intro v₁ _ v₂ _ h
      exact π.injective h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨π.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hw]⟩, by simp⟩
  rw [isBalancedCommunities_iff, hcard true, hcard false]
  exact hlab

lemma isBalancedCommunities_comp_bool_perm {V : Type*} [Fintype V] {lab : V → Bool}
    (hlab : IsBalancedCommunities V lab) (ℓ : Equiv.Perm Bool) :
    IsBalancedCommunities V (ℓ ∘ lab) := by
  have hcard : ∀ b : Bool,
      (Finset.univ.filter fun v ↦ (ℓ ∘ lab) v = b).card =
        (Finset.univ.filter fun v ↦ lab v = ℓ.symm b).card := fun b ↦ by
    congr 1; ext v; simp [Equiv.eq_symm_apply]
  rw [isBalancedCommunities_iff, hcard true, hcard false]
  have hne : ℓ.symm true ≠ ℓ.symm false := ℓ.symm.injective.ne (by decide)
  cases ht : ℓ.symm true <;> cases hf : ℓ.symm false <;> simp_all [isBalancedCommunities_iff]

/-- A revealed seed set `R : Finset V` is balanced for `lab` if it meets both communities
equally: `|C₁ ∩ R| = |C₂ ∩ R|`. -/
def IsBalancedSeeds (V : Type*) (lab : V → Bool) (R : Finset V) : Prop :=
  (R.filter fun v ↦ lab v = true).card = (R.filter fun v ↦ lab v = false).card

lemma isBalancedSeeds_def (V : Type*) (lab : V → Bool) (R : Finset V) :
    IsBalancedSeeds V lab R ↔
      (R.filter fun v ↦ lab v = true).card = (R.filter fun v ↦ lab v = false).card := Iff.rfl

@[simp, grind =]
lemma isBalancedSeeds_iff (V : Type*) (lab : V → Bool) (R : Finset V) :
    IsBalancedSeeds V lab R ↔
      (R.filter fun v ↦ lab v = true).card = (R.filter fun v ↦ lab v = false).card := Iff.rfl

lemma card_filter_seeds_eq_half {V : Type*} {lab : V → Bool} {R : Finset V}
    (hR : IsBalancedSeeds V lab R) (b : Bool) :
    2 * (R.filter fun v ↦ lab v = b).card = R.card := by
  have hsum := card_filter_true_add_false R lab
  rw [isBalancedSeeds_iff] at hR
  cases b <;> omega

lemma even_card_of_isBalancedSeeds {V : Type*} {lab : V → Bool} {R : Finset V}
    (hR : IsBalancedSeeds V lab R) : Even R.card := by
  refine ⟨(R.filter fun v ↦ lab v = true).card, ?_⟩
  have h := card_filter_seeds_eq_half hR true
  omega

/-- The set `U = V \ R` of unrevealed vertices. -/
def unrevealedSet {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V) : Finset V :=
  Rᶜ

lemma unrevealedSet_def {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V) :
    unrevealedSet R = Rᶜ := rfl

@[simp, grind =]
lemma mem_unrevealedSet {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V) (v : V) :
    v ∈ unrevealedSet R ↔ v ∉ R := by
  simp [unrevealedSet]

lemma card_unrevealedSet {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V) :
    (unrevealedSet R).card = Fintype.card V - R.card := by
  rw [unrevealedSet, Finset.card_compl]

lemma card_filter_unrevealed_eq_half {V : Type*} [Fintype V] [DecidableEq V] {lab : V → Bool}
    {R : Finset V} (hlab : IsBalancedCommunities V lab) (hR : IsBalancedSeeds V lab R)
    (b : Bool) :
    2 * ((unrevealedSet R).filter fun v ↦ lab v = b).card = (unrevealedSet R).card := by
  have hsplit : ∀ c : Bool,
      (R.filter fun v ↦ lab v = c).card + ((unrevealedSet R).filter fun v ↦ lab v = c).card =
        (Finset.univ.filter fun v ↦ lab v = c).card := fun c ↦ by
    have hdisj : Disjoint (R.filter fun v ↦ lab v = c)
        ((unrevealedSet R).filter fun v ↦ lab v = c) :=
      Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
        simp only [Finset.mem_filter, mem_unrevealedSet] at hv₁ hv₂
        exact hv₂.1 hv₁.1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_unrevealedSet]
    tauto
  have hU_card := card_unrevealedSet R
  have hV_true := card_filter_eq_half_of_isBalancedCommunities hlab true
  have hV_false := card_filter_eq_half_of_isBalancedCommunities hlab false
  have hR_true := card_filter_seeds_eq_half hR true
  have hR_false := card_filter_seeds_eq_half hR false
  have hs_true := hsplit true
  have hs_false := hsplit false
  have hle : R.card ≤ Fintype.card V := Finset.card_le_univ R
  cases b <;> omega

/-- The image `π_R(R)` of revealed vertices in graph `B`. -/
def revealedTarget {V : Type*} [DecidableEq V] (R : Finset V) (πR : V → V) : Finset V :=
  R.image πR

/-- The complement `V \ π_R(R)` of the revealed target set in graph `B`. -/
def unrevealedTarget {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V) (πR : V → V) :
    Finset V :=
  (revealedTarget R πR)ᶜ

lemma revealedTarget_def {V : Type*} [DecidableEq V] (R : Finset V) (πR : V → V) :
    revealedTarget R πR = R.image πR := rfl

lemma unrevealedTarget_def {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V) (πR : V → V) :
    unrevealedTarget R πR = (revealedTarget R πR)ᶜ := rfl

@[simp, grind =]
lemma mem_revealedTarget {V : Type*} [DecidableEq V] (R : Finset V) (πR : V → V) (v : V) :
    v ∈ revealedTarget R πR ↔ ∃ r ∈ R, πR r = v := by
  simp [revealedTarget]

@[simp, grind =]
lemma mem_unrevealedTarget {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V)
    (πR : V → V) (v : V) :
    v ∈ unrevealedTarget R πR ↔ ∀ r ∈ R, πR r ≠ v := by
  simp [unrevealedTarget, revealedTarget]

lemma card_revealedTarget_of_injOn {V : Type*} [DecidableEq V] {R : Finset V} {πR : V → V}
    (hinj : Set.InjOn πR R) :
    (revealedTarget R πR).card = R.card :=
  Finset.card_image_of_injOn hinj

lemma card_unrevealedTarget_eq_card_unrevealedSet {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {πR : V → V} (hinj : Set.InjOn πR R) :
    (unrevealedTarget R πR).card = (unrevealedSet R).card := by
  rw [unrevealedTarget_def, Finset.card_compl, card_revealedTarget_of_injOn hinj,
    card_unrevealedSet]

/-- Predicate asserting that `π` maps `R` into `R` (so `π(R) = R` and `π(U) = U`). -/
def StabilizesSeeds {V : Type*} (R : Finset V) (π : Equiv.Perm V) : Prop :=
  ∀ r ∈ R, π r ∈ R

lemma stabilizesSeeds_iff {V : Type*} (R : Finset V) (π : Equiv.Perm V) :
    StabilizesSeeds R π ↔ ∀ r ∈ R, π r ∈ R := Iff.rfl

lemma revealedTarget_eq_of_stabilizesSeeds {V : Type*} [DecidableEq V] {R : Finset V}
    {π : Equiv.Perm V} (h : StabilizesSeeds R π) :
    revealedTarget R π = R := by
  refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr h) ?_
  rw [card_revealedTarget_of_injOn π.injective.injOn]

lemma unrevealedTarget_eq_unrevealedSet_of_stabilizesSeeds {V : Type*} [Fintype V]
    [DecidableEq V] {R : Finset V} {π : Equiv.Perm V} (h : StabilizesSeeds R π) :
    unrevealedTarget R π = unrevealedSet R := by
  rw [unrevealedTarget_def, revealedTarget_eq_of_stabilizesSeeds h, unrevealedSet_def]

/-- Restriction of a permutation `π` stabilizing `R` to a bijection `U ≃ U`. -/
def permRestrictUnrevealed {V : Type*} [Fintype V] [DecidableEq V] {R : Finset V}
    (π : Equiv.Perm V) (h : StabilizesSeeds R π) :
    unrevealedSet R ≃ unrevealedSet R where
  toFun u := ⟨π u.1, by
    have hu : u.1 ∉ R := (mem_unrevealedSet R u.1).mp u.2
    rw [mem_unrevealedSet]
    intro hmem
    have himg : π u.1 ∈ revealedTarget R π := by
      rwa [revealedTarget_eq_of_stabilizesSeeds h]
    obtain ⟨r, hr, heq⟩ := (mem_revealedTarget R π (π u.1)).mp himg
    exact hu ((π.injective heq) ▸ hr)⟩
  invFun v := ⟨π.symm v.1, by
    have hv : v.1 ∉ R := (mem_unrevealedSet R v.1).mp v.2
    rw [mem_unrevealedSet]
    intro hmem
    exact hv (by simpa using h (π.symm v.1) hmem)⟩
  left_inv u := Subtype.ext (π.symm_apply_apply u.1)
  right_inv v := Subtype.ext (π.apply_symm_apply v.1)

/-- Restriction of an arbitrary permutation `π` to `unrevealedSet R ≃ unrevealedTarget R π`. -/
def permRestrictToTarget {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V)
    (π : Equiv.Perm V) :
    unrevealedSet R ≃ unrevealedTarget R π where
  toFun u := ⟨π u.1, by
    rw [mem_unrevealedTarget]
    intro r hr heq
    exact ((mem_unrevealedSet R u.1).mp u.2) ((π.injective heq).symm ▸ hr)⟩
  invFun v := ⟨π.symm v.1, by
    rw [mem_unrevealedSet]
    intro hmem
    exact ((mem_unrevealedTarget R π v.1).mp v.2) (π.symm v.1) hmem (π.apply_symm_apply v.1)⟩
  left_inv u := Subtype.ext (π.symm_apply_apply u.1)
  right_inv v := Subtype.ext (π.apply_symm_apply v.1)

@[simp, grind =]
lemma permRestrictToTarget_apply {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V)
    (π : Equiv.Perm V) (u : unrevealedSet R) :
    (permRestrictToTarget R π u).1 = π u.1 := rfl

end SetupAndPartitions

/-! ### 2. Seeded Correlated SBM generative measure and random graphs -/

section GenerativeModel

/-- Parent SBM edge probability `clampUnit ((if lab u = lab v then a else b) * log n / n)`. -/
noncomputable def edgeProb {V : Type*} (n : ℕ) (a b : ℝ) (lab : V → Bool)
    (e : EdgeIndex V) : unitInterval :=
  clampUnit <| Sym2.lift
    ⟨fun u v ↦ (if lab u = lab v then a else b) * Real.log n / n,
     fun u v ↦ by simp [eq_comm]⟩ e.1

lemma edgeProb_def {V : Type*} (n : ℕ) (a b : ℝ) (lab : V → Bool) (e : EdgeIndex V) :
    edgeProb n a b lab e = clampUnit (Sym2.lift
      ⟨fun u v ↦ (if lab u = lab v then a else b) * Real.log n / n,
       fun u v ↦ by simp [eq_comm]⟩ e.1) := rfl

@[simp, grind =]
lemma edgeProb_mkEdgeIndex {V : Type*} (n : ℕ) (a b : ℝ) (lab : V → Bool) {u v : V}
    (h : u ≠ v) :
    edgeProb n a b lab (mkEdgeIndex h) =
      clampUnit ((if lab u = lab v then a else b) * Real.log n / n) := rfl

lemma coe_edgeProb_mkEdgeIndex_of_mem {V : Type*} {n : ℕ} {a b : ℝ} {lab : V → Bool}
    {u v : V} (h : u ≠ v)
    (h0 : 0 ≤ (if lab u = lab v then a else b) * Real.log n / n)
    (h1 : (if lab u = lab v then a else b) * Real.log n / n ≤ 1) :
    (edgeProb n a b lab (mkEdgeIndex h) : ℝ) =
      (if lab u = lab v then a else b) * Real.log n / n := by
  rw [edgeProb_mkEdgeIndex, coe_clampUnit_of_mem h0 h1]

@[simp]
lemma edgeProb_comp_bool_perm {V : Type*} (n : ℕ) (a b : ℝ) (lab : V → Bool)
    (ℓ : Equiv.Perm Bool) (e : EdgeIndex V) :
    edgeProb n a b (ℓ ∘ lab) e = edgeProb n a b lab e := by
  rcases e with ⟨⟨u, v⟩, h⟩
  simp only [edgeProb_def, Sym2.lift_mk, Function.comp_apply, ℓ.injective.eq_iff]

lemma edgeProb_comp_perm {V : Type*} (n : ℕ) (a b : ℝ) (lab : V → Bool)
    (τ : Equiv.Perm V) (e : EdgeIndex V) :
    edgeProb n a b (lab ∘ τ) e = edgeProb n a b lab (equivEdgeIndex τ e) := by
  rcases e with ⟨⟨u, v⟩, h⟩
  rfl

/-- Bernoulli measure on `Bool` with parameter `q ∈ [0, 1]`. -/
noncomputable def berBoolMeasure (q : unitInterval) : Measure Bool :=
  bernoulliMeasure true false q

lemma berBoolMeasure_def (q : unitInterval) :
    berBoolMeasure q = bernoulliMeasure true false q := rfl

instance instIsProbabilityMeasureBerBoolMeasure (q : unitInterval) :
    IsProbabilityMeasure (berBoolMeasure q) := by
  rw [berBoolMeasure_def]; infer_instance

@[simp]
lemma berBoolMeasure_singleton_true (q : unitInterval) :
    berBoolMeasure q {true} = (unitInterval.toNNReal q : ℝ≥0∞) := by
  rw [berBoolMeasure_def]
  exact bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)

@[simp]
lemma berBoolMeasure_singleton_false (q : unitInterval) :
    berBoolMeasure q {false} = (unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0∞) := by
  rw [berBoolMeasure_def]
  exact bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl

@[simp]
lemma berBoolMeasure_real_singleton_true (q : unitInterval) :
    (berBoolMeasure q).real {true} = (q : ℝ) := by
  simp [measureReal_def]

@[simp]
lemma berBoolMeasure_real_singleton_false (q : unitInterval) :
    (berBoolMeasure q).real {false} = 1 - (q : ℝ) := by
  simp [measureReal_def]

/-- Product law on `(G_e, X_e, Y_e) ∈ Bool × Bool × Bool` for a single edge slot. -/
noncomputable def edgeTripleMeasure (q s : unitInterval) : Measure (Bool × Bool × Bool) :=
  (berBoolMeasure q).prod ((berBoolMeasure s).prod (berBoolMeasure s))

lemma edgeTripleMeasure_def (q s : unitInterval) :
    edgeTripleMeasure q s =
      (berBoolMeasure q).prod ((berBoolMeasure s).prod (berBoolMeasure s)) := rfl

instance instIsProbabilityMeasureEdgeTripleMeasure (q s : unitInterval) :
    IsProbabilityMeasure (edgeTripleMeasure q s) := by
  rw [edgeTripleMeasure_def]; infer_instance

@[simp]
lemma edgeTripleMeasure_singleton (q s : unitInterval) (g x y : Bool) :
    edgeTripleMeasure q s {(g, x, y)} =
      berBoolMeasure q {g} * (berBoolMeasure s {x} * berBoolMeasure s {y}) := by
  rw [edgeTripleMeasure_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
    ← Set.singleton_prod_singleton, Measure.prod_prod]

@[simp]
lemma edgeTripleMeasure_real_singleton (q s : unitInterval) (g x y : Bool) :
    (edgeTripleMeasure q s).real {(g, x, y)} =
      (berBoolMeasure q).real {g} *
        ((berBoolMeasure s).real {x} * (berBoolMeasure s).real {y}) := by
  simp [measureReal_def]

lemma edgeTripleMeasure_real_A (q s : unitInterval) :
    (edgeTripleMeasure q s).real {t | t.1 = true ∧ t.2.1 = true} = (q : ℝ) * (s : ℝ) := by
  have hset : {t : Bool × Bool × Bool | t.1 = true ∧ t.2.1 = true} =
      ({true} : Set Bool) ×ˢ (({true} : Set Bool) ×ˢ (Set.univ : Set Bool)) := by
    ext ⟨g, x, y⟩; simp
  rw [hset, edgeTripleMeasure_def, measureReal_def, Measure.prod_prod, Measure.prod_prod,
    measure_univ, mul_one, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    berBoolMeasure_real_singleton_true, berBoolMeasure_real_singleton_true]

lemma edgeTripleMeasure_real_B (q s : unitInterval) :
    (edgeTripleMeasure q s).real {t | t.1 = true ∧ t.2.2 = true} = (q : ℝ) * (s : ℝ) := by
  have hset : {t : Bool × Bool × Bool | t.1 = true ∧ t.2.2 = true} =
      ({true} : Set Bool) ×ˢ ((Set.univ : Set Bool) ×ˢ ({true} : Set Bool)) := by
    ext ⟨g, x, y⟩; simp
  rw [hset, edgeTripleMeasure_def, measureReal_def, Measure.prod_prod, Measure.prod_prod,
    measure_univ, one_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    berBoolMeasure_real_singleton_true, berBoolMeasure_real_singleton_true]

lemma edgeTripleMeasure_real_AB (q s : unitInterval) :
    (edgeTripleMeasure q s).real {t | t.1 = true ∧ t.2.1 = true ∧ t.2.2 = true} =
      (q : ℝ) * (s : ℝ) ^ 2 := by
  have hset : {t : Bool × Bool × Bool | t.1 = true ∧ t.2.1 = true ∧ t.2.2 = true} =
      {(true, true, true)} := by
    ext ⟨g, x, y⟩; simp
  rw [hset, edgeTripleMeasure_real_singleton, berBoolMeasure_real_singleton_true,
    berBoolMeasure_real_singleton_true]
  ring

/-- Sample space of edge-indicator triples `(G_e, X_e, Y_e)` over unordered vertex pairs. -/
abbrev SCBMOmega (V : Type*) : Type _ := EdgeIndex V → Bool × Bool × Bool

/-- Independent product measure on `SCBMOmega V` for edge probabilities `q` and retention `s`. -/
noncomputable def scbmBaseMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (q : EdgeIndex V → unitInterval) (s : unitInterval) : Measure (SCBMOmega V) :=
  Measure.pi fun e ↦ edgeTripleMeasure (q e) s

lemma scbmBaseMeasure_def {V : Type*} [Fintype V] [DecidableEq V]
    (q : EdgeIndex V → unitInterval) (s : unitInterval) :
    scbmBaseMeasure q s = Measure.pi fun e ↦ edgeTripleMeasure (q e) s := rfl

instance instIsProbabilityMeasureScbmBaseMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (q : EdgeIndex V → unitInterval) (s : unitInterval) :
    IsProbabilityMeasure (scbmBaseMeasure q s) := by
  rw [scbmBaseMeasure_def]; infer_instance

/-- Generative probability measure on `SCBMOmega V` for `SCSBM(n, a, b, s, ·, lab, ·)`. -/
noncomputable def scbmModelMeasure {V : Type*} [Fintype V] [DecidableEq V] (a b : ℝ)
    (s : unitInterval) (lab : V → Bool) : Measure (SCBMOmega V) :=
  scbmBaseMeasure (edgeProb (Fintype.card V) a b lab) s

lemma scbmModelMeasure_def {V : Type*} [Fintype V] [DecidableEq V] (a b : ℝ)
    (s : unitInterval) (lab : V → Bool) :
    scbmModelMeasure a b s lab = scbmBaseMeasure (edgeProb (Fintype.card V) a b lab) s := rfl

instance instIsProbabilityMeasureScbmModelMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (a b : ℝ) (s : unitInterval) (lab : V → Bool) :
    IsProbabilityMeasure (scbmModelMeasure a b s lab) := by
  rw [scbmModelMeasure_def]; infer_instance

lemma scbmModelMeasure_comp_bool_perm {V : Type*} [Fintype V] [DecidableEq V] (a b : ℝ)
    (s : unitInterval) (lab : V → Bool) (ℓ : Equiv.Perm Bool) :
    scbmModelMeasure a b s (ℓ ∘ lab) = scbmModelMeasure a b s lab := by
  rw [scbmModelMeasure_def, scbmModelMeasure_def]
  have h : edgeProb (Fintype.card V) a b (ℓ ∘ lab) = edgeProb (Fintype.card V) a b lab := by
    ext e; exact congrArg Subtype.val (edgeProb_comp_bool_perm _ a b lab ℓ e)
  rw [h]

/-- Parent SBM graph `G` extracted from `ω : SCBMOmega V`. -/
def parentGraph {V : Type*} (ω : SCBMOmega V) : SimpleGraph V where
  Adj u v := by
    classical exact if h : u = v then False else (ω (mkEdgeIndex h)).1 = true
  symm := ⟨fun u v h ↦ by
    classical
    by_cases heq : u = v
    · subst heq; simp at h
    · simp only [heq, ↓reduceDIte] at h
      simp only [Ne.symm heq, ↓reduceDIte, ← mkEdgeIndex_comm heq]
      exact h⟩
  loopless := ⟨fun v h ↦ by classical simp at h⟩

/-- Subsampled graph `A` extracted from `ω : SCBMOmega V`. -/
def graphA {V : Type*} (ω : SCBMOmega V) : SimpleGraph V where
  Adj u v := by
    classical exact if h : u = v then False else
      (ω (mkEdgeIndex h)).1 = true ∧ (ω (mkEdgeIndex h)).2.1 = true
  symm := ⟨fun u v h ↦ by
    classical
    by_cases heq : u = v
    · subst heq; simp at h
    · simp only [heq, ↓reduceDIte] at h
      simp only [Ne.symm heq, ↓reduceDIte, ← mkEdgeIndex_comm heq]
      exact h⟩
  loopless := ⟨fun v h ↦ by classical simp at h⟩

/-- Unpermuted subsampled graph `B'` extracted from `ω : SCBMOmega V`. -/
def graphBPrime {V : Type*} (ω : SCBMOmega V) : SimpleGraph V where
  Adj u v := by
    classical exact if h : u = v then False else
      (ω (mkEdgeIndex h)).1 = true ∧ (ω (mkEdgeIndex h)).2.2 = true
  symm := ⟨fun u v h ↦ by
    classical
    by_cases heq : u = v
    · subst heq; simp at h
    · simp only [heq, ↓reduceDIte] at h
      simp only [Ne.symm heq, ↓reduceDIte, ← mkEdgeIndex_comm heq]
      exact h⟩
  loopless := ⟨fun v h ↦ by classical simp at h⟩

/-- Anonymized observed graph `B(u, v) = B'(π⁻¹ u, π⁻¹ v)`. -/
def graphB {V : Type*} (π : Equiv.Perm V) (ω : SCBMOmega V) : SimpleGraph V :=
  (graphBPrime ω).comap π.symm

@[simp, grind =]
lemma parentGraph_adj_of_ne {V : Type*} (ω : SCBMOmega V) {u v : V} (h : u ≠ v) :
    (parentGraph ω).Adj u v ↔ (ω (mkEdgeIndex h)).1 = true := by
  classical
  change (if h' : u = v then False else (ω (mkEdgeIndex h')).1 = true) ↔ _
  simp [h]

lemma parentGraph_adj_iff {V : Type*} (ω : SCBMOmega V) (u v : V) :
    (parentGraph ω).Adj u v ↔ ∃ h : u ≠ v, (ω (mkEdgeIndex h)).1 = true := by
  by_cases h : u = v
  · subst h; simp
  · simp [h]

@[simp, grind =]
lemma graphA_adj_of_ne {V : Type*} (ω : SCBMOmega V) {u v : V} (h : u ≠ v) :
    (graphA ω).Adj u v ↔ (ω (mkEdgeIndex h)).1 = true ∧ (ω (mkEdgeIndex h)).2.1 = true := by
  classical
  change (if h' : u = v then False else
    (ω (mkEdgeIndex h')).1 = true ∧ (ω (mkEdgeIndex h')).2.1 = true) ↔ _
  simp [h]

lemma graphA_adj_iff {V : Type*} (ω : SCBMOmega V) (u v : V) :
    (graphA ω).Adj u v ↔
      ∃ h : u ≠ v, (ω (mkEdgeIndex h)).1 = true ∧ (ω (mkEdgeIndex h)).2.1 = true := by
  by_cases h : u = v
  · subst h; simp
  · simp [h]

@[simp, grind =]
lemma graphBPrime_adj_of_ne {V : Type*} (ω : SCBMOmega V) {u v : V} (h : u ≠ v) :
    (graphBPrime ω).Adj u v ↔ (ω (mkEdgeIndex h)).1 = true ∧ (ω (mkEdgeIndex h)).2.2 = true := by
  classical
  change (if h' : u = v then False else
    (ω (mkEdgeIndex h')).1 = true ∧ (ω (mkEdgeIndex h')).2.2 = true) ↔ _
  simp [h]

lemma graphBPrime_adj_iff {V : Type*} (ω : SCBMOmega V) (u v : V) :
    (graphBPrime ω).Adj u v ↔
      ∃ h : u ≠ v, (ω (mkEdgeIndex h)).1 = true ∧ (ω (mkEdgeIndex h)).2.2 = true := by
  by_cases h : u = v
  · subst h; simp
  · simp [h]

@[simp, grind =]
lemma graphB_adj_apply {V : Type*} (π : Equiv.Perm V) (ω : SCBMOmega V) (u v : V) :
    (graphB π ω).Adj u v ↔ (graphBPrime ω).Adj (π.symm u) (π.symm v) := Iff.rfl

lemma graphB_adj_perm {V : Type*} (π : Equiv.Perm V) (ω : SCBMOmega V) (u v : V) :
    (graphB π ω).Adj (π u) (π v) ↔ (graphBPrime ω).Adj u v := by
  simp [graphB]

lemma graphB_adj_perm_right {V : Type*} (π : Equiv.Perm V) (ω : SCBMOmega V) (u r : V) :
    (graphB π ω).Adj u (π r) ↔ (graphBPrime ω).Adj (π.symm u) r := by
  simp [graphB]

lemma graphB_comap_symm {V : Type*} (π τ : Equiv.Perm V) (ω : SCBMOmega V) :
    (graphB π ω).comap τ.symm = graphB (τ * π) ω := by
  ext u v
  simp only [SimpleGraph.comap_adj, graphB_adj_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

lemma graphA_le_parentGraph {V : Type*} (ω : SCBMOmega V) : graphA ω ≤ parentGraph ω := by
  intro u v h
  rcases (graphA_adj_iff ω u v).mp h with ⟨hne, h1, _⟩
  exact (parentGraph_adj_of_ne ω hne).mpr h1

lemma graphBPrime_le_parentGraph {V : Type*} (ω : SCBMOmega V) :
    graphBPrime ω ≤ parentGraph ω := by
  intro u v h
  rcases (graphBPrime_adj_iff ω u v).mp h with ⟨hne, h1, _⟩
  exact (parentGraph_adj_of_ne ω hne).mpr h1

@[fun_prop]
lemma measurable_parentGraph {V : Type*} :
    Measurable (parentGraph : SCBMOmega V → SimpleGraph V) := by
  refine SimpleGraph.measurable_iff_adj.2 fun u v ↦ ?_
  by_cases h : u = v
  · subst h
    have hconst : (fun ω : SCBMOmega V ↦ (parentGraph ω).Adj u u) = fun _ ↦ False := by
      ext ω; simp
    rw [hconst]; exact measurable_const
  · simp_rw [parentGraph_adj_of_ne _ h]
    exact (measurable_of_countable (fun t : Bool × Bool × Bool ↦ t.1 = true)).comp
      (measurable_pi_apply (mkEdgeIndex h))

@[fun_prop]
lemma measurable_graphA {V : Type*} :
    Measurable (graphA : SCBMOmega V → SimpleGraph V) := by
  refine SimpleGraph.measurable_iff_adj.2 fun u v ↦ ?_
  by_cases h : u = v
  · subst h
    have hconst : (fun ω : SCBMOmega V ↦ (graphA ω).Adj u u) = fun _ ↦ False := by
      ext ω; simp
    rw [hconst]; exact measurable_const
  · simp_rw [graphA_adj_of_ne _ h]
    exact (measurable_of_countable
      (fun t : Bool × Bool × Bool ↦ t.1 = true ∧ t.2.1 = true)).comp
      (measurable_pi_apply (mkEdgeIndex h))

@[fun_prop]
lemma measurable_graphBPrime {V : Type*} :
    Measurable (graphBPrime : SCBMOmega V → SimpleGraph V) := by
  refine SimpleGraph.measurable_iff_adj.2 fun u v ↦ ?_
  by_cases h : u = v
  · subst h
    have hconst : (fun ω : SCBMOmega V ↦ (graphBPrime ω).Adj u u) = fun _ ↦ False := by
      ext ω; simp
    rw [hconst]; exact measurable_const
  · simp_rw [graphBPrime_adj_of_ne _ h]
    exact (measurable_of_countable
      (fun t : Bool × Bool × Bool ↦ t.1 = true ∧ t.2.2 = true)).comp
      (measurable_pi_apply (mkEdgeIndex h))

@[fun_prop]
lemma measurable_graphB {V : Type*} (π : Equiv.Perm V) :
    Measurable (graphB π : SCBMOmega V → SimpleGraph V) := by
  refine SimpleGraph.measurable_iff_adj.2 fun u v ↦ ?_
  simpa only [graphB_adj_apply] using
    (SimpleGraph.measurable_iff_adj.1 measurable_graphBPrime) (π.symm u) (π.symm v)

@[fun_prop]
lemma measurable_graphPair {V : Type*} (π : Equiv.Perm V) :
    Measurable (fun ω : SCBMOmega V ↦ (graphA ω, graphB π ω)) :=
  measurable_graphA.prodMk (measurable_graphB π)

/-- Joint law of the observed graph pair `(A, B)` under `SCSBM(n, a, b, s, ·, lab, π)`. -/
noncomputable def scbmObservedLaw {V : Type*} [Fintype V] [DecidableEq V] (a b : ℝ)
    (s : unitInterval) (lab : V → Bool) (π : Equiv.Perm V) :
    Measure (SimpleGraph V × SimpleGraph V) :=
  (scbmModelMeasure a b s lab).map (fun ω ↦ (graphA ω, graphB π ω))

lemma scbmObservedLaw_def {V : Type*} [Fintype V] [DecidableEq V] (a b : ℝ)
    (s : unitInterval) (lab : V → Bool) (π : Equiv.Perm V) :
    scbmObservedLaw a b s lab π =
      (scbmModelMeasure a b s lab).map (fun ω ↦ (graphA ω, graphB π ω)) := rfl

instance instIsProbabilityMeasureScbmObservedLaw {V : Type*} [Fintype V] [DecidableEq V]
    (a b : ℝ) (s : unitInterval) (lab : V → Bool) (π : Equiv.Perm V) :
    IsProbabilityMeasure (scbmObservedLaw a b s lab π) := by
  rw [scbmObservedLaw_def]; infer_instance

lemma scbmObservedLaw_comp_bool_perm {V : Type*} [Fintype V] [DecidableEq V] (a b : ℝ)
    (s : unitInterval) (lab : V → Bool) (π : Equiv.Perm V) (ℓ : Equiv.Perm Bool) :
    scbmObservedLaw a b s (ℓ ∘ lab) π = scbmObservedLaw a b s lab π := by
  simp only [scbmObservedLaw_def, scbmModelMeasure_comp_bool_perm]

end GenerativeModel

/-! ### 3. Independence API and edge marginal probabilities -/

section IndependenceAndMarginals

lemma iIndepFun_eval_scbmBaseMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (q : EdgeIndex V → unitInterval) (s : unitInterval) :
    iIndepFun (fun e (ω : SCBMOmega V) ↦ ω e) (scbmBaseMeasure q s) := by
  rw [scbmBaseMeasure_def]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

lemma iIndepFun_block_scbmBaseMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (q : EdgeIndex V → unitInterval) (s : unitInterval) {ι : Type*}
    {B : ι → Finset (EdgeIndex V)} (hB : Pairwise fun i j ↦ Disjoint (B i) (B j)) :
    iIndepFun (fun i (ω : SCBMOmega V) ↦ fun e : B i ↦ ω e.1) (scbmBaseMeasure q s) := by
  classical
  let Z : EdgeIndex V → SCBMOmega V → Bool × Bool × Bool := fun e ω ↦ ω e
  have hZ : iIndepFun Z (scbmBaseMeasure q s) := iIndepFun_eval_scbmBaseMeasure q s
  have hZ_meas : ∀ e, Measurable (Z e) := fun e ↦ measurable_pi_apply e
  have hprob : IsProbabilityMeasure (scbmBaseMeasure q s) := inferInstance
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha]
    have hdisj : Disjoint (B a : Set (EdgeIndex V)) (⋃ i ∈ S, (B i : Set (EdgeIndex V))) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        Finset.disjoint_coe.mpr (hB (fun heq ↦ ha (heq ▸ hi)))
    have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hZ hZ_meas hdisj
    have hmeas_rest : ∀ i : ι,
        Measurable[TauCeti.Probability.blockSigma Z (B i : Set (EdgeIndex V))]
          (fun ω : SCBMOmega V ↦ fun e : B i ↦ ω e.1) := fun i ↦ by
      rw [TauCeti.Probability.blockSigma_eq_comap_restrict]
      exact comap_measurable (fun ω : SCBMOmega V ↦ fun e : (B i : Set (EdgeIndex V)) ↦ Z e.1 ω)
    have ha_meas : MeasurableSet[TauCeti.Probability.blockSigma Z (B a : Set (EdgeIndex V))]
        ((fun ω : SCBMOmega V ↦ fun e : B a ↦ ω e.1) ⁻¹' sets a) :=
      hmeas_rest a (hsets a (Finset.mem_insert_self a S))
    have hS_meas :
        MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ i ∈ S, (B i : Set (EdgeIndex V)))]
          (⋂ i ∈ S, (fun ω : SCBMOmega V ↦ fun e : B i ↦ ω e.1) ⁻¹' sets i) :=
      MeasurableSet.biInter (Finset.countable_toSet S) fun i hi ↦
        TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hi) _
          (hmeas_rest i (hsets i (Finset.mem_insert_of_mem hi)))
    rw [(Indep_iff _ _ _).mp hind _ _ ha_meas hS_meas,
      ih fun i hi ↦ hsets i (Finset.mem_insert_of_mem hi)]

lemma iIndepFun_disjointBlocks_scbmBaseMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (q : EdgeIndex V → unitInterval) (s : unitInterval) {ι : Type*}
    {B : ι → Finset (EdgeIndex V)} (hB : Pairwise fun i j ↦ Disjoint (B i) (B j))
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (g : ∀ i, (B i → Bool × Bool × Bool) → β i) (hg : ∀ i, Measurable (g i)) :
    iIndepFun (fun i (ω : SCBMOmega V) ↦ g i (fun e : B i ↦ ω e.1)) (scbmBaseMeasure q s) :=
  (iIndepFun_block_scbmBaseMeasure q s hB).comp g hg

lemma map_eval_scbmBaseMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (q : EdgeIndex V → unitInterval) (s : unitInterval) (e : EdgeIndex V) :
    (scbmBaseMeasure q s).map (fun ω ↦ ω e) = edgeTripleMeasure (q e) s := by
  rw [scbmBaseMeasure_def]
  exact (measurePreserving_eval _ e).map_eq

lemma scbmBaseMeasure_map_equivEdgeIndex {V : Type*} [Fintype V] [DecidableEq V]
    (q : EdgeIndex V → unitInterval) (s : unitInterval) (π : Equiv.Perm V)
    (hq : ∀ e, q (equivEdgeIndex π e) = q e) :
    (scbmBaseMeasure q s).map
      (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool × Bool × Bool) (equivEdgeIndex π)) =
      scbmBaseMeasure q s := by
  rw [scbmBaseMeasure_def]
  have hpi : (fun e : EdgeIndex V ↦ edgeTripleMeasure (q (equivEdgeIndex π e)) s) =
      fun e ↦ edgeTripleMeasure (q e) s := by
    ext1 e; rw [hq e]
  conv_lhs => rw [← hpi]
  exact Measure.pi_map_piCongrLeft (equivEdgeIndex π) (fun e ↦ edgeTripleMeasure (q e) s)

lemma scbmBaseMeasure_real_adj_graphA {V : Type*} [Fintype V] [DecidableEq V]
    (q : EdgeIndex V → unitInterval) (s : unitInterval) {u v : V} (h : u ≠ v) :
    (scbmBaseMeasure q s).real {ω | (graphA ω).Adj u v} = (q (mkEdgeIndex h) : ℝ) * (s : ℝ) := by
  let S : Set (Bool × Bool × Bool) := {t | t.1 = true ∧ t.2.1 = true}
  have hpre : {ω : SCBMOmega V | (graphA ω).Adj u v} = (fun ω ↦ ω (mkEdgeIndex h)) ⁻¹' S := by
    ext ω; simp [S, h]
  rw [hpre, ← map_measureReal_apply (measurable_pi_apply _) (.of_discrete),
    map_eval_scbmBaseMeasure, edgeTripleMeasure_real_A]

lemma scbmBaseMeasure_real_adj_graphBPrime {V : Type*} [Fintype V] [DecidableEq V]
    (q : EdgeIndex V → unitInterval) (s : unitInterval) {u v : V} (h : u ≠ v) :
    (scbmBaseMeasure q s).real {ω | (graphBPrime ω).Adj u v} =
      (q (mkEdgeIndex h) : ℝ) * (s : ℝ) := by
  let S : Set (Bool × Bool × Bool) := {t | t.1 = true ∧ t.2.2 = true}
  have hpre : {ω : SCBMOmega V | (graphBPrime ω).Adj u v} =
      (fun ω ↦ ω (mkEdgeIndex h)) ⁻¹' S := by
    ext ω; simp [S, h]
  rw [hpre, ← map_measureReal_apply (measurable_pi_apply _) (.of_discrete),
    map_eval_scbmBaseMeasure, edgeTripleMeasure_real_B]

lemma scbmBaseMeasure_real_adj_graphA_and_graphBPrime {V : Type*} [Fintype V] [DecidableEq V]
    (q : EdgeIndex V → unitInterval) (s : unitInterval) {u v : V} (h : u ≠ v) :
    (scbmBaseMeasure q s).real {ω | (graphA ω).Adj u v ∧ (graphBPrime ω).Adj u v} =
      (q (mkEdgeIndex h) : ℝ) * (s : ℝ) ^ 2 := by
  let S : Set (Bool × Bool × Bool) := {t | t.1 = true ∧ t.2.1 = true ∧ t.2.2 = true}
  have hpre : {ω : SCBMOmega V | (graphA ω).Adj u v ∧ (graphBPrime ω).Adj u v} =
      (fun ω ↦ ω (mkEdgeIndex h)) ⁻¹' S := by
    ext ω; simp [S, h]; tauto
  rw [hpre, ← map_measureReal_apply (measurable_pi_apply _) (.of_discrete),
    map_eval_scbmBaseMeasure, edgeTripleMeasure_real_AB]

lemma scbmBaseMeasure_real_adj_graphA_and_graphB_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    (q : EdgeIndex V → unitInterval) (s : unitInterval) (π : Equiv.Perm V)
    {u r : V} (h : u ≠ r) :
    (scbmBaseMeasure q s).real {ω | (graphA ω).Adj u r ∧ (graphB π ω).Adj (π u) (π r)} =
      (q (mkEdgeIndex h) : ℝ) * (s : ℝ) ^ 2 := by
  simpa [graphB_adj_perm] using scbmBaseMeasure_real_adj_graphA_and_graphBPrime q s h

lemma scbmBaseMeasure_real_adj_graphA_and_graphB_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (q : EdgeIndex V → unitInterval) (s : unitInterval) (π : Equiv.Perm V)
    {u v r : V} (hur : u ≠ r) (hvr : π.symm v ≠ r) (huv : v ≠ π u) :
    (scbmBaseMeasure q s).real {ω | (graphA ω).Adj u r ∧ (graphB π ω).Adj v (π r)} =
      ((q (mkEdgeIndex hur) : ℝ) * (s : ℝ)) * ((q (mkEdgeIndex hvr) : ℝ) * (s : ℝ)) := by
  have hne_edge : mkEdgeIndex hur ≠ mkEdgeIndex hvr := by
    rw [ne_eq, mkEdgeIndex_eq_iff]
    rintro (⟨huw, _⟩ | ⟨hur', hvr'⟩)
    · exact huv (by rw [huw, π.apply_symm_apply])
    · exact hvr (by rw [← hvr', ← hur'])
  have hind := (iIndepFun_eval_scbmBaseMeasure q s).indepFun hne_edge
  let S₁ : Set (Bool × Bool × Bool) := {t | t.1 = true ∧ t.2.1 = true}
  let S₂ : Set (Bool × Bool × Bool) := {t | t.1 = true ∧ t.2.2 = true}
  have hinter : {ω : SCBMOmega V | (graphA ω).Adj u r ∧ (graphB π ω).Adj v (π r)} =
      ((fun ω ↦ ω (mkEdgeIndex hur)) ⁻¹' S₁) ∩
        ((fun ω ↦ ω (mkEdgeIndex hvr)) ⁻¹' S₂) := by
    ext ω; simp [S₁, S₂, hur, hvr]
  rw [hinter, measureReal_def, hind.measure_inter_preimage_eq_mul _ _ (.of_discrete) (.of_discrete),
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  have hp₁ : (scbmBaseMeasure q s).real ((fun ω ↦ ω (mkEdgeIndex hur)) ⁻¹' S₁) =
      (q (mkEdgeIndex hur) : ℝ) * (s : ℝ) := by
    simpa [S₁, hur] using scbmBaseMeasure_real_adj_graphA q s hur
  have hp₂ : (scbmBaseMeasure q s).real ((fun ω ↦ ω (mkEdgeIndex hvr)) ⁻¹' S₂) =
      (q (mkEdgeIndex hvr) : ℝ) * (s : ℝ) := by
    simpa [S₂, hvr] using scbmBaseMeasure_real_adj_graphBPrime q s hvr
  rw [hp₁, hp₂]

end IndependenceAndMarginals

/-! ### 4. Seed neighborhoods, overlap scores, and equivariance -/

section OverlapAndEquivariance

/-- Revealed neighbors of `u` in graph `A`: `N_A(u) = {r ∈ R | A.Adj u r}`. -/
def seedNeighborsA {V : Type*} (A : SimpleGraph V) [DecidableRel A.Adj]
    (R : Finset V) (u : V) : Finset V :=
  R.filter fun r ↦ A.Adj u r

/-- Revealed neighbors of `v` in graph `B` via `π_R`: `N_B(v) = {r ∈ R | B.Adj v (π_R r)}`. -/
def seedNeighborsB {V : Type*} (B : SimpleGraph V) [DecidableRel B.Adj]
    (R : Finset V) (πR : V → V) (v : V) : Finset V :=
  R.filter fun r ↦ B.Adj v (πR r)

@[simp, grind =]
lemma mem_seedNeighborsA {V : Type*} (A : SimpleGraph V) [DecidableRel A.Adj]
    (R : Finset V) (u r : V) :
    r ∈ seedNeighborsA A R u ↔ r ∈ R ∧ A.Adj u r := by
  simp [seedNeighborsA]

@[simp, grind =]
lemma mem_seedNeighborsB {V : Type*} (B : SimpleGraph V) [DecidableRel B.Adj]
    (R : Finset V) (πR : V → V) (v r : V) :
    r ∈ seedNeighborsB B R πR v ↔ r ∈ R ∧ B.Adj v (πR r) := by
  simp [seedNeighborsB]

/-- Classical neighborhood-overlap score `|N_A(u) ∩ N_B(v)|` on revealed vertices `R`. -/
noncomputable def overlapScore {V : Type*} (A B : SimpleGraph V) (R : Finset V)
    (πR : V → V) (u v : V) : ℕ := by
  classical
  exact (seedNeighborsA A R u ∩ seedNeighborsB B R πR v).card

lemma overlapScore_def {V : Type*} (A B : SimpleGraph V) (R : Finset V)
    (πR : V → V) (u v : V) :
    overlapScore A B R πR u v =
      @Finset.card V (let _ := Classical.decEq V
        @seedNeighborsA V A (Classical.decRel A.Adj) R u ∩
        @seedNeighborsB V B (Classical.decRel B.Adj) R πR v) := rfl

lemma overlapScore_eq_card_filter {V : Type*} (A B : SimpleGraph V)
    [DecidableRel A.Adj] [DecidableRel B.Adj] (R : Finset V) (πR : V → V) (u v : V) :
    overlapScore A B R πR u v = (R.filter fun r ↦ A.Adj u r ∧ B.Adj v (πR r)).card := by
  classical
  have hinter : (let _ := Classical.decEq V
      @seedNeighborsA V A (Classical.decRel A.Adj) R u ∩
      @seedNeighborsB V B (Classical.decRel B.Adj) R πR v) =
      R.filter fun r ↦ A.Adj u r ∧ B.Adj v (πR r) := by
    ext r; simp only [Finset.mem_inter, mem_seedNeighborsA, mem_seedNeighborsB, Finset.mem_filter]
    tauto
  change Finset.card _ = _
  rw [hinter]

lemma overlapScore_eq_sum {V : Type*} (A B : SimpleGraph V)
    [DecidableRel A.Adj] [DecidableRel B.Adj] (R : Finset V) (πR : V → V) (u v : V) :
    (overlapScore A B R πR u v : ℝ) =
      ∑ r ∈ R, if A.Adj u r ∧ B.Adj v (πR r) then (1 : ℝ) else 0 := by
  rw [overlapScore_eq_card_filter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs <;> simp

lemma overlapScore_le_card {V : Type*} (A B : SimpleGraph V) (R : Finset V)
    (πR : V → V) (u v : V) :
    overlapScore A B R πR u v ≤ R.card := by
  classical
  rw [overlapScore_eq_card_filter]
  exact Finset.card_filter_le R _

lemma overlapScore_graphA_graphB {V : Type*} (ω : SCBMOmega V) (π : Equiv.Perm V)
    (R : Finset V) (u v : V) :
    overlapScore (graphA ω) (graphB π ω) R π u v =
      (let _ := Classical.propDecidable
       (R.filter fun r ↦ (graphA ω).Adj u r ∧ (graphBPrime ω).Adj (π.symm v) r).card) := by
  classical
  rw [overlapScore_eq_card_filter]
  congr 2; ext r; simp

lemma overlapScore_comap_symm {V : Type*} (A B : SimpleGraph V) (R : Finset V)
    (πR : V → V) (τ : Equiv.Perm V) (hτ : ∀ r ∈ R, τ (πR r) = πR r) (u v : V) :
    overlapScore A (B.comap τ.symm) R πR u v = overlapScore A B R πR u (τ.symm v) := by
  classical
  rw [overlapScore_eq_card_filter, overlapScore_eq_card_filter]
  congr 1; ext r
  simp only [Finset.mem_filter, SimpleGraph.comap_adj]
  constructor <;> rintro ⟨hr, hA, hB⟩ <;> refine ⟨hr, hA, ?_⟩
  · have hsym : τ.symm (πR r) = πR r := (Equiv.symm_apply_eq τ).mpr (hτ r hr).symm
    rwa [← hsym]
  · have hsym : τ.symm (πR r) = πR r := (Equiv.symm_apply_eq τ).mpr (hτ r hr).symm
    rwa [hsym]

/-- A permutation `τ` fixes the seed set `R` pointwise (`τ ∈ Π_U`). -/
def FixesSeeds {V : Type*} (R : Finset V) (τ : Equiv.Perm V) : Prop :=
  ∀ r ∈ R, τ r = r

@[simp, grind =]
lemma fixesSeeds_iff {V : Type*} (R : Finset V) (τ : Equiv.Perm V) :
    FixesSeeds R τ ↔ ∀ r ∈ R, τ r = r := Iff.rfl

lemma stabilizesSeeds_of_fixesSeeds {V : Type*} {R : Finset V} {τ : Equiv.Perm V}
    (h : FixesSeeds R τ) : StabilizesSeeds R τ := fun r hr ↦ by
  rw [h r hr]; exact hr

lemma fixesSeeds_symm {V : Type*} {R : Finset V} {τ : Equiv.Perm V}
    (h : FixesSeeds R τ) : FixesSeeds R τ.symm := fun r hr ↦
  (Equiv.symm_apply_eq τ).mpr (h r hr).symm

/-- An estimator output `πhat : V → V` extends the revealed map `π_R` on `R`. -/
def ExtendsSeeds {V : Type*} (R : Finset V) (πR : V → V) (πhat : V → V) : Prop :=
  ∀ r ∈ R, πhat r = πR r

@[simp, grind =]
lemma extendsSeeds_iff {V : Type*} (R : Finset V) (πR : V → V) (πhat : V → V) :
    ExtendsSeeds R πR πhat ↔ ∀ r ∈ R, πhat r = πR r := Iff.rfl

/-- Type of graph matching estimators taking `(A, B, π_R, σ_R)` to a vertex map `V → V`. -/
abbrev MatchingEstimator (V : Type*) : Type _ :=
  SimpleGraph V → SimpleGraph V → (V → V) → (V → Bool) → (V → V)

/-- Permutation equivariance with respect to permutations `τ` fixing the seeds `R`. -/
def IsPermEquivariant {V : Type*} (R : Finset V) (est : MatchingEstimator V) : Prop :=
  ∀ (A B : SimpleGraph V) (πR : V → V) (σR : V → Bool) (τ : Equiv.Perm V),
    FixesSeeds R τ → est A (B.comap τ.symm) πR σR = τ ∘ est A B πR σR

@[simp, grind =]
lemma isPermEquivariant_iff {V : Type*} (R : Finset V) (est : MatchingEstimator V) :
    IsPermEquivariant R est ↔
      ∀ (A B : SimpleGraph V) (πR : V → V) (σR : V → Bool) (τ : Equiv.Perm V),
        FixesSeeds R τ → est A (B.comap τ.symm) πR σR = τ ∘ est A B πR σR := Iff.rfl

/-- Community-label equivariance under relabeling `ℓ : Equiv.Perm Bool` of `σ_R`. -/
def IsLabelEquivariant {V : Type*} (est : MatchingEstimator V) : Prop :=
  ∀ (A B : SimpleGraph V) (πR : V → V) (σR : V → Bool) (ℓ : Equiv.Perm Bool),
    est A B πR (ℓ ∘ σR) = est A B πR σR

@[simp, grind =]
lemma isLabelEquivariant_iff {V : Type*} (est : MatchingEstimator V) :
    IsLabelEquivariant est ↔
      ∀ (A B : SimpleGraph V) (πR : V → V) (σR : V → Bool) (ℓ : Equiv.Perm Bool),
        est A B πR (ℓ ∘ σR) = est A B πR σR := Iff.rfl

/-- Full equivariance (both permutation and community-label equivariant). -/
def IsEquivariant {V : Type*} (R : Finset V) (est : MatchingEstimator V) : Prop :=
  IsPermEquivariant R est ∧ IsLabelEquivariant est

@[simp, grind =]
lemma isEquivariant_iff {V : Type*} (R : Finset V) (est : MatchingEstimator V) :
    IsEquivariant R est ↔ IsPermEquivariant R est ∧ IsLabelEquivariant est := Iff.rfl

end OverlapAndEquivariance

/-! ### 5. Seeded graph matching algorithms (Hungarian, Greedy, LP, and Frank–Wolfe) -/

section Algorithms

/-- Combines `πR` on `R` with an unrevealed bijection `πU : U ≃ unrevealedTarget R πR`. -/
def combineMatchings {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V) (πR : V → V)
    (πU : unrevealedSet R ≃ unrevealedTarget R πR) (u : V) : V :=
  if hu : u ∈ R then πR u else (πU ⟨u, (mem_unrevealedSet R u).mpr hu⟩).1

@[simp]
lemma combineMatchings_of_mem {V : Type*} [Fintype V] [DecidableEq V] {R : Finset V}
    {πR : V → V} (πU : unrevealedSet R ≃ unrevealedTarget R πR) {u : V} (hu : u ∈ R) :
    combineMatchings R πR πU u = πR u := by
  simp [combineMatchings, hu]

@[simp]
lemma combineMatchings_of_notMem {V : Type*} [Fintype V] [DecidableEq V] {R : Finset V}
    {πR : V → V} (πU : unrevealedSet R ≃ unrevealedTarget R πR) {u : V} (hu : u ∉ R) :
    combineMatchings R πR πU u = (πU ⟨u, (mem_unrevealedSet R u).mpr hu⟩).1 := by
  simp [combineMatchings, hu]

lemma extendsSeeds_combineMatchings {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V)
    (πR : V → V) (πU : unrevealedSet R ≃ unrevealedTarget R πR) :
    ExtendsSeeds R πR (combineMatchings R πR πU) := fun _ hr ↦
  combineMatchings_of_mem πU hr

lemma combineMatchings_bijective {V : Type*} [Fintype V] [DecidableEq V] {R : Finset V}
    {πR : V → V} (hinj : Set.InjOn πR R) (πU : unrevealedSet R ≃ unrevealedTarget R πR) :
    Function.Bijective (combineMatchings R πR πU) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun u₁ u₂ heq ↦ ?_, rfl⟩
  by_cases hu₁ : u₁ ∈ R <;> by_cases hu₂ : u₂ ∈ R
  · rw [combineMatchings_of_mem πU hu₁, combineMatchings_of_mem πU hu₂] at heq
    exact hinj hu₁ hu₂ heq
  · rw [combineMatchings_of_mem πU hu₁, combineMatchings_of_notMem πU hu₂] at heq
    have hmem := (mem_unrevealedTarget R πR _).mp
      (πU ⟨u₂, (mem_unrevealedSet R u₂).mpr hu₂⟩).2 u₁ hu₁
    exact absurd heq hmem
  · rw [combineMatchings_of_notMem πU hu₁, combineMatchings_of_mem πU hu₂] at heq
    have hmem := (mem_unrevealedTarget R πR _).mp
      (πU ⟨u₁, (mem_unrevealedSet R u₁).mpr hu₁⟩).2 u₂ hu₂
    exact absurd heq.symm hmem
  · rw [combineMatchings_of_notMem πU hu₁, combineMatchings_of_notMem πU hu₂] at heq
    have hsub : (⟨u₁, (mem_unrevealedSet R u₁).mpr hu₁⟩ : unrevealedSet R) =
        ⟨u₂, (mem_unrevealedSet R u₂).mpr hu₂⟩ :=
      πU.injective (Subtype.ext heq)
    exact congrArg Subtype.val hsub

/-- Bundles `combineMatchings` into an `Equiv.Perm V` when `πR` is injective on `R`. -/
noncomputable def combineMatchingPerm {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V)
    (πR : V → V) (hinj : Set.InjOn πR R) (πU : unrevealedSet R ≃ unrevealedTarget R πR) :
    Equiv.Perm V :=
  Equiv.ofBijective _ (combineMatchings_bijective hinj πU)

@[simp]
lemma combineMatchingPerm_apply {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V)
    (πR : V → V) (hinj : Set.InjOn πR R) (πU : unrevealedSet R ≃ unrevealedTarget R πR)
    (u : V) :
    combineMatchingPerm R πR hinj πU u = combineMatchings R πR πU u := rfl

lemma exists_unrevealed_equiv {V : Type*} [Fintype V] [DecidableEq V] {R : Finset V}
    {πR : V → V} (hinj : Set.InjOn πR R) :
    Nonempty (unrevealedSet R ≃ unrevealedTarget R πR) :=
  ⟨Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact (card_unrevealedTarget_eq_card_unrevealedSet hinj).symm)⟩

/-! #### Algorithm 1: Hungarian seeded matching -/

/-- An output `πhat` is a valid Hungarian matching output if it extends `πR` via an
unrevealed bijection maximizing total seed overlap score. -/
def IsHungarianOutput {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V)
    (A B : SimpleGraph V) (πR : V → V) (πhat : V → V) : Prop :=
  ∃ πU : unrevealedSet R ≃ unrevealedTarget R πR,
    πhat = combineMatchings R πR πU ∧
    BipartiteAssignment.IsMinWeightMatching (fun _ _ ↦ True)
      (fun (u : unrevealedSet R) (v : unrevealedTarget R πR) ↦
        -((overlapScore A B R πR u.1 v.1 : ℤ))) πU

lemma isHungarianOutput_iff_max_score {V : Type*} [Fintype V] [DecidableEq V] {R : Finset V}
    {A B : SimpleGraph V} {πR : V → V} {πhat : V → V} :
    IsHungarianOutput R A B πR πhat ↔
      ∃ πU : unrevealedSet R ≃ unrevealedTarget R πR,
        πhat = combineMatchings R πR πU ∧
        ∀ π' : unrevealedSet R ≃ unrevealedTarget R πR,
          ∑ u : unrevealedSet R, overlapScore A B R πR u.1 (π' u).1 ≤
            ∑ u : unrevealedSet R, overlapScore A B R πR u.1 (πU u).1 := by
  refine exists_congr fun πU ↦ and_congr_right fun _ ↦ ?_
  simp only [BipartiteAssignment.isMinWeightMatching_iff, BipartiteAssignment.isPerfectMatching_iff,
    BipartiteAssignment.matchingWeight_def, Finset.sum_neg_distrib, neg_le_neg_iff]
  constructor
  · intro ⟨_, h⟩ π'
    exact_mod_cast h π' (fun _ ↦ trivial)
  · intro h
    refine ⟨fun _ ↦ trivial, fun π' _ ↦ ?_⟩
    exact_mod_cast h π'

lemma exists_dualPotentials_isHungarianOutput {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {A B : SimpleGraph V} {πR : V → V} {πhat : V → V}
    (h : IsHungarianOutput R A B πR πhat) :
    ∃ (πU : unrevealedSet R ≃ unrevealedTarget R πR)
      (α : unrevealedSet R → ℚ) (β : unrevealedTarget R πR → ℚ),
      πhat = combineMatchings R πR πU ∧
      (∀ u v, α u + β v ≤ -((overlapScore A B R πR u.1 v.1 : ℚ))) ∧
      (∀ u, α u + β (πU u) = -((overlapScore A B R πR u.1 (πU u).1 : ℚ))) := by
  rcases h with ⟨πU, rfl, hmin⟩
  have hminQ : BipartiteAssignment.IsMinWeightMatching (fun _ _ ↦ True)
      (fun (u : unrevealedSet R) (v : unrevealedTarget R πR) ↦
        -((overlapScore A B R πR u.1 v.1 : ℚ))) πU := by
    refine ⟨fun _ ↦ trivial, fun π' _ ↦ ?_⟩
    have hZ := hmin.2 π' (fun _ ↦ trivial)
    simp only [BipartiteAssignment.matchingWeight_def, Finset.sum_neg_distrib, neg_le_neg_iff]
      at hZ ⊢
    exact_mod_cast hZ
  obtain ⟨α, β, hdual, hslack, _⟩ :=
    BipartiteAssignment.exists_dualPotentials_of_isMinWeightMatching hminQ
  exact ⟨πU, α, β, rfl, fun u v ↦ hdual u v trivial, hslack⟩

/-- Concrete Hungarian matching estimator for Algorithm 1. -/
noncomputable def hungarianEstimator {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) : MatchingEstimator V := fun A B πR _ ↦ by
  classical
  exact if hinj : Set.InjOn πR R then
    let hex : ∃ m : unrevealedSet R ≃ unrevealedTarget R πR,
        BipartiteAssignment.IsPerfectMatching (fun _ _ ↦ True) m :=
      let ⟨m⟩ := exists_unrevealed_equiv hinj; ⟨m, fun _ ↦ trivial⟩
    combineMatchings R πR (Classical.choose
      (BipartiteAssignment.exists_isMinWeightMatching_of_exists
        (fun (u : unrevealedSet R) (v : unrevealedTarget R πR) ↦
          -((overlapScore A B R πR u.1 v.1 : ℤ))) hex))
  else id

lemma isHungarianOutput_hungarianEstimator {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} (A B : SimpleGraph V) {πR : V → V} (hinj : Set.InjOn πR R)
    (σR : V → Bool) :
    IsHungarianOutput R A B πR (hungarianEstimator R A B πR σR) := by
  classical
  let hex : ∃ m : unrevealedSet R ≃ unrevealedTarget R πR,
      BipartiteAssignment.IsPerfectMatching (fun _ _ ↦ True) m :=
    let ⟨m⟩ := exists_unrevealed_equiv hinj; ⟨m, fun _ ↦ trivial⟩
  have hdef : hungarianEstimator R A B πR σR = combineMatchings R πR (Classical.choose
      (BipartiteAssignment.exists_isMinWeightMatching_of_exists
        (fun (u : unrevealedSet R) (v : unrevealedTarget R πR) ↦
          -((overlapScore A B R πR u.1 v.1 : ℤ))) hex)) := by
    simp [hungarianEstimator, hinj]
  rw [hdef]
  exact ⟨_, rfl, Classical.choose_spec (BipartiteAssignment.exists_isMinWeightMatching_of_exists
    (fun (u : unrevealedSet R) (v : unrevealedTarget R πR) ↦
      -((overlapScore A B R πR u.1 v.1 : ℤ))) hex)⟩

lemma hungarianEstimator_extendsSeeds {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} (A B : SimpleGraph V) {πR : V → V} (hinj : Set.InjOn πR R)
    (σR : V → Bool) :
    ExtendsSeeds R πR (hungarianEstimator R A B πR σR) := by
  rcases isHungarianOutput_hungarianEstimator A B hinj σR with ⟨πU, h, _⟩
  rw [h]; exact extendsSeeds_combineMatchings R πR πU

lemma hungarianEstimator_bijective {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} (A B : SimpleGraph V) {πR : V → V} (hinj : Set.InjOn πR R)
    (σR : V → Bool) :
    Function.Bijective (hungarianEstimator R A B πR σR) := by
  rcases isHungarianOutput_hungarianEstimator A B hinj σR with ⟨πU, h, _⟩
  rw [h]; exact combineMatchings_bijective hinj πU

lemma isLabelEquivariant_hungarianEstimator {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) : IsLabelEquivariant (hungarianEstimator R) := by
  intro _ _ _ _ _; rfl

lemma isHungarianOutput_permEquivariant {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {A B : SimpleGraph V} {πR : V → V} {πhat : V → V}
    (h : IsHungarianOutput R A B πR πhat) {τ : Equiv.Perm V}
    (hτ : FixesSeeds R τ) (hRmap : ∀ r ∈ R, πR r ∈ R) :
    IsHungarianOutput R A (B.comap τ.symm) πR (τ ∘ πhat) := by
  rw [isHungarianOutput_iff_max_score] at h ⊢
  rcases h with ⟨πU, rfl, hmax⟩
  have hτ_img : ∀ r ∈ R, τ (πR r) = πR r := fun r hr ↦ hτ (πR r) (hRmap r hr)
  let τT : unrevealedTarget R πR ≃ unrevealedTarget R πR :=
    { toFun := fun v ↦ ⟨τ v.1, by
        rw [mem_unrevealedTarget]
        intro r hr heq
        exact (mem_unrevealedTarget R πR v.1).mp v.2 r hr
          (τ.injective ((hτ_img r hr).trans heq))⟩
      invFun := fun v ↦ ⟨τ.symm v.1, by
        rw [mem_unrevealedTarget]
        intro r hr heq
        have hsym : τ.symm (πR r) = πR r := (Equiv.symm_apply_eq τ).mpr (hτ_img r hr).symm
        exact (mem_unrevealedTarget R πR v.1).mp v.2 r hr
          (τ.symm.injective (hsym.trans heq))⟩
      left_inv := fun v ↦ Subtype.ext (τ.symm_apply_apply v.1)
      right_inv := fun v ↦ Subtype.ext (τ.apply_symm_apply v.1) }
  refine ⟨πU.trans τT, ?_, fun π' ↦ ?_⟩
  · ext u
    by_cases hu : u ∈ R
    · simp [hu, hτ_img u hu]
    · simp [hu, τT]
  · have hsum_π' :
        ∑ u : unrevealedSet R, overlapScore A (B.comap τ.symm) R πR u.1 (π' u).1 =
          ∑ u : unrevealedSet R, overlapScore A B R πR u.1 ((π'.trans τT.symm) u).1 :=
      Finset.sum_congr rfl fun u _ ↦ overlapScore_comap_symm A B R πR τ hτ_img u.1 (π' u).1
    have hsum_πU :
        ∑ u : unrevealedSet R, overlapScore A (B.comap τ.symm) R πR u.1 ((πU.trans τT) u).1 =
          ∑ u : unrevealedSet R, overlapScore A B R πR u.1 (πU u).1 :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [overlapScore_comap_symm A B R πR τ hτ_img]
        simp [τT]
    rw [hsum_π', hsum_πU]
    exact hmax (π'.trans τT.symm)

end Algorithms

end Papers.arxiv_2602_06832
