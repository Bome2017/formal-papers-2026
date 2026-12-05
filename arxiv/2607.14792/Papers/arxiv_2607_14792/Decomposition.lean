module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan, "On the degree distribution of
   large tentacular Bienaymé-Galton-Watson trees", arXiv:2607.14792,
   https://arxiv.org/abs/2607.14792v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14792.Defs
public import PaperLib.Probability.BranchingProcess.OrderedTreeLukasiewicz
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.List.Rotate
import Mathlib.Probability.Independence.InfinitePi

/-!
# Łukasiewicz Walk Coding, Cycle Lemma, and Conditioned Tree Decomposition

Formalizes Section 2.2 of `arXiv:2607.14792v1` and the conditional expectation and degree-event
bridge identities used in Sections 3 and 4.

## Main declarations

- `Papers.arxiv_2607_14792.partialSumWalk`, `Papers.arxiv_2607_14792.treeStepsEquiv`,
  `Papers.arxiv_2607_14792.gwTreeWeight_eq_prod_stepLaw`,
  `Papers.arxiv_2607_14792.condBGWSize_map_bgwWalk_eq`,
  `Papers.arxiv_2607_14792.propcodingluka`: Łukasiewicz walk coding of BGW trees.
- `Papers.arxiv_2607_14792.consequencecyclelemma_pi`,
  `Papers.arxiv_2607_14792.consequencecyclelemma`: Kemperman cycle-lemma identity.
- `Papers.arxiv_2607_14792.nonLeafTuple`, `Papers.arxiv_2607_14792.classiquedecomposition_pi`,
  `Papers.arxiv_2607_14792.classiquedecomposition`: removal of `-1` steps and reduction to
  nonnegative-increment walks.
- `Papers.arxiv_2607_14792.bgwSizeLeavesEvent_prob_eq`,
  `Papers.arxiv_2607_14792.eventually_bgwSizeLeavesEvent_pos`: exact leaf-size probability and
  eventual non-degeneracy.
- `Papers.arxiv_2607_14792.condBGWMeasure_integral_descFactorial_treePhi`,
  `Papers.arxiv_2607_14792.condBGWMeasure_integral_treePhi`,
  `Papers.arxiv_2607_14792.condBGWMeasure_integral_treePhi_sq`,
  `Papers.arxiv_2607_14792.condBGWMeasure_treeDegMax_le_eq`,
  `Papers.arxiv_2607_14792.condBGWMeasure_treePhi_eq_and_treeDegMax_le_eq`: exact conditional
  formulas for Sections 3 and 4.

## Source correspondence

- `main.tex` (`arXiv:2607.14792v1`): Section 2.2 and Sections 3–4 (`\eqref{espcond}`,
  `\eqref{eqdegmaxR}`, `\eqref{eqdegRm}`,
  `\eqref{espcarré}`, `\eqref{eqesp_r}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_14792

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Łukasiewicz walk coding and BGW measure correspondence -/

section WalkCoding

/-- Partial-sum walk $S(k) = \sum_{j=0}^{k-1} x_j$ of $x : \mathrm{Fin}\;n \to \mathbb{Z}$. -/
def partialSumWalk {n : ℕ} (x : Fin n → ℤ) (k : Fin (n + 1)) : ℤ :=
  ∑ j : Fin k.1, x ⟨j.1, lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp k.isLt)⟩

theorem partialSumWalk_def {n : ℕ} (x : Fin n → ℤ) (k : Fin (n + 1)) :
    partialSumWalk x k =
      ∑ j : Fin k.1, x ⟨j.1, lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp k.isLt)⟩ := by rfl

@[simp, grind =]
theorem partialSumWalk_zero {n : ℕ} (x : Fin n → ℤ) : partialSumWalk x 0 = 0 := by
  rw [partialSumWalk_def]; exact Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j

@[simp, grind =]
theorem partialSumWalk_last {n : ℕ} (x : Fin n → ℤ) :
    partialSumWalk x (Fin.last n) = ∑ i : Fin n, x i := by rw [partialSumWalk_def]; rfl

theorem partialSumWalk_succ {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    partialSumWalk x i.succ = partialSumWalk x i.castSucc + x i := by
  simp only [partialSumWalk_def, Fin.val_succ, Fin.val_castSucc]; rw [Fin.sum_univ_castSucc]; rfl

@[simp, grind =]
theorem partialSumWalk_sub {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    partialSumWalk x i.succ - partialSumWalk x i.castSucc = x i := by rw [partialSumWalk_succ]; ring

theorem cyclicShiftWalk_eq_partialSumWalk {n : ℕ} (r : Fin n) (x : Fin n → ℤ) :
    cyclicShiftWalk r x = partialSumWalk (cyclicShiftTuple r x) := by
  ext k; induction k using Fin.inductionOn with
  | zero => simp
  | succ i ih =>
    linarith [cyclicShiftWalk_sub r x i, partialSumWalk_sub (cyclicShiftTuple r x) i]

/-- Increment tuple $x_i = f(i + 1) - f(i)$ extracted from
$f : \mathrm{Fin}(n + 1) \to \mathbb{Z}$. -/
def stepsOfWalk {n : ℕ} (f : Fin (n + 1) → ℤ) (i : Fin n) : ℤ := f i.succ - f i.castSucc

theorem stepsOfWalk_def {n : ℕ} (f : Fin (n + 1) → ℤ) :
    stepsOfWalk f = fun i : Fin n ↦ f i.succ - f i.castSucc := by rfl

@[simp, grind =]
theorem stepsOfWalk_apply {n : ℕ} (f : Fin (n + 1) → ℤ) (i : Fin n) :
    stepsOfWalk f i = f i.succ - f i.castSucc := by rfl

@[simp, grind =]
theorem stepsOfWalk_partialSumWalk {n : ℕ} (x : Fin n → ℤ) :
    stepsOfWalk (partialSumWalk x) = x := by ext i; simp

theorem partialSumWalk_stepsOfWalk {n : ℕ} {f : Fin (n + 1) → ℤ} (hf0 : f 0 = 0) :
    partialSumWalk (stepsOfWalk f) = f := by
  ext k; induction k using Fin.inductionOn with
  | zero => simpa using hf0.symm
  | succ i ih =>
    have hsub := partialSumWalk_sub (stepsOfWalk f) i; rw [ih, stepsOfWalk_apply] at hsub; linarith

/-- Equivalence between Łukasiewicz walk paths of length $n$ and step tuples $x : \mathrm{Fin}\;n
\to \mathbb{Z}$ whose partial-sum walk is a Łukasiewicz walk path. -/
def walkPathEquivSteps (n : ℕ) :
    {f : Fin (n + 1) → ℤ // IsLukasiewiczWalkPath f} ≃
      {x : Fin n → ℤ // IsLukasiewiczWalkPath (partialSumWalk x)} where
  toFun f := ⟨stepsOfWalk f.1, by rw [partialSumWalk_stepsOfWalk f.2.1]; exact f.2⟩
  invFun x := ⟨partialSumWalk x.1, x.2⟩
  left_inv f := Subtype.ext (partialSumWalk_stepsOfWalk f.2.1)
  right_inv x := Subtype.ext (stepsOfWalk_partialSumWalk x.1)

@[simp, grind =]
theorem walkPathEquivSteps_apply {n : ℕ}
    (f : {f : Fin (n + 1) → ℤ // IsLukasiewiczWalkPath f}) :
    (walkPathEquivSteps n f).1 = stepsOfWalk f.1 := by rfl

@[simp, grind =]
theorem walkPathEquivSteps_symm_apply {n : ℕ}
    (x : {x : Fin n → ℤ // IsLukasiewiczWalkPath (partialSumWalk x)}) :
    ((walkPathEquivSteps n).symm x).1 = partialSumWalk x.1 := by rfl

/-- Bijection between finite rooted ordered trees of size $n$ and Łukasiewicz step tuples
$x : \mathrm{Fin}\;n \to \mathbb{Z}$ with `IsLukasiewiczWalkPath (partialSumWalk x)`. -/
def treeStepsEquiv (n : ℕ) :
    {V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n} ≃
      {x : Fin n → ℤ // IsLukasiewiczWalkPath (partialSumWalk x)} :=
  (orderedTreeLukasiewiczEquiv n).trans (walkPathEquivSteps n)

@[simp, grind =]
theorem treeStepsEquiv_apply {n : ℕ}
    (V : {V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n}) :
    (treeStepsEquiv n V).1 = stepsOfWalk (orderedTreeLukasiewiczEquiv n V).1 := by rfl

@[simp, grind =]
theorem treeStepsEquiv_symm_apply {n : ℕ}
    (x : {x : Fin n → ℤ // IsLukasiewiczWalkPath (partialSumWalk x)}) :
    orderedTreeLukasiewiczEquiv n ((treeStepsEquiv n).symm x) =
      (walkPathEquivSteps n).symm x := by simp [treeStepsEquiv]

theorem treeDegreeCount_zero_eq_card_neg_one_steps (n : ℕ)
    (V : {V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n}) :
    treeDegreeCount 0 V.1 = #{i : Fin n | (treeStepsEquiv n V).1 i = -1} :=
  treeDegreeCount_zero_eq_card_neg_one n V

theorem treeDegreeCount_succ_eq_card_steps (n d : ℕ)
    (V : {V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n}) :
    treeDegreeCount (d + 1) V.1 = #{i : Fin n | (treeStepsEquiv n V).1 i = (d : ℤ)} :=
  treeDegreeCount_succ_eq_card_step n d V

theorem treeMaxOutdegree_le_iff_steps_le (n d : ℕ)
    (V : {V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n}) :
    treeMaxOutdegree V.1 ≤ d ↔ ∀ i : Fin n, (treeStepsEquiv n V).1 i ≤ (d : ℤ) - 1 :=
  treeMaxOutdegree_le_iff_steps n d V

/-- Factorization of `ProbabilityTheory.gwTreeWeight` along the Łukasiewicz step tuple
associated with $V$ by `Papers.arxiv_2607_14792.treeStepsEquiv`. -/
theorem gwTreeWeight_eq_prod_stepLaw (μ : Measure ℕ) {n : ℕ}
    (V : {V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n}) :
    gwTreeWeight μ V.1 = ∏ i : Fin n, (stepLaw μ).real {(treeStepsEquiv n V).1 i} := by
  classical
  have hV_off_lt : ∀ u ∈ V.1, treeOffspringCount V.1 u < n + 1 := fun u hu ↦ by
    have hle := Finset.single_le_sum (f := treeOffspringCount V.1) (fun _ _ ↦ Nat.zero_le _) hu
    rw [V.2.1.sum_treeOffspringCount_eq_card_sub_one, V.2.2] at hle; omega
  have hx_le : ∀ i : Fin n, (treeStepsEquiv n V).1 i ≤ (n : ℤ) - 1 :=
    (treeMaxOutdegree_le_iff_steps_le n n V).mp
      ((V.2.1.treeMaxOutdegree_le_iff n).mpr fun u hu ↦ Nat.lt_succ_iff.mp (hV_off_lt u hu))
  have hx_ge : ∀ i : Fin n, -1 ≤ (treeStepsEquiv n V).1 i := fun i ↦ by
    have h := (treeStepsEquiv n V).2.2.2.2 i; rwa [partialSumWalk_sub] at h
  have hcard_fiber : ∀ m ∈ Finset.range (n + 1),
      #{i : Fin n | ((treeStepsEquiv n V).1 i + 1).toNat = m} = treeDegreeCount m V.1 :=
    fun m _ ↦ by cases m with
    | zero =>
      rw [treeDegreeCount_zero_eq_card_neg_one_steps]; congr 1; ext i
      have := hx_ge i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    | succ d =>
      rw [treeDegreeCount_succ_eq_card_steps]; congr 1; ext i
      have := hx_ge i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hlhs : gwTreeWeight μ V.1 =
      ∏ m ∈ Finset.range (n + 1), (μ.real {m}) ^ (treeDegreeCount m V.1) := by
    rw [gwTreeWeight_apply, ← Finset.prod_fiberwise_of_maps_to
      (g := treeOffspringCount V.1) (t := Finset.range (n + 1))
      (fun u hu ↦ Finset.mem_range.mpr (hV_off_lt u hu))]
    exact Finset.prod_congr rfl fun m _ ↦ by
      rw [Finset.prod_congr rfl (fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]),
        Finset.prod_const, treeDegreeCount_apply]
  have hstep : ∀ i : Fin n,
      (stepLaw μ).real {(treeStepsEquiv n V).1 i} =
        μ.real {((treeStepsEquiv n V).1 i + 1).toNat} := fun i ↦ by
    rw [stepLaw_real_singleton, ite_eq_left (hx_ge i)]
  have hrhs : (∏ i : Fin n, (stepLaw μ).real {(treeStepsEquiv n V).1 i}) =
      ∏ m ∈ Finset.range (n + 1), (μ.real {m}) ^ (treeDegreeCount m V.1) := by
    simp_rw [hstep]
    rw [← Finset.prod_fiberwise_of_maps_to
      (g := fun i : Fin n ↦ ((treeStepsEquiv n V).1 i + 1).toNat) (t := Finset.range (n + 1))
      (fun i _ ↦ Finset.mem_range.mpr (by have := hx_ge i; have := hx_le i; omega))]
    exact Finset.prod_congr rfl fun m hm ↦ by
      rw [Finset.prod_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
        Finset.prod_const, hcard_fiber m hm]
  exact hlhs.trans hrhs.symm

instance instFiniteTreesOfSizeSubtype (n : ℕ) :
    Finite {V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n} := by
  by_cases hn : 1 ≤ n
  · exact Finite.of_equiv (LukasiewiczPath (n - 1))
      ((orderedTreeLukasiewiczEquiv n).trans (lukasiewiczWalkPathEquivLukasiewiczPath hn)).symm
  · have hn0 : n = 0 := by omega
    subst hn0
    have : IsEmpty {V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = 0} :=
      ⟨fun V ↦ V.2.1.card_pos.ne' V.2.2⟩
    infer_instance

theorem finite_treesOfSize (n : ℕ) : (treesOfSize n).Finite := by
  have himg : treesOfSize n = Subtype.val ''
      (Set.univ : Set {V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n}) := by
    ext V; simp only [mem_treesOfSize_iff, Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨hV, hn⟩ ↦ ⟨V, ⟨hV, hn⟩, rfl⟩, fun ⟨_, ⟨hV, hn⟩, h⟩ ↦ h ▸ ⟨hV, hn⟩⟩
  rw [himg]; exact Set.toFinite _

theorem finite_treesOfSizeLeaves (n m : ℕ) : (treesOfSizeLeaves n m).Finite :=
  (finite_treesOfSize n).subset fun _ hV ↦
    let h := mem_treesOfSizeLeaves_iff.mp hV; mem_treesOfSize_iff.mpr ⟨h.1, h.2.1⟩

theorem finite_isLukasiewiczWalkPath_steps (n : ℕ) :
    {x : Fin n → ℤ | IsLukasiewiczWalkPath (partialSumWalk x)}.Finite := by
  have : Finite {x : Fin n → ℤ // IsLukasiewiczWalkPath (partialSumWalk x)} :=
    Finite.of_equiv _ (treeStepsEquiv n)
  rw [show {x : Fin n → ℤ | IsLukasiewiczWalkPath (partialSumWalk x)} = Subtype.val ''
    (Set.univ : Set {x : Fin n → ℤ // IsLukasiewiczWalkPath (partialSumWalk x)}) by ext x; simp]
  exact Set.toFinite _

theorem finite_isLukasiewiczWalkPath (n : ℕ) :
    {f : Fin (n + 1) → ℤ | IsLukasiewiczWalkPath f}.Finite := by
  have himg : {f : Fin (n + 1) → ℤ | IsLukasiewiczWalkPath f} =
      partialSumWalk '' {x : Fin n → ℤ | IsLukasiewiczWalkPath (partialSumWalk x)} := by
    ext f; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun hf ↦ ⟨stepsOfWalk f, by rwa [partialSumWalk_stepsOfWalk hf.1],
      partialSumWalk_stepsOfWalk hf.1⟩, by rintro ⟨x, hx, rfl⟩; exact hx⟩
  rw [himg]; exact (finite_isLukasiewiczWalkPath_steps n).image _

/-- The Łukasiewicz walk $W(T(\omega))$ of length $n$ associated with $\omega \in \mathrm{BGWSpace}$
when $T(\omega) \in \mathbb{T}_n$, and $0$ otherwise. -/
noncomputable def bgwWalk (n : ℕ) (ω : BGWSpace) : Fin (n + 1) → ℤ := by
  classical
  exact if h : ∃ V : Finset (List ℕ),
      IsRootedOrderedTree V ∧ V.card = n ∧ bgwTree ω = (V : Set (List ℕ)) then
    (orderedTreeLukasiewiczEquiv n ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩).1
  else 0

theorem bgwWalk_eq_of_aliveSet {n : ℕ} {ω : BGWSpace} {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) (hn : V.card = n) (hω : bgwTree ω = (V : Set (List ℕ))) :
    bgwWalk n ω = (orderedTreeLukasiewiczEquiv n ⟨V, hV, hn⟩).1 := by
  classical
  simp only [bgwWalk]; split_ifs with h
  · congr 2; exact Subtype.ext (Finset.coe_injective (h.choose_spec.2.2.symm.trans hω))
  · exact absurd ⟨V, hV, hn, hω⟩ h

private lemma isLukasiewiczWalkPath_ne_zero {n : ℕ} {f : Fin (n + 1) → ℤ}
    (hf : IsLukasiewiczWalkPath f) : f ≠ 0 := fun h0 ↦ by
  have hlast := hf.2.1; simp [h0] at hlast

/-- Product measurability of `Papers.arxiv_2607_14792.bgwWalk` $n$ on
`Papers.arxiv_2607_14792.BGWSpace`. -/
@[fun_prop]
theorem measurable_bgwWalk (n : ℕ) : Measurable (bgwWalk n) := by
  classical
  refine measurable_to_countable' fun f ↦ ?_
  by_cases hf : IsLukasiewiczWalkPath f
  · let V := (orderedTreeLukasiewiczEquiv n).symm ⟨f, hf⟩
    have hfib : bgwWalk n ⁻¹' {f} = {ω : BGWSpace | bgwTree ω = (V.1 : Set (List ℕ))} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      refine ⟨fun hwalk ↦ ?_, fun hω ↦ ?_⟩
      · simp only [bgwWalk] at hwalk; split_ifs at hwalk with hex
        · have hVeq : (⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1⟩ :
              {W : Finset (List ℕ) // IsRootedOrderedTree W ∧ W.card = n}) = V :=
            (orderedTreeLukasiewiczEquiv n).eq_symm_apply.mpr (Subtype.ext hwalk)
          exact hVeq ▸ hex.choose_spec.2.2
        · exact absurd (hwalk.symm ▸ hf) (fun h0 ↦ isLukasiewiczWalkPath_ne_zero h0 rfl)
      · rw [bgwWalk_eq_of_aliveSet V.2.1 V.2.2 hω]
        exact congrArg Subtype.val ((orderedTreeLukasiewiczEquiv n).apply_symm_apply ⟨f, hf⟩)
    rw [hfib]; exact measurableSet_bgwTree_eq V.1
  · by_cases hf0 : f = 0
    · subst hf0
      have hfib : bgwWalk n ⁻¹' {0} = (bgwSizeEvent n)ᶜ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
          mem_bgwSizeEvent_iff, mem_treesOfSize_iff, not_exists, not_and]
        refine ⟨fun hwalk V ⟨hV, hn⟩ hω ↦ ?_, fun hno ↦ ?_⟩
        · rw [bgwWalk_eq_of_aliveSet hV hn hω] at hwalk
          exact isLukasiewiczWalkPath_ne_zero (orderedTreeLukasiewiczEquiv n ⟨V, hV, hn⟩).2 hwalk
        · simp only [bgwWalk]; split_ifs with hex
          · exact absurd hex.choose_spec.2.2
              (hno hex.choose ⟨hex.choose_spec.1, hex.choose_spec.2.1⟩)
          · rfl
      rw [hfib]; exact (measurableSet_bgwSizeEvent n).compl
    · have hfib : bgwWalk n ⁻¹' {f} = ∅ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, bgwWalk]
        split_ifs with hex
        · exact fun hwalk ↦ hf (hwalk ▸ (orderedTreeLukasiewiczEquiv n _).2)
        · exact fun hwalk ↦ hf0 hwalk.symm
      rw [hfib]; exact MeasurableSet.empty

private lemma partialSumWalk_preimage_singleton {n : ℕ} {f : Fin (n + 1) → ℤ}
    (hf0 : f 0 = 0) : partialSumWalk ⁻¹' {f} = {stepsOfWalk f} := by
  ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun hx ↦ hx ▸ (stepsOfWalk_partialSumWalk x).symm,
    fun hx ↦ hx ▸ partialSumWalk_stepsOfWalk hf0⟩

/-- General expectation transfer from `bgwSizeEvent n` under `bgwMeasure μ` to
`IsLukasiewiczWalkPath (partialSumWalk x)` under `Measure.pi (fun _ : Fin n ↦ stepLaw μ)`. -/
theorem integral_indicator_bgwSizeEvent_eq_pi (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ)
    (gTree : BGWSpace → ℝ) (gSteps : (Fin n → ℤ) → ℝ)
    (hmatch : ∀ (V : Finset (List ℕ)) (hV : IsRootedOrderedTree V) (hn : V.card = n)
      (ω : BGWSpace), bgwTree ω = (V : Set (List ℕ)) →
        gTree ω = gSteps (treeStepsEquiv n ⟨V, hV, hn⟩).1) :
    ∫ ω, (bgwSizeEvent n).indicator gTree ω ∂(bgwMeasure μ) =
      ∫ x, ({x : Fin n → ℤ | IsLukasiewiczWalkPath (partialSumWalk x)}).indicator gSteps x
        ∂(Measure.pi fun _ : Fin n ↦ stepLaw μ) := by
  classical
  let T : Finset {V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n} :=
    Set.Finite.toFinset Set.finite_univ
  have hS_ind : ∀ ω : BGWSpace, (bgwSizeEvent n).indicator gTree ω =
      ∑ V ∈ T, ({ω' : BGWSpace | bgwTree ω' = (V.1 : Set (List ℕ))}).indicator
        (fun _ ↦ gSteps (treeStepsEquiv n V).1) ω := by
    intro ω; by_cases hω : ω ∈ bgwSizeEvent n
    · obtain ⟨V, hVmem, htree⟩ := mem_bgwSizeEvent_iff.mp hω
      obtain ⟨hV, hn⟩ := mem_treesOfSize_iff.mp hVmem
      let V' : {U : Finset (List ℕ) // IsRootedOrderedTree U ∧ U.card = n} := ⟨V, hV, hn⟩
      rw [Set.indicator_of_mem hω, hmatch V hV hn ω htree,
        Finset.sum_eq_single V' (fun W _ hWV ↦ Set.indicator_of_notMem
          (fun (hW : bgwTree ω = (W.1 : Set (List ℕ))) ↦
            hWV (Subtype.ext (Finset.coe_injective (hW.symm.trans htree)))) _)
          (fun hnot ↦ absurd (by simp [T] : V' ∈ T) hnot), Set.indicator_of_mem htree]
    · rw [Set.indicator_of_notMem hω]; symm
      exact Finset.sum_eq_zero fun V _ ↦ Set.indicator_of_notMem (fun hV ↦ hω
        (mem_bgwSizeEvent_iff.mpr ⟨V.1, mem_treesOfSize_iff.mpr ⟨V.2.1, V.2.2⟩, hV⟩)) _
  have hL_ind : ∀ x : Fin n → ℤ,
      ({x : Fin n → ℤ | IsLukasiewiczWalkPath (partialSumWalk x)}).indicator gSteps x =
        ∑ V ∈ T, ({(treeStepsEquiv n V).1} : Set (Fin n → ℤ)).indicator
          (fun _ ↦ gSteps (treeStepsEquiv n V).1) x := by
    intro x; by_cases hx : IsLukasiewiczWalkPath (partialSumWalk x)
    · let V := (treeStepsEquiv n).symm ⟨x, hx⟩
      have hxV : x = (treeStepsEquiv n V).1 :=
        (congrArg Subtype.val ((treeStepsEquiv n).apply_symm_apply ⟨x, hx⟩)).symm
      rw [Set.indicator_of_mem hx, Finset.sum_eq_single V
        (fun W _ hWV ↦ Set.indicator_of_notMem (fun hW ↦ hWV
          ((treeStepsEquiv n).symm_apply_eq.mpr
            (Subtype.ext (Set.mem_singleton_iff.mp hW))).symm) _)
        (fun hnot ↦ absurd (by simp [T] : V ∈ T) hnot),
        Set.indicator_of_mem (Set.mem_singleton_iff.mp hxV), hxV]
    · rw [Set.indicator_of_notMem hx]; symm
      refine Finset.sum_eq_zero fun V _ ↦ Set.indicator_of_notMem (fun hV ↦ hx ?_) _
      rw [Set.mem_singleton_iff.mp hV]; exact (treeStepsEquiv n V).2
  simp_rw [hS_ind, hL_ind]
  rw [integral_finsetSum T
      (fun V _ ↦ (integrable_const _).indicator (measurableSet_bgwTree_eq V.1)),
    integral_finsetSum T (fun _ _ ↦ (integrable_const _).indicator (measurableSet_singleton _))]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_bgwTree_eq V.1),
    integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul, smul_eq_mul,
    bgwMeasure_real_aliveSet_eq_gwTreeWeight μ V.2.1, gwTreeWeight_eq_prod_stepLaw μ V]
  congr 1; rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]; rfl

private lemma bgwMeasure_bgwSizeEvent_eq_pi (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    bgwMeasure μ (bgwSizeEvent n) =
      (Measure.pi fun _ : Fin n ↦ stepLaw μ)
        {x : Fin n → ℤ | IsLukasiewiczWalkPath (partialSumWalk x)} := by
  have h1 := integral_indicator_bgwSizeEvent_eq_pi μ n (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ _ _ _ ↦ rfl)
  rw [integral_indicator_const 1 (measurableSet_bgwSizeEvent n),
    integral_indicator_const 1 (measurableSet_setOfPred.mpr (measurable_of_countable _)),
    smul_eq_mul, mul_one, smul_eq_mul, mul_one] at h1
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
    ← ENNReal.ofReal_toReal (a := (Measure.pi _) _) (measure_ne_top _ _)]
  exact congrArg ENNReal.ofReal h1

/-- **Łukasiewicz walk coding of conditioned BGW trees**: `bgwWalk n` under
`(bgwMeasure μ)[|bgwSizeEvent n]` has the exact distribution of `partialSumWalk` with i.i.d.
`stepLaw μ` increments conditioned on `IsLukasiewiczWalkPath`. -/
theorem condBGWSize_map_bgwWalk_eq (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    ((bgwMeasure μ)[|bgwSizeEvent n]).map (bgwWalk n) =
      ((Measure.pi fun _ : Fin n ↦ stepLaw μ).map
        partialSumWalk)[|{f : Fin (n + 1) → ℤ | IsLukasiewiczWalkPath f}] := by
  refine Measure.ext_of_singleton fun f ↦ ?_
  rw [Measure.map_apply (measurable_bgwWalk n) (measurableSet_singleton f),
    cond_apply (measurableSet_bgwSizeEvent n),
    cond_apply (measurableSet_setOfPred.mpr (measurable_of_countable _)),
    Measure.map_apply (measurable_of_countable _)
      (measurableSet_setOfPred.mpr (measurable_of_countable _)),
    Measure.map_apply (measurable_of_countable _)
      ((measurableSet_setOfPred.mpr (measurable_of_countable _)).inter (measurableSet_singleton f)),
    bgwMeasure_bgwSizeEvent_eq_pi μ n]
  by_cases hf : IsLukasiewiczWalkPath f
  · let V := (orderedTreeLukasiewiczEquiv n).symm ⟨f, hf⟩
    have hinter_bgw : bgwSizeEvent n ∩ bgwWalk n ⁻¹' {f} =
        {ω : BGWSpace | bgwTree ω = (V.1 : Set (List ℕ))} := by
      ext ω; simp only [Set.mem_inter_iff, mem_bgwSizeEvent_iff, mem_treesOfSize_iff,
        Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨⟨W, ⟨hW, hnW⟩, hωW⟩, hwalk⟩ ↦ ?_, fun hω ↦ ⟨⟨V.1, ⟨V.2.1, V.2.2⟩, hω⟩, ?_⟩⟩
      · rw [bgwWalk_eq_of_aliveSet hW hnW hωW] at hwalk
        have hWV : (⟨W, hW, hnW⟩ :
            {U : Finset (List ℕ) // IsRootedOrderedTree U ∧ U.card = n}) = V :=
          (orderedTreeLukasiewiczEquiv n).eq_symm_apply.mpr (Subtype.ext hwalk)
        rwa [← hWV]
      · rw [bgwWalk_eq_of_aliveSet V.2.1 V.2.2 hω]
        exact congrArg Subtype.val ((orderedTreeLukasiewiczEquiv n).apply_symm_apply ⟨f, hf⟩)
    have hinter_pi :
        partialSumWalk ⁻¹' ({g | IsLukasiewiczWalkPath g} ∩ {f}) = {stepsOfWalk f} := by
      rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hf),
        partialSumWalk_preimage_singleton hf.1]
    have hw := bgwMeasure_real_aliveSet_eq_gwTreeWeight μ V.2.1; rw [Measure.real] at hw
    have hbgw_num : bgwMeasure μ {ω : BGWSpace | bgwTree ω = (V.1 : Set (List ℕ))} =
        ENNReal.ofReal (gwTreeWeight μ V.1) := by
      rw [← hw, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hpi_num : (Measure.pi fun _ : Fin n ↦ stepLaw μ) {stepsOfWalk f} =
        ENNReal.ofReal (gwTreeWeight μ V.1) := by
      have hstep_eq : stepsOfWalk f = (treeStepsEquiv n V).1 := by
        simp only [treeStepsEquiv_apply, V, Equiv.apply_symm_apply]
      rw [hstep_eq, Measure.pi_singleton, gwTreeWeight_eq_prod_stepLaw μ V,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hinter_bgw, hinter_pi, hbgw_num, hpi_num]; rfl
  · have hemp_bgw : bgwSizeEvent n ∩ bgwWalk n ⁻¹' {f} = ∅ := by
      ext ω; simp only [Set.mem_inter_iff, mem_bgwSizeEvent_iff, mem_treesOfSize_iff,
        Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨V, ⟨hV, hn⟩, hω⟩ hwalk
      rw [bgwWalk_eq_of_aliveSet hV hn hω] at hwalk
      exact hf (hwalk ▸ (orderedTreeLukasiewiczEquiv n ⟨V, hV, hn⟩).2)
    have hemp_pi : ({g | IsLukasiewiczWalkPath g} ∩ {f}) = ∅ := by
      ext g; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hg hgf ↦ hf (hgf ▸ hg)
    rw [hemp_bgw, hemp_pi, Set.preimage_empty, measure_empty, mul_zero, measure_empty, mul_zero]

/-- **Łukasiewicz walk coding for arbitrary i.i.d. increments**: `bgwWalk n` under
`(bgwMeasure μ)[|bgwSizeEvent n]` equals the partial-sum walk of i.i.d. `stepLaw μ` increments
conditioned on `IsLukasiewiczWalkPath`. -/
theorem propcodingluka (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℤ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, HasLaw (X i) (stepLaw μ) P) :
    ((bgwMeasure μ)[|bgwSizeEvent n]).map (bgwWalk n) =
      (P.map (fun ω ↦ partialSumWalk (fun i : Fin n ↦
        X i ω)))[|{f : Fin (n + 1) → ℤ | IsLukasiewiczWalkPath f}] := by
  have hpi : P.map (fun ω i ↦ X i ω) = Measure.pi fun _ : Fin n ↦ stepLaw μ := by
    rw [hX_indep.map_fun_eq_pi_map (fun i ↦ (hX_meas i).aemeasurable)]
    congr 1; funext i; exact (hX_law i).map_eq
  have hcomp : P.map (fun ω ↦ partialSumWalk (fun i : Fin n ↦ X i ω)) =
      (Measure.pi fun _ : Fin n ↦ stepLaw μ).map partialSumWalk := by
    rw [← hpi, Measure.map_map (measurable_of_countable _) (measurable_pi_iff.mpr hX_meas)]; rfl
  rw [hcomp]; exact condBGWSize_map_bgwWalk_eq μ n

/-- Expectation transfer from `bgwSizeLeavesEvent n k` under `bgwMeasure μ` to
`IsLukasiewiczWalkPath (partialSumWalk x) ∧ #{i : Fin n | x i = -1} = k` under
`Measure.pi (fun _ : Fin n ↦ stepLaw μ)`. -/
theorem integral_indicator_bgwSizeLeavesEvent_eq_pi (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n k : ℕ) (gTree : BGWSpace → ℝ) (gSteps : (Fin n → ℤ) → ℝ)
    (hmatch : ∀ (V : Finset (List ℕ)) (hV : IsRootedOrderedTree V) (hn : V.card = n),
      #{u ∈ V | treeOffspringCount V u = 0} = k → ∀ (ω : BGWSpace),
        bgwTree ω = (V : Set (List ℕ)) →
          gTree ω = gSteps (treeStepsEquiv n ⟨V, hV, hn⟩).1) :
    ∫ ω, (bgwSizeLeavesEvent n k).indicator gTree ω ∂(bgwMeasure μ) =
      ∫ x, ({x : Fin n → ℤ |
        IsLukasiewiczWalkPath (partialSumWalk x) ∧ #{i : Fin n | x i = -1} = k}).indicator
        gSteps x ∂(Measure.pi fun _ : Fin n ↦ stepLaw μ) := by
  classical
  have hS : (bgwSizeLeavesEvent n k).indicator gTree =
      (bgwSizeEvent n).indicator (fun ω' ↦ if treePhi 0 ω' = k then gTree ω' else 0) := by
    ext ω; by_cases hω : ω ∈ bgwSizeLeavesEvent n k
    · obtain ⟨V, hVmem, htree⟩ := mem_bgwSizeLeavesEvent_iff.mp hω
      obtain ⟨hV, hn, hleaf⟩ := mem_treesOfSizeLeaves_iff.mp hVmem
      have hmem : ω ∈ bgwSizeEvent n :=
        mem_bgwSizeEvent_iff.mpr ⟨V, mem_treesOfSize_iff.mpr ⟨hV, hn⟩, htree⟩
      rw [Set.indicator_of_mem hω, Set.indicator_of_mem hmem,
        ite_eq_left ((treePhi_eq_of_aliveSet 0 hV htree).trans hleaf)]
    · rw [Set.indicator_of_notMem hω]; by_cases hωs : ω ∈ bgwSizeEvent n
      · obtain ⟨V, hVmem, htree⟩ := mem_bgwSizeEvent_iff.mp hωs
        obtain ⟨hV, hn⟩ := mem_treesOfSize_iff.mp hVmem
        have hne : treePhi 0 ω ≠ k := fun hl ↦ hω (mem_bgwSizeLeavesEvent_iff.mpr
          ⟨V, mem_treesOfSizeLeaves_iff.mpr
            ⟨hV, hn, (treePhi_eq_of_aliveSet 0 hV htree).symm.trans hl⟩, htree⟩)
        rw [Set.indicator_of_mem hωs, ite_eq_right hne]
      · rw [Set.indicator_of_notMem hωs]
  rw [hS, integral_indicator_bgwSizeEvent_eq_pi μ n
    (fun ω' ↦ if treePhi 0 ω' = k then gTree ω' else 0)
    (fun x ↦ if #{i : Fin n | x i = -1} = k then gSteps x else 0)
    (fun V hV hn ω htree ↦ by
      have hdeg : treePhi 0 ω = #{i : Fin n | (treeStepsEquiv n ⟨V, hV, hn⟩).1 i = -1} := by
        rw [treePhi_eq_of_aliveSet 0 hV htree, ← treeDegreeCount_apply 0 V,
          treeDegreeCount_zero_eq_card_neg_one_steps n ⟨V, hV, hn⟩]
      rw [hdeg]; split_ifs with hl
      · exact hmatch V hV hn ((treeDegreeCount_zero_eq_card_neg_one_steps n ⟨V, hV, hn⟩).trans hl)
          ω htree
      · rfl)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx1 : IsLukasiewiczWalkPath (partialSumWalk x) <;>
    by_cases hx2 : #{i : Fin n | x i = -1} = k <;> simp [Set.indicator_apply, hx2]

end WalkCoding

/-! ### 2. Kemperman cycle-lemma identity -/

section CycleLemmaIdentity

private def cyclicShiftEquiv {n : ℕ} (hn : 1 ≤ n) (r : Fin n) : Fin n ≃ Fin n where
  toFun i := ⟨(r.1 + i.1) % n, Nat.mod_lt _ hn⟩
  invFun j := ⟨(n - r.1 + j.1) % n, Nat.mod_lt _ hn⟩
  left_inv i := Fin.ext <| by
    dsimp; have hr := r.isLt; have hi := i.isLt
    rw [Nat.add_mod_mod, show n - r.1 + (r.1 + i.1) = n + i.1 by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  right_inv j := Fin.ext <| by
    dsimp; have hr := r.isLt; have hj := j.isLt
    rw [Nat.add_mod_mod, show r.1 + (n - r.1 + j.1) = n + j.1 by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hj]

private def measurableEquiv_cyclicShiftTuple {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    (Fin n → ℤ) ≃ᵐ (Fin n → ℤ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℤ) (cyclicShiftEquiv hn r).symm

private lemma cyclicShiftTuple_eq_measurableEquiv {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    cyclicShiftTuple r = ⇑(measurableEquiv_cyclicShiftTuple hn r) := by
  ext x i
  rw [measurableEquiv_cyclicShiftTuple, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    eq_rec_constant]; rfl

private lemma measurePreserving_cyclicShiftTuple (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    MeasurePreserving (cyclicShiftTuple r)
      (Measure.pi fun _ : Fin n ↦ stepLaw μ) (Measure.pi fun _ : Fin n ↦ stepLaw μ) := by
  rw [cyclicShiftTuple_eq_measurableEquiv hn r]
  exact measurePreserving_piCongrLeft (fun _ : Fin n ↦ stepLaw μ) (cyclicShiftEquiv hn r).symm

private lemma ae_step_ge_neg_one_pi (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    ∀ᵐ x : Fin n → ℤ ∂(Measure.pi fun _ : Fin n ↦ stepLaw μ), ∀ i : Fin n, -1 ≤ x i := by
  rw [Filter.eventually_all]; intro i; refine ae_iff.mpr ?_
  have hpre : {x : Fin n → ℤ | ¬ -1 ≤ x i} = Function.eval i ⁻¹' Set.Iio (-1) := by ext x; simp
  rw [hpre, Measure.pi_eval_preimage_null (fun _ : Fin n ↦ stepLaw μ) (stepLaw_Iio_neg_one μ)]

private lemma finite_step_ge_neg_one_sum_eq_neg_one (n : ℕ) :
    {x : Fin n → ℤ | (∀ i : Fin n, -1 ≤ x i) ∧ ∑ i : Fin n, x i = -1}.Finite := by
  refine (Set.Finite.pi fun _ : Fin n ↦ Set.finite_Icc (-1 : ℤ) n).subset fun x ⟨hge, hsum⟩ i _ ↦ ?_
  refine ⟨hge i, ?_⟩
  have hsplit : x i + ∑ j ∈ Finset.univ.erase i, x j = -1 := by
    rwa [Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)]
  have hrest : -((n - 1 : ℕ) : ℤ) ≤ ∑ j ∈ Finset.univ.erase i, x j := by
    calc -((n - 1 : ℕ) : ℤ) = ∑ j ∈ Finset.univ.erase i, (-1 : ℤ) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      _ ≤ ∑ j ∈ Finset.univ.erase i, x j := Finset.sum_le_sum fun j _ ↦ hge j
  omega

private lemma indicator_eq_finsetSum_singleton {α : Type*} {S : Set α} (hS : S.Finite)
    (f : α → ℝ) (x : α) :
    S.indicator f x = ∑ a ∈ hS.toFinset, ({a} : Set α).indicator (fun _ ↦ f a) x := by
  classical
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, Finset.sum_eq_single x]
    · rw [Set.indicator_of_mem (Set.mem_singleton x)]
    · intro b _ hbx; exact Set.indicator_of_notMem (fun h ↦ hbx (Set.mem_singleton_iff.mp h).symm) _
    · intro hnot; exact absurd (hS.mem_toFinset.mpr hx) hnot
  · rw [Set.indicator_of_notMem hx]; symm
    refine Finset.sum_eq_zero fun a ha ↦ Set.indicator_of_notMem (fun h ↦ hx ?_) _
    rw [Set.mem_singleton_iff] at h; exact h ▸ hS.mem_toFinset.mp ha

private lemma integrable_indicator_of_finite {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P]
    {S : Set α} (hS : S.Finite) (f : α → ℝ) :
    Integrable (S.indicator f) P := by
  rw [funext (indicator_eq_finsetSum_singleton hS f)]
  exact integrable_finsetSum _ fun a _ ↦
    (integrable_const (f a)).indicator (measurableSet_singleton a)

/-- **Kemperman cycle-lemma identity on product space**: for any $n \ge 1$ and any cyclically
invariant function $f : (\mathrm{Fin}\;n \to \mathbb{Z}) \to \mathbb{R}$,
$\mathbb{E}[f(X) \mathbf{1}_{\mathrm{Lukasiewicz}}(X)] = \frac{1}{n} \mathbb{E}[f(X)
\mathbf{1}_{\sum X_i = -1}]$. -/
theorem consequencecyclelemma_pi (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → ℤ) → ℝ)
    (hf_cyc : ∀ (r : Fin n) (x : Fin n → ℤ), f (cyclicShiftTuple r x) = f x) :
    ∫ x, ({x : Fin n → ℤ | IsLukasiewiczWalkPath (partialSumWalk x)}).indicator f x
        ∂(Measure.pi fun _ : Fin n ↦ stepLaw μ) =
      (1 / (n : ℝ)) *
        ∫ x, ({x : Fin n → ℤ | ∑ i : Fin n, x i = -1}).indicator f x
          ∂(Measure.pi fun _ : Fin n ↦ stepLaw μ) := by
  classical
  let P := Measure.pi fun _ : Fin n ↦ stepLaw μ
  let E : Set (Fin n → ℤ) := {x | (∀ i : Fin n, -1 ≤ x i) ∧ ∑ i : Fin n, x i = -1}
  let g : (Fin n → ℤ) → ℝ := ({x | IsLukasiewiczWalkPath (partialSumWalk x)}).indicator f
  have hg_int : Integrable g P :=
    integrable_indicator_of_finite P (finite_isLukasiewiczWalkPath_steps n) f
  have hsum_r : ∑ r : Fin n, ∫ x, g (cyclicShiftTuple r x) ∂P = (n : ℝ) * ∫ x, g x ∂P := by
    have hterm : ∀ r : Fin n, ∫ x, g (cyclicShiftTuple r x) ∂P = ∫ x, g x ∂P := fun r ↦ by
      have hmp := measurePreserving_cyclicShiftTuple μ hn r
      rw [cyclicShiftTuple_eq_measurableEquiv hn r] at hmp ⊢; exact hmp.integral_comp' g
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hint_comp : ∀ r : Fin n, Integrable (fun x ↦ g (cyclicShiftTuple r x)) P := fun r ↦ by
    have hmp := measurePreserving_cyclicShiftTuple μ hn r
    rw [cyclicShiftTuple_eq_measurableEquiv hn r] at hmp ⊢
    exact (hmp.integrable_comp_emb (measurableEquiv_cyclicShiftTuple hn r).measurableEmbedding).mpr
      hg_int
  have hpoint : ∀ x : Fin n → ℤ, (∑ r : Fin n, g (cyclicShiftTuple r x)) = E.indicator f x := by
    intro x; by_cases hxE : x ∈ E
    · obtain ⟨hx_ge, hx_sum⟩ := hxE
      obtain ⟨r₀, hr₀, hr₀_uniq⟩ := existsUnique_cyclicShift_isLukasiewiczWalkPath hn x hx_ge hx_sum
      have hsum_eq : ∑ r : Fin n, g (cyclicShiftTuple r x) = g (cyclicShiftTuple r₀ x) := by
        refine Finset.sum_eq_single r₀ (fun r _ hne ↦ Set.indicator_of_notMem (fun h ↦ hne ?_) _)
          (fun hnot ↦ absurd (Finset.mem_univ r₀) hnot)
        refine hr₀_uniq r ?_; dsimp only; rw [cyclicShiftWalk_eq_partialSumWalk]; exact h
      have hr₀' : IsLukasiewiczWalkPath (partialSumWalk (cyclicShiftTuple r₀ x)) := by
        rw [← cyclicShiftWalk_eq_partialSumWalk]; exact hr₀
      have hxE' : x ∈ E := ⟨hx_ge, hx_sum⟩
      rw [hsum_eq]; dsimp only [g]
      rw [Set.indicator_of_mem (s := {x | IsLukasiewiczWalkPath (partialSumWalk x)}) hr₀',
        Set.indicator_of_mem (s := E) hxE', hf_cyc r₀ x]
    · rw [Set.indicator_of_notMem hxE]
      refine Finset.sum_eq_zero fun r _ ↦ Set.indicator_of_notMem (fun hwalk ↦ hxE ?_) _
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hgej := hwalk.2.2.2 ((cyclicShiftEquiv hn r).symm i)
        rw [partialSumWalk_sub] at hgej
        change -1 ≤ x (cyclicShiftEquiv hn r ((cyclicShiftEquiv hn r).symm i)) at hgej
        rwa [Equiv.apply_symm_apply] at hgej
      · have hlast := hwalk.2.1; rw [partialSumWalk_last] at hlast
        rw [← Equiv.sum_comp (cyclicShiftEquiv hn r) x]; exact hlast
  have hae : ({x : Fin n → ℤ | ∑ i : Fin n, x i = -1}).indicator f =ᵐ[P] E.indicator f := by
    filter_upwards [ae_step_ge_neg_one_pi μ n] with x hx
    by_cases hsum : ∑ i : Fin n, x i = -1
    · rw [Set.indicator_of_mem hsum, Set.indicator_of_mem (show x ∈ E from ⟨hx, hsum⟩)]
    · rw [Set.indicator_of_notMem hsum, Set.indicator_of_notMem (fun (h : x ∈ E) ↦ hsum h.2)]
  have hcomb : (n : ℝ) * ∫ x, g x ∂P =
      ∫ x, ({x : Fin n → ℤ | ∑ i : Fin n, x i = -1}).indicator f x ∂P := by
    rw [← hsum_r, ← integral_finsetSum Finset.univ (fun r _ ↦ hint_comp r)]
    simp_rw [hpoint]; exact (integral_congr_ae hae).symm
  rw [← hcomb, one_div, inv_mul_cancel_left₀ (Nat.cast_pos.mpr hn).ne']

/-- **Kemperman cycle-lemma expectation identity** for arbitrary i.i.d. `stepLaw μ` increments
$X_0, \dots, X_{n-1}$. -/
theorem consequencecyclelemma (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℤ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, HasLaw (X i) (stepLaw μ) P)
    (f : (Fin n → ℤ) → ℝ)
    (hf_cyc : ∀ (r : Fin n) (x : Fin n → ℤ), f (cyclicShiftTuple r x) = f x) :
    ∫ ω, ({x : Fin n → ℤ | IsLukasiewiczWalkPath (partialSumWalk x)}).indicator f
        (fun i ↦ X i ω) ∂P =
      (1 / (n : ℝ)) *
        ∫ ω, ({x : Fin n → ℤ | ∑ i : Fin n, x i = -1}).indicator f (fun i ↦ X i ω) ∂P := by
  have hpi : P.map (fun ω i ↦ X i ω) = Measure.pi fun _ : Fin n ↦ stepLaw μ := by
    rw [hX_indep.map_fun_eq_pi_map (fun i ↦ (hX_meas i).aemeasurable)]
    congr 1; funext i; exact (hX_law i).map_eq
  have hm : Measurable (fun ω i ↦ X i ω) := measurable_pi_iff.mpr hX_meas
  rw [← integral_map hm.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
    ← integral_map hm.aemeasurable (measurable_of_countable _).aestronglyMeasurable, hpi]
  exact consequencecyclelemma_pi μ hn f hf_cyc

/-- Prefix-nonnegativity form of `Papers.arxiv_2607_14792.consequencecyclelemma`, using only
$W_n = -1$ and $W_i \ge 0$ ($0 \le i < n$) on the left-hand indicator. -/
theorem consequencecyclelemma_prefix (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℤ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, HasLaw (X i) (stepLaw μ) P)
    (f : (Fin n → ℤ) → ℝ)
    (hf_cyc : ∀ (r : Fin n) (x : Fin n → ℤ), f (cyclicShiftTuple r x) = f x) :
    ∫ ω, ({x : Fin n → ℤ | partialSumWalk x (Fin.last n) = -1 ∧
        ∀ i : Fin n, 0 ≤ partialSumWalk x i.castSucc}).indicator
        f (fun i ↦ X i ω) ∂P =
      (1 / (n : ℝ)) *
        ∫ ω, ({x : Fin n → ℤ | partialSumWalk x (Fin.last n) = -1}).indicator
          f (fun i ↦ X i ω) ∂P := by
  have hae : (fun ω ↦ ({x : Fin n → ℤ | partialSumWalk x (Fin.last n) = -1 ∧
        ∀ i : Fin n, 0 ≤ partialSumWalk x i.castSucc}).indicator f (fun i ↦ X i ω)) =ᵐ[P]
      (fun ω ↦ ({x : Fin n → ℤ | IsLukasiewiczWalkPath (partialSumWalk x)}).indicator
        f (fun i ↦ X i ω)) := by
    have hae_step : ∀ i : Fin n, ∀ᵐ ω ∂P, -1 ≤ X i ω := fun i ↦ by
      rw [(hX_law i).ae_iff (p := fun z ↦ -1 ≤ z) (measurable_of_countable _)]
      have h0 := stepLaw_Iio_neg_one μ; rw [ae_iff]; convert h0 using 2; ext a; simp [not_le]
    filter_upwards [ae_all_iff.mpr hae_step] with ω hω
    have hiff : IsLukasiewiczWalkPath (partialSumWalk fun i ↦ X i ω) ↔
        partialSumWalk (fun i ↦ X i ω) (Fin.last n) = -1 ∧
          ∀ i : Fin n, 0 ≤ partialSumWalk (fun i ↦ X i ω) i.castSucc := by
      rw [isLukasiewiczWalkPath_iff]
      refine ⟨fun h ↦ ⟨h.2.1, h.2.2.1⟩,
        fun ⟨hl, hnn⟩ ↦ ⟨partialSumWalk_zero _, hl, hnn, fun i ↦ ?_⟩⟩
      rw [partialSumWalk_sub]; exact hω i
    by_cases h : IsLukasiewiczWalkPath (partialSumWalk fun i ↦ X i ω)
    · rw [Set.indicator_of_mem (hiff.mp h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (fun h' ↦ h (hiff.mpr h')), Set.indicator_of_notMem h]
  rw [integral_congr_ae hae]
  simpa only [partialSumWalk_last] using consequencecyclelemma μ hn hX_indep hX_meas hX_law f hf_cyc

end CycleLemmaIdentity

/-! ### 3. Extraction of non-leaf increments and binomial decomposition -/

section NonLeafDecomposition

/-- Finiteness of `nonnegStepLaw μ` when `μ` is a probability measure. -/
theorem isFiniteMeasure_nonnegStepLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsFiniteMeasure (nonnegStepLaw μ) := by
  by_cases h0 : μ.real {0} < 1
  · have : IsProbabilityMeasure (nonnegStepLaw μ) := isProbabilityMeasure_nonnegStepLaw μ h0
    infer_instance
  · have hle : μ.real {0} ≤ 1 := by simp
    have hzero : nonnegStepLaw μ = 0 := by
      simp [nonnegStepLaw_def, show 1 - μ.real {0} = 0 by linarith]
    rw [hzero]; infer_instance

/-- Finiteness of `truncStepLaw μ d`. -/
theorem isFiniteMeasure_truncStepLaw (μ : Measure ℕ) (d : ℕ) :
    IsFiniteMeasure (truncStepLaw μ d) := by
  refine ⟨?_⟩
  rw [show (Set.univ : Set ℕ) = ⋃ i : ℕ, {i} by ext i; simp,
    measure_iUnion (fun i j hij ↦ by simp [hij]) (fun i ↦ measurableSet_singleton i),
    tsum_eq_sum (s := Finset.range d) fun i hi ↦ by
      simp [truncStepLaw_singleton, Finset.mem_range.not.mp hi]]
  exact ENNReal.sum_lt_top.mpr fun i hi ↦ by simp [truncStepLaw_singleton, Finset.mem_range.mp hi]

/-- Evaluation of a finite-support indicator integral under a product measure. -/
theorem integral_indicator_pi_of_finite {ι α : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : ι → Measure α) [∀ i, IsFiniteMeasure (ν i)]
    {S : Set (ι → α)} (hS : S.Finite) (g : (ι → α) → ℝ) :
    ∫ x, S.indicator g x ∂(Measure.pi ν) =
      ∑ x ∈ hS.toFinset, (∏ i : ι, (ν i).real {x i}) * g x := by
  rw [funext (indicator_eq_finsetSum_singleton hS g),
    integral_finsetSum hS.toFinset fun a _ ↦
      (integrable_const (g a)).indicator (measurableSet_singleton a)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_singleton x), smul_eq_mul,
    Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]; rfl

/-- Evaluation of `(Measure.pi ν).real S` for a finite set `S`. -/
theorem measureReal_pi_of_finite {ι α : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : ι → Measure α) [∀ i, IsFiniteMeasure (ν i)] {S : Set (ι → α)} (hS : S.Finite) :
    (Measure.pi ν).real S = ∑ x ∈ hS.toFinset, ∏ i : ι, (ν i).real {x i} := by
  have h1 := integral_indicator_pi_of_finite ν hS (fun _ ↦ (1 : ℝ))
  rw [integral_indicator_const (1 : ℝ) hS.countable.measurableSet, smul_eq_mul, mul_one] at h1
  simpa using h1

/-- Finiteness of `{y : Fin m → ℕ | ∑ j : Fin m, (y j : ℤ) = s}`. -/
theorem finite_nat_sum_eq (m : ℕ) (s : ℤ) :
    {y : Fin m → ℕ | ∑ j : Fin m, (y j : ℤ) = s}.Finite := by
  refine (Set.Finite.pi fun _ : Fin m ↦ Set.finite_Iic s.toNat).subset fun y hy j _ ↦ ?_
  have hle : (y j : ℤ) ≤ ∑ i : Fin m, (y i : ℤ) :=
    Finset.single_le_sum (fun _ _ ↦ Int.natCast_nonneg _) (Finset.mem_univ j)
  have hsum : ∑ i : Fin m, (y i : ℤ) = s := hy
  change y j ≤ s.toNat; omega

/-- Cyclic rotation on `Fin m → ℕ` by offset `r : Fin m`. -/
def cyclicShiftNat {m : ℕ} (r : Fin m) (y : Fin m → ℕ) (i : Fin m) : ℕ :=
  y ⟨(r.1 + i.1) % m, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩

@[simp, grind =]
theorem cyclicShiftNat_apply {m : ℕ} (r : Fin m) (y : Fin m → ℕ) (i : Fin m) :
    cyclicShiftNat r y i =
      y ⟨(r.1 + i.1) % m, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩ := by rfl

/-- Cyclic rotation preserves the multiplicity of `d` in `Fin m → ℕ`. -/
theorem card_cyclicShiftNat {m : ℕ} (s : Fin m) (y : Fin m → ℕ) (d : ℕ) :
    #{j : Fin m | cyclicShiftNat s y j = d} = #{j : Fin m | y j = d} := by
  have hm : 1 ≤ m := by have := s.isLt; omega
  refine Finset.card_bij (fun j _ ↦ cyclicShiftEquiv hm s j)
    (fun _ hj ↦ by rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, hj.2⟩)
    (fun _ _ _ _ h ↦ (cyclicShiftEquiv hm s).injective h)
    (fun a ha ↦ ⟨(cyclicShiftEquiv hm s).symm a, ?_, (cyclicShiftEquiv hm s).apply_symm_apply a⟩)
  rw [Finset.mem_filter] at ha ⊢; refine ⟨Finset.mem_univ _, ?_⟩
  change y (cyclicShiftEquiv hm s ((cyclicShiftEquiv hm s).symm a)) = d
  rw [Equiv.apply_symm_apply]; exact ha.2

/-- Cyclic rotation preserves pointwise upper bounds in `Fin m → ℕ`. -/
theorem forall_le_cyclicShiftNat {m : ℕ} (s : Fin m) (y : Fin m → ℕ) (d : ℕ) :
    (∀ j : Fin m, cyclicShiftNat s y j ≤ d) ↔ ∀ j : Fin m, y j ≤ d := by
  have hm : 1 ≤ m := by have := s.isLt; omega
  refine ⟨fun h a ↦ ?_, fun h j ↦ h _⟩
  have hj := h ((cyclicShiftEquiv hm s).symm a)
  change y (cyclicShiftEquiv hm s ((cyclicShiftEquiv hm s).symm a)) ≤ d at hj
  rwa [Equiv.apply_symm_apply] at hj

/-- The list of nonnegative step values obtained by deleting all `-1` entries from `x` and
converting each surviving step to `ℕ`. -/
def nonLeafList {n : ℕ} (x : Fin n → ℤ) : List ℕ :=
  ((List.ofFn x).filter (fun z ↦ decide (z ≠ -1))).map Int.toNat

/-- Order-preserving extraction of the `n - k` non-leaf increments from `x : Fin n → ℤ`. -/
def nonLeafTuple {n : ℕ} (k : ℕ) (x : Fin n → ℤ) (j : Fin (n - k)) : ℕ :=
  if h : j.1 < (nonLeafList x).length then (nonLeafList x)[j.1]'h else 0

private lemma filter_finRange_eq_sort {n : ℕ} (s : Finset (Fin n)) :
    (List.finRange n).filter (fun i ↦ decide (i ∈ s)) = s.sort (· ≤ ·) := by
  have hperm : ((List.finRange n).filter (fun i ↦ decide (i ∈ s))).Perm (s.sort (· ≤ ·)) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) (s.sort_nodup _)).mpr fun i ↦ by
      simp [List.mem_filter, List.mem_finRange, Finset.mem_sort]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (List.Pairwise.filter _ ((List.pairwise_lt_finRange n).imp fun h ↦ le_of_lt h))
    (s.pairwise_sort (· ≤ ·))

private lemma nonLeafList_eq_map_sort {n : ℕ} (x : Fin n → ℤ) :
    nonLeafList x =
      (({i : Fin n | x i ≠ -1} : Finset (Fin n)).sort (· ≤ ·)).map (fun i ↦ (x i).toNat) := by
  let Ic : Finset (Fin n) := {i : Fin n | x i ≠ -1}
  rw [nonLeafList, List.ofFn_eq_map, List.filter_map]
  have hfilt : (List.finRange n).filter ((fun z ↦ decide (z ≠ -1)) ∘ x) =
      (List.finRange n).filter (fun i ↦ decide (i ∈ Ic)) := by congr 1; funext i; simp [Ic]
  rw [hfilt, filter_finRange_eq_sort Ic, List.map_map]; rfl

private lemma length_nonLeafList {n : ℕ} (x : Fin n → ℤ) :
    (nonLeafList x).length = #{i : Fin n | x i ≠ -1} := by
  rw [nonLeafList_eq_map_sort, List.length_map, Finset.length_sort]

private lemma card_ne_neg_one_eq_sub {n k : ℕ} (x : Fin n → ℤ)
    (hx : #{i : Fin n | x i = -1} = k) : #{i : Fin n | x i ≠ -1} = n - k := by
  have hcomp : ({i : Fin n | x i ≠ -1} : Finset (Fin n)) =
      ({i : Fin n | x i = -1} : Finset (Fin n))ᶜ := by ext i; simp
  rw [hcomp, Finset.card_compl, Fintype.card_fin, hx]

private lemma nonLeafTuple_apply_eq_orderEmbOfFin {n k : ℕ} (x : Fin n → ℤ)
    (hcard : (#{i : Fin n | x i ≠ -1} : ℕ) = n - k) (j : Fin (n - k)) :
    nonLeafTuple k x j =
      (x (({i : Fin n | x i ≠ -1} : Finset (Fin n)).orderEmbOfFin hcard j)).toNat := by
  have hlt : j.1 < (nonLeafList x).length := by rw [length_nonLeafList, hcard]; exact j.isLt
  rw [nonLeafTuple, dite_eq_left hlt]; simp_rw [nonLeafList_eq_map_sort]
  rw [List.getElem_map, Finset.orderEmbOfFin_apply]; rfl

private lemma list_ofFn_cyclicShiftTuple {n : ℕ} (r : Fin n) (x : Fin n → ℤ) :
    List.ofFn (cyclicShiftTuple r x) = (List.ofFn x).rotate r.1 := by
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  simp only [List.length_ofFn] at hi1
  rw [List.getElem_ofFn, List.getElem_rotate, List.getElem_ofFn, cyclicShiftTuple_apply]
  congr 1; exact Fin.ext (by dsimp; rw [List.length_ofFn, add_comm])

private lemma nonLeafList_cyclicShiftTuple {n : ℕ} (r : Fin n) (x : Fin n → ℤ) :
    ∃ s : ℕ, nonLeafList (cyclicShiftTuple r x) = (nonLeafList x).rotate s := by
  let p : ℤ → Bool := fun z ↦ decide (z ≠ -1)
  refine ⟨((((List.ofFn x).take r.1).filter p).map Int.toNat).length, ?_⟩
  have hr : r.1 ≤ (List.ofFn x).length := by rw [List.length_ofFn]; exact r.isLt.le
  rw [nonLeafList, list_ofFn_cyclicShiftTuple, List.rotate_eq_drop_append_take hr,
    List.filter_append, List.map_append]
  have hsplit : nonLeafList x =
      (((List.ofFn x).take r.1).filter p).map Int.toNat ++
      (((List.ofFn x).drop r.1).filter p).map Int.toNat := by
    rw [nonLeafList, ← List.map_append, ← List.filter_append, List.take_append_drop]
  rw [hsplit]; exact (List.rotate_append_length_eq _ _).symm

private lemma card_neg_one_cyclicShiftTuple {n : ℕ} (hn : 1 ≤ n) (r : Fin n) (x : Fin n → ℤ) :
    #{i : Fin n | cyclicShiftTuple r x i = -1} = #{i : Fin n | x i = -1} := by
  refine Finset.card_bij (fun i _ ↦ cyclicShiftEquiv hn r i)
    (fun _ hi ↦ by rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩)
    (fun _ _ _ _ h ↦ (cyclicShiftEquiv hn r).injective h)
    (fun j hj ↦ ⟨(cyclicShiftEquiv hn r).symm j, ?_, (cyclicShiftEquiv hn r).apply_symm_apply j⟩)
  rw [Finset.mem_filter] at hj ⊢; refine ⟨Finset.mem_univ _, ?_⟩
  rw [cyclicShiftTuple_apply]
  dsimp [cyclicShiftEquiv]
  have hidx : (⟨(r.1 + (n - r.1 + j.1) % n) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext <| by
    dsimp; have hr := r.isLt; have hj' := j.isLt
    rw [Nat.add_mod_mod, show r.1 + (n - r.1 + j.1) = n + j.1 by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hj']
  rw [hidx]; exact hj.2

private lemma nonLeafTuple_cyclicShiftTuple {n k : ℕ} (r : Fin n) (x : Fin n → ℤ)
    (hx : #{i : Fin n | x i = -1} = k) :
    k = n ∧ nonLeafTuple k (cyclicShiftTuple r x) = nonLeafTuple k x ∨
      ∃ r' : Fin (n - k),
        nonLeafTuple k (cyclicShiftTuple r x) = cyclicShiftNat r' (nonLeafTuple k x) := by
  by_cases hkn : k = n
  · left; exact ⟨hkn, funext fun j ↦ Fin.elim0 (j.cast (by omega))⟩
  · by_cases hlt : n < k
    · have hle : #{i : Fin n | x i = -1} ≤ n :=
        (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
      omega
    · right; have hpos : 0 < n - k := by omega
      obtain ⟨s, hs⟩ := nonLeafList_cyclicShiftTuple r x
      have hlen1 : (nonLeafList x).length = n - k :=
        (length_nonLeafList x).trans (card_ne_neg_one_eq_sub x hx)
      have hlen2 : (nonLeafList (cyclicShiftTuple r x)).length = n - k := by
        rw [hs, List.length_rotate, hlen1]
      let r' : Fin (n - k) := ⟨s % (n - k), Nat.mod_lt s hpos⟩
      refine ⟨r', funext fun j ↦ ?_⟩
      rw [nonLeafTuple, dite_eq_left (by rw [hlen2]; exact j.isLt)]; simp_rw [hs]
      rw [List.getElem_rotate, cyclicShiftNat_apply, nonLeafTuple,
        dite_eq_left (by rw [hlen1]; exact Nat.mod_lt _ hpos)]
      congr 1; rw [hlen1]; dsimp [r']; rw [add_comm j.1 s, Nat.mod_add_mod]

private lemma card_compl_eq_sub {m r : ℕ} (I : Finset (Fin m)) (hI : I.card = r) :
    Iᶜ.card = m - r := by rw [Finset.card_compl, Fintype.card_fin, hI]

/-- Insert constant `v` on `I` and fill `Iᶜ` in increasing order from `z : Fin (m - r) → α`. -/
def insertAtSubset {α : Type*} {m r : ℕ} (I : Finset (Fin m)) (hI : I.card = r)
    (v : α) (z : Fin (m - r) → α) (i : Fin m) : α :=
  if hi : i ∈ I then v
  else z ((Iᶜ.orderIsoOfFin (card_compl_eq_sub I hI)).symm ⟨i, Finset.mem_compl.mpr hi⟩)

/-- Evaluation of `insertAtSubset` at an index `i ∈ I`. -/
@[simp, grind =]
theorem insertAtSubset_apply_mem {α : Type*} {m r : ℕ} (I : Finset (Fin m)) (hI : I.card = r)
    (v : α) (z : Fin (m - r) → α) {i : Fin m} (hi : i ∈ I) :
    insertAtSubset I hI v z i = v := dite_eq_left hi

/-- Evaluation of `insertAtSubset` at an index `i ∉ I`. -/
theorem insertAtSubset_apply_notMem {α : Type*} {m r : ℕ} (I : Finset (Fin m)) (hI : I.card = r)
    (v : α) (z : Fin (m - r) → α) {i : Fin m} (hi : i ∉ I) (hc : Iᶜ.card = m - r) :
    insertAtSubset I hI v z i =
      z ((Iᶜ.orderIsoOfFin hc).symm ⟨i, Finset.mem_compl.mpr hi⟩) := dite_eq_right hi

/-- Case split on `insertAtSubset` values: either `i ∈ I` (value `v`) or `i ∉ I` (value `z j`). -/
theorem insertAtSubset_mem_or_exists {α : Type*} {m r : ℕ} (I : Finset (Fin m)) (hI : I.card = r)
    (v : α) (z : Fin (m - r) → α) (i : Fin m) :
    (i ∈ I ∧ insertAtSubset I hI v z i = v) ∨
      (i ∉ I ∧ ∃ j : Fin (m - r), insertAtSubset I hI v z i = z j) := by
  by_cases hi : i ∈ I
  · exact Or.inl ⟨hi, dite_eq_left hi⟩
  · exact Or.inr ⟨hi, _, dite_eq_right hi⟩

/-- Fiber `{i | insertAtSubset I hI v z i = v}` equals `I` when `z` avoids `v`. -/
theorem filter_eq_insertAtSubset {α : Type*} [DecidableEq α] {m r : ℕ}
    (I : Finset (Fin m)) (hI : I.card = r) (v : α) (z : Fin (m - r) → α)
    (hz : ∀ j : Fin (m - r), z j ≠ v) :
    ({i : Fin m | insertAtSubset I hI v z i = v} : Finset (Fin m)) = I := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i ∈ I
  · simp [hi]
  · obtain ⟨_, j, hj⟩ := (insertAtSubset_mem_or_exists I hI v z i).resolve_left (fun h ↦ hi h.1)
    simp [hi, hj, hz j]

/-- Evaluation of `insertAtSubset` on the `j`-th element of `Iᶜ`. -/
theorem insertAtSubset_apply_orderIsoOfFin {α : Type*} {m r : ℕ}
    (I : Finset (Fin m)) (hI : I.card = r) (v : α) (z : Fin (m - r) → α) (j : Fin (m - r)) :
    insertAtSubset I hI v z
        ((Iᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI]) j).1) = z j := by
  have hnot :
      (Iᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI]) j).1 ∉ I :=
    Finset.mem_compl.mp (Iᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI]) j).2
  rw [insertAtSubset, dite_eq_right hnot]
  exact congrArg z (OrderIso.symm_apply_apply _ _)

/-- Sum of `insertAtSubset I hI v z` over `Fin m`. -/
theorem sum_insertAtSubset {m r : ℕ} (I : Finset (Fin m)) (hI : I.card = r)
    (v : ℤ) (z : Fin (m - r) → ℤ) :
    ∑ i : Fin m, insertAtSubset I hI v z i = (r : ℤ) * v + ∑ j : Fin (m - r), z j := by
  rw [← Finset.sum_compl_add_sum I]
  let e := Iᶜ.orderIsoOfFin (card_compl_eq_sub I hI)
  have h1 : ∑ i ∈ Iᶜ, insertAtSubset I hI v z i = ∑ j : Fin (m - r), z j := by
    symm; refine Finset.sum_bij (fun (j : Fin (m - r)) _ ↦ (e j).1) (fun j _ ↦ (e j).2)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
      (fun i hi ↦ ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply _)⟩)
      (fun j _ ↦ (insertAtSubset_apply_orderIsoOfFin I hI v z j).symm)
  have h2 : ∑ i ∈ I, insertAtSubset I hI v z i = (r : ℤ) * v := by
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [insertAtSubset, dite_eq_left hi]),
      Finset.sum_const, hI, nsmul_eq_mul]
  rw [h1, h2, add_comm]

/-- Sum of `ℕ`-valued `insertAtSubset I hI d z` cast to `ℤ`. -/
theorem sum_nat_insertAtSubset {m r : ℕ} (I : Finset (Fin m)) (hI : I.card = r)
    (d : ℕ) (z : Fin (m - r) → ℕ) :
    ∑ i : Fin m, (↑(insertAtSubset (α := ℕ) I hI d z i) : ℤ) =
      (r : ℤ) * (d : ℤ) + ∑ j : Fin (m - r), (z j : ℤ) := by
  have hcast : (fun i : Fin m ↦ (↑(insertAtSubset (α := ℕ) I hI d z i) : ℤ)) =
      insertAtSubset I hI (d : ℤ) (fun j ↦ (z j : ℤ)) := by
    ext i; dsimp [insertAtSubset]; split_ifs <;> rfl
  rw [hcast, sum_insertAtSubset]

/-- Product of `w (insertAtSubset I hI v z i)` over `Fin m`. -/
theorem prod_insertAtSubset {α : Type*} {m r : ℕ} (I : Finset (Fin m)) (hI : I.card = r)
    (w : α → ℝ) (v : α) (z : Fin (m - r) → α) :
    ∏ i : Fin m, w (insertAtSubset I hI v z i) = (w v) ^ r * ∏ j : Fin (m - r), w (z j) := by
  rw [← Finset.prod_compl_mul_prod I]
  have h2 : ∏ i ∈ I, w (insertAtSubset I hI v z i) = (w v) ^ r := by
    rw [Finset.prod_congr rfl (fun i hi ↦ by rw [insertAtSubset, dite_eq_left hi]),
      Finset.prod_const, hI]
  let e := Iᶜ.orderIsoOfFin (card_compl_eq_sub I hI)
  have h1 : ∏ i ∈ Iᶜ, w (insertAtSubset I hI v z i) = ∏ j : Fin (m - r), w (z j) := by
    symm; refine Finset.prod_bij (fun (j : Fin (m - r)) _ ↦ (e j).1) (fun j _ ↦ (e j).2)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
      (fun i hi ↦ ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply _)⟩)
      (fun j _ ↦ congrArg w (insertAtSubset_apply_orderIsoOfFin I hI v z j).symm)
  rw [h1, h2, mul_comm]

/-- Reconstructing `y : Fin m → α` from its restriction to `Iᶜ` when `y = v` on `I`. -/
theorem insertAtSubset_eq_of_forall_mem {α : Type*} {m r : ℕ}
    (I : Finset (Fin m)) (hI : I.card = r) (v : α) (y : Fin m → α) (hyI : ∀ i ∈ I, y i = v) :
    insertAtSubset I hI v
      (fun j : Fin (m - r) ↦
        y ((Iᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI]) j).1)) = y := by
  ext i; by_cases hi : i ∈ I
  · rw [insertAtSubset, dite_eq_left hi]; exact (hyI i hi).symm
  · rw [insertAtSubset, dite_eq_right hi]
    exact congrArg y (congrArg Subtype.val
      ((Iᶜ.orderIsoOfFin (card_compl_eq_sub I hI)).apply_symm_apply ⟨i, Finset.mem_compl.mpr hi⟩))

/-- Left inverse of `insertAtSubset` with `-1` under `nonLeafTuple`. -/
theorem nonLeafTuple_insertAtSubset {n k : ℕ} (I : Finset (Fin n)) (hI : I.card = k)
    (y : Fin (n - k) → ℕ) :
    nonLeafTuple k (insertAtSubset I hI (-1) (fun j ↦ (y j : ℤ))) = y := by
  ext j
  have hcomp_set :
      ({i : Fin n | insertAtSubset I hI (-1) (fun j ↦ (y j : ℤ)) i ≠ -1} : Finset (Fin n)) =
        Iᶜ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, ne_eq]
    exact (show insertAtSubset I hI (-1) (fun j ↦ (y j : ℤ)) i = -1 ↔ i ∈ I by
      dsimp [insertAtSubset]; split_ifs with hi <;> simp [hi]).not
  have hcard :
      ({i : Fin n | insertAtSubset I hI (-1) (fun j ↦ (y j : ℤ)) i ≠ -1} : Finset (Fin n)).card =
        n - k := by rw [hcomp_set, card_compl_eq_sub I hI]
  rw [nonLeafTuple_apply_eq_orderEmbOfFin _ hcard j]
  have hemb_mem :
      ({i : Fin n | insertAtSubset I hI (-1) (fun j ↦ (y j : ℤ)) i ≠ -1} :
        Finset (Fin n)).orderEmbOfFin hcard j ∈ Iᶜ := by
    rw [← hcomp_set]; exact Finset.orderEmbOfFin_mem _ _ _
  rw [insertAtSubset, dite_eq_right (Finset.mem_compl.mp hemb_mem)]
  have hsub : (⟨({i : Fin n | insertAtSubset I hI (-1) (fun j ↦ (y j : ℤ)) i ≠ -1} :
      Finset (Fin n)).orderEmbOfFin hcard j, hemb_mem⟩ : ↥Iᶜ) =
      Iᶜ.orderIsoOfFin (card_compl_eq_sub I hI) j := by
    ext; simp [hcomp_set, Finset.coe_orderIsoOfFin_apply]
  rw [hsub, OrderIso.symm_apply_apply, Int.toNat_natCast]

/-- Right inverse of `nonLeafTuple` via `insertAtSubset` on the `-1` positions. -/
theorem insertAtSubset_nonLeafTuple {n k : ℕ} (x : Fin n → ℤ)
    (hx_ge : ∀ i : Fin n, -1 ≤ x i)
    (hI : ({i : Fin n | x i = -1} : Finset (Fin n)).card = k) :
    insertAtSubset ({i : Fin n | x i = -1} : Finset (Fin n)) hI (-1)
      (fun j ↦ (nonLeafTuple k x j : ℤ)) = x := by
  let I : Finset (Fin n) := {i : Fin n | x i = -1}
  have hIc : Iᶜ = ({i : Fin n | x i ≠ -1} : Finset (Fin n)) := by ext i; simp [I]
  have hcard : ({i : Fin n | x i ≠ -1} : Finset (Fin n)).card = n - k :=
    card_ne_neg_one_eq_sub x hI
  ext i; by_cases hi : i ∈ I
  · rw [insertAtSubset, dite_eq_left hi]
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.symm
  · rw [insertAtSubset, dite_eq_right hi, nonLeafTuple_apply_eq_orderEmbOfFin x hcard]
    let u := (Iᶜ.orderIsoOfFin (card_compl_eq_sub I hI)).symm ⟨i, Finset.mem_compl.mpr hi⟩
    have hu : (Iᶜ.orderIsoOfFin (card_compl_eq_sub I hI) u).1 = i :=
      congrArg Subtype.val ((Iᶜ.orderIsoOfFin (card_compl_eq_sub I hI)).apply_symm_apply _)
    have hsub : ({i : Fin n | x i ≠ -1} : Finset (Fin n)).orderEmbOfFin hcard u = i := by
      rw [Finset.coe_orderIsoOfFin_apply] at hu
      simpa only [hIc, Finset.orderEmbOfFin_apply] using hu
    rw [hsub]; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hgei := hx_ge i; omega

private lemma prod_stepLaw_insertLeaves (μ : Measure ℕ) [IsProbabilityMeasure μ] {n k : ℕ}
    (I : Finset (Fin n)) (hI : I.card = k) (y : Fin (n - k) → ℕ) :
    ∏ i : Fin n, (stepLaw μ).real {insertAtSubset I hI (-1) (fun j ↦ (y j : ℤ)) i} =
      (μ.real {0}) ^ k * (1 - μ.real {0}) ^ (n - k) *
        ∏ j : Fin (n - k), (nonnegStepLaw μ).real {y j} := by
  rw [prod_insertAtSubset I hI (fun z : ℤ ↦ (stepLaw μ).real {z}) (-1) (fun j ↦ (y j : ℤ)),
    stepLaw_real_singleton, ite_eq_left (by omega : (-1 : ℤ) ≤ -1)]
  simp only [Int.reduceAdd, Int.toNat_zero]; rw [mul_assoc]
  congr 1; by_cases h0 : μ.real {0} < 1
  · have h1sub : 1 - μ.real {0} ≠ 0 := (sub_pos.mpr h0).ne'
    have hterm : ∀ j : Fin (n - k),
        (stepLaw μ).real {(y j : ℤ)} = (1 - μ.real {0}) * (nonnegStepLaw μ).real {y j} := fun j ↦ by
      simp only [stepLaw_real_singleton, nonnegStepLaw_real_singleton,
        ite_eq_left (show (-1 : ℤ) ≤ (y j : ℤ) by omega),
        show ((y j : ℤ) + 1).toNat = y j + 1 by omega, mul_div_cancel₀ _ h1sub]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  · have hle : μ.real {0} ≤ 1 := by simp
    have h1 : 1 - μ.real {0} = 0 := by linarith
    rw [h1]; rcases Nat.eq_zero_or_pos (n - k) with hnk | hnk
    · simp [hnk]
    · rw [zero_pow hnk.ne', zero_mul]
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hnk⟩ : Fin (n - k))) ?_
      simp only [stepLaw_real_singleton, ite_eq_left (show (-1 : ℤ) ≤ (y ⟨0, hnk⟩ : ℤ) by omega),
        show ((y ⟨0, hnk⟩ : ℤ) + 1).toNat = y ⟨0, hnk⟩ + 1 by omega]
      have hsum_le : μ.real ({0} ∪ {y ⟨0, hnk⟩ + 1}) ≤ 1 := by simp
      rw [measureReal_union (by simp) (measurableSet_singleton _)] at hsum_le
      have hnonneg : 0 ≤ μ.real {y ⟨0, hnk⟩ + 1} := measureReal_nonneg; linarith

/-- **Binomial decomposition on product space**: removing all `-1` steps from a Łukasiewicz walk
of length `n` with `k` leaves reduces expectations of cyclically invariant functionals to the
nonnegative-increment walk under `nonnegStepLaw μ`. -/
theorem classiquedecomposition_pi (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) (f : (Fin (n - k) → ℕ) → ℝ)
    (hf_cyc : ∀ (r : Fin (n - k)) (y : Fin (n - k) → ℕ), f (cyclicShiftNat r y) = f y) :
    ∫ x, ({x : Fin n → ℤ |
        IsLukasiewiczWalkPath (partialSumWalk x) ∧ #{i : Fin n | x i = -1} = k}).indicator
        (fun x ↦ f (nonLeafTuple k x)) x ∂(Measure.pi fun _ : Fin n ↦ stepLaw μ) =
      (1 / (n : ℝ)) * (n.choose k : ℝ) * (μ.real {0}) ^ k * (1 - μ.real {0}) ^ (n - k) *
        ∫ y, ({y : Fin (n - k) → ℕ |
            ∑ j : Fin (n - k), (y j : ℤ) = (k : ℤ) - 1}).indicator f y
          ∂(Measure.pi fun _ : Fin (n - k) ↦ nonnegStepLaw μ) := by
  classical
  have : IsFiniteMeasure (nonnegStepLaw μ) := isFiniteMeasure_nonnegStepLaw μ
  by_cases hkn : n < k
  · have hemp : ({x : Fin n → ℤ |
        IsLukasiewiczWalkPath (partialSumWalk x) ∧ #{i : Fin n | x i = -1} = k}) = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hx
      have hle : #{i : Fin n | x i = -1} ≤ n :=
        (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
      omega
    rw [hemp]; simp [Nat.choose_eq_zero_of_lt hkn]
  · let g : (Fin n → ℤ) → ℝ :=
      fun x ↦ if #{i : Fin n | x i = -1} = k then f (nonLeafTuple k x) else 0
    have hg_cyc : ∀ (r : Fin n) (x : Fin n → ℤ), g (cyclicShiftTuple r x) = g x := by
      intro r x; simp only [g, card_neg_one_cyclicShiftTuple hn r x]
      split_ifs with hx
      · rcases nonLeafTuple_cyclicShiftTuple r x hx with ⟨_, heq⟩ | ⟨r', hr'⟩
        · rw [heq]
        · rw [hr', hf_cyc r']
      · rfl
    have hlhs : ∫ x, ({x : Fin n → ℤ |
          IsLukasiewiczWalkPath (partialSumWalk x) ∧ #{i : Fin n | x i = -1} = k}).indicator
          (fun x ↦ f (nonLeafTuple k x)) x ∂(Measure.pi fun _ : Fin n ↦ stepLaw μ) =
        ∫ x, ({x : Fin n → ℤ | IsLukasiewiczWalkPath (partialSumWalk x)}).indicator g x
          ∂(Measure.pi fun _ : Fin n ↦ stepLaw μ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases h1 : IsLukasiewiczWalkPath (partialSumWalk x) <;>
        by_cases h2 : #{i : Fin n | x i = -1} = k <;> simp [g, Set.indicator_apply, h2]
    rw [hlhs, consequencecyclelemma_pi μ hn g hg_cyc]
    let Ek : Set (Fin n → ℤ) :=
      {x | (∀ i : Fin n, -1 ≤ x i) ∧ ∑ i : Fin n, x i = -1 ∧ #{i : Fin n | x i = -1} = k}
    have hEk_fin : Ek.Finite :=
      (finite_step_ge_neg_one_sum_eq_neg_one n).subset fun _ hx ↦ ⟨hx.1, hx.2.1⟩
    have hae : ({x : Fin n → ℤ | ∑ i : Fin n, x i = -1}).indicator g =ᵐ[
          Measure.pi fun _ : Fin n ↦ stepLaw μ]
        Ek.indicator (fun x ↦ f (nonLeafTuple k x)) := by
      filter_upwards [ae_step_ge_neg_one_pi μ n] with x hx
      by_cases hsum : ∑ i : Fin n, x i = -1 <;> by_cases hcard : #{i : Fin n | x i = -1} = k
      · rw [Set.indicator_of_mem hsum, Set.indicator_of_mem (show x ∈ Ek from ⟨hx, hsum, hcard⟩)]
        simp [g, hcard]
      · rw [Set.indicator_of_mem hsum, Set.indicator_of_notMem (fun (h : x ∈ Ek) ↦ hcard h.2.2)]
        simp [g, hcard]
      · rw [Set.indicator_of_notMem hsum, Set.indicator_of_notMem (fun (h : x ∈ Ek) ↦ hsum h.2.1)]
      · rw [Set.indicator_of_notMem hsum, Set.indicator_of_notMem (fun (h : x ∈ Ek) ↦ hsum h.2.1)]
    rw [integral_congr_ae hae,
      integral_indicator_pi_of_finite (fun _ : Fin n ↦ stepLaw μ) hEk_fin
        (fun x ↦ f (nonLeafTuple k x))]
    let SY : Set (Fin (n - k) → ℕ) := {y | ∑ j : Fin (n - k), (y j : ℤ) = (k : ℤ) - 1}
    have hSY_fin : SY.Finite := finite_nat_sum_eq (n - k) ((k : ℤ) - 1)
    rw [integral_indicator_pi_of_finite (fun _ : Fin (n - k) ↦ nonnegStepLaw μ) hSY_fin f]
    have hsum_eq :
        ∑ x ∈ hEk_fin.toFinset, (∏ i : Fin n, (stepLaw μ).real {x i}) * f (nonLeafTuple k x) =
          (n.choose k : ℝ) * (μ.real {0}) ^ k * (1 - μ.real {0}) ^ (n - k) *
            ∑ y ∈ hSY_fin.toFinset, (∏ j : Fin (n - k), (nonnegStepLaw μ).real {y j}) * f y := by
      have hprod_eq :
          (n.choose k : ℝ) * (μ.real {0}) ^ k * (1 - μ.real {0}) ^ (n - k) *
            ∑ y ∈ hSY_fin.toFinset, (∏ j : Fin (n - k), (nonnegStepLaw μ).real {y j}) * f y =
          ∑ p ∈ ((Finset.univ : Finset (Fin n)).powersetCard k) ×ˢ hSY_fin.toFinset,
            (μ.real {0}) ^ k * (1 - μ.real {0}) ^ (n - k) *
              ((∏ j : Fin (n - k), (nonnegStepLaw μ).real {p.2 j}) * f p.2) := by
        rw [Finset.sum_product, Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul,
          mul_assoc]
        rw [Finset.mul_sum]
      rw [hprod_eq]; symm
      refine Finset.sum_bij
        (fun p hp ↦ insertAtSubset p.1 (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
          (-1) (fun j ↦ (p.2 j : ℤ)))
        ?_ ?_ ?_ ?_
      · intro p hp; rw [Set.Finite.mem_toFinset]
        obtain ⟨hIp, hy⟩ := Finset.mem_product.mp hp
        have hI : p.1.card = k := (Finset.mem_powersetCard.mp hIp).2
        have hy_sum : ∑ j : Fin (n - k), (p.2 j : ℤ) = (k : ℤ) - 1 := hSY_fin.mem_toFinset.mp hy
        refine ⟨fun i ↦ by dsimp [insertAtSubset]; split_ifs <;> omega, ?_, ?_⟩
        · rw [sum_insertAtSubset, hy_sum]; ring
        · rw [filter_eq_insertAtSubset p.1 hI (-1) _ (fun j ↦ by omega), hI]
      · intro p₁ hp₁ p₂ hp₂ heq
        have hI₁ : p₁.1.card = k := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).1).2
        have hI₂ : p₂.1.card = k := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂).1).2
        refine Prod.ext ?_ ?_
        · rw [← filter_eq_insertAtSubset p₁.1 hI₁ (-1) (fun j ↦ (p₁.2 j : ℤ)) (fun j ↦ by omega),
            heq,
            filter_eq_insertAtSubset p₂.1 hI₂ (-1) (fun j ↦ (p₂.2 j : ℤ)) (fun j ↦ by omega)]
        · rw [← nonLeafTuple_insertAtSubset p₁.1 hI₁ p₁.2, heq,
            nonLeafTuple_insertAtSubset p₂.1 hI₂ p₂.2]
      · intro x hx; rw [Set.Finite.mem_toFinset] at hx
        obtain ⟨hx_ge, hx_sum, hx_card⟩ := hx
        let I : Finset (Fin n) := {i : Fin n | x i = -1}
        have hy_mem : nonLeafTuple k x ∈ hSY_fin.toFinset := by
          rw [Set.Finite.mem_toFinset]
          have hsum_ins := sum_insertAtSubset I hx_card (-1) (fun j ↦ (nonLeafTuple k x j : ℤ))
          rw [insertAtSubset_nonLeafTuple x hx_ge hx_card] at hsum_ins
          change ∑ j : Fin (n - k), (nonLeafTuple k x j : ℤ) = (k : ℤ) - 1; linarith
        refine ⟨(I, nonLeafTuple k x),
          Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hx_card⟩,
            hy_mem⟩,
          insertAtSubset_nonLeafTuple x hx_ge hx_card⟩
      · intro p hp
        have hI : p.1.card = k := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
        rw [prod_stepLaw_insertLeaves μ p.1 hI p.2, nonLeafTuple_insertAtSubset p.1 hI p.2]; ring
    rw [hsum_eq]; ring

/-- **Binomial decomposition for arbitrary i.i.d. increments**: given i.i.d. `X` of law `stepLaw μ`
and i.i.d. `Y` of law `nonnegStepLaw μ` (with `μ.real {0} < 1`), removing the `k` steps equal to
`-1` reduces Łukasiewicz-walk expectations to expectations on `(Y_j)_{j < n - k}`. -/
theorem classiquedecomposition (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ.real {0} < 1)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {X : Fin n → Ω → ℤ} {Y : Fin (n - k) → Ω' → ℕ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, HasLaw (X i) (stepLaw μ) P)
    (hY_indep : iIndepFun Y P') (hY_meas : ∀ j, Measurable (Y j))
    (hY_law : ∀ j, HasLaw (Y j) (nonnegStepLaw μ) P')
    (f : (Fin (n - k) → ℕ) → ℝ)
    (hf_cyc : ∀ (r : Fin (n - k)) (y : Fin (n - k) → ℕ), f (cyclicShiftNat r y) = f y) :
    ∫ ω, ({x : Fin n → ℤ |
        IsLukasiewiczWalkPath (partialSumWalk x) ∧ #{i : Fin n | x i = -1} = k}).indicator
        (fun x ↦ f (nonLeafTuple k x)) (fun i ↦ X i ω) ∂P =
      (1 / (n : ℝ)) * (n.choose k : ℝ) * (μ.real {0}) ^ k * (1 - μ.real {0}) ^ (n - k) *
        ∫ ω', ({y : Fin (n - k) → ℕ |
            ∑ j : Fin (n - k), (y j : ℤ) = (k : ℤ) - 1}).indicator
            f (fun j ↦ Y j ω') ∂P' := by
  have : IsProbabilityMeasure (nonnegStepLaw μ) := isProbabilityMeasure_nonnegStepLaw μ h0
  have hpiX : P.map (fun ω i ↦ X i ω) = Measure.pi fun _ : Fin n ↦ stepLaw μ := by
    rw [hX_indep.map_fun_eq_pi_map (fun i ↦ (hX_meas i).aemeasurable)]
    congr 1; funext i; exact (hX_law i).map_eq
  have hpiY : P'.map (fun ω' j ↦ Y j ω') = Measure.pi fun _ : Fin (n - k) ↦ nonnegStepLaw μ := by
    rw [hY_indep.map_fun_eq_pi_map (fun j ↦ (hY_meas j).aemeasurable)]
    congr 1; funext j; exact (hY_law j).map_eq
  rw [← integral_map (measurable_pi_iff.mpr hX_meas).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable,
    ← integral_map (measurable_pi_iff.mpr hY_meas).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, hpiX, hpiY]
  exact classiquedecomposition_pi μ hn k f hf_cyc

end NonLeafDecomposition

end Papers.arxiv_2607_14792
