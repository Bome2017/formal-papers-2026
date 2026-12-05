module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Shay Moran, Shlomo Moran,
   "Sorting from Counterexamples", arXiv:2608.21579 (v1), https://arxiv.org/abs/2608.21579.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import Papers.arxiv_2608_21579.QueryComplexity

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bound for Geometric Ranking Classes

Deterministic proper learner and `O(d^2 log n + d k)` query-complexity upper bound for
`d`-dimensional geometric ranking classes in Noga Alon, Shay Moran, and Shlomo Moran, *Sorting
from Counterexamples* (`arXiv:2608.21579v1`, Section 5.1), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_21579.strongMajorityDigraph`,
  `Papers.arxiv_2608_21579.strongMajorityQuery`, `Papers.arxiv_2608_21579.geometricLearner`:
  strong-majority digraph, linear-extension query, and multiplicative-weights proper learner.
* `Papers.arxiv_2608_21579.isAcyclic_strongMajorityDigraph`,
  `Papers.arxiv_2608_21579.pairwiseProb_ge_of_linearExtension`: Carathéodory acyclicity of
  strong majorities and `1 / (d + 1)` pairwise support lower bound.
* `Papers.arxiv_2608_21579.central_hyperplane_regions_le`,
  `Papers.arxiv_2608_21579.card_classFinset_le`,
  `Papers.arxiv_2608_21579.geometric_rankings_upper_bound`: central hyperplane arrangement
  bound and `O(d^2 log n + d k)` deterministic query-complexity upper bound.

## Source correspondence

* Section 5.1 (`main.tex`, lines 1773–2122): Theorem 5.1, Lemma 5.2, Lemma 5.3, and equations
  (13)–(20).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_21579

open Equiv
open scoped ENNReal RealInnerProductSpace

/-! ### Weighted-majority algorithm with strong-majority rounding -/

/-- Finite set of rankings belonging to a ranking class `H ⊆ Equiv.Perm (Fin n)`. -/
noncomputable def classFinset {n : ℕ} (H : Set (Perm (Fin n))) : Finset (Perm (Fin n)) := by
  classical exact Finset.univ.filter (· ∈ H)
@[simp, grind =] theorem mem_classFinset_iff {n : ℕ} {H : Set (Perm (Fin n))} {π : Perm (Fin n)} :
    π ∈ classFinset H ↔ π ∈ H := by classical simp [classFinset]

/-- Subset of rankings in `classFinset H` placing item `i` before item `j`. -/
noncomputable def precedesFinset {n : ℕ} (H : Set (Perm (Fin n))) (i j : Fin n) :
    Finset (Perm (Fin n)) := by classical exact (classFinset H).filter (Precedes · i j)
@[simp, grind =] theorem mem_precedesFinset_iff {n : ℕ} {H : Set (Perm (Fin n))} {i j : Fin n}
    {π : Perm (Fin n)} : π ∈ precedesFinset H i j ↔ π ∈ H ∧ Precedes π i j := by
  classical simp [precedesFinset]

/-- Total weight `Q = ∑_{π ∈ H} q(π)` of a weight function `q` over a ranking class `H`. -/
noncomputable def geomTotalWeight {n : ℕ} (H : Set (Perm (Fin n))) (q : Perm (Fin n) → ℝ) : ℝ :=
  ∑ π ∈ classFinset H, q π
theorem geomTotalWeight_def {n : ℕ} (H : Set (Perm (Fin n))) (q : Perm (Fin n) → ℝ) :
    geomTotalWeight H q = ∑ π ∈ classFinset H, q π := by rfl

/-- Normalized pairwise weight `p(i, j)` assigned by `q` on `H` to rankings with `i ≺ j`. -/
noncomputable def pairwiseProb {n : ℕ} (H : Set (Perm (Fin n))) (q : Perm (Fin n) → ℝ)
    (i j : Fin n) : ℝ := (∑ π ∈ precedesFinset H i j, q π) / geomTotalWeight H q
theorem pairwiseProb_def {n : ℕ} (H : Set (Perm (Fin n))) (q : Perm (Fin n) → ℝ) (i j : Fin n) :
    pairwiseProb H q i j = (∑ π ∈ precedesFinset H i j, q π) / geomTotalWeight H q := by rfl

private lemma disjoint_precedesFinset {n : ℕ} (H : Set (Perm (Fin n))) (i j : Fin n) :
    Disjoint (precedesFinset H i j) (precedesFinset H j i) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    precedes_asymm (mem_precedesFinset_iff.mp h1).2 (mem_precedesFinset_iff.mp h2).2
private lemma precedesFinset_union_swap {n : ℕ} (H : Set (Perm (Fin n))) {i j : Fin n}
    (hne : i ≠ j) : precedesFinset H i j ∪ precedesFinset H j i = classFinset H := by
  ext π; simp only [Finset.mem_union, mem_precedesFinset_iff, mem_classFinset_iff]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hH ↦ (precedes_total_of_ne π hne).imp (⟨hH, ·⟩) (⟨hH, ·⟩)⟩
private lemma sum_precedesFinset_add_swap {n : ℕ} (H : Set (Perm (Fin n))) (q : Perm (Fin n) → ℝ)
    {i j : Fin n} (hne : i ≠ j) :
    (∑ π ∈ precedesFinset H i j, q π) + (∑ π ∈ precedesFinset H j i, q π) =
      geomTotalWeight H q := by
  rw [← Finset.sum_union (disjoint_precedesFinset H i j), precedesFinset_union_swap H hne,
    geomTotalWeight_def]

/-- For distinct items `i ≠ j` and nonzero total weight, `p(i, j) + p(j, i) = 1`. -/
theorem pairwiseProb_add_swap {n : ℕ} {H : Set (Perm (Fin n))} {q : Perm (Fin n) → ℝ}
    {i j : Fin n} (hne : i ≠ j) (hQ : geomTotalWeight H q ≠ 0) :
    pairwiseProb H q i j + pairwiseProb H q j i = 1 := by
  rw [pairwiseProb_def, pairwiseProb_def, ← add_div, sum_precedesFinset_add_swap H q hne,
    div_self hQ]

/-- Strong-majority digraph `G` on `Fin n` with arc `i → j` iff `i ≠ j` and
`pairwiseProb H q i j > 1 - 1 / (d + 1)`. -/
def strongMajorityDigraph {n : ℕ} (H : Set (Perm (Fin n))) (d : ℕ) (q : Perm (Fin n) → ℝ) :
    Digraph (Fin n) where
  Adj i j := i ≠ j ∧ 1 - 1 / ((d : ℝ) + 1) < pairwiseProb H q i j
@[simp, grind =] theorem strongMajorityDigraph_adj {n : ℕ} (H : Set (Perm (Fin n))) (d : ℕ)
    (q : Perm (Fin n) → ℝ) (i j : Fin n) : (strongMajorityDigraph H d q).Adj i j ↔
      i ≠ j ∧ 1 - 1 / ((d : ℝ) + 1) < pairwiseProb H q i j := by rfl

/-- Proposed linear-order query extending `strongMajorityDigraph H d q` whenever it is acyclic
(and defaulting to `1` otherwise). -/
noncomputable def strongMajorityQuery {n : ℕ} (H : Set (Perm (Fin n))) (d : ℕ)
    (q : Perm (Fin n) → ℝ) : Perm (Fin n) := by
  classical exact if h : (strongMajorityDigraph H d q).IsAcyclic then
    ((Digraph.isAcyclic_iff_exists_equiv_fin.mp h).choose.trans
      (Fin.castOrderIso (Fintype.card_fin n)).toEquiv).symm else 1

theorem precedes_strongMajorityQuery_of_adj {n : ℕ} {H : Set (Perm (Fin n))} {d : ℕ}
    {q : Perm (Fin n) → ℝ} (hacyc : (strongMajorityDigraph H d q).IsAcyclic) {i j : Fin n}
    (hadj : (strongMajorityDigraph H d q).Adj i j) : Precedes (strongMajorityQuery H d q) i j := by
  classical
  have hq : strongMajorityQuery H d q =
      ((Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc).choose.trans
        (Fin.castOrderIso (Fintype.card_fin n)).toEquiv).symm := by
    simp [strongMajorityQuery, hacyc]
  rw [hq, precedes_iff, Equiv.symm_symm]
  exact (Fin.castOrderIso (Fintype.card_fin n)).lt_iff_lt.mpr
    ((Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc).choose_spec hadj)

/-- Single-round multiplicative weight update halving weights of rankings agreeing with
`strongMajorityQuery H d q` on counterexample pair `p`. -/
noncomputable def geomStepWeight {n : ℕ} (H : Set (Perm (Fin n))) (d : ℕ) (q : Perm (Fin n) → ℝ)
    (p : ItemPair n) : Perm (Fin n) → ℝ :=
  let πHat := strongMajorityQuery H d q
  fun π ↦ by classical exact if AgreesOnPair π πHat p then (1 / 2 : ℝ) * q π else q π
theorem geomStepWeight_of_agreesOnPair {n : ℕ} {H : Set (Perm (Fin n))} {d : ℕ}
    {q : Perm (Fin n) → ℝ} {p : ItemPair n} {π : Perm (Fin n)}
    (h : AgreesOnPair π (strongMajorityQuery H d q) p) :
    geomStepWeight H d q p π = (1 / 2 : ℝ) * q π := by classical simp [geomStepWeight, h]
theorem geomStepWeight_of_not_agreesOnPair {n : ℕ} {H : Set (Perm (Fin n))} {d : ℕ}
    {q : Perm (Fin n) → ℝ} {p : ItemPair n} {π : Perm (Fin n)}
    (h : ¬ AgreesOnPair π (strongMajorityQuery H d q) p) : geomStepWeight H d q p π = q π := by
  classical simp [geomStepWeight, h]

/-- Accumulated weight function after counterexample history `cs` starting from unit weights. -/
noncomputable def geomWeight {n : ℕ} (H : Set (Perm (Fin n))) (d : ℕ) (cs : List (ItemPair n)) :
    Perm (Fin n) → ℝ := cs.foldl (geomStepWeight H d) (fun _ ↦ 1)
@[simp] theorem geomWeight_nil {n : ℕ} (H : Set (Perm (Fin n))) (d : ℕ) :
    geomWeight H d [] = fun _ ↦ 1 := by rfl
@[simp] theorem geomWeight_append_singleton {n : ℕ} (H : Set (Perm (Fin n))) (d : ℕ)
    (cs : List (ItemPair n)) (p : ItemPair n) :
    geomWeight H d (cs ++ [p]) = geomStepWeight H d (geomWeight H d cs) p := by simp [geomWeight]
theorem geomWeight_pos {n : ℕ} (H : Set (Perm (Fin n))) (d : ℕ) (cs : List (ItemPair n))
    (π : Perm (Fin n)) : 0 < geomWeight H d cs π := by
  induction cs using List.reverseRecOn with
  | nil => simp
  | append_singleton cs p ih =>
    rw [geomWeight_append_singleton]
    by_cases h : AgreesOnPair π (strongMajorityQuery H d (geomWeight H d cs)) p
    · rw [geomStepWeight_of_agreesOnPair h]; linarith
    · rw [geomStepWeight_of_not_agreesOnPair h]; exact ih

/-- Deterministic `k`-oblivious proper learner for a `d`-dimensional geometric ranking class `H`. -/
noncomputable def geometricLearner {n : ℕ} (H : Set (Perm (Fin n))) (d : ℕ) : DetLearner n :=
  fun cs ↦ strongMajorityQuery H d (geomWeight H d cs)
@[simp] theorem geometricLearner_apply {n : ℕ} (H : Set (Perm (Fin n))) (d : ℕ)
    (cs : List (ItemPair n)) :
    geometricLearner H d cs = strongMajorityQuery H d (geomWeight H d cs) := by rfl

/-! ### Acyclicity of strong majorities via Carathéodory's theorem -/

private lemma zero_mem_convexHull_arcDiffs {V E : Type*} [AddCommGroup E] [Module ℝ E]
    {r : V → V → Prop} (v : V → E) {u₀ : V} (hcyc : Relation.TransGen r u₀ u₀) :
    (0 : E) ∈ convexHull ℝ {u : E | ∃ i j : V, r i j ∧ v j - v i = u} := by
  let S : Set E := {u : E | ∃ i j : V, r i j ∧ v j - v i = u}
  suffices ∀ {y : V}, Relation.TransGen r u₀ y →
      ∃ m : ℕ, 1 ≤ m ∧ (1 / (m : ℝ)) • (v y - v u₀) ∈ convexHull ℝ S by
    obtain ⟨m, _, hm⟩ := this hcyc; simpa using hm
  intro y hy; induction hy with
  | @single b hxb => exact ⟨1, le_rfl, by simpa using subset_convexHull ℝ S ⟨u₀, b, hxb, rfl⟩⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m, hm1, hmem⟩ := ih; have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hcomb := (convex_convexHull ℝ S) hmem (subset_convexHull ℝ S ⟨b, c, hbc, rfl⟩)
      (a := (m : ℝ) / ((m : ℝ) + 1)) (b := 1 / ((m : ℝ) + 1))
      (by positivity) (by positivity) (by field_simp)
    have hsc : ((m : ℝ) / ((m : ℝ) + 1)) * (1 / (m : ℝ)) = 1 / ((m : ℝ) + 1) := by field_simp
    rw [smul_smul, hsc, ← smul_add, sub_add_sub_cancel'] at hcomb
    exact ⟨m + 1, by omega, by push_cast; exact hcomb⟩
private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α} {U : Finset β}
    {g : α → Finset β} {f : β → ℝ} (hsub : ∀ a ∈ s, g a ⊆ U) (hf : ∀ x ∈ U, 0 ≤ f x) :
    ∑ x ∈ s.biUnion g, f x ≤ ∑ a ∈ s, ∑ x ∈ g a, f x := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion := Finset.sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := f)
    have hinter : 0 ≤ ∑ x ∈ g a ∩ s.biUnion g, f x := Finset.sum_nonneg fun x hx ↦
      hf x (hsub a (Finset.mem_insert_self a s) (Finset.mem_inter.mp hx).1)
    linarith [ih fun b hb ↦ hsub b (Finset.mem_insert_of_mem hb)]

/-- In a `d`-dimensional geometric ranking class `H` with nonnegative weights of positive total
mass, the `(1 - 1 / (d + 1))` strong-majority digraph is acyclic. -/
theorem isAcyclic_strongMajorityDigraph {n d : ℕ} {H : Set (Perm (Fin n))} {q : Perm (Fin n) → ℝ}
    (hgeom : IsGeometricRankingClass d H) (hq_nonneg : ∀ π ∈ H, 0 ≤ q π)
    (hQ_pos : 0 < geomTotalWeight H q) : (strongMajorityDigraph H d q).IsAcyclic := by
  classical obtain ⟨v, hv⟩ := (isGeometricRankingClass_def d H).mp hgeom
  rw [Digraph.isAcyclic_iff]; intro u₀ hcyc
  obtain ⟨ι, hfin, z, lam, hrange, haff, hlam_pos, hlam_sum, hlam_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull (zero_mem_convexHull_arcDiffs v hcyc)
  let _ : Fintype ι := hfin
  have hι_ne : Nonempty ι := by by_contra hemp; rw [not_nonempty_iff] at hemp; simp at hlam_sum
  have hcard_le : Fintype.card ι ≤ d + 1 := haff.card_le_finrank_succ.trans
    ((Nat.add_le_add_right (Submodule.finrank_le _) 1).trans_eq
      (by rw [finrank_euclideanSpace_fin]))
  have harc : ∀ s : ι, ∃ p : Fin n × Fin n,
      (strongMajorityDigraph H d q).Adj p.1 p.2 ∧ v p.2 - v p.1 = z s := fun s ↦ by
    obtain ⟨i, j, hadj, heq⟩ := hrange (Set.mem_range_self s); exact ⟨(i, j), hadj, heq⟩
  let arc : ι → Fin n × Fin n := fun s ↦ (harc s).choose
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hbad_each : ∀ s : ι, ∑ π ∈ precedesFinset H (arc s).2 (arc s).1, q π <
      geomTotalWeight H q / ((d : ℝ) + 1) := fun s ↦ by
    obtain ⟨hne, hprob⟩ := (strongMajorityDigraph_adj H d q _ _).mp (harc s).choose_spec.1
    have hlt : pairwiseProb H q (arc s).2 (arc s).1 < 1 / ((d : ℝ) + 1) := by
      linarith [pairwiseProb_add_swap hne hQ_pos.ne']
    rw [pairwiseProb_def, div_lt_iff₀ hQ_pos] at hlt
    linarith [one_div_mul_eq_div ((d : ℝ) + 1) (geomTotalWeight H q)]
  let bad := Finset.univ.biUnion fun s : ι ↦ precedesFinset H (arc s).2 (arc s).1
  have hbad_sub : bad ⊆ classFinset H := fun π hπ ↦ by
    simp only [bad, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_precedesFinset_iff] at hπ
    exact mem_classFinset_iff.mpr hπ.choose_spec.1
  have hbad_sum_lt : ∑ π ∈ bad, q π < geomTotalWeight H q := by
    have h1 := sum_biUnion_le_of_nonneg (s := (Finset.univ : Finset ι)) (U := classFinset H)
      (g := fun s ↦ precedesFinset H (arc s).2 (arc s).1) (f := q)
      (fun _ _ _ hπ ↦ mem_classFinset_iff.mpr (mem_precedesFinset_iff.mp hπ).1)
      (fun π hπ ↦ hq_nonneg π (mem_classFinset_iff.mp hπ))
    have h2 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s (_ : s ∈ Finset.univ) ↦
      hbad_each s
    have hcard_cast : (Fintype.card ι : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hcard_le
    have h3 : ∑ _s : ι, geomTotalWeight H q / ((d : ℝ) + 1) ≤ geomTotalWeight H q := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hcard_cast (div_nonneg hQ_pos.le hd1_pos.le)).trans_eq
        (mul_div_cancel₀ _ hd1_pos.ne')
    linarith
  have hsplit := Finset.sum_sdiff_eq_sub hbad_sub (f := q); rw [← geomTotalWeight_def] at hsplit
  obtain ⟨π, hπ_mem, _⟩ : ∃ π ∈ classFinset H \ bad, 0 < q π := by
    by_contra hall; push Not at hall; linarith [Finset.sum_nonpos hall]
  obtain ⟨hπC, hπ_not_bad⟩ := Finset.mem_sdiff.mp hπ_mem
  have hπH : π ∈ H := mem_classFinset_iff.mp hπC; obtain ⟨w, hw⟩ := hv π hπH
  have hinner_pos : ∀ s : ι, 0 < ⟪z s, w⟫ := fun s ↦ by
    have hnot : ¬ Precedes π (arc s).2 (arc s).1 := fun hp ↦ hπ_not_bad
      (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, mem_precedesFinset_iff.mpr ⟨hπH, hp⟩⟩)
    have hne := ((strongMajorityDigraph_adj H d q _ _).mp (harc s).choose_spec.1).1
    have hlt := ((isDirectionInduced_def v w π).mp hw _ _).mp
      ((not_precedes_iff_of_ne hne.symm).mp hnot)
    rw [← (harc s).choose_spec.2, inner_sub_left]; linarith
  have hsum_pos : 0 < ∑ s : ι, lam s * ⟪z s, w⟫ :=
    Finset.sum_pos (fun s _ ↦ mul_pos (hlam_pos s) (hinner_pos s)) Finset.univ_nonempty
  have hsum_zero : ∑ s : ι, lam s * ⟪z s, w⟫ = 0 := calc ∑ s : ι, lam s * ⟪z s, w⟫
    _ = ∑ s : ι, ⟪lam s • z s, w⟫ :=
        Finset.sum_congr rfl fun s _ ↦ (real_inner_smul_left _ _ _).symm
    _ = ⟪∑ s : ι, lam s • z s, w⟫ := (sum_inner Finset.univ (fun s ↦ lam s • z s) w).symm
    _ = 0 := by rw [hlam_comb, inner_zero_left]
  linarith

/-! ### Support lower bound and weight potential evolution -/

/-- Any linear extension `πHat` of `strongMajorityDigraph H d q` orients every pair `i ≺ j`
with current normalized support at least `1 / (d + 1)`. -/
theorem pairwiseProb_ge_of_linearExtension {n d : ℕ} {H : Set (Perm (Fin n))}
    {q : Perm (Fin n) → ℝ} (hQ_pos : 0 < geomTotalWeight H q) {πHat : Perm (Fin n)}
    (hext : ∀ i j : Fin n, (strongMajorityDigraph H d q).Adj i j → Precedes πHat i j) {i j : Fin n}
    (hij : Precedes πHat i j) : 1 / ((d : ℝ) + 1) ≤ pairwiseProb H q i j := by
  by_contra hlt; push Not at hlt; have hne : i ≠ j := ne_of_precedes hij
  have hswap := pairwiseProb_add_swap hne hQ_pos.ne'
  exact precedes_asymm hij
    (hext j i ((strongMajorityDigraph_adj H d q j i).mpr ⟨hne.symm, by linarith⟩))

/-- For a `d`-dimensional geometric ranking class `H`, every comparison `i ≺ j` made by
`strongMajorityQuery H d q` carries at least `1 / (d + 1)` of the total weight. -/
theorem pairwiseProb_strongMajorityQuery_ge {n d : ℕ} {H : Set (Perm (Fin n))}
    {q : Perm (Fin n) → ℝ} (hgeom : IsGeometricRankingClass d H) (hq_nonneg : ∀ π ∈ H, 0 ≤ q π)
    (hQ_pos : 0 < geomTotalWeight H q) {i j : Fin n}
    (hij : Precedes (strongMajorityQuery H d q) i j) :
    1 / ((d : ℝ) + 1) ≤ pairwiseProb H q i j :=
  pairwiseProb_ge_of_linearExtension hQ_pos (fun _ _ huv ↦ precedes_strongMajorityQuery_of_adj
    (isAcyclic_strongMajorityDigraph hgeom hq_nonneg hQ_pos) huv) hij

/-- On every counterexample round, total weight shrinks by at least `1 - 1 / (2 * (d + 1))`. -/
theorem geomTotalWeight_geomStepWeight_le {n d : ℕ} {H : Set (Perm (Fin n))}
    {q : Perm (Fin n) → ℝ} (hgeom : IsGeometricRankingClass d H) (hq_nonneg : ∀ π ∈ H, 0 ≤ q π)
    (hQ_pos : 0 < geomTotalWeight H q) (p : ItemPair n) :
    geomTotalWeight H (geomStepWeight H d q p) ≤
      (1 - 1 / (2 * ((d : ℝ) + 1))) * geomTotalWeight H q := by
  suffices ∀ {a b : Fin n} (hab : a ≠ b), Precedes (strongMajorityQuery H d q) a b →
      geomTotalWeight H (geomStepWeight H d q (mkItemPair hab)) ≤
        (1 - 1 / (2 * ((d : ℝ) + 1))) * geomTotalWeight H q by
    obtain ⟨s, hs⟩ := p; induction s using Sym2.ind with
    | _ i j =>
      have hne : i ≠ j := Sym2.mk_isDiag_iff.not.mp hs
      rw [show (⟨s(i, j), hs⟩ : ItemPair n) = mkItemPair hne by rw [mkItemPair_def]]
      rcases precedes_total_of_ne (strongMajorityQuery H d q) hne with hij | hji
      · exact this hne hij
      · rw [← mkItemPair_symm hne]; exact this hne.symm hji
  intro a b hab hprec
  have hstep_sum : geomTotalWeight H (geomStepWeight H d q (mkItemPair hab)) =
      geomTotalWeight H q - (1 / 2 : ℝ) * ∑ π ∈ precedesFinset H a b, q π := by
    rw [geomTotalWeight_def, ← precedesFinset_union_swap H hab,
      Finset.sum_union (disjoint_precedesFinset H a b)]
    have hleft : ∑ π ∈ precedesFinset H a b, geomStepWeight H d q (mkItemPair hab) π =
        (1 / 2 : ℝ) * ∑ π ∈ precedesFinset H a b, q π := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π hπ ↦ geomStepWeight_of_agreesOnPair ?_
      rw [agreesOnPair_mkItemPair]; exact iff_of_true (mem_precedesFinset_iff.mp hπ).2 hprec
    have hright : ∑ π ∈ precedesFinset H b a, geomStepWeight H d q (mkItemPair hab) π =
        ∑ π ∈ precedesFinset H b a, q π := Finset.sum_congr rfl fun π hπ ↦
      geomStepWeight_of_not_agreesOnPair <| (agreesOnPair_mkItemPair hab).not.mpr fun hiff ↦
        precedes_asymm (mem_precedesFinset_iff.mp hπ).2 (hiff.mpr hprec)
    rw [hleft, hright]; linarith [sum_precedesFinset_add_swap H q hab]
  have hsupp := pairwiseProb_strongMajorityQuery_ge hgeom hq_nonneg hQ_pos hprec
  rw [pairwiseProb_def, le_div_iff₀ hQ_pos] at hsupp
  have hd1_ne : ((d : ℝ) + 1) ≠ 0 := by positivity
  have halg : geomTotalWeight H q - (1 / 2 : ℝ) * (1 / ((d : ℝ) + 1) * geomTotalWeight H q) =
      (1 - 1 / (2 * ((d : ℝ) + 1))) * geomTotalWeight H q := by field_simp
  linarith

/-- Iterated total-weight upper bound after any counterexample sequence `cs`. -/
theorem geomTotalWeight_geomWeight_le {n d : ℕ} {H : Set (Perm (Fin n))}
    (hgeom : IsGeometricRankingClass d H) (hne : H.Nonempty) (cs : List (ItemPair n)) :
    geomTotalWeight H (geomWeight H d cs) ≤
      ((classFinset H).card : ℝ) * (1 - 1 / (2 * ((d : ℝ) + 1))) ^ cs.length := by
  induction cs using List.reverseRecOn with
  | nil => simp [geomTotalWeight_def]
  | append_singleton cs p ih =>
    obtain ⟨π₀, hπ₀⟩ := hne
    have hQ_pos : 0 < geomTotalWeight H (geomWeight H d cs) := geomTotalWeight_def H _ ▸
      Finset.sum_pos' (fun π _ ↦ (geomWeight_pos H d cs π).le)
        ⟨π₀, mem_classFinset_iff.mpr hπ₀, geomWeight_pos H d cs π₀⟩
    have hstep := geomTotalWeight_geomStepWeight_le hgeom
      (fun π _ ↦ (geomWeight_pos H d cs π).le) hQ_pos p
    have hfac_nonneg : 0 ≤ 1 - 1 / (2 * ((d : ℝ) + 1)) := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
        (show (2 : ℝ) ≤ 2 * ((d : ℝ) + 1) by linarith [Nat.cast_nonneg (α := ℝ) d])]
    rw [geomWeight_append_singleton, List.length_append, List.length_singleton, pow_succ]
    exact (hstep.trans (mul_le_mul_of_nonneg_left ih hfac_nonneg)).trans_eq (by ring)

/-- Along any `T`-round counterexample trajectory against an admissible `k`-lie oracle for
`target`, the target's weight satisfies `2^{-k} ≤ geomWeight H d cs target`. -/
theorem target_geomWeight_ge {n d k T : ℕ} {H : Set (Perm (Fin n))} {target : Perm (Fin n)}
    {O : CounterexampleOracle n} (hO : IsAdmissibleOracle k target O) {qs : List (Perm (Fin n))}
    {cs : List (ItemPair n)}
    (hh : counterexampleHistory (geometricLearner H d) O T = some (qs, cs)) :
    (2 : ℝ) ^ (-(k : ℤ)) ≤ geomWeight H d cs target := by
  have hunt_le := untruthfulCount_zipWith_le_of_counterexampleHistory hO hh
  have heq : ∀ {t : ℕ} {qs' : List (Perm (Fin n))} {cs' : List (ItemPair n)},
      counterexampleHistory (geometricLearner H d) O t = some (qs', cs') →
      geomWeight H d cs' target = (1 / 2 : ℝ) ^ untruthfulCount target
        (List.zipWith (fun π p ↦ (π, OracleReply.counterexample p)) qs' cs') := by
    intro t; induction t with
    | zero =>
      intro qs' cs' h0
      simp only [counterexampleHistory_zero, Option.some.injEq, Prod.mk.injEq] at h0
      rcases h0 with ⟨rfl, rfl⟩; simp
    | succ t ih =>
      intro qs' cs' hs; simp only [counterexampleHistory_succ] at hs
      cases ht : counterexampleHistory (geometricLearner H d) O t with
      | none => simp [ht] at hs
      | some pair =>
        rcases pair with ⟨q₀, c₀⟩; simp only [ht, geometricLearner_apply] at hs
        cases hreply : O q₀ (strongMajorityQuery H d (geomWeight H d c₀)) with
        | correct => simp [hreply] at hs
        | counterexample p =>
          simp only [hreply, Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
          obtain ⟨hqlen, hclen, _, _⟩ := counterexampleHistory_eq_some_spec ht
          rw [geomWeight_append_singleton, List.zipWith_append (by omega), untruthfulCount_append]
          simp only [List.zipWith_cons_cons, List.zipWith_nil_right]
          by_cases hunt : IsUntruthfulPair (strongMajorityQuery H d (geomWeight H d c₀)) target p
          · have hag := agreesOnPair_symm.mpr (isUntruthfulPair_iff.mp hunt)
            rw [geomStepWeight_of_agreesOnPair hag, ih ht,
              untruthfulCount_cons_of_isUntruthfulPair hunt [], untruthfulCount_nil]; ring
          · have htr := not_isUntruthfulPair_iff.mp hunt
            have hnag := agreesOnPair_symm.not.mpr (isTruthfulPair_iff.mp htr)
            rw [geomStepWeight_of_not_agreesOnPair hnag, ih ht,
              untruthfulCount_cons_of_isTruthfulPair htr [], untruthfulCount_nil, add_zero]
  have hzpow : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
    rw [zpow_neg, zpow_natCast, one_div_pow, one_div]
  rw [hzpow, heq hh]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hunt_le

/-! ### Central hyperplane arrangement bound and geometric class cardinality -/

private def RealizesSign {V : Type*} (φ : V → ℝ) (w : V) : Bool → Prop
  | true => 0 < φ w
  | false => φ w < 0
private lemma realizesSign_iff {V : Type*} (φ : V → ℝ) (w : V) (b : Bool) :
    RealizesSign φ w b ↔ φ w ≠ 0 ∧ b = decide (0 < φ w) := by
  cases b <;> simp only [RealizesSign]
  · refine ⟨fun h ↦ ⟨h.ne, by simp [not_lt.mpr h.le]⟩, fun ⟨hne, hdec⟩ ↦ ?_⟩
    simp only [Bool.false_eq, decide_eq_false_iff_not, not_lt] at hdec
    exact lt_of_le_of_ne hdec hne
  · exact ⟨fun h ↦ ⟨h.ne', by simp [h]⟩, fun ⟨_, hdec⟩ ↦ by simpa using hdec⟩
private lemma realizesSign_comb {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : V →ₗ[ℝ] ℝ)
    {wp wm : V} {ap am : ℝ} {b : Bool} (hap : 0 < ap) (ham : 0 < am)
    (hp : RealizesSign φ wp b) (hm : RealizesSign φ wm b) :
    RealizesSign φ (ap • wp + am • wm) b := by
  cases b <;> simp only [RealizesSign, map_add, map_smul, smul_eq_mul] at *
  · exact add_neg (mul_neg_of_pos_of_neg hap hp) (mul_neg_of_pos_of_neg ham hm)
  · exact add_pos (mul_pos hap hp) (mul_pos ham hm)
private noncomputable def regionFinset {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (f : Fin m → (V →ₗ[ℝ] ℝ)) : Finset (Fin m → Bool) := by
  classical exact Finset.univ.filter fun σ ↦ ∃ w : V, ∀ r : Fin m, RealizesSign (f r) w (σ r)
private lemma sum_range_succ_choose_succ (d k : ℕ) :
    ∑ r ∈ Finset.range (d + 1), (k + 1).choose r =
      (∑ r ∈ Finset.range (d + 1), k.choose r) + ∑ r ∈ Finset.range d, k.choose r := by
  rw [Finset.sum_range_succ' _ d, Nat.choose_zero_right]
  have hsum : ∑ i ∈ Finset.range d, (k + 1).choose (i + 1) =
      (∑ i ∈ Finset.range d, k.choose i) + ∑ i ∈ Finset.range d, k.choose (i + 1) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ Nat.choose_succ_succ k i
  have hrhs := Finset.sum_range_succ' (fun r ↦ k.choose r) d
  rw [Nat.choose_zero_right] at hrhs; omega

private lemma card_regionFinset_le_aux :
    ∀ (k : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (d : ℕ),
      Module.finrank ℝ V ≤ d → (f : Fin (k + 1) → (V →ₗ[ℝ] ℝ)) →
      (regionFinset f).card ≤ 2 * ∑ r ∈ Finset.range d, k.choose r
  | _, V, _, _, _, 0, hd, f => by
    classical have hsub : Subsingleton V := Module.finrank_zero_iff.mp (Nat.le_zero.mp hd)
    have hemp : regionFinset f = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun σ hσ ↦ by
      simp only [regionFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact ((realizesSign_iff _ _ _).mp (hσ.choose_spec 0)).1
        (by rw [Subsingleton.elim hσ.choose 0, map_zero])
    simp [hemp]
  | 0, _, _, _, _, d + 1, _, f => by
    classical
    have hle2 : (regionFinset f).card ≤ 2 :=
      (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    have h1 : 1 ≤ ∑ r ∈ Finset.range (d + 1), (0 : ℕ).choose r := by
      rw [Finset.sum_range_succ' _ d]; simp
    omega
  | k + 1, V, _, _, _, d + 1, hd, f => by
    classical
    let fInit : Fin (k + 1) → (V →ₗ[ℝ] ℝ) := fun i ↦ f i.castSucc
    let fLast : V →ₗ[ℝ] ℝ := f (Fin.last (k + 1))
    let S := regionFinset f; let SInit := regionFinset fInit
    let initB : (Fin (k + 2) → Bool) → (Fin (k + 1) → Bool) := Fin.init
    let ISlice (b : Bool) := (S.filter fun σ ↦ σ (Fin.last (k + 1)) = b).image initB
    have hS_sub : S ⊆ (S.filter fun σ ↦ σ (Fin.last (k + 1)) = true) ∪
        (S.filter fun σ ↦ σ (Fin.last (k + 1)) = false) := fun σ hσ ↦ by
      cases hb : σ (Fin.last (k + 1))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hσ, hb⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hσ, hb⟩)
    have hinj_slice : ∀ b, Set.InjOn initB ((S.filter fun σ ↦ σ (Fin.last (k + 1)) = b) : Set _) :=
      fun _ _ h₁ _ h₂ heq ↦ funext (Fin.lastCases
        (((Finset.mem_filter.mp h₁).2).trans ((Finset.mem_filter.mp h₂).2).symm)
        fun j ↦ congrFun heq j)
    have hISlice_sub : ∀ b, ISlice b ⊆ SInit := fun _ _ hτ ↦ by
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ; have hσS := (Finset.mem_filter.mp hσ).1
      simp only [S, SInit, regionFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hσS ⊢
      exact ⟨hσS.choose, fun r ↦ hσS.choose_spec r.castSucc⟩
    have hcard_split : S.card ≤ SInit.card + (ISlice true ∩ ISlice false).card := by
      have h1 := (Finset.card_le_card hS_sub).trans (Finset.card_union_le _ _)
      have h2 := (Finset.card_union_add_card_inter (ISlice true) (ISlice false)).symm
      rw [Finset.card_image_of_injOn (hinj_slice true),
        Finset.card_image_of_injOn (hinj_slice false)] at h2
      have h3 := Finset.card_le_card (Finset.union_subset (hISlice_sub true) (hISlice_sub false))
      omega
    have hSInit_le := card_regionFinset_le_aux k (d + 1) hd fInit
    have hInter_le : (ISlice true ∩ ISlice false).card ≤ 2 * ∑ r ∈ Finset.range d, k.choose r := by
      by_cases hne : (ISlice true ∩ ISlice false).Nonempty
      · obtain ⟨τ₀, hτ₀⟩ := hne
        obtain ⟨σ₀, hσ₀, _⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hτ₀).1
        have hmem₀ := (Finset.mem_filter.mp hσ₀).1
        simp only [S, regionFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem₀
        obtain ⟨w₀, hw₀⟩ := hmem₀
        have hw₀_ne := ((realizesSign_iff _ _ _).mp (hw₀ (Fin.last (k + 1)))).1
        have hker_le : Module.finrank ℝ (LinearMap.ker fLast) ≤ d := by
          have hrn := LinearMap.finrank_range_add_finrank_ker fLast
          have htop : LinearMap.range fLast = ⊤ := top_unique fun r _ ↦ ⟨(r / fLast w₀) • w₀, by
            simp only [LinearMap.map_smul, smul_eq_mul]; exact div_mul_cancel₀ r hw₀_ne⟩
          rw [htop, finrank_top, Module.finrank_self] at hrn; omega
        let fKer : Fin (k + 1) → (LinearMap.ker fLast →ₗ[ℝ] ℝ) := fun i ↦ (fInit i).domRestrict _
        have hInter_sub : ISlice true ∩ ISlice false ⊆ regionFinset fKer := fun τ hτ ↦ by
          obtain ⟨htr_im, hfa_im⟩ := Finset.mem_inter.mp hτ
          obtain ⟨σp, hσp, hinit_p⟩ := Finset.mem_image.mp htr_im
          obtain ⟨σm, hσm, hinit_m⟩ := Finset.mem_image.mp hfa_im
          obtain ⟨hσpS, hlast_p⟩ := Finset.mem_filter.mp hσp
          obtain ⟨hσmS, hlast_m⟩ := Finset.mem_filter.mp hσm
          simp only [S, regionFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hσpS hσmS ⊢
          obtain ⟨wp, hwp⟩ := hσpS; obtain ⟨wm, hwm⟩ := hσmS
          have hpos_p : 0 < fLast wp := by have h := hwp (Fin.last (k + 1)); rwa [hlast_p] at h
          have hneg_m : fLast wm < 0 := by have h := hwm (Fin.last (k + 1)); rwa [hlast_m] at h
          refine ⟨⟨(-fLast wm) • wp + (fLast wp) • wm, by
            rw [LinearMap.mem_ker]; simp only [map_add, map_smul, smul_eq_mul]; ring⟩,
            fun r ↦ realizesSign_comb (fInit r) (neg_pos.mpr hneg_m) hpos_p ?_ ?_⟩
          · rw [← congrFun hinit_p r]; exact hwp r.castSucc
          · rw [← congrFun hinit_m r]; exact hwm r.castSucc
        exact (Finset.card_le_card hInter_sub).trans (card_regionFinset_le_aux k d hker_le fKer)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    have hpascal := sum_range_succ_choose_succ d k
    dsimp only [S, SInit] at hcard_split hSInit_le ⊢; omega
private lemma card_regionFinset_le {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {d m : ℕ} (hd : Module.finrank ℝ V ≤ d) (hm : 1 ≤ m) (f : Fin m → (V →ₗ[ℝ] ℝ)) :
    (regionFinset f).card ≤ 2 * ∑ r ∈ Finset.range d, (m - 1).choose r := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]; exact card_regionFinset_le_aux k d hd f

/-- **Central hyperplane arrangement bound**: `m ≥ 1` central hyperplanes `ker (f r)` in a real
vector space `V` of dimension at most `d` partition `V \ ⋃ r, ker (f r)` into at most
`2 * ∑ r ∈ Finset.range d, (m - 1).choose r` strict sign patterns. -/
theorem central_hyperplane_regions_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {d m : ℕ} (hd : Module.finrank ℝ V ≤ d) (hm : 1 ≤ m)
    (f : Fin m → (V →ₗ[ℝ] ℝ)) :
    Nat.card {σ : Fin m → Bool //
      ∃ w : V, (∀ r : Fin m, f r w ≠ 0) ∧ ∀ r : Fin m, σ r = decide (0 < f r w)} ≤
      2 * ∑ r ∈ Finset.range d, (m - 1).choose r := by
  classical
  have hcard : Nat.card {σ : Fin m → Bool //
      ∃ w : V, (∀ r : Fin m, f r w ≠ 0) ∧ ∀ r : Fin m, σ r = decide (0 < f r w)} =
      (regionFinset f).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext σ
    simp only [regionFinset, Finset.mem_filter, Finset.mem_univ, true_and, realizesSign_iff,
      forall_and]
  rw [hcard]; exact card_regionFinset_le hd hm f

/-- Every `d`-dimensional geometric ranking class `H` over `n ≥ 2` items has size at most
`2 * ∑ r ∈ Finset.range d, (n.choose 2 - 1).choose r`. -/
theorem card_classFinset_le {n d : ℕ} {H : Set (Perm (Fin n))}
    (hgeom : IsGeometricRankingClass d H) (hn : 2 ≤ n) :
    (classFinset H).card ≤ 2 * ∑ r ∈ Finset.range d, (n.choose 2 - 1).choose r := by
  classical obtain ⟨v, hv⟩ := (isGeometricRankingClass_def d H).mp hgeom
  let P2 := (Finset.univ : Finset (Fin n)).powersetCard 2
  have hP2_card : Fintype.card P2 = n.choose 2 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]
  let e : Fin (n.choose 2) ≃ P2 := (Fintype.equivFinOfCardEq hP2_card).symm
  have hpair : ∀ r : Fin (n.choose 2), ∃ p : Fin n × Fin n, p.1 ≠ p.2 ∧ (e r).1 = {p.1, p.2} :=
    fun r ↦ by
      obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp (e r).2).2
      exact ⟨(x, y), hxy, hs⟩
  let pr : Fin (n.choose 2) → Fin n × Fin n := fun r ↦ (hpair r).choose
  let f : Fin (n.choose 2) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) := fun r ↦
    { toFun := fun w ↦ ⟪v (pr r).2 - v (pr r).1, w⟫
      map_add' := fun x y ↦ inner_add_right _ x y
      map_smul' := fun c x ↦ by simp [real_inner_smul_right] }
  let toSign : Perm (Fin n) → (Fin (n.choose 2) → Bool) :=
    fun π r ↦ decide (π.symm (pr r).1 < π.symm (pr r).2)
  have hmaps : Set.MapsTo toSign (classFinset H : Set _) (regionFinset f : Set _) := fun π hπ ↦ by
    obtain ⟨w, hw⟩ := hv π (mem_classFinset_iff.mp hπ)
    simp only [Finset.mem_coe, regionFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨w, fun r ↦ ?_⟩
    rcases precedes_total_of_ne π (hpair r).choose_spec.1 with h1 | h2
    · have hlt := ((isDirectionInduced_def v w π).mp hw _ _).mp h1
      have hd_eq : toSign π r = true := decide_eq_true (precedes_iff.mp h1)
      change RealizesSign (f r) w (toSign π r); rw [hd_eq]
      change 0 < ⟪v (pr r).2 - v (pr r).1, w⟫; rw [inner_sub_left]; linarith
    · have hlt := ((isDirectionInduced_def v w π).mp hw _ _).mp h2
      have hd_eq : toSign π r = false := decide_eq_false (precedes_iff.not.mp (precedes_asymm h2))
      change RealizesSign (f r) w (toSign π r); rw [hd_eq]
      change ⟪v (pr r).2 - v (pr r).1, w⟫ < 0; rw [inner_sub_left]; linarith
  have hinj : Set.InjOn toSign (classFinset H : Set _) := fun π _ τ _ heq ↦ by
    apply eq_of_forall_precedes_iff; intro a b
    by_cases hab : a = b
    · subst hab; exact ⟨fun h ↦ (precedes_irrefl π a h).elim, fun h ↦ (precedes_irrefl τ a h).elim⟩
    · let r := e.symm ⟨{a, b}, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair hab⟩⟩
      have hset : ({(pr r).1, (pr r).2} : Finset (Fin n)) = {a, b} :=
        (hpair r).choose_spec.2.symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
      have hmk : mkItemPair (hpair r).choose_spec.1 = mkItemPair hab := by
        rw [mkItemPair_def, mkItemPair_def]
        exact Subtype.ext (Sym2.ext fun z ↦ by simpa using Finset.ext_iff.mp hset z)
      have hr : AgreesOnPair π τ (mkItemPair (hpair r).choose_spec.1) := by
        rw [agreesOnPair_mkItemPair]; simpa [toSign, precedes_iff] using congrFun heq r
      rwa [hmk, agreesOnPair_mkItemPair] at hr
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≤ d := by rw [finrank_euclideanSpace_fin]
  exact (Finset.card_le_card_of_injOn toSign hmaps hinj).trans
    (card_regionFinset_le hdim (Nat.choose_pos hn) f)

private lemma sum_range_choose_le_pow :
    ∀ (m k : ℕ), ∑ r ∈ Finset.range (k + 1), m.choose r ≤ (m + 1) ^ k
  | 0, k => by rw [Finset.sum_range_succ' _ k]; simp
  | _ + 1, 0 => by simp
  | m + 1, k + 1 => by
    rw [sum_range_succ_choose_succ (k + 1) m]
    calc (∑ r ∈ Finset.range (k + 2), m.choose r) + ∑ r ∈ Finset.range (k + 1), m.choose r
      _ ≤ (m + 1) ^ (k + 1) + (m + 1) ^ k :=
          Nat.add_le_add (sum_range_choose_le_pow m (k + 1)) (sum_range_choose_le_pow m k)
      _ = (m + 2) * (m + 1) ^ k := by ring
      _ ≤ (m + 2) * (m + 2) ^ k :=
          Nat.mul_le_mul_left (m + 2) (Nat.pow_le_pow_left (Nat.le_succ (m + 1)) k)
      _ = (m + 2) ^ (k + 1) := by ring
private lemma log_natCast_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases (show n = 0 ∨ 1 ≤ n by omega) with rfl | hn1; · simp
  exact Real.log_nonneg (by exact_mod_cast hn1)

/-- Logarithmic cardinality bound `log |H| ≤ 2 * d * log n` for any `d`-dimensional geometric
ranking class over `n ≥ 2` items with `d ≥ 1`. -/
theorem log_card_classFinset_le {n d : ℕ} {H : Set (Perm (Fin n))}
    (hgeom : IsGeometricRankingClass d H) (hn : 2 ≤ n) (hd : 1 ≤ d) :
    Real.log ((classFinset H).card : ℝ) ≤ 2 * (d : ℝ) * Real.log (n : ℝ) := by
  by_cases hcard0 : (classFinset H).card = 0
  · rw [hcard0, Nat.cast_zero, Real.log_zero]; have := log_natCast_nonneg n; positivity
  · have hcard_pos : 0 < ((classFinset H).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hcard0
    have hN_pos : 1 ≤ n.choose 2 := Nat.choose_pos hn
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have hchoose_le : n.choose 2 ≤ n ^ 2 := by
      have h2 : n.choose 2 * 2 = n * (n - 1) := Nat.choose_two_right n ▸
        Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
      have hmn := Nat.mul_le_mul_left n (Nat.sub_le n 1); have hsq : n * n = n ^ 2 := by ring
      omega
    have hcard_pow : (classFinset H).card ≤ n ^ (2 * (k + 1)) := calc (classFinset H).card
      _ ≤ 2 * ∑ r ∈ Finset.range (k + 1), (n.choose 2 - 1).choose r := card_classFinset_le hgeom hn
      _ ≤ 2 * (n.choose 2 - 1 + 1) ^ k :=
          Nat.mul_le_mul_left 2 (sum_range_choose_le_pow (n.choose 2 - 1) k)
      _ = 2 * (n.choose 2) ^ k := by rw [Nat.sub_add_cancel hN_pos]
      _ ≤ n ^ 2 * (n ^ 2) ^ k := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left hchoose_le k)
      _ = n ^ (2 * (k + 1)) := by ring
    calc Real.log ((classFinset H).card : ℝ)
      _ ≤ Real.log ((n ^ (2 * (k + 1)) : ℕ) : ℝ) :=
          Real.log_le_log hcard_pos (by exact_mod_cast hcard_pow)
      _ = Real.log ((n : ℝ) ^ (2 * (k + 1))) := by push_cast; rfl
      _ = 2 * ((k + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by rw [Real.log_pow]; push_cast; ring

/-- Nonempty `d`-dimensional geometric ranking classes on `n ≥ 2` items satisfy `d ≥ 1`. -/
theorem one_le_dim_of_mem_geometricRankingClass {n d : ℕ} {H : Set (Perm (Fin n))}
    {target : Perm (Fin n)} (hgeom : IsGeometricRankingClass d H) (hn : 2 ≤ n)
    (ht : target ∈ H) : 1 ≤ d := by
  by_contra hd0; obtain rfl : d = 0 := by omega
  obtain ⟨v, hv⟩ := (isGeometricRankingClass_def 0 H).mp hgeom; obtain ⟨w, hw⟩ := hv target ht
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  rcases precedes_total_of_ne target (Fin.ne_of_val_ne Nat.zero_ne_one : i₀ ≠ i₁) with h | h <;>
  · have hlt := ((isDirectionInduced_def v w target).mp hw _ _).mp h
    rw [Subsingleton.elim w 0, inner_zero_right, inner_zero_right] at hlt; exact lt_irrefl 0 hlt

/-! ### Main deterministic upper bound for geometric ranking classes -/

/-- Counterexample-round upper bound for `geometricLearner H d`: against any admissible `k`-lie
oracle for `target ∈ H`, the number of counterexample rounds `T` satisfies
`T ≤ 8 * (d^2 * log n + d * k)`. -/
theorem counterexample_rounds_le_geometricLearner {n d k T : ℕ} {H : Set (Perm (Fin n))}
    {target : Perm (Fin n)} {O : CounterexampleOracle n} {qs : List (Perm (Fin n))}
    {cs : List (ItemPair n)} (hgeom : IsGeometricRankingClass d H) (ht : target ∈ H)
    (hO : IsAdmissibleOracle k target O)
    (hh : counterexampleHistory (geometricLearner H d) O T = some (qs, cs)) :
    (T : ℝ) ≤ 8 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) + (d : ℝ) * (k : ℝ)) := by
  obtain ⟨_, hlenC, _, _⟩ := counterexampleHistory_eq_some_spec hh
  have hlogn := log_natCast_nonneg n
  by_cases hn : 2 ≤ n
  · have hd1 : 1 ≤ d := one_le_dim_of_mem_geometricRankingClass hgeom hn ht
    let x : ℝ := 1 / (2 * ((d : ℝ) + 1))
    have hd_pos : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hx_pos : 0 < x := by positivity
    have h1mx_pos : 0 < 1 - x := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
        (show (4 : ℝ) ≤ 2 * ((d : ℝ) + 1) by linarith)]
    have hlow := target_geomWeight_ge hO hh
    have hle_tot : geomWeight H d cs target ≤ geomTotalWeight H (geomWeight H d cs) :=
      geomTotalWeight_def H _ ▸ Finset.single_le_sum (fun π _ ↦ (geomWeight_pos H d cs π).le)
        (mem_classFinset_iff.mpr ht)
    have htot_le : geomTotalWeight H (geomWeight H d cs) ≤
        ((classFinset H).card : ℝ) * (1 - x) ^ T := by
      simpa [x, hlenC] using geomTotalWeight_geomWeight_le hgeom ⟨target, ht⟩ cs
    have hineq : (2 : ℝ)⁻¹ ^ k ≤ ((classFinset H).card : ℝ) * (1 - x) ^ T := by
      linarith [show (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ)⁻¹ ^ k by rw [zpow_neg, zpow_natCast, inv_pow]]
    have hcard_pos : 0 < ((classFinset H).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨target, mem_classFinset_iff.mpr ht⟩
    have hlog_ineq := Real.log_le_log (by positivity) hineq
    rw [Real.log_pow, Real.log_inv, Real.log_mul hcard_pos.ne' (pow_pos h1mx_pos T).ne',
      Real.log_pow] at hlog_ineq
    have hlog1mx : Real.log (1 - x) ≤ -x := by
      have hexp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      simpa using Real.log_le_log h1mx_pos hexp
    have hTx : (T : ℝ) * x ≤ Real.log ((classFinset H).card : ℝ) + (k : ℝ) * Real.log 2 := by
      linarith [mul_le_mul_of_nonneg_left (show x ≤ -Real.log (1 - x) by linarith)
        (Nat.cast_nonneg T)]
    have hT_mid : (T : ℝ) ≤
        2 * ((d : ℝ) + 1) * (Real.log ((classFinset H).card : ℝ) + (k : ℝ) * Real.log 2) := by
      have hmul := mul_le_mul_of_nonneg_left hTx (by positivity : (0 : ℝ) ≤ 2 * ((d : ℝ) + 1))
      have hlhs : 2 * ((d : ℝ) + 1) * ((T : ℝ) * x) = (T : ℝ) := by dsimp [x]; field_simp
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa using Real.log_le_log (by norm_num) hexp1
    have hsum_le : Real.log ((classFinset H).card : ℝ) + (k : ℝ) * Real.log 2 ≤
        2 * (d : ℝ) * Real.log (n : ℝ) + (k : ℝ) := by
      linarith [log_card_classFinset_le hgeom hn hd1,
        mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)]
    have hstep1 : 2 * ((d : ℝ) + 1) *
        (Real.log ((classFinset H).card : ℝ) + (k : ℝ) * Real.log 2) ≤
        4 * (d : ℝ) * (2 * (d : ℝ) * Real.log (n : ℝ) + (k : ℝ)) :=
      (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hdk : 0 ≤ (d : ℝ) * (k : ℝ) := by positivity
    nlinarith
  · have hT0 : T = 0 := by
      by_contra hT_ne; have hpos : 0 < cs.length := by omega
      obtain ⟨s, hs⟩ := cs[0]; induction s using Sym2.ind with
      | _ i j => exact Sym2.mk_isDiag_iff.not.mp hs (Fin.ext (by omega))
    subst hT0; rw [Nat.cast_zero]; positivity

/-- **Deterministic upper bound for geometric ranking classes**: there exists an absolute
constant `C > 0` such that for every `d`-dimensional geometric ranking class `H` over `n` items,
`geometricLearner H d` makes at most `O(d^2 log n + d k)` queries against any admissible `k`-lie
counterexample oracle. -/
theorem geometric_rankings_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (n d : ℕ) (H : Set (Equiv.Perm (Fin n))),
      IsGeometricRankingClass d H →
      (∀ k : ℕ, worstCaseDetQueries H k (geometricLearner H d) ≤
        ENNReal.ofReal (C * ((d : ℝ) ^ 2 * Real.log (n : ℝ) + (d : ℝ) * (k : ℝ)) + 1)) ∧
      (2 ≤ n → ∀ k : ℕ, worstCaseDetQueries H k (geometricLearner H d) ≤
        ENNReal.ofReal (C * ((d : ℝ) ^ 2 * Real.log (n : ℝ) + (d : ℝ) * (k : ℝ)))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨8 + 1 / Real.log 2, by positivity, fun n d H hgeom ↦ ?_⟩
  let B (k : ℕ) : ℝ := (d : ℝ) ^ 2 * Real.log (n : ℝ) + (d : ℝ) * (k : ℝ)
  have hB0 : ∀ k, 0 ≤ B k := fun k ↦ by have := log_natCast_nonneg n; dsimp [B]; positivity
  have hbase : ∀ k target, target ∈ H → ∀ O, IsAdmissibleOracle k target O →
      queryCount (geometricLearner H d) O ≤ ENNReal.ofReal (8 * B k + 1) :=
    fun k target ht O hO ↦ queryCount_le_add_one_of_counterexample_bound
      (mul_nonneg (by norm_num) (hB0 k))
      fun T qs cs hh ↦ counterexample_rounds_le_geometricLearner hgeom ht hO hh
  refine ⟨fun k ↦ worstCaseDetQueries_le_iff.mpr fun target ht O hO ↦ ?_,
    fun hn k ↦ worstCaseDetQueries_le_iff.mpr fun target ht O hO ↦ ?_⟩
  · refine (hbase k target ht O hO).trans (ENNReal.ofReal_le_ofReal ?_)
    have hdiv : 0 ≤ (1 / Real.log 2) * B k := mul_nonneg (by positivity) (hB0 k)
    dsimp [B] at hdiv ⊢; linarith
  · refine (hbase k target ht O hO).trans (ENNReal.ofReal_le_ofReal ?_)
    have hd_cast : (1 : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast one_le_dim_of_mem_geometricRankingClass hgeom hn ht
    have hd_sq : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hd2_log : Real.log 2 ≤ (d : ℝ) ^ 2 * Real.log (n : ℝ) := by
      simpa using mul_le_mul hd_sq hlog_ge hlog2_pos.le (by positivity)
    have hdk : 0 ≤ (d : ℝ) * (k : ℝ) := by positivity
    have hB_ge : Real.log 2 ≤ B k := by dsimp [B]; linarith
    have h1_le : 1 ≤ (1 / Real.log 2) * B k := (one_div_mul_cancel hlog2_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hB_ge (by positivity))
    dsimp [B] at h1_le ⊢; linarith

end Papers.arxiv_2608_21579
