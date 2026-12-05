module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Eion Mulrenin, Cosmin
   Pohoata, "Two counterexamples to a conjecture about even cycles", arXiv:2603.24515 (v1),
   https://arxiv.org/abs/2603.24515v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24515.PlanarAuxCherry
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Wenger Graphs, Even-Cycle Freeness, and Theorem 3.1

This module formalizes under standard Lean axioms the Wenger graphs $W_k(F)$, Conlon's (2021)
Vandermonde proof of $C_4, C_6, C_{10}$-freeness, and the full quantitative, threshold,
prime-power, and asymptotic formulations of Theorem 3.1 from Conlon, Mulrenin, and Pohoata
(*Two counterexamples to a conjecture about even cycles*, arXiv:2603.24515v1):

1. **Wenger graphs $W_k(F)$**: `wengerDirection`, `wengerParallelClass`, `wengerLines`, and
   `wengerGraph`, together with parallel line-class verification (`1 ≤ k`), injectivity
   (`2 ≤ k`), bipartiteness, line count `(Fintype.card F) ^ k` (`2 ≤ k`), and edge count
   `(Fintype.card F) ^ (k + 1)` (`(Fintype.card F) ^ 6` for `k = 5`).
2. **Vandermonde linear independence and $C_4, C_6, C_{10}$-freeness**:
   `wengerDirection_linearIndependent` (for `m ≤ k` distinct parameters via Vandermonde
   non-singularity), the even-cycle linear-dependence obstruction
   `wengerGraph_cycle_even_obstruction` (`2 ≤ ℓ ≤ k`), and Conlon's $C_4$-freeness (`2 ≤ k`),
   $C_6$-freeness (`3 ≤ k`), and $C_{10}$-freeness (`5 ≤ k`, specializing to `W_5(F)`).
3. **Theorem 3.1**:
   the $O(q^{23/4})$ upper bound (`pointLineIncidenceGraph_fin_five_c8_bound` and `Subgraph`
   variant), the positive-density $C_8$-forcing thresholds over finite fields (`{u}`-polymorphic,
   both spanning `SimpleGraph` and `Subgraph` variants, and explicitly over `IsPrimePow q` with
   non-vacuity witnessed by `GaloisField`), the asymptotic `=O[atTop]` bound on the supremum
   over all prime-power incidence configurations, and a concrete witness on
   `wengerGraph (ZMod 5) 5`.

## Main declarations

- `Papers.arxiv_2603_24515.wengerDirection`,
  `Papers.arxiv_2603_24515.wengerParallelClass`,
  `Papers.arxiv_2603_24515.wengerLines`,
  `Papers.arxiv_2603_24515.wengerGraph`,
  `Papers.arxiv_2603_24515.isParallelLineClass_wengerParallelClass`,
  `Papers.arxiv_2603_24515.wengerParallelClass_injective`,
  `Papers.arxiv_2603_24515.isBipartite_wengerGraph`,
  `Papers.arxiv_2603_24515.natCard_wengerLines`,
  `Papers.arxiv_2603_24515.card_edgeFinset_wengerGraph`,
  `Papers.arxiv_2603_24515.card_edgeFinset_wengerGraph_fin_five`.
- `Papers.arxiv_2603_24515.wengerDirection_linearIndependent`,
  `Papers.arxiv_2603_24515.wengerGraph_cycle_even_obstruction`,
  `Papers.arxiv_2603_24515.free_cycleGraph_four_wengerGraph`,
  `Papers.arxiv_2603_24515.free_cycleGraph_six_wengerGraph`,
  `Papers.arxiv_2603_24515.free_cycleGraph_ten_wengerGraph`,
  `Papers.arxiv_2603_24515.free_cycleGraph_ten_wengerGraph_five`.
- `Papers.arxiv_2603_24515.pointLineIncidenceGraph_fin_five_c8_bound`,
  `Papers.arxiv_2603_24515.pointLineIncidenceGraph_fin_five_c8_bound_subgraph`,
  `Papers.arxiv_2603_24515.pointLineIncidenceGraph_fin_five_c8_threshold`,
  `Papers.arxiv_2603_24515.pointLineIncidenceGraph_fin_five_c8_threshold_subgraph`,
  `Papers.arxiv_2603_24515.pointLineIncidenceGraph_fin_five_primePow_threshold`,
  `Papers.arxiv_2603_24515.pointLineIncidenceGraph_fin_five_primePow_threshold_subgraph`,
  `Papers.arxiv_2603_24515.isBigO_sup_c8_free_pointLineIncidenceGraph_fin_five`,
  `Papers.arxiv_2603_24515.wengerGraph_zmod_five_witness`.

## Source correspondence

All references below are to `cycles.tex`:
- Section 3 (`cycles.tex:296-312`) and Conlon (2021, Theorem 1):
  `wengerDirection`, `wengerParallelClass`, `wengerLines`, `wengerGraph`,
  `wengerDirection_linearIndependent`, `wengerGraph_cycle_even_obstruction`,
  `free_cycleGraph_four_wengerGraph`, `free_cycleGraph_six_wengerGraph`,
  `free_cycleGraph_ten_wengerGraph`, `free_cycleGraph_ten_wengerGraph_five`.
- `\label{thm: main}` (`cycles.tex:316-325`):
  `pointLineIncidenceGraph_fin_five_c8_bound`,
  `pointLineIncidenceGraph_fin_five_c8_bound_subgraph`,
  `pointLineIncidenceGraph_fin_five_c8_threshold`,
  `pointLineIncidenceGraph_fin_five_c8_threshold_subgraph`,
  `pointLineIncidenceGraph_fin_five_primePow_threshold`,
  `pointLineIncidenceGraph_fin_five_primePow_threshold_subgraph`,
  `isBigO_sup_c8_free_pointLineIncidenceGraph_fin_five`.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Finset Function SimpleGraph
open scoped Affine

namespace Papers.arxiv_2603_24515

open scoped Papers.arxiv_2603_24515

/-! ### 1. Wenger Graphs $W_k(F)$ -/

section WengerGraphs

/-- The **moment-curve direction vector** $(1, a, a^2, \dots, a^{k-1})$ in `Fin k → F`. -/
def wengerDirection (F : Type*) [Field F] (k : ℕ) (a : F) : Fin k → F :=
  fun i : Fin k ↦ a ^ (i : ℕ)

/-- Definitional equality for `wengerDirection`. -/
theorem wengerDirection_def (F : Type*) [Field F] (k : ℕ) (a : F) :
    wengerDirection F k a = fun i : Fin k ↦ a ^ (i : ℕ) := by
  rfl

/-- Coordinate evaluation of `wengerDirection`. -/
@[simp, grind =]
theorem wengerDirection_apply (F : Type*) [Field F] (k : ℕ) (a : F) (i : Fin k) :
    wengerDirection F k a i = a ^ (i : ℕ) := by
  rfl

/-- The **Wenger parallel class** $\mathscr{L}_a$ of affine lines in `Fin k → F` with direction
spanned by `wengerDirection F k a`. -/
def wengerParallelClass (F : Type*) [Field F] (k : ℕ) (a : F) :
    Set (AffineSubspace F (Fin k → F)) :=
  parallelClassOfDir (F ∙ wengerDirection F k a)

/-- Definitional equality for `wengerParallelClass`. -/
theorem wengerParallelClass_def (F : Type*) [Field F] (k : ℕ) (a : F) :
    wengerParallelClass F k a = parallelClassOfDir (F ∙ wengerDirection F k a) := by
  rfl

/-- Membership characterization for `wengerParallelClass`. -/
@[simp, grind =]
theorem mem_wengerParallelClass {F : Type*} [Field F] {k : ℕ} {a : F}
    {L : AffineSubspace F (Fin k → F)} :
    L ∈ wengerParallelClass F k a ↔
      (L : Set (Fin k → F)).Nonempty ∧ L.direction = F ∙ wengerDirection F k a :=
  Iff.rfl

/-- For `1 ≤ k`, `wengerDirection F k a` is nonzero (coordinate `0` equals `1`) and therefore
`wengerParallelClass F k a` is a parallel line class. -/
theorem isParallelLineClass_wengerParallelClass {F : Type*} [Field F] {k : ℕ} (hk : 1 ≤ k)
    (a : F) : IsParallelLineClass (wengerParallelClass F k a) := by
  have hne : wengerDirection F k a ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, hk⟩
    simp at h0
  exact ⟨F ∙ wengerDirection F k a, finrank_span_singleton hne, rfl⟩

/-- For `2 ≤ k`, distinct field elements `a ≠ b` determine distinct Wenger parallel classes. -/
theorem wengerParallelClass_injective {F : Type*} [Field F] {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (wengerParallelClass F k) := by
  intro a b hab
  rw [wengerParallelClass_def, wengerParallelClass_def, parallelClassOfDir_inj] at hab
  have hmem : wengerDirection F k a ∈ F ∙ wengerDirection F k b :=
    hab ▸ Submodule.subset_span rfl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have h0 : c * b ^ 0 = a ^ 0 := by
    simpa [wengerDirection_apply] using congrFun hc ⟨0, by omega⟩
  have hc1 : c = 1 := by simpa using h0
  have h1 : c * b ^ 1 = a ^ 1 := by
    simpa [wengerDirection_apply] using congrFun hc ⟨1, hk⟩
  simpa [hc1] using h1.symm

/-- The **Wenger line set** $\mathscr{L} = \bigcup_{a \in F} \mathscr{L}_a$ in `Fin k → F`. -/
def wengerLines (F : Type*) [Field F] (k : ℕ) : Set (AffineSubspace F (Fin k → F)) :=
  ⋃ a : F, wengerParallelClass F k a

/-- Definitional equality for `wengerLines`. -/
theorem wengerLines_def (F : Type*) [Field F] (k : ℕ) :
    wengerLines F k = ⋃ a : F, wengerParallelClass F k a := by
  rfl

/-- Membership characterization for `wengerLines` in terms of `wengerParallelClass`. -/
theorem mem_wengerLines {F : Type*} [Field F] {k : ℕ} {L : AffineSubspace F (Fin k → F)} :
    L ∈ wengerLines F k ↔ ∃ a : F, L ∈ wengerParallelClass F k a :=
  Set.mem_iUnion

/-- Expanded `@[simp]` membership characterization for `wengerLines`. -/
@[simp, grind =]
theorem mem_wengerLines_iff {F : Type*} [Field F] {k : ℕ} {L : AffineSubspace F (Fin k → F)} :
    L ∈ wengerLines F k ↔
      ∃ a : F, (L : Set (Fin k → F)).Nonempty ∧ L.direction = F ∙ wengerDirection F k a := by
  simp [wengerLines_def]

/-- The **Wenger graph** $W_k(F)$ on `(Fin k → F) ⊕ ↥(wengerLines F k)`, defined as the
point–line bipartite incidence graph `pointLineIncidenceGraph F (wengerLines F k)`. -/
def wengerGraph (F : Type*) [Field F] (k : ℕ) :
    SimpleGraph ((Fin k → F) ⊕ ↥(wengerLines F k)) :=
  pointLineIncidenceGraph F (wengerLines F k)

/-- Definitional equality for `wengerGraph`. -/
theorem wengerGraph_def (F : Type*) [Field F] (k : ℕ) :
    wengerGraph F k = pointLineIncidenceGraph F (wengerLines F k) := by
  rfl

/-- Definitional expansion of adjacency in `wengerGraph F k`. -/
theorem wengerGraph_adj_def (F : Type*) [Field F] (k : ℕ)
    (u v : (Fin k → F) ⊕ ↥(wengerLines F k)) :
    (wengerGraph F k).Adj u v ↔
      match u, v with
      | .inl x, .inr ℓ => x ∈ (ℓ.1 : AffineSubspace F (Fin k → F))
      | .inr ℓ, .inl x => x ∈ (ℓ.1 : AffineSubspace F (Fin k → F))
      | _, _ => False := by
  cases u <;> cases v <;> rfl

/-- Adjacency in `wengerGraph F k` between a point `.inl x` and a line `.inr ℓ`. -/
@[simp, grind =]
theorem wengerGraph_adj_inl_inr {F : Type*} [Field F] {k : ℕ} {x : Fin k → F}
    {ℓ : wengerLines F k} :
    (wengerGraph F k).Adj (.inl x) (.inr ℓ) ↔ x ∈ (ℓ.1 : AffineSubspace F (Fin k → F)) :=
  Iff.rfl

/-- Adjacency in `wengerGraph F k` between a line `.inr ℓ` and a point `.inl x`. -/
@[simp, grind =]
theorem wengerGraph_adj_inr_inl {F : Type*} [Field F] {k : ℕ} {ℓ : wengerLines F k}
    {x : Fin k → F} :
    (wengerGraph F k).Adj (.inr ℓ) (.inl x) ↔ x ∈ (ℓ.1 : AffineSubspace F (Fin k → F)) :=
  Iff.rfl

/-- No two points are adjacent in `wengerGraph F k`. -/
@[simp]
theorem wengerGraph_adj_inl_inl {F : Type*} [Field F] {k : ℕ} {x y : Fin k → F} :
    ¬(wengerGraph F k).Adj (.inl x) (.inl y) :=
  id

/-- No two lines are adjacent in `wengerGraph F k`. -/
@[simp]
theorem wengerGraph_adj_inr_inr {F : Type*} [Field F] {k : ℕ} {ℓ₁ ℓ₂ : wengerLines F k} :
    ¬(wengerGraph F k).Adj (.inr ℓ₁) (.inr ℓ₂) :=
  id

/-- Classical decidability of adjacency in `wengerGraph F k`. -/
noncomputable scoped instance instDecidableRelWengerGraph (F : Type*) [Field F] (k : ℕ) :
    DecidableRel (wengerGraph F k).Adj :=
  Classical.decRel _

/-- The Wenger graph `wengerGraph F k` is bipartite. -/
theorem isBipartite_wengerGraph (F : Type*) [Field F] (k : ℕ) :
    (wengerGraph F k).IsBipartite :=
  isBipartite_pointLineIncidenceGraph F (wengerLines F k)

/-- For `2 ≤ k` and any finite field `F`, `wengerLines F k` has cardinality
`(Fintype.card F) ^ k`. -/
theorem natCard_wengerLines (F : Type*) [Field F] [Fintype F] {k : ℕ} (hk : 2 ≤ k) :
    Nat.card ↥(wengerLines F k) = (Fintype.card F) ^ k :=
  natCard_iUnion_parallelLineClasses_eq_pow (by omega : 1 ≤ k)
    (wengerParallelClass_injective hk) (fun a ↦ isParallelLineClass_wengerParallelClass
      (by omega : 1 ≤ k) a) rfl

/-- `Fintype.card` version of `natCard_wengerLines` for `2 ≤ k`. -/
theorem fintypeCard_wengerLines (F : Type*) [Field F] [Fintype F] {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card ↥(wengerLines F k) = (Fintype.card F) ^ k := by
  rw [← Nat.card_eq_fintype_card]
  exact natCard_wengerLines F hk

/-- Boundary behavior at `k = 1`: every parameter `a : F` yields the same parallel line class,
explaining why `2 ≤ k` is required for `wengerParallelClass_injective` and
`natCard_wengerLines`. -/
theorem wengerParallelClass_one_eq (F : Type*) [Field F] (a b : F) :
    wengerParallelClass F 1 a = wengerParallelClass F 1 b := by
  have hdir : wengerDirection F 1 a = wengerDirection F 1 b := by
    ext i
    simp [wengerDirection_apply]
  rw [wengerParallelClass_def, wengerParallelClass_def, hdir]

/-- At `k = 1`, `wengerLines F 1` collapses to the singleton `{⊤}` of cardinality `1` (for every
field `F`, finite or infinite). -/
theorem natCard_wengerLines_one (F : Type*) [Field F] :
    Nat.card ↥(wengerLines F 1) = 1 := by
  have htop : F ∙ wengerDirection F 1 0 = ⊤ := by
    rw [eq_top_iff]
    intro v _
    refine Submodule.mem_span_singleton.mpr ⟨v 0, ?_⟩
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [wengerDirection_apply]
  have hunion : wengerLines F 1 = {⊤} := by
    ext L
    rw [wengerLines_def]
    simp_rw [wengerParallelClass_one_eq F _ 0]
    rw [Set.iUnion_const, mem_wengerParallelClass, htop, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨x, hx⟩, hdir⟩ ↦ ?_, fun hL ↦ ?_⟩
    · ext y
      simp only [AffineSubspace.mem_top, iff_true]
      have hy : y -ᵥ x ∈ L.direction := hdir ▸ Submodule.mem_top
      simpa using AffineSubspace.vadd_mem_of_mem_direction hy hx
    · subst hL
      exact ⟨⟨0, AffineSubspace.mem_top F (Fin 1 → F) 0⟩,
        AffineSubspace.direction_top F (Fin 1 → F) (Fin 1 → F)⟩
  rw [hunion, Nat.card_unique]

/-- For `2 ≤ k` and any finite field `F`, `wengerGraph F k` has `(Fintype.card F) ^ (k + 1)`
edges. -/
theorem card_edgeFinset_wengerGraph (F : Type*) [Field F] [Fintype F] {k : ℕ} (hk : 2 ≤ k)
    [DecidableRel (wengerGraph F k).Adj] :
    #(wengerGraph F k).edgeFinset = (Fintype.card F) ^ (k + 1) := by
  rw [← card_edgeFinset_pointLineIncidenceGraph_iUnion_eq_pow
    (wengerParallelClass_injective hk)
    (fun a ↦ isParallelLineClass_wengerParallelClass (by omega : 1 ≤ k) a) rfl]
  rw [← Set.ncard_coe_finset (wengerGraph F k).edgeFinset, SimpleGraph.coe_edgeFinset,
    ← Set.ncard_coe_finset
      (pointLineIncidenceGraph F (⋃ i, wengerParallelClass F k i)).edgeFinset,
    SimpleGraph.coe_edgeFinset]
  rfl

/-- Specialization of `card_edgeFinset_wengerGraph` to `k = 5`: `wengerGraph F 5` has
`(Fintype.card F) ^ 6` edges. -/
theorem card_edgeFinset_wengerGraph_fin_five (F : Type*) [Field F] [Fintype F]
    [DecidableRel (wengerGraph F 5).Adj] :
    #(wengerGraph F 5).edgeFinset = (Fintype.card F) ^ 6 :=
  card_edgeFinset_wengerGraph F (by norm_num : 2 ≤ 5)

end WengerGraphs

/-! ### 2. Vandermonde Linear Independence and $C_4, C_6, C_{10}$-Freeness (`Con21`) -/

section CycleFreeness

/-- Any `m ≤ k` Wenger direction vectors `wengerDirection F k (f i)` for an injective parameter
map `f : Fin m → F` are linearly independent over `F`. -/
theorem wengerDirection_linearIndependent {F : Type*} [Field F] {k m : ℕ} (hm : m ≤ k)
    {f : Fin m → F} (hf : Function.Injective f) :
    LinearIndependent F (fun i : Fin m ↦ wengerDirection F k (f i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hcoord : ∀ i : Fin m, (∑ r : Fin m, g r * f r ^ (i : ℕ)) = 0 := fun i ↦ by
    have hi := congrFun hg ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
    simpa [wengerDirection_apply, smul_eq_mul] using hi
  have hg0 : g = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf hcoord
  simp [hg0]

private lemma cycleGraph_adj_iff_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a b : Fin n) :
    (SimpleGraph.cycleGraph n).Adj a b ↔ a - b = 1 ∨ b - a = 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hn
  subst hk
  convert SimpleGraph.cycleGraph_adj

private lemma cycleGraph_adj_add_one {n : ℕ} (hn : 2 ≤ n) [NeZero n] (a : Fin n) :
    (SimpleGraph.cycleGraph n).Adj a (a + 1) := by
  rw [cycleGraph_adj_iff_of_two_le hn]
  right
  exact add_sub_cancel_left a 1

private lemma exists_copy_inl_zero_of_copy {F : Type*} [Field F] {k ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (c : (SimpleGraph.cycleGraph (2 * ℓ)).Copy (wengerGraph F k)) :
    ∃ c' : (SimpleGraph.cycleGraph (2 * ℓ)).Copy (wengerGraph F k),
      ∃ x₀ : Fin k → F,
        let _ : NeZero (2 * ℓ) := ⟨by omega⟩
        c' 0 = .inl x₀ := by
  let _ : NeZero (2 * ℓ) := ⟨by omega⟩
  rcases h0 : c 0 with x₀ | ℓ₀
  · exact ⟨c, x₀, h0⟩
  · let cShift : (SimpleGraph.cycleGraph (2 * ℓ)).Copy (wengerGraph F k) :=
      ⟨{ toFun := fun j ↦ c (j + 1)
         map_rel' := fun {a b} hab ↦ c.toHom.map_adj <| by
           rw [cycleGraph_adj_iff_of_two_le (by omega : 2 ≤ 2 * ℓ)] at hab ⊢
           simpa [add_sub_add_right_eq_sub] using hab },
        fun a b hab ↦ add_right_cancel (c.injective hab)⟩
    have hadj01 : (SimpleGraph.cycleGraph (2 * ℓ)).Adj 0 1 := by
      simpa using cycleGraph_adj_add_one (by omega : 2 ≤ 2 * ℓ) 0
    have hadjW : (wengerGraph F k).Adj (c 0) (c 1) := c.toHom.map_adj hadj01
    rw [h0] at hadjW
    rcases h1 : c 1 with x₁ | ℓ₁
    · exact ⟨cShift, x₁, by change c (0 + 1) = .inl x₁; simpa using h1⟩
    · rw [h1] at hadjW
      exact False.elim hadjW

private lemma fin_succ_ne_self_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) [NeZero ℓ] (i : Fin ℓ) :
    i ≠ i + 1 := by
  intro h
  have h1 : (0 : Fin ℓ) = 1 := by
    calc (0 : Fin ℓ) = i - i := (sub_self i).symm
      _ = (i + 1) - i := by rw [← h]
      _ = 1 := add_sub_cancel_left i 1
  have h01 : (0 : ℕ) = 1 % ℓ := by simpa using congrArg Fin.val h1
  rw [Nat.mod_eq_of_lt (by omega : 1 < ℓ)] at h01
  omega

/-- **Conlon's (2021) even-cycle linear-dependence obstruction** for $W_k(F)$: whenever
`2 ≤ ℓ ≤ k` and `cycleGraph (2 * ℓ)` embeds into `wengerGraph F k`, traversing the cycle yields
`ℓ` direction parameters `a : Fin ℓ → F` with consecutive parameters distinct
(`∀ i, a i ≠ a (i + 1)`) and `ℓ` nonzero scalars `t : Fin ℓ → F` with
`∑ i, t i • wengerDirection F k (a i) = 0`. Grouping by distinct values `S = Finset.univ.image a`
and applying `wengerDirection_linearIndependent` forces every parameter in `S` to appear at least
twice, giving `2 * #S ≤ ℓ`. -/
theorem wengerGraph_cycle_even_obstruction {F : Type*} [Field F] [DecidableEq F] {k ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hk : ℓ ≤ k)
    (c : (SimpleGraph.cycleGraph (2 * ℓ)).Copy (wengerGraph F k)) :
    let _ : NeZero ℓ := ⟨by omega⟩
    ∃ a t : Fin ℓ → F,
      (∀ i : Fin ℓ, a i ≠ a (i + 1)) ∧
      (∀ i : Fin ℓ, t i ≠ 0) ∧
      (∑ i : Fin ℓ, t i • wengerDirection F k (a i) = 0) ∧
      (∀ s ∈ Finset.univ.image a,
        2 ≤ #(Finset.univ.filter fun i : Fin ℓ ↦ a i = s)) ∧
      2 * #(Finset.univ.image a) ≤ ℓ := by
  classical
  let _ : NeZero ℓ := ⟨by omega⟩
  let _ : NeZero (2 * ℓ) := ⟨by omega⟩
  obtain ⟨c₀, x₀, hx₀⟩ := exists_copy_inl_zero_of_copy hℓ c
  have hparity : ∀ (n : ℕ) (hn : n < 2 * ℓ),
      (n % 2 = 0 → ∃ x : Fin k → F, c₀ ⟨n, hn⟩ = .inl x) ∧
      (n % 2 = 1 → ∃ L : wengerLines F k, c₀ ⟨n, hn⟩ = .inr L) := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine ⟨fun _ ↦ ⟨x₀, hx₀⟩, fun h ↦ by omega⟩
    | succ n ih =>
      intro hn
      have hn' : n < 2 * ℓ := by omega
      have hstep : (⟨n, hn'⟩ : Fin (2 * ℓ)) + 1 = ⟨n + 1, hn⟩ := by
        ext
        change (n + 1 % (2 * ℓ)) % (2 * ℓ) = n + 1
        rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * ℓ), Nat.mod_eq_of_lt hn]
      have hadj : (SimpleGraph.cycleGraph (2 * ℓ)).Adj ⟨n, hn'⟩ ⟨n + 1, hn⟩ :=
        hstep ▸ cycleGraph_adj_add_one (by omega : 2 ≤ 2 * ℓ) ⟨n, hn'⟩
      have hadjW : (wengerGraph F k).Adj (c₀ ⟨n, hn'⟩) (c₀ ⟨n + 1, hn⟩) :=
        c₀.toHom.map_adj hadj
      obtain ⟨ihe, iho⟩ := ih hn'
      refine ⟨fun hmod ↦ ?_, fun hmod ↦ ?_⟩
      · obtain ⟨L, hL⟩ := iho (by omega)
        rw [hL] at hadjW
        rcases hsucc : c₀ ⟨n + 1, hn⟩ with x | L'
        · exact ⟨x, rfl⟩
        · rw [hsucc] at hadjW
          exact False.elim hadjW
      · obtain ⟨x, hx⟩ := ihe (by omega)
        rw [hx] at hadjW
        rcases hsucc : c₀ ⟨n + 1, hn⟩ with x' | L
        · rw [hsucc] at hadjW
          exact False.elim hadjW
        · exact ⟨L, rfl⟩
  let ev (i : Fin ℓ) : Fin (2 * ℓ) := ⟨2 * i.1, by omega⟩
  let od (i : Fin ℓ) : Fin (2 * ℓ) := ⟨2 * i.1 + 1, by omega⟩
  let x : Fin ℓ → (Fin k → F) := fun i ↦
    Classical.choose ((hparity (2 * i.1) (by omega)).1 (by omega))
  let L : Fin ℓ → wengerLines F k := fun i ↦
    Classical.choose ((hparity (2 * i.1 + 1) (by omega)).2 (by omega))
  have hx_eq : ∀ i : Fin ℓ, c₀ (ev i) = .inl (x i) := fun i ↦
    Classical.choose_spec ((hparity (2 * i.1) (by omega)).1 (by omega))
  have hL_eq : ∀ i : Fin ℓ, c₀ (od i) = .inr (L i) := fun i ↦
    Classical.choose_spec ((hparity (2 * i.1 + 1) (by omega)).2 (by omega))
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    have hce : c₀ (ev i) = c₀ (ev j) := by rw [hx_eq, hx_eq, hij]
    have hev := c₀.injective hce
    ext
    have hval := congrArg Fin.val hev
    dsimp [ev] at hval
    omega
  have hL_inj : Function.Injective L := fun i j hij ↦ by
    have hce : c₀ (od i) = c₀ (od j) := by rw [hL_eq, hL_eq, hij]
    have hod := c₀.injective hce
    ext
    have hval := congrArg Fin.val hod
    dsimp [od] at hval
    omega
  have hadj_ev_od : ∀ i : Fin ℓ, (SimpleGraph.cycleGraph (2 * ℓ)).Adj (ev i) (od i) := fun i ↦ by
    have hstep : ev i + 1 = od i := by
      ext
      change (2 * i.1 + 1 % (2 * ℓ)) % (2 * ℓ) = 2 * i.1 + 1
      rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * ℓ),
        Nat.mod_eq_of_lt (by omega : 2 * i.1 + 1 < 2 * ℓ)]
    exact hstep ▸ cycleGraph_adj_add_one (by omega : 2 ≤ 2 * ℓ) (ev i)
  have hadj_od_ev : ∀ i : Fin ℓ, (SimpleGraph.cycleGraph (2 * ℓ)).Adj (od i) (ev (i + 1)) :=
      fun i ↦ by
    have hstep : od i + 1 = ev (i + 1) := by
      ext
      change (2 * i.1 + 1 + 1 % (2 * ℓ)) % (2 * ℓ) = 2 * ((i.1 + 1 % ℓ) % ℓ)
      rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * ℓ), Nat.mod_eq_of_lt (by omega : 1 < ℓ),
        show 2 * i.1 + 1 + 1 = 2 * (i.1 + 1) by omega, Nat.mul_mod_mul_left]
    exact hstep ▸ cycleGraph_adj_add_one (by omega : 2 ≤ 2 * ℓ) (od i)
  have hx_mem_L : ∀ i : Fin ℓ, x i ∈ (L i).1 := fun i ↦ by
    have hW : (wengerGraph F k).Adj (c₀ (ev i)) (c₀ (od i)) := c₀.toHom.map_adj (hadj_ev_od i)
    rwa [hx_eq, hL_eq, wengerGraph_adj_inl_inr] at hW
  have hx_succ_mem_L : ∀ i : Fin ℓ, x (i + 1) ∈ (L i).1 := fun i ↦ by
    have hW : (wengerGraph F k).Adj (c₀ (od i)) (c₀ (ev (i + 1))) :=
      c₀.toHom.map_adj (hadj_od_ev i)
    rwa [hL_eq, hx_eq, wengerGraph_adj_inr_inl] at hW
  let a : Fin ℓ → F := fun i ↦ Classical.choose (mem_wengerLines.mp (L i).2)
  have ha_spec : ∀ i : Fin ℓ, (L i).1 ∈ wengerParallelClass F k (a i) := fun i ↦
    Classical.choose_spec (mem_wengerLines.mp (L i).2)
  have ha_ne : ∀ i : Fin ℓ, a i ≠ a (i + 1) := fun i heq ↦ by
    have h1 : (L i).1 ∈ parallelClassOfDir (F ∙ wengerDirection F k (a i)) := ha_spec i
    have h2 : (L (i + 1)).1 ∈ parallelClassOfDir (F ∙ wengerDirection F k (a i)) :=
      heq ▸ ha_spec (i + 1)
    have hLeq : (L i).1 = (L (i + 1)).1 :=
      eq_of_mem_parallelClassOfDir_of_mem h1 h2 (hx_succ_mem_L i) (hx_mem_L (i + 1))
    exact fin_succ_ne_self_of_two_le hℓ i (hL_inj (Subtype.ext hLeq))
  have hvsub : ∀ i : Fin ℓ, x (i + 1) - x i ∈ F ∙ wengerDirection F k (a i) := fun i ↦ by
    have hmem := AffineSubspace.vsub_mem_direction (hx_succ_mem_L i) (hx_mem_L i)
    rw [(mem_wengerParallelClass.mp (ha_spec i)).2] at hmem
    exact hmem
  let t : Fin ℓ → F := fun i ↦ Classical.choose (Submodule.mem_span_singleton.mp (hvsub i))
  have ht_spec : ∀ i : Fin ℓ, t i • wengerDirection F k (a i) = x (i + 1) - x i := fun i ↦
    Classical.choose_spec (Submodule.mem_span_singleton.mp (hvsub i))
  have ht_ne : ∀ i : Fin ℓ, t i ≠ 0 := fun i ht0 ↦ by
    have hdiff := ht_spec i
    rw [ht0, zero_smul] at hdiff
    have hxeq : x (i + 1) = x i := sub_eq_zero.mp hdiff.symm
    exact (fin_succ_ne_self_of_two_le hℓ i) (hx_inj hxeq).symm
  have hsum_zero : ∑ i : Fin ℓ, t i • wengerDirection F k (a i) = 0 := by
    simp_rw [ht_spec, Finset.sum_sub_distrib]
    have hshift : ∑ i : Fin ℓ, x (i + 1) = ∑ i : Fin ℓ, x i :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin ℓ)) x
    rw [hshift, sub_self]
  let S : Finset F := Finset.univ.image a
  have hS_le : #S ≤ ℓ := by
    calc #S ≤ #(Finset.univ : Finset (Fin ℓ)) := Finset.card_image_le
      _ = ℓ := Finset.card_fin ℓ
  let e : Fin #S ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let f : Fin #S → F := fun j ↦ (e j).1
  have hf_inj : Function.Injective f := Subtype.val_injective.comp e.injective
  have hli := wengerDirection_linearIndependent (hm := hS_le.trans hk) hf_inj
  have hcoeff_sum :
      (∑ j : Fin #S,
          (∑ i ∈ Finset.univ.filter fun i : Fin ℓ ↦ a i = f j, t i) •
            wengerDirection F k (f j)) = 0 := by
    calc
      (∑ j : Fin #S,
          (∑ i ∈ Finset.univ.filter fun i : Fin ℓ ↦ a i = f j, t i) •
            wengerDirection F k (f j))
        = ∑ s : S,
            (∑ i ∈ Finset.univ.filter fun i : Fin ℓ ↦ a i = s.1, t i) •
              wengerDirection F k s.1 :=
          Fintype.sum_equiv e _ (fun s : S ↦
            (∑ i ∈ Finset.univ.filter fun i : Fin ℓ ↦ a i = s.1, t i) •
              wengerDirection F k s.1) (fun _ ↦ rfl)
      _ = ∑ s ∈ S,
            (∑ i ∈ Finset.univ.filter fun i : Fin ℓ ↦ a i = s, t i) •
              wengerDirection F k s :=
          Finset.sum_coe_sort S (fun s ↦
            (∑ i ∈ Finset.univ.filter fun i : Fin ℓ ↦ a i = s, t i) •
              wengerDirection F k s)
      _ = ∑ s ∈ S,
            ∑ i ∈ Finset.univ.filter fun i : Fin ℓ ↦ a i = s,
              t i • wengerDirection F k (a i) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ i : Fin ℓ, t i • wengerDirection F k (a i) :=
          Finset.sum_fiberwise_of_maps_to
            (fun i _ ↦ Finset.mem_image_of_mem a (Finset.mem_univ i)) _
      _ = 0 := hsum_zero
  have hcoeff_zero_fin : ∀ j : Fin #S,
      (∑ i ∈ Finset.univ.filter fun i : Fin ℓ ↦ a i = f j, t i) = 0 :=
    (Fintype.linearIndependent_iff.mp hli) _ hcoeff_sum
  have hcoeff_zero : ∀ s ∈ S,
      (∑ i ∈ Finset.univ.filter fun i : Fin ℓ ↦ a i = s, t i) = 0 := fun s hs ↦ by
    have he := hcoeff_zero_fin (e.symm ⟨s, hs⟩)
    simpa [f] using he
  have hmult : ∀ s ∈ S, 2 ≤ #(Finset.univ.filter fun i : Fin ℓ ↦ a i = s) := by
    intro s hs
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hs
    have hne : (Finset.univ.filter fun i : Fin ℓ ↦ a i = s).Nonempty :=
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    have hpos : 1 ≤ #(Finset.univ.filter fun i : Fin ℓ ↦ a i = s) := hne.card_pos
    by_contra hlt
    have hcard1 : #(Finset.univ.filter fun i : Fin ℓ ↦ a i = s) = 1 := by omega
    obtain ⟨i₁, hi₁⟩ := Finset.card_eq_one.mp hcard1
    have hsum1 : (∑ i ∈ Finset.univ.filter fun i : Fin ℓ ↦ a i = s, t i) = t i₁ := by
      rw [hi₁, Finset.sum_singleton]
    exact ht_ne i₁ (hsum1 ▸ hcoeff_zero s hs)
  have hcard_le : 2 * #S ≤ ℓ := by
    calc 2 * #S = ∑ _s ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ s ∈ S, #(Finset.univ.filter fun i : Fin ℓ ↦ a i = s) := Finset.sum_le_sum hmult
      _ = #(Finset.univ : Finset (Fin ℓ)) := by
          symm
          exact Finset.card_eq_sum_card_fiberwise
            (fun i _ ↦ Finset.mem_image_of_mem a (Finset.mem_univ i))
      _ = ℓ := Finset.card_fin ℓ
  exact ⟨a, t, ha_ne, ht_ne, hsum_zero, hmult, hcard_le⟩

/-- For `2 ≤ k` and any field `F`, the Wenger graph `wengerGraph F k` is $C_4$-free. -/
theorem free_cycleGraph_four_wengerGraph {F : Type*} [Field F] {k : ℕ} (hk : 2 ≤ k) :
    (SimpleGraph.cycleGraph 4).Free (wengerGraph F k) := by
  classical
  rintro ⟨c⟩
  obtain ⟨a, _, ha, _, _, _, hcard⟩ :=
    wengerGraph_cycle_even_obstruction (by norm_num : 2 ≤ 2) hk c
  have h0 : a 0 ∈ Finset.univ.image a := Finset.mem_image_of_mem a (Finset.mem_univ 0)
  have h1 : a 1 ∈ Finset.univ.image a := Finset.mem_image_of_mem a (Finset.mem_univ 1)
  have hpair : ({a 0, a 1} : Finset F) ⊆ Finset.univ.image a := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact h0
    · exact Finset.mem_singleton.mp hz' ▸ h1
  have h2 : 2 ≤ #(Finset.univ.image a) := by
    calc 2 = #({a 0, a 1} : Finset F) := (Finset.card_pair (ha 0)).symm
      _ ≤ #(Finset.univ.image a) := Finset.card_le_card hpair
  omega

/-- For `3 ≤ k` and any field `F`, the Wenger graph `wengerGraph F k` is $C_6$-free. -/
theorem free_cycleGraph_six_wengerGraph {F : Type*} [Field F] {k : ℕ} (hk : 3 ≤ k) :
    (SimpleGraph.cycleGraph 6).Free (wengerGraph F k) := by
  classical
  rintro ⟨c⟩
  obtain ⟨a, _, ha, _, _, _, hcard⟩ :=
    wengerGraph_cycle_even_obstruction (by norm_num : 2 ≤ 3) hk c
  have h0 : a 0 ∈ Finset.univ.image a := Finset.mem_image_of_mem a (Finset.mem_univ 0)
  have h1 : a 1 ∈ Finset.univ.image a := Finset.mem_image_of_mem a (Finset.mem_univ 1)
  have hpair : ({a 0, a 1} : Finset F) ⊆ Finset.univ.image a := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact h0
    · exact Finset.mem_singleton.mp hz' ▸ h1
  have h2 : 2 ≤ #(Finset.univ.image a) := by
    calc 2 = #({a 0, a 1} : Finset F) := (Finset.card_pair (ha 0)).symm
      _ ≤ #(Finset.univ.image a) := Finset.card_le_card hpair
  omega

/-- For `5 ≤ k` and any field `F`, the Wenger graph `wengerGraph F k` is $C_{10}$-free. -/
theorem free_cycleGraph_ten_wengerGraph {F : Type*} [Field F] {k : ℕ} (hk : 5 ≤ k) :
    (SimpleGraph.cycleGraph 10).Free (wengerGraph F k) := by
  classical
  rintro ⟨c⟩
  obtain ⟨a, _, ha, _, _, _, hcard⟩ :=
    wengerGraph_cycle_even_obstruction (by norm_num : 2 ≤ 5) hk c
  have h01 : a 0 ≠ a 1 := by simpa using ha 0
  have hall : ∀ i : Fin 5, a i = a 0 ∨ a i = a 1 := fun i ↦ by
    by_contra hnot
    push Not at hnot
    have hsub : ({a 0, a 1, a i} : Finset F) ⊆ Finset.univ.image a := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem a (Finset.mem_univ _)
    have hcard3 : #({a 0, a 1, a i} : Finset F) = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hnot.2.symm]
      simp [h01, hnot.1.symm]
    have h3le : 3 ≤ #(Finset.univ.image a) := hcard3 ▸ Finset.card_le_card hsub
    omega
  have ha2 : a 2 = a 0 := (hall 2).resolve_right (ha 1).symm
  have ha3 : a 3 = a 1 := (hall 3).resolve_left (by rw [← ha2]; exact (ha 2).symm)
  have ha4 : a 4 = a 0 := (hall 4).resolve_right (by rw [← ha3]; exact (ha 3).symm)
  have h40 : a 4 ≠ a 0 := by simpa using ha 4
  exact h40 ha4

/-- Specialization of `free_cycleGraph_ten_wengerGraph` to `k = 5`: `wengerGraph F 5` is
$C_{10}$-free for every field `F`. -/
theorem free_cycleGraph_ten_wengerGraph_five (F : Type*) [Field F] :
    (SimpleGraph.cycleGraph 10).Free (wengerGraph F 5) :=
  free_cycleGraph_ten_wengerGraph (by norm_num : 5 ≤ 5)

end CycleFreeness

/-! ### 3. Theorem 3.1 -/

section TheoremMain

private lemma free_cycleGraph_spanningCoe_of_coe {V : Type*} {G : SimpleGraph V}
    (S : G.Subgraph) {m : ℕ} (hm : 3 ≤ m)
    (hfree : (SimpleGraph.cycleGraph m).Free S.coe) :
    (SimpleGraph.cycleGraph m).Free S.spanningCoe := by
  let _ : NeZero m := ⟨by omega⟩
  rintro ⟨c⟩
  have hverts : ∀ i : Fin m, c i ∈ S.verts := fun i ↦ by
    have hadj : (SimpleGraph.cycleGraph m).Adj i (i + 1) :=
      cycleGraph_adj_add_one (by omega : 2 ≤ m) i
    exact S.edge_vert (c.toHom.map_adj hadj)
  exact hfree ⟨⟨
    { toFun := fun i ↦ ⟨c i, hverts i⟩
      map_rel' := fun hadj ↦ c.toHom.map_adj hadj },
    fun _ _ hij ↦ c.injective (congrArg Subtype.val hij)⟩⟩

private lemma cycleGraph_isContained_coe_of_spanningCoe {V : Type*} {G : SimpleGraph V}
    (S : G.Subgraph) {m : ℕ} (hm : 3 ≤ m)
    (hcont : SimpleGraph.cycleGraph m ⊑ S.spanningCoe) :
    SimpleGraph.cycleGraph m ⊑ S.coe := by
  by_contra hnot
  exact free_cycleGraph_spanningCoe_of_coe S hm hnot hcont

private lemma card_edgeFinset_spanningCoe_eq_ncard_edgeSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} (S : G.Subgraph) [DecidableRel S.spanningCoe.Adj] :
    #S.spanningCoe.edgeFinset = S.edgeSet.ncard := by
  rw [← SimpleGraph.Subgraph.edgeSet_spanningCoe S, ← SimpleGraph.coe_edgeFinset,
    Set.ncard_coe_finset]

/-- **Theorem 3.1 (quantitative upper bound)**: for any finite field `F` of order `q`, any `q`
distinct parallel line classes `K : Fin q → Set (AffineSubspace F (Fin 5 → F))`, and any
$C_8$-free spanning subgraph `H ≤ pointLineIncidenceGraph F (⋃ i, K i)`,
`#H.edgeFinset ≤ 2 * q ^ (23 / 4)`. -/
theorem pointLineIncidenceGraph_fin_five_c8_bound {F : Type*} [Field F] [Fintype F]
    {K : Fin (Fintype.card F) → Set (AffineSubspace F (Fin 5 → F))}
    (hinj : Function.Injective K) (hK : ∀ i, IsParallelLineClass (K i))
    {H : SimpleGraph ((Fin 5 → F) ⊕ ↥(⋃ i, K i))} [DecidableRel H.Adj]
    (hH : H ≤ pointLineIncidenceGraph F (⋃ i, K i))
    (hfree : (SimpleGraph.cycleGraph 8).Free H) :
    (#H.edgeFinset : ℝ) ≤ 2 * (Fintype.card F : ℝ) ^ ((23 : ℝ) / 4) :=
  card_edgeFinset_le_of_free_cycleGraph_eight_fin_five hinj hK hH hfree

/-- **`Subgraph` version of `pointLineIncidenceGraph_fin_five_c8_bound`**: any $C_8$-free
`S : (pointLineIncidenceGraph F (⋃ i, K i)).Subgraph` satisfies
`S.edgeSet.ncard ≤ 2 * q ^ (23 / 4)`. -/
theorem pointLineIncidenceGraph_fin_five_c8_bound_subgraph {F : Type*} [Field F] [Fintype F]
    {K : Fin (Fintype.card F) → Set (AffineSubspace F (Fin 5 → F))}
    (hinj : Function.Injective K) (hK : ∀ i, IsParallelLineClass (K i))
    (S : (pointLineIncidenceGraph F (⋃ i, K i)).Subgraph)
    (hfree : (SimpleGraph.cycleGraph 8).Free S.coe) :
    (S.edgeSet.ncard : ℝ) ≤ 2 * (Fintype.card F : ℝ) ^ ((23 : ℝ) / 4) := by
  classical
  rw [← card_edgeFinset_spanningCoe_eq_ncard_edgeSet S]
  exact pointLineIncidenceGraph_fin_five_c8_bound hinj hK S.spanningCoe_le
    (free_cycleGraph_spanningCoe_of_coe S (by norm_num) hfree)

private lemma two_mul_rpow_23_div_4_lt_mul_pow_six {δ : ℝ} (hδ : 0 < δ) {q : ℕ}
    (hq1 : 1 ≤ q) (hq_lt : 16 / δ ^ 4 < (q : ℝ)) :
    2 * (q : ℝ) ^ ((23 : ℝ) / 4) < δ * (q : ℝ) ^ 6 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have h1 : 16 < (q : ℝ) * δ ^ 4 := (div_lt_iff₀ (by positivity : 0 < δ ^ 4)).mp hq_lt
  have h2 : 16 * (q : ℝ) ^ 23 < ((q : ℝ) * δ ^ 4) * (q : ℝ) ^ 23 :=
    mul_lt_mul_of_pos_right h1 (by positivity)
  have hrpow4 : ((2 : ℝ) * (q : ℝ) ^ ((23 : ℝ) / 4)) ^ 4 = 16 * (q : ℝ) ^ 23 := by
    rw [mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num, ← Real.rpow_natCast ((q : ℝ) ^ _),
      ← Real.rpow_mul hq_pos.le]
    norm_num
  have hrhs4 : (δ * (q : ℝ) ^ 6) ^ 4 = ((q : ℝ) * δ ^ 4) * (q : ℝ) ^ 23 := by ring
  by_contra hle
  push Not at hle
  have hpow : (δ * (q : ℝ) ^ 6) ^ 4 ≤ (2 * (q : ℝ) ^ ((23 : ℝ) / 4)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hle 4
  linarith

/-- **Theorem 3.1 (density threshold over finite fields `F : Type u`)**: for every `δ > 0`, there
exists `q₀` such that whenever `F` is a finite field with `q₀ ≤ Fintype.card F` and `K` is an
injective family of `Fintype.card F` parallel line classes in `Fin 5 → F`, every spanning subgraph
`H ≤ pointLineIncidenceGraph F (⋃ i, K i)` with at least `δ * q ^ 6` edges contains `C_8`. -/
theorem pointLineIncidenceGraph_fin_five_c8_threshold.{u} :
    ∀ δ : ℝ, 0 < δ → ∃ q₀ : ℕ,
      ∀ (F : Type u) [Field F] [Fintype F], q₀ ≤ Fintype.card F →
        ∀ (K : Fin (Fintype.card F) → Set (AffineSubspace F (Fin 5 → F))),
          Function.Injective K → (∀ i, IsParallelLineClass (K i)) →
          ∀ (H : SimpleGraph ((Fin 5 → F) ⊕ ↥(⋃ i, K i))) [DecidableRel H.Adj],
            H ≤ pointLineIncidenceGraph F (⋃ i, K i) →
            δ * (Fintype.card F : ℝ) ^ 6 ≤ (#H.edgeFinset : ℝ) →
            (SimpleGraph.cycleGraph 8) ⊑ H := by
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (16 / δ ^ 4)
  refine ⟨max 1 N, fun F _ _ hq K hinj hK H _ hH hdense ↦ ?_⟩
  by_contra hnot
  have hfree : (SimpleGraph.cycleGraph 8).Free H := hnot
  have hbound := pointLineIncidenceGraph_fin_five_c8_bound hinj hK hH hfree
  have hq1 : 1 ≤ Fintype.card F := (le_max_left 1 N).trans hq
  have hN_le : N ≤ Fintype.card F := (le_max_right 1 N).trans hq
  have hlt : 16 / δ ^ 4 < (Fintype.card F : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr hN_le)
  have hstrict := two_mul_rpow_23_div_4_lt_mul_pow_six hδ hq1 hlt
  linarith

/-- **`Subgraph` version of `pointLineIncidenceGraph_fin_five_c8_threshold.{u}`**. -/
theorem pointLineIncidenceGraph_fin_five_c8_threshold_subgraph.{u} :
    ∀ δ : ℝ, 0 < δ → ∃ q₀ : ℕ,
      ∀ (F : Type u) [Field F] [Fintype F], q₀ ≤ Fintype.card F →
        ∀ (K : Fin (Fintype.card F) → Set (AffineSubspace F (Fin 5 → F))),
          Function.Injective K → (∀ i, IsParallelLineClass (K i)) →
          ∀ (S : (pointLineIncidenceGraph F (⋃ i, K i)).Subgraph),
            δ * (Fintype.card F : ℝ) ^ 6 ≤ (S.edgeSet.ncard : ℝ) →
            (SimpleGraph.cycleGraph 8) ⊑ S.coe := by
  intro δ hδ
  obtain ⟨q₀, hq₀⟩ := pointLineIncidenceGraph_fin_five_c8_threshold.{u} δ hδ
  refine ⟨q₀, fun F _ _ hq K hinj hK S hdense ↦ ?_⟩
  classical
  have hdense' : δ * (Fintype.card F : ℝ) ^ 6 ≤ (#S.spanningCoe.edgeFinset : ℝ) := by
    rwa [card_edgeFinset_spanningCoe_eq_ncard_edgeSet S]
  exact cycleGraph_isContained_coe_of_spanningCoe S (by norm_num)
    (hq₀ F hq K hinj hK S.spanningCoe S.spanningCoe_le hdense')

/-- Every prime power `q` (`IsPrimePow q`) is the cardinality of a finite field `F : Type`,
witnessed by `GaloisField p n`. -/
theorem exists_field_card_eq_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q := by
  obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  refine ⟨GaloisField p n, inferInstance, inferInstance, ?_⟩
  rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne']

/-- **Theorem 3.1 (explicit prime-power formulation)**: for every `δ > 0`, there exists `q₀` such
that for every prime power `q ≥ q₀`, every finite field `F : Type u` of cardinality `q`, and every
family of `q` distinct parallel line classes in `Fin 5 → F`, every spanning subgraph
`H ≤ pointLineIncidenceGraph F (⋃ i, K i)` with at least `δ * q ^ 6` edges contains `C_8`. -/
theorem pointLineIncidenceGraph_fin_five_primePow_threshold.{u} :
    ∀ δ : ℝ, 0 < δ → ∃ q₀ : ℕ,
      ∀ (q : ℕ), IsPrimePow q → q₀ ≤ q →
        ∀ (F : Type u) [Field F] [Fintype F], Fintype.card F = q →
          ∀ (K : Fin q → Set (AffineSubspace F (Fin 5 → F))),
            Function.Injective K → (∀ i, IsParallelLineClass (K i)) →
            ∀ (H : SimpleGraph ((Fin 5 → F) ⊕ ↥(⋃ i, K i))) [DecidableRel H.Adj],
              H ≤ pointLineIncidenceGraph F (⋃ i, K i) →
              δ * (q : ℝ) ^ 6 ≤ (#H.edgeFinset : ℝ) →
              (SimpleGraph.cycleGraph 8) ⊑ H := by
  intro δ hδ
  obtain ⟨q₀, hq₀⟩ := pointLineIncidenceGraph_fin_five_c8_threshold.{u} δ hδ
  refine ⟨q₀, fun q _ hq F _ _ hcard K hinj hK H _ hH hdense ↦ ?_⟩
  subst q
  exact hq₀ F hq K hinj hK H hH hdense

/-- **`Subgraph` version of `pointLineIncidenceGraph_fin_five_primePow_threshold.{u}`**. -/
theorem pointLineIncidenceGraph_fin_five_primePow_threshold_subgraph.{u} :
    ∀ δ : ℝ, 0 < δ → ∃ q₀ : ℕ,
      ∀ (q : ℕ), IsPrimePow q → q₀ ≤ q →
        ∀ (F : Type u) [Field F] [Fintype F], Fintype.card F = q →
          ∀ (K : Fin q → Set (AffineSubspace F (Fin 5 → F))),
            Function.Injective K → (∀ i, IsParallelLineClass (K i)) →
            ∀ (S : (pointLineIncidenceGraph F (⋃ i, K i)).Subgraph),
              δ * (q : ℝ) ^ 6 ≤ (S.edgeSet.ncard : ℝ) →
              (SimpleGraph.cycleGraph 8) ⊑ S.coe := by
  intro δ hδ
  obtain ⟨q₀, hq₀⟩ := pointLineIncidenceGraph_fin_five_c8_threshold_subgraph.{u} δ hδ
  refine ⟨q₀, fun q _ hq F _ _ hcard K hinj hK S hdense ↦ ?_⟩
  subst q
  exact hq₀ F hq K hinj hK S hdense

/-- **Theorem 3.1 (asymptotic $\mathrm{ex}(G_\mathscr{L}(q), C_8) = O(q^{23/4})$ formulation)**:
the supremum of `#H.edgeFinset` over all finite fields `F : Type` of order `q`, all `q`-tuples
`K` of distinct parallel line classes in `Fin 5 → F`, and all $C_8$-free subgraphs
`H ≤ pointLineIncidenceGraph F (⋃ i, K i)` is `O(q ^ (23 / 4))` as `q → ∞`. -/
theorem isBigO_sup_c8_free_pointLineIncidenceGraph_fin_five :
    (fun q : ℕ ↦
      sSup {m : ℝ | ∃ (F : Type) (_ : Field F) (_ : Fintype F)
        (K : Fin q → Set (AffineSubspace F (Fin 5 → F)))
        (H : SimpleGraph ((Fin 5 → F) ⊕ ↥(⋃ i, K i))) (_ : DecidableRel H.Adj),
        Fintype.card F = q ∧ Function.Injective K ∧ (∀ i, IsParallelLineClass (K i)) ∧
          H ≤ pointLineIncidenceGraph F (⋃ i, K i) ∧
          (SimpleGraph.cycleGraph 8).Free H ∧ m = (#H.edgeFinset : ℝ)})
      =O[Filter.atTop] (fun q : ℕ ↦ (q : ℝ) ^ ((23 : ℝ) / 4)) := by
  refine IsBigO.of_bound (2 : ℝ) (Filter.Eventually.of_forall fun q ↦ ?_)
  set S : Set ℝ :=
    {m : ℝ | ∃ (F : Type) (_ : Field F) (_ : Fintype F)
      (K : Fin q → Set (AffineSubspace F (Fin 5 → F)))
      (H : SimpleGraph ((Fin 5 → F) ⊕ ↥(⋃ i, K i))) (_ : DecidableRel H.Adj),
      Fintype.card F = q ∧ Function.Injective K ∧ (∀ i, IsParallelLineClass (K i)) ∧
        H ≤ pointLineIncidenceGraph F (⋃ i, K i) ∧
        (SimpleGraph.cycleGraph 8).Free H ∧ m = (#H.edgeFinset : ℝ)}
  have hsSup_nonneg : 0 ≤ sSup S := Real.sSup_nonneg fun m hm ↦ by
    rcases hm with ⟨F, _, _, K, H, _, _, _, _, _, _, rfl⟩
    exact Nat.cast_nonneg _
  have hrpow_nonneg : 0 ≤ (q : ℝ) ^ ((23 : ℝ) / 4) :=
    Real.rpow_nonneg (Nat.cast_nonneg q) _
  rw [Real.norm_of_nonneg hsSup_nonneg, Real.norm_of_nonneg hrpow_nonneg]
  by_cases hne : S.Nonempty
  · refine csSup_le hne fun m hm ↦ ?_
    rcases hm with ⟨F, _, _, K, H, _, hcard, hinj, hK, hH, hfree, rfl⟩
    subst q
    exact pointLineIncidenceGraph_fin_five_c8_bound hinj hK hH hfree
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    positivity

/-- Non-vacuity of the prime-power incidence supremum: for every `q` with `IsPrimePow q`, there
exists a finite field `F : Type` of order `q` and an injective family `K` of `q` Wenger parallel
line classes in `Fin 5 → F`, so the admissible $C_8$-free edge-count set is nonempty. -/
theorem isPrimePow_nonempty_c8_free_pointLineIncidenceGraph_fin_five {q : ℕ} (hq : IsPrimePow q) :
    {m : ℝ | ∃ (F : Type) (_ : Field F) (_ : Fintype F)
      (K : Fin q → Set (AffineSubspace F (Fin 5 → F)))
      (H : SimpleGraph ((Fin 5 → F) ⊕ ↥(⋃ i, K i))) (_ : DecidableRel H.Adj),
      Fintype.card F = q ∧ Function.Injective K ∧ (∀ i, IsParallelLineClass (K i)) ∧
        H ≤ pointLineIncidenceGraph F (⋃ i, K i) ∧
        (SimpleGraph.cycleGraph 8).Free H ∧ m = (#H.edgeFinset : ℝ)}.Nonempty := by
  obtain ⟨F, _, _, hcard⟩ := exists_field_card_eq_of_isPrimePow hq
  let e : Fin q ≃ F := (Fintype.equivFinOfCardEq hcard).symm
  let K : Fin q → Set (AffineSubspace F (Fin 5 → F)) := fun i ↦ wengerParallelClass F 5 (e i)
  have hinj : Function.Injective K :=
    (wengerParallelClass_injective (by norm_num : 2 ≤ 5)).comp e.injective
  have hK : ∀ i, IsParallelLineClass (K i) :=
    fun i ↦ isParallelLineClass_wengerParallelClass (by norm_num : 1 ≤ 5) (e i)
  let H : SimpleGraph ((Fin 5 → F) ⊕ ↥(⋃ i, K i)) := ⊥
  have hfree : (SimpleGraph.cycleGraph 8).Free H := by
    rintro ⟨c⟩
    exact c.toHom.map_adj (show (SimpleGraph.cycleGraph 8).Adj 0 1 by decide)
  exact ⟨_, F, inferInstance, inferInstance, K, H, inferInstance,
    hcard, hinj, hK, bot_le, hfree, rfl⟩

/-- **Concrete non-vacuity witness** on `ZMod 5`: `wengerGraph (ZMod 5) 5` is bipartite,
$C_{10}$-free, and has exactly `5 ^ 6` edges (`15625` edges). -/
theorem wengerGraph_zmod_five_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    (wengerGraph (ZMod 5) 5).IsBipartite ∧
      (SimpleGraph.cycleGraph 10).Free (wengerGraph (ZMod 5) 5) ∧
      #(wengerGraph (ZMod 5) 5).edgeFinset = 5 ^ 6 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨isBipartite_wengerGraph (ZMod 5) 5,
    free_cycleGraph_ten_wengerGraph_five (ZMod 5), ?_⟩
  rw [card_edgeFinset_wengerGraph_fin_five (ZMod 5), ZMod.card 5]

end TheoremMain

end Papers.arxiv_2603_24515
