module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Ramon I. Garcia, Marcelo
   Sales, "Even smaller universal posets", arXiv:2607.12980, https://arxiv.org/abs/2607.12980v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform

import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Refined Szemerédi Regularity Lemma

This module formalizes the refined Szemerédi Regularity Lemma and regularity-inheritance helpers
from Section 3 of *Even smaller universal posets* (`arXiv:2607.12980` by József Balogh, Ramon I.
Garcia, and Marcelo Sales), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_12980.RegularPartition`: an $\varepsilon$-regular partition
  $V(G) = V_0 \sqcup V_1 \sqcup \dots \sqcup V_t$ with $|V_0| \le \varepsilon |V|$, equitable
  parts $|V_1| = \dots = |V_t|$, and at most $\varepsilon t^2$ irregular off-diagonal pairs.
* `Papers.arxiv_2607_12980.isUniform_subset`: linear-size subsets inherit uniformity and
  approximate edge density from an $\varepsilon$-uniform pair.
* `Papers.arxiv_2607_12980.edgeDensity_induce_eq`: preservation of edge density under vertex
  subtype induction.
* `Papers.arxiv_2607_12980.isUniform_induce_iff`: equivalence between uniformity in an induced
  subgraph and in the ambient graph.
* `Papers.arxiv_2607_12980.exists_refined_regular_partition`: refined Szemerédi Regularity
  Lemma producing an $\varepsilon$-regular partition refining a given $k$-part partition
  $V(G) = W_1 \sqcup \dots \sqcup W_k$.

## Source correspondence

Labels refer to `EvenSmallerUniversalPosets.tex`
(`arXiv:2607.12980`):
* Section 3 (lines 380–390): `RegularPartition`.
* `\label{thm:refined_regularity}`: `exists_refined_regular_partition`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2607_12980

/-! ### Regular Partitions and Regularity Inheritance Helpers -/

/-- An $\varepsilon$-regular partition $V(G) = V_0 \sqcup V_1 \sqcup \dots \sqcup V_t$ of a
finite simple graph `G`, consisting of an exceptional set `V0` of size at most `ε * |V|` and
`t ≥ 1` pairwise disjoint parts `part i` of equal cardinality such that at most `ε * t ^ 2`
ordered pairs of distinct parts fail to be `ε`-uniform. -/
structure RegularPartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) where
  /-- Number of non-exceptional parts `t`. -/
  t : ℕ
  /-- Positivity `0 < t`. -/
  ht_pos : 0 < t
  /-- Exceptional vertex set `V_0`. -/
  V0 : Finset V
  /-- Indexed family of non-exceptional parts `V_1, …, V_t`. -/
  part : Fin t → Finset V
  /-- The exceptional set `V_0` is disjoint from every part `V_i`. -/
  disj_V0 : ∀ i : Fin t, Disjoint V0 (part i)
  /-- The non-exceptional parts `V_i` are pairwise disjoint. -/
  pairwiseDisjoint : Pairwise fun i j ↦ Disjoint (part i) (part j)
  /-- The exceptional set and non-exceptional parts cover the vertex set. -/
  cover : V0 ∪ Finset.univ.biUnion part = Finset.univ
  /-- Size bound `|V_0| ≤ ε |V|` on the exceptional set. -/
  card_V0_le : (#V0 : ℝ) ≤ ε * (Fintype.card V : ℝ)
  /-- Equitability `|V_i| = |V_j|` across all non-exceptional parts. -/
  equitable : ∀ i j : Fin t, #(part i) = #(part j)
  /-- At most `ε t ^ 2` ordered off-diagonal pairs `(i, j)` fail to be `ε`-uniform. -/
  irregular_pairs_le :
    (#(Finset.univ.offDiag.filter fun p : Fin t × Fin t ↦
      ¬ G.IsUniform ε (part p.1) (part p.2)) : ℝ) ≤ ε * (t : ℝ) ^ 2

/-- Linear-size subsets inherit uniformity and approximate edge density from an `ε`-uniform
pair `(A, B)`. -/
theorem isUniform_subset {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B A' B' : Finset V} {ε η c : ℝ}
    (hA' : A' ⊆ A) (hB' : B' ⊆ B) (hc₀ : 0 < c) (hc₁ : c ≤ 1)
    (hcardA : c * (#A : ℝ) ≤ #A') (hcardB : c * (#B : ℝ) ≤ #B')
    (hη : 0 < η) (hη₁ : η ≤ 1) (hεη : 2 * ε ≤ c * η) (hunif : G.IsUniform ε A B) :
    G.IsUniform η A' B' ∧
      |(G.edgeDensity A' B' : ℝ) - (G.edgeDensity A B : ℝ)| < ε := by
  have hε : 0 < ε := hunif.pos
  have hcη_le_c : c * η ≤ c := by nlinarith
  have hε_le_c : ε ≤ c := by linarith
  have hA'_eps : (#A : ℝ) * ε ≤ #A' := by nlinarith [Nat.cast_nonneg (α := ℝ) #A]
  have hB'_eps : (#B : ℝ) * ε ≤ #B' := by nlinarith [Nat.cast_nonneg (α := ℝ) #B]
  have hdens := hunif hA' hB' hA'_eps hB'_eps
  refine ⟨fun X hX Y hY hXcard hYcard ↦ ?_, hdens⟩
  have hXA : (#A : ℝ) * ε ≤ #X := by
    have : (#A : ℝ) * (c * η) ≤ (#A' : ℝ) * η := by nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) #A]
  have hYB : (#B : ℝ) * ε ≤ #Y := by
    have : (#B : ℝ) * (c * η) ≤ (#B' : ℝ) * η := by nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) #B]
  have hXY := hunif (hX.trans hA') (hY.trans hB') hXA hYB
  have htri : |(G.edgeDensity X Y : ℝ) - (G.edgeDensity A' B' : ℝ)| ≤
      |(G.edgeDensity X Y : ℝ) - (G.edgeDensity A B : ℝ)| +
      |(G.edgeDensity A' B' : ℝ) - (G.edgeDensity A B : ℝ)| := by
    rw [abs_sub_comm (G.edgeDensity A' B' : ℝ)]; exact abs_sub_le _ _ _
  have hcη_le_η : c * η ≤ η := by nlinarith
  linarith

/-- Deleting at most one vertex from each side of an `ε'`-uniform pair preserves
`(2 ε')`-uniformity once the parts have size at least `2 / ε'`. -/
private lemma isUniform_trim_one {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B A' B' : Finset V} {ε' ε : ℝ}
    (hA' : A' ⊆ A) (hB' : B' ⊆ B) (hA_le : #A ≤ #A' + 1) (hB_le : #B ≤ #B' + 1)
    (hA'_pos : 1 ≤ #A') (hB'_pos : 1 ≤ #B') (hε' : 0 < ε') (h2ε' : 2 * ε' ≤ ε)
    (hA'_big : 2 ≤ (#A' : ℝ) * ε') (hB'_big : 2 ≤ (#B' : ℝ) * ε')
    (hunif : G.IsUniform ε' A B) :
    G.IsUniform ε A' B' := by
  have hA'_ge1 : (1 : ℝ) ≤ #A' := Nat.one_le_cast.2 hA'_pos
  have hB'_ge1 : (1 : ℝ) ≤ #B' := Nat.one_le_cast.2 hB'_pos
  have hA_cast : (#A : ℝ) ≤ (#A' : ℝ) + 1 := by exact_mod_cast hA_le
  have hB_cast : (#B : ℝ) ≤ (#B' : ℝ) + 1 := by exact_mod_cast hB_le
  have hdens : |(G.edgeDensity A' B' : ℝ) - (G.edgeDensity A B : ℝ)| ≤ 2 * (ε' / 2) :=
    Rel.abs_edgeDensity_sub_edgeDensity_le_two_mul G.Adj hA' hB' (by positivity)
      (by nlinarith : (1 - ε' / 2) * (#A : ℝ) ≤ #A')
      (by nlinarith : (1 - ε' / 2) * (#B : ℝ) ≤ #B')
  intro X hX Y hY hXcard hYcard
  have hXY := hunif (hX.trans hA') (hY.trans hB')
    (by nlinarith : (#A : ℝ) * ε' ≤ #X) (by nlinarith : (#B : ℝ) * ε' ≤ #Y)
  have htri : |(G.edgeDensity X Y : ℝ) - (G.edgeDensity A' B' : ℝ)| ≤
      |(G.edgeDensity X Y : ℝ) - (G.edgeDensity A B : ℝ)| +
      |(G.edgeDensity A' B' : ℝ) - (G.edgeDensity A B : ℝ)| := by
    rw [abs_sub_comm (G.edgeDensity A' B' : ℝ)]; exact abs_sub_le _ _ _
  linarith

/-- Edge density is preserved under the subtype embedding `{v : V | P v} ↪ V`. -/
theorem edgeDensity_induce_eq {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : V → Prop) (X Y : Finset {v : V // P v}) :
    (G.induce {v : V | P v}).edgeDensity X Y =
      G.edgeDensity (X.map (Function.Embedding.subtype _))
        (Y.map (Function.Embedding.subtype _)) := by
  let emb : {v : V // P v} ↪ V := Function.Embedding.subtype _
  simp only [SimpleGraph.edgeDensity_def, SimpleGraph.interedges_def, card_map]
  congr 2
  refine Finset.card_bij (fun p _ ↦ (emb p.1, emb p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product, comap_adj, Function.Embedding.coe_subtype] at hp ⊢
    exact ⟨⟨mem_map_of_mem emb hp.1.1, mem_map_of_mem emb hp.1.2⟩, hp.2⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (emb.injective (Prod.mk.inj h).1) (emb.injective (Prod.mk.inj h).2)
  · intro q hq
    simp only [mem_filter, mem_product, mem_map] at hq
    rcases hq with ⟨⟨⟨x, hx, hxq1⟩, ⟨y, hy, hyq2⟩⟩, hadj⟩
    refine ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, ?_⟩, Prod.ext hxq1 hyq2⟩
    simp only [comap_adj, Function.Embedding.coe_subtype]
    rw [show x.1 = q.1 from hxq1, show y.1 = q.2 from hyq2]; exact hadj

/-- Transfer `SimpleGraph.IsUniform` across the subtype embedding `{v : V | P v} ↪ V`. -/
theorem isUniform_induce_iff {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : V → Prop) {ε : ℝ} (A B : Finset {v : V // P v}) :
    (G.induce {v : V | P v}).IsUniform ε A B ↔
      G.IsUniform ε (A.map (Function.Embedding.subtype _))
        (B.map (Function.Embedding.subtype _)) := by
  classical
  let emb : {v : V // P v} ↪ V := Function.Embedding.subtype _
  refine ⟨fun h X' hX' Y' hY' hX'c hY'c ↦ ?_, fun h X hX Y hY hXc hYc ↦ ?_⟩
  · let X := X'.subtype P
    let Y := Y'.subtype P
    have hXmap : X.map emb = X' := by
      ext v; simp only [X, emb, mem_map, mem_subtype]
      exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ hu, fun hv ↦ by
        obtain ⟨u, _, rfl⟩ := mem_map.1 (hX' hv); exact ⟨u, hv, rfl⟩⟩
    have hYmap : Y.map emb = Y' := by
      ext v; simp only [Y, emb, mem_map, mem_subtype]
      exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ hu, fun hv ↦ by
        obtain ⟨u, _, rfl⟩ := mem_map.1 (hY' hv); exact ⟨u, hv, rfl⟩⟩
    have hXA : X ⊆ A :=
      fun u hu ↦ (mem_map' emb).1 (hX' (hXmap ▸ mem_map_of_mem emb hu))
    have hYB : Y ⊆ B :=
      fun u hu ↦ (mem_map' emb).1 (hY' (hYmap ▸ mem_map_of_mem emb hu))
    rw [← hXmap, ← hYmap, ← edgeDensity_induce_eq G P X Y, ← edgeDensity_induce_eq G P A B]
    simp only [← hXmap, ← hYmap, card_map] at hX'c hY'c
    exact h hXA hYB hX'c hY'c
  · rw [edgeDensity_induce_eq G P X Y, edgeDensity_induce_eq G P A B]
    refine h (map_subset_map.2 hX) (map_subset_map.2 hY) ?_ ?_
    · simpa [card_map] using hXc
    · simpa [card_map] using hYc

/-! ### Refined Szemerédi Regularity Lemma (Theorem 3.1) -/

private lemma stepBound_iterate_mono_steps (t : ℕ) {i j : ℕ} (hij : i ≤ j) :
    SzemerediRegularity.stepBound^[i] t ≤ SzemerediRegularity.stepBound^[j] t := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (SzemerediRegularity.le_stepBound _)

private lemma stepBound_iterate_mono_init {s t : ℕ} (hst : s ≤ t) :
    ∀ k : ℕ, SzemerediRegularity.stepBound^[k] s ≤ SzemerediRegularity.stepBound^[k] t
  | 0 => hst
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact SzemerediRegularity.stepBound_mono (stepBound_iterate_mono_init hst k)

/-- Extract `q` pairwise disjoint subsets of exact cardinality `s` from a finset `B` with
`q * s ≤ #B`. -/
private lemma exists_disjoint_blocks {V : Type*} (B : Finset V) (s : ℕ) (hs : 1 ≤ s) :
    ∀ q : ℕ, q * s ≤ #B →
      ∃ f : Fin q → Finset V,
        (Pairwise fun i j ↦ Disjoint (f i) (f j)) ∧
        (∀ i : Fin q, f i ⊆ B ∧ #(f i) = s)
  | 0, _ => ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | q + 1, hq => by
    classical
    have hq' : q * s ≤ #B := (Nat.le_add_right _ s).trans (by simpa [Nat.succ_mul] using hq)
    obtain ⟨f, hdisj, hsub⟩ := exists_disjoint_blocks B s hs q hq'
    have hunion_sub : Finset.univ.biUnion f ⊆ B := biUnion_subset.2 fun i _ ↦ (hsub i).1
    have hunion_card : #(Finset.univ.biUnion f) = q * s := by
      rw [card_biUnion (fun i _ j _ hij ↦ hdisj hij)]
      simp [fun i ↦ (hsub i).2]
    have hsdiff : s ≤ #(B \ Finset.univ.biUnion f) := by
      rw [card_sdiff_of_subset hunion_sub, hunion_card]
      have : q * s + s ≤ #B := by simpa [Nat.succ_mul] using hq
      omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hsdiff
    refine ⟨Fin.snoc f S, ?_, ?_⟩
    · intro i j
      revert i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) <;>
        refine Fin.lastCases ?_ (fun j' ↦ ?_) <;> intro hij
      · exact False.elim (hij rfl)
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact Finset.disjoint_left.2 fun x hxS hxj ↦
          (mem_sdiff.1 (hS_sub hxS)).2 (mem_biUnion.2 ⟨j', mem_univ _, hxj⟩)
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact Finset.disjoint_right.2 fun x hxS hxi ↦
          (mem_sdiff.1 (hS_sub hxS)).2 (mem_biUnion.2 ⟨i', mem_univ _, hxi⟩)
      · simp only [Fin.snoc_castSucc]
        exact hdisj (fun h ↦ hij (congrArg Fin.castSucc h))
    · intro i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp only [Fin.snoc_last]; exact ⟨hS_sub.trans sdiff_subset, hS_card⟩
      · simp only [Fin.snoc_castSucc]; exact hsub i'

/-- Partition a vertex set into an exceptional set `V₀` of size `< k * s` and `t₀` equal-sized
blocks of size `s` refining a given `k`-part partition `W`. -/
private lemma exists_initial_block_partition {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) (W : Fin k → Finset V)
    (hW_disj : Pairwise fun a b ↦ Disjoint (W a) (W b))
    (hW_cover : Finset.univ.biUnion W = Finset.univ)
    (s : ℕ) (hs : 1 ≤ s) :
    let t₀ := ∑ a : Fin k, #(W a) / s
    ∃ (V₀ : Finset V) (P₀ : Finpartition (Finset.univ \ V₀)),
      #V₀ < k * s ∧
      (∀ A ∈ P₀.parts, #A = s) ∧
      #P₀.parts = t₀ ∧
      (∀ A ∈ P₀.parts, ∃ a : Fin k, A ⊆ W a) := by
  intro t₀
  choose blk hblk_disj hblk_spec using
    fun a : Fin k ↦ exists_disjoint_blocks (W a) s hs (#(W a) / s) (Nat.div_mul_le_self _ _)
  let ι := Σ a : Fin k, Fin (#(W a) / s)
  have hι_card : Fintype.card ι = t₀ := by simp [ι, t₀, Fintype.card_sigma]
  have hblk_pair : Pairwise fun p q : ι ↦ Disjoint (blk p.1 p.2) (blk q.1 q.2) := by
    rintro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ hpq
    by_cases ha : a₁ = a₂
    · subst ha; exact hblk_disj a₁ (fun h ↦ hpq (congrArg (Sigma.mk a₁) h))
    · exact (hW_disj ha).mono (hblk_spec a₁ j₁).1 (hblk_spec a₂ j₂).1
  have hblk_inj : Function.Injective fun p : ι ↦ blk p.1 p.2 := by
    intro p q hpq
    dsimp only at hpq
    by_contra hne
    have hdisj : Disjoint (blk p.1 p.2) (blk q.1 q.2) := hblk_pair hne
    rw [hpq, Finset.disjoint_self_iff_empty] at hdisj
    have hcard := (hblk_spec q.1 q.2).2
    rw [hdisj, Finset.card_empty] at hcard
    omega
  set U : Finset V := Finset.univ.biUnion fun p : ι ↦ blk p.1 p.2
  set V₀ : Finset V := Finset.univ \ U
  have hU_card : #U = t₀ * s := by
    rw [card_biUnion (fun p _ q _ hpq ↦ hblk_pair hpq)]
    simp only [fun p : ι ↦ (hblk_spec p.1 p.2).2, sum_const, card_univ, hι_card, smul_eq_mul]
  have hV_sum : Fintype.card V = ∑ a : Fin k, #(W a) := by
    rw [← Finset.card_univ, ← hW_cover, card_biUnion (fun a _ b _ hab ↦ hW_disj hab)]
  have hV₀_lt : #V₀ < k * s := by
    rw [card_sdiff_of_subset (subset_univ _), Finset.card_univ, hV_sum, hU_card]
    have hmod_sum : ∑ a : Fin k, #(W a) = t₀ * s + ∑ a : Fin k, #(W a) % s := by
      simp only [t₀, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun a _ ↦ ?_
      have := Nat.div_add_mod (#(W a)) s; linarith
    have hrem_lt : ∑ a : Fin k, #(W a) % s < k * s := by
      have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
        Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hk)
      calc
        ∑ a : Fin k, #(W a) % s < ∑ _ : Fin k, s :=
          sum_lt_sum_of_nonempty hk_ne fun a _ ↦ Nat.mod_lt _ (by omega)
        _ = k * s := by simp
    omega
  have hUV₀ : Finset.univ \ V₀ = U := Finset.sdiff_sdiff_eq_self (subset_univ _)
  let P₀ : Finpartition (Finset.univ \ V₀) :=
    { parts := Finset.univ.image fun p : ι ↦ blk p.1 p.2
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B hB hAB
        rcases mem_image.1 hA with ⟨p, _, rfl⟩
        rcases mem_image.1 hB with ⟨q, _, rfl⟩
        exact hblk_pair fun h ↦ hAB (congrArg (fun x : ι ↦ blk x.1 x.2) h)
      sup_parts := by
        rw [hUV₀, Finset.sup_image]; ext v; simp [U, Finset.mem_sup, mem_biUnion]
      bot_notMem := by
        simp only [bot_eq_empty, mem_image, mem_univ, true_and, not_exists]
        intro p hp
        have := (hblk_spec p.1 p.2).2
        rw [hp, Finset.card_empty] at this
        omega }
  refine ⟨V₀, P₀, hV₀_lt, ?_, ?_, ?_⟩
  · intro A hA
    rcases mem_image.1 hA with ⟨p, _, rfl⟩
    exact (hblk_spec p.1 p.2).2
  · simp [P₀, card_image_of_injective _ hblk_inj, hι_card]
  · intro A hA
    rcases mem_image.1 hA with ⟨p, _, rfl⟩
    exact ⟨p.1, (hblk_spec p.1 p.2).1⟩

/-- Refined Szemerédi Regularity Lemma: for every `ε > 0` and
`m, k ∈ ℕ` with `1 ≤ k`, there exists `M` such that every graph `G` on `n ≥ M` vertices equipped
with a `k`-part partition `W` admits an `ε`-regular partition with `max m k ≤ t ≤ M` parts,
every part of which is contained in a single part `W (ω i)`. -/
theorem exists_refined_regular_partition {ε : ℝ} (hε : 0 < ε) (m k : ℕ) (hk : 1 ≤ k) :
    ∃ M : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      M ≤ Fintype.card V →
      ∀ (W : Fin k → Finset V),
        (Pairwise fun a b ↦ Disjoint (W a) (W b)) →
        Finset.univ.biUnion W = Finset.univ →
        ∃ P : RegularPartition G ε,
          max m k ≤ P.t ∧ P.t ≤ M ∧
            ∃ ω : Fin P.t → Fin k, ∀ i : Fin P.t, P.part i ⊆ W (ω i) := by
  classical
  let ε₁ : ℝ := min ε (1 / 2)
  have hε₁_pos : 0 < ε₁ := lt_min hε (by norm_num)
  have hε₁_le : ε₁ ≤ ε := min_le_left _ _
  have hε₁_half : ε₁ ≤ 1 / 2 := min_le_right _ _
  let ε' : ℝ := ε₁ / 2
  have hε'_pos : 0 < ε' := by positivity
  have h2ε'_le : 2 * ε' ≤ ε := by dsimp only [ε']; linarith
  have hε'_le : ε' ≤ 1 := by dsimp only [ε']; linarith
  let l₀ : ℕ := max (SzemerediRegularity.initialBound ε' 0)
    (max m (max k (⌈(k : ℝ) / ε'⌉₊ + 1)))
  let t_init : ℕ := l₀ + k
  let K : ℕ := ⌊4 / ε' ^ 5⌋₊ + 1
  let T_max : ℕ := SzemerediRegularity.stepBound^[K] t_init
  have hl₀_ge7 : 7 ≤ l₀ :=
    (SzemerediRegularity.seven_le_initialBound ε' 0).trans (le_max_left _ _)
  have ht_init_pos : 0 < t_init := by omega
  have hk_lt_eps : (k : ℝ) < ε' * (t_init : ℝ) := by
    have hceil : (k : ℝ) / ε' ≤ (⌈(k : ℝ) / ε'⌉₊ : ℝ) := Nat.le_ceil _
    have hle : ⌈(k : ℝ) / ε'⌉₊ + 1 ≤ t_init :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (Nat.le_add_right _ k)
    have hcast : (⌈(k : ℝ) / ε'⌉₊ : ℝ) + 1 ≤ (t_init : ℝ) := by exact_mod_cast hle
    rw [mul_comm ε', ← div_lt_iff₀ hε'_pos]; linarith
  let γ : ℝ := ε' - (k : ℝ) / (t_init : ℝ)
  have hγ_pos : 0 < γ := by
    have : (k : ℝ) / (t_init : ℝ) < ε' := (div_lt_iff₀ (Nat.cast_pos.2 ht_init_pos)).2 hk_lt_eps
    dsimp only [γ]; linarith
  let m_min : ℕ := max 2 (⌈2 / ε'⌉₊ + 1)
  let s_min : ℕ := max t_init (T_max * 16 ^ T_max + T_max * (m_min + 1))
  let M : ℕ := max (t_init * s_min) (max (⌈(T_max : ℝ) / γ⌉₊ + 1) T_max)
  refine ⟨M, fun {V} _ _ G _ hnM W hW_disj hW_cover ↦ ?_⟩
  set n := Fintype.card V
  set s := n / t_init
  have hs_ge_smin : s_min ≤ s := by
    rw [Nat.le_div_iff_mul_le ht_init_pos, mul_comm]; exact (le_max_left _ _).trans hnM
  have hs_pos : 1 ≤ s := lt_of_lt_of_le ht_init_pos ((le_max_left _ _).trans hs_ge_smin)
  obtain ⟨V₀_init, P₀, hV₀_lt, hP₀_each, hP₀_card, hP₀_ref⟩ :=
    exists_initial_block_partition hk W hW_disj hW_cover s hs_pos
  set t₀ := ∑ a : Fin k, #(W a) / s
  have hsub : V₀_init ⊆ Finset.univ := subset_univ _
  have hcard_sdiff : #(Finset.univ \ V₀_init) + #V₀_init = n := by
    rw [card_sdiff_of_subset hsub, Finset.card_univ]
    exact Nat.sub_add_cancel (card_le_univ V₀_init)
  have hn_eq : n = t₀ * s + #V₀_init := by
    rw [← hcard_sdiff, ← P₀.sum_card_parts, Finset.sum_const_nat hP₀_each, hP₀_card]
  have hl₀_le_t₀ : l₀ ≤ t₀ := by
    have h1 : t_init * s ≤ n := mul_comm t_init s ▸ Nat.div_mul_le_self n t_init
    have h1' : l₀ * s + k * s ≤ n := by simpa [t_init, Nat.add_mul] using h1
    have h2 : l₀ * s < t₀ * s := by omega
    exact (Nat.lt_of_mul_lt_mul_right h2).le
  have ht₀_le_tinit : t₀ ≤ t_init := by
    have h1 : t₀ * s ≤ n := by omega
    have hdm : t_init * s + n % t_init = n := Nat.div_add_mod n t_init
    have hmod : n % t_init < t_init := Nat.mod_lt n ht_init_pos
    have ht_le_s : t_init ≤ s := (le_max_left _ _).trans hs_ge_smin
    have h3 : t₀ * s < (t_init + 1) * s := by rw [Nat.succ_mul]; omega
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right h3)
  let α := {v : V // v ∉ V₀_init}
  let G' : SimpleGraph α := G.induce {v : V | v ∉ V₀_init}
  let embα : α ↪ V := Function.Embedding.subtype _
  have hα_card : Fintype.card α = t₀ * s := by
    rw [Fintype.card_subtype, Finset.filter_notMem_eq_sdiff]; omega
  have hα_ne : Nonempty α := Fintype.card_pos_iff.1 (hα_card ▸ Nat.mul_pos (by omega) hs_pos)
  let liftPart : Finset α → Finset V := fun A ↦ A.map embα
  let dropPart : Finset V → Finset α := fun A ↦ A.subtype (· ∉ V₀_init)
  have hdrop_mem : ∀ {x : α} {A : Finset V}, x ∈ dropPart A ↔ x.1 ∈ A := by
    intro x A; exact Finset.mem_subtype
  have hdrop_map : ∀ A : Finset V, A ⊆ Finset.univ \ V₀_init → (dropPart A).map embα = A := by
    intro A hA; ext x
    simp only [embα, mem_map, hdrop_mem]
    exact ⟨fun ⟨_, hu, h⟩ ↦ h ▸ hu, fun hx ↦ ⟨⟨x, (mem_sdiff.1 (hA hx)).2⟩, hx, rfl⟩⟩
  let Q₀ : Finpartition (Finset.univ : Finset α) :=
    { parts := P₀.parts.image dropPart
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B hB hAB
        rcases mem_image.1 hA with ⟨A', hA', rfl⟩
        rcases mem_image.1 hB with ⟨B', hB', rfl⟩
        refine Finset.disjoint_left.2 fun x hxA hxB ↦ ?_
        simp only [id_eq, hdrop_mem] at hxA hxB
        exact Finset.disjoint_left.1
          (P₀.disjoint hA' hB' fun h ↦ hAB (congrArg dropPart h)) hxA hxB
      sup_parts := by
        ext x
        simp only [Finset.mem_sup, id_eq, mem_image, exists_exists_and_eq_and,
          hdrop_mem, mem_univ, iff_true]
        have hxU : x.1 ∈ Finset.univ \ V₀_init := mem_sdiff.2 ⟨mem_univ _, x.2⟩
        rw [← P₀.sup_parts, Finset.mem_sup] at hxU
        simp only [id_eq] at hxU
        exact hxU
      bot_notMem := by
        simp only [bot_eq_empty, mem_image, not_exists, not_and]
        intro A' hA' hdrop
        have h1 := hdrop_map A' (P₀.le hA')
        rw [hdrop, Finset.map_empty] at h1
        rw [← h1] at hA'
        exact P₀.bot_notMem hA' }
  have hQ₀_card : #Q₀.parts = t₀ := by
    rw [← hP₀_card]
    refine card_image_of_injOn fun A hA B hB hab ↦ ?_
    have h1 := congrArg liftPart hab
    simpa [liftPart, hdrop_map A (P₀.le hA), hdrop_map B (P₀.le hB)] using h1
  have hQ₀_eq : Q₀.IsEquipartition := by
    rw [Finpartition.IsEquipartition, Set.equitableOn_iff_exists_eq_eq_add_one]
    refine ⟨s, fun A hA ↦ ?_⟩
    rcases mem_image.1 (mem_coe.1 hA) with ⟨A', hA', rfl⟩
    rw [show #(dropPart A') = #A' by rw [← card_map embα, hdrop_map A' (P₀.le hA')]]
    exact Or.inl (hP₀_each A' hA')
  have hQ₀_ref : ∀ A ∈ Q₀.parts, ∃ a : Fin k, liftPart A ⊆ W a := by
    intro A hA
    rcases mem_image.1 hA with ⟨A', hA', rfl⟩
    rw [show liftPart (dropPart A') = A' from hdrop_map A' (P₀.le hA')]
    exact hP₀_ref A' hA'
  have hiter : ∀ i : ℕ, i ≤ K →
      ∃ Q : Finpartition (Finset.univ : Finset α),
        Q.IsEquipartition ∧ t₀ ≤ #Q.parts ∧
        #Q.parts ≤ SzemerediRegularity.stepBound^[i] t₀ ∧
        (∀ A ∈ Q.parts, ∃ a : Fin k, liftPart A ⊆ W a) ∧
        (Q.IsUniform G' ε' ∨ ε' ^ 5 / 4 * (i : ℝ) ≤ (Q.energy G' : ℝ)) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨Q₀, hQ₀_eq, hQ₀_card.ge, hQ₀_card.le, hQ₀_ref, Or.inr ?_⟩
      rw [Nat.cast_zero, mul_zero]; exact mod_cast Q₀.energy_nonneg G'
    | succ i ih =>
      intro hiK
      obtain ⟨Q, hQ_eq, hQ_ge, hQ_le, hQ_ref, hQ_unif⟩ := ih (Nat.le_of_succ_le hiK)
      by_cases hunif : Q.IsUniform G' ε'
      · refine ⟨Q, hQ_eq, hQ_ge, ?_, hQ_ref, Or.inl hunif⟩
        rw [Function.iterate_succ_apply']; exact hQ_le.trans (SzemerediRegularity.le_stepBound _)
      replace hQ_unif := hQ_unif.resolve_left hunif
      have hQ_bound : #Q.parts ≤ T_max :=
        hQ_le.trans ((stepBound_iterate_mono_steps t₀ (Nat.le_of_succ_le hiK)).trans
          (stepBound_iterate_mono_init ht₀_le_tinit K))
      have hQ₇ : 7 ≤ #Q.parts := hl₀_ge7.trans (hl₀_le_t₀.trans hQ_ge)
      have hQε : (100 : ℝ) ≤ (4 : ℝ) ^ #Q.parts * ε' ^ 5 := by
        have hinit0 : SzemerediRegularity.initialBound ε' 0 ≤ #Q.parts :=
          (le_max_left _ _).trans (hl₀_le_t₀.trans hQ_ge)
        have h100 := SzemerediRegularity.hundred_lt_pow_initialBound_mul hε'_pos 0
        have hpow : (4 : ℝ) ^ SzemerediRegularity.initialBound ε' 0 ≤ (4 : ℝ) ^ #Q.parts :=
          pow_le_pow_right₀ (by norm_num) hinit0
        have : (0 : ℝ) ≤ ε' ^ 5 := by positivity
        nlinarith
      have hQα : #Q.parts * 16 ^ #Q.parts ≤ Fintype.card α := by
        have h1 := Nat.mul_le_mul hQ_bound (Nat.pow_le_pow_right (by norm_num : 0 < 16) hQ_bound)
        have h2 : T_max * 16 ^ T_max ≤ s :=
          (le_add_right le_rfl).trans ((le_max_right _ _).trans hs_ge_smin)
        have h3 : s ≤ t₀ * s := Nat.le_mul_of_pos_left s (by omega)
        rw [hα_card]; omega
      refine ⟨SzemerediRegularity.increment hQ_eq G' ε',
        SzemerediRegularity.increment_isEquipartition hQ_eq G' ε', ?_, ?_, ?_, Or.inr ?_⟩
      · rw [SzemerediRegularity.card_increment hQα hunif]
        exact hQ_ge.trans (SzemerediRegularity.le_stepBound _)
      · rw [SzemerediRegularity.card_increment hQα hunif, Function.iterate_succ_apply']
        exact SzemerediRegularity.stepBound_mono hQ_le
      · intro A hA
        rw [SzemerediRegularity.increment, Finpartition.mem_bind] at hA
        obtain ⟨U, hU, hAU⟩ := hA
        obtain ⟨a, ha⟩ := hQ_ref U hU
        exact ⟨a, (Finset.map_subset_map.2 (Finpartition.le _ hAU)).trans ha⟩
      · have hstep_eq :
            ε' ^ 5 / 4 * ((i + 1 : ℕ) : ℝ) = ε' ^ 5 / 4 * (i : ℝ) + ε' ^ 5 / 4 := by
          push_cast; ring
        linarith [SzemerediRegularity.energy_increment hQ_eq hQ₇ hQε hQα hunif hε'_pos.le
          hε'_le]
  obtain ⟨Q_final, hQf_eq, hQf_ge, hQf_le, hQf_ref, hQf_unif⟩ := hiter K le_rfl
  have hQf_uniform : Q_final.IsUniform G' ε' := by
    refine hQf_unif.resolve_right fun hE ↦ lt_irrefl (1 : ℝ) ?_
    calc
      (1 : ℝ) = ε' ^ 5 / 4 * (4 / ε' ^ 5) := by
        rw [mul_comm, div_mul_div_cancel₀ (pow_pos hε'_pos 5).ne']; simp
      _ < ε' ^ 5 / 4 * (K : ℝ) := by
        gcongr
        simpa [K, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (4 / ε' ^ (5 : ℕ))
      _ ≤ (Q_final.energy G' : ℝ) := hE
      _ ≤ 1 := mod_cast Q_final.energy_le_one G'
  set t := #Q_final.parts
  have ht_ge_l₀ : l₀ ≤ t := hl₀_le_t₀.trans hQf_ge
  have ht_pos : 0 < t := by omega
  have ht_le_Tmax : t ≤ T_max := hQf_le.trans (stepBound_iterate_mono_init ht₀_le_tinit K)
  rw [Finpartition.IsEquipartition, Set.equitableOn_iff_exists_eq_eq_add_one] at hQf_eq
  obtain ⟨m', hm'⟩ := hQf_eq
  have hm'_ge : m_min ≤ m' := by
    have hsum_le : ∑ A ∈ Q_final.parts, #A ≤ t * (m' + 1) := by
      calc
        ∑ A ∈ Q_final.parts, #A ≤ ∑ _ ∈ Q_final.parts, (m' + 1) :=
          sum_le_sum fun A hA ↦ by rcases hm' _ (Finset.mem_coe.2 hA) with h | h <;> omega
        _ = t * (m' + 1) := by simp [t]
    rw [Q_final.sum_card_parts, Finset.card_univ, hα_card] at hsum_le
    have h1 : T_max * (m_min + 1) ≤ s :=
      (Nat.le_add_left _ _).trans ((le_max_right _ _).trans hs_ge_smin)
    have h2 : T_max * (m_min + 1) ≤ t₀ * s := h1.trans (Nat.le_mul_of_pos_left s (by omega))
    have h3 : t * (m' + 1) ≤ T_max * (m' + 1) := Nat.mul_le_mul_right _ ht_le_Tmax
    exact Nat.succ_le_succ_iff.1
      (Nat.le_of_mul_le_mul_left (h2.trans (hsum_le.trans h3))
        (lt_of_lt_of_le ht_pos ht_le_Tmax))
  let ePart : Fin t ≃ Q_final.parts :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Q_final.parts)).symm
  have htrim : ∀ i : Fin t,
      ∃ (B : Finset α) (ex : Finset α),
        B ∪ ex = (ePart i).1 ∧ Disjoint B ex ∧ #B = m' ∧ #ex ≤ 1 := by
    intro i
    rcases hm' _ (Finset.mem_coe.2 (ePart i).2) with h | h
    · exact ⟨(ePart i).1, ∅, union_empty _, disjoint_empty_right _, h, by simp⟩
    · obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < #(ePart i).1)
      refine ⟨(ePart i).1.erase x, {x},
        by rw [Finset.union_singleton, Finset.insert_erase hx],
        Finset.disjoint_singleton_right.2 (notMem_erase x _), ?_, by simp⟩
      rw [card_erase_of_mem hx, h]; omega
  choose trimB trimEx htrim_union htrim_disj htrim_card htrim_ex using htrim
  let part : Fin t → Finset V := fun i ↦ liftPart (trimB i)
  let V0 : Finset V := V₀_init ∪ Finset.univ.biUnion fun i : Fin t ↦ liftPart (trimEx i)
  have htrimB_sub : ∀ i : Fin t, trimB i ⊆ (ePart i).1 := fun i ↦
    htrim_union i ▸ subset_union_left
  have htrimEx_sub : ∀ i : Fin t, trimEx i ⊆ (ePart i).1 := fun i ↦
    htrim_union i ▸ subset_union_right
  have hpart_disj : Pairwise fun i j : Fin t ↦ Disjoint (part i) (part j) := by
    intro i j hij
    refine Finset.disjoint_left.2 fun v hvi hvj ↦ ?_
    rcases mem_map.1 hvi with ⟨u₁, hu₁, rfl⟩
    rcases mem_map.1 hvj with ⟨u₂, hu₂, heq⟩
    obtain rfl := embα.injective heq.symm
    exact Finset.disjoint_left.1
      (Q_final.disjoint (ePart i).2 (ePart j).2
        fun h ↦ hij (ePart.injective (Subtype.ext h)))
      (htrimB_sub i hu₁) (htrimB_sub j hu₂)
  have hdisj_V0 : ∀ i : Fin t, Disjoint V0 (part i) := by
    intro i
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_left.2 fun v hv₀ hvA ↦ ?_, ?_⟩
    · rcases mem_map.1 hvA with ⟨u, _, rfl⟩; exact u.2 hv₀
    · rw [Finset.disjoint_biUnion_left]
      intro j _
      refine Finset.disjoint_left.2 fun v hvEx hvB ↦ ?_
      rcases mem_map.1 hvEx with ⟨u₁, hu₁, rfl⟩
      rcases mem_map.1 hvB with ⟨u₂, hu₂, heq⟩
      obtain rfl := embα.injective heq.symm
      by_cases hij : i = j
      · subst hij; exact Finset.disjoint_left.1 (htrim_disj i) hu₂ hu₁
      · exact Finset.disjoint_left.1
          (Q_final.disjoint (ePart i).2 (ePart j).2
            fun h ↦ hij (ePart.injective (Subtype.ext h)))
          (htrimB_sub i hu₂) (htrimEx_sub j hu₁)
  have hcover : V0 ∪ Finset.univ.biUnion part = Finset.univ := by
    ext v
    simp only [V0, part, liftPart, mem_union, mem_biUnion, mem_univ, true_and, mem_map,
      iff_true]
    by_cases hv₀ : v ∈ V₀_init
    · exact Or.inl (Or.inl hv₀)
    · obtain ⟨A, hA, huA⟩ :=
        Finset.mem_sup.1 (Q_final.sup_parts.symm ▸ mem_univ (⟨v, hv₀⟩ : α))
      let i : Fin t := ePart.symm ⟨A, hA⟩
      have huA' : (⟨v, hv₀⟩ : α) ∈ trimB i ∪ trimEx i := by
        rw [htrim_union i, show (ePart i).1 = A by simp [i]]; exact huA
      rcases mem_union.1 huA' with huB | huEx
      · exact Or.inr ⟨i, ⟨v, hv₀⟩, huB, rfl⟩
      · exact Or.inl (Or.inr ⟨i, ⟨v, hv₀⟩, huEx, rfl⟩)
  have hcard_V0 : (#V0 : ℝ) ≤ ε * (n : ℝ) := by
    have hV0_nat : #V0 ≤ #V₀_init + t := by
      calc
        #V0 ≤ #V₀_init + #(Finset.univ.biUnion fun i : Fin t ↦ liftPart (trimEx i)) :=
          card_union_le _ _
        _ ≤ #V₀_init + ∑ i : Fin t, #(liftPart (trimEx i)) :=
          Nat.add_le_add_left card_biUnion_le _
        _ ≤ #V₀_init + ∑ _ : Fin t, 1 :=
          Nat.add_le_add_left (sum_le_sum fun i _ ↦ (card_map embα).symm ▸ htrim_ex i) _
        _ = #V₀_init + t := by simp
    have hV0_cast : (#V0 : ℝ) ≤ (k : ℝ) * (s : ℝ) + (T_max : ℝ) := by
      have : (#V0 : ℝ) ≤ (#V₀_init : ℝ) + (t : ℝ) := by exact_mod_cast hV0_nat
      have : (#V₀_init : ℝ) ≤ (k : ℝ) * (s : ℝ) := by exact_mod_cast hV₀_lt.le
      have : (t : ℝ) ≤ (T_max : ℝ) := by exact_mod_cast ht_le_Tmax
      linarith
    have hs_real : (s : ℝ) ≤ (n : ℝ) / (t_init : ℝ) :=
      (le_div_iff₀ (Nat.cast_pos.2 ht_init_pos)).2
        (by exact_mod_cast Nat.div_mul_le_self n t_init)
    have hT_real : (T_max : ℝ) ≤ γ * (n : ℝ) := by
      have hceil : (T_max : ℝ) / γ ≤ ⌈(T_max : ℝ) / γ⌉₊ := Nat.le_ceil _
      have hcast : (⌈(T_max : ℝ) / γ⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast (((le_max_left _ _).trans (le_max_right _ _)).trans hnM)
      have hdiv := (div_le_iff₀ hγ_pos).1 (by linarith : (T_max : ℝ) / γ ≤ (n : ℝ))
      linarith [mul_comm (n : ℝ) γ]
    have hks : (k : ℝ) * (s : ℝ) ≤ ((k : ℝ) / (t_init : ℝ)) * (n : ℝ) := by
      have : (k : ℝ) * ((n : ℝ) / (t_init : ℝ)) = ((k : ℝ) / (t_init : ℝ)) * (n : ℝ) := by ring
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hid : ((k : ℝ) / (t_init : ℝ)) * (n : ℝ) + γ * (n : ℝ) = ε' * (n : ℝ) := by
      simp only [γ]; ring
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hirreg :
      (#(Finset.univ.offDiag.filter fun p : Fin t × Fin t ↦
        ¬ G.IsUniform ε (part p.1) (part p.2)) : ℝ) ≤ ε * (t : ℝ) ^ 2 := by
    let badIdx := Finset.univ.offDiag.filter fun p : Fin t × Fin t ↦
      ¬ G.IsUniform ε (part p.1) (part p.2)
    have hinj_bad :
        Set.InjOn (fun p : Fin t × Fin t ↦ ((ePart p.1).1, (ePart p.2).1)) badIdx :=
      fun _ _ _ _ h ↦ Prod.ext (ePart.injective (Subtype.ext (Prod.mk.inj h).1))
        (ePart.injective (Subtype.ext (Prod.mk.inj h).2))
    have hsub_nonUnif :
        badIdx.image (fun p : Fin t × Fin t ↦ ((ePart p.1).1, (ePart p.2).1)) ⊆
          Q_final.nonUniforms G' ε' := by
      intro q hq
      rcases mem_image.1 hq with ⟨⟨i, j⟩, hp, rfl⟩
      rw [mem_filter, mem_offDiag] at hp
      rw [Finpartition.mk_mem_nonUniforms]
      refine ⟨(ePart i).2, (ePart j).2, fun h ↦ hp.1.2.2 (ePart.injective (Subtype.ext h)), ?_⟩
      intro hunif_G'
      apply hp.2
      have hunif_G :=
        (isUniform_induce_iff G (· ∉ V₀_init) (ePart i).1 (ePart j).1).1 hunif_G'
      have hm'_ge2 : 2 ≤ m' := (le_max_left _ _).trans hm'_ge
      have hm'_big : 2 ≤ (m' : ℝ) * ε' := by
        have hceil : 2 / ε' ≤ ⌈2 / ε'⌉₊ := Nat.le_ceil _
        have hcast : (⌈2 / ε'⌉₊ : ℝ) + 1 ≤ (m' : ℝ) := by
          exact_mod_cast ((le_max_right _ _).trans hm'_ge)
        exact (div_le_iff₀ hε'_pos).1 (by linarith)
      refine isUniform_trim_one G (map_subset_map.2 (htrimB_sub i))
        (map_subset_map.2 (htrimB_sub j)) ?_ ?_ ?_ ?_ hε'_pos h2ε'_le ?_ ?_ hunif_G
      · rw [card_map, card_map, htrim_card i]
        rcases hm' _ (Finset.mem_coe.2 (ePart i).2) with h | h <;> omega
      · rw [card_map, card_map, htrim_card j]
        rcases hm' _ (Finset.mem_coe.2 (ePart j).2) with h | h <;> omega
      · rw [card_map, htrim_card i]; omega
      · rw [card_map, htrim_card j]; omega
      · rw [card_map, htrim_card i]; exact hm'_big
      · rw [card_map, htrim_card j]; exact hm'_big
    have hcard_le : (#badIdx : ℝ) ≤ #(Q_final.nonUniforms G' ε') := by
      exact_mod_cast (card_image_of_injOn hinj_bad ▸ card_le_card hsub_nonUnif)
    have hQ_unif : (#(Q_final.nonUniforms G' ε') : ℝ) ≤ (t * (t - 1) : ℕ) * ε' := hQf_uniform
    have htt1 : ((t * (t - 1) : ℕ) : ℝ) ≤ (t : ℝ) ^ 2 := by
      exact_mod_cast (sq t ▸ Nat.mul_le_mul_left t (Nat.sub_le t 1))
    nlinarith
  let P : RegularPartition G ε :=
    { t := t, ht_pos := ht_pos, V0 := V0, part := part, disj_V0 := hdisj_V0,
      pairwiseDisjoint := hpart_disj, cover := hcover, card_V0_le := hcard_V0,
      equitable := fun i j ↦ by simp [part, liftPart, htrim_card],
      irregular_pairs_le := hirreg }
  choose ω hω using fun i : Fin t ↦ hQf_ref (ePart i).1 (ePart i).2
  refine ⟨P, ?_, ht_le_Tmax.trans ((le_max_right _ _).trans (le_max_right _ _)), ω, fun i ↦ ?_⟩
  · have hm_le : m ≤ l₀ := (le_max_left _ _).trans (le_max_right _ _)
    have hk_le : k ≤ l₀ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    exact (max_le hm_le hk_le).trans ht_ge_l₀
  · exact (map_subset_map.2 (htrimB_sub i)).trans (hω i)

end Papers.arxiv_2607_12980
