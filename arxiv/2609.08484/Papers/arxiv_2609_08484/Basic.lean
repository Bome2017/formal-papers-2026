module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Jakovac, Michael S. Lang, "Sequence
   b-colorings in graphs", arXiv:2609.08484, https://arxiv.org/abs/2609.08484. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08484.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FinCases

/-!
# Sequence b-Colorings: Initial Properties, Bounds, Examples, and Realizability

Formalizes greedy coloring completion, Section 2 bounds and monotonicity inequalities, the
sequential $m$-degree bound, Section 2 examples ($C_4$ and `K_5 □ K_2`, verifying connectedness via
`connected_k5BoxK2` and refuting the claimed `(3^\infty)` value), and Section 3 realizability
(`l:satIter`, `t:finSeqSat`) with the connectedness refutation for `(s_1)` (`s_1 ≥ 2`) and sharp
connected repair.

## Source correspondence

- `s-b-colorings-final.tex` (`arXiv:2609.08484`):
  - Section 2: `chromaticNumber_*`, `realizesFinSeq_const_one_chromaticNumber`,
    `realizesFinSeq_completeGraph_iff`, `*_const_one`,
    `seqBChromaticNumber_le_seqMDegree`, and Section 2 examples (`C_4` and `K_5 □ K_2`, including
    `connected_k5BoxK2`).
  - Section 3: `\label{l:satIter}`, connected disproof and sharp repair.
-/

public section

open scoped BigOperators Finset
open SimpleGraph

namespace Papers.arxiv_2609_08484

/-! ### 1. Greedy Coloring Completion and CDV Preservation -/

section GreedyExtension

private lemma exists_coloring_extend_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) :
    ∀ (n : ℕ) (S : Finset V) (col₀ : S → Fin (d + 1)),
      (Finset.univ \ S).card = n → (∀ u v : S, G.Adj u.1 v.1 → col₀ u ≠ col₀ v) →
      (∀ v : V, v ∉ S → (G.neighborSet v).ncard ≤ d) →
      ∃ c : G.Coloring (Fin (d + 1)), ∀ u : S, c u.1 = col₀ u
  | 0, S, col₀, hcard, hcol₀, _ => by
    have hmem (v : V) : v ∈ S := by_contra fun hnv ↦ Finset.notMem_empty v
      ((Finset.card_eq_zero.mp hcard) ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnv⟩)
    exact ⟨Coloring.mk (fun v ↦ col₀ ⟨v, hmem v⟩)
      (fun hadj ↦ hcol₀ ⟨_, hmem _⟩ ⟨_, hmem _⟩ hadj), fun _ ↦ rfl⟩
  | n + 1, S, col₀, hcard, hcol₀, hdeg => by
    classical
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ S).card)
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
    let nbrs : Finset S := S.attach.filter fun w : S ↦ G.Adj x w.1
    have hnbrs : nbrs.card ≤ d := (le_trans (by
      rw [SimpleGraph.ncard_neighborSet, ← SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_image_of_injective nbrs Subtype.val_injective]
      exact Finset.card_le_card fun w hw ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        exact (G.mem_neighborFinset x u.1).mpr (Finset.mem_filter.mp hu).2) (hdeg x hxS))
    have hlt : (nbrs.image col₀).card < (Finset.univ : Finset (Fin (d + 1))).card := by
      have := Finset.card_image_le (s := nbrs) (f := col₀) |>.trans hnbrs
      simp only [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨a, ha⟩ : ∃ a : Fin (d + 1), a ∉ nbrs.image col₀ := by
      by_contra! hall; simp [Finset.eq_univ_iff_forall.mpr hall] at hlt
    have hadj_ne (w : S) (h : G.Adj x w.1) : col₀ w ≠ a := fun heq ↦
      ha (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_attach S w, h⟩, heq⟩)
    let S' : Finset V := insert x S
    let col₀' : S' → Fin (d + 1) := fun u ↦
      if hu : u.1 = x then a else col₀ ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left hu⟩
    have hcol₀' : ∀ u v : S', G.Adj u.1 v.1 → col₀' u ≠ col₀' v := fun u v h ↦ by
      by_cases hu : u.1 = x <;> by_cases hv : v.1 = x <;> simp only [col₀', hu, hv, ↓reduceDIte]
      · rw [hu, hv] at h; exact (G.irrefl h).elim
      · rw [hu] at h; exact (hadj_ne _ h).symm
      · rw [hv] at h; exact hadj_ne _ h.symm
      · exact hcol₀ ⟨u.1, _⟩ ⟨v.1, _⟩ h
    have hcard' : (Finset.univ \ S').card = n := by
      rw [show Finset.univ \ S' = (Finset.univ \ S).erase x from Finset.sdiff_insert _ _ _,
        Finset.card_erase_of_mem hx, hcard]; omega
    obtain ⟨c, hc⟩ := exists_coloring_extend_aux G d n S' col₀' hcard' hcol₀'
      fun v hv ↦ hdeg v fun h ↦ hv (Finset.mem_insert_of_mem h)
    exact ⟨c, fun u ↦ by
      have hux : u.1 ≠ x := fun h ↦ hxS (h ▸ u.2)
      simpa [col₀', hux] using hc ⟨u.1, Finset.mem_insert_of_mem u.2⟩⟩

/-- Greedy partial-coloring extension: if `col₀ : S → Fin (d + 1)` is proper on `S` and every
vertex outside `S` has degree at most `d`, then `col₀` extends to a proper `(d + 1)`-coloring. -/
theorem exists_coloring_extend_of_degree_le {V : Type*} [Finite V] (G : SimpleGraph V) (d : ℕ)
    (S : Finset V) (col₀ : S → Fin (d + 1))
    (hcol₀ : ∀ u v : S, G.Adj u.1 v.1 → col₀ u ≠ col₀ v)
    (hdeg : ∀ v : V, v ∉ S → (G.neighborSet v).ncard ≤ d) :
    ∃ c : G.Coloring (Fin (d + 1)), ∀ u : S, c u.1 = col₀ u := by
  classical
  cases nonempty_fintype V
  exact exists_coloring_extend_aux G d (Finset.univ \ S).card S col₀ rfl hcol₀ hdeg

/-- Set-based variant of `exists_coloring_extend_of_degree_le`. -/
theorem exists_coloring_extend_subset {V : Type*} [Finite V] (G : SimpleGraph V) (d : ℕ)
    (S : Set V) (col₀ : S → Fin (d + 1))
    (hcol₀ : ∀ u v : S, G.Adj u.1 v.1 → col₀ u ≠ col₀ v)
    (hdeg : ∀ v : V, v ∉ S → (G.neighborSet v).ncard ≤ d) :
    ∃ c : G.Coloring (Fin (d + 1)), ∀ u : S, c u.1 = col₀ u := by
  classical
  cases nonempty_fintype V
  obtain ⟨c, hc⟩ := exists_coloring_extend_of_degree_le G d S.toFinset
    (fun u ↦ col₀ ⟨u.1, Set.mem_toFinset.mp u.2⟩) (fun u v h ↦ hcol₀ ⟨u.1, _⟩ ⟨v.1, _⟩ h)
    fun v hv ↦ hdeg v fun h ↦ hv (Set.mem_toFinset.mpr h)
  exact ⟨c, fun u ↦ hc ⟨u.1, Set.mem_toFinset.mpr u.2⟩⟩

/-- Extending a coloring while fixing the closed neighborhood of `v` preserves `IsCDV`. -/
theorem IsCDV.of_extend_coloring {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {c₁ c₂ : G.Coloring (Fin k)} {S : Set V} {v : V}
    (hagree : ∀ u ∈ S, c₂ u = c₁ u) (hv : v ∈ S) (hN : ∀ w, G.Adj v w → w ∈ S)
    (hdom : ∀ i : Fin k, ∃ u, (u = v ∨ G.Adj v u) ∧ c₁ u = i) : IsCDV G c₂ v := by
  rw [isCDV_iff]; intro i _; obtain ⟨u, rfl | hadj, hu⟩ := hdom i
  · exact Or.inl (by rw [hagree u hv, hu])
  · exact Or.inr ⟨u, hadj, by rw [hagree u (hN u hadj), hu]⟩

/-- A coloring extending `col₀ : S → α` makes `v : S` a CDV if every color appears in `v`'s closed
neighborhood within `S`. -/
theorem IsCDV.of_partial_coloring {V α : Type*} {G : SimpleGraph V} {S : Set V}
    {col₀ : S → α} {c : G.Coloring α} (hagree : ∀ u : S, c u.1 = col₀ u) (v : S)
    (hdom : ∀ a : α, a = col₀ v ∨ ∃ u : S, G.Adj v.1 u.1 ∧ col₀ u = a) : IsCDV G c v.1 := by
  rw [isCDV_iff]; intro a _; rcases hdom a with rfl | ⟨u, hadj, hu⟩
  · exact Or.inl (hagree v).symm
  · exact Or.inr ⟨u.1, hadj, (hagree u).trans hu⟩

end GreedyExtension

/-! ### 2. CDV Degree Bound, Classical $\chi \le \varphi$, and Complete Graphs -/

section ClassicalBounds

variable {V : Type*}

/-- Every CDV in a surjective `Fin k`-coloring has `(neighborSet v).ncard ≥ k - 1`. -/
theorem IsCDV.card_colors_sub_one_le_ncard {G : SimpleGraph V} {k : ℕ}
    {c : G.Coloring (Fin k)} (hsurj : Function.Surjective c) {v : V}
    (hfin : (G.neighborSet v).Finite) (hcdv : IsCDV G c v) :
    k - 1 ≤ (G.neighborSet v).ncard := by
  classical
  have : Fintype (G.neighborSet v) := hfin.fintype
  have hsub : Finset.univ.erase (c v) ⊆ (G.neighborFinset v).image c := fun i hi ↦ by
    rcases (isCDV_iff_of_surjective hsurj).mp hcdv i with heq | ⟨u, hadj, hu⟩
    · exact absurd heq (Finset.mem_erase.mp hi).1
    · exact Finset.mem_image.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj, hu⟩
  rw [show k - 1 = (Finset.univ.erase (c v)).card by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin],
    SimpleGraph.ncard_neighborSet, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Every CDV in a surjective `Fin k`-coloring satisfies `k ≤ (G.neighborSet v).ncard + 1`. -/
theorem IsCDV.card_colors_le_ncard_add_one {G : SimpleGraph V} {k : ℕ}
    {c : G.Coloring (Fin k)} (hsurj : Function.Surjective c) {v : V}
    (hfin : (G.neighborSet v).Finite) (hcdv : IsCDV G c v) :
    k ≤ (G.neighborSet v).ncard + 1 := by
  have := hcdv.card_colors_sub_one_le_ncard hsurj hfin; omega

/-- Every CDV in a surjective `Fin k`-coloring has `k - 1 ≤ G.degree v`. -/
theorem IsCDV.card_colors_sub_one_le_degree {G : SimpleGraph V} {k : ℕ}
    {c : G.Coloring (Fin k)} (hsurj : Function.Surjective c) {v : V}
    [Fintype (G.neighborSet v)] (hcdv : IsCDV G c v) : k - 1 ≤ G.degree v := by
  simpa [SimpleGraph.ncard_neighborSet] using
    hcdv.card_colors_sub_one_le_ncard hsurj (Set.toFinite _)

/-- Every CDV in a surjective `Fin k`-coloring satisfies `k ≤ G.degree v + 1`. -/
theorem IsCDV.card_colors_le_degree_add_one {G : SimpleGraph V} {k : ℕ}
    {c : G.Coloring (Fin k)} (hsurj : Function.Surjective c) {v : V}
    [Fintype (G.neighborSet v)] (hcdv : IsCDV G c v) : k ≤ G.degree v + 1 := by
  have := hcdv.card_colors_sub_one_le_degree hsurj; omega

/-- Any proper coloring of `G` with `G.chromaticNumber` colors is surjective and a b-coloring. -/
theorem chromaticNumber_coloring_isBColoring {G : SimpleGraph V} {k : ℕ}
    (c : G.Coloring (Fin k)) (hk : (k : ℕ∞) = G.chromaticNumber) :
    Function.Surjective c ∧ IsBColoring G c := by
  have hsurj : Function.Surjective c :=
    SimpleGraph.card_le_chromaticNumber_iff_forall_surjective.mp (by simpa using hk.le) c
  refine ⟨hsurj, isBColoring_iff.mpr fun i _ ↦ ?_⟩
  by_contra! hnocdv
  have hmiss : ∀ v : V, c v = i → ∃ a : Fin k, a ≠ i ∧ ∀ u : V, G.Adj v u → c u ≠ a :=
    fun v hv ↦ by
      have hnot := hnocdv v hv; rw [isCDV_iff_of_surjective hsurj] at hnot; push Not at hnot
      obtain ⟨a, hne, hno⟩ := hnot; exact ⟨a, hv ▸ hne, hno⟩
  choose f hfne hfadj using hmiss; classical
  let c' : G.Coloring {j : Fin k // j ≠ i} :=
    Coloring.mk (fun v ↦ if hv : c v = i then ⟨f v hv, hfne v hv⟩ else ⟨c v, hv⟩)
      fun {u v} hadj heq ↦ by
        by_cases hu : c u = i <;> by_cases hv : c v = i <;>
          simp only [hu, hv, ↓reduceDIte, Subtype.mk.injEq] at heq
        · exact c.valid hadj (hu.trans hv.symm)
        · exact hfadj u hu v hadj heq.symm
        · exact hfadj v hv u hadj.symm heq
        · exact c.valid hadj heq
  have hcard : Fintype.card {j : Fin k // j ≠ i} = k - 1 := by
    have := Fintype.card_subtype_compl (fun j : Fin k ↦ j = i); simp_all [Fintype.card_fin]
  have hle := c'.colorable.chromaticNumber_le
  rw [← hk, hcard, Nat.cast_le] at hle; have := Fin.pos i; omega

private lemma chromaticNumber_coe_eq [Finite V] (G : SimpleGraph V) :
    (G.chromaticNumber.toNat : ℕ∞) = G.chromaticNumber :=
  ENat.natCast_toNat (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr
    ⟨_, G.colorable_chromaticNumber_of_fintype⟩)

private lemma chromaticNumber_toNat_pos [Finite V] [Nonempty V] (G : SimpleGraph V) :
    0 < G.chromaticNumber.toNat := by
  have h0 := G.colorable_chromaticNumber_of_fintype.chromaticNumber_pos
  rwa [← chromaticNumber_coe_eq G, Nat.cast_pos] at h0

private lemma prefixSeq_constSeq_eq (a k : ℕ) : prefixSeq (constSeq a) k = constFinSeq a k := by
  ext i; simp

/-- A `Fin k`-coloring realizes `(1^k)` iff it is a surjective b-coloring. -/
theorem realizesFinSeq_constFinSeq_one_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    RealizesFinSeq G (constFinSeq 1 k) ↔
      ∃ c : G.Coloring (Fin k), Function.Surjective c ∧ IsBColoring G c := by
  constructor
  · intro hreal; obtain ⟨c, hc⟩ := realizesFinSeq_iff.mp hreal
    exact ⟨c, hc.surjective (fun _ ↦ by simp), hc.isBColoring (fun _ ↦ by simp)⟩
  · rintro ⟨c, hsurj, hb⟩; refine realizesFinSeq_iff.mpr ⟨c, coloringRealizes_iff.mpr fun i ↦ ?_⟩
    obtain ⟨v, hv, hcdv⟩ := (isBColoring_iff.mp hb) i (hsurj.range_eq ▸ Set.mem_univ i)
    rw [constFinSeq_apply, cdvCount_def]
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv, hcdv⟩)

/-- Every finite graph realizes `(1^{χ(G)})`. -/
theorem realizesFinSeq_const_one_chromaticNumber [Finite V] (G : SimpleGraph V) :
    RealizesFinSeq G (constFinSeq 1 G.chromaticNumber.toNat) := by
  obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
  exact realizesFinSeq_constFinSeq_one_iff.mpr
    ⟨c, chromaticNumber_coloring_isBColoring c (chromaticNumber_coe_eq G)⟩

/-- Classical inequality $\chi(G) \le \varphi(G)$ for finite nonempty graphs. -/
theorem chromaticNumber_toNat_le_bChromaticNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.chromaticNumber.toNat ≤ bChromaticNumber G := by
  obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
  obtain ⟨hsurj, hb⟩ := chromaticNumber_coloring_isBColoring c (chromaticNumber_coe_eq G)
  exact le_bChromaticNumber (chromaticNumber_toNat_pos G) c hsurj hb

/-- The complete graph `K_n` realizes `(1^n)`. -/
theorem realizesFinSeq_completeGraph_constFinSeq (n : ℕ) :
    RealizesFinSeq (completeGraph (Fin n)) (constFinSeq 1 n) := by
  refine realizesFinSeq_iff.mpr
    ⟨(completeGraph (Fin n)).selfColoring, coloringRealizes_iff.mpr fun i ↦ ?_⟩
  have hcdv : IsCDV (completeGraph (Fin n)) (completeGraph (Fin n)).selfColoring i := by
    rw [isCDV_iff]; intro a _
    exact if h : a = i then Or.inl h else Or.inr ⟨a, Ne.symm h, rfl⟩
  rw [constFinSeq_apply, cdvCount_def]
  exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨i, rfl, hcdv⟩)

/-- A complete graph `K_n` realizes a valid finite sequence `s : Fin k → ℕ` iff `k = n` and
`s = (1^k)`. -/
theorem realizesFinSeq_completeGraph_iff {n k : ℕ} {s : Fin k → ℕ} (hs : IsValidFinSeq s) :
    RealizesFinSeq (completeGraph (Fin n)) s ↔ k = n ∧ s = constFinSeq 1 k := by
  constructor
  · intro hreal; obtain ⟨c, hc⟩ := realizesFinSeq_iff.mp hreal
    have hsurj := hc.surjective (isValidFinSeq_iff.mp hs).2.2
    have hinj := SimpleGraph.Hom.injective_of_top_hom c
    refine ⟨le_antisymm (by simpa using Nat.card_le_card_of_surjective c hsurj)
      (by simpa using Nat.card_le_card_of_injective c hinj), funext fun i ↦ ?_⟩
    rw [constFinSeq_apply]; have hge := (isValidFinSeq_iff.mp hs).2.2 i
    have hle_cdv := (coloringRealizes_iff.mp hc) i; obtain ⟨v, hv⟩ := hsurj i
    have hsub : {w : Fin n | c w = i ∧ IsCDV (completeGraph (Fin n)) c w} ⊆ {v} :=
      fun _ hw ↦ Set.mem_singleton_iff.mpr (hinj (hw.1.trans hv.symm))
    have hcdv_le : cdvCount (completeGraph (Fin n)) c i ≤ 1 := by
      rw [cdvCount_def]; exact (Set.ncard_le_ncard hsub).trans_eq (Set.ncard_singleton v)
    omega
  · rintro ⟨rfl, rfl⟩; exact realizesFinSeq_completeGraph_constFinSeq k

/-- The `(1^∞)`-spectrum of a finite graph equals the set of positive `k` with a surjective
`Fin k` b-coloring. -/
theorem seqSpectrum_const_one [Finite V] (G : SimpleGraph V) :
    seqSpectrum G (constSeq 1) =
      {k : ℕ | 0 < k ∧ ∃ c : G.Coloring (Fin k), Function.Surjective c ∧ IsBColoring G c} := by
  ext k; rw [mem_seqSpectrum_iff, Set.mem_ofPred_eq, prefixSeq_constSeq_eq]
  exact and_congr_right fun _ ↦ realizesFinSeq_constFinSeq_one_iff

/-- Every finite nonempty graph realizes `(1^∞)`. -/
theorem realizesInfSeq_const_one [Finite V] [Nonempty V] (G : SimpleGraph V) :
    RealizesInfSeq G (constSeq 1) :=
  realizesInfSeq_iff.mpr ⟨G.chromaticNumber.toNat, chromaticNumber_toNat_pos G,
    by rw [prefixSeq_constSeq_eq]; exact realizesFinSeq_const_one_chromaticNumber G⟩

/-- $\chi_{(1^\infty)}(G) = \chi(G)$ for every finite graph `G`. -/
theorem seqChromaticNumber_const_one [Finite V] (G : SimpleGraph V) :
    seqChromaticNumber G (constSeq 1) = G.chromaticNumber.toNat := by
  by_cases hne : Nonempty V
  · have hmem : G.chromaticNumber.toNat ∈ seqSpectrum G (constSeq 1) := by
      rw [mem_seqSpectrum_iff, prefixSeq_constSeq_eq]
      exact ⟨chromaticNumber_toNat_pos G, realizesFinSeq_const_one_chromaticNumber G⟩
    refine le_antisymm (seqChromaticNumber_le_of_mem hmem) ?_
    obtain ⟨c, _⟩ := realizesFinSeq_iff.mp
      (mem_seqSpectrum_iff.mp (seqChromaticNumber_mem_seqSpectrum (realizesInfSeq_const_one G))).2
    exact ENat.toNat_le_of_le_natCast (by simpa using c.colorable :
      G.Colorable (seqChromaticNumber G (constSeq 1))).chromaticNumber_le
  · rw [not_nonempty_iff] at hne
    have hempty : seqSpectrum G (constSeq 1) = ∅ := by
      ext k; rw [mem_seqSpectrum_iff]; refine ⟨fun ⟨hk, hreal⟩ ↦ ?_, False.elim⟩
      obtain ⟨c, hc⟩ := realizesFinSeq_iff.mp hreal
      exact IsEmpty.false (hc.surjective (fun _ ↦ by simp) ⟨0, hk⟩).choose
    rw [seqChromaticNumber_def, hempty, SimpleGraph.chromaticNumber_eq_zero_of_isEmpty]; simp

/-- $\varphi_{(1^\infty)}(G) = \varphi(G)$ for every finite graph `G`. -/
theorem seqBChromaticNumber_const_one [Finite V] (G : SimpleGraph V) :
    seqBChromaticNumber G (constSeq 1) = bChromaticNumber G := by
  rw [seqBChromaticNumber_def, bChromaticNumber_def, seqSpectrum_const_one]

/-- The sequential $m$-degree $m_{(1^\infty)}(G)$ equals $\max\{k \ge 1 : k \le n_k(G)\}$. -/
theorem seqMDegree_const_one (G : SimpleGraph V) :
    seqMDegree G (constSeq 1) = sSup {k : ℕ | 0 < k ∧ k ≤ numDegGe G k} := by
  rw [seqMDegree_def]; congr 1; ext k; simp [constSeq_apply]

end ClassicalBounds

/-! ### 3. Monotonicity Inequalities and Sequential $m$-Degree Bound -/

section InequalitiesAndMDegree

variable {V : Type*}

/-- If a graph `G` realizes an infinite sequence `s`, then $\chi(G) \le \chi_S(G)$. -/
theorem chromaticNumber_toNat_le_seqChromaticNumber {G : SimpleGraph V}
    {s : ℕ → ℕ} (hreal : RealizesInfSeq G s) :
    G.chromaticNumber.toNat ≤ seqChromaticNumber G s := by
  obtain ⟨c, _⟩ := realizesFinSeq_iff.mp
    (mem_seqSpectrum_iff.mp (seqChromaticNumber_mem_seqSpectrum hreal)).2
  exact ENat.toNat_le_of_le_natCast
    (by simpa using c.colorable : G.Colorable (seqChromaticNumber G s)).chromaticNumber_le

/-- If `S ≤ T` and `G` realizes `T`, then $\chi_S(G) \le \chi_T(G)$. -/
theorem seqChromaticNumber_mono {G : SimpleGraph V} {s t : ℕ → ℕ} (hst : s ≤ t)
    (ht : RealizesInfSeq G t) : seqChromaticNumber G s ≤ seqChromaticNumber G t := by
  rw [seqChromaticNumber_def, seqChromaticNumber_def]
  exact csInf_le_csInf (OrderBot.bddBelow _) ht.nonempty_seqSpectrum (seqSpectrum_mono_antitone hst)

/-- If `S ≤ T` and `S` has positive entries on finite `G`, then $\varphi_T(G) \le \varphi_S(G)$. -/
theorem seqBChromaticNumber_anti [Finite V] {G : SimpleGraph V} {s t : ℕ → ℕ}
    (hs : ∀ i, 1 ≤ s i) (hst : s ≤ t) : seqBChromaticNumber G t ≤ seqBChromaticNumber G s := by
  by_cases ht : RealizesInfSeq G t
  · rw [seqBChromaticNumber_def, seqBChromaticNumber_def]
    exact csSup_le_csSup (bddAbove_seqSpectrum G hs) ht.nonempty_seqSpectrum
      (seqSpectrum_mono_antitone hst)
  · have hempty : seqSpectrum G t = ∅ := by
      ext k; rw [mem_seqSpectrum_iff]
      exact ⟨fun hk ↦ ht (realizesInfSeq_iff.mpr ⟨k, hk⟩), False.elim⟩
    rw [seqBChromaticNumber_def, hempty]; simp

/-- For every valid infinite sequence `s` and finite `G`, $\varphi_S(G) \le \varphi(G)$. -/
theorem seqBChromaticNumber_le_bChromaticNumber [Finite V] {G : SimpleGraph V} {s : ℕ → ℕ}
    (hs : ∀ i, 1 ≤ s i) : seqBChromaticNumber G s ≤ bChromaticNumber G := by
  rw [← seqBChromaticNumber_const_one G]
  exact seqBChromaticNumber_anti (fun _ ↦ by simp) (fun i ↦ by simpa using hs i)

/-- Classical bound $\varphi(G) \le \Delta(G) + 1$ for finite graphs. -/
theorem bChromaticNumber_le_maxDegree_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : bChromaticNumber G ≤ G.maxDegree + 1 := by
  refine bChromaticNumber_le_of_forall fun k hk c hsurj hb ↦ ?_
  obtain ⟨v, _, hcdv⟩ := (isBColoring_iff.mp hb) ⟨0, by omega⟩ (hsurj.range_eq ▸ Set.mem_univ _)
  have := hcdv.card_colors_le_degree_add_one hsurj; have := G.degree_le_maxDegree v; omega

/-- Monotonicity chain for finite `G` realizing valid infinite sequences `S ≤ T`. -/
theorem seq_bColoring_ineqs [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : ℕ → ℕ} (hS : IsValidInfSeq S) (hT : IsValidInfSeq T)
    (hGS : RealizesInfSeq G S) (hGT : RealizesInfSeq G T) (hST : S ≤ T) :
    G.chromaticNumber.toNat ≤ seqChromaticNumber G S ∧
      seqChromaticNumber G S ≤ seqChromaticNumber G T ∧
      seqChromaticNumber G T ≤ seqBChromaticNumber G T ∧
      seqBChromaticNumber G T ≤ seqBChromaticNumber G S ∧
      seqBChromaticNumber G S ≤ bChromaticNumber G ∧
      bChromaticNumber G ≤ G.maxDegree + 1 :=
  ⟨chromaticNumber_toNat_le_seqChromaticNumber hGS, seqChromaticNumber_mono hST hGT,
    seqChromaticNumber_le_seqBChromaticNumber (isValidInfSeq_iff.mp hT).2 hGT,
    seqBChromaticNumber_anti (isValidInfSeq_iff.mp hS).2 hST,
    seqBChromaticNumber_le_bChromaticNumber (isValidInfSeq_iff.mp hS).2,
    bChromaticNumber_le_maxDegree_add_one G⟩

/-- If finite `G` realizes `s : Fin k → ℕ` with positive entries, then $\sum s_i \le n_k(G)$. -/
theorem sum_le_numDegGe_of_realizesFinSeq [Finite V] {G : SimpleGraph V} {k : ℕ}
    {s : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (hreal : RealizesFinSeq G s) :
    (∑ i : Fin k, s i) ≤ numDegGe G k := by
  classical
  cases nonempty_fintype V
  obtain ⟨c, hc⟩ := realizesFinSeq_iff.mp hreal
  have hsurj := hc.surjective hs
  let Tfin : Finset V := Finset.univ.filter fun v : V ↦ k - 1 ≤ (G.neighborSet v).ncard
  let Afin : Fin k → Finset V := fun i ↦ Finset.univ.filter fun v : V ↦ c v = i ∧ IsCDV G c v
  have hsub : (Finset.univ : Finset (Fin k)).biUnion Afin ⊆ Tfin := fun v hv ↦ by
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
      ((Finset.mem_filter.mp hvi).2).2.card_colors_sub_one_le_ncard hsurj (Set.toFinite _)⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) Afin := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun _ hvi hvj ↦
      hij (((Finset.mem_filter.mp hvi).2).1.symm.trans ((Finset.mem_filter.mp hvj).2).1)
  have hsum_le : ∑ i : Fin k, s i ≤ ∑ i : Fin k, (Afin i).card := Finset.sum_le_sum fun i _ ↦ by
    have hsi := (coloringRealizes_iff.mp hc) i; rw [cdvCount_def] at hsi
    have hcard : (Afin i).card = ({v : V | c v = i ∧ IsCDV G c v}).ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [Afin]
    omega
  have hTcard : Tfin.card = numDegGe G k := by
    rw [numDegGe_def, ← Set.ncard_coe_finset]; congr 1; ext v; simp [Tfin]
  calc ∑ i : Fin k, s i ≤ ∑ i : Fin k, (Afin i).card := hsum_le
    _ = ((Finset.univ : Finset (Fin k)).biUnion Afin).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Tfin.card := Finset.card_le_card hsub
    _ = numDegGe G k := hTcard

/-- For every finite graph `G` and valid infinite sequence `s`, $\varphi_S(G) \le m_S(G)$. -/
theorem seqBChromaticNumber_le_seqMDegree [Finite V] (G : SimpleGraph V) {s : ℕ → ℕ}
    (hs : IsValidInfSeq s) : seqBChromaticNumber G s ≤ seqMDegree G s := by
  refine seqBChromaticNumber_le_of_forall fun k hk hreal ↦ ?_
  have hle := sum_le_numDegGe_of_realizesFinSeq
    (fun i : Fin k ↦ by simpa using (isValidInfSeq_iff.mp hs).2 i.1) hreal
  rw [show (∑ i : Fin k, prefixSeq s k i) = ∑ i ∈ Finset.range k, s i by
    simpa [prefixSeq_apply] using Fin.sum_univ_eq_sum_range s k] at hle
  have hk_le := le_seqMDegree (isValidInfSeq_iff.mp hs).2 (by omega) hle; omega

/-- Sequential $m$-degree is antitone in the sequence: $S \le T \implies m_T(G) \le m_S(G)$. -/
theorem seqMDegree_anti [Finite V] (G : SimpleGraph V) {s t : ℕ → ℕ}
    (hs : ∀ i, 1 ≤ s i) (hst : s ≤ t) : seqMDegree G t ≤ seqMDegree G s := by
  rw [seqMDegree_def]; refine csSup_le' ?_
  rintro k ⟨hk, hsum⟩; exact le_seqMDegree hs hk ((Finset.sum_le_sum fun i _ ↦ hst i).trans hsum)

end InequalitiesAndMDegree

/-! ### 4. Section 2 Examples and Refutation of the $K_5 \square K_2$ Claim -/

section Examples

private lemma cycleGraph_four_degree (v : Fin 4) : (cycleGraph 4).degree v = 2 := by
  fin_cases v <;> decide

private def cycleGraph4Coloring : (cycleGraph 4).Coloring (Fin 2) :=
  Coloring.mk (fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩) fun {u v} h ↦ by
    fin_cases u <;> fin_cases v <;> revert h <;> decide

private lemma cycleGraph4Coloring_surjective : Function.Surjective cycleGraph4Coloring :=
  fun i ↦ by fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]

private lemma cycleGraph4Coloring_cdv (v : Fin 4) :
    IsCDV (cycleGraph 4) cycleGraph4Coloring v := by
  rw [isCDV_iff_of_surjective cycleGraph4Coloring_surjective]
  fin_cases v <;> intro a <;> fin_cases a <;> first
    | exact Or.inl rfl | exact Or.inr ⟨1, by decide, rfl⟩ | exact Or.inr ⟨0, by decide, rfl⟩

private lemma cycleGraph_four_no_bColoring_gt_two {k : ℕ} (hk : 2 < k)
    (c : (cycleGraph 4).Coloring (Fin k)) (hsurj : Function.Surjective c) :
    ¬ IsBColoring (cycleGraph 4) c := by
  intro hb; by_cases hk3 : 3 < k
  · obtain ⟨v, _, hcdv⟩ := (isBColoring_iff.mp hb) ⟨0, by omega⟩ (hsurj.range_eq ▸ Set.mem_univ _)
    have hle := hcdv.card_colors_le_degree_add_one hsurj
    rw [cycleGraph_four_degree v] at hle; omega
  · have hk_eq : k = 3 := by omega
    subst hk_eq
    obtain ⟨v, hv, hcdv⟩ := (isBColoring_iff.mp hb) 0 (hsurj.range_eq ▸ Set.mem_univ 0)
    have hnbr : ∀ u : Fin 4, (cycleGraph 4).Adj v u → u = v + 1 ∨ u = v + 3 := fun u h ↦ by
      fin_cases v <;> fin_cases u <;> revert h <;> decide
    have hopp : ∀ u, (u = v + 1 ∨ u = v + 3) → (cycleGraph 4).Adj u (v + 2) := by
      rintro u (rfl | rfl) <;> fin_cases v <;> decide
    obtain ⟨u1, h1, hu1⟩ := ((isCDV_iff_of_surjective hsurj).mp hcdv 1).resolve_left (by simp [hv])
    obtain ⟨u2, h2, hu2⟩ := ((isCDV_iff_of_surjective hsurj).mp hcdv 2).resolve_left (by simp [hv])
    have hv2 : c (v + 2) = 0 := Fin.ext (by
      have ha : (c (v + 2)).1 ≠ 1 :=
        fun h ↦ c.valid (hopp u1 (hnbr u1 h1)) (hu1.trans (Fin.ext h).symm)
      have hb' : (c (v + 2)).1 ≠ 2 :=
        fun h ↦ c.valid (hopp u2 (hnbr u2 h2)) (hu2.trans (Fin.ext h).symm)
      have := (c (v + 2)).isLt; omega)
    obtain ⟨w, hw, hwcdv⟩ := (isBColoring_iff.mp hb) 1 (hsurj.range_eq ▸ Set.mem_univ 1)
    have hw_cases : w = v + 1 ∨ w = v + 3 := by
      have hw0 : w ≠ v := fun h ↦ by simp [h, hv] at hw
      have hw2 : w ≠ v + 2 := fun h ↦ by simp [h, hv2] at hw
      fin_cases v <;> fin_cases w <;> simp_all
    rcases (isCDV_iff_of_surjective hsurj).mp hwcdv 2 with h2' | ⟨u, hadj, hu⟩
    · rw [hw] at h2'; cases h2'
    · have hu0 : c u = 0 := by rcases hw_cases with rfl | rfl <;> {
        have hc : u = v ∨ u = v + 2 := by fin_cases v <;> fin_cases u <;> revert hadj <;> decide
        rcases hc with rfl | rfl <;> assumption }
      simp [hu0] at hu

private lemma cycleGraph4_bChromaticNumber : bChromaticNumber (cycleGraph 4) = 2 := by
  refine le_antisymm (bChromaticNumber_le_of_forall fun k hk c hsurj ↦
      cycleGraph_four_no_bColoring_gt_two hk c hsurj) ?_
  refine le_bChromaticNumber (by decide) cycleGraph4Coloring cycleGraph4Coloring_surjective ?_
  rw [isBColoring_iff]; intro a _; fin_cases a
  · exact ⟨0, rfl, cycleGraph4Coloring_cdv 0⟩
  · exact ⟨1, rfl, cycleGraph4Coloring_cdv 1⟩

/-- For $C_4$ and $S = (2, 1^\infty)$, $\varphi_S(C_4) = 2$. -/
theorem seqBChromaticNumber_cycleGraph_four :
    seqBChromaticNumber (cycleGraph 4) (consSeq 2 (constSeq 1)) = 2 := by
  have hle : seqBChromaticNumber (cycleGraph 4) (consSeq 2 (constSeq 1)) ≤ 2 :=
    (seqBChromaticNumber_le_bChromaticNumber fun n ↦ by cases n <;> simp).trans_eq
      cycleGraph4_bChromaticNumber
  refine le_antisymm hle (le_seqBChromaticNumber (fun n ↦ by cases n <;> simp) ?_)
  refine mem_seqSpectrum_iff.mpr ⟨by decide,
    realizesFinSeq_iff.mpr ⟨cycleGraph4Coloring, coloringRealizes_iff.mpr fun i ↦ ?_⟩⟩
  fin_cases i
  · simp only [prefixSeq_apply, consSeq_zero, cdvCount_def]
    have hsub : ({0, 2} : Set (Fin 4)) ⊆
        {v : Fin 4 | cycleGraph4Coloring v = 0 ∧ IsCDV (cycleGraph 4) cycleGraph4Coloring v} := by
      rintro v (rfl | rfl) <;> exact ⟨rfl, cycleGraph4Coloring_cdv _⟩
    exact (Set.ncard_pair (by decide : (0 : Fin 4) ≠ 2)).symm.trans_le (Set.ncard_le_ncard hsub)
  · simp only [prefixSeq_apply, consSeq_succ, constSeq_apply, cdvCount_def]
    exact Nat.succ_le_of_lt
      ((Set.ncard_pos (Set.toFinite _)).mpr ⟨1, rfl, cycleGraph4Coloring_cdv 1⟩)

/-- For $C_4$ and $S = (2, 1^\infty)$, $m_S(C_4) = 3$. -/
theorem seqMDegree_cycleGraph_four :
    seqMDegree (cycleGraph 4) (consSeq 2 (constSeq 1)) = 3 := by
  have hpos : ∀ i, 1 ≤ consSeq 2 (constSeq 1) i := fun i ↦ by cases i <;> simp
  apply le_antisymm
  · refine seqMDegree_le_of_lt fun k hk ↦ ?_
    have hnum : numDegGe (cycleGraph 4) k = 0 := by
      rw [numDegGe_eq_finset_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _; rw [cycleGraph_four_degree v]; omega
    rw [hnum]; exact Finset.sum_pos (fun i _ ↦ hpos i) (Finset.nonempty_range_iff.mpr (by omega))
  · refine le_seqMDegree hpos (by decide) ?_
    have hnum : numDegGe (cycleGraph 4) 3 = 4 := by
      rw [numDegGe_eq_finset_card]
      have : (Finset.univ.filter fun v : Fin 4 ↦ 3 - 1 ≤ (cycleGraph 4).degree v) =
          Finset.univ := by ext v; simp [cycleGraph_four_degree v]
      rw [this, Finset.card_univ, Fintype.card_fin]
    have hsum : (∑ i ∈ Finset.range 3, consSeq 2 (constSeq 1) i) = 4 := by
      simp [Finset.sum_range_succ]
    omega

/-- $K_5 \square K_2$ is connected. -/
theorem connected_k5BoxK2 : (completeGraph (Fin 5) □ completeGraph (Fin 2)).Connected :=
  SimpleGraph.connected_top.boxProd SimpleGraph.connected_top

private lemma k5BoxK2_ncard_neighborSet (x : Fin 5 × Fin 2) :
    ((completeGraph (Fin 5) □ completeGraph (Fin 2)).neighborSet x).ncard = 5 := by
  classical
  rw [SimpleGraph.ncard_neighborSet, SimpleGraph.degree_boxProd,
    SimpleGraph.complete_graph_degree, SimpleGraph.complete_graph_degree]; simp

/-- For $G = K_5 \square K_2$ and $S = (3^\infty)$, $m_S(G) = 3$. -/
theorem seqMDegree_k5BoxK2_constThree :
    seqMDegree (completeGraph (Fin 5) □ completeGraph (Fin 2)) (constSeq 3) = 3 := by
  have hpos : ∀ i, 1 ≤ constSeq 3 i := fun _ ↦ by simp
  apply le_antisymm
  · refine seqMDegree_le_of_lt fun k hk ↦ ?_
    have hnum : numDegGe (completeGraph (Fin 5) □ completeGraph (Fin 2)) k ≤ 10 := by
      simpa using numDegGe_le_card (completeGraph (Fin 5) □ completeGraph (Fin 2)) k
    have hsum : ∑ i ∈ Finset.range k, constSeq 3 i = 3 * k := by
      simp [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  · refine le_seqMDegree hpos (by decide) ?_
    have hnum : numDegGe (completeGraph (Fin 5) □ completeGraph (Fin 2)) 3 = 10 := by
      rw [numDegGe_def]
      have hset : {v : Fin 5 × Fin 2 |
          3 - 1 ≤ ((completeGraph (Fin 5) □ completeGraph (Fin 2)).neighborSet v).ncard} =
          Set.univ := by ext v; rw [Set.mem_ofPred_eq, k5BoxK2_ncard_neighborSet v]; simp
      rw [hset, Set.ncard_univ]; simp
    have hsum : (∑ i ∈ Finset.range 3, constSeq 3 i) = 9 := by simp
    omega

/-- For $G = K_5 \square K_2$, the classical b-chromatic number is $\varphi(G) = 5$. -/
theorem bChromaticNumber_k5BoxK2 :
    bChromaticNumber (completeGraph (Fin 5) □ completeGraph (Fin 2)) = 5 := by
  let G := completeGraph (Fin 5) □ completeGraph (Fin 2)
  apply le_antisymm
  · refine bChromaticNumber_le_of_forall fun k hk c hsurj hb ↦ ?_
    by_cases hk6 : 6 < k
    · obtain ⟨v, _, hcdv⟩ :=
        (isBColoring_iff.mp hb) ⟨0, by omega⟩ (hsurj.range_eq ▸ Set.mem_univ _)
      have hle := hcdv.card_colors_le_ncard_add_one hsurj (Set.toFinite _)
      rw [k5BoxK2_ncard_neighborSet v] at hle; omega
    · have hk_eq : k = 6 := by omega
      subst hk_eq
      have hinj (r : Fin 2) : Function.Injective (fun i : Fin 5 ↦ c (i, r)) := fun i j hij ↦ by
        by_contra hne; exact c.valid (SimpleGraph.boxProd_adj_left.mpr hne) hij
      have hmiss (r : Fin 2) : ∃ a : Fin 6, ∀ i : Fin 5, c (i, r) ≠ a := by
        have hlt : (Finset.univ.image fun i : Fin 5 ↦ c (i, r)).card <
            (Finset.univ : Finset (Fin 6)).card :=
          (Finset.card_image_le.trans_eq (Finset.card_fin 5)).trans_lt (by decide)
        obtain ⟨a, ha⟩ : ∃ a : Fin 6, a ∉ Finset.univ.image fun i : Fin 5 ↦ c (i, r) := by
          by_contra! hall; simp [Finset.eq_univ_iff_forall.mpr hall] at hlt
        exact ⟨a, fun i h ↦ ha (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)⟩
      obtain ⟨a₀, ha₀⟩ := hmiss 0; obtain ⟨a₁, ha₁⟩ := hmiss 1
      obtain ⟨⟨j₀, r₀⟩, hj₀⟩ := hsurj a₀
      have hr₀ : r₀ = 1 := by fin_cases r₀ <;> [exact absurd hj₀ (ha₀ j₀); rfl]
      subst hr₀
      obtain ⟨⟨j₁, r₁⟩, hj₁⟩ := hsurj a₁
      have hr₁ : r₁ = 0 := by fin_cases r₁ <;> [rfl; exact absurd hj₁ (ha₁ j₁)]
      subst hr₁
      have hsub : (Finset.univ : Finset (Fin 6)) ⊆ {a₀, a₁, c (j₀, 0), c (j₁, 1)} := by
        intro b _
        by_cases hb0 : b = a₀
        · simp [hb0]
        by_cases hb1 : b = a₁
        · simp [hb1]
        obtain ⟨⟨x, r⟩, hxr, hcdv⟩ := (isBColoring_iff.mp hb) b (hsurj.range_eq ▸ Set.mem_univ b)
        fin_cases r <;> dsimp at hxr
        · rcases (isCDV_iff_of_surjective hsurj).mp hcdv a₀ with h | ⟨⟨x', r'⟩, hadj, hu⟩
          · exact absurd h.symm (hxr ▸ hb0)
          · fin_cases r'
            · exact absurd hu (ha₀ x')
            · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h01⟩ | ⟨_, hxx'⟩
              · simp at h01
              · dsimp at hxx' hu; rw [hxx', hinj 1 (hu.trans hj₀.symm)] at hxr; simp [hxr]
        · rcases (isCDV_iff_of_surjective hsurj).mp hcdv a₁ with h | ⟨⟨x', r'⟩, hadj, hu⟩
          · exact absurd h.symm (hxr ▸ hb1)
          · fin_cases r'
            · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h10⟩ | ⟨_, hxx'⟩
              · simp at h10
              · dsimp at hxx' hu; rw [hxx', hinj 0 (hu.trans hj₁.symm)] at hxr; simp [hxr]
            · exact absurd hu (ha₁ x')
      have hcard_le : (Finset.univ : Finset (Fin 6)).card ≤ 4 :=
        (Finset.card_le_card hsub).trans <| by
          have h1 := Finset.card_insert_le a₀ {a₁, c (j₀, 0), c (j₁, 1)}
          have h2 := Finset.card_insert_le a₁ {c (j₀, 0), c (j₁, 1)}
          have h3 := Finset.card_le_two (a := c (j₀, 0)) (b := c (j₁, 1)); omega
      simp at hcard_le
  · let c : G.Coloring (Fin 5) :=
      Coloring.mk (fun x ↦ x.1 + Fin.castLE (by decide) x.2) (by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hadj heq
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · simp only at hb heq; rw [hb] at heq; exact ha (add_right_cancel heq)
        · simp only at ha heq; rw [ha] at heq
          have hb' := add_left_cancel heq; have hbne : b₁ ≠ b₂ := hb
          fin_cases b₁ <;> fin_cases b₂ <;> revert hbne hb' <;> decide)
    have hc_apply (x : Fin 5 × Fin 2) : c x = x.1 + Fin.castLE (by decide) x.2 := rfl
    have hsurj : Function.Surjective c := fun i ↦ ⟨(i, 0), by simp [hc_apply]⟩
    have hb : IsBColoring G c := by
      rw [isBColoring_iff]; intro i _
      refine ⟨(i, 0), by simp [hc_apply], (isCDV_iff_of_surjective hsurj).mpr fun a ↦ ?_⟩
      exact if hai : a = i then Or.inl (by simp [hc_apply, hai]) else
        Or.inr ⟨(a, 0), SimpleGraph.boxProd_adj_left.mpr (Ne.symm hai), by simp [hc_apply]⟩
    exact le_bChromaticNumber (by decide) c hsurj hb

/-- $K_5 \square K_2$ does not realize the constant sequence $(3^\infty)$, refuting the claimed
equality $\varphi_{(3^\infty)}(K_5 \square K_2) = 2$. -/
theorem not_realizesInfSeq_k5BoxK2_constThree :
    ¬ RealizesInfSeq (completeGraph (Fin 5) □ completeGraph (Fin 2)) (constSeq 3) := by
  rintro hreal; obtain ⟨k, hk, hfin⟩ := realizesInfSeq_iff.mp hreal
  by_cases hk4 : k ≤ 4
  · obtain ⟨c, _⟩ := realizesFinSeq_iff.mp hfin
    have hcol5 : (completeGraph (Fin 5)).Colorable k := (by simpa using c.colorable :
      (completeGraph (Fin 5) □ completeGraph (Fin 2)).Colorable k).of_hom
      ((completeGraph (Fin 5)).boxProdLeft (completeGraph (Fin 2)) (0 : Fin 2)).toHom
    have hchi : ((5 : ℕ) : ℕ∞) ≤ (k : ℕ∞) :=
      calc ((5 : ℕ) : ℕ∞) = (completeGraph (Fin 5)).chromaticNumber := by simp
        _ ≤ k := hcol5.chromaticNumber_le
    rw [Nat.cast_le] at hchi; omega
  · have hsum_le := sum_le_numDegGe_of_realizesFinSeq (fun _ ↦ by simp) hfin
    have hsum_eq : ∑ i : Fin k, prefixSeq (constSeq 3) k i = 3 * k := by
      simp [prefixSeq_apply, constSeq_apply, Finset.sum_const, smul_eq_mul, mul_comm]
    have hnum_le : numDegGe (completeGraph (Fin 5) □ completeGraph (Fin 2)) k ≤ 10 := by
      simpa using numDegGe_le_card (completeGraph (Fin 5) □ completeGraph (Fin 2)) k
    omega

/-- Consequence for $(3^\infty)$ on $K_5 \square K_2$: $\varphi_{(3^\infty)}(K_5 \square K_2) = 0$.
-/
theorem seqBChromaticNumber_k5BoxK2_constThree_eq_zero :
    seqBChromaticNumber (completeGraph (Fin 5) □ completeGraph (Fin 2)) (constSeq 3) = 0 := by
  rw [seqBChromaticNumber_def, show
      seqSpectrum (completeGraph (Fin 5) □ completeGraph (Fin 2)) (constSeq 3) = ∅ by
    ext k; rw [mem_seqSpectrum_iff]
    exact ⟨fun hk ↦ not_realizesInfSeq_k5BoxK2_constThree (realizesInfSeq_iff.mpr ⟨k, hk⟩),
      False.elim⟩]; simp

/-- Explicit refutation: $\varphi_{(3^\infty)}(K_5 \square K_2) \ne 2$. -/
theorem seqBChromaticNumber_k5BoxK2_constThree_ne_two :
    seqBChromaticNumber (completeGraph (Fin 5) □ completeGraph (Fin 2)) (constSeq 3) ≠ 2 := by
  rw [seqBChromaticNumber_k5BoxK2_constThree_eq_zero]; decide

end Examples

/-! ### 5. Section 3 Realizability (`l:satIter`, `t:finSeqSat`) and Connected Repair -/

section Realizability

private def optionAdjGraph {V : Type*} (G : SimpleGraph V) (P : V → Prop) :
    SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some u, some v => G.Adj u v | none, some v => P v
    | some u, none => P u | none, none => False
  symm := ⟨by rintro (_ | u) (_ | v) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (_ | u) h <;> first | exact h | exact G.irrefl h⟩

private lemma option_ncard_insert_some {V : Type*} [Finite V] (A : Set V) (B : Set (Option V))
    (hnone : none ∈ B) (hsome : ∀ v ∈ A, some v ∈ B) : A.ncard + 1 ≤ B.ncard := by
  have hsub : insert none (some '' A) ⊆ B := by
    rintro (rfl | v) hv
    · exact hnone
    · rcases Set.mem_insert_iff.mp hv with h | ⟨w, hw, heq⟩
      · cases h
      · exact (Option.some.inj heq) ▸ hsome w hw
  have hnin : none ∉ some '' A := by rintro ⟨v, _, h⟩; cases h
  rw [← Set.ncard_image_of_injective A (Option.some_injective V), ← Set.ncard_insert_of_notMem hnin]
  exact Set.ncard_le_ncard hsub

private lemma option_ncard_some {V : Type*} [Finite V] (A : Set V) (B : Set (Option V))
    (hsome : ∀ v ∈ A, some v ∈ B) : A.ncard ≤ B.ncard := by
  rw [← Set.ncard_image_of_injective A (Option.some_injective V)]
  exact Set.ncard_le_ncard (by rintro _ ⟨v, hv, rfl⟩; exact hsome v hv)

private lemma cdv_exists_of_realizes {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {c : G.Coloring (Fin k)} {s : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (hc : ColoringRealizes G c s)
    (i : Fin k) : ∃ v : V, c v = i ∧ IsCDV G c v := by
  have hpos := Nat.lt_of_lt_of_le (hs i) ((coloringRealizes_iff.mp hc) i)
  rw [cdvCount_def] at hpos; exact Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)

private lemma optionAdjGraph_connected {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    {v₀ : V} (hv₀ : P v₀) (hconn : G.Connected) : (optionAdjGraph G P).Connected := by
  have hr : ∀ x : Option V, (optionAdjGraph G P).Reachable none x
    | none => Reachable.rfl
    | some v => (Adj.reachable (show (optionAdjGraph G P).Adj none (some v₀) from hv₀)).trans
        ((hconn v₀ v).map ⟨some, fun h ↦ h⟩)
  exact ⟨fun x y ↦ (hr x).symm.trans (hr y)⟩

/-- Appending `1` to a realizable sequence preserves realizability and connectedness. -/
theorem satIter_append_one {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} (hk : 0 < k)
    {s : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (hreal : RealizesFinSeq G s) :
    ∃ G' : SimpleGraph (Option V),
      RealizesFinSeq G' (finSeqAppendOne s) ∧ (G.Connected → G'.Connected) := by
  obtain ⟨c, hc⟩ := realizesFinSeq_iff.mp hreal; have hsurj := hc.surjective hs
  let G' := optionAdjGraph G (IsCDV G c)
  let c' : G'.Coloring (Fin (k + 1)) :=
    Coloring.mk (fun x ↦ match x with | some u => (c u).castSucc | none => Fin.last k) (by
      rintro (_ | u) (_ | v) hadj
      · exact hadj.elim
      · exact (Fin.castSucc_lt_last (c v)).ne'
      · exact (Fin.castSucc_lt_last (c u)).ne
      · exact fun h ↦ c.valid hadj (Fin.castSucc_injective k h))
  have hc'_some (u : V) : c' (some u) = (c u).castSucc := rfl
  have hc'_none : c' none = Fin.last k := rfl
  have hcdv_none : IsCDV G' c' none := by
    rw [isCDV_iff]; intro a _; refine Fin.lastCases (Or.inl rfl) (fun i ↦ ?_) a
    obtain ⟨v, hv, hcdv⟩ := cdv_exists_of_realizes hs hc i
    exact Or.inr ⟨some v, hcdv, by rw [hc'_some, hv]⟩
  have hcdv_some : ∀ v : V, IsCDV G c v → IsCDV G' c' (some v) := fun v hv ↦ by
    rw [isCDV_iff]; intro a _; refine Fin.lastCases (Or.inr ⟨none, hv, hc'_none⟩) (fun i ↦ ?_) a
    rcases (isCDV_iff_of_surjective hsurj).mp hv i with heq | ⟨w, hadj, hw⟩
    · exact Or.inl (by rw [hc'_some, heq])
    · exact Or.inr ⟨some w, hadj, by rw [hc'_some, hw]⟩
  have hreal' : RealizesFinSeq G' (finSeqAppendOne s) := by
    refine realizesFinSeq_iff.mpr ⟨c', coloringRealizes_iff.mpr (Fin.lastCases ?_ fun i ↦ ?_)⟩
    · rw [finSeqAppendOne_last, cdvCount_def]
      exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨none, hc'_none, hcdv_none⟩)
    · rw [finSeqAppendOne_castSucc, cdvCount_def]
      have hsi := (coloringRealizes_iff.mp hc) i; rw [cdvCount_def] at hsi
      exact hsi.trans (option_ncard_some _ _ fun v hv ↦ ⟨by rw [hc'_some, hv.1], hcdv_some v hv.2⟩)
  obtain ⟨v₀, _, hcdv₀⟩ := cdv_exists_of_realizes hs hc ⟨0, hk⟩
  exact ⟨G', hreal', optionAdjGraph_connected hcdv₀⟩

/-- Incrementing the last entry of a realizable sequence preserves realizability, and preserves
connectedness whenever `1 < k`. -/
theorem satIter_succ_last {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} (hk : 0 < k)
    {s : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (hreal : RealizesFinSeq G s) :
    ∃ G'' : SimpleGraph (Option V),
      RealizesFinSeq G'' (finSeqIncLast s) ∧ (1 < k → G.Connected → G''.Connected) := by
  obtain ⟨c, hc⟩ := realizesFinSeq_iff.mp hreal; have hsurj := hc.surjective hs
  let lastC : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  let G'' := optionAdjGraph G (fun v ↦ IsCDV G c v ∧ c v ≠ lastC)
  let c'' : G''.Coloring (Fin k) :=
    Coloring.mk (fun x ↦ match x with | some u => c u | none => lastC) (by
      rintro (_ | u) (_ | v) hadj
      · exact hadj.elim
      · exact hadj.2.symm
      · exact hadj.2
      · exact c.valid hadj)
  have hc''_some (u : V) : c'' (some u) = c u := rfl
  have hc''_none : c'' none = lastC := rfl
  have hcdv_none : IsCDV G'' c'' none := by
    rw [isCDV_iff]; intro i _; by_cases hi : i = lastC
    · exact Or.inl hi
    · obtain ⟨v, hv, hcdv⟩ := cdv_exists_of_realizes hs hc i
      exact Or.inr ⟨some v, ⟨hcdv, hv ▸ hi⟩, by rw [hc''_some, hv]⟩
  have hcdv_some : ∀ v : V, IsCDV G c v → IsCDV G'' c'' (some v) := fun v hv ↦ by
    rw [isCDV_iff]; intro i _
    rcases (isCDV_iff_of_surjective hsurj).mp hv i with heq | ⟨w, hadj, hw⟩
    · exact Or.inl heq
    · exact Or.inr ⟨some w, hadj, hw⟩
  have hreal'' : RealizesFinSeq G'' (finSeqIncLast s) := by
    refine realizesFinSeq_iff.mpr ⟨c'', coloringRealizes_iff.mpr fun i ↦ ?_⟩
    have hsi := (coloringRealizes_iff.mp hc) i; rw [cdvCount_def] at hsi
    rw [finSeqIncLast_def, cdvCount_def]
    by_cases hi : i.1 + 1 = k
    · have hi_eq : i = lastC := Fin.ext (by simp [lastC]; omega)
      simp only [hi, ↓reduceIte]
      have hle := option_ncard_insert_some {v : V | c v = i ∧ IsCDV G c v}
        {x : Option V | c'' x = i ∧ IsCDV G'' c'' x} ⟨hi_eq ▸ hc''_none, hcdv_none⟩
        (fun v hv ↦ ⟨by rw [hc''_some, hv.1], hcdv_some v hv.2⟩)
      omega
    · simp only [hi, ↓reduceIte]
      exact hsi.trans
        (option_ncard_some _ _ fun v hv ↦ ⟨by rw [hc''_some, hv.1], hcdv_some v hv.2⟩)
  refine ⟨G'', hreal'', fun hk1 ↦ ?_⟩
  have hi₀_ne : (⟨0, hk⟩ : Fin k) ≠ lastC := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [lastC] at hv; omega
  obtain ⟨v₀, hv₀, hcdv₀⟩ := cdv_exists_of_realizes hs hc ⟨0, hk⟩
  exact optionAdjGraph_connected ⟨hcdv₀, hv₀ ▸ hi₀_ne⟩

private lemma satIter_add_last {k : ℕ} (hk : 0 < k) (r : ℕ) :
    ∀ {V : Type} [Finite V] {G : SimpleGraph V} (t : Fin k → ℕ),
      (∀ i, 1 ≤ t i) → RealizesFinSeq G t →
      ∃ (V' : Type) (_ : Finite V') (G' : SimpleGraph V'),
        RealizesFinSeq G' (fun i : Fin k ↦ if i.1 + 1 = k then t i + r else t i) ∧
          (1 < k → G.Connected → G'.Connected) := by
  induction r with
  | zero => intro V _ G t _ hreal; exact ⟨V, inferInstance, G, by simpa using hreal, fun _ h ↦ h⟩
  | succ r ih =>
    intro V _ G t htpos hreal
    obtain ⟨V₁, _, G₁, hreal₁, hconn₁⟩ := ih t htpos hreal
    let tr : Fin k → ℕ := fun i ↦ if i.1 + 1 = k then t i + r else t i
    have htr_pos : ∀ i : Fin k, 1 ≤ tr i := fun i ↦ by
      dsimp [tr]; split_ifs <;> have := htpos i <;> omega
    obtain ⟨G₂, hreal₂, hconn₂⟩ := satIter_succ_last hk htr_pos hreal₁
    rw [show finSeqIncLast tr = fun i : Fin k ↦ if i.1 + 1 = k then t i + (r + 1) else t i by
      ext i; rw [finSeqIncLast_def]; dsimp [tr]; split_ifs <;> omega] at hreal₂
    exact ⟨Option V₁, inferInstance, G₂, hreal₂, fun hk1 hc ↦ hconn₂ hk1 (hconn₁ hk1 hc)⟩

private lemma connected_completeBipartiteGraph_fin (a : ℕ) :
    (completeBipartiteGraph (Fin a) (Fin 1)).Connected := by
  have hr : ∀ x : Fin a ⊕ Fin 1, (completeBipartiteGraph (Fin a) (Fin 1)).Reachable (Sum.inr 0) x
    | Sum.inl _ => Adj.reachable (by simp)
    | Sum.inr j => by rw [Subsingleton.elim j 0]
  exact ⟨fun x y ↦ (hr x).symm.trans (hr y)⟩

private lemma realizesFinSeq_completeBipartiteGraph_fin {a : ℕ} (ha : 1 ≤ a) :
    RealizesFinSeq (completeBipartiteGraph (Fin a) (Fin 1)) (finSeq2 a 1) := by
  let G := completeBipartiteGraph (Fin a) (Fin 1)
  let c : G.Coloring (Fin 2) :=
    Coloring.mk (fun x ↦ match x with | Sum.inl _ => 0 | Sum.inr _ => 1) (by
      rintro (i | j) (i' | j') hadj <;> simp [G] at hadj <;> first | exact Fin.zero_ne_one |
        exact Fin.zero_ne_one.symm)
  have hcdv_inl (i : Fin a) : IsCDV G c (Sum.inl i) := by
    rw [isCDV_iff]; intro b _; fin_cases b
    · exact Or.inl rfl
    · exact Or.inr ⟨Sum.inr 0, by simp [G], rfl⟩
  have hcdv_inr : IsCDV G c (Sum.inr 0) := by
    rw [isCDV_iff]; intro b _; fin_cases b
    · exact Or.inr ⟨Sum.inl ⟨0, ha⟩, by simp [G], rfl⟩
    · exact Or.inl rfl
  refine realizesFinSeq_iff.mpr ⟨c, coloringRealizes_iff.mpr fun i ↦ ?_⟩
  fin_cases i <;> dsimp
  · rw [finSeq2_zero, cdvCount_def]
    have hncard : a = (Sum.inl '' (Set.univ : Set (Fin a)) : Set (Fin a ⊕ Fin 1)).ncard := by
      rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ]; simp
    exact hncard.trans_le (Set.ncard_le_ncard (by rintro _ ⟨j, _, rfl⟩; exact ⟨rfl, hcdv_inl j⟩))
  · rw [finSeq2_one, cdvCount_def]
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨Sum.inr 0, rfl, hcdv_inr⟩)

private lemma exists_connected_graph_realizesFinSeq_ge_two :
    ∀ {m : ℕ} {s : Fin (m + 2) → ℕ}, (∀ i, 1 ≤ s i) →
      ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.Connected ∧ RealizesFinSeq G s
  | 0, s, hs => by
    let t := finSeq2 (s 0) 1
    have htpos : ∀ i, 1 ≤ t i := fun i ↦ by fin_cases i <;> simp [t, hs 0]
    obtain ⟨V, _, G, hreal, hconn⟩ := satIter_add_last (by decide : 0 < 2) (s 1 - 1) t htpos
      (realizesFinSeq_completeBipartiteGraph_fin (hs 0))
    have heq : (fun i : Fin 2 ↦ if i.1 + 1 = 2 then t i + (s 1 - 1) else t i) = s := by
      ext i; fin_cases i
      · simp [t, finSeq2_zero]
      · dsimp [t]; simp [finSeq2_one]; have := hs 1; omega
    exact ⟨V, inferInstance, G, hconn (by decide) (connected_completeBipartiteGraph_fin (s 0)),
      heq ▸ hreal⟩
  | m' + 1, s, hs => by
    let sInit : Fin (m' + 2) → ℕ := Fin.init s
    have hsInit : ∀ i, 1 ≤ sInit i := fun i ↦ hs i.castSucc
    obtain ⟨V₀, _, G₀, hconn₀, hreal₀⟩ := exists_connected_graph_realizesFinSeq_ge_two hsInit
    obtain ⟨G₁, hreal₁, hconn₁⟩ := satIter_append_one (Nat.succ_pos (m' + 1)) hsInit hreal₀
    let t := finSeqAppendOne sInit
    have htpos : ∀ i, 1 ≤ t i := fun i ↦
      Fin.lastCases (by simp [t]) (fun j ↦ by simp [t, hsInit j]) i
    obtain ⟨V₂, _, G₂, hreal₂, hconn₂⟩ :=
      satIter_add_last (Nat.succ_pos (m' + 2)) (s (Fin.last (m' + 2)) - 1) t htpos hreal₁
    have heq : (fun i : Fin (m' + 3) ↦
        if i.1 + 1 = m' + 3 then t i + (s (Fin.last (m' + 2)) - 1) else t i) = s := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.val_last, ↓reduceIte, t, finSeqAppendOne_last]
        have := hs (Fin.last (m' + 2)); omega
      · have hj : j.castSucc.1 + 1 ≠ m' + 3 := by simp only [Fin.val_castSucc]; omega
        simp only [hj, ↓reduceIte, t, finSeqAppendOne_castSucc, sInit, Fin.init_def]
    exact ⟨V₂, inferInstance, G₂, hconn₂ (by omega) (hconn₁ hconn₀), heq ▸ hreal₂⟩

/-- Every valid finite sequence is realized by some finite simple graph. -/
theorem exists_graph_realizesFinSeq {k : ℕ} {s : Fin k → ℕ} (hs : IsValidFinSeq s) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), RealizesFinSeq G s := by
  have hk := (isValidFinSeq_iff.mp hs).1; have hpos := (isValidFinSeq_iff.mp hs).2.2
  cases k with
  | zero => omega
  | succ k' => cases k' with
    | zero =>
      have h0 := hpos 0
      obtain ⟨V, _, G, hreal, _⟩ := satIter_add_last (by decide : 0 < 1) (s 0 - 1)
        (constFinSeq 1 1) (fun _ ↦ by simp) (realizesFinSeq_completeGraph_constFinSeq 1)
      have heq : (fun i : Fin 1 ↦ if i.1 + 1 = 1 then constFinSeq 1 1 i + (s 0 - 1)
          else constFinSeq 1 1 i) = s := by
        ext i; fin_cases i; dsimp; simp only [constFinSeq_apply]; omega
      exact ⟨V, inferInstance, G, heq ▸ hreal⟩
    | succ m =>
      obtain ⟨V, _, G, _, hreal⟩ := exists_connected_graph_realizesFinSeq_ge_two hpos
      exact ⟨V, inferInstance, G, hreal⟩

/-- Every valid infinite sequence is realized by some finite simple graph. -/
theorem exists_graph_realizesInfSeq {s : ℕ → ℕ} (hs : IsValidInfSeq s) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), RealizesInfSeq G s := by
  obtain ⟨V, _, G, hreal⟩ := exists_graph_realizesFinSeq (isValidFinSeq_prefixSeq hs zero_lt_one)
  exact ⟨V, inferInstance, G, realizesInfSeq_iff.mpr ⟨1, zero_lt_one, hreal⟩⟩

/-- No finite connected graph realizes a 1-term sequence `(s_1)` with `s_1 ≥ 2`. -/
theorem not_realizesFinSeq_one_ge_two_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {s : Fin 1 → ℕ} (hs : 2 ≤ s 0) : ¬ RealizesFinSeq G s := by
  intro hreal; obtain ⟨c, hc⟩ := realizesFinSeq_iff.mp hreal
  have hsub : Subsingleton V :=
    (SimpleGraph.connected_bot_iff.mp ((SimpleGraph.colorable_one_iff.mp ⟨c⟩) ▸ hconn)).1
  have hcdv : s 0 ≤ cdvCount G c 0 := (coloringRealizes_iff.mp hc) 0
  rw [cdvCount_def] at hcdv
  have hle : ({v : V | c v = 0 ∧ IsCDV G c v}).ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).mpr fun x _ y _ ↦ hsub.elim x y
  omega

/-- Sharp connected realizability repair: a valid finite sequence `s : Fin k → ℕ` is realized by
a finite connected simple graph whenever `k = 1 → s 0 = 1`. -/
theorem exists_connected_graph_realizesFinSeq_repair {k : ℕ} {s : Fin k → ℕ}
    (hs : IsValidFinSeq s) (hk1 : k = 1 → s ⟨0, (isValidFinSeq_iff.mp hs).1⟩ = 1) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.Connected ∧ RealizesFinSeq G s := by
  have hkpos := (isValidFinSeq_iff.mp hs).1
  cases k with
  | zero => omega
  | succ k' => cases k' with
    | zero =>
      have hseq : s = constFinSeq 1 1 := by ext i; fin_cases i; simpa using hk1 rfl
      rw [hseq]
      exact ⟨Fin 1, inferInstance, completeGraph (Fin 1), SimpleGraph.connected_top,
        realizesFinSeq_completeGraph_constFinSeq 1⟩
    | succ m => exact exists_connected_graph_realizesFinSeq_ge_two (isValidFinSeq_iff.mp hs).2.2

/-- Every valid infinite sequence is realized by a finite connected simple graph. -/
theorem exists_connected_graph_realizesInfSeq {s : ℕ → ℕ} (hs : IsValidInfSeq s) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.Connected ∧ RealizesInfSeq G s := by
  have h2 : IsValidFinSeq (prefixSeq s 2) := isValidFinSeq_prefixSeq hs (by decide)
  obtain ⟨V, _, G, hconn, hreal⟩ :=
    exists_connected_graph_realizesFinSeq_repair h2 (fun h ↦ by omega)
  exact ⟨V, inferInstance, G, hconn, realizesInfSeq_iff.mpr ⟨2, by decide, hreal⟩⟩

end Realizability

end Papers.arxiv_2609_08484
