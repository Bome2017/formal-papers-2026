module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Achintya Raya Polavarapu, "Proof of Thomassen's Conjecture on Highly connected subgraphs with
large chromatic number", arXiv:2605.02543 (v1), https://arxiv.org/abs/2605.02543v1. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2605_02543/README.md. -/

public import Papers.arxiv_2605_02543.Template

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Connectivity and Size of Minimal Inextensible Subgraphs

This module proves Nguyen's connectivity and vertex-count theorem for minimal `(C, k)`-inextensible
graphs under the standing color-count hypothesis `3 * k - 1 ≤ Fintype.card C`, together with the
`K₃` counterexample showing that the hypothesis cannot be omitted.

## Main declarations

- `Papers.arxiv_2605_02543.IsMinInextensible.isVertexConnected_and_card_gt`: every minimal
  `(C, k)`-inextensible graph with `k ≥ 1` and `|C| ≥ 3k - 1` is `(k + 1)`-vertex-connected and
  satisfies `|V(H)| > |C| - k + 1`.
- `Papers.arxiv_2605_02543.IsMinInextensible.isVertexConnected`: connectivity conclusion alone.
- `Papers.arxiv_2605_02543.IsMinInextensible.card_gt`: vertex-count conclusion alone.
- `Papers.arxiv_2605_02543.not_nguyen_connectivity_without_color_bound`: sharp `K₃` counterexample
  at `k = 2`, `|C| = 4` showing that `3 * k - 1 ≤ |C|` is required.

## Source correspondence

- `main.tex`:
  - Section 2, Theorem `\ref{thm:nguyen-connectivity}`:
    `IsMinInextensible.isVertexConnected_and_card_gt`, `IsMinInextensible.isVertexConnected`,
    `IsMinInextensible.card_gt`, plus `not_nguyen_connectivity_without_color_bound`.

## Formalization Notes

Theorem `\ref{thm:nguyen-connectivity}` in Section 2 omits the standing lower bound `|C| ≥ 3k - 1`
(documented in `not_nguyen_connectivity_without_color_bound` on `K₃` with `k = 2` and `|C| = 4`).
-/

@[expose] public section

namespace Papers.arxiv_2605_02543

section Connectivity

variable {V : Type*} {H : SimpleGraph V} {C : Type*}

private lemma exists_notMem_of_isGood [Fintype V] {T : Template H C} {k : ℕ}
    (hT : T.IsGood k) : ∃ v : V, v ∉ T.S := by
  by_contra hnone
  push Not at hnone
  apply hT.2.2
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ T.c ⟨v, hnone v⟩)
    (fun {u v} hadj ↦ T.c.valid hadj), ?_, ?_⟩
  · intro v _; rfl
  · intro v hv; exact absurd (hnone v) hv

private lemma degree_ge_of_isMinInextensible [Fintype V] [Fintype C]
    [DecidableRel H.Adj] {k : ℕ} (hMin : IsMinInextensible H C k) {T : Template H C}
    (hT : T.IsGood k) {v : V} (hv : v ∉ T.S) :
    Fintype.card C - (k - 1) ≤ (Finset.univ.filter (H.Adj v)).card := by
  classical
  by_contra hlt
  let U : Finset V := Finset.univ \ {v}
  have hvU : v ∉ U := by simp [U]
  have hS_sub : T.S ⊆ U := fun u hu ↦ by
    simp only [U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    rintro rfl
    exact hv hu
  let S' : Finset (U : Set V) := Finset.univ.filter (fun u : (U : Set V) ↦ u.1 ∈ T.S)
  let T' : Template (H.induce (U : Set V)) C :=
    { S := S'
      c := T.c.comp ⟨fun x ↦ ⟨x.1.1, by
          have hx := Finset.mem_coe.mp x.2
          exact Finset.mem_coe.mpr (Finset.mem_filter.mp hx).2⟩, fun hadj ↦ hadj⟩
      F := fun u ↦ T.F u.1 }
  have hScard : S'.card = T.S.card := by
    refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x _ y _ hxy; exact Subtype.ext hxy
    · intro u hu; exact ⟨⟨u, hS_sub hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
  have hwle : T'.forbiddenWeight Finset.univ ≤ T.forbiddenWeight Finset.univ := by
    rw [Template.forbiddenWeight_def, Template.forbiddenWeight_def]
    have hsub : (Finset.univ \ S').image Subtype.val ⊆ Finset.univ \ T.S := by
      rintro u hu
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S', Finset.mem_filter] at hx ⊢
      exact hx
    calc
      ∑ x ∈ Finset.univ \ S', (T.F x.1).card
          = ∑ u ∈ (Finset.univ \ S').image Subtype.val, (T.F u).card := by
            rw [Finset.sum_image]
            intro x _ y _ hxy; exact Subtype.ext hxy
      _ ≤ ∑ u ∈ Finset.univ \ T.S, (T.F u).card := Finset.sum_le_sum_of_subset hsub
  have hcost' : T'.cost k < 2 * k ^ 2 := by
    rw [Template.cost_def, hScard]
    exact lt_of_le_of_lt (Nat.add_le_add_left hwle _) hT.1
  have hF' : ∀ u : (U : Set V), u ∉ S' → (T'.F u).card ≤ k := fun u hu ↦ by
    have huT : u.1 ∉ T.S := fun hmem ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    exact (hT.2.1 u.1 huT).trans (Nat.sub_le k 1)
  have hnot_wit : ¬ T'.IsWitness k := fun hwit ↦ hMin.2 U ⟨v, hvU⟩ ⟨T', hwit⟩
  have hcol : ∃ φ' : (H.induce (U : Set V)).Coloring C, T'.Respects φ' := by
    by_contra hno
    exact hnot_wit ⟨hcost', hF', hno⟩
  obtain ⟨φ', hφ'S, hφ'F⟩ := hcol
  let Nv : Finset V := Finset.univ.filter (H.Adj v)
  have hNv_lt : Nv.card < Fintype.card C - (k - 1) := by
    dsimp only [Nv]
    omega
  have hN_sub : Nv ⊆ U := fun u hu ↦ by
    simp only [U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    rintro rfl
    exact (Finset.mem_filter.mp hu).2.ne rfl
  let used : Finset C := Nv.attach.image (fun u ↦ φ' ⟨u.1, hN_sub u.2⟩) ∪ T.F v
  have hused_lt : used.card < Fintype.card C := by
    have h1 : used.card ≤
        (Nv.attach.image (fun u ↦ φ' ⟨u.1, hN_sub u.2⟩)).card + (T.F v).card :=
      Finset.card_union_le _ _
    have h2 : (Nv.attach.image (fun u ↦ φ' ⟨u.1, hN_sub u.2⟩)).card ≤ Nv.card := by
      calc
        _ ≤ Nv.attach.card := Finset.card_image_le
        _ = Nv.card := Finset.card_attach
    have h3 := hT.2.1 v hv
    omega
  have hex : ∃ α : C, α ∉ used := by
    by_contra hnone
    push Not at hnone
    have huniv : used = Finset.univ := Finset.eq_univ_of_forall hnone
    rw [huniv, Finset.card_univ] at hused_lt
    exact lt_irrefl _ hused_lt
  obtain ⟨α, hα⟩ := hex
  have hu_mem : ∀ {u : V}, u ≠ v → u ∈ (U : Set V) := fun huv ↦
    Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mp.mt huv⟩)
  let φ : H.Coloring C := SimpleGraph.Coloring.mk
    (fun u ↦ if hu : u = v then α else φ' ⟨u, hu_mem hu⟩)
    (fun {x y} hadj ↦ by
      by_cases hx : x = v <;> by_cases hy : y = v
      · exact absurd (hx.trans hy.symm) hadj.ne
      · simp only [hx, ↓reduceDIte, hy]
        intro heq
        apply hα
        apply Finset.mem_union_left
        have hyN : y ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx ▸ hadj⟩
        exact Finset.mem_image.mpr ⟨⟨y, hyN⟩, Finset.mem_attach _ _, heq.symm⟩
      · simp only [hx, ↓reduceDIte, hy]
        intro heq
        apply hα
        apply Finset.mem_union_left
        have hxN : x ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy ▸ hadj.symm⟩
        exact Finset.mem_image.mpr ⟨⟨x, hxN⟩, Finset.mem_attach _ _, heq⟩
      · simp only [hx, ↓reduceDIte, hy]
        exact φ'.valid (by exact hadj))
  apply hT.2.2
  refine ⟨φ, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have huv : u ≠ v := fun heq ↦ hv (heq ▸ hu)
    change (if h : u = v then α else φ' ⟨u, hu_mem h⟩) = T.c ⟨u, hu⟩
    split_ifs with h
    · exact absurd h huv
    · have huS' : (⟨u, hu_mem h⟩ : (U : Set V)) ∈ S' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      exact hφ'S ⟨u, hu_mem h⟩ huS'
  · by_cases huv : u = v
    · subst huv
      change (if h : u = u then α else φ' ⟨u, hu_mem h⟩) ∉ T.F u
      simp only [↓reduceDIte]
      exact fun hmem ↦ hα (Finset.mem_union_right _ hmem)
    · change (if h : u = v then α else φ' ⟨u, hu_mem h⟩) ∉ T.F u
      simp only [huv, ↓reduceDIte]
      have huS' : (⟨u, hu_mem huv⟩ : (U : Set V)) ∉ S' := fun hmem ↦
        hu (Finset.mem_filter.mp hmem).2
      exact hφ'F ⟨u, hu_mem huv⟩ huS'

private lemma outside_neighbors_ge_of_mem [Fintype V] [DecidableEq V]
    [DecidableRel H.Adj] {k : ℕ} (hk : 1 ≤ k) (hMin : IsMinInextensible H C k)
    {T : Template H C} (hT : T.IsGood k) {v : V} (hv : v ∈ T.S) :
    k + 1 ≤ ((Finset.univ.filter (H.Adj v)) \ T.S).card := by
  classical
  by_contra hlt
  let Nout : Finset V := Finset.univ.filter (H.Adj v) \ T.S
  have hle_k : Nout.card ≤ k := by
    dsimp only [Nout]
    omega
  let U : Finset V := Finset.univ \ {v}
  have hvU : v ∉ U := by simp [U]
  let S' : Finset (U : Set V) := Finset.univ.filter (fun u : (U : Set V) ↦ u.1 ∈ T.S)
  let T' : Template (H.induce (U : Set V)) C :=
    { S := S'
      c := T.c.comp ⟨fun x ↦ ⟨x.1.1, by
          have hx := Finset.mem_coe.mp x.2
          exact Finset.mem_coe.mpr (Finset.mem_filter.mp hx).2⟩, fun hadj ↦ hadj⟩
      F := fun u ↦ if H.Adj u.1 v then insert (T.c ⟨v, hv⟩) (T.F u.1) else T.F u.1 }
  have hScard : S'.card + 1 = T.S.card := by
    have hbij : S'.card = (T.S.erase v).card := by
      refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
      · intro x hx
        have hne : x.1 ≠ v := by
          have hxU := Finset.mem_sdiff.mp (Finset.mem_coe.mp x.2)
          simpa [U] using hxU.2
        exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hx).2⟩
      · intro x _ y _ hxy; exact Subtype.ext hxy
      · intro u hu
        rcases Finset.mem_erase.mp hu with ⟨hne, huS⟩
        have huU : u ∈ (U : Set V) :=
          Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using hne⟩)
        exact ⟨⟨u, huU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩, rfl⟩
    rw [hbij, Finset.card_erase_add_one hv]
  have hwle : T'.forbiddenWeight Finset.univ ≤ T.forbiddenWeight Finset.univ + k := by
    rw [Template.forbiddenWeight_def, Template.forbiddenWeight_def]
    have hpt : ∀ x ∈ Finset.univ \ S', (T'.F x).card ≤
        (T.F x.1).card + if x.1 ∈ Nout then 1 else 0 := by
      intro x hx
      have hx_not : x.1 ∉ T.S := fun hmem ↦
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
      dsimp only [T']
      split_ifs with hadj hmem
      · exact (Finset.card_insert_le _ _).trans (by omega)
      · exfalso
        exact hmem (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩,
          hx_not⟩)
      · omega
      · omega
    have hsum1 : ∑ x ∈ Finset.univ \ S', (T.F x.1).card ≤
        ∑ u ∈ Finset.univ \ T.S, (T.F u).card := by
      have hsub : (Finset.univ \ S').image Subtype.val ⊆ Finset.univ \ T.S := by
        rintro u hu
        rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S', Finset.mem_filter] at hx ⊢
        exact hx
      calc
        ∑ x ∈ Finset.univ \ S', (T.F x.1).card
            = ∑ u ∈ (Finset.univ \ S').image Subtype.val, (T.F u).card := by
              rw [Finset.sum_image]
              intro x _ y _ hxy; exact Subtype.ext hxy
        _ ≤ ∑ u ∈ Finset.univ \ T.S, (T.F u).card := Finset.sum_le_sum_of_subset hsub
    have hsum2 : ∑ x ∈ Finset.univ \ S', (if x.1 ∈ Nout then 1 else 0) ≤ k := by
      let A := (Finset.univ \ S').filter (fun x : (U : Set V) ↦ x.1 ∈ Nout)
      have hsubA : A.image Subtype.val ⊆ Nout := by
        rintro u hu
        rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
        exact (Finset.mem_filter.mp hx).2
      calc
        ∑ x ∈ Finset.univ \ S', (if x.1 ∈ Nout then 1 else 0)
            = A.card := by
              rw [Finset.sum_boole]
              simp [A]
        _ = (A.image Subtype.val).card :=
          (Finset.card_image_of_injective A Subtype.coe_injective).symm
        _ ≤ Nout.card := Finset.card_le_card hsubA
        _ ≤ k := hle_k
    calc
      ∑ x ∈ Finset.univ \ S', (T'.F x).card
          ≤ ∑ x ∈ Finset.univ \ S', ((T.F x.1).card + if x.1 ∈ Nout then 1 else 0) :=
            Finset.sum_le_sum hpt
      _ = (∑ x ∈ Finset.univ \ S', (T.F x.1).card) +
            ∑ x ∈ Finset.univ \ S', (if x.1 ∈ Nout then 1 else 0) :=
          Finset.sum_add_distrib
      _ ≤ (∑ u ∈ Finset.univ \ T.S, (T.F u).card) + k := Nat.add_le_add hsum1 hsum2
  have hcost' : T'.cost k < 2 * k ^ 2 := by
    have hmul : k * T.S.card = k * S'.card + k := by
      rw [← hScard, Nat.mul_add, Nat.mul_one]
    have hle : T'.cost k ≤ T.cost k := by
      calc
        T'.cost k = k * S'.card + T'.forbiddenWeight Finset.univ := rfl
        _ ≤ k * S'.card + (T.forbiddenWeight Finset.univ + k) := Nat.add_le_add_left hwle _
        _ = k * T.S.card + T.forbiddenWeight Finset.univ := by omega
        _ = T.cost k := rfl
    exact lt_of_le_of_lt hle hT.1
  have hF' : ∀ u : (U : Set V), u ∉ S' → (T'.F u).card ≤ k := fun u hu ↦ by
    have huT : u.1 ∉ T.S := fun hmem ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    have hle := hT.2.1 u.1 huT
    dsimp only [T']
    split_ifs
    · exact (Finset.card_insert_le _ _).trans (by omega)
    · omega
  have hnot_wit : ¬ T'.IsWitness k := fun hwit ↦ hMin.2 U ⟨v, hvU⟩ ⟨T', hwit⟩
  have hcol : ∃ φ' : (H.induce (U : Set V)).Coloring C, T'.Respects φ' := by
    by_contra hno
    exact hnot_wit ⟨hcost', hF', hno⟩
  obtain ⟨φ', hφ'S, hφ'F⟩ := hcol
  have hu_mem : ∀ {u : V}, u ≠ v → u ∈ (U : Set V) := fun huv ↦
    Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mp.mt huv⟩)
  let φ : H.Coloring C := SimpleGraph.Coloring.mk
    (fun u ↦ if hu : u = v then T.c ⟨v, hv⟩ else φ' ⟨u, hu_mem hu⟩)
    (fun {x y} hadj ↦ by
      by_cases hx : x = v <;> by_cases hy : y = v
      · exact absurd (hx.trans hy.symm) hadj.ne
      · simp only [hx, ↓reduceDIte, hy]
        intro heq
        by_cases hyS : y ∈ T.S
        · have hyS' : (⟨y, hu_mem hy⟩ : (U : Set V)) ∈ S' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS⟩
          have h1 := hφ'S ⟨y, hu_mem hy⟩ hyS'
          change φ' ⟨y, hu_mem hy⟩ = T.c ⟨y, hyS⟩ at h1
          rw [← heq] at h1
          exact T.c.valid (v := ⟨v, hv⟩) (w := ⟨y, hyS⟩) (hx ▸ hadj) h1
        · have hyS' : (⟨y, hu_mem hy⟩ : (U : Set V)) ∉ S' := fun hmem ↦
            hyS (Finset.mem_filter.mp hmem).2
          have h1 := hφ'F ⟨y, hu_mem hy⟩ hyS'
          apply h1
          rw [← heq]
          dsimp only [T']
          simp only [hx ▸ hadj.symm, ↓reduceIte]
          exact Finset.mem_insert_self _ _
      · simp only [hx, ↓reduceDIte, hy]
        intro heq
        by_cases hxS : x ∈ T.S
        · have hxS' : (⟨x, hu_mem hx⟩ : (U : Set V)) ∈ S' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩
          have h1 := hφ'S ⟨x, hu_mem hx⟩ hxS'
          change φ' ⟨x, hu_mem hx⟩ = T.c ⟨x, hxS⟩ at h1
          rw [heq] at h1
          exact T.c.valid (v := ⟨x, hxS⟩) (w := ⟨v, hv⟩) (hy ▸ hadj) h1.symm
        · have hxS' : (⟨x, hu_mem hx⟩ : (U : Set V)) ∉ S' := fun hmem ↦
            hxS (Finset.mem_filter.mp hmem).2
          have h1 := hφ'F ⟨x, hu_mem hx⟩ hxS'
          apply h1
          rw [heq]
          dsimp only [T']
          simp only [hy ▸ hadj, ↓reduceIte]
          exact Finset.mem_insert_self _ _
      · simp only [hx, ↓reduceDIte, hy]
        exact φ'.valid (by exact hadj))
  apply hT.2.2
  refine ⟨φ, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · by_cases huv : u = v
    · subst huv
      change (if h : u = u then T.c ⟨u, hv⟩ else φ' ⟨u, hu_mem h⟩) = T.c ⟨u, hu⟩
      simp only [↓reduceDIte]
    · change (if h : u = v then T.c ⟨v, hv⟩ else φ' ⟨u, hu_mem h⟩) = T.c ⟨u, hu⟩
      simp only [huv, ↓reduceDIte]
      exact hφ'S ⟨u, hu_mem huv⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
  · have huv : u ≠ v := fun heq ↦ hu (heq ▸ hv)
    change (if h : u = v then T.c ⟨v, hv⟩ else φ' ⟨u, hu_mem h⟩) ∉ T.F u
    split_ifs with h
    · exact absurd h huv
    · have huS' : (⟨u, hu_mem h⟩ : (U : Set V)) ∉ S' := fun hmem ↦
        hu (Finset.mem_filter.mp hmem).2
      have h1 := hφ'F ⟨u, hu_mem h⟩ huS'
      intro hmem
      apply h1
      dsimp only [T']
      split_ifs
      · exact Finset.mem_insert_of_mem hmem
      · exact hmem

private lemma sep_contradiction [Fintype V] [DecidableEq V]
    {k : ℕ} (hMin : IsMinInextensible H C k) {T : Template H C} (hT : T.IsGood k)
    {Af V₁ V₂ : Finset V} (hAf : Af.card ≤ k) (hV₁ : V₁.Nonempty) (hV₂ : V₂.Nonempty)
    (h12 : Disjoint V₁ V₂) (h1A : Disjoint V₁ Af) (h2A : Disjoint V₂ Af)
    (huniv : V₁ ∪ V₂ ∪ Af = Finset.univ)
    (hnoadj : ∀ u ∈ V₁, ∀ w ∈ V₂, ¬ H.Adj u w)
    (hcost₂ : k * (T.S ∩ V₂).card + T.forbiddenWeight V₂ < k ^ 2) :
    False := by
  classical
  have hk : 1 ≤ k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    subst hk'
    omega
  have hV₂_diff : (V₂ \ T.S).Nonempty := by
    obtain ⟨z, hz⟩ := hV₂
    by_cases hzS : z ∈ T.S
    · have hdeg := outside_neighbors_ge_of_mem hk hMin hT hzS
      have hnot_sub : ¬ Finset.univ.filter (H.Adj z) \ T.S ⊆ Af := fun hsub ↦ by
        have hle := (Finset.card_le_card hsub).trans hAf
        omega
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨w, hwN, hwA⟩ := hnot_sub
      rw [Finset.mem_sdiff, Finset.mem_filter] at hwN
      have hw_univ : w ∈ V₁ ∪ V₂ ∪ Af := huniv ▸ Finset.mem_univ w
      have hw1 : w ∉ V₁ := fun hw1 ↦ hnoadj w hw1 z hz hwN.1.2.symm
      have hw2 : w ∈ V₂ := by
        simp only [Finset.mem_union] at hw_univ
        rcases hw_univ with ((h | h) | h)
        · exact absurd h hw1
        · exact h
        · exact absurd h hwA
      exact ⟨w, Finset.mem_sdiff.mpr ⟨hw2, hwN.2⟩⟩
    · exact ⟨z, Finset.mem_sdiff.mpr ⟨hz, hzS⟩⟩
  obtain ⟨w₀, hw₀⟩ := hV₂_diff
  rw [Finset.mem_sdiff] at hw₀
  let U₁ : Finset V := V₁ ∪ Af ∪ (T.S ∩ V₂)
  have hw₀U₁ : w₀ ∉ U₁ := by
    simp only [U₁, Finset.mem_union, Finset.mem_inter]
    rintro ((h | h) | ⟨h, -⟩)
    · exact Finset.disjoint_left.mp h12 h hw₀.1
    · exact Finset.disjoint_left.mp h2A hw₀.1 h
    · exact hw₀.2 h
  have hS_sub_U₁ : T.S ⊆ U₁ := fun u hu ↦ by
    have hu_univ : u ∈ V₁ ∪ V₂ ∪ Af := huniv ▸ Finset.mem_univ u
    simp only [U₁, Finset.mem_union, Finset.mem_inter]
    simp only [Finset.mem_union] at hu_univ
    rcases hu_univ with ((h | h) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨hu, h⟩
    · exact Or.inl (Or.inr h)
  let S₁ : Finset (U₁ : Set V) := Finset.univ.filter (fun u : (U₁ : Set V) ↦ u.1 ∈ T.S)
  let T₁ : Template (H.induce (U₁ : Set V)) C :=
    { S := S₁
      c := T.c.comp ⟨fun x ↦ ⟨x.1.1, by
          have hx := Finset.mem_coe.mp x.2
          exact Finset.mem_coe.mpr (Finset.mem_filter.mp hx).2⟩, fun hadj ↦ hadj⟩
      F := fun u ↦ T.F u.1 }
  have hS₁_card : S₁.card = T.S.card := by
    refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x _ y _ hxy; exact Subtype.ext hxy
    · intro u hu; exact ⟨⟨u, hS_sub_U₁ hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
  have hw₁_le : T₁.forbiddenWeight Finset.univ ≤ T.forbiddenWeight Finset.univ := by
    rw [Template.forbiddenWeight_def, Template.forbiddenWeight_def]
    have hsub : (Finset.univ \ S₁).image Subtype.val ⊆ Finset.univ \ T.S := by
      rintro u hu
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S₁, Finset.mem_filter] at hx ⊢
      exact hx
    calc
      ∑ x ∈ Finset.univ \ S₁, (T.F x.1).card
          = ∑ u ∈ (Finset.univ \ S₁).image Subtype.val, (T.F u).card := by
            rw [Finset.sum_image]
            intro x _ y _ hxy; exact Subtype.ext hxy
      _ ≤ ∑ u ∈ Finset.univ \ T.S, (T.F u).card := Finset.sum_le_sum_of_subset hsub
  have hcost₁ : T₁.cost k < 2 * k ^ 2 := by
    rw [Template.cost_def, hS₁_card]
    exact lt_of_le_of_lt (Nat.add_le_add_left hw₁_le _) hT.1
  have hF₁ : ∀ u : (U₁ : Set V), u ∉ S₁ → (T₁.F u).card ≤ k := fun u hu ↦ by
    have huT : u.1 ∉ T.S := fun hmem ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    exact (hT.2.1 u.1 huT).trans (Nat.sub_le k 1)
  have hcol₁ : ∃ φ₁ : (H.induce (U₁ : Set V)).Coloring C, T₁.Respects φ₁ := by
    by_contra hno
    exact hMin.2 U₁ ⟨w₀, hw₀U₁⟩ ⟨T₁, hcost₁, hF₁, hno⟩
  obtain ⟨φ₁, hφ₁S, hφ₁F⟩ := hcol₁
  obtain ⟨z₀, hz₀⟩ := hV₁
  let U₂ : Finset V := V₂ ∪ Af
  have hz₀U₂ : z₀ ∉ U₂ := by
    simp only [U₂, Finset.mem_union]
    rintro (h | h)
    · exact Finset.disjoint_left.mp h12 hz₀ h
    · exact Finset.disjoint_left.mp h1A hz₀ h
  let S₂base : Finset V := (T.S ∩ V₂) ∪ Af
  have hS₂base_U₁ : ∀ {u : V}, u ∈ S₂base → u ∈ (U₁ : Set V) := fun hu ↦ by
    simp only [S₂base, Finset.mem_union] at hu
    apply Finset.mem_coe.mpr
    rcases hu with h | h
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
  let S₂ : Finset (U₂ : Set V) := Finset.univ.filter (fun u : (U₂ : Set V) ↦ u.1 ∈ S₂base)
  let T₂ : Template (H.induce (U₂ : Set V)) C :=
    { S := S₂
      c := φ₁.comp ⟨fun x ↦ ⟨x.1.1, hS₂base_U₁ (Finset.mem_filter.mp (Finset.mem_coe.mp x.2)).2⟩,
        fun hadj ↦ hadj⟩
      F := fun u ↦ T.F u.1 }
  have hS₂_card : S₂.card = S₂base.card := by
    refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x _ y _ hxy; exact Subtype.ext hxy
    · intro u hu
      have huU₂ : u ∈ (U₂ : Set V) := by
        apply Finset.mem_coe.mpr
        simp only [S₂base, Finset.mem_union, Finset.mem_inter] at hu
        rcases hu with ⟨-, h⟩ | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ h
      exact ⟨⟨u, huU₂⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
  have hS₂_le : S₂.card ≤ (T.S ∩ V₂).card + k := by
    rw [hS₂_card]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left hAf _)
  have hw₂_le : T₂.forbiddenWeight Finset.univ ≤ T.forbiddenWeight V₂ := by
    rw [Template.forbiddenWeight_def, Template.forbiddenWeight_def]
    have hsub : (Finset.univ \ S₂).image Subtype.val ⊆ V₂ \ T.S := by
      rintro u hu
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S₂, Finset.mem_filter, S₂base,
        Finset.mem_union, Finset.mem_inter, not_or, not_and] at hx
      have hxU₂ := Finset.mem_union.mp (Finset.mem_coe.mp x.2)
      rcases hxU₂ with hxV₂ | hxAf
      · exact Finset.mem_sdiff.mpr ⟨hxV₂, fun hS ↦ hx.1 hS hxV₂⟩
      · exact absurd hxAf hx.2
    calc
      ∑ x ∈ Finset.univ \ S₂, (T.F x.1).card
          = ∑ u ∈ (Finset.univ \ S₂).image Subtype.val, (T.F u).card := by
            rw [Finset.sum_image]
            intro x _ y _ hxy; exact Subtype.ext hxy
      _ ≤ ∑ u ∈ V₂ \ T.S, (T.F u).card := Finset.sum_le_sum_of_subset hsub
  have hcost₂' : T₂.cost k < 2 * k ^ 2 := by
    have hmul : k * S₂.card ≤ k * (T.S ∩ V₂).card + k ^ 2 := by
      calc
        k * S₂.card ≤ k * ((T.S ∩ V₂).card + k) := Nat.mul_le_mul_left k hS₂_le
        _ = k * (T.S ∩ V₂).card + k ^ 2 := by rw [Nat.mul_add, sq]
    calc
      T₂.cost k = k * S₂.card + T₂.forbiddenWeight Finset.univ := rfl
      _ ≤ (k * (T.S ∩ V₂).card + k ^ 2) + T.forbiddenWeight V₂ := Nat.add_le_add hmul hw₂_le
      _ = (k * (T.S ∩ V₂).card + T.forbiddenWeight V₂) + k ^ 2 := by omega
      _ < k ^ 2 + k ^ 2 := Nat.add_lt_add_right hcost₂ _
      _ = 2 * k ^ 2 := by omega
  have hF₂ : ∀ u : (U₂ : Set V), u ∉ S₂ → (T₂.F u).card ≤ k := fun u hu ↦ by
    have hu_not_base : u.1 ∉ S₂base := fun hmem ↦
      hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    have huU₂ := Finset.mem_union.mp (Finset.mem_coe.mp u.2)
    have huT : u.1 ∉ T.S := by
      rcases huU₂ with hV₂ | hAf'
      · exact fun hmem ↦ hu_not_base (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hmem, hV₂⟩))
      · exact absurd hAf' (fun h ↦ hu_not_base (Finset.mem_union_right _ h))
    exact (hT.2.1 u.1 huT).trans (Nat.sub_le k 1)
  have hcol₂ : ∃ φ₂ : (H.induce (U₂ : Set V)).Coloring C, T₂.Respects φ₂ := by
    by_contra hno
    exact hMin.2 U₂ ⟨z₀, hz₀U₂⟩ ⟨T₂, hcost₂', hF₂, hno⟩
  obtain ⟨φ₂, hφ₂S, hφ₂F⟩ := hcol₂
  have hnotU₁_memU₂ : ∀ {u : V}, u ∉ U₁ → u ∈ (U₂ : Set V) := fun {u} hu ↦ by
    have hu_univ : u ∈ V₁ ∪ V₂ ∪ Af := huniv ▸ Finset.mem_univ u
    simp only [U₁, Finset.mem_union, not_or] at hu
    simp only [Finset.mem_union] at hu_univ
    apply Finset.mem_coe.mpr
    rcases hu_univ with ((h | h) | h)
    · exact absurd h hu.1.1
    · exact Finset.mem_union_left _ h
    · exact absurd h hu.1.2
  have hadj_overlap : ∀ {x y : V}, H.Adj x y → x ∈ U₁ → y ∉ U₁ → x ∈ S₂base :=
    fun {x y} hadj hx hy ↦ by
      have hyV₂ : y ∈ V₂ := by
        have hyU₂ := Finset.mem_union.mp (Finset.mem_coe.mp (hnotU₁_memU₂ hy))
        rcases hyU₂ with h | h
        · exact h
        · exact absurd (Finset.mem_union_left _ (Finset.mem_union_right _ h)) hy
      have hx_notV₁ : x ∉ V₁ := fun hxV₁ ↦ hnoadj x hxV₁ y hyV₂ hadj
      simp only [U₁, Finset.mem_union] at hx
      rcases hx with ((h | h) | h)
      · exact absurd h hx_notV₁
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ h
  let φ : H.Coloring C := SimpleGraph.Coloring.mk
    (fun u ↦ if hu : u ∈ U₁ then φ₁ ⟨u, hu⟩ else φ₂ ⟨u, hnotU₁_memU₂ hu⟩)
    (fun {x y} hadj ↦ by
      by_cases hx : x ∈ U₁ <;> by_cases hy : y ∈ U₁
      · simp only [hx, ↓reduceDIte, hy]
        exact φ₁.valid (by exact hadj)
      · simp only [hx, ↓reduceDIte, hy]
        have hxS₂base := hadj_overlap hadj hx hy
        have hxU₂ : x ∈ (U₂ : Set V) := by
          apply Finset.mem_coe.mpr
          rcases Finset.mem_union.mp hxS₂base with h | h
          · exact Finset.mem_union_left _ (Finset.mem_inter.mp h).2
          · exact Finset.mem_union_right _ h
        have hxS₂ : (⟨x, hxU₂⟩ : (U₂ : Set V)) ∈ S₂ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS₂base⟩
        have h1 := hφ₂S ⟨x, hxU₂⟩ hxS₂
        change φ₂ ⟨x, hxU₂⟩ = φ₁ ⟨x, _⟩ at h1
        rw [← h1]
        exact φ₂.valid (by exact hadj)
      · simp only [hx, ↓reduceDIte, hy]
        have hyS₂base := hadj_overlap hadj.symm hy hx
        have hyU₂ : y ∈ (U₂ : Set V) := by
          apply Finset.mem_coe.mpr
          rcases Finset.mem_union.mp hyS₂base with h | h
          · exact Finset.mem_union_left _ (Finset.mem_inter.mp h).2
          · exact Finset.mem_union_right _ h
        have hyS₂ : (⟨y, hyU₂⟩ : (U₂ : Set V)) ∈ S₂ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS₂base⟩
        have h1 := hφ₂S ⟨y, hyU₂⟩ hyS₂
        change φ₂ ⟨y, hyU₂⟩ = φ₁ ⟨y, _⟩ at h1
        rw [← h1]
        exact φ₂.valid (by exact hadj)
      · simp only [hx, ↓reduceDIte, hy]
        exact φ₂.valid (by exact hadj))
  apply hT.2.2
  refine ⟨φ, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have huU₁ : u ∈ (U₁ : Set V) := Finset.mem_coe.mpr (hS_sub_U₁ hu)
    change (if h : u ∈ U₁ then φ₁ ⟨u, h⟩ else φ₂ ⟨u, hnotU₁_memU₂ h⟩) = T.c ⟨u, hu⟩
    split_ifs with h
    · exact hφ₁S ⟨u, h⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
    · exact absurd huU₁ h
  · change (if h : u ∈ U₁ then φ₁ ⟨u, h⟩ else φ₂ ⟨u, hnotU₁_memU₂ h⟩) ∉ T.F u
    split_ifs with h
    · exact hφ₁F ⟨u, h⟩ (fun hmem ↦ hu (Finset.mem_filter.mp hmem).2)
    · have huS₂ : (⟨u, hnotU₁_memU₂ h⟩ : (U₂ : Set V)) ∉ S₂ := by
        intro hmem
        have hbase := (Finset.mem_filter.mp hmem).2
        exact h (hS₂base_U₁ hbase)
      exact hφ₂F ⟨u, hnotU₁_memU₂ h⟩ huS₂

/-- **Nguyen's connectivity and size theorem** (with `|C| ≥ 3k - 1`): if `k ≥ 1`, `|C| ≥ 3k - 1`,
and `H` is minimal `(C, k)`-inextensible, then `H` is `(k + 1)`-vertex-connected and satisfies
`|V(H)| > |C| - k + 1`. -/
theorem IsMinInextensible.isVertexConnected_and_card_gt [Fintype V] [Fintype C]
    {k : ℕ} (hk : 1 ≤ k) (hC : 3 * k - 1 ≤ Fintype.card C)
    (hMin : IsMinInextensible H C k) :
    H.IsVertexConnected (k + 1 : ℕ) ∧ Fintype.card C - k + 1 < Fintype.card V := by
  classical
  obtain ⟨T, hT⟩ := exists_isGood_of_isInextensible hk hC hMin.1
  obtain ⟨v₀, hv₀⟩ := exists_notMem_of_isGood hT
  have hdeg := degree_ge_of_isMinInextensible hMin hT hv₀
  have hdeg_lt : (Finset.univ.filter (H.Adj v₀)).card < Fintype.card V := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun heq ↦
        (Finset.mem_filter.mp (heq ▸ Finset.mem_univ v₀)).2.ne rfl⟩)
  have hcard_gt : Fintype.card C - k + 1 < Fintype.card V := by omega
  have hcard_conn : ((k + 1 : ℕ) : ℕ∞) + 1 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card]
    norm_cast
    omega
  refine ⟨SimpleGraph.isVertexConnected_iff.mpr ⟨hcard_conn, fun A hA ↦ ?_⟩, hcard_gt⟩
  have hAfin : A.Finite :=
    Set.encard_lt_top_iff.mp (hA.trans (ENat.natCast_lt_top (k + 1)))
  let Af : Finset V := hAfin.toFinset
  have hAf_card : Af.card ≤ k := by
    have h1 : (Af.card : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by
      rwa [← hAfin.encard_eq_coe_toFinset_card]
    have h2 : Af.card < k + 1 := by exact_mod_cast h1
    omega
  by_contra hnot_pre
  rw [SimpleGraph.Preconnected] at hnot_pre
  push Not at hnot_pre
  obtain ⟨x, y, hxy⟩ := hnot_pre
  let V₁ : Finset V :=
    Finset.univ.filter (fun z ↦ ∃ hz : z ∈ Aᶜ, (H.induce Aᶜ).Reachable x ⟨z, hz⟩)
  let V₂ : Finset V := (Finset.univ \ Af) \ V₁
  have hxV₁ : x.1 ∈ V₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, SimpleGraph.Reachable.rfl⟩
  have hy_not_Af : y.1 ∉ Af := fun h ↦ y.2 (hAfin.mem_toFinset.mp h)
  have hy_not_V₁ : y.1 ∉ V₁ := by
    intro hmem
    rcases (Finset.mem_filter.mp hmem).2 with ⟨hy', hreach⟩
    exact hxy hreach
  have hyV₂ : y.1 ∈ V₂ :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_not_Af⟩, hy_not_V₁⟩
  have h12 : Disjoint V₁ V₂ := Finset.disjoint_left.mpr fun z hz1 hz2 ↦
    (Finset.mem_sdiff.mp hz2).2 hz1
  have h1A : Disjoint V₁ Af := Finset.disjoint_left.mpr fun z hz1 hzA ↦ by
    rcases (Finset.mem_filter.mp hz1).2 with ⟨hz', -⟩
    exact hz' ((hAfin.mem_toFinset).mp hzA)
  have h2A : Disjoint V₂ Af := Finset.disjoint_left.mpr fun z hz2 hzA ↦
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz2).1).2 hzA
  have huniv : V₁ ∪ V₂ ∪ Af = Finset.univ := by
    ext z
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hzA : z ∈ Af
    · exact Or.inr hzA
    · by_cases hz1 : z ∈ V₁
      · exact Or.inl (Or.inl hz1)
      · exact Or.inl (Or.inr (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzA⟩, hz1⟩))
  have hnoadj : ∀ u ∈ V₁, ∀ w ∈ V₂, ¬ H.Adj u w := fun u hu w hw hadj ↦ by
    rcases (Finset.mem_filter.mp hu).2 with ⟨hu', hreach⟩
    have hw' : w ∈ Aᶜ := fun hmem ↦
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2 (hAfin.mem_toFinset.mpr hmem)
    have hreach_w : (H.induce Aᶜ).Reachable x ⟨w, hw'⟩ :=
      hreach.trans (SimpleGraph.Adj.reachable (by exact hadj))
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw', hreach_w⟩)
  have hsum_cost : (k * (T.S ∩ V₁).card + T.forbiddenWeight V₁) +
      (k * (T.S ∩ V₂).card + T.forbiddenWeight V₂) ≤ T.cost k := by
    have hS_disj : Disjoint (T.S ∩ V₁) (T.S ∩ V₂) :=
      h12.mono Finset.inter_subset_right Finset.inter_subset_right
    have hS_card : (T.S ∩ V₁).card + (T.S ∩ V₂).card ≤ T.S.card := by
      rw [← Finset.card_union_of_disjoint hS_disj]
      exact Finset.card_le_card (Finset.union_subset
        Finset.inter_subset_left Finset.inter_subset_left)
    have hw_sum : T.forbiddenWeight V₁ + T.forbiddenWeight V₂ ≤ T.forbiddenWeight Finset.univ := by
      rw [← T.forbiddenWeight_union_of_disjoint h12]
      exact T.forbiddenWeight_mono (Finset.subset_univ _)
    rw [Template.cost_def]
    have hmul : k * (T.S ∩ V₁).card + k * (T.S ∩ V₂).card ≤ k * T.S.card := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left k hS_card
    omega
  have htwo : (k * (T.S ∩ V₁).card + T.forbiddenWeight V₁) +
      (k * (T.S ∩ V₂).card + T.forbiddenWeight V₂) < 2 * k ^ 2 :=
    lt_of_le_of_lt hsum_cost hT.1
  rcases lt_or_ge (k * (T.S ∩ V₂).card + T.forbiddenWeight V₂) (k ^ 2) with h2 | h2
  · exact sep_contradiction hMin hT hAf_card ⟨x.1, hxV₁⟩ ⟨y.1, hyV₂⟩
      h12 h1A h2A huniv hnoadj h2
  · have h1 : k * (T.S ∩ V₁).card + T.forbiddenWeight V₁ < k ^ 2 := by omega
    have huniv' : V₂ ∪ V₁ ∪ Af = Finset.univ := by
      rw [Finset.union_comm V₂ V₁]
      exact huniv
    exact sep_contradiction hMin hT hAf_card ⟨y.1, hyV₂⟩ ⟨x.1, hxV₁⟩
      h12.symm h2A h1A huniv' (fun u hu w hw hadj ↦ hnoadj w hw u hu hadj.symm) h1

/-- Every minimal `(C, k)`-inextensible graph with `k ≥ 1` and `|C| ≥ 3k - 1` is
`(k + 1)`-vertex-connected. -/
theorem IsMinInextensible.isVertexConnected [Fintype V] [Fintype C]
    {k : ℕ} (hk : 1 ≤ k) (hC : 3 * k - 1 ≤ Fintype.card C)
    (hMin : IsMinInextensible H C k) :
    H.IsVertexConnected (k + 1 : ℕ) :=
  (hMin.isVertexConnected_and_card_gt hk hC).1

/-- Every minimal `(C, k)`-inextensible graph with `k ≥ 1` and `|C| ≥ 3k - 1` has strictly more
than `|C| - k + 1` vertices. -/
theorem IsMinInextensible.card_gt [Fintype V] [Fintype C]
    {k : ℕ} (hk : 1 ≤ k) (hC : 3 * k - 1 ≤ Fintype.card C)
    (hMin : IsMinInextensible H C k) :
    Fintype.card C - k + 1 < Fintype.card V :=
  (hMin.isVertexConnected_and_card_gt hk hC).2

/-- **Counterexample for the connectivity and size bound without `|C| ≥ 3k - 1`**: for `G = K₃`,
`C = Fin 4`, `k = 2` (so `|C| = 4 < 3k - 1 = 5`), `G` admits a minimal `(Fin 4, 2)`-inextensible
induced subgraph `H = G[U]`, yet every such `H` has at most `3` vertices, failing both
`3`-vertex-connectivity (`|V(H)| ≥ 4`) and `|V(H)| > |C| - k + 1 = 3`. -/
theorem not_nguyen_connectivity_without_color_bound :
    let G : SimpleGraph (Fin 3) := ⊤
    (∃ U : Finset (Fin 3), IsMinInextensible (G.induce (U : Set (Fin 3))) (Fin 4) 2) ∧
      ∀ U : Finset (Fin 3), IsMinInextensible (G.induce (U : Set (Fin 3))) (Fin 4) 2 →
        ¬ (G.induce (U : Set (Fin 3))).IsVertexConnected (2 + 1 : ℕ) ∧
          ¬ (Fintype.card (Fin 4) - 2 + 1 < Fintype.card U) := by
  intro G
  refine ⟨exists_isMinInextensible_induce not_goodTemplate_without_color_bound.1, fun U _ ↦ ?_⟩
  have hU_le : U.card ≤ 3 := (Finset.card_le_univ U).trans_eq (Fintype.card_fin 3)
  constructor
  · intro hconn
    have h4 := hconn.add_one_le_natCard
    rw [Nat.card_eq_fintype_card] at h4
    simp only [Finset.coe_sort_coe, Fintype.card_coe] at h4
    omega
  · simp only [Fintype.card_coe, Fintype.card_fin]
    omega

end Connectivity

end Papers.arxiv_2605_02543
