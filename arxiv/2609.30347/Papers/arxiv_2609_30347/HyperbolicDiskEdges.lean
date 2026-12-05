module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Treisman, "Loop content of bond
   percolation on hyperbolic triangulations: an exact identity and a $1/\lambda$ expansion",
   arXiv:2609.30347 (v1), https://arxiv.org/abs/2609.30347v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30347.TriangulatedDisk

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge Counts, Boundary Edges, and Triangular Face Specification of $\{3, q\}$ Disks

Formalizes the disjoint decomposition of `hyperbolicDiskGraph` edges into radial spokes, ring rim
edges, upward spokes, and shared spokes (`card_hyperbolicDiskEdges`), the boundary edge count
$b_N = r_N$ (`card_hyperbolicDiskBoundary`, `hyperbolicDiskBoundary_subset`), the three-element
clique property of `hyperbolicDiskFaces` (`hyperbolicDiskFaces_spec`), and the exact edge-face
incidence count (`hyperbolicDisk_edge_face_incidence`).

## Main declarations

* `card_hyperbolicDiskEdges`: exact edge count
  $E_N = 3V_N - 3 - r_N$ of `hyperbolicDiskGraph`.
* `card_hyperbolicDiskBoundary`, `hyperbolicDiskBoundary_subset`: exact boundary edge count
  $b_N = r_N$ and inclusion into `edgeFinset`.
* `hyperbolicDiskFaces_spec`: every face in `hyperbolicDiskFaces` has cardinality $3$ and forms a
  clique in `hyperbolicDiskGraph`.
* `hyperbolicDisk_edge_face_incidence`: every edge in `hyperbolicDiskGraph` belongs to exactly
  $1$ face if it lies in `hyperbolicDiskBoundary`, and $2$ faces otherwise.

## Source correspondence

* `curvature-percolation-homology.tex`, Sections 2, 3, and 4.2.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_30347

private def radialDiskEdges {q N : ℕ} (_hq : 7 ≤ q) (hN : 1 ≤ N) :
    Finset (Sym2 (HyperbolicDiskVertex q N)) :=
  Finset.univ.image (fun i : Fin (ringCount q 1) ↦
    s(Sum.inl (), Sum.inr ⟨⟨0, hN⟩, i⟩))

private def ringRimEdges {q N : ℕ} (hq : 7 ≤ q) (k : Fin N) :
    Finset (Sym2 (HyperbolicDiskVertex q N)) :=
  let r := ringCount q (k.1 + 1)
  let hr : 0 < r := ringCount_pos hq (k.1 + 1)
  Finset.univ.image (fun i : Fin r ↦
    s(Sum.inr ⟨k, i⟩, Sum.inr ⟨k, cyclicNext hr i⟩))

private def upwardSpokeEdges {q N : ℕ} (hq : 7 ≤ q) (k : Fin (N - 1)) :
    Finset (Sym2 (HyperbolicDiskVertex q N)) :=
  let r₂ := ringCount q (k.1 + 2)
  Finset.univ.image (fun i : Fin r₂ ↦
    s(Sum.inr ⟨⟨k.1, by omega⟩, ⟨parentIndex q k.1 i.1, parentIndex_lt hq k.1 i.1⟩⟩,
      Sum.inr ⟨⟨k.1 + 1, by omega⟩, i⟩))

private def sharedSpokeEdges {q N : ℕ} (hq : 7 ≤ q) (k : Fin (N - 1)) :
    Finset (Sym2 (HyperbolicDiskVertex q N)) :=
  let r₁ := ringCount q (k.1 + 1)
  let hr₁ : 0 < r₁ := ringCount_pos hq (k.1 + 1)
  Finset.univ.image (fun j : Fin r₁ ↦
    s(Sum.inr ⟨⟨k.1, by omega⟩, cyclicPrev hr₁ j⟩,
      Sum.inr ⟨⟨k.1 + 1, by omega⟩,
        ⟨ringChildOffset q (k.1 + 1) j.1, ringChildOffset_lt_end hq k.1 j.2⟩⟩))

private def allHyperbolicDiskEdges {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) :
    Finset (Sym2 (HyperbolicDiskVertex q N)) :=
  radialDiskEdges hq hN ∪
    (Finset.univ.biUnion (fun k : Fin N ↦ ringRimEdges hq k)) ∪
    (Finset.univ.biUnion (fun k : Fin (N - 1) ↦ upwardSpokeEdges hq k ∪ sharedSpokeEdges hq k))

private lemma inr_eq_of_val {q N : ℕ} {a b : Fin N}
    {ia : Fin (ringCount q (a.1 + 1))} {ib : Fin (ringCount q (b.1 + 1))}
    (hk : a = b) (hi : ia.1 = ib.1) :
    (Sum.inr ⟨a, ia⟩ : HyperbolicDiskVertex q N) = Sum.inr ⟨b, ib⟩ := by
  subst hk
  congr 2
  exact Fin.ext hi

private lemma edgeFinset_eq_allHyperbolicDiskEdges {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) :
    (hyperbolicDiskGraph (N := N) hq).edgeFinset = allHyperbolicDiskEdges hq hN := by
  ext e
  rw [SimpleGraph.mem_edgeFinset]
  constructor
  · induction e using Sym2.inductionOn with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet]
      intro hadj
      rcases u with ⟨⟩ | ⟨k₁, i₁⟩ <;> rcases v with ⟨⟩ | ⟨k₂, i₂⟩
      · simp at hadj
      · have hk : k₂.1 = 0 := by simpa using hadj
        have hk' : k₂ = ⟨0, hN⟩ := Fin.ext hk
        subst hk'
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, rfl⟩))
      · have hk : k₁.1 = 0 := by simpa using hadj
        have hk' : k₁ = ⟨0, hN⟩ := Fin.ext hk
        subst hk'
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, Sym2.eq_swap⟩))
      · rw [hyperbolicDiskGraph_adj, hyperbolicDiskAdj_ring_ring] at hadj
        by_cases hk : k₁ = k₂
        · subst hk
          simp only [↓reduceDIte, Bool.or_eq_true, beq_iff_eq] at hadj
          apply Finset.mem_union_left
          apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨k₁, Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
          rcases hadj with h1 | h2
          · have hi2 : cyclicNext (ringCount_pos hq (k₁.1 + 1)) i₁ = i₂ := Fin.ext h1
            exact ⟨i₁, Finset.mem_univ _, by rw [hi2]⟩
          · have hi1 : cyclicNext (ringCount_pos hq (k₁.1 + 1)) i₂ = i₁ := Fin.ext h2
            exact ⟨i₂, Finset.mem_univ _, by rw [hi1, Sym2.eq_swap]⟩
        · simp only [hk, ↓reduceDIte] at hadj
          by_cases h12 : k₁.1 + 1 = k₂.1
          · simp only [h12, ↓reduceDIte, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hadj
            apply Finset.mem_union_right
            let k : Fin (N - 1) := ⟨k₁.1, by omega⟩
            have hk1 : (⟨k.1, by omega⟩ : Fin N) = k₁ := Fin.ext rfl
            have hk2 : (⟨k.1 + 1, by omega⟩ : Fin N) = k₂ := Fin.ext h12
            let i₂' : Fin (ringCount q (k.1 + 2)) := ⟨i₂.1, by
              have : ringCount q (k₂.1 + 1) = ringCount q (k.1 + 2) := by
                congr 1; dsimp [k]; omega
              omega⟩
            have hv₂ : (Sum.inr ⟨⟨k.1 + 1, by omega⟩, i₂'⟩ : HyperbolicDiskVertex q N) =
                Sum.inr ⟨k₂, i₂⟩ := inr_eq_of_val hk2 rfl
            refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ?_⟩
            rcases hadj with hup | ⟨hoff, hprev⟩
            · apply Finset.mem_union_left
              refine Finset.mem_image.mpr ⟨i₂', Finset.mem_univ _, ?_⟩
              have hv₁ : (Sum.inr ⟨⟨k.1, by omega⟩,
                  ⟨parentIndex q k.1 i₂'.1, parentIndex_lt hq k.1 i₂'.1⟩⟩ :
                  HyperbolicDiskVertex q N) = Sum.inr ⟨k₁, i₁⟩ :=
                inr_eq_of_val hk1 hup.symm
              rw [hv₁, hv₂]
            · apply Finset.mem_union_right
              let j : Fin (ringCount q (k.1 + 1)) :=
                ⟨parentIndex q k.1 i₂'.1, parentIndex_lt hq k.1 i₂'.1⟩
              refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
              have hv₁ : (Sum.inr ⟨⟨k.1, by omega⟩,
                  cyclicPrev (ringCount_pos hq (k.1 + 1)) j⟩ :
                  HyperbolicDiskVertex q N) = Sum.inr ⟨k₁, i₁⟩ :=
                inr_eq_of_val hk1 (congrArg Fin.val hprev.symm)
              have hv₂' : (Sum.inr ⟨⟨k.1 + 1, by omega⟩,
                  ⟨ringChildOffset q (k.1 + 1) j.1, ringChildOffset_lt_end hq k.1 j.2⟩⟩ :
                  HyperbolicDiskVertex q N) = Sum.inr ⟨k₂, i₂⟩ :=
                inr_eq_of_val hk2 (by dsimp [j, k, i₂']; rw [h12]; exact hoff.symm)
              rw [hv₁, hv₂']
          · simp only [h12, ↓reduceDIte] at hadj
            by_cases h21 : k₂.1 + 1 = k₁.1
            · simp only [h21, ↓reduceDIte, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hadj
              apply Finset.mem_union_right
              let k : Fin (N - 1) := ⟨k₂.1, by omega⟩
              have hk2 : (⟨k.1, by omega⟩ : Fin N) = k₂ := Fin.ext rfl
              have hk1 : (⟨k.1 + 1, by omega⟩ : Fin N) = k₁ := Fin.ext h21
              let i₁' : Fin (ringCount q (k.1 + 2)) := ⟨i₁.1, by
                have : ringCount q (k₁.1 + 1) = ringCount q (k.1 + 2) := by
                  congr 1; dsimp [k]; omega
                omega⟩
              have hv₁ : (Sum.inr ⟨⟨k.1 + 1, by omega⟩, i₁'⟩ : HyperbolicDiskVertex q N) =
                  Sum.inr ⟨k₁, i₁⟩ := inr_eq_of_val hk1 rfl
              refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ?_⟩
              rcases hadj with hup | ⟨hoff, hprev⟩
              · apply Finset.mem_union_left
                refine Finset.mem_image.mpr ⟨i₁', Finset.mem_univ _, ?_⟩
                have hv₂ : (Sum.inr ⟨⟨k.1, by omega⟩,
                    ⟨parentIndex q k.1 i₁'.1, parentIndex_lt hq k.1 i₁'.1⟩⟩ :
                    HyperbolicDiskVertex q N) = Sum.inr ⟨k₂, i₂⟩ :=
                  inr_eq_of_val hk2 hup.symm
                rw [hv₂, hv₁, Sym2.eq_swap]
              · apply Finset.mem_union_right
                let j : Fin (ringCount q (k.1 + 1)) :=
                  ⟨parentIndex q k.1 i₁'.1, parentIndex_lt hq k.1 i₁'.1⟩
                refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
                have hv₂ : (Sum.inr ⟨⟨k.1, by omega⟩,
                    cyclicPrev (ringCount_pos hq (k.1 + 1)) j⟩ :
                    HyperbolicDiskVertex q N) = Sum.inr ⟨k₂, i₂⟩ :=
                  inr_eq_of_val hk2 (congrArg Fin.val hprev.symm)
                have hv₁' : (Sum.inr ⟨⟨k.1 + 1, by omega⟩,
                    ⟨ringChildOffset q (k.1 + 1) j.1, ringChildOffset_lt_end hq k.1 j.2⟩⟩ :
                    HyperbolicDiskVertex q N) = Sum.inr ⟨k₁, i₁⟩ :=
                  inr_eq_of_val hk1 (by dsimp [j, k, i₁']; rw [h21]; exact hoff.symm)
                rw [hv₂, hv₁', Sym2.eq_swap]
            · simp [h21] at hadj
  · intro hall
    unfold allHyperbolicDiskEdges at hall
    rcases Finset.mem_union.mp hall with h12 | h3
    · rcases Finset.mem_union.mp h12 with hrad | hrim
      · rcases Finset.mem_image.mp hrad with ⟨i, _, rfl⟩
        exact adj_center_ring0 hq hN i
      · rcases Finset.mem_biUnion.mp hrim with ⟨k, _, hk⟩
        rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
        exact adj_ring_next hq k i
    · rcases Finset.mem_biUnion.mp h3 with ⟨k, _, hk⟩
      rcases Finset.mem_union.mp hk with hup | hsh
      · rcases Finset.mem_image.mp hup with ⟨i, _, rfl⟩
        exact adj_parent_upward hq k i
      · rcases Finset.mem_image.mp hsh with ⟨j, _, rfl⟩
        exact adj_parent_shared hq k j

private lemma card_radialDiskEdges {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) :
    (radialDiskEdges (N := N) hq hN).card = ringCount q 1 := by
  unfold radialDiskEdges
  rw [Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ ?_), Finset.card_fin]
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h2)).2
  · cases h1

private lemma card_ringRimEdges {q N : ℕ} (hq : 7 ≤ q) (k : Fin N) :
    (ringRimEdges (N := N) hq k).card = ringCount q (k.1 + 1) := by
  unfold ringRimEdges
  rw [Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ ?_), Finset.card_fin]
  have hr7 := ringCount_ge_seven hq k.1
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h1)).2
  · exfalso
    have hi1 : i₁ = cyclicNext _ i₂ := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h1)).2
    have hi2 : cyclicNext _ i₁ = i₂ := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h2)).2
    rw [hi1] at hi2
    have h2' := congrArg (cyclicPrev (ringCount_pos hq (k.1 + 1))) hi2
    rw [cyclicPrev_cyclicNext] at h2'
    have h3 : 3 ≤ ringCount q (k.1 + 1) := Nat.le_trans (by decide) hr7
    exact absurd h2' (cyclicNext_ne_cyclicPrev h3 i₂)

private lemma card_upwardSpokeEdges {q N : ℕ} (hq : 7 ≤ q) (k : Fin (N - 1)) :
    (upwardSpokeEdges (N := N) hq k).card = ringCount q (k.1 + 2) := by
  unfold upwardSpokeEdges
  rw [Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ ?_), Finset.card_fin]
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h2)).2
  · have hk := (Sigma.mk.inj_iff.mp (Sum.inr.inj h1)).1
    have : k.1 = k.1 + 1 := congrArg Fin.val hk
    omega

private lemma card_sharedSpokeEdges {q N : ℕ} (hq : 7 ≤ q) (k : Fin (N - 1)) :
    (sharedSpokeEdges (N := N) hq k).card = ringCount q (k.1 + 1) := by
  unfold sharedSpokeEdges
  rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ ?_), Finset.card_fin]
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
  · have hoff : ringChildOffset q (k.1 + 1) j₁.1 = ringChildOffset q (k.1 + 1) j₂.1 :=
      congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h2)).2)
    exact Fin.ext (ringChildOffset_inj hq k.1 j₁.2 j₂.2 hoff)
  · have hk := (Sigma.mk.inj_iff.mp (Sum.inr.inj h1)).1
    have : k.1 = k.1 + 1 := congrArg Fin.val hk
    omega

private lemma disjoint_ringRimEdges {q N : ℕ} (hq : 7 ≤ q) {k₁ k₂ : Fin N} (hne : k₁ ≠ k₂) :
    Disjoint (ringRimEdges (N := N) hq k₁) (ringRimEdges (N := N) hq k₂) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rcases Finset.mem_image.mp he1 with ⟨i₁, _, rfl⟩
  rcases Finset.mem_image.mp he2 with ⟨i₂, _, hi2⟩
  rw [Sym2.eq_iff] at hi2
  rcases hi2 with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hne (Sigma.mk.inj_iff.mp (Sum.inr.inj h1)).1.symm
  · exact hne (Sigma.mk.inj_iff.mp (Sum.inr.inj h1)).1.symm

/-- Total edge count of `hyperbolicDiskGraph` equals $3V_N - 3 - b_N$. -/
theorem card_hyperbolicDiskEdges {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) :
    (hyperbolicDiskGraph (N := N) hq).edgeFinset.card =
      3 * diskVertexCount q N - 3 - ringCount q N := by
  rw [edgeFinset_eq_allHyperbolicDiskEdges hq hN]
  unfold allHyperbolicDiskEdges
  have hdisj1 : Disjoint (radialDiskEdges (N := N) hq hN)
      (Finset.univ.biUnion (fun k : Fin N ↦ ringRimEdges hq k)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨i, _, rfl⟩
    rcases Finset.mem_biUnion.mp he2 with ⟨k, _, hk⟩
    rcases Finset.mem_image.mp hk with ⟨i', _, hi'⟩
    rw [Sym2.eq_iff] at hi'
    rcases hi' with ⟨h1, _⟩ | ⟨_, h2⟩
    · cases h1
    · cases h2
  have hdisj2 : Disjoint
      (radialDiskEdges (N := N) hq hN ∪
        Finset.univ.biUnion (fun k : Fin N ↦ ringRimEdges hq k))
      (Finset.univ.biUnion (fun k : Fin (N - 1) ↦
        upwardSpokeEdges hq k ∪ sharedSpokeEdges hq k)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_biUnion.mp he2 with ⟨k, _, hk⟩
    have hrings : ∃ u v, e = s(u, v) ∧ match u, v with
        | .inr ⟨a, _⟩, .inr ⟨b, _⟩ => a.1 + 1 = b.1
        | _, _ => False := by
      rcases Finset.mem_union.mp hk with hu | hs
      · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        exact ⟨_, _, rfl, rfl⟩
      · rcases Finset.mem_image.mp hs with ⟨j, _, rfl⟩
        exact ⟨_, _, rfl, rfl⟩
    rcases hrings with ⟨u, v, heq_uv, hdiff⟩
    rcases Finset.mem_union.mp he1 with hr | hrim
    · rcases Finset.mem_image.mp hr with ⟨i, _, hi⟩
      rw [heq_uv, Sym2.eq_iff] at hi
      rcases hi with ⟨h1, _⟩ | ⟨h1, h2⟩
      · subst h1; exact hdiff
      · subst h1; subst h2; exact hdiff
    · rcases Finset.mem_biUnion.mp hrim with ⟨k', _, hk'⟩
      rcases Finset.mem_image.mp hk' with ⟨i, _, hi⟩
      rw [heq_uv, Sym2.eq_iff] at hi
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; simp at hdiff
      · subst h1; subst h2; simp at hdiff
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    card_radialDiskEdges hq hN]
  have hdisj_rim : ∀ k₁ ∈ (Finset.univ : Finset (Fin N)),
      ∀ k₂ ∈ (Finset.univ : Finset (Fin N)), k₁ ≠ k₂ →
      Disjoint (ringRimEdges (N := N) hq k₁) (ringRimEdges (N := N) hq k₂) :=
    fun _ _ _ _ hne ↦ disjoint_ringRimEdges hq hne
  have hdisj_sp : ∀ k₁ ∈ (Finset.univ : Finset (Fin (N - 1))),
      ∀ k₂ ∈ (Finset.univ : Finset (Fin (N - 1))), k₁ ≠ k₂ →
      Disjoint (upwardSpokeEdges (N := N) hq k₁ ∪ sharedSpokeEdges hq k₁)
        (upwardSpokeEdges (N := N) hq k₂ ∪ sharedSpokeEdges hq k₂) := by
    intro k₁ _ k₂ _ hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hlow : ∀ k : Fin (N - 1),
        ∀ e ∈ upwardSpokeEdges (N := N) hq k ∪ sharedSpokeEdges hq k,
        ∃ u v, e = s(u, v) ∧ match u, v with
          | .inr ⟨a, _⟩, .inr ⟨b, _⟩ => a.1 = k.1 ∧ b.1 = k.1 + 1
          | _, _ => False := by
      intro k e he
      rcases Finset.mem_union.mp he with hu | hs
      · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        exact ⟨_, _, rfl, ⟨rfl, rfl⟩⟩
      · rcases Finset.mem_image.mp hs with ⟨j, _, rfl⟩
        exact ⟨_, _, rfl, ⟨rfl, rfl⟩⟩
    rcases hlow k₁ e he1 with ⟨u₁, v₁, he1_eq, h1⟩
    rcases hlow k₂ e he2 with ⟨u₂, v₂, he2_eq, h2⟩
    rw [he1_eq, Sym2.eq_iff] at he2_eq
    rcases he2_eq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · subst hu; subst hv
      rcases u₁ with ⟨⟩ | ⟨a, _⟩; · exact h1
      rcases v₁ with ⟨⟩ | ⟨b, _⟩; · exact h1
      exact hne (Fin.ext (by omega))
    · subst hu; subst hv
      rcases u₁ with ⟨⟩ | ⟨a, _⟩; · exact h1
      rcases v₁ with ⟨⟩ | ⟨b, _⟩; · exact h1
      omega
  rw [Finset.card_biUnion hdisj_rim, Finset.card_biUnion hdisj_sp]
  have hsp_card : ∀ k : Fin (N - 1),
      (upwardSpokeEdges (N := N) hq k ∪ sharedSpokeEdges hq k).card =
        ringCount q (k.1 + 2) + ringCount q (k.1 + 1) := by
    intro k
    have hus : Disjoint (upwardSpokeEdges (N := N) hq k) (sharedSpokeEdges hq k) := by
      rw [Finset.disjoint_left]
      intro e hu hs
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hs with ⟨j, _, hj⟩
      rw [Sym2.eq_iff] at hj
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hi2 : (⟨ringChildOffset q (k.1 + 1) j.1,
            ringChildOffset_lt_end hq k.1 j.2⟩ : Fin (ringCount q (k.1 + 2))) = i :=
          eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h2)).2
        have hi1 : cyclicPrev (ringCount_pos hq (k.1 + 1)) j =
            ⟨parentIndex q k.1 i.1, parentIndex_lt hq k.1 i.1⟩ :=
          eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h1)).2
        have hp : parentIndex q k.1 i.1 = j.1 := by
          rw [← hi2]
          exact parentIndex_ringChildOffset hq k.1 j.1 j.2
        have hprev : cyclicPrev (ringCount_pos hq (k.1 + 1)) j = j := by
          ext; rw [hi1]; exact hp
        exact cyclicPrev_ne_self (by have := ringCount_ge_seven hq k.1; omega) j hprev
      · have hk := (Sigma.mk.inj_iff.mp (Sum.inr.inj h1)).1
        have : k.1 = k.1 + 1 := congrArg Fin.val hk
        omega
    rw [Finset.card_union_of_disjoint hus, card_upwardSpokeEdges hq k, card_sharedSpokeEdges hq k]
  simp only [card_ringRimEdges hq, hsp_card]
  clear hdisj1 hdisj2 hdisj_rim hdisj_sp hsp_card
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  clear hN
  simp only [Nat.succ_sub_one]
  induction M with
  | zero =>
    simp [diskVertexCount_def, ringCount_one]
    omega
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hV : diskVertexCount q (m + 2) = diskVertexCount q (m + 1) + ringCount q (m + 2) := by
      rw [diskVertexCount_def, diskVertexCount_def, hIcc, Finset.sum_insert (by simp)]
      ring
    simp only [Nat.succ_eq_add_one] at ih ⊢
    have hs1 : (∑ x : Fin (m + 2), ringCount q (x.1 + 1)) =
        (∑ x : Fin (m + 1), ringCount q (x.1 + 1)) + ringCount q (m + 2) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
    have hs2 : (∑ x : Fin (m + 1), (ringCount q (x.1 + 2) + ringCount q (x.1 + 1))) =
        (∑ x : Fin m, (ringCount q (x.1 + 2) + ringCount q (x.1 + 1))) +
          (ringCount q (m + 2) + ringCount q (m + 1)) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
    rw [hs1, hs2]
    have halg :
        ringCount q 1 + ((∑ x : Fin (m + 1), ringCount q (x.1 + 1)) + ringCount q (m + 2)) +
          ((∑ x : Fin m, (ringCount q (x.1 + 2) + ringCount q (x.1 + 1))) +
            (ringCount q (m + 2) + ringCount q (m + 1))) =
        (ringCount q 1 + ∑ x : Fin (m + 1), ringCount q (x.1 + 1) +
          ∑ x : Fin m, (ringCount q (x.1 + 2) + ringCount q (x.1 + 1))) +
          (ringCount q (m + 2) + ringCount q (m + 2) + ringCount q (m + 1)) := by ring
    rw [halg, ih, hV]
    change 3 * diskVertexCount q (m + 1) - 3 - ringCount q (m + 1) +
        (ringCount q (m + 2) + ringCount q (m + 2) + ringCount q (m + 1)) =
      3 * (diskVertexCount q (m + 1) + ringCount q (m + 2)) - 3 - ringCount q (m + 2)
    have hpos1 : ringCount q (m + 1) ≤ 3 * diskVertexCount q (m + 1) - 3 := by
      rw [diskVertexCount_def]
      have hmem : m + 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hle := Finset.single_le_sum (f := fun n ↦ ringCount q n) (fun _ _ ↦ Nat.zero_le _) hmem
      omega
    have hV1 : 1 ≤ diskVertexCount q (m + 1) := by
      rw [diskVertexCount_def]
      omega
    omega

/-- Total boundary edge count of `hyperbolicDiskBoundary` equals $b_N = r_N$. -/
theorem card_hyperbolicDiskBoundary {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) :
    (hyperbolicDiskBoundary (N := N) hq hN).card = ringCount q N := by
  have heq : hyperbolicDiskBoundary (N := N) hq hN = ringRimEdges hq ⟨N - 1, by omega⟩ := rfl
  rw [heq, card_ringRimEdges hq]
  congr 1
  dsimp
  omega

/-- Every boundary edge in `hyperbolicDiskBoundary` belongs to `hyperbolicDiskGraph`. -/
theorem hyperbolicDiskBoundary_subset {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) :
    hyperbolicDiskBoundary (N := N) hq hN ⊆ (hyperbolicDiskGraph (N := N) hq).edgeFinset := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact adj_ring_next hq ⟨N - 1, by omega⟩ i

/-- Every genuine face in `hyperbolicDiskFaces` has cardinality $3$ and is a $3$-clique in
`hyperbolicDiskGraph`. -/
theorem hyperbolicDiskFaces_spec {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    {t : Finset (HyperbolicDiskVertex q N)} (ht : t ∈ hyperbolicDiskFaces (N := N) hq hN) :
    t.card = 3 ∧
      (hyperbolicDiskGraph (N := N) hq).IsClique (t : Set (HyperbolicDiskVertex q N)) := by
  rw [hyperbolicDiskFaces_def] at ht
  rcases Finset.mem_union.mp ht with hc | hs
  · rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
    have hr7 := ringCount_ge_seven hq 0
    have h2 : 2 ≤ ringCount q 1 := Nat.le_trans (by decide) hr7
    have hne : (Sum.inr ⟨⟨0, hN⟩, i⟩ : HyperbolicDiskVertex q N) ≠
        Sum.inr ⟨⟨0, hN⟩, cyclicNext (ringCount_pos hq 1) i⟩ := by
      intro h
      have hi : i = cyclicNext _ i := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
      exact cyclicNext_ne_self h2 i hi.symm
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp [hne]),
        Finset.card_singleton]
    · intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact adj_center_ring0 hq hN i
      · exact adj_center_ring0 hq hN _
      · exact (adj_center_ring0 hq hN i).symm
      · exact absurd rfl huv
      · exact adj_ring_next hq ⟨0, hN⟩ i
      · exact (adj_center_ring0 hq hN _).symm
      · exact (adj_ring_next hq ⟨0, hN⟩ i).symm
      · exact absurd rfl huv
  · rcases Finset.mem_biUnion.mp hs with ⟨k, _, htk⟩
    have hr1_7 := ringCount_ge_seven hq k.1
    have hr2_7 := ringCount_ge_seven hq (k.1 + 1)
    have h1_2 : 2 ≤ ringCount q (k.1 + 1) := Nat.le_trans (by decide) hr1_7
    have h2_2 : 2 ≤ ringCount q (k.1 + 2) := Nat.le_trans (by decide) hr2_7
    rcases Finset.mem_union.mp htk with hd | hu
    · rcases Finset.mem_image.mp hd with ⟨j, _, rfl⟩
      have hne12 : (Sum.inr ⟨⟨k.1, by omega⟩, cyclicPrev (ringCount_pos hq (k.1 + 1)) j⟩ :
          HyperbolicDiskVertex q N) ≠ Sum.inr ⟨⟨k.1, by omega⟩, j⟩ := by
        intro h
        have hj : cyclicPrev _ j = j := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
        exact cyclicPrev_ne_self h1_2 j hj
      have hne13 : (Sum.inr ⟨⟨k.1, by omega⟩, cyclicPrev (ringCount_pos hq (k.1 + 1)) j⟩ :
          HyperbolicDiskVertex q N) ≠ Sum.inr ⟨⟨k.1 + 1, by omega⟩,
            ⟨ringChildOffset q (k.1 + 1) j.1, ringChildOffset_lt_end hq k.1 j.2⟩⟩ := by
        intro h
        have hk := (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
        have : k.1 = k.1 + 1 := congrArg Fin.val hk
        omega
      have hne23 : (Sum.inr ⟨⟨k.1, by omega⟩, j⟩ : HyperbolicDiskVertex q N) ≠
          Sum.inr ⟨⟨k.1 + 1, by omega⟩,
            ⟨ringChildOffset q (k.1 + 1) j.1, ringChildOffset_lt_end hq k.1 j.2⟩⟩ := by
        intro h
        have hk := (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
        have : k.1 = k.1 + 1 := congrArg Fin.val hk
        omega
      refine ⟨?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
          Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
      · have hadj12 : (hyperbolicDiskGraph (N := N) hq).Adj
            (.inr ⟨⟨k.1, by omega⟩, cyclicPrev (ringCount_pos hq (k.1 + 1)) j⟩)
            (.inr ⟨⟨k.1, by omega⟩, j⟩) := by
          have h := adj_ring_next hq (⟨k.1, by omega⟩ : Fin N)
            (cyclicPrev (ringCount_pos hq (k.1 + 1)) j)
          rw [cyclicNext_cyclicPrev] at h
          exact h
        have hadj23 : (hyperbolicDiskGraph (N := N) hq).Adj
            (.inr ⟨⟨k.1, by omega⟩, j⟩)
            (.inr ⟨⟨k.1 + 1, by omega⟩,
              ⟨ringChildOffset q (k.1 + 1) j.1, ringChildOffset_lt_end hq k.1 j.2⟩⟩) := by
          have h := adj_parent_upward hq k
            ⟨ringChildOffset q (k.1 + 1) j.1, ringChildOffset_lt_end hq k.1 j.2⟩
          have hp : (⟨parentIndex q k.1 (ringChildOffset q (k.1 + 1) j.1),
              parentIndex_lt hq k.1 _⟩ : Fin (ringCount q (k.1 + 1))) = j :=
            Fin.ext (parentIndex_ringChildOffset hq k.1 j.1 j.2)
          rw [hp] at h
          exact h
        intro u hu v hv huv
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact absurd rfl huv
        · exact hadj12
        · exact adj_parent_shared hq k j
        · exact hadj12.symm
        · exact absurd rfl huv
        · exact hadj23
        · exact (adj_parent_shared hq k j).symm
        · exact hadj23.symm
        · exact absurd rfl huv
    · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      have hne12 : (Sum.inr ⟨⟨k.1, by omega⟩,
          ⟨parentIndex q k.1 i.1, parentIndex_lt hq k.1 i.1⟩⟩ : HyperbolicDiskVertex q N) ≠
          Sum.inr ⟨⟨k.1 + 1, by omega⟩, i⟩ := by
        intro h
        have hk := (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
        have : k.1 = k.1 + 1 := congrArg Fin.val hk
        omega
      have hne13 : (Sum.inr ⟨⟨k.1, by omega⟩,
          ⟨parentIndex q k.1 i.1, parentIndex_lt hq k.1 i.1⟩⟩ : HyperbolicDiskVertex q N) ≠
          Sum.inr ⟨⟨k.1 + 1, by omega⟩, cyclicNext (ringCount_pos hq (k.1 + 2)) i⟩ := by
        intro h
        have hk := (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
        have : k.1 = k.1 + 1 := congrArg Fin.val hk
        omega
      have hne23 : (Sum.inr ⟨⟨k.1 + 1, by omega⟩, i⟩ : HyperbolicDiskVertex q N) ≠
          Sum.inr ⟨⟨k.1 + 1, by omega⟩, cyclicNext (ringCount_pos hq (k.1 + 2)) i⟩ := by
        intro h
        have hi : i = cyclicNext _ i := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
        exact cyclicNext_ne_self h2_2 i hi.symm
      refine ⟨?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
          Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
      · intro u hu v hv huv
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact absurd rfl huv
        · exact adj_parent_upward hq k i
        · exact adj_parent_cyclicNext hq k i
        · exact (adj_parent_upward hq k i).symm
        · exact absurd rfl huv
        · exact adj_ring_next hq ⟨k.1 + 1, by omega⟩ i
        · exact (adj_parent_cyclicNext hq k i).symm
        · exact (adj_ring_next hq ⟨k.1 + 1, by omega⟩ i).symm
        · exact absurd rfl huv

private lemma eq_of_pair_mem_cyclic {r : ℕ} (hr : 3 ≤ r) {i i' : Fin r}
    (hi : i = i' ∨ i = cyclicNext (by omega) i')
    (hnext : cyclicNext (by omega) i = i' ∨
      cyclicNext (by omega) i = cyclicNext (by omega) i') :
    i = i' := by
  rcases hi with rfl | rfl
  · rfl
  · rcases hnext with h1 | h2
    · have h1' := congrArg (cyclicPrev (by omega)) h1
      rw [cyclicPrev_cyclicNext] at h1'
      exact absurd h1' (cyclicNext_ne_cyclicPrev hr i')
    · exact cyclicNext_inj (by omega) h2

private lemma eq_cyclicNext_of_pair_mem_prev {r : ℕ} (hr : 3 ≤ r) {i j : Fin r}
    (hi : i = cyclicPrev (by omega) j ∨ i = j)
    (hnext : cyclicNext (by omega) i = cyclicPrev (by omega) j ∨
      cyclicNext (by omega) i = j) :
    j = cyclicNext (by omega) i := by
  have h1 : i = cyclicPrev (by omega) j :=
    eq_of_pair_mem_cyclic hr (i' := cyclicPrev (by omega) j)
      (hi.imp_right fun h ↦ by rw [cyclicNext_cyclicPrev (by omega)]; exact h)
      (hnext.imp_right fun h ↦ by rw [cyclicNext_cyclicPrev (by omega)]; exact h)
  rw [h1, cyclicNext_cyclicPrev (by omega)]

private def vRing {q N : ℕ} : HyperbolicDiskVertex q N → ℕ
  | .inl () => 0
  | .inr ⟨k, _⟩ => k.1 + 1

private def vIdx {q N : ℕ} : HyperbolicDiskVertex q N → ℕ
  | .inl () => 0
  | .inr ⟨_, i⟩ => i.1

private lemma inr_eq_iff {q N : ℕ} {a b : Fin N}
    {ia : Fin (ringCount q (a.1 + 1))} {ib : Fin (ringCount q (b.1 + 1))} :
    (Sum.inr ⟨a, ia⟩ : HyperbolicDiskVertex q N) = Sum.inr ⟨b, ib⟩ ↔
      a.1 = b.1 ∧ ia.1 = ib.1 :=
  ⟨fun h ↦ ⟨Nat.succ.inj (congrArg vRing h), congrArg vIdx h⟩,
    fun ⟨ha, hi⟩ ↦ inr_eq_of_val (Fin.ext ha) hi⟩

private lemma ringChildOffset_parentIndex_le' {q : ℕ} (hq : 7 ≤ q) (k i : ℕ) :
    ringChildOffset q (k + 1) (parentIndex q k i) ≤ i := by
  have hpos := ringCount_pos hq (k + 1)
  rw [parentIndex_def]
  simp only [hpos, ↓reduceDIte]
  have hmem := Finset.max'_mem
    ((Finset.range (ringCount q (k + 1))).filter (fun j ↦ ringChildOffset q (k + 1) j ≤ i))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos, by simp [ringChildOffset_zero]⟩⟩
  exact (Finset.mem_filter.mp hmem).2

private lemma lt_ringChildOffset_parentIndex_succ' {q : ℕ} (hq : 7 ≤ q) (k : ℕ) {i : ℕ}
    (hi : i < ringCount q (k + 2)) :
    i < ringChildOffset q (k + 1) (parentIndex q k i + 1) := by
  by_contra hle
  push Not at hle
  have hjlt := parentIndex_lt hq k i
  by_cases hlast : parentIndex q k i + 1 = ringCount q (k + 1)
  · rw [hlast, ringChildOffset_end hq k] at hle
    omega
  · have hpos := ringCount_pos hq (k + 1)
    have hmem : parentIndex q k i + 1 ∈
        (Finset.range (ringCount q (k + 1))).filter (fun j ↦ ringChildOffset q (k + 1) j ≤ i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
    have hmax : parentIndex q k i + 1 ≤ parentIndex q k i := by
      rw [parentIndex_def] at hmem ⊢
      simp only [hpos, ↓reduceDIte] at hmem ⊢
      exact Finset.le_max' _ _ hmem
    omega

private lemma cyclicPrev_val_of_pos {r : ℕ} (hr : 0 < r) {i : Fin r} (hi : 0 < i.1) :
    (cyclicPrev hr i).1 = i.1 - 1 := by
  rw [cyclicPrev_val]
  have hilt : i.1 < r := i.2
  have hsum : i.1 + (r - 1) = r + (i.1 - 1) := by omega
  rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma cyclicPrev_val_zero {r : ℕ} (hr : 0 < r) {i : Fin r} (hi : i.1 = 0) :
    (cyclicPrev hr i).1 = r - 1 := by
  rw [cyclicPrev_val, hi, zero_add, Nat.mod_eq_of_lt (by omega)]

private lemma parentIndex_cyclicPrev_ringChildOffset {q : ℕ} (hq : 7 ≤ q) (k : ℕ)
    (j : Fin (ringCount q (k + 1))) :
    parentIndex q k (cyclicPrev (ringCount_pos hq (k + 2))
      ⟨ringChildOffset q (k + 1) j.1, ringChildOffset_lt_end hq k j.2⟩).1 =
      (cyclicPrev (ringCount_pos hq (k + 1)) j).1 := by
  have hr1 : 0 < ringCount q (k + 1) := ringCount_pos hq (k + 1)
  have hr2 : 0 < ringCount q (k + 2) := ringCount_pos hq (k + 2)
  let off : Fin (ringCount q (k + 2)) :=
    ⟨ringChildOffset q (k + 1) j.1, ringChildOffset_lt_end hq k j.2⟩
  by_cases hj0 : j.1 = 0
  · have hoff0 : off.1 = 0 := by dsimp [off]; rw [hj0, ringChildOffset_zero]
    rw [cyclicPrev_val_zero hr2 hoff0, cyclicPrev_val_zero hr1 hj0]
    have hstep := ringChildOffset_lt_next hq k (ringCount q (k + 1) - 1)
    have hend : ringCount q (k + 1) - 1 + 1 = ringCount q (k + 1) := by omega
    rw [hend, ringChildOffset_end hq k] at hstep
    exact parentIndex_eq_of_mem hq k (ringCount q (k + 1) - 1) (ringCount q (k + 2) - 1)
      (by omega) (by omega) (by rw [hend, ringChildOffset_end hq k]; omega)
  · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
    have h1 : ringChildOffset q (k + 1) 0 + 2 ≤ ringChildOffset q (k + 1) 1 :=
      ringChildOffset_lt_next hq k 0
    have hmono : ringChildOffset q (k + 1) 1 ≤ ringChildOffset q (k + 1) j.1 :=
      ringChildOffset_mono q (k + 1) hjpos
    have hoff_pos : 0 < off.1 := by dsimp [off]; omega
    rw [cyclicPrev_val_of_pos hr2 hoff_pos, cyclicPrev_val_of_pos hr1 hjpos]
    have hstep := ringChildOffset_lt_next hq k (j.1 - 1)
    have hpred : j.1 - 1 + 1 = j.1 := by omega
    rw [hpred] at hstep
    have hoff_val : off.1 = ringChildOffset q (k + 1) j.1 := rfl
    exact parentIndex_eq_of_mem hq k (j.1 - 1) (off.1 - 1) (by omega) (by omega)
      (by rw [hpred, ← hoff_val]; omega)

private lemma parentIndex_cyclicPrev_eq_of_ne {q : ℕ} (hq : 7 ≤ q) (k : ℕ)
    (i : Fin (ringCount q (k + 2)))
    (hne : i.1 ≠ ringChildOffset q (k + 1) (parentIndex q k i.1)) :
    parentIndex q k (cyclicPrev (ringCount_pos hq (k + 2)) i).1 = parentIndex q k i.1 := by
  have hr2 : 0 < ringCount q (k + 2) := ringCount_pos hq (k + 2)
  have hlo := ringChildOffset_parentIndex_le' hq k i.1
  have hhi := lt_ringChildOffset_parentIndex_succ' hq k i.2
  have hlt := parentIndex_lt hq k i.1
  have hipos : 0 < i.1 := by omega
  rw [cyclicPrev_val_of_pos hr2 hipos]
  exact parentIndex_eq_of_mem hq k (parentIndex q k i.1) (i.1 - 1) hlt (by omega) (by omega)

private lemma mem_centralDiskFaces_ring_zero {q N : ℕ} {hq : 7 ≤ q} {hN : 1 ≤ N}
    {t : Finset (HyperbolicDiskVertex q N)} (ht : t ∈ centralDiskFaces (N := N) hq hN)
    {k : Fin N} {i : Fin (ringCount q (k.1 + 1))}
    (hmem : (Sum.inr ⟨k, i⟩ : HyperbolicDiskVertex q N) ∈ t) : k.1 = 0 := by
  rw [centralDiskFaces_def] at ht
  rcases Finset.mem_image.mp ht with ⟨i', _, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or, inr_eq_iff]
    at hmem
  rcases hmem with ⟨hk, _⟩ | ⟨hk, _⟩ <;> exact hk

private lemma mem_downwardStepFaces_ring {q N : ℕ} {hq : 7 ≤ q} {m : Fin (N - 1)}
    {t : Finset (HyperbolicDiskVertex q N)} (ht : t ∈ downwardStepFaces (N := N) hq m)
    {x : HyperbolicDiskVertex q N} (hx : x ∈ t) :
    ∃ k i, x = Sum.inr ⟨k, i⟩ ∧ (k.1 = m.1 ∨ k.1 = m.1 + 1) := by
  rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> first | exact ⟨_, _, rfl, Or.inl rfl⟩ | exact ⟨_, _, rfl,
    Or.inr rfl⟩

private lemma mem_upwardStepFaces_ring {q N : ℕ} {hq : 7 ≤ q} {m : Fin (N - 1)}
    {t : Finset (HyperbolicDiskVertex q N)} (ht : t ∈ upwardStepFaces (N := N) hq m)
    {x : HyperbolicDiskVertex q N} (hx : x ∈ t) :
    ∃ k i, x = Sum.inr ⟨k, i⟩ ∧ (k.1 = m.1 ∨ k.1 = m.1 + 1) := by
  rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> first | exact ⟨_, _, rfl, Or.inl rfl⟩ | exact ⟨_, _, rfl,
    Or.inr rfl⟩

private lemma card_filter_sym2_eq_two {α : Type*} (S : Finset (Finset α))
    (u v : α) [DecidablePred (fun t : Finset α ↦ ∀ x ∈ s(u, v), x ∈ t)]
    {a b : Finset α} (ha : a ∈ S) (hua : u ∈ a) (hva : v ∈ a)
    (hb : b ∈ S) (hub : u ∈ b) (hvb : v ∈ b) (hne : a ≠ b)
    (huniq : ∀ t ∈ S, u ∈ t → v ∈ t → t = a ∨ t = b) :
    (S.filter (fun t ↦ ∀ x ∈ s(u, v), x ∈ t)).card = 2 := by
  have hfilt : S.filter (fun t ↦ ∀ x ∈ s(u, v), x ∈ t) =
      Finset.cons a {b} (by rw [Finset.mem_singleton]; exact hne) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_cons, Finset.mem_singleton]
    constructor
    · rintro ⟨ht, hsub⟩
      exact huniq t ht (hsub _ (by rw [Sym2.mem_iff]; exact Or.inl rfl))
        (hsub _ (by rw [Sym2.mem_iff]; exact Or.inr rfl))
    · rintro (rfl | rfl)
      · exact ⟨ha, fun x hx ↦ by
          rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption⟩
      · exact ⟨hb, fun x hx ↦ by
          rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption⟩
  rw [hfilt, Finset.card_cons, Finset.card_singleton]

private lemma radialDiskEdges_incidence {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    {e : Sym2 (HyperbolicDiskVertex q N)} (he : e ∈ radialDiskEdges (N := N) hq hN) :
    ((hyperbolicDiskFaces (N := N) hq hN).filter (fun t ↦ ∀ x ∈ e, x ∈ t)).card =
      if e ∈ hyperbolicDiskBoundary (N := N) hq hN then 1 else 2 := by
  rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
  have hnot_bdry :
      s(Sum.inl (), Sum.inr ⟨⟨0, hN⟩, i⟩) ∉ hyperbolicDiskBoundary (N := N) hq hN := by
    intro hbd; rcases Finset.mem_image.mp hbd with ⟨_, _, hi'⟩
    rw [Sym2.eq_iff] at hi'; rcases hi' with ⟨h1, _⟩ | ⟨_, h1⟩ <;> cases h1
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_bdry)]
  let r₁ := ringCount q 1
  let hr₁ : 0 < r₁ := ringCount_pos hq 1
  have hr₁_3 : 3 ≤ r₁ := Nat.le_trans (by decide) (ringCount_ge_seven hq 0)
  let t₁ : Finset (HyperbolicDiskVertex q N) :=
    {Sum.inl (), Sum.inr ⟨⟨0, hN⟩, i⟩, Sum.inr ⟨⟨0, hN⟩, cyclicNext hr₁ i⟩}
  let t₂ : Finset (HyperbolicDiskVertex q N) :=
    {Sum.inl (), Sum.inr ⟨⟨0, hN⟩, cyclicPrev hr₁ i⟩, Sum.inr ⟨⟨0, hN⟩, i⟩}
  have ht₁_mem : t₁ ∈ hyperbolicDiskFaces (N := N) hq hN := by
    rw [hyperbolicDiskFaces_def]; apply Finset.mem_union_left; rw [centralDiskFaces_def]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have ht₂_mem : t₂ ∈ hyperbolicDiskFaces (N := N) hq hN := by
    rw [hyperbolicDiskFaces_def]; apply Finset.mem_union_left; rw [centralDiskFaces_def]
    refine Finset.mem_image.mpr ⟨cyclicPrev hr₁ i, Finset.mem_univ _, ?_⟩
    simp only [t₂, cyclicNext_cyclicPrev]
  have hne : t₁ ≠ t₂ := by
    intro heq
    have hmem : (Sum.inr ⟨⟨0, hN⟩, cyclicNext hr₁ i⟩ : HyperbolicDiskVertex q N) ∈ t₂ := by
      rw [← heq]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simp only [t₂, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
      inr_eq_iff, true_and] at hmem
    rcases hmem with h1 | h2
    · exact absurd (Fin.ext h1) (cyclicNext_ne_cyclicPrev hr₁_3 i)
    · exact absurd (Fin.ext h2) (cyclicNext_ne_self (by omega) i)
  have hfilt : (hyperbolicDiskFaces (N := N) hq hN).filter
      (fun t ↦ ∀ x ∈ s(Sum.inl (), Sum.inr ⟨⟨0, hN⟩, i⟩), x ∈ t) = {t₁, t₂} := by
    ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ht, hsub⟩
      have hinl : (Sum.inl () : HyperbolicDiskVertex q N) ∈ t :=
        hsub _ (by rw [Sym2.mem_iff]; exact Or.inl rfl)
      have hinr : (Sum.inr ⟨⟨0, hN⟩, i⟩ : HyperbolicDiskVertex q N) ∈ t :=
        hsub _ (by rw [Sym2.mem_iff]; exact Or.inr rfl)
      rw [hyperbolicDiskFaces_def] at ht
      rcases Finset.mem_union.mp ht with hc | hs
      · rw [centralDiskFaces_def] at hc
        rcases Finset.mem_image.mp hc with ⟨i', _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
          inr_eq_iff, true_and] at hinr
        rcases hinr with hi_eq | hi_eq
        · have : i = i' := Fin.ext hi_eq; subst this; exact Or.inl rfl
        · have hi' : i' = cyclicPrev hr₁ i := by
            rw [Fin.ext hi_eq, cyclicPrev_cyclicNext hr₁]
          subst hi'; right; simp only [t₂, cyclicNext_cyclicPrev]
      · rcases Finset.mem_biUnion.mp hs with ⟨m, _, hm⟩
        rcases Finset.mem_union.mp hm with hd | hu
        · obtain ⟨_, _, habs, _⟩ := mem_downwardStepFaces_ring hd hinl; cases habs
        · obtain ⟨_, _, habs, _⟩ := mem_upwardStepFaces_ring hu hinl; cases habs
    · rintro (rfl | rfl)
      · exact ⟨ht₁_mem, fun x hx ↦ by
          rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;>
            [exact Finset.mem_insert_self _ _;
             exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)]⟩
      · exact ⟨ht₂_mem, fun x hx ↦ by
          rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;>
            [exact Finset.mem_insert_self _ _;
             exact Finset.mem_insert_of_mem
               (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]⟩
  rw [hfilt, Finset.card_pair hne]

private def ringRimInnerFace {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) : Finset (HyperbolicDiskVertex q N) :=
  match k with
  | ⟨0, _⟩ =>
      let hr₁ := ringCount_pos hq 1
      {Sum.inl (), Sum.inr ⟨⟨0, hN⟩, i⟩, Sum.inr ⟨⟨0, hN⟩, cyclicNext hr₁ i⟩}
  | ⟨d + 1, hk⟩ =>
      let hr := ringCount_pos hq (d + 2)
      {Sum.inr ⟨⟨d, by omega⟩, ⟨parentIndex q d i.1, parentIndex_lt hq d i.1⟩⟩,
        Sum.inr ⟨⟨d + 1, hk⟩, i⟩, Sum.inr ⟨⟨d + 1, hk⟩, cyclicNext hr i⟩}

private lemma ringRimInnerFace_spec {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) :
    let hr := ringCount_pos hq (k.1 + 1)
    let u : HyperbolicDiskVertex q N := .inr ⟨k, i⟩
    let v : HyperbolicDiskVertex q N := .inr ⟨k, cyclicNext hr i⟩
    ringRimInnerFace hq hN k i ∈ hyperbolicDiskFaces (N := N) hq hN ∧
      u ∈ ringRimInnerFace hq hN k i ∧ v ∈ ringRimInnerFace hq hN k i ∧
      (∀ x ∈ ringRimInnerFace hq hN k i,
        match x with | .inl () => True | .inr ⟨k', _⟩ => k'.1 ≤ k.1) ∧
      (∀ t ∈ centralDiskFaces (N := N) hq hN, u ∈ t → v ∈ t →
        t = ringRimInnerFace hq hN k i) ∧
      (∀ m : Fin (N - 1), ∀ t ∈ upwardStepFaces (N := N) hq m, u ∈ t → v ∈ t →
        t = ringRimInnerFace hq hN k i) := by
  have hr3 : 3 ≤ ringCount q (k.1 + 1) := Nat.le_trans (by decide) (ringCount_ge_seven hq k.1)
  rcases k with ⟨_ | d, hk⟩
  · dsimp only
    refine ⟨?_, by simp [ringRimInnerFace], by simp [ringRimInnerFace], ?_, ?_, ?_⟩
    · rw [hyperbolicDiskFaces_def]; apply Finset.mem_union_left; rw [centralDiskFaces_def]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · intro x hx
      simp only [ringRimInnerFace, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> trivial
    · intro t ht hu hv
      rw [centralDiskFaces_def] at ht
      rcases Finset.mem_image.mp ht with ⟨i', _, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
        inr_eq_iff, true_and] at hu hv
      have hii' : i = i' := eq_of_pair_mem_cyclic hr3 (hu.imp Fin.ext Fin.ext)
        (hv.imp Fin.ext Fin.ext)
      subst hii'; rfl
    · intro m t ht hu hv
      exfalso
      rcases Finset.mem_image.mp ht with ⟨i', _, rfl⟩
      have huv : (Sum.inr ⟨⟨0, hk⟩, i⟩ : HyperbolicDiskVertex q N) ≠
          Sum.inr ⟨⟨0, hk⟩, cyclicNext (ringCount_pos hq 1) i⟩ := fun h ↦
        cyclicNext_ne_self (by omega) i (Fin.ext (inr_eq_iff.mp h).2.symm)
      simp only [Finset.mem_insert, Finset.mem_singleton, inr_eq_iff] at hu hv
      rcases hu with ⟨_, hi1⟩ | ⟨hm1, _⟩ | ⟨hm1, _⟩
      · rcases hv with ⟨_, hi2⟩ | ⟨hm1, _⟩ | ⟨hm1, _⟩
        · exact huv (inr_eq_of_val rfl (hi1.trans hi2.symm))
        · omega
        · omega
      · omega
      · omega
  · dsimp only
    refine ⟨?_, by simp [ringRimInnerFace], by simp [ringRimInnerFace], ?_, ?_, ?_⟩
    · rw [hyperbolicDiskFaces_def]; apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨⟨d, by omega⟩, Finset.mem_univ _,
        Finset.mem_union_right _ ?_⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · intro x hx
      simp only [ringRimInnerFace, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> dsimp <;> omega
    · intro t ht hu _
      have hz := mem_centralDiskFaces_ring_zero ht hu
      dsimp only at hz; omega
    · intro m t ht hu hv
      rcases Finset.mem_image.mp ht with ⟨i', _, rfl⟩
      have huv : (Sum.inr ⟨⟨d + 1, hk⟩, i⟩ : HyperbolicDiskVertex q N) ≠
          Sum.inr ⟨⟨d + 1, hk⟩, cyclicNext (ringCount_pos hq (d + 2)) i⟩ := fun h ↦
        cyclicNext_ne_self (by omega) i (Fin.ext (inr_eq_iff.mp h).2.symm)
      have hm_eq : m = ⟨d, by omega⟩ := by
        simp only [Finset.mem_insert, Finset.mem_singleton, inr_eq_iff, Fin.val_mk] at hu hv
        rcases hu with ⟨_, hi1⟩ | ⟨hm1, _⟩ | ⟨hm1, _⟩
        · rcases hv with ⟨_, hi2⟩ | ⟨hm1, _⟩ | ⟨hm1, _⟩
          · exact False.elim (huv (inr_eq_of_val rfl (hi1.trans hi2.symm)))
          · exact Fin.ext (by dsimp; omega)
          · exact Fin.ext (by dsimp; omega)
        · exact Fin.ext (by dsimp; omega)
        · exact Fin.ext (by dsimp; omega)
      subst m
      simp only [Finset.mem_insert, Finset.mem_singleton, inr_eq_iff, Fin.val_mk] at hu hv
      rcases hu with ⟨habs, _⟩ | hu'
      · omega
      rcases hv with ⟨habs, _⟩ | hv'
      · omega
      have hii' : i = i' := eq_of_pair_mem_cyclic hr3
        (hu'.imp (fun ⟨_, h⟩ ↦ Fin.ext h) (fun ⟨_, h⟩ ↦ Fin.ext h))
        (hv'.imp (fun ⟨_, h⟩ ↦ Fin.ext h) (fun ⟨_, h⟩ ↦ Fin.ext h))
      subst hii'; rfl

private lemma ringRim_downward_none_of_last {q N : ℕ} (hq : 7 ≤ q) {k : Fin N}
    (hlast : k.1 + 1 = N) (i : Fin (ringCount q (k.1 + 1))) (m : Fin (N - 1))
    {t : Finset (HyperbolicDiskVertex q N)} (ht : t ∈ downwardStepFaces (N := N) hq m)
    (hu : (Sum.inr ⟨k, i⟩ : HyperbolicDiskVertex q N) ∈ t)
    (hv : (Sum.inr ⟨k, cyclicNext (ringCount_pos hq (k.1 + 1)) i⟩ :
      HyperbolicDiskVertex q N) ∈ t) : False := by
  have hr2 : 2 ≤ ringCount q (k.1 + 1) := Nat.le_trans (by decide) (ringCount_ge_seven hq k.1)
  have huv : (Sum.inr ⟨k, i⟩ : HyperbolicDiskVertex q N) ≠
      Sum.inr ⟨k, cyclicNext (ringCount_pos hq (k.1 + 1)) i⟩ := fun h ↦
    cyclicNext_ne_self hr2 i (Fin.ext (inr_eq_iff.mp h).2.symm)
  rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, inr_eq_iff, Fin.val_mk] at hu hv
  have hm_lt := m.2
  rcases hu with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, hi1⟩
  · omega
  · omega
  · rcases hv with ⟨hm', _⟩ | ⟨hm', _⟩ | ⟨hm', hi2⟩
    · omega
    · omega
    · exact huv (inr_eq_of_val rfl (hi1.trans hi2.symm))

private lemma ringRimEdges_incidence {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    {k : Fin N} {e : Sym2 (HyperbolicDiskVertex q N)}
    (he : e ∈ ringRimEdges (N := N) hq k) :
    ((hyperbolicDiskFaces (N := N) hq hN).filter (fun t ↦ ∀ x ∈ e, x ∈ t)).card =
      if e ∈ hyperbolicDiskBoundary (N := N) hq hN then 1 else 2 := by
  rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
  have hr3 : 3 ≤ ringCount q (k.1 + 1) := Nat.le_trans (by decide) (ringCount_ge_seven hq k.1)
  let hr := ringCount_pos hq (k.1 + 1)
  let u : HyperbolicDiskVertex q N := .inr ⟨k, i⟩
  let v : HyperbolicDiskVertex q N := .inr ⟨k, cyclicNext hr i⟩
  have huv : u ≠ v := fun h ↦ cyclicNext_ne_self (by omega) i (Fin.ext (inr_eq_iff.mp h).2.symm)
  have hinner := ringRimInnerFace_spec hq hN k i
  let tIn := ringRimInnerFace hq hN k i
  by_cases hlast : k.1 + 1 = N
  · have hbdry : s(u, v) ∈ hyperbolicDiskBoundary (N := N) hq hN := by
      change s(u, v) ∈ ringRimEdges hq ⟨N - 1, by omega⟩
      have hk_last : (⟨N - 1, by omega⟩ : Fin N) = k := Fin.ext (by dsimp; omega)
      rw [hk_last]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hbdry hn)]
    have hfilt : (hyperbolicDiskFaces (N := N) hq hN).filter
        (fun t ↦ ∀ x ∈ s(u, v), x ∈ t) = {tIn} := by
      ext t; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, hsub⟩
        have hu : u ∈ t := hsub _ (by simp)
        have hv : v ∈ t := hsub _ (by simp)
        rw [hyperbolicDiskFaces_def] at ht
        rcases Finset.mem_union.mp ht with hc | hs
        · exact hinner.2.2.2.2.1 t hc hu hv
        · rcases Finset.mem_biUnion.mp hs with ⟨m, _, hm⟩
          rcases Finset.mem_union.mp hm with hd | hu_step
          · exact False.elim (ringRim_downward_none_of_last hq hlast i m hd hu hv)
          · exact hinner.2.2.2.2.2 m t hu_step hu hv
      · rintro rfl
        exact ⟨hinner.1, fun x hx ↦ by
          rw [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl <;> [exact hinner.2.1; exact hinner.2.2.1]⟩
    rw [hfilt, Finset.card_singleton]
  · have hkne : k ≠ ⟨N - 1, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      exact hlast (by omega)
    have hnot_bdry : s(u, v) ∉ hyperbolicDiskBoundary (N := N) hq hN := by
      change s(u, v) ∉ ringRimEdges hq ⟨N - 1, by omega⟩
      exact Finset.disjoint_left.mp (disjoint_ringRimEdges hq hkne)
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot_bdry)]
    let m₀ : Fin (N - 1) := ⟨k.1, by omega⟩
    let j₀ : Fin (ringCount q (k.1 + 1)) := cyclicNext hr i
    let tOut : Finset (HyperbolicDiskVertex q N) :=
      {Sum.inr ⟨⟨m₀.1, by omega⟩, cyclicPrev hr j₀⟩, Sum.inr ⟨⟨m₀.1, by omega⟩, j₀⟩,
        Sum.inr ⟨⟨m₀.1 + 1, by omega⟩,
          ⟨ringChildOffset q (m₀.1 + 1) j₀.1, ringChildOffset_lt_end hq m₀.1 j₀.2⟩⟩}
    have htOut_mem : tOut ∈ hyperbolicDiskFaces (N := N) hq hN := by
      rw [hyperbolicDiskFaces_def]; apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨m₀, Finset.mem_univ _, Finset.mem_union_left _ ?_⟩
      exact Finset.mem_image.mpr ⟨j₀, Finset.mem_univ _, rfl⟩
    have hu_out : u ∈ tOut := by
      have hu_eq : (Sum.inr ⟨⟨m₀.1, by omega⟩, cyclicPrev hr j₀⟩ :
          HyperbolicDiskVertex q N) = u := by
        dsimp only [j₀, u]; rw [cyclicPrev_cyclicNext hr]
      rw [← hu_eq]; exact Finset.mem_insert_self _ _
    have hv_out : v ∈ tOut := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hne : tIn ≠ tOut := by
      intro heq
      have hmem : (Sum.inr ⟨⟨m₀.1 + 1, by omega⟩,
          ⟨ringChildOffset q (m₀.1 + 1) j₀.1, ringChildOffset_lt_end hq m₀.1 j₀.2⟩⟩ :
          HyperbolicDiskVertex q N) ∈ tIn := by
        rw [heq]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hle := hinner.2.2.2.1 _ hmem; dsimp [m₀] at hle; omega
    refine card_filter_sym2_eq_two _ u v hinner.1 hinner.2.1 hinner.2.2.1
      htOut_mem hu_out hv_out hne fun t ht hu hv ↦ ?_
    rw [hyperbolicDiskFaces_def] at ht
    rcases Finset.mem_union.mp ht with hc | hs
    · exact Or.inl (hinner.2.2.2.2.1 t hc hu hv)
    · rcases Finset.mem_biUnion.mp hs with ⟨m, _, hm⟩
      rcases Finset.mem_union.mp hm with hd | hu_step
      · right
        rcases Finset.mem_image.mp hd with ⟨j, _, rfl⟩
        have hm_eq : m = m₀ := by
          simp only [u, v, Finset.mem_insert, Finset.mem_singleton, inr_eq_iff,
            Fin.val_mk] at hu hv
          rcases hu with ⟨hm1, _⟩ | ⟨hm1, _⟩ | ⟨hm1, hi1⟩
          · exact Fin.ext hm1.symm
          · exact Fin.ext hm1.symm
          · rcases hv with ⟨hm2, _⟩ | ⟨hm2, _⟩ | ⟨hm2, hi2⟩
            · exact Fin.ext hm2.symm
            · exact Fin.ext hm2.symm
            · exact False.elim (huv (inr_eq_of_val rfl (hi1.trans hi2.symm)))
        subst m
        simp only [u, v, Finset.mem_insert, Finset.mem_singleton, inr_eq_iff,
          Fin.val_mk] at hu hv
        have hu_fin : i = cyclicPrev hr j ∨ i = j := by
          rcases hu with ⟨_, hi1⟩ | ⟨_, hi1⟩ | ⟨habs, _⟩
          · exact Or.inl (Fin.ext hi1)
          · exact Or.inr (Fin.ext hi1)
          · dsimp only [m₀] at habs; omega
        have hv_fin : cyclicNext hr i = cyclicPrev hr j ∨ cyclicNext hr i = j := by
          rcases hv with ⟨_, hi2⟩ | ⟨_, hi2⟩ | ⟨habs, _⟩
          · exact Or.inl (Fin.ext hi2)
          · exact Or.inr (Fin.ext hi2)
          · dsimp only [m₀] at habs; omega
        have hj : j = j₀ := eq_cyclicNext_of_pair_mem_prev hr3 hu_fin hv_fin
        subst hj; rfl
      · exact Or.inl (hinner.2.2.2.2.2 m t hu_step hu hv)

private def downwardFace {q N : ℕ} (hq : 7 ≤ q) (k : Fin (N - 1))
    (j : Fin (ringCount q (k.1 + 1))) : Finset (HyperbolicDiskVertex q N) :=
  let hr₁ := ringCount_pos hq (k.1 + 1)
  {Sum.inr ⟨⟨k.1, by omega⟩, cyclicPrev hr₁ j⟩, Sum.inr ⟨⟨k.1, by omega⟩, j⟩,
    Sum.inr ⟨⟨k.1 + 1, by omega⟩,
      ⟨ringChildOffset q (k.1 + 1) j.1, ringChildOffset_lt_end hq k.1 j.2⟩⟩}

private def upwardFace {q N : ℕ} (hq : 7 ≤ q) (k : Fin (N - 1))
    (i : Fin (ringCount q (k.1 + 2))) : Finset (HyperbolicDiskVertex q N) :=
  let hr₂ := ringCount_pos hq (k.1 + 2)
  {Sum.inr ⟨⟨k.1, by omega⟩, ⟨parentIndex q k.1 i.1, parentIndex_lt hq k.1 i.1⟩⟩,
    Sum.inr ⟨⟨k.1 + 1, by omega⟩, i⟩, Sum.inr ⟨⟨k.1 + 1, by omega⟩, cyclicNext hr₂ i⟩}

private lemma downwardFace_mem_faces {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) (k : Fin (N - 1))
    (j : Fin (ringCount q (k.1 + 1))) :
    downwardFace (N := N) hq k j ∈ hyperbolicDiskFaces (N := N) hq hN := by
  rw [hyperbolicDiskFaces_def]; apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_union_left _ ?_⟩
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

private lemma upwardFace_mem_faces {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) (k : Fin (N - 1))
    (i : Fin (ringCount q (k.1 + 2))) :
    upwardFace (N := N) hq k i ∈ hyperbolicDiskFaces (N := N) hq hN := by
  rw [hyperbolicDiskFaces_def]; apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_union_right _ ?_⟩
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private lemma spoke_not_mem_boundary {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) (k : Fin (N - 1))
    (j : Fin (ringCount q (k.1 + 1))) (i : Fin (ringCount q (k.1 + 2))) :
    s(Sum.inr ⟨⟨k.1, by omega⟩, j⟩, Sum.inr ⟨⟨k.1 + 1, by omega⟩, i⟩) ∉
      hyperbolicDiskBoundary (N := N) hq hN := by
  intro hbd
  rcases Finset.mem_image.mp hbd with ⟨i', _, hi'⟩
  rw [Sym2.eq_iff] at hi'; have hk_lt := k.2
  rcases hi' with ⟨h1, _⟩ | ⟨_, h2⟩
  · have hk := (inr_eq_iff.mp h1).1; dsimp at hk; omega
  · have hk := (inr_eq_iff.mp h2).1; dsimp at hk; omega

private lemma downwardStepFaces_mem_of_spoke {q N : ℕ} (hq : 7 ≤ q) {k m : Fin (N - 1)}
    {j₀ : Fin (ringCount q (k.1 + 1))} {i₀ : Fin (ringCount q (k.1 + 2))}
    {t : Finset (HyperbolicDiskVertex q N)} (ht : t ∈ downwardStepFaces (N := N) hq m)
    (hu : (Sum.inr ⟨⟨k.1, by omega⟩, j₀⟩ : HyperbolicDiskVertex q N) ∈ t)
    (hv : (Sum.inr ⟨⟨k.1 + 1, by omega⟩, i₀⟩ : HyperbolicDiskVertex q N) ∈ t) :
    ∃ j : Fin (ringCount q (k.1 + 1)), t = downwardFace hq k j ∧
      i₀.1 = ringChildOffset q (k.1 + 1) j.1 := by
  obtain ⟨_, _, h1, _⟩ := mem_downwardStepFaces_ring ht hu
  obtain ⟨_, _, h2, _⟩ := mem_downwardStepFaces_ring ht hv
  have hm_eq : m = k := Fin.ext (by
    have ha := (inr_eq_iff.mp h1).1; have hb := (inr_eq_iff.mp h2).1; dsimp at ha hb; omega)
  subst m
  rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, inr_eq_iff] at hv
  rcases hv with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hi_eq⟩ <;> [omega; omega; exact ⟨j, rfl, hi_eq⟩]

private lemma upwardStepFaces_mem_of_spoke {q N : ℕ} (hq : 7 ≤ q) {k m : Fin (N - 1)}
    {j₀ : Fin (ringCount q (k.1 + 1))} {i₀ : Fin (ringCount q (k.1 + 2))}
    {t : Finset (HyperbolicDiskVertex q N)} (ht : t ∈ upwardStepFaces (N := N) hq m)
    (hu : (Sum.inr ⟨⟨k.1, by omega⟩, j₀⟩ : HyperbolicDiskVertex q N) ∈ t)
    (hv : (Sum.inr ⟨⟨k.1 + 1, by omega⟩, i₀⟩ : HyperbolicDiskVertex q N) ∈ t) :
    ∃ i : Fin (ringCount q (k.1 + 2)), t = upwardFace hq k i ∧
      (i = i₀ ∨ i = cyclicPrev (ringCount_pos hq (k.1 + 2)) i₀) ∧
      parentIndex q k.1 i.1 = j₀.1 := by
  have hr2 := ringCount_pos hq (k.1 + 2)
  obtain ⟨_, _, h1, _⟩ := mem_upwardStepFaces_ring ht hu
  obtain ⟨_, _, h2, _⟩ := mem_upwardStepFaces_ring ht hv
  have hm_eq : m = k := Fin.ext (by
    have ha := (inr_eq_iff.mp h1).1; have hb := (inr_eq_iff.mp h2).1; dsimp at ha hb; omega)
  subst m
  rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, inr_eq_iff] at hu hv
  have hpar : parentIndex q k.1 i.1 = j₀.1 := by
    rcases hu with ⟨_, hp⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> [exact hp.symm; omega; omega]
  rcases hv with ⟨_, _⟩ | ⟨_, hi⟩ | ⟨_, hi⟩
  · omega
  · exact ⟨i, rfl, Or.inl (Fin.ext hi.symm), hpar⟩
  · refine ⟨i, rfl, Or.inr ?_, hpar⟩
    have hfin : cyclicNext hr2 i = i₀ := Fin.ext hi.symm
    rw [← hfin, cyclicPrev_cyclicNext hr2]

private lemma mem_hyperbolicDiskFaces_of_spoke {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    {k : Fin (N - 1)} {j₀ : Fin (ringCount q (k.1 + 1))} {i₀ : Fin (ringCount q (k.1 + 2))}
    {t : Finset (HyperbolicDiskVertex q N)} (ht : t ∈ hyperbolicDiskFaces (N := N) hq hN)
    (hu : (Sum.inr ⟨⟨k.1, by omega⟩, j₀⟩ : HyperbolicDiskVertex q N) ∈ t)
    (hv : (Sum.inr ⟨⟨k.1 + 1, by omega⟩, i₀⟩ : HyperbolicDiskVertex q N) ∈ t) :
    (∃ j : Fin (ringCount q (k.1 + 1)), t = downwardFace hq k j ∧
        i₀.1 = ringChildOffset q (k.1 + 1) j.1) ∨
      (∃ i : Fin (ringCount q (k.1 + 2)), t = upwardFace hq k i ∧
        (i = i₀ ∨ i = cyclicPrev (ringCount_pos hq (k.1 + 2)) i₀) ∧
        parentIndex q k.1 i.1 = j₀.1) := by
  rw [hyperbolicDiskFaces_def] at ht
  rcases Finset.mem_union.mp ht with hc | hs
  · have hz := mem_centralDiskFaces_ring_zero hc hv; dsimp only at hz; omega
  · rcases Finset.mem_biUnion.mp hs with ⟨_, _, hm⟩
    rcases Finset.mem_union.mp hm with hd | hu_step
    · exact Or.inl (downwardStepFaces_mem_of_spoke hq hd hu hv)
    · exact Or.inr (upwardStepFaces_mem_of_spoke hq hu_step hu hv)

private lemma upwardSpokeEdges_incidence {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    {k : Fin (N - 1)} {e : Sym2 (HyperbolicDiskVertex q N)}
    (he : e ∈ upwardSpokeEdges (N := N) hq k) :
    ((hyperbolicDiskFaces (N := N) hq hN).filter (fun t ↦ ∀ x ∈ e, x ∈ t)).card =
      if e ∈ hyperbolicDiskBoundary (N := N) hq hN then 1 else 2 := by
  rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
  let r₁ := ringCount q (k.1 + 1); let r₂ := ringCount q (k.1 + 2)
  let hr₂ : 0 < r₂ := ringCount_pos hq (k.1 + 2)
  let p : Fin r₁ := ⟨parentIndex q k.1 i.1, parentIndex_lt hq k.1 i.1⟩
  let u : HyperbolicDiskVertex q N := .inr ⟨⟨k.1, by omega⟩, p⟩
  let v : HyperbolicDiskVertex q N := .inr ⟨⟨k.1 + 1, by omega⟩, i⟩
  rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp (spoke_not_mem_boundary hq hN k p i))]
  have hr1_2 : 2 ≤ r₁ := Nat.le_trans (by decide) (ringCount_ge_seven hq k.1)
  have hr2_3 : 3 ≤ r₂ := Nat.le_trans (by decide) (ringCount_ge_seven hq (k.1 + 1))
  have hu_up : u ∈ upwardFace hq k i := Finset.mem_insert_self _ _
  have hv_up : v ∈ upwardFace hq k i := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  by_cases hoff : i.1 = ringChildOffset q (k.1 + 1) p.1
  · have hu_dn : u ∈ downwardFace hq k p := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hv_dn : v ∈ downwardFace hq k p := by
      have hv_eq : (Sum.inr ⟨⟨k.1 + 1, by omega⟩,
          ⟨ringChildOffset q (k.1 + 1) p.1, ringChildOffset_lt_end hq k.1 p.2⟩⟩ :
          HyperbolicDiskVertex q N) = v := inr_eq_of_val rfl hoff.symm
      rw [← hv_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hne : downwardFace (N := N) hq k p ≠ upwardFace (N := N) hq k i := by
      intro heq
      have hmem : (Sum.inr ⟨⟨k.1 + 1, by omega⟩, cyclicNext hr₂ i⟩ :
          HyperbolicDiskVertex q N) ∈ downwardFace (N := N) hq k p := by
        rw [heq]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [downwardFace, Finset.mem_insert, Finset.mem_singleton, inr_eq_iff] at hmem
      rcases hmem with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hi_eq⟩
      · omega
      · omega
      · exact cyclicNext_ne_self (by omega) i (Fin.ext (hi_eq.trans hoff.symm))
    refine card_filter_sym2_eq_two _ u v (downwardFace_mem_faces hq hN k p) hu_dn hv_dn
      (upwardFace_mem_faces hq hN k i) hu_up hv_up hne fun t ht hu hv ↦ ?_
    rcases mem_hyperbolicDiskFaces_of_spoke hq hN ht hu hv with
      ⟨j, rfl, hval⟩ | ⟨_, rfl, hi_or, hpar⟩
    · left; have hj : j = p := Fin.ext (by
        rw [← parentIndex_ringChildOffset hq k.1 j.1 j.2, ← hval])
      subst hj; rfl
    · right; rcases hi_or with rfl | rfl
      · rfl
      · exfalso
        have hi_fin : i = ⟨ringChildOffset q (k.1 + 1) p.1,
            ringChildOffset_lt_end hq k.1 p.2⟩ := Fin.ext hoff
        have hprev := parentIndex_cyclicPrev_ringChildOffset hq k.1 p
        rw [← hi_fin] at hprev; rw [hprev] at hpar
        exact cyclicPrev_ne_self hr1_2 p (Fin.ext hpar)
  · let iPrev : Fin r₂ := cyclicPrev hr₂ i
    have hu_prev : u ∈ upwardFace hq k iPrev := by
      have hp_eq : (⟨parentIndex q k.1 iPrev.1, parentIndex_lt hq k.1 iPrev.1⟩ : Fin r₁) = p :=
        Fin.ext (parentIndex_cyclicPrev_eq_of_ne hq k.1 i hoff)
      have hu_eq : (Sum.inr ⟨⟨k.1, by omega⟩,
          ⟨parentIndex q k.1 iPrev.1, parentIndex_lt hq k.1 iPrev.1⟩⟩ :
          HyperbolicDiskVertex q N) = u := by dsimp only [u]; rw [hp_eq]
      rw [← hu_eq]; exact Finset.mem_insert_self _ _
    have hv_prev : v ∈ upwardFace hq k iPrev := by
      have hv_eq : (Sum.inr ⟨⟨k.1 + 1, by omega⟩, cyclicNext hr₂ iPrev⟩ :
          HyperbolicDiskVertex q N) = v := by dsimp only [iPrev, v]; rw [cyclicNext_cyclicPrev hr₂]
      rw [← hv_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hne : upwardFace (N := N) hq k i ≠ upwardFace (N := N) hq k iPrev := by
      intro heq
      have hmem : (Sum.inr ⟨⟨k.1 + 1, by omega⟩, cyclicNext hr₂ i⟩ :
          HyperbolicDiskVertex q N) ∈ upwardFace (N := N) hq k iPrev := by
        rw [← heq]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [upwardFace, Finset.mem_insert, Finset.mem_singleton, inr_eq_iff] at hmem
      rcases hmem with ⟨_, _⟩ | ⟨_, h1⟩ | ⟨_, h2⟩
      · omega
      · exact absurd (Fin.ext h1) (cyclicNext_ne_cyclicPrev hr2_3 i)
      · have h2' : cyclicNext hr₂ i = i := by
          have h := Fin.ext h2; dsimp only [iPrev] at h
          rw [cyclicNext_cyclicPrev hr₂] at h; exact h
        exact absurd h2' (cyclicNext_ne_self (by omega) i)
    refine card_filter_sym2_eq_two _ u v (upwardFace_mem_faces hq hN k i) hu_up hv_up
      (upwardFace_mem_faces hq hN k iPrev) hu_prev hv_prev hne fun t ht hu hv ↦ ?_
    rcases mem_hyperbolicDiskFaces_of_spoke hq hN ht hu hv with
      ⟨j, _, hval⟩ | ⟨_, rfl, hi_or, _⟩
    · exfalso
      have hj_eq : j.1 = p.1 := by rw [← parentIndex_ringChildOffset hq k.1 j.1 j.2, ← hval]
      exact hoff (hj_eq ▸ hval)
    · rcases hi_or with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma sharedSpokeEdges_incidence {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    {k : Fin (N - 1)} {e : Sym2 (HyperbolicDiskVertex q N)}
    (he : e ∈ sharedSpokeEdges (N := N) hq k) :
    ((hyperbolicDiskFaces (N := N) hq hN).filter (fun t ↦ ∀ x ∈ e, x ∈ t)).card =
      if e ∈ hyperbolicDiskBoundary (N := N) hq hN then 1 else 2 := by
  rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
  let r₁ := ringCount q (k.1 + 1); let hr₁ : 0 < r₁ := ringCount_pos hq (k.1 + 1)
  let r₂ := ringCount q (k.1 + 2); let hr₂ : 0 < r₂ := ringCount_pos hq (k.1 + 2)
  let off_j : Fin r₂ := ⟨ringChildOffset q (k.1 + 1) j.1, ringChildOffset_lt_end hq k.1 j.2⟩
  let u : HyperbolicDiskVertex q N := .inr ⟨⟨k.1, by omega⟩, cyclicPrev hr₁ j⟩
  let v : HyperbolicDiskVertex q N := .inr ⟨⟨k.1 + 1, by omega⟩, off_j⟩
  rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp
    (spoke_not_mem_boundary hq hN k (cyclicPrev hr₁ j) off_j))]
  have hr1_2 : 2 ≤ r₁ := Nat.le_trans (by decide) (ringCount_ge_seven hq k.1)
  have hr2_2 : 2 ≤ r₂ := Nat.le_trans (by decide) (ringCount_ge_seven hq (k.1 + 1))
  let iPrev : Fin r₂ := cyclicPrev hr₂ off_j
  have hu_dn : u ∈ downwardFace hq k j := Finset.mem_insert_self _ _
  have hv_dn : v ∈ downwardFace hq k j :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hu_up : u ∈ upwardFace hq k iPrev := by
    have hpar : (⟨parentIndex q k.1 iPrev.1, parentIndex_lt hq k.1 iPrev.1⟩ : Fin r₁) =
        cyclicPrev hr₁ j := Fin.ext (parentIndex_cyclicPrev_ringChildOffset hq k.1 j)
    have hu_eq : (Sum.inr ⟨⟨k.1, by omega⟩,
        ⟨parentIndex q k.1 iPrev.1, parentIndex_lt hq k.1 iPrev.1⟩⟩ :
        HyperbolicDiskVertex q N) = u := by dsimp only [u]; rw [hpar]
    rw [← hu_eq]; exact Finset.mem_insert_self _ _
  have hv_up : v ∈ upwardFace hq k iPrev := by
    have hv_eq : (Sum.inr ⟨⟨k.1 + 1, by omega⟩, cyclicNext hr₂ iPrev⟩ :
        HyperbolicDiskVertex q N) = v := by dsimp only [iPrev, v]; rw [cyclicNext_cyclicPrev hr₂]
    rw [← hv_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hne : downwardFace (N := N) hq k j ≠ upwardFace (N := N) hq k iPrev := by
    intro heq
    have hmem : (Sum.inr ⟨⟨k.1 + 1, by omega⟩, iPrev⟩ : HyperbolicDiskVertex q N) ∈
        downwardFace (N := N) hq k j := by
      rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    simp only [downwardFace, Finset.mem_insert, Finset.mem_singleton, inr_eq_iff] at hmem
    rcases hmem with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hi_eq⟩
    · omega
    · omega
    · exact absurd (Fin.ext hi_eq) (cyclicPrev_ne_self hr2_2 off_j)
  refine card_filter_sym2_eq_two _ u v (downwardFace_mem_faces hq hN k j) hu_dn hv_dn
    (upwardFace_mem_faces hq hN k iPrev) hu_up hv_up hne fun t ht hu hv ↦ ?_
  rcases mem_hyperbolicDiskFaces_of_spoke hq hN ht hu hv with
    ⟨j', rfl, hval⟩ | ⟨_, rfl, hi_or, hpar⟩
  · left; have hj_eq : j = j' := Fin.ext (ringChildOffset_inj hq k.1 j.2 j'.2 hval)
    subst hj_eq; rfl
  · right; rcases hi_or with rfl | rfl
    · exfalso
      change parentIndex q k.1 (ringChildOffset q (k.1 + 1) j.1) = (cyclicPrev hr₁ j).1 at hpar
      rw [parentIndex_ringChildOffset hq k.1 j.1 j.2] at hpar
      exact cyclicPrev_ne_self hr1_2 j (Fin.ext hpar.symm)
    · rfl

/-- Exact face–edge incidence of `hyperbolicDiskGraph`: every boundary edge in
`hyperbolicDiskBoundary` belongs to a unique face of `hyperbolicDiskFaces`, and every interior
edge belongs to exactly two faces. -/
theorem hyperbolicDisk_edge_face_incidence {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) :
    ∀ e ∈ (hyperbolicDiskGraph (N := N) hq).edgeFinset,
      ((hyperbolicDiskFaces (N := N) hq hN).filter (fun t ↦ ∀ x ∈ e, x ∈ t)).card =
        if e ∈ hyperbolicDiskBoundary (N := N) hq hN then 1 else 2 := by
  intro e he
  rw [edgeFinset_eq_allHyperbolicDiskEdges hq hN] at he
  unfold allHyperbolicDiskEdges at he
  rcases Finset.mem_union.mp he with h12 | h3
  · rcases Finset.mem_union.mp h12 with hrad | hrim
    · exact radialDiskEdges_incidence hq hN hrad
    · rcases Finset.mem_biUnion.mp hrim with ⟨k, _, hk⟩
      exact ringRimEdges_incidence hq hN hk
  · rcases Finset.mem_biUnion.mp h3 with ⟨k, _, hk⟩
    rcases Finset.mem_union.mp hk with hup | hsh
    · exact upwardSpokeEdges_incidence hq hN hup
    · exact sharedSpokeEdges_incidence hq hN hsh

end Papers.arxiv_2609_30347
