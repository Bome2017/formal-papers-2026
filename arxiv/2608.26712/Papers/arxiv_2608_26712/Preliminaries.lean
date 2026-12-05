/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Guo, Nanxi Pan, Li Li, Yangyang
   Chen, "Signless Laplacian spectral conditions for rainbow matchings in a collection of
   bipartite graphs", arXiv:2608.26712, https://arxiv.org/abs/2608.26712. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26712.Defs
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianPerron
public import Mathlib.Logic.Relation

/-!
# Preliminaries for arXiv:2608.26712

This module establishes the spectral, shifting, equitable-partition, and subgraph monotonicity
preliminaries from Section 3 of Guo, Pan, Li, and Chen, *Signless Laplacian spectral conditions
for rainbow matchings in a collection of bipartite graphs* (`arXiv:2608.26712`, v2), proved under
standard Lean axioms:

- Monotonicity and strict monotonicity of the signless Laplacian spectral radius under the
  Kelmans / $(x, y)$-shift operation (Lemmas 3.1 and 3.2, `lemma1b` and `lemma2b`).
- Downward closure of adjacency in shifted and bipartite-shifted graphs (Lemma 3.3, `lemma3b`).
- Preservation of rainbow matchings under single-step and iterated shifting, both for general
  families on `Fin n` and for bipartite families on `Fin a ⊕ Fin b` with explicit shift-step
  sequences (Lemma 3.4, `lemma4b`).
- Equitable-partition characterization of the signless Laplacian spectral radius (Lemma 3.6,
  `lemma5b`).
- Monotonicity and equality characterization of the signless Laplacian spectral radius for
  subgraphs of connected graphs (Lemma 3.7, `lemma6b`).
-/

namespace Papers.arxiv_2608_26712

open SimpleGraph Matrix
open scoped Papers.arxiv_2608_26712

public section

/-! ### Kelmans / $(x, y)$-shift monotonicity (Lemmas 3.1 and 3.2) -/

private theorem kelmans_neighborFinset_u {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) [DecidableRel (G.kelmans x y).Adj] :
    (G.kelmans x y).neighborFinset x =
      G.neighborFinset x ∪ (G.neighborFinset y \ insert x (G.neighborFinset x)) := by
  ext z
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_insert]
  have h := Set.ext_iff.mp (G.kelmans_neighborSet_u x y) z
  simp only [SimpleGraph.mem_neighborSet, Set.mem_union, Set.mem_sdiff,
    Set.mem_singleton_iff] at h
  rw [h]
  tauto

private theorem sum_ite_kelmans_eq {V α : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid α] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    [DecidableRel (G.kelmans x y).Adj] (f : V → V → α) (hf : ∀ u v, f u v = f v u) :
    (∑ i : V, ∑ j : V, if (G.kelmans x y).Adj i j then f i j else 0) +
        ∑ z ∈ G.neighborFinset y \ insert x (G.neighborFinset x), (f y z + f y z) =
      (∑ i : V, ∑ j : V, if G.Adj i j then f i j else 0) +
        ∑ z ∈ G.neighborFinset y \ insert x (G.neighborFinset x), (f x z + f x z) := by
  let S : Finset V := G.neighborFinset y \ insert x (G.neighborFinset x)
  have hmem : ∀ z, z ∈ S ↔ G.Adj y z ∧ z ≠ x ∧ ¬ G.Adj x z := by
    intro z
    simp [S, SimpleGraph.mem_neighborFinset]
  have hxS : x ∉ S := fun h ↦ ((hmem x).mp h).2.1 rfl
  have hyS : y ∉ S := fun h ↦ G.loopless.irrefl y ((hmem y).mp h).1
  by_cases hxy : x = y
  · subst hxy
    have hSempty : S = ∅ := by
      ext z
      simp only [hmem, Finset.notMem_empty, iff_false]
      rintro ⟨h1, _, h3⟩
      exact h3 h1
    change _ + ∑ z ∈ S, _ = _ + ∑ z ∈ S, _
    simp only [hSempty, SimpleGraph.kelmans_self]
  · have hpt : ∀ i j : V,
        (if (G.kelmans x y).Adj i j then f i j else 0) +
          (if i = y ∧ j ∈ S then f y j else 0) +
          (if j = y ∧ i ∈ S then f i y else 0) =
        (if G.Adj i j then f i j else 0) +
          (if i = x ∧ j ∈ S then f x j else 0) +
          (if j = x ∧ i ∈ S then f i x else 0) := by
      intro i j
      by_cases h1 : i = x ∧ j ∈ S
      · rcases h1 with ⟨hi_eq, hj⟩
        subst i
        have hj' := (hmem j).mp hj
        have hnotG : ¬ G.Adj x j := hj'.2.2
        have hK : (G.kelmans x y).Adj x j := by
          rw [SimpleGraph.kelmans_adj]
          exact Or.inr (Or.inl ⟨rfl, hj'⟩)
        have h2 : ¬ (j = x ∧ x ∈ S) := fun h ↦ hxS h.2
        have h4 : ¬ (j = y ∧ x ∈ S) := fun h ↦ hxS h.2
        simp only [hK, hnotG, h2, h4, hxy, hj, true_and, false_and, ↓reduceIte, add_zero, zero_add]
      · by_cases h2 : j = x ∧ i ∈ S
        · rcases h2 with ⟨hj_eq, hi⟩
          subst j
          have hi' := (hmem i).mp hi
          have hnotG : ¬ G.Adj i x := fun h ↦ hi'.2.2 h.symm
          have hK : (G.kelmans x y).Adj i x := by
            rw [SimpleGraph.kelmans_adj]
            exact Or.inr (Or.inr ⟨rfl, hi'⟩)
          have h3 : ¬ (i = y ∧ x ∈ S) := fun h ↦ hxS h.2
          simp only [hK, hnotG, h1, h3, hxy, hi, true_and, false_and, ↓reduceIte, add_zero,
            zero_add]
        · by_cases h3 : i = y ∧ j ∈ S
          · rcases h3 with ⟨hi_eq, hj⟩
            subst i
            have hj' := (hmem j).mp hj
            have hG : G.Adj y j := hj'.1
            have hnotK : ¬ (G.kelmans x y).Adj y j := by
              rw [SimpleGraph.kelmans_adj]
              rintro (⟨_, hdel⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩)
              · exact hdel (Or.inl ⟨rfl, hj'⟩)
              · exact hxy hEq.symm
              · exact hxS (hEq ▸ hj)
            have h4 : ¬ (j = y ∧ y ∈ S) := fun h ↦ hyS h.2
            simp only [hG, hnotK, h2, h4, Ne.symm hxy, hj, true_and, false_and, ↓reduceIte,
              add_zero, zero_add]
          · by_cases h4 : j = y ∧ i ∈ S
            · rcases h4 with ⟨hj_eq, hi⟩
              subst j
              have hi' := (hmem i).mp hi
              have hG : G.Adj i y := hi'.1.symm
              have hnotK : ¬ (G.kelmans x y).Adj i y := by
                rw [SimpleGraph.kelmans_adj]
                rintro (⟨_, hdel⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩)
                · exact hdel (Or.inr ⟨rfl, hi'⟩)
                · exact hxS (hEq ▸ hi)
                · exact hxy hEq.symm
              simp only [hG, hnotK, h1, h3, Ne.symm hxy, hi, true_and, false_and, ↓reduceIte,
                add_zero, zero_add]
            · have hiff : (G.kelmans x y).Adj i j ↔ G.Adj i j := by
                rw [SimpleGraph.kelmans_adj]
                constructor
                · rintro (⟨hG, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
                  · exact hG
                  · exact (h1 ⟨rfl, (hmem j).mpr h⟩).elim
                  · exact (h2 ⟨rfl, (hmem i).mpr h⟩).elim
                · intro hG
                  left
                  refine ⟨hG, ?_⟩
                  rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
                  · exact h3 ⟨rfl, (hmem j).mpr h⟩
                  · exact h4 ⟨rfl, (hmem i).mpr h⟩
              simp only [hiff, h1, h2, h3, h4, ↓reduceIte]
    have hsum :
        (∑ i : V, ∑ j : V,
          ((if (G.kelmans x y).Adj i j then f i j else 0) +
            (if i = y ∧ j ∈ S then f y j else 0) +
            (if j = y ∧ i ∈ S then f i y else 0))) =
        (∑ i : V, ∑ j : V,
          ((if G.Adj i j then f i j else 0) +
            (if i = x ∧ j ∈ S then f x j else 0) +
            (if j = x ∧ i ∈ S then f i x else 0))) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpt i j
    simp only [Finset.sum_add_distrib] at hsum
    have s1 : (∑ i : V, ∑ j : V, if i = x ∧ j ∈ S then f x j else 0) = ∑ z ∈ S, f x z := by
      simp [ite_and, Finset.sum_ite_eq']
    have s2 : (∑ i : V, ∑ j : V, if j = x ∧ i ∈ S then f i x else 0) = ∑ z ∈ S, f x z := by
      rw [Finset.sum_comm]
      simp [ite_and, Finset.sum_ite_eq', hf]
    have s3 : (∑ i : V, ∑ j : V, if i = y ∧ j ∈ S then f y j else 0) = ∑ z ∈ S, f y z := by
      simp [ite_and, Finset.sum_ite_eq']
    have s4 : (∑ i : V, ∑ j : V, if j = y ∧ i ∈ S then f i y else 0) = ∑ z ∈ S, f y z := by
      rw [Finset.sum_comm]
      simp [ite_and, Finset.sum_ite_eq', hf]
    rw [s1, s2, s3, s4] at hsum
    change _ + ∑ z ∈ S, (f y z + f y z) = _ + ∑ z ∈ S, (f x z + f x z)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← add_assoc, ← add_assoc]
    exact hsum

private theorem dotProduct_signlessLapMatrix_kelmans_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) [DecidableRel (G.kelmans x y).Adj]
    (v : V → ℝ) :
    v ⬝ᵥ ((G.kelmans x y).signlessLapMatrix ℝ *ᵥ v) - v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) =
      ∑ z ∈ G.neighborFinset y \ insert x (G.neighborFinset x),
        ((v x + v z) ^ 2 - (v y + v z) ^ 2) := by
  rw [SimpleGraph.dotProduct_signlessLapMatrix_mulVec,
    SimpleGraph.dotProduct_signlessLapMatrix_mulVec]
  have hsum := sum_ite_kelmans_eq G x y (fun i j ↦ (v i + v j) ^ 2) (fun i j ↦ by ring)
  simp only [← two_mul, ← Finset.mul_sum] at hsum
  rw [Finset.sum_sub_distrib]
  linarith

private theorem signlessLapMatrix_kelmans_mulVec_u_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) [DecidableRel (G.kelmans x y).Adj]
    (v : V → ℝ) :
    ((G.kelmans x y).signlessLapMatrix ℝ *ᵥ v) x - (G.signlessLapMatrix ℝ *ᵥ v) x =
      ∑ z ∈ G.neighborFinset y \ insert x (G.neighborFinset x), (v x + v z) := by
  let S : Finset V := G.neighborFinset y \ insert x (G.neighborFinset x)
  have hdisj : Disjoint (G.neighborFinset x) S := by
    rw [Finset.disjoint_left]
    intro z hz hS
    exact (Finset.mem_sdiff.mp hS).2 (Finset.mem_insert_of_mem hz)
  have hnb : (G.kelmans x y).neighborFinset x = G.neighborFinset x ∪ S :=
    kelmans_neighborFinset_u G x y
  rw [SimpleGraph.signlessLapMatrix_mulVec_apply, SimpleGraph.signlessLapMatrix_mulVec_apply]
  have hdeg : (G.kelmans x y).degree x = G.degree x + S.card := by
    simp only [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
      Finset.card_union_of_disjoint hdisj]
  rw [hdeg, hnb, Finset.sum_union hdisj, Nat.cast_add, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul]
  ring

/-- Performing a Kelmans / $(x, y)$-shift does not decrease the signless Laplacian spectral
radius of a finite simple graph. -/
theorem signlessLapSpectralRadius_le_kelmans {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) [DecidableRel (G.kelmans x y).Adj] :
    G.signlessLapSpectralRadius ≤ (G.kelmans x y).signlessLapSpectralRadius := by
  classical
  by_cases hV : IsEmpty V
  · rw [G.signlessLapSpectralRadius_isEmpty, (G.kelmans x y).signlessLapSpectralRadius_isEmpty]
  · have : Nonempty V := not_isEmpty_iff.mp hV
    obtain ⟨v, hv_nn, hv_unit, hv_eig⟩ :=
      G.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
    have hv_ne : v ≠ 0 := by
      intro h0
      rw [h0, dotProduct_zero] at hv_unit
      norm_num at hv_unit
    have hstep : ∀ (a b : V) [DecidableRel (G.kelmans a b).Adj],
        v b ≤ v a →
        G.signlessLapSpectralRadius ≤ (G.kelmans a b).signlessLapSpectralRadius := by
      intro a b _ hba
      have hdiff_nn :
          0 ≤ v ⬝ᵥ ((G.kelmans a b).signlessLapMatrix ℝ *ᵥ v) -
            v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) := by
        rw [dotProduct_signlessLapMatrix_kelmans_sub]
        refine Finset.sum_nonneg fun z _ ↦ ?_
        have h1 : 0 ≤ v a - v b := sub_nonneg.mpr hba
        have h2 : 0 ≤ v a + v b + 2 * v z := by linarith [hv_nn a, hv_nn b, hv_nn z]
        nlinarith
      have hquad : G.signlessLapSpectralRadius * (v ⬝ᵥ v) ≤
          v ⬝ᵥ ((G.kelmans a b).signlessLapMatrix ℝ *ᵥ v) := by
        have hGv : v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) =
            G.signlessLapSpectralRadius * (v ⬝ᵥ v) := by
          rw [hv_eig, dotProduct_smul, smul_eq_mul]
        linarith
      exact SimpleGraph.le_signlessLapSpectralRadius_of_dotProduct_mulVec hv_ne hquad
    rcases le_total (v y) (v x) with hle | hle
    · exact hstep x y hle
    · have hle' := hstep y x hle
      rwa [(G.kelmansSymmIso x y).signlessLapSpectralRadius_eq]

/-- If `G` is connected and not isomorphic to `G.kelmans x y`, then the Kelmans / $(x, y)$-shift
strictly increases the signless Laplacian spectral radius. -/
theorem signlessLapSpectralRadius_lt_kelmans_of_not_iso {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {x y : V}
    [DecidableRel (G.kelmans x y).Adj] (hnot : ¬ Nonempty (G ≃g G.kelmans x y)) :
    G.signlessLapSpectralRadius < (G.kelmans x y).signlessLapSpectralRadius := by
  classical
  have hle := signlessLapSpectralRadius_le_kelmans G x y
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv_pos, hv_unit, hv_eig⟩ :=
    hG.exists_pos_unit_eigenvector_signlessLapSpectralRadius
  have hcontra : ∀ (a b : V) [DecidableRel (G.kelmans a b).Adj],
      v b ≤ v a →
      ¬ Nonempty (G ≃g G.kelmans a b) →
      G.signlessLapSpectralRadius = (G.kelmans a b).signlessLapSpectralRadius →
      False := by
    intro a b _ hba hnot' heq'
    let S : Finset V := G.neighborFinset b \ insert a (G.neighborFinset a)
    have hS_ne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hS0
      have hsub : G.neighborSet b ⊆ insert a (G.neighborSet a) := by
        intro z hz
        by_contra hnotmem
        have hzS : z ∈ S := by
          simp only [S, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert]
          exact ⟨hz, by simpa [SimpleGraph.mem_neighborSet] using hnotmem⟩
        rw [hS0] at hzS
        exact Finset.notMem_empty z hzS
      have hkeq : G.kelmans a b = G := (G.kelmans_eq_self_iff a b).mpr hsub
      rw [hkeq] at hnot'
      exact hnot' ⟨SimpleGraph.Iso.refl⟩
    have hdiff_nn :
        0 ≤ v ⬝ᵥ ((G.kelmans a b).signlessLapMatrix ℝ *ᵥ v) -
          v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) := by
      rw [dotProduct_signlessLapMatrix_kelmans_sub]
      refine Finset.sum_nonneg fun z _ ↦ ?_
      have h1 : 0 ≤ v a - v b := sub_nonneg.mpr hba
      have h2 : 0 ≤ v a + v b + 2 * v z := by linarith [hv_pos a, hv_pos b, hv_pos z]
      nlinarith
    have hGv : v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) =
        G.signlessLapSpectralRadius * (v ⬝ᵥ v) := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul]
    have hupper : v ⬝ᵥ ((G.kelmans a b).signlessLapMatrix ℝ *ᵥ v) ≤
        (G.kelmans a b).signlessLapSpectralRadius * (v ⬝ᵥ v) :=
      (G.kelmans a b).signlessLapSpectralRadius_dotProduct_mulVec_le v
    have hquad_eq : v ⬝ᵥ ((G.kelmans a b).signlessLapMatrix ℝ *ᵥ v) =
        ((G.kelmans a b).isSymm_signlessLapMatrix ℝ).maxEigenvalue * (v ⬝ᵥ v) := by
      rw [← (G.kelmans a b).signlessLapSpectralRadius_eq_maxEigenvalue]
      rw [heq'] at hGv
      linarith
    have hKeig : (G.kelmans a b).signlessLapMatrix ℝ *ᵥ v =
        (G.kelmans a b).signlessLapSpectralRadius • v := by
      rw [(G.kelmans a b).signlessLapSpectralRadius_eq_maxEigenvalue]
      exact ((G.kelmans a b).isSymm_signlessLapMatrix ℝ).mulVec_eq_maxEigenvalue_smul_of_dotProduct
        hquad_eq
    have hmul_eq : ((G.kelmans a b).signlessLapMatrix ℝ *ᵥ v) a -
        (G.signlessLapMatrix ℝ *ᵥ v) a = 0 := by
      rw [hKeig, hv_eig, ← heq']
      simp
    rw [signlessLapMatrix_kelmans_mulVec_u_sub] at hmul_eq
    have hpos_sum : 0 < ∑ z ∈ S, (v a + v z) :=
      Finset.sum_pos (fun z _ ↦ add_pos (hv_pos a) (hv_pos z)) hS_ne
    linarith
  rcases le_total (v y) (v x) with hle | hle
  · exact hcontra x y hle hnot heq
  · have hnot' : ¬ Nonempty (G ≃g G.kelmans y x) := by
      rintro ⟨e⟩
      exact hnot ⟨e.trans (G.kelmansSymmIso x y).symm⟩
    have heq' : G.signlessLapSpectralRadius = (G.kelmans y x).signlessLapSpectralRadius := by
      rwa [(G.kelmansSymmIso x y).signlessLapSpectralRadius_eq] at heq
    exact hcontra y x hle hnot' heq'

/-! ### Downward closure of adjacency in shifted and bipartite-shifted graphs (Lemma 3.3) -/

private theorem isShifted_adj_left_of_le {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsShifted G)
    {x y z : Fin n} (hadj : G.Adj y z) (hxy : x ≤ y) (hxz : x ≠ z) : G.Adj x z := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact hadj
  · have hsub := (G.kelmans_eq_self_iff x y).mp ((isShifted_def G).mp hG x y hlt)
    have hz : z ∈ insert x (G.neighborSet x) := hsub hadj
    rcases Set.mem_insert_iff.mp hz with rfl | hmem
    · exact (hxz rfl).elim
    · exact hmem

/-- In a shifted graph on `Fin n`, replacing endpoints by smaller indices preserves adjacency
whenever the new endpoints remain distinct. -/
theorem isShifted_adj_of_le {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsShifted G)
    {x₁ x₂ y₁ y₂ : Fin n} (hadj : G.Adj y₁ y₂) (hx : x₁ ≠ x₂)
    (h1 : x₁ ≤ y₁) (h2 : x₂ ≤ y₂) : G.Adj x₁ x₂ := by
  by_cases h12 : x₁ = y₂
  · by_cases h21 : x₂ = y₁
    · subst h12 h21
      exact hadj.symm
    · have hstep : G.Adj x₂ y₁ := isShifted_adj_left_of_le hG hadj.symm h2 h21
      exact isShifted_adj_left_of_le hG hstep.symm h1 hx
  · have hstep : G.Adj x₁ y₂ := isShifted_adj_left_of_le hG hadj h1 h12
    exact (isShifted_adj_left_of_le hG hstep.symm h2 hx.symm).symm

/-- In a bipartite-shifted graph on `Fin a ⊕ Fin b`, decreasing either endpoint within its part
preserves adjacency. -/
theorem isBipartiteShifted_adj_of_le {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hG : IsBipartiteShifted G) {x₁ y₁ : Fin a} {x₂ y₂ : Fin b}
    (hadj : G.Adj (.inl y₁) (.inr y₂)) (h1 : x₁ ≤ y₁) (h2 : x₂ ≤ y₂) :
    G.Adj (.inl x₁) (.inr x₂) := by
  obtain ⟨_, hL, hR⟩ := (isBipartiteShifted_def G).mp hG
  have hmid : G.Adj (.inl x₁) (.inr y₂) := by
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact hadj
    · have hsub := (G.kelmans_eq_self_iff (.inl x₁) (.inl y₁)).mp (hL x₁ y₁ hlt)
      rcases Set.mem_insert_iff.mp (hsub hadj) with heq | hmem
      · exact (Sum.inr_ne_inl heq).elim
      · exact hmem
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · exact hmid
  · have hsub := (G.kelmans_eq_self_iff (.inr x₂) (.inr y₂)).mp (hR x₂ y₂ hlt)
    rcases Set.mem_insert_iff.mp (hsub hmid.symm) with heq | hmem
    · exact (Sum.inl_ne_inr heq).elim
    · exact hmem.symm

/-! ### Rainbow matching preservation and iterated shifting (Lemma 3.4) -/

private theorem mem_edgeSet_of_kelmans_of_not_mem {V : Type*} {G : SimpleGraph V} {x y : V}
    {e : Sym2 V} (he : e ∈ (G.kelmans x y).edgeSet) (hx : x ∉ e) : e ∈ G.edgeSet := by
  induction e using Sym2.ind with
  | _ u v =>
    change (G.kelmans x y).Adj u v at he
    change G.Adj u v
    have hu : u ≠ x := fun h ↦ hx (by simp [h])
    have hv : v ≠ x := fun h ↦ hx (by simp [h])
    rw [SimpleGraph.kelmans_adj] at he
    rcases he with ⟨hG, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hG
    · exact (hu rfl).elim
    · exact (hv rfl).elim

private theorem exists_shifted_endpoint_of_kelmans {V : Type*} {G : SimpleGraph V} {x y : V}
    {e : Sym2 V} (he : e ∈ (G.kelmans x y).edgeSet) (hnot : e ∉ G.edgeSet) :
    ∃ z : V, e = s(x, z) ∧ z ≠ x ∧ z ≠ y ∧ G.Adj y z := by
  induction e using Sym2.ind with
  | _ u v =>
    change (G.kelmans x y).Adj u v at he
    change ¬ G.Adj u v at hnot
    rw [SimpleGraph.kelmans_adj] at he
    rcases he with ⟨hG, _⟩ | ⟨rfl, hyv, hvx, _⟩ | ⟨rfl, hyu, hux, _⟩
    · exact (hnot hG).elim
    · exact ⟨v, rfl, hvx, fun h ↦ G.loopless.irrefl y (h ▸ hyv), hyv⟩
    · exact ⟨u, Sym2.eq_swap, hux, fun h ↦ G.loopless.irrefl y (h ▸ hyu), hyu⟩

/-- If a family of graphs obtained by applying the same $(x, y)$-shift to every graph admits a
rainbow matching of size `r`, then the original family also admits a rainbow matching of size
`r`. -/
theorem hasRainbowMatching_of_kelmans {V ι : Type*} (G : ι → SimpleGraph V) (x y : V)
    (r : ℕ) (h : HasRainbowMatching (fun i ↦ (G i).kelmans x y) r) :
    HasRainbowMatching G r := by
  classical
  by_cases hxy : x = y
  · subst hxy
    simpa [SimpleGraph.kelmans_self] using h
  obtain ⟨c, e, he, hdisj⟩ := (hasRainbowMatching_def _ r).mp h
  rw [hasRainbowMatching_def]
  by_cases hall : ∀ j : Fin r, e j ∈ (G (c j)).edgeSet
  · exact ⟨c, e, hall, hdisj⟩
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    obtain ⟨z, hej₀, hzx, hzy, hyz⟩ := exists_shifted_endpoint_of_kelmans (he j₀) hj₀
    have hx_j₀ : x ∈ e j₀ := by simp [hej₀]
    have hz_j₀ : z ∈ e j₀ := by simp [hej₀]
    have hx_other : ∀ j : Fin r, j ≠ j₀ → x ∉ e j := fun j hj ↦ hdisj hj.symm x hx_j₀
    have hy_not_j₀ : y ∉ e j₀ := by
      simp [hej₀, Ne.symm hxy, Ne.symm hzy]
    by_cases hy_ex : ∃ j₁ : Fin r, y ∈ e j₁
    · obtain ⟨j₁, hy_j₁⟩ := hy_ex
      have hj₁_ne : j₁ ≠ j₀ := fun hEq ↦ hy_not_j₀ (hEq ▸ hy_j₁)
      obtain ⟨w, hej₁⟩ : ∃ w : V, e j₁ = s(y, w) := by
        obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hy_j₁
        exact ⟨w, hw⟩
      have hw_j₁ : w ∈ e j₁ := by simp [hej₁]
      have hwx : w ≠ x := fun hEq ↦ hx_other j₁ hj₁_ne (hEq ▸ hw_j₁)
      have hG₁_adj : (G (c j₁)).Adj x w := by
        have hK₁ : ((G (c j₁)).kelmans x y).Adj y w := by
          have := he j₁
          rwa [hej₁] at this
        rw [SimpleGraph.kelmans_adj] at hK₁
        rcases hK₁ with ⟨hGyw, hnotdel⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
        · by_contra hnotxw
          exact hnotdel (Or.inl ⟨rfl, hGyw, hwx, hnotxw⟩)
        · exact (hxy hEq.symm).elim
        · exact (hwx hEq).elim
      let e' : Fin r → Sym2 V := fun j ↦
        if j = j₀ then s(y, z) else if j = j₁ then s(x, w) else e j
      refine ⟨c, e', fun j ↦ ?_, fun i j hij v hvi hvj ↦ ?_⟩
      · by_cases hj0 : j = j₀
        · subst hj0
          simpa [e'] using hyz
        · by_cases hj1 : j = j₁
          · subst hj1
            simpa [e', hj₁_ne] using hG₁_adj
          · simp only [e', hj0, hj1, ↓reduceIte]
            exact mem_edgeSet_of_kelmans_of_not_mem (he j) (hx_other j hj0)
      · have hv_mem : ∀ k : Fin r, v ∈ e' k →
            (k = j₀ ∧ (v = y ∨ v = z)) ∨
            (k = j₁ ∧ (v = x ∨ v = w)) ∨
            (k ≠ j₀ ∧ k ≠ j₁ ∧ v ∈ e k) := by
          intro k hvk
          by_cases hk0 : k = j₀
          · left
            refine ⟨hk0, ?_⟩
            subst hk0
            simpa [e', Sym2.mem_iff] using hvk
          · by_cases hk1 : k = j₁
            · right; left
              refine ⟨hk1, ?_⟩
              subst hk1
              simpa [e', hj₁_ne, Sym2.mem_iff] using hvk
            · right; right
              refine ⟨hk0, hk1, ?_⟩
              simpa [e', hk0, hk1] using hvk
        have hwy : w ≠ y := fun hEq ↦ by
          have hdiag : (e j₁).IsDiag := by rw [hej₁, hEq]; simp
          exact ((G (c j₁)).kelmans x y).not_isDiag_of_mem_edgeSet (he j₁) hdiag
        have hzw : z ≠ w := fun hEq ↦ hdisj hj₁_ne.symm z hz_j₀ (hEq ▸ hw_j₁)
        have hnot_swap : ∀ k, k ≠ j₀ → k ≠ j₁ → v ∈ e k →
            v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ v ≠ w := by
          intro k hk0 hk1 hvk
          exact ⟨fun h ↦ hdisj hk0 v hvk (h ▸ hx_j₀),
            fun h ↦ hdisj hk1 v hvk (h ▸ hy_j₁),
            fun h ↦ hdisj hk0 v hvk (h ▸ hz_j₀),
            fun h ↦ hdisj hk1 v hvk (h ▸ hw_j₁)⟩
        rcases hv_mem i hvi with ⟨hi_eq, hi_v⟩ | ⟨hi_eq, hi_v⟩ | ⟨hi0, hi1, hi⟩
        · rcases hv_mem j hvj with ⟨hj_eq, _⟩ | ⟨hj_eq, hj_v⟩ | ⟨hj0, hj1, hj⟩
          · exact hij (hi_eq.trans hj_eq.symm)
          · rcases hi_v with rfl | rfl <;> rcases hj_v with h | h
            · exact hxy h.symm
            · exact hwy h.symm
            · exact hzx h
            · exact hzw h
          · obtain ⟨_, hny, hnz, _⟩ := hnot_swap j hj0 hj1 hj
            rcases hi_v with h | h
            · exact hny h
            · exact hnz h
        · rcases hv_mem j hvj with ⟨hj_eq, hj_v⟩ | ⟨hj_eq, _⟩ | ⟨hj0, hj1, hj⟩
          · rcases hi_v with rfl | rfl <;> rcases hj_v with h | h
            · exact hxy h
            · exact hzx h.symm
            · exact hwy h
            · exact hzw h.symm
          · exact hij (hi_eq.trans hj_eq.symm)
          · obtain ⟨hnx, _, _, hnw⟩ := hnot_swap j hj0 hj1 hj
            rcases hi_v with h | h
            · exact hnx h
            · exact hnw h
        · rcases hv_mem j hvj with ⟨_, hj_v⟩ | ⟨_, hj_v⟩ | ⟨_, _, hj⟩
          · obtain ⟨_, hny, hnz, _⟩ := hnot_swap i hi0 hi1 hi
            rcases hj_v with h | h
            · exact hny h
            · exact hnz h
          · obtain ⟨hnx, _, _, hnw⟩ := hnot_swap i hi0 hi1 hi
            rcases hj_v with h | h
            · exact hnx h
            · exact hnw h
          · exact hdisj hij v hi hj
    · push Not at hy_ex
      let e' : Fin r → Sym2 V := fun j ↦ if j = j₀ then s(y, z) else e j
      refine ⟨c, e', fun j ↦ ?_, fun i j hij v hvi hvj ↦ ?_⟩
      · by_cases hj0 : j = j₀
        · subst j
          simpa [e'] using hyz
        · simp only [e', hj0, ↓reduceIte]
          exact mem_edgeSet_of_kelmans_of_not_mem (he j) (hx_other j hj0)
      · by_cases hi0 : i = j₀
        · subst i
          have hj0 : j ≠ j₀ := hij.symm
          simp only [e', ↓reduceIte, Sym2.mem_iff] at hvi
          simp only [e', hj0, ↓reduceIte] at hvj
          rcases hvi with hvy | hvz
          · exact hy_ex j (hvy ▸ hvj)
          · exact hdisj hij v (hvz ▸ hz_j₀) hvj
        · by_cases hj0 : j = j₀
          · subst j
            simp only [e', hi0, ↓reduceIte] at hvi
            simp only [e', ↓reduceIte, Sym2.mem_iff] at hvj
            rcases hvj with hvy | hvz
            · exact hy_ex i (hvy ▸ hvi)
            · exact hdisj hij v hvi (hvz ▸ hz_j₀)
          · simp only [e', hi0, hj0, ↓reduceIte] at hvi hvj
            exact hdisj hij v hvi hvj

private def weightedAdjSum {V : Type*} [Fintype V] (w : V → ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ u : V, ∑ v : V, if G.Adj u v then w u + w v else 0

private theorem weightedAdjSum_kelmans_le {V : Type*} [Fintype V]
    (w : V → ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    [DecidableRel (G.kelmans x y).Adj] (hxy : w x < w y) :
    weightedAdjSum w (G.kelmans x y) ≤ weightedAdjSum w G := by
  classical
  have heq : weightedAdjSum w (G.kelmans x y) +
      ∑ z ∈ G.neighborFinset y \ insert x (G.neighborFinset x),
        ((w y + w z) + (w y + w z)) =
      weightedAdjSum w G +
      ∑ z ∈ G.neighborFinset y \ insert x (G.neighborFinset x),
        ((w x + w z) + (w x + w z)) :=
    sum_ite_kelmans_eq G x y (fun u v ↦ w u + w v) (fun u v ↦ add_comm _ _)
  have hle :
      ∑ z ∈ G.neighborFinset y \ insert x (G.neighborFinset x), ((w x + w z) + (w x + w z)) ≤
        ∑ z ∈ G.neighborFinset y \ insert x (G.neighborFinset x),
          ((w y + w z) + (w y + w z)) :=
    Finset.sum_le_sum fun z _ ↦ by omega
  omega

private theorem weightedAdjSum_kelmans_lt_of_ne {V : Type*} [Fintype V]
    (w : V → ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    [DecidableRel (G.kelmans x y).Adj] (hxy : w x < w y) (hne : G.kelmans x y ≠ G) :
    weightedAdjSum w (G.kelmans x y) < weightedAdjSum w G := by
  classical
  let S : Finset V := G.neighborFinset y \ insert x (G.neighborFinset x)
  have heq : weightedAdjSum w (G.kelmans x y) + ∑ z ∈ S, ((w y + w z) + (w y + w z)) =
      weightedAdjSum w G + ∑ z ∈ S, ((w x + w z) + (w x + w z)) :=
    sum_ite_kelmans_eq G x y (fun u v ↦ w u + w v) (fun u v ↦ add_comm _ _)
  have hS_ne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hS0
    apply hne
    rw [G.kelmans_eq_self_iff]
    intro z hz
    by_contra hnotmem
    have hzS : z ∈ S := by
      simp only [S, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert]
      exact ⟨hz, by simpa [SimpleGraph.mem_neighborSet] using hnotmem⟩
    rw [hS0] at hzS
    exact Finset.notMem_empty z hzS
  have hlt :
      ∑ z ∈ S, ((w x + w z) + (w x + w z)) < ∑ z ∈ S, ((w y + w z) + (w y + w z)) :=
    Finset.sum_lt_sum (fun z _ ↦ by omega) ⟨hS_ne.choose, hS_ne.choose_spec, by omega⟩
  omega

/-- A single `ShiftStep` does not decrease the signless Laplacian spectral radius. -/
theorem shiftStep_signlessLapSpectralRadius_le {n : ℕ} {G G' : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (h : ShiftStep G G') :
    G.signlessLapSpectralRadius ≤ G'.signlessLapSpectralRadius := by
  cases h with
  | shift _ => exact signlessLapSpectralRadius_le_kelmans G _ _

/-- Every family of graphs on `Fin n` can be simultaneously shifted to a family of shifted graphs
without decreasing any signless Laplacian spectral radius and while preserving the existence of
rainbow matchings in the reverse direction. -/
theorem exists_shifted_family {m n : ℕ} (G : Fin m → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] :
    ∃ (S : Fin m → SimpleGraph (Fin n)),
      (∀ i, IsShifted (S i)) ∧
      (∀ i, ∀ [DecidableRel (S i).Adj],
        (G i).signlessLapSpectralRadius ≤ (S i).signlessLapSpectralRadius) ∧
      (∀ r, HasRainbowMatching S r → HasRainbowMatching G r) := by
  classical
  suffices hmain : ∀ N : ℕ, ∀ (F : Fin m → SimpleGraph (Fin n)),
      (∑ i : Fin m, weightedAdjSum Fin.val (F i)) = N →
      ∃ S : Fin m → SimpleGraph (Fin n),
        (∀ i, IsShifted (S i)) ∧
        (∀ i, ∀ [DecidableRel (F i).Adj] [DecidableRel (S i).Adj],
          (F i).signlessLapSpectralRadius ≤ (S i).signlessLapSpectralRadius) ∧
        (∀ r, HasRainbowMatching S r → HasRainbowMatching F r) by
    obtain ⟨S, hS, hspec, hrm⟩ := hmain _ G rfl
    exact ⟨S, hS, fun i _ ↦ hspec i, hrm⟩
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro F hN
    by_cases hshifted : ∀ i, IsShifted (F i)
    · refine ⟨F, hshifted, fun i _ _ ↦ ?_, fun _ h ↦ h⟩
      exact le_of_eq (SimpleGraph.signlessLapSpectralRadius_congr _ _)
    · simp only [isShifted_def] at hshifted
      push Not at hshifted
      obtain ⟨i₀, x, y, hxy, hne⟩ := hshifted
      let F' : Fin m → SimpleGraph (Fin n) := fun i ↦ (F i).kelmans x y
      have hlt : (∑ i : Fin m, weightedAdjSum Fin.val (F' i)) < N := by
        rw [← hN]
        refine Finset.sum_lt_sum (fun i _ ↦ weightedAdjSum_kelmans_le Fin.val (F i) hxy) ?_
        exact ⟨i₀, Finset.mem_univ i₀, weightedAdjSum_kelmans_lt_of_ne Fin.val (F i₀) hxy hne⟩
      obtain ⟨S, hS, hspec, hrm⟩ := ih _ hlt F' rfl
      refine ⟨S, hS, fun i _ _ ↦ ?_, fun r hr ↦ hasRainbowMatching_of_kelmans F x y r (hrm r hr)⟩
      exact (signlessLapSpectralRadius_le_kelmans (F i) x y).trans (hspec i)

/-- A within-part Kelmans shift on the left part preserves being a subgraph of
`completeBipartiteGraph (Fin a) (Fin b)`. -/
theorem kelmans_le_completeBipartiteGraph_inl {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hbip : G ≤ completeBipartiteGraph (Fin a) (Fin b)) (x₁ x₂ : Fin a) :
    G.kelmans (.inl x₁) (.inl x₂) ≤ completeBipartiteGraph (Fin a) (Fin b) := by
  intro u v huv
  rw [SimpleGraph.kelmans_adj] at huv
  rcases huv with ⟨hG, _⟩ | ⟨rfl, hG, _, _⟩ | ⟨rfl, hG, _, _⟩
  · exact hbip hG
  · have h := hbip hG
    rcases v with u' | v'
    · simp at h
    · exact Or.inl ⟨rfl, rfl⟩
  · have h := hbip hG
    rcases u with u' | v'
    · simp at h
    · exact Or.inr ⟨rfl, rfl⟩

/-- A within-part Kelmans shift on the right part preserves being a subgraph of
`completeBipartiteGraph (Fin a) (Fin b)`. -/
theorem kelmans_le_completeBipartiteGraph_inr {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hbip : G ≤ completeBipartiteGraph (Fin a) (Fin b)) (y₁ y₂ : Fin b) :
    G.kelmans (.inr y₁) (.inr y₂) ≤ completeBipartiteGraph (Fin a) (Fin b) := by
  intro u v huv
  rw [SimpleGraph.kelmans_adj] at huv
  rcases huv with ⟨hG, _⟩ | ⟨rfl, hG, _, _⟩ | ⟨rfl, hG, _, _⟩
  · exact hbip hG
  · have h := hbip hG
    rcases v with u' | v'
    · exact Or.inr ⟨rfl, rfl⟩
    · simp at h
  · have h := hbip hG
    rcases u with u' | v'
    · exact Or.inl ⟨rfl, rfl⟩
    · simp at h

/-- A single `BipartiteShiftStep` preserves being a subgraph of
`completeBipartiteGraph (Fin a) (Fin b)`. -/
theorem bipartiteShiftStep_le_completeBipartiteGraph {a b : ℕ}
    {G G' : SimpleGraph (Fin a ⊕ Fin b)}
    (hbip : G ≤ completeBipartiteGraph (Fin a) (Fin b)) (h : BipartiteShiftStep G G') :
    G' ≤ completeBipartiteGraph (Fin a) (Fin b) := by
  cases h with
  | left _ => exact kelmans_le_completeBipartiteGraph_inl hbip _ _
  | right _ => exact kelmans_le_completeBipartiteGraph_inr hbip _ _

/-- A single `BipartiteShiftStep` does not decrease the signless Laplacian spectral radius. -/
theorem bipartiteShiftStep_signlessLapSpectralRadius_le {a b : ℕ}
    {G G' : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (h : BipartiteShiftStep G G') :
    G.signlessLapSpectralRadius ≤ G'.signlessLapSpectralRadius := by
  cases h with
  | left _ => exact signlessLapSpectralRadius_le_kelmans G _ _
  | right _ => exact signlessLapSpectralRadius_le_kelmans G _ _

/-- Every family of bipartite graphs on `Fin a ⊕ Fin b` can be simultaneously shifted by a finite
sequence of within-part Kelmans shifts to a family of bipartite-shifted graphs without decreasing
any signless Laplacian spectral radius and while preserving rainbow matchings in the reverse
direction. -/
theorem exists_bipartiteShifted_family {m a b : ℕ} (G : Fin m → SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ i, G i ≤ completeBipartiteGraph (Fin a) (Fin b)) :
    ∃ S : Fin m → SimpleGraph (Fin a ⊕ Fin b),
      (∀ i, IsBipartiteShifted (S i)) ∧
      (∀ i, Relation.ReflTransGen BipartiteShiftStep (G i) (S i)) ∧
      (∀ i, ∀ [DecidableRel (G i).Adj] [DecidableRel (S i).Adj],
        (G i).signlessLapSpectralRadius ≤ (S i).signlessLapSpectralRadius) ∧
      (∀ r, HasRainbowMatching S r → HasRainbowMatching G r) := by
  classical
  let w : Fin a ⊕ Fin b → ℕ := Sum.elim Fin.val Fin.val
  suffices hmain : ∀ N : ℕ, ∀ (F : Fin m → SimpleGraph (Fin a ⊕ Fin b)),
      (∀ i, F i ≤ completeBipartiteGraph (Fin a) (Fin b)) →
      (∑ i : Fin m, weightedAdjSum w (F i)) = N →
      ∃ S : Fin m → SimpleGraph (Fin a ⊕ Fin b),
        (∀ i, IsBipartiteShifted (S i)) ∧
        (∀ i, Relation.ReflTransGen BipartiteShiftStep (F i) (S i)) ∧
        (∀ i, ∀ [DecidableRel (F i).Adj] [DecidableRel (S i).Adj],
          (F i).signlessLapSpectralRadius ≤ (S i).signlessLapSpectralRadius) ∧
        (∀ r, HasRainbowMatching S r → HasRainbowMatching F r) by
    exact hmain _ G hbip rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro F hFbip hN
    by_cases hshifted : ∀ i, IsBipartiteShifted (F i)
    · refine ⟨F, hshifted, fun _ ↦ Relation.ReflTransGen.refl, fun i _ _ ↦ ?_, fun _ h ↦ h⟩
      exact le_of_eq (SimpleGraph.signlessLapSpectralRadius_congr _ _)
    · have hex :
          (∃ (i₀ : Fin m) (x₁ x₂ : Fin a),
              x₁ < x₂ ∧ (F i₀).kelmans (.inl x₁) (.inl x₂) ≠ F i₀) ∨
          (∃ (i₀ : Fin m) (y₁ y₂ : Fin b),
              y₁ < y₂ ∧ (F i₀).kelmans (.inr y₁) (.inr y₂) ≠ F i₀) := by
        by_contra hnone
        push Not at hnone
        apply hshifted
        intro i
        exact (isBipartiteShifted_def (F i)).mpr ⟨hFbip i, hnone.1 i, hnone.2 i⟩
      rcases hex with ⟨i₀, x₁, x₂, hlt_x, hne⟩ | ⟨i₀, y₁, y₂, hlt_y, hne⟩
      · let F' : Fin m → SimpleGraph (Fin a ⊕ Fin b) :=
          fun i ↦ (F i).kelmans (.inl x₁) (.inl x₂)
        have hF'bip : ∀ i, F' i ≤ completeBipartiteGraph (Fin a) (Fin b) := fun i ↦
          kelmans_le_completeBipartiteGraph_inl (hFbip i) x₁ x₂
        have hwlt : w (.inl x₁) < w (.inl x₂) := hlt_x
        have hlt : (∑ i : Fin m, weightedAdjSum w (F' i)) < N := by
          rw [← hN]
          refine Finset.sum_lt_sum (fun i _ ↦ weightedAdjSum_kelmans_le w (F i) hwlt) ?_
          exact ⟨i₀, Finset.mem_univ i₀, weightedAdjSum_kelmans_lt_of_ne w (F i₀) hwlt hne⟩
        obtain ⟨S, hS, hsteps, hspec, hrm⟩ := ih _ hlt F' hF'bip rfl
        refine ⟨S, hS, fun i ↦ ?_, fun i _ _ ↦ ?_, fun r hr ↦ ?_⟩
        · exact Relation.ReflTransGen.head (BipartiteShiftStep.left (F i) hlt_x) (hsteps i)
        · exact (signlessLapSpectralRadius_le_kelmans (F i) (.inl x₁) (.inl x₂)).trans (hspec i)
        · exact hasRainbowMatching_of_kelmans F (.inl x₁) (.inl x₂) r (hrm r hr)
      · let F' : Fin m → SimpleGraph (Fin a ⊕ Fin b) :=
          fun i ↦ (F i).kelmans (.inr y₁) (.inr y₂)
        have hF'bip : ∀ i, F' i ≤ completeBipartiteGraph (Fin a) (Fin b) := fun i ↦
          kelmans_le_completeBipartiteGraph_inr (hFbip i) y₁ y₂
        have hwlt : w (.inr y₁) < w (.inr y₂) := hlt_y
        have hlt : (∑ i : Fin m, weightedAdjSum w (F' i)) < N := by
          rw [← hN]
          refine Finset.sum_lt_sum (fun i _ ↦ weightedAdjSum_kelmans_le w (F i) hwlt) ?_
          exact ⟨i₀, Finset.mem_univ i₀, weightedAdjSum_kelmans_lt_of_ne w (F i₀) hwlt hne⟩
        obtain ⟨S, hS, hsteps, hspec, hrm⟩ := ih _ hlt F' hF'bip rfl
        refine ⟨S, hS, fun i ↦ ?_, fun i _ _ ↦ ?_, fun r hr ↦ ?_⟩
        · exact Relation.ReflTransGen.head (BipartiteShiftStep.right (F i) hlt_y) (hsteps i)
        · exact (signlessLapSpectralRadius_le_kelmans (F i) (.inr y₁) (.inr y₂)).trans (hspec i)
        · exact hasRainbowMatching_of_kelmans F (.inr y₁) (.inr y₂) r (hrm r hr)

/-! ### Equitable partitions of the signless Laplacian matrix (Lemma 3.6) -/

/-- The real spectral radius of the quotient matrix of an equitable partition of `Q(G)` equals
the signless Laplacian spectral radius of `G`. -/
theorem signlessLapSpectralRadius_eq_quotient {V ι : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {π : V → ι} (hπ : Function.Surjective π) {M : Matrix ι ι ℝ}
    (hEq : Matrix.IsEquitablePartition π M (G.signlessLapMatrix ℝ)) :
    M.realSpectralRadius = G.signlessLapSpectralRadius := by
  rw [G.signlessLapSpectralRadius_def]
  exact (hEq.realSpectralRadius_eq hπ (G.isHermitian_signlessLapMatrix ℝ)
    G.signlessLapMatrix_nonneg).symm

/-- The signless Laplacian spectral radius of `G` is the greatest real root of the characteristic
polynomial of any equitable quotient matrix of `Q(G)`. -/
theorem isGreatest_root_charpoly_signlessLapSpectralRadius {V ι : Type*} [Fintype V]
    [Nonempty V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {π : V → ι} (hπ : Function.Surjective π) {M : Matrix ι ι ℝ}
    (hEq : Matrix.IsEquitablePartition π M (G.signlessLapMatrix ℝ)) :
    IsGreatest {μ : ℝ | M.charpoly.IsRoot μ} G.signlessLapSpectralRadius := by
  rw [G.signlessLapSpectralRadius_eq_maxEigenvalue]
  exact hEq.isGreatest_isRoot_charpoly_maxEigenvalue hπ (G.isHermitian_signlessLapMatrix ℝ)
    G.signlessLapMatrix_nonneg

/-! ### Subgraph monotonicity and equality characterization (Lemma 3.7) -/

/-- For a spanning subgraph `H ≤ G` of a connected finite graph `G`, `q(H) ≤ q(G)` with equality
if and only if `H ≃g G`. -/
theorem signlessLapSpectralRadius_le_and_eq_iff_iso {V : Type*} [Fintype V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hG : G.Connected) (hHG : H ≤ G) :
    H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius ∧
      (H.signlessLapSpectralRadius = G.signlessLapSpectralRadius ↔ Nonempty (H ≃g G)) := by
  refine ⟨SimpleGraph.signlessLapSpectralRadius_mono hHG, ?_⟩
  constructor
  · intro heq
    have hEqG : H = G := (hG.signlessLapSpectralRadius_eq_iff_eq_of_le_right hHG).mp heq
    subst hEqG
    exact ⟨SimpleGraph.Iso.refl⟩
  · rintro ⟨e⟩
    exact e.signlessLapSpectralRadius_eq

/-- For a nonempty subgraph `H` of a connected finite graph `G`, `q(H) ≤ q(G)` with equality if
and only if `H.coe ≃g G`. -/
theorem subgraph_signlessLapSpectralRadius_le_and_eq_iff_iso {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (H : G.Subgraph) [Fintype H.verts] [Nonempty H.verts] [DecidableRel H.coe.Adj] :
    H.coe.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius ∧
      (H.coe.signlessLapSpectralRadius = G.signlessLapSpectralRadius ↔ Nonempty (H.coe ≃g G)) := by
  have hle : H.coe.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius := by
    let f : H.coe →g G := ⟨Subtype.val, fun h ↦ H.adj_sub h⟩
    exact f.signlessLapSpectralRadius_le_of_injective Subtype.val_injective
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    by_cases htop : H = ⊤
    · subst htop
      exact ⟨SimpleGraph.Subgraph.topIso⟩
    · exact absurd heq (ne_of_lt (hG.signlessLapSpectralRadius_coe_lt_of_ne_top htop))
  · rintro ⟨e⟩
    exact e.signlessLapSpectralRadius_eq

end

end Papers.arxiv_2608_26712
