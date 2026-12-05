module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhe Wei, Zhenzhen Lou, Changxiang He, "Signless Laplacian spectral conditions: Forbidden 4-cycle
and star embeddings", arXiv:2601.17726 (v1), https://arxiv.org/abs/2601.17726. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_17726/README.md. -/

public import Papers.arxiv_2601_17726.ExceptionalGraphs
public import Papers.arxiv_2601_17726.WangStarBounds

/-!
# Wang (2022) Adjacency Spectral $C_4$-or-Extremal Classification

Formalizes Theorem 1.1 of Section 1 of Wei, Lou, and He
(`arXiv:2601.17726v1`) inside `Papers.arxiv_2601_17726`:

- **Wang (2022) adjacency spectral classification (`thm_wang`)**: if a finite simple graph `G` of
  size `m ≥ 27` satisfies `√(m - 1) ≤ ρ(G)`, then either `G` contains a 4-cycle `cycleGraph 4` or
  `nonIsolatedSubgraph G` is isomorphic to one of $K_{1, m}$ (`starGraph (0 : Fin (m + 1))`),
  $S^+_{m, 1}$ (`starPlusMatching m 0`), $K^e_{1, m - 1}$ (`starWithPendantEdge m`), or
  $K_{1, m - 1} \cup P_2$ (`starIsolatedEdge m`).

## Main declarations

- `Papers.arxiv_2601_17726.thm_wang`

## Source correspondence

Corresponds to Section 1 (`\label{se-1}`, lines 98–101) of
`The_Q-spectral_existation_of_C4-submittied-5.tex`
(`arXiv:2601.17726v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_17726

open SimpleGraph
open scoped Finset

/-! ### 1. Classification of Off-Star Edges and Wang (2022) Theorem -/

section Wang

private lemma unique_off_star_edge_props {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hiso : IsIsolatedFree H) {m : ℕ} (hm : 2 ≤ m)
    (hcard : H.edgeFinset.card = m) {u₀ : W} (hdeg : H.degree u₀ = m - 1) :
    ∃ a b : W, H.Adj a b ∧ a ≠ u₀ ∧ b ≠ u₀ ∧
      (∀ x y : W, H.Adj x y ↔ s(x, y) = s(a, b) ∨
        (x = u₀ ∧ y ∈ H.neighborFinset u₀) ∨ (y = u₀ ∧ x ∈ H.neighborFinset u₀)) ∧
      (∀ v : W, v = u₀ ∨ v ∈ H.neighborFinset u₀ ∨ v = a ∨ v = b) := by
  classical
  let A := H.neighborFinset u₀; let E_star := A.image (fun u ↦ s(u₀, u))
  have ⟨hE_sub, hE_card⟩ := starEdges_subset_and_card H u₀
  have hdiff_card : (H.edgeFinset \ E_star).card = 1 := by
    rw [Finset.card_sdiff_of_subset hE_sub, hcard, hE_card, hdeg]; omega
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hdiff_card
  have he₀_mem : e₀ ∈ H.edgeFinset \ E_star := he₀ ▸ Finset.mem_singleton_self e₀
  have he₀_edge : e₀ ∈ H.edgeFinset := (Finset.mem_sdiff.mp he₀_mem).1
  have he₀_not : e₀ ∉ E_star := (Finset.mem_sdiff.mp he₀_mem).2
  induction e₀ using Sym2.ind with | _ a b =>
  have hab : H.Adj a b := H.mem_edgeFinset.mp he₀_edge
  have hau₀ : a ≠ u₀ := fun h ↦ by
    subst h; exact he₀_not (Finset.mem_image.mpr ⟨b, (H.mem_neighborFinset a b).mpr hab, rfl⟩)
  have hbu₀ : b ≠ u₀ := fun h ↦ by
    subst h
    exact he₀_not (Finset.mem_image.mpr ⟨a, (H.mem_neighborFinset b a).mpr hab.symm, Sym2.eq_swap⟩)
  have hH_eq : H.edgeFinset = insert s(a, b) E_star := by
    rw [show insert s(a, b) E_star = {s(a, b)} ∪ E_star from (Finset.singleton_union _ _).symm,
      ← he₀, Finset.sdiff_union_self_eq_union, Finset.union_eq_left.mpr hE_sub]
  have hadj_iff : ∀ x y : W, H.Adj x y ↔
      s(x, y) = s(a, b) ∨ (x = u₀ ∧ y ∈ A) ∨ (y = u₀ ∧ x ∈ A) := fun x y ↦ by
    refine ⟨fun hxy ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp
          (hH_eq ▸ H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hxy)) with h0 | hstar
      · exact Or.inl h0
      · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hstar
        rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · exact Or.inr (Or.inl ⟨hx.symm, hy ▸ hu⟩)
        · exact Or.inr (Or.inr ⟨hy.symm, hx ▸ hu⟩)
    · rintro (heq | ⟨rfl, hy⟩ | ⟨rfl, hx⟩)
      · exact H.mem_edgeFinset.mp (heq ▸ he₀_edge)
      · exact (H.mem_neighborFinset x y).mp hy
      · exact ((H.mem_neighborFinset y x).mp hx).symm
  refine ⟨a, b, hab, hau₀, hbu₀, hadj_iff, fun v ↦ ?_⟩
  obtain ⟨w, hvw⟩ := (H.degree_pos_iff_exists_adj v).mp (hiso.degree_pos v)
  rcases (hadj_iff v w).mp hvw with heq | ⟨rfl, _⟩ | ⟨_, hvA⟩
  · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hvA)

private lemma iso_starWithPendantEdge_of_off_star {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {m : ℕ} (hm : 3 ≤ m) {u₀ a b : W}
    (hA_card : (H.neighborFinset u₀).card = m - 1) (haA : a ∈ H.neighborFinset u₀)
    (hbA : b ∉ H.neighborFinset u₀) (hbu₀ : b ≠ u₀)
    (hadj_iff : ∀ x y : W, H.Adj x y ↔ s(x, y) = s(a, b) ∨
      (x = u₀ ∧ y ∈ H.neighborFinset u₀) ∨ (y = u₀ ∧ x ∈ H.neighborFinset u₀))
    (hcover : ∀ v : W, v = u₀ ∨ v ∈ H.neighborFinset u₀ ∨ v = a ∨ v = b) :
    Nonempty (H ≃g starWithPendantEdge m) := by
  classical
  let A := H.neighborFinset u₀
  have hau₀ : a ≠ u₀ := fun h ↦ by rw [h] at haA; exact H.notMem_neighborFinset_self u₀ haA
  have hab : a ≠ b := fun h ↦ hbA (h ▸ haA)
  have huniv : Finset.univ = insert b (insert u₀ A) := by
    ext v; simp only [Finset.mem_univ, Finset.mem_insert, true_iff]
    rcases hcover v with rfl | h | rfl | rfl <;> tauto
  have hcardW : Fintype.card W = m + 1 := by
    rw [← Finset.card_univ, huniv,
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, not_or]; exact ⟨hbu₀, hbA⟩),
      Finset.card_insert_of_notMem (H.notMem_neighborFinset_self u₀), hA_card]; omega
  let eRest : Fin (m - 2) ≃ {v : W // v ∈ A.erase a} := (Fintype.equivFinOfCardEq
    (by rw [Fintype.card_coe, Finset.card_erase_of_mem haA, hA_card]; omega)).symm
  let invF : Fin (m + 1) → W := fun i ↦
    if h0 : i.1 = 0 then u₀ else if h1 : i.1 = 1 then a else if hm' : i.1 = m then b
    else (eRest ⟨i.1 - 2, by have := i.isLt; omega⟩).1
  have hinv0 : ∀ i : Fin (m + 1), invF i = u₀ ↔ i.1 = 0 := fun i ↦ by
    dsimp only [invF]; split_ifs with h0 h1 hm'
    · simp [h0]
    · exact ⟨fun h ↦ absurd h hau₀, fun h ↦ by omega⟩
    · exact ⟨fun h ↦ absurd h hbu₀, fun h ↦ by omega⟩
    · exact ⟨fun h ↦ by
        have hm2 := (Finset.mem_erase.mp (eRest ⟨i.1 - 2, by have := i.isLt; omega⟩).2).2
        rw [h] at hm2; exact False.elim (H.notMem_neighborFinset_self u₀ hm2), fun h ↦ absurd h h0⟩
  have hinv_a : ∀ i : Fin (m + 1), invF i = a ↔ i.1 = 1 := fun i ↦ by
    dsimp only [invF]; split_ifs with h0 h1 hm'
    · exact ⟨fun h ↦ absurd h.symm hau₀, fun h ↦ by omega⟩
    · simp [h1]
    · exact ⟨fun h ↦ absurd h.symm hab, fun h ↦ by omega⟩
    · exact ⟨fun h ↦ absurd h
        (Finset.mem_erase.mp (eRest ⟨i.1 - 2, by have := i.isLt; omega⟩).2).1,
        fun h ↦ absurd h h1⟩
  have hinv_b : ∀ i : Fin (m + 1), invF i = b ↔ i.1 = m := fun i ↦ by
    dsimp only [invF]; split_ifs with h0 h1 hm'
    · exact ⟨fun h ↦ absurd h hbu₀.symm, fun h ↦ by omega⟩
    · exact ⟨fun h ↦ absurd h hab, fun h ↦ by omega⟩
    · simp [hm']
    · exact ⟨fun h ↦ by
        have hm2 := (Finset.mem_erase.mp (eRest ⟨i.1 - 2, by have := i.isLt; omega⟩).2).2
        rw [h] at hm2; exact False.elim (hbA hm2), fun h ↦ absurd h hm'⟩
  have hinv_A : ∀ i : Fin (m + 1), invF i ∈ A ↔ 1 ≤ i.1 ∧ i.1 < m := fun i ↦ by
    dsimp only [invF]; split_ifs with h0 h1 hm'
    · exact ⟨fun h ↦ absurd h (H.notMem_neighborFinset_self u₀), fun h ↦ by omega⟩
    · exact ⟨fun _ ↦ by omega, fun _ ↦ haA⟩
    · exact ⟨fun h ↦ absurd h hbA, fun h ↦ by omega⟩
    · have := i.isLt
      exact ⟨fun _ ↦ by omega, fun _ ↦ (Finset.mem_erase.mp (eRest ⟨i.1 - 2, by omega⟩).2).2⟩
  have hinj : Function.Injective invF := fun i j hij ↦ by
    by_cases hi0 : i.1 = 0
    · exact Fin.ext (hi0.trans ((hinv0 j).mp (hij.symm.trans ((hinv0 i).mpr hi0))).symm)
    · by_cases hi1 : i.1 = 1
      · exact Fin.ext (hi1.trans ((hinv_a j).mp (hij.symm.trans ((hinv_a i).mpr hi1))).symm)
      · by_cases him : i.1 = m
        · exact Fin.ext (him.trans ((hinv_b j).mp (hij.symm.trans ((hinv_b i).mpr him))).symm)
        · have hj0 : j.1 ≠ 0 := fun h ↦ hi0 ((hinv0 i).mp (hij.trans ((hinv0 j).mpr h)))
          have hj1 : j.1 ≠ 1 := fun h ↦ hi1 ((hinv_a i).mp (hij.trans ((hinv_a j).mpr h)))
          have hjm : j.1 ≠ m := fun h ↦ him ((hinv_b i).mp (hij.trans ((hinv_b j).mpr h)))
          simp only [invF, hi0, hi1, him, hj0, hj1, hjm, ↓reduceDIte] at hij
          have hval := congrArg Fin.val (eRest.injective (Subtype.ext hij))
          exact Fin.ext (by dsimp at hval; omega)
  let eqv : Fin (m + 1) ≃ W := Equiv.ofBijective invF
    ((Fintype.bijective_iff_injective_and_card invF).mpr ⟨hinj, by rw [Fintype.card_fin, hcardW]⟩)
  refine ⟨({ toEquiv := eqv, map_rel_iff' := fun {i j} ↦ ?_ } :
    starWithPendantEdge m ≃g H).symm⟩
  change H.Adj (invF i) (invF j) ↔ (starWithPendantEdge m).Adj i j
  rw [hadj_iff, starWithPendantEdge_adj, Sym2.eq_iff, hinv0 i, hinv0 j, hinv_a i, hinv_a j,
    hinv_b i, hinv_b j, hinv_A i, hinv_A j]; refine ⟨?_, ?_⟩
  · rintro (⟨⟨hi, hj⟩ | ⟨hi, hj⟩⟩ | ⟨hi, hj⟩ | ⟨hj, hi⟩)
    · exact ⟨fun h ↦ by subst h; omega, Or.inr (Or.inr (Or.inl ⟨hi, hj⟩))⟩
    · exact ⟨fun h ↦ by subst h; omega, Or.inr (Or.inr (Or.inr ⟨hi, hj⟩))⟩
    · exact ⟨fun h ↦ by subst h; omega, Or.inl ⟨hi, hj.2⟩⟩
    · exact ⟨fun h ↦ by subst h; omega, Or.inr (Or.inl ⟨hj, hi.2⟩)⟩
  · rintro ⟨hne, ⟨hi, hj⟩ | ⟨hj, hi⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩⟩
    · exact Or.inr (Or.inl ⟨hi, by by_contra! h0; exact hne (Fin.ext (by omega)), hj⟩)
    · exact Or.inr (Or.inr ⟨hj, by by_contra! h0; exact hne (Fin.ext (by omega)), hi⟩)
    · exact Or.inl (Or.inl ⟨hi, hj⟩)
    · exact Or.inl (Or.inr ⟨hi, hj⟩)

private lemma iso_starIsolatedEdge_of_off_star {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {m : ℕ} (hm : 3 ≤ m) {u₀ a b : W}
    (hA_card : (H.neighborFinset u₀).card = m - 1) (haA : a ∉ H.neighborFinset u₀)
    (hbA : b ∉ H.neighborFinset u₀) (hau₀ : a ≠ u₀) (hbu₀ : b ≠ u₀) (hab : a ≠ b)
    (hadj_iff : ∀ x y : W, H.Adj x y ↔ s(x, y) = s(a, b) ∨
      (x = u₀ ∧ y ∈ H.neighborFinset u₀) ∨ (y = u₀ ∧ x ∈ H.neighborFinset u₀))
    (hcover : ∀ v : W, v = u₀ ∨ v ∈ H.neighborFinset u₀ ∨ v = a ∨ v = b) :
    Nonempty (H ≃g starIsolatedEdge m) := by
  classical
  let A := H.neighborFinset u₀
  have huniv : Finset.univ = insert a (insert b (insert u₀ A)) := by
    ext v; simp only [Finset.mem_univ, Finset.mem_insert, true_iff]
    rcases hcover v with rfl | h | rfl | rfl <;> tauto
  have hcardW : Fintype.card W = m + 2 := by
    rw [← Finset.card_univ, huniv,
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, not_or]; exact ⟨hab, hau₀, haA⟩),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, not_or]; exact ⟨hbu₀, hbA⟩),
      Finset.card_insert_of_notMem (H.notMem_neighborFinset_self u₀), hA_card]; omega
  let eA : Fin (m - 1) ≃ {v : W // v ∈ A} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA_card])).symm
  let invF : Fin m ⊕ Fin 2 → W
    | .inl i => if h0 : i.1 = 0 then u₀ else (eA ⟨i.1 - 1, by have := i.isLt; omega⟩).1
    | .inr j => if j = 0 then a else b
  have hmemA_inl : ∀ i : Fin m, invF (.inl i) ∈ A ↔ i.1 ≠ 0 := fun i ↦ by
    dsimp only [invF]; split_ifs with h0
    · exact ⟨fun h ↦ absurd h (H.notMem_neighborFinset_self u₀), fun h ↦ absurd h0 h⟩
    · exact ⟨fun _ ↦ h0, fun _ ↦ (eA ⟨i.1 - 1, by have := i.isLt; omega⟩).2⟩
  have heq0_inl : ∀ i : Fin m, invF (.inl i) = u₀ ↔ i.1 = 0 := fun i ↦ by
    dsimp only [invF]; split_ifs with h0
    · simp [h0]
    · exact ⟨fun h ↦ by
        have hm2 := (eA ⟨i.1 - 1, by have := i.isLt; omega⟩).2
        rw [h] at hm2; exact False.elim (H.notMem_neighborFinset_self u₀ hm2), fun h ↦ absurd h h0⟩
  have hne_ab_inl : ∀ i : Fin m, invF (.inl i) ≠ a ∧ invF (.inl i) ≠ b := fun i ↦ by
    dsimp only [invF]; split_ifs with h0
    · exact ⟨hau₀.symm, hbu₀.symm⟩
    · have hiA : (eA ⟨i.1 - 1, by have := i.isLt; omega⟩).1 ∈ A := (eA _).2
      exact ⟨fun h ↦ by rw [h] at hiA; exact haA hiA, fun h ↦ by rw [h] at hiA; exact hbA hiA⟩
  have hinj : Function.Injective invF := by
    rintro (ix | jx) (iy | jy) hij
    · dsimp only [invF] at hij; split_ifs at hij with hix hiy
      · exact congrArg Sum.inl (Fin.ext (hix.trans hiy.symm))
      · have hm2 := (eA ⟨iy.1 - 1, by have := iy.isLt; omega⟩).2
        rw [← hij] at hm2; exact absurd hm2 (H.notMem_neighborFinset_self u₀)
      · have hm2 := (eA ⟨ix.1 - 1, by have := ix.isLt; omega⟩).2
        rw [hij] at hm2; exact absurd hm2 (H.notMem_neighborFinset_self u₀)
      · exact congrArg Sum.inl (Fin.ext (by
          have := congrArg Fin.val (eA.injective (Subtype.ext hij)); dsimp at this; omega))
    · have hxab := hne_ab_inl ix; fin_cases jy <;> simp only [invF] at hij
      exacts [absurd hij hxab.1, absurd hij hxab.2]
    · have hyab := hne_ab_inl iy; fin_cases jx <;> simp only [invF] at hij
      exacts [absurd hij.symm hyab.1, absurd hij.symm hyab.2]
    · fin_cases jx <;> fin_cases jy <;> simp only [invF] at hij
      exacts [rfl, absurd hij hab, absurd hij.symm hab, rfl]
  let eqv : Fin m ⊕ Fin 2 ≃ W := Equiv.ofBijective invF
    ((Fintype.bijective_iff_injective_and_card invF).mpr
      ⟨hinj, by simp [Fintype.card_sum, Fintype.card_fin, hcardW]⟩)
  refine ⟨({ toEquiv := eqv, map_rel_iff' := fun {x y} ↦ ?_ } :
    starIsolatedEdge m ≃g H).symm⟩
  change H.Adj (invF x) (invF y) ↔ (starIsolatedEdge m).Adj x y
  rw [hadj_iff, starIsolatedEdge_adj, Sym2.eq_iff]
  rcases x with ix | jx <;> rcases y with iy | jy
  · have hxab := hne_ab_inl ix; have hyab := hne_ab_inl iy
    rw [heq0_inl ix, heq0_inl iy, hmemA_inl ix, hmemA_inl iy]
    simp only [hxab.1, hxab.2, hyab.1, hyab.2, false_and, or_self, false_or, ne_eq, Fin.ext_iff]
    omega
  · have hxab := hne_ab_inl ix
    fin_cases jy <;> simp [invF, hxab.1, hxab.2, hau₀, hbu₀, hab, hab.symm, haA, hbA]
  · have hyab := hne_ab_inl iy
    fin_cases jx <;> simp [invF, hyab.1, hyab.2, hau₀, hbu₀, hab, hab.symm, haA, hbA]
  · fin_cases jx <;> fin_cases jy <;> simp [invF, hau₀, hbu₀, hab, hab.symm]

/-- **Wang (2022) adjacency spectral $C_4$-or-extremal classification**: if `G`
is a finite simple graph with `m ≥ 27` edges and `√(m - 1) ≤ ρ(G)`, then either `G` contains a
4-cycle `cycleGraph 4` or `nonIsolatedSubgraph G` is isomorphic to `starGraph (0 : Fin (m + 1))`,
`starPlusMatching m 0`, `starWithPendantEdge m`, or `starIsolatedEdge m`. -/
theorem thm_wang {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (hm : 27 ≤ m) (hcard : G.edgeFinset.card = m)
    (hρ : Real.sqrt ((m : ℝ) - 1) ≤ G.adjSpectralRadius) :
    ¬ (cycleGraph 4).Free G ∨
      Nonempty (nonIsolatedSubgraph G ≃g starGraph (0 : Fin (m + 1))) ∨
      Nonempty (nonIsolatedSubgraph G ≃g starPlusMatching m 0) ∨
      Nonempty (nonIsolatedSubgraph G ≃g starWithPendantEdge m) ∨
      Nonempty (nonIsolatedSubgraph G ≃g starIsolatedEdge m) := by
  classical
  by_cases hc4 : (cycleGraph 4).Free G
  · right
    have hm_R : (27 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h5_lt_sq : (5 : ℝ) < Real.sqrt ((m : ℝ) - 1) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith only [hm_R]
    let H := nonIsolatedSubgraph G
    have hH_iso : IsIsolatedFree H := isIsolatedFree_induce_pos_degree
    have hH_card : H.edgeFinset.card = m := card_edgeFinset_induce_pos_degree.trans hcard
    have hH_c4 : (cycleGraph 4).Free H := free_induce hc4 {v : V | 0 < G.degree v}
    have hH_ρ_ge : G.adjSpectralRadius ≤ H.adjSpectralRadius :=
      adjSpectralRadius_le_nonIsolatedSubgraph (by linarith only [h5_lt_sq, hρ])
    have hH_ρ5 : 5 < H.adjSpectralRadius := (h5_lt_sq.trans_le hρ).trans_le hH_ρ_ge
    have hH_m1_le : (m : ℝ) - 1 ≤ H.adjSpectralRadius ^ 2 := by
      rw [← Real.sq_sqrt (by linarith only [hm_R] : (0 : ℝ) ≤ (m : ℝ) - 1)]
      exact sq_le_sq' (by linarith only [Real.sqrt_nonneg ((m : ℝ) - 1), hρ, hH_ρ_ge])
        (hρ.trans hH_ρ_ge)
    have : Nonempty {v : V | 0 < G.degree v} :=
      nonempty_of_card_edgeFinset_pos (by rw [hH_card]; omega)
    obtain ⟨C, hC_conn, hC_ρ⟩ := exists_connectedComponent_adjSpectralRadius_eq H
    let HC := H.induce C.supp
    obtain ⟨uStar, hdeg_ge⟩ := exists_degree_ge_of_free_cycleGraph_four (k := 1) hC_conn
      (free_induce hH_c4 C.supp) (by omega) (hH_card ▸ card_edgeFinset_induce_le H C.supp)
      (by simpa [hC_ρ] using hH_m1_le) (by rw [hC_ρ]; norm_num; exact hH_ρ5)
    let u₀ := uStar.1
    have hu₀_deg_eq : H.degree u₀ = HC.degree uStar :=
      (degree_induce_connectedComponent C uStar).symm
    have hdeg_le_m : H.degree u₀ ≤ m := by
      rw [← hH_card, ← H.card_incidenceFinset_eq_degree u₀]
      exact Finset.card_le_card fun e he ↦ H.mem_edgeFinset.mpr (H.mem_incidenceFinset.mp he).1
    have hdeg_ge' : m - 1 ≤ H.degree u₀ := hu₀_deg_eq ▸ hdeg_ge
    rcases eq_or_lt_of_le hdeg_le_m with hm_eq | hm_lt
    · exact Or.inl (iso_starGraph_of_degree_eq_card_edgeFinset hH_iso hH_card hm_eq)
    · have hm_deg : H.degree u₀ = m - 1 := by omega
      right
      obtain ⟨a, b, hab, hau₀, hbu₀, hadj_iff, hcover⟩ :=
        unique_off_star_edge_props hH_iso (by omega) hH_card hm_deg
      let A := H.neighborFinset u₀
      have hA_card : A.card = m - 1 := (H.card_neighborFinset_eq_degree u₀).trans hm_deg
      by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A
      · left
        have huniv : Finset.univ = insert u₀ A := by
          ext v; simp only [Finset.mem_univ, Finset.mem_insert, true_iff]
          rcases hcover v with rfl | hvA | rfl | rfl <;>
            [exact Or.inl rfl; exact Or.inr hvA; exact Or.inr haA; exact Or.inr hbA]
        have hdegA : ∀ u ∈ A, (H.neighborFinset u ∩ A).card ≤ 1 := fun u hu ↦
          card_inter_neighborFinset_le_one_of_free_cycleGraph_four hH_c4
            fun h ↦ by rw [h] at hu; exact H.notMem_neighborFinset_self u₀ hu
        have hedgeA : (H.induce (A : Set {v : V | 0 < G.degree v})).edgeFinset =
            {s(⟨a, haA⟩, ⟨b, hbA⟩)} := by
          ext e; induction e using Sym2.ind with | _ x y =>
          simp only [mem_edgeFinset, mem_edgeSet, induce_adj, Finset.mem_singleton]
          rw [hadj_iff x.1 y.1]
          have hx0 : x.1 ≠ u₀ := fun h ↦ by
            have hx2 := x.2; rw [h] at hx2; exact H.notMem_neighborFinset_self u₀ hx2
          have hy0 : y.1 ≠ u₀ := fun h ↦ by
            have hy2 := y.2; rw [h] at hy2; exact H.notMem_neighborFinset_self u₀ hy2
          simp only [hx0, hy0, false_and, or_false, Sym2.eq_iff, Subtype.ext_iff]
        exact iso_starPlusMatching_of_neighborSet_eq u₀ (by omega) hA_card huniv hdegA
          (by rw [hedgeA, Finset.card_singleton])
      · right; left
        exact iso_starWithPendantEdge_of_off_star (by omega) hA_card haA hbA hbu₀ hadj_iff hcover
      · right; left
        have hadj_iff' : ∀ x y : {v : V | 0 < G.degree v}, H.Adj x y ↔
            s(x, y) = s(b, a) ∨ (x = u₀ ∧ y ∈ A) ∨ (y = u₀ ∧ x ∈ A) := fun x y ↦ by
          rw [Sym2.eq_swap (a := b) (b := a)]; exact hadj_iff x y
        have hcover' : ∀ v, v = u₀ ∨ v ∈ A ∨ v = b ∨ v = a := fun v ↦ by
          rcases hcover v with rfl | h | rfl | rfl <;>
            [exact Or.inl rfl; exact Or.inr (Or.inl h);
             exact Or.inr (Or.inr (Or.inr rfl)); exact Or.inr (Or.inr (Or.inl rfl))]
        exact iso_starWithPendantEdge_of_off_star (by omega) hA_card hbA haA hau₀ hadj_iff' hcover'
      · right; right
        exact iso_starIsolatedEdge_of_off_star (by omega) hA_card haA hbA hau₀ hbu₀ hab.ne
          hadj_iff hcover
  · exact Or.inl hc4

end Wang

end Papers.arxiv_2601_17726
