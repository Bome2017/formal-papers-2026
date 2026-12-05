module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew I. Jones, Zachary Winkeler,
   "Counting Strict Gridlock on Graphs", arXiv:2603.18289, https://arxiv.org/abs/2603.18289v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18289.BivalentRecurrence

/-!
# Algorithmic Polynomiality and the Degree-Three Example

This module completes Section 3.1 and Section 3.2 of `arXiv:2603.18289v1`:

1. Multi-leaf subdivision invariance and bivalent-neighbor accumulation for `NVGraph`.
2. Algorithmic termination and polynomiality (`thm:polynomial`, Section 3.2 `main.tex:451-466`)
   by reducing any finite `NVGraph` to a `ℤ`-linear combination of monomials `k^p` via
   `loCountNV_subdivideEdge_of_degree_eq_one`, `loCountNV_any_degree`, `loCountNV_recurrence`, and
   `bivalentDense_loCountNV_eq_pow`.
3. The degree-three recursion tree example (`fig:deg_three_recur`, `main.tex:264-269`), proving
   $\LO_k(G) = 3k^2 - 2k$ via leaf-edge subdivision, `loCount_trivalent`, and
   `bivalentDense_loCount_eq_pow`.

## Main declarations

* `Papers.arxiv_2603_18289.loCountNV_eq_sum_powers`,
  `Papers.arxiv_2603_18289.loPolyNV_eq_sum_monomials`,
  `Papers.arxiv_2603_18289.loPoly_eq_sum_monomials`,
  `Papers.arxiv_2603_18289.lo_is_polynomial_algorithmic`: algorithmic polynomiality
  (`thm:polynomial`).
* `Papers.arxiv_2603_18289.loPoly_trivalent`: polynomial form of `thm:trivalent`.
* `Papers.arxiv_2603_18289.degThreeRecurGraph`,
  `Papers.arxiv_2603_18289.loCount_degThreeRecurGraph`,
  `Papers.arxiv_2603_18289.loPoly_degThreeRecurGraph`: 10-vertex degree-three recursion tree
  example (`fig:deg_three_recur`, `degree_three_recursion.png`).

## Source correspondence

Corresponds to `fig:deg_three_recur` (`main.tex:264-269`) and the algorithmic proof of
`thm:polynomial` in Section 3.2 (`main.tex:451-466`) of `arXiv:2603.18289v1`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2603_18289

open _root_.SimpleGraph Finset
open scoped Papers.arxiv_2603_18289

public section

section LeafSubdivisionClosure

private lemma subdivideEdge_degree_inr {U : Type*} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} [DecidableRel G.Adj] {u w : U} (huw : G.Adj u w) :
    (G.subdivideEdge s(u, w)).degree (.inr ()) = 2 := by
  have hnbr : (G.subdivideEdge s(u, w)).neighborFinset (.inr ()) = {.inl u, .inl w} := by
    ext a; rw [mem_neighborFinset]
    cases a with
    | inl x => rw [subdivideEdge_adj_inr_inl]; simp [Sym2.mem_iff]
    | inr p => simp
  rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_pair (Sum.inl_injective.ne huw.ne)]

private lemma subdivideEdge_degree_inl {U : Type*} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} [DecidableRel G.Adj] {u w : U} (huw : G.Adj u w) (x : U) :
    (G.subdivideEdge s(u, w)).degree (.inl x) = G.degree x := by
  rw [← card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  let φ : U → U ⊕ Unit :=
    fun y ↦ if (x = u ∧ y = w) ∨ (x = w ∧ y = u) then .inr () else .inl y
  let ψ : U ⊕ Unit → U := Sum.elim id (fun _ ↦ if x = u then w else u)
  refine (Finset.card_bij' (fun y _ ↦ φ y) (fun a _ ↦ ψ a) ?_ ?_ ?_ ?_).symm
  · intro y hy; rw [mem_neighborFinset] at hy ⊢; dsimp only [φ]
    split_ifs with hxy
    · rw [subdivideEdge_adj_inl_inr, Sym2.mem_iff]
      rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rw [subdivideEdge_adj_inl_inl]
      refine ⟨hy, fun hsym ↦ hxy ?_⟩; rw [Sym2.eq_iff] at hsym; exact hsym
  · intro a ha; rw [mem_neighborFinset] at ha ⊢; dsimp only [ψ]
    rcases a with y | ⟨⟩
    · rw [subdivideEdge_adj_inl_inl] at ha; exact ha.1
    · rw [subdivideEdge_adj_inl_inr, Sym2.mem_iff] at ha
      dsimp only [Sum.elim]
      split_ifs with hxu
      · exact hxu ▸ huw
      · rw [ha.resolve_left hxu]; exact huw.symm
  · intro y hy; rw [mem_neighborFinset] at hy; dsimp only [φ, ψ]
    by_cases hcond : (x = u ∧ y = w) ∨ (x = w ∧ y = u)
    · simp only [hcond, ↓reduceIte, Sum.elim_inr]
      rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · split_ifs with h <;> [exact h; rfl]
    · simp only [hcond, ↓reduceIte, Sum.elim_inl, id_eq]
  · intro a ha; rw [mem_neighborFinset] at ha
    rcases a with y | ⟨⟩
    · rw [subdivideEdge_adj_inl_inl] at ha
      dsimp only [φ, ψ, Sum.elim, id]
      split_ifs with hcond
      · exfalso; apply ha.2; rw [Sym2.eq_iff]; exact hcond
      · rfl
    · rw [subdivideEdge_adj_inl_inr, Sym2.mem_iff] at ha
      dsimp only [φ, ψ, Sum.elim]
      by_cases hxu : x = u
      · simp [hxu]
      · have hxw : x = w := ha.resolve_left hxu
        simp [hxw]

private lemma bivalentNeighborCount_subdivideEdge_inl_all {U : Type*} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} [DecidableRel G.Adj] {u w : U} (huw : G.Adj u w) (hdegw : G.degree w = 1)
    (x : U) :
    bivalentNeighborCount G x ≤ bivalentNeighborCount (G.subdivideEdge s(u, w)) (.inl x) := by
  by_cases hxw : x = w
  · subst hxw
    have hle : bivalentNeighborCount G x ≤ 1 :=
      (bivalentNeighborCount_le_degree G x).trans_eq hdegw
    have hge : 1 ≤ bivalentNeighborCount (G.subdivideEdge s(u, x)) (.inl x) := by
      rw [bivalentNeighborCount_def, Nat.succ_le_iff, Finset.card_pos]
      refine ⟨.inr (), mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr ?_,
        subdivideEdge_degree_inr huw⟩⟩
      rw [subdivideEdge_adj_inl_inr, Sym2.mem_iff]; exact Or.inr rfl
    exact hle.trans hge
  · rw [bivalentNeighborCount_def, bivalentNeighborCount_def]
    refine Finset.card_le_card_of_injOn Sum.inl ?_ (fun _ _ _ _ h ↦ Sum.inl.inj h)
    intro y hy; simp only [mem_coe, mem_filter, mem_neighborFinset] at hy ⊢
    have hyw : y ≠ w := fun h ↦ by rw [h, hdegw] at hy; omega
    refine ⟨(subdivideEdge_adj_inl_inl G s(u, w) x y).mpr ⟨hy.1, fun hsym ↦ ?_⟩, ?_⟩
    · have hwmem : w ∈ s(u, w) := Sym2.mem_mk_right u w
      rw [← hsym, Sym2.mem_iff] at hwmem
      exact hwmem.elim (fun h ↦ hxw h.symm) (fun h ↦ hyw h.symm)
    · rw [subdivideEdge_degree_inl huw y, hy.2]

private lemma bivalentNeighborCount_subdivideEdge_inl_self {U : Type*} [Fintype U]
    [DecidableEq U] {G : SimpleGraph U} [DecidableRel G.Adj] {u w : U}
    (huw : G.Adj u w) (hdegw : G.degree w = 1) :
    bivalentNeighborCount G u + 1 ≤
      bivalentNeighborCount (G.subdivideEdge s(u, w)) (.inl u) := by
  let S₀ := ((G.neighborFinset u).filter fun y ↦ G.degree y = 2).image (Sum.inl : U → U ⊕ Unit)
  have hdisj : Disjoint S₀ {.inr ()} := by
    rw [Finset.disjoint_singleton_right, mem_image]
    rintro ⟨y, _, h⟩; cases h
  have hcard : S₀.card + 1 = bivalentNeighborCount G u + 1 := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, bivalentNeighborCount_def]
  rw [← hcard, ← Finset.card_singleton (.inr () : U ⊕ Unit), ← Finset.card_union_of_disjoint hdisj,
    bivalentNeighborCount_def]
  refine Finset.card_le_card fun a ha ↦ ?_
  rw [mem_union, mem_singleton, mem_image] at ha
  rcases ha with ⟨y, hy, rfl⟩ | rfl
  · simp only [mem_filter, mem_neighborFinset] at hy ⊢
    have hyw : y ≠ w := fun h ↦ by rw [h, hdegw] at hy; omega
    refine ⟨(subdivideEdge_adj_inl_inl G s(u, w) u y).mpr ⟨hy.1, fun hsym ↦ ?_⟩, ?_⟩
    · rw [Sym2.eq_iff] at hsym
      exact hsym.elim (fun h ↦ hyw h.2) (fun h ↦ huw.ne h.1)
    · rw [subdivideEdge_degree_inl huw y, hy.2]
  · refine mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr ?_, subdivideEdge_degree_inr huw⟩
    rw [subdivideEdge_adj_inl_inr, Sym2.mem_iff]; exact Or.inl rfl

private lemma bivalentNeighborCount_subdivideEdge_inl_leaf {U : Type*} [Fintype U]
    [DecidableEq U] {G : SimpleGraph U} [DecidableRel G.Adj] {u w : U} (huw : G.Adj u w) :
    1 ≤ bivalentNeighborCount (G.subdivideEdge s(u, w)) (.inl w) := by
  rw [bivalentNeighborCount_def, Nat.succ_le_iff, Finset.card_pos]
  refine ⟨.inr (), mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr ?_,
    subdivideEdge_degree_inr huw⟩⟩
  rw [subdivideEdge_adj_inl_inr, Sym2.mem_iff]; exact Or.inr rfl

private lemma exists_bivalent_subdiv_of_leaves.{u} :
    ∀ (m : ℕ) {U : Type u} [Fintype U] [DecidableEq U]
      (H : NVGraph U) [DecidableRel H.voting.Adj] (u : U) (f : Fin m ↪ U),
      (∀ i, H.voting.degree (f i) = 1 ∧ H.voting.Adj u (f i)) →
      ∃ (U' : Type u) (_ : Fintype U') (_ : DecidableEq U')
        (H' : NVGraph U') (_ : DecidableRel H'.voting.Adj) (ι : U ↪ U'),
        (∀ k, loCountNV H' k = loCountNV H k) ∧
        (∀ x : U, H'.voting.degree (ι x) = H.voting.degree x) ∧
        (∀ x : U, bivalentNeighborCount H.voting x ≤ bivalentNeighborCount H'.voting (ι x)) ∧
        (bivalentNeighborCount H.voting u + m ≤ bivalentNeighborCount H'.voting (ι u)) ∧
        (∀ i : Fin m, 1 ≤ bivalentNeighborCount H'.voting (ι (f i))) ∧
        (∀ z : U', z ∉ Set.range ι → H'.voting.degree z = 2)
  | 0, U, _, _, H, _, u, f, _ =>
    ⟨U, inferInstance, inferInstance, H, inferInstance, Function.Embedding.refl U,
      fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ le_rfl, le_rfl, fun i ↦ Fin.elim0 i,
      fun z hz ↦ absurd ⟨z, rfl⟩ hz⟩
  | m + 1, U, _, _, H, _, u, f, hleaf => by
    let w₀ : U := f 0
    have h0 := hleaf 0
    let H₁ : NVGraph (U ⊕ Unit) := H.subdivideEdge s(u, w₀)
    let ι₁ : U ↪ U ⊕ Unit := Function.Embedding.inl
    let f₁ : Fin m ↪ U ⊕ Unit := (Fin.succEmb m).trans (f.trans ι₁)
    have hleaf₁ : ∀ i : Fin m, H₁.voting.degree (f₁ i) = 1 ∧ H₁.voting.Adj (.inl u) (f₁ i) :=
      fun i ↦ by
        have hi := hleaf i.succ
        have hne_w : f i.succ ≠ w₀ := fun h ↦ (Fin.succ_ne_zero i) (f.injective h)
        refine ⟨(subdivideEdge_degree_inl h0.2 (f i.succ)).trans hi.1, ?_⟩
        change (H.voting.subdivideEdge s(u, w₀)).Adj (.inl u) (.inl (f i.succ))
        rw [subdivideEdge_adj_inl_inl]
        refine ⟨hi.2, fun hsym ↦ ?_⟩
        rw [Sym2.eq_iff] at hsym
        exact hsym.elim (fun h ↦ hne_w h.2) (fun h ↦ hi.2.ne h.2.symm)
    obtain ⟨U', _, _, H', _, ι₂, hlo', hdeg', hbiv_all', hbiv_u', hbiv_f', hout'⟩ :=
      exists_bivalent_subdiv_of_leaves m H₁ (.inl u) f₁ hleaf₁
    let ι : U ↪ U' := ι₁.trans ι₂
    refine ⟨U', inferInstance, inferInstance, H', inferInstance, ι, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      exact (hlo' k).trans (loCountNV_subdivideEdge_of_degree_eq_one h0.1 h0.2 k)
    · intro x
      exact (hdeg' (.inl x)).trans (subdivideEdge_degree_inl h0.2 x)
    · intro x
      exact (bivalentNeighborCount_subdivideEdge_inl_all h0.2 h0.1 x).trans (hbiv_all' (.inl x))
    · have hstep := bivalentNeighborCount_subdivideEdge_inl_self h0.2 h0.1
      change bivalentNeighborCount H.voting u + 1 ≤
        bivalentNeighborCount H₁.voting (.inl u) at hstep
      have hmid : bivalentNeighborCount H₁.voting (.inl u) + m ≤
          bivalentNeighborCount H'.voting (ι u) := hbiv_u'
      omega
    · refine Fin.cases ?_ (fun i ↦ hbiv_f' i)
      exact (bivalentNeighborCount_subdivideEdge_inl_leaf h0.2).trans (hbiv_all' (.inl w₀))
    · intro z hz
      by_cases hz₂ : z ∈ Set.range ι₂
      · obtain ⟨y, rfl⟩ := hz₂
        rcases y with x | ⟨⟩
        · exact absurd ⟨x, rfl⟩ hz
        · exact (hdeg' (.inr ())).trans (subdivideEdge_degree_inr h0.2)
      · exact hout' z hz₂

end LeafSubdivisionClosure

section AlgorithmicPolynomiality

private lemma bivalentNeighborCount_modify_inl_v_ge_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] {v : V} (ℓ : ℕ) {S : Finset V}
    (hS : S ⊆ G.voting.neighborFinset v) (𝒯 : Finset (Finset V)) :
    S.card ≤ bivalentNeighborCount (G.modify v ℓ S 𝒯).voting (.inl v) := by
  rw [bivalentNeighborCount_def, ← Fintype.card_coe S]
  refine Finset.card_le_card_of_injOn (fun w : ↥S ↦ (.inr (.inl w) : V ⊕ ↥S ⊕ Fin ℓ)) ?_
    (fun _ _ _ _ h ↦ Sum.inl.inj (Sum.inr.inj h))
  intro w _
  simp only [mem_coe, mem_filter, mem_neighborFinset, NVGraph.modify_voting_adj_inl_inr_inl,
    true_or, true_and]
  exact modify_voting_degree_inr_inl G ℓ hS 𝒯 w

private lemma bivalentNeighborCount_modify_of_subset_nonbiv {V : Type*} [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] {v : V} (ℓ : ℕ) {S : Finset V}
    (hS : S ⊆ G.voting.neighborFinset v) (hS_nb : ∀ w ∈ S, G.voting.degree w ≠ 2)
    (𝒯 : Finset (Finset V)) :
    bivalentNeighborCount G.voting v + S.card ≤
      bivalentNeighborCount (G.modify v ℓ S 𝒯).voting (.inl v) := by
  let B₀ := ((G.voting.neighborFinset v).filter fun y ↦ G.voting.degree y = 2).image
    (Sum.inl : V → V ⊕ ↥S ⊕ Fin ℓ)
  let B₁ := (Finset.univ : Finset (↥S)).image (fun w ↦ (.inr (.inl w) : V ⊕ ↥S ⊕ Fin ℓ))
  have hdisj : Disjoint B₀ B₁ := by
    rw [Finset.disjoint_left]; intro z hz₀ hz₁
    obtain ⟨_, _, rfl⟩ := mem_image.mp hz₀
    obtain ⟨_, _, h⟩ := mem_image.mp hz₁; cases h
  have hB₀ : B₀.card = bivalentNeighborCount G.voting v := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, bivalentNeighborCount_def]
  have hB₁ : B₁.card = S.card := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)),
      Finset.card_univ, Fintype.card_coe]
  rw [← hB₀, ← hB₁, ← Finset.card_union_of_disjoint hdisj, bivalentNeighborCount_def]
  refine Finset.card_le_card fun z hz ↦ ?_
  rw [mem_union, mem_image, mem_image] at hz
  rcases hz with ⟨y, hy, rfl⟩ | ⟨w, _, rfl⟩
  · simp only [mem_filter, G.voting.mem_neighborFinset] at hy
    have hyS : y ∉ S := fun h ↦ hS_nb y h hy.2
    refine mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr ?_, ?_⟩
    · rw [NVGraph.modify_voting_adj_inl_inl]
      exact ⟨hy.1, fun h ↦ h.elim (fun h1 ↦ hyS h1.2) (fun h2 ↦ hy.1.ne.symm h2.1)⟩
    · rw [modify_voting_degree_inl_ne G ℓ hS 𝒯 hy.1.ne.symm, hy.2]
  · exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr (by simp),
      modify_voting_degree_inr_inl G ℓ hS 𝒯 w⟩

private def badVertices {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  Finset.univ.filter fun u ↦ G.degree u ≠ 2 ∧ 2 * bivalentNeighborCount G u ≤ G.degree u

private def badPotential {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ u ∈ badVertices G, (G.degree u - bivalentNeighborCount G u)

private lemma isBivalentDense_of_badPotential_eq_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ u : V, 0 < G.degree u)
    (hzero : badPotential G = 0) : IsBivalentDense G := by
  rw [isBivalentDense_iff]
  intro u hu; by_contra hle; push Not at hle
  have hu_mem : u ∈ badVertices G := mem_filter.mpr ⟨mem_univ u, hu, hle⟩
  have hdiff : G.degree u - bivalentNeighborCount G u = 0 :=
    (Finset.sum_eq_zero_iff.mp hzero) u hu_mem
  have hpos := hdeg u
  omega

private def badContrib {W : Type*} [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj]
    (w : W) : ℕ :=
  if K.degree w ≠ 2 ∧ 2 * bivalentNeighborCount K w ≤ K.degree w then
    K.degree w - bivalentNeighborCount K w
  else 0

private lemma badPotential_drop {V U' : Type*} [Fintype V] [Fintype U']
    {G : SimpleGraph V} [DecidableRel G.Adj] {H' : SimpleGraph U'}
    [DecidableRel H'.Adj] (ι : V ↪ U') (v : V) (hv : v ∈ badVertices G) (hv_pos : 0 < G.degree v)
    (hother : ∀ x : V, x ≠ v →
      H'.degree (ι x) = G.degree x ∧ bivalentNeighborCount G x ≤ bivalentNeighborCount H' (ι x))
    (houtside : ∀ z : U', z ∉ Set.range ι → z ∉ badVertices H')
    (hatv : ι v ∉ badVertices H' ∨
      (H'.degree (ι v) = G.degree v ∧
        bivalentNeighborCount G v < bivalentNeighborCount H' (ι v))) :
    badPotential H' < badPotential G := by
  classical
  have hsub : badVertices H' ⊆ (badVertices G).image ι := by
    intro z hz
    have hz_rng : z ∈ Set.range ι := by
      by_contra hnot; exact houtside z hnot hz
    obtain ⟨x, rfl⟩ := hz_rng
    refine mem_image.mpr ⟨x, ?_, rfl⟩
    by_cases hxv : x = v
    · subst hxv; exact hv
    · have hx := hother x hxv
      simp only [badVertices, mem_filter, mem_univ, true_and] at hz ⊢
      exact ⟨hx.1 ▸ hz.1, by omega⟩
  have hle_sum : badPotential H' ≤ ∑ x ∈ badVertices G, badContrib H' (ι x) := by
    rw [badPotential]
    calc ∑ z ∈ badVertices H', (H'.degree z - bivalentNeighborCount H' z)
        = ∑ z ∈ badVertices H', badContrib H' z := Finset.sum_congr rfl fun z hz ↦ by
          dsimp only [badContrib]; split_ifs with hc
          · rfl
          · exact absurd (mem_filter.mp hz).2 hc
      _ ≤ ∑ z ∈ (badVertices G).image ι, badContrib H' z := Finset.sum_le_sum_of_subset hsub
      _ = ∑ x ∈ badVertices G, badContrib H' (ι x) :=
          Finset.sum_image (fun _ _ _ _ h ↦ ι.injective h)
  have hle_other : ∀ x ∈ (badVertices G).erase v,
      badContrib H' (ι x) ≤ G.degree x - bivalentNeighborCount G x := by
    intro x hx
    obtain ⟨hxv, _⟩ := mem_erase.mp hx
    have hx' := hother x hxv
    dsimp only [badContrib]; split_ifs
    · omega
    · exact Nat.zero_le _
  have hlt_v : badContrib H' (ι v) < G.degree v - bivalentNeighborCount G v := by
    have hv' := (mem_filter.mp hv).2
    rcases hatv with hnot | ⟨_, hbv⟩
    · dsimp only [badContrib]; split_ifs with hc
      · exact absurd (mem_filter.mpr ⟨mem_univ (ι v), hc⟩) hnot
      · omega
    · dsimp only [badContrib]; split_ifs <;> omega
  have hsum_drop : ∑ x ∈ badVertices G, badContrib H' (ι x) < badPotential G := by
    rw [badPotential, ← Finset.add_sum_erase (badVertices G) (fun x ↦ badContrib H' (ι x)) hv,
      ← Finset.add_sum_erase (badVertices G)
        (fun x ↦ G.degree x - bivalentNeighborCount G x) hv]
    have hrest := Finset.sum_le_sum hle_other
    omega
  exact lt_of_le_of_lt hle_sum hsum_drop

private def IsSumOfPowers (f : ℕ → ℤ) : Prop :=
  ∃ terms : List (ℤ × ℕ), ∀ k : ℕ, f k = (terms.map fun (c, p) ↦ c * (k : ℤ) ^ p).sum

private lemma isSumOfPowers_zero : IsSumOfPowers (fun _ ↦ (0 : ℤ)) :=
  ⟨[], fun _ ↦ rfl⟩

private lemma isSumOfPowers_pow (p : ℕ) : IsSumOfPowers (fun k ↦ ((k : ℤ) ^ p)) :=
  ⟨[(1, p)], fun _ ↦ by simp⟩

private lemma isSumOfPowers_add {f g : ℕ → ℤ} (hf : IsSumOfPowers f) (hg : IsSumOfPowers g) :
    IsSumOfPowers (fun k ↦ f k + g k) := by
  obtain ⟨lf, hlf⟩ := hf; obtain ⟨lg, hlg⟩ := hg
  refine ⟨lf ++ lg, fun k ↦ ?_⟩
  simp [List.map_append, List.sum_append, hlf k, hlg k]

private lemma isSumOfPowers_sub {f g : ℕ → ℤ} (hf : IsSumOfPowers f) (hg : IsSumOfPowers g) :
    IsSumOfPowers (fun k ↦ f k - g k) := by
  obtain ⟨lf, hlf⟩ := hf; obtain ⟨lg, hlg⟩ := hg
  refine ⟨lf ++ lg.map (fun (c, p) ↦ (-c, p)), fun k ↦ ?_⟩
  simp only [List.map_append, List.map_map, List.sum_append, hlf k, hlg k, sub_eq_add_neg]
  congr 1; clear hlf hlg
  induction lg with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨c, p⟩
    simp only [List.map_cons, Function.comp_apply, List.sum_cons, neg_mul, neg_add, ih]

private lemma isSumOfPowers_const_mul (a : ℤ) {f : ℕ → ℤ} (hf : IsSumOfPowers f) :
    IsSumOfPowers (fun k ↦ a * f k) := by
  obtain ⟨lf, hlf⟩ := hf
  refine ⟨lf.map (fun (c, p) ↦ (a * c, p)), fun k ↦ ?_⟩
  dsimp only; rw [hlf k]; clear hlf
  induction lf with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨c, p⟩
    simp only [List.map_cons, List.sum_cons, mul_add, mul_assoc, ih]

private lemma isSumOfPowers_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → ℕ → ℤ) (hF : ∀ i ∈ s, IsSumOfPowers (F i)) :
    IsSumOfPowers (fun k ↦ ∑ i ∈ s, F i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact isSumOfPowers_zero
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact isSumOfPowers_add (hF a (mem_insert_self a s'))
      (ih fun i hi ↦ hF i (mem_insert_of_mem hi))

private lemma loCountNV_eq_zero_of_isolated {V : Type*} [Fintype V] [DecidableEq V]
    {G : NVGraph V} [DecidableRel G.voting.Adj] {u : V} (hu : G.voting.degree u = 0)
    (k : ℕ) : loCountNV G k = 0 := by
  rw [loCountNV_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro c hc
  have hpos := ((isLocallyOptimalNV_iff G c).mp (mem_loSetNV.mp hc)).1.degree_pos u
  omega

private lemma loCountNV_isSumOfPowers_of_badPotential_le.{u} :
    ∀ N : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (H : NVGraph W) [DecidableRel H.voting.Adj],
      (∀ u : W, 0 < H.voting.degree u) →
      badPotential H.voting ≤ N →
      IsSumOfPowers (fun k ↦ (loCountNV H k : ℤ)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro W _ _ H _ hpos hpot
    by_cases hzero : badPotential H.voting = 0
    · have hdense := isBivalentDense_of_badPotential_eq_zero hpos hzero
      have heq : (fun k : ℕ ↦ (loCountNV H k : ℤ)) = (fun k : ℕ ↦
          (k : ℤ) ^ Nat.card (bivalentSubgraph H.voting ⊔ H.nonVoting).ConnectedComponent) :=
        funext fun k ↦ by
          rw [bivalentDense_loCountNV_eq_pow hdense k, Nat.cast_pow]
      rw [heq]; exact isSumOfPowers_pow _
    · have hbad_ne : (badVertices H.voting).Nonempty := by
        by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
        apply hzero; simp [badPotential, hmt]
      obtain ⟨v, hv⟩ := hbad_ne
      have hv_props := (mem_filter.mp hv).2
      have hdeg_pos := hpos v
      by_cases hn1 : H.voting.degree v = 1
      · have hnbr_pos : 0 < (H.voting.neighborFinset v).card := by
          rw [H.voting.card_neighborFinset_eq_degree]; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hnbr_pos
        have hwv : H.voting.Adj w v := ((H.voting.mem_neighborFinset v w).mp hw).symm
        let H' := H.subdivideEdge s(w, v)
        have hpos' : ∀ z : W ⊕ Unit, 0 < H'.voting.degree z := by
          rintro (x | ⟨⟩)
          · simpa only [H', NVGraph.subdivideEdge_voting, subdivideEdge_degree_inl hwv x] using
              hpos x
          · change 0 < (H.voting.subdivideEdge s(w, v)).degree (.inr ())
            rw [subdivideEdge_degree_inr hwv]; decide
        have hdrop : badPotential H'.voting < badPotential H.voting := by
          refine badPotential_drop Function.Embedding.inl v hv (hpos v) (fun x _ ↦ ?_) ?_
            (Or.inl ?_)
          · simpa only [H', NVGraph.subdivideEdge_voting] using
              ⟨subdivideEdge_degree_inl hwv x,
                bivalentNeighborCount_subdivideEdge_inl_all hwv hn1 x⟩
          · rintro (x | ⟨⟩) hz
            · exact absurd ⟨x, rfl⟩ hz
            · simp only [badVertices, mem_filter, mem_univ, true_and, ne_eq, not_and]
              intro h2
              have hd : H'.voting.degree (.inr ()) = 2 := by
                simpa only [H', NVGraph.subdivideEdge_voting] using subdivideEdge_degree_inr hwv
              exact absurd hd h2
          · simp only [badVertices, mem_filter, mem_univ, true_and, not_and, not_le,
              Function.Embedding.inl_apply]
            intro _
            have h1 : 1 ≤ bivalentNeighborCount H'.voting (.inl v) := by
              change 1 ≤ bivalentNeighborCount (H.voting.subdivideEdge s(w, v)) (.inl v)
              exact bivalentNeighborCount_subdivideEdge_inl_leaf hwv
            have hd : H'.voting.degree (.inl v) = 1 := by
              change (H.voting.subdivideEdge s(w, v)).degree (.inl v) = 1
              rw [subdivideEdge_degree_inl hwv v]; exact hn1
            omega
        have hsub : IsSumOfPowers (fun k ↦ (loCountNV H' k : ℤ)) :=
          ih (badPotential H'.voting) (lt_of_lt_of_le hdrop hpot) H' hpos' le_rfl
        have heq : (fun k ↦ (loCountNV H k : ℤ)) = (fun k ↦ (loCountNV H' k : ℤ)) :=
          funext fun k ↦ by rw [loCountNV_subdivideEdge_of_degree_eq_one hn1 hwv k]
        rw [heq]; exact hsub
      · by_cases hb1 : bivalentNeighborCount H.voting v ≤ 1
        · have hn2 : 2 ≤ H.voting.degree v := by omega
          have hn3 : H.voting.degree v ≠ 2 := hv_props.1
          have heq : (fun k ↦ (loCountNV H k : ℤ)) =
              (fun k ↦ ∑ j ∈ Finset.Icc 2 (H.voting.degree v), (-1 : ℤ) ^ j * ((j : ℤ) - 1) *
                ∑ S ∈ (H.voting.neighborFinset v).powersetCard j,
                  (loCountNV (H.modify v 0 S ∅) k : ℤ)) :=
            funext fun k ↦ loCountNV_any_degree H v hn2 k
          rw [heq]
          refine isSumOfPowers_finset_sum _ _ fun j hj ↦ ?_
          refine isSumOfPowers_const_mul _ (isSumOfPowers_finset_sum _ _ fun S hS ↦ ?_)
          have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
          have hS_sub : S ⊆ H.voting.neighborFinset v := (Finset.mem_powersetCard.mp hS).1
          have hS_card : S.card = j := (Finset.mem_powersetCard.mp hS).2
          let H' := H.modify v 0 S ∅
          let ι : W ↪ W ⊕ ↥S ⊕ Fin 0 := Function.Embedding.inl
          have hpos' : ∀ z : W ⊕ ↥S ⊕ Fin 0, 0 < H'.voting.degree z := by
            rintro (x | (w | i))
            · by_cases hxv : x = v
              · rw [hxv, modify_voting_degree_inl_v H 0 hS_sub ∅, add_zero]; exact hpos v
              · rw [modify_voting_degree_inl_ne H 0 hS_sub ∅ hxv]; exact hpos x
            · rw [modify_voting_degree_inr_inl H 0 hS_sub ∅ w]; omega
            · exact i.elim0
          have hdrop : badPotential H'.voting < badPotential H.voting := by
            refine badPotential_drop ι v hv (hpos v) (fun x hx ↦ ?_) ?_ (Or.inr ⟨?_, ?_⟩)
            · exact ⟨modify_voting_degree_inl_ne H 0 hS_sub ∅ hx,
                bivalentNeighborCount_modify_inl_ne H hn3 0 hS_sub ∅ hx⟩
            · rintro (x | (w | i)) hz
              · exact absurd ⟨x, rfl⟩ hz
              · simp only [badVertices, mem_filter, mem_univ, true_and, ne_eq, not_and]
                intro h2; exact absurd (modify_voting_degree_inr_inl H 0 hS_sub ∅ w) h2
              · exact i.elim0
            · exact (modify_voting_degree_inl_v H 0 hS_sub ∅).trans (add_zero _)
            · have h2 := bivalentNeighborCount_modify_inl_v_ge_card H 0 hS_sub ∅
              change S.card ≤ bivalentNeighborCount H'.voting (ι v) at h2
              omega
          exact ih (badPotential H'.voting) (lt_of_lt_of_le hdrop hpot) H' hpos' le_rfl
        · have hb2 : 2 ≤ bivalentNeighborCount H.voting v := by omega
          have hbn : 2 * bivalentNeighborCount H.voting v ≤ H.voting.degree v := hv_props.2
          have hn3 : H.voting.degree v ≠ 2 := hv_props.1
          let n := H.voting.degree v
          let b := bivalentNeighborCount H.voting v
          let ℓ := n - 2 * b + 1
          let W₀ := (H.voting.neighborFinset v).filter fun w ↦ H.voting.degree w ≠ 2
          have hW₀_sub : W₀ ⊆ H.voting.neighborFinset v := Finset.filter_subset _ _
          have hW₀_nb : ∀ w ∈ W₀, H.voting.degree w ≠ 2 := fun _ hw ↦ (mem_filter.mp hw).2
          have hsub_term : ∀ (S : Finset W), S ⊆ W₀ → ∀ (𝒯 : Finset (Finset W)),
              IsSumOfPowers (fun k ↦ (loCountNV (H.modify v ℓ S 𝒯) k : ℤ)) := by
            intro S hSW₀ 𝒯
            have hS_sub : S ⊆ H.voting.neighborFinset v := hSW₀.trans hW₀_sub
            let H₁ := H.modify v ℓ S 𝒯
            let f : Fin ℓ ↪ W ⊕ ↥S ⊕ Fin ℓ :=
              { toFun := fun i ↦ .inr (.inr i)
                inj' := fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h) }
            have hleaf : ∀ i : Fin ℓ,
                H₁.voting.degree (f i) = 1 ∧ H₁.voting.Adj (.inl v) (f i) := fun i ↦
              ⟨modify_voting_degree_inr_inr H v ℓ S 𝒯 i, by
                dsimp only [H₁, f]
                exact (NVGraph.modify_voting_adj_inl_inr_inr H v ℓ S 𝒯 v i).mpr rfl⟩
            obtain ⟨U', _, _, H₂, _, ι₂, hlo', hdeg', hbiv_all', hbiv_u', hbiv_f', hout'⟩ :=
              exists_bivalent_subdiv_of_leaves ℓ H₁ (.inl v) f hleaf
            let ι : W ↪ U' := Function.Embedding.inl.trans ι₂
            have hpos₂ : ∀ z : U', 0 < H₂.voting.degree z := by
              intro z
              by_cases hz : z ∈ Set.range ι₂
              · obtain ⟨y, rfl⟩ := hz
                rw [hdeg' y]
                rcases y with x | (w | i)
                · by_cases hxv : x = v
                  · rw [hxv, modify_voting_degree_inl_v H ℓ hS_sub 𝒯]; omega
                  · rw [modify_voting_degree_inl_ne H ℓ hS_sub 𝒯 hxv]; exact hpos x
                · rw [modify_voting_degree_inr_inl H ℓ hS_sub 𝒯 w]; omega
                · rw [modify_voting_degree_inr_inr H v ℓ S 𝒯 i]; omega
              · rw [hout' z hz]; omega
            have hdrop : badPotential H₂.voting < badPotential H.voting := by
              refine badPotential_drop ι v hv (hpos v) (fun x hx ↦ ?_) ?_ (Or.inl ?_)
              · exact ⟨(hdeg' (.inl x)).trans (modify_voting_degree_inl_ne H ℓ hS_sub 𝒯 hx),
                  (bivalentNeighborCount_modify_inl_ne H hn3 ℓ hS_sub 𝒯 hx).trans
                    (hbiv_all' (.inl x))⟩
              · intro z hz
                by_cases hz₂ : z ∈ Set.range ι₂
                · obtain ⟨y, rfl⟩ := hz₂
                  rcases y with x | (w | i)
                  · exact absurd ⟨x, rfl⟩ hz
                  · simp only [badVertices, mem_filter, mem_univ, true_and, ne_eq, not_and]
                    intro h2
                    exact absurd ((hdeg' (.inr (.inl w))).trans
                      (modify_voting_degree_inr_inl H ℓ hS_sub 𝒯 w)) h2
                  · simp only [badVertices, mem_filter, mem_univ, true_and, not_and, not_le]
                    intro _
                    have hdeg1 := (hdeg' (.inr (.inr i))).trans
                      (modify_voting_degree_inr_inr H v ℓ S 𝒯 i)
                    have hb1' := hbiv_f' i
                    change 1 ≤ bivalentNeighborCount H₂.voting (ι₂ (.inr (.inr i))) at hb1'
                    omega
                · simp only [badVertices, mem_filter, mem_univ, true_and, ne_eq, not_and]
                  intro h2; exact absurd (hout' z hz₂) h2
              · simp only [badVertices, mem_filter, mem_univ, true_and, not_and, not_le]
                intro _
                have hdeg_v : H₂.voting.degree (ι v) = n + ℓ :=
                  (hdeg' (.inl v)).trans (modify_voting_degree_inl_v H ℓ hS_sub 𝒯)
                have hbiv_v : b + ℓ ≤ bivalentNeighborCount H₂.voting (ι v) := by
                  have h1 := bivalentNeighborCount_le_modify_inl_v H ℓ hS_sub 𝒯
                  change bivalentNeighborCount H.voting v ≤
                    bivalentNeighborCount H₁.voting (.inl v) at h1
                  have h2 : bivalentNeighborCount H₁.voting (.inl v) + ℓ ≤
                      bivalentNeighborCount H₂.voting (ι v) := hbiv_u'
                  change b + ℓ ≤ bivalentNeighborCount H₂.voting (ι v)
                  dsimp only [b]
                  omega
                rw [hdeg_v]; dsimp only [ℓ, n, b] at hbiv_v ⊢; omega
            have hsub := ih (badPotential H₂.voting) (lt_of_lt_of_le hdrop hpot) H₂ hpos₂ le_rfl
            have heq : (fun k ↦ (loCountNV H₁ k : ℤ)) = (fun k ↦ (loCountNV H₂ k : ℤ)) :=
              funext fun k ↦ by rw [hlo' k]
            rw [heq]; exact hsub
          have heq : (fun k ↦ (loCountNV H k : ℤ)) =
              (fun k ↦ (loCountNV (H.modify v ℓ ∅ ∅) k : ℤ) -
                ∑ r ∈ Finset.Icc 1 (n - b + 2 ^ (n - b)), (-1 : ℤ) ^ (r + 1) *
                  ∑ p ∈ (W₀.powerset ×ˢ (W₀.powersetCard b).powerset).filter
                      (fun p ↦ p.1.card + p.2.card = r),
                    (loCountNV (H.modify v ℓ p.1 p.2) k : ℤ) +
                ∑ j ∈ Finset.Icc 1 (n - b), (-1 : ℤ) ^ (j + 1) *
                  ∑ W' ∈ W₀.powersetCard j, (loCountNV (H.modify v 0 W' ∅) k : ℤ)) :=
            funext fun k ↦ loCountNV_recurrence H v hb2 hbn k
          rw [heq]
          refine isSumOfPowers_add (isSumOfPowers_sub
            (hsub_term ∅ (Finset.empty_subset _) ∅)
            (isSumOfPowers_finset_sum _ _ fun r _ ↦
              isSumOfPowers_const_mul _ (isSumOfPowers_finset_sum _ _ fun p hp ↦ ?_)))
            (isSumOfPowers_finset_sum _ _ fun j hj ↦
              isSumOfPowers_const_mul _ (isSumOfPowers_finset_sum _ _ fun W' hW' ↦ ?_))
          · have hp_mem := mem_product.mp (mem_filter.mp hp).1
            exact hsub_term p.1 (mem_powerset.mp hp_mem.1) p.2
          · have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hW'_sub0 : W' ⊆ W₀ := (Finset.mem_powersetCard.mp hW').1
            have hW'_card : W'.card = j := (Finset.mem_powersetCard.mp hW').2
            have hW'_sub : W' ⊆ H.voting.neighborFinset v := hW'_sub0.trans hW₀_sub
            let H' := H.modify v 0 W' ∅
            let ι : W ↪ W ⊕ ↥W' ⊕ Fin 0 := Function.Embedding.inl
            have hpos' : ∀ z : W ⊕ ↥W' ⊕ Fin 0, 0 < H'.voting.degree z := by
              rintro (x | (w | i))
              · by_cases hxv : x = v
                · rw [hxv, modify_voting_degree_inl_v H 0 hW'_sub ∅, add_zero]; exact hpos v
                · rw [modify_voting_degree_inl_ne H 0 hW'_sub ∅ hxv]; exact hpos x
              · rw [modify_voting_degree_inr_inl H 0 hW'_sub ∅ w]; omega
              · exact i.elim0
            have hdrop : badPotential H'.voting < badPotential H.voting := by
              refine badPotential_drop ι v hv (hpos v) (fun x hx ↦ ?_) ?_ (Or.inr ⟨?_, ?_⟩)
              · exact ⟨modify_voting_degree_inl_ne H 0 hW'_sub ∅ hx,
                  bivalentNeighborCount_modify_inl_ne H hn3 0 hW'_sub ∅ hx⟩
              · rintro (x | (w | i)) hz
                · exact absurd ⟨x, rfl⟩ hz
                · simp only [badVertices, mem_filter, mem_univ, true_and, ne_eq, not_and]
                  intro h2; exact absurd (modify_voting_degree_inr_inl H 0 hW'_sub ∅ w) h2
                · exact i.elim0
              · exact (modify_voting_degree_inl_v H 0 hW'_sub ∅).trans (add_zero _)
              · have h1 := bivalentNeighborCount_modify_of_subset_nonbiv H 0 hW'_sub
                  (fun w hw ↦ hW₀_nb w (hW'_sub0 hw)) ∅
                change bivalentNeighborCount H.voting v + W'.card ≤
                  bivalentNeighborCount H'.voting (ι v) at h1
                omega
            exact ih (badPotential H'.voting) (lt_of_lt_of_le hdrop hpot) H' hpos' le_rfl

/-- Algorithmic expression of `loCountNV G k` as a `ℤ`-linear combination of powers `k^p`
via the Section 3.2 recurrence and the bivalent-dense base case. -/
theorem loCountNV_eq_sum_powers {V : Type*} [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] :
    ∃ terms : List (ℤ × ℕ), ∀ k : ℕ,
      (loCountNV G k : ℤ) = (terms.map fun (c, p) ↦ c * (k : ℤ) ^ p).sum := by
  by_cases hpos : ∀ u : V, 0 < G.voting.degree u
  · exact loCountNV_isSumOfPowers_of_badPotential_le (badPotential G.voting) G hpos le_rfl
  · push Not at hpos; obtain ⟨u, hu⟩ := hpos
    have hu0 : G.voting.degree u = 0 := Nat.le_zero.mp hu
    exact ⟨[], fun k ↦ by simp [loCountNV_eq_zero_of_isolated hu0 k]⟩

/-- Algorithmic expansion of `loPolyNV G` as a `ℤ`-linear combination of monomials `X^p`. -/
theorem loPolyNV_eq_sum_monomials {V : Type*} [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] :
    ∃ terms : List (ℤ × ℕ),
      loPolyNV G = (terms.map fun (c, p) ↦ Polynomial.C c * Polynomial.X ^ p).sum := by
  obtain ⟨terms, hterms⟩ := loCountNV_eq_sum_powers G
  refine ⟨terms, (eq_loPolyNV_of_eval_eq G fun k ↦ ?_).symm⟩
  rw [hterms k]; clear hterms
  induction terms with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨c, p⟩
    simp only [List.map_cons, List.sum_cons, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ih]

/-- Algorithmic expansion of `loPoly G` as a `ℤ`-linear combination of monomials `X^p`. -/
theorem loPoly_eq_sum_monomials {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ terms : List (ℤ × ℕ),
      loPoly G = (terms.map fun (c, p) ↦ Polynomial.C c * Polynomial.X ^ p).sum := by
  simpa [loPolyNV_ofSimpleGraph] using loPolyNV_eq_sum_monomials (NVGraph.ofSimpleGraph G)

/-- Algorithmic proof of `thm:polynomial` (`main.tex:463-465`): the Section 3.2 recurrence
expresses `loCount G k` as the evaluation of an explicit linear combination of monomials `X^p`. -/
theorem lo_is_polynomial_algorithmic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ P : Polynomial ℤ,
      (∃ terms : List (ℤ × ℕ),
        P = (terms.map fun (c, p) ↦ Polynomial.C c * Polynomial.X ^ p).sum) ∧
      ∀ k : ℕ, P.eval (k : ℤ) = (loCount G k : ℤ) := by
  obtain ⟨terms, hterms⟩ := loPoly_eq_sum_monomials G
  exact ⟨loPoly G, ⟨terms, hterms⟩, loPoly_eval_natCast G⟩

end AlgorithmicPolynomiality

section TrivalentPolynomialAndFigureThree

/-- Polynomial form of `thm:trivalent`:
$\LO_k(G) = \LO_k(G_{ab}) + \LO_k(G_{ac}) + \LO_k(G_{bc}) - 2\LO_k(G_{abc})$. -/
theorem loPoly_trivalent {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a b c : V}
    (hdeg : G.degree v = 3) (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    loPoly G =
      loPoly (subdivideTwo G v a b) + loPoly (subdivideTwo G v a c) +
        loPoly (subdivideTwo G v b c) - 2 * loPoly (subdivideThree G v a b c) := by
  symm; refine eq_loPoly_of_eval_eq G fun k ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    loPoly_eval_natCast]
  exact (loCount_trivalent hdeg hva hvb hvc hab hac hbc k).symm

/-- The 10-vertex tree from `fig:deg_three_recur` (`degree_three_recursion.png`): central
trivalent vertex `0` adjacent to `1, 2, 3`, which are adjacent to leaf pairs `(4, 5)`, `(6, 7)`,
and `(8, 9)`. -/
def degThreeRecurGraph : SimpleGraph (Fin 10) where
  Adj u v :=
    let a := min u.val v.val
    let b := max u.val v.val
    ((a == 0 && (b == 1 || b == 2 || b == 3)) ||
     (a == 1 && (b == 4 || b == 5)) ||
     (a == 2 && (b == 6 || b == 7)) ||
     (a == 3 && (b == 8 || b == 9))) = true
  symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

/-- Definitional expansion of `degThreeRecurGraph.Adj`. -/
lemma degThreeRecurGraph_def :
    degThreeRecurGraph.Adj = fun u v ↦
      let a := min u.val v.val
      let b := max u.val v.val
      ((a == 0 && (b == 1 || b == 2 || b == 3)) ||
       (a == 1 && (b == 4 || b == 5)) ||
       (a == 2 && (b == 6 || b == 7)) ||
       (a == 3 && (b == 8 || b == 9))) = true := by
  unfold degThreeRecurGraph; rfl

/-- Adjacency characterization for `degThreeRecurGraph`. -/
@[simp]
lemma degThreeRecurGraph_adj (u v : Fin 10) :
    degThreeRecurGraph.Adj u v ↔
      let a := min u.val v.val
      let b := max u.val v.val
      ((a == 0 && (b == 1 || b == 2 || b == 3)) ||
       (a == 1 && (b == 4 || b == 5)) ||
       (a == 2 && (b == 6 || b == 7)) ||
       (a == 3 && (b == 8 || b == 9))) = true := by
  rw [degThreeRecurGraph_def]

instance instDecidableRelDegThreeRecurGraphAdj : DecidableRel degThreeRecurGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (degThreeRecurGraph_adj u v).symm

private lemma degree_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    G.degree v = (Finset.univ.filter fun w : V ↦ G.Adj v w).card := by
  rw [← G.card_neighborFinset_eq_degree]
  congr 1; ext w; simp [mem_neighborFinset]

private lemma degThreeRecurGraph_degree_leaf {x : Fin 10} (hx : 4 ≤ x.val) :
    degThreeRecurGraph.degree x = 1 := by
  rw [degree_eq_card_filter]; revert x hx; decide

private def degThreeSubdivAdj (u v : Fin 16) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && (b == 1 || b == 2 || b == 3)) ||
  (a == 1 && (b == 10 || b == 11)) || (a == 4 && b == 10) || (a == 5 && b == 11) ||
  (a == 2 && (b == 12 || b == 13)) || (a == 6 && b == 12) || (a == 7 && b == 13) ||
  (a == 3 && (b == 14 || b == 15)) || (a == 8 && b == 14) || (a == 9 && b == 15)

private lemma degThreeSubdivAdj_symm {u v : Fin 16} (h : degThreeSubdivAdj u v = true) :
    degThreeSubdivAdj v u = true := by
  simpa only [degThreeSubdivAdj, min_comm, max_comm] using h

private lemma degThreeSubdivAdj_irrefl (u : Fin 16) : ¬ (degThreeSubdivAdj u u = true) := by
  revert u; decide

private def degThreeSubdiv : SimpleGraph (Fin 16) where
  Adj u v := degThreeSubdivAdj u v = true
  symm := ⟨fun _ _ h ↦ degThreeSubdivAdj_symm h⟩
  loopless := ⟨degThreeSubdivAdj_irrefl⟩

@[simp]
private lemma degThreeSubdiv_adj (u v : Fin 16) :
    degThreeSubdiv.Adj u v ↔ degThreeSubdivAdj u v = true := Iff.rfl

private instance : DecidableRel degThreeSubdiv.Adj :=
  fun u v ↦ decidable_of_iff _ (degThreeSubdiv_adj u v).symm

private lemma degThreeSubdiv_degree (x : Fin 16) :
    degThreeSubdiv.degree x =
      if x.val < 4 then 3 else if x.val < 10 then 1 else 2 := by
  rw [degree_eq_card_filter]; revert x; decide

private def degThreeMidAdj (u v : Fin 13) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && (b == 1 || b == 2 || b == 3)) ||
  (a == 1 && (b == 10 || b == 11)) || (a == 4 && b == 10) || (a == 5 && b == 11) ||
  (a == 2 && (b == 12 || b == 7)) || (a == 6 && b == 12) ||
  (a == 3 && (b == 8 || b == 9))

private lemma degThreeMidAdj_symm {u v : Fin 13} (h : degThreeMidAdj u v = true) :
    degThreeMidAdj v u = true := by
  simpa only [degThreeMidAdj, min_comm, max_comm] using h

private lemma degThreeMidAdj_irrefl (u : Fin 13) : ¬ (degThreeMidAdj u u = true) := by
  revert u; decide

private def degThreeMid : SimpleGraph (Fin 13) where
  Adj u v := degThreeMidAdj u v = true
  symm := ⟨fun _ _ h ↦ degThreeMidAdj_symm h⟩
  loopless := ⟨degThreeMidAdj_irrefl⟩

@[simp]
private lemma degThreeMid_adj (u v : Fin 13) :
    degThreeMid.Adj u v ↔ degThreeMidAdj u v = true := Iff.rfl

private instance : DecidableRel degThreeMid.Adj :=
  fun u v ↦ decidable_of_iff _ (degThreeMid_adj u v).symm

private lemma degThreeMid_degree_leaf {x : Fin 13} (hx : x.val = 7 ∨ x.val = 8 ∨ x.val = 9) :
    degThreeMid.degree x = 1 := by
  rw [degree_eq_card_filter]; revert x hx; decide

private def fin10Plus3ToFin13 : ((Fin 10 ⊕ Unit) ⊕ Unit) ⊕ Unit → Fin 13
  | .inl (.inl (.inl x)) => Fin.castLE (by omega) x
  | .inl (.inl (.inr _)) => 10
  | .inl (.inr _) => 11
  | .inr _ => 12

private def fin13ToFin10Plus3 (x : Fin 13) : ((Fin 10 ⊕ Unit) ⊕ Unit) ⊕ Unit :=
  if h : x.val < 10 then .inl (.inl (.inl ⟨x.val, h⟩))
  else match x.val with
  | 10 => .inl (.inl (.inr ()))
  | 11 => .inl (.inr ())
  | _ => .inr ()

private lemma loCount_degThreeRecurGraph_eq_mid (k : ℕ) :
    loCount degThreeRecurGraph k = loCount degThreeMid k := by
  have h14 : degThreeRecurGraph.Adj 1 4 := by decide
  have h15 : degThreeRecurGraph.Adj 1 5 := by decide
  have h26 : degThreeRecurGraph.Adj 2 6 := by decide
  let G₁ := degThreeRecurGraph.subdivideEdge s((1 : Fin 10), 4)
  let _ : DecidableRel G₁.Adj := instDecidableRelSubdivideEdge _ _
  have hG1_15 : G₁.Adj (.inl 1) (.inl 5) :=
    (subdivideEdge_adj_inl_inl _ _ _ _).mpr ⟨h15, by decide⟩
  let G₂ := G₁.subdivideEdge s(.inl 1, .inl 5)
  let _ : DecidableRel G₂.Adj := instDecidableRelSubdivideEdge _ _
  have hG2_26 : G₂.Adj (.inl (.inl 2)) (.inl (.inl 6)) :=
    (subdivideEdge_adj_inl_inl _ _ _ _).mpr
      ⟨(subdivideEdge_adj_inl_inl _ _ _ _).mpr ⟨h26, by decide⟩, by decide⟩
  let G₃ := G₂.subdivideEdge s(.inl (.inl 2), .inl (.inl 6))
  let _ : DecidableRel G₃.Adj := instDecidableRelSubdivideEdge _ _
  have h1 : loCount G₁ k = loCount degThreeRecurGraph k :=
    loCount_subdivideEdge_of_degree_eq_one (degThreeRecurGraph_degree_leaf (by decide)) h14 k
  have h2 : loCount G₂ k = loCount G₁ k :=
    loCount_subdivideEdge_of_degree_eq_one (by
      rw [subdivideEdge_degree_inl h14]; exact degThreeRecurGraph_degree_leaf (by decide))
      hG1_15 k
  have h3 : loCount G₃ k = loCount G₂ k :=
    loCount_subdivideEdge_of_degree_eq_one (by
      rw [subdivideEdge_degree_inl hG1_15, subdivideEdge_degree_inl h14]
      exact degThreeRecurGraph_degree_leaf (by decide)) hG2_26 k
  let e : G₃ ≃g degThreeMid :=
    { toFun := fin10Plus3ToFin13
      invFun := fin13ToFin10Plus3
      left_inv := by
        rintro (((x | ⟨⟩) | ⟨⟩) | ⟨⟩)
        · fin_cases x <;> rfl
        all_goals rfl
      right_inv := by intro x; fin_cases x <;> rfl
      map_rel_iff' := by
        intro a b
        revert a b
        simp only [Equiv.coe_fn_mk, degThreeMid_adj]
        decide }
  rw [← h1, ← h2, ← h3]
  exact loCount_iso e k

private def fin13Plus3ToFin16 : ((Fin 13 ⊕ Unit) ⊕ Unit) ⊕ Unit → Fin 16
  | .inl (.inl (.inl x)) => Fin.castLE (by omega) x
  | .inl (.inl (.inr _)) => 13
  | .inl (.inr _) => 14
  | .inr _ => 15

private def fin16ToFin13Plus3 (x : Fin 16) : ((Fin 13 ⊕ Unit) ⊕ Unit) ⊕ Unit :=
  if h : x.val < 13 then .inl (.inl (.inl ⟨x.val, h⟩))
  else match x.val with
  | 13 => .inl (.inl (.inr ()))
  | 14 => .inl (.inr ())
  | _ => .inr ()

private lemma loCount_degThreeMid_eq_subdiv (k : ℕ) :
    loCount degThreeMid k = loCount degThreeSubdiv k := by
  have h27 : degThreeMid.Adj 2 7 := by decide
  have h38 : degThreeMid.Adj 3 8 := by decide
  have h39 : degThreeMid.Adj 3 9 := by decide
  let H₁ := degThreeMid.subdivideEdge s((2 : Fin 13), 7)
  let _ : DecidableRel H₁.Adj := instDecidableRelSubdivideEdge _ _
  have hH1_38 : H₁.Adj (.inl 3) (.inl 8) :=
    (subdivideEdge_adj_inl_inl _ _ _ _).mpr ⟨h38, by decide⟩
  let H₂ := H₁.subdivideEdge s(.inl 3, .inl 8)
  let _ : DecidableRel H₂.Adj := instDecidableRelSubdivideEdge _ _
  have hH2_39 : H₂.Adj (.inl (.inl 3)) (.inl (.inl 9)) :=
    (subdivideEdge_adj_inl_inl _ _ _ _).mpr
      ⟨(subdivideEdge_adj_inl_inl _ _ _ _).mpr ⟨h39, by decide⟩, by decide⟩
  let H₃ := H₂.subdivideEdge s(.inl (.inl 3), .inl (.inl 9))
  let _ : DecidableRel H₃.Adj := instDecidableRelSubdivideEdge _ _
  have h1 : loCount H₁ k = loCount degThreeMid k :=
    loCount_subdivideEdge_of_degree_eq_one (degThreeMid_degree_leaf (by decide)) h27 k
  have h2 : loCount H₂ k = loCount H₁ k :=
    loCount_subdivideEdge_of_degree_eq_one (by
      rw [subdivideEdge_degree_inl h27]
      exact degThreeMid_degree_leaf (by decide)) hH1_38 k
  have h3 : loCount H₃ k = loCount H₂ k :=
    loCount_subdivideEdge_of_degree_eq_one (by
      rw [subdivideEdge_degree_inl hH1_38, subdivideEdge_degree_inl h27]
      exact degThreeMid_degree_leaf (by decide)) hH2_39 k
  let e : H₃ ≃g degThreeSubdiv :=
    { toFun := fin13Plus3ToFin16
      invFun := fin16ToFin13Plus3
      left_inv := by
        rintro (((x | ⟨⟩) | ⟨⟩) | ⟨⟩)
        · fin_cases x <;> rfl
        all_goals rfl
      right_inv := by intro x; fin_cases x <;> rfl
      map_rel_iff' := by
        intro a b
        revert a b
        simp only [Equiv.coe_fn_mk, degThreeSubdiv_adj]
        decide }
  rw [← h1, ← h2, ← h3]
  exact loCount_iso e k

private lemma loCount_degThreeRecurGraph_eq_subdiv (k : ℕ) :
    loCount degThreeRecurGraph k = loCount degThreeSubdiv k :=
  (loCount_degThreeRecurGraph_eq_mid k).trans (loCount_degThreeMid_eq_subdiv k)

private def degThreeSubdiv_swap23_iso :
    subdivideTwo degThreeSubdiv 0 1 2 ≃g subdivideTwo degThreeSubdiv 0 1 3 := by
  let σ : Fin 16 → Fin 16 := fun x ↦ match x.val with
    | 2 => 3 | 3 => 2
    | 6 => 8 | 8 => 6
    | 7 => 9 | 9 => 7
    | 12 => 14 | 14 => 12
    | 13 => 15 | 15 => 13
    | _ => x
  let f : (Fin 16 ⊕ Unit) ⊕ Unit → (Fin 16 ⊕ Unit) ⊕ Unit
    | .inl (.inl x) => .inl (.inl (σ x))
    | .inl (.inr p) => .inl (.inr p)
    | .inr q => .inr q
  exact
    { toFun := f
      invFun := f
      left_inv := by
        rintro ((x | ⟨⟩) | ⟨⟩)
        · fin_cases x <;> rfl
        all_goals rfl
      right_inv := by
        rintro ((x | ⟨⟩) | ⟨⟩)
        · fin_cases x <;> rfl
        all_goals rfl
      map_rel_iff' := by
        intro a b
        revert a b
        simp only [Equiv.coe_fn_mk, subdivideTwo_def, f]
        decide }

private def degThreeSubdiv_cycle123_iso :
    subdivideTwo degThreeSubdiv 0 1 2 ≃g subdivideTwo degThreeSubdiv 0 2 3 := by
  let σ : Fin 16 → Fin 16 := fun x ↦ match x.val with
    | 1 => 2 | 2 => 3 | 3 => 1
    | 4 => 6 | 6 => 8 | 8 => 4
    | 5 => 7 | 7 => 9 | 9 => 5
    | 10 => 12 | 12 => 14 | 14 => 10
    | 11 => 13 | 13 => 15 | 15 => 11
    | _ => x
  let σ_inv : Fin 16 → Fin 16 := fun x ↦ match x.val with
    | 2 => 1 | 3 => 2 | 1 => 3
    | 6 => 4 | 8 => 6 | 4 => 8
    | 7 => 5 | 9 => 7 | 5 => 9
    | 12 => 10 | 14 => 12 | 10 => 14
    | 13 => 11 | 15 => 13 | 11 => 15
    | _ => x
  let f : (Fin 16 ⊕ Unit) ⊕ Unit → (Fin 16 ⊕ Unit) ⊕ Unit
    | .inl (.inl x) => .inl (.inl (σ x))
    | .inl (.inr p) => .inl (.inr p)
    | .inr q => .inr q
  let g : (Fin 16 ⊕ Unit) ⊕ Unit → (Fin 16 ⊕ Unit) ⊕ Unit
    | .inl (.inl x) => .inl (.inl (σ_inv x))
    | .inl (.inr p) => .inl (.inr p)
    | .inr q => .inr q
  exact
    { toFun := f
      invFun := g
      left_inv := by
        rintro ((x | ⟨⟩) | ⟨⟩)
        · fin_cases x <;> rfl
        all_goals rfl
      right_inv := by
        rintro ((x | ⟨⟩) | ⟨⟩)
        · fin_cases x <;> rfl
        all_goals rfl
      map_rel_iff' := by
        intro a b
        revert a b
        simp only [Equiv.coe_fn_mk, subdivideTwo_def, f, g]
        decide }

private def degThreeAbAdj (u v : Fin 18) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && (b == 16 || b == 17 || b == 3)) ||
  (a == 1 && (b == 10 || b == 11 || b == 16)) || (a == 4 && b == 10) || (a == 5 && b == 11) ||
  (a == 2 && (b == 12 || b == 13 || b == 17)) || (a == 6 && b == 12) || (a == 7 && b == 13) ||
  (a == 3 && (b == 14 || b == 15)) || (a == 8 && b == 14) || (a == 9 && b == 15)

private lemma degThreeAbAdj_symm {u v : Fin 18} (h : degThreeAbAdj u v = true) :
    degThreeAbAdj v u = true := by
  simpa only [degThreeAbAdj, min_comm, max_comm] using h

private lemma degThreeAbAdj_irrefl (u : Fin 18) : ¬ (degThreeAbAdj u u = true) := by
  revert u; decide

private def degThreeAbGraph : SimpleGraph (Fin 18) where
  Adj u v := degThreeAbAdj u v = true
  symm := ⟨fun _ _ h ↦ degThreeAbAdj_symm h⟩
  loopless := ⟨degThreeAbAdj_irrefl⟩

@[simp]
private lemma degThreeAbGraph_adj (u v : Fin 18) :
    degThreeAbGraph.Adj u v ↔ degThreeAbAdj u v = true := Iff.rfl

private instance : DecidableRel degThreeAbGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (degThreeAbGraph_adj u v).symm

private lemma degThreeAbGraph_degree (x : Fin 18) :
    degThreeAbGraph.degree x =
      if x.val < 4 then 3 else if x.val < 10 then 1 else 2 := by
  rw [degree_eq_card_filter]; revert x; decide

private def fin16Plus2ToFin18 : (Fin 16 ⊕ Unit) ⊕ Unit → Fin 18
  | .inl (.inl x) => Fin.castLE (by omega) x
  | .inl (.inr _) => 16
  | .inr _ => 17

private def fin18ToFin16Plus2 (x : Fin 18) : (Fin 16 ⊕ Unit) ⊕ Unit :=
  if h : x.val < 16 then .inl (.inl ⟨x.val, h⟩)
  else if x.val = 16 then .inl (.inr ())
  else .inr ()

private def subdivideTwo_degThreeAbGraph_iso :
    subdivideTwo degThreeSubdiv 0 1 2 ≃g degThreeAbGraph where
  toFun := fin16Plus2ToFin18
  invFun := fin18ToFin16Plus2
  left_inv := by
    rintro ((x | ⟨⟩) | ⟨⟩)
    · fin_cases x <;> rfl
    all_goals rfl
  right_inv := by intro x; fin_cases x <;> rfl
  map_rel_iff' := by
    intro a b
    revert a b
    simp only [Equiv.coe_fn_mk, degThreeAbGraph_adj]
    decide

private def degThreeAbComp (x : Fin 18) : Bool :=
  x == 3 || x == 8 || x == 9 || x == 14 || x == 15

private lemma loCount_degThreeSubdiv_ab (k : ℕ) :
    loCount (subdivideTwo degThreeSubdiv 0 1 2) k = k ^ 2 := by
  rw [loCount_iso subdivideTwo_degThreeAbGraph_iso k]
  have hbiv : ∀ x : Fin 18, bivalentNeighborCount degThreeAbGraph x =
      (Finset.univ.filter fun w : Fin 18 ↦ degThreeAbAdj x w = true ∧
        (if w.val < 4 then 3 else if w.val < 10 then 1 else 2) = 2).card := by
    intro x; rw [bivalentNeighborCount_def]; congr 1; ext w
    simp [mem_neighborFinset, degThreeAbGraph_degree]
  have hdense : IsBivalentDense degThreeAbGraph := by
    rw [isBivalentDense_iff]; intro x hx
    rw [degThreeAbGraph_degree, hbiv] at *; revert x hx; decide
  have hcomp_adj : ∀ a b : Fin 18, (bivalentSubgraph degThreeAbGraph).Adj a b →
      degThreeAbComp a = degThreeAbComp b := by
    intro a b hab
    rw [bivalentSubgraph_adj, degThreeAbGraph_adj, degThreeAbGraph_degree,
      degThreeAbGraph_degree] at hab
    revert a b hab; decide
  have hcomp_reach : ∀ a b : Fin 18, (bivalentSubgraph degThreeAbGraph).Reachable a b →
      degThreeAbComp a = degThreeAbComp b := by
    intro a b hab
    have hrt := (reachable_iff_reflTransGen _ _).mp hab
    clear hab
    induction hrt with
    | refl => rfl
    | tail _ h ih => exact ih.trans (hcomp_adj _ _ h)
  have rstep : ∀ {u v : Fin 18},
      (degThreeAbAdj u v = true ∧
        ((if u.val < 4 then 3 else if u.val < 10 then 1 else 2) = 2 ∨
          (if v.val < 4 then 3 else if v.val < 10 then 1 else 2) = 2)) →
      (bivalentSubgraph degThreeAbGraph).Reachable u v := by
    intro u v ⟨h1, h2⟩
    refine ((bivalentSubgraph_adj _ u v).mpr ⟨h1, ?_⟩).reachable
    simpa [degThreeAbGraph_degree] using h2
  have r_16 : (bivalentSubgraph degThreeAbGraph).Reachable 0 16 := rstep (by decide)
  have r_17 : (bivalentSubgraph degThreeAbGraph).Reachable 0 17 := rstep (by decide)
  have r_1 : (bivalentSubgraph degThreeAbGraph).Reachable 0 1 := r_16.trans (rstep (by decide))
  have r_2 : (bivalentSubgraph degThreeAbGraph).Reachable 0 2 := r_17.trans (rstep (by decide))
  have r_10 : (bivalentSubgraph degThreeAbGraph).Reachable 0 10 := r_1.trans (rstep (by decide))
  have r_11 : (bivalentSubgraph degThreeAbGraph).Reachable 0 11 := r_1.trans (rstep (by decide))
  have r_12 : (bivalentSubgraph degThreeAbGraph).Reachable 0 12 := r_2.trans (rstep (by decide))
  have r_13 : (bivalentSubgraph degThreeAbGraph).Reachable 0 13 := r_2.trans (rstep (by decide))
  have r_4 : (bivalentSubgraph degThreeAbGraph).Reachable 0 4 := r_10.trans (rstep (by decide))
  have r_5 : (bivalentSubgraph degThreeAbGraph).Reachable 0 5 := r_11.trans (rstep (by decide))
  have r_6 : (bivalentSubgraph degThreeAbGraph).Reachable 0 6 := r_12.trans (rstep (by decide))
  have r_7 : (bivalentSubgraph degThreeAbGraph).Reachable 0 7 := r_13.trans (rstep (by decide))
  have hreach0 : ∀ a : Fin 18, degThreeAbComp a = false →
      (bivalentSubgraph degThreeAbGraph).Reachable 0 a := by
    intro a ha
    fin_cases a <;> try exact absurd ha (by decide)
    · exact Reachable.rfl
    · exact r_1
    · exact r_2
    · exact r_4
    · exact r_5
    · exact r_6
    · exact r_7
    · exact r_10
    · exact r_11
    · exact r_12
    · exact r_13
    · exact r_16
    · exact r_17
  have r_14 : (bivalentSubgraph degThreeAbGraph).Reachable 3 14 := rstep (by decide)
  have r_15 : (bivalentSubgraph degThreeAbGraph).Reachable 3 15 := rstep (by decide)
  have r_8 : (bivalentSubgraph degThreeAbGraph).Reachable 3 8 := r_14.trans (rstep (by decide))
  have r_9 : (bivalentSubgraph degThreeAbGraph).Reachable 3 9 := r_15.trans (rstep (by decide))
  have hreach1 : ∀ a : Fin 18, degThreeAbComp a = true →
      (bivalentSubgraph degThreeAbGraph).Reachable 3 a := by
    intro a ha
    fin_cases a <;> try exact absurd ha (by decide)
    · exact Reachable.rfl
    · exact r_8
    · exact r_9
    · exact r_14
    · exact r_15
  have hconn : Nat.card (bivalentSubgraph degThreeAbGraph).ConnectedComponent = 2 := by
    let e : (bivalentSubgraph degThreeAbGraph).ConnectedComponent ≃ Bool :=
      { toFun := Quot.lift degThreeAbComp fun _ _ h ↦ hcomp_reach _ _ h
        invFun := fun b ↦ (bivalentSubgraph degThreeAbGraph).connectedComponentMk (cond b 3 0)
        left_inv := ConnectedComponent.ind fun a ↦ by
          change (bivalentSubgraph degThreeAbGraph).connectedComponentMk
              (cond (degThreeAbComp a) 3 0) =
            (bivalentSubgraph degThreeAbGraph).connectedComponentMk a
          cases ha : degThreeAbComp a
          · simp only [Bool.cond_false]; exact ConnectedComponent.eq.mpr (hreach0 a ha)
          · simp only [Bool.cond_true]; exact ConnectedComponent.eq.mpr (hreach1 a ha)
        right_inv := fun b ↦ by cases b <;> rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [bivalentDense_loCount_eq_pow hdense k, hconn]

private def degThreeAbcAdj (u v : Fin 19) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && (b == 16 || b == 17 || b == 18)) ||
  (a == 1 && (b == 10 || b == 11 || b == 16)) || (a == 4 && b == 10) || (a == 5 && b == 11) ||
  (a == 2 && (b == 12 || b == 13 || b == 17)) || (a == 6 && b == 12) || (a == 7 && b == 13) ||
  (a == 3 && (b == 14 || b == 15 || b == 18)) || (a == 8 && b == 14) || (a == 9 && b == 15)

private lemma degThreeAbcAdj_symm {u v : Fin 19} (h : degThreeAbcAdj u v = true) :
    degThreeAbcAdj v u = true := by
  simpa only [degThreeAbcAdj, min_comm, max_comm] using h

private lemma degThreeAbcAdj_irrefl (u : Fin 19) : ¬ (degThreeAbcAdj u u = true) := by
  revert u; decide

private def degThreeAbcGraph : SimpleGraph (Fin 19) where
  Adj u v := degThreeAbcAdj u v = true
  symm := ⟨fun _ _ h ↦ degThreeAbcAdj_symm h⟩
  loopless := ⟨degThreeAbcAdj_irrefl⟩

@[simp]
private lemma degThreeAbcGraph_adj (u v : Fin 19) :
    degThreeAbcGraph.Adj u v ↔ degThreeAbcAdj u v = true := Iff.rfl

private instance : DecidableRel degThreeAbcGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (degThreeAbcGraph_adj u v).symm

private lemma degThreeAbcGraph_degree (x : Fin 19) :
    degThreeAbcGraph.degree x =
      if x.val < 4 then 3 else if x.val < 10 then 1 else 2 := by
  rw [degree_eq_card_filter]; revert x; decide

private def subdivideThree_degThreeSubdiv_step_iso :
    subdivideThree degThreeSubdiv 0 1 2 3 ≃g degThreeAbGraph.subdivideEdge s((0 : Fin 18), 3) :=
  let e := subdivideTwo_degThreeAbGraph_iso
  { toFun := Sum.map e id
    invFun := Sum.map e.symm id
    left_inv := by rintro (a | ⟨⟩) <;> simp
    right_inv := by rintro (a | ⟨⟩) <;> simp
    map_rel_iff' := by
      intro a b
      change (degThreeAbGraph.subdivideEdge s((0 : Fin 18), 3)).Adj
          (Sum.map e id a) (Sum.map e id b) ↔
        (subdivideThree degThreeSubdiv 0 1 2 3).Adj a b
      have h0 : e (.inl (.inl 0)) = 0 := rfl
      have h3 : e (.inl (.inl 3)) = 3 := rfl
      rcases a with x | ⟨⟩ <;> rcases b with y | ⟨⟩
      · simp only [subdivideThree_def, Sum.map_inl, subdivideEdge_adj_inl_inl]
        rw [← h0, ← h3]
        exact and_congr e.map_rel_iff (by
          simp only [ne_eq, Sym2.eq_iff, e.injective.eq_iff])
      · simp only [subdivideThree_def, Sum.map_inl, Sum.map_inr, subdivideEdge_adj_inl_inr,
          Sym2.mem_iff]
        rw [← h0, ← h3, e.injective.eq_iff, e.injective.eq_iff]
      · simp only [subdivideThree_def, Sum.map_inl, Sum.map_inr, subdivideEdge_adj_inr_inl,
          Sym2.mem_iff]
        rw [← h0, ← h3, e.injective.eq_iff, e.injective.eq_iff]
      · simp only [subdivideThree_def, Sum.map_inr, subdivideEdge_adj_inr_inr] }

private def fin18Plus1ToFin19 : Fin 18 ⊕ Unit → Fin 19
  | .inl x => Fin.castLE (by omega) x
  | .inr _ => 18

private def fin19ToFin18Plus1 (x : Fin 19) : Fin 18 ⊕ Unit :=
  if h : x.val < 18 then .inl ⟨x.val, h⟩ else .inr ()

private def degThreeAbSubdiv_iso :
    degThreeAbGraph.subdivideEdge s((0 : Fin 18), 3) ≃g degThreeAbcGraph where
  toFun := fin18Plus1ToFin19
  invFun := fin19ToFin18Plus1
  left_inv := by
    rintro (x | ⟨⟩)
    · fin_cases x <;> rfl
    · rfl
  right_inv := by intro x; fin_cases x <;> rfl
  map_rel_iff' := by
    intro a b
    revert a b
    simp only [Equiv.coe_fn_mk, degThreeAbcGraph_adj]
    decide

private lemma loCount_degThreeSubdiv_abc (k : ℕ) :
    loCount (subdivideThree degThreeSubdiv 0 1 2 3) k = k := by
  rw [loCount_iso subdivideThree_degThreeSubdiv_step_iso k,
    loCount_iso degThreeAbSubdiv_iso k]
  have hbiv : ∀ x : Fin 19, bivalentNeighborCount degThreeAbcGraph x =
      (Finset.univ.filter fun w : Fin 19 ↦ degThreeAbcAdj x w = true ∧
        (if w.val < 4 then 3 else if w.val < 10 then 1 else 2) = 2).card := by
    intro x; rw [bivalentNeighborCount_def]; congr 1; ext w
    simp [mem_neighborFinset, degThreeAbcGraph_degree]
  have hdense : IsBivalentDense degThreeAbcGraph := by
    rw [isBivalentDense_iff]; intro x hx
    rw [degThreeAbcGraph_degree, hbiv] at *; revert x hx; decide
  have rstep : ∀ {u v : Fin 19},
      (degThreeAbcAdj u v = true ∧
        ((if u.val < 4 then 3 else if u.val < 10 then 1 else 2) = 2 ∨
          (if v.val < 4 then 3 else if v.val < 10 then 1 else 2) = 2)) →
      (bivalentSubgraph degThreeAbcGraph).Reachable u v := by
    intro u v ⟨h1, h2⟩
    refine ((bivalentSubgraph_adj _ u v).mpr ⟨h1, ?_⟩).reachable
    simpa [degThreeAbcGraph_degree] using h2
  have r_16 : (bivalentSubgraph degThreeAbcGraph).Reachable 0 16 := rstep (by decide)
  have r_17 : (bivalentSubgraph degThreeAbcGraph).Reachable 0 17 := rstep (by decide)
  have r_18 : (bivalentSubgraph degThreeAbcGraph).Reachable 0 18 := rstep (by decide)
  have r_1 : (bivalentSubgraph degThreeAbcGraph).Reachable 0 1 := r_16.trans (rstep (by decide))
  have r_2 : (bivalentSubgraph degThreeAbcGraph).Reachable 0 2 := r_17.trans (rstep (by decide))
  have r_3 : (bivalentSubgraph degThreeAbcGraph).Reachable 0 3 := r_18.trans (rstep (by decide))
  have r_10 : (bivalentSubgraph degThreeAbcGraph).Reachable 0 10 := r_1.trans (rstep (by decide))
  have r_11 : (bivalentSubgraph degThreeAbcGraph).Reachable 0 11 := r_1.trans (rstep (by decide))
  have r_12 : (bivalentSubgraph degThreeAbcGraph).Reachable 0 12 := r_2.trans (rstep (by decide))
  have r_13 : (bivalentSubgraph degThreeAbcGraph).Reachable 0 13 := r_2.trans (rstep (by decide))
  have r_14 : (bivalentSubgraph degThreeAbcGraph).Reachable 0 14 := r_3.trans (rstep (by decide))
  have r_15 : (bivalentSubgraph degThreeAbcGraph).Reachable 0 15 := r_3.trans (rstep (by decide))
  have r_4 : (bivalentSubgraph degThreeAbcGraph).Reachable 0 4 := r_10.trans (rstep (by decide))
  have r_5 : (bivalentSubgraph degThreeAbcGraph).Reachable 0 5 := r_11.trans (rstep (by decide))
  have r_6 : (bivalentSubgraph degThreeAbcGraph).Reachable 0 6 := r_12.trans (rstep (by decide))
  have r_7 : (bivalentSubgraph degThreeAbcGraph).Reachable 0 7 := r_13.trans (rstep (by decide))
  have r_8 : (bivalentSubgraph degThreeAbcGraph).Reachable 0 8 := r_14.trans (rstep (by decide))
  have r_9 : (bivalentSubgraph degThreeAbcGraph).Reachable 0 9 := r_15.trans (rstep (by decide))
  have hreach : ∀ a : Fin 19, (bivalentSubgraph degThreeAbcGraph).Reachable 0 a := by
    intro a; fin_cases a
    · exact Reachable.rfl
    · exact r_1
    · exact r_2
    · exact r_3
    · exact r_4
    · exact r_5
    · exact r_6
    · exact r_7
    · exact r_8
    · exact r_9
    · exact r_10
    · exact r_11
    · exact r_12
    · exact r_13
    · exact r_14
    · exact r_15
    · exact r_16
    · exact r_17
    · exact r_18
  have hsub : Subsingleton (bivalentSubgraph degThreeAbcGraph).ConnectedComponent :=
    ⟨ConnectedComponent.ind fun a ↦ ConnectedComponent.ind fun b ↦
      ConnectedComponent.eq.mpr ((hreach a).symm.trans (hreach b))⟩
  have hne : Nonempty (bivalentSubgraph degThreeAbcGraph).ConnectedComponent :=
    ⟨(bivalentSubgraph degThreeAbcGraph).connectedComponentMk 0⟩
  have hcard1 : Nat.card (bivalentSubgraph degThreeAbcGraph).ConnectedComponent = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨hsub, hne⟩
  rw [bivalentDense_loCount_eq_pow hdense k, hcard1, pow_one]

/-- Exact locally-optimal `k`-coloring count of `degThreeRecurGraph` (`fig:deg_three_recur`):
`3 * k ^ 2 - 2 * k`. -/
theorem loCount_degThreeRecurGraph (k : ℕ) :
    (loCount degThreeRecurGraph k : ℤ) = 3 * (k : ℤ) ^ 2 - 2 * (k : ℤ) := by
  have hdeg0 : degThreeSubdiv.degree 0 = 3 := by rw [degThreeSubdiv_degree]; decide
  rw [loCount_degThreeRecurGraph_eq_subdiv,
    loCount_trivalent (G := degThreeSubdiv) (v := 0) (a := 1) (b := 2) (c := 3)
      hdeg0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k,
    ← loCount_iso degThreeSubdiv_swap23_iso k,
    ← loCount_iso degThreeSubdiv_cycle123_iso k,
    loCount_degThreeSubdiv_ab k, loCount_degThreeSubdiv_abc k]
  push_cast; ring

/-- The LO-polynomial of `degThreeRecurGraph` (`fig:deg_three_recur`,
`degree_three_recursion.png`) is `3 * X ^ 2 - 2 * X`. -/
theorem loPoly_degThreeRecurGraph :
    loPoly degThreeRecurGraph = 3 * Polynomial.X ^ 2 - 2 * Polynomial.X := by
  symm; refine eq_loPoly_of_eval_eq degThreeRecurGraph fun k ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
    Polynomial.eval_X, loCount_degThreeRecurGraph k]

end TrivalentPolynomialAndFigureThree

end

end Papers.arxiv_2603_18289
