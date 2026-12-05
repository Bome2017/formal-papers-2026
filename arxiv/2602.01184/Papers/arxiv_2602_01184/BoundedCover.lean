/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Jankó, Attila Joó, "Well-order
   a flame", arXiv:2602.01184v1, https://arxiv.org/abs/2602.01184. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01184.AugmentingPath
public import Papers.arxiv_2602_01184.ContractToRoot

/-!
# Root-Edge-Bounded Cover Extension for Directed Path Systems

Proves that in any `r`-rooted directed multigraph `G`, if the incoming edge set
`inEdgesAt G Set.univ v` at `v ≠ r` is coverable from `r` and `Ps` is a pairwise edge-disjoint
family of simple `r`–`v` paths missing at most `n` incoming edges at `v`, then there exists a
pairwise edge-disjoint family `Qs` of simple `r`–`v` paths covering all of `inEdgesAt G Set.univ v`
that uses every `r`-outgoing edge traversed by `Ps` and at most `n` additional `r`-outgoing edges.
The induction combines the augmenting path dichotomy (`augmenting_path_dichotomy_or`) with
edge-disjoint Pym linking (`DirectedMultigraph.exists_edgeDisjoint_pym_linking`) on the auxiliary
contraction `contractToRoot`.

## Main declarations

- **Root-edge-bounded cover extension**: `exists_cover_inEdgesAt_at_most_n_more_le`,
  `exists_cover_inEdgesAt_at_most_n_more`.

## Source correspondence

`Well-order_a_flame.tex` (`arXiv:2602.01184v1`, Section 3,
lines 406–434):
- Corollary 3.7 (lines 406–434):
  `exists_cover_inEdgesAt_at_most_n_more_le`, `exists_cover_inEdgesAt_at_most_n_more`.
-/

@[expose] public section

namespace Papers.arxiv_2602_01184

open DirectedMultigraph TauCeti TauCeti.ArrowWalk

/-! ### Root-Edge-Bounded Cover Extension -/

section BoundedCoverExtension

universe u v

private lemma exists_pym_linked_contractToRoot {V : Type u} {E : Type v}
    (G : DirectedMultigraph V E) {X : Set V} {r v : V}
    (hv : v ≠ r) (hvX : v ∈ X) (hrX : r ∉ X)
    (hcov : IsCoverable G r v (inEdgesAt G Set.univ v))
    {Ps : Set (ArrowWalk G.ArrowHom r v)}
    (hP : ∀ p ∈ Ps, p.IsPath)
    (hdisj : Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)))
    (htrans : IsTransversal G Ps (inCut G Set.univ X)) :
    ∃ (ι : Type max u v)
      (S : ι → ArrowWalk (contractToRoot G Xᶜ r).ArrowHom
        ⟨r, Or.inr rfl⟩ ⟨v, Or.inl (not_not.mpr hvX)⟩),
      (∀ k, (S k).IsPath) ∧
      (∀ {k₁ k₂ : ι}, k₁ ≠ k₂ → Disjoint (edgeSet (S k₁)) (edgeSet (S k₂))) ∧
      (∀ (e : E) (he : e ∈ inCut G Set.univ X),
        ∃ k, (⟨e, not_not.mpr (mem_inCut.mp he).2.2⟩ : {a : E // G.tgt a ∉ Xᶜ}) ∈
          edgeSet (S k)) ∧
      (∀ (e : E) (he : e ∈ inEdgesAt G Set.univ v),
        ∃ k, (⟨e, not_not.mpr ((mem_inEdgesAt.mp he).2.symm ▸ hvX)⟩ :
          {a : E // G.tgt a ∉ Xᶜ}) ∈ edgeSet (S k)) := by
  classical
  obtain ⟨-, Rs, hR, hRdisj, hRcov⟩ := isCoverable_iff.mp hcov
  obtain ⟨htrans_sub, htrans_uniq⟩ := isTransversal_iff.mp htrans
  let U : Set V := Xᶜ
  have hrU : r ∈ U := hrX
  have hvU : v ∉ U := not_not.mpr hvX
  let G' := contractToRoot G U r
  let r' : ContractVert U r := ⟨r, Or.inr rfl⟩
  let v' : ContractVert U r := ⟨v, Or.inl hvU⟩
  have hv' : v' ≠ r' := fun h ↦ hv (congrArg Subtype.val h)
  have hr' : G'.IsRooted r' := isRooted_contractToRoot G hrU
  let ι₁ : Type max u v := ULift.{u, v} ↑(inCut G Set.univ X)
  let ι₂ : Type max u v := ↑Rs
  have hex_P : ∀ e : inCut G Set.univ X, ∃ p ∈ Ps, e.1 ∈ edgeSet p := fun e ↦
    let ⟨p, hp, hpe⟩ := Set.mem_iUnion₂.mp (htrans_sub e.2); ⟨p, hp, hpe⟩
  have hP_stay : ∀ p ∈ Ps, ∀ e, ∀ hep : e ∈ edgeSet p, e ∈ inCut G Set.univ X →
      ∀ x ∈ (terminalSegment p e hep).vertices, x ≠ G.src e → x ∈ X := by
    intro p hp e hep hecut
    obtain ⟨e', he', he'cut, hstay, -⟩ := exists_last_inCut_edge p hrX hvX
    obtain ⟨_, _, huniq⟩ := htrans_uniq p hp
    have heeq : e = e' := (huniq e ⟨hep, hecut⟩).trans (huniq e' ⟨he', he'cut⟩).symm
    subst heeq; exact hstay
  let P₁ : ι₁ → ArrowWalk G'.ArrowHom r' v' := fun e ↦
    let p := (hex_P e.down).choose
    liftTerminalToContractToRoot hvX p (hP p (hex_P e.down).choose_spec.1) e.down.1
      (hex_P e.down).choose_spec.2 e.down.2
      (hP_stay p (hex_P e.down).choose_spec.1 e.down.1 (hex_P e.down).choose_spec.2 e.down.2)
  have hP₁_path : ∀ i, (P₁ i).IsPath := fun i ↦
    isPath_liftTerminalToContractToRoot hrX hvX _ (hP _ (hex_P i.down).choose_spec.1) _ _ _ _
  have hP₁_edgeSet : ∀ i : ι₁, Subtype.val '' edgeSet (P₁ i) =
      edgeSet (terminalSegment (hex_P i.down).choose i.down.1 (hex_P i.down).choose_spec.2) :=
    fun i ↦ edgeSet_liftTerminalToContractToRoot hvX _
      (hP _ (hex_P i.down).choose_spec.1) _ _ _ _
  have hP₁_disj : Pairwise fun i₁ i₂ ↦ (P₁ i₁).arrows.Disjoint (P₁ i₂).arrows := fun i₁ i₂ hi ↦ by
    dsimp only
    rw [← walkEdges_disjoint_iff_arrows_disjoint, List.disjoint_left]
    intro a ha₁ ha₂
    have hp₁ := (hex_P i₁.down).choose_spec.1
    have hp₂ := (hex_P i₂.down).choose_spec.1
    have hp₁₂ : (hex_P i₁.down).choose ≠ (hex_P i₂.down).choose := fun heq ↦ by
      obtain ⟨_, _, huniq⟩ := htrans_uniq _ hp₁
      exact hi (congrArg ULift.up (Subtype.ext
        ((huniq i₁.down.1 ⟨(hex_P i₁.down).choose_spec.2, i₁.down.2⟩).trans
        (huniq i₂.down.1 ⟨heq ▸ (hex_P i₂.down).choose_spec.2, i₂.down.2⟩).symm)))
    have ha₁_sub : a.1 ∈ Subtype.val '' edgeSet (P₁ i₁) := ⟨a, mem_edgeSet.mpr ha₁, rfl⟩
    have ha₂_sub : a.1 ∈ Subtype.val '' edgeSet (P₁ i₂) := ⟨a, mem_edgeSet.mpr ha₂, rfl⟩
    rw [hP₁_edgeSet i₁] at ha₁_sub
    rw [hP₁_edgeSet i₂] at ha₂_sub
    exact Set.disjoint_left.mp (hdisj hp₁ hp₂ hp₁₂)
      (terminalSegment_edgeSet_subset _ _ _ ha₁_sub)
      (terminalSegment_edgeSet_subset _ _ _ ha₂_sub)
  have hex_R_cut : ∀ R : Rs, ∃ (e : E) (he : e ∈ edgeSet R.1), e ∈ inCut G Set.univ X ∧
      (∀ x ∈ (terminalSegment R.1 e he).vertices, x ≠ G.src e → x ∈ X) := fun R ↦ by
    obtain ⟨e, he, hecut, hstay, -⟩ := exists_last_inCut_edge R.1 hrX hvX
    exact ⟨e, he, hecut, hstay⟩
  let P₂ : ι₂ → ArrowWalk G'.ArrowHom r' v' := fun R ↦
    liftTerminalToContractToRoot hvX R.1 (hR R.1 R.2) (hex_R_cut R).choose
      (hex_R_cut R).choose_spec.choose (hex_R_cut R).choose_spec.choose_spec.1
      (hex_R_cut R).choose_spec.choose_spec.2
  have hP₂_path : ∀ j, (P₂ j).IsPath := fun j ↦
    isPath_liftTerminalToContractToRoot hrX hvX _ (hR j.1 j.2) _ _ _ _
  have hP₂_edgeSet : ∀ j : ι₂, Subtype.val '' edgeSet (P₂ j) =
      edgeSet (terminalSegment j.1 (hex_R_cut j).choose (hex_R_cut j).choose_spec.choose) :=
    fun j ↦ edgeSet_liftTerminalToContractToRoot hvX _ (hR j.1 j.2) _ _ _ _
  have hP₂_disj : Pairwise fun j₁ j₂ ↦ (P₂ j₁).arrows.Disjoint (P₂ j₂).arrows := fun j₁ j₂ hj ↦ by
    dsimp only
    rw [← walkEdges_disjoint_iff_arrows_disjoint, List.disjoint_left]
    intro a ha₁ ha₂
    have ha₁_sub : a.1 ∈ Subtype.val '' edgeSet (P₂ j₁) := ⟨a, mem_edgeSet.mpr ha₁, rfl⟩
    have ha₂_sub : a.1 ∈ Subtype.val '' edgeSet (P₂ j₂) := ⟨a, mem_edgeSet.mpr ha₂, rfl⟩
    rw [hP₂_edgeSet j₁] at ha₁_sub
    rw [hP₂_edgeSet j₂] at ha₂_sub
    exact Set.disjoint_left.mp (hRdisj j₁.2 j₂.2 fun h ↦ hj (Subtype.ext h))
      (terminalSegment_edgeSet_subset _ _ _ ha₁_sub)
      (terminalSegment_edgeSet_subset _ _ _ ha₂_sub)
  obtain ⟨ι, S, hS_path, hS_disj, hS_cov₁, hS_cov₂, -, -⟩ :=
    exists_edgeDisjoint_pym_linking G' hv' hr' P₁ P₂ hP₁_path hP₂_path hP₁_disj hP₂_disj
  refine ⟨ι, S, hS_path, fun hab ↦
    Set.disjoint_left.mpr (walkEdges_disjoint_iff_arrows_disjoint.mpr (hS_disj hab)), ?_, ?_⟩
  · intro e hecut
    let i : ι₁ := ULift.up ⟨e, hecut⟩
    obtain ⟨e', he', he'val⟩ : e ∈ Subtype.val '' edgeSet (P₁ i) := by
      rw [hP₁_edgeSet i]; exact mem_edgeSet_terminalSegment _ _ _
    have hsrc' : G'.src e' = r' := by
      simp only [G', contractToRoot_src, he'val,
        contractMap_mem r (show G.src e ∈ U from (mem_inCut.mp hecut).2.1), r']
    obtain ⟨k, hk⟩ := hS_cov₁ i e' (mem_edgeSet.mp he') hsrc'
    exact ⟨k, (Subtype.ext he'val : e' = ⟨e, _⟩) ▸ mem_edgeSet.mpr hk⟩
  · intro e hev
    obtain ⟨R, hRmem, heR⟩ := Set.mem_iUnion₂.mp (hRcov hev)
    let j : ι₂ := ⟨R, hRmem⟩
    have he_last : e = lastEdge R hv.symm :=
      (isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge hv.symm (hR R hRmem) heR).mp
        (mem_inEdgesAt.mp hev).2
    obtain ⟨e', he', he'val⟩ : e ∈ Subtype.val '' edgeSet (P₂ j) := by
      rw [hP₂_edgeSet j]
      exact he_last ▸ lastEdge_mem_terminalSegment hv.symm R _ _
    obtain ⟨k, hk⟩ := hS_cov₂ j e' (mem_edgeSet.mp he')
      (Subtype.ext (by rw [contractToRoot_tgt]; exact he'val.symm ▸ (mem_inEdgesAt.mp hev).2))
    exact ⟨k, (Subtype.ext he'val : e' = ⟨e, _⟩) ▸ mem_edgeSet.mpr hk⟩

private lemma disjoint_edgeSet_initialSegment_union_dropContractWalk {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {X : Set V} {r v : V}
    {Ps : Set (ArrowWalk G.ArrowHom r v)}
    (hP : ∀ p ∈ Ps, p.IsPath)
    (hdisj : Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)))
    (htrans_uniq : ∀ p ∈ Ps, ∃! e, e ∈ edgeSet p ∧ e ∈ inCut G Set.univ X)
    {x₁' y₁' x₂' y₂' : ContractVert Xᶜ r}
    {S₁ : ArrowWalk (contractToRoot G Xᶜ r).ArrowHom ⟨r, Or.inr rfl⟩ y₁'}
    {S₂ : ArrowWalk (contractToRoot G Xᶜ r).ArrowHom ⟨r, Or.inr rfl⟩ y₂'}
    (hS_disj : Disjoint (edgeSet S₁) (edgeSet S₂))
    {f₁ f₂ : {e : E // G.tgt e ∉ Xᶜ}}
    {t₁ : ArrowWalk (contractToRoot G Xᶜ r).ArrowHom x₁' y₁'}
    {t₂ : ArrowWalk (contractToRoot G Xᶜ r).ArrowHom x₂' y₂'}
    (hf₁_mem : f₁ ∈ edgeSet S₁) (hf₂_mem : f₂ ∈ edgeSet S₂)
    (ht₁_sub : edgeSet t₁ ⊆ edgeSet S₁) (ht₂_sub : edgeSet t₂ ⊆ edgeSet S₂)
    (ht₁ : (⟨r, Or.inr rfl⟩ : ContractVert Xᶜ r) ∉ t₁.vertices)
    (ht₂ : (⟨r, Or.inr rfl⟩ : ContractVert Xᶜ r) ∉ t₂.vertices)
    (hf₁_cut : f₁.1 ∈ inCut G Set.univ X) (hf₂_cut : f₂.1 ∈ inCut G Set.univ X)
    {p₁ p₂ : ArrowWalk G.ArrowHom r v}
    (hp₁ : p₁ ∈ Ps) (hp₂ : p₂ ∈ Ps)
    (hep₁ : f₁.1 ∈ edgeSet p₁) (hep₂ : f₂.1 ∈ edgeSet p₂)
    (hstay₁ : ∀ w ∈ (initialSegment p₁ f₁.1 hep₁).vertices, w ≠ G.tgt f₁.1 → w ∉ X)
    (hstay₂ : ∀ w ∈ (initialSegment p₂ f₂.1 hep₂).vertices, w ≠ G.tgt f₂.1 → w ∉ X) :
    Disjoint (edgeSet (initialSegment p₁ f₁.1 hep₁) ∪ edgeSet (dropContractWalk t₁ ht₁))
      (edgeSet (initialSegment p₂ f₂.1 hep₂) ∪ edgeSet (dropContractWalk t₂ ht₂)) := by
  have hf_ne : f₁.1 ≠ f₂.1 := fun heq ↦
    Set.disjoint_left.mp hS_disj hf₁_mem (Subtype.ext heq ▸ hf₂_mem)
  have hp_ne : p₁ ≠ p₂ := fun heq ↦ by
    obtain ⟨_, _, huniq⟩ := htrans_uniq p₁ hp₁
    exact hf_ne ((huniq f₁.1 ⟨hep₁, hf₁_cut⟩).trans (huniq f₂.1 ⟨heq ▸ hep₂, hf₂_cut⟩).symm)
  have hinit_disj : Disjoint
      (edgeSet (initialSegment p₁ f₁.1 hep₁)) (edgeSet (initialSegment p₂ f₂.1 hep₂)) :=
    (hdisj hp₁ hp₂ hp_ne).mono
      (initialSegment_edgeSet_subset p₁ f₁.1 hep₁) (initialSegment_edgeSet_subset p₂ f₂.1 hep₂)
  have htail_disj :
      Disjoint (edgeSet (dropContractWalk t₁ ht₁)) (edgeSet (dropContractWalk t₂ ht₂)) := by
    rw [Set.disjoint_left, edgeSet_dropContractWalk, edgeSet_dropContractWalk]
    rintro a ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, haeq⟩
    exact Set.disjoint_left.mp hS_disj (ht₁_sub ha₁) (ht₂_sub (Subtype.ext haeq ▸ ha₂))
  have hcross : ∀ {ya xb yb : ContractVert Xᶜ r}
      {Sa : ArrowWalk (contractToRoot G Xᶜ r).ArrowHom ⟨r, Or.inr rfl⟩ ya}
      {Sb : ArrowWalk (contractToRoot G Xᶜ r).ArrowHom ⟨r, Or.inr rfl⟩ yb}
      {fa : {e : E // G.tgt e ∉ Xᶜ}} {tb : ArrowWalk (contractToRoot G Xᶜ r).ArrowHom xb yb}
      {htb : (⟨r, Or.inr rfl⟩ : ContractVert Xᶜ r) ∉ tb.vertices}
      {pa : ArrowWalk G.ArrowHom r v} (hpa : pa ∈ Ps) {hepa : fa.1 ∈ edgeSet pa},
      (∀ w ∈ (initialSegment pa fa.1 hepa).vertices, w ≠ G.tgt fa.1 → w ∉ X) →
      Disjoint (edgeSet Sa) (edgeSet Sb) → fa ∈ edgeSet Sa → edgeSet tb ⊆ edgeSet Sb →
      Disjoint (edgeSet (initialSegment pa fa.1 hepa)) (edgeSet (dropContractWalk tb htb)) := by
    intro ya xb yb Sa Sb fa tb htb pa hpa hepa hstaya hd hfa_mem htb_sub
    rw [Set.disjoint_left, edgeSet_dropContractWalk]
    rintro e hea ⟨e', he', he'val⟩
    have htgt_inX : G.tgt e ∈ X := not_not.mp <|
      dropContractWalk_vertices_notMem tb htb _ (tgt_mem_vertices_of_mem_edgeSet
        (by rw [edgeSet_dropContractWalk]; exact ⟨e', he', he'val⟩))
    have hgt_eq : G.tgt e = G.tgt fa.1 := by_contra fun hne ↦
      hstaya _ (tgt_mem_vertices_of_mem_edgeSet hea) hne htgt_inX
    have he_eq : e = fa.1 := tgt_inj_on_isPath (isPath_initialSegment (hP pa hpa) fa.1 hepa) hea
      (mem_edgeSet_initialSegment pa fa.1 hepa) hgt_eq
    exact Set.disjoint_left.mp hd hfa_mem
      (htb_sub ((Subtype.ext (he'val.trans he_eq) : e' = fa) ▸ he'))
  exact Disjoint.union_left
    (Disjoint.union_right hinit_disj (hcross hp₁ hstay₁ hS_disj hf₁_mem ht₂_sub))
    (Disjoint.union_right (hcross hp₂ hstay₂ hS_disj.symm hf₂_mem ht₁_sub).symm htail_disj)

private lemma exists_cover_inEdgesAt_of_optionII {V : Type u} {E : Type v}
    (G : DirectedMultigraph V E) {r v : V} (hv : v ≠ r)
    (hcov : IsCoverable G r v (inEdgesAt G Set.univ v))
    {Ps : Set (ArrowWalk G.ArrowHom r v)}
    (hP : ∀ p ∈ Ps, p.IsPath)
    (hdisj : Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)))
    (hII : OptionII G r v Ps) :
    ∃ Qs : Set (ArrowWalk G.ArrowHom r v),
      (∀ q ∈ Qs, q.IsPath) ∧
      Qs.Pairwise (fun q₁ q₂ ↦ Disjoint (edgeSet q₁) (edgeSet q₂)) ∧
      inEdgesAt G Set.univ v ⊆ (⋃ q ∈ Qs, edgeSet q) ∧
      {e : E | G.src e = r ∧ e ∈ (⋃ q ∈ Qs, edgeSet q)} =
        {e : E | G.src e = r ∧ e ∈ (⋃ p ∈ Ps, edgeSet p)} := by
  classical
  obtain ⟨X, hvX, hrX, htrans⟩ := optionII_iff.mp hII
  obtain ⟨htrans_sub, htrans_uniq⟩ := isTransversal_iff.mp htrans
  let U : Set V := Xᶜ
  have hrU : r ∈ U := hrX
  have hvU : v ∉ U := not_not.mpr hvX
  let G' := contractToRoot G U r
  let r' : ContractVert U r := ⟨r, Or.inr rfl⟩
  let v' : ContractVert U r := ⟨v, Or.inl hvU⟩
  have hv' : v' ≠ r' := fun h ↦ hv (congrArg Subtype.val h)
  obtain ⟨ι, S, hS_path, hS_disj_edges, hS_cut, hS_in⟩ :=
    exists_pym_linked_contractToRoot G hv hvX hrX hcov hP hdisj htrans
  have hex_P : ∀ e : inCut G Set.univ X, ∃ p ∈ Ps, e.1 ∈ edgeSet p := fun e ↦
    let ⟨p, hp, hpe⟩ := Set.mem_iUnion₂.mp (htrans_sub e.2); ⟨p, hp, hpe⟩
  have hP_stay : ∀ p ∈ Ps, ∀ e, ∀ hep : e ∈ edgeSet p, e ∈ inCut G Set.univ X →
      ∀ x ∈ (terminalSegment p e hep).vertices, x ≠ G.src e → x ∈ X := by
    intro p hp e hep hecut
    obtain ⟨e', he', he'cut, hstay, -⟩ := exists_last_inCut_edge p hrX hvX
    obtain ⟨_, _, huniq⟩ := htrans_uniq p hp
    have heeq : e = e' := (huniq e ⟨hep, hecut⟩).trans (huniq e' ⟨he', he'cut⟩).symm
    subst heeq; exact hstay
  have hS_split : ∀ k : ι, ∃ (e_k : {e : E // G.tgt e ∉ U}) (hs : G'.src e_k = r')
      (tail_k : ArrowWalk G'.ArrowHom (G'.tgt e_k) v'),
      S k = ((nil r').cons ⟨e_k, hs, rfl⟩).comp tail_k ∧
        tail_k.IsPath ∧ r' ∉ tail_k.vertices :=
    fun k ↦ isPath_split_first_edge (hS_path k) hv'.symm
  let e_of : ι → E := fun k ↦ (hS_split k).choose.1
  have he_cut : ∀ k : ι, e_of k ∈ inCut G Set.univ X := fun k ↦ by
    have hsrc := (hS_split k).choose_spec.choose
    have hesU : G.src (e_of k) ∈ U := by
      by_contra hnot
      rw [contractToRoot_src, contractMap_notMem r hnot] at hsrc
      have heq : G.src (e_of k) = r := congrArg Subtype.val hsrc
      rw [heq] at hnot; exact hnot hrU
    exact mem_inCut.mpr ⟨Set.mem_univ _, hesU, not_not.mp (hS_split k).choose.2⟩
  have he_S_mem : ∀ k : ι, (hS_split k).choose ∈ edgeSet (S k) := fun k ↦ by
    obtain ⟨tail_k, hSk, -⟩ := (hS_split k).choose_spec.choose_spec
    have hmem : (hS_split k).choose ∈
        edgeSet (((nil r').cons ⟨(hS_split k).choose,
          (hS_split k).choose_spec.choose, rfl⟩).comp tail_k) := by simp
    rwa [← hSk] at hmem
  have htail_sub : ∀ k : ι,
      edgeSet (hS_split k).choose_spec.choose_spec.choose ⊆ edgeSet (S k) := fun k _ hx ↦ by
    rw [(hS_split k).choose_spec.choose_spec.choose_spec.1, edgeSet_comp]; exact Or.inr hx
  let p_of : ι → ArrowWalk G.ArrowHom r v := fun k ↦ (hex_P ⟨e_of k, he_cut k⟩).choose
  have hp_of_mem : ∀ k : ι, p_of k ∈ Ps := fun k ↦ (hex_P ⟨e_of k, he_cut k⟩).choose_spec.1
  have he_p_of_mem : ∀ k : ι, e_of k ∈ edgeSet (p_of k) :=
    fun k ↦ (hex_P ⟨e_of k, he_cut k⟩).choose_spec.2
  have hinit_stay : ∀ k : ι,
      ∀ w ∈ (initialSegment (p_of k) (e_of k) (he_p_of_mem k)).vertices,
        w ≠ G.tgt (e_of k) → w ∉ X := fun k ↦ by
    obtain ⟨e₁, he₁, he₁cut, hstay, -⟩ :=
      isPath_exists_first_inCut_edge (hP (p_of k) (hp_of_mem k)) hrX hvX
    obtain ⟨_, _, huniq⟩ := htrans_uniq (p_of k) (hp_of_mem k)
    have heq : e_of k = e₁ := (huniq (e_of k) ⟨he_p_of_mem k, he_cut k⟩).trans
      (huniq e₁ ⟨he₁, he₁cut⟩).symm
    subst heq; exact hstay
  let tail_G : ∀ k : ι, ArrowWalk G.ArrowHom (G.tgt (e_of k)) v := fun k ↦
    dropContractWalk (hS_split k).choose_spec.choose_spec.choose
      (hS_split k).choose_spec.choose_spec.choose_spec.2.2
  have htail_G_edge : ∀ k : ι, edgeSet (tail_G k) =
      Subtype.val '' edgeSet (hS_split k).choose_spec.choose_spec.choose := fun _ ↦
    edgeSet_dropContractWalk _ _
  have htail_G_path : ∀ k : ι, (tail_G k).IsPath := fun k ↦
    (isPath_def (tail_G k)).mpr <| by
      change (dropContractWalk (hS_split k).choose_spec.choose_spec.choose
        (hS_split k).choose_spec.choose_spec.choose_spec.2.2).vertices.Nodup
      rw [vertices_dropContractWalk]
      exact ((isPath_def _).mp
        (hS_split k).choose_spec.choose_spec.choose_spec.2.1).map Subtype.val_injective
  have htail_G_inX : ∀ k : ι, ∀ w ∈ (tail_G k).vertices, w ∈ X := fun _ w hw ↦
    not_not.mp (dropContractWalk_vertices_notMem _ _ w hw)
  let Q : ι → ArrowWalk G.ArrowHom r v := fun k ↦
    (initialSegment (p_of k) (e_of k) (he_p_of_mem k)).comp (tail_G k)
  let Qs : Set (ArrowWalk G.ArrowHom r v) := Set.range Q
  have hQ_disj : Pairwise fun k₁ k₂ ↦ Disjoint (edgeSet (Q k₁)) (edgeSet (Q k₂)) :=
    fun k₁ k₂ hk ↦ by
      dsimp only [Q]
      rw [edgeSet_comp, edgeSet_comp]
      exact disjoint_edgeSet_initialSegment_union_dropContractWalk hP hdisj htrans_uniq
        (hS_disj_edges hk) (he_S_mem k₁) (he_S_mem k₂) (htail_sub k₁) (htail_sub k₂) _ _
        (he_cut k₁) (he_cut k₂) (hp_of_mem k₁) (hp_of_mem k₂) (he_p_of_mem k₁) (he_p_of_mem k₂)
        (hinit_stay k₁) (hinit_stay k₂)
  refine ⟨Qs, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact IsPath.comp_of_inter_eq
      (isPath_initialSegment (hP (p_of k) (hp_of_mem k)) _ _) (htail_G_path k)
      fun w hw₁ hw₂ ↦ by_contra fun hne ↦ hinit_stay k w hw₁ hne (htail_G_inX k w hw₂)
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne; exact hQ_disj fun h ↦ hne (congrArg Q h)
  · intro e hev
    let e' : {a : E // G.tgt a ∉ U} := ⟨e, not_not.mpr ((mem_inEdgesAt.mp hev).2.symm ▸ hvX)⟩
    obtain ⟨k, hk_edge⟩ := hS_in e hev
    change e' ∈ edgeSet (S k) at hk_edge
    refine Set.mem_iUnion₂.mpr ⟨Q k, ⟨k, rfl⟩, ?_⟩
    have hSk := (hS_split k).choose_spec.choose_spec.choose_spec.1
    rw [hSk, edgeSet_comp, edgeSet_cons, edgeSet_nil, Set.mem_union, Set.mem_insert_iff,
      Set.mem_empty_iff_false, or_false] at hk_edge
    rw [edgeSet_comp]
    rcases hk_edge with he'_eq | htail_mem
    · have he_eq : e = e_of k := congrArg Subtype.val he'_eq
      rw [he_eq]
      exact Or.inl (mem_edgeSet_initialSegment (p_of k) (e_of k) (he_p_of_mem k))
    · exact Or.inr (by rw [htail_G_edge]; exact ⟨e', htail_mem, rfl⟩)
  · ext e
    refine ⟨fun ⟨hsr, heQ⟩ ↦ ?_, fun ⟨hsr, heP⟩ ↦ ?_⟩
    · obtain ⟨_, ⟨k, rfl⟩, heQk⟩ := Set.mem_iUnion₂.mp heQ
      rw [edgeSet_comp] at heQk
      rcases heQk with he_init | he_tail
      · exact ⟨hsr, Set.mem_iUnion₂.mpr ⟨p_of k, hp_of_mem k,
          initialSegment_edgeSet_subset _ _ _ he_init⟩⟩
      · exact (hrX (htail_G_inX k r (hsr ▸ src_mem_vertices_of_mem_edgeSet he_tail))).elim
    · obtain ⟨p, hp, hep⟩ := Set.mem_iUnion₂.mp heP
      obtain ⟨e_p, hep_mem, he_pcut, -⟩ := exists_last_inCut_edge p hrX hvX
      let e_p' : {a : E // G.tgt a ∉ U} := ⟨e_p, not_not.mpr (mem_inCut.mp he_pcut).2.2⟩
      obtain ⟨k, hk_edge⟩ := hS_cut e_p he_pcut
      change e_p' ∈ edgeSet (S k) at hk_edge
      have hsrc' : G'.src e_p' = r' := by
        simp only [G', contractToRoot_src,
          contractMap_mem r (show G.src e_p ∈ U from (mem_inCut.mp he_pcut).2.1), r', e_p']
      obtain ⟨tail_k, hSk, _, hnot_r'⟩ := (hS_split k).choose_spec.choose_spec
      have he_p'_eq : e_p' = (hS_split k).choose := by
        rw [hSk, edgeSet_comp, edgeSet_cons, edgeSet_nil, Set.mem_union, Set.mem_insert_iff,
          Set.mem_empty_iff_false, or_false] at hk_edge
        exact hk_edge.elim id fun htail_mem ↦
          (hnot_r' (Eq.mp (congrArg (· ∈ tail_k.vertices) hsrc')
            (src_mem_vertices_of_mem_edgeSet htail_mem))).elim
      have he_p_eq : e_p = e_of k := congrArg Subtype.val he_p'_eq
      have hp_eq : p = p_of k := by_contra fun hne ↦
        Set.disjoint_left.mp (hdisj hp (hp_of_mem k) hne) hep_mem (he_p_eq ▸ he_p_of_mem k)
      refine ⟨hsr, Set.mem_iUnion₂.mpr ⟨Q k, ⟨k, rfl⟩, ?_⟩⟩
      rw [edgeSet_comp]
      refine Or.inl ?_
      have hep_k : e ∈ edgeSet (p_of k) := hp_eq ▸ hep
      rw [← initialSegment_edgeSet_union_terminalSegment
        (hP (p_of k) (hp_of_mem k)) (e_of k) (he_p_of_mem k)] at hep_k
      rcases hep_k with he_init | he_term
      · exact he_init
      · have hr_term : r ∈ (terminalSegment p e_p hep_mem).vertices := by
          have hr_k := hsr ▸ src_mem_vertices_of_mem_edgeSet he_term
          subst hp_eq he_p_eq; exact hr_k
        have hr_src : r = G.src e_p := by_contra fun hne ↦
          hrX (hP_stay p hp e_p hep_mem he_pcut r hr_term hne)
        have he_eq_ep : e = e_p := src_inj_on_isPath (hP p hp) hep hep_mem (hsr.trans hr_src)
        subst he_eq_ep
        rw [he_p_eq]
        exact mem_edgeSet_initialSegment (p_of k) (e_of k) (he_p_of_mem k)

/-- In an `r`-rooted directed multigraph `G` with `v ≠ r` and `inEdgesAt G Set.univ v` coverable
from `r`, for any `n : ℕ` and any pairwise edge-disjoint system `Ps` of simple `r`–`v` paths whose
uncovered incoming edges at `v` form a finite set of cardinality at most `n`, there exists a
pairwise edge-disjoint system `Qs` of simple `r`–`v` paths covering `inEdgesAt G Set.univ v` that
uses every `r`-outgoing edge traversed by `Ps` and at most `n` additional `r`-outgoing edges. -/
theorem exists_cover_inEdgesAt_at_most_n_more_le {V : Type u} {E : Type v}
    (G : DirectedMultigraph V E) {r v : V} (hr : G.IsRooted r) (hv : v ≠ r)
    (hcov : IsCoverable G r v (inEdgesAt G Set.univ v)) :
    ∀ n : ℕ, ∀ {Ps : Set (ArrowWalk G.ArrowHom r v)},
      (∀ p ∈ Ps, p.IsPath) →
      Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)) →
      (inEdgesAt G Set.univ v \ (⋃ p ∈ Ps, edgeSet p)).Finite →
      (inEdgesAt G Set.univ v \ (⋃ p ∈ Ps, edgeSet p)).ncard ≤ n →
      ∃ Qs : Set (ArrowWalk G.ArrowHom r v),
        (∀ q ∈ Qs, q.IsPath) ∧
        Qs.Pairwise (fun q₁ q₂ ↦ Disjoint (edgeSet q₁) (edgeSet q₂)) ∧
        inEdgesAt G Set.univ v ⊆ (⋃ q ∈ Qs, edgeSet q) ∧
        {e : E | G.src e = r ∧ e ∈ (⋃ p ∈ Ps, edgeSet p)} ⊆
          {e : E | G.src e = r ∧ e ∈ (⋃ q ∈ Qs, edgeSet q)} ∧
        ({e : E | G.src e = r ∧ e ∈ (⋃ q ∈ Qs, edgeSet q)} \
          {e : E | G.src e = r ∧ e ∈ (⋃ p ∈ Ps, edgeSet p)}).Finite ∧
        ({e : E | G.src e = r ∧ e ∈ (⋃ q ∈ Qs, edgeSet q)} \
          {e : E | G.src e = r ∧ e ∈ (⋃ p ∈ Ps, edgeSet p)}).ncard ≤ n := by
  intro n
  induction n with
  | zero =>
    intro Ps hP hdisj hfin hn
    have hcov_Ps : inEdgesAt G Set.univ v ⊆ ⋃ p ∈ Ps, edgeSet p :=
      Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero hfin).mp (Nat.eq_zero_of_le_zero hn))
    refine ⟨Ps, hP, hdisj, hcov_Ps, Set.Subset.rfl, by simp [Set.finite_empty], by simp⟩
  | succ n ih =>
    intro Ps hP hdisj hfin hn
    rcases augmenting_path_dichotomy_or G hr hv hP hdisj with ⟨hI, -⟩ | ⟨-, hII⟩
    · obtain ⟨Ps', hP', hdisj', hfinPQ, hfinQP, hcard, hcov_r, hcov_v⟩ := optionI_iff.mp hI
      have huniq_src : ∀ {Rs : Set (ArrowWalk G.ArrowHom r v)},
          (∀ p ∈ Rs, p.IsPath) → ∀ p ∈ Rs, ∃! e : E, e ∈ edgeSet p ∧ G.src e = r :=
        fun hRs p hp ↦ isPath_exists_unique_src_eq_start (hRs p hp) hv.symm
      have huniq_tgt : ∀ {Rs : Set (ArrowWalk G.ArrowHom r v)},
          (∀ p ∈ Rs, p.IsPath) → ∀ p ∈ Rs, ∃! e : E, e ∈ edgeSet p ∧ G.tgt e = v :=
        fun hRs p hp ↦ isPath_exists_unique_tgt_eq_end (hRs p hp) hv.symm
      obtain ⟨hr_sub, hr_fin, hr_card⟩ := ncard_prop_edgeSet_sdiff_eq_one hdisj hdisj'
        hfinPQ hfinQP hcard (fun e ↦ G.src e = r) (huniq_src hP) (huniq_src hP') hcov_r
      obtain ⟨_, hv_fin, hv_card⟩ := ncard_prop_edgeSet_sdiff_eq_one hdisj hdisj'
        hfinPQ hfinQP hcard (fun e ↦ G.tgt e = v) (huniq_tgt hP) (huniq_tgt hP') hcov_v
      let In_Ps : Set E := {e | G.tgt e = v ∧ e ∈ ⋃ p ∈ Ps, edgeSet p}
      let In_Ps' : Set E := {e | G.tgt e = v ∧ e ∈ ⋃ p ∈ Ps', edgeSet p}
      have hMiss_eq : inEdgesAt G Set.univ v \ (⋃ p ∈ Ps, edgeSet p) =
          (inEdgesAt G Set.univ v \ (⋃ p ∈ Ps', edgeSet p)) ∪ (In_Ps' \ In_Ps) := by
        ext e
        simp only [mem_inEdgesAt, Set.mem_univ, true_and, Set.mem_sdiff, Set.mem_union, In_Ps',
          In_Ps, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨htv, heP⟩
          by_cases heP' : e ∈ ⋃ p ∈ Ps', edgeSet p
          · exact Or.inr ⟨⟨htv, heP'⟩, fun ⟨_, h⟩ ↦ heP h⟩
          · exact Or.inl ⟨htv, heP'⟩
        · rintro (⟨htv, heP'⟩ | ⟨⟨htv, heP'⟩, heP⟩)
          · exact ⟨htv, fun h ↦ heP' (hcov_v e htv h)⟩
          · exact ⟨htv, fun h ↦ heP ⟨htv, h⟩⟩
      have hMiss_disj : Disjoint (inEdgesAt G Set.univ v \ (⋃ p ∈ Ps', edgeSet p))
          (In_Ps' \ In_Ps) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1.2
      have hfin' : (inEdgesAt G Set.univ v \ (⋃ p ∈ Ps', edgeSet p)).Finite :=
        hfin.subset fun e ⟨htv, heP'⟩ ↦ ⟨htv, fun h ↦ heP' (hcov_v e (mem_inEdgesAt.mp htv).2 h)⟩
      have hsum_miss := Set.ncard_union_eq hMiss_disj hfin' hv_fin
      rw [← hMiss_eq, hv_card] at hsum_miss
      obtain ⟨Qs, hQ, hQdisj, hQcov, hQr_sub, hQr_fin, hQr_card⟩ :=
        ih hP' hdisj' hfin' (by omega)
      let Out_Ps : Set E := {e | G.src e = r ∧ e ∈ ⋃ p ∈ Ps, edgeSet p}
      let Out_Ps' : Set E := {e | G.src e = r ∧ e ∈ ⋃ p ∈ Ps', edgeSet p}
      let Out_Qs : Set E := {e | G.src e = r ∧ e ∈ ⋃ q ∈ Qs, edgeSet q}
      have hsdiff_sub : Out_Qs \ Out_Ps ⊆ (Out_Qs \ Out_Ps') ∪ (Out_Ps' \ Out_Ps) := by
        intro e ⟨heQ, heP⟩
        by_cases heP' : e ∈ Out_Ps'
        · exact Or.inr ⟨heP', heP⟩
        · exact Or.inl ⟨heQ, heP'⟩
      have hfin_union := hQr_fin.union hr_fin
      have hcard_le : (Out_Qs \ Out_Ps).ncard ≤ n + 1 := calc
        (Out_Qs \ Out_Ps).ncard
            ≤ ((Out_Qs \ Out_Ps') ∪ (Out_Ps' \ Out_Ps)).ncard :=
              Set.ncard_le_ncard hsdiff_sub hfin_union
        _ ≤ (Out_Qs \ Out_Ps').ncard + (Out_Ps' \ Out_Ps).ncard := Set.ncard_union_le _ _
        _ ≤ n + 1 := Nat.add_le_add hQr_card hr_card.le
      exact ⟨Qs, hQ, hQdisj, hQcov, hr_sub.trans hQr_sub, hfin_union.subset hsdiff_sub, hcard_le⟩
    · obtain ⟨Qs, hQ, hQdisj, hQcov, hQr_eq⟩ :=
        exists_cover_inEdgesAt_of_optionII G hv hcov hP hdisj hII
      exact ⟨Qs, hQ, hQdisj, hQcov, hQr_eq.ge,
        by rw [hQr_eq, Set.sdiff_self]; exact Set.finite_empty,
        by rw [hQr_eq, Set.sdiff_self, Set.ncard_empty]; exact Nat.zero_le _⟩

/-- In an `r`-rooted directed multigraph `G` with `v ≠ r` and `inEdgesAt G Set.univ v` coverable
from `r`, if `Ps` is a pairwise edge-disjoint system of simple `r`–`v` paths covering all but a
finite set of `n` edges of `inEdgesAt G Set.univ v`, then there exists a pairwise edge-disjoint
system `Qs` of simple `r`–`v` paths covering `inEdgesAt G Set.univ v` that uses every `r`-outgoing
edge traversed by `Ps` and at most `n` additional `r`-outgoing edges. -/
theorem exists_cover_inEdgesAt_at_most_n_more {V : Type u} {E : Type v}
    (G : DirectedMultigraph V E) {r v : V} (hr : G.IsRooted r) (hv : v ≠ r)
    (hcov : IsCoverable G r v (inEdgesAt G Set.univ v))
    {Ps : Set (ArrowWalk G.ArrowHom r v)}
    (hP : ∀ p ∈ Ps, p.IsPath)
    (hdisj : Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)))
    (hfin : (inEdgesAt G Set.univ v \ (⋃ p ∈ Ps, edgeSet p)).Finite) {n : ℕ}
    (hn : (inEdgesAt G Set.univ v \ (⋃ p ∈ Ps, edgeSet p)).ncard = n) :
    ∃ Qs : Set (ArrowWalk G.ArrowHom r v),
      (∀ q ∈ Qs, q.IsPath) ∧
      Qs.Pairwise (fun q₁ q₂ ↦ Disjoint (edgeSet q₁) (edgeSet q₂)) ∧
      inEdgesAt G Set.univ v ⊆ (⋃ q ∈ Qs, edgeSet q) ∧
      {e : E | G.src e = r ∧ e ∈ (⋃ p ∈ Ps, edgeSet p)} ⊆
        {e : E | G.src e = r ∧ e ∈ (⋃ q ∈ Qs, edgeSet q)} ∧
      ({e : E | G.src e = r ∧ e ∈ (⋃ q ∈ Qs, edgeSet q)} \
        {e : E | G.src e = r ∧ e ∈ (⋃ p ∈ Ps, edgeSet p)}).Finite ∧
      ({e : E | G.src e = r ∧ e ∈ (⋃ q ∈ Qs, edgeSet q)} \
        {e : E | G.src e = r ∧ e ∈ (⋃ p ∈ Ps, edgeSet p)}).ncard ≤ n :=
  exists_cover_inEdgesAt_at_most_n_more_le G hr hv hcov n hP hdisj hfin hn.le

end BoundedCoverExtension

end Papers.arxiv_2602_01184
