module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Yang, Hong Bian, Xueliang Li, Zhixia
   Yang, Haizheng Yu, "The local antimagic (total) chromatic numbers of firecracker graphs and
   edge-corona product graphs", arXiv:2602.01562 (v1), https://arxiv.org/abs/2602.01562.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.EdgeCorona

/-!
# Edge-Corona Products with Empty Graphs: Stars and Double Stars

This module formalizes Subsection 3.1.1 and Appendix A of `arXiv:2602.01562v1` on canonical
`SimpleGraph`, `starGraph`, `doubleStar`, `edgeCorona`, and `localAntimagicChromaticNumber`
carriers:

- **Order, size, and star baseline**: vertex and edge counts of $S_k \diamond \overline{K_r}$ and
  $S_{k_1, k_2} \diamond \overline{K_r}$, plus $\chi_{\mathrm{la}}(S_k) = k + 1$ for $2 \le k$.
- **Exact value for $S_k \diamond \overline{K_r}$**:
  $\chi_{\mathrm{la}}(S_k \diamond \overline{K_r}) = 3$ for $1 \le k, 1 \le r$, and $(k, r) =
  (3, 6)$ with weights $\{363, 141, 43\}$.
- **Sharp bounds for $S_{k_1, k_2} \diamond \overline{K_r}$**:
  $3 \le \chi_{\mathrm{la}}(S_{k_1, k_2} \diamond \overline{K_r}) \le 4$ for
  $1 \le k_1, 1 \le k_2, 1 \le r$, and $(k_1, k_2, r) = (4, 5, 4)$ with weights
  $\{890, 1172, 232, 101\}$.
- **Boundary counterexamples**: collision witnesses for unadjusted $(k, r) = (1, 2)$ (weight $7$)
  and unswapped $(k_1, k_2, r) = (1, 3, 1)$ (weight $16$) and $(2, 8, 1)$ (weight $45$).

## Main declarations (in `namespace Papers.arxiv_2602_01562`)

- `natCard_vertex_starGraph_edgeCorona_bot`, `ncard_edgeSet_starGraph_edgeCorona_bot`,
  `natCard_vertex_doubleStar_edgeCorona_bot`, `ncard_edgeSet_doubleStar_edgeCorona_bot`.
- `localAntimagicChromaticNumber_starGraph_eq`: $\chi_{\mathrm{la}}(S_k) = k + 1$ for $2 \le k$.
- `paperStarEdgeCoronaBotLabeling`, `localAntimagicChromaticNumber_starGraph_edgeCorona_bot`,
  `localAntimagicChromaticNumber_starGraph_three_edgeCorona_bot_six`.
- `paperDoubleStarEdgeCoronaBotLabeling`,
  `localAntimagicChromaticNumber_doubleStar_edgeCorona_bot_bounds`,
  `localAntimagicChromaticNumber_doubleStar_four_five_edgeCorona_bot_four`.
- `not_isLocalAntimagicLabeling_paperStarEdgeCoronaBot_one_two`,
  `not_isLocalAntimagicLabeling_paperDoubleStarEdgeCoronaBot_one_three_one`,
  `not_isLocalAntimagicLabeling_paperDoubleStarEdgeCoronaBot_two_eight_one`.

## Source correspondence

Corresponds to `Antimagic.tex` (`arXiv:2602.01562v1`):
lines 832--864 (order/size and $\chi_{\mathrm{la}}(S_k) = k + 1$), lines 866--931,
lines 933--956 ($S_3 \diamond \overline{K_6}$), lines 958--1021 ($S_{k_1, k_2} \diamond
\overline{K_r}$), and lines 1023--1043 + Appendix A lines 1375--1439.

## Formalization Notes

1. Star baseline (lines 843--852): $\chi_{\mathrm{la}}(S_k) = k + 1$ requires $2 \le k$, since
   $\chi_{\mathrm{la}}(S_1) = \infty$.
2. Star edge-corona (`\label{th1}`, lines 894 and 903--908): the true odd-$r$ center sum of
   $\boldsymbol{\mathcal{M}}_1$ is $((2r^2 + r + 1)k^2 + (r + 1)k)/2$, and at $(k, r) = (1, 2)$
   $\boldsymbol{\mathcal{M}}_{2'}$ gives $\omega(c) = 7 = \omega(u_1^1)$ on adjacent vertices;
   swapping the second cross-edge pair yields weights $\{6, 7, 10\}$.
3. Double-star upper bound (lines 838 and 990--1006): under $k_1 \le k_2$ at $r = 1$,
   $\boldsymbol{\mathcal{M}}_1$ collides at $(1, 3, 1)$ (weight $16$) and $(2, 8, 1)$ (weight
   $45$); orienting $k_2 \le k_1$ via `doubleStarCommIso` when $r = 1$ resolves all collisions.
-/

public section

namespace Papers.arxiv_2602_01562

open SimpleGraph

/-! ### 1. Oriented Base-Edge Bridge for `G.edgeCorona (⊥ : SimpleGraph (Fin r))` -/

private structure OrientedEdges {V : Type*} (G : SimpleGraph V) (m : ℕ) where
  src : Fin m → V
  dst : Fin m → V
  adj : ∀ i : Fin m, G.Adj (src i) (dst i)
  bijective_mkEdge :
    Function.Bijective (fun i : Fin m ↦ (⟨s(src i, dst i), G.mem_edgeSet.mpr (adj i)⟩ : G.edgeSet))

section OrientedBridge

variable {V : Type*} {G : SimpleGraph V} {m : ℕ}

private def OrientedEdges.mkEdge (E : OrientedEdges G m) (i : Fin m) : G.edgeSet :=
  ⟨s(E.src i, E.dst i), G.mem_edgeSet.mpr (E.adj i)⟩

private lemma OrientedEdges.src_ne_dst (E : OrientedEdges G m) (i : Fin m) :
    E.src i ≠ E.dst i := G.ne_of_adj (E.adj i)

private lemma OrientedEdges.ncard_edgeSet (E : OrientedEdges G m) :
    G.edgeSet.ncard = m := by
  have : Finite G.edgeSet := Finite.of_surjective E.mkEdge E.bijective_mkEdge.2
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective E.mkEdge E.bijective_mkEdge),
    Nat.card_eq_fintype_card, Fintype.card_fin]

private def OrientedEdges.baseEdge (E : OrientedEdges G m) (r : ℕ) (i : Fin m) :
    (G.edgeCorona (⊥ : SimpleGraph (Fin r))).edgeSet :=
  ⟨s(.inl (E.src i), .inl (E.dst i)), (G.edgeCorona _).mem_edgeSet.mpr (E.adj i)⟩

private def OrientedEdges.topEdge (E : OrientedEdges G m) {r : ℕ} (p : Fin r) (i : Fin m) :
    (G.edgeCorona (⊥ : SimpleGraph (Fin r))).edgeSet :=
  ⟨s(.inl (E.src i), .inr (E.mkEdge i, p)),
    (G.edgeCorona _).mem_edgeSet.mpr (Sym2.mem_mk_left (E.src i) (E.dst i))⟩

private def OrientedEdges.botEdge (E : OrientedEdges G m) {r : ℕ} (p : Fin r) (i : Fin m) :
    (G.edgeCorona (⊥ : SimpleGraph (Fin r))).edgeSet :=
  ⟨s(.inl (E.dst i), .inr (E.mkEdge i, p)),
    (G.edgeCorona _).mem_edgeSet.mpr (Sym2.mem_mk_right (E.src i) (E.dst i))⟩

private def OrientedEdges.coronaEdgeMap (E : OrientedEdges G m) (r : ℕ) :
    Fin m ⊕ (Fin r × Fin m) ⊕ (Fin r × Fin m) → (G.edgeCorona (⊥ : SimpleGraph (Fin r))).edgeSet
  | .inl i => E.baseEdge r i
  | .inr (.inl (p, i)) => E.topEdge p i
  | .inr (.inr (p, i)) => E.botEdge p i

private lemma OrientedEdges.bijective_coronaEdgeMap (E : OrientedEdges G m) (r : ℕ) :
    Function.Bijective (E.coronaEdgeMap r) := by
  refine ⟨?_, ?_⟩
  · rintro (i₁ | ⟨p₁, i₁⟩ | ⟨p₁, i₁⟩) (i₂ | ⟨p₂, i₂⟩ | ⟨p₂, i₂⟩) h <;>
      try (have hv := Sym2.eq_iff.mp (congrArg Subtype.val h); exfalso; simp at hv; done)
    · have hv : Sym2.map Sum.inl (E.mkEdge i₁).1 = Sym2.map Sum.inl (E.mkEdge i₂).1 :=
        congrArg Subtype.val h
      exact congrArg Sum.inl
        (E.bijective_mkEdge.1 (Subtype.ext (Sym2.map.injective Sum.inl_injective hv)))
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, _⟩
      · obtain ⟨he, rfl⟩ := Prod.mk.inj (Sum.inr.inj h2); obtain rfl := E.bijective_mkEdge.1 he; rfl
      · exact absurd h1 Sum.inl_ne_inr
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, h2⟩ | ⟨h1, _⟩
      · obtain ⟨he, _⟩ := Prod.mk.inj (Sum.inr.inj h2)
        exact absurd (Sum.inl.inj h1) (E.bijective_mkEdge.1 he ▸ E.src_ne_dst i₁)
      · exact absurd h1 Sum.inl_ne_inr
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, h2⟩ | ⟨h1, _⟩
      · obtain ⟨he, _⟩ := Prod.mk.inj (Sum.inr.inj h2)
        exact absurd (Sum.inl.inj h1).symm (E.bijective_mkEdge.1 he ▸ E.src_ne_dst i₁)
      · exact absurd h1 Sum.inl_ne_inr
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, _⟩
      · obtain ⟨he, rfl⟩ := Prod.mk.inj (Sum.inr.inj h2); obtain rfl := E.bijective_mkEdge.1 he; rfl
      · exact absurd h1 Sum.inl_ne_inr
  · rintro ⟨q, hq⟩
    induction q using Sym2.ind with | _ x y =>
      rcases x with u | ⟨e, p⟩ <;> rcases y with v | ⟨e', p'⟩
      · obtain ⟨i, hi⟩ := E.bijective_mkEdge.2 ⟨s(u, v), hq⟩
        change E.mkEdge i = ⟨s(u, v), hq⟩ at hi
        exact ⟨.inl i, Subtype.ext (by
          change Sym2.map Sum.inl (E.mkEdge i).1 = Sym2.map Sum.inl s(u, v); rw [hi])⟩
      · obtain ⟨i, hi⟩ := E.bijective_mkEdge.2 e'
        change E.mkEdge i = e' at hi; subst hi
        rcases Sym2.mem_iff.mp (hq : u ∈ s(E.src i, E.dst i)) with rfl | rfl
        · exact ⟨.inr (.inl (p', i)), rfl⟩
        · exact ⟨.inr (.inr (p', i)), rfl⟩
      · obtain ⟨i, hi⟩ := E.bijective_mkEdge.2 e
        change E.mkEdge i = e at hi; subst hi
        rcases Sym2.mem_iff.mp (hq : v ∈ s(E.src i, E.dst i)) with rfl | rfl
        · exact ⟨.inr (.inl (p, i)), Subtype.ext Sym2.eq_swap⟩
        · exact ⟨.inr (.inr (p, i)), Subtype.ext Sym2.eq_swap⟩
      · exact absurd hq.2 id

private noncomputable def OrientedEdges.coronaEdgeEquiv (E : OrientedEdges G m) (r : ℕ) :
    Fin m ⊕ (Fin r × Fin m) ⊕ (Fin r × Fin m) ≃
      (G.edgeCorona (⊥ : SimpleGraph (Fin r))).edgeSet :=
  Equiv.ofBijective (E.coronaEdgeMap r) (E.bijective_coronaEdgeMap r)

private noncomputable def OrientedEdges.mkLabeling (E : OrientedEdges G m) {r : ℕ}
    (baseLbl : Fin m → ℕ) (topLbl botLbl : Fin r → Fin m → ℕ) :
    (G.edgeCorona (⊥ : SimpleGraph (Fin r))).EdgeLabeling ℕ :=
  Sum.elim baseLbl (Sum.elim (Function.uncurry topLbl) (Function.uncurry botLbl)) ∘
    (E.coronaEdgeEquiv r).symm

private lemma OrientedEdges.mkLabeling_base (E : OrientedEdges G m) {r : ℕ}
    (baseLbl : Fin m → ℕ) (topLbl botLbl : Fin r → Fin m → ℕ) (i : Fin m) :
    (E.mkLabeling baseLbl topLbl botLbl :
      (G.edgeCorona (⊥ : SimpleGraph (Fin r))).edgeSet → ℕ) (E.baseEdge r i) = baseLbl i := by
  change (Sum.elim baseLbl _ ((E.coronaEdgeEquiv r).symm (E.coronaEdgeEquiv r (.inl i)))) = _
  rw [Equiv.symm_apply_apply]; rfl

private lemma OrientedEdges.mkLabeling_top (E : OrientedEdges G m) {r : ℕ}
    (baseLbl : Fin m → ℕ) (topLbl botLbl : Fin r → Fin m → ℕ) (p : Fin r) (i : Fin m) :
    (E.mkLabeling baseLbl topLbl botLbl :
      (G.edgeCorona (⊥ : SimpleGraph (Fin r))).edgeSet → ℕ) (E.topEdge p i) = topLbl p i := by
  change (Sum.elim baseLbl _
    ((E.coronaEdgeEquiv r).symm (E.coronaEdgeEquiv r (.inr (.inl (p, i)))))) = _
  rw [Equiv.symm_apply_apply]; rfl

private lemma OrientedEdges.mkLabeling_bot (E : OrientedEdges G m) {r : ℕ}
    (baseLbl : Fin m → ℕ) (topLbl botLbl : Fin r → Fin m → ℕ) (p : Fin r) (i : Fin m) :
    (E.mkLabeling baseLbl topLbl botLbl :
      (G.edgeCorona (⊥ : SimpleGraph (Fin r))).edgeSet → ℕ) (E.botEdge p i) = botLbl p i := by
  change (Sum.elim baseLbl _
    ((E.coronaEdgeEquiv r).symm (E.coronaEdgeEquiv r (.inr (.inr (p, i)))))) = _
  rw [Equiv.symm_apply_apply]; rfl

private lemma OrientedEdges.ncard_corona_edgeSet [Finite V] (E : OrientedEdges G m) (r : ℕ) :
    (G.edgeCorona (⊥ : SimpleGraph (Fin r))).edgeSet.ncard = (2 * r + 1) * m := by
  rw [ncard_edgeSet_edgeCorona, E.ncard_edgeSet, Nat.card_eq_fintype_card, Fintype.card_fin,
    edgeSet_bot, Set.ncard_empty]; ring

private lemma bijOn_Icc_of_mapsTo_of_surj {α : Type*} [Fintype α] {N : ℕ}
    (hcard : Fintype.card α = N) {φ : α → ℕ}
    (hmap : ∀ a, 1 ≤ φ a ∧ φ a ≤ N) (hsurj : ∀ y, 1 ≤ y → y ≤ N → ∃ a, φ a = y) :
    Set.BijOn φ Set.univ (Set.Icc 1 N) := by
  let φ' : α → Finset.Icc 1 N := fun a ↦ ⟨φ a, Finset.mem_Icc.mpr (hmap a)⟩
  have hφ'_surj : Function.Surjective φ' := fun ⟨y, hy⟩ ↦
    let ⟨hy1, hyN⟩ := Finset.mem_Icc.mp hy
    let ⟨a, ha⟩ := hsurj y hy1 hyN
    ⟨a, Subtype.ext ha⟩
  have hcard_eq : Fintype.card α = Fintype.card (Finset.Icc 1 N) := by
    rw [Fintype.card_coe, Nat.card_Icc]; omega
  have hbij := (Fintype.bijective_iff_surjective_and_card φ').mpr ⟨hφ'_surj, hcard_eq⟩
  refine ⟨fun a _ ↦ hmap a, fun a _ b _ hab ↦ hbij.1 (Subtype.ext hab), fun y hy ↦ ?_⟩
  obtain ⟨a, ha⟩ := hsurj y hy.1 hy.2; exact ⟨a, Set.mem_univ a, ha⟩

private lemma OrientedEdges.isBijective_mkLabeling [Finite V] (E : OrientedEdges G m) {r : ℕ}
    {baseLbl : Fin m → ℕ} {topLbl botLbl : Fin r → Fin m → ℕ}
    (hbij : Set.BijOn
      (Sum.elim baseLbl (Sum.elim (Function.uncurry topLbl) (Function.uncurry botLbl)))
      Set.univ (Set.Icc 1 ((2 * r + 1) * m))) :
    (G.edgeCorona (⊥ : SimpleGraph (Fin r))).IsBijectiveEdgeLabeling
      (E.mkLabeling baseLbl topLbl botLbl) := by
  rw [isBijectiveEdgeLabeling_iff, E.ncard_corona_edgeSet r]
  exact hbij.comp (E.coronaEdgeEquiv r).symm.bijective.bijOn_univ

private lemma OrientedEdges.inducedWeight_inr [Finite V] (E : OrientedEdges G m) {r : ℕ}
    (baseLbl : Fin m → ℕ) (topLbl botLbl : Fin r → Fin m → ℕ) (e : G.edgeSet) (p : Fin r) :
    ∃ i : Fin m, E.mkEdge i = e ∧
      (G.edgeCorona (⊥ : SimpleGraph (Fin r))).inducedWeight
        (E.mkLabeling baseLbl topLbl botLbl) (.inr (e, p)) = topLbl p i + botLbl p i := by
  obtain ⟨i, hi⟩ := E.bijective_mkEdge.2 e
  change E.mkEdge i = e at hi; subst hi
  refine ⟨i, rfl, ?_⟩
  rw [edgeCorona_inducedWeight_bot_inr (E.mkLabeling baseLbl topLbl botLbl)
    (he := (rfl : (E.mkEdge i).1 = s(E.src i, E.dst i))) p]
  exact congrArg₂ (· + ·) (E.mkLabeling_top baseLbl topLbl botLbl p i)
    (E.mkLabeling_bot baseLbl topLbl botLbl p i)

private lemma OrientedEdges.inducedWeight_inl [Finite V] [DecidableEq V]
    (E : OrientedEdges G m) {r : ℕ}
    (baseLbl : Fin m → ℕ) (topLbl botLbl : Fin r → Fin m → ℕ) (u : V) :
    (G.edgeCorona (⊥ : SimpleGraph (Fin r))).inducedWeight
        (E.mkLabeling baseLbl topLbl botLbl) (.inl u) =
      (∑ i : Fin m, if u = E.src i then baseLbl i + ∑ p : Fin r, topLbl p i else 0) +
      (∑ i : Fin m, if u = E.dst i then baseLbl i + ∑ p : Fin r, botLbl p i else 0) := by
  classical
  let CG := G.edgeCorona (⊥ : SimpleGraph (Fin r))
  let _ : Fintype CG.edgeSet := Fintype.ofFinite _
  let f₀ : CG.edgeSet → ℕ := E.mkLabeling baseLbl topLbl botLbl
  have hsum1 : CG.inducedWeight (E.mkLabeling baseLbl topLbl botLbl) (.inl u) =
      ∑ s : CG.edgeSet, if (.inl u : V ⊕ (G.edgeSet × Fin r)) ∈ s.1 then f₀ s else 0 := by
    rw [inducedWeight_def]
    change ∑ s ∈ _, f₀ s = _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1; ext s; simp [CG.edge_mem_incidenceSet_iff]
  rw [hsum1, ← Equiv.sum_comp (E.coronaEdgeEquiv r), Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hbase : (∑ i : Fin m,
      if (.inl u : V ⊕ (G.edgeSet × Fin r)) ∈ (E.coronaEdgeEquiv r (.inl i)).1
      then f₀ (E.coronaEdgeEquiv r (.inl i)) else 0) =
      (∑ i : Fin m, if u = E.src i then baseLbl i else 0) +
      (∑ i : Fin m, if u = E.dst i then baseLbl i else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hf : f₀ (E.coronaEdgeEquiv r (.inl i)) = baseLbl i :=
      E.mkLabeling_base baseLbl topLbl botLbl i
    have hmem : (.inl u : V ⊕ (G.edgeSet × Fin r)) ∈ (E.coronaEdgeEquiv r (.inl i)).1 ↔
        u = E.src i ∨ u = E.dst i := by
      change (.inl u : V ⊕ (G.edgeSet × Fin r)) ∈ s(.inl (E.src i), .inl (E.dst i)) ↔ _
      simp [Sym2.mem_iff]
    simp only [hf, hmem]
    rcases eq_or_ne u (E.src i) with rfl | hs
    · simp [E.src_ne_dst i]
    · rcases eq_or_ne u (E.dst i) with rfl | hd
      · simp [(E.src_ne_dst i).symm]
      · simp [hs, hd]
  have hcross : ∀ (endp : Fin m → V) (lbl : Fin r → Fin m → ℕ)
      (emb : Fin r × Fin m → CG.edgeSet),
      (∀ p i, f₀ (emb (p, i)) = lbl p i) →
      (∀ p i, ((.inl u : V ⊕ (G.edgeSet × Fin r)) ∈ (emb (p, i)).1) ↔ u = endp i) →
      (∑ x : Fin r × Fin m,
        if (.inl u : V ⊕ (G.edgeSet × Fin r)) ∈ (emb x).1 then f₀ (emb x) else 0) =
        ∑ i : Fin m, if u = endp i then ∑ p : Fin r, lbl p i else 0 :=
    fun endp lbl emb hfl hml ↦ by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpt : ∀ p : Fin r,
          (if (.inl u : V ⊕ (G.edgeSet × Fin r)) ∈ (emb (p, i)).1 then f₀ (emb (p, i)) else 0) =
          if u = endp i then lbl p i else 0 := fun p ↦ by simp only [hfl p i, hml p i]
      simp_rw [hpt]; by_cases hs : u = endp i <;> simp [hs]
  have htop := hcross E.src topLbl (fun x ↦ E.coronaEdgeEquiv r (.inr (.inl x)))
    (E.mkLabeling_top baseLbl topLbl botLbl) (fun p i ↦ by
      change (.inl u : V ⊕ (G.edgeSet × Fin r)) ∈ s(.inl (E.src i), .inr (E.mkEdge i, p)) ↔ _
      simp [Sym2.mem_iff])
  have hbot := hcross E.dst botLbl (fun x ↦ E.coronaEdgeEquiv r (.inr (.inr x)))
    (E.mkLabeling_bot baseLbl topLbl botLbl) (fun p i ↦ by
      change (.inl u : V ⊕ (G.edgeSet × Fin r)) ∈ s(.inl (E.dst i), .inr (E.mkEdge i, p)) ↔ _
      simp [Sym2.mem_iff])
  rw [hbase, htop, hbot]
  have hcomb : ∀ (endp : Fin m → V) (lbl : Fin r → Fin m → ℕ),
      (∑ i : Fin m, if u = endp i then baseLbl i else 0) +
        (∑ i : Fin m, if u = endp i then ∑ p : Fin r, lbl p i else 0) =
      ∑ i : Fin m, if u = endp i then baseLbl i + ∑ p : Fin r, lbl p i else 0 :=
    fun endp lbl ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hs : u = endp i <;> simp [hs]
  have hc1 := hcomb E.src topLbl; have hc2 := hcomb E.dst botLbl; omega

private lemma OrientedEdges.isLocalAntimagic_mkLabeling [Finite V]
    (E : OrientedEdges G m) {r wu : ℕ}
    {baseLbl : Fin m → ℕ} {topLbl botLbl : Fin r → Fin m → ℕ}
    (hbij : (G.edgeCorona (⊥ : SimpleGraph (Fin r))).IsBijectiveEdgeLabeling
      (E.mkLabeling baseLbl topLbl botLbl))
    (hwu : ∀ (e : G.edgeSet) (p : Fin r),
      (G.edgeCorona (⊥ : SimpleGraph (Fin r))).inducedWeight
        (E.mkLabeling baseLbl topLbl botLbl) (.inr (e, p)) = wu)
    (hadj_base : ∀ ⦃u v : V⦄, G.Adj u v →
      (G.edgeCorona (⊥ : SimpleGraph (Fin r))).inducedWeight
        (E.mkLabeling baseLbl topLbl botLbl) (.inl u) ≠
      (G.edgeCorona (⊥ : SimpleGraph (Fin r))).inducedWeight
        (E.mkLabeling baseLbl topLbl botLbl) (.inl v))
    (hne_wu : ∀ u : V,
      (G.edgeCorona (⊥ : SimpleGraph (Fin r))).inducedWeight
        (E.mkLabeling baseLbl topLbl botLbl) (.inl u) ≠ wu) :
    (G.edgeCorona (⊥ : SimpleGraph (Fin r))).IsLocalAntimagicLabeling
      (E.mkLabeling baseLbl topLbl botLbl) := by
  refine ⟨hbij, ?_⟩
  rintro (u | ⟨e₁, p₁⟩) (v | ⟨e₂, p₂⟩) hadj
  · exact hadj_base hadj
  · rw [hwu e₂ p₂]; exact hne_wu u
  · rw [hwu e₁ p₁]; exact (hne_wu v).symm
  · exact absurd hadj.2 id

end OrientedBridge

/-! ### 2. Subtraction-Free Parametric Block-Matrix Labelings for `(m, r)` -/

private def revZero {n : ℕ} (x : Fin n) : ℕ := n - 1 - x.val

private lemma revZero_lt {n : ℕ} (x : Fin n) : revZero x < n := by
  unfold revZero; have := x.isLt; omega

private lemma add_revZero {n : ℕ} (x : Fin n) : x.val + revZero x + 1 = n := by
  unfold revZero; have := x.isLt; omega

private lemma revZero_rev {n : ℕ} (x : Fin n) : revZero x.rev = x.val := by
  unfold revZero; have := x.isLt; simp [Fin.val_rev]; omega

private def baseSeq {m : ℕ} (i : Fin m) : ℕ := i.val + 1

private def rawVec (m : ℕ) {r : ℕ} (p : Fin r) (i : Fin m) : ℕ :=
  if (p.val + 1) % 2 = 1 then (2 * p.val + 1) * m + (i.val + 1)
  else (2 * p.val + 1) * m + (revZero i + 1)

private def revVec (m : ℕ) {r : ℕ} (p : Fin r) (i : Fin m) : ℕ :=
  if (p.val + 1) % 2 = 1 then (2 * p.val + 1) * m + (revZero i + 1)
  else (2 * p.val + 1) * m + (i.val + 1)

private def diagVal (m Q : ℕ) {k : ℕ} (i : Fin k) : ℕ :=
  if Q % 2 = 1 then 2 * Q * m + (revZero i + 1) else 2 * Q * m + (i.val + 1)

private def oddTopLbl (m r : ℕ) (p : Fin r) (i : Fin m) : ℕ := rawVec m p i
private def oddBotLbl (m r : ℕ) (p : Fin r) (i : Fin m) : ℕ := diagVal m (revZero p + 1) i

private def evenTopLbl (m r : ℕ) (p : Fin r) (i : Fin m) : ℕ :=
  if p.val + 1 = r / 2 + 1 then r * m + 2 * (i.val + 1)
  else if (r / 2) % 2 = 0 ∧ p.val + 1 = r / 2 + 2 then rawVec m p i
  else revVec m p i

private def evenBotLbl (m r : ℕ) (p : Fin r) (i : Fin m) : ℕ :=
  if p.val + 1 = r / 2 + 1 then r * m + 2 * revZero i + 1
  else if (r / 2) % 2 = 0 ∧ p.val + 1 = r / 2 + 2 then 2 * (revZero p + 1) * m + (i.val + 1)
  else diagVal m (revZero p + 1) i

private def paperTopLbl (m r : ℕ) (p : Fin r) (i : Fin m) : ℕ :=
  if r % 2 = 1 then oddTopLbl m r p i else evenTopLbl m r p i

private def paperBotLbl (m r : ℕ) (p : Fin r) (i : Fin m) : ℕ :=
  if r % 2 = 1 then oddBotLbl m r p i else evenBotLbl m r p i

private lemma oddTop_add_oddBot {m r : ℕ} (hr : r % 2 = 1) (p : Fin r) (i : Fin m) :
    oddTopLbl m r p i + oddBotLbl m r p i = (2 * r + 2) * m + 1 := by
  have hp := add_revZero p; have hi := add_revZero i
  dsimp [oddTopLbl, oddBotLbl, rawVec, diagVal]
  split_ifs <;> first | omega | nlinarith

private lemma evenTop_add_evenBot {m r : ℕ} (hr : r % 2 = 0) (p : Fin r) (i : Fin m) :
    evenTopLbl m r p i + evenBotLbl m r p i = (2 * r + 2) * m + 1 := by
  have hp := add_revZero p; have hi := add_revZero i
  dsimp [evenTopLbl, evenBotLbl, revVec, rawVec, diagVal]
  split_ifs <;> first | tauto | omega | nlinarith

private lemma paperTop_add_paperBot {m r : ℕ} (p : Fin r) (i : Fin m) :
    paperTopLbl m r p i + paperBotLbl m r p i = (2 * r + 2) * m + 1 := by
  dsimp [paperTopLbl, paperBotLbl]
  by_cases hr1 : r % 2 = 1
  · simp only [hr1, ↓reduceIte]; exact oddTop_add_oddBot hr1 p i
  · simp only [hr1, ↓reduceIte]; exact evenTop_add_evenBot (by omega) p i

private lemma rawVec_bounds {m r : ℕ} (p : Fin r) (i : Fin m) :
    1 ≤ rawVec m p i ∧ rawVec m p i ≤ (2 * r + 1) * m := by
  have hp := p.isLt; have hi := i.isLt; have hir := revZero_lt i
  dsimp [rawVec]; split_ifs <;> refine ⟨by nlinarith, by nlinarith⟩

private lemma revVec_bounds {m r : ℕ} (p : Fin r) (i : Fin m) :
    1 ≤ revVec m p i ∧ revVec m p i ≤ (2 * r + 1) * m := by
  have hp := p.isLt; have hi := i.isLt; have hir := revZero_lt i
  dsimp [revVec]; split_ifs <;> refine ⟨by nlinarith, by nlinarith⟩

private lemma diagVal_bounds {m r Q : ℕ} (hQr : Q ≤ r) (i : Fin m) :
    1 ≤ diagVal m Q i ∧ diagVal m Q i ≤ (2 * r + 1) * m := by
  have hi := i.isLt; have hir := revZero_lt i
  dsimp [diagVal]; split_ifs <;> refine ⟨by nlinarith, by nlinarith⟩

private lemma bijOn_oddFamily {m r : ℕ} (hm : 1 ≤ m) :
    Set.BijOn
      (Sum.elim (baseSeq (m := m))
        (Sum.elim (Function.uncurry (oddTopLbl m r)) (Function.uncurry (oddBotLbl m r))))
      Set.univ (Set.Icc 1 ((2 * r + 1) * m)) := by
  refine bijOn_Icc_of_mapsTo_of_surj ?_ ?_ ?_
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  · rintro (i | ⟨p, i⟩ | ⟨p, i⟩)
    · have hi := i.isLt; dsimp [baseSeq]; refine ⟨by omega, by nlinarith⟩
    · exact rawVec_bounds p i
    · dsimp [oddBotLbl]; have hpr := revZero_lt p; exact diagVal_bounds (by omega) i
  · intro y hy1 hyN
    obtain ⟨q, rem, hrem, hdiv, hq_lt⟩ :
        ∃ q rem : ℕ, rem < m ∧ m * q + rem + 1 = y ∧ q < 2 * r + 1 :=
      ⟨(y - 1) / m, (y - 1) % m, Nat.mod_lt _ (by omega),
        by have := Nat.div_add_mod (y - 1) m; omega,
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)⟩
    let i_fwd : Fin m := ⟨rem, hrem⟩
    by_cases hq0 : q = 0
    · exact ⟨.inl i_fwd, by subst hq0; dsimp [baseSeq, i_fwd]; omega⟩
    · by_cases hq_odd : q % 2 = 1
      · obtain ⟨pv, hpv_lt, hpv_eq⟩ : ∃ pv : ℕ, pv < r ∧ 2 * pv + 1 = q :=
          ⟨(q - 1) / 2, by omega, by omega⟩
        let p : Fin r := ⟨pv, hpv_lt⟩
        by_cases hp2 : (pv + 1) % 2 = 1
        · refine ⟨.inr (.inl (p, i_fwd)), ?_⟩
          dsimp [oddTopLbl, rawVec, p, i_fwd]; simp only [hp2, ↓reduceIte]; nlinarith
        · refine ⟨.inr (.inl (p, i_fwd.rev)), ?_⟩
          dsimp [oddTopLbl, rawVec, p]; rw [revZero_rev]; simp only [hp2, ↓reduceIte]
          dsimp [i_fwd]; nlinarith
      · obtain ⟨qv, hqv_lt, hqv_eq⟩ : ∃ qv : ℕ, qv < r ∧ 2 * (qv + 1) = q :=
          ⟨q / 2 - 1, by omega, by omega⟩
        let q_fin : Fin r := ⟨qv, hqv_lt⟩
        by_cases hq2 : (qv + 1) % 2 = 1
        · refine ⟨.inr (.inr (q_fin.rev, i_fwd.rev)), ?_⟩
          dsimp [oddBotLbl, diagVal]; rw [revZero_rev, revZero_rev]; dsimp [q_fin, i_fwd]
          simp only [hq2, ↓reduceIte]; nlinarith
        · refine ⟨.inr (.inr (q_fin.rev, i_fwd)), ?_⟩
          dsimp [oddBotLbl, diagVal]; rw [revZero_rev]; dsimp [q_fin, i_fwd]
          simp only [hq2, ↓reduceIte]; nlinarith

private lemma bijOn_evenFamily {m r : ℕ} (hm : 1 ≤ m) (hr : r % 2 = 0) (hr2 : 2 ≤ r) :
    Set.BijOn
      (Sum.elim (baseSeq (m := m))
        (Sum.elim (Function.uncurry (evenTopLbl m r)) (Function.uncurry (evenBotLbl m r))))
      Set.univ (Set.Icc 1 ((2 * r + 1) * m)) := by
  refine bijOn_Icc_of_mapsTo_of_surj ?_ ?_ ?_
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  · rintro (i | ⟨p, i⟩ | ⟨p, i⟩)
    · have hi := i.isLt; dsimp [baseSeq]; refine ⟨by omega, by nlinarith⟩
    · dsimp [evenTopLbl]; split_ifs
      · have hi := i.isLt; refine ⟨by nlinarith, by nlinarith⟩
      · exact rawVec_bounds p i
      · exact revVec_bounds p i
    · have hpr := revZero_lt p; dsimp [evenBotLbl]; split_ifs
      · have hir := revZero_lt i; refine ⟨by nlinarith, by nlinarith⟩
      · have hi := i.isLt; refine ⟨by nlinarith, by nlinarith⟩
      · exact diagVal_bounds (by omega) i
  · intro y hy1 hyN
    by_cases hmid_y : r * m + 1 ≤ y ∧ y ≤ (r + 2) * m
    · have hy2 : y ≤ r * m + 2 * m := by linarith
      obtain ⟨t, ht1, ht2, hy_eq⟩ : ∃ t : ℕ, 1 ≤ t ∧ t ≤ 2 * m ∧ r * m + t = y :=
        ⟨y - r * m, by omega, by omega, by omega⟩
      let p_mid : Fin r := ⟨r / 2, by omega⟩
      have hp_mid : p_mid.val + 1 = r / 2 + 1 := rfl
      by_cases ht_even : t % 2 = 0
      · obtain ⟨iv, hiv_lt, hiv_eq⟩ : ∃ iv : ℕ, iv < m ∧ 2 * (iv + 1) = t :=
          ⟨t / 2 - 1, by omega, by omega⟩
        refine ⟨.inr (.inl (p_mid, ⟨iv, hiv_lt⟩)), ?_⟩
        dsimp [evenTopLbl]; simp only [hp_mid, ↓reduceIte]; omega
      · obtain ⟨rv, hrv_lt, hrv_eq⟩ : ∃ rv : ℕ, rv < m ∧ 2 * rv + 1 = t :=
          ⟨t / 2, by omega, by omega⟩
        let i_r : Fin m := ⟨rv, hrv_lt⟩
        refine ⟨.inr (.inr (p_mid, i_r.rev)), ?_⟩
        dsimp [evenBotLbl]; rw [revZero_rev]; simp only [hp_mid, ↓reduceIte]; dsimp [i_r]; omega
    · obtain ⟨q, rem, hrem, hdiv, hq_lt⟩ :
          ∃ q rem : ℕ, rem < m ∧ m * q + rem + 1 = y ∧ q < 2 * r + 1 :=
        ⟨(y - 1) / m, (y - 1) % m, Nat.mod_lt _ (by omega),
          by have := Nat.div_add_mod (y - 1) m; omega,
          (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)⟩
      have hq_ne_mid : q ≠ r ∧ q ≠ r + 1 :=
        ⟨fun hqr ↦ hmid_y (by subst hqr; exact ⟨by nlinarith, by nlinarith⟩),
         fun hqr ↦ hmid_y (by subst hqr; exact ⟨by nlinarith, by nlinarith⟩)⟩
      let i_fwd : Fin m := ⟨rem, hrem⟩
      by_cases hq0 : q = 0
      · exact ⟨.inl i_fwd, by subst hq0; dsimp [baseSeq, i_fwd]; omega⟩
      · by_cases hq_odd : q % 2 = 1
        · obtain ⟨pv, hpv_lt, hpv_eq⟩ : ∃ pv : ℕ, pv < r ∧ 2 * pv + 1 = q :=
            ⟨(q - 1) / 2, by omega, by omega⟩
          let p : Fin r := ⟨pv, hpv_lt⟩
          have hp_ne : pv + 1 ≠ r / 2 + 1 := by omega
          by_cases hnext : (r / 2) % 2 = 0 ∧ pv + 1 = r / 2 + 2
          · refine ⟨.inr (.inl (p, i_fwd.rev)), ?_⟩
            dsimp [evenTopLbl, rawVec, p]; rw [revZero_rev]; dsimp [i_fwd]
            split_ifs <;> first | tauto | omega | nlinarith
          · by_cases hp2 : (pv + 1) % 2 = 1
            · refine ⟨.inr (.inl (p, i_fwd.rev)), ?_⟩
              dsimp [evenTopLbl, revVec, p]; rw [revZero_rev]; dsimp [i_fwd]
              split_ifs <;> first | tauto | omega | nlinarith
            · refine ⟨.inr (.inl (p, i_fwd)), ?_⟩
              dsimp [evenTopLbl, revVec, p, i_fwd]
              split_ifs <;> first | tauto | omega | nlinarith
        · obtain ⟨qv, hqv_lt, hqv_eq⟩ : ∃ qv : ℕ, qv < r ∧ 2 * (qv + 1) = q :=
            ⟨q / 2 - 1, by omega, by omega⟩
          let q_fin : Fin r := ⟨qv, hqv_lt⟩
          let p : Fin r := q_fin.rev
          have hp_val : p.val + 1 = r - qv := by
            have := add_revZero p; rw [revZero_rev] at this; dsimp [q_fin] at this; omega
          have hp_ne : p.val + 1 ≠ r / 2 + 1 := by omega
          have hrz_p : revZero p = qv := revZero_rev q_fin
          by_cases hnext : (r / 2) % 2 = 0 ∧ p.val + 1 = r / 2 + 2
          · refine ⟨.inr (.inr (p, i_fwd)), ?_⟩
            dsimp [evenBotLbl, i_fwd]; rw [hrz_p]
            split_ifs <;> first | tauto | omega | nlinarith
          · by_cases hq2 : (qv + 1) % 2 = 1
            · refine ⟨.inr (.inr (p, i_fwd.rev)), ?_⟩
              dsimp [evenBotLbl, diagVal]; rw [hrz_p, revZero_rev]; dsimp [i_fwd]
              split_ifs <;> first | tauto | omega | nlinarith
            · refine ⟨.inr (.inr (p, i_fwd)), ?_⟩
              dsimp [evenBotLbl, diagVal, i_fwd]; rw [hrz_p]
              split_ifs <;> first | tauto | omega | nlinarith

private lemma bijOn_paperFamily {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    Set.BijOn
      (Sum.elim (baseSeq (m := m))
        (Sum.elim (Function.uncurry (paperTopLbl m r)) (Function.uncurry (paperBotLbl m r))))
      Set.univ (Set.Icc 1 ((2 * r + 1) * m)) := by
  by_cases hr1 : r % 2 = 1
  · have htop : paperTopLbl m r = oddTopLbl m r := funext₂ fun _ _ ↦ by simp [paperTopLbl, hr1]
    have hbot : paperBotLbl m r = oddBotLbl m r := funext₂ fun _ _ ↦ by simp [paperBotLbl, hr1]
    rw [htop, hbot]; exact bijOn_oddFamily hm
  · have htop : paperTopLbl m r = evenTopLbl m r := funext₂ fun _ _ ↦ by simp [paperTopLbl, hr1]
    have hbot : paperBotLbl m r = evenBotLbl m r := funext₂ fun _ _ ↦ by simp [paperBotLbl, hr1]
    rw [htop, hbot]; exact bijOn_evenFamily hm (by omega) (by omega)

/-! ### 3. Column Sums of `paperBotLbl` and `paperTopLbl` -/

private lemma sum_diagVal_odd_aux {m : ℕ} (i : Fin m) :
    ∀ t : ℕ, (i.val + 1) + ∑ q : Fin (2 * t + 1), diagVal m (q.val + 1) i =
      (4 * t ^ 2 + 7 * t + 3) * m + (t + 1)
  | 0 => by have := add_revZero i; rw [Fin.sum_univ_one]; dsimp [diagVal]; nlinarith
  | t + 1 => by
    have hi := add_revZero i; have ih := sum_diagVal_odd_aux i t
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by omega,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ← add_assoc]; rw [ih]
    dsimp [diagVal]; split_ifs <;> first | omega | nlinarith

private lemma sum_diagVal_even_aux {m : ℕ} (i : Fin m) :
    ∀ h : ℕ, ∑ q : Fin (2 * h), diagVal m (q.val + 1) i = (4 * h ^ 2 + 3 * h) * m + h
  | 0 => by simp
  | h + 1 => by
    have hi := add_revZero i; have ih := sum_diagVal_even_aux i h
    rw [show 2 * (h + 1) = 2 * h + 1 + 1 by omega, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
    dsimp [diagVal]; split_ifs <;> first | omega | nlinarith

private lemma baseSeq_add_sum_oddBotLbl {m t : ℕ} (i : Fin m) :
    baseSeq i + ∑ p : Fin (2 * t + 1), oddBotLbl m (2 * t + 1) p i =
      (4 * t ^ 2 + 7 * t + 3) * m + (t + 1) := by
  have hrev : (∑ p : Fin (2 * t + 1), oddBotLbl m (2 * t + 1) p i) =
      ∑ q : Fin (2 * t + 1), diagVal m (q.val + 1) i := by
    rw [← Equiv.sum_comp Fin.revPerm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp [oddBotLbl]; rw [show Fin.revPerm q = q.rev from rfl, revZero_rev]
  rw [hrev]; exact sum_diagVal_odd_aux i t

private lemma baseSeq_add_sum_evenBotLbl {m h : ℕ} (hh : 1 ≤ h) (i : Fin m) :
    baseSeq i + ∑ p : Fin (2 * h), evenBotLbl m (2 * h) p i =
      (4 * h ^ 2 + 3 * h + 1) * m + h := by
  classical
  have hi := add_revZero i; have hbase_sum := sum_diagVal_even_aux i h
  let g : Fin (2 * h) → ℕ := fun q ↦ evenBotLbl m (2 * h) (Fin.revPerm q) i
  rw [← Equiv.sum_comp Fin.revPerm fun p ↦ evenBotLbl m (2 * h) p i]
  change baseSeq i + ∑ q : Fin (2 * h), g q = _
  have hP : ∀ q : Fin (2 * h), (Fin.revPerm q).val + 1 = 2 * h - q.val := fun q ↦ by
    have := q.isLt; simp [Fin.val_rev]; omega
  by_cases hh_odd : h % 2 = 1
  · let q₀ : Fin (2 * h) := ⟨h - 1, by omega⟩
    have hsplit1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ q₀)
    have hsplit2 := Finset.add_sum_erase Finset.univ
      (fun q : Fin (2 * h) ↦ diagVal m (q.val + 1) i) (Finset.mem_univ q₀)
    have herase : ∑ q ∈ Finset.univ.erase q₀, g q =
        ∑ q ∈ Finset.univ.erase q₀, diagVal m (q.val + 1) i := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hne : q.val ≠ h - 1 := fun hv ↦ (Finset.mem_erase.mp hq).1 (Fin.ext hv)
      have := q.isLt; have hPq := hP q; have hrz : revZero (Fin.revPerm q) = q.val := revZero_rev q
      dsimp [g, evenBotLbl]; rw [hrz]; split_ifs <;> first | rfl | omega
    have hq0_g : g q₀ = 2 * h * m + 2 * revZero i + 1 := by
      have hPq := hP q₀; have : q₀.val = h - 1 := rfl; dsimp [g, evenBotLbl]; split_ifs <;> omega
    have hq0_d : diagVal m (q₀.val + 1) i = 2 * h * m + (revZero i + 1) := by
      dsimp [diagVal, q₀]; rw [show h - 1 + 1 = h by omega]; simp only [hh_odd, ↓reduceIte]
    dsimp [baseSeq]; rw [← hsplit1, herase]; nlinarith [hsplit2, hbase_sum, hq0_g, hq0_d]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, h = k + 2 := ⟨h - 2, by omega⟩
    let q₁ : Fin (2 * (k + 2)) := ⟨k + 1, by omega⟩
    let q₂ : Fin (2 * (k + 2)) := ⟨k, by omega⟩
    have hq12 : q₂ ≠ q₁ := fun heq ↦ by have := Fin.mk.inj heq; omega
    have hs1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ q₁)
    have hs1' := Finset.add_sum_erase (Finset.univ.erase q₁) g
      (Finset.mem_erase.mpr ⟨hq12, Finset.mem_univ q₂⟩)
    have hd1 := Finset.add_sum_erase Finset.univ
      (fun q : Fin (2 * (k + 2)) ↦ diagVal m (q.val + 1) i) (Finset.mem_univ q₁)
    have hd1' := Finset.add_sum_erase (Finset.univ.erase q₁)
      (fun q : Fin (2 * (k + 2)) ↦ diagVal m (q.val + 1) i)
      (Finset.mem_erase.mpr ⟨hq12, Finset.mem_univ q₂⟩)
    have herase : ∑ q ∈ (Finset.univ.erase q₁).erase q₂, g q =
        ∑ q ∈ (Finset.univ.erase q₁).erase q₂, diagVal m (q.val + 1) i := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hne2 : q.val ≠ k := fun hv ↦ (Finset.mem_erase.mp hq).1 (Fin.ext hv)
      have hne1 : q.val ≠ k + 1 :=
        fun hv ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1 (Fin.ext hv)
      have := q.isLt; have hPq := hP q; have hrz : revZero (Fin.revPerm q) = q.val := revZero_rev q
      dsimp [g, evenBotLbl]; rw [hrz]; split_ifs <;> first | rfl | omega
    have hq1_g : g q₁ = 2 * (k + 2) * m + 2 * revZero i + 1 := by
      have hPq := hP q₁; have : q₁.val = k + 1 := rfl; dsimp [g, evenBotLbl]; split_ifs <;> omega
    have hq2_g : g q₂ = 2 * (k + 1) * m + (i.val + 1) := by
      have hPq := hP q₂; have hv2 : q₂.val = k := rfl
      have hrz : revZero (Fin.revPerm q₂) = k := revZero_rev q₂
      dsimp [g, evenBotLbl]; rw [hrz]; split_ifs <;> omega
    have hq1_d : diagVal m (q₁.val + 1) i = 2 * (k + 2) * m + (i.val + 1) := by
      dsimp [diagVal, q₁]; split_ifs <;> first | omega | ring
    have hq2_d : diagVal m (q₂.val + 1) i = 2 * (k + 1) * m + (revZero i + 1) := by
      dsimp [diagVal, q₂]; split_ifs <;> omega
    dsimp [baseSeq]; rw [← hs1, ← hs1', herase]
    nlinarith [hd1, hd1', hbase_sum, hq1_g, hq2_g, hq1_d, hq2_d]

private lemma baseSeq_add_sum_oddTopLbl {m t : ℕ} (i : Fin m) :
    baseSeq i + ∑ p : Fin (2 * t + 1), oddTopLbl m (2 * t + 1) p i =
      2 * (i.val + 1) + ((4 * t ^ 2 + 5 * t + 1) * m + t) := by
  have hsum_pair : (∑ p : Fin (2 * t + 1), oddTopLbl m (2 * t + 1) p i) +
      (∑ p : Fin (2 * t + 1), oddBotLbl m (2 * t + 1) p i) =
      (2 * t + 1) * ((2 * (2 * t + 1) + 2) * m + 1) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [oddTop_add_oddBot (r := 2 * t + 1) (by omega) _ i]; simp
  have hbot := baseSeq_add_sum_oddBotLbl (t := t) i; dsimp [baseSeq] at hbot ⊢; nlinarith

private lemma baseSeq_add_sum_evenTopLbl {m h0 : ℕ} (i : Fin m) :
    baseSeq i + ∑ p : Fin (2 * (h0 + 1)), evenTopLbl m (2 * (h0 + 1)) p i =
      2 * (i.val + 1) + ((4 * h0 ^ 2 + 9 * h0 + 4) * m + (h0 + 1)) := by
  have hsum_pair : (∑ p : Fin (2 * (h0 + 1)), evenTopLbl m (2 * (h0 + 1)) p i) +
      (∑ p : Fin (2 * (h0 + 1)), evenBotLbl m (2 * (h0 + 1)) p i) =
      (2 * (h0 + 1)) * ((2 * (2 * (h0 + 1)) + 2) * m + 1) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [evenTop_add_evenBot (r := 2 * (h0 + 1)) (by omega) _ i]; simp
  have hbot := baseSeq_add_sum_evenBotLbl (h := h0 + 1) (by omega) i
  dsimp [baseSeq] at hbot ⊢; nlinarith

private lemma sum_two_mul_add_const : ∀ (n C : ℕ),
    ∑ i : Fin n, (2 * (i.val + 1) + C) = n * (n + 1) + n * C
  | 0, _ => by simp
  | n + 1, C => by
    rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]
    rw [sum_two_mul_add_const n C]; ring

private lemma sum_shifted_two_mul_add_const (s : ℕ) : ∀ (n C : ℕ),
    ∑ j : Fin n, (2 * (s + j.val + 1) + C) = n * (2 * s + n + 1) + n * C
  | 0, _ => by simp
  | n + 1, C => by
    rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]
    rw [sum_shifted_two_mul_add_const s n C]; ring

private lemma localAntimagicChromaticNumber_le_of_subset_three {W : Type*}
    {H : SimpleGraph W} [Finite H.edgeSet] {f : H.EdgeLabeling ℕ}
    (hf : H.IsLocalAntimagicLabeling f) {a b c : ℕ}
    (hsub : ∀ x : W, H.inducedWeight f x = a ∨ H.inducedWeight f x = b ∨
      H.inducedWeight f x = c) :
    H.localAntimagicChromaticNumber ≤ 3 := by
  have hset : H.weightSet f ⊆ ({a, b, c} : Set ℕ) := by rintro w ⟨x, rfl⟩; simpa using hsub x
  have hnc : (H.weightSet f).ncard ≤ 3 :=
    (Set.ncard_le_ncard hset (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans
      (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by simp))))
  exact (localAntimagicChromaticNumber_le_of_isLocalAntimagicLabeling hf).trans
    (by exact_mod_cast hnc)

private lemma localAntimagicChromaticNumber_le_of_subset_four {W : Type*}
    {H : SimpleGraph W} [Finite H.edgeSet] {f : H.EdgeLabeling ℕ}
    (hf : H.IsLocalAntimagicLabeling f) {a b c d : ℕ}
    (hsub : ∀ x : W, H.inducedWeight f x = a ∨ H.inducedWeight f x = b ∨
      H.inducedWeight f x = c ∨ H.inducedWeight f x = d) :
    H.localAntimagicChromaticNumber ≤ 4 := by
  have hset : H.weightSet f ⊆ ({a, b, c, d} : Set ℕ) := by rintro w ⟨x, rfl⟩; simpa using hsub x
  have hnc : (H.weightSet f).ncard ≤ 4 :=
    (Set.ncard_le_ncard hset (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans
      (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans
        (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by simp))))))
  exact (localAntimagicChromaticNumber_le_of_isLocalAntimagicLabeling hf).trans
    (by exact_mod_cast hnc)

private lemma odd_wu_lt_wv {t m : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) :
    (2 * (2 * t + 1) + 2) * m + 1 < (4 * t ^ 2 + 7 * t + 3) * m + (t + 1) := by
  have hmul := Nat.mul_le_mul_right m
    (by nlinarith : (2 * (2 * t + 1) + 2) + 1 ≤ 4 * t ^ 2 + 7 * t + 3)
  rw [add_mul, one_mul] at hmul; omega

private lemma odd_wv_lt_two_C {t m : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) :
    (4 * t ^ 2 + 7 * t + 3) * m + (t + 1) < 2 * ((4 * t ^ 2 + 5 * t + 1) * m + t) := by
  have hmul := Nat.mul_le_mul_right m
    (by nlinarith : (4 * t ^ 2 + 7 * t + 3) + 1 ≤ 2 * (4 * t ^ 2 + 5 * t + 1))
  rw [add_mul, one_mul, mul_assoc] at hmul; omega

private lemma odd_C_lt_wv {t m : ℕ} :
    (4 * t ^ 2 + 5 * t + 1) * m + t < (4 * t ^ 2 + 7 * t + 3) * m + (t + 1) := by
  have hmul := Nat.mul_le_mul_right m (by nlinarith : 4 * t ^ 2 + 5 * t + 1 ≤ 4 * t ^ 2 + 7 * t + 3)
  omega

private lemma even_wu_lt_wv {h0 m : ℕ} (hm : 1 ≤ m) :
    (2 * (2 * (h0 + 1)) + 2) * m + 1 <
      (4 * (h0 + 1) ^ 2 + 3 * (h0 + 1) + 1) * m + (h0 + 1) := by
  have hmul := Nat.mul_le_mul_right m
    (by nlinarith : (2 * (2 * (h0 + 1)) + 2) + 1 ≤ 4 * (h0 + 1) ^ 2 + 3 * (h0 + 1) + 1)
  rw [add_mul, one_mul] at hmul; omega

private lemma even_wv_lt_two_C {h0 m : ℕ} :
    (4 * (h0 + 1) ^ 2 + 3 * (h0 + 1) + 1) * m + (h0 + 1) <
      2 * ((4 * h0 ^ 2 + 9 * h0 + 4) * m + (h0 + 1)) := by
  have hmul := Nat.mul_le_mul_right m
    (by nlinarith : 4 * (h0 + 1) ^ 2 + 3 * (h0 + 1) + 1 ≤ 2 * (4 * h0 ^ 2 + 9 * h0 + 4))
  rw [mul_assoc] at hmul; omega

private lemma even_C_lt_wv {h0 m : ℕ} (hm : 1 ≤ m) :
    (4 * h0 ^ 2 + 9 * h0 + 4) * m + (h0 + 1) <
      (4 * (h0 + 1) ^ 2 + 3 * (h0 + 1) + 1) * m + (h0 + 1) := by
  have hmul := Nat.mul_le_mul_right m
    (by nlinarith : (4 * h0 ^ 2 + 9 * h0 + 4) + 1 ≤ 4 * (h0 + 1) ^ 2 + 3 * (h0 + 1) + 1)
  rw [add_mul, one_mul] at hmul; omega

/-! ### 4. Star Baseline and $S_k \diamond \overline{K_r}$ (Theorem `\label{th1}` and Example) -/

private def starOrientedEdges (k : ℕ) :
    OrientedEdges (starGraph (none : Option (Fin k))) k where
  src _ := none
  dst i := some i
  adj _ := by simp
  bijective_mkEdge := by
    refine ⟨fun i₁ i₂ h ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Option.some.inj h2
      · exact absurd h1 (Option.some_ne_none _).symm
    · induction q using Sym2.ind with | _ a b =>
      have hab := (starGraph (none : Option (Fin k))).mem_edgeSet.mp hq
      rcases a with _ | i <;> rcases b with _ | j
      · exact absurd hab (by simp)
      · exact ⟨j, rfl⟩
      · exact ⟨i, Subtype.ext Sym2.eq_swap⟩
      · exact absurd hab (by simp)

/-- Vertex cardinality (order) of $S_k \diamond \overline{K_r}$: $kr + k + 1$. -/
theorem natCard_vertex_starGraph_edgeCorona_bot (k r : ℕ) :
    Nat.card (Option (Fin k) ⊕
      ((starGraph (none : Option (Fin k))).edgeSet × Fin r)) = k * r + k + 1 := by
  rw [natCard_vertex_edgeCorona, (starOrientedEdges k).ncard_edgeSet,
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_fin]; ring

/-- Edge cardinality (size) of $S_k \diamond \overline{K_r}$: $(2r + 1)k$. -/
theorem ncard_edgeSet_starGraph_edgeCorona_bot (k r : ℕ) :
    ((starGraph (none : Option (Fin k))).edgeCorona
      (⊥ : SimpleGraph (Fin r))).edgeSet.ncard = (2 * r + 1) * k :=
  (starOrientedEdges k).ncard_corona_edgeSet r

/-- For every star $S_k$ with $2 \le k$, the local antimagic chromatic number equals $k + 1$. -/
theorem localAntimagicChromaticNumber_starGraph_eq {k : ℕ} (hk : 2 ≤ k) :
    (starGraph (none : Option (Fin k))).localAntimagicChromaticNumber = (k + 1 : ℕ) :=
  localAntimagicChromaticNumber_starGraph hk

/-- The block-matrix edge labeling of $S_k \diamond \overline{K_r}$ constructed from the vectors
$\boldsymbol{a}_0, \boldsymbol{a}_j, \boldsymbol{b}_j$ and diagonal matrices
$\boldsymbol{A}_j, \boldsymbol{A}'_j$. -/
noncomputable def paperStarEdgeCoronaBotLabeling (k r : ℕ) :
    ((starGraph (none : Option (Fin k))).edgeCorona
      (⊥ : SimpleGraph (Fin r))).EdgeLabeling ℕ :=
  (starOrientedEdges k).mkLabeling baseSeq (paperTopLbl k r) (paperBotLbl k r)

private lemma inducedWeight_paperStar_inr {k r : ℕ}
    (e : (starGraph (none : Option (Fin k))).edgeSet) (p : Fin r) :
    ((starGraph (none : Option (Fin k))).edgeCorona (⊥ : SimpleGraph (Fin r))).inducedWeight
      (paperStarEdgeCoronaBotLabeling k r) (.inr (e, p)) = (2 * r + 2) * k + 1 := by
  obtain ⟨i, _, hw⟩ := (starOrientedEdges k).inducedWeight_inr baseSeq
    (paperTopLbl k r) (paperBotLbl k r) e p
  exact hw.trans (paperTop_add_paperBot p i)

private lemma inducedWeight_paperStar_center (k r : ℕ) :
    ((starGraph (none : Option (Fin k))).edgeCorona (⊥ : SimpleGraph (Fin r))).inducedWeight
      (paperStarEdgeCoronaBotLabeling k r) (.inl none) =
      ∑ i : Fin k, (baseSeq i + ∑ p : Fin r, paperTopLbl k r p i) := by
  rw [paperStarEdgeCoronaBotLabeling, (starOrientedEdges k).inducedWeight_inl]
  simp [starOrientedEdges]

private lemma inducedWeight_paperStar_leaf (k r : ℕ) (i : Fin k) :
    ((starGraph (none : Option (Fin k))).edgeCorona (⊥ : SimpleGraph (Fin r))).inducedWeight
      (paperStarEdgeCoronaBotLabeling k r) (.inl (some i)) =
      baseSeq i + ∑ p : Fin r, paperBotLbl k r p i := by
  rw [paperStarEdgeCoronaBotLabeling, (starOrientedEdges k).inducedWeight_inl]
  simp [starOrientedEdges]

private lemma isLocalAntimagicLabeling_paperStar_of_ne_one_two {k r : ℕ}
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hne : ¬ (k = 1 ∧ r = 2)) :
    ∃ wc wv wu : ℕ,
      ((starGraph (none : Option (Fin k))).edgeCorona
        (⊥ : SimpleGraph (Fin r))).IsLocalAntimagicLabeling
          (paperStarEdgeCoronaBotLabeling k r) ∧
      (∀ x, ((starGraph (none : Option (Fin k))).edgeCorona
          (⊥ : SimpleGraph (Fin r))).inducedWeight (paperStarEdgeCoronaBotLabeling k r) x = wc ∨
        ((starGraph (none : Option (Fin k))).edgeCorona
          (⊥ : SimpleGraph (Fin r))).inducedWeight (paperStarEdgeCoronaBotLabeling k r) x = wv ∨
        ((starGraph (none : Option (Fin k))).edgeCorona
          (⊥ : SimpleGraph (Fin r))).inducedWeight
            (paperStarEdgeCoronaBotLabeling k r) x = wu) := by
  let SG := (starGraph (none : Option (Fin k))).edgeCorona (⊥ : SimpleGraph (Fin r))
  have hbij : SG.IsBijectiveEdgeLabeling (paperStarEdgeCoronaBotLabeling k r) :=
    (starOrientedEdges k).isBijective_mkLabeling (bijOn_paperFamily hk hr)
  let wu := (2 * r + 2) * k + 1
  suffices ∃ wc wv : ℕ,
      SG.inducedWeight (paperStarEdgeCoronaBotLabeling k r) (.inl none) = wc ∧
      (∀ i : Fin k, SG.inducedWeight (paperStarEdgeCoronaBotLabeling k r) (.inl (some i)) = wv) ∧
      wc ≠ wv ∧ wc ≠ wu ∧ wv ≠ wu by
    obtain ⟨wc, wv, hwc, hwv, hcv, hcu, hvu⟩ := this
    refine ⟨wc, wv, wu,
      (starOrientedEdges k).isLocalAntimagic_mkLabeling hbij inducedWeight_paperStar_inr ?_ ?_, ?_⟩
    · intro u v hadj
      change SG.inducedWeight (paperStarEdgeCoronaBotLabeling k r) (.inl u) ≠
        SG.inducedWeight (paperStarEdgeCoronaBotLabeling k r) (.inl v)
      rcases u with _ | i <;> rcases v with _ | j <;> try (exfalso; simp at hadj; done)
      · rw [hwc, hwv j]; exact hcv
      · rw [hwv i, hwc]; exact hcv.symm
    · intro u
      change SG.inducedWeight (paperStarEdgeCoronaBotLabeling k r) (.inl u) ≠ wu
      rcases u with _ | i
      · rw [hwc]; exact hcu
      · rw [hwv i]; exact hvu
    · rintro ((_ | i) | ⟨e, p⟩)
      · exact Or.inl hwc
      · exact Or.inr (Or.inl (hwv i))
      · exact Or.inr (Or.inr (inducedWeight_paperStar_inr e p))
  by_cases hr_odd : r % 2 = 1
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, r = 2 * t + 1 := ⟨r / 2, by omega⟩
    let C := (4 * t ^ 2 + 5 * t + 1) * k + t
    let wc := k * (k + 1) + k * C
    let wv := (4 * t ^ 2 + 7 * t + 3) * k + (t + 1)
    refine ⟨wc, wv, ?_, ?_, ?_, ?_, ?_⟩
    · rw [inducedWeight_paperStar_center]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (sum_two_mul_add_const k C)
      have : (∑ p : Fin (2 * t + 1), paperTopLbl k (2 * t + 1) p i) =
          ∑ p : Fin (2 * t + 1), oddTopLbl k (2 * t + 1) p i :=
        Finset.sum_congr rfl fun p _ ↦ by simp [paperTopLbl, show (2 * t + 1) % 2 = 1 by omega]
      rw [this]; exact baseSeq_add_sum_oddTopLbl i
    · intro i; rw [inducedWeight_paperStar_leaf]
      have : (∑ p : Fin (2 * t + 1), paperBotLbl k (2 * t + 1) p i) =
          ∑ p : Fin (2 * t + 1), oddBotLbl k (2 * t + 1) p i :=
        Finset.sum_congr rfl fun p _ ↦ by simp [paperBotLbl, show (2 * t + 1) % 2 = 1 by omega]
      rw [this]; exact baseSeq_add_sum_oddBotLbl i
    · rcases Nat.eq_zero_or_pos t with rfl | ht <;>
        rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
      · dsimp [wc, wv, C]; omega
      · dsimp [wc, wv, C]; intro heq; nlinarith
      · dsimp [wc, wv, C]; intro heq; nlinarith
      · have := odd_wv_lt_two_C ht hk; have := Nat.mul_le_mul_right C hk2; dsimp [wc, wv]; omega
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
        · dsimp [wc, wu, C]; omega
        · dsimp [wc, wu, C]; omega
        · dsimp [wc, wu, C]; intro heq; nlinarith
      · rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
        · dsimp [wc, wu, C]; intro heq; nlinarith
        · have := odd_wu_lt_wv ht hk; have := odd_wv_lt_two_C ht hk
          have := Nat.mul_le_mul_right C hk2; dsimp [wc, wu]; omega
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · dsimp [wv, wu]; omega
      · exact (odd_wu_lt_wv ht hk).ne'
  · obtain ⟨h0, rfl⟩ : ∃ h0 : ℕ, r = 2 * (h0 + 1) := ⟨r / 2 - 1, by omega⟩
    have hkh : 2 ≤ k ∨ 1 ≤ h0 := by omega
    let C := (4 * h0 ^ 2 + 9 * h0 + 4) * k + (h0 + 1)
    let wc := k * (k + 1) + k * C
    let wv := (4 * (h0 + 1) ^ 2 + 3 * (h0 + 1) + 1) * k + (h0 + 1)
    refine ⟨wc, wv, ?_, ?_, ?_, ?_, ?_⟩
    · rw [inducedWeight_paperStar_center]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (sum_two_mul_add_const k C)
      have : (∑ p : Fin (2 * (h0 + 1)), paperTopLbl k (2 * (h0 + 1)) p i) =
          ∑ p : Fin (2 * (h0 + 1)), evenTopLbl k (2 * (h0 + 1)) p i :=
        Finset.sum_congr rfl fun p _ ↦ by simp [paperTopLbl]
      rw [this]; exact baseSeq_add_sum_evenTopLbl i
    · intro i; rw [inducedWeight_paperStar_leaf]
      have : (∑ p : Fin (2 * (h0 + 1)), paperBotLbl k (2 * (h0 + 1)) p i) =
          ∑ p : Fin (2 * (h0 + 1)), evenBotLbl k (2 * (h0 + 1)) p i :=
        Finset.sum_congr rfl fun p _ ↦ by simp [paperBotLbl]
      rw [this]; exact baseSeq_add_sum_evenBotLbl (by omega) i
    · rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
      · have hh0 : 1 ≤ h0 := hkh.resolve_left (by omega); dsimp [wc, wv, C]; intro heq; nlinarith
      · have : wv < 2 * C := even_wv_lt_two_C; have := Nat.mul_le_mul_right C hk2; dsimp [wc]; omega
    · rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
      · have hh0 : 1 ≤ h0 := hkh.resolve_left (by omega); dsimp [wc, wu, C]; intro heq; nlinarith
      · have : wu < wv := even_wu_lt_wv hk; have : wv < 2 * C := even_wv_lt_two_C
        have := Nat.mul_le_mul_right C hk2; dsimp [wc]; omega
    · exact (even_wu_lt_wv hk).ne'

private noncomputable def starOneTwoRepairedLabeling :
    ((starGraph (none : Option (Fin 1))).edgeCorona
      (⊥ : SimpleGraph (Fin 2))).EdgeLabeling ℕ :=
  (starOrientedEdges 1).mkLabeling (fun _ ↦ 1)
    (fun p _ ↦ if p.val = 0 then 2 else 3) (fun p _ ↦ if p.val = 0 then 5 else 4)

private lemma localAntimagicChromaticNumber_starOneTwo_le_three :
    ((starGraph (none : Option (Fin 1))).edgeCorona
      (⊥ : SimpleGraph (Fin 2))).localAntimagicChromaticNumber ≤ 3 := by
  let SG := (starGraph (none : Option (Fin 1))).edgeCorona (⊥ : SimpleGraph (Fin 2))
  let top12 : Fin 2 → Fin 1 → ℕ := fun p _ ↦ if p.val = 0 then 2 else 3
  let bot12 : Fin 2 → Fin 1 → ℕ := fun p _ ↦ if p.val = 0 then 5 else 4
  have hbij_map : Set.BijOn
      (Sum.elim (fun _ : Fin 1 ↦ 1) (Sum.elim (Function.uncurry top12) (Function.uncurry bot12)))
      Set.univ (Set.Icc 1 ((2 * 2 + 1) * 1)) := by
    refine bijOn_Icc_of_mapsTo_of_surj (by decide) ?_ ?_
    · rintro (i | ⟨p, i⟩ | ⟨p, i⟩) <;> fin_cases i <;> try fin_cases p
      all_goals decide
    · intro y hy1 hy5
      rcases (by omega : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5) with rfl | rfl | rfl | rfl | rfl
      · exact ⟨.inl 0, rfl⟩
      · exact ⟨.inr (.inl (0, 0)), rfl⟩
      · exact ⟨.inr (.inl (1, 0)), rfl⟩
      · exact ⟨.inr (.inr (1, 0)), rfl⟩
      · exact ⟨.inr (.inr (0, 0)), rfl⟩
  have hbij := (starOrientedEdges 1).isBijective_mkLabeling hbij_map
  have hwc : SG.inducedWeight starOneTwoRepairedLabeling (.inl none) = 6 := by
    rw [starOneTwoRepairedLabeling, (starOrientedEdges 1).inducedWeight_inl]; decide
  have hwv : ∀ i : Fin 1, SG.inducedWeight starOneTwoRepairedLabeling (.inl (some i)) = 10 := by
    intro i; fin_cases i
    rw [starOneTwoRepairedLabeling, (starOrientedEdges 1).inducedWeight_inl]; decide
  have hwu : ∀ e p, SG.inducedWeight starOneTwoRepairedLabeling (.inr (e, p)) = 7 := by
    intro e p
    obtain ⟨i, _, hw⟩ := (starOrientedEdges 1).inducedWeight_inr (fun _ ↦ 1) top12 bot12 e p
    rw [starOneTwoRepairedLabeling, hw]; fin_cases i; fin_cases p <;> decide
  have hla := (starOrientedEdges 1).isLocalAntimagic_mkLabeling hbij hwu
    (fun u v hadj ↦ by
      change SG.inducedWeight starOneTwoRepairedLabeling (.inl u) ≠
        SG.inducedWeight starOneTwoRepairedLabeling (.inl v)
      rcases u with _ | i <;> rcases v with _ | j <;> try (exfalso; simp at hadj; done)
      · rw [hwc, hwv j]; decide
      · rw [hwv i, hwc]; decide)
    (fun u ↦ by
      change SG.inducedWeight starOneTwoRepairedLabeling (.inl u) ≠ 7
      rcases u with _ | i
      · rw [hwc]; decide
      · rw [hwv i]; decide)
  refine localAntimagicChromaticNumber_le_of_subset_three hla (a := 6) (b := 10) (c := 7) ?_
  rintro ((_ | i) | ⟨e, p⟩)
  · exact Or.inl hwc
  · exact Or.inr (Or.inl (hwv i))
  · exact Or.inr (Or.inr (hwu e p))

/-- For every star $S_k$ ($1 \le k$) and empty graph $\overline{K_r}$ ($1 \le r$), the local
antimagic chromatic number of the edge-corona product $S_k \diamond \overline{K_r}$ equals $3$. -/
theorem localAntimagicChromaticNumber_starGraph_edgeCorona_bot {k r : ℕ}
    (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ((starGraph (none : Option (Fin k))).edgeCorona
      (⊥ : SimpleGraph (Fin r))).localAntimagicChromaticNumber = 3 := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hne_edge : (starGraph (none : Option (Fin k))).edgeSet.Nonempty :=
    ⟨s(none, some ⟨0, hk⟩), (starGraph _).mem_edgeSet.mpr (by simp)⟩
  apply le_antisymm
  · by_cases h12 : k = 1 ∧ r = 2
    · rcases h12 with ⟨rfl, rfl⟩; exact localAntimagicChromaticNumber_starOneTwo_le_three
    · obtain ⟨wc, wv, wu, hla, hsub⟩ := isLocalAntimagicLabeling_paperStar_of_ne_one_two hk hr h12
      exact localAntimagicChromaticNumber_le_of_subset_three hla hsub
  · exact three_le_localAntimagicChromaticNumber_edgeCorona (⊥ : SimpleGraph (Fin r)) hne_edge

/-- Explicit $(k, r) = (3, 6)$ star edge-corona instance:
$\chi_{\mathrm{la}}(S_3 \diamond \overline{K_6}) = 3$, with `paperStarEdgeCoronaBotLabeling 3 6`
realizing vertex weights $\omega(c) = 363$, $\omega(v_i) = 141$, and $\omega(u_i^j) = 43$. -/
theorem localAntimagicChromaticNumber_starGraph_three_edgeCorona_bot_six :
    ((starGraph (none : Option (Fin 3))).edgeCorona
      (⊥ : SimpleGraph (Fin 6))).localAntimagicChromaticNumber = 3 ∧
    ((starGraph (none : Option (Fin 3))).edgeCorona (⊥ : SimpleGraph (Fin 6))).inducedWeight
      (paperStarEdgeCoronaBotLabeling 3 6) (.inl none) = 363 ∧
    (∀ i : Fin 3,
      ((starGraph (none : Option (Fin 3))).edgeCorona (⊥ : SimpleGraph (Fin 6))).inducedWeight
        (paperStarEdgeCoronaBotLabeling 3 6) (.inl (some i)) = 141) ∧
    (∀ e p,
      ((starGraph (none : Option (Fin 3))).edgeCorona (⊥ : SimpleGraph (Fin 6))).inducedWeight
        (paperStarEdgeCoronaBotLabeling 3 6) (.inr (e, p)) = 43) := by
  refine ⟨localAntimagicChromaticNumber_starGraph_edgeCorona_bot (by decide) (by decide),
    ?_, ?_, fun e p ↦ inducedWeight_paperStar_inr e p⟩
  · rw [inducedWeight_paperStar_center]; decide
  · intro i; rw [inducedWeight_paperStar_leaf]; fin_cases i <;> decide

/-! ### 5. Double-Star Edge-Corona $S_{k_1, k_2} \diamond \overline{K_r}$ and Appendix A Example -/

private def doubleStarSrc (k₁ k₂ : ℕ) (i : Fin (k₁ + k₂ + 1)) :
    Option (Fin k₁) ⊕ Option (Fin k₂) :=
  if i.val < k₁ + 1 then .inl none else .inr none

private def doubleStarDst (k₁ k₂ : ℕ) (i : Fin (k₁ + k₂ + 1)) :
    Option (Fin k₁) ⊕ Option (Fin k₂) :=
  if h0 : i.val = 0 then .inr none
  else if hi : i.val < k₁ + 1 then .inl (some ⟨i.val - 1, by omega⟩)
  else .inr (some ⟨i.val - (k₁ + 1), by omega⟩)

private def dsVertCode {k₁ k₂ : ℕ} : Option (Fin k₁) ⊕ Option (Fin k₂) → ℕ
  | .inl none | .inr none => 0
  | .inl (some j) => j.val + 1
  | .inr (some j) => k₁ + 1 + j.val

private def doubleStarOrientedEdges (k₁ k₂ : ℕ) :
    OrientedEdges (doubleStar k₁ k₂) (k₁ + k₂ + 1) where
  src := doubleStarSrc k₁ k₂
  dst := doubleStarDst k₁ k₂
  adj i := by
    dsimp [doubleStarSrc, doubleStarDst]; by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases h1 : i.val < k₁ + 1 <;> simp [h0, h1]
  bijective_mkEdge := by
    let codeSum : Sym2 (Option (Fin k₁) ⊕ Option (Fin k₂)) → ℕ :=
      Sym2.lift ⟨fun a b ↦ dsVertCode a + dsVertCode b, fun _ _ ↦ Nat.add_comm _ _⟩
    have hleft : ∀ i : Fin (k₁ + k₂ + 1),
        codeSum s(doubleStarSrc k₁ k₂ i, doubleStarDst k₁ k₂ i) = i.val := fun i ↦ by
      have := i.isLt
      change dsVertCode (doubleStarSrc k₁ k₂ i) + dsVertCode (doubleStarDst k₁ k₂ i) = i.val
      dsimp [doubleStarSrc, doubleStarDst]; by_cases h0 : i.val = 0
      · simp [h0, dsVertCode]
      · by_cases h1 : i.val < k₁ + 1 <;> simp [h0, h1, dsVertCode] <;> omega
    refine ⟨fun i₁ i₂ h ↦ Fin.ext ((hleft i₁).symm.trans
        ((congrArg (fun e : (doubleStar k₁ k₂).edgeSet ↦ codeSum e.1) h).trans (hleft i₂))),
      fun ⟨q, hq⟩ ↦ ?_⟩
    induction q using Sym2.ind with | _ x y =>
      have hxy := (doubleStar k₁ k₂).mem_edgeSet.mp hq
      rcases x with (_ | j₁) | (_ | j₁) <;> rcases y with (_ | j₂) | (_ | j₂) <;>
        try (exfalso; simp at hxy; done)
      · have hlt : j₂.val + 1 < k₁ + 1 := by omega
        exact ⟨⟨j₂.val + 1, by omega⟩, Subtype.ext (by simp [doubleStarSrc, doubleStarDst, hlt])⟩
      · exact ⟨⟨0, by omega⟩, Subtype.ext (by simp [doubleStarSrc, doubleStarDst])⟩
      · have hlt : j₁.val + 1 < k₁ + 1 := by omega
        exact ⟨⟨j₁.val + 1, by omega⟩,
          Subtype.ext (by simp [doubleStarSrc, doubleStarDst, hlt, Sym2.eq_swap])⟩
      · exact ⟨⟨0, by omega⟩, Subtype.ext (by simp [doubleStarSrc, doubleStarDst, Sym2.eq_swap])⟩
      · refine ⟨⟨k₁ + 1 + j₂.val, by omega⟩, Subtype.ext ?_⟩
        have hnlt : ¬ k₁ + 1 + j₂.val < k₁ + 1 := by omega
        have hnz : ¬ k₁ + 1 + j₂.val = 0 := by omega
        change s(doubleStarSrc k₁ k₂ _, doubleStarDst k₁ k₂ _) = _
        dsimp [doubleStarSrc, doubleStarDst]; simp only [hnlt, hnz, ↓reduceIte, ↓reduceDIte]
        congr 2; exact congrArg some (Fin.ext (by dsimp; omega))
      · refine ⟨⟨k₁ + 1 + j₁.val, by omega⟩, Subtype.ext ?_⟩
        have hnlt : ¬ k₁ + 1 + j₁.val < k₁ + 1 := by omega
        have hnz : ¬ k₁ + 1 + j₁.val = 0 := by omega
        change s(doubleStarSrc k₁ k₂ _, doubleStarDst k₁ k₂ _) = _
        dsimp [doubleStarSrc, doubleStarDst]; simp only [hnlt, hnz, ↓reduceIte, ↓reduceDIte]
        rw [Sym2.eq_swap]; congr 2; exact congrArg some (Fin.ext (by dsimp; omega))

/-- Vertex cardinality (order) of $S_{k_1, k_2} \diamond \overline{K_r}$:
$(k_1 + k_2 + 1)(r + 1) + 1$. -/
theorem natCard_vertex_doubleStar_edgeCorona_bot (k₁ k₂ r : ℕ) :
    Nat.card ((Option (Fin k₁) ⊕ Option (Fin k₂)) ⊕
      ((doubleStar k₁ k₂).edgeSet × Fin r)) = (k₁ + k₂ + 1) * (r + 1) + 1 := by
  rw [natCard_vertex_edgeCorona, (doubleStarOrientedEdges k₁ k₂).ncard_edgeSet,
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_option, Fintype.card_option,
    Fintype.card_fin, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_fin]; ring

/-- Edge cardinality (size) of $S_{k_1, k_2} \diamond \overline{K_r}$:
$(2r + 1)(k_1 + k_2 + 1)$. -/
theorem ncard_edgeSet_doubleStar_edgeCorona_bot (k₁ k₂ r : ℕ) :
    ((doubleStar k₁ k₂).edgeCorona (⊥ : SimpleGraph (Fin r))).edgeSet.ncard =
      (2 * r + 1) * (k₁ + k₂ + 1) :=
  (doubleStarOrientedEdges k₁ k₂).ncard_corona_edgeSet r

/-- The block-matrix edge labeling of $S_{k_1, k_2} \diamond \overline{K_r}$ constructed from
$\boldsymbol{b}_0, \boldsymbol{b}_p, \boldsymbol{B}_p$ and their even-$r$ parity modifications. -/
noncomputable def paperDoubleStarEdgeCoronaBotLabeling (k₁ k₂ r : ℕ) :
    ((doubleStar k₁ k₂).edgeCorona (⊥ : SimpleGraph (Fin r))).EdgeLabeling ℕ :=
  (doubleStarOrientedEdges k₁ k₂).mkLabeling baseSeq
    (paperTopLbl (k₁ + k₂ + 1) r) (paperBotLbl (k₁ + k₂ + 1) r)

private lemma sum_fin_lt_prefix {M N : ℕ} (hMN : M ≤ N) (g : Fin N → ℕ) :
    (∑ i : Fin N, if i.val < M then g i else 0) = ∑ j : Fin M, g ⟨j.val, by omega⟩ := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  exact (Finset.sum_bij (fun j _ ↦ (⟨j.val, by omega⟩ : Fin N))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma sum_fin_ge_suffix (k₁ k₂ : ℕ) (g : Fin (k₁ + k₂ + 1) → ℕ) :
    (∑ i : Fin (k₁ + k₂ + 1), if ¬ i.val < k₁ + 1 then g i else 0) =
      ∑ j : Fin k₂, g ⟨k₁ + 1 + j.val, by omega⟩ := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  exact (Finset.sum_bij (fun j _ ↦ (⟨k₁ + 1 + j.val, by omega⟩ : Fin (k₁ + k₂ + 1)))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
    (fun i hi ↦ ⟨⟨i.val - (k₁ + 1), by have := (Finset.mem_filter.mp hi).2; omega⟩,
      Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
    (fun _ _ ↦ rfl)).symm

private lemma inducedWeight_paperDoubleStar_inr {k₁ k₂ r : ℕ}
    (e : (doubleStar k₁ k₂).edgeSet) (p : Fin r) :
    ((doubleStar k₁ k₂).edgeCorona (⊥ : SimpleGraph (Fin r))).inducedWeight
      (paperDoubleStarEdgeCoronaBotLabeling k₁ k₂ r) (.inr (e, p)) =
      (2 * r + 2) * (k₁ + k₂ + 1) + 1 := by
  obtain ⟨i, _, hw⟩ := (doubleStarOrientedEdges k₁ k₂).inducedWeight_inr baseSeq
    (paperTopLbl (k₁ + k₂ + 1) r) (paperBotLbl (k₁ + k₂ + 1) r) e p
  exact hw.trans (paperTop_add_paperBot p i)

private lemma inducedWeight_paperDoubleStar_leftCenter (k₁ k₂ r : ℕ) :
    ((doubleStar k₁ k₂).edgeCorona (⊥ : SimpleGraph (Fin r))).inducedWeight
      (paperDoubleStarEdgeCoronaBotLabeling k₁ k₂ r) (.inl (.inl none)) =
      ∑ j : Fin (k₁ + 1),
        (baseSeq (⟨j.val, by omega⟩ : Fin (k₁ + k₂ + 1)) +
          ∑ p : Fin r, paperTopLbl (k₁ + k₂ + 1) r p ⟨j.val, by omega⟩) := by
  rw [paperDoubleStarEdgeCoronaBotLabeling, (doubleStarOrientedEdges k₁ k₂).inducedWeight_inl]
  have hdst : ∀ i : Fin (k₁ + k₂ + 1),
      ((.inl none : Option (Fin k₁) ⊕ Option (Fin k₂)) = doubleStarDst k₁ k₂ i) ↔ False :=
    fun i ↦ ⟨fun h ↦ by dsimp [doubleStarDst] at h; split_ifs at h; simp at h, False.elim⟩
  have hsrc : ∀ i : Fin (k₁ + k₂ + 1),
      ((.inl none : Option (Fin k₁) ⊕ Option (Fin k₂)) = doubleStarSrc k₁ k₂ i) ↔
        i.val < k₁ + 1 := fun i ↦ by dsimp [doubleStarSrc]; split_ifs with h <;> simp [h]
  simp only [doubleStarOrientedEdges, hdst, ↓reduceIte, Finset.sum_const_zero, add_zero, hsrc]
  exact sum_fin_lt_prefix (by omega) _

private lemma inducedWeight_paperDoubleStar_rightCenter (k₁ k₂ r : ℕ) :
    ((doubleStar k₁ k₂).edgeCorona (⊥ : SimpleGraph (Fin r))).inducedWeight
      (paperDoubleStarEdgeCoronaBotLabeling k₁ k₂ r) (.inl (.inr none)) =
      (baseSeq (⟨0, by omega⟩ : Fin (k₁ + k₂ + 1)) +
        ∑ p : Fin r, paperBotLbl (k₁ + k₂ + 1) r p ⟨0, by omega⟩) +
      ∑ j : Fin k₂,
        (baseSeq (⟨k₁ + 1 + j.val, by omega⟩ : Fin (k₁ + k₂ + 1)) +
          ∑ p : Fin r, paperTopLbl (k₁ + k₂ + 1) r p ⟨k₁ + 1 + j.val, by omega⟩) := by
  rw [paperDoubleStarEdgeCoronaBotLabeling, (doubleStarOrientedEdges k₁ k₂).inducedWeight_inl]
  have hsrc : ∀ i : Fin (k₁ + k₂ + 1),
      ((.inr none : Option (Fin k₁) ⊕ Option (Fin k₂)) = doubleStarSrc k₁ k₂ i) ↔
        ¬ i.val < k₁ + 1 := fun i ↦ by dsimp [doubleStarSrc]; split_ifs with h <;> simp [h]
  have hdst : ∀ i : Fin (k₁ + k₂ + 1),
      ((.inr none : Option (Fin k₁) ⊕ Option (Fin k₂)) = doubleStarDst k₁ k₂ i) ↔
        i = ⟨0, by omega⟩ := fun i ↦ by
    dsimp [doubleStarDst]; by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]; exact ⟨fun _ ↦ Fin.ext h0, fun _ ↦ trivial⟩
    · simp only [h0, ↓reduceDIte]
      split_ifs <;> exact ⟨by simp, fun heq ↦ absurd (congrArg Fin.val heq) h0⟩
  simp only [doubleStarOrientedEdges, hsrc, hdst, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [sum_fin_ge_suffix k₁ k₂, add_comm]

private lemma inducedWeight_paperDoubleStar_leftLeaf (k₁ k₂ r : ℕ) (j : Fin k₁) :
    ((doubleStar k₁ k₂).edgeCorona (⊥ : SimpleGraph (Fin r))).inducedWeight
      (paperDoubleStarEdgeCoronaBotLabeling k₁ k₂ r) (.inl (.inl (some j))) =
      baseSeq (⟨j.val + 1, by omega⟩ : Fin (k₁ + k₂ + 1)) +
        ∑ p : Fin r, paperBotLbl (k₁ + k₂ + 1) r p ⟨j.val + 1, by omega⟩ := by
  rw [paperDoubleStarEdgeCoronaBotLabeling, (doubleStarOrientedEdges k₁ k₂).inducedWeight_inl]
  have hsrc : ∀ i : Fin (k₁ + k₂ + 1),
      ((.inl (some j) : Option (Fin k₁) ⊕ Option (Fin k₂)) = doubleStarSrc k₁ k₂ i) ↔ False :=
    fun i ↦ ⟨fun h ↦ by dsimp [doubleStarSrc] at h; split_ifs at h; simp at h, False.elim⟩
  have hdst : ∀ i : Fin (k₁ + k₂ + 1),
      ((.inl (some j) : Option (Fin k₁) ⊕ Option (Fin k₂)) = doubleStarDst k₁ k₂ i) ↔
        i = ⟨j.val + 1, by omega⟩ := fun i ↦ by
    dsimp [doubleStarDst]; by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]
      exact ⟨by simp, fun heq ↦ by have hv := congrArg Fin.val heq; dsimp at hv; omega⟩
    · simp only [h0, ↓reduceDIte]; by_cases h1 : i.val < k₁ + 1
      · simp only [h1, ↓reduceDIte, Sum.inl.injEq, Option.some.injEq, Fin.ext_iff]; omega
      · simp only [h1, ↓reduceDIte]
        exact ⟨by simp, fun heq ↦ by
          have hv := congrArg Fin.val heq; have := j.isLt; dsimp at hv; omega⟩
  simp [doubleStarOrientedEdges, hsrc, hdst]

private lemma inducedWeight_paperDoubleStar_rightLeaf (k₁ k₂ r : ℕ) (j : Fin k₂) :
    ((doubleStar k₁ k₂).edgeCorona (⊥ : SimpleGraph (Fin r))).inducedWeight
      (paperDoubleStarEdgeCoronaBotLabeling k₁ k₂ r) (.inl (.inr (some j))) =
      baseSeq (⟨k₁ + 1 + j.val, by omega⟩ : Fin (k₁ + k₂ + 1)) +
        ∑ p : Fin r, paperBotLbl (k₁ + k₂ + 1) r p ⟨k₁ + 1 + j.val, by omega⟩ := by
  rw [paperDoubleStarEdgeCoronaBotLabeling, (doubleStarOrientedEdges k₁ k₂).inducedWeight_inl]
  have hsrc : ∀ i : Fin (k₁ + k₂ + 1),
      ((.inr (some j) : Option (Fin k₁) ⊕ Option (Fin k₂)) = doubleStarSrc k₁ k₂ i) ↔ False :=
    fun i ↦ ⟨fun h ↦ by dsimp [doubleStarSrc] at h; split_ifs at h; simp at h, False.elim⟩
  have hdst : ∀ i : Fin (k₁ + k₂ + 1),
      ((.inr (some j) : Option (Fin k₁) ⊕ Option (Fin k₂)) = doubleStarDst k₁ k₂ i) ↔
        i = ⟨k₁ + 1 + j.val, by omega⟩ := fun i ↦ by
    dsimp [doubleStarDst]; by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]
      exact ⟨by simp, fun heq ↦ by have hv := congrArg Fin.val heq; dsimp at hv; omega⟩
    · simp only [h0, ↓reduceDIte]; by_cases h1 : i.val < k₁ + 1
      · simp only [h1, ↓reduceDIte]
        exact ⟨by simp, fun heq ↦ by have hv := congrArg Fin.val heq; dsimp at hv; omega⟩
      · simp only [h1, ↓reduceDIte, Sum.inr.injEq, Option.some.injEq, Fin.ext_iff]; omega
  simp [doubleStarOrientedEdges, hsrc, hdst]

private lemma r_one_centers_ne {k₁ k₂ : ℕ} (hle : k₂ ≤ k₁) :
    let m := k₁ + k₂ + 1
    (k₁ + 1) * (k₁ + 2) + (k₁ + 1) * m ≠
      (3 * m + 1) + (k₂ * (2 * (k₁ + 1) + k₂ + 1) + k₂ * m) := by
  intro m heq
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k₁ = k₂ + d := ⟨k₁ - k₂, by omega⟩
  have hsq : ((2 * (k₂ : ℤ) - (d : ℤ) + 2) ^ 2) - 5 * (d : ℤ) ^ 2 = 2 := by
    have hz : ((k₂ + d + 1 : ℤ) * (k₂ + d + 2) + (k₂ + d + 1) * (k₂ + d + k₂ + 1)) =
        (3 * (k₂ + d + k₂ + 1 : ℤ) + 1) +
          (k₂ * (2 * (k₂ + d + 1) + k₂ + 1) + k₂ * (k₂ + d + k₂ + 1)) := by exact_mod_cast heq
    linarith
  let x : ℤ := 2 * (k₂ : ℤ) - (d : ℤ) + 2
  have hmod : (x * x) % 5 = 2 := by
    have h1 : x * x = 5 * (d : ℤ) ^ 2 + 2 := by dsimp [x]; linarith
    rw [h1, show 5 * (d : ℤ) ^ 2 + 2 = 2 + (d : ℤ) ^ 2 * 5 by ring, Int.add_mul_emod_self_right]
    decide
  let r5 := x % 5
  have hr0 : 0 ≤ r5 := Int.emod_nonneg x (by decide)
  have hr5 : r5 < 5 := Int.emod_lt_of_pos x (by decide)
  have hrmul : (r5 * r5) % 5 = 2 := by dsimp [r5]; rw [← Int.mul_emod, hmod]
  rcases (by omega : r5 = 0 ∨ r5 = 1 ∨ r5 = 2 ∨ r5 = 3 ∨ r5 = 4) with h | h | h | h | h <;>
    (rw [h] at hrmul; revert hrmul; decide)

private lemma localAntimagicChromaticNumber_doubleStar_le_four_aux {k₁ k₂ r : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hr : 1 ≤ r)
    (hord : (r = 1 ∧ k₂ ≤ k₁) ∨ (2 ≤ r ∧ k₁ ≤ k₂)) :
    ((doubleStar k₁ k₂).edgeCorona
      (⊥ : SimpleGraph (Fin r))).localAntimagicChromaticNumber ≤ 4 := by
  let DG := (doubleStar k₁ k₂).edgeCorona (⊥ : SimpleGraph (Fin r))
  let f := paperDoubleStarEdgeCoronaBotLabeling k₁ k₂ r
  let m := k₁ + k₂ + 1
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hbij : DG.IsBijectiveEdgeLabeling f :=
    (doubleStarOrientedEdges k₁ k₂).isBijective_mkLabeling (bijOn_paperFamily (by omega) hr)
  let wu := (2 * r + 2) * m + 1
  suffices ∃ wc1 wc2 wv : ℕ,
      DG.inducedWeight f (.inl (.inl none)) = wc1 ∧
      DG.inducedWeight f (.inl (.inr none)) = wc2 ∧
      (∀ j : Fin k₁, DG.inducedWeight f (.inl (.inl (some j))) = wv) ∧
      (∀ j : Fin k₂, DG.inducedWeight f (.inl (.inr (some j))) = wv) ∧
      wc1 ≠ wc2 ∧ wc1 ≠ wv ∧ wc2 ≠ wv ∧ wc1 ≠ wu ∧ wc2 ≠ wu ∧ wv ≠ wu by
    obtain ⟨wc1, wc2, wv, hc1, hc2, hll, hrl, h12, h1v, h2v, h1u, h2u, hvu⟩ := this
    have hla := (doubleStarOrientedEdges k₁ k₂).isLocalAntimagic_mkLabeling hbij
      inducedWeight_paperDoubleStar_inr
      (fun u v hadj ↦ by
        change DG.inducedWeight f (.inl u) ≠ DG.inducedWeight f (.inl v)
        rcases u with (_ | i₁) | (_ | j₁) <;> rcases v with (_ | i₂) | (_ | j₂) <;>
          try (exfalso; simp at hadj; done)
        · rw [hc1, hll i₂]; exact h1v
        · rw [hc1, hc2]; exact h12
        · rw [hll i₁, hc1]; exact h1v.symm
        · rw [hc2, hc1]; exact h12.symm
        · rw [hc2, hrl j₂]; exact h2v
        · rw [hrl j₁, hc2]; exact h2v.symm)
      (fun u ↦ by
        change DG.inducedWeight f (.inl u) ≠ wu
        rcases u with (_ | i) | (_ | j)
        · rw [hc1]; exact h1u
        · rw [hll i]; exact hvu
        · rw [hc2]; exact h2u
        · rw [hrl j]; exact hvu)
    refine localAntimagicChromaticNumber_le_of_subset_four hla
      (a := wc1) (b := wc2) (c := wv) (d := wu) ?_
    rintro (((_ | i) | (_ | j)) | ⟨e, p⟩)
    · exact Or.inl hc1
    · exact Or.inr (Or.inr (Or.inl (hll i)))
    · exact Or.inr (Or.inl hc2)
    · exact Or.inr (Or.inr (Or.inl (hrl j)))
    · exact Or.inr (Or.inr (Or.inr (inducedWeight_paperDoubleStar_inr e p)))
  by_cases hr_odd : r % 2 = 1
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, r = 2 * t + 1 := ⟨r / 2, by omega⟩
    let C := (4 * t ^ 2 + 5 * t + 1) * m + t
    let wv := (4 * t ^ 2 + 7 * t + 3) * m + (t + 1)
    let wc1 := (k₁ + 1) * (k₁ + 2) + (k₁ + 1) * C
    let wc2 := wv + (k₂ * (2 * (k₁ + 1) + k₂ + 1) + k₂ * C)
    have htop_eq : ∀ i : Fin m,
        baseSeq i + (∑ p : Fin (2 * t + 1), paperTopLbl m (2 * t + 1) p i) =
          2 * (i.val + 1) + C := fun i ↦ by
      have : (∑ p : Fin (2 * t + 1), paperTopLbl m (2 * t + 1) p i) =
          ∑ p : Fin (2 * t + 1), oddTopLbl m (2 * t + 1) p i :=
        Finset.sum_congr rfl fun p _ ↦ by simp [paperTopLbl, show (2 * t + 1) % 2 = 1 by omega]
      rw [this]; exact baseSeq_add_sum_oddTopLbl i
    have hbot_eq : ∀ i : Fin m,
        baseSeq i + (∑ p : Fin (2 * t + 1), paperBotLbl m (2 * t + 1) p i) = wv := fun i ↦ by
      have : (∑ p : Fin (2 * t + 1), paperBotLbl m (2 * t + 1) p i) =
          ∑ p : Fin (2 * t + 1), oddBotLbl m (2 * t + 1) p i :=
        Finset.sum_congr rfl fun p _ ↦ by simp [paperBotLbl, show (2 * t + 1) % 2 = 1 by omega]
      rw [this]; exact baseSeq_add_sum_oddBotLbl i
    refine ⟨wc1, wc2, wv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [inducedWeight_paperDoubleStar_leftCenter]
      exact (Finset.sum_congr rfl fun j _ ↦ htop_eq _).trans (sum_two_mul_add_const (k₁ + 1) C)
    · rw [inducedWeight_paperDoubleStar_rightCenter, hbot_eq]; congr 1
      exact (Finset.sum_congr rfl fun j _ ↦ htop_eq _).trans
        (sum_shifted_two_mul_add_const (k₁ + 1) k₂ C)
    · intro j; rw [inducedWeight_paperDoubleStar_leftLeaf]; exact hbot_eq _
    · intro j; rw [inducedWeight_paperDoubleStar_rightLeaf]; exact hbot_eq _
    · rcases hord with ⟨ht0, hle⟩ | ⟨ht1, hle⟩
      · obtain rfl : t = 0 := by omega
        simpa [wc1, wc2, wv, C, m] using r_one_centers_ne hle
      · obtain ⟨d, hkd⟩ : ∃ d : ℕ, k₂ = k₁ + d := ⟨k₂ - k₁, by omega⟩
        have hC_lt : C < wv := odd_C_lt_wv
        have hc_sp : (k₁ + 1) * C = k₁ * C + C := by ring
        have hdC : k₁ * C ≤ k₂ * C := Nat.mul_le_mul_right C hle
        have hquad : (k₁ + 1) * (k₁ + 2) ≤ k₂ * (2 * (k₁ + 1) + k₂ + 1) := by rw [hkd]; nlinarith
        dsimp only [wc1, wc2]; omega
    · rcases hord with ⟨ht0, hle⟩ | ⟨ht1, _⟩
      · obtain rfl : t = 0 := by omega
        rcases (by omega : k₁ = 1 ∨ 2 ≤ k₁) with rfl | hk1_2
        · obtain rfl : k₂ = 1 := by omega
          dsimp [wc1, wv, C, m]; omega
        · dsimp [wc1, wv, C, m]; intro heq; nlinarith
      · have := odd_wv_lt_two_C (by omega : 1 ≤ t) (by omega : 1 ≤ m)
        have := Nat.mul_le_mul_right C (by omega : 2 ≤ k₁ + 1); dsimp [wc1]; omega
    · have : 1 ≤ k₂ * (2 * (k₁ + 1) + k₂ + 1) := by nlinarith
      dsimp [wc2]; omega
    · rcases hord with ⟨ht0, hle⟩ | ⟨ht1, _⟩
      · obtain rfl : t = 0 := by omega
        rcases (by omega : k₁ = 1 ∨ 2 ≤ k₁) with rfl | hk1_2
        · obtain rfl : k₂ = 1 := by omega
          dsimp [wc1, wu, C, m]; omega
        · dsimp [wc1, wu, C, m]; intro heq; nlinarith
      · have := odd_wu_lt_wv (by omega : 1 ≤ t) (by omega : 1 ≤ m)
        have := odd_wv_lt_two_C (by omega : 1 ≤ t) (by omega : 1 ≤ m)
        have := Nat.mul_le_mul_right C (by omega : 2 ≤ k₁ + 1); dsimp [wc1]; omega
    · rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · have hC0 : C = m := by dsimp [C]; ring
        have hm_le : m ≤ k₂ * m := Nat.le_mul_of_pos_left m hk₂
        have hk2_pos : 1 ≤ k₂ * (2 * (k₁ + 1) + k₂ + 1) := by nlinarith
        dsimp only [wc2]; rw [hC0]; dsimp [wv, wu]; omega
      · have := odd_wu_lt_wv ht_pos (by omega : 1 ≤ m); dsimp [wc2]; omega
    · rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · dsimp [wv, wu]; omega
      · exact (odd_wu_lt_wv ht_pos (by omega : 1 ≤ m)).ne'
  · obtain ⟨h0, rfl⟩ : ∃ h0 : ℕ, r = 2 * (h0 + 1) := ⟨r / 2 - 1, by omega⟩
    have hle : k₁ ≤ k₂ := (hord.resolve_left (by omega)).2
    let C := (4 * h0 ^ 2 + 9 * h0 + 4) * m + (h0 + 1)
    let wv := (4 * (h0 + 1) ^ 2 + 3 * (h0 + 1) + 1) * m + (h0 + 1)
    let wc1 := (k₁ + 1) * (k₁ + 2) + (k₁ + 1) * C
    let wc2 := wv + (k₂ * (2 * (k₁ + 1) + k₂ + 1) + k₂ * C)
    have htop_eq : ∀ i : Fin m,
        baseSeq i + (∑ p : Fin (2 * (h0 + 1)), paperTopLbl m (2 * (h0 + 1)) p i) =
          2 * (i.val + 1) + C := fun i ↦ by
      have : (∑ p : Fin (2 * (h0 + 1)), paperTopLbl m (2 * (h0 + 1)) p i) =
          ∑ p : Fin (2 * (h0 + 1)), evenTopLbl m (2 * (h0 + 1)) p i :=
        Finset.sum_congr rfl fun p _ ↦ by simp [paperTopLbl]
      rw [this]; exact baseSeq_add_sum_evenTopLbl i
    have hbot_eq : ∀ i : Fin m,
        baseSeq i + (∑ p : Fin (2 * (h0 + 1)), paperBotLbl m (2 * (h0 + 1)) p i) = wv := fun i ↦ by
      have : (∑ p : Fin (2 * (h0 + 1)), paperBotLbl m (2 * (h0 + 1)) p i) =
          ∑ p : Fin (2 * (h0 + 1)), evenBotLbl m (2 * (h0 + 1)) p i :=
        Finset.sum_congr rfl fun p _ ↦ by simp [paperBotLbl]
      rw [this]; exact baseSeq_add_sum_evenBotLbl (by omega) i
    have hlt_uv : wu < wv := even_wu_lt_wv (by omega : 1 ≤ m)
    have hlt_v2C : wv < 2 * C := even_wv_lt_two_C
    have h2C : 2 * C ≤ (k₁ + 1) * C := Nat.mul_le_mul_right C (by omega)
    refine ⟨wc1, wc2, wv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlt_uv.ne'⟩
    · rw [inducedWeight_paperDoubleStar_leftCenter]
      exact (Finset.sum_congr rfl fun j _ ↦ htop_eq _).trans (sum_two_mul_add_const (k₁ + 1) C)
    · rw [inducedWeight_paperDoubleStar_rightCenter, hbot_eq]; congr 1
      exact (Finset.sum_congr rfl fun j _ ↦ htop_eq _).trans
        (sum_shifted_two_mul_add_const (k₁ + 1) k₂ C)
    · intro j; rw [inducedWeight_paperDoubleStar_leftLeaf]; exact hbot_eq _
    · intro j; rw [inducedWeight_paperDoubleStar_rightLeaf]; exact hbot_eq _
    · obtain ⟨d, hkd⟩ : ∃ d : ℕ, k₂ = k₁ + d := ⟨k₂ - k₁, by omega⟩
      have hC_lt : C < wv := even_C_lt_wv (by omega : 1 ≤ m)
      have hc_sp : (k₁ + 1) * C = k₁ * C + C := by ring
      have hdC : k₁ * C ≤ k₂ * C := Nat.mul_le_mul_right C hle
      have hquad : (k₁ + 1) * (k₁ + 2) ≤ k₂ * (2 * (k₁ + 1) + k₂ + 1) := by rw [hkd]; nlinarith
      dsimp only [wc1, wc2]; omega
    · dsimp [wc1]; omega
    · have : 1 ≤ k₂ * (2 * (k₁ + 1) + k₂ + 1) := by nlinarith
      dsimp [wc2]; omega
    · dsimp [wc1]; omega
    · dsimp [wc2]; omega

/-- For every double star $S_{k_1, k_2}$ ($1 \le k_1, 1 \le k_2$) and empty graph $\overline{K_r}$
($1 \le r$), the local antimagic chromatic number of $S_{k_1, k_2} \diamond \overline{K_r}$
satisfies $3 \le \chi_{\mathrm{la}}(S_{k_1, k_2} \diamond \overline{K_r}) \le 4$. -/
theorem localAntimagicChromaticNumber_doubleStar_edgeCorona_bot_bounds {k₁ k₂ r : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hr : 1 ≤ r) :
    3 ≤ ((doubleStar k₁ k₂).edgeCorona
          (⊥ : SimpleGraph (Fin r))).localAntimagicChromaticNumber ∧
      ((doubleStar k₁ k₂).edgeCorona
        (⊥ : SimpleGraph (Fin r))).localAntimagicChromaticNumber ≤ 4 := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hne_edge : (doubleStar k₁ k₂).edgeSet.Nonempty :=
    ⟨s(.inl none, .inr none), (doubleStar k₁ k₂).mem_edgeSet.mpr (by simp)⟩
  refine ⟨three_le_localAntimagicChromaticNumber_edgeCorona (⊥ : SimpleGraph (Fin r)) hne_edge, ?_⟩
  have hcomm : ((doubleStar k₁ k₂).edgeCorona
        (⊥ : SimpleGraph (Fin r))).localAntimagicChromaticNumber =
      ((doubleStar k₂ k₁).edgeCorona
        (⊥ : SimpleGraph (Fin r))).localAntimagicChromaticNumber :=
    (Iso.edgeCoronaCongr (doubleStarCommIso k₁ k₂) Iso.refl).localAntimagicChromaticNumber_eq
  by_cases hr1 : r = 1
  · subst hr1; by_cases hle : k₂ ≤ k₁
    · exact localAntimagicChromaticNumber_doubleStar_le_four_aux hk₁ hk₂ le_rfl (Or.inl ⟨rfl, hle⟩)
    · rw [hcomm]
      exact localAntimagicChromaticNumber_doubleStar_le_four_aux hk₂ hk₁ le_rfl
        (Or.inl ⟨rfl, by omega⟩)
  · by_cases hle : k₁ ≤ k₂
    · exact localAntimagicChromaticNumber_doubleStar_le_four_aux hk₁ hk₂ hr (Or.inr ⟨by omega, hle⟩)
    · rw [hcomm]
      exact localAntimagicChromaticNumber_doubleStar_le_four_aux hk₂ hk₁ hr
        (Or.inr ⟨by omega, by omega⟩)

/-- Explicit Appendix A instance $(k_1, k_2, r) = (4, 5, 4)$:
$3 \le \chi_{\mathrm{la}}(S_{4, 5} \diamond \overline{K_4}) \le 4$, with
`paperDoubleStarEdgeCoronaBotLabeling 4 5 4` realizing vertex weights
$\omega(c_1) = 890$, $\omega(c_2) = 1172$, $\omega(v_i) = 232$, and $\omega(u_i^j) = 101$. -/
theorem localAntimagicChromaticNumber_doubleStar_four_five_edgeCorona_bot_four :
    (3 ≤ ((doubleStar 4 5).edgeCorona
          (⊥ : SimpleGraph (Fin 4))).localAntimagicChromaticNumber ∧
      ((doubleStar 4 5).edgeCorona
        (⊥ : SimpleGraph (Fin 4))).localAntimagicChromaticNumber ≤ 4) ∧
    ((doubleStar 4 5).edgeCorona (⊥ : SimpleGraph (Fin 4))).inducedWeight
      (paperDoubleStarEdgeCoronaBotLabeling 4 5 4) (.inl (.inl none)) = 890 ∧
    ((doubleStar 4 5).edgeCorona (⊥ : SimpleGraph (Fin 4))).inducedWeight
      (paperDoubleStarEdgeCoronaBotLabeling 4 5 4) (.inl (.inr none)) = 1172 ∧
    (∀ j : Fin 4, ((doubleStar 4 5).edgeCorona (⊥ : SimpleGraph (Fin 4))).inducedWeight
      (paperDoubleStarEdgeCoronaBotLabeling 4 5 4) (.inl (.inl (some j))) = 232) ∧
    (∀ j : Fin 5, ((doubleStar 4 5).edgeCorona (⊥ : SimpleGraph (Fin 4))).inducedWeight
      (paperDoubleStarEdgeCoronaBotLabeling 4 5 4) (.inl (.inr (some j))) = 232) ∧
    (∀ e p, ((doubleStar 4 5).edgeCorona (⊥ : SimpleGraph (Fin 4))).inducedWeight
      (paperDoubleStarEdgeCoronaBotLabeling 4 5 4) (.inr (e, p)) = 101) := by
  refine ⟨localAntimagicChromaticNumber_doubleStar_edgeCorona_bot_bounds
    (by decide) (by decide) (by decide), ?_, ?_, ?_, ?_,
    fun e p ↦ inducedWeight_paperDoubleStar_inr e p⟩
  · rw [inducedWeight_paperDoubleStar_leftCenter]; decide
  · rw [inducedWeight_paperDoubleStar_rightCenter]; decide
  · intro j; rw [inducedWeight_paperDoubleStar_leftLeaf]; fin_cases j <;> decide
  · intro j; rw [inducedWeight_paperDoubleStar_rightLeaf]; fin_cases j <;> decide

/-! ### 6. Boundary Counterexamples for Unadjusted/Unswapped Matrix Formulas -/

/-- At $(k, r) = (1, 2)$, the unadjusted Case 1 matrix labeling `paperStarEdgeCoronaBotLabeling 1 2`
is a bijective $[1, 5]$ edge labeling of $S_1 \diamond \overline{K_2}$, yet assigns equal induced
weight $7$ to the adjacent vertices $c$ (`.inl none`) and $u_1^1$, so it is not local antimagic. -/
theorem not_isLocalAntimagicLabeling_paperStarEdgeCoronaBot_one_two :
    ((starGraph (none : Option (Fin 1))).edgeCorona
      (⊥ : SimpleGraph (Fin 2))).IsBijectiveEdgeLabeling (paperStarEdgeCoronaBotLabeling 1 2) ∧
    ¬ ((starGraph (none : Option (Fin 1))).edgeCorona
        (⊥ : SimpleGraph (Fin 2))).IsLocalAntimagicLabeling
          (paperStarEdgeCoronaBotLabeling 1 2) := by
  refine ⟨(starOrientedEdges 1).isBijective_mkLabeling
    (bijOn_paperFamily (by decide) (by decide)), fun hla ↦ ?_⟩
  let e₀ : (starGraph (none : Option (Fin 1))).edgeSet := (starOrientedEdges 1).mkEdge 0
  have hadj : ((starGraph (none : Option (Fin 1))).edgeCorona
      (⊥ : SimpleGraph (Fin 2))).Adj (.inl none) (.inr (e₀, 0)) := Sym2.mem_mk_left none (some 0)
  have hwc : ((starGraph (none : Option (Fin 1))).edgeCorona
      (⊥ : SimpleGraph (Fin 2))).inducedWeight (paperStarEdgeCoronaBotLabeling 1 2)
        (.inl none) = 7 := by rw [inducedWeight_paperStar_center]; decide
  exact hla.2 hadj (hwc.trans (inducedWeight_paperStar_inr e₀ (0 : Fin 2)).symm)

/-- At $(k_1, k_2, r) = (1, 3, 1)$ ($1 \le k_1 \le k_2$), the unswapped matrix labeling
`paperDoubleStarEdgeCoronaBotLabeling 1 3 1` is a bijective $[1, 15]$ edge labeling of
$S_{1, 3} \diamond \overline{K_1}$, yet assigns equal induced weight $16$ to the adjacent center
$c_1$ (`.inl (.inl none)`) and leaf $v_1$ (`.inl (.inl (some 0))`), so it is not local antimagic. -/
theorem not_isLocalAntimagicLabeling_paperDoubleStarEdgeCoronaBot_one_three_one :
    ((doubleStar 1 3).edgeCorona (⊥ : SimpleGraph (Fin 1))).IsBijectiveEdgeLabeling
      (paperDoubleStarEdgeCoronaBotLabeling 1 3 1) ∧
    ¬ ((doubleStar 1 3).edgeCorona (⊥ : SimpleGraph (Fin 1))).IsLocalAntimagicLabeling
        (paperDoubleStarEdgeCoronaBotLabeling 1 3 1) := by
  refine ⟨(doubleStarOrientedEdges 1 3).isBijective_mkLabeling
    (bijOn_paperFamily (by decide) (by decide)), fun hla ↦ ?_⟩
  have hadj : ((doubleStar 1 3).edgeCorona (⊥ : SimpleGraph (Fin 1))).Adj
      (.inl (.inl none)) (.inl (.inl (some 0))) := by simp
  have hc1 : ((doubleStar 1 3).edgeCorona (⊥ : SimpleGraph (Fin 1))).inducedWeight
      (paperDoubleStarEdgeCoronaBotLabeling 1 3 1) (.inl (.inl none)) = 16 := by
    rw [inducedWeight_paperDoubleStar_leftCenter]; decide
  have hv1 : ((doubleStar 1 3).edgeCorona (⊥ : SimpleGraph (Fin 1))).inducedWeight
      (paperDoubleStarEdgeCoronaBotLabeling 1 3 1) (.inl (.inl (some 0))) = 16 := by
    rw [inducedWeight_paperDoubleStar_leftLeaf]; decide
  exact hla.2 hadj (hc1.trans hv1.symm)

/-- At $(k_1, k_2, r) = (2, 8, 1)$ ($1 \le k_1 \le k_2$), the unswapped matrix labeling
`paperDoubleStarEdgeCoronaBotLabeling 2 8 1` is a bijective $[1, 33]$ edge labeling of
$S_{2, 8} \diamond \overline{K_1}$, yet assigns equal induced weight $45$ to the adjacent center
$c_1$ (`.inl (.inl none)`) and fiber vertex $u_1^1$, so it is not local antimagic. -/
theorem not_isLocalAntimagicLabeling_paperDoubleStarEdgeCoronaBot_two_eight_one :
    ((doubleStar 2 8).edgeCorona (⊥ : SimpleGraph (Fin 1))).IsBijectiveEdgeLabeling
      (paperDoubleStarEdgeCoronaBotLabeling 2 8 1) ∧
    ¬ ((doubleStar 2 8).edgeCorona (⊥ : SimpleGraph (Fin 1))).IsLocalAntimagicLabeling
        (paperDoubleStarEdgeCoronaBotLabeling 2 8 1) := by
  refine ⟨(doubleStarOrientedEdges 2 8).isBijective_mkLabeling
    (bijOn_paperFamily (by decide) (by decide)), fun hla ↦ ?_⟩
  let e₀ : (doubleStar 2 8).edgeSet := (doubleStarOrientedEdges 2 8).mkEdge 0
  have hadj : ((doubleStar 2 8).edgeCorona (⊥ : SimpleGraph (Fin 1))).Adj
      (.inl (.inl none)) (.inr (e₀, 0)) :=
    Sym2.mem_mk_left (Sum.inl none : Option (Fin 2) ⊕ Option (Fin 8)) (Sum.inr none)
  have hc1 : ((doubleStar 2 8).edgeCorona (⊥ : SimpleGraph (Fin 1))).inducedWeight
      (paperDoubleStarEdgeCoronaBotLabeling 2 8 1) (.inl (.inl none)) = 45 := by
    rw [inducedWeight_paperDoubleStar_leftCenter]; decide
  exact hla.2 hadj (hc1.trans (inducedWeight_paperDoubleStar_inr e₀ (0 : Fin 1)).symm)

end Papers.arxiv_2602_01562
