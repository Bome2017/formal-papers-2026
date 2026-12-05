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
public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.SimpleGraph.EdgeCorona

/-!
# Edge-Corona Products with Linear Forests $r K_2$: Stars and Double Stars

Formalization of Subsection 3.1.2 and Appendices B and C of `arXiv:2602.01562v1` on canonical
`SimpleGraph`, `starGraph`, `doubleStar`, `sigmaGraph`, `edgeCorona`, `chromaticNumber`, and
`localAntimagicChromaticNumber` carriers:

- **Lower bounds**: $4 \le \chi(G \diamond r K_2) \le \chi_{\mathrm{la}}(G \diamond r K_2)$
  whenever $G$ has an edge and $1 \le r$.
- **Stars ($S_k \diamond r K_2$)**: $\chi_{\mathrm{la}}(S_k \diamond r K_2) = 4$ for $1 \le k, r$
  (and $S_k \diamond K_2$), plus Appendix B $(7, 5)$ with weights $\{3633, 1039, 267, 373\}$.
- **Double stars ($S_{k_1, k_2} \diamond r K_2$)**: $4 \le \chi_{\mathrm{la}} \le 5$ for
  $1 \le k_1, k_2, r$ (and $S_{k_1, k_2} \diamond K_2$), plus Appendix C $(3, 4, 6)$ with weights
  $\{3316, 5088, 1676, 361, 506\}$.
- **Collision witness**: under $k_1 \le k_2$ at $(1, 19, 4)$, the unswapped even-$r$ matrix gives a
  bijective $[1, 441]$ labeling of $S_{1, 19} \diamond 4 K_2$ with adjacent weight collision
  $\omega(c_1) = 1998 = \omega(v_1)$; orienting via `doubleStarCommIso` avoids all collisions.

## Main declarations

- `four_le_chromaticNumber_edgeCorona_matching`,
  `four_le_localAntimagicChromaticNumber_edgeCorona_matching`
- `natCard_vertex_starGraph_edgeCorona_matching`, `ncard_edgeSet_starGraph_edgeCorona_matching`,
  `paperStarEdgeCoronaMatchingLabeling`,
  `localAntimagicChromaticNumber_starGraph_edgeCorona_matching`,
  `localAntimagicChromaticNumber_starGraph_edgeCorona_top_fin_two`,
  `isLocalAntimagicLabeling_paperStar_seven_five`,
  `localAntimagicChromaticNumber_starGraph_seven_edgeCorona_matching_five`
- `natCard_vertex_doubleStar_edgeCorona_matching`, `ncard_edgeSet_doubleStar_edgeCorona_matching`,
  `paperDoubleStarEdgeCoronaMatchingLabeling`,
  `localAntimagicChromaticNumber_doubleStar_edgeCorona_matching_bounds`,
  `localAntimagicChromaticNumber_doubleStar_edgeCorona_top_fin_two_bounds`,
  `isLocalAntimagicLabeling_paperDoubleStar_three_four_six`,
  `localAntimagicChromaticNumber_doubleStar_three_four_edgeCorona_matching_six`
- `not_isLocalAntimagicLabeling_paperDoubleStarEdgeCoronaMatching_one_nineteen_four`

## Source correspondence & errata (`Antimagic.tex`, v1)

Corresponds to L1046--1056 (lower bound), L1058--1171, L1173--1195
+ Appendix B L1440--1511, L1196--1334 (double stars), and L1336--1360 + Appendix C
L1513--1676. Errata: (1) L1047--1048 implicitly require $E(G) \neq \emptyset$ and $1 \le r$;
(2) L1113 and L1270--1271 misstate the odd-$r$ leaf/center weights (true leaf weight matches
L1272 and L1190 $1039$, and true center weights remain distinct for all $k_1, k_2 \ge 1$ and odd
$r \ge 1$); (3) L1294, L1304 omit primes on $\boldsymbol{B}_{r+1}'$ and $\boldsymbol{a}_r'^3$, and
L1326--1333 fail under $k_1 \le k_2$ at $(1, 19, 4)$ ($1998 = 1998$); (4) L1354 and Appendix C
L1563, L1583--1586 swap $\boldsymbol{A}_6$/$\boldsymbol{A}_5'$ diagonals and write $1 \le i \le 7$
instead of $1 \le i \le 8$.
-/

public section

namespace Papers.arxiv_2602_01562

open SimpleGraph

/-! ### 1. General Lower Bounds and Oriented Base-Edge Bridge for $G \diamond r K_2$ -/

private abbrev rK2 (r : ℕ) : SimpleGraph (Σ _ : Fin r, Fin 2) :=
  sigmaGraph (fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin 2)))

private lemma rK2_adj_iff {r : ℕ} {j₁ j₂ : Fin r} {w₁ w₂ : Fin 2} :
    (rK2 r).Adj ⟨j₁, w₁⟩ ⟨j₂, w₂⟩ ↔ j₁ = j₂ ∧ w₁ ≠ w₂ :=
  ⟨fun ⟨h, hadj⟩ ↦ by dsimp at h hadj; subst h; exact ⟨rfl, hadj⟩,
   fun ⟨h, hadj⟩ ↦ by subst h; exact ⟨rfl, hadj⟩⟩
private lemma adj_matching_zero_one (r : ℕ) (j : Fin r) : (rK2 r).Adj ⟨j, 0⟩ ⟨j, 1⟩ :=
  rK2_adj_iff.mpr ⟨rfl, by decide⟩
private lemma ncard_edgeSet_matching (r : ℕ) : (rK2 r).edgeSet.ncard = r := by
  let φ : Fin r → (rK2 r).edgeSet :=
    fun j ↦ ⟨s(⟨j, 0⟩, ⟨j, 1⟩), (rK2 r).mem_edgeSet.mpr (adj_matching_zero_one r j)⟩
  have hbij : Function.Bijective φ := ⟨fun j₁ j₂ h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact (Sigma.mk.inj_iff.mp h1).1,
    fun ⟨q, hq⟩ ↦ by
      induction q using Sym2.ind with | _ x y =>
      rcases x with ⟨j₁, a⟩; rcases y with ⟨j₂, b⟩
      obtain ⟨rfl, hab⟩ := rK2_adj_iff.mp ((rK2 r).mem_edgeSet.mp hq)
      fin_cases a <;> fin_cases b <;>
        first | exact absurd rfl hab | exact ⟨j₁, rfl⟩ | exact ⟨j₁, Subtype.ext Sym2.eq_swap⟩⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective φ hbij),
    Nat.card_eq_fintype_card, Fintype.card_fin]
private lemma isLeaf_matching (r : ℕ) (j : Fin r) (w : Fin 2) : (rK2 r).IsLeaf ⟨j, w⟩ := by
  fin_cases w <;>
    [refine ⟨⟨j, 1⟩, adj_matching_zero_one r j, fun ⟨j', w'⟩ h ↦ ?_⟩;
     refine ⟨⟨j, 0⟩, (adj_matching_zero_one r j).symm, fun ⟨j', w'⟩ h ↦ ?_⟩] <;>
    (obtain ⟨rfl, hne⟩ := rK2_adj_iff.mp h; fin_cases w' <;> first | rfl | exact absurd rfl hne)

/-- Every edge-corona product $G \diamond r K_2$ whose base graph $G$ has at least one edge and
with $1 \le r$ has chromatic number at least $4$. -/
theorem four_le_chromaticNumber_edgeCorona_matching {V : Type*} {G : SimpleGraph V}
    (hG : G.edgeSet.Nonempty) {r : ℕ} (hr : 1 ≤ r) : 4 ≤ (G.edgeCorona
      (sigmaGraph (fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin 2))))).chromaticNumber :=
  edgeCorona_chromaticNumber_ge_four hG
    ⟨s(⟨⟨0, hr⟩, 0⟩, ⟨⟨0, hr⟩, 1⟩), (rK2 r).mem_edgeSet.mpr (adj_matching_zero_one r ⟨0, hr⟩)⟩

/-- Every finite edge-corona product $G \diamond r K_2$ whose base graph $G$ has at least one edge
and with $1 \le r$ has local antimagic chromatic number at least $4$. -/
theorem four_le_localAntimagicChromaticNumber_edgeCorona_matching {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.edgeSet.Nonempty) {r : ℕ} (hr : 1 ≤ r) : 4 ≤ (G.edgeCorona
      (sigmaGraph (fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin 2))))).localAntimagicChromaticNumber :=
  four_le_localAntimagicChromaticNumber_edgeCorona hG
    ⟨s(⟨⟨0, hr⟩, 0⟩, ⟨⟨0, hr⟩, 1⟩), (rK2 r).mem_edgeSet.mpr (adj_matching_zero_one r ⟨0, hr⟩)⟩

private structure MatchingOrientedEdges {V : Type*} (G : SimpleGraph V) (m : ℕ) where
  src : Fin m → V
  dst : Fin m → V
  adj : ∀ i : Fin m, G.Adj (src i) (dst i)
  bijective_mkEdge : Function.Bijective
    (fun i : Fin m ↦ (⟨s(src i, dst i), G.mem_edgeSet.mpr (adj i)⟩ : G.edgeSet))

section MatchingBridge
variable {V : Type*} {G : SimpleGraph V} {m : ℕ}
private def MatchingOrientedEdges.mkEdge (E : MatchingOrientedEdges G m) (i : Fin m) : G.edgeSet :=
  ⟨s(E.src i, E.dst i), G.mem_edgeSet.mpr (E.adj i)⟩
private lemma MatchingOrientedEdges.ncard_edgeSet (E : MatchingOrientedEdges G m) :
    G.edgeSet.ncard = m := by
  have : Finite G.edgeSet := Finite.of_surjective E.mkEdge E.bijective_mkEdge.2
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective E.mkEdge E.bijective_mkEdge),
    Nat.card_eq_fintype_card, Fintype.card_fin]
private def MatchingOrientedEdges.endp (E : MatchingOrientedEdges G m) (b : Bool) (i : Fin m) :
    V := if b then E.dst i else E.src i
private def fibBit (b : Bool) : Fin 2 := if b then 1 else 0
private lemma fibBit_injective : Function.Injective fibBit := by decide
private def MatchingOrientedEdges.coronaEdgeMap (E : MatchingOrientedEdges G m) (r : ℕ) :
    Fin m ⊕ ((Bool × Bool × Fin r × Fin m) ⊕ (Fin r × Fin m)) → (G.edgeCorona (rK2 r)).edgeSet
  | .inl i => ⟨s(.inl (E.src i), .inl (E.dst i)), (G.edgeCorona _).mem_edgeSet.mpr (E.adj i)⟩
  | .inr (.inl (bE, bF, j, i)) => ⟨s(.inl (E.endp bE i), .inr (E.mkEdge i, ⟨j, fibBit bF⟩)),
      (G.edgeCorona _).mem_edgeSet.mpr (by cases bE <;> simp [endp, mkEdge, Sym2.mem_iff])⟩
  | .inr (.inr (j, i)) => ⟨s(.inr (E.mkEdge i, ⟨j, 0⟩), .inr (E.mkEdge i, ⟨j, 1⟩)),
      (G.edgeCorona _).mem_edgeSet.mpr ⟨rfl, adj_matching_zero_one r j⟩⟩
private lemma MatchingOrientedEdges.bijective_coronaEdgeMap (E : MatchingOrientedEdges G m)
    (r : ℕ) : Function.Bijective (E.coronaEdgeMap r) := by
  have hcross (u : V) (e : G.edgeSet) (j : Fin r) (w : Fin 2) (hq : u ∈ e.1) :
      ∃ x, (E.coronaEdgeMap r (.inr (.inl x))).1 = s(.inl u, .inr (e, ⟨j, w⟩)) := by
    obtain ⟨i, hi⟩ := E.bijective_mkEdge.2 e; change E.mkEdge i = e at hi; subst hi
    let bF := decide (w = 1); have hbF : fibBit bF = w := by fin_cases w <;> rfl
    rcases Sym2.mem_iff.mp (hq : u ∈ s(E.src i, E.dst i)) with rfl | rfl <;>
      [exact ⟨(false, bF, j, i), by dsimp [coronaEdgeMap, endp]; rw [hbF]⟩;
       exact ⟨(true, bF, j, i), by dsimp [coronaEdgeMap, endp]; rw [hbF]⟩]
  refine ⟨?_, ?_⟩
  · rintro (i₁ | ⟨⟨bE₁, bF₁, j₁, i₁⟩ | ⟨j₁, i₁⟩⟩) (i₂ | ⟨⟨bE₂, bF₂, j₂, i₂⟩ | ⟨j₂, i₂⟩⟩) h <;>
      try (have hv := Sym2.eq_iff.mp (congrArg Subtype.val h); exfalso; simp at hv; done)
    · exact congrArg Sum.inl (E.bijective_mkEdge.1 (Subtype.ext
        (Sym2.map.injective Sum.inl_injective (congrArg Subtype.val h))))
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, h2⟩ | ⟨h1, _⟩
      · obtain ⟨he, hs⟩ := Prod.mk.inj (Sum.inr.inj h2); obtain rfl := E.bijective_mkEdge.1 he
        obtain ⟨rfl, hfb⟩ := Sigma.mk.inj_iff.mp hs; obtain rfl := fibBit_injective (eq_of_heq hfb)
        have hend := Sum.inl.inj h1; have hne := G.ne_of_adj (E.adj i₁)
        cases bE₁ <;> cases bE₂ <;> dsimp [endp] at hend <;>
          first | rfl | exact absurd hend hne | exact absurd hend.symm hne
      · exact absurd h1 Sum.inl_ne_inr
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (obtain ⟨he, hs⟩ := Prod.mk.inj (Sum.inr.inj h1); obtain rfl := E.bijective_mkEdge.1 he
         obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.mp hs; rfl)
  · rintro ⟨q, hq⟩; induction q using Sym2.ind with | _ x y =>
      rcases x with u | ⟨e, ⟨j, w⟩⟩ <;> rcases y with v | ⟨e', ⟨j', w'⟩⟩
      · obtain ⟨i, hi⟩ := E.bijective_mkEdge.2 ⟨s(u, v), hq⟩
        exact ⟨.inl i, Subtype.ext (congrArg (Sym2.map Sum.inl ∘ Subtype.val) hi)⟩
      · obtain ⟨x, hx⟩ := hcross u e' j' w' hq; exact ⟨.inr (.inl x), Subtype.ext hx⟩
      · obtain ⟨x, hx⟩ := hcross v e j w hq
        exact ⟨.inr (.inl x), Subtype.ext (hx.trans Sym2.eq_swap)⟩
      · obtain ⟨he, hadj⟩ := hq; dsimp at he hadj; subst he
        obtain ⟨rfl, hww⟩ := rK2_adj_iff.mp hadj
        obtain ⟨i, hi⟩ := E.bijective_mkEdge.2 e; change E.mkEdge i = e at hi; subst hi
        fin_cases w <;> fin_cases w' <;>
          first | exact absurd rfl hww | exact ⟨.inr (.inr (j, i)), rfl⟩ |
            exact ⟨.inr (.inr (j, i)), Subtype.ext Sym2.eq_swap⟩
private noncomputable def MatchingOrientedEdges.coronaEdgeEquiv (E : MatchingOrientedEdges G m)
    (r : ℕ) : Fin m ⊕ ((Bool × Bool × Fin r × Fin m) ⊕ (Fin r × Fin m)) ≃
      (G.edgeCorona (rK2 r)).edgeSet := Equiv.ofBijective (E.coronaEdgeMap r)
  (E.bijective_coronaEdgeMap r)
private def crossDispatch {r m : ℕ} (top1 bot1 top2 bot2 : Fin r → Fin m → ℕ) :
    Bool × Bool × Fin r × Fin m → ℕ
  | (false, false, j, i) => top1 j i | (true, false, j, i) => bot1 j i
  | (false, true, j, i) => top2 j i | (true, true, j, i) => bot2 j i
private def labelDispatch {r m : ℕ} (baseLbl : Fin m → ℕ)
    (top1 bot1 top2 bot2 fib : Fin r → Fin m → ℕ) :
    Fin m ⊕ ((Bool × Bool × Fin r × Fin m) ⊕ (Fin r × Fin m)) → ℕ :=
  Sum.elim baseLbl (Sum.elim (crossDispatch top1 bot1 top2 bot2) (Function.uncurry fib))
private noncomputable def MatchingOrientedEdges.mkLabeling (E : MatchingOrientedEdges G m) {r : ℕ}
    (baseLbl : Fin m → ℕ) (top1 bot1 top2 bot2 fib : Fin r → Fin m → ℕ) :
    (G.edgeCorona (rK2 r)).EdgeLabeling ℕ :=
  labelDispatch baseLbl top1 bot1 top2 bot2 fib ∘ (E.coronaEdgeEquiv r).symm
private lemma MatchingOrientedEdges.mkLabeling_apply (E : MatchingOrientedEdges G m) {r : ℕ}
    (baseLbl : Fin m → ℕ) (top1 bot1 top2 bot2 fib : Fin r → Fin m → ℕ) (x) :
    (E.mkLabeling baseLbl top1 bot1 top2 bot2 fib : _ → ℕ) (E.coronaEdgeEquiv r x) =
      labelDispatch baseLbl top1 bot1 top2 bot2 fib x := by
  change labelDispatch _ _ _ _ _ _ ((E.coronaEdgeEquiv r).symm (E.coronaEdgeEquiv r x)) = _
  rw [Equiv.symm_apply_apply]
private lemma MatchingOrientedEdges.ncard_corona_edgeSet [Finite V]
    (E : MatchingOrientedEdges G m) (r : ℕ) : (G.edgeCorona (rK2 r)).edgeSet.ncard =
    (5 * r + 1) * m := by
  rw [ncard_edgeSet_edgeCorona, E.ncard_edgeSet, ncard_edgeSet_matching, Nat.card_eq_fintype_card,
    Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
    smul_eq_mul]; ring
private lemma bijOn_Icc_of_mapsTo_of_surj {α : Type*} [Fintype α] {N : ℕ}
    (hcard : Fintype.card α = N) {φ : α → ℕ}
    (hmap : ∀ a, 1 ≤ φ a ∧ φ a ≤ N) (hsurj : ∀ y, 1 ≤ y → y ≤ N → ∃ a, φ a = y) :
    Set.BijOn φ Set.univ (Set.Icc 1 N) := by
  let φ' : α → Finset.Icc 1 N := fun a ↦ ⟨φ a, Finset.mem_Icc.mpr (hmap a)⟩
  have hbij := (Fintype.bijective_iff_surjective_and_card φ').mpr
    ⟨fun ⟨y, hy⟩ ↦ let ⟨hy1, hyN⟩ := Finset.mem_Icc.mp hy
      let ⟨a, ha⟩ := hsurj y hy1 hyN; ⟨a, Subtype.ext ha⟩,
     by rw [Fintype.card_coe, Nat.card_Icc]; omega⟩
  exact ⟨fun a _ ↦ hmap a, fun a _ b _ hab ↦ hbij.1 (Subtype.ext hab),
    fun y hy ↦ let ⟨a, ha⟩ := hsurj y hy.1 hy.2; ⟨a, Set.mem_univ a, ha⟩⟩
private lemma MatchingOrientedEdges.isBijective_mkLabeling [Finite V]
    (E : MatchingOrientedEdges G m) {r : ℕ} {baseLbl : Fin m → ℕ}
    {top1 bot1 top2 bot2 fib : Fin r → Fin m → ℕ}
    (hbij : Set.BijOn (labelDispatch baseLbl top1 bot1 top2 bot2 fib) Set.univ
      (Set.Icc 1 ((5 * r + 1) * m))) : (G.edgeCorona (rK2 r)).IsBijectiveEdgeLabeling
      (E.mkLabeling baseLbl top1 bot1 top2 bot2 fib) := by
  rw [isBijectiveEdgeLabeling_iff, E.ncard_corona_edgeSet r]
  exact hbij.comp (E.coronaEdgeEquiv r).symm.bijective.bijOn_univ
private lemma MatchingOrientedEdges.inducedWeight_inr [Finite V]
    (E : MatchingOrientedEdges G m) {r : ℕ}
    (baseLbl : Fin m → ℕ) (top1 bot1 top2 bot2 fib : Fin r → Fin m → ℕ)
    (e : G.edgeSet) (j : Fin r) (w : Fin 2) : ∃ i : Fin m, E.mkEdge i = e ∧
      (G.edgeCorona (rK2 r)).inducedWeight (E.mkLabeling baseLbl top1 bot1 top2 bot2 fib)
        (.inr (e, ⟨j, w⟩)) =
        (if w = 0 then top1 j i + bot1 j i else top2 j i + bot2 j i) + fib j i := by
  obtain ⟨i, hi⟩ := E.bijective_mkEdge.2 e; change E.mkEdge i = e at hi; subst hi
  refine ⟨i, rfl, ?_⟩; let f := E.mkLabeling baseLbl top1 bot1 top2 bot2 fib
  have hf := E.mkLabeling_apply baseLbl top1 bot1 top2 bot2 fib
  rcases (by fin_cases w <;> simp : w = 0 ∨ w = 1) with rfl | rfl
  · rw [edgeCorona_inducedWeight_inr_mk f (rfl : (E.mkEdge i).1 = s(E.src i, E.dst i)) ⟨j, 0⟩,
      inducedWeight_of_isLeaf _ (isLeaf_matching r j 0) (w := ⟨j, 1⟩) (adj_matching_zero_one r j)]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (hf (.inr (.inl (false, false, j, i)))) (hf (.inr (.inl (true, false, j, i)))))
      (hf (.inr (.inr (j, i))))
  · rw [edgeCorona_inducedWeight_inr_mk f (rfl : (E.mkEdge i).1 = s(E.src i, E.dst i)) ⟨j, 1⟩,
      inducedWeight_of_isLeaf _ (isLeaf_matching r j 1) (w := ⟨j, 0⟩)
        (adj_matching_zero_one r j).symm,
      show (f.pullback (Embedding.edgeCoronaFiber G (rK2 r) (E.mkEdge i)).toHom :
          (rK2 r).edgeSet → ℕ) ⟨s(⟨j, 1⟩, ⟨j, 0⟩), _⟩ =
        (f : _ → ℕ) (E.coronaEdgeEquiv r (.inr (.inr (j, i)))) from
        congrArg (f : _ → ℕ) (Subtype.ext Sym2.eq_swap)]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (hf (.inr (.inl (false, true, j, i)))) (hf (.inr (.inl (true, true, j, i)))))
      (hf (.inr (.inr (j, i))))
private lemma MatchingOrientedEdges.inducedWeight_inl [Finite V] [DecidableEq V]
    (E : MatchingOrientedEdges G m) {r : ℕ}
    (baseLbl : Fin m → ℕ) (top1 bot1 top2 bot2 fib : Fin r → Fin m → ℕ) (u : V) :
    (G.edgeCorona (rK2 r)).inducedWeight
        (E.mkLabeling baseLbl top1 bot1 top2 bot2 fib) (.inl u) =
      (∑ i : Fin m, if u = E.src i then baseLbl i + ∑ j : Fin r, (top1 j i + top2 j i) else 0) +
      (∑ i : Fin m,
        if u = E.dst i then baseLbl i + ∑ j : Fin r, (bot1 j i + bot2 j i) else 0) := by
  classical
  let CG := G.edgeCorona (rK2 r); let _ : Fintype CG.edgeSet := Fintype.ofFinite _
  let f : CG.edgeSet → ℕ := E.mkLabeling baseLbl top1 bot1 top2 bot2 fib
  have hf := E.mkLabeling_apply baseLbl top1 bot1 top2 bot2 fib
  have hsum1 : CG.inducedWeight f (.inl u) =
      ∑ s : CG.edgeSet, if (.inl u : V ⊕ (G.edgeSet × _)) ∈ s.1 then f s else 0 := by
    rw [inducedWeight_def]; change ∑ s ∈ _, f s = _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]; congr 1; ext s
    simp [CG.edge_mem_incidenceSet_iff]
  rw [hsum1, ← Equiv.sum_comp (E.coronaEdgeEquiv r), Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hfib0 : (∑ x : Fin r × Fin m, if (.inl u : V ⊕ (G.edgeSet × _)) ∈
      (E.coronaEdgeEquiv r (.inr (.inr x))).1
      then f (E.coronaEdgeEquiv r (.inr (.inr x))) else 0) = 0 :=
    Finset.sum_eq_zero fun ⟨j, i⟩ _ ↦ ite_eq_right_iff.mpr fun hm ↦ absurd hm (by
      change (.inl u : V ⊕ _) ∉ s(.inr _, .inr _); simp [Sym2.mem_iff])
  have hbase : (∑ i : Fin m, if (.inl u : V ⊕ (G.edgeSet × _)) ∈ (E.coronaEdgeEquiv r (.inl i)).1
      then f (E.coronaEdgeEquiv r (.inl i)) else 0) =
      (∑ i : Fin m, if u = E.src i then baseLbl i else 0) +
      (∑ i : Fin m, if u = E.dst i then baseLbl i else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm : (.inl u : V ⊕ (G.edgeSet × _)) ∈ (E.coronaEdgeEquiv r (.inl i)).1 ↔
        u = E.src i ∨ u = E.dst i := by
      change (.inl u : V ⊕ _) ∈ s(.inl (E.src i), .inl (E.dst i)) ↔ _; simp [Sym2.mem_iff]
    change (if (.inl u : V ⊕ _) ∈ _ then f _ else 0) = _
    rw [show f (E.coronaEdgeEquiv r (.inl i)) = baseLbl i from hf (.inl i)]
    have hne := G.ne_of_adj (E.adj i)
    rcases eq_or_ne u (E.src i) with rfl | hs
    · simp [hm, hne]
    · rcases eq_or_ne u (E.dst i) with rfl | hd
      · simp [hm, hne.symm]
      · simp [hm, hs, hd]
  have hsub (bE bF : Bool) : (∑ x : Fin r × Fin m, if (.inl u : V ⊕ (G.edgeSet × _)) ∈
      (E.coronaEdgeEquiv r (.inr (.inl (bE, bF, x)))).1
      then f (E.coronaEdgeEquiv r (.inr (.inl (bE, bF, x)))) else 0) =
      ∑ i : Fin m, if u = E.endp bE i
        then ∑ j : Fin r, crossDispatch top1 bot1 top2 bot2 (bE, bF, j, i) else 0 := by
    rw [Fintype.sum_prod_type_right]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpt (j : Fin r) : (if (.inl u : V ⊕ (G.edgeSet × _)) ∈
        (E.coronaEdgeEquiv r (.inr (.inl (bE, bF, j, i)))).1
        then f (E.coronaEdgeEquiv r (.inr (.inl (bE, bF, j, i)))) else 0) =
        if u = E.endp bE i then crossDispatch top1 bot1 top2 bot2 (bE, bF, j, i) else 0 :=
      if_congr
        (by change (.inl u : V ⊕ _) ∈ s(.inl (E.endp bE i), .inr _) ↔ _; simp [Sym2.mem_iff])
        (hf (.inr (.inl (bE, bF, j, i)))) rfl
    simp_rw [hpt]; by_cases hs : u = E.endp bE i <;> simp [hs]
  rw [hfib0, add_zero, hbase, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := Bool) (α₂ := Fin r × Fin m), Fintype.sum_bool]
  rw [hsub true true, hsub true false, hsub false true, hsub false false]
  simp_rw [crossDispatch, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [MatchingOrientedEdges.endp]; have hne := G.ne_of_adj (E.adj i)
  rcases eq_or_ne u (E.src i) with rfl | hs <;>
    [ (simp [hne, Finset.sum_add_distrib]; ring);
      (rcases eq_or_ne u (E.dst i) with rfl | hd <;>
        [ (simp [hne.symm, Finset.sum_add_distrib]; ring); simp [hs, hd] ]) ]
private lemma MatchingOrientedEdges.isLocalAntimagic_mkLabeling [Finite V]
    (E : MatchingOrientedEdges G m) {r wu1 wu2 : ℕ}
    {baseLbl : Fin m → ℕ} {top1 bot1 top2 bot2 fib : Fin r → Fin m → ℕ}
    (hbij : (G.edgeCorona (rK2 r)).IsBijectiveEdgeLabeling
      (E.mkLabeling baseLbl top1 bot1 top2 bot2 fib))
    (hwu1 : ∀ (e : G.edgeSet) (j : Fin r), (G.edgeCorona (rK2 r)).inducedWeight
      (E.mkLabeling baseLbl top1 bot1 top2 bot2 fib) (.inr (e, ⟨j, 0⟩)) = wu1)
    (hwu2 : ∀ (e : G.edgeSet) (j : Fin r), (G.edgeCorona (rK2 r)).inducedWeight
      (E.mkLabeling baseLbl top1 bot1 top2 bot2 fib) (.inr (e, ⟨j, 1⟩)) = wu2)
    (hu12 : wu1 ≠ wu2)
    (hadj_base : ∀ ⦃u v : V⦄, G.Adj u v → (G.edgeCorona (rK2 r)).inducedWeight
        (E.mkLabeling baseLbl top1 bot1 top2 bot2 fib) (.inl u) ≠
      (G.edgeCorona (rK2 r)).inducedWeight
        (E.mkLabeling baseLbl top1 bot1 top2 bot2 fib) (.inl v))
    (hne_wu : ∀ u : V, (G.edgeCorona (rK2 r)).inducedWeight
        (E.mkLabeling baseLbl top1 bot1 top2 bot2 fib) (.inl u) ≠ wu1 ∧
      (G.edgeCorona (rK2 r)).inducedWeight
        (E.mkLabeling baseLbl top1 bot1 top2 bot2 fib) (.inl u) ≠ wu2) :
    (G.edgeCorona (rK2 r)).IsLocalAntimagicLabeling
      (E.mkLabeling baseLbl top1 bot1 top2 bot2 fib) := by
  refine ⟨hbij, ?_⟩; rintro (u | ⟨e₁, ⟨j₁, w₁⟩⟩) (v | ⟨e₂, ⟨j₂, w₂⟩⟩) hadj
  · exact hadj_base hadj
  · rcases (by fin_cases w₂ <;> simp : w₂ = 0 ∨ w₂ = 1) with rfl | rfl <;>
      [rw [hwu1 e₂ j₂]; rw [hwu2 e₂ j₂]] <;> [exact (hne_wu u).1; exact (hne_wu u).2]
  · rcases (by fin_cases w₁ <;> simp : w₁ = 0 ∨ w₁ = 1) with rfl | rfl <;>
      [rw [hwu1 e₁ j₁]; rw [hwu2 e₁ j₁]] <;> [exact (hne_wu v).1.symm; exact (hne_wu v).2.symm]
  · rcases hadj with ⟨heq, hadj_fib⟩; dsimp at heq hadj_fib; subst heq
    obtain ⟨rfl, hww⟩ := rK2_adj_iff.mp hadj_fib
    rcases (by fin_cases w₁ <;> simp : w₁ = 0 ∨ w₁ = 1) with rfl | rfl <;>
      rcases (by fin_cases w₂ <;> simp : w₂ = 0 ∨ w₂ = 1) with rfl | rfl <;>
      [exact absurd rfl hww; (rw [hwu1 e₁ j₁, hwu2 e₁ j₁]; exact hu12);
       (rw [hwu2 e₁ j₁, hwu1 e₁ j₁]; exact hu12.symm); exact absurd rfl hww]
end MatchingBridge

/-! ### 2. Subtraction-Free Block-Matrix Labelings for $(m, r)$ and Bijectivity -/

private def revZero {n : ℕ} (x : Fin n) : ℕ := x.rev.val
private lemma revZero_lt {n : ℕ} (x : Fin n) : revZero x < n := x.rev.isLt
private lemma add_revZero {n : ℕ} (x : Fin n) : x.val + revZero x + 1 = n := by
  unfold revZero; have := x.isLt; simp [Fin.val_rev]; omega
private lemma revZero_rev {n : ℕ} (x : Fin n) : revZero x.rev = x.val :=
  congrArg Fin.val (Fin.rev_rev x)

private def baseSeq {m : ℕ} (i : Fin m) : ℕ := i.val + 1
private def vec_a (m Q : ℕ) (i : Fin m) : ℕ :=
  if Q % 2 = 1 then Q * m + (i.val + 1) else Q * m + (revZero i + 1)
private def diag_A (m r Q : ℕ) (i : Fin m) : ℕ :=
  if Q % 2 = 1 then (r + 2 * (Q - 1) + 1) * m + (2 * revZero i + 1)
  else (r + 2 * (Q - 1) + 1) * m + (2 * i.val + 1)
private def vec_b (m r Q : ℕ) (i : Fin m) : ℕ := diag_A m r Q i + 1
private def diag_B (m r : ℕ) (j : Fin r) (i : Fin m) : ℕ := 3 * r * m + vec_a m (j.val + 1) i

private def oddTop1 (m r : ℕ) (j : Fin r) (i : Fin m) : ℕ := vec_a m (j.val + 1) i
private def oddBot1 (m r : ℕ) (j : Fin r) (i : Fin m) : ℕ := diag_A m r (revZero j + 1) i
private def oddTop2 (m r : ℕ) (j : Fin r) (i : Fin m) : ℕ := vec_b m r (revZero j + 1) i
private def oddBot2 (m r : ℕ) (j : Fin r) (i : Fin m) : ℕ := diag_B m r j i
private def oddFib (m r : ℕ) (j : Fin r) (i : Fin m) : ℕ := r * m + oddBot2 m r j i

private def evenTop1 (m r : ℕ) (j : Fin r) (i : Fin m) : ℕ := if j.val = 0 then vec_a m 1 i.rev
  else if j.val + 1 = r then diag_A m r 1 i.rev else vec_a m (j.val + 1) i
private def evenBot1 (m r : ℕ) (j : Fin r) (i : Fin m) : ℕ := if j.val = 0 then diag_A m r r i
  else if j.val + 1 = r then vec_a m r i else diag_A m r (revZero j + 1) i.rev
private def evenTop2 (m r : ℕ) (j : Fin r) (i : Fin m) : ℕ :=
  if j.val = 0 then vec_b m r r i else vec_b m r (revZero j + 1) i.rev
private def evenBot2 (m r : ℕ) (j : Fin r) (i : Fin m) : ℕ :=
  if j.val = 0 then diag_B m r j i.rev else diag_B m r j i
private def evenFib (m r : ℕ) (j : Fin r) (i : Fin m) : ℕ := r * m + evenBot2 m r j i

private def paperTop1 (m r : ℕ) (j : Fin r) (i : Fin m) : ℕ :=
  if r % 2 = 1 then oddTop1 m r j i else evenTop1 m r j i
private def paperBot1 (m r : ℕ) (j : Fin r) (i : Fin m) : ℕ :=
  if r % 2 = 1 then oddBot1 m r j i else evenBot1 m r j i
private def paperTop2 (m r : ℕ) (j : Fin r) (i : Fin m) : ℕ :=
  if r % 2 = 1 then oddTop2 m r j i else evenTop2 m r j i
private def paperBot2 (m r : ℕ) (j : Fin r) (i : Fin m) : ℕ :=
  if r % 2 = 1 then oddBot2 m r j i else evenBot2 m r j i
private def paperFib (m r : ℕ) (j : Fin r) (i : Fin m) : ℕ :=
  if r % 2 = 1 then oddFib m r j i else evenFib m r j i

private lemma vec_a_bounds {m r Q : ℕ} (hQ1 : 1 ≤ Q) (hQr : Q ≤ r) (i : Fin m) :
    1 ≤ vec_a m Q i ∧ vec_a m Q i ≤ (r + 1) * m := by
  have _ := hQ1; have := i.isLt; have := revZero_lt i
  dsimp [vec_a]; split_ifs <;> exact ⟨by omega, by nlinarith⟩
private lemma diag_A_bounds {m r Q : ℕ} (hQ1 : 1 ≤ Q) (hQr : Q ≤ r) (i : Fin m) :
    1 ≤ diag_A m r Q i ∧ diag_A m r Q i + 1 ≤ (3 * r + 1) * m := by
  have := i.isLt; have := revZero_lt i
  have hmul : (r + 2 * (Q - 1) + 1) * m + 2 * m ≤ (3 * r + 1) * m :=
    (show (r + 2 * (Q - 1) + 1) * m + 2 * m = (r + 2 * (Q - 1) + 3) * m by ring).trans_le
      (Nat.mul_le_mul_right m (by omega))
  dsimp [diag_A]; split_ifs <;> exact ⟨by omega, by omega⟩
private lemma diag_B_bounds {m r : ℕ} (j : Fin r) (i : Fin m) :
    1 ≤ diag_B m r j i ∧ diag_B m r j i ≤ (4 * r + 1) * m := by
  have := j.isLt; have hb := vec_a_bounds (r := r) (Q := j.val + 1) (by omega) (by omega) i
  dsimp [diag_B]; exact ⟨by omega, by nlinarith⟩
private lemma exists_block_offset {A r B y : ℕ} (hB : 1 ≤ B) (h1 : A + 1 ≤ y) (h2 : y ≤ A + r * B) :
    ∃ qv, qv < r ∧ A + qv * B + 1 ≤ y ∧ y ≤ A + (qv + 1) * B := by
  obtain ⟨t, ht1, ht2, rfl⟩ : ∃ t, 1 ≤ t ∧ t ≤ r * B ∧ y = A + t :=
    ⟨y - A, by omega, by omega, by omega⟩
  let qv := (t - 1) / B; have hqv : qv < r := (Nat.div_lt_iff_lt_mul hB).mpr (by omega)
  have hdm : B * qv + (t - 1) % B = t - 1 := Nat.div_add_mod (t - 1) B
  have hrm := Nat.mod_lt (t - 1) hB; have h1' : qv * B = B * qv := Nat.mul_comm qv B
  have h2' : (qv + 1) * B = B * qv + B := by ring
  exact ⟨qv, hqv, by omega, by omega⟩
private lemma exists_vec_a {m Q y : ℕ} (h1 : Q * m + 1 ≤ y) (h2 : y ≤ (Q + 1) * m) :
    ∃ i : Fin m, vec_a m Q i = y := by
  have : (Q + 1) * m = Q * m + m := by ring
  obtain ⟨d, hd_lt, rfl⟩ : ∃ d, d < m ∧ y = Q * m + (d + 1) := ⟨y - Q * m - 1, by omega, by omega⟩
  let i₀ : Fin m := ⟨d, hd_lt⟩; by_cases hodd : Q % 2 = 1
  · exact ⟨i₀, by dsimp [vec_a, i₀]; simp only [hodd, ↓reduceIte]⟩
  · exact ⟨i₀.rev, by dsimp [vec_a]; rw [revZero_rev]; dsimp [i₀]; simp only [hodd, ↓reduceIte]⟩
private lemma exists_diag_A_odd_offset {m r qv d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * m)
    (hodd : d % 2 = 1) : ∃ i : Fin m, diag_A m r (qv + 1) i = (r + 2 * qv + 1) * m + d := by
  let i₀ : Fin m := ⟨(d - 1) / 2, by omega⟩; have ht_eq : 2 * ((d - 1) / 2) + 1 = d := by omega
  by_cases hQ : (qv + 1) % 2 = 1
  · exact ⟨i₀.rev, by
      dsimp [diag_A]; rw [revZero_rev]; dsimp [i₀]; simp only [hQ, ↓reduceIte, ht_eq]⟩
  · exact ⟨i₀, by dsimp [diag_A, i₀]; simp only [hQ, ↓reduceIte, ht_eq]⟩
private lemma exists_shifted_vec_a {m r A y : ℕ} (hm : 1 ≤ m)
    (h1 : A + m + 1 ≤ y) (h2 : y ≤ A + (r + 1) * m) :
    ∃ qv : ℕ, ∃ i : Fin m, qv < r ∧ A + vec_a m (qv + 1) i = y := by
  obtain ⟨qv, hqv, hb1, hb2⟩ :=
    exists_block_offset (A := A + m) (r := r) (B := m) (y := y) hm (by omega) (by nlinarith)
  have : A + m + qv * m = A + (qv + 1) * m := by ring
  have : A + m + (qv + 1) * m = A + (qv + 1 + 1) * m := by ring
  obtain ⟨i₀, hi₀⟩ := exists_vec_a (m := m) (Q := qv + 1) (y := y - A) (by omega) (by omega)
  exact ⟨qv, i₀, hqv, by rw [hi₀]; omega⟩
private lemma exists_Ab_offset {m r y : ℕ} (hm : 1 ≤ m)
    (h1 : (r + 1) * m + 1 ≤ y) (h2 : y ≤ (3 * r + 1) * m) :
    ∃ qv d : ℕ, qv < r ∧ 1 ≤ d ∧ d ≤ 2 * m ∧ y = (r + 2 * qv + 1) * m + d := by
  obtain ⟨qv, hqv, hb1, hb2⟩ := exists_block_offset (A := (r + 1) * m) (r := r)
    (B := 2 * m) (y := y) (by omega) h1 (by nlinarith)
  have : (r + 1) * m + qv * (2 * m) = (r + 2 * qv + 1) * m := by ring
  have : (r + 1) * m + (qv + 1) * (2 * m) = (r + 2 * qv + 1) * m + 2 * m := by ring
  exact ⟨qv, y - (r + 2 * qv + 1) * m, hqv, by omega, by omega, by omega⟩
private lemma card_dispatch_domain (r m : ℕ) :
    Fintype.card (Fin m ⊕ ((Bool × Bool × Fin r × Fin m) ⊕ (Fin r × Fin m))) = (5 * r + 1) * m := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; ring
private lemma bijOn_oddFamily {m r : ℕ} (hm : 1 ≤ m) :
    Set.BijOn (labelDispatch (baseSeq (m := m))
      (oddTop1 m r) (oddBot1 m r) (oddTop2 m r) (oddBot2 m r) (oddFib m r))
      Set.univ (Set.Icc 1 ((5 * r + 1) * m)) := by
  refine bijOn_Icc_of_mapsTo_of_surj (card_dispatch_domain r m) (fun x ↦ ?_) fun y hy1 hyN ↦ ?_
  · rcases x with i | ⟨⟨bE, bF, j, i⟩ | ⟨j, i⟩⟩
    · have := i.isLt; dsimp [labelDispatch, baseSeq]; exact ⟨by omega, by nlinarith⟩
    · have hj := j.isLt; have hjr := revZero_lt j; cases bE <;> cases bF <;>
        dsimp [labelDispatch, crossDispatch, oddTop1, oddBot1, oddTop2, oddBot2, vec_b] <;>
        first | (have := vec_a_bounds (r := r) (Q := j.val + 1) (by omega) (by omega) i
                 exact ⟨by omega, by nlinarith⟩)
              | (have := diag_A_bounds (r := r) (Q := revZero j + 1) (by omega) (by omega) i
                 exact ⟨by omega, by nlinarith⟩)
              | (have := diag_B_bounds j i; exact ⟨by omega, by nlinarith⟩)
    · have := diag_B_bounds j i; dsimp [labelDispatch, oddFib, oddBot2]
      exact ⟨by omega, by nlinarith⟩
  · by_cases hy_m : y ≤ m
    · exact ⟨.inl ⟨y - 1, by omega⟩, by dsimp [labelDispatch, baseSeq]; omega⟩
    by_cases hy_a : y ≤ (r + 1) * m
    · obtain ⟨qv, i₀, hqv, hi₀⟩ :=
        exists_shifted_vec_a (m := m) (r := r) (A := 0) (y := y) hm (by omega) (by nlinarith)
      exact ⟨.inr (.inl (false, false, ⟨qv, hqv⟩, i₀)), (zero_add _).symm.trans hi₀⟩
    by_cases hy_Ab : y ≤ (3 * r + 1) * m
    · obtain ⟨qv, d, hqv, hd1, hd2, rfl⟩ := exists_Ab_offset hm (by omega) hy_Ab
      let j : Fin r := (⟨qv, hqv⟩ : Fin r).rev
      have hj_rev : revZero j + 1 = qv + 1 := by dsimp [j]; rw [revZero_rev]
      by_cases hpar : d % 2 = 1
      · obtain ⟨i₀, hi₀⟩ := exists_diag_A_odd_offset (m := m) (r := r) (qv := qv) hd1 hd2 hpar
        exact ⟨.inr (.inl (true, false, j, i₀)), by
          dsimp [labelDispatch, crossDispatch, oddBot1]; rwa [hj_rev]⟩
      · obtain ⟨i₀, hi₀⟩ := exists_diag_A_odd_offset (m := m) (r := r) (qv := qv) (d := d - 1)
          (by omega) (by omega) (by omega)
        exact ⟨.inr (.inl (false, true, j, i₀)), by
          dsimp [labelDispatch, crossDispatch, oddTop2, vec_b]; rw [hj_rev, hi₀]; omega⟩
    by_cases hy_B : y ≤ (4 * r + 1) * m
    · obtain ⟨qv, i₀, hqv, hi₀⟩ := exists_shifted_vec_a (m := m) (r := r)
        (A := 3 * r * m) (y := y) hm (by nlinarith) (by nlinarith)
      exact ⟨.inr (.inl (true, true, ⟨qv, hqv⟩, i₀)), hi₀⟩
    obtain ⟨qv, i₀, hqv, hi₀⟩ := exists_shifted_vec_a (m := m) (r := r)
      (A := 4 * r * m) (y := y) hm (by nlinarith) (by nlinarith)
    exact ⟨.inr (.inr (⟨qv, hqv⟩, i₀)),
      by dsimp [labelDispatch, oddFib, oddBot2, diag_B]; nlinarith⟩
private lemma bijOn_evenFamily {m r : ℕ} (hm : 1 ≤ m) (hr2 : 2 ≤ r) :
    Set.BijOn (labelDispatch (baseSeq (m := m))
      (evenTop1 m r) (evenBot1 m r) (evenTop2 m r) (evenBot2 m r) (evenFib m r))
      Set.univ (Set.Icc 1 ((5 * r + 1) * m)) := by
  refine bijOn_Icc_of_mapsTo_of_surj (card_dispatch_domain r m) (fun x ↦ ?_) fun y hy1 hyN ↦ ?_
  · rcases x with i | ⟨⟨bE, bF, j, i⟩ | ⟨j, i⟩⟩
    · have := i.isLt; dsimp [labelDispatch, baseSeq]; exact ⟨by omega, by nlinarith⟩
    · have hj := j.isLt; have hjr := revZero_lt j; cases bE <;> cases bF <;>
        dsimp [labelDispatch, crossDispatch, evenTop1, evenBot1, evenTop2, evenBot2, vec_b] <;>
        split_ifs <;> first
        | (have := vec_a_bounds (r := r) (Q := 1) (by omega) (by omega) i.rev
           exact ⟨by omega, by nlinarith⟩)
        | (have := diag_A_bounds (r := r) (Q := 1) (by omega) (by omega) i.rev
           exact ⟨by omega, by nlinarith⟩)
        | (have := vec_a_bounds (r := r) (Q := j.val + 1) (by omega) (by omega) i
           exact ⟨by omega, by nlinarith⟩)
        | (have := diag_A_bounds (r := r) (Q := r) (by omega) le_rfl i
           exact ⟨by omega, by nlinarith⟩)
        | (have := diag_A_bounds (r := r) (Q := revZero j + 1) (by omega) (by omega) i.rev
           exact ⟨by omega, by nlinarith⟩)
        | (have := vec_a_bounds (r := r) (Q := r) (by omega) le_rfl i
           exact ⟨by omega, by nlinarith⟩)
        | (have := diag_B_bounds j i.rev; exact ⟨by omega, by nlinarith⟩)
        | (have := diag_B_bounds j i; exact ⟨by omega, by nlinarith⟩)
    · dsimp [labelDispatch, evenFib, evenBot2]
      split_ifs <;> [have := diag_B_bounds j i.rev; have := diag_B_bounds j i] <;>
        exact ⟨by omega, by nlinarith⟩
  · by_cases hy_m : y ≤ m
    · exact ⟨.inl ⟨y - 1, by omega⟩, by dsimp [labelDispatch, baseSeq]; omega⟩
    by_cases hy_a : y ≤ (r + 1) * m
    · obtain ⟨qv, i₀, hqv, hi₀⟩ :=
        exists_shifted_vec_a (m := m) (r := r) (A := 0) (y := y) hm (by omega) (by nlinarith)
      rw [zero_add] at hi₀; by_cases hq0 : qv = 0
      · exact ⟨.inr (.inl (false, false, ⟨0, by omega⟩, i₀.rev)), by
          dsimp [labelDispatch, crossDispatch, evenTop1]; rw [Fin.rev_rev]; rwa [hq0] at hi₀⟩
      by_cases hqr : qv + 1 = r
      · exact ⟨.inr (.inl (true, false, ⟨qv, hqv⟩, i₀)), by
          dsimp [labelDispatch, crossDispatch, evenBot1]
          simp only [hq0, hqr, ↓reduceIte]; rwa [← hqr]⟩
      exact ⟨.inr (.inl (false, false, ⟨qv, hqv⟩, i₀)), by
        dsimp [labelDispatch, crossDispatch, evenTop1]; simp only [hq0, hqr, ↓reduceIte, hi₀]⟩
    by_cases hy_Ab : y ≤ (3 * r + 1) * m
    · obtain ⟨qv, d, hqv, hd1, hd2, rfl⟩ := exists_Ab_offset hm (by omega) hy_Ab
      by_cases hpar : d % 2 = 1
      · obtain ⟨i₀, hi₀⟩ := exists_diag_A_odd_offset (m := m) (r := r) (qv := qv) hd1 hd2 hpar
        by_cases hq0 : qv = 0
        · exact ⟨.inr (.inl (false, false, ⟨r - 1, by omega⟩, i₀.rev)), by
            dsimp [labelDispatch, crossDispatch, evenTop1]
            simp only [show r - 1 ≠ 0 by omega, show r - 1 + 1 = r by omega, ↓reduceIte]
            rw [Fin.rev_rev]; exact (congrArg (fun Q ↦ diag_A m r Q i₀) (by omega)).trans hi₀⟩
        by_cases hqr : qv + 1 = r
        · exact ⟨.inr (.inl (true, false, ⟨0, by omega⟩, i₀)),
            (congrArg (fun Q ↦ diag_A m r Q i₀) hqr.symm).trans hi₀⟩
        let j : Fin r := (⟨qv, hqv⟩ : Fin r).rev; have := add_revZero (⟨qv, hqv⟩ : Fin r)
        exact ⟨.inr (.inl (true, false, j, i₀.rev)), by
          dsimp [labelDispatch, crossDispatch, evenBot1]
          simp only [show j.val ≠ 0 by dsimp [j]; omega, show j.val + 1 ≠ r by dsimp [j]; omega,
            ↓reduceIte]
          rw [Fin.rev_rev]; dsimp [j]; rw [revZero_rev]; exact hi₀⟩
      · obtain ⟨i₀, hi₀⟩ := exists_diag_A_odd_offset (m := m) (r := r) (qv := qv) (d := d - 1)
          (by omega) (by omega) (by omega)
        by_cases hqr : qv + 1 = r
        · exact ⟨.inr (.inl (false, true, ⟨0, by omega⟩, i₀)), by
            dsimp [labelDispatch, crossDispatch, evenTop2, vec_b]
            rw [(congrArg (fun Q ↦ diag_A m r Q i₀) hqr.symm).trans hi₀]; omega⟩
        let j : Fin r := (⟨qv, hqv⟩ : Fin r).rev; have := add_revZero (⟨qv, hqv⟩ : Fin r)
        exact ⟨.inr (.inl (false, true, j, i₀.rev)), by
          dsimp [labelDispatch, crossDispatch, evenTop2, vec_b]
          simp only [show j.val ≠ 0 by dsimp [j]; omega, ↓reduceIte]
          rw [Fin.rev_rev]; dsimp [j]; rw [revZero_rev, hi₀]; omega⟩
    by_cases hy_B : y ≤ (4 * r + 1) * m
    · obtain ⟨qv, i₀, hqv, hi₀⟩ := exists_shifted_vec_a (m := m) (r := r)
        (A := 3 * r * m) (y := y) hm (by nlinarith) (by nlinarith)
      by_cases hq0 : qv = 0
      · exact ⟨.inr (.inl (true, true, ⟨0, by omega⟩, i₀.rev)), by
          dsimp [labelDispatch, crossDispatch, evenBot2, diag_B]
          rw [Fin.rev_rev]; subst hq0; exact hi₀⟩
      exact ⟨.inr (.inl (true, true, ⟨qv, hqv⟩, i₀)), by
        dsimp [labelDispatch, crossDispatch, evenBot2, diag_B]; simp [hq0, hi₀]⟩
    obtain ⟨qv, i₀, hqv, hi₀⟩ := exists_shifted_vec_a (m := m) (r := r)
      (A := 4 * r * m) (y := y) hm (by nlinarith) (by nlinarith)
    by_cases hq0 : qv = 0
    · exact ⟨.inr (.inr (⟨0, by omega⟩, i₀.rev)), by
        dsimp [labelDispatch, evenFib, evenBot2, diag_B]; rw [Fin.rev_rev]; subst hq0; nlinarith⟩
    exact ⟨.inr (.inr (⟨qv, hqv⟩, i₀)), by
      dsimp [labelDispatch, evenFib, evenBot2, diag_B]; simp only [hq0, ↓reduceIte]; nlinarith⟩
private lemma bijOn_paperFamily {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    Set.BijOn (labelDispatch (baseSeq (m := m))
      (paperTop1 m r) (paperBot1 m r) (paperTop2 m r) (paperBot2 m r) (paperFib m r))
      Set.univ (Set.Icc 1 ((5 * r + 1) * m)) := by
  by_cases hr1 : r % 2 = 1
  · convert bijOn_oddFamily (r := r) hm using 1; ext x
    rcases x with i | ⟨⟨bE, bF, j, i⟩ | ⟨j, i⟩⟩ <;> [rfl; cases bE <;> cases bF; skip] <;>
      simp [labelDispatch, crossDispatch, paperTop1, paperBot1, paperTop2, paperBot2, paperFib, hr1]
  · convert bijOn_evenFamily hm (by omega : 2 ≤ r) using 1; ext x
    rcases x with i | ⟨⟨bE, bF, j, i⟩ | ⟨j, i⟩⟩ <;> [rfl; cases bE <;> cases bF; skip] <;>
      simp [labelDispatch, crossDispatch, paperTop1, paperBot1, paperTop2, paperBot2, paperFib, hr1]

/-! ### 3. Fiber Vertex Weights and Base Column Sums -/

private lemma odd_fiber1_sum {m r : ℕ} (hr : r % 2 = 1) (j : Fin r) (i : Fin m) :
    oddTop1 m r j i + oddBot1 m r j i + oddFib m r j i = (7 * r + 3) * m + 1 := by
  have := add_revZero j; have := add_revZero i
  dsimp [oddTop1, oddBot1, oddFib, oddBot2, diag_B, vec_a, diag_A]
  by_cases hj2 : (j.val + 1) % 2 = 1 <;>
    [simp only [hj2, show (revZero j + 1) % 2 = 1 by omega, ↓reduceIte];
     simp only [hj2, show ¬ (revZero j + 1) % 2 = 1 by omega, ↓reduceIte]] <;> nlinarith
private lemma odd_fiber2_sum {m r : ℕ} (hr : r % 2 = 1) (j : Fin r) (i : Fin m) :
    oddTop2 m r j i + oddBot2 m r j i + oddFib m r j i = (10 * r + 3) * m + 2 := by
  have h1 := odd_fiber1_sum hr j i
  dsimp [oddTop2, vec_b, oddBot1, oddBot2, diag_B, oddTop1] at h1 ⊢; nlinarith
private lemma even_fiber1_sum {m r : ℕ} (hr : r % 2 = 0) (j : Fin r) (i : Fin m) :
    evenTop1 m r j i + evenBot1 m r j i + evenFib m r j i = (7 * r + 3) * m + 1 := by
  have := add_revZero j; have := add_revZero i; have hrev : m - (i.val + 1) = revZero i := by omega
  obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ + 2 := ⟨r - 2, by have := j.isLt; omega⟩
  have hre : ¬ (r₀ + 2) % 2 = 1 := by omega
  dsimp [evenTop1, evenBot1, evenFib, evenBot2, diag_B, vec_a, diag_A]
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceIte, hre, hrev]; nlinarith
  · simp only [hj0, ↓reduceIte]; by_cases hjr : j.val + 1 = r₀ + 2
    · simp only [hjr, ↓reduceIte, hre]; rw [revZero_rev]; nlinarith
    · simp only [hjr, ↓reduceIte]; rw [revZero_rev]
      by_cases hj2 : (j.val + 1) % 2 = 1 <;>
        [simp only [hj2, show ¬ (revZero j + 1) % 2 = 1 by omega, ↓reduceIte, hrev];
         simp only [hj2, show (revZero j + 1) % 2 = 1 by omega, ↓reduceIte]] <;> nlinarith
private lemma even_fiber2_sum {m r : ℕ} (hr : r % 2 = 0) (j : Fin r) (i : Fin m) :
    evenTop2 m r j i + evenBot2 m r j i + evenFib m r j i = (10 * r + 3) * m + 2 := by
  have := add_revZero j; have := add_revZero i; have hrev : m - (i.val + 1) = revZero i := by omega
  obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ + 2 := ⟨r - 2, by have := j.isLt; omega⟩
  have hre : ¬ (r₀ + 2) % 2 = 1 := by omega
  dsimp [evenTop2, evenFib, evenBot2, vec_b, diag_A, diag_B, vec_a]
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceIte, hre]; rw [hrev]; nlinarith
  simp only [hj0, ↓reduceIte]; rw [revZero_rev]
  by_cases hj2 : (j.val + 1) % 2 = 1 <;>
    [simp only [hj2, show ¬ (revZero j + 1) % 2 = 1 by omega, ↓reduceIte, hrev];
     simp only [hj2, show (revZero j + 1) % 2 = 1 by omega, ↓reduceIte]] <;> nlinarith
private lemma paper_fiber1_sum {m r : ℕ} (j : Fin r) (i : Fin m) :
    paperTop1 m r j i + paperBot1 m r j i + paperFib m r j i = (7 * r + 3) * m + 1 := by
  dsimp [paperTop1, paperBot1, paperFib]
  split_ifs with h <;> [exact odd_fiber1_sum h j i; exact even_fiber1_sum (by omega) j i]
private lemma paper_fiber2_sum {m r : ℕ} (j : Fin r) (i : Fin m) :
    paperTop2 m r j i + paperBot2 m r j i + paperFib m r j i = (10 * r + 3) * m + 2 := by
  dsimp [paperTop2, paperBot2, paperFib]
  split_ifs with h <;> [exact odd_fiber2_sum h j i; exact even_fiber2_sum (by omega) j i]
private lemma sum_vec_a_odd {m : ℕ} (i : Fin m) :
    ∀ t : ℕ, ∑ j : Fin (2 * t + 1), vec_a m (j.val + 1) i =
      (i.val + 1) + (2 * t ^ 2 + 4 * t + 1) * m + t
  | 0 => by rw [Fin.sum_univ_one]; dsimp [vec_a]; ring
  | t + 1 => by
    have := add_revZero i; have ih := sum_vec_a_odd i t
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by omega, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
    dsimp [vec_a]; split_ifs <;> first | omega | nlinarith
private lemma sum_diag_A_odd_aux {m : ℕ} (r : ℕ) (i : Fin m) :
    ∀ t : ℕ, ∑ q : Fin (2 * t + 1), diag_A m r (q.val + 1) i =
      ((2 * t + 1) * r + 4 * t ^ 2 + 6 * t + 1) * m + (2 * revZero i + 1)
  | 0 => by rw [Fin.sum_univ_one]; dsimp [diag_A]; ring
  | t + 1 => by
    have := add_revZero i; have ih := sum_diag_A_odd_aux r i t
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by omega, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
    dsimp [diag_A]; split_ifs <;> first | omega | nlinarith
private lemma paperOddBotColSum_eq {m t : ℕ} (i : Fin m) :
    baseSeq i + ∑ j : Fin (2 * t + 1),
        (paperBot1 m (2 * t + 1) j i + paperBot2 m (2 * t + 1) j i) =
      (22 * t ^ 2 + 26 * t + 8) * m + (t + 1) := by
  have := add_revZero i; have hodd : (2 * t + 1) % 2 = 1 := by omega
  simp_rw [paperBot1, paperBot2]; simp only [hodd, ↓reduceIte]; rw [Finset.sum_add_distrib]
  have hs1 : (∑ j : Fin (2 * t + 1), oddBot1 m (2 * t + 1) j i) =
      ∑ q : Fin (2 * t + 1), diag_A m (2 * t + 1) (q.val + 1) i := by
    rw [← Equiv.sum_comp Fin.revPerm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp [oddBot1]; rw [show Fin.revPerm q = q.rev from rfl, revZero_rev]
  dsimp [oddBot2, diag_B, baseSeq]
  rw [hs1, sum_diag_A_odd_aux, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, sum_vec_a_odd]; nlinarith
private lemma paperOddTopColSum_eq {m t : ℕ} (i : Fin m) :
    baseSeq i + ∑ j : Fin (2 * t + 1),
        (paperTop1 m (2 * t + 1) j i + paperTop2 m (2 * t + 1) j i) =
      (10 * t ^ 2 + 14 * t + 5) * m + (3 * t + 2) := by
  have := add_revZero i; have hodd : (2 * t + 1) % 2 = 1 := by omega
  simp_rw [paperTop1, paperTop2]; simp only [hodd, ↓reduceIte]; rw [Finset.sum_add_distrib]
  have hs2 : (∑ j : Fin (2 * t + 1), oddTop2 m (2 * t + 1) j i) =
      (∑ q : Fin (2 * t + 1), diag_A m (2 * t + 1) (q.val + 1) i) + (2 * t + 1) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    simp_rw [show ∀ q : Fin (2 * t + 1),
        oddTop2 m (2 * t + 1) (Fin.revPerm q) i = diag_A m (2 * t + 1) (q.val + 1) i + 1
      from fun q ↦ by dsimp [oddTop2, vec_b]; rw [show Fin.revPerm q = q.rev from rfl, revZero_rev],
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  dsimp [oddTop1, baseSeq]; rw [sum_vec_a_odd, hs2, sum_diag_A_odd_aux]; nlinarith
private lemma sum_middle_diag_A {m : ℕ} (r : ℕ) (i : Fin m) :
    ∀ h : ℕ, ∑ s : Fin (2 * h), diag_A m r (s.val + 2) i.rev = (2 * h * r + 4 * h ^ 2 + 6 * h) * m
  | 0 => by simp
  | h + 1 => by
    have := add_revZero i; have hrev : m - (i.val + 1) = revZero i := by omega
    rw [show 2 * (h + 1) = 2 * h + 1 + 1 by omega, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]; rw [sum_middle_diag_A r i h]
    dsimp [diag_A]; rw [revZero_rev]
    simp only [show ¬ (2 * h + 2) % 2 = 1 by omega, show (2 * h + 1 + 2) % 2 = 1 by omega,
      ↓reduceIte, hrev]; nlinarith
private lemma sum_middle_vec_a {m : ℕ} (i : Fin m) :
    ∀ h : ℕ, ∑ s : Fin (2 * h), vec_a m (s.val + 2) i = (2 * h ^ 2 + 4 * h) * m + h
  | 0 => by simp
  | h + 1 => by
    have := add_revZero i; have ih := sum_middle_vec_a i h
    rw [show 2 * (h + 1) = 2 * h + 1 + 1 by omega, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; dsimp [vec_a]
    split_ifs <;> first | omega | nlinarith
private lemma sum_evenBot1_eq {m h : ℕ} (i : Fin m) :
    ∑ j : Fin (2 * (h + 1)), evenBot1 m (2 * (h + 1)) j i =
      (8 * h ^ 2 + 18 * h + 7) * m + 2 * i.val + revZero i + 2 := by
  rw [show 2 * (h + 1) = (2 * h + 1) + 1 by omega, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hev : ¬ (2 * h + 2) % 2 = 1 := by omega
  have hmid : (∑ s : Fin (2 * h), evenBot1 m (2 * h + 2) s.castSucc.succ i) =
      ∑ q : Fin (2 * h), diag_A m (2 * h + 2) (q.val + 2) i.rev := by
    rw [← Equiv.sum_comp Fin.revPerm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hq := add_revZero q; have := revZero_lt q
    have hl : ((Fin.revPerm q).castSucc.succ : Fin (2 * h + 2)).val + 1 ≠ 2 * h + 2 := by
      simp; omega
    dsimp [evenBot1]; split_ifs with hl'
    · exact absurd hl' hl
    · congr 1; simp [revZero]; omega
  change (evenBot1 m (2 * h + 2) 0 i +
    ∑ s : Fin (2 * h), evenBot1 m (2 * h + 2) s.castSucc.succ i) +
    evenBot1 m (2 * h + 2) (Fin.last (2 * h + 1)) i = _
  rw [hmid, sum_middle_diag_A]; dsimp [evenBot1, diag_A, vec_a]; simp only [hev, ↓reduceIte]
  nlinarith
private lemma sum_evenBot2_eq {m h : ℕ} (i : Fin m) :
    ∑ j : Fin (2 * (h + 1)), evenBot2 m (2 * (h + 1)) j i =
      (14 * h ^ 2 + 30 * h + 15) * m + h + 2 * (revZero i + 1) := by
  have := add_revZero i; have hrev : m - (i.val + 1) = revZero i := by omega
  rw [show 2 * (h + 1) = (2 * h + 1) + 1 by omega, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hmid : (∑ s : Fin (2 * h), evenBot2 m (2 * h + 2) s.castSucc.succ i) =
      (2 * h) * (3 * (2 * h + 2) * m) + ∑ s : Fin (2 * h), vec_a m (s.val + 2) i := by
    simp_rw [show ∀ s : Fin (2 * h), evenBot2 m (2 * h + 2) s.castSucc.succ i =
        3 * (2 * h + 2) * m + vec_a m (s.val + 2) i from fun _ ↦ rfl,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  change (evenBot2 m (2 * h + 2) 0 i +
    ∑ s : Fin (2 * h), evenBot2 m (2 * h + 2) s.castSucc.succ i) +
    evenBot2 m (2 * h + 2) (Fin.last (2 * h + 1)) i = _
  rw [hmid, sum_middle_vec_a]; dsimp [evenBot2, diag_B, vec_a]
  simp only [show ¬ (2 * h + 1 + 1) % 2 = 1 by omega, ↓reduceIte, hrev]; nlinarith
private lemma paperEvenBotColSum_eq {m h : ℕ} (i : Fin m) :
    baseSeq i + ∑ j : Fin (2 * (h + 1)),
        (paperBot1 m (2 * (h + 1)) j i + paperBot2 m (2 * (h + 1)) j i) =
      (22 * h ^ 2 + 48 * h + 25) * m + (h + 2) := by
  have := add_revZero i; have hr_ev : ¬ (2 * (h + 1)) % 2 = 1 := by omega
  simp only [paperBot1, paperBot2, hr_ev, ↓reduceIte]
  rw [Finset.sum_add_distrib, sum_evenBot1_eq, sum_evenBot2_eq]; dsimp [baseSeq]; nlinarith
private lemma paperEvenTopColSum_eq {m h : ℕ} (i : Fin m) :
    baseSeq i + ∑ j : Fin (2 * (h + 1)),
        (paperTop1 m (2 * (h + 1)) j i + paperTop2 m (2 * (h + 1)) j i) =
      6 * (i.val + 1) + ((10 * h ^ 2 + 24 * h + 13) * m + 3 * h) := by
  have := add_revZero i; let r := 2 * (h + 1); have hr_ev : ¬ r % 2 = 1 := by dsimp [r]; omega
  have ht1 : (∑ j : Fin r, (paperTop1 m r j i + paperTop2 m r j i)) =
      ∑ j : Fin r, (evenTop1 m r j i + evenTop2 m r j i) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [paperTop1, paperTop2, hr_ev]
  change baseSeq i + ∑ j : Fin r, (paperTop1 m r j i + paperTop2 m r j i) = _; rw [ht1]
  have hfib : (∑ j : Fin r, evenFib m r j i) =
      (18 * h ^ 2 + 38 * h + 19) * m + h + 2 * (revZero i + 1) := by
    dsimp [evenFib, r]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      sum_evenBot2_eq]; nlinarith
  have htot : (∑ j : Fin r, (evenTop1 m r j i + evenTop2 m r j i)) +
      (∑ j : Fin r, (evenBot1 m r j i + evenBot2 m r j i)) + 2 * (∑ j : Fin r, evenFib m r j i) =
      r * (((7 * r + 3) * m + 1) + ((10 * r + 3) * m + 2)) := by
    have hpt (j : Fin r) : (evenTop1 m r j i + evenTop2 m r j i) +
        (evenBot1 m r j i + evenBot2 m r j i) + 2 * evenFib m r j i =
        ((7 * r + 3) * m + 1) + ((10 * r + 3) * m + 2) := by
      have := even_fiber1_sum (m := m) (r := r) (by dsimp [r]; omega) j i
      have := even_fiber2_sum (m := m) (r := r) (by dsimp [r]; omega) j i; omega
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hbot := paperEvenBotColSum_eq (m := m) (h := h) i
  have hr_not : ¬ (2 * (h + 1)) % 2 = 1 := by omega
  simp only [paperBot1, paperBot2, hr_not, ↓reduceIte] at hbot
  dsimp [baseSeq, r] at hbot htot hfib ⊢; nlinarith
private lemma sum_shifted_six_mul_add_const (s : ℕ) : ∀ (n C : ℕ),
    ∑ j : Fin n, (6 * (s + j.val + 1) + C) = 3 * n * (2 * s + n + 1) + n * C
  | 0, _ => by simp
  | n + 1, C => by
    rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]
    rw [sum_shifted_six_mul_add_const s n C]; ring
private lemma sum_six_mul_add_const (n C : ℕ) :
    ∑ i : Fin n, (6 * (i.val + 1) + C) = 3 * n * (n + 1) + n * C := by
  simpa using sum_shifted_six_mul_add_const 0 n C
private lemma localAntimagicChromaticNumber_le_of_finset {W : Type*}
    {H : SimpleGraph W} [Finite H.edgeSet] {f : H.EdgeLabeling ℕ}
    (hf : H.IsLocalAntimagicLabeling f) (S : Finset ℕ) {n : ℕ} (hcard : S.card ≤ n)
    (hmem : ∀ x : W, H.inducedWeight f x ∈ S) : H.localAntimagicChromaticNumber ≤ n :=
  (localAntimagicChromaticNumber_le_of_isLocalAntimagicLabeling hf).trans <| by
    exact_mod_cast ((Set.ncard_le_ncard (fun y hy ↦ by obtain ⟨x, rfl⟩ := hy; exact hmem x)
      S.finite_toSet).trans_eq (Set.ncard_coe_finset S)).trans hcard
private lemma odd_wv_ne_two_T {t m : ℕ} : (22 * t ^ 2 + 26 * t + 8) * m + (t + 1) ≠
    2 * ((10 * t ^ 2 + 14 * t + 5) * m + (3 * t + 2)) := by
  intro heq; rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ 5 ≤ t) with
    rfl | rfl | rfl | rfl | rfl | ht5 <;> try omega
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 5 := ⟨t - 5, by omega⟩
  rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | hm2 <;> [omega; nlinarith; skip]
  obtain ⟨v, rfl⟩ : ∃ v, m = v + 2 := ⟨m - 2, by omega⟩
  have hle : 2 * (u + 5) + 2 ≤ 2 * (u + 5) ^ 2 := by nlinarith
  have h1 : 5 * (u + 5) + 3 < 2 * (2 * (u + 5) ^ 2 - 2 * (u + 5) - 2) := by zify [hle]; nlinarith
  have h2 : 2 * (2 * (u + 5) ^ 2 - 2 * (u + 5) - 2) ≤
      (2 * (u + 5) ^ 2 - 2 * (u + 5) - 2) * (v + 2) :=
    (Nat.mul_comm 2 _).le.trans (Nat.mul_le_mul_left _ (by omega : 2 ≤ v + 2))
  have h3 : (2 * (u + 5) ^ 2 - 2 * (u + 5) - 2) * (v + 2) = 5 * (u + 5) + 3 := by
    zify [hle] at heq ⊢; nlinarith
  omega
private lemma odd_wv_ne_u1_u2 {t m : ℕ} (hm : 1 ≤ m) :
    let wv := (22 * t ^ 2 + 26 * t + 8) * m + (t + 1)
    wv ≠ (7 * (2 * t + 1) + 3) * m + 1 ∧ wv ≠ (10 * (2 * t + 1) + 3) * m + 2 := by
  intro wv; rcases Nat.eq_zero_or_pos t with rfl | ht
  · dsimp [wv]; constructor <;> omega
  · have : (10 * (2 * t + 1) + 3) * m + 2 < wv := by dsimp [wv]; nlinarith
    have : (7 * (2 * t + 1) + 3) * m + 1 < (10 * (2 * t + 1) + 3) * m + 2 := by nlinarith
    exact ⟨by omega, by omega⟩
private lemma odd_wv_gt_u2_of_pos {t m : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) :
    (10 * (2 * t + 1) + 3) * m + 2 < (22 * t ^ 2 + 26 * t + 8) * m + (t + 1) := by nlinarith
private lemma odd_k_T_ne_u1_u2 {t m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    let T := (10 * t ^ 2 + 14 * t + 5) * m + (3 * t + 2)
    k * T ≠ (7 * (2 * t + 1) + 3) * m + 1 ∧ k * T ≠ (10 * (2 * t + 1) + 3) * m + 2 := by
  intro T; have h1 : (7 * (2 * t + 1) + 3) * m + 1 < 3 * T := by dsimp [T]; nlinarith
  have h2 : (10 * (2 * t + 1) + 3) * m + 2 < 3 * T := by dsimp [T]; nlinarith
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3 <;>
      [ (dsimp [T]; constructor <;> omega); (dsimp [T]; constructor <;> omega);
        (have := Nat.mul_le_mul_right T hk3; constructor <;> omega) ]
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    have hu1 : (7 * (2 * (u + 1) + 1) + 3) * m + 1 < T := by
      have : 7 * (2 * (u + 1) + 1) + 3 ≤ 10 * (u + 1) ^ 2 + 14 * (u + 1) + 5 := by nlinarith
      have := Nat.mul_le_mul_right m this; dsimp [T]; omega
    have hu2 : (10 * (2 * (u + 1) + 1) + 3) * m + 2 < 2 * T := by dsimp [T]; nlinarith
    have hkT : T ≤ k * T := Nat.le_mul_of_pos_left T hk; refine ⟨by omega, ?_⟩
    rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
    · rcases Nat.eq_zero_or_pos u with rfl | hu <;>
        [ (dsimp [T]; omega);
          (obtain ⟨w, rfl⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
           have hmul : (10 * (2 * (w + 1 + 1) + 1) + 3) * m + 2 < T := by
             have : 10 * (2 * (w + 1 + 1) + 1) + 3 ≤ 10 * (w + 1 + 1) ^ 2 + 14 * (w + 1 + 1) + 5 :=
               by nlinarith
             have := Nat.mul_le_mul_right m this; dsimp [T]; omega
           rw [one_mul]; omega) ]
    · have := Nat.mul_le_mul_right T hk2; omega
private lemma even_u1_u2_wv_C {h m : ℕ} (hm : 1 ≤ m) :
    let u1 := (7 * (2 * (h + 1)) + 3) * m + 1; let u2 := (10 * (2 * (h + 1)) + 3) * m + 2
    let C := (10 * h ^ 2 + 24 * h + 13) * m + 3 * h
    let wv := (22 * h ^ 2 + 48 * h + 25) * m + (h + 2)
    u1 < u2 ∧ u2 < wv ∧ u2 < 2 * C ∧ wv < 3 * C ∧ C < wv :=
  ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-! ### 4. Star Edge-Corona $S_k \diamond r K_2$, $K_2$ Specialization, and Appendix B Example -/

private def starMatchingEdges (k : ℕ) :
    MatchingOrientedEdges (starGraph (none : Option (Fin k))) k where
  src _ := none; dst i := some i; adj _ := by simp
  bijective_mkEdge := ⟨fun i₁ i₂ h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Option.some.inj h2
      · exact absurd h1 (Option.some_ne_none _).symm,
    fun ⟨q, hq⟩ ↦ by
      induction q using Sym2.ind with | _ a b =>
      have hab := (starGraph (none : Option (Fin k))).mem_edgeSet.mp hq
      rcases a with _ | i <;> rcases b with _ | j <;> try (exfalso; simp at hab; done)
      · exact ⟨j, rfl⟩
      · exact ⟨i, Subtype.ext Sym2.eq_swap⟩⟩

/-- Vertex cardinality (order) of $S_k \diamond r K_2$: $2kr + k + 1$. -/
theorem natCard_vertex_starGraph_edgeCorona_matching (k r : ℕ) : Nat.card (Option (Fin k) ⊕
      ((starGraph (none : Option (Fin k))).edgeSet × (Σ _ : Fin r, Fin 2))) =
      2 * k * r + k + 1 := by
  rw [natCard_vertex_edgeCorona, (starMatchingEdges k).ncard_edgeSet, Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]; ring

/-- Edge cardinality (size) of $S_k \diamond r K_2$: $(5r + 1)k$. -/
theorem ncard_edgeSet_starGraph_edgeCorona_matching (k r : ℕ) :
    ((starGraph (none : Option (Fin k))).edgeCorona
      (sigmaGraph (fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin 2))))).edgeSet.ncard = (5 * r + 1) * k :=
  (starMatchingEdges k).ncard_corona_edgeSet r

/-- The block-matrix edge labeling of $S_k \diamond r K_2$ constructed from the vectors
$\boldsymbol{a}_0, \boldsymbol{a}_j, \boldsymbol{b}_j$ and diagonal matrices
$\boldsymbol{A}_j, \boldsymbol{B}_j, \boldsymbol{B}_{r+j}$ and their even-$r$ modifications. -/
noncomputable def paperStarEdgeCoronaMatchingLabeling (k r : ℕ) :
    ((starGraph (none : Option (Fin k))).edgeCorona
      (sigmaGraph (fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin 2))))).EdgeLabeling ℕ :=
  (starMatchingEdges k).mkLabeling baseSeq
    (paperTop1 k r) (paperBot1 k r) (paperTop2 k r) (paperBot2 k r) (paperFib k r)

private lemma inducedWeight_paperStarMatching_inr_zero {k r : ℕ}
    (e : (starGraph (none : Option (Fin k))).edgeSet) (j : Fin r) :
    ((starGraph (none : Option (Fin k))).edgeCorona (rK2 r)).inducedWeight
        (paperStarEdgeCoronaMatchingLabeling k r) (.inr (e, ⟨j, 0⟩)) = (7 * r + 3) * k + 1 :=
  let ⟨i, _, hw⟩ := (starMatchingEdges k).inducedWeight_inr baseSeq
    (paperTop1 k r) (paperBot1 k r) (paperTop2 k r) (paperBot2 k r) (paperFib k r) e j 0
  hw.trans (by simp [paper_fiber1_sum])
private lemma inducedWeight_paperStarMatching_inr_one {k r : ℕ}
    (e : (starGraph (none : Option (Fin k))).edgeSet) (j : Fin r) :
    ((starGraph (none : Option (Fin k))).edgeCorona (rK2 r)).inducedWeight
        (paperStarEdgeCoronaMatchingLabeling k r) (.inr (e, ⟨j, 1⟩)) = (10 * r + 3) * k + 2 :=
  let ⟨i, _, hw⟩ := (starMatchingEdges k).inducedWeight_inr baseSeq
    (paperTop1 k r) (paperBot1 k r) (paperTop2 k r) (paperBot2 k r) (paperFib k r) e j 1
  hw.trans (by simp [paper_fiber2_sum])
private lemma inducedWeight_paperStarMatching_center_odd (k t : ℕ) :
    ((starGraph (none : Option (Fin k))).edgeCorona (rK2 (2 * t + 1))).inducedWeight
        (paperStarEdgeCoronaMatchingLabeling k (2 * t + 1)) (.inl none) =
      k * ((10 * t ^ 2 + 14 * t + 5) * k + (3 * t + 2)) := by
  rw [paperStarEdgeCoronaMatchingLabeling, (starMatchingEdges k).inducedWeight_inl]
  simp only [starMatchingEdges, ↓reduceIte, reduceCtorEq, Finset.sum_const_zero, add_zero]
  simp_rw [paperOddTopColSum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
private lemma inducedWeight_paperStarMatching_leaf_odd (k t : ℕ) (i : Fin k) :
    ((starGraph (none : Option (Fin k))).edgeCorona (rK2 (2 * t + 1))).inducedWeight
        (paperStarEdgeCoronaMatchingLabeling k (2 * t + 1)) (.inl (some i)) =
      (22 * t ^ 2 + 26 * t + 8) * k + (t + 1) := by
  rw [paperStarEdgeCoronaMatchingLabeling, (starMatchingEdges k).inducedWeight_inl]
  simp [starMatchingEdges, paperOddBotColSum_eq]
private lemma inducedWeight_paperStarMatching_center_even (k h : ℕ) :
    ((starGraph (none : Option (Fin k))).edgeCorona (rK2 (2 * (h + 1)))).inducedWeight
        (paperStarEdgeCoronaMatchingLabeling k (2 * (h + 1))) (.inl none) =
      3 * k * (k + 1) + k * ((10 * h ^ 2 + 24 * h + 13) * k + 3 * h) := by
  rw [paperStarEdgeCoronaMatchingLabeling, (starMatchingEdges k).inducedWeight_inl]
  simp only [starMatchingEdges, ↓reduceIte, reduceCtorEq, Finset.sum_const_zero, add_zero]
  simp_rw [paperEvenTopColSum_eq, sum_six_mul_add_const]
private lemma inducedWeight_paperStarMatching_leaf_even (k h : ℕ) (i : Fin k) :
    ((starGraph (none : Option (Fin k))).edgeCorona (rK2 (2 * (h + 1)))).inducedWeight
        (paperStarEdgeCoronaMatchingLabeling k (2 * (h + 1))) (.inl (some i)) =
      (22 * h ^ 2 + 48 * h + 25) * k + (h + 2) := by
  rw [paperStarEdgeCoronaMatchingLabeling, (starMatchingEdges k).inducedWeight_inl]
  simp [starMatchingEdges, paperEvenBotColSum_eq]
private lemma isLocalAntimagic_paperStarMatching {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ∃ wc wv : ℕ, ((starGraph (none : Option (Fin k))).edgeCorona (rK2 r)).IsLocalAntimagicLabeling
        (paperStarEdgeCoronaMatchingLabeling k r) ∧
      ((starGraph (none : Option (Fin k))).edgeCorona (rK2 r)).inducedWeight
        (paperStarEdgeCoronaMatchingLabeling k r) (.inl none) = wc ∧
      (∀ i : Fin k, ((starGraph (none : Option (Fin k))).edgeCorona (rK2 r)).inducedWeight
        (paperStarEdgeCoronaMatchingLabeling k r) (.inl (some i)) = wv) := by
  let SG := (starGraph (none : Option (Fin k))).edgeCorona (rK2 r)
  let f := paperStarEdgeCoronaMatchingLabeling k r
  let wu1 := (7 * r + 3) * k + 1; let wu2 := (10 * r + 3) * k + 2
  have hu12 : wu1 ≠ wu2 := by dsimp [wu1, wu2]; nlinarith
  suffices ∃ wc wv : ℕ, SG.inducedWeight f (.inl none) = wc ∧
      (∀ i : Fin k, SG.inducedWeight f (.inl (some i)) = wv) ∧
      wc ≠ wv ∧ wc ≠ wu1 ∧ wc ≠ wu2 ∧ wv ≠ wu1 ∧ wv ≠ wu2 by
    obtain ⟨wc, wv, hwc, hwv, hcv, hcu1, hcu2, hvu1, hvu2⟩ := this
    refine ⟨wc, wv, (starMatchingEdges k).isLocalAntimagic_mkLabeling
      ((starMatchingEdges k).isBijective_mkLabeling (bijOn_paperFamily hk hr))
      inducedWeight_paperStarMatching_inr_zero inducedWeight_paperStarMatching_inr_one hu12
      (fun u v hadj ↦ by
        change SG.inducedWeight f (.inl u) ≠ SG.inducedWeight f (.inl v)
        rcases u with _ | i <;> rcases v with _ | j <;> try (exfalso; simp at hadj; done)
        · exact hwc ▸ (hwv j) ▸ hcv
        · exact (hwv i) ▸ hwc ▸ hcv.symm)
      (fun u ↦ by
        change SG.inducedWeight f (.inl u) ≠ wu1 ∧ SG.inducedWeight f (.inl u) ≠ wu2
        rcases u with _ | i <;> [ (rw [hwc]; exact ⟨hcu1, hcu2⟩);
          (rw [hwv i]; exact ⟨hvu1, hvu2⟩) ]), hwc, hwv⟩
  by_cases hr_odd : r % 2 = 1
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, r = 2 * t + 1 := ⟨r / 2, by omega⟩
    let T := (10 * t ^ 2 + 14 * t + 5) * k + (3 * t + 2)
    let wc := k * T; let wv := (22 * t ^ 2 + 26 * t + 8) * k + (t + 1)
    have ⟨hcu1, hcu2⟩ := odd_k_T_ne_u1_u2 (t := t) (m := k) (k := k) hk hk
    have ⟨hvu1, hvu2⟩ := odd_wv_ne_u1_u2 (t := t) (m := k) hk
    refine ⟨wc, wv, inducedWeight_paperStarMatching_center_odd k t,
      inducedWeight_paperStarMatching_leaf_odd k t, ?_, hcu1, hcu2, hvu1, hvu2⟩
    rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
    · dsimp [wc, wv, T]; nlinarith
    · exact fun heq ↦ odd_wv_ne_two_T (t := t) (m := 2) heq.symm
    · have := Nat.mul_le_mul_right T hk3; have : wv < 3 * T := by dsimp [wv, T]; nlinarith
      dsimp [wc]; omega
  · obtain ⟨h, rfl⟩ : ∃ h : ℕ, r = 2 * (h + 1) := ⟨r / 2 - 1, by omega⟩
    let C := (10 * h ^ 2 + 24 * h + 13) * k + 3 * h
    let wc := 3 * k * (k + 1) + k * C; let wv := (22 * h ^ 2 + 48 * h + 25) * k + (h + 2)
    obtain ⟨h1, h2, h3, h4, _⟩ := even_u1_u2_wv_C (h := h) (m := k) hk
    refine ⟨wc, wv, inducedWeight_paperStarMatching_center_even k h,
      inducedWeight_paperStarMatching_leaf_even k h, ?_, ?_, ?_, (h1.trans h2).ne', h2.ne'⟩
    · rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
      · dsimp [wc, wv, C]; nlinarith
      · rcases (by omega : h = 0 ∨ h = 1 ∨ h = 2 ∨ 3 ≤ h) with rfl | rfl | rfl | hh3 <;>
          (dsimp [wc, wv, C]; first | omega | nlinarith)
      · have := Nat.mul_le_mul_right C hk3; dsimp [wc]; omega
    · rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2 <;>
        [ (dsimp [wc, wu1, C]; nlinarith);
          (have := Nat.mul_le_mul_right C hk2; dsimp [wc]; omega) ]
    · rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
      · rcases Nat.eq_zero_or_pos h with rfl | hh <;> (dsimp [wc, wu2, C]; nlinarith)
      · have := Nat.mul_le_mul_right C hk2; dsimp [wc]; omega

/-- For every star $S_k$ ($1 \le k$) and linear forest $r K_2$ ($1 \le r$), the local antimagic
chromatic number of the edge-corona product $S_k \diamond r K_2$ equals $4$. -/
theorem localAntimagicChromaticNumber_starGraph_edgeCorona_matching {k r : ℕ}
    (hk : 1 ≤ k) (hr : 1 ≤ r) : ((starGraph (none : Option (Fin k))).edgeCorona
      (sigmaGraph (fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin 2))))).localAntimagicChromaticNumber =
      4 := by
  have hne : (starGraph (none : Option (Fin k))).edgeSet.Nonempty :=
    ⟨s(none, some ⟨0, hk⟩), (starGraph _).mem_edgeSet.mpr (by simp)⟩
  apply le_antisymm
  · obtain ⟨wc, wv, hla, hwc, hwv⟩ := isLocalAntimagic_paperStarMatching hk hr
    let S : Finset ℕ := {wc, wv, (7 * r + 3) * k + 1, (10 * r + 3) * k + 2}
    refine localAntimagicChromaticNumber_le_of_finset hla S (by
      grw [Finset.card_insert_le, Finset.card_insert_le, Finset.card_insert_le]; simp) ?_
    rintro ((_ | i) | ⟨e, ⟨j, w⟩⟩)
    · simp [S, hwc]
    · simp [S, hwv i]
    · fin_cases w <;> simp [S, inducedWeight_paperStarMatching_inr_zero,
        inducedWeight_paperStarMatching_inr_one]
  · exact four_le_localAntimagicChromaticNumber_edgeCorona_matching hne hr

/-- Single-edge $K_2$ specialization: for every star $S_k$ with $1 \le k$,
$\chi_{\mathrm{la}}(S_k \diamond K_2) = 4$. -/
theorem localAntimagicChromaticNumber_starGraph_edgeCorona_top_fin_two {k : ℕ} (hk : 1 ≤ k) :
    ((starGraph (none : Option (Fin k))).edgeCorona
      (⊤ : SimpleGraph (Fin 2))).localAntimagicChromaticNumber = 4 := by
  rw [← (Iso.edgeCoronaCongr (Iso.refl (G := starGraph (none : Option (Fin k))))
    (sigmaGraphUniqueIso (fun _ : Fin 1 ↦
      (⊤ : SimpleGraph (Fin 2))))).localAntimagicChromaticNumber_eq]
  exact localAntimagicChromaticNumber_starGraph_edgeCorona_matching hk le_rfl

/-- `paperStarEdgeCoronaMatchingLabeling 7 5` is a valid local antimagic labeling of
$S_7 \diamond 5 K_2$. -/
theorem isLocalAntimagicLabeling_paperStar_seven_five :
    ((starGraph (none : Option (Fin 7))).edgeCorona
      (sigmaGraph (fun _ : Fin 5 ↦ (⊤ : SimpleGraph (Fin 2))))).IsLocalAntimagicLabeling
        (paperStarEdgeCoronaMatchingLabeling 7 5) :=
  (isLocalAntimagic_paperStarMatching (k := 7) (r := 5)
    (by decide) (by decide)).choose_spec.choose_spec.1

/-- Explicit Appendix B instance $(k, r) = (7, 5)$:
$\chi_{\mathrm{la}}(S_7 \diamond 5 K_2) = 4$, with `paperStarEdgeCoronaMatchingLabeling 7 5`
realizing vertex weights $\omega(c) = 3633$, $\omega(v_i) = 1039$, $\omega(u_i^{j1}) = 267$, and
$\omega(u_i^{j2}) = 373$. -/
theorem localAntimagicChromaticNumber_starGraph_seven_edgeCorona_matching_five :
    ((starGraph (none : Option (Fin 7))).edgeCorona
      (sigmaGraph (fun _ : Fin 5 ↦ (⊤ : SimpleGraph (Fin 2))))).localAntimagicChromaticNumber =
      4 ∧ ((starGraph (none : Option (Fin 7))).edgeCorona
      (sigmaGraph (fun _ : Fin 5 ↦ (⊤ : SimpleGraph (Fin 2))))).inducedWeight
        (paperStarEdgeCoronaMatchingLabeling 7 5) (.inl none) = 3633 ∧
    (∀ i : Fin 7, ((starGraph (none : Option (Fin 7))).edgeCorona
      (sigmaGraph (fun _ : Fin 5 ↦ (⊤ : SimpleGraph (Fin 2))))).inducedWeight
        (paperStarEdgeCoronaMatchingLabeling 7 5) (.inl (some i)) = 1039) ∧
    (∀ e j, ((starGraph (none : Option (Fin 7))).edgeCorona
      (sigmaGraph (fun _ : Fin 5 ↦ (⊤ : SimpleGraph (Fin 2))))).inducedWeight
        (paperStarEdgeCoronaMatchingLabeling 7 5) (.inr (e, ⟨j, 0⟩)) = 267) ∧
    (∀ e j, ((starGraph (none : Option (Fin 7))).edgeCorona
      (sigmaGraph (fun _ : Fin 5 ↦ (⊤ : SimpleGraph (Fin 2))))).inducedWeight
        (paperStarEdgeCoronaMatchingLabeling 7 5) (.inr (e, ⟨j, 1⟩)) = 373) :=
  ⟨localAntimagicChromaticNumber_starGraph_edgeCorona_matching (by decide) (by decide),
    by simpa using inducedWeight_paperStarMatching_center_odd 7 2,
    fun i ↦ by simpa using inducedWeight_paperStarMatching_leaf_odd 7 2 i,
    fun _ _ ↦ inducedWeight_paperStarMatching_inr_zero _ _,
    fun _ _ ↦ inducedWeight_paperStarMatching_inr_one _ _⟩

/-! ### 5. Double-Star Edge-Corona $S_{k_1, k_2} \diamond r K_2$ and Appendix C Example -/

private def doubleStarSrc (k₁ k₂ : ℕ) (i : Fin (k₁ + k₂ + 1)) : Option (Fin k₁) ⊕ Option (Fin k₂) :=
  if i.val < k₁ + 1 then .inl none else .inr none
private def doubleStarDst (k₁ k₂ : ℕ) (i : Fin (k₁ + k₂ + 1)) : Option (Fin k₁) ⊕ Option (Fin k₂) :=
  if _ : i.val = 0 then .inr none
  else if _ : i.val < k₁ + 1 then .inl (some ⟨i.val - 1, by omega⟩)
  else .inr (some ⟨i.val - (k₁ + 1), by omega⟩)
private def dsVertCode {k₁ k₂ : ℕ} : Option (Fin k₁) ⊕ Option (Fin k₂) → ℕ
  | .inl none | .inr none => 0 | .inl (some j) => j.val + 1 | .inr (some j) => k₁ + 1 + j.val
private lemma doubleStarSrcDst_adj (k₁ k₂ : ℕ) (i : Fin (k₁ + k₂ + 1)) :
    (doubleStar k₁ k₂).Adj (doubleStarSrc k₁ k₂ i) (doubleStarDst k₁ k₂ i) := by
  dsimp [doubleStarSrc, doubleStarDst]
  by_cases h0 : i.val = 0
  · simp [h0]
  · by_cases h1 : i.val < k₁ + 1 <;> simp [h0, h1]
private def doubleStarMatchingEdges (k₁ k₂ : ℕ) :
    MatchingOrientedEdges (doubleStar k₁ k₂) (k₁ + k₂ + 1) where
  src := doubleStarSrc k₁ k₂; dst := doubleStarDst k₁ k₂; adj := doubleStarSrcDst_adj k₁ k₂
  bijective_mkEdge := by
    let codeSum : Sym2 (Option (Fin k₁) ⊕ Option (Fin k₂)) → ℕ :=
      Sym2.lift ⟨fun a b ↦ dsVertCode a + dsVertCode b, fun _ _ ↦ Nat.add_comm _ _⟩
    have hleft (i : Fin (k₁ + k₂ + 1)) :
        codeSum s(doubleStarSrc k₁ k₂ i, doubleStarDst k₁ k₂ i) = i.val := by
      have := i.isLt
      change dsVertCode (doubleStarSrc k₁ k₂ i) + dsVertCode (doubleStarDst k₁ k₂ i) = i.val
      dsimp [doubleStarSrc, doubleStarDst]; by_cases h0 : i.val = 0 <;>
        [ simp [h0, dsVertCode];
          (by_cases h1 : i.val < k₁ + 1 <;> simp [h0, h1, dsVertCode] <;> omega) ]
    refine ⟨fun i₁ i₂ h ↦ Fin.ext ((hleft i₁).symm.trans
        ((congrArg (fun e : (doubleStar k₁ k₂).edgeSet ↦ codeSum e.1) h).trans (hleft i₂))),
      fun ⟨q, hq⟩ ↦ ?_⟩
    induction q using Sym2.ind with | _ x y =>
      have hxy := (doubleStar k₁ k₂).mem_edgeSet.mp hq
      have hmk (v : ℕ) (hv : v < k₁ + k₂ + 1)
          (h1 : s(doubleStarSrc k₁ k₂ ⟨v, hv⟩, doubleStarDst k₁ k₂ ⟨v, hv⟩) = s(x, y)) :
          ∃ i : Fin (k₁ + k₂ + 1), (⟨s(doubleStarSrc k₁ k₂ i, doubleStarDst k₁ k₂ i),
            (doubleStar k₁ k₂).mem_edgeSet.mpr (doubleStarSrcDst_adj k₁ k₂ i)⟩ :
              (doubleStar k₁ k₂).edgeSet) = ⟨s(x, y), hq⟩ := ⟨⟨v, hv⟩, Subtype.ext h1⟩
      rcases x with (_ | j₁) | (_ | j₁) <;> rcases y with (_ | j₂) | (_ | j₂) <;>
        try (exfalso; simp at hxy; done)
      · exact hmk (j₂.val + 1) (by omega)
          (by simp [doubleStarSrc, doubleStarDst, show j₂.val + 1 < k₁ + 1 by omega])
      · exact hmk 0 (by omega) (by simp [doubleStarSrc, doubleStarDst])
      · exact hmk (j₁.val + 1) (by omega)
          (by simp [doubleStarSrc, doubleStarDst, show j₁.val + 1 < k₁ + 1 by omega, Sym2.eq_swap])
      · exact hmk 0 (by omega) (by simp [doubleStarSrc, doubleStarDst, Sym2.eq_swap])
      · refine hmk (k₁ + 1 + j₂.val) (by omega) ?_
        simp [doubleStarSrc, doubleStarDst, show ¬ k₁ + 1 + j₂.val < k₁ + 1 by omega]
      · refine hmk (k₁ + 1 + j₁.val) (by omega) ?_
        rw [Sym2.eq_swap]
        simp [doubleStarSrc, doubleStarDst, show ¬ k₁ + 1 + j₁.val < k₁ + 1 by omega]

/-- Vertex cardinality (order) of $S_{k_1, k_2} \diamond r K_2$:
$2(k_1 + k_2 + 1)r + k_1 + k_2 + 2$. -/
theorem natCard_vertex_doubleStar_edgeCorona_matching (k₁ k₂ r : ℕ) :
    Nat.card ((Option (Fin k₁) ⊕ Option (Fin k₂)) ⊕
      ((doubleStar k₁ k₂).edgeSet × (Σ _ : Fin r, Fin 2))) =
      2 * (k₁ + k₂ + 1) * r + k₁ + k₂ + 2 := by
  rw [natCard_vertex_edgeCorona, (doubleStarMatchingEdges k₁ k₂).ncard_edgeSet,
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_option, Fintype.card_option,
    Fintype.card_fin, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]; ring

/-- Edge cardinality (size) of $S_{k_1, k_2} \diamond r K_2$: $(5r + 1)(k_1 + k_2 + 1)$. -/
theorem ncard_edgeSet_doubleStar_edgeCorona_matching (k₁ k₂ r : ℕ) : ((doubleStar k₁ k₂).edgeCorona
      (sigmaGraph (fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin 2))))).edgeSet.ncard =
      (5 * r + 1) * (k₁ + k₂ + 1) := (doubleStarMatchingEdges k₁ k₂).ncard_corona_edgeSet r

/-- The block-matrix edge labeling $\boldsymbol{\mathcal{M}}^{Dsrk}$ of
$S_{k_1, k_2} \diamond r K_2$ obtained by substituting $m = k_1 + k_2 + 1$ into the $(m, r)$
block-matrix edge-label family. -/
noncomputable def paperDoubleStarEdgeCoronaMatchingLabeling (k₁ k₂ r : ℕ) :
    ((doubleStar k₁ k₂).edgeCorona
      (sigmaGraph (fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin 2))))).EdgeLabeling ℕ :=
  let m := k₁ + k₂ + 1; (doubleStarMatchingEdges k₁ k₂).mkLabeling baseSeq
    (paperTop1 m r) (paperBot1 m r) (paperTop2 m r) (paperBot2 m r) (paperFib m r)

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
private lemma inducedWeight_paperDoubleStarMatching_inr_zero {k₁ k₂ r : ℕ}
    (e : (doubleStar k₁ k₂).edgeSet) (j : Fin r) :
    ((doubleStar k₁ k₂).edgeCorona (rK2 r)).inducedWeight
        (paperDoubleStarEdgeCoronaMatchingLabeling k₁ k₂ r) (.inr (e, ⟨j, 0⟩)) =
      (7 * r + 3) * (k₁ + k₂ + 1) + 1 :=
  let m := k₁ + k₂ + 1
  let ⟨i, _, hw⟩ := (doubleStarMatchingEdges k₁ k₂).inducedWeight_inr baseSeq
    (paperTop1 m r) (paperBot1 m r) (paperTop2 m r) (paperBot2 m r) (paperFib m r) e j 0
  hw.trans (by simpa [m] using paper_fiber1_sum j i)
private lemma inducedWeight_paperDoubleStarMatching_inr_one {k₁ k₂ r : ℕ}
    (e : (doubleStar k₁ k₂).edgeSet) (j : Fin r) :
    ((doubleStar k₁ k₂).edgeCorona (rK2 r)).inducedWeight
        (paperDoubleStarEdgeCoronaMatchingLabeling k₁ k₂ r) (.inr (e, ⟨j, 1⟩)) =
      (10 * r + 3) * (k₁ + k₂ + 1) + 2 :=
  let m := k₁ + k₂ + 1
  let ⟨i, _, hw⟩ := (doubleStarMatchingEdges k₁ k₂).inducedWeight_inr baseSeq
    (paperTop1 m r) (paperBot1 m r) (paperTop2 m r) (paperBot2 m r) (paperFib m r) e j 1
  hw.trans (by simpa [m] using paper_fiber2_sum j i)
private lemma inducedWeight_paperDoubleStarMatching_inl_formulas (k₁ k₂ r : ℕ) :
    let m := k₁ + k₂ + 1
    let topS (i : Fin m) := baseSeq i + ∑ j : Fin r, (paperTop1 m r j i + paperTop2 m r j i)
    let botS (i : Fin m) := baseSeq i + ∑ j : Fin r, (paperBot1 m r j i + paperBot2 m r j i)
    let DG := (doubleStar k₁ k₂).edgeCorona (rK2 r)
    let f := paperDoubleStarEdgeCoronaMatchingLabeling k₁ k₂ r
    DG.inducedWeight f (.inl (.inl none)) = ∑ a : Fin (k₁ + 1), topS ⟨a.val, by omega⟩ ∧
      DG.inducedWeight f (.inl (.inr none)) =
        botS ⟨0, by omega⟩ + ∑ a : Fin k₂, topS ⟨k₁ + 1 + a.val, by omega⟩ ∧
      (∀ a : Fin k₁, DG.inducedWeight f (.inl (.inl (some a))) = botS ⟨a.val + 1, by omega⟩) ∧
      (∀ a : Fin k₂,
        DG.inducedWeight f (.inl (.inr (some a))) = botS ⟨k₁ + 1 + a.val, by omega⟩) := by
  intro m topS botS DG f
  have h1 (i : Fin m) : ((.inl none : Option (Fin k₁) ⊕ Option (Fin k₂)) =
      doubleStarSrc k₁ k₂ i) ↔ i.val < k₁ + 1 := by
    dsimp [doubleStarSrc]; split_ifs with h <;> simp [h]
  have h2 (i : Fin m) : ((.inr none : Option (Fin k₁) ⊕ Option (Fin k₂)) =
      doubleStarSrc k₁ k₂ i) ↔ ¬ i.val < k₁ + 1 := by
    dsimp [doubleStarSrc]; split_ifs with h <;> simp [h]
  have h3 x (hx : x ≠ .inl none ∧ x ≠ .inr none) (i : Fin m) : x ≠ doubleStarSrc k₁ k₂ i := by
    dsimp [doubleStarSrc]; split_ifs <;> [exact hx.1; exact hx.2]
  have h4 (i : Fin m) :
      ((.inl none : Option (Fin k₁) ⊕ Option (Fin k₂)) ≠ doubleStarDst k₁ k₂ i) := fun h ↦ by
    dsimp [doubleStarDst] at h; split_ifs at h; simp at h
  have h5 (i : Fin m) : ((.inr none : Option (Fin k₁) ⊕ Option (Fin k₂)) =
      doubleStarDst k₁ k₂ i) ↔ i = ⟨0, by omega⟩ := by
    dsimp [doubleStarDst]; split_ifs with h0 h1 <;>
      [simp [Fin.ext_iff, h0]; simp [Fin.ext_iff, h0]; simp [Fin.ext_iff, h0]]
  have h6 (a : Fin k₁) (i : Fin m) :
      ((.inl (some a) : Option (Fin k₁) ⊕ Option (Fin k₂)) = doubleStarDst k₁ k₂ i) ↔
        i = ⟨a.val + 1, by omega⟩ := by
    have ha := a.isLt; dsimp [doubleStarDst]; split_ifs with h0 h1 <;>
      [simp [Fin.ext_iff, h0]; (simp [Fin.ext_iff]; omega); (simp [Fin.ext_iff]; omega)]
  have h7 (a : Fin k₂) (i : Fin m) :
      ((.inr (some a) : Option (Fin k₁) ⊕ Option (Fin k₂)) = doubleStarDst k₁ k₂ i) ↔
        i = ⟨k₁ + 1 + a.val, by omega⟩ := by
    dsimp [doubleStarDst]; split_ifs with h0 h1 <;>
      [(simp [Fin.ext_iff]; omega); (simp [Fin.ext_iff]; omega); (simp [Fin.ext_iff]; omega)]
  refine ⟨?_, ?_, fun a ↦ ?_, fun a ↦ ?_⟩ <;>
    (dsimp only [DG, f]; rw [paperDoubleStarEdgeCoronaMatchingLabeling,
      (doubleStarMatchingEdges k₁ k₂).inducedWeight_inl])
  · simp only [doubleStarMatchingEdges, h1, h4, ↓reduceIte, Finset.sum_const_zero, add_zero]
    exact sum_fin_lt_prefix (by omega) topS
  · simp only [doubleStarMatchingEdges, h2, h5, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [sum_fin_ge_suffix k₁ k₂ topS, add_comm]
  · simp only [doubleStarMatchingEdges, h3 (.inl (some a)) ⟨by simp, by simp⟩, h6 a,
      ↓reduceIte, Finset.sum_const_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ]; rfl
  · simp only [doubleStarMatchingEdges, h3 (.inr (some a)) ⟨by simp, by simp⟩, h7 a,
      ↓reduceIte, Finset.sum_const_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ]; rfl
private lemma inducedWeight_paperDoubleStarMatching_even_weights (k₁ k₂ h : ℕ) :
    let m := k₁ + k₂ + 1; let C := (10 * h ^ 2 + 24 * h + 13) * m + 3 * h
    let wv := (22 * h ^ 2 + 48 * h + 25) * m + (h + 2)
    ((doubleStar k₁ k₂).edgeCorona (rK2 (2 * (h + 1)))).inducedWeight
        (paperDoubleStarEdgeCoronaMatchingLabeling k₁ k₂ (2 * (h + 1))) (.inl (.inl none)) =
        3 * (k₁ + 1) * (k₁ + 2) + (k₁ + 1) * C ∧
      ((doubleStar k₁ k₂).edgeCorona (rK2 (2 * (h + 1)))).inducedWeight
        (paperDoubleStarEdgeCoronaMatchingLabeling k₁ k₂ (2 * (h + 1))) (.inl (.inr none)) =
        wv + (3 * k₂ * (2 * (k₁ + 1) + k₂ + 1) + k₂ * C) ∧
      (∀ a : Fin k₁, ((doubleStar k₁ k₂).edgeCorona (rK2 (2 * (h + 1)))).inducedWeight
        (paperDoubleStarEdgeCoronaMatchingLabeling k₁ k₂ (2 * (h + 1))) (.inl (.inl (some a))) =
        wv) ∧
      (∀ a : Fin k₂, ((doubleStar k₁ k₂).edgeCorona (rK2 (2 * (h + 1)))).inducedWeight
        (paperDoubleStarEdgeCoronaMatchingLabeling k₁ k₂ (2 * (h + 1))) (.inl (.inr (some a))) =
        wv) := by
  obtain ⟨hc1, hc2, hll, hrl⟩ :=
    inducedWeight_paperDoubleStarMatching_inl_formulas k₁ k₂ (2 * (h + 1))
  dsimp only at hc1 hc2 hll hrl
  refine ⟨hc1.trans ?_, hc2.trans ?_, fun a ↦ (hll a).trans (paperEvenBotColSum_eq _),
    fun a ↦ (hrl a).trans (paperEvenBotColSum_eq _)⟩
  · simp_rw [paperEvenTopColSum_eq, sum_six_mul_add_const]
  · rw [paperEvenBotColSum_eq]; congr 1; simp_rw [paperEvenTopColSum_eq]
    exact sum_shifted_six_mul_add_const (k₁ + 1) k₂ _
private lemma isLocalAntimagic_paperDoubleStarMatching_aux {k₁ k₂ r : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hr : 1 ≤ r)
    (hord : r % 2 = 1 ∨ (2 ≤ k₁ ∧ k₁ ≤ k₂) ∨ (k₂ = 1 ∧ 1 ≤ k₁)) :
    ∃ wc1 wc2 wv : ℕ,
      ((doubleStar k₁ k₂).edgeCorona (rK2 r)).IsLocalAntimagicLabeling
        (paperDoubleStarEdgeCoronaMatchingLabeling k₁ k₂ r) ∧
      ((doubleStar k₁ k₂).edgeCorona (rK2 r)).inducedWeight
        (paperDoubleStarEdgeCoronaMatchingLabeling k₁ k₂ r) (.inl (.inl none)) = wc1 ∧
      ((doubleStar k₁ k₂).edgeCorona (rK2 r)).inducedWeight
        (paperDoubleStarEdgeCoronaMatchingLabeling k₁ k₂ r) (.inl (.inr none)) = wc2 ∧
      (∀ a : Fin k₁, ((doubleStar k₁ k₂).edgeCorona (rK2 r)).inducedWeight
        (paperDoubleStarEdgeCoronaMatchingLabeling k₁ k₂ r) (.inl (.inl (some a))) = wv) ∧
      (∀ a : Fin k₂, ((doubleStar k₁ k₂).edgeCorona (rK2 r)).inducedWeight
        (paperDoubleStarEdgeCoronaMatchingLabeling k₁ k₂ r) (.inl (.inr (some a))) = wv) := by
  let DG := (doubleStar k₁ k₂).edgeCorona (rK2 r)
  let f := paperDoubleStarEdgeCoronaMatchingLabeling k₁ k₂ r; let m := k₁ + k₂ + 1
  have hm : 3 ≤ m := by dsimp [m]; omega
  let wu1 := (7 * r + 3) * m + 1; let wu2 := (10 * r + 3) * m + 2
  have hu12 : wu1 ≠ wu2 := by dsimp [wu1, wu2]; nlinarith
  suffices ∃ wc1 wc2 wv : ℕ,
      DG.inducedWeight f (.inl (.inl none)) = wc1 ∧ DG.inducedWeight f (.inl (.inr none)) = wc2 ∧
      (∀ a : Fin k₁, DG.inducedWeight f (.inl (.inl (some a))) = wv) ∧
      (∀ a : Fin k₂, DG.inducedWeight f (.inl (.inr (some a))) = wv) ∧
      wc1 ≠ wc2 ∧ wc1 ≠ wv ∧ wc2 ≠ wv ∧
      wc1 ≠ wu1 ∧ wc1 ≠ wu2 ∧ wc2 ≠ wu1 ∧ wc2 ≠ wu2 ∧ wv ≠ wu1 ∧ wv ≠ wu2 by
    obtain ⟨wc1, wc2, wv, hc1, hc2, hll, hrl, h12, h1v, h2v,
        h1u1, h1u2, h2u1, h2u2, hvu1, hvu2⟩ := this
    refine ⟨wc1, wc2, wv, (doubleStarMatchingEdges k₁ k₂).isLocalAntimagic_mkLabeling
      ((doubleStarMatchingEdges k₁ k₂).isBijective_mkLabeling (bijOn_paperFamily (by omega) hr))
      inducedWeight_paperDoubleStarMatching_inr_zero inducedWeight_paperDoubleStarMatching_inr_one
      hu12 (fun u v hadj ↦ by
        change DG.inducedWeight f (.inl u) ≠ DG.inducedWeight f (.inl v)
        rcases u with (_ | i₁) | (_ | j₁) <;> rcases v with (_ | i₂) | (_ | j₂) <;>
          try (exfalso; simp at hadj; done)
        · exact hc1 ▸ (hll i₂) ▸ h1v
        · exact hc1 ▸ hc2 ▸ h12
        · exact (hll i₁) ▸ hc1 ▸ h1v.symm
        · exact hc2 ▸ hc1 ▸ h12.symm
        · exact hc2 ▸ (hrl j₂) ▸ h2v
        · exact (hrl j₁) ▸ hc2 ▸ h2v.symm)
      (fun u ↦ by
        change DG.inducedWeight f (.inl u) ≠ wu1 ∧ DG.inducedWeight f (.inl u) ≠ wu2
        rcases u with (_ | i) | (_ | j) <;>
          [(rw [hc1]; exact ⟨h1u1, h1u2⟩); (rw [hll i]; exact ⟨hvu1, hvu2⟩);
           (rw [hc2]; exact ⟨h2u1, h2u2⟩); (rw [hrl j]; exact ⟨hvu1, hvu2⟩)]), hc1, hc2, hll, hrl⟩
  by_cases hr_odd : r % 2 = 1
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, r = 2 * t + 1 := ⟨r / 2, by omega⟩
    let T := (10 * t ^ 2 + 14 * t + 5) * m + (3 * t + 2)
    let wv := (22 * t ^ 2 + 26 * t + 8) * m + (t + 1)
    let wc1 := (k₁ + 1) * T; let wc2 := wv + k₂ * T
    have hT_lt_wv : T < wv := by dsimp [T, wv]; nlinarith
    have hwv_lt_3T : wv < 3 * T := by dsimp [T, wv]; nlinarith
    have hwv_ne_2T : wv ≠ 2 * T := odd_wv_ne_two_T
    have ⟨hc1_u1, hc1_u2⟩ := odd_k_T_ne_u1_u2 (t := t) (m := m) (k := k₁ + 1) (by omega) (by omega)
    have ⟨hvu1, hvu2⟩ := odd_wv_ne_u1_u2 (t := t) (m := m) (by omega)
    have hk2T : 1 ≤ k₂ * T := Nat.mul_pos hk₂ (by dsimp [T]; omega)
    have hwc2_u12 : wu1 < wc2 ∧ wu2 < wc2 := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · have h1T : T ≤ k₂ * T := Nat.le_mul_of_pos_left T hk₂
        dsimp only [wc2, wv, wu1, wu2, T] at h1T ⊢; constructor <;> omega
      · have hgt := odd_wv_gt_u2_of_pos ht (by omega : 1 ≤ m)
        dsimp only [wc2, wv, wu1, wu2] at hgt ⊢; constructor <;> nlinarith
    obtain ⟨hc1_f, hc2_f, hll_f, hrl_f⟩ :=
      inducedWeight_paperDoubleStarMatching_inl_formulas k₁ k₂ (2 * t + 1)
    dsimp only at hc1_f hc2_f hll_f hrl_f
    refine ⟨wc1, wc2, wv, hc1_f.trans ?_, hc2_f.trans ?_,
      fun a ↦ (hll_f a).trans (paperOddBotColSum_eq _),
      fun a ↦ (hrl_f a).trans (paperOddBotColSum_eq _),
      ?_, ?_, by omega, hc1_u1, hc1_u2, hwc2_u12.1.ne', hwc2_u12.2.ne', hvu1, hvu2⟩
    · simp_rw [paperOddTopColSum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
    · rw [paperOddBotColSum_eq]
      simp_rw [paperOddTopColSum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
    · intro heq; dsimp only [wc1, wc2] at heq
      by_cases hle : k₁ + 1 ≤ k₂
      · have := Nat.mul_le_mul_right T hle; omega
      · obtain ⟨d, hd1, hd_eq⟩ : ∃ d, 1 ≤ d ∧ k₁ + 1 = k₂ + d := ⟨k₁ + 1 - k₂, by omega, by omega⟩
        have hmul : d * T = wv := by rw [hd_eq, add_mul] at heq; omega
        rcases (by omega : d = 1 ∨ d = 2 ∨ 3 ≤ d) with rfl | rfl | hd3 <;>
          [omega; exact hwv_ne_2T hmul.symm; (have := Nat.mul_le_mul_right T hd3; omega)]
    · rcases (by omega : k₁ = 1 ∨ 2 ≤ k₁) with rfl | hk1_2
      · exact hwv_ne_2T.symm
      · have := Nat.mul_le_mul_right T (by omega : 3 ≤ k₁ + 1); dsimp [wc1]; omega
  · obtain ⟨h, rfl⟩ : ∃ h : ℕ, r = 2 * (h + 1) := ⟨r / 2 - 1, by omega⟩
    have hord_ev : (2 ≤ k₁ ∧ k₁ ≤ k₂) ∨ (k₂ = 1 ∧ 1 ≤ k₁) := hord.resolve_left hr_odd
    let C := (10 * h ^ 2 + 24 * h + 13) * m + 3 * h
    let wv := (22 * h ^ 2 + 48 * h + 25) * m + (h + 2)
    let wc1 := 3 * (k₁ + 1) * (k₁ + 2) + (k₁ + 1) * C
    let wc2 := wv + (3 * k₂ * (2 * (k₁ + 1) + k₂ + 1) + k₂ * C)
    obtain ⟨hw1, hw2, hwl, hwr⟩ := inducedWeight_paperDoubleStarMatching_even_weights k₁ k₂ h
    obtain ⟨hu1_lt_u2, hu2_lt_wv, hu2_lt_2C, hwv_lt_3C, _⟩ :=
      even_u1_u2_wv_C (h := h) (m := m) (by omega)
    have h2C_le : 2 * C ≤ (k₁ + 1) * C := Nat.mul_le_mul_right C (by omega)
    have hwv_lt_wc2 : wv < wc2 := by
      have : 1 ≤ 3 * k₂ * (2 * (k₁ + 1) + k₂ + 1) := by nlinarith
      dsimp [wc2]; omega
    refine ⟨wc1, wc2, wv, hw1, hw2, hwl, hwr, ?_, ?_, hwv_lt_wc2.ne',
      by dsimp only [wc1]; omega, by dsimp only [wc1]; omega, by omega, by omega,
      (hu1_lt_u2.trans hu2_lt_wv).ne', hu2_lt_wv.ne'⟩
    · rcases hord_ev with ⟨_, hle⟩ | ⟨rfl, _⟩
      · obtain ⟨d, hkd⟩ : ∃ d, k₂ = k₁ + d := ⟨k₂ - k₁, by omega⟩
        have := Nat.mul_le_mul_right C hle
        have : 3 * (k₁ + 1) * (k₁ + 2) ≤ 3 * k₂ * (2 * (k₁ + 1) + k₂ + 1) := by rw [hkd]; nlinarith
        have : (k₁ + 1) * C = k₁ * C + C := by ring
        dsimp only [wc1, wc2]; omega
      · rcases (by omega : k₁ = 1 ∨ k₁ = 2 ∨ 3 ≤ k₁) with rfl | rfl | hk1_3
        · dsimp [wc1, wc2, wv, C, m]; intro heq; nlinarith
        · rcases (by omega : h = 0 ∨ h = 1 ∨ 2 ≤ h) with rfl | rfl | hh2 <;>
            [ (dsimp [wc1, wc2, wv, C, m]; omega); (dsimp [wc1, wc2, wv, C, m]; omega);
              (obtain ⟨u, rfl⟩ : ∃ u, h = u + 2 := ⟨h - 2, by omega⟩
               dsimp [wc1, wc2, wv, C, m]; intro heq; nlinarith) ]
        · have := Nat.mul_le_mul_right C (by omega : 4 ≤ k₁ + 1)
          have : 3 * k₁ + 6 < 3 * C := by dsimp [C, m]; nlinarith
          have : 6 * k₁ + 12 ≤ 3 * (k₁ + 1) * (k₁ + 2) := by nlinarith
          dsimp only [wc1, wc2]; omega
    · rcases (by omega : k₁ = 1 ∨ 2 ≤ k₁) with rfl | hk1_2
      · obtain ⟨rfl, _⟩ := hord_ev.resolve_left (by omega)
        rcases (by omega : h = 0 ∨ h = 1 ∨ h = 2 ∨ 3 ≤ h) with rfl | rfl | rfl | hh3 <;>
          [ (dsimp [wc1, wv, C, m]; omega); (dsimp [wc1, wv, C, m]; omega);
            (dsimp [wc1, wv, C, m]; omega);
            (obtain ⟨u, rfl⟩ : ∃ u, h = u + 3 := ⟨h - 3, by omega⟩
             dsimp [wc1, wv, C, m]; intro heq; nlinarith) ]
      · have := Nat.mul_le_mul_right C (by omega : 3 ≤ k₁ + 1); dsimp only [wc1]; omega

/-- For every double star $S_{k_1, k_2}$ ($1 \le k_1, 1 \le k_2$) and linear forest $r K_2$
($1 \le r$), the local antimagic chromatic number of $S_{k_1, k_2} \diamond r K_2$ satisfies
$4 \le \chi_{\mathrm{la}}(S_{k_1, k_2} \diamond r K_2) \le 5$. -/
theorem localAntimagicChromaticNumber_doubleStar_edgeCorona_matching_bounds {k₁ k₂ r : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hr : 1 ≤ r) :
    4 ≤ ((doubleStar k₁ k₂).edgeCorona
          (sigmaGraph (fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin 2))))).localAntimagicChromaticNumber ∧
      ((doubleStar k₁ k₂).edgeCorona
        (sigmaGraph (fun _ : Fin r ↦
          (⊤ : SimpleGraph (Fin 2))))).localAntimagicChromaticNumber ≤ 5 := by
  have hne : (doubleStar k₁ k₂).edgeSet.Nonempty :=
    ⟨s(.inl none, .inr none), (doubleStar k₁ k₂).mem_edgeSet.mpr (by simp)⟩
  refine ⟨four_le_localAntimagicChromaticNumber_edgeCorona_matching hne hr, ?_⟩
  have haux {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
      (hord : r % 2 = 1 ∨ (2 ≤ a ∧ a ≤ b) ∨ (b = 1 ∧ 1 ≤ a)) :
      ((doubleStar a b).edgeCorona (rK2 r)).localAntimagicChromaticNumber ≤ 5 := by
    obtain ⟨wc1, wc2, wv, hla, hc1, hc2, hll, hrl⟩ :=
      isLocalAntimagic_paperDoubleStarMatching_aux ha hb hr hord
    let S : Finset ℕ :=
      {wc1, wc2, wv, (7 * r + 3) * (a + b + 1) + 1, (10 * r + 3) * (a + b + 1) + 2}
    refine localAntimagicChromaticNumber_le_of_finset hla S (by
      grw [Finset.card_insert_le, Finset.card_insert_le, Finset.card_insert_le,
        Finset.card_insert_le]; simp) ?_
    rintro (((_ | i) | (_ | j)) | ⟨e, ⟨j, w⟩⟩)
    · simp [S, hc1]
    · simp [S, hll i]
    · simp [S, hc2]
    · simp [S, hrl j]
    · fin_cases w <;> simp [S, inducedWeight_paperDoubleStarMatching_inr_zero,
        inducedWeight_paperDoubleStarMatching_inr_one]
  have hcomm : ((doubleStar k₁ k₂).edgeCorona (rK2 r)).localAntimagicChromaticNumber =
      ((doubleStar k₂ k₁).edgeCorona (rK2 r)).localAntimagicChromaticNumber :=
    (Iso.edgeCoronaCongr (doubleStarCommIso k₁ k₂) Iso.refl).localAntimagicChromaticNumber_eq
  by_cases hr1 : r % 2 = 1 <;> [exact haux hk₁ hk₂ (Or.inl hr1); skip]
  by_cases hk1_eq : k₁ = 1 <;>
    [(subst hk1_eq; rw [hcomm]; exact haux hk₂ le_rfl (Or.inr (Or.inr ⟨rfl, hk₂⟩))); skip]
  by_cases hk2_eq : k₂ = 1 <;>
    [(subst hk2_eq; exact haux hk₁ le_rfl (Or.inr (Or.inr ⟨rfl, hk₁⟩))); skip]
  by_cases hle : k₁ ≤ k₂ <;> [exact haux hk₁ hk₂ (Or.inr (Or.inl ⟨by omega, hle⟩));
    (rw [hcomm]; exact haux hk₂ hk₁ (Or.inr (Or.inl ⟨by omega, by omega⟩)))]

/-- Single-edge $K_2$ specialization: for every double star $S_{k_1, k_2}$ with
$1 \le k_1, 1 \le k_2$, $4 \le \chi_{\mathrm{la}}(S_{k_1, k_2} \diamond K_2) \le 5$. -/
theorem localAntimagicChromaticNumber_doubleStar_edgeCorona_top_fin_two_bounds {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    4 ≤ ((doubleStar k₁ k₂).edgeCorona (⊤ : SimpleGraph (Fin 2))).localAntimagicChromaticNumber ∧
      ((doubleStar k₁ k₂).edgeCorona (⊤ : SimpleGraph (Fin 2))).localAntimagicChromaticNumber ≤
        5 := by
  rw [← (Iso.edgeCoronaCongr (Iso.refl (G := doubleStar k₁ k₂)) (sigmaGraphUniqueIso
    (fun _ : Fin 1 ↦ (⊤ : SimpleGraph (Fin 2))))).localAntimagicChromaticNumber_eq]
  exact localAntimagicChromaticNumber_doubleStar_edgeCorona_matching_bounds hk₁ hk₂ le_rfl

/-- `paperDoubleStarEdgeCoronaMatchingLabeling 3 4 6` is a valid local antimagic labeling of
$S_{3, 4} \diamond 6 K_2$. -/
theorem isLocalAntimagicLabeling_paperDoubleStar_three_four_six : ((doubleStar 3 4).edgeCorona
      (sigmaGraph (fun _ : Fin 6 ↦ (⊤ : SimpleGraph (Fin 2))))).IsLocalAntimagicLabeling
        (paperDoubleStarEdgeCoronaMatchingLabeling 3 4 6) :=
  (isLocalAntimagic_paperDoubleStarMatching_aux (k₁ := 3) (k₂ := 4) (r := 6) (by decide) (by decide)
    (by decide) (Or.inr (Or.inl ⟨by decide, by decide⟩))).choose_spec.choose_spec.choose_spec.1

/-- Explicit Appendix C instance $(k_1, k_2, r) = (3, 4, 6)$:
$4 \le \chi_{\mathrm{la}}(S_{3, 4} \diamond 6 K_2) \le 5$, with
`paperDoubleStarEdgeCoronaMatchingLabeling 3 4 6` realizing vertex weights $\omega(c_1) = 3316$,
$\omega(c_2) = 5088$, $\omega(v_i) = 1676$, $\omega(u_i^{j1}) = 361$, and
$\omega(u_i^{j2}) = 506$. -/
theorem localAntimagicChromaticNumber_doubleStar_three_four_edgeCorona_matching_six :
    (4 ≤ ((doubleStar 3 4).edgeCorona
          (sigmaGraph (fun _ : Fin 6 ↦ (⊤ : SimpleGraph (Fin 2))))).localAntimagicChromaticNumber ∧
      ((doubleStar 3 4).edgeCorona
        (sigmaGraph (fun _ : Fin 6 ↦
          (⊤ : SimpleGraph (Fin 2))))).localAntimagicChromaticNumber ≤ 5) ∧
    ((doubleStar 3 4).edgeCorona
      (sigmaGraph (fun _ : Fin 6 ↦ (⊤ : SimpleGraph (Fin 2))))).inducedWeight
        (paperDoubleStarEdgeCoronaMatchingLabeling 3 4 6) (.inl (.inl none)) = 3316 ∧
    ((doubleStar 3 4).edgeCorona
      (sigmaGraph (fun _ : Fin 6 ↦ (⊤ : SimpleGraph (Fin 2))))).inducedWeight
        (paperDoubleStarEdgeCoronaMatchingLabeling 3 4 6) (.inl (.inr none)) = 5088 ∧
    (∀ a : Fin 3, ((doubleStar 3 4).edgeCorona
      (sigmaGraph (fun _ : Fin 6 ↦ (⊤ : SimpleGraph (Fin 2))))).inducedWeight
        (paperDoubleStarEdgeCoronaMatchingLabeling 3 4 6) (.inl (.inl (some a))) = 1676) ∧
    (∀ a : Fin 4, ((doubleStar 3 4).edgeCorona
      (sigmaGraph (fun _ : Fin 6 ↦ (⊤ : SimpleGraph (Fin 2))))).inducedWeight
        (paperDoubleStarEdgeCoronaMatchingLabeling 3 4 6) (.inl (.inr (some a))) = 1676) ∧
    (∀ e j, ((doubleStar 3 4).edgeCorona
      (sigmaGraph (fun _ : Fin 6 ↦ (⊤ : SimpleGraph (Fin 2))))).inducedWeight
        (paperDoubleStarEdgeCoronaMatchingLabeling 3 4 6) (.inr (e, ⟨j, 0⟩)) = 361) ∧
    (∀ e j, ((doubleStar 3 4).edgeCorona
      (sigmaGraph (fun _ : Fin 6 ↦ (⊤ : SimpleGraph (Fin 2))))).inducedWeight
        (paperDoubleStarEdgeCoronaMatchingLabeling 3 4 6) (.inr (e, ⟨j, 1⟩)) = 506) := by
  obtain ⟨hc1, hc2, hll, hrl⟩ := inducedWeight_paperDoubleStarMatching_even_weights 3 4 2
  refine ⟨localAntimagicChromaticNumber_doubleStar_edgeCorona_matching_bounds
      (by decide) (by decide) (by decide), by simpa using hc1, by simpa using hc2,
    fun a ↦ by simpa using hll a, fun a ↦ by simpa using hrl a,
    fun e j ↦ inducedWeight_paperDoubleStarMatching_inr_zero e j,
    fun e j ↦ inducedWeight_paperDoubleStarMatching_inr_one e j⟩

/-! ### 6. Counterexample for Unswapped Even-$r$ Double-Star Matrix at $(1, 19, 4)$ -/

/-- At $(k_1, k_2, r) = (1, 19, 4)$ ($1 \le k_1 \le k_2$), the unswapped even-$r$ matrix labeling
`paperDoubleStarEdgeCoronaMatchingLabeling 1 19 4` is a bijective $[1, 441]$ edge labeling of
$S_{1, 19} \diamond 4 K_2$, yet assigns equal induced weight $1998$ to the adjacent center $c_1$
(`.inl (.inl none)`) and leaf $v_1$ (`.inl (.inl (some 0))`), refuting `IsLocalAntimagicLabeling`
without swapping $(k_1, k_2)$ when $\min(k_1, k_2) = 1$. -/
theorem not_isLocalAntimagicLabeling_paperDoubleStarEdgeCoronaMatching_one_nineteen_four :
    ((doubleStar 1 19).edgeCorona
      (sigmaGraph (fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 2))))).IsBijectiveEdgeLabeling
        (paperDoubleStarEdgeCoronaMatchingLabeling 1 19 4) ∧ ((doubleStar 1 19).edgeCorona
      (sigmaGraph (fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 2))))).inducedWeight
        (paperDoubleStarEdgeCoronaMatchingLabeling 1 19 4) (.inl (.inl none)) = 1998 ∧
    ((doubleStar 1 19).edgeCorona
      (sigmaGraph (fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 2))))).inducedWeight
        (paperDoubleStarEdgeCoronaMatchingLabeling 1 19 4) (.inl (.inl (some 0))) = 1998 ∧
    ¬ ((doubleStar 1 19).edgeCorona
        (sigmaGraph (fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 2))))).IsLocalAntimagicLabeling
          (paperDoubleStarEdgeCoronaMatchingLabeling 1 19 4) := by
  obtain ⟨hc1, _, hll, _⟩ := inducedWeight_paperDoubleStarMatching_even_weights 1 19 1
  have hc1' : ((doubleStar 1 19).edgeCorona (rK2 4)).inducedWeight
      (paperDoubleStarEdgeCoronaMatchingLabeling 1 19 4) (.inl (.inl none)) = 1998 := by
    simpa using hc1
  have hv1' : ((doubleStar 1 19).edgeCorona (rK2 4)).inducedWeight
      (paperDoubleStarEdgeCoronaMatchingLabeling 1 19 4) (.inl (.inl (some 0))) = 1998 := by
    simpa using hll 0
  exact ⟨(doubleStarMatchingEdges 1 19).isBijective_mkLabeling (bijOn_paperFamily (by decide)
    (by decide)), hc1', hv1', fun hla ↦ hla.2 (by simp) (hc1'.trans hv1'.symm)⟩

end Papers.arxiv_2602_01562
