module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjaye Ramgoolam, Michał Studziński,
   "Degeneracy graph determinants and higher-dimensional Young diagrams", arXiv:2610.20368 (v1),
   https://arxiv.org/abs/2610.20368v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Papers.arxiv_2610_20368.ExcisedGraph
public import Papers.arxiv_2610_20368.SiblingNewton
public import Papers.arxiv_2610_20368.YoungDiagrams

import Mathlib.Tactic.FinCases

/-!
# Worked Degeneracy Graph Examples, Non-Triangularizability, and 3D Plane Partitions

Formalizes the worked examples of `arXiv:2610.20368v1` under standard Lean axioms:
1. $D = (2, 4)$, $p_1 = [2, 2]$ (`fig:D24`, `eq:R1d2`): triangular $\mathcal{N}$,
   $\det \mathcal{N}$.
2. $D = (2, 3)$, $p_1 = [1, 2]$ (`fig:L2`, `eq:E23`–`eq:E23factor`):
   $\mathcal{N} = W \mathcal{N}'$ and non-triangularizability under all permutations.
3. $D = (2, 3, 4)$ (`rem:L3`, `fig:L3`, `fig:L3ferrers`, `rem:nested`): 2D Young diagrams
   $(1, 1)$ and $(2)$, sibling exponent $1$, $\det \mathcal{N}$, and non-triangularizability.
4. $D = (2, 4, 7, 12)$ (`fig:k3stack`, `fig:k3overlap`, `tab:D24712`): 2D partitions, 3D
   `nodePlanePartition` arrays/volumes, and all rows of `tab:D24712`.

## Source correspondence
`arXiv:2610.20368v1` (`Proof-Geom-ExtendedV6.tex`), `sec:evalNewton` (L792–1025), `rem:L3`
(L1430–1465), `sec:lowdepths` & `tab:D24712` (L1968–1980, L2135–2154), and `rem:nested`
(L2156–2192). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2610_20368

private theorem fin_eq2 {n : ℕ} [NeZero n] (x : Fin n) (hn : n = 2) : x = 0 ∨ x = 1 := by
  subst hn; rcases x with ⟨_ | _ | _, _⟩ <;>
    [exact .inl (Fin.ext rfl); exact .inr (Fin.ext rfl); omega]

private theorem fin_eq3 {n : ℕ} [NeZero n] (x : Fin n) (hn : n = 3) :
    x = 0 ∨ x = 1 ∨ x = 2 := by
  subst hn; rcases x with ⟨_ | _ | _ | _, _⟩ <;>
    [exact .inl (Fin.ext rfl); exact .inr (.inl (Fin.ext rfl));
     exact .inr (.inr (Fin.ext rfl)); omega]

private theorem fin_eq4 {n : ℕ} [NeZero n] (x : Fin n) (hn : n = 4) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  subst hn; rcases x with ⟨_ | _ | _ | _ | _, _⟩ <;>
    [exact .inl (Fin.ext rfl); exact .inr (.inl (Fin.ext rfl));
     exact .inr (.inr (.inl (Fin.ext rfl))); exact .inr (.inr (.inr (Fin.ext rfl))); omega]

private theorem card_filter_singleton {α : Type*} (a : α) (P : α → Prop) [DecidablePred P] :
    (({a} : Finset α).filter P).card = if P a then 1 else 0 := by
  by_cases ha : P a <;> simp [Finset.filter_singleton, ha]

private theorem card_filter_pair {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (P : α → Prop) [DecidablePred P] :
    (({a, b} : Finset α).filter P).card = (if P a then 1 else 0) + (if P b then 1 else 0) := by
  rw [Finset.filter_insert, Finset.filter_singleton]
  by_cases ha : P a <;> by_cases hb : P b <;> simp [ha, hb, Finset.card_insert_of_notMem, hab]

private theorem sum_Icc_pnat_nat {a : ℕ+} {n : ℕ} (ha : (a : ℕ) = n) (f : ℕ+ → ℕ)
    (g : ℕ → ℕ) (hfg : ∀ r, f r = g (r : ℕ)) :
    ∑ r ∈ Finset.Icc 1 a, f r = ∑ k ∈ Finset.range n, g (k + 1) := by
  subst ha
  refine (Finset.sum_congr rfl fun r _ ↦ hfg r).trans (Finset.sum_bij (fun x _ ↦ x.natPred)
    (fun x hx ↦ Finset.mem_range.mpr (by
      have := x.pos; have := (PNat.coe_le_coe x a).mpr (Finset.mem_Icc.mp hx).2
      change (x : ℕ) - 1 < (a : ℕ); omega))
    (fun a₁ _ b₁ _ h ↦ PNat.eq (by
      have := a₁.pos; have := b₁.pos; change (a₁ : ℕ) - 1 = (b₁ : ℕ) - 1 at h; omega))
    (fun k hk ↦ ⟨k.succPNat, Finset.mem_Icc.mpr ⟨one_le, (PNat.coe_le_coe _ _).mp (by
      rw [Nat.succPNat_coe]; exact Finset.mem_range.mp hk)⟩, by simp⟩) (fun _ _ ↦ by simp))

private theorem sum_Icc_pnat_double_nat {a b : ℕ+} {m n : ℕ} (ha : (a : ℕ) = m)
    (hb : (b : ℕ) = n) (f : ℕ+ → ℕ+ → ℕ) (g : ℕ → ℕ → ℕ) (hfg : ∀ s r, f s r = g s r) :
    ∑ s ∈ Finset.Icc 1 a, ∑ r ∈ Finset.Icc 1 b, f s r =
      ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range n, g (k + 1) (j + 1) :=
  sum_Icc_pnat_nat ha _ (fun s ↦ ∑ j ∈ Finset.range n, g s (j + 1)) fun s ↦
    sum_Icc_pnat_nat hb (f s) (g s) (hfg s)

private theorem castNode_val {L : ℕ} {Γ : DegeneracyGraph L} {i₁ i₂ : Fin (L + 1)} (h : i₁ = i₂)
    (p : Γ.Node i₁) : (Γ.castNode h p).1 = p.1 := by cases h; rfl

private theorem parent_ofChildCounts_eq {L : ℕ} {D : Fin (L + 1) → ℕ} {hD0 : D 0 = 1}
    {c : Fin L → List ℕ} {hlen hsum hpos} {i : Fin L}
    {v : (DegeneracyGraph.ofChildCounts D hD0 c hlen hsum hpos).Node i.succ}
    {u : (DegeneracyGraph.ofChildCounts D hD0 c hlen hsum hpos).Node i.castSucc}
    (h : ((c i).take u.1).sum ≤ v.1 ∧ v.1 < ((c i).take (u.1 + 1)).sum) :
    (DegeneracyGraph.ofChildCounts D hD0 c hlen hsum hpos).parent i v = u :=
  (DegeneracyGraph.parent_ofChildCounts_iff D hD0 c hlen hsum hpos i v u).mpr h

private theorem children_eq_of_parent_eq {L : ℕ} (Γ : DegeneracyGraph L) (i : Fin L)
    (f : Γ.Node i.succ → Γ.Node i.castSucc) (hf : ∀ v, Γ.parent i v = f v)
    (u : Γ.Node i.castSucc) (S : Finset (Γ.Node i.succ))
    (hS : Finset.univ.filter (fun v ↦ f v = u) = S) : Γ.children i u = S :=
  (DegeneracyGraph.children_def Γ i u).trans
    ((Finset.filter_congr fun v _ ↦ by rw [hf v]).trans hS)

private theorem expVec_three (r : RankData 3) (j : Fin 3) :
    r.expVec j = ![r.a, (r.cont 0 : ℕ) - 1, (r.cont 1 : ℕ) - 1] j := by
  fin_cases j <;> [exact r.expVec_zero (by decide); exact r.expVec_succ 0; exact r.expVec_succ 1]

private theorem ancestor_two_1 (Γ : DegeneracyGraph 2) (T : Γ.FinalNode) :
    Γ.ancestor T 1 = Γ.parent 1 T := by
  change Γ.ancestor T (1 : Fin 2).castSucc = _
  rw [Γ.ancestor_castSucc]; exact congrArg (Γ.parent 1) (Γ.ancestor_last T)

private theorem ancestor_three_2 (Γ : DegeneracyGraph 3) (T : Γ.FinalNode) :
    Γ.ancestor T 2 = Γ.parent 2 T := by
  change Γ.ancestor T (2 : Fin 3).castSucc = _
  rw [Γ.ancestor_castSucc]; exact congrArg (Γ.parent 2) (Γ.ancestor_last T)

private theorem two_layer_cont (Γ : DegeneracyGraph 2) (T : Γ.FinalNode) :
    (Γ.rankDataOfNode (by decide) T).cont 0 =
      (ordRank (Γ.children 1 (Γ.parent 1 T)) T).succPNat := by
  have h := Γ.ordRank_ancestor_eq_expVec_rankDataOfNode (by decide) T 1
  have ha : Γ.admissibleChildren 1 (Γ.ancestor T (1 : Fin 2).castSucc)
      ((Γ.rankDataOfNode (by decide) T).tailFrom 1) = Γ.children 1 (Γ.parent 1 T) := by
    rw [show Γ.ancestor T (1 : Fin 2).castSucc = Γ.parent 1 T from ancestor_two_1 Γ T]
    exact Γ.admissibleChildren_last (hL := by decide) _ _
  have he : (Γ.rankDataOfNode (by decide) T).expVec 1 =
      ((Γ.rankDataOfNode (by decide) T).cont 0 : ℕ) - 1 := RankData.expVec_succ _ 0
  rw [ha, show Γ.ancestor T (1 : Fin 2).succ = T from Γ.ancestor_last T, he] at h
  exact PNat.eq (by
    have := ((Γ.rankDataOfNode (by decide) T).cont 0).pos; rw [Nat.succPNat_coe]; omega)

private theorem two_layer_a (Γ : DegeneracyGraph 2) (T : Γ.FinalNode) :
    (Γ.rankDataOfNode (by decide) T).a =
      ordRank (Γ.survivingSet 1 (Γ.rankDataOfNode (by decide) T).cont) (Γ.parent 1 T) := by
  rw [DegeneracyGraph.rankDataOfNode_def]; dsimp only
  change ordRank (Γ.survivingSet 1 _) (Γ.ancestor T 1) = _; rw [ancestor_two_1]

private theorem three_layer_cont1 (Γ : DegeneracyGraph 3) (T : Γ.FinalNode) :
    (Γ.rankDataOfNode (by decide) T).cont 1 =
      (ordRank (Γ.children 2 (Γ.parent 2 T)) T).succPNat := by
  have h := Γ.ordRank_ancestor_eq_expVec_rankDataOfNode (by decide) T 2
  have ha : Γ.admissibleChildren 2 (Γ.ancestor T (2 : Fin 3).castSucc)
      ((Γ.rankDataOfNode (by decide) T).tailFrom 2) = Γ.children 2 (Γ.parent 2 T) := by
    rw [show Γ.ancestor T (2 : Fin 3).castSucc = Γ.parent 2 T from ancestor_three_2 Γ T]
    exact Γ.admissibleChildren_last (hL := by decide) _ _
  have he : (Γ.rankDataOfNode (by decide) T).expVec 2 =
      ((Γ.rankDataOfNode (by decide) T).cont 1 : ℕ) - 1 := RankData.expVec_succ _ 1
  rw [ha, show Γ.ancestor T (2 : Fin 3).succ = T from Γ.ancestor_last T, he] at h
  exact PNat.eq (by
    have := ((Γ.rankDataOfNode (by decide) T).cont 1).pos; rw [Nat.succPNat_coe]; omega)

private theorem three_layer_cont0 (Γ : DegeneracyGraph 3) (T : Γ.FinalNode) :
    (Γ.rankDataOfNode (by decide) T).cont 0 =
      (ordRank (Γ.admissibleChildren 1 (Γ.parent 1 (Γ.parent 2 T))
        (fun _ ↦ (Γ.rankDataOfNode (by decide) T).cont 1)) (Γ.parent 2 T)).succPNat := by
  have h := Γ.ordRank_ancestor_eq_expVec_rankDataOfNode (by decide) T 1
  have htail : (Γ.rankDataOfNode (by decide) T).tailFrom 1 =
      fun _ ↦ (Γ.rankDataOfNode (by decide) T).cont 1 := by
    ext ⟨k, hk⟩; obtain rfl : k = 0 := by dsimp at hk; omega
    rw [RankData.tailFrom_apply]; rfl
  have ha2 : Γ.ancestor T (1 : Fin 3).succ = Γ.parent 2 T := ancestor_three_2 Γ T
  rw [htail, Γ.ancestor_castSucc T 1, ha2, expVec_three _ 1] at h
  dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
  exact PNat.eq (by
    have := ((Γ.rankDataOfNode (by decide) T).cont 0).pos; rw [Nat.succPNat_coe]; omega)

private theorem three_layer_a (Γ : DegeneracyGraph 3) (T : Γ.FinalNode) :
    (Γ.rankDataOfNode (by decide) T).a =
      ordRank (Γ.survivingSet 1 (Γ.rankDataOfNode (by decide) T).cont)
        (Γ.parent 1 (Γ.parent 2 T)) := by
  have ha1 : Γ.ancestor T 1 = Γ.parent 1 (Γ.parent 2 T) := by
    change Γ.ancestor T (1 : Fin 3).castSucc = _
    rw [Γ.ancestor_castSucc T 1]; exact congrArg (Γ.parent 1) (ancestor_three_2 Γ T)
  rw [DegeneracyGraph.rankDataOfNode_def]; dsimp only
  change ordRank (Γ.survivingSet 1 _) (Γ.ancestor T 1) = _; rw [ha1]

private theorem earlierAdmissible_two_1 (Γ : DegeneracyGraph 2) (T : Γ.FinalNode) :
    Γ.earlierAdmissible (by decide) T 1 = {w ∈ Γ.children 1 (Γ.parent 1 T) | w < T} := by
  rw [DegeneracyGraph.earlierAdmissible_def]
  change {w ∈ Γ.admissibleChildren 1 (Γ.ancestor T (1 : Fin 2).castSucc) _ |
    w < Γ.ancestor T (Fin.last 2)} = _
  rw [show Γ.ancestor T (1 : Fin 2).castSucc = Γ.parent 1 T from ancestor_two_1 Γ T,
    show Γ.admissibleChildren 1 (Γ.parent 1 T)
      ((Γ.rankDataOfNode (by decide) T).tailFrom 1) = Γ.children 1 (Γ.parent 1 T) from
      Γ.admissibleChildren_last (hL := by decide) _ _,
    Γ.ancestor_last]

private theorem earlierAdmissible_three_2 (Γ : DegeneracyGraph 3) (T : Γ.FinalNode) :
    Γ.earlierAdmissible (by decide) T 2 = {w ∈ Γ.children 2 (Γ.parent 2 T) | w < T} := by
  rw [DegeneracyGraph.earlierAdmissible_def]
  change {w ∈ Γ.admissibleChildren 2 (Γ.ancestor T (2 : Fin 3).castSucc) _ |
    w < Γ.ancestor T (Fin.last 3)} = _
  rw [show Γ.ancestor T (2 : Fin 3).castSucc = Γ.parent 2 T from ancestor_three_2 Γ T,
    show Γ.admissibleChildren 2 (Γ.parent 2 T)
      ((Γ.rankDataOfNode (by decide) T).tailFrom 2) = Γ.children 2 (Γ.parent 2 T) from
      Γ.admissibleChildren_last (hL := by decide) _ _,
    Γ.ancestor_last]

/-! ### 1. Two-layer triangular example `D = (2, 4)`, `p₁ = [2, 2]` (`fig:D24`, `eq:R1d2`) -/

section ExampleD24

/-- Two-layer degeneracy graph with $D = (2, 4)$ and $p_1 = [2, 2]$ (`fig:D24`). -/
@[expose] def graphD24 : DegeneracyGraph 2 :=
  DegeneracyGraph.ofChildCounts ![1, 2, 4] rfl ![[2], [2, 2]] (by decide) (by decide) (by decide)

private theorem graphD24_parent_one (v : graphD24.Node 2) :
    graphD24.parent 1 v = if v.1 < 2 then ⟨0, by decide⟩ else ⟨1, by decide⟩ := by
  rcases fin_eq4 v rfl with rfl | rfl | rfl | rfl <;> exact parent_ofChildCounts_eq (by decide)

private theorem graphD24_children_one (u : graphD24.Node 1) :
    graphD24.children 1 u = if u.1 = 0 then {⟨0, by decide⟩, ⟨1, by decide⟩}
      else {⟨2, by decide⟩, ⟨3, by decide⟩} := by
  rcases fin_eq2 u rfl with rfl | rfl <;>
    exact children_eq_of_parent_eq graphD24 1 _ graphD24_parent_one _ _ (by decide)

private theorem graphD24_anc0 (v : graphD24.FinalNode) :
    graphD24.ancestor v (0 : Fin 2).succ = ![0, 0, 1, 1] v :=
  (ancestor_two_1 graphD24 v).trans
    (by rw [graphD24_parent_one]; rcases fin_eq4 v rfl with rfl | rfl | rfl | rfl <;> decide)

/-- Survival set $R_1(d_2) = S^{(1)}_{[d_2]} = \{0, 1\}$ for $d_2 \in \{1, 2\}$ (`eq:R1d2`). -/
theorem graphD24_survivingSet_one (d : Fin 1 → ℕ+) (hd : (d 0 : ℕ) ≤ 2) :
    graphD24.survivingSet 1 d = Finset.univ := by
  ext u; simp only [Finset.mem_univ, iff_true]
  refine (graphD24.mem_survivingSet_penultimate (hL := by decide) d u).mpr ?_
  have hc : (graphD24.children 1 u).card = 2 := by
    rcases fin_eq2 u rfl with rfl | rfl <;> (rw [graphD24_children_one]; decide)
  rw [contHead_apply]; change (d 0 : ℕ) ≤ (graphD24.children 1 u).card; omega

theorem graphD24_admissibleChildren_zero (d : Fin 1 → ℕ+) (hd : (d 0 : ℕ) ≤ 2) :
    graphD24.admissibleChildren 0 graphD24.root d = {0, 1} :=
  ((graphD24.admissibleChildren_zero (hL := by decide) graphD24.root d).trans
    (graphD24_survivingSet_one d hd)).trans (by decide)

/-- Explicit rank data $(a, d_2)$ for all four final nodes of `graphD24`. -/
theorem graphD24_rankDataOfNode (T : graphD24.FinalNode) :
    graphD24.rankDataOfNode (by decide) T =
      ![⟨0, fun _ ↦ 1⟩, ⟨0, fun _ ↦ 2⟩, ⟨1, fun _ ↦ 1⟩, ⟨1, fun _ ↦ 2⟩] T := by
  have hc (T' : graphD24.FinalNode) : (graphD24.rankDataOfNode (by decide) T').cont =
      ![fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 2] T' := by
    ext k; obtain rfl : k = 0 := Fin.ext (by have := k.isLt; omega)
    rw [two_layer_cont, graphD24_parent_one, graphD24_children_one, ordRank_def]
    rcases fin_eq4 T' rfl with rfl | rfl | rfl | rfl <;> decide
  have ha (k : graphD24.FinalNode) :
      (graphD24.rankDataOfNode (by decide) k).a = ![0, 0, 1, 1] k := by
    rw [two_layer_a, hc, graphD24_survivingSet_one _
      (by rcases fin_eq4 k rfl with rfl | rfl | rfl | rfl <;> decide),
      graphD24_parent_one, ordRank_def]
    rcases fin_eq4 k rfl with rfl | rfl | rfl | rfl <;> decide
  rcases fin_eq4 T rfl with rfl | rfl | rfl | rfl <;> exact RankData.ext (ha _) (hc _)

/-- Graph monomials $m_T$ of `graphD24`: $1, C_2, C_1, C_1 C_2$. -/
theorem graphD24_graphMonomial (R : Type*) [CommSemiring R] (T : graphD24.FinalNode) :
    graphD24.graphMonomial R (by decide) T =
      ![1, MvPolynomial.X 1, MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] T := by
  rw [DegeneracyGraph.graphMonomial_def, graphD24_rankDataOfNode,
    graphMonomialPoly_eq_mul_prod R (by decide), Fin.prod_univ_one]
  rcases fin_eq4 T rfl with rfl | rfl | rfl | rfl <;> simp

private theorem graphD24_earlierAdmissible (T : graphD24.FinalNode) (j : Fin 2) :
    graphD24.earlierAdmissible (by decide) T j =
      ![ ![∅, ∅], ![∅, {0}], ![{0}, ∅], ![{0}, {2}] ] T j := by
  rcases fin_eq2 j rfl with rfl | rfl
  · rw [DegeneracyGraph.earlierAdmissible_def,
      show (0 : Fin 2) = ⟨0, by decide⟩ from rfl, RankData.tailFrom_zero (by decide),
      graphD24.admissibleChildren_zero, graphD24_rankDataOfNode]
    change {w ∈ graphD24.survivingSet 1 _ | w < graphD24.ancestor T 1} = _
    rw [show graphD24.ancestor T 1 = ![0, 0, 1, 1] T from graphD24_anc0 T]
    rcases fin_eq4 T rfl with rfl | rfl | rfl | rfl <;>
      · rw [graphD24_survivingSet_one _ (by decide)]; decide
  · rw [earlierAdmissible_two_1, graphD24_parent_one, graphD24_children_one]
    rcases fin_eq4 T rfl with rfl | rfl | rfl | rfl <;> decide

/-- Graph Newton polynomials $N_T$ of `graphD24`. -/
theorem graphD24_graphNewtonPoly {R : Type*} [CommRing R] (x : graphD24.Eigenvalues R)
    (T : graphD24.FinalNode) :
    graphD24.graphNewtonPoly x (by decide) T =
      ![1, MvPolynomial.X 1 - MvPolynomial.C (x 1 0), MvPolynomial.X 0 - MvPolynomial.C (x 0 0),
        (MvPolynomial.X 0 - MvPolynomial.C (x 0 0)) * (MvPolynomial.X 1 - MvPolynomial.C (x 1 2))]
        T := by
  rw [DegeneracyGraph.graphNewtonPoly_def, Fin.prod_univ_two]
  simp only [DegeneracyGraph.graphNewtonLayerFactor_def, graphD24_earlierAdmissible]
  rcases fin_eq4 T rfl with rfl | rfl | rfl | rfl <;> simp

/-- Lower triangularity of $\mathcal{N}$ for $D = (2, 4)$, $p_1 = [2, 2]$ (`rem:nontri`). -/
theorem graphD24_isLowerTriangular {R : Type*} [CommRing R] (x : graphD24.Eigenvalues R) :
    (graphD24.newtonEvalMatrix x (by decide)).IsLowerTriangular := by
  refine graphD24.blockTriangular_newtonEvalMatrix_of_initialSegment x (by decide) ?_
  rw [graphD24.all_admissible_initialSegment_two_layer_iff]
  intro u u' _; rcases fin_eq2 u rfl with rfl | rfl <;> rcases fin_eq2 u' rfl with rfl | rfl <;>
    (simp_rw [graphD24_children_one]; decide)

/-- Determinant of $\mathcal{N}$ for $D = (2, 4)$, $p_1 = [2, 2]$ (`fig:D24`). -/
theorem det_graphD24_newtonEvalMatrix {R : Type*} [CommRing R] (x : graphD24.Eigenvalues R) :
    (graphD24.newtonEvalMatrix x (by decide)).det =
      (x 0 1 - x 0 0) ^ 2 * (x 1 1 - x 1 0) * (x 1 3 - x 1 2) := by
  rw [Matrix.det_of_isLowerTriangular _ (graphD24_isLowerTriangular x)]
  have hprod : (∏ T : graphD24.FinalNode, graphD24.newtonEvalMatrix x (by decide) T T) =
      graphD24.newtonEvalMatrix x (by decide) 0 0 * graphD24.newtonEvalMatrix x (by decide) 1 1 *
      graphD24.newtonEvalMatrix x (by decide) 2 2 * graphD24.newtonEvalMatrix x (by decide) 3 3 :=
    Fin.prod_univ_four fun k : Fin 4 ↦ graphD24.newtonEvalMatrix x (by decide) k k
  have hanc1 (v : graphD24.FinalNode) : graphD24.ancestor v (1 : Fin 2).succ = v :=
    graphD24.ancestor_last v
  have hd (T : graphD24.FinalNode) : graphD24.newtonEvalMatrix x (by decide) T T =
      ![1, x 1 1 - x 1 0, x 0 1 - x 0 0, (x 0 1 - x 0 0) * (x 1 3 - x 1 2)] T := by
    rw [DegeneracyGraph.newtonEvalMatrix_apply, graphD24_graphNewtonPoly]
    rcases fin_eq4 T rfl with rfl | rfl | rfl | rfl
    · change graphD24.evalAtNode x 0 1 = 1
      rw [DegeneracyGraph.evalAtNode_one]
    · change graphD24.evalAtNode x 1 (MvPolynomial.X 1 - MvPolynomial.C (x 1 0)) = _
      simp only [DegeneracyGraph.evalAtNode_sub, DegeneracyGraph.evalAtNode_X,
        DegeneracyGraph.evalAtNode_C, hanc1]; rfl
    · change graphD24.evalAtNode x 2 (MvPolynomial.X 0 - MvPolynomial.C (x 0 0)) = _
      simp only [DegeneracyGraph.evalAtNode_sub, DegeneracyGraph.evalAtNode_X,
        DegeneracyGraph.evalAtNode_C, graphD24_anc0]; rfl
    · change graphD24.evalAtNode x 3 ((MvPolynomial.X 0 - MvPolynomial.C (x 0 0)) *
        (MvPolynomial.X 1 - MvPolynomial.C (x 1 2))) = _
      simp only [DegeneracyGraph.evalAtNode_mul, DegeneracyGraph.evalAtNode_sub,
        DegeneracyGraph.evalAtNode_X, DegeneracyGraph.evalAtNode_C, graphD24_anc0, hanc1]; rfl
  rw [hprod, hd 0, hd 1, hd 2, hd 3]
  change 1 * (x 1 1 - x 1 0) * (x 0 1 - x 0 0) * ((x 0 1 - x 0 0) * (x 1 3 - x 1 2)) = _; ring

end ExampleD24

/-! ### 2. Two-layer non-triangular example `D = (2, 3)`, `p₁ = [1, 2]` (`fig:L2`, `eq:E23`) -/

section ExampleD23

/-- Two-layer degeneracy graph with $D = (2, 3)$ and $p_1 = [1, 2]$ (`fig:L2`). -/
@[expose] def graphD23 : DegeneracyGraph 2 :=
  DegeneracyGraph.ofChildCounts ![1, 2, 3] rfl ![[2], [1, 2]] (by decide) (by decide) (by decide)

private theorem graphD23_parent_one (v : graphD23.Node 2) :
    graphD23.parent 1 v = if v.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩ := by
  rcases fin_eq3 v rfl with rfl | rfl | rfl <;> exact parent_ofChildCounts_eq (by decide)

private theorem graphD23_children_one (u : graphD23.Node 1) :
    graphD23.children 1 u = if u.1 = 0 then {⟨0, by decide⟩}
      else {⟨1, by decide⟩, ⟨2, by decide⟩} := by
  rcases fin_eq2 u rfl with rfl | rfl <;>
    exact children_eq_of_parent_eq graphD23 1 _ graphD23_parent_one _ _ (by decide)

private theorem graphD23_anc0 (v : graphD23.FinalNode) :
    graphD23.ancestor v (0 : Fin 2).succ = ![0, 1, 1] v :=
  (ancestor_two_1 graphD23 v).trans
    (by rw [graphD23_parent_one]; rcases fin_eq3 v rfl with rfl | rfl | rfl <;> decide)

/-- Survival set $R_1(2) = S^{(1)}_{[2]} = \{1\}$ (in zero-based `Fin 2`) for $D = (2, 3)$. -/
theorem graphD23_survivingSet_one_two : graphD23.survivingSet 1 (fun _ ↦ 2) = {1} := by
  ext u; refine (graphD23.mem_survivingSet_penultimate (hL := by decide) (fun _ ↦ 2) u).trans ?_
  rw [contHead_apply]; change 2 ≤ (graphD23.children 1 u).card ↔ u ∈ ({1} : Finset _)
  rcases fin_eq2 u rfl with rfl | rfl <;> (rw [graphD23_children_one]; decide)

theorem graphD23_admissibleChildren_zero_two :
    graphD23.admissibleChildren 0 graphD23.root (fun _ ↦ 2) = {1} :=
  (graphD23.admissibleChildren_zero (hL := by decide) graphD23.root _).trans
    graphD23_survivingSet_one_two

/-- Explicit rank data $(a, d_2)$ for all three final nodes of `graphD23`. -/
theorem graphD23_rankDataOfNode (T : graphD23.FinalNode) :
    graphD23.rankDataOfNode (by decide) T =
      ![⟨0, fun _ ↦ 1⟩, ⟨1, fun _ ↦ 1⟩, ⟨0, fun _ ↦ 2⟩] T := by
  have hc (T' : graphD23.FinalNode) : (graphD23.rankDataOfNode (by decide) T').cont =
      ![fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 2] T' := by
    ext k; obtain rfl : k = 0 := Fin.ext (by have := k.isLt; omega)
    rw [two_layer_cont, graphD23_parent_one, graphD23_children_one, ordRank_def]
    rcases fin_eq3 T' rfl with rfl | rfl | rfl <;> decide
  have ha (k : graphD23.FinalNode) :
      (graphD23.rankDataOfNode (by decide) k).a = ![0, 1, 0] k := by
    rw [two_layer_a, hc]; rcases fin_eq3 k rfl with rfl | rfl | rfl <;> [
      (change ordRank (graphD23.survivingSet 1 (fun _ ↦ 1)) _ = _;
        rw [graphD23.survivingSet_ones]);
      (change ordRank (graphD23.survivingSet 1 (fun _ ↦ 1)) _ = _;
        rw [graphD23.survivingSet_ones]);
      (change ordRank (graphD23.survivingSet 1 (fun _ ↦ 2)) _ = _;
        rw [graphD23_survivingSet_one_two])] <;> (rw [graphD23_parent_one, ordRank_def]; decide)
  rcases fin_eq3 T rfl with rfl | rfl | rfl <;> exact RankData.ext (ha _) (hc _)

private theorem graphD23_earlierAdmissible (T : graphD23.FinalNode) (j : Fin 2) :
    graphD23.earlierAdmissible (by decide) T j = ![ ![∅, ∅], ![{0}, ∅], ![∅, {1}] ] T j := by
  rcases fin_eq2 j rfl with rfl | rfl
  · rw [DegeneracyGraph.earlierAdmissible_def,
      show (0 : Fin 2) = ⟨0, by decide⟩ from rfl, RankData.tailFrom_zero (by decide),
      graphD23.admissibleChildren_zero, graphD23_rankDataOfNode]
    change {w ∈ graphD23.survivingSet 1 _ | w < graphD23.ancestor T 1} = _
    rw [show graphD23.ancestor T 1 = ![0, 1, 1] T from graphD23_anc0 T]
    rcases fin_eq3 T rfl with rfl | rfl | rfl <;> [
      (change {w ∈ graphD23.survivingSet 1 (fun _ ↦ 1) | _} = _;
        rw [graphD23.survivingSet_ones]);
      (change {w ∈ graphD23.survivingSet 1 (fun _ ↦ 1) | _} = _;
        rw [graphD23.survivingSet_ones]);
      (change {w ∈ graphD23.survivingSet 1 (fun _ ↦ 2) | _} = _;
        rw [graphD23_survivingSet_one_two])] <;> decide
  · rw [earlierAdmissible_two_1, graphD23_parent_one, graphD23_children_one]
    rcases fin_eq3 T rfl with rfl | rfl | rfl <;> decide

/-- Graph Newton polynomials of `graphD23`: $1$, $C_1 - x^{(1)}_1$, $C_2 - x^{(2)}_{T_2}$. -/
theorem graphD23_graphNewtonPoly {R : Type*} [CommRing R] (x : graphD23.Eigenvalues R)
    (T : graphD23.FinalNode) :
    graphD23.graphNewtonPoly x (by decide) T =
      ![1, MvPolynomial.X 0 - MvPolynomial.C (x 0 0),
        MvPolynomial.X 1 - MvPolynomial.C (x 1 1)] T := by
  rw [DegeneracyGraph.graphNewtonPoly_def, Fin.prod_univ_two]
  simp only [DegeneracyGraph.graphNewtonLayerFactor_def, graphD23_earlierAdmissible]
  rcases fin_eq3 T rfl with rfl | rfl | rfl <;> simp

/-- Explicit $3 \times 3$ Newton evaluation matrix $\mathcal{N}$ for $D = (2, 3)$ (`eq:E23`). -/
theorem graphD23_newtonEvalMatrix_eq {R : Type*} [CommRing R] (x : graphD23.Eigenvalues R) :
    graphD23.newtonEvalMatrix x (by decide) =
      !![1, 0, x 1 0 - x 1 1; 1, x 0 1 - x 0 0, 0; 1, x 0 1 - x 0 0, x 1 2 - x 1 1] := by
  ext T' T; rw [DegeneracyGraph.newtonEvalMatrix_apply, graphD23_graphNewtonPoly]
  have hanc1 : graphD23.ancestor T' (1 : Fin 2).succ = T' := graphD23.ancestor_last T'
  rcases fin_eq3 T rfl with rfl | rfl | rfl <;> [
    change graphD23.evalAtNode x T' 1 = _;
    change graphD23.evalAtNode x T' (MvPolynomial.X 0 - MvPolynomial.C (x 0 0)) = _;
    change graphD23.evalAtNode x T' (MvPolynomial.X 1 - MvPolynomial.C (x 1 1)) = _] <;>
    (simp only [DegeneracyGraph.evalAtNode_one, DegeneracyGraph.evalAtNode_sub,
      DegeneracyGraph.evalAtNode_X, DegeneracyGraph.evalAtNode_C, graphD23_anc0, hanc1];
     rcases fin_eq3 T' rfl with rfl | rfl | rfl <;> first | exact sub_self _ | rfl)

/-- Determinant of $\mathcal{N}$ for $D = (2, 3)$ (`eq:E23`). -/
theorem det_graphD23_newtonEvalMatrix {R : Type*} [CommRing R] (x : graphD23.Eigenvalues R) :
    (graphD23.newtonEvalMatrix x (by decide)).det = (x 0 1 - x 0 0) * (x 1 2 - x 1 1) := by
  rw [graphD23_newtonEvalMatrix_eq]
  change (!![1, 0, x 1 0 - x 1 1; 1, x 0 1 - x 0 0, 0;
      1, x 0 1 - x 0 0, x 1 2 - x 1 1] : Matrix (Fin 3) (Fin 3) R).det = _
  rw [Matrix.det_fin_three]; simp

/-- Sibling Newton factor matrix $W$ in $\mathcal{N} = W \mathcal{N}'$ (`eq:E23factor`). -/
@[expose] def graphD23FactorW {R : Type*} [CommRing R] (x : graphD23.Eigenvalues R) :
    Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; 0, 1, 0; 0, 1, x 1 2 - x 1 1]

/-- Block-triangular reduced matrix $\mathcal{N}'$ in $\mathcal{N} = W \mathcal{N}'$
(`eq:E23after`). -/
@[expose] def graphD23ReducedN' {R : Type*} [CommRing R] (x : graphD23.Eigenvalues R) :
    Matrix (Fin 3) (Fin 3) R := !![1, 0, x 1 0 - x 1 1; 1, x 0 1 - x 0 0, 0; 0, 0, 1]

/-- Matrix factorization $\mathcal{N} = W \mathcal{N}'$ (`eq:E23after`, `eq:E23factor`). -/
theorem graphD23_newtonEvalMatrix_eq_mul {R : Type*} [CommRing R] (x : graphD23.Eigenvalues R) :
    graphD23.newtonEvalMatrix x (by decide) = graphD23FactorW x * graphD23ReducedN' x := by
  rw [graphD23_newtonEvalMatrix_eq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [graphD23FactorW, graphD23ReducedN', Matrix.mul_apply, Fin.sum_univ_three]

theorem graphD23FactorW_isLowerTriangular {R : Type*} [CommRing R] (x : graphD23.Eigenvalues R) :
    (graphD23FactorW x).IsLowerTriangular := fun i j hij ↦ by
  rw [OrderDual.toDual_lt_toDual] at hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [graphD23FactorW]

theorem graphD23ReducedN'_blockTriangular {R : Type*} [CommRing R] (x : graphD23.Eigenvalues R) :
    (graphD23ReducedN' x).BlockTriangular (fun i : Fin 3 ↦ if i.1 < 2 then (0 : ℕ) else 1) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> simp [graphD23ReducedN']

/-- Every row of `graphD23.newtonEvalMatrix` has at least two nonzero entries under generic
eigenvalues (`sec:evalNewton`). -/
theorem graphD23_row_nonzero_card {R : Type*} [CommRing R] [Nontrivial R]
    (x : graphD23.Eigenvalues R) (hx0 : x 0 0 ≠ x 0 1) (hx10 : x 1 0 ≠ x 1 1)
    (hx12 : x 1 2 ≠ x 1 1) (i : Fin 3) :
    ∃ s : Finset (Fin 3), s.card = 2 ∧
      ∀ j ∈ s, graphD23.newtonEvalMatrix x (by decide) i j ≠ 0 := by
  rw [graphD23_newtonEvalMatrix_eq]; fin_cases i
  · exact ⟨{0, 2}, by decide, by simp [sub_ne_zero.mpr hx10]⟩
  · exact ⟨{0, 1}, by decide, by simp [sub_ne_zero.mpr hx0.symm]⟩
  · exact ⟨{0, 2}, by decide, by simp [sub_ne_zero.mpr hx12]⟩

/-- No row/column permutation makes `graphD23.newtonEvalMatrix` lower or upper triangular under
generic eigenvalues (`sec:evalNewton` L892–894). -/
theorem graphD23_not_triangular_reindex {R : Type*} [CommRing R] [Nontrivial R]
    (x : graphD23.Eigenvalues R) (hx0 : x 0 0 ≠ x 0 1) (hx10 : x 1 0 ≠ x 1 1)
    (hx12 : x 1 2 ≠ x 1 1) (σ τ : Equiv.Perm (Fin 3)) :
    ¬(Matrix.reindex σ τ (graphD23.newtonEvalMatrix x (by decide))).IsLowerTriangular ∧
    ¬(Matrix.reindex σ τ (graphD23.newtonEvalMatrix x (by decide))).IsUpperTriangular := by
  have huniq : ∀ i c₁ c₂ : Fin 3, graphD23.newtonEvalMatrix x (by decide) i c₁ = 0 →
      graphD23.newtonEvalMatrix x (by decide) i c₂ = 0 → c₁ = c₂ := by
    have h01 := sub_ne_zero.mpr hx0.symm; have h10 := sub_ne_zero.mpr hx10
    have h12 := sub_ne_zero.mpr hx12
    intro i c₁ c₂ hc₁ hc₂; rw [graphD23_newtonEvalMatrix_eq] at hc₁ hc₂
    fin_cases i <;> [fin_cases c₁ <;> simp [h10] at hc₁;
      fin_cases c₁ <;> simp [h01] at hc₁; fin_cases c₁ <;> simp [h01, h12] at hc₁] <;>
      [fin_cases c₂ <;> simp [h10] at hc₂; fin_cases c₂ <;> simp [h01] at hc₂] <;> rfl
  refine ⟨fun hLow ↦ (by decide : (1 : Fin 3) ≠ 2) (τ.symm.injective (huniq _ _ _
      (hLow (by decide : (0 : Fin 3) < 1)) (hLow (by decide : (0 : Fin 3) < 2)))),
    fun hUp ↦ (by decide : (0 : Fin 3) ≠ 1) (τ.symm.injective (huniq _ _ _
      (hUp (by decide : (0 : Fin 3) < 2)) (hUp (by decide : (1 : Fin 3) < 2))))⟩

end ExampleD23

/-! ### 3. Three-layer non-nested example `D = (2, 3, 4)` (`rem:L3`, `rem:nested`) -/

section ExampleD234

/-- Three-layer degeneracy graph with $D = (2, 3, 4)$, $p_1 = [1, 2]$, $c_2 = [2, 1, 1]$
(`rem:L3`). -/
@[expose] def graphD234 : DegeneracyGraph 3 :=
  DegeneracyGraph.ofChildCounts ![1, 2, 3, 4] rfl ![[2], [1, 2], [2, 1, 1]]
    (by decide) (by decide) (by decide)

/-- Swapped-$V_1$ twin of `graphD234` with $p_1 = [2, 1]$, $c_2 = [1, 1, 2]$. -/
@[expose] def graphD234Swapped : DegeneracyGraph 3 :=
  DegeneracyGraph.ofChildCounts ![1, 2, 3, 4] rfl ![[2], [2, 1], [1, 1, 2]]
    (by decide) (by decide) (by decide)

private theorem graphD234_parent_one (v : graphD234.Node 2) :
    graphD234.parent 1 v = if v.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩ := by
  rcases fin_eq3 v rfl with rfl | rfl | rfl <;> exact parent_ofChildCounts_eq (by decide)

private theorem graphD234_parent_two (v : graphD234.Node 3) :
    graphD234.parent 2 v =
      if v.1 < 2 then ⟨0, by decide⟩ else if v.1 = 2 then ⟨1, by decide⟩ else ⟨2, by decide⟩ := by
  rcases fin_eq4 v rfl with rfl | rfl | rfl | rfl <;> exact parent_ofChildCounts_eq (by decide)

private theorem graphD234_children_one (u : graphD234.Node 1) :
    graphD234.children 1 u = if u.1 = 0 then {⟨0, by decide⟩}
      else {⟨1, by decide⟩, ⟨2, by decide⟩} := by
  rcases fin_eq2 u rfl with rfl | rfl <;>
    exact children_eq_of_parent_eq graphD234 1 _ graphD234_parent_one _ _ (by decide)

private theorem graphD234_children_two (u : graphD234.Node 2) :
    graphD234.children 2 u = if u.1 = 0 then {⟨0, by decide⟩, ⟨1, by decide⟩}
      else if u.1 = 1 then {⟨2, by decide⟩} else {⟨3, by decide⟩} := by
  rcases fin_eq3 u rfl with rfl | rfl | rfl <;>
    exact children_eq_of_parent_eq graphD234 2 _ graphD234_parent_two _ _ (by decide)

private theorem graphD234_card_children_two (w : graphD234.Node 2) :
    (graphD234.children 2 w).card = if w.1 = 0 then 2 else 1 := by
  rcases fin_eq3 w rfl with rfl | rfl | rfl <;>
    exact (DegeneracyGraph.card_children_ofChildCounts _ _ _ _ _ _ 2 _).trans rfl

private theorem graphD234_anc1 (v : graphD234.FinalNode) :
    graphD234.ancestor v (1 : Fin 3).succ = ![0, 0, 1, 2] v :=
  (ancestor_three_2 graphD234 v).trans
    (by rw [graphD234_parent_two]; rcases fin_eq4 v rfl with rfl | rfl | rfl | rfl <;> decide)

private theorem graphD234_anc0 (v : graphD234.FinalNode) :
    graphD234.ancestor v (0 : Fin 3).succ = ![0, 0, 1, 1] v := by
  change graphD234.ancestor v (1 : Fin 3).castSucc = _
  rw [graphD234.ancestor_castSucc]
  exact (congrArg (graphD234.parent 1) (graphD234_anc1 v)).trans (by
    rw [graphD234_parent_one]; rcases fin_eq4 v rfl with rfl | rfl | rfl | rfl <;> decide)

private theorem graphD234_survivingSet_two (d : Fin 1 → ℕ+) :
    graphD234.survivingSet 2 d =
      if (d 0 : ℕ) ≤ 1 then Finset.univ else if (d 0 : ℕ) = 2 then {0} else ∅ := by
  ext w; refine (graphD234.mem_survivingSet_penultimate (hL := by decide) d w).trans ?_
  rw [contHead_apply]; change (d 0 : ℕ) ≤ (graphD234.children 2 w).card ↔ _
  rw [graphD234_card_children_two]; have := (d 0).pos
  rcases fin_eq3 w rfl with rfl | rfl | rfl <;> [
    change (d 0 : ℕ) ≤ 2 ↔ (0 : graphD234.Node 2) ∈ _;
    change (d 0 : ℕ) ≤ 1 ↔ (1 : graphD234.Node 2) ∈ _;
    change (d 0 : ℕ) ≤ 1 ↔ (2 : graphD234.Node 2) ∈ _] <;>
    (split_ifs <;> simp [show (1 : graphD234.Node 2) ≠ 0 by decide,
      show (2 : graphD234.Node 2) ≠ 0 by decide] <;> omega)

private theorem graphD234_survivingSet_one_11 :
    graphD234.survivingSet 1 ![1, 1] = Finset.univ := by
  rw [show (![1, 1] : Fin 2 → ℕ+) = fun _ ↦ 1 by ext k; rcases fin_eq2 k rfl with rfl | rfl <;> rfl]
  exact graphD234.survivingSet_ones 1

private theorem graphD234_survivingSet_one_12 : graphD234.survivingSet 1 ![1, 2] = {0} := by
  ext u; change u ∈ graphD234.survivingSet (1 : Fin 3).castSucc ![1, 2] ↔ _
  have ht : contTail (1 : Fin 3) (![1, 2] : Fin _ → ℕ+) = ![2] := by ext k; simp
  have hs2 : graphD234.survivingSet (1 : Fin 3).succ ![2] = {0} := graphD234_survivingSet_two ![2]
  rw [graphD234.mem_survivingSet_castSucc, ht, hs2, contHead_apply]
  rcases fin_eq2 u rfl with rfl | rfl <;> (rw [graphD234_children_one]; decide)

private theorem graphD234_survivingSet_one_21 : graphD234.survivingSet 1 ![2, 1] = {1} := by
  ext u; change u ∈ graphD234.survivingSet (1 : Fin 3).castSucc ![2, 1] ↔ _
  have ht : contTail (1 : Fin 3) (![2, 1] : Fin _ → ℕ+) = fun _ ↦ 1 := by ext k; simp
  rw [graphD234.mem_survivingSet_castSucc, ht, graphD234.survivingSet_ones, Finset.inter_univ,
    contHead_apply]
  rcases fin_eq2 u rfl with rfl | rfl <;> (rw [graphD234_children_one]; decide)

/-- Explicit rank data $(a, d_2, d_3)$ for all four final nodes of `graphD234`. -/
theorem graphD234_rankDataOfNode (T : graphD234.FinalNode) :
    graphD234.rankDataOfNode (by decide) T =
      ![⟨0, ![1, 1]⟩, ⟨0, ![1, 2]⟩, ⟨1, ![1, 1]⟩, ⟨0, ![2, 1]⟩] T := by
  have hc1 (T' : graphD234.FinalNode) : (graphD234.rankDataOfNode (by decide) T').cont 1 =
      ![1, 2, 1, 1] T' := by
    rw [three_layer_cont1, graphD234_parent_two, graphD234_children_two, ordRank_def]
    rcases fin_eq4 T' rfl with rfl | rfl | rfl | rfl <;> decide
  have hc0 (T' : graphD234.FinalNode) : (graphD234.rankDataOfNode (by decide) T').cont 0 =
      ![1, 1, 1, 2] T' := by
    rw [three_layer_cont0, hc1, DegeneracyGraph.admissibleChildren_def]
    change (ordRank (graphD234.children 1 (graphD234.parent 1 (graphD234.parent 2 T')) ∩
      graphD234.survivingSet 2 _) (graphD234.parent 2 T')).succPNat = _
    rw [graphD234_survivingSet_two, graphD234_parent_two, graphD234_parent_one,
      graphD234_children_one, ordRank_def]
    rcases fin_eq4 T' rfl with rfl | rfl | rfl | rfl <;> decide
  have hc (T' : graphD234.FinalNode) : (graphD234.rankDataOfNode (by decide) T').cont =
      ![![1, 1], ![1, 2], ![1, 1], ![2, 1]] T' := by
    ext k; rcases fin_eq2 k rfl with rfl | rfl <;>
      [exact (hc0 T').trans (by rcases fin_eq4 T' rfl with rfl | rfl | rfl | rfl <;> decide);
       exact (hc1 T').trans (by rcases fin_eq4 T' rfl with rfl | rfl | rfl | rfl <;> decide)]
  have ha (k : graphD234.FinalNode) :
      (graphD234.rankDataOfNode (by decide) k).a = ![0, 0, 1, 0] k := by
    rw [three_layer_a, hc]; rcases fin_eq4 k rfl with rfl | rfl | rfl | rfl <;> [
      (change ordRank (graphD234.survivingSet 1 ![1, 1]) _ = _;
        rw [graphD234_survivingSet_one_11]);
      (change ordRank (graphD234.survivingSet 1 ![1, 2]) _ = _;
        rw [graphD234_survivingSet_one_12]);
      (change ordRank (graphD234.survivingSet 1 ![1, 1]) _ = _;
        rw [graphD234_survivingSet_one_11]);
      (change ordRank (graphD234.survivingSet 1 ![2, 1]) _ = _;
        rw [graphD234_survivingSet_one_21])]
      <;> (rw [graphD234_parent_two, graphD234_parent_one, ordRank_def]; decide)
  rcases fin_eq4 T rfl with rfl | rfl | rfl | rfl <;> exact RankData.ext (ha _) (hc _)

private theorem graphD234_earlierAdmissible (T : graphD234.FinalNode) (j : Fin 3) :
    graphD234.earlierAdmissible (by decide) T j =
      ![ ![∅, ∅, ∅], ![∅, ∅, {0}], ![{0}, ∅, ∅], ![∅, {1}, ∅] ] T j := by
  rcases fin_eq3 j rfl with rfl | rfl | rfl
  · rw [DegeneracyGraph.earlierAdmissible_def,
      show (0 : Fin 3) = ⟨0, by decide⟩ from rfl, RankData.tailFrom_zero (by decide),
      graphD234.admissibleChildren_zero, graphD234_rankDataOfNode]
    change {w ∈ graphD234.survivingSet 1 _ | w < graphD234.ancestor T 1} = _
    rw [show graphD234.ancestor T 1 = ![0, 0, 1, 1] T from graphD234_anc0 T]
    rcases fin_eq4 T rfl with rfl | rfl | rfl | rfl <;> [
      (change {w ∈ graphD234.survivingSet 1 ![1, 1] | _} = _; rw [graphD234_survivingSet_one_11]);
      (change {w ∈ graphD234.survivingSet 1 ![1, 2] | _} = _; rw [graphD234_survivingSet_one_12]);
      (change {w ∈ graphD234.survivingSet 1 ![1, 1] | _} = _; rw [graphD234_survivingSet_one_11]);
      (change {w ∈ graphD234.survivingSet 1 ![2, 1] | _} = _; rw [graphD234_survivingSet_one_21])]
      <;> decide
  · rw [DegeneracyGraph.earlierAdmissible_def]
    have htail : (graphD234.rankDataOfNode (by decide) T).tailFrom 1 =
        fun _ ↦ (graphD234.rankDataOfNode (by decide) T).cont 1 := by
      ext ⟨k, hk⟩; obtain rfl : k = 0 := by dsimp at hk; omega
      rw [RankData.tailFrom_apply]; rfl
    change {w ∈ graphD234.admissibleChildren 1 (graphD234.ancestor T (1 : Fin 3).castSucc) _ |
        w < graphD234.ancestor T (1 : Fin 3).succ} = _
    rw [show graphD234.admissibleChildren 1 (graphD234.ancestor T (1 : Fin 3).castSucc)
        ((graphD234.rankDataOfNode (by decide) T).tailFrom 1) =
        graphD234.children 1 (graphD234.ancestor T 1) ∩
          graphD234.survivingSet 2 (fun _ ↦ (graphD234.rankDataOfNode (by decide) T).cont 1) from
        by rw [DegeneracyGraph.admissibleChildren_def, htail]; rfl,
      graphD234_anc1 T, show graphD234.ancestor T 1 = ![0, 0, 1, 1] T from graphD234_anc0 T,
      graphD234_rankDataOfNode, graphD234_children_one]
    rcases fin_eq4 T rfl with rfl | rfl | rfl | rfl <;> [
      change {w ∈ _ ∩ graphD234.survivingSet 2 (fun _ ↦ 1) | _} = _;
      change {w ∈ _ ∩ graphD234.survivingSet 2 (fun _ ↦ 2) | _} = _;
      change {w ∈ _ ∩ graphD234.survivingSet 2 (fun _ ↦ 1) | _} = _;
      change {w ∈ _ ∩ graphD234.survivingSet 2 (fun _ ↦ 1) | _} = _]
      <;> (rw [graphD234_survivingSet_two]; decide)
  · rw [earlierAdmissible_three_2, graphD234_parent_two, graphD234_children_two]
    rcases fin_eq4 T rfl with rfl | rfl | rfl | rfl <;> decide

/-- Graph Newton polynomials of `graphD234` (`rem:L3`). -/
theorem graphD234_graphNewtonPoly {R : Type*} [CommRing R] (x : graphD234.Eigenvalues R)
    (T : graphD234.FinalNode) :
    graphD234.graphNewtonPoly x (by decide) T =
      ![1, MvPolynomial.X 2 - MvPolynomial.C (x 2 0), MvPolynomial.X 0 - MvPolynomial.C (x 0 0),
        MvPolynomial.X 1 - MvPolynomial.C (x 1 1)] T := by
  rw [DegeneracyGraph.graphNewtonPoly_def, Fin.prod_univ_three]
  simp only [DegeneracyGraph.graphNewtonLayerFactor_def, graphD234_earlierAdmissible]
  rcases fin_eq4 T rfl with rfl | rfl | rfl | rfl <;> simp

/-- Explicit $4 \times 4$ Newton evaluation matrix of `graphD234` (`rem:L3`). -/
theorem graphD234_newtonEvalMatrix_eq {R : Type*} [CommRing R] (x : graphD234.Eigenvalues R) :
    graphD234.newtonEvalMatrix x (by decide) =
      !![1, 0, 0, x 1 0 - x 1 1; 1, x 2 1 - x 2 0, 0, x 1 0 - x 1 1;
         1, x 2 2 - x 2 0, x 0 1 - x 0 0, 0;
         1, x 2 3 - x 2 0, x 0 1 - x 0 0, x 1 2 - x 1 1] := by
  ext T' T; rw [DegeneracyGraph.newtonEvalMatrix_apply, graphD234_graphNewtonPoly]
  have hanc2 : graphD234.ancestor T' (2 : Fin 3).succ = T' := graphD234.ancestor_last T'
  rcases fin_eq4 T rfl with rfl | rfl | rfl | rfl <;> [
    change graphD234.evalAtNode x T' 1 = _;
    change graphD234.evalAtNode x T' (MvPolynomial.X 2 - MvPolynomial.C (x 2 0)) = _;
    change graphD234.evalAtNode x T' (MvPolynomial.X 0 - MvPolynomial.C (x 0 0)) = _;
    change graphD234.evalAtNode x T' (MvPolynomial.X 1 - MvPolynomial.C (x 1 1)) = _] <;>
    (simp only [DegeneracyGraph.evalAtNode_one, DegeneracyGraph.evalAtNode_sub,
      DegeneracyGraph.evalAtNode_X, DegeneracyGraph.evalAtNode_C,
      graphD234_anc0, graphD234_anc1, hanc2];
     rcases fin_eq4 T' rfl with rfl | rfl | rfl | rfl <;> first | exact sub_self _ | rfl)

theorem graphD234_newtonEvalMatrix_zero_three {R : Type*} [CommRing R]
    (x : graphD234.Eigenvalues R) :
    graphD234.newtonEvalMatrix x (by decide) 0 3 = x 1 0 - x 1 1 := by
  rw [graphD234_newtonEvalMatrix_eq]; rfl

/-- Determinant of $\mathcal{N}$ for `graphD234` (`rem:L3`). -/
theorem det_graphD234_newtonEvalMatrix {R : Type*} [CommRing R] (x : graphD234.Eigenvalues R) :
    (graphD234.newtonEvalMatrix x (by decide)).det =
      (x 2 1 - x 2 0) * (x 0 1 - x 0 0) * (x 1 2 - x 1 1) := by
  rw [graphD234_newtonEvalMatrix_eq]
  let M : Matrix (Fin 4) (Fin 4) R :=
    !![1, 0, 0, x 1 0 - x 1 1; 1, x 2 1 - x 2 0, 0, x 1 0 - x 1 1;
       1, x 2 2 - x 2 0, x 0 1 - x 0 0, 0; 1, x 2 3 - x 2 0, x 0 1 - x 0 0, x 1 2 - x 1 1]
  have h0 : M 0 0 = 1 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = x 1 0 - x 1 1 := ⟨rfl, rfl, rfl, rfl⟩
  change M.det = _
  rw [Matrix.det_succ_row M 0, Fin.sum_univ_four, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
  simp only [zero_mul, mul_zero, add_zero, Matrix.det_fin_three]; simp [M, Fin.succAbove]; ring

private theorem graphD234_partitionRowLen (u : graphD234.Node 1) (r : ℕ+) :
    graphD234.partitionRowLen (by decide) u r =
      if u.1 = 0 then (if (r : ℕ) ≤ 2 then 1 else 0) else (if (r : ℕ) ≤ 1 then 2 else 0) := by
  rw [DegeneracyGraph.partitionRowLen_def]
  change ((graphD234.children 1 u).filter fun w ↦
    (r : ℕ) ≤ (graphD234.children 2 w).card).card = _
  simp_rw [graphD234_card_children_two]; have hr := r.pos
  rcases fin_eq2 u rfl with rfl | rfl
  · rw [show graphD234.children 1 0 = {⟨0, by decide⟩} from (graphD234_children_one 0).trans rfl,
      card_filter_singleton, show (0 : graphD234.Node 1).1 = 0 from rfl]; dsimp
  · rw [show graphD234.children 1 1 = {⟨1, by decide⟩, ⟨2, by decide⟩} from
      (graphD234_children_one 1).trans rfl, card_filter_pair (by decide),
      show (1 : graphD234.Node 1).1 = 1 from rfl]; dsimp; split_ifs <;> rfl

/-- 2D Young diagram $(1, 1)$ for node $0 \in V_1$ of `graphD234` (`rem:nested`). -/
theorem graphD234_nodeYoungDiagram2D_zero :
    graphD234.nodeYoungDiagram2D (by decide) 0 = YoungDiagram.ofRowLens [1, 1] (by decide) := by
  ext ⟨i, j⟩; rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    graphD234.mem_nodeYoungDiagram2D_iff, YoungDiagram.mem_ofRowLens, graphD234_partitionRowLen,
    show (0 : graphD234.Node 1).1 = 0 from rfl, ite_eq_left rfl]
  rcases i with _ | _ | i <;> simp [Nat.succPNat_coe]

/-- 2D Young diagram $(2)$ for node $1 \in V_1$ of `graphD234` (`rem:nested`). -/
theorem graphD234_nodeYoungDiagram2D_one :
    graphD234.nodeYoungDiagram2D (by decide) 1 = YoungDiagram.ofRowLens [2] (by decide) := by
  ext ⟨i, j⟩; rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    graphD234.mem_nodeYoungDiagram2D_iff, YoungDiagram.mem_ofRowLens, graphD234_partitionRowLen,
    show (1 : graphD234.Node 1).1 = 1 from rfl, ite_eq_right Nat.one_ne_zero]
  rcases i with _ | i <;> simp [Nat.succPNat_coe]

theorem graphD234_not_nested_nodeYoungDiagram2D :
    ¬(graphD234.nodeYoungDiagram2D (by decide) 0 ≤ graphD234.nodeYoungDiagram2D (by decide) 1) ∧
    ¬(graphD234.nodeYoungDiagram2D (by decide) 1 ≤
      graphD234.nodeYoungDiagram2D (by decide) 0) := by
  rw [graphD234_nodeYoungDiagram2D_zero, graphD234_nodeYoungDiagram2D_one]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> [
    have hm := h (YoungDiagram.mem_ofRowLens.mpr ⟨by decide, by decide⟩ : (1, 0) ∈ _);
    have hm := h (YoungDiagram.mem_ofRowLens.mpr ⟨by decide, by decide⟩ : (0, 1) ∈ _)] <;>
    simp [YoungDiagram.mem_ofRowLens] at hm

/-- Sibling exponent $\mathrm{Exp}(1, 0, 1) = 1$ for `graphD234` (`rem:nested`). -/
theorem graphD234_siblingExp_zero_one :
    graphD234.siblingExp 0 0 1
      ((graphD234.siblings_iff).mpr ((graphD234.eq_root _).trans (graphD234.eq_root _).symm))
      (by decide) = 1 := by
  refine (graphD234.siblingExp_two_before_last (by decide) 0 1 _ (by decide)).trans ?_
  refine (sum_Icc_pnat_nat rfl _ (fun r ↦ min (if r ≤ 2 then 1 else 0) (if r ≤ 1 then 2 else 0))
    fun r ↦ ?_).trans (by decide)
  have hc (u : graphD234.Node (antepenultStep (L := 3) (by decide)).succ) :=
    (graphD234_partitionRowLen (graphD234.castNode (by ext; simp) u) r).trans (by rw [castNode_val])
  rw [hc 0, hc 1]; rfl

/-- General non-triangularizability for any $L = 3$ degeneracy graph with $D = (2, 3, 4)$ and the
branching shape of `rem:L3`: no permutations $\sigma, \tau$ make $\mathcal{N}$ lower or upper
triangular when $x^{(2)}$ and $x^{(3)}$ are injective. -/
theorem not_triangular_reindex_of_D234_shape (Γ : DegeneracyGraph 3)
    (hCard1 : Γ.layerCard 1 = 2) (hCard3 : Γ.layerCard 3 = 4)
    {u₁ u₂ : Γ.Node 1} (hne : u₁ ≠ u₂)
    (hc₁ : (Γ.children 1 u₁).card = 1) (hc₂ : (Γ.children 1 u₂).card = 2)
    (hw₁ : ∀ w ∈ Γ.children 1 u₁, (Γ.children 2 w).card = 2)
    (hw₂ : ∀ w ∈ Γ.children 1 u₂, (Γ.children 2 w).card = 1)
    {R : Type*} [CommRing R] (x : Γ.Eigenvalues R)
    (hx1 : Function.Injective (x 1)) (hx2 : Function.Injective (x 2))
    (σ τ : Equiv.Perm Γ.FinalNode) :
    ¬(Matrix.reindex σ τ (Γ.newtonEvalMatrix x (by decide))).IsLowerTriangular ∧
    ¬(Matrix.reindex σ τ (Γ.newtonEvalMatrix x (by decide))).IsUpperTriangular := by
  have hu_all (u : Γ.Node 1) : u = u₁ ∨ u = u₂ := by
    have huniv := Finset.eq_univ_of_card ({u₁, u₂} : Finset (Γ.Node 1))
      (by rw [Finset.card_pair hne, Fintype.card_fin, hCard1])
    simpa [← huniv] using Finset.mem_univ u
  have hneR : Nontrivial R := by
    obtain ⟨w₀, _, w₁, _, hneW⟩ := Finset.one_lt_card.mp (by omega : 1 < (Γ.children 1 u₂).card)
    exact ⟨⟨x 1 w₀, x 1 w₁, hx1.ne hneW⟩⟩
  have hS1_11 : Γ.survivingSet 1 ![1, 1] = Finset.univ := by
    rw [show (![1, 1] : Fin 2 → ℕ+) = fun _ ↦ 1 by ext k; fin_cases k <;> rfl]
    exact Γ.survivingSet_ones 1
  have hS2_2 : Γ.survivingSet 2 ![2] = Γ.children 1 u₁ := by
    ext w; refine (Γ.mem_survivingSet_penultimate (hL := by decide) ![2] w).trans ?_
    rw [contHead_apply, Γ.mem_children_iff]; change 2 ≤ (Γ.children 2 w).card ↔ Γ.parent 1 w = u₁
    rcases hu_all (Γ.parent 1 w) with hp | hp
    · rw [hp]; exact iff_of_true (hw₁ w (Γ.mem_children_iff.mpr hp)).ge rfl
    · exact iff_of_false (by have := hw₂ w (Γ.mem_children_iff.mpr hp); omega) (hp ▸ hne.symm)
  have hS1_12 : Γ.survivingSet 1 ![1, 2] = {u₁} := by
    ext u; change u ∈ Γ.survivingSet (1 : Fin 3).castSucc ![1, 2] ↔ _
    have ht : contTail (1 : Fin 3) (![1, 2] : Fin _ → ℕ+) = ![2] := by ext k; simp
    have hs2 : Γ.survivingSet (1 : Fin 3).succ ![2] = Γ.children 1 u₁ := hS2_2
    rw [Γ.mem_survivingSet_castSucc, ht, hs2, contHead_apply, Finset.mem_singleton]
    change 1 ≤ (Γ.children 1 u ∩ Γ.children 1 u₁).card ↔ u = u₁
    rcases hu_all u with rfl | rfl
    · simp [hc₁]
    · rw [Finset.disjoint_iff_inter_eq_empty.mp (Γ.disjoint_children hne.symm)]; simp [hne.symm]
  have hS1_21 : Γ.survivingSet 1 ![2, 1] = {u₂} := by
    ext u; change u ∈ Γ.survivingSet (1 : Fin 3).castSucc ![2, 1] ↔ _
    have ht : contTail (1 : Fin 3) (![2, 1] : Fin _ → ℕ+) = fun _ ↦ 1 := by ext k; simp
    rw [Γ.mem_survivingSet_castSucc, ht, Γ.survivingSet_ones, Finset.inter_univ,
      contHead_apply, Finset.mem_singleton]
    change 2 ≤ (Γ.children 1 u).card ↔ u = u₂
    rcases hu_all u with rfl | rfl <;> simp [hc₁, hc₂, hne]
  have ha_lt (c : Fin 2 → ℕ+) {s : Finset (Γ.Node 1)}
      (hEq : Γ.survivingSet (0 : Fin 3).succ c = s) (hpos : 0 < s.card) :
      Γ.IsAdmissibleRankData (by decide) ⟨0, c⟩ :=
    (Γ.isAdmissibleRankData_iff_lt (by decide) ⟨0, c⟩).mpr (hEq.symm ▸ hpos)
  let T₀ := Γ.nodeOfRankData (by decide) ⟨⟨0, ![1, 1]⟩, ha_lt ![1, 1] hS1_11
    (by rw [Finset.card_univ, Fintype.card_fin, hCard1]; decide)⟩
  let T₁₂ := Γ.nodeOfRankData (by decide) ⟨⟨0, ![1, 2]⟩, ha_lt ![1, 2] hS1_12 (by simp)⟩
  let T₂₁ := Γ.nodeOfRankData (by decide) ⟨⟨0, ![2, 1]⟩, ha_lt ![2, 1] hS1_21 (by simp)⟩
  have hcard (r : RankData 3) (hr) (j : Fin 3) :
      (Γ.earlierAdmissible (by decide) (Γ.nodeOfRankData (by decide) ⟨r, hr⟩) j).card =
        ![r.a, (r.cont 0 : ℕ) - 1, (r.cont 1 : ℕ) - 1] j := by
    rw [Γ.card_earlierAdmissible, expVec_three, Γ.rankDataOfNode_nodeOfRankData]
  have hanc1_eq {c : Fin 2 → ℕ+} (hc : Γ.IsAdmissibleRankData (by decide) ⟨0, c⟩)
      {u : Γ.Node 1} (hS : Γ.survivingSet 1 c = {u}) :
      Γ.ancestor (Γ.nodeOfRankData (by decide) ⟨⟨0, c⟩, hc⟩) 1 = u := by
    have hm := Γ.ancestor_mem_admissibleChildren_rankDataOfNode (by decide)
      (Γ.nodeOfRankData (by decide) ⟨⟨0, c⟩, hc⟩) ⟨0, by decide⟩
    rw [RankData.tailFrom_zero (by decide), Γ.admissibleChildren_zero,
      Γ.rankDataOfNode_nodeOfRankData] at hm
    change Γ.ancestor _ 1 ∈ Γ.survivingSet 1 c at hm; rwa [hS, Finset.mem_singleton] at hm
  have hNT₀ (r₀ : Γ.FinalNode) : Γ.newtonEvalMatrix x (by decide) r₀ T₀ = 1 := by
    rw [DegeneracyGraph.newtonEvalMatrix_apply, Γ.evalAtNode_graphNewtonPoly]
    refine Finset.prod_eq_one fun j _ ↦ Finset.prod_eq_one fun w hw ↦ False.elim ?_
    exact Finset.notMem_empty w (Finset.card_eq_zero.mp
      ((hcard ⟨0, ![1, 1]⟩ _ j).trans (by fin_cases j <;> rfl)) ▸ hw)
  have hsingle {T r₀ : Γ.FinalNode} (k : Fin 3)
      (hk : ∀ j, (Γ.earlierAdmissible (by decide) T j).card = if j = k then 1 else 0)
      (hz0 : Γ.newtonEvalMatrix x (by decide) r₀ T = 0) :
      ∃ z ∈ Γ.earlierAdmissible (by decide) T k, x k (Γ.ancestor r₀ k.succ) = x k z := by
    rw [DegeneracyGraph.newtonEvalMatrix_apply, Γ.evalAtNode_graphNewtonPoly] at hz0
    have hk1 : (Γ.earlierAdmissible (by decide) T k).card = 1 := by simpa using hk k
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hk1
    refine ⟨z, hz ▸ Finset.mem_singleton_self z, sub_eq_zero.mp ?_⟩
    rwa [Finset.prod_eq_single k (fun j _ hj ↦ by
        rw [(Finset.card_eq_zero (s := Γ.earlierAdmissible (by decide) T j)).mp
          (by simp [hk j, hj]), Finset.prod_empty])
      (fun h ↦ absurd (Finset.mem_univ k) h), hz, Finset.prod_singleton] at hz0
  have hNT₁₂_zero {r₀} (hz0 : Γ.newtonEvalMatrix x (by decide) r₀ T₁₂ = 0) :
      Γ.ancestor r₀ 1 = u₁ := by
    obtain ⟨z, hz, hxz⟩ := hsingle 2 (fun j ↦ by
      rw [hcard ⟨0, ![1, 2]⟩]; fin_cases j <;> rfl) hz0
    have hzp := Γ.mem_children_iff.mp (Γ.admissibleChildren_subset_children _ _ _
      (Γ.mem_earlierAdmissible_iff.mp hz).1)
    change Γ.ancestor r₀ (1 : Fin 3).castSucc = u₁
    rw [Γ.ancestor_castSucc, show Γ.ancestor r₀ (1 : Fin 3).succ = Γ.parent 2 r₀ from
      ancestor_three_2 Γ r₀, (Γ.ancestor_last r₀).symm.trans (hx2 hxz), hzp]
    change Γ.parent 1 (Γ.ancestor T₁₂ (1 : Fin 3).succ) = u₁
    rw [← Γ.ancestor_castSucc T₁₂ 1]; exact hanc1_eq _ hS1_12
  have hNT₂₁_zero {r₀} (hz0 : Γ.newtonEvalMatrix x (by decide) r₀ T₂₁ = 0) :
      Γ.ancestor r₀ 1 = u₂ := by
    obtain ⟨w, hw, hxw⟩ := hsingle 1 (fun j ↦ by
      rw [hcard ⟨0, ![2, 1]⟩]; fin_cases j <;> rfl) hz0
    have hwp := Γ.mem_children_iff.mp (Γ.admissibleChildren_subset_children _ _ _
      (Γ.mem_earlierAdmissible_iff.mp hw).1)
    change Γ.ancestor r₀ (1 : Fin 3).castSucc = u₂
    rw [Γ.ancestor_castSucc, hx1 hxw, hwp]; exact hanc1_eq _ hS1_21
  have hrow_miss (r₀ k : Γ.FinalNode)
      (hz : ∀ j ≠ k, Γ.newtonEvalMatrix x (by decide) r₀ (τ.symm j) = 0) : False := by
    have hzero (T : Γ.FinalNode) (hT : T ≠ T₀) : Γ.newtonEvalMatrix x (by decide) r₀ T = 0 := by
      have hne_k : τ T ≠ k := fun hEq ↦ by
        have h0 := hz (τ T₀) (fun h0 ↦ hT (τ.injective (hEq.trans h0.symm)))
        rw [Equiv.symm_apply_apply, hNT₀] at h0; have := hneR; exact one_ne_zero h0
      simpa using hz (τ T) hne_k
    exact hne ((hNT₁₂_zero (hzero T₁₂ fun h ↦ by
        have := congrArg (fun T ↦ (Γ.rankDataOfNode (by decide) T).cont 1) h
        simp [T₀, T₁₂] at this)).symm.trans
      (hNT₂₁_zero (hzero T₂₁ fun h ↦ by
        have := congrArg (fun T ↦ (Γ.rankDataOfNode (by decide) T).cont 0) h
        simp [T₀, T₂₁] at this)))
  have hpos4 : 0 < Γ.layerCard (Fin.last 3) := Γ.layerCard_pos _
  have h3lt : 3 < Γ.layerCard (Fin.last 3) := by rw [show Fin.last 3 = 3 from rfl, hCard3]; decide
  refine ⟨fun hLow ↦ hrow_miss (σ.symm ⟨0, hpos4⟩) ⟨0, hpos4⟩ fun j hj ↦
      hLow (Fin.pos_iff_ne_zero.mpr hj),
    fun hUp ↦ hrow_miss (σ.symm ⟨3, h3lt⟩) ⟨3, h3lt⟩ fun j hj ↦ hUp (Fin.lt_def.mpr ?_)⟩
  have hjlt : j.1 < 4 := j.isLt.trans_eq (by rw [show Fin.last 3 = (3 : Fin 4) from rfl, hCard3])
  have hne3 : j.1 ≠ 3 := fun h ↦ hj (Fin.ext h); change j.1 < 3; omega

theorem graphD234_not_triangular_reindex {R : Type*} [CommRing R]
    (x : graphD234.Eigenvalues R) (hx1 : Function.Injective (x 1))
    (hx2 : Function.Injective (x 2)) (σ τ : Equiv.Perm graphD234.FinalNode) :
    ¬(Matrix.reindex σ τ (graphD234.newtonEvalMatrix x (by decide))).IsLowerTriangular ∧
    ¬(Matrix.reindex σ τ (graphD234.newtonEvalMatrix x (by decide))).IsUpperTriangular := by
  refine not_triangular_reindex_of_D234_shape graphD234 rfl rfl (u₁ := 0) (u₂ := 1) (by decide)
    (by rw [graphD234_children_one, show (0 : graphD234.Node 1).1 = 0 from rfl]; decide)
    (by rw [graphD234_children_one, show (1 : graphD234.Node 1).1 = 1 from rfl]; decide)
    ?_ ?_ x hx1 hx2 σ τ <;> intro w hw <;>
    rw [DegeneracyGraph.mem_children_iff, graphD234_parent_one] at hw <;>
    rcases fin_eq3 w rfl with rfl | rfl | rfl <;> first
    | exact absurd hw (by decide)
    | (rw [graphD234_card_children_two]; decide)

theorem graphD234Swapped_not_triangular_reindex {R : Type*} [CommRing R]
    (x : graphD234Swapped.Eigenvalues R) (hx1 : Function.Injective (x 1))
    (hx2 : Function.Injective (x 2)) (σ τ : Equiv.Perm graphD234Swapped.FinalNode) :
    ¬(Matrix.reindex σ τ (graphD234Swapped.newtonEvalMatrix x (by decide))).IsLowerTriangular ∧
    ¬(Matrix.reindex σ τ
      (graphD234Swapped.newtonEvalMatrix x (by decide))).IsUpperTriangular := by
  have hp (v : graphD234Swapped.Node 2) :
      graphD234Swapped.parent 1 v = if v.1 < 2 then ⟨0, by decide⟩ else ⟨1, by decide⟩ := by
    rcases fin_eq3 v rfl with rfl | rfl | rfl <;> exact parent_ofChildCounts_eq (by decide)
  refine not_triangular_reindex_of_D234_shape graphD234Swapped rfl rfl (u₁ := 1) (u₂ := 0)
    (by decide) ((DegeneracyGraph.card_children_ofChildCounts _ _ _ _ _ _ 1 1).trans rfl)
    ((DegeneracyGraph.card_children_ofChildCounts _ _ _ _ _ _ 1 0).trans rfl)
    ?_ ?_ x hx1 hx2 σ τ <;> intro w hw <;>
    rw [DegeneracyGraph.mem_children_iff, hp] at hw <;>
    rcases fin_eq3 w rfl with rfl | rfl | rfl <;> first
    | exact absurd hw (by decide)
    | exact (DegeneracyGraph.card_children_ofChildCounts _ _ _ _ _ _ 2 _).trans rfl

end ExampleD234

/-! ### 4. Four-layer example `D = (2, 4, 7, 12)` (`fig:k3stack`, `tab:D24712`) -/

section ExampleD24712

/-- Four-layer degeneracy graph with $D = (2, 4, 7, 12)$, $p_1 = [2, 2]$, $c_2 = [2, 1, 2, 2]$,
$c_3 = [2, 3, 1, 2, 2, 1, 1]$ (`fig:k3stack`, `tab:D24712`). -/
@[expose] def graphD24712 : DegeneracyGraph 4 :=
  DegeneracyGraph.ofChildCounts ![1, 2, 4, 7, 12] rfl
    ![[2], [2, 2], [2, 1, 2, 2], [2, 3, 1, 2, 2, 1, 1]] (by decide) (by decide) (by decide)

private def d24712Blk3 (k : ℕ) : ℕ :=
  if k < 2 then 0 else if k < 5 then 1 else if k = 5 then 2
  else if k < 8 then 3 else if k < 10 then 4 else if k = 10 then 5 else 6

private theorem graphD24712_parent_one (v : graphD24712.Node 2) :
    graphD24712.parent 1 v = if v.1 < 2 then ⟨0, by decide⟩ else ⟨1, by decide⟩ := by
  rcases fin_eq4 v rfl with rfl | rfl | rfl | rfl <;> exact parent_ofChildCounts_eq (by decide)

private theorem graphD24712_parent_two (v : graphD24712.Node 3) :
    graphD24712.parent 2 v =
      if v.1 < 2 then ⟨0, by decide⟩ else if v.1 = 2 then ⟨1, by decide⟩
      else if v.1 < 5 then ⟨2, by decide⟩ else ⟨3, by decide⟩ := by
  fin_cases v <;> exact parent_ofChildCounts_eq (by decide)

private theorem graphD24712_parent_three_val (v : graphD24712.Node 4) :
    (graphD24712.parent 3 v).1 = d24712Blk3 v.1 :=
  congrArg Fin.val (parent_ofChildCounts_eq (u := ⟨d24712Blk3 v.1, by fin_cases v <;> decide⟩)
    (by fin_cases v <;> decide))

private theorem graphD24712_children_one (u : graphD24712.Node 1) :
    graphD24712.children 1 u = if u.1 = 0 then {⟨0, by decide⟩, ⟨1, by decide⟩}
      else {⟨2, by decide⟩, ⟨3, by decide⟩} := by
  rcases fin_eq2 u rfl with rfl | rfl <;>
    exact children_eq_of_parent_eq graphD24712 1 _ graphD24712_parent_one _ _ (by decide)

private theorem graphD24712_children_two (u : graphD24712.Node 2) :
    graphD24712.children 2 u =
      if u.1 = 0 then {⟨0, by decide⟩, ⟨1, by decide⟩} else if u.1 = 1 then {⟨2, by decide⟩}
      else if u.1 = 2 then {⟨3, by decide⟩, ⟨4, by decide⟩}
      else {⟨5, by decide⟩, ⟨6, by decide⟩} := by
  rcases fin_eq4 u rfl with rfl | rfl | rfl | rfl <;>
    exact children_eq_of_parent_eq graphD24712 2 _ graphD24712_parent_two _ _ (by decide)

private theorem graphD24712_card_children_three (w : graphD24712.Node 3) :
    (graphD24712.children 3 w).card =
      if w.1 = 1 then 3 else if w.1 = 0 ∨ w.1 = 3 ∨ w.1 = 4 then 2 else 1 := by
  fin_cases w <;> exact (DegeneracyGraph.card_children_ofChildCounts _ _ _ _ _ _ 3 _).trans rfl

private theorem graphD24712_partitionRowLen (u : graphD24712.Node 2) (r : ℕ+) :
    graphD24712.partitionRowLen (by decide) u r =
      if u.1 = 0 then (if (r : ℕ) ≤ 2 then 2 else if (r : ℕ) = 3 then 1 else 0)
      else if u.1 = 1 then (if (r : ℕ) ≤ 1 then 1 else 0)
      else if u.1 = 2 then (if (r : ℕ) ≤ 2 then 2 else 0)
      else (if (r : ℕ) ≤ 1 then 2 else 0) := by
  rw [DegeneracyGraph.partitionRowLen_def]
  change ((graphD24712.children 2 u).filter fun w ↦
    (r : ℕ) ≤ (graphD24712.children 3 w).card).card = _
  simp_rw [graphD24712_card_children_three]; have hr := r.pos
  rcases fin_eq4 u rfl with rfl | rfl | rfl | rfl <;> [
    (rw [show graphD24712.children 2 0 = {⟨0, by decide⟩, ⟨1, by decide⟩} from
        (graphD24712_children_two 0).trans rfl, card_filter_pair (by decide),
      show (0 : graphD24712.Node 2).1 = 0 from rfl]; dsimp; split_ifs; all_goals omega);
    (rw [show graphD24712.children 2 1 = {⟨2, by decide⟩} from
        (graphD24712_children_two 1).trans rfl, card_filter_singleton,
      show (1 : graphD24712.Node 2).1 = 1 from rfl]; dsimp);
    (rw [show graphD24712.children 2 2 = {⟨3, by decide⟩, ⟨4, by decide⟩} from
        (graphD24712_children_two 2).trans rfl, card_filter_pair (by decide),
      show (2 : graphD24712.Node 2).1 = 2 from rfl]; dsimp; split_ifs <;> rfl);
    (rw [show graphD24712.children 2 3 = {⟨5, by decide⟩, ⟨6, by decide⟩} from
        (graphD24712_children_two 3).trans rfl, card_filter_pair (by decide),
      show (3 : graphD24712.Node 2).1 = 3 from rfl]; dsimp; split_ifs <;> rfl)]

/-- Layer-2 Young diagrams of `graphD24712`: `(2, 2, 1)`, `(1)`, `(2, 2)`, `(2)`
(`tab:D24712`). -/
theorem graphD24712_nodeYoungDiagram2D (u : graphD24712.Node 2) :
    graphD24712.nodeYoungDiagram2D (by decide) u = match u with
      | 0 => YoungDiagram.ofRowLens [2, 2, 1] (by decide)
      | 1 => YoungDiagram.ofRowLens [1] (by decide)
      | 2 => YoungDiagram.ofRowLens [2, 2] (by decide)
      | 3 => YoungDiagram.ofRowLens [2] (by decide) := by
  rcases fin_eq4 u rfl with rfl | rfl | rfl | rfl <;> [
    change _ = YoungDiagram.ofRowLens [2, 2, 1] _;
    change _ = YoungDiagram.ofRowLens [1] _;
    change _ = YoungDiagram.ofRowLens [2, 2] _;
    change _ = YoungDiagram.ofRowLens [2] _] <;>
    (ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, graphD24712.mem_nodeYoungDiagram2D_iff,
      YoungDiagram.mem_ofRowLens, graphD24712_partitionRowLen])
  · rw [show (0 : graphD24712.Node 2).1 = 0 from rfl]; rcases i with _ | _ | _ | i <;>
      simp [Nat.succPNat_coe]
  · rw [show (1 : graphD24712.Node 2).1 = 1 from rfl]; rcases i with _ | i <;>
      simp [Nat.succPNat_coe]
  · rw [show (2 : graphD24712.Node 2).1 = 2 from rfl]; rcases i with _ | _ | i <;>
      simp [Nat.succPNat_coe]
  · rw [show (3 : graphD24712.Node 2).1 = 3 from rfl]; rcases i with _ | i <;>
      simp [Nat.succPNat_coe]

private theorem graphD24712_planeHeight (p : graphD24712.Node 1) (s r : ℕ+) :
    graphD24712.planeHeight (by decide) p s r =
      if p.1 = 0 then
        (if (s : ℕ) = 1 then (if (r : ℕ) = 1 then 2 else if (r : ℕ) ≤ 3 then 1 else 0)
         else if (s : ℕ) = 2 then (if (r : ℕ) ≤ 2 then 1 else 0) else 0)
      else (if (s : ℕ) ≤ 2 then (if (r : ℕ) = 1 then 2 else if (r : ℕ) = 2 then 1 else 0)
        else 0) := by
  rw [DegeneracyGraph.planeHeight_def]
  change ((graphD24712.children 1 p).filter fun u ↦
    (s : ℕ) ≤ graphD24712.partitionRowLen (by decide) u r).card = _
  simp_rw [graphD24712_partitionRowLen]; have hs := s.pos; have hr := r.pos
  rcases fin_eq2 p rfl with rfl | rfl <;> [
    (rw [show graphD24712.children 1 0 = {⟨0, by decide⟩, ⟨1, by decide⟩} from
      (graphD24712_children_one 0).trans rfl, card_filter_pair (by decide),
      show (0 : graphD24712.Node 1).1 = 0 from rfl]; dsimp);
    (rw [show graphD24712.children 1 1 = {⟨2, by decide⟩, ⟨3, by decide⟩} from
      (graphD24712_children_one 1).trans rfl, card_filter_pair (by decide),
      show (1 : graphD24712.Node 1).1 = 1 from rfl]; dsimp)] <;>
    (split_ifs; all_goals omega)

/-- 3D plane-partition height array of node $0 \in V_1$ (`[[2, 1, 1], [1, 1]]`, volume $6$). -/
theorem graphD24712_nodePlanePartition_zero (i j : ℕ) :
    graphD24712.nodePlanePartition (by decide) 0 i j =
      if i = 0 then (if j = 0 then 2 else if j ≤ 2 then 1 else 0)
      else if i = 1 then (if j ≤ 1 then 1 else 0) else 0 := by
  rw [DegeneracyGraph.nodePlanePartition_apply, graphD24712_planeHeight,
    show (0 : graphD24712.Node 1).1 = 0 from rfl, ite_eq_left rfl]
  rcases i with _ | _ | i <;> rcases j with _ | _ | _ | j <;> simp [Nat.succPNat_coe]

/-- 3D plane-partition height array of node $1 \in V_1$ (`[[2, 1], [2, 1]]`, volume $6$). -/
theorem graphD24712_nodePlanePartition_one (i j : ℕ) :
    graphD24712.nodePlanePartition (by decide) 1 i j =
      if i ≤ 1 then (if j = 0 then 2 else if j = 1 then 1 else 0) else 0 := by
  rw [DegeneracyGraph.nodePlanePartition_apply, graphD24712_planeHeight,
    show (1 : graphD24712.Node 1).1 = 1 from rfl, ite_eq_right Nat.one_ne_zero]
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp [Nat.succPNat_coe]

theorem graphD24712_volume_nodePlanePartition_zero :
    (graphD24712.nodePlanePartition (by decide) 0).volume = 6 := by
  have hbox : (graphD24712.nodePlanePartition (by decide) 0).FitsInBox 2 3 2 :=
    PlanePartition.fitsInBox_iff.mpr
      ⟨fun i j ↦ by rw [graphD24712_nodePlanePartition_zero]; split_ifs <;> omega,
       fun i j _ ↦ by rw [graphD24712_nodePlanePartition_zero]; split_ifs <;> omega⟩
  rw [PlanePartition.volume_eq_sum_range_of_fitsInBox hbox]
  simp only [graphD24712_nodePlanePartition_zero, Finset.sum_range_succ, Finset.sum_range_zero]
  decide

theorem graphD24712_volume_nodePlanePartition_one :
    (graphD24712.nodePlanePartition (by decide) 1).volume = 6 := by
  have hbox : (graphD24712.nodePlanePartition (by decide) 1).FitsInBox 2 2 2 :=
    PlanePartition.fitsInBox_iff.mpr
      ⟨fun i j ↦ by rw [graphD24712_nodePlanePartition_one]; split_ifs <;> omega,
       fun i j _ ↦ by rw [graphD24712_nodePlanePartition_one]; split_ifs <;> omega⟩
  rw [PlanePartition.volume_eq_sum_range_of_fitsInBox hbox]
  simp only [graphD24712_nodePlanePartition_one, Finset.sum_range_succ, Finset.sum_range_zero]
  decide

/-- Table 1 (`tab:D24712`), layer-1 sibling pair `(0, 1)`: $\mathrm{Exp}(1, 0, 1) = 5$. -/
theorem graphD24712_siblingExp_layer1 :
    graphD24712.siblingExp 0 0 1
      ((graphD24712.siblings_iff).mpr
        ((graphD24712.eq_root _).trans (graphD24712.eq_root _).symm))
      (by decide) = 5 := by
  refine (graphD24712.siblingExp_three_before_last (by decide) 0 1 _ (by decide)).trans ?_
  refine (sum_Icc_pnat_double_nat rfl rfl _ (fun s r ↦
    min (if s = 1 then (if r = 1 then 2 else if r ≤ 3 then 1 else 0)
      else if s = 2 then (if r ≤ 2 then 1 else 0) else 0)
      (if s ≤ 2 then (if r = 1 then 2 else if r = 2 then 1 else 0) else 0))
    fun s r ↦ ?_).trans (by decide)
  have hc (p : graphD24712.Node (Fin.succ ⟨4 - 4, by omega⟩)) :=
    (graphD24712_planeHeight (graphD24712.castNode (by ext; simp) p) s r).trans
      (by rw [castNode_val])
  rw [hc 0, hc 1]; rfl

/-- Table 1 (`tab:D24712`), layer-2 sibling pairs `(0, 1)` and `(2, 3)`: exponents `1` and `2`. -/
theorem graphD24712_siblingExp_layer2 :
    graphD24712.siblingExp 1 0 1
      ((graphD24712.siblings_iff).mpr
        (by rw [graphD24712_parent_one, graphD24712_parent_one]; decide)) (by decide) = 1 ∧
    graphD24712.siblingExp 1 2 3
      ((graphD24712.siblings_iff).mpr
        (by rw [graphD24712_parent_one, graphD24712_parent_one]; decide)) (by decide) = 2 := by
  have hc (u : graphD24712.Node (antepenultStep (L := 4) (by decide)).succ) (r : ℕ+) :=
    (graphD24712_partitionRowLen (graphD24712.castNode (by ext; simp) u) r).trans
      (by rw [castNode_val])
  exact ⟨(graphD24712.siblingExp_two_before_last (by decide) 0 1 _ (by decide)).trans
    ((sum_Icc_pnat_nat rfl _ (fun r ↦ min (if r ≤ 2 then 2 else if r = 3 then 1 else 0)
      (if r ≤ 1 then 1 else 0)) fun r ↦ by rw [hc 0 r, hc 1 r]; rfl).trans (by decide)),
    (graphD24712.siblingExp_two_before_last (by decide) 2 3 _ (by decide)).trans
    ((sum_Icc_pnat_nat rfl _ (fun r ↦ min (if r ≤ 2 then 2 else 0) (if r ≤ 1 then 2 else 0))
      fun r ↦ by rw [hc 2 r, hc 3 r]; rfl).trans (by decide))⟩

/-- Table 1 (`tab:D24712`), layer-3 sibling pairs `(0, 1)`, `(3, 4)`, `(5, 6)`: `2, 2, 1`. -/
theorem graphD24712_siblingExp_layer3 :
    graphD24712.siblingExp 2 0 1
      ((graphD24712.siblings_iff).mpr
        (by rw [graphD24712_parent_two, graphD24712_parent_two]; decide)) (by decide) = 2 ∧
    graphD24712.siblingExp 2 3 4
      ((graphD24712.siblings_iff).mpr
        (by rw [graphD24712_parent_two, graphD24712_parent_two]; decide)) (by decide) = 2 ∧
    graphD24712.siblingExp 2 5 6
      ((graphD24712.siblings_iff).mpr
        (by rw [graphD24712_parent_two, graphD24712_parent_two]; decide)) (by decide) = 1 :=
  ⟨(graphD24712.siblingExp_penultimate (by decide) 0 1 _ (by decide)).trans
    ((congrArg₂ min (graphD24712_card_children_three 0)
      (graphD24712_card_children_three 1)).trans (by decide)),
   (graphD24712.siblingExp_penultimate (by decide) 3 4 _ (by decide)).trans
    ((congrArg₂ min (graphD24712_card_children_three 3)
      (graphD24712_card_children_three 4)).trans (by decide)),
   (graphD24712.siblingExp_penultimate (by decide) 5 6 _ (by decide)).trans
    ((congrArg₂ min (graphD24712_card_children_three 5)
      (graphD24712_card_children_three 6)).trans (by decide))⟩

/-- Table 1 (`tab:D24712`), layer-4 sibling pairs: all $6$ pairs have exponent $1$. -/
theorem graphD24712_siblingExp_layer4 (p q : graphD24712.Node 4)
    (hpq : graphD24712.Siblings 3 p q) (hlt : p < q) :
    graphD24712.siblingExp 3 p q hpq hlt = 1 :=
  graphD24712.siblingExp_of_succ_eq 3 rfl p q hpq hlt

/-- Count of ordered sibling pairs $(p, q)$ ($p < q$) at layer $4$ of `graphD24712`: $6$ pairs
(`tab:D24712`). -/
theorem graphD24712_card_siblingPairs_layer4 :
    ((Finset.univ : Finset (graphD24712.Node 4 × graphD24712.Node 4)).filter
      fun pq ↦ graphD24712.parent 3 pq.1 = graphD24712.parent 3 pq.2 ∧ pq.1 < pq.2).card = 6 := by
  have h12 : graphD24712.layerCard 4 = 12 := rfl
  refine (Finset.card_bij (fun pq _ ↦ (finCongr h12 pq.1, finCongr h12 pq.2))
    (fun pq hpq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.lt_def,
        graphD24712_parent_three_val, finCongr_apply, Fin.val_cast] at hpq ⊢; exact hpq)
    (fun _ _ _ _ h ↦ Prod.ext ((finCongr h12).injective (Prod.ext_iff.mp h).1)
      ((finCongr h12).injective (Prod.ext_iff.mp h).2))
    (fun y hy ↦ ⟨((finCongr h12).symm y.1, (finCongr h12).symm y.2), by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.lt_def,
        graphD24712_parent_three_val] at hy ⊢; exact hy, by
      simp⟩)).trans
    (by decide : ((Finset.univ : Finset (Fin 12 × Fin 12)).filter
      fun pq ↦ d24712Blk3 pq.1.1 = d24712Blk3 pq.2.1 ∧ pq.1 < pq.2).card = 6)

end ExampleD24712

end Papers.arxiv_2610_20368
