module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Heejae Jung,
"A 15/31 Counterexample Family to the Albertson-Berman Conjecture",
arXiv:2608.17350 (v1), https://arxiv.org/abs/2608.17350v1.
Original paper copyright (c) 2026 Heejae Jung, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2608_17350/README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.InducedForest.Gluing
public import Papers.arxiv_2608_17350.AnnularSplice
public import Papers.arxiv_2608_17350.Seed

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Annular Amplification Family and Disproof of the Albertson--Berman Conjecture

Constructs the infinite `15/31` counterexample family $M_k$ (`abCounterexampleFamily`)
on `Fin k × Fin 31` by annular amplification of $k \ge 2$ copies of the `31`-vertex seed $T$
(`abSeedGraph`) along its vertex-disjoint facial port triangles $P = (0, 4, 6)$ and
$R = (2, 19, 24)$; proves by induction via the open chain `abOpenChain` that every
$M_k$ ($k \ge 2$) is a connected sphere triangulation (`abCounterexampleFamilyRotation`)
and maximal planar graph with $31k$ vertices, $93k - 6$ edges, $62k - 4$ faces, exact induced-forest
number $a(M_k) = 15k$, minimum degree $\delta(M_k) = 5$, maximum degree $\Delta(M_k) = 9$ with full
degree histogram, and exact vertex connectivity $\kappa(M_k) = 3$; and deduces the disproof of the
Albertson--Berman conjecture (`not_albertsonBermanConjecture`,
`not_albertsonBerman_minDegree_five`) and the upper bound $c \le 15 / 31$ on the
optimal planar induced-forest constant
(`planarInducedForestConstant_le_fifteen_div_thirtyOne`).

## Main declarations

* **Annular family $M_k$ and open chain**:
  `Papers.arxiv_2608_17350.abCounterexampleFamily`,
  `Papers.arxiv_2608_17350.abCounterexampleFamily_def`,
  `Papers.arxiv_2608_17350.abCounterexampleFamily_adj`,
  `Papers.arxiv_2608_17350.abSeedSliceIso`, `Papers.arxiv_2608_17350.abOpenChain`,
  `Papers.arxiv_2608_17350.abOpenChain_def`, `Papers.arxiv_2608_17350.abOpenChain_adj`,
  `Papers.arxiv_2608_17350.abOpenChainZeroIso`,
  `Papers.arxiv_2608_17350.abOpenChainSuccIso`,
  `Papers.arxiv_2608_17350.abCounterexampleFamilyIso`.
* **Sphere triangulation topology and Euler counts**:
  `Papers.arxiv_2608_17350.card_vert_abCounterexampleFamily`,
  `Papers.arxiv_2608_17350.natCard_vert_abCounterexampleFamily`,
  `Papers.arxiv_2608_17350.connected_abCounterexampleFamily`,
  `Papers.arxiv_2608_17350.abCounterexampleFamilyRotation`,
  `Papers.arxiv_2608_17350.isTriangularRotation_abCounterexampleFamilyRotation`,
  `Papers.arxiv_2608_17350.isTopologicallyPlanar_abCounterexampleFamily`,
  `Papers.arxiv_2608_17350.ncard_edgeSet_abCounterexampleFamily`,
  `Papers.arxiv_2608_17350.card_edgeFinset_abCounterexampleFamily`,
  `Papers.arxiv_2608_17350.orbitCount_facePerm_abCounterexampleFamilyRotation`,
  `Papers.arxiv_2608_17350.isMaximalPlanarGraph_abCounterexampleFamily`.
* **Exact induced-forest number $a(M_k) = 15k$**:
  `Papers.arxiv_2608_17350.abFamilyPathWitness`,
  `Papers.arxiv_2608_17350.card_abFamilyPathWitness`,
  `Papers.arxiv_2608_17350.isInducedForest_abFamilyPathWitness`,
  `Papers.arxiv_2608_17350.inducedForestNum_abCounterexampleFamily`.
* **Minimum degree $\delta(M_k) = 5$ and full degree histogram**:
  `Papers.arxiv_2608_17350.degree_abCounterexampleFamily`,
  `Papers.arxiv_2608_17350.minDegree_abCounterexampleFamily`,
  `Papers.arxiv_2608_17350.card_filter_degree_abCounterexampleFamily_five`,
  `Papers.arxiv_2608_17350.card_filter_degree_abCounterexampleFamily_six`,
  `Papers.arxiv_2608_17350.card_filter_degree_abCounterexampleFamily_seven`,
  `Papers.arxiv_2608_17350.card_filter_degree_abCounterexampleFamily_eight`,
  `Papers.arxiv_2608_17350.card_filter_degree_abCounterexampleFamily_nine`,
  `Papers.arxiv_2608_17350.card_filter_degree_abCounterexampleFamily_of_notMem`,
  `Papers.arxiv_2608_17350.maxDegree_abCounterexampleFamily`,
  `Papers.arxiv_2608_17350.sum_degree_abCounterexampleFamily`.
* **$3$-connectivity and separating triangle**:
  `Papers.arxiv_2608_17350.isVertexConnected_three_abCounterexampleFamily`,
  `Papers.arxiv_2608_17350.abFirstPortTriangle`,
  `Papers.arxiv_2608_17350.ncard_abFirstPortTriangle`,
  `Papers.arxiv_2608_17350.not_preconnected_compl_abFirstPortTriangle`,
  `Papers.arxiv_2608_17350.not_isVertexConnected_four_abCounterexampleFamily`,
  `Papers.arxiv_2608_17350.vertexConnectivity_abCounterexampleFamily`.
* **Main theorem, disproof corollary, and optimal constant bound**:
  `Papers.arxiv_2608_17350.abCounterexampleFamily_main`,
  `Papers.arxiv_2608_17350.exists_planar_counterexample_family`,
  `Papers.arxiv_2608_17350.not_albertsonBermanConjecture`,
  `Papers.arxiv_2608_17350.not_albertsonBerman_minDegree_five`,
  `Papers.arxiv_2608_17350.planarInducedForestConstant_le_fifteen_div_thirtyOne`.

## Source correspondence

Corresponds to Section 1 (`\label{thm:main}`, `\eqref{eq:AB}`), Section 6 ("Annular amplification",
lines 753–1003), and Section 7 (optimal constant upper bound, lines 1033–1042) of Heejae Jung,
*A 15/31 Counterexample Family to the Albertson--Berman Conjecture*, `arXiv:2608.17350v1`:
* Construction 6.1 — `abCounterexampleFamily`,
  `abSeedSliceIso`, `abOpenChain`, `abCounterexampleFamilyIso`.
* Lemma 6.2 — `abCounterexampleFamilyRotation`,
  `isTriangularRotation_abCounterexampleFamilyRotation`,
  `connected_abCounterexampleFamily`,
  `isTopologicallyPlanar_abCounterexampleFamily`,
  `isMaximalPlanarGraph_abCounterexampleFamily`,
  `card_vert_abCounterexampleFamily`,
  `ncard_edgeSet_abCounterexampleFamily`,
  `orbitCount_facePerm_abCounterexampleFamilyRotation`.
* Lemma 6.3 — `abFamilyPathWitness`,
  `isInducedForest_abFamilyPathWitness`,
  `inducedForestNum_abCounterexampleFamily`.
* Lemma 6.4 & Remark 6.5 —
  `degree_abCounterexampleFamily`, `minDegree_abCounterexampleFamily`,
  `card_filter_degree_abCounterexampleFamily_five`,
  `card_filter_degree_abCounterexampleFamily_six`,
  `card_filter_degree_abCounterexampleFamily_seven`,
  `card_filter_degree_abCounterexampleFamily_eight`,
  `card_filter_degree_abCounterexampleFamily_nine`,
  `card_filter_degree_abCounterexampleFamily_of_notMem`,
  `maxDegree_abCounterexampleFamily`, `sum_degree_abCounterexampleFamily`.
* Remark 6.6 —
  `isVertexConnected_three_abCounterexampleFamily`, `abFirstPortTriangle`,
  `ncard_abFirstPortTriangle`, `not_preconnected_compl_abFirstPortTriangle`,
  `not_isVertexConnected_four_abCounterexampleFamily`,
  `vertexConnectivity_abCounterexampleFamily`.
* Theorem 1.1, Disproof Corollary (lines 999–1002), and Section 7 bound
  (line 1041) — `abCounterexampleFamily_main`,
  `exists_planar_counterexample_family`, `not_albertsonBermanConjecture`,
  `not_albertsonBerman_minDegree_five`,
  `planarInducedForestConstant_le_fifteen_div_thirtyOne`.

## Formalization Notes

None.
-/

public section

namespace SimpleGraph
export PaperLib.SimpleGraph (AlbertsonBermanConjecture planarInducedForestConstant)
end SimpleGraph

namespace Papers.arxiv_2608_17350

open SimpleGraph PaperLib.SimpleGraph Equiv Equiv.Perm TauCeti

/-! ### 1. Construction 6.1: The Family $M_k$ and Open Chain -/

/-- The `15/31` counterexample family $M_k$ on `Fin k × Fin 31`, formed from `k` disjoint copies of
`abSeedGraph` by inserting the six-edge annulus `abAnnularCrossAdj abPortP abPortR` between copy `i`
and copy `i + 1` for `i + 2 < k`, and the final annulus `abAnnularCrossAdj abPortP abPortP` between
copy `k - 2` and copy `k - 1`. -/
@[expose]
def abCounterexampleFamily (k : ℕ) : SimpleGraph (Fin k × Fin 31) where
  Adj p q :=
    (p.1 = q.1 ∧ abSeedGraph.Adj p.2 q.2) ∨
      (q.1.val = p.1.val + 1 ∧
        abAnnularCrossAdj abPortP (if p.1.val + 2 < k then abPortR else abPortP) p.2 q.2) ∨
      (p.1.val = q.1.val + 1 ∧
        abAnnularCrossAdj abPortP (if q.1.val + 2 < k then abPortR else abPortP) q.2 p.2)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩) fun h' ↦ Or.inr h'.symm⟩
  loopless := ⟨fun p h ↦ h.elim (fun ⟨_, h2⟩ ↦ abSeedGraph.loopless.irrefl p.2 h2) fun h' ↦ by
    rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega⟩

/-- Definitional expansion of `abCounterexampleFamily`. -/
theorem abCounterexampleFamily_def (k : ℕ) :
    abCounterexampleFamily k =
      SimpleGraph.mk
        (fun p q : Fin k × Fin 31 ↦
          (p.1 = q.1 ∧ abSeedGraph.Adj p.2 q.2) ∨
            (q.1.val = p.1.val + 1 ∧
              abAnnularCrossAdj abPortP (if p.1.val + 2 < k then abPortR else abPortP) p.2 q.2) ∨
            (p.1.val = q.1.val + 1 ∧
              abAnnularCrossAdj abPortP (if q.1.val + 2 < k then abPortR else abPortP) q.2 p.2))
        ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩) fun h' ↦ Or.inr h'.symm⟩
        ⟨fun p h ↦ h.elim (fun ⟨_, h2⟩ ↦ abSeedGraph.loopless.irrefl p.2 h2) fun h' ↦ by
          rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega⟩ := rfl

@[simp, grind =]
theorem abCounterexampleFamily_adj {k : ℕ} {p q : Fin k × Fin 31} :
    (abCounterexampleFamily k).Adj p q ↔
      (p.1 = q.1 ∧ abSeedGraph.Adj p.2 q.2) ∨
        (q.1.val = p.1.val + 1 ∧
          abAnnularCrossAdj abPortP (if p.1.val + 2 < k then abPortR else abPortP) p.2 q.2) ∨
        (p.1.val = q.1.val + 1 ∧
          abAnnularCrossAdj abPortP (if q.1.val + 2 < k then abPortR else abPortP) q.2 p.2) :=
  Iff.rfl

/-- Decidable adjacency instance on `abCounterexampleFamily k`. -/
instance instDecidableRelAbCounterexampleFamilyAdj (k : ℕ) :
    DecidableRel (abCounterexampleFamily k).Adj := fun p q ↦
  inferInstanceAs (Decidable ((p.1 = q.1 ∧ abSeedGraph.Adj p.2 q.2) ∨ _))

/-- Each vertex slice `{i} × Fin 31` in `abCounterexampleFamily k` induces an isomorphic copy of
`abSeedGraph`, because no annulus adds edges within a single seed copy. -/
@[expose]
def abSeedSliceIso (k : ℕ) (i : Fin k) :
    (abCounterexampleFamily k).induce (Set.range fun u : Fin 31 ↦ (i, u)) ≃g abSeedGraph where
  toFun p := p.1.2
  invFun u := ⟨(i, u), ⟨u, rfl⟩⟩
  left_inv := by rintro ⟨⟨j, u⟩, ⟨v, hv⟩⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv; rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨⟨i₁, u⟩, ⟨u', hu⟩⟩ ⟨⟨i₂, v⟩, ⟨v', hv⟩⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
    change abSeedGraph.Adj u' v' ↔ (abCounterexampleFamily k).Adj (i, u') (i, v')
    rw [abCounterexampleFamily_adj]
    exact ⟨fun h ↦ Or.inl ⟨rfl, h⟩, fun h ↦ h.elim And.right fun h' ↦ by
      rcases h' with ⟨hc, _⟩ | ⟨hc, _⟩ <;> (dsimp only at hc; omega)⟩

/-- Open annular chain on `m + 1` copies of `abSeedGraph` (`Fin (m + 1) × Fin 31`), where all `m`
joins pair `abPortP` on copy `i` with `abPortR` on copy `i + 1`, leaving `abPortP` on `Fin.last m`
untouched for inductive extension. -/
@[expose]
def abOpenChain (m : ℕ) : SimpleGraph (Fin (m + 1) × Fin 31) where
  Adj p q :=
    (p.1 = q.1 ∧ abSeedGraph.Adj p.2 q.2) ∨
      (q.1.val = p.1.val + 1 ∧ abAnnularCrossAdj abPortP abPortR p.2 q.2) ∨
      (p.1.val = q.1.val + 1 ∧ abAnnularCrossAdj abPortP abPortR q.2 p.2)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩) fun h' ↦ Or.inr h'.symm⟩
  loopless := ⟨fun p h ↦ h.elim (fun ⟨_, h2⟩ ↦ abSeedGraph.loopless.irrefl p.2 h2) fun h' ↦ by
    rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega⟩

/-- Definitional expansion of `abOpenChain`. -/
theorem abOpenChain_def (m : ℕ) :
    abOpenChain m =
      SimpleGraph.mk
        (fun p q : Fin (m + 1) × Fin 31 ↦
          (p.1 = q.1 ∧ abSeedGraph.Adj p.2 q.2) ∨
            (q.1.val = p.1.val + 1 ∧ abAnnularCrossAdj abPortP abPortR p.2 q.2) ∨
            (p.1.val = q.1.val + 1 ∧ abAnnularCrossAdj abPortP abPortR q.2 p.2))
        ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩) fun h' ↦ Or.inr h'.symm⟩
        ⟨fun p h ↦ h.elim (fun ⟨_, h2⟩ ↦ abSeedGraph.loopless.irrefl p.2 h2) fun h' ↦ by
          rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega⟩ := rfl

@[simp, grind =]
theorem abOpenChain_adj {m : ℕ} {p q : Fin (m + 1) × Fin 31} :
    (abOpenChain m).Adj p q ↔
      (p.1 = q.1 ∧ abSeedGraph.Adj p.2 q.2) ∨
        (q.1.val = p.1.val + 1 ∧ abAnnularCrossAdj abPortP abPortR p.2 q.2) ∨
        (p.1.val = q.1.val + 1 ∧ abAnnularCrossAdj abPortP abPortR q.2 p.2) := Iff.rfl

private lemma abAnnularCrossAdj_pair_left {A : Type*} {i a : A} {u v : Fin 3 → Fin 31}
    {x y : Fin 31} :
    abAnnularCrossAdj (fun j ↦ (a, u j)) v (i, x) y ↔
      i = a ∧ abAnnularCrossAdj u v x y := by
  simp only [abAnnularCrossAdj_def, Prod.mk.injEq]
  refine ⟨fun h ↦ ?_, fun ⟨hi, h⟩ ↦ ?_⟩
  · rcases h with ⟨⟨rfl, hx⟩, hy⟩ | ⟨⟨rfl, hx⟩, hy⟩ | ⟨⟨rfl, hx⟩, hy⟩ |
      ⟨⟨rfl, hx⟩, hy⟩ | ⟨⟨rfl, hx⟩, hy⟩ | ⟨⟨rfl, hx⟩, hy⟩
    exacts [⟨rfl, Or.inl ⟨hx, hy⟩⟩, ⟨rfl, Or.inr (Or.inl ⟨hx, hy⟩)⟩,
      ⟨rfl, Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))⟩, ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩)))⟩,
      ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))))⟩,
      ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hy⟩))))⟩]
  · subst hi
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    exacts [Or.inl ⟨⟨rfl, hx⟩, hy⟩, Or.inr (Or.inl ⟨⟨rfl, hx⟩, hy⟩),
      Or.inr (Or.inr (Or.inl ⟨⟨rfl, hx⟩, hy⟩)), Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨rfl, hx⟩, hy⟩))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨rfl, hx⟩, hy⟩)))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨rfl, hx⟩, hy⟩))))]

/-- Base isomorphism `abSeedGraph ≃g abOpenChain 0` on a single seed copy. -/
@[expose]
def abOpenChainZeroIso : abSeedGraph ≃g abOpenChain 0 where
  toFun u := (0, u)
  invFun p := p.2
  left_inv _ := rfl
  right_inv p := Prod.ext (Fin.ext (by omega)) rfl
  map_rel_iff' := by
    intro u v
    change (abOpenChain 0).Adj (0, u) (0, v) ↔ abSeedGraph.Adj u v
    rw [abOpenChain_adj]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨rfl, h⟩⟩
    rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · dsimp only at h; omega
    · dsimp only at h; omega

/-- Inductive step isomorphism identifying the annular join of `abOpenChain m` and `abSeedGraph`
along `(Fin.last m, abPortP ·)` and `abPortR` with `abOpenChain (m + 1)`. -/
@[expose]
def abOpenChainSuccIso (m : ℕ) :
    abAnnularJoin (abOpenChain m) abSeedGraph
      (fun j ↦ (Fin.last m, abPortP j)) abPortR ≃g abOpenChain (m + 1) where
  toFun
    | Sum.inl (i, u) => (i.castSucc, u)
    | Sum.inr v => (Fin.last (m + 1), v)
  invFun p := if h : p.1.val < m + 1 then Sum.inl (⟨p.1.val, h⟩, p.2) else Sum.inr p.2
  left_inv := by
    rintro (⟨i, u⟩ | v) <;> dsimp only <;> split_ifs with h
    exacts [rfl, absurd i.isLt h, absurd h (by dsimp [Fin.val_last]; omega), rfl]
  right_inv := by
    rintro ⟨k, w⟩; dsimp only; split_ifs with h
    · exact Prod.ext (Fin.ext rfl) rfl
    · exact Prod.ext (Fin.ext (by dsimp only [Fin.val_last]; omega)) rfl
  map_rel_iff' := by
    have hcross : ∀ (i : Fin (m + 1)) (u v : Fin 31),
        (abOpenChain (m + 1)).Adj (i.castSucc, u) (Fin.last (m + 1), v) ↔
          abAnnularCrossAdj (fun j ↦ (Fin.last m, abPortP j)) abPortR (i, u) v := fun i u v ↦ by
      rw [abOpenChain_adj, abAnnularCrossAdj_pair_left]
      have hne : i.castSucc ≠ Fin.last (m + 1) :=
        fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
      have hnot_rev : ¬ i.castSucc.val = (Fin.last (m + 1)).val + 1 := by dsimp; omega
      have hfwd : (Fin.last (m + 1)).val = i.castSucc.val + 1 ↔ i = Fin.last m :=
        ⟨fun h ↦ Fin.ext (by dsimp at h ⊢; omega), fun h ↦ by subst h; rfl⟩
      simp only [hne, false_and, hnot_rev, or_false, false_or, hfwd]
    rintro (⟨i, u⟩ | u) (⟨j, v⟩ | v)
    · change (abOpenChain (m + 1)).Adj (i.castSucc, u) (j.castSucc, v) ↔
        (abOpenChain m).Adj (i, u) (j, v)
      simp only [abOpenChain_adj, Fin.castSucc_inj, Fin.val_castSucc]
    · exact hcross i u v
    · change (abOpenChain (m + 1)).Adj (Fin.last (m + 1), u) (j.castSucc, v) ↔ _
      rw [adj_comm]; exact hcross j v u
    · change (abOpenChain (m + 1)).Adj (Fin.last (m + 1), u) (Fin.last (m + 1), v) ↔
        abSeedGraph.Adj u v
      rw [abOpenChain_adj]
      exact ⟨fun h ↦ h.elim And.right fun h' ↦ by
          rcases h' with ⟨hc, _⟩ | ⟨hc, _⟩ <;> (dsimp [Fin.val_last] at hc; omega),
        fun h ↦ Or.inl ⟨rfl, h⟩⟩

/-- Final-step isomorphism for `k ≥ 2`, identifying `abCounterexampleFamily k` with the annular
join of `abOpenChain (k - 2)` and `abSeedGraph` along `(Fin.last (k - 2), abPortP ·)` and
`abPortP`. -/
@[expose]
def abCounterexampleFamilyIso {k : ℕ} (hk : 2 ≤ k) :
    abAnnularJoin (abOpenChain (k - 2)) abSeedGraph
      (fun j ↦ (Fin.last (k - 2), abPortP j)) abPortP ≃g abCounterexampleFamily k where
  toFun
    | Sum.inl (i, u) => (⟨i.val, by omega⟩, u)
    | Sum.inr v => (⟨k - 1, by omega⟩, v)
  invFun p := if h : p.1.val < k - 1 then Sum.inl (⟨p.1.val, by omega⟩, p.2) else Sum.inr p.2
  left_inv := by
    rintro (⟨i, u⟩ | v) <;> dsimp only <;> split_ifs with h <;> first | rfl | omega
  right_inv := by
    rintro ⟨j, w⟩; dsimp only; split_ifs with h
    · exact Prod.ext (Fin.ext rfl) rfl
    · exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
  map_rel_iff' := by
    have hcross : ∀ (i : Fin (k - 2 + 1)) (u v : Fin 31),
        (abCounterexampleFamily k).Adj (⟨i.val, by omega⟩, u) (⟨k - 1, by omega⟩, v) ↔
          abAnnularCrossAdj (fun j ↦ (Fin.last (k - 2), abPortP j)) abPortP (i, u) v :=
      fun i u v ↦ by
        rw [abCounterexampleFamily_adj, abAnnularCrossAdj_pair_left]
        have hne : (⟨i.val, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ :=
          fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
        have hnot_rev : ¬ i.val = (k - 1) + 1 := by omega
        simp only [hne, false_and, hnot_rev, or_false, false_or]
        refine ⟨fun ⟨hfwd, hc⟩ ↦ ?_, fun ⟨hi, hc⟩ ↦ ?_⟩
        · rw [ite_eq_right (by omega)] at hc; exact ⟨Fin.ext (by dsimp; omega), hc⟩
        · have hval : i.val = k - 2 := (congrArg Fin.val hi).trans (Fin.val_last (k - 2))
          rw [ite_eq_right (by omega)]
          exact ⟨by omega, hc⟩
    rintro (⟨i, u⟩ | u) (⟨j, v⟩ | v)
    · change (abCounterexampleFamily k).Adj (⟨i.val, by omega⟩, u) (⟨j.val, by omega⟩, v) ↔
        (abOpenChain (k - 2)).Adj (i, u) (j, v)
      rw [abCounterexampleFamily_adj, abOpenChain_adj]
      have heq_ij : (⟨i.val, by omega⟩ : Fin k) = ⟨j.val, by omega⟩ ↔ i = j :=
        ⟨fun h ↦ Fin.ext (congrArg (fun z : Fin k ↦ z.val) h), fun h ↦ by subst h; rfl⟩
      dsimp only; rw [heq_ij]
      exact or_congr_right (or_congr
        ⟨fun ⟨hfwd, hc⟩ ↦ ⟨hfwd, by rwa [ite_eq_left (by omega)] at hc⟩,
          fun ⟨hfwd, hc⟩ ↦ ⟨hfwd, by rwa [ite_eq_left (by omega)]⟩⟩
        ⟨fun ⟨hfwd, hc⟩ ↦ ⟨hfwd, by rwa [ite_eq_left (by omega)] at hc⟩,
          fun ⟨hfwd, hc⟩ ↦ ⟨hfwd, by rwa [ite_eq_left (by omega)]⟩⟩)
    · exact hcross i u v
    · change (abCounterexampleFamily k).Adj (⟨k - 1, by omega⟩, u) (⟨j.val, by omega⟩, v) ↔ _
      rw [adj_comm]; exact hcross j v u
    · change (abCounterexampleFamily k).Adj (⟨k - 1, by omega⟩, u) (⟨k - 1, by omega⟩, v) ↔
        abSeedGraph.Adj u v
      rw [abCounterexampleFamily_adj]; dsimp only
      exact ⟨fun h ↦ h.elim And.right fun h' ↦ by rcases h' with ⟨hc, _⟩ | ⟨hc, _⟩ <;> omega,
        fun h ↦ Or.inl ⟨rfl, h⟩⟩

/-! ### 2. Lemma 6.2: Sphere Triangulation Topology and Counts -/

/-- Exact `Fintype.card` vertex count `31 * k` of `Fin k × Fin 31`. -/
theorem card_vert_abCounterexampleFamily (k : ℕ) :
    Fintype.card (Fin k × Fin 31) = 31 * k := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Exact `Nat.card` vertex count `31 * k` of `Fin k × Fin 31`. -/
theorem natCard_vert_abCounterexampleFamily (k : ℕ) :
    Nat.card (Fin k × Fin 31) = 31 * k := by
  rw [Nat.card_eq_fintype_card, card_vert_abCounterexampleFamily]

private lemma connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (e : G ≃g H) : H.Connected :=
  (connected_iff H).mpr
    ⟨fun x y ↦ by
      simpa [e.apply_symm_apply] using (hG.preconnected (e.symm x) (e.symm y)).map e.toHom,
      ⟨e hG.nonempty.some⟩⟩

private lemma connected_abOpenChain (m : ℕ) : (abOpenChain m).Connected := by
  induction m with
  | zero => exact connected_of_iso connected_abSeedGraph abOpenChainZeroIso
  | succ m ih =>
    exact connected_of_iso (connected_abAnnularJoin ih connected_abSeedGraph)
      (abOpenChainSuccIso m)

/-- For every `k ≥ 2`, `abCounterexampleFamily k` is connected. -/
theorem connected_abCounterexampleFamily {k : ℕ} (hk : 2 ≤ k) :
    (abCounterexampleFamily k).Connected :=
  connected_of_iso
    (connected_abAnnularJoin (connected_abOpenChain (k - 2)) connected_abSeedGraph)
    (abCounterexampleFamilyIso hk)

private lemma facePerm_ofIso_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (P : PlanarRotation G) (e : G ≃g H) (d : G.Dart) :
    (P.ofIso e).facePerm (isoDartEquiv e d) = isoDartEquiv e (P.facePerm d) := by
  have hrot : (P.ofIso e).rot (isoDartEquiv e d) = isoDartEquiv e (P.rot d) := by
    change (isoDartEquiv e).permCongr P.rot (isoDartEquiv e d) = _
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rw [PlanarRotation.facePerm_apply, hrot]
  rfl

private abbrev OpenChainBundle (m : ℕ) :=
  (rotSys : PlanarRotation (abOpenChain m)) ×
    { portDart : (abOpenChain m).Dart //
      rotSys.IsTriangularRotation ∧
      rotSys.facePerm (rotSys.facePerm (rotSys.facePerm portDart)) = portDart ∧
      portDart.fst = (Fin.last m, abPortP 0) ∧
      (rotSys.facePerm portDart).fst = (Fin.last m, abPortP 1) ∧
      portDart.snd = (Fin.last m, abPortP 2) }

private lemma seedRevPortR_spec :
    let P₂ := abReversePlanarRotation abSeedRotation
    let dR := abSeedRotation.rot abPortRDart
    P₂.IsTriangularRotation ∧
      P₂.facePerm (P₂.facePerm (P₂.facePerm dR)) = dR ∧
      dR.fst = abPortR 0 ∧ dR.snd = abPortR 1 ∧ (P₂.facePerm dR).fst = abPortR 2 := by
  obtain ⟨htri, h0, h1, h2⟩ :=
    facePerm_three_abReversePlanarRotation_rot abSeedRotation facePerm_three_abPortRDart
  exact ⟨isTriangularRotation_abReversePlanarRotation isTriangularRotation_abSeedRotation,
    htri, h0, h1.trans facePerm_abPortRDart_fst, h2⟩

private lemma seedRevPortP_spec :
    let P₂ := abReversePlanarRotation abSeedRotation
    let dP := abSeedRotation.rot abPortPDart
    P₂.IsTriangularRotation ∧
      P₂.facePerm (P₂.facePerm (P₂.facePerm dP)) = dP ∧
      dP.fst = abPortP 0 ∧ dP.snd = abPortP 1 ∧ (P₂.facePerm dP).fst = abPortP 2 := by
  obtain ⟨htri, h0, h1, h2⟩ :=
    facePerm_three_abReversePlanarRotation_rot abSeedRotation facePerm_three_abPortPDart
  exact ⟨isTriangularRotation_abReversePlanarRotation isTriangularRotation_abSeedRotation,
    htri, h0, h1.trans facePerm_abPortPDart_fst, h2⟩

private noncomputable def openChainBundle : ∀ m : ℕ, OpenChainBundle m
  | 0 =>
    let P₀ := abSeedRotation.ofIso abOpenChainZeroIso
    let d₀ := isoDartEquiv abOpenChainZeroIso abPortPDart
    ⟨P₀, ⟨d₀, isTriangularRotation_abSeedRotation.ofIso abOpenChainZeroIso,
      by
        dsimp only [P₀, d₀]
        rw [facePerm_ofIso_apply, facePerm_ofIso_apply, facePerm_ofIso_apply,
          facePerm_three_abPortPDart],
      rfl,
      by
        dsimp only [P₀, d₀]; rw [facePerm_ofIso_apply]
        exact congrArg (fun v ↦ ((0 : Fin 1), v)) facePerm_abPortPDart_fst,
      rfl⟩⟩
  | m + 1 =>
    let b := openChainBundle m; let sr := seedRevPortR_spec; let sp := seedRevPortP_spec
    let P_join := abAnnularJoinPlanarRotation b.2.2.1 sr.1
      (connected_abOpenChain m) connected_abSeedGraph
      b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2 sr.2.1 sr.2.2.1 sr.2.2.2.1 sr.2.2.2.2
    have hP_join_tri := isTriangularRotation_abAnnularJoinPlanarRotation b.2.2.1 sr.1
      (connected_abOpenChain m) connected_abSeedGraph
      b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2 sr.2.1 sr.2.2.1 sr.2.2.2.1 sr.2.2.2.2
    have hdisj := Set.disjoint_left.mp disjoint_range_abPortP_range_abPortR
    have hpres := facePerm_three_abAnnularJoinPlanarRotation_inrDart b.2.2.1 sr.1
      (connected_abOpenChain m) connected_abSeedGraph
      b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2 sr.2.1 sr.2.2.1 sr.2.2.2.1 sr.2.2.2.2
      sp.2.1 (hdisj ⟨0, sp.2.2.1.symm⟩) (hdisj ⟨1, sp.2.2.2.1.symm⟩) (hdisj ⟨2, sp.2.2.2.2.symm⟩)
    let g_join := abAnnularJoinInrDart (G₁ := abOpenChain m)
      (u := fun j ↦ (Fin.last m, abPortP j)) (v := abPortR) (abSeedRotation.rot abPortPDart)
    have hrev := facePerm_three_abReversePlanarRotation_rot P_join hpres.1
    let P_rev := abReversePlanarRotation P_join; let g_rev := P_join.rot g_join
    let iso := abOpenChainSuccIso m
    ⟨P_rev.ofIso iso, ⟨isoDartEquiv iso g_rev,
      (isTriangularRotation_abReversePlanarRotation hP_join_tri).ofIso iso,
      by rw [facePerm_ofIso_apply, facePerm_ofIso_apply, facePerm_ofIso_apply, hrev.1],
      by change iso g_rev.fst = _; rw [hrev.2.1, hpres.2.1, sp.2.2.1]; rfl,
      by
        rw [facePerm_ofIso_apply]; change iso (P_rev.facePerm g_rev).fst = _
        rw [hrev.2.2.2, hpres.2.2.1, sp.2.2.2.1]; rfl,
      by change iso g_rev.snd = _; rw [hrev.2.2.1, hpres.2.2.2, sp.2.2.2.2]; rfl⟩⟩

/-- Explicit genus-zero spherical rotation system on `abCounterexampleFamily k` for `k ≥ 2`,
constructed by closing `abOpenChain (k - 2)` with a final reflected copy of `abSeedRotation`
along `abPortP`. -/
noncomputable def abCounterexampleFamilyRotation {k : ℕ} (hk : 2 ≤ k) :
    PlanarRotation (abCounterexampleFamily k) :=
  let b := openChainBundle (k - 2)
  let sp := seedRevPortP_spec
  (abAnnularJoinPlanarRotation b.2.2.1 sp.1
    (connected_abOpenChain (k - 2)) connected_abSeedGraph
    b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2 sp.2.1 sp.2.2.1 sp.2.2.2.1 sp.2.2.2.2).ofIso
    (abCounterexampleFamilyIso hk)

/-- For every `k ≥ 2`, `abCounterexampleFamilyRotation hk` is a triangular planar rotation
(`IsTriangularRotation`). -/
theorem isTriangularRotation_abCounterexampleFamilyRotation {k : ℕ} (hk : 2 ≤ k) :
    (abCounterexampleFamilyRotation hk).IsTriangularRotation :=
  let b := openChainBundle (k - 2)
  let sp := seedRevPortP_spec
  (isTriangularRotation_abAnnularJoinPlanarRotation b.2.2.1 sp.1
    (connected_abOpenChain (k - 2)) connected_abSeedGraph
    b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2 sp.2.1 sp.2.2.1 sp.2.2.2.1 sp.2.2.2.2).ofIso
    (abCounterexampleFamilyIso hk)

/-- For every `k ≥ 2`, `abCounterexampleFamily k` is topologically planar. -/
theorem isTopologicallyPlanar_abCounterexampleFamily {k : ℕ} (hk : 2 ≤ k) :
    (abCounterexampleFamily k).IsTopologicallyPlanar :=
  (isTriangularRotation_abCounterexampleFamilyRotation hk).isTopologicallyPlanar
    (connected_abCounterexampleFamily hk)
    (by rw [natCard_vert_abCounterexampleFamily]; omega)

/-- For every `k ≥ 2`, `abCounterexampleFamily k` has `93 * k - 6` edges (`edgeSet.ncard`). -/
theorem ncard_edgeSet_abCounterexampleFamily {k : ℕ} (hk : 2 ≤ k) :
    (abCounterexampleFamily k).edgeSet.ncard = 93 * k - 6 := by
  have hE := (isTriangularRotation_abCounterexampleFamilyRotation hk).ncard_edgeSet_add_six
    (connected_abCounterexampleFamily hk)
    (by rw [natCard_vert_abCounterexampleFamily]; omega)
  rw [natCard_vert_abCounterexampleFamily] at hE
  omega

/-- For every `k ≥ 2`, `(abCounterexampleFamily k).edgeFinset.card = 93 * k - 6`. -/
theorem card_edgeFinset_abCounterexampleFamily {k : ℕ} (hk : 2 ≤ k) :
    (abCounterexampleFamily k).edgeFinset.card = 93 * k - 6 := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset, ncard_edgeSet_abCounterexampleFamily hk]

/-- For every `k ≥ 2`, `abCounterexampleFamilyRotation hk` has `62 * k - 4` triangular faces. -/
theorem orbitCount_facePerm_abCounterexampleFamilyRotation {k : ℕ} (hk : 2 ≤ k) :
    orbitCount (abCounterexampleFamilyRotation hk).facePerm = 62 * k - 4 := by
  have hF := (isTriangularRotation_abCounterexampleFamilyRotation hk).orbitCount_facePerm_add_four
    (connected_abCounterexampleFamily hk)
    (by rw [natCard_vert_abCounterexampleFamily]; omega)
  rw [natCard_vert_abCounterexampleFamily] at hF
  omega

/-- For every `k ≥ 2`, `abCounterexampleFamily k` is a simple maximal planar graph. -/
theorem isMaximalPlanarGraph_abCounterexampleFamily {k : ℕ} (hk : 2 ≤ k) :
    (abCounterexampleFamily k).IsMaximalPlanarGraph :=
  IsMaximalPlanarGraph.of_isTopologicallyPlanar
    (by rw [natCard_vert_abCounterexampleFamily]; omega)
    (isTopologicallyPlanar_abCounterexampleFamily hk)
    (by rw [ncard_edgeSet_abCounterexampleFamily hk, natCard_vert_abCounterexampleFamily]; omega)

/-! ### 3. Lemma 6.3: Exact Induced-Forest Number $a(M_k) = 15k$ -/

/-- Explicit `15 * k`-vertex induced-forest witness `Finset.univ ×ˢ abSeedPathWitness` in
`abCounterexampleFamily k`, taking the `15`-vertex path witness `abSeedPathWitness` in every seed
copy. -/
@[expose]
def abFamilyPathWitness (k : ℕ) : Finset (Fin k × Fin 31) :=
  Finset.univ ×ˢ abSeedPathWitness

/-- Definitional expansion of `abFamilyPathWitness`. -/
theorem abFamilyPathWitness_def (k : ℕ) :
    abFamilyPathWitness k = Finset.univ ×ˢ abSeedPathWitness := rfl

/-- `abFamilyPathWitness k` has cardinality `15 * k`. -/
@[simp, grind =]
theorem card_abFamilyPathWitness (k : ℕ) :
    (abFamilyPathWitness k).card = 15 * k := by
  rw [abFamilyPathWitness_def, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    card_abSeedPathWitness, mul_comm]

/-- `abFamilyPathWitness k` is an induced forest in `abCounterexampleFamily k` for every `k : ℕ`,
because every seed witness `abSeedPathWitness` avoids `abPortP` and `abPortR`. -/
theorem isInducedForest_abFamilyPathWitness (k : ℕ) :
    (abCounterexampleFamily k).IsInducedForest
      (abFamilyPathWitness k : Set (Fin k × Fin 31)) := by
  rw [isInducedForest_iff]
  let H := (abCounterexampleFamily k).induce (abFamilyPathWitness k : Set (Fin k × Fin 31))
  have hadj : ∀ p q : (abFamilyPathWitness k : Set (Fin k × Fin 31)),
      H.Adj p q → p.1.1 = q.1.1 ∧ abSeedGraph.Adj p.1.2 q.1.2 := fun p q hpq ↦ by
    rcases abCounterexampleFamily_adj.mp hpq with h | ⟨_, hc⟩ | ⟨_, hc⟩
    · exact h
    · exact absurd (Finset.mem_product.mp p.2).2 (Set.disjoint_left.mp
        disjoint_range_abPortP_abSeedPathWitness (mem_range_of_abAnnularCrossAdj hc).1)
    · exact absurd (Finset.mem_product.mp q.2).2 (Set.disjoint_left.mp
        disjoint_range_abPortP_abSeedPathWitness (mem_range_of_abAnnularCrossAdj hc).1)
  have hwalk : ∀ {a b : (abFamilyPathWitness k : Set (Fin k × Fin 31))} (w : H.Walk a b),
      ∀ z ∈ w.support, z.1.1 = a.1.1 := fun w ↦ by
    induction w with
    | nil => intro z hz; rw [Walk.support_nil, List.mem_singleton] at hz; rw [hz]
    | @cons u v _ huv _ ih =>
      intro z hz; rw [Walk.support_cons, List.mem_cons] at hz
      exact hz.elim (fun h ↦ by rw [h]) fun hz' ↦ (ih z hz').trans (hadj u v huv).1.symm
  intro u₀ c hc
  let S₀ : Set (abFamilyPathWitness k : Set (Fin k × Fin 31)) := {z | z.1.1 = u₀.1.1}
  have hmem : ∀ z ∈ c.support, z ∈ S₀ := hwalk c
  let fS₀ : H.induce S₀ →g H := (Embedding.induce S₀).toHom
  have hmap : (c.induce S₀ hmem).map fS₀ = c := c.map_induce hmem
  have hc₀ : (c.induce S₀ hmem).IsCycle :=
    ⟨⟨⟨List.Nodup.of_map (Sym2.map fS₀) (by rw [← Walk.edges_map, hmap]; exact hc.edges_nodup)⟩,
      fun hnil ↦ hc.ne_nil (by rw [← hmap, hnil]; rfl)⟩,
      List.Nodup.of_map fS₀
        (by rw [List.map_tail, ← Walk.support_map, hmap]; exact hc.support_nodup)⟩
  let proj : H.induce S₀ →g abSeedGraph.induce (abSeedPathWitness : Set (Fin 31)) :=
    { toFun := fun x ↦ ⟨x.1.1.2, (Finset.mem_product.mp x.1.2).2⟩
      map_rel' := fun {x y} hxy ↦ (hadj x.1 y.1 hxy).2 }
  exact isInducedForest_abSeedPathWitness ((c.induce S₀ hmem).map proj)
    (hc₀.map fun x y hxy ↦
      Subtype.ext (Subtype.ext (Prod.ext (x.2.trans y.2.symm) (congrArg Subtype.val hxy))))

private lemma isInducedForest_preimage_of_embed {U V : Type*} {K : SimpleGraph U}
    {G : SimpleGraph V} (e : K ↪g G) {F : Set V} (hF : G.IsInducedForest F) :
    K.IsInducedForest (e ⁻¹' F) := by
  rw [isInducedForest_iff] at hF ⊢
  exact hF.embedding ⟨⟨fun x ↦ ⟨e x.1, x.2⟩,
    fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h))⟩, e.map_rel_iff⟩

private lemma inducedForestNum_abOpenChain_le (m : ℕ) :
    (abOpenChain m).inducedForestNum ≤ 15 * (m + 1) := by
  classical
  refine inducedForestNum_le_iff.mpr fun F hF ↦ ?_
  have hfiber : ∀ i : Fin (m + 1),
      (Finset.univ.filter fun u : Fin 31 ↦ (i, u) ∈ F).card ≤ 15 := fun i ↦ by
    let emb : abSeedGraph ↪g abOpenChain m :=
      ⟨⟨fun u ↦ (i, u), fun _ _ h ↦ (Prod.mk.inj h).2⟩, fun {u v} ↦ by
        change (abOpenChain m).Adj (i, u) (i, v) ↔ abSeedGraph.Adj u v
        rw [abOpenChain_adj]; dsimp only
        exact ⟨fun h ↦ h.elim And.right fun h' ↦ by rcases h' with ⟨hc, _⟩ | ⟨hc, _⟩ <;> omega,
          fun h ↦ Or.inl ⟨rfl, h⟩⟩⟩
    let Fi : Finset (Fin 31) := Finset.univ.filter fun u ↦ (i, u) ∈ F
    have hFi : abSeedGraph.IsInducedForest (Fi : Set (Fin 31)) := by
      have hcoe : (Fi : Set (Fin 31)) = emb ⁻¹' (F : Set (Fin (m + 1) × Fin 31)) := by
        ext u; simp only [Fi, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [hcoe]; exact isInducedForest_preimage_of_embed emb hF
    exact hFi.card_le_inducedForestNum.trans inducedForestNum_abSeedGraph.le
  have hsum : F.card = ∑ i : Fin (m + 1),
      (Finset.univ.filter fun u : Fin 31 ↦ (i, u) ∈ F).card := by
    have heq : F = (Finset.univ : Finset (Fin (m + 1) × Fin 31)).filter (· ∈ F) := by ext p; simp
    conv_lhs => rw [heq]
    rw [Finset.card_filter, Fintype.sum_prod_type]; simp_rw [Finset.card_filter]
  rw [hsum]
  exact (Finset.sum_le_sum fun i _ ↦ hfiber i).trans (by simp [mul_comm])

/-- For every `k ≥ 2`, `(abCounterexampleFamily k).inducedForestNum = 15 * k`. -/
theorem inducedForestNum_abCounterexampleFamily {k : ℕ} (hk : 2 ≤ k) :
    (abCounterexampleFamily k).inducedForestNum = 15 * k := by
  classical
  refine le_antisymm ?_
    (card_abFamilyPathWitness k ▸ (isInducedForest_abFamilyPathWitness k).card_le_inducedForestNum)
  rw [← Iso.inducedForestNum_eq (abCounterexampleFamilyIso hk), inducedForestNum_le_iff]
  intro F hF
  let G₁ := abOpenChain (k - 2); let u := fun j : Fin 3 ↦ (Fin.last (k - 2), abPortP j)
  let F₁ : Finset (Fin (k - 2 + 1) × Fin 31) := Finset.univ.filter fun x ↦ Sum.inl x ∈ F
  let F₂ : Finset (Fin 31) := Finset.univ.filter fun y ↦ Sum.inr y ∈ F
  have hF₁ : G₁.IsInducedForest (F₁ : Set (Fin (k - 2 + 1) × Fin 31)) := by
    have hcoe : (F₁ : Set _) = abAnnularJoinInlEmbed G₁ abSeedGraph u abPortP ⁻¹' (F : Set _) := by
      ext x; simp only [F₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    rw [hcoe]; exact isInducedForest_preimage_of_embed _ hF
  have hF₂ : abSeedGraph.IsInducedForest (F₂ : Set (Fin 31)) := by
    have hcoe : (F₂ : Set _) = abAnnularJoinInrEmbed G₁ abSeedGraph u abPortP ⁻¹' (F : Set _) := by
      ext y; simp only [F₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    rw [hcoe]; exact isInducedForest_preimage_of_embed _ hF
  have hsplit : F = F₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ F₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (x | y) <;> simp [F₁, F₂]
  have hcard : F.card = F₁.card + F₂.card := by
    conv_lhs => rw [hsplit]
    rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
    rw [Finset.disjoint_left]; intro z hz₁ hz₂
    rcases Finset.mem_map.mp hz₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hz₂ with ⟨_, _, h⟩; exact Sum.inr_ne_inl h
  have hle₁ := hF₁.card_le_inducedForestNum.trans (inducedForestNum_abOpenChain_le (k - 2))
  have hle₂ := hF₂.card_le_inducedForestNum.trans inducedForestNum_abSeedGraph.le
  omega

/-! ### 4. Lemma 6.4 & Remark 6.5: Degrees -/

private lemma card_filter_abAnnularCrossAdj_left {v : Fin 3 → Fin 31} (hv : Function.Injective v)
    (x : Fin 31) :
    (Finset.univ.filter fun y : Fin 31 ↦ abAnnularCrossAdj abPortP v x y).card =
      if x ∈ Set.range abPortP then 2 else 0 := by
  classical
  by_cases hx : x ∈ Set.range abPortP
  · rw [ite_eq_left hx]; rcases hx with ⟨a, rfl⟩
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> decide
    rcases ha with rfl | rfl | rfl
    · rw [show (Finset.univ.filter fun y ↦ abAnnularCrossAdj abPortP v (abPortP 0) y) = {v 0, v 2}
        by ext y; simp [abAnnularCrossAdj_def], Finset.card_pair (hv.ne (by decide))]
    · rw [show (Finset.univ.filter fun y ↦ abAnnularCrossAdj abPortP v (abPortP 1) y) = {v 0, v 1}
        by ext y; simp [abAnnularCrossAdj_def], Finset.card_pair (hv.ne (by decide))]
    · rw [show (Finset.univ.filter fun y ↦ abAnnularCrossAdj abPortP v (abPortP 2) y) = {v 1, v 2}
        by ext y; simp [abAnnularCrossAdj_def], Finset.card_pair (hv.ne (by decide))]
  · rw [ite_eq_right hx, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun _ _ hxy ↦ hx (mem_range_of_abAnnularCrossAdj hxy).1

private lemma card_filter_abAnnularCrossAdj_right {v : Fin 3 → Fin 31} (hv : Function.Injective v)
    (x : Fin 31) :
    (Finset.univ.filter fun y : Fin 31 ↦ abAnnularCrossAdj abPortP v y x).card =
      if x ∈ Set.range v then 2 else 0 := by
  classical
  have hv01 := hv.ne (by decide : (0 : Fin 3) ≠ 1)
  have hv02 := hv.ne (by decide : (0 : Fin 3) ≠ 2)
  have hv12 := hv.ne (by decide : (1 : Fin 3) ≠ 2)
  by_cases hx : x ∈ Set.range v
  · rw [ite_eq_left hx]; rcases hx with ⟨b, rfl⟩
    have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> decide
    rcases hb with rfl | rfl | rfl
    · rw [show (Finset.univ.filter fun y ↦ abAnnularCrossAdj abPortP v y (v 0)) =
        {abPortP 0, abPortP 1} by ext y; simp [abAnnularCrossAdj_def, hv01, hv02]]; decide
    · rw [show (Finset.univ.filter fun y ↦ abAnnularCrossAdj abPortP v y (v 1)) =
        {abPortP 1, abPortP 2} by ext y; simp [abAnnularCrossAdj_def, hv01.symm, hv12]]; decide
    · rw [show (Finset.univ.filter fun y ↦ abAnnularCrossAdj abPortP v y (v 2)) =
        {abPortP 2, abPortP 0} by
          ext y; simp [abAnnularCrossAdj_def, hv02.symm, hv12.symm, or_comm]]; decide
  · rw [ite_eq_right hx, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun _ _ hyx ↦ hx (mem_range_of_abAnnularCrossAdj hyx).2

/-- Exact degree formula for every vertex `(i, x)` of `abCounterexampleFamily k` (`k ≥ 2`): each
seed uses `abPortP` once (`+2` degree on `abPortP`) and intermediate seeds `1 ≤ i < k - 1` also use
`abPortR` once (`+2` degree on `abPortR`). -/
theorem degree_abCounterexampleFamily {k : ℕ} (hk : 2 ≤ k) (i : Fin k) (x : Fin 31) :
    (abCounterexampleFamily k).degree (i, x) = abSeedGraph.degree x +
      (if x ∈ Set.range abPortP then 2 else 0) +
      (if 1 ≤ i.val ∧ i.val + 1 < k ∧ x ∈ Set.range abPortR then 2 else 0) := by
  classical
  rw [← card_neighborFinset_eq_degree]
  let slice (j : Fin k) : ℕ :=
    (Finset.univ.filter fun y : Fin 31 ↦ (abCounterexampleFamily k).Adj (i, x) (j, y)).card
  have hsum : ((abCounterexampleFamily k).neighborFinset (i, x)).card = ∑ j : Fin k, slice j := by
    rw [show (abCounterexampleFamily k).neighborFinset (i, x) =
        Finset.univ.filter fun q ↦ (abCounterexampleFamily k).Adj (i, x) q by
      ext q; simp [mem_neighborFinset], Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [slice, Finset.card_filter]
  rw [hsum]
  have hslice_same : slice i = abSeedGraph.degree x := by
    dsimp only [slice]; rw [← abSeedGraph.card_neighborFinset_eq_degree]; congr 1; ext y
    rw [Finset.mem_filter, mem_neighborFinset]
    simp only [Finset.mem_univ, true_and, abCounterexampleFamily_adj]
    exact ⟨fun h ↦ h.elim id fun h' ↦ by rcases h' with ⟨hc, _⟩ | ⟨hc, _⟩ <;> omega, Or.inl⟩
  have hslice_next : ∀ j : Fin k, j.val = i.val + 1 →
      slice j = if x ∈ Set.range abPortP then 2 else 0 := fun j hj ↦ by
    have hne : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
    have hV : Function.Injective (if i.val + 2 < k then abPortR else abPortP) := by
      split_ifs <;> [exact injective_abPortR; exact injective_abPortP]
    dsimp only [slice]
    rw [show (Finset.univ.filter fun y ↦ (abCounterexampleFamily k).Adj (i, x) (j, y)) =
        Finset.univ.filter fun y ↦
          abAnnularCrossAdj abPortP (if i.val + 2 < k then abPortR else abPortP) x y by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, abCounterexampleFamily_adj,
        hne, false_and, false_or]
      exact ⟨fun h ↦ h.elim And.right fun ⟨hc, _⟩ ↦ by omega, fun h ↦ Or.inl ⟨hj, h⟩⟩,
      card_filter_abAnnularCrossAdj_left hV]
  have hslice_prev : ∀ j : Fin k, i.val = j.val + 1 →
      slice j = if x ∈ Set.range (if j.val + 2 < k then abPortR else abPortP) then 2 else 0 :=
    fun j hj ↦ by
      have hne : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
      have hV : Function.Injective (if j.val + 2 < k then abPortR else abPortP) := by
        split_ifs <;> [exact injective_abPortR; exact injective_abPortP]
      dsimp only [slice]
      rw [show (Finset.univ.filter fun y ↦ (abCounterexampleFamily k).Adj (i, x) (j, y)) =
          Finset.univ.filter fun y ↦
            abAnnularCrossAdj abPortP (if j.val + 2 < k then abPortR else abPortP) y x by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, abCounterexampleFamily_adj,
          hne, false_and, false_or]
        exact ⟨fun h ↦ h.elim (fun ⟨hc, _⟩ ↦ by omega) And.right, fun h ↦ Or.inr ⟨hj, h⟩⟩,
        card_filter_abAnnularCrossAdj_right hV]
  have hslice_zero : ∀ j : Fin k, j ≠ i → j.val ≠ i.val + 1 → i.val ≠ j.val + 1 → slice j = 0 :=
    fun j h1 h2 h3 ↦ Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ hadj ↦ by
      rcases abCounterexampleFamily_adj.mp hadj with ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
      exacts [h1 heq.symm, h2 heq, h3 heq])
  by_cases hi0 : i.val = 0
  · let j₁ : Fin k := ⟨1, by omega⟩
    have hnoR : ¬ (1 ≤ i.val ∧ i.val + 1 < k ∧ x ∈ Set.range abPortR) := by omega
    rw [← Finset.sum_subset (Finset.subset_univ {i, j₁}) fun j _ hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact hslice_zero j hj.1 (fun h ↦ hj.2 (Fin.ext (by dsimp [j₁]; omega))) (by omega),
      Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; dsimp [j₁] at this; omega),
      hslice_same, hslice_next j₁ (by dsimp [j₁]; omega), ite_eq_right hnoR, add_zero]
  · by_cases hik : i.val + 1 < k
    · let j₀ : Fin k := ⟨i.val - 1, by omega⟩; let j₂ : Fin k := ⟨i.val + 1, hik⟩
      have h01 : i ≠ j₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₀] at this; omega
      have h02 : i ≠ j₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₂] at this; omega
      have h12 : j₀ ≠ j₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₀, j₂] at this; omega
      rw [← Finset.sum_subset (Finset.subset_univ {i, j₀, j₂}) fun j _ hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          exact hslice_zero j hj.1 (fun h ↦ hj.2.2 (Fin.ext (by dsimp [j₂]; omega)))
            (fun h ↦ hj.2.1 (Fin.ext (by dsimp [j₀]; omega))),
        Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12, hslice_same,
        hslice_prev j₀ (by dsimp [j₀]; omega), hslice_next j₂ rfl,
        ite_eq_left (by dsimp [j₀]; omega : j₀.val + 2 < k)]
      by_cases hxR : x ∈ Set.range abPortR
      · have hcond : 1 ≤ i.val ∧ i.val + 1 < k ∧ x ∈ Set.range abPortR := ⟨by omega, hik, hxR⟩
        rw [ite_eq_left hxR, ite_eq_left hcond]; omega
      · have hcond : ¬ (1 ≤ i.val ∧ i.val + 1 < k ∧ x ∈ Set.range abPortR) := fun h ↦ hxR h.2.2
        rw [ite_eq_right hxR, ite_eq_right hcond]; omega
    · let j₀ : Fin k := ⟨i.val - 1, by omega⟩
      have hnoR : ¬ (1 ≤ i.val ∧ i.val + 1 < k ∧ x ∈ Set.range abPortR) := fun h ↦ hik h.2.1
      rw [← Finset.sum_subset (Finset.subset_univ {i, j₀}) fun j _ hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          exact hslice_zero j hj.1 (by omega) (fun h ↦ hj.2 (Fin.ext (by dsimp [j₀]; omega))),
        Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; dsimp [j₀] at this; omega),
        hslice_same, hslice_prev j₀ (by dsimp [j₀]; omega),
        ite_eq_right (by dsimp [j₀]; omega : ¬ j₀.val + 2 < k), ite_eq_right hnoR, add_zero]

/-- For every `k ≥ 2`, `(abCounterexampleFamily k).minDegree = 5`. -/
theorem minDegree_abCounterexampleFamily {k : ℕ} (hk : 2 ≤ k) :
    (abCounterexampleFamily k).minDegree = 5 := by
  have hne : Nonempty (Fin k × Fin 31) := ⟨(⟨0, by omega⟩, 0)⟩
  refine le_antisymm ?_ ((abCounterexampleFamily k).le_minDegree_of_forall_le_degree 5 ?_)
  · have hle := (abCounterexampleFamily k).minDegree_le_degree (⟨0, by omega⟩, (5 : Fin 31))
    rw [degree_abCounterexampleFamily hk] at hle
    have hdeg5 : abSeedGraph.degree 5 = 5 := by rw [degree_abSeedGraph_eq_length]; rfl
    obtain ⟨hnP, _⟩ := notMem_ports_of_degree_abSeedGraph_eq_five 5 hdeg5
    have hfalse : ¬ (1 ≤ (⟨0, by omega⟩ : Fin k).val ∧ (⟨0, by omega⟩ : Fin k).val + 1 < k ∧
        (5 : Fin 31) ∈ Set.range abPortR) := by dsimp; omega
    rw [hdeg5, ite_eq_right hnP, ite_eq_right hfalse] at hle
    exact hle
  · rintro ⟨i, x⟩
    rw [degree_abCounterexampleFamily hk]
    by_cases hx4 : x = 4
    · subst hx4
      have hmemP : (4 : Fin 31) ∈ Set.range abPortP := ⟨1, rfl⟩
      have hdeg4 : abSeedGraph.degree 4 = 4 := (degree_abSeedGraph_eq_four_iff 4).mpr rfl
      rw [hdeg4, ite_eq_left hmemP]
      omega
    · have h5 := five_le_degree_abSeedGraph_of_ne_four x hx4
      omega

private def abEndDeg (x : Fin 31) : ℕ :=
  (abSeedNeighbors x).length + if x ∈ ({0, 4, 6} : Finset (Fin 31)) then 2 else 0

private def abMidDeg (x : Fin 31) : ℕ :=
  (abSeedNeighbors x).length +
    (if x ∈ ({0, 4, 6} : Finset (Fin 31)) then 2 else 0) +
    (if x ∈ ({2, 19, 24} : Finset (Fin 31)) then 2 else 0)

private lemma mem_range_abPortP_iff_finset (x : Fin 31) :
    x ∈ Set.range abPortP ↔ x ∈ ({0, 4, 6} : Finset (Fin 31)) := by
  simp only [Set.mem_range, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨j, hj⟩ ↦ by subst hj; fin_cases j <;> simp,
    fun h ↦ by rcases h with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩

private lemma mem_range_abPortR_iff_finset (x : Fin 31) :
    x ∈ Set.range abPortR ↔ x ∈ ({2, 19, 24} : Finset (Fin 31)) := by
  simp only [Set.mem_range, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨j, hj⟩ ↦ by subst hj; fin_cases j <;> simp,
    fun h ↦ by rcases h with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩

private lemma card_filter_degree_abCounterexampleFamily_eq {k : ℕ} (hk : 2 ≤ k) (d : ℕ) :
    (Finset.univ.filter fun p : Fin k × Fin 31 ↦ (abCounterexampleFamily k).degree p = d).card =
      2 * (Finset.univ.filter fun x : Fin 31 ↦ abEndDeg x = d).card +
        (k - 2) * (Finset.univ.filter fun x : Fin 31 ↦ abMidDeg x = d).card := by
  let cEnd := (Finset.univ.filter fun x : Fin 31 ↦ abEndDeg x = d).card
  let cMid := (Finset.univ.filter fun x : Fin 31 ↦ abMidDeg x = d).card
  have hdeg_split : ∀ (i : Fin k) (x : Fin 31),
      (abCounterexampleFamily k).degree (i, x) =
        if 1 ≤ i.val ∧ i.val + 1 < k then abMidDeg x else abEndDeg x := fun i x ↦ by
    rw [degree_abCounterexampleFamily hk, degree_abSeedGraph_eq_length]
    have hP : (if x ∈ Set.range abPortP then 2 else 0) =
        (if x ∈ ({0, 4, 6} : Finset (Fin 31)) then 2 else 0) :=
      if_congr (mem_range_abPortP_iff_finset x) rfl rfl
    by_cases hmid : 1 ≤ i.val ∧ i.val + 1 < k
    · have hR : (if 1 ≤ i.val ∧ i.val + 1 < k ∧ x ∈ Set.range abPortR then 2 else 0) =
          (if x ∈ ({2, 19, 24} : Finset (Fin 31)) then 2 else 0) :=
        if_congr ⟨fun h ↦ (mem_range_abPortR_iff_finset x).mp h.2.2,
          fun h ↦ ⟨hmid.1, hmid.2, (mem_range_abPortR_iff_finset x).mpr h⟩⟩ rfl rfl
      rw [ite_eq_left hmid, hP, hR]; rfl
    · have hnoR : ¬ (1 ≤ i.val ∧ i.val + 1 < k ∧ x ∈ Set.range abPortR) :=
        fun h ↦ hmid ⟨h.1, h.2.1⟩
      rw [ite_eq_right hmid, hP, ite_eq_right hnoR, add_zero]; rfl
  have hfiber : ∀ i : Fin k,
      (Finset.univ.filter fun x : Fin 31 ↦ (abCounterexampleFamily k).degree (i, x) = d).card =
        if 1 ≤ i.val ∧ i.val + 1 < k then cMid else cEnd :=
    fun i ↦ by simp_rw [hdeg_split i]; split_ifs <;> rfl
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [← Finset.card_filter, hfiber]
  let sMid := Finset.univ.filter fun i : Fin k ↦ 1 ≤ i.val ∧ i.val + 1 < k
  let sEnd := Finset.univ.filter fun i : Fin k ↦ ¬ (1 ≤ i.val ∧ i.val + 1 < k)
  have hpart : ∑ i : Fin k, (if 1 ≤ i.val ∧ i.val + 1 < k then cMid else cEnd) =
      sEnd.card * cEnd + sMid.card * cMid := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin k ↦ 1 ≤ i.val ∧ i.val + 1 < k),
      Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2,
      Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_filter.mp hi).2,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, add_comm]
  have hsEnd_card : sEnd.card = 2 := by
    have hsEnd_eq : sEnd = {⟨0, by omega⟩, ⟨k - 1, by omega⟩} := by
      ext i; simp only [sEnd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hsEnd_eq, Finset.card_pair (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
  have hsMid_card : sMid.card = k - 2 := by
    have htot := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun i : Fin k ↦ 1 ≤ i.val ∧ i.val + 1 < k) (f := fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at htot
    change sMid.card + sEnd.card = k at htot; rw [hsEnd_card] at htot; omega
  rw [hpart, hsEnd_card, hsMid_card]

private lemma card_filter_deg_eval {k d n : ℕ} (a b : ℕ) (hk : 2 ≤ k)
    (h1 : (Finset.univ.filter fun x : Fin 31 ↦ abEndDeg x = d).card = a)
    (h2 : (Finset.univ.filter fun x : Fin 31 ↦ abMidDeg x = d).card = b)
    (hn : 2 * a + (k - 2) * b = n) :
    (Finset.univ.filter fun p : Fin k × Fin 31 ↦
      (abCounterexampleFamily k).degree p = d).card = n := by
  rw [card_filter_degree_abCounterexampleFamily_eq hk d, h1, h2, hn]

/-- Exact count `17 * k` of degree-`5` vertices in `abCounterexampleFamily k` (`k ≥ 2`). -/
theorem card_filter_degree_abCounterexampleFamily_five {k : ℕ} (hk : 2 ≤ k) :
    (Finset.univ.filter fun p : Fin k × Fin 31 ↦
      (abCounterexampleFamily k).degree p = 5).card = 17 * k :=
  card_filter_deg_eval 17 17 hk (by decide) (by decide) (by omega)

/-- Exact count `5 * k + 4` of degree-`6` vertices in `abCounterexampleFamily k` (`k ≥ 2`). -/
theorem card_filter_degree_abCounterexampleFamily_six {k : ℕ} (hk : 2 ≤ k) :
    (Finset.univ.filter fun p : Fin k × Fin 31 ↦
      (abCounterexampleFamily k).degree p = 6).card = 5 * k + 4 :=
  card_filter_deg_eval 7 5 hk (by decide) (by decide) (by omega)

/-- Exact count `4 * k + 2` of degree-`7` vertices in `abCounterexampleFamily k` (`k ≥ 2`). -/
theorem card_filter_degree_abCounterexampleFamily_seven {k : ℕ} (hk : 2 ≤ k) :
    (Finset.univ.filter fun p : Fin k × Fin 31 ↦
      (abCounterexampleFamily k).degree p = 7).card = 4 * k + 2 :=
  card_filter_deg_eval 5 4 hk (by decide) (by decide) (by omega)

/-- Exact count `2 * k - 4` of degree-`8` vertices in `abCounterexampleFamily k` (`k ≥ 2`). -/
theorem card_filter_degree_abCounterexampleFamily_eight {k : ℕ} (hk : 2 ≤ k) :
    (Finset.univ.filter fun p : Fin k × Fin 31 ↦
      (abCounterexampleFamily k).degree p = 8).card = 2 * k - 4 :=
  card_filter_deg_eval 0 2 hk (by decide) (by decide) (by omega)

/-- Exact count `3 * k - 2` of degree-`9` vertices in `abCounterexampleFamily k` (`k ≥ 2`). -/
theorem card_filter_degree_abCounterexampleFamily_nine {k : ℕ} (hk : 2 ≤ k) :
    (Finset.univ.filter fun p : Fin k × Fin 31 ↦
      (abCounterexampleFamily k).degree p = 9).card = 3 * k - 2 :=
  card_filter_deg_eval 2 3 hk (by decide) (by decide) (by omega)

/-- For `k ≥ 2` and any `d ∉ {5, 6, 7, 8, 9}`, `abCounterexampleFamily k` has `0` vertices of
degree `d`. -/
theorem card_filter_degree_abCounterexampleFamily_of_notMem {k d : ℕ} (hk : 2 ≤ k)
    (hd : d ∉ ({5, 6, 7, 8, 9} : Finset ℕ)) :
    (Finset.univ.filter fun p : Fin k × Fin 31 ↦
      (abCounterexampleFamily k).degree p = d).card = 0 :=
  have hend_mem : ∀ x : Fin 31, abEndDeg x ∈ ({5, 6, 7, 8, 9} : Finset ℕ) := by decide
  have hmid_mem : ∀ x : Fin 31, abMidDeg x ∈ ({5, 6, 7, 8, 9} : Finset ℕ) := by decide
  card_filter_deg_eval 0 0 hk
    (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ hx ↦ hd (hx ▸ hend_mem x)))
    (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ hx ↦ hd (hx ▸ hmid_mem x)))
    rfl

/-- For every `k ≥ 2`, `(abCounterexampleFamily k).maxDegree = 9`. -/
theorem maxDegree_abCounterexampleFamily {k : ℕ} (hk : 2 ≤ k) :
    (abCounterexampleFamily k).maxDegree = 9 := by
  refine le_antisymm ((abCounterexampleFamily k).maxDegree_le_of_forall_degree_le 9 ?_) ?_
  · rintro ⟨i, x⟩
    by_contra hgt
    have hd_not : (abCounterexampleFamily k).degree (i, x) ∉ ({5, 6, 7, 8, 9} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have h0 := card_filter_degree_abCounterexampleFamily_of_notMem hk hd_not
    have hpos : 0 < (Finset.univ.filter fun p : Fin k × Fin 31 ↦
        (abCounterexampleFamily k).degree p = (abCounterexampleFamily k).degree (i, x)).card :=
      Finset.card_pos.mpr ⟨(i, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega
  · have hle := (abCounterexampleFamily k).degree_le_maxDegree (⟨0, by omega⟩, (0 : Fin 31))
    rw [degree_abCounterexampleFamily hk] at hle
    have hmemP : (0 : Fin 31) ∈ Set.range abPortP := ⟨0, rfl⟩
    have hdeg0 : abSeedGraph.degree 0 = 7 := degree_abPortP_zero
    rw [hdeg0, ite_eq_left hmemP] at hle
    omega

/-- Handshake sum check for `k ≥ 2`:
`∑ p : Fin k × Fin 31, (abCounterexampleFamily k).degree p = 186 * k - 12`. -/
theorem sum_degree_abCounterexampleFamily {k : ℕ} (hk : 2 ≤ k) :
    ∑ p : Fin k × Fin 31, (abCounterexampleFamily k).degree p = 186 * k - 12 := by
  rw [(abCounterexampleFamily k).sum_degrees_eq_twice_card_edges,
    card_edgeFinset_abCounterexampleFamily hk]
  omega

/-! ### 5. Remark 6.6: $3$-Connectivity & Separating Triangle -/

/-- For every `k ≥ 2`, `abCounterexampleFamily k` is `3`-vertex-connected. -/
theorem isVertexConnected_three_abCounterexampleFamily {k : ℕ} (hk : 2 ≤ k) :
    (abCounterexampleFamily k).IsVertexConnected 3 :=
  (isMaximalPlanarGraph_abCounterexampleFamily hk).isVertexConnected_three
    (by rw [card_vert_abCounterexampleFamily]; omega)

/-- The first port triangle $P_1 = \{(0, 0), (0, 4), (0, 6)\}$ in `abCounterexampleFamily k`
(`k ≥ 2`), which separates copy `0` from all subsequent seed copies. -/
@[expose]
def abFirstPortTriangle {k : ℕ} (hk : 2 ≤ k) : Set (Fin k × Fin 31) :=
  Set.range fun j : Fin 3 ↦ ((⟨0, by omega⟩ : Fin k), abPortP j)

/-- `abFirstPortTriangle hk` has `3` vertices. -/
theorem ncard_abFirstPortTriangle {k : ℕ} (hk : 2 ≤ k) :
    (abFirstPortTriangle hk).ncard = 3 := by
  have hinj : Function.Injective (fun j : Fin 3 ↦ ((⟨0, by omega⟩ : Fin k), abPortP j)) :=
    fun _ _ h ↦ injective_abPortP (Prod.mk.inj h).2
  rw [abFirstPortTriangle, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- Deleting the `3` vertices of `abFirstPortTriangle hk` disconnects `abCounterexampleFamily k`
(`(0, 1)` cannot reach `(1, 1)`). -/
theorem not_preconnected_compl_abFirstPortTriangle {k : ℕ} (hk : 2 ≤ k) :
    ¬ ((abCounterexampleFamily k).induce (abFirstPortTriangle hk)ᶜ).Preconnected := by
  let S : Set (Fin k × Fin 31) := (abFirstPortTriangle hk)ᶜ
  have hx0 : ((⟨0, by omega⟩ : Fin k), (1 : Fin 31)) ∈ S := by
    rintro ⟨j, hj⟩
    have h1 : abPortP j = 1 := (Prod.mk.inj hj).2
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
    rcases hj_cases with rfl | rfl | rfl <;> exact absurd h1 (by decide)
  have hx1 : ((⟨1, by omega⟩ : Fin k), (1 : Fin 31)) ∈ S := by
    rintro ⟨j, hj⟩
    have h01 : (0 : ℕ) = 1 := congrArg Fin.val (Prod.mk.inj hj).1
    omega
  let G' := (abCounterexampleFamily k).induce S
  have htrap : ∀ {a b : S}, G'.Walk a b → a.1.1.val = 0 → b.1.1.val = 0 := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons u v z huv _ ih =>
      intro hu0
      refine ih ?_
      change (abCounterexampleFamily k).Adj u.1 v.1 at huv
      rw [abCounterexampleFamily_adj] at huv
      rcases huv with ⟨heq, _⟩ | ⟨_, hc⟩ | ⟨hrev, _⟩
      · rw [← heq]; exact hu0
      · exfalso
        obtain ⟨j, hj⟩ := (mem_range_of_abAnnularCrossAdj hc).1
        refine u.2 ⟨j, Prod.ext (Fin.ext ?_) hj⟩
        dsimp only; exact hu0.symm
      · omega
  intro hconn
  obtain ⟨w⟩ := hconn ⟨_, hx0⟩ ⟨_, hx1⟩
  have h10 : (1 : ℕ) = 0 := htrap w rfl
  omega

/-- For every `k ≥ 2`, `abCounterexampleFamily k` is not `4`-vertex-connected. -/
theorem not_isVertexConnected_four_abCounterexampleFamily {k : ℕ} (hk : 2 ≤ k) :
    ¬ (abCounterexampleFamily k).IsVertexConnected 4 := by
  intro h4
  have hencard : (abFirstPortTriangle hk).encard < 4 := by
    rw [← (Set.toFinite (abFirstPortTriangle hk)).cast_ncard_eq, ncard_abFirstPortTriangle hk]
    norm_num
  exact not_preconnected_compl_abFirstPortTriangle hk ((isVertexConnected_iff.mp h4).2 hencard)

/-- For every `k ≥ 2`, the exact vertex connectivity of `abCounterexampleFamily k` is `3`. -/
theorem vertexConnectivity_abCounterexampleFamily {k : ℕ} (hk : 2 ≤ k) :
    (abCounterexampleFamily k).vertexConnectivity = 3 := by
  have hne : Nonempty (Fin k × Fin 31) := ⟨(⟨0, by omega⟩, 0)⟩
  have hle3 : (3 : ℕ∞) ≤ (abCounterexampleFamily k).vertexConnectivity :=
    ((abCounterexampleFamily k).isVertexConnected_iff_le_vertexConnectivity 3).mp
      (isVertexConnected_three_abCounterexampleFamily hk)
  have hnot4 : ¬ ((4 : ℕ∞) ≤ (abCounterexampleFamily k).vertexConnectivity) :=
    mt ((abCounterexampleFamily k).isVertexConnected_iff_le_vertexConnectivity 4).mpr
      (not_isVertexConnected_four_abCounterexampleFamily hk)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (abCounterexampleFamily k).vertexConnectivity_ne_top
  rw [← hn] at hle3 hnot4 ⊢
  have hn3 : 3 ≤ n := Nat.cast_le.mp hle3
  have hn4 : ¬ 4 ≤ n := fun h ↦ hnot4 (Nat.cast_le.mpr h)
  have heq : n = 3 := by omega
  subst heq; rfl

/-! ### 6. Theorem 1.1, Disproof Corollary & Section 7 Optimal Constant -/

/-- Constructive main theorem on `abCounterexampleFamily k` for `k ≥ 2`: topological planarity,
maximal planarity, `31 * k` vertices, exact induced-forest number `15 * k`, exact induced-forest
ratio `15 / 31`, and minimum degree `5`. -/
theorem abCounterexampleFamily_main {k : ℕ} (hk : 2 ≤ k) :
    (abCounterexampleFamily k).IsTopologicallyPlanar ∧
      (abCounterexampleFamily k).IsMaximalPlanarGraph ∧
      Fintype.card (Fin k × Fin 31) = 31 * k ∧
      (abCounterexampleFamily k).inducedForestNum = 15 * k ∧
      ((abCounterexampleFamily k).inducedForestNum : ℝ) /
          (Fintype.card (Fin k × Fin 31) : ℝ) = 15 / 31 ∧
      (abCounterexampleFamily k).minDegree = 5 := by
  refine ⟨isTopologicallyPlanar_abCounterexampleFamily hk,
    isMaximalPlanarGraph_abCounterexampleFamily hk,
    card_vert_abCounterexampleFamily k,
    inducedForestNum_abCounterexampleFamily hk, ?_,
    minDegree_abCounterexampleFamily hk⟩
  rw [inducedForestNum_abCounterexampleFamily hk, card_vert_abCounterexampleFamily]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  exact mul_div_mul_right 15 31 hk_ne

/-- Existential statement of the `15/31` planar counterexample family: for every `k ≥ 2`, there
exists a finite simple topologically planar graph `M` on `31 * k` vertices with
`M.inducedForestNum = 15 * k`, induced-forest ratio `15 / 31`, and minimum degree `5`. -/
theorem exists_planar_counterexample_family {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (M : SimpleGraph V) (_ : DecidableRel M.Adj),
      M.IsTopologicallyPlanar ∧
      Fintype.card V = 31 * k ∧
      M.inducedForestNum = 15 * k ∧
      (M.inducedForestNum : ℝ) / (Fintype.card V : ℝ) = 15 / 31 ∧
      M.minDegree = 5 := by
  obtain ⟨hplan, _, hcard, hfor, hrat, hmindeg⟩ := abCounterexampleFamily_main hk
  exact ⟨Fin k × Fin 31, inferInstance, abCounterexampleFamily k, inferInstance,
    hplan, hcard, hfor, hrat, hmindeg⟩

/-- Disproof of the Albertson--Berman conjecture (`SimpleGraph.AlbertsonBermanConjecture`). -/
theorem not_albertsonBermanConjecture : ¬ SimpleGraph.AlbertsonBermanConjecture := by
  intro hAB
  rw [albertsonBermanConjecture_iff] at hAB
  have hk : (2 : ℕ) ≤ 2 := le_rfl
  have h := hAB (Fin 2 × Fin 31) (abCounterexampleFamily 2)
    (isTopologicallyPlanar_abCounterexampleFamily hk)
  rw [card_vert_abCounterexampleFamily, inducedForestNum_abCounterexampleFamily hk] at h
  norm_num at h

/-- Disproof of the Albertson--Berman inequality even when restricted to simple topologically
planar graphs of minimum degree `5`. -/
theorem not_albertsonBerman_minDegree_five :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTopologicallyPlanar → G.minDegree = 5 →
        (Fintype.card V : ℝ) / 2 ≤ (G.inducedForestNum : ℝ) := by
  intro hAB5
  have hk : (2 : ℕ) ≤ 2 := le_rfl
  have h := hAB5 (Fin 2 × Fin 31) (abCounterexampleFamily 2)
    (isTopologicallyPlanar_abCounterexampleFamily hk)
    (minDegree_abCounterexampleFamily hk)
  rw [card_vert_abCounterexampleFamily, inducedForestNum_abCounterexampleFamily hk] at h
  norm_num at h

/-- Upper bound `planarInducedForestConstant ≤ 15 / 31` on the optimal planar induced-forest
constant, witnessed by `abCounterexampleFamily 2`. -/
theorem planarInducedForestConstant_le_fifteen_div_thirtyOne :
    SimpleGraph.planarInducedForestConstant ≤ 15 / 31 := by
  have hk : (2 : ℕ) ≤ 2 := le_rfl
  have hne : Nonempty (Fin 2 × Fin 31) := ⟨(0, 0)⟩
  have hle := planarInducedForestConstant_le_of_isTopologicallyPlanar
    (isTopologicallyPlanar_abCounterexampleFamily hk)
  rw [inducedForestNum_abCounterexampleFamily hk, natCard_vert_abCounterexampleFamily] at hle
  exact hle.trans (by norm_num)

end Papers.arxiv_2608_17350
