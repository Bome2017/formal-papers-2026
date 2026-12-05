module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roozbeh Pournader, "Completing the Boundary
   Case of the Mahmoodian-Mirzakhani Conjecture and 117 New Computational 5-Cycle Decompositions
   of Complete Tripartite Graphs", arXiv:2608.17227 (arXiv:2608.17227v1),
   https://arxiv.org/abs/2608.17227v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17227.Defs
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Mahmoodian–Mirzakhani Scaling Theorem for 5-Cycle Decompositions

This module proves the general $h$-fold blow-up theorem for $5$-cycle decompositions of simple
graphs and specializes it to complete tripartite graphs $K_{r, s, t}$.

## Main declarations

* `Papers.arxiv_2608_17227.blowupGraph`: the $h$-fold vertex blow-up of a simple graph `G` on
  `V × Fin h`.
* `Papers.arxiv_2608_17227.blowupGraph_def`, `Papers.arxiv_2608_17227.blowupGraph_adj`:
  definitional and adjacency API for `blowupGraph`.
* `Papers.arxiv_2608_17227.blowupGraph_hasFiveCycleDecomposition`: if `G` admits a $5$-cycle
  decomposition, then so does `blowupGraph G h` for every `h : ℕ`.
* `Papers.arxiv_2608_17227.completeTripartiteGraphBlowupIso`: graph isomorphism between
  `blowupGraph (completeTripartiteGraph r s t) h` and
  `completeTripartiteGraph (h * r) (h * s) (h * t)`.
* `Papers.arxiv_2608_17227.completeTripartiteGraph_scaling`,
  `Papers.arxiv_2608_17227.completeTripartiteGraph_scaling_right`: scaling of $5$-cycle
  decompositions of complete tripartite graphs by any natural number multiplier `h`.
* `Papers.arxiv_2608_17227.hasFiveCycleDecomposition_completeTripartite_2_2_4`,
  `Papers.arxiv_2608_17227.hasFiveCycleDecomposition_completeTripartite_two_mul_four`: concrete
  $K_{2, 2, 4}$ witness and the resulting scaled family $K_{2 n, 2 n, 4 n}$.
* `Papers.arxiv_2608_17227.hasFiveCycleDecomposition_completeTripartite_1_3_3`,
  `Papers.arxiv_2608_17227.hasFiveCycleDecomposition_completeTripartite_2_6_6`,
  `Papers.arxiv_2608_17227.hasFiveCycleDecomposition_completeTripartite_mul_three`: concrete
  $K_{1, 3, 3}$ witness and the resulting scaled family $K_{h, 3 h, 3 h}$.

## Source correspondence

Anchored to `tripartite_5_cycle.tex` (`arXiv:2608.17227v1`):

* Mahmoodian–Mirzakhani (1995), Theorem 4.1, cited in
  `tripartite_5_cycle.tex` lines 421–435:
  `Papers.arxiv_2608_17227.blowupGraph_hasFiveCycleDecomposition`,
  `Papers.arxiv_2608_17227.completeTripartiteGraph_scaling`,
  `Papers.arxiv_2608_17227.completeTripartiteGraph_scaling_right`.
* Mahmoodian–Mirzakhani (1995), Corollary 4.3, cited in
  `tripartite_5_cycle.tex` lines 84–85:
  `Papers.arxiv_2608_17227.hasFiveCycleDecomposition_completeTripartite_2_2_4`,
  `Papers.arxiv_2608_17227.hasFiveCycleDecomposition_completeTripartite_two_mul_four`.
* Mahmoodian–Mirzakhani (1995), Corollary 4.4, cited in
  `tripartite_5_cycle.tex` lines 85–87 and 240–244:
  `Papers.arxiv_2608_17227.hasFiveCycleDecomposition_completeTripartite_mul_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17227

open SimpleGraph Finset

section BlowupDef

/-- The `h`-fold vertex blow-up of a simple graph `G` on `V × Fin h`, where `(u₁, a)` and
`(u₂, b)` are adjacent whenever `u₁` and `u₂` are adjacent in `G`. -/
def blowupGraph {V : Type*} (G : SimpleGraph V) (h : ℕ) : SimpleGraph (V × Fin h) :=
  G.comap Prod.fst

/-- Definitional expansion of `blowupGraph`. -/
theorem blowupGraph_def {V : Type*} (G : SimpleGraph V) (h : ℕ) :
    blowupGraph G h = G.comap Prod.fst := by
  rfl

/-- Adjacency characterization for `blowupGraph`. -/
@[simp, grind =]
theorem blowupGraph_adj {V : Type*} (G : SimpleGraph V) (h : ℕ) (u v : V × Fin h) :
    (blowupGraph G h).Adj u v ↔ G.Adj u.1 v.1 := by
  rfl

end BlowupDef

section BlowupDecomp

open scoped Fin.CommRing

private def blowupPhi (n : ℕ) :
    Fin 5 → (Fin (n + 1) × Fin (n + 1) ≃ Fin (n + 1) × Fin (n + 1))
  | 0 => Equiv.refl _
  | 1 =>
    { toFun := fun p ↦ (p.2, p.1 + p.2)
      invFun := fun q ↦ (q.2 - q.1, q.1)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ring) rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by ring) }
  | 2 =>
    { toFun := fun p ↦ (p.1 + p.2, p.1 + 2 * p.2)
      invFun := fun q ↦ (2 * q.1 - q.2, q.2 - q.1)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ring) (by ring)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ring) (by ring) }
  | 3 =>
    { toFun := fun p ↦ (p.1 + 2 * p.2, p.1 + p.2)
      invFun := fun q ↦ (2 * q.2 - q.1, q.1 - q.2)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ring) (by ring)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ring) (by ring) }
  | 4 =>
    { toFun := fun p ↦ (p.1 + p.2, p.1)
      invFun := fun q ↦ (q.2, q.1 - q.2)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by ring)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ring) rfl }

private def liftFiveWalk {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {v₀ v₁ v₂ v₃ v₄ : V} (h₀₁ : G.Adj v₀ v₁) (h₁₂ : G.Adj v₁ v₂)
    (h₂₃ : G.Adj v₂ v₃) (h₃₄ : G.Adj v₃ v₄) (h₄₀ : G.Adj v₄ v₀)
    (a b : Fin (n + 1)) :
    (blowupGraph G (n + 1)).Walk (v₀, a) (v₀, a) :=
  Walk.cons (u := (v₀, a)) (v := (v₁, b)) h₀₁
    (Walk.cons (v := (v₂, a + b)) h₁₂
      (Walk.cons (v := (v₃, a + 2 * b)) h₂₃
        (Walk.cons (v := (v₄, a + b)) h₃₄
          (Walk.cons (v := (v₀, a)) h₄₀ Walk.nil))))

private def liftFiveWalkOfWalk {V : Type*} {G : SimpleGraph V} {n : ℕ} {u₀ : V}
    (c : G.Walk u₀ u₀) (a b : Fin (n + 1)) :
    (blowupGraph G (n + 1)).Walk (u₀, a) (u₀, a) :=
  match c with
  | .cons h₀₁ (.cons h₁₂ (.cons h₂₃ (.cons h₃₄ (.cons h₄₀ .nil)))) =>
    liftFiveWalk h₀₁ h₁₂ h₂₃ h₃₄ h₄₀ a b
  | _ => .nil

private lemma sym2_prod_eq_left {V W : Type*} {u₁ u₂ : V} {x₁ x₂ y₁ y₂ : W} (hne : u₁ ≠ u₂)
    (h : s((u₁, x₁), (u₂, y₁)) = s((u₁, x₂), (u₂, y₂))) : x₁ = x₂ ∧ y₁ = y₂ := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact ⟨congrArg Prod.snd h1, congrArg Prod.snd h2⟩
  · exact absurd (congrArg Prod.fst h1) hne

private lemma fin_five_add_one_ne (m : Fin 5) : m ≠ m + 1 := by
  fin_cases m <;> decide

private lemma fin_five_adj_edge_eq {m₁ m₂ : Fin 5}
    (h : s(m₁, m₁ + 1) = s(m₂, m₂ + 1)) : m₁ = m₂ := by
  fin_cases m₁ <;> fin_cases m₂ <;> simp_all

private lemma liftFiveWalk_isCycle {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {v₀ v₁ v₂ v₃ v₄ : V} (h₀₁ : G.Adj v₀ v₁) (h₁₂ : G.Adj v₁ v₂)
    (h₂₃ : G.Adj v₂ v₃) (h₃₄ : G.Adj v₃ v₄) (h₄₀ : G.Adj v₄ v₀)
    (hc : (Walk.cons h₀₁ (Walk.cons h₁₂ (Walk.cons h₂₃
      (Walk.cons h₃₄ (Walk.cons h₄₀ Walk.nil))))).IsCycle)
    (a b : Fin (n + 1)) :
    (liftFiveWalk h₀₁ h₁₂ h₂₃ h₃₄ h₄₀ a b).IsCycle ∧
      (liftFiveWalk h₀₁ h₁₂ h₂₃ h₃₄ h₄₀ a b).length = 5 := by
  let w := liftFiveWalk h₀₁ h₁₂ h₂₃ h₃₄ h₄₀ a b
  let c : G.Walk v₀ v₀ := Walk.cons h₀₁ (Walk.cons h₁₂ (Walk.cons h₂₃
    (Walk.cons h₃₄ (Walk.cons h₄₀ Walk.nil))))
  let fstHom : blowupGraph G (n + 1) →g G := ⟨Prod.fst, fun hadj ↦ hadj⟩
  have hmap : w.map fstHom = c := rfl
  have hedges : w.edges.Nodup := by
    have hce : c.edges.Nodup := hc.isTrail.edges_nodup
    rw [← hmap, Walk.edges_map] at hce
    exact List.Nodup.of_map _ hce
  have hsupp : w.support.tail.Nodup := by
    have hcs : c.support.tail.Nodup := hc.support_nodup
    have hst : w.support.tail.map Prod.fst = c.support.tail := by
      rw [← hmap]
      rfl
    rw [← hst] at hcs
    exact List.Nodup.of_map _ hcs
  refine ⟨⟨⟨⟨hedges⟩, ?_⟩, hsupp⟩, rfl⟩
  intro hnil
  cases hnil

private lemma liftFiveWalkOfWalk_isCycle_and_props {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {u₀ : V} (c : G.Walk u₀ u₀) (hc : c.IsCycle) (hlen : c.length = 5) :
    (∀ a b : Fin (n + 1),
      (liftFiveWalkOfWalk c a b).IsCycle ∧ (liftFiveWalkOfWalk c a b).length = 5) ∧
    (∀ a₁ b₁ a₂ b₂ : Fin (n + 1), (a₁, b₁) ≠ (a₂, b₂) →
      Disjoint (liftFiveWalkOfWalk c a₁ b₁).edgeSet (liftFiveWalkOfWalk c a₂ b₂).edgeSet) ∧
    (∀ a b : Fin (n + 1), ∀ e ∈ (liftFiveWalkOfWalk c a b).edgeSet,
      e.map Prod.fst ∈ c.edgeSet) ∧
    (∀ e : Sym2 (V × Fin (n + 1)), e.map Prod.fst ∈ c.edgeSet →
      ∃ a b : Fin (n + 1), e ∈ (liftFiveWalkOfWalk c a b).edgeSet) := by
  match c with
  | .nil => simp at hlen
  | .cons h₀₁ .nil => simp at hlen
  | .cons h₀₁ (.cons h₁₂ .nil) => simp at hlen
  | .cons h₀₁ (.cons h₁₂ (.cons h₂₃ .nil)) => simp at hlen
  | .cons h₀₁ (.cons h₁₂ (.cons h₂₃ (.cons h₃₄ .nil))) => simp at hlen
  | .cons h₀₁ (.cons h₁₂ (.cons h₂₃ (.cons h₃₄ (.cons h₄₀ .nil)))) =>
    rename_i v₁ v₂ v₃ v₄
    let c₀ : G.Walk u₀ u₀ := Walk.cons h₀₁ (Walk.cons h₁₂ (Walk.cons h₂₃
      (Walk.cons h₃₄ (Walk.cons h₄₀ Walk.nil))))
    let verts : Fin 5 → V := ![u₀, v₁, v₂, v₃, v₄]
    have hverts_inj : Function.Injective verts := by
      have hnodup : [v₁, v₂, v₃, v₄, u₀].Nodup := hc.support_nodup
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [verts]
    let edgeAt (m : Fin 5) (ab : Fin (n + 1) × Fin (n + 1)) : Sym2 (V × Fin (n + 1)) :=
      s((verts m, (blowupPhi n m ab).1), (verts (m + 1), (blowupPhi n m ab).2))
    have hedge_iff (a b : Fin (n + 1)) (e : Sym2 (V × Fin (n + 1))) :
        e ∈ (liftFiveWalk h₀₁ h₁₂ h₂₃ h₃₄ h₄₀ a b).edgeSet ↔
          ∃ m : Fin 5, e = edgeAt m (a, b) := by
      rw [Walk.mem_edgeSet]
      change e ∈ [s((u₀, a), (v₁, b)), s((v₁, b), (v₂, a + b)),
        s((v₂, a + b), (v₃, a + 2 * b)), s((v₃, a + 2 * b), (v₄, a + b)),
        s((v₄, a + b), (u₀, a))] ↔ _
      constructor
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
      · rintro ⟨m, rfl⟩
        fin_cases m <;> simp [edgeAt, verts, blowupPhi]
    have hc_edge_iff (e : Sym2 V) :
        e ∈ c₀.edgeSet ↔ ∃ m : Fin 5, e = s(verts m, verts (m + 1)) := by
      rw [Walk.mem_edgeSet]
      change e ∈ [s(u₀, v₁), s(v₁, v₂), s(v₂, v₃), s(v₃, v₄), s(v₄, u₀)] ↔ _
      constructor
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
      · rintro ⟨m, rfl⟩
        fin_cases m <;> simp [verts]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b
      exact liftFiveWalk_isCycle h₀₁ h₁₂ h₂₃ h₃₄ h₄₀ hc a b
    · intro a₁ b₁ a₂ b₂ hne
      rw [Set.disjoint_left]
      intro e he₁ he₂
      obtain ⟨m₁, rfl⟩ := (hedge_iff a₁ b₁ e).mp he₁
      obtain ⟨m₂, heq⟩ := (hedge_iff a₂ b₂ _).mp he₂
      have hfst : s(verts m₁, verts (m₁ + 1)) = s(verts m₂, verts (m₂ + 1)) := by
        have := congrArg (Sym2.map Prod.fst) heq
        simpa [edgeAt] using this
      have hm_base : s(m₁, m₁ + 1) = s(m₂, m₂ + 1) := by
        rw [Sym2.eq_iff] at hfst ⊢
        rcases hfst with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hverts_inj h1, hverts_inj h2⟩
        · exact Or.inr ⟨hverts_inj h1, hverts_inj h2⟩
      obtain rfl : m₁ = m₂ := fin_five_adj_edge_eq hm_base
      have hv_ne : verts m₁ ≠ verts (m₁ + 1) := hverts_inj.ne (fin_five_add_one_ne m₁)
      have hphi := sym2_prod_eq_left hv_ne heq
      have hphi_eq : blowupPhi n m₁ (a₁, b₁) = blowupPhi n m₁ (a₂, b₂) :=
        Prod.ext hphi.1 hphi.2
      exact hne ((blowupPhi n m₁).injective hphi_eq)
    · intro a b e he
      obtain ⟨m, rfl⟩ := (hedge_iff a b e).mp he
      exact (hc_edge_iff _).mpr ⟨m, by simp [edgeAt]⟩
    · intro e he
      rcases e with ⟨⟨u₁, x₁⟩, ⟨u₂, x₂⟩⟩
      simp only [Sym2.map_mk] at he
      obtain ⟨m, hm⟩ := (hc_edge_iff s(u₁, u₂)).mp he
      rw [Sym2.eq_iff] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · let ab := (blowupPhi n m).symm (x₁, x₂)
        refine ⟨ab.1, ab.2, (hedge_iff ab.1 ab.2 _).mpr ⟨m, ?_⟩⟩
        have hinv : blowupPhi n m ab = (x₁, x₂) := (blowupPhi n m).apply_symm_apply (x₁, x₂)
        simp [edgeAt, hinv]
      · let ab := (blowupPhi n m).symm (x₂, x₁)
        refine ⟨ab.1, ab.2, (hedge_iff ab.1 ab.2 _).mpr ⟨m, ?_⟩⟩
        have hinv : blowupPhi n m ab = (x₂, x₁) := (blowupPhi n m).apply_symm_apply (x₂, x₁)
        dsimp only [edgeAt]
        rw [hinv, Sym2.eq_swap]
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _))))) => simp at hlen

private lemma edgeSet_liftFiveWalkOfWalk_eq {V : Type*} {G : SimpleGraph V} {n k : ℕ}
    {u : Fin k → V} {c : ∀ i, G.Walk (u i) (u i)} {i₁ i₂ : Fin k} (hi : i₁ = i₂)
    {a₁ b₁ a₂ b₂ : Fin (n + 1)} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (liftFiveWalkOfWalk (c i₁) a₁ b₁).edgeSet = (liftFiveWalkOfWalk (c i₂) a₂ b₂).edgeSet := by
  subst hi ha hb
  rfl

/-- If `G` admits a $5$-cycle decomposition, then so does its $h$-fold blow-up
`blowupGraph G h` for every `h : ℕ`. -/
theorem blowupGraph_hasFiveCycleDecomposition {V : Type*} {G : SimpleGraph V}
    (hG : HasFiveCycleDecomposition G) (h : ℕ) :
    HasFiveCycleDecomposition (blowupGraph G h) := by
  rcases h with _ | n
  · have : Subsingleton (V × Fin 0) := ⟨fun x _ ↦ x.2.elim0⟩
    exact HasFiveCycleDecomposition.of_subsingleton (blowupGraph G 0)
  · obtain ⟨k, u, c, hcyc, hdisj, hunion⟩ := (hasFiveCycleDecomposition_iff G).mp hG
    let idxEquiv : Fin (k * ((n + 1) * (n + 1))) ≃ Fin k × (Fin (n + 1) × Fin (n + 1)) :=
      finProdFinEquiv.symm.trans (Equiv.prodCongrRight fun _ ↦ finProdFinEquiv.symm)
    let u' : Fin (k * ((n + 1) * (n + 1))) → V × Fin (n + 1) :=
      fun idx ↦ (u (idxEquiv idx).1, (idxEquiv idx).2.1)
    let c' : ∀ idx, (blowupGraph G (n + 1)).Walk (u' idx) (u' idx) :=
      fun idx ↦ liftFiveWalkOfWalk (c (idxEquiv idx).1)
        (idxEquiv idx).2.1 (idxEquiv idx).2.2
    have hprops : ∀ i : Fin k,
        (∀ a b : Fin (n + 1),
          (liftFiveWalkOfWalk (c i) a b).IsCycle ∧
            (liftFiveWalkOfWalk (c i) a b).length = 5) ∧
        (∀ a₁ b₁ a₂ b₂ : Fin (n + 1), (a₁, b₁) ≠ (a₂, b₂) →
          Disjoint (liftFiveWalkOfWalk (c i) a₁ b₁).edgeSet
            (liftFiveWalkOfWalk (c i) a₂ b₂).edgeSet) ∧
        (∀ a b : Fin (n + 1), ∀ e ∈ (liftFiveWalkOfWalk (c i) a b).edgeSet,
          e.map Prod.fst ∈ (c i).edgeSet) ∧
        (∀ e : Sym2 (V × Fin (n + 1)), e.map Prod.fst ∈ (c i).edgeSet →
          ∃ a b : Fin (n + 1), e ∈ (liftFiveWalkOfWalk (c i) a b).edgeSet) :=
      fun i ↦ liftFiveWalkOfWalk_isCycle_and_props (c i) (hcyc i).1 (hcyc i).2
    refine (hasFiveCycleDecomposition_iff (blowupGraph G (n + 1))).mpr
      ⟨k * ((n + 1) * (n + 1)), u', c', ?_, ?_, ?_⟩
    · intro idx
      exact (hprops (idxEquiv idx).1).1 (idxEquiv idx).2.1 (idxEquiv idx).2.2
    · intro idx₁ idx₂ hne
      rcases eq_or_ne (idxEquiv idx₁).1 (idxEquiv idx₂).1 with hi | hi
      · have hab_ne : (idxEquiv idx₁).2 ≠ (idxEquiv idx₂).2 := by
          intro heq
          apply hne
          apply idxEquiv.injective
          exact Prod.ext hi heq
        have hdisj_i := (hprops (idxEquiv idx₁).1).2.1
          (idxEquiv idx₁).2.1 (idxEquiv idx₁).2.2
          (idxEquiv idx₂).2.1 (idxEquiv idx₂).2.2 hab_ne
        have heq₂ : (c' idx₂).edgeSet =
            (liftFiveWalkOfWalk (c (idxEquiv idx₁).1)
              (idxEquiv idx₂).2.1 (idxEquiv idx₂).2.2).edgeSet :=
          edgeSet_liftFiveWalkOfWalk_eq hi.symm rfl rfl
        rw [heq₂]
        exact hdisj_i
      · rw [Set.disjoint_left]
        intro e he₁ he₂
        have hf₁ := (hprops (idxEquiv idx₁).1).2.2.1 _ _ e he₁
        have hf₂ := (hprops (idxEquiv idx₂).1).2.2.1 _ _ e he₂
        exact Set.disjoint_left.mp (hdisj hi) hf₁ hf₂
    · ext e
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨idx, he⟩
        exact (c' idx).edgeSet_subset_edgeSet he
      · intro he
        rcases e with ⟨p, q⟩
        have hadj : G.Adj p.1 q.1 := (blowupGraph_adj G (n + 1) p q).mp he
        have heG : s(p.1, q.1) ∈ G.edgeSet := hadj
        rw [← hunion, Set.mem_iUnion] at heG
        obtain ⟨i, hi⟩ := heG
        have hmap_mem : s(p, q).map Prod.fst ∈ (c i).edgeSet := by
          simpa using hi
        obtain ⟨a, b, hab⟩ := (hprops i).2.2.2 s(p, q) hmap_mem
        let idx := idxEquiv.symm (i, (a, b))
        have hidx : idxEquiv idx = (i, (a, b)) := idxEquiv.apply_symm_apply _
        have heq : (c' idx).edgeSet = (liftFiveWalkOfWalk (c i) a b).edgeSet :=
          edgeSet_liftFiveWalkOfWalk_eq (congrArg Prod.fst hidx)
            (congrArg (fun x ↦ x.2.1) hidx) (congrArg (fun x ↦ x.2.2) hidx)
        refine ⟨idx, ?_⟩
        rw [heq]
        exact hab

end BlowupDecomp

section TripartiteScaling

/-- Graph isomorphism identifying the `h`-fold blow-up of `completeTripartiteGraph r s t`
with `completeTripartiteGraph (h * r) (h * s) (h * t)`. -/
def completeTripartiteGraphBlowupIso (r s t h : ℕ) :
    blowupGraph (completeTripartiteGraph r s t) h ≃g
      completeTripartiteGraph (h * r) (h * s) (h * t) where
  toFun
    | (⟨0, x⟩, k) => ⟨0, finProdFinEquiv (k, x)⟩
    | (⟨1, y⟩, k) => ⟨1, finProdFinEquiv (k, y)⟩
    | (⟨2, z⟩, k) => ⟨2, finProdFinEquiv (k, z)⟩
  invFun
    | ⟨0, x⟩ => (⟨0, (finProdFinEquiv.symm x).2⟩, (finProdFinEquiv.symm x).1)
    | ⟨1, y⟩ => (⟨1, (finProdFinEquiv.symm y).2⟩, (finProdFinEquiv.symm y).1)
    | ⟨2, z⟩ => (⟨2, (finProdFinEquiv.symm z).2⟩, (finProdFinEquiv.symm z).1)
  left_inv := by
    rintro ⟨⟨_ | _ | _ | _, hi⟩, k⟩
    · simp
    · simp
    · simp
    · omega
  right_inv := by
    rintro ⟨⟨_ | _ | _ | _, hi⟩, x⟩
    · exact congrArg (Sigma.mk 0) (Equiv.apply_symm_apply _ x)
    · exact congrArg (Sigma.mk 1) (Equiv.apply_symm_apply _ x)
    · exact congrArg (Sigma.mk 2) (Equiv.apply_symm_apply _ x)
    · omega
  map_rel_iff' := by
    rintro ⟨⟨i, x⟩, k⟩ ⟨⟨j, y⟩, l⟩
    fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem completeTripartiteGraphBlowupIso_zero (r s t h : ℕ) (x : TripartitePart r s t 0)
    (k : Fin h) :
    completeTripartiteGraphBlowupIso r s t h (⟨0, x⟩, k) = ⟨0, finProdFinEquiv (k, x)⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphBlowupIso_one (r s t h : ℕ) (y : TripartitePart r s t 1)
    (k : Fin h) :
    completeTripartiteGraphBlowupIso r s t h (⟨1, y⟩, k) = ⟨1, finProdFinEquiv (k, y)⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphBlowupIso_two (r s t h : ℕ) (z : TripartitePart r s t 2)
    (k : Fin h) :
    completeTripartiteGraphBlowupIso r s t h (⟨2, z⟩, k) = ⟨2, finProdFinEquiv (k, z)⟩ := by
  rfl

@[simp]
theorem completeTripartiteGraphBlowupIso_symm_zero (r s t h : ℕ)
    (x : TripartitePart (h * r) (h * s) (h * t) 0) :
    (completeTripartiteGraphBlowupIso r s t h).symm ⟨0, x⟩ =
      (⟨0, (finProdFinEquiv.symm x).2⟩, (finProdFinEquiv.symm x).1) := by
  rfl

@[simp]
theorem completeTripartiteGraphBlowupIso_symm_one (r s t h : ℕ)
    (y : TripartitePart (h * r) (h * s) (h * t) 1) :
    (completeTripartiteGraphBlowupIso r s t h).symm ⟨1, y⟩ =
      (⟨1, (finProdFinEquiv.symm y).2⟩, (finProdFinEquiv.symm y).1) := by
  rfl

@[simp]
theorem completeTripartiteGraphBlowupIso_symm_two (r s t h : ℕ)
    (z : TripartitePart (h * r) (h * s) (h * t) 2) :
    (completeTripartiteGraphBlowupIso r s t h).symm ⟨2, z⟩ =
      (⟨2, (finProdFinEquiv.symm z).2⟩, (finProdFinEquiv.symm z).1) := by
  rfl

/-- If `K_{r, s, t}` admits a $5$-cycle decomposition, then so does `K_{h * r, h * s, h * t}`
for every `h : ℕ`. -/
theorem completeTripartiteGraph_scaling {r s t : ℕ}
    (hG : HasFiveCycleDecomposition (completeTripartiteGraph r s t)) (h : ℕ) :
    HasFiveCycleDecomposition (completeTripartiteGraph (h * r) (h * s) (h * t)) :=
  (hasFiveCycleDecomposition_iff_of_iso (completeTripartiteGraphBlowupIso r s t h)).mp
    (blowupGraph_hasFiveCycleDecomposition hG h)

/-- Right-multiplication variant of `completeTripartiteGraph_scaling`: if
`K_{r, s, t}` admits a $5$-cycle decomposition, then so does `K_{r * h, s * h, t * h}` for every
`h : ℕ`. -/
theorem completeTripartiteGraph_scaling_right {r s t : ℕ}
    (hG : HasFiveCycleDecomposition (completeTripartiteGraph r s t)) (h : ℕ) :
    HasFiveCycleDecomposition (completeTripartiteGraph (r * h) (s * h) (t * h)) := by
  rw [mul_comm r h, mul_comm s h, mul_comm t h]
  exact completeTripartiteGraph_scaling hG h

end TripartiteScaling

section Witnesses

private def k224Base : Fin 4 → Σ i : Fin 3, TripartitePart 2 2 4 i
  | 0 => ⟨0, (0 : Fin 2)⟩
  | 1 => ⟨0, (1 : Fin 2)⟩
  | 2 => ⟨0, (0 : Fin 2)⟩
  | 3 => ⟨0, (0 : Fin 2)⟩

private def k224Cycle0 : (completeTripartiteGraph 2 2 4).Walk (k224Base 0) (k224Base 0) :=
  Walk.cons (v := ⟨1, (0 : Fin 2)⟩) (by decide)
    (Walk.cons (v := ⟨2, (0 : Fin 4)⟩) (by decide)
      (Walk.cons (v := ⟨1, (1 : Fin 2)⟩) (by decide)
        (Walk.cons (v := ⟨2, (1 : Fin 4)⟩) (by decide)
          (Walk.cons (v := k224Base 0) (by decide) Walk.nil))))

private def k224Cycle1 : (completeTripartiteGraph 2 2 4).Walk (k224Base 1) (k224Base 1) :=
  Walk.cons (v := ⟨1, (1 : Fin 2)⟩) (by decide)
    (Walk.cons (v := ⟨2, (2 : Fin 4)⟩) (by decide)
      (Walk.cons (v := ⟨1, (0 : Fin 2)⟩) (by decide)
        (Walk.cons (v := ⟨2, (1 : Fin 4)⟩) (by decide)
          (Walk.cons (v := k224Base 1) (by decide) Walk.nil))))

private def k224Cycle2 : (completeTripartiteGraph 2 2 4).Walk (k224Base 2) (k224Base 2) :=
  Walk.cons (v := ⟨2, (3 : Fin 4)⟩) (by decide)
    (Walk.cons (v := ⟨1, (0 : Fin 2)⟩) (by decide)
      (Walk.cons (v := ⟨0, (1 : Fin 2)⟩) (by decide)
        (Walk.cons (v := ⟨2, (0 : Fin 4)⟩) (by decide)
          (Walk.cons (v := k224Base 2) (by decide) Walk.nil))))

private def k224Cycle3 : (completeTripartiteGraph 2 2 4).Walk (k224Base 3) (k224Base 3) :=
  Walk.cons (v := ⟨1, (1 : Fin 2)⟩) (by decide)
    (Walk.cons (v := ⟨2, (3 : Fin 4)⟩) (by decide)
      (Walk.cons (v := ⟨0, (1 : Fin 2)⟩) (by decide)
        (Walk.cons (v := ⟨2, (2 : Fin 4)⟩) (by decide)
          (Walk.cons (v := k224Base 3) (by decide) Walk.nil))))

private def k224Walk : ∀ i : Fin 4, (completeTripartiteGraph 2 2 4).Walk (k224Base i) (k224Base i)
  | 0 => k224Cycle0
  | 1 => k224Cycle1
  | 2 => k224Cycle2
  | 3 => k224Cycle3

/-- Positive intended-domain witness: `K_{2, 2, 4}` admits a $5$-cycle decomposition. -/
theorem hasFiveCycleDecomposition_completeTripartite_2_2_4 :
    HasFiveCycleDecomposition (completeTripartiteGraph 2 2 4) := by
  refine hasFiveCycleDecomposition_of_cover_and_card k224Base k224Walk ?_ ?_ ?_
  · intro i
    fin_cases i <;> exact ⟨⟨⟨⟨by decide⟩, by decide⟩, by decide⟩, rfl⟩
  · intro e he
    rcases e with ⟨⟨i, x⟩, ⟨j, y⟩⟩
    fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;>
      simp only [mem_edgeSet, Walk.mem_edgeSet] at he ⊢
    all_goals
      first
      | exact absurd he (by decide)
      | exact ⟨0, by decide⟩
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
      | exact ⟨3, by decide⟩
  · rw [card_edgeFinset_completeTripartiteGraph]
    decide

/-- Every triple `(2 * n, 2 * n, 4 * n)` admits a $5$-cycle decomposition. -/
theorem hasFiveCycleDecomposition_completeTripartite_two_mul_four (n : ℕ) :
    HasFiveCycleDecomposition (completeTripartiteGraph (2 * n) (2 * n) (4 * n)) :=
  completeTripartiteGraph_scaling_right hasFiveCycleDecomposition_completeTripartite_2_2_4 n

private def k133Base : Σ i : Fin 3, TripartitePart 1 3 3 i := ⟨0, (0 : Fin 1)⟩

private def k133Cycle0 : (completeTripartiteGraph 1 3 3).Walk k133Base k133Base :=
  Walk.cons (v := ⟨1, (0 : Fin 3)⟩) (by decide)
    (Walk.cons (v := ⟨2, (0 : Fin 3)⟩) (by decide)
      (Walk.cons (v := ⟨1, (1 : Fin 3)⟩) (by decide)
        (Walk.cons (v := ⟨2, (1 : Fin 3)⟩) (by decide)
          (Walk.cons (v := k133Base) (by decide) Walk.nil))))

private def k133Cycle1 : (completeTripartiteGraph 1 3 3).Walk k133Base k133Base :=
  Walk.cons (v := ⟨1, (1 : Fin 3)⟩) (by decide)
    (Walk.cons (v := ⟨2, (2 : Fin 3)⟩) (by decide)
      (Walk.cons (v := ⟨1, (2 : Fin 3)⟩) (by decide)
        (Walk.cons (v := ⟨2, (0 : Fin 3)⟩) (by decide)
          (Walk.cons (v := k133Base) (by decide) Walk.nil))))

private def k133Cycle2 : (completeTripartiteGraph 1 3 3).Walk k133Base k133Base :=
  Walk.cons (v := ⟨1, (2 : Fin 3)⟩) (by decide)
    (Walk.cons (v := ⟨2, (1 : Fin 3)⟩) (by decide)
      (Walk.cons (v := ⟨1, (0 : Fin 3)⟩) (by decide)
        (Walk.cons (v := ⟨2, (2 : Fin 3)⟩) (by decide)
          (Walk.cons (v := k133Base) (by decide) Walk.nil))))

private def k133Walk : Fin 3 → (completeTripartiteGraph 1 3 3).Walk k133Base k133Base
  | 0 => k133Cycle0
  | 1 => k133Cycle1
  | 2 => k133Cycle2

/-- Positive intended-domain witness: `K_{1, 3, 3}` admits a $5$-cycle decomposition. -/
theorem hasFiveCycleDecomposition_completeTripartite_1_3_3 :
    HasFiveCycleDecomposition (completeTripartiteGraph 1 3 3) := by
  refine (hasFiveCycleDecomposition_iff (completeTripartiteGraph 1 3 3)).mpr
    ⟨3, fun _ ↦ k133Base, k133Walk, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨⟨⟨⟨by decide⟩, by decide⟩, by decide⟩, rfl⟩
    · refine ⟨⟨⟨⟨by decide⟩, by decide⟩, by decide⟩, rfl⟩
    · refine ⟨⟨⟨⟨by decide⟩, by decide⟩, by decide⟩, rfl⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    rw [Walk.mem_edgeSet] at hei hej
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact absurd rfl hij
      | (simp only [k133Walk, k133Cycle0, k133Cycle1, k133Cycle2, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hei hej
         rcases hei with rfl | rfl | rfl | rfl | rfl <;> exact absurd hej (by decide))
  · ext e
    rcases e with ⟨⟨i, x⟩, ⟨j, y⟩⟩
    fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;>
      simp only [Set.mem_iUnion, mem_edgeSet, Walk.mem_edgeSet]
    all_goals
      first
      | exact ⟨fun ⟨m, h⟩ ↦ by fin_cases m <;> exact absurd h (by decide),
          fun h ↦ absurd h (by decide)⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨0, by decide⟩⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨1, by decide⟩⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨2, by decide⟩⟩

/-- Scaled positive witness: `K_{2, 6, 6}` admits a $5$-cycle decomposition. -/
theorem hasFiveCycleDecomposition_completeTripartite_2_6_6 :
    HasFiveCycleDecomposition (completeTripartiteGraph 2 6 6) :=
  completeTripartiteGraph_scaling hasFiveCycleDecomposition_completeTripartite_1_3_3 2

/-- Every triple `(h, 3 * h, 3 * h)` admits a $5$-cycle decomposition. -/
theorem hasFiveCycleDecomposition_completeTripartite_mul_three (h : ℕ) :
    HasFiveCycleDecomposition (completeTripartiteGraph h (3 * h) (3 * h)) := by
  have h1 : h * 1 = h := mul_one h
  have h3 : h * 3 = 3 * h := mul_comm h 3
  have hsc := completeTripartiteGraph_scaling hasFiveCycleDecomposition_completeTripartite_1_3_3 h
  rwa [h1, h3] at hsc

end Witnesses

end Papers.arxiv_2608_17227
