module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Chau, Tai Huy Ha, Thanh Vu,
   "Associated primes and v-numbers of integral closures of powers of edge ideals",
   arXiv:2610.31901, https://arxiv.org/abs/2610.31901. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31901.GLOrdinaryUpper
public import Papers.arxiv_2610_31901.ThirdPower
public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Finset.Card

/-!
# Ordinary Maximal-Ideal Index Lower Bound for `G_L` (`arXiv:2610.31901`)

This module proves the lower bound `L ≤ ordinaryMaximalIndex (graphGL L)` (`lem_sGL_lower`) and
concludes `ordinaryMaximalIndex (graphGL L) = L` (`lem_sGL`) for `L ≥ 3`,
from Section 3 of Chau–Hà–Vu (*Associated primes and v-numbers of integral closures of powers of
edge ideals*, `arXiv:2610.31901`).

We also export reusable structural lemmas on non-bipartite induced subgraphs and connected
subsets of `graphGL L` for reuse in `MaximalIdealIndices.lean`.

## Main declarations

- `exists_triangle_of_not_isBipartite_graphGL_induce`: every non-bipartite induced subgraph of
  `graphGL L` contains at least one of the two endpoint triangles.
- `graphGL_induce_path_mem_of_le`, `graphGL_induce_path_mem_of_ge`: connected subgraphs of
  `graphGL L` containing `.path 0` or `.path L` contain contiguous path prefixes or suffixes.
- `lem_sGL_lower`, `lem_sGL`: for `L ≥ 3`,
  `ordinaryMaximalIndex (graphGL L) = L`.

## Source correspondence

Formalizes the lower bound and equality of `\label{lem:sGL}`
(`VnumberIntegralClosures.tex:497-522`, `arXiv:2610.31901`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_31901

open MvPolynomial SimpleGraph

/-! ### 1. Induced Subgraphs of `graphGL L` and Path Parity Bound -/

section GLSubgraphAndWeights

/-- Path-coordinate projection on `GLVert L`, sending `leftOuter` to `0`, `path i` to `i`, and
`rightOuter` to `L`. -/
@[expose]
def glCoord (L : ℕ) : GLVert L → ℕ
  | .leftOuter _ => 0
  | .path i => i.1
  | .rightOuter _ => L

@[simp]
theorem glCoord_leftOuter {L : ℕ} (j : Fin 2) : glCoord L (.leftOuter j) = 0 := rfl

@[simp]
theorem glCoord_path {L : ℕ} (i : Fin (L + 1)) : glCoord L (.path i) = i.1 := rfl

@[simp]
theorem glCoord_rightOuter {L : ℕ} (j : Fin 2) : glCoord L (.rightOuter j) = L := rfl

private lemma glCoord_le_L {L : ℕ} (v : GLVert L) : glCoord L v ≤ L := by
  cases v <;> simp [glCoord]; omega

private lemma glCoord_adj_le {L : ℕ} {u v : GLVert L} (h : (graphGL L).Adj u v) :
    glCoord L u ≤ glCoord L v + 1 ∧ glCoord L v ≤ glCoord L u + 1 := by
  rcases u with i | j | j <;> rcases v with k | q | q <;>
    simp only [glCoord, graphGL_adj_path_path, graphGL_adj_path_leftOuter,
      graphGL_adj_leftOuter_path, graphGL_adj_path_rightOuter, graphGL_adj_rightOuter_path,
      graphGL_adj_leftOuter_leftOuter, graphGL_adj_rightOuter_rightOuter,
      not_graphGL_adj_leftOuter_rightOuter, not_graphGL_adj_rightOuter_leftOuter] at h ⊢ <;>
    omega

private def revGLVert (L : ℕ) : GLVert L → GLVert L
  | .path i => .path ⟨L - i.1, by omega⟩
  | .leftOuter j => .rightOuter j
  | .rightOuter j => .leftOuter j

private lemma revGLVert_involutive (L : ℕ) (x : GLVert L) :
    revGLVert L (revGLVert L x) = x := by
  rcases x with i | j | j
  · simp only [revGLVert]; exact congrArg GLVert.path (Fin.ext (by dsimp only; omega))
  · rfl
  · rfl

private lemma revGLVert_adj (L : ℕ) {u v : GLVert L} :
    (graphGL L).Adj (revGLVert L u) (revGLVert L v) ↔ (graphGL L).Adj u v := by
  rcases u with i₁ | j₁ | j₁ <;> rcases v with i₂ | j₂ | j₂ <;>
    simp only [revGLVert, graphGL_adj_path_path, graphGL_adj_path_leftOuter,
      graphGL_adj_leftOuter_path, graphGL_adj_path_rightOuter, graphGL_adj_rightOuter_path,
      graphGL_adj_leftOuter_leftOuter, graphGL_adj_rightOuter_rightOuter,
      not_graphGL_adj_leftOuter_rightOuter, not_graphGL_adj_rightOuter_leftOuter]
  · constructor <;> intro <;> (have := i₁.isLt; have := i₂.isLt; omega)
  · constructor <;> intro <;> (have := i₁.isLt; omega)
  · constructor <;> intro <;> (have := i₁.isLt; omega)
  · constructor <;> intro <;> (have := i₂.isLt; omega)
  · constructor <;> intro <;> (have := i₂.isLt; omega)

private def revGLIso (L : ℕ) : graphGL L ≃g graphGL L where
  toFun := revGLVert L
  invFun := revGLVert L
  left_inv := revGLVert_involutive L
  right_inv := revGLVert_involutive L
  map_rel_iff' := revGLVert_adj L

private lemma glCoord_revGLVert {L : ℕ} (v : GLVert L) :
    glCoord L (revGLVert L v) = L - glCoord L v := by
  cases v <;> simp [glCoord, revGLVert]

private lemma graphGL_walk_path_of_lt {L : ℕ} {u v : GLVert L}
    (w : (graphGL L).Walk u v) (k : ℕ) (huk : glCoord L u < k) (hkv : k ≤ glCoord L v)
    (hkL : k ≤ L) : GLVert.path ⟨k, by omega⟩ ∈ w.support := by
  induction w with
  | nil => omega
  | @cons a b c hab w' ih =>
    by_cases hbk : glCoord L b < k
    · exact Walk.support_cons _ _ ▸ List.mem_cons_of_mem a (ih hbk hkv)
    · have hadj := glCoord_adj_le hab
      have hbeq : glCoord L b = k := by omega
      have hb_path : b = GLVert.path ⟨k, by omega⟩ := by
        rcases b with i | j | j
        · exact congrArg GLVert.path (Fin.ext (by simpa [glCoord] using hbeq))
        · exfalso; simp only [glCoord] at hbeq; omega
        · exfalso
          have haL : glCoord L a = L := by
            rcases a with i | q | q <;> simp at hab <;> simp [glCoord, hab]
          omega
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem a (hb_path ▸ w'.start_mem_support)

/-- In any connected induced subgraph of `graphGL L` containing `.path 0` and `v`, every path
vertex `.path k` with `k ≤ glCoord L v` belongs to the subgraph. -/
theorem graphGL_induce_path_mem_of_le {L : ℕ} {S : Set (GLVert L)}
    (hconn : ((graphGL L).induce S).Connected) (h0 : GLVert.path 0 ∈ S) {v : GLVert L}
    (hv : v ∈ S) (k : ℕ) (hk : k ≤ glCoord L v) :
    ∃ hkL : k < L + 1, GLVert.path ⟨k, hkL⟩ ∈ S := by
  have hkL : k ≤ L := hk.trans (glCoord_le_L v)
  refine ⟨by omega, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact h0
  · obtain ⟨w⟩ := hconn ⟨.path 0, h0⟩ ⟨v, hv⟩
    have hmem := graphGL_walk_path_of_lt (w.map (Embedding.induce (S : Set _)).toHom)
      k (by simp [glCoord, hkpos]) hk hkL
    rw [Walk.support_map] at hmem
    obtain ⟨z, _, hz⟩ := List.mem_map.mp hmem
    exact hz ▸ z.2

/-- Symmetrically, in any connected induced subgraph of `graphGL L` containing `.path L` and `v`,
every path vertex `.path k` with `glCoord L v ≤ k ≤ L` belongs to the subgraph. -/
theorem graphGL_induce_path_mem_of_ge {L : ℕ} {S : Set (GLVert L)}
    (hconn : ((graphGL L).induce S).Connected)
    (hLmem : GLVert.path ⟨L, Nat.lt_succ_self L⟩ ∈ S) {v : GLVert L} (hv : v ∈ S)
    (k : ℕ) (hk1 : glCoord L v ≤ k) (hk2 : k ≤ L) :
    ∃ hkL : k < L + 1, GLVert.path ⟨k, hkL⟩ ∈ S := by
  refine ⟨by omega, ?_⟩
  rcases eq_or_lt_of_le hk2 with rfl | hklt
  · exact hLmem
  · obtain ⟨w⟩ := hconn ⟨.path ⟨L, Nat.lt_succ_self L⟩, hLmem⟩ ⟨v, hv⟩
    let w' := (w.map (Embedding.induce (S : Set _)).toHom).map (revGLIso L).toHom
    have h0' : glCoord L (revGLVert L (.path ⟨L, Nat.lt_succ_self L⟩)) < L - k := by
      rw [glCoord_revGLVert]; simp only [glCoord]; omega
    have hv' : L - k ≤ glCoord L (revGLVert L v) := by
      rw [glCoord_revGLVert]; omega
    have hmem := graphGL_walk_path_of_lt w' (L - k) h0' hv' (by omega)
    dsimp only [w'] at hmem
    rw [Walk.support_map, Walk.support_map] at hmem
    obtain ⟨x, hx, hrev⟩ := List.mem_map.mp hmem
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    have hz' : z.1 = (revGLIso L).symm (.path ⟨L - k, by omega⟩) :=
      (revGLIso L).toEquiv.eq_symm_apply.mpr hrev
    have hz_eq : z.1 = GLVert.path ⟨k, by omega⟩ := by
      rw [hz']; exact congrArg GLVert.path (Fin.ext (by dsimp [revGLIso, revGLVert]; omega))
    exact hz_eq ▸ z.2

/-- Every non-bipartite induced subgraph of `graphGL L` contains either the left endpoint triangle
or the right endpoint triangle. -/
theorem exists_triangle_of_not_isBipartite_graphGL_induce {L : ℕ}
    {S : Set (GLVert L)} (hnb : ¬ ((graphGL L).induce S).IsBipartite) :
    (GLVert.path 0 ∈ S ∧ GLVert.leftOuter 0 ∈ S ∧ GLVert.leftOuter 1 ∈ S) ∨
      (GLVert.path ⟨L, Nat.lt_succ_self L⟩ ∈ S ∧
        GLVert.rightOuter 0 ∈ S ∧ GLVert.rightOuter 1 ∈ S) := by
  classical
  by_contra hnone
  rw [not_or] at hnone
  let vL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
  let bL : Bool := decide (Even L)
  let col : GLVert L → Bool
    | .path i => decide (Even i.1)
    | .leftOuter 0 => if GLVert.path 0 ∉ S then false else
        if GLVert.leftOuter 1 ∉ S then false else true
    | .leftOuter 1 => if GLVert.path 0 ∉ S then true else
        if GLVert.leftOuter 0 ∉ S then false else true
    | .rightOuter 0 => if GLVert.path vL ∉ S then false else
        if GLVert.rightOuter 1 ∉ S then !bL else true
    | .rightOuter 1 => if GLVert.path vL ∉ S then true else
        if GLVert.rightOuter 0 ∉ S then !bL else true
  have hL_not_both : GLVert.path (L := L) 0 ∈ S →
      (GLVert.leftOuter (L := L) 0 ∈ S → GLVert.leftOuter (L := L) 1 ∉ S) ∧
      (GLVert.leftOuter (L := L) 1 ∈ S → GLVert.leftOuter (L := L) 0 ∉ S) := fun h0S ↦
    ⟨fun h0 h1 ↦ hnone.1 ⟨h0S, h0, h1⟩, fun h1 h0 ↦ hnone.1 ⟨h0S, h0, h1⟩⟩
  have hR_not_both : GLVert.path vL ∈ S →
      (GLVert.rightOuter (L := L) 0 ∈ S → GLVert.rightOuter (L := L) 1 ∉ S) ∧
      (GLVert.rightOuter (L := L) 1 ∈ S → GLVert.rightOuter (L := L) 0 ∉ S) := fun hLS ↦
    ⟨fun h0 h1 ↦ hnone.2 ⟨hLS, h0, h1⟩, fun h1 h0 ↦ hnone.2 ⟨hLS, h0, h1⟩⟩
  apply hnb
  refine IsBipartiteWith.isBipartite (G := (graphGL L).induce S)
    (s := {x | col x.1 = false}) (t := {x | col x.1 = true})
    ⟨Set.disjoint_left.mpr fun x hx hy ↦ by simp_all, fun ⟨u, hu⟩ ⟨v, hv⟩ hadj ↦ ?_⟩
  have hcol : col u ≠ col v := by
    have hadj' : (graphGL L).Adj u v := hadj
    rcases u with i | j | j <;> rcases v with k | q | q
    · simp only [graphGL_adj_path_path] at hadj'
      simp only [col, ne_eq, decide_eq_decide]
      rcases hadj' with h | h <;> rw [← h] <;>
        simp only [Nat.even_add_one, iff_not_self, not_iff_self, not_false_eq_true]
    · simp only [graphGL_adj_path_leftOuter] at hadj'
      have hui : GLVert.path i = GLVert.path 0 :=
        congrArg GLVert.path (Fin.ext (by simpa using hadj'))
      rw [hui] at hu ⊢
      rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) q with rfl | rfl
      · have hq1 := (hL_not_both hu).1 hv; simp [col, hu, hq1]
      · have hq0 := (hL_not_both hu).2 hv; simp [col, hu, hq0]
    · simp only [graphGL_adj_path_rightOuter] at hadj'
      have hui : GLVert.path i = GLVert.path vL :=
        congrArg GLVert.path (Fin.ext (by simpa [vL] using hadj'))
      rw [hui] at hu ⊢
      rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) q with rfl | rfl
      · have hq1 := (hR_not_both hu).1 hv
        by_cases hEv : Even L <;> simp [col, bL, vL, hu, hq1, hEv]
      · have hq0 := (hR_not_both hu).2 hv
        by_cases hEv : Even L <;> simp [col, bL, vL, hu, hq0, hEv]
    · simp only [graphGL_adj_leftOuter_path] at hadj'
      have hvk : GLVert.path k = GLVert.path 0 :=
        congrArg GLVert.path (Fin.ext (by simpa using hadj'))
      rw [hvk] at hv ⊢
      rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) j with rfl | rfl
      · have hj1 := (hL_not_both hv).1 hu; simp [col, hv, hj1]
      · have hj0 := (hL_not_both hv).2 hu; simp [col, hv, hj0]
    · simp only [graphGL_adj_leftOuter_leftOuter] at hadj'
      by_cases hp0 : GLVert.path 0 ∈ S
      · rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) j with rfl | rfl <;>
          rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) q with rfl | rfl
        · exact absurd rfl hadj'
        · exact absurd ⟨hp0, hu, hv⟩ hnone.1
        · exact absurd ⟨hp0, hv, hu⟩ hnone.1
        · exact absurd rfl hadj'
      · rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) j with rfl | rfl <;>
          rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) q with rfl | rfl <;>
          simp [col, hp0] at hadj' ⊢
    · exact False.elim (not_graphGL_adj_leftOuter_rightOuter L j q hadj')
    · simp only [graphGL_adj_rightOuter_path] at hadj'
      have hvk : GLVert.path k = GLVert.path vL :=
        congrArg GLVert.path (Fin.ext (by simpa [vL] using hadj'))
      rw [hvk] at hv ⊢
      rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) j with rfl | rfl
      · have hj1 := (hR_not_both hv).1 hu
        by_cases hEv : Even L <;> simp [col, bL, vL, hv, hj1, hEv]
      · have hj0 := (hR_not_both hv).2 hu
        by_cases hEv : Even L <;> simp [col, bL, vL, hv, hj0, hEv]
    · exact False.elim (not_graphGL_adj_rightOuter_leftOuter L j q hadj')
    · simp only [graphGL_adj_rightOuter_rightOuter] at hadj'
      by_cases hpL : GLVert.path vL ∈ S
      · rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) j with rfl | rfl <;>
          rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) q with rfl | rfl
        · exact absurd rfl hadj'
        · exact absurd ⟨hpL, hu, hv⟩ hnone.2
        · exact absurd ⟨hpL, hv, hu⟩ hnone.2
        · exact absurd rfl hadj'
      · rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) j with rfl | rfl <;>
          rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) q with rfl | rfl <;>
          simp [col, hpL] at hadj' ⊢
  cases hcu : col u <;> cases hcv : col v <;> simp_all

/-- Alternating parity-sum lower bound used to lower-bound Gallai–Edmonds component sizes on
`graphGL L`. -/
private lemma seq_alternating_parity_bound (L₀ : ℕ) (f : ℕ → ℕ) (p : ℕ)
    (hL₀ : 2 ≤ L₀) (hf : ∀ i, i < p → 1 ≤ f i)
    (hpar : ∀ i, i < p → f i = 1 → Even (L₀ + ∑ k ∈ Finset.range i, f k)) :
    2 * p + (if Even (L₀ + ∑ k ∈ Finset.range p, f k) then 2 else 1) ≤
      L₀ + ∑ k ∈ Finset.range p, f k := by
  induction p with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, mul_zero, zero_add]
    split_ifs <;> omega
  | succ p ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    have hS := ih (fun i hi ↦ hf i (by omega)) (fun i hi ↦ hpar i (by omega))
    have hfp := hf p (Nat.lt_succ_self p)
    by_cases h1 : f p = 1
    · have hev : Even (L₀ + ∑ k ∈ Finset.range p, f k) := hpar p (Nat.lt_succ_self p) h1
      have hodd : ¬ Even ((L₀ + ∑ k ∈ Finset.range p, f k) + 1) := by
        obtain ⟨m, hm⟩ := hev; intro ⟨n, hn⟩; omega
      simp only [hev, ↓reduceIte] at hS
      simp only [h1, hodd, ↓reduceIte]
      omega
    · by_cases hev : Even (L₀ + ∑ k ∈ Finset.range p, f k)
      · simp only [hev, ↓reduceIte] at hS
        split_ifs <;> omega
      · by_cases h2 : f p = 2
        · have hodd : ¬ Even ((L₀ + ∑ k ∈ Finset.range p, f k) + 2) :=
            fun ⟨n, hn⟩ ↦ hev ⟨n - 1, by omega⟩
          simp only [hev, ↓reduceIte] at hS
          simp only [h2, hodd, ↓reduceIte]
          omega
        · simp only [hev, ↓reduceIte] at hS
          split_ifs <;> omega

end GLSubgraphAndWeights

/-! ### 2. Lower Bound for `\iota_{\mathrm{ord}}(G_L)` -/

section OrdinaryIndexGLLower

private lemma exists_adj_mem_gallaiEdmondsD_of_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a : V →₀ ℕ} {w : V}
    (hlt : (parallelGraph G a).matchingNumber <
      (parallelGraph G ⇑(a + Finsupp.single w (1 : ℕ) : V →₀ ℕ)).matchingNumber) :
    ∃ u : V, G.Adj w u ∧
      ∃ i : Fin (a u), ⟨u, i⟩ ∈ (parallelGraph G a).gallaiEdmondsD Finset.univ := by
  classical
  let b : V →₀ ℕ := a + Finsupp.single w (1 : ℕ)
  let H := parallelGraph G a
  let Hb := parallelGraph G b
  let k := H.matchingNumber
  have hk1 : k + 1 ≤ Hb.matchingNumber := hlt
  rw [le_matchingNumber_iff, cliqueUnion_two_isContained_iff] at hk1
  obtain ⟨f, g, hf, hg, hfg, hadj⟩ := hk1
  let wNew : Σ v : V, Fin (b v) := ⟨w, ⟨a w, by simp [b]⟩⟩
  have hlt_b : ∀ x : Σ v : V, Fin (b v), x ≠ wNew → x.2.1 < a x.1 := fun x hx ↦ by
    by_cases hxw : x.1 = w
    · have hbx : b x.1 = a w + 1 := by simp [b, hxw]
      have hx2 : x.2.1 < a w + 1 := hbx ▸ x.2.2
      have hne2 : x.2.1 ≠ a w := fun heq ↦
        hx (Sigma.ext hxw ((Fin.heq_ext_iff (by dsimp [wNew]; simp [b, hxw])).mpr heq))
      have hax : a x.1 = a w := congrArg a hxw
      omega
    · have hbx : b x.1 = a x.1 := by simp [b, hxw]
      exact hbx ▸ x.2.2
  have hex_new : ∃ i₀ : Fin (k + 1), f i₀ = wNew ∨ g i₀ = wNew := by
    by_contra! hnone
    let f' : Fin (k + 1) → Σ v : V, Fin (a v) :=
      fun i ↦ ⟨(f i).1, ⟨(f i).2.1, hlt_b (f i) (hnone i).1⟩⟩
    let g' : Fin (k + 1) → Σ v : V, Fin (a v) :=
      fun i ↦ ⟨(g i).1, ⟨(g i).2.1, hlt_b (g i) (hnone i).2⟩⟩
    have hpinj : ∀ {x y : Σ v : V, Fin (b v)} (hx : x ≠ wNew) (hy : y ≠ wNew),
        (⟨x.1, ⟨x.2.1, hlt_b x hx⟩⟩ : Σ v : V, Fin (a v)) = ⟨y.1, ⟨y.2.1, hlt_b y hy⟩⟩ →
        x = y := fun {x y} hx hy heq ↦ by
      have h1 : x.1 = y.1 := (Sigma.ext_iff.mp heq).1
      have h2 : x.2.1 = y.2.1 := congrArg (fun z : Σ v : V, Fin (a v) ↦ z.2.1) heq
      exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg b h1)).mpr h2)
    have hle_k : k + 1 ≤ k := by
      rw [show k = H.matchingNumber from rfl, le_matchingNumber_iff,
        cliqueUnion_two_isContained_iff]
      refine ⟨f', g', fun i j h ↦ hf (hpinj (hnone i).1 (hnone j).1 h),
        fun i j h ↦ hg (hpinj (hnone i).2 (hnone j).2 h),
        fun i j h ↦ hfg i j (hpinj (hnone i).1 (hnone j).2 h), fun i ↦ ?_⟩
      exact (parallelGraph_adj G a (f' i) (g' i)).mpr
        ((parallelGraph_adj G b (f i) (g i)).mp (hadj i))
    omega
  obtain ⟨i₀, hi₀⟩ := hex_new
  let uPt : Σ v : V, Fin (b v) := if f i₀ = wNew then g i₀ else f i₀
  have had_i₀ : G.Adj w uPt.1 := by
    rcases hi₀ with hfi | hgi
    · have huPt : uPt = g i₀ := by dsimp only [uPt]; split_ifs; rfl
      rw [huPt]
      exact (congrArg (fun x ↦ G.Adj x (g i₀).1) (congrArg Sigma.fst hfi)).mp
        ((parallelGraph_adj G b (f i₀) (g i₀)).mp (hadj i₀))
    · have hne_fg : f i₀ ≠ wNew := fun h ↦ hfg i₀ i₀ (h.trans hgi.symm)
      have huPt : uPt = f i₀ := by
        dsimp only [uPt]
        split_ifs with h
        · exact absurd h hne_fg
        · rfl
      rw [huPt]
      exact (congrArg (fun x ↦ G.Adj x (f i₀).1) (congrArg Sigma.fst hgi)).mp
        ((parallelGraph_adj G b (g i₀) (f i₀)).mp (hadj i₀).symm)
  have hu_ne : uPt.1 ≠ w := (G.ne_of_adj had_i₀).symm
  have hu_lt : uPt.2.1 < a uPt.1 := by
    have : b uPt.1 = a uPt.1 := by simp [b, hu_ne]
    exact this ▸ uPt.2.2
  let uH : Σ v : V, Fin (a v) := ⟨uPt.1, ⟨uPt.2.1, hu_lt⟩⟩
  have hoth_lt : ∀ i : Fin (k + 1), i ≠ i₀ →
      (f i).2.1 < a (f i).1 ∧ (g i).2.1 < a (g i).1 := fun i hine ↦ by
    have hne_f : f i ≠ wNew := fun h ↦ by
      rcases hi₀ with hfi | hgi
      · exact hine (hf (h.trans hfi.symm))
      · exact hfg i i₀ (h.trans hgi.symm)
    have hne_g : g i ≠ wNew := fun h ↦ by
      rcases hi₀ with hfi | hgi
      · exact hfg i₀ i (hfi.trans h.symm)
      · exact hine (hg (h.trans hgi.symm))
    exact ⟨hlt_b (f i) hne_f, hlt_b (g i) hne_g⟩
  let eFin (r : Fin k) : Fin (k + 1) :=
    if r.1 < i₀.1 then ⟨r.1, by omega⟩ else ⟨r.1 + 1, by omega⟩
  have heFin_ne : ∀ r : Fin k, eFin r ≠ i₀ := fun r h ↦ by
    dsimp only [eFin] at h
    split_ifs at h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
  have heFin_inj : Function.Injective eFin := fun r₁ r₂ h ↦ by
    dsimp only [eFin] at h
    split_ifs at h <;> exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  let fH : Fin k → Σ v : V, Fin (a v) := fun r ↦
    ⟨(f (eFin r)).1, ⟨(f (eFin r)).2.1, (hoth_lt (eFin r) (heFin_ne r)).1⟩⟩
  let gH : Fin k → Σ v : V, Fin (a v) := fun r ↦
    ⟨(g (eFin r)).1, ⟨(g (eFin r)).2.1, (hoth_lt (eFin r) (heFin_ne r)).2⟩⟩
  have hfH_inj : Function.Injective fH := fun r₁ r₂ heq ↦ by
    apply heFin_inj; apply hf
    have h1 : (f (eFin r₁)).1 = (f (eFin r₂)).1 := (Sigma.ext_iff.mp heq).1
    have h2 : (f (eFin r₁)).2.1 = (f (eFin r₂)).2.1 :=
      congrArg (fun z : Σ v : V, Fin (a v) ↦ z.2.1) heq
    exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg b h1)).mpr h2)
  have hgH_inj : Function.Injective gH := fun r₁ r₂ heq ↦ by
    apply heFin_inj; apply hg
    have h1 : (g (eFin r₁)).1 = (g (eFin r₂)).1 := (Sigma.ext_iff.mp heq).1
    have h2 : (g (eFin r₁)).2.1 = (g (eFin r₂)).2.1 :=
      congrArg (fun z : Σ v : V, Fin (a v) ↦ z.2.1) heq
    exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg b h1)).mpr h2)
  have hfgH : ∀ r₁ r₂, fH r₁ ≠ gH r₂ := fun r₁ r₂ heq ↦ by
    have h1 : (f (eFin r₁)).1 = (g (eFin r₂)).1 := (Sigma.ext_iff.mp heq).1
    have h2 : (f (eFin r₁)).2.1 = (g (eFin r₂)).2.1 :=
      congrArg (fun z : Σ v : V, Fin (a v) ↦ z.2.1) heq
    exact hfg (eFin r₁) (eFin r₂) (Sigma.ext h1 ((Fin.heq_ext_iff (congrArg b h1)).mpr h2))
  have hnot_uH : ∀ r : Fin k, fH r ≠ uH ∧ gH r ≠ uH := fun r ↦ by
    have hr_ne := heFin_ne r
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have h1 : (f (eFin r)).1 = uPt.1 := (Sigma.ext_iff.mp heq).1
      have h2 : (f (eFin r)).2.1 = uPt.2.1 := congrArg (fun z : Σ v : V, Fin (a v) ↦ z.2.1) heq
      have hfeq : f (eFin r) = uPt := Sigma.ext h1 ((Fin.heq_ext_iff (congrArg b h1)).mpr h2)
      dsimp only [uPt] at hfeq; split_ifs at hfeq
      · exact hfg (eFin r) i₀ hfeq
      · exact hr_ne (hf hfeq)
    · have h1 : (g (eFin r)).1 = uPt.1 := (Sigma.ext_iff.mp heq).1
      have h2 : (g (eFin r)).2.1 = uPt.2.1 := congrArg (fun z : Σ v : V, Fin (a v) ↦ z.2.1) heq
      have hgeq : g (eFin r) = uPt := Sigma.ext h1 ((Fin.heq_ext_iff (congrArg b h1)).mpr h2)
      dsimp only [uPt] at hgeq; split_ifs at hgeq
      · exact hr_ne (hg hgeq)
      · exact hfg i₀ (eFin r) hgeq.symm
  let m : (Σ v : V, Fin (a v)) → Option (Σ v : V, Fin (a v)) := fun x ↦
    if hx : ∃ r : Fin k, fH r = x then some (gH hx.choose)
    else if hy : ∃ r : Fin k, gH r = x then some (fH hy.choose) else none
  have hm : H.IsMatchOn Finset.univ m := by
    refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
    · dsimp only [m] at hxy; split_ifs at hxy with hx hy
      · cases hxy; exact ⟨Finset.mem_univ _, Finset.mem_univ _,
          (parallelGraph_adj G a _ _).mpr ((congrArg (fun z ↦ G.Adj z (gH hx.choose).1)
            (congrArg Sigma.fst hx.choose_spec)).mp
            ((parallelGraph_adj G b _ _).mp (hadj (eFin hx.choose))))⟩
      · cases hxy; exact ⟨Finset.mem_univ _, Finset.mem_univ _,
          (parallelGraph_adj G a _ _).mpr ((congrArg (fun z ↦ G.Adj z (fH hy.choose).1)
            (congrArg Sigma.fst hy.choose_spec)).mp
            ((parallelGraph_adj G b _ _).mp (hadj (eFin hy.choose)).symm))⟩
    · dsimp only [m] at hxy ⊢; split_ifs at hxy with hx hy
      · cases hxy
        have hnf : ¬ ∃ r : Fin k, fH r = gH hx.choose := fun ⟨r, hr⟩ ↦ hfgH r hx.choose hr
        have hgy : ∃ r : Fin k, gH r = gH hx.choose := ⟨hx.choose, rfl⟩
        simp only [hnf, ↓reduceDIte, hgy]
        rw [hgH_inj hgy.choose_spec, hx.choose_spec]
      · cases hxy
        have hfx : ∃ r : Fin k, fH r = fH hy.choose := ⟨hy.choose, rfl⟩
        simp only [hfx, ↓reduceDIte]
        rw [hfH_inj hfx.choose_spec, hy.choose_spec]
  have hm_card : matchedOn Finset.univ m = 2 * k := by
    have hfilt : (Finset.univ : Finset (Σ v : V, Fin (a v))).filter (fun x ↦ (m x).isSome) =
        Finset.univ.image fH ∪ Finset.univ.image gH := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, m]
      split_ifs with hx hy
      · exact ⟨fun _ ↦ Or.inl ⟨hx.choose, hx.choose_spec⟩, fun _ ↦ rfl⟩
      · exact ⟨fun _ ↦ Or.inr ⟨hy.choose, hy.choose_spec⟩, fun _ ↦ rfl⟩
      · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        rintro (⟨r, hr⟩ | ⟨r, hr⟩)
        · exact hx ⟨r, hr⟩
        · exact hy ⟨r, hr⟩
    have hdisj : Disjoint (Finset.univ.image fH) (Finset.univ.image gH) :=
      Finset.disjoint_left.mpr fun x hx hy ↦ by
        obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp hy
        exact hfgH r₁ r₂ hr₂.symm
    rw [matchedOn_def, hfilt, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hfH_inj, Finset.card_image_of_injective _ hgH_inj,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hmax : matchedOn Finset.univ m = H.maxMatchedOn Finset.univ := by
    rw [hm_card, ← two_mul_matchingNumber_eq_maxMatchedOn H]
  have hmu : m uH = none := by
    dsimp only [m]
    simp only [show ¬ ∃ r : Fin k, fH r = uH from fun ⟨r, hr⟩ ↦ (hnot_uH r).1 hr,
      show ¬ ∃ r : Fin k, gH r = uH from fun ⟨r, hr⟩ ↦ (hnot_uH r).2 hr, ↓reduceDIte]
  exact ⟨uPt.1, had_i₀, ⟨uPt.2.1, hu_lt⟩, (H.mem_gallaiEdmondsD).mpr
    ⟨Finset.mem_univ _, m, hm, hmax, hmu⟩⟩

private lemma parallelGraph_mem_gallaiEdmondsD_swap {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a : V → ℕ} {v : V} {i j : Fin (a v)}
    (hi : ⟨v, i⟩ ∈ (parallelGraph G a).gallaiEdmondsD Finset.univ) :
    ⟨v, j⟩ ∈ (parallelGraph G a).gallaiEdmondsD Finset.univ := by
  classical
  let H := parallelGraph G a
  obtain ⟨_, m, hm, hmax, hmi⟩ := H.mem_gallaiEdmondsD.mp hi
  by_cases hij : i = j
  · subst hij; exact hi
  · by_cases hmj : m ⟨v, j⟩ = none
    · exact H.mem_gallaiEdmondsD.mpr ⟨Finset.mem_univ _, m, hm, hmax, hmj⟩
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hmj)
      let x0 : Σ v : V, Fin (a v) := ⟨v, i⟩
      let xj : Σ v : V, Fin (a v) := ⟨v, j⟩
      have hx0_xj : x0 ≠ xj := fun h ↦
        hij (Fin.ext (Fin.val_eq_of_eq (eq_of_heq (Sigma.ext_iff.mp h).2)))
      have hy_xj : y ≠ xj := (H.ne_of_adj (hm.1 xj y hy).2.2).symm
      have hy_x0 : y ≠ x0 := fun h ↦ by
        have := hm.2 xj y hy
        rw [h, hmi] at this; cases this
      have hadj0 : H.Adj x0 y :=
        (parallelGraph_adj G a x0 y).mpr ((parallelGraph_adj G a xj y).mp (hm.1 xj y hy).2.2)
      let m' : (Σ v : V, Fin (a v)) → Option (Σ v : V, Fin (a v)) := fun z ↦
        if z = x0 then some y else if z = y then some x0 else if z = xj then none else m z
      have hm' : H.IsMatchOn Finset.univ m' := by
        refine ⟨fun z w hzw ↦ ?_, fun z w hzw ↦ ?_⟩
        · dsimp only [m'] at hzw; split_ifs at hzw with h1 h2 h3
          · cases hzw; exact ⟨Finset.mem_univ _, Finset.mem_univ _, h1 ▸ hadj0⟩
          · cases hzw; exact ⟨Finset.mem_univ _, Finset.mem_univ _, h2 ▸ hadj0.symm⟩
          · exact ⟨Finset.mem_univ _, Finset.mem_univ _, (hm.1 z w hzw).2.2⟩
        · dsimp only [m'] at hzw ⊢; split_ifs at hzw with h1 h2 h3
          · cases hzw; simp [h1, hy_x0]
          · cases hzw; simp [h2]
          · have hmw := hm.2 z w hzw
            have hw0 : w ≠ x0 := fun h ↦ by rw [h, hmi] at hmw; cases hmw
            have hwy : w ≠ y := fun h ↦ h3 (Option.some.inj (hmw.symm.trans (h ▸ hm.2 xj y hy)))
            have hwj : w ≠ xj := fun h ↦ h2 (Option.some.inj (hmw.symm.trans (h ▸ hy)))
            simp [hw0, hwy, hwj, hmw]
      have hcard' : matchedOn Finset.univ m' = matchedOn Finset.univ m := by
        rw [matchedOn_def, matchedOn_def]
        let sw := Equiv.swap x0 xj
        refine Finset.card_bij (fun z _ ↦ sw z) (fun z hz ↦ ?_)
          (fun _ _ _ _ h ↦ sw.injective h) (fun z hz ↦ ?_)
        · obtain ⟨_, hmz⟩ := Finset.mem_filter.mp hz
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only [m'] at hmz; split_ifs at hmz with h1 h2 h3
          · subst h1; simp [sw, Equiv.swap_apply_left, xj, hy]
          · rw [h2]; simp [sw, Equiv.swap_apply_of_ne_of_ne hy_x0 hy_xj, hm.2 xj y hy]
          · simp at hmz
          · simp [sw, Equiv.swap_apply_of_ne_of_ne h1 h3, hmz]
        · obtain ⟨_, hmz⟩ := Finset.mem_filter.mp hz
          refine ⟨sw z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sw.apply_symm_apply z⟩
          have hzx0 : z ≠ x0 := fun h ↦ by rw [h, hmi] at hmz; simp at hmz
          by_cases hzxj : z = xj
          · subst hzxj; simp [sw, Equiv.swap_apply_right, m']
          · by_cases hzy : z = y
            · subst hzy; simp [sw, Equiv.swap_apply_of_ne_of_ne hy_x0 hy_xj, m', hy_x0]
            · simp [sw, Equiv.swap_apply_of_ne_of_ne hzx0 hzxj, m', hzx0, hzy, hzxj, hmz]
      have hmxj : m' xj = none := by simp [m', hx0_xj.symm, hy_xj.symm]
      exact H.mem_gallaiEdmondsD.mpr
        ⟨Finset.mem_univ _, m', hm', hcard'.trans hmax, hmxj⟩

private lemma even_card_of_closed_subset_erase {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {K S : Finset W} {x : W} (hK : K ∈ H.gallaiEdmondsComps Finset.univ)
    (hxK : x ∈ K) (hxD : x ∈ H.gallaiEdmondsD Finset.univ)
    (hSK : S ⊆ K.erase x)
    (hclosed : ∀ u ∈ S, ∀ v ∈ K.erase x, H.Adj u v → v ∈ S) :
    Even S.card := by
  obtain ⟨_, m, hm, hmax, hmx⟩ := H.mem_gallaiEdmondsD.mp hxD
  have htight := (H.gallai_edmonds_tightness hm hmax).2 K hK
  have huniq : ∀ z ∈ K, z ≠ x → ∃ y ∈ K.erase x, m z = some y := fun z hz hzx ↦ by
    by_contra! hnot
    have hcond : m z = none ∨ ∃ y, m z = some y ∧ y ∉ K := by
      cases hmz : m z with
      | none => exact Or.inl rfl
      | some y =>
        refine Or.inr ⟨y, rfl, fun hyK ↦ hnot y (Finset.mem_erase.mpr ⟨?_, hyK⟩) hmz⟩
        intro hyx; subst hyx
        have := hm.2 z y hmz; rw [hmx] at this; cases this
    exact hzx (htight.unique ⟨hz, hcond⟩ ⟨hxK, .inl hmx⟩)
  let mS : W → Option W := fun u ↦ if u ∈ S then m u else none
  have hmS : H.IsMatchOn S mS := by
    refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
    · by_cases hu : u ∈ S
      · simp only [mS, hu, ↓reduceIte] at huv
        obtain ⟨v', hv', huv'⟩ := huniq u (Finset.mem_of_mem_erase (hSK hu))
          (Finset.ne_of_mem_erase (hSK hu))
        have hv_eq : v = v' := Option.some.inj (huv.symm.trans huv')
        subst hv_eq
        exact ⟨hu, hclosed u hu v hv' (hm.1 u v huv).2.2, (hm.1 u v huv).2.2⟩
      · simp only [mS, hu, ↓reduceIte] at huv; cases huv
    · by_cases hu : u ∈ S
      · simp only [mS, hu, ↓reduceIte] at huv
        obtain ⟨v', hv', huv'⟩ := huniq u (Finset.mem_of_mem_erase (hSK hu))
          (Finset.ne_of_mem_erase (hSK hu))
        have hv_eq : v = v' := Option.some.inj (huv.symm.trans huv')
        subst hv_eq
        have hvS : v ∈ S := hclosed u hu v hv' (hm.1 u v huv).2.2
        simp [mS, hvS, hm.2 u v huv]
      · simp only [mS, hu, ↓reduceIte] at huv; cases huv
  have hmatched : matchedOn S mS = S.card := by
    rw [matchedOn_def]; congr 1; ext u
    simp only [Finset.mem_filter, mS]
    refine ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, ?_⟩⟩
    obtain ⟨v, _, huv⟩ := huniq u (Finset.mem_of_mem_erase (hSK hu))
      (Finset.ne_of_mem_erase (hSK hu))
    simp [hu, huv]
  exact hmatched ▸ H.even_matchedOn hmS

private lemma component_not_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : V → ℕ} {K : Finset (Σ v : V, Fin (a v))}
    (hK : K ∈ (parallelGraph G a).gallaiEdmondsComps Finset.univ)
    (hK_ge2 : 2 ≤ K.card) :
    ¬ (G.induce ((K.image Sigma.fst : Finset V) : Set V)).IsBipartite := by
  let H := parallelGraph G a
  obtain ⟨hCbasic, _, _, _⟩ := H.gallaiEdmondsComps_props Finset.univ
  have hKodd := (H.gallai_edmonds_structure Finset.univ).1 K hK
  have hKsub := (hCbasic K hK).2.1
  have hKconn := (hCbasic K hK).2.2
  intro hbip
  obtain ⟨U, W, hUW⟩ := hbip.exists_isBipartiteWith
  let VK : Set V := (K.image Sigma.fst : Finset V)
  let U' : Set V := Subtype.val '' U
  let W' : Set V := Subtype.val '' W
  classical
  let K₀ : Finset (Σ v : V, Fin (a v)) := K.filter fun x ↦ x.1 ∈ U'
  let K₁ : Finset (Σ v : V, Fin (a v)) := K.filter fun x ↦ x.1 ∈ W'
  have hdisj_UW : Disjoint U' W' := by
    rw [Set.disjoint_left]
    rintro v ⟨⟨v₁, hv₁⟩, hv₁U, rfl⟩ ⟨⟨v₂, hv₂⟩, hv₂W, hv_eq⟩
    have hv_sub : (⟨v₁, hv₁⟩ : VK) = ⟨v₂, hv₂⟩ := Subtype.ext hv_eq.symm
    exact Set.disjoint_left.mp hUW.disjoint hv₁U (hv_sub ▸ hv₂W)
  have hdisj_K : Disjoint K₀ K₁ := Finset.disjoint_left.mpr fun x hx₀ hx₁ ↦
    Set.disjoint_left.mp hdisj_UW (Finset.mem_filter.mp hx₀).2 (Finset.mem_filter.mp hx₁).2
  have hmem_part : ∀ x ∈ K, x.1 ∈ U' ∨ x.1 ∈ W' := fun x hxK ↦ by
    obtain ⟨y, hyK, hxy⟩ : ∃ y ∈ K, H.Adj x y := by
      have hx_ne : ∃ y ∈ K, x ≠ y := by
        by_contra! hall
        have hsub : K ⊆ {x} := fun y hy ↦ Finset.mem_singleton.mpr (hall y hy).symm
        have := Finset.card_le_card hsub; simp at this; omega
      obtain ⟨y, hyK, hxy⟩ := hx_ne
      obtain ⟨w⟩ := hKconn ⟨x, hxK⟩ ⟨y, hyK⟩
      cases w with
      | nil => exact False.elim (hxy rfl)
      | @cons _ z _ hadj _ => exact ⟨z.1, z.2, hadj⟩
    have hxV : x.1 ∈ VK := Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxK)
    have hyV : y.1 ∈ VK := Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hyK)
    have hadjG : (G.induce VK).Adj ⟨x.1, hxV⟩ ⟨y.1, hyV⟩ :=
      (parallelGraph_adj G a x y).mp hxy
    rcases hUW.mem_of_adj hadjG with ⟨hxU, _⟩ | ⟨hxW, _⟩
    · exact Or.inl ⟨⟨x.1, hxV⟩, hxU, rfl⟩
    · exact Or.inr ⟨⟨x.1, hxV⟩, hxW, rfl⟩
  have hK_union : K₀ ∪ K₁ = K := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, K₀, K₁]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun hx ↦ (hmem_part x hx).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩
  have hK_card : K₀.card + K₁.card = K.card := by
    rw [← Finset.card_union_of_disjoint hdisj_K, hK_union]
  have hcross : ∀ x ∈ K, ∀ y ∈ K, H.Adj x y →
      (x ∈ K₀ ∧ y ∈ K₁) ∨ (x ∈ K₁ ∧ y ∈ K₀) := fun x hxK y hyK hxy ↦ by
    have hxV : x.1 ∈ VK := Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxK)
    have hyV : y.1 ∈ VK := Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hyK)
    have hadjG : (G.induce VK).Adj ⟨x.1, hxV⟩ ⟨y.1, hyV⟩ :=
      (parallelGraph_adj G a x y).mp hxy
    rcases hUW.mem_of_adj hadjG with ⟨hxU, hyW⟩ | ⟨hxW, hyU⟩
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨hxK, ⟨_, hxU, rfl⟩⟩,
        Finset.mem_filter.mpr ⟨hyK, ⟨_, hyW, rfl⟩⟩⟩
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨hxK, ⟨_, hxW, rfl⟩⟩,
        Finset.mem_filter.mpr ⟨hyK, ⟨_, hyU, rfl⟩⟩⟩
  have hne : K₀.card ≠ K₁.card := fun heq ↦ by
    obtain ⟨m, hm⟩ := hKodd; omega
  have hpair_bij : ∀ (P Q : Finset (Σ v : V, Fin (a v))) (x : Σ v : V, Fin (a v)),
      (P ∪ Q = K) → Disjoint P Q →
      (∀ u ∈ K, ∀ v ∈ K, H.Adj u v → (u ∈ P ∧ v ∈ Q) ∨ (u ∈ Q ∧ v ∈ P)) →
      x ∈ P → P.card - 1 = Q.card := by
    intro P Q x hPQ hdisj hcr hxP
    have hxK : x ∈ K := hPQ ▸ Finset.mem_union_left _ hxP
    obtain ⟨_, m, hm, hmax, hmx⟩ := H.mem_gallaiEdmondsD.mp (hKsub hxK)
    have htight := (H.gallai_edmonds_tightness hm hmax).2 K hK
    have huniq : ∀ z ∈ K, z ≠ x → ∃ y ∈ K, m z = some y := fun z hz hzx ↦ by
      by_contra! hnot
      have hcond : m z = none ∨ ∃ y, m z = some y ∧ y ∉ K := by
        cases hmz : m z with
        | none => exact Or.inl rfl
        | some y => exact Or.inr ⟨y, rfl, fun hyK ↦ hnot y hyK hmz⟩
      exact hzx (htight.unique ⟨hz, hcond⟩ ⟨hxK, .inl hmx⟩)
    have hbij : (P.erase x).card = Q.card := by
      refine Finset.card_bij (fun z _ ↦ (m z).getD x) (fun z hz ↦ ?_) (fun u hu v hv huv ↦ ?_)
        (fun y hy ↦ ?_)
      · have hzx := Finset.ne_of_mem_erase hz
        have hzK : z ∈ K := hPQ ▸ Finset.mem_union_left _ (Finset.mem_of_mem_erase hz)
        obtain ⟨y, hyK, hzy⟩ := huniq z hzK hzx
        simp only [hzy, Option.getD_some]
        rcases hcr z hzK y hyK (hm.1 z y hzy).2.2 with ⟨_, hyQ⟩ | ⟨hzQ, _⟩
        · exact hyQ
        · exact False.elim (Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase hz) hzQ)
      · have huK : u ∈ K := hPQ ▸ Finset.mem_union_left _ (Finset.mem_of_mem_erase hu)
        have hvK : v ∈ K := hPQ ▸ Finset.mem_union_left _ (Finset.mem_of_mem_erase hv)
        obtain ⟨y₁, _, hu1⟩ := huniq u huK (Finset.ne_of_mem_erase hu)
        obtain ⟨y₂, _, hv2⟩ := huniq v hvK (Finset.ne_of_mem_erase hv)
        simp only [hu1, hv2, Option.getD_some] at huv
        subst huv
        exact Option.some.inj ((hm.2 u y₁ hu1).symm.trans (hm.2 v y₁ hv2))
      · have hyK : y ∈ K := hPQ ▸ Finset.mem_union_right _ hy
        have hyx : y ≠ x := fun h ↦ Finset.disjoint_left.mp hdisj hxP (h ▸ hy)
        obtain ⟨z, hzK, hyz⟩ := huniq y hyK hyx
        have hzx : z ≠ x := fun h ↦ by
          have := hm.2 y z hyz; rw [h, hmx] at this; cases this
        have hzP : z ∈ P := by
          rcases hcr y hyK z hzK (hm.1 y z hyz).2.2 with ⟨hyP, _⟩ | ⟨_, hzP⟩
          · exact False.elim (Finset.disjoint_left.mp hdisj hyP hy)
          · exact hzP
        refine ⟨z, Finset.mem_erase.mpr ⟨hzx, hzP⟩, ?_⟩
        simp [hm.2 y z hyz]
    rw [← hbij, Finset.card_erase_of_mem hxP]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hK₀_ne : K₀.Nonempty := by
      by_contra! hemp
      rw [hemp, Finset.card_empty] at hlt hK_card
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < K₁.card)
      have hyK : y ∈ K := hK_union ▸ Finset.mem_union_right _ hy
      have hx_ne : ∃ z ∈ K, y ≠ z := by
        by_contra! hall
        have hsub : K ⊆ {y} := fun z hz ↦ Finset.mem_singleton.mpr (hall z hz).symm
        have := Finset.card_le_card hsub; simp at this; omega
      obtain ⟨z, hzK, hyz⟩ := hx_ne
      obtain ⟨w⟩ := hKconn ⟨y, hyK⟩ ⟨z, hzK⟩
      cases w with
      | nil => exact False.elim (hyz rfl)
      | @cons _ u _ hadj _ =>
        rcases hcross y hyK u.1 u.2 hadj with ⟨hy0, _⟩ | ⟨_, hu0⟩
        · rw [hemp] at hy0; simp at hy0
        · rw [hemp] at hu0; simp at hu0
    obtain ⟨x, hx₀⟩ := hK₀_ne
    have hcard_eq := hpair_bij K₀ K₁ x hK_union hdisj_K hcross hx₀
    omega
  · have hK₁_ne : K₁.Nonempty := by
      by_contra! hemp
      rw [hemp, Finset.card_empty] at hgt hK_card
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < K₀.card)
      have hyK : y ∈ K := hK_union ▸ Finset.mem_union_left _ hy
      have hx_ne : ∃ z ∈ K, y ≠ z := by
        by_contra! hall
        have hsub : K ⊆ {y} := fun z hz ↦ Finset.mem_singleton.mpr (hall z hz).symm
        have := Finset.card_le_card hsub; simp at this; omega
      obtain ⟨z, hzK, hyz⟩ := hx_ne
      obtain ⟨w⟩ := hKconn ⟨y, hyK⟩ ⟨z, hzK⟩
      cases w with
      | nil => exact False.elim (hyz rfl)
      | @cons _ u _ hadj _ =>
        rcases hcross y hyK u.1 u.2 hadj with ⟨_, hu1⟩ | ⟨hy1, _⟩
        · rw [hemp] at hu1; simp at hu1
        · rw [hemp] at hy1; simp at hy1
    obtain ⟨x, hx₁⟩ := hK₁_ne
    have hK_union' : K₁ ∪ K₀ = K := by rw [Finset.union_comm, hK_union]
    have hcross' : ∀ u ∈ K, ∀ v ∈ K, H.Adj u v →
        (u ∈ K₁ ∧ v ∈ K₀) ∨ (u ∈ K₀ ∧ v ∈ K₁) :=
      fun u hu v hv hadj ↦ (hcross u hu v hv hadj).symm
    have hcard_eq := hpair_bij K₁ K₀ x hK_union' hdisj_K.symm hcross' hx₁
    omega

private lemma graphGL_induce_connected_of_comp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : V → ℕ} {K : Finset (Σ v : V, Fin (a v))}
    (hK : K ∈ (parallelGraph G a).gallaiEdmondsComps Finset.univ) :
    (G.induce ((K.image Sigma.fst : Finset V) : Set V)).Connected := by
  let H := parallelGraph G a
  obtain ⟨hCbasic, _, _, _⟩ := H.gallaiEdmondsComps_props Finset.univ
  obtain ⟨x₀, hx₀⟩ := (hCbasic K hK).1
  have hconn := (hCbasic K hK).2.2
  have _ : Nonempty ((K.image Sigma.fst : Finset V) : Set V) :=
    ⟨⟨x₀.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx₀)⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨xu, hxu, hxu_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp u.2)
  obtain ⟨xv, hxv, hxv_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp v.2)
  obtain ⟨w⟩ := hconn ⟨xu, hxu⟩ ⟨xv, hxv⟩
  let hom : H.induce (K : Set _) →g G.induce ((K.image Sigma.fst : Finset V) : Set V) :=
    ⟨fun z ↦ ⟨z.1.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ z.2)⟩,
      fun {z₁ z₂} hz ↦ (parallelGraph_adj G a z₁ z₂).mp hz⟩
  have hu_eq : hom ⟨xu, hxu⟩ = u := Subtype.ext hxu_eq
  have hv_eq : hom ⟨xv, hxv⟩ = v := Subtype.ext hxv_eq
  exact ⟨hu_eq ▸ hv_eq ▸ (w.map hom)⟩

private lemma fiber_card_eq_of_mem {V : Type*} [DecidableEq V] {a : V → ℕ}
    {K : Finset (Σ v : V, Fin (a v))} (hKfib : ∀ x ∈ K, ∀ j : Fin (a x.1), ⟨x.1, j⟩ ∈ K)
    {v : V} (hv : v ∈ K.image Sigma.fst) :
    (K.filter fun z ↦ z.1 = v).card = a v := by
  obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp hv
  have heq : K.filter (fun z ↦ z.1 = x.1) =
      Finset.univ.image fun j : Fin (a x.1) ↦ (⟨x.1, j⟩ : Σ w : V, Fin (a w)) := by
    ext ⟨w, i⟩; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨j, hj⟩
      have hwx : x.1 = w := congrArg Sigma.fst hj
      subst hwx; exact ⟨hKfib x hxK i, by simp⟩
  rw [heq, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦
    Fin.ext (Fin.val_eq_of_eq (eq_of_heq (Sigma.ext_iff.mp h).2))),
    Finset.card_univ, Fintype.card_fin]

private lemma comp_left_card_ge {L : ℕ} (a : GLVert L → ℕ)
    {K : Finset (Σ v : GLVert L, Fin (a v))}
    (hK : K ∈ (parallelGraph (graphGL L) a).gallaiEdmondsComps Finset.univ)
    (hKfib : ∀ x ∈ K, ∀ j : Fin (a x.1), ⟨x.1, j⟩ ∈ K)
    (h0 : GLVert.path 0 ∈ K.image Sigma.fst)
    (hL0 : GLVert.leftOuter 0 ∈ K.image Sigma.fst)
    (hL1 : GLVert.leftOuter 1 ∈ K.image Sigma.fst)
    (p : ℕ) (hpL : p ≤ L) (hp_mem : GLVert.path ⟨p, by omega⟩ ∈ K.image Sigma.fst)
    (hp_max : ∀ v ∈ K.image Sigma.fst, glCoord L v ≤ p) :
    2 * p + 3 ≤ K.card := by
  let H := parallelGraph (graphGL L) a
  obtain ⟨hCbasic, _, _, _⟩ := H.gallaiEdmondsComps_props Finset.univ
  have hKodd := (H.gallai_edmonds_structure Finset.univ).1 K hK
  have hKsub := (hCbasic K hK).2.1
  have hconnG := graphGL_induce_connected_of_comp hK
  have hpath_mem : ∀ k : ℕ, (hk : k ≤ p) → GLVert.path ⟨k, by omega⟩ ∈ K.image Sigma.fst := by
    intro k hk
    obtain ⟨hkL, hmem⟩ := graphGL_induce_path_mem_of_le hconnG h0 hp_mem k
      (by simpa [glCoord] using hk)
    exact Finset.mem_coe.mp hmem
  let prefSet : ℕ → Finset (Σ v : GLVert L, Fin (a v)) := fun m ↦
    K.filter fun z ↦ (match z.1 with
      | .leftOuter _ => true
      | .path r => decide (r.1 < m)
      | .rightOuter _ => false) = true
  let L₀ : ℕ := (prefSet 0).card
  let f : ℕ → ℕ := fun k ↦ if hk : k ≤ L then a (.path ⟨k, by omega⟩) else 0
  have hL₀_ge2 : 2 ≤ L₀ := by
    obtain ⟨x0, hx0K, hx0_eq⟩ := Finset.mem_image.mp hL0
    obtain ⟨x1, hx1K, hx1_eq⟩ := Finset.mem_image.mp hL1
    have hx0_in : x0 ∈ prefSet 0 := by simp [prefSet, hx0K, hx0_eq]
    have hx1_in : x1 ∈ prefSet 0 := by simp [prefSet, hx1K, hx1_eq]
    have hne : x0 ≠ x1 := fun h ↦ by
      have := (congrArg Sigma.fst h).trans hx1_eq
      rw [hx0_eq] at this; exact absurd (GLVert.leftOuter.inj this) (by decide)
    exact Finset.one_lt_card.mpr ⟨x0, hx0_in, x1, hx1_in, hne⟩ |>.nat_succ_le
  have hpref_card : ∀ m : ℕ, m ≤ p → (prefSet m).card = L₀ + ∑ k ∈ Finset.range m, f k := by
    intro m hm
    induction m with
    | zero => simp [L₀]
    | succ m ih =>
      have hm_lt : m < p := hm
      have hsplit : prefSet (m + 1) = prefSet m ∪ K.filter (fun z ↦ z.1 = .path ⟨m, by omega⟩) := by
        ext z; simp only [prefSet, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun ⟨hz, hm1⟩ ↦ ?_, ?_⟩
        · rcases hz1 : z.1 with r | j | j
          · rw [hz1] at hm1; dsimp only at hm1; simp only [decide_eq_true_eq] at hm1
            by_cases hrm : r.1 < m
            · exact Or.inl ⟨hz, by simp [hrm]⟩
            · exact Or.inr ⟨hz, congrArg GLVert.path (Fin.ext (by dsimp only; omega))⟩
          · exact Or.inl ⟨hz, by simp⟩
          · rw [hz1] at hm1; simp at hm1
        · rintro (⟨hz, hm0⟩ | ⟨hz, hzm⟩)
          · refine ⟨hz, ?_⟩
            cases hz1 : z.1
            · rw [hz1] at hm0; dsimp only at hm0 ⊢; simp only [decide_eq_true_eq] at hm0 ⊢; omega
            · rfl
            · rw [hz1] at hm0; simp at hm0
          · refine ⟨hz, ?_⟩; rw [hzm]; simp
      have hdisj : Disjoint (prefSet m) (K.filter (fun z ↦ z.1 = .path ⟨m, by omega⟩)) :=
        Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
          have hz1' := (Finset.mem_filter.mp hz1).2
          have hz2' := (Finset.mem_filter.mp hz2).2
          rw [hz2'] at hz1'; dsimp only at hz1'; simp only [decide_eq_true_eq] at hz1'; omega
      have hfib := fiber_card_eq_of_mem hKfib (hpath_mem m hm_lt.le)
      have hfm : f m = a (.path ⟨m, by omega⟩) := by simp [f, show m ≤ L by omega]
      rw [hsplit, Finset.card_union_of_disjoint hdisj, ih hm_lt.le, hfib, Finset.sum_range_succ,
        ← hfm, add_assoc]
  have hf_ge1 : ∀ i : ℕ, i < p → 1 ≤ f i := fun i hi ↦ by
    obtain ⟨x, _, hx_eq⟩ := Finset.mem_image.mp (hpath_mem i hi.le)
    have hpos : 0 < a (.path ⟨i, by omega⟩) := hx_eq ▸ Nat.pos_of_ne_zero (Fin.pos x.2).ne'
    simpa [f, show i ≤ L by omega] using hpos.nat_succ_le
  have hpar : ∀ i : ℕ, i < p → f i = 1 → Even (L₀ + ∑ k ∈ Finset.range i, f k) := by
    intro i hi hfi
    rw [← hpref_card i hi.le]
    obtain ⟨x, hxK, hx_eq⟩ := Finset.mem_image.mp (hpath_mem i hi.le)
    have hai : a x.1 = 1 := by
      have hfi' : a (.path ⟨i, by omega⟩) = 1 := by simpa [f, show i ≤ L by omega] using hfi
      rw [hx_eq, hfi']
    have hx_nmem : x ∉ prefSet i := fun hx ↦ by
      have hx' := (Finset.mem_filter.mp hx).2
      rw [hx_eq] at hx'; dsimp only at hx'; simp only [decide_eq_true_eq] at hx'; omega
    have hsub : prefSet i ⊆ K.erase x := fun z hz ↦
      Finset.mem_erase.mpr ⟨fun hzx ↦ hx_nmem (hzx ▸ hz), (Finset.mem_filter.mp hz).1⟩
    have hclosed : ∀ u ∈ prefSet i, ∀ v ∈ K.erase x, H.Adj u v → v ∈ prefSet i := by
      intro u hu v hv huv
      have hvK := Finset.mem_of_mem_erase hv
      have hvx := Finset.ne_of_mem_erase hv
      have hu' := (Finset.mem_filter.mp hu).2
      have hadj : (graphGL L).Adj u.1 v.1 := (parallelGraph_adj (graphGL L) a u v).mp huv
      have hnot_x : v.1 ≠ x.1 := fun hvw ↦ by
        apply hvx
        have hax : a v.1 = 1 := hvw ▸ hai
        exact Sigma.ext hvw ((Fin.heq_ext_iff (congrArg a hvw)).mpr
          (by have hv2 := v.2.2; have hx2 := x.2.2; omega))
      refine Finset.mem_filter.mpr ⟨hvK, ?_⟩
      rcases hu1 : u.1 with r | j | j <;> rcases hv1 : v.1 with s | q | q
      · rw [hu1] at hu'; dsimp only at hu'; simp only [decide_eq_true_eq] at hu'
        rw [hu1, hv1, graphGL_adj_path_path] at hadj
        dsimp only; simp only [decide_eq_true_eq]
        by_cases hsi : s.1 = i
        · exfalso; apply hnot_x; rw [hv1, hx_eq]; exact congrArg GLVert.path (Fin.ext hsi)
        · omega
      · rfl
      · rw [hu1] at hu'; dsimp only at hu'; simp only [decide_eq_true_eq] at hu'
        rw [hu1, hv1, graphGL_adj_path_rightOuter] at hadj; omega
      · rw [hu1, hv1, graphGL_adj_leftOuter_path] at hadj
        dsimp only; simp only [decide_eq_true_eq]
        by_cases hsi : s.1 = i
        · exfalso; apply hnot_x; rw [hv1, hx_eq]; exact congrArg GLVert.path (Fin.ext hsi)
        · omega
      · rfl
      · rw [hu1, hv1] at hadj; simp at hadj
      · rw [hu1] at hu'; simp at hu'
      · rfl
      · rw [hu1] at hu'; simp at hu'
    exact even_card_of_closed_subset_erase hK hxK (hKsub hxK) hsub hclosed
  have hbound := seq_alternating_parity_bound L₀ f p hL₀_ge2 hf_ge1 hpar
  rw [← hpref_card p le_rfl] at hbound
  by_cases hR : ∃ j : Fin 2, GLVert.rightOuter j ∈ K.image Sigma.fst
  · obtain ⟨j, hj⟩ := hR
    obtain ⟨y, hyK, hy_eq⟩ := Finset.mem_image.mp hj
    obtain ⟨xp, hxpK, hxp_eq⟩ := Finset.mem_image.mp hp_mem
    have hy_nmem : y ∉ prefSet p := fun h ↦ by
      have := (Finset.mem_filter.mp h).2; rw [hy_eq] at this; simp at this
    have hxp_nmem : xp ∉ prefSet p := fun h ↦ by
      have := (Finset.mem_filter.mp h).2; rw [hxp_eq] at this
      dsimp only at this; simp only [decide_eq_true_eq] at this; omega
    have hne_yxp : y ≠ xp := fun h ↦ by
      have := (congrArg Sigma.fst h).trans hxp_eq
      rw [hy_eq] at this; cases this
    have hsub : insert y (insert xp (prefSet p)) ⊆ K :=
      Finset.insert_subset_iff.mpr ⟨hyK, Finset.insert_subset_iff.mpr
        ⟨hxpK, Finset.filter_subset _ _⟩⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hne_yxp, hy_nmem]),
      Finset.card_insert_of_notMem hxp_nmem] at hcard_le
    have hmin_pref : 2 * p + 1 ≤ (prefSet p).card := by split_ifs at hbound <;> omega
    omega
  · push Not at hR
    let Fp := K.filter fun z ↦ z.1 = .path ⟨p, by omega⟩
    have hunion : prefSet p ∪ Fp = K := by
      ext z; simp only [prefSet, Fp, Finset.mem_union, Finset.mem_filter]
      refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun hz ↦ ?_⟩
      rcases hz1 : z.1 with r | j | j
      · have hle : r.1 ≤ p := by
          have := hp_max z.1 (Finset.mem_image_of_mem _ hz)
          simpa [hz1, glCoord] using this
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inr ⟨hz, rfl⟩
        · exact Or.inl ⟨hz, by simp [hlt]⟩
      · exact Or.inl ⟨hz, by simp⟩
      · exact False.elim (hR j (hz1 ▸ Finset.mem_image_of_mem _ hz))
    have hdisj : Disjoint (prefSet p) Fp := Finset.disjoint_left.mpr fun z h1 h2 ↦ by
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rw [h2'] at h1'; dsimp only at h1'; simp only [decide_eq_true_eq] at h1'; omega
    have hK_eq : K.card = (prefSet p).card + Fp.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hFp_ge1 : 1 ≤ Fp.card := by
      obtain ⟨xp, hxpK, hxp_eq⟩ := Finset.mem_image.mp hp_mem
      exact Finset.card_pos.mpr ⟨xp, Finset.mem_filter.mpr ⟨hxpK, hxp_eq⟩⟩
    by_cases hev : Even (prefSet p).card
    · simp only [hev, ↓reduceIte] at hbound; omega
    · simp only [hev, ↓reduceIte] at hbound
      have hFp_even : Even Fp.card := by
        obtain ⟨m, hm⟩ := hKodd
        have hnot : ¬ Even (prefSet p).card := hev
        rw [Nat.not_even_iff_odd] at hnot
        obtain ⟨k₁, hk₁⟩ := hnot
        exact ⟨m - k₁, by omega⟩
      have hFp_ge2 : 2 ≤ Fp.card := by
        obtain ⟨m, hm⟩ := hFp_even; omega
      omega

private lemma comp_right_card_ge {L : ℕ} (a : GLVert L → ℕ)
    {K : Finset (Σ v : GLVert L, Fin (a v))}
    (hK : K ∈ (parallelGraph (graphGL L) a).gallaiEdmondsComps Finset.univ)
    (hKfib : ∀ x ∈ K, ∀ j : Fin (a x.1), ⟨x.1, j⟩ ∈ K)
    (hLmem : GLVert.path ⟨L, Nat.lt_succ_self L⟩ ∈ K.image Sigma.fst)
    (hR0 : GLVert.rightOuter 0 ∈ K.image Sigma.fst)
    (hR1 : GLVert.rightOuter 1 ∈ K.image Sigma.fst)
    (q : ℕ) (hqL : q ≤ L) (hq_mem : GLVert.path ⟨q, by omega⟩ ∈ K.image Sigma.fst)
    (hq_min : ∀ v ∈ K.image Sigma.fst, q ≤ glCoord L v) :
    2 * (L - q) + 3 ≤ K.card := by
  let H := parallelGraph (graphGL L) a
  obtain ⟨hCbasic, _, _, _⟩ := H.gallaiEdmondsComps_props Finset.univ
  have hKodd := (H.gallai_edmonds_structure Finset.univ).1 K hK
  have hKsub := (hCbasic K hK).2.1
  have hconnG := graphGL_induce_connected_of_comp hK
  have hpath_mem : ∀ k : ℕ, (hk1 : q ≤ k) → (hk2 : k ≤ L) →
      GLVert.path ⟨k, by omega⟩ ∈ K.image Sigma.fst := by
    intro k hk1 hk2
    obtain ⟨_, hmem⟩ := graphGL_induce_path_mem_of_ge hconnG hLmem hq_mem k
      (by simpa [glCoord] using hk1) hk2
    exact Finset.mem_coe.mp hmem
  let suffSet : ℕ → Finset (Σ v : GLVert L, Fin (a v)) := fun m ↦
    K.filter fun z ↦ (match z.1 with
      | .rightOuter _ => true
      | .path r => decide (L - m < r.1)
      | .leftOuter _ => false) = true
  let R₀ : ℕ := (suffSet 0).card
  let g : ℕ → ℕ := fun k ↦ if hk : k ≤ L then a (.path ⟨L - k, by omega⟩) else 0
  have hR₀_ge2 : 2 ≤ R₀ := by
    obtain ⟨x0, hx0K, hx0_eq⟩ := Finset.mem_image.mp hR0
    obtain ⟨x1, hx1K, hx1_eq⟩ := Finset.mem_image.mp hR1
    have hx0_in : x0 ∈ suffSet 0 := by simp [suffSet, hx0K, hx0_eq]
    have hx1_in : x1 ∈ suffSet 0 := by simp [suffSet, hx1K, hx1_eq]
    have hne : x0 ≠ x1 := fun h ↦ by
      have := (congrArg Sigma.fst h).trans hx1_eq
      rw [hx0_eq] at this; exact absurd (GLVert.rightOuter.inj this) (by decide)
    exact Finset.one_lt_card.mpr ⟨x0, hx0_in, x1, hx1_in, hne⟩ |>.nat_succ_le
  have hsuff_card : ∀ m : ℕ, m ≤ L - q →
      (suffSet m).card = R₀ + ∑ k ∈ Finset.range m, g k := by
    intro m hm
    induction m with
    | zero => simp [R₀]
    | succ m ih =>
      have hm_lt : m < L - q := hm
      have hsplit : suffSet (m + 1) =
          suffSet m ∪ K.filter (fun z ↦ z.1 = .path ⟨L - m, by omega⟩) := by
        ext z; simp only [suffSet, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun ⟨hz, hm1⟩ ↦ ?_, ?_⟩
        · rcases hz1 : z.1 with r | j | j
          · rw [hz1] at hm1; dsimp only at hm1; simp only [decide_eq_true_eq] at hm1
            by_cases hrm : L - m < r.1
            · exact Or.inl ⟨hz, by simp [hrm]⟩
            · exact Or.inr ⟨hz, congrArg GLVert.path (Fin.ext (by dsimp only; omega))⟩
          · rw [hz1] at hm1; simp at hm1
          · exact Or.inl ⟨hz, by simp⟩
        · rintro (⟨hz, hm0⟩ | ⟨hz, hzm⟩)
          · refine ⟨hz, ?_⟩
            cases hz1 : z.1
            · rw [hz1] at hm0; dsimp only at hm0 ⊢; simp only [decide_eq_true_eq] at hm0 ⊢; omega
            · rw [hz1] at hm0; simp at hm0
            · rfl
          · refine ⟨hz, ?_⟩; rw [hzm]; dsimp only; simp only [decide_eq_true_eq]; omega
      have hdisj : Disjoint (suffSet m) (K.filter (fun z ↦ z.1 = .path ⟨L - m, by omega⟩)) :=
        Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
          have hz1' := (Finset.mem_filter.mp hz1).2
          have hz2' := (Finset.mem_filter.mp hz2).2
          rw [hz2'] at hz1'; dsimp only at hz1'; simp only [decide_eq_true_eq] at hz1'; omega
      have hfib := fiber_card_eq_of_mem hKfib (hpath_mem (L - m) (by omega) (by omega))
      have hgm : g m = a (.path ⟨L - m, by omega⟩) := by simp [g, show m ≤ L by omega]
      rw [hsplit, Finset.card_union_of_disjoint hdisj, ih hm_lt.le, hfib, Finset.sum_range_succ,
        ← hgm, add_assoc]
  have hg_ge1 : ∀ i : ℕ, i < L - q → 1 ≤ g i := fun i hi ↦ by
    obtain ⟨x, _, hx_eq⟩ := Finset.mem_image.mp (hpath_mem (L - i) (by omega) (by omega))
    have hpos : 0 < a (.path ⟨L - i, by omega⟩) := hx_eq ▸ Nat.pos_of_ne_zero (Fin.pos x.2).ne'
    simpa [g, show i ≤ L by omega] using hpos.nat_succ_le
  have hpar : ∀ i : ℕ, i < L - q → g i = 1 → Even (R₀ + ∑ k ∈ Finset.range i, g k) := by
    intro i hi hgi
    rw [← hsuff_card i hi.le]
    obtain ⟨x, hxK, hx_eq⟩ := Finset.mem_image.mp (hpath_mem (L - i) (by omega) (by omega))
    have hai : a x.1 = 1 := by
      have hgi' : a (.path ⟨L - i, by omega⟩) = 1 := by simpa [g, show i ≤ L by omega] using hgi
      rw [hx_eq, hgi']
    have hx_nmem : x ∉ suffSet i := fun hx ↦ by
      have hx' := (Finset.mem_filter.mp hx).2
      rw [hx_eq] at hx'; dsimp only at hx'; simp only [decide_eq_true_eq] at hx'; omega
    have hsub : suffSet i ⊆ K.erase x := fun z hz ↦
      Finset.mem_erase.mpr ⟨fun hzx ↦ hx_nmem (hzx ▸ hz), (Finset.mem_filter.mp hz).1⟩
    have hclosed : ∀ u ∈ suffSet i, ∀ v ∈ K.erase x, H.Adj u v → v ∈ suffSet i := by
      intro u hu v hv huv
      have hvK := Finset.mem_of_mem_erase hv
      have hvx := Finset.ne_of_mem_erase hv
      have hu' := (Finset.mem_filter.mp hu).2
      have hadj : (graphGL L).Adj u.1 v.1 := (parallelGraph_adj (graphGL L) a u v).mp huv
      have hnot_x : v.1 ≠ x.1 := fun hvw ↦ by
        apply hvx
        have hax : a v.1 = 1 := hvw ▸ hai
        exact Sigma.ext hvw ((Fin.heq_ext_iff (congrArg a hvw)).mpr
          (by have hv2 := v.2.2; have hx2 := x.2.2; omega))
      refine Finset.mem_filter.mpr ⟨hvK, ?_⟩
      rcases hu1 : u.1 with r | j | j <;> rcases hv1 : v.1 with s | q' | q'
      · rw [hu1] at hu'; dsimp only at hu'; simp only [decide_eq_true_eq] at hu'
        rw [hu1, hv1, graphGL_adj_path_path] at hadj
        dsimp only; simp only [decide_eq_true_eq]
        by_cases hsi : s.1 = L - i
        · exfalso; apply hnot_x; rw [hv1, hx_eq]; exact congrArg GLVert.path (Fin.ext hsi)
        · omega
      · rw [hu1] at hu'; dsimp only at hu'; simp only [decide_eq_true_eq] at hu'
        rw [hu1, hv1, graphGL_adj_path_leftOuter] at hadj; omega
      · rfl
      · rw [hu1] at hu'; simp at hu'
      · rw [hu1] at hu'; simp at hu'
      · rfl
      · rw [hu1, hv1, graphGL_adj_rightOuter_path] at hadj
        dsimp only; simp only [decide_eq_true_eq]
        by_cases hsi : s.1 = L - i
        · exfalso; apply hnot_x; rw [hv1, hx_eq]; exact congrArg GLVert.path (Fin.ext hsi)
        · omega
      · rw [hu1, hv1] at hadj; simp at hadj
      · rfl
    exact even_card_of_closed_subset_erase hK hxK (hKsub hxK) hsub hclosed
  have hbound := seq_alternating_parity_bound R₀ g (L - q) hR₀_ge2 hg_ge1 hpar
  rw [← hsuff_card (L - q) le_rfl] at hbound
  by_cases hL_out : ∃ j : Fin 2, GLVert.leftOuter j ∈ K.image Sigma.fst
  · obtain ⟨j, hj⟩ := hL_out
    obtain ⟨y, hyK, hy_eq⟩ := Finset.mem_image.mp hj
    obtain ⟨xq, hxqK, hxq_eq⟩ := Finset.mem_image.mp hq_mem
    have hy_nmem : y ∉ suffSet (L - q) := fun h ↦ by
      have := (Finset.mem_filter.mp h).2; rw [hy_eq] at this; simp at this
    have hxq_nmem : xq ∉ suffSet (L - q) := fun h ↦ by
      have := (Finset.mem_filter.mp h).2; rw [hxq_eq] at this
      dsimp only at this; simp only [decide_eq_true_eq] at this; omega
    have hne_yxq : y ≠ xq := fun h ↦ by
      have := (congrArg Sigma.fst h).trans hxq_eq
      rw [hy_eq] at this; cases this
    have hsub : insert y (insert xq (suffSet (L - q))) ⊆ K :=
      Finset.insert_subset_iff.mpr ⟨hyK, Finset.insert_subset_iff.mpr
        ⟨hxqK, Finset.filter_subset _ _⟩⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hne_yxq, hy_nmem]),
      Finset.card_insert_of_notMem hxq_nmem] at hcard_le
    have hmin_suff : 2 * (L - q) + 1 ≤ (suffSet (L - q)).card := by
      split_ifs at hbound <;> omega
    omega
  · push Not at hL_out
    let Fq := K.filter fun z ↦ z.1 = .path ⟨q, by omega⟩
    have hunion : suffSet (L - q) ∪ Fq = K := by
      ext z; simp only [suffSet, Fq, Finset.mem_union, Finset.mem_filter]
      refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun hz ↦ ?_⟩
      rcases hz1 : z.1 with r | j | j
      · have hle : q ≤ r.1 := by
          have := hq_min z.1 (Finset.mem_image_of_mem _ hz)
          simpa [hz1, glCoord] using this
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inr ⟨hz, rfl⟩
        · exact Or.inl ⟨hz, by simp only [decide_eq_true_eq]; omega⟩
      · exact False.elim (hL_out j (hz1 ▸ Finset.mem_image_of_mem _ hz))
      · exact Or.inl ⟨hz, by simp⟩
    have hdisj : Disjoint (suffSet (L - q)) Fq := Finset.disjoint_left.mpr fun z h1 h2 ↦ by
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rw [h2'] at h1'; dsimp only at h1'; simp only [decide_eq_true_eq] at h1'; omega
    have hK_eq : K.card = (suffSet (L - q)).card + Fq.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hFq_ge1 : 1 ≤ Fq.card := by
      obtain ⟨xq, hxqK, hxq_eq⟩ := Finset.mem_image.mp hq_mem
      exact Finset.card_pos.mpr ⟨xq, Finset.mem_filter.mpr ⟨hxqK, hxq_eq⟩⟩
    by_cases hev : Even (suffSet (L - q)).card
    · simp only [hev, ↓reduceIte] at hbound; omega
    · simp only [hev, ↓reduceIte] at hbound
      have hFq_even : Even Fq.card := by
        obtain ⟨m, hm⟩ := hKodd
        have hnot : ¬ Even (suffSet (L - q)).card := hev
        rw [Nat.not_even_iff_odd] at hnot
        obtain ⟨k₁, hk₁⟩ := hnot
        exact ⟨m - k₁, by omega⟩
      have hFq_ge2 : 2 ≤ Fq.card := by
        obtain ⟨m, hm⟩ := hFq_even; omega
      omega

/-- Lower bound for `\iota_{\mathrm{ord}}(G_L)`: for `L ≥ 3`,
`L ≤ ordinaryMaximalIndex (graphGL L)`. -/
theorem lem_sGL_lower {k : Type*} [Field k] {L : ℕ} (hL : 3 ≤ L) :
    L ≤ ordinaryMaximalIndex (k := k) (graphGL L) := by
  refine le_ordinaryMaximalIndex ⟨L, by omega, graphGL_pow_mem_associatedPrimes hL⟩ ?_
  intro t ht hass
  obtain ⟨a, _, hcol⟩ := ((isMonomialIdeal_edgeIdeal (R := k) (graphGL L)).pow t
    |>.isAssociatedPrime_idealOfVars_iff).mp hass
  have ha_not := monomial_notMem_of_colon_eq_gl hcol
  have ha_mul := mul_X_mem_of_colon_eq_gl hcol
  let H := parallelGraph (graphGL L) a
  have hH_lt : H.matchingNumber < t := by
    by_contra! hge
    exact ha_not ((mem_edgeIdeal_pow_iff_le_matchingNumber (graphGL L) t a).mpr hge)
  have hmax_le : H.maxMatchedOn Finset.univ + 2 ≤ 2 * t := by
    rw [← two_mul_matchingNumber_eq_maxMatchedOn H]; omega
  let S : Finset (Σ v : GLVert L, Fin (a v)) := Finset.univ
  let D := H.gallaiEdmondsD S
  let A := H.gallaiEdmondsA S
  let Comps := H.gallaiEdmondsComps S
  obtain ⟨hCbasic, hCclosed, hCdisj, hCun⟩ := H.gallaiEdmondsComps_props S
  obtain ⟨_, hstruc⟩ := H.gallai_edmonds_structure S
  have hdom : ∀ w : GLVert L, ∃ u : GLVert L, (graphGL L).Adj w u ∧
      ∃ i : Fin (a u), ⟨u, i⟩ ∈ D := fun w ↦ by
    have hge : t ≤ (parallelGraph (graphGL L) ⇑(a + Finsupp.single w (1 : ℕ) :
        GLVert L →₀ ℕ)).matchingNumber :=
      (mem_edgeIdeal_pow_iff_le_matchingNumber (graphGL L) t _).mp (ha_mul w)
    exact exists_adj_mem_gallaiEdmondsD_of_lt (hH_lt.trans_le hge)
  have hK_ge2 : ∀ K ∈ Comps, 2 ≤ K.card := fun K hK ↦ by
    obtain ⟨x, hxK⟩ := (hCbasic K hK).1
    obtain ⟨u, hadj, j, hjD⟩ := hdom x.1
    have hadH : H.Adj x ⟨u, j⟩ := (parallelGraph_adj (graphGL L) a x ⟨u, j⟩).mpr hadj
    have hjK : ⟨u, j⟩ ∈ K := hCclosed K hK x hxK ⟨u, j⟩ hjD hadH
    have hne : x ≠ ⟨u, j⟩ := H.ne_of_adj hadH
    exact Finset.one_lt_card.mpr ⟨x, hxK, ⟨u, j⟩, hjK, hne⟩ |>.nat_succ_le
  have hKfib : ∀ K ∈ Comps, ∀ x ∈ K, ∀ j : Fin (a x.1), ⟨x.1, j⟩ ∈ K := by
    intro K hK x hxK j
    have hge2 := hK_ge2 K hK
    have hx_ne : ∃ y ∈ K, x ≠ y := by
      by_contra! hall
      have hsub : K ⊆ {x} := fun y hy ↦ Finset.mem_singleton.mpr (hall y hy).symm
      have := Finset.card_le_card hsub; simp at this; omega
    obtain ⟨y, hyK, hxy⟩ := hx_ne
    obtain ⟨w⟩ := (hCbasic K hK).2.2 ⟨x, hxK⟩ ⟨y, hyK⟩
    obtain ⟨z, hzK, hxz⟩ : ∃ z ∈ K, H.Adj x z := by
      cases w with
      | nil => exact False.elim (hxy rfl)
      | @cons _ z _ hadj _ => exact ⟨z.1, z.2, hadj⟩
    have hxD := (hCbasic K hK).2.1 hxK
    have hxjD : ⟨x.1, j⟩ ∈ D := parallelGraph_mem_gallaiEdmondsD_swap hxD
    have hadj_j : H.Adj z ⟨x.1, j⟩ :=
      (parallelGraph_adj (graphGL L) a z ⟨x.1, j⟩).mpr
        ((parallelGraph_adj (graphGL L) a x z).mp hxz).symm
    exact hCclosed K hK z hzK ⟨x.1, j⟩ hxjD hadj_j
  have hK_tri : ∀ K ∈ Comps,
      (GLVert.path 0 ∈ K.image Sigma.fst ∧
        GLVert.leftOuter 0 ∈ K.image Sigma.fst ∧
        GLVert.leftOuter 1 ∈ K.image Sigma.fst) ∨
      (GLVert.path ⟨L, Nat.lt_succ_self L⟩ ∈ K.image Sigma.fst ∧
        GLVert.rightOuter 0 ∈ K.image Sigma.fst ∧
        GLVert.rightOuter 1 ∈ K.image Sigma.fst) := fun K hK ↦ by
    have hnb := component_not_isBipartite hK (hK_ge2 K hK)
    have htri := exists_triangle_of_not_isBipartite_graphGL_induce hnb
    simpa using htri
  have hK_disjV : ∀ K₁ ∈ Comps, ∀ K₂ ∈ Comps, K₁ ≠ K₂ →
      Disjoint (K₁.image Sigma.fst) (K₂.image Sigma.fst) := fun K₁ hK₁ K₂ hK₂ hne ↦
    Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨x₂, hx₂, hx_eq⟩ := Finset.mem_image.mp hv2
      have hx_in : x₁ ∈ K₂ := by
        let i₁ : Fin (a x₂.1) := ⟨x₁.2.1, by rw [hx_eq]; exact x₁.2.2⟩
        have hx1' : (⟨x₂.1, i₁⟩ : Σ w : GLVert L, Fin (a w)) ∈ K₂ :=
          hKfib K₂ hK₂ x₂ hx₂ i₁
        have heq : (⟨x₂.1, i₁⟩ : Σ w : GLVert L, Fin (a w)) = x₁ :=
          Sigma.ext hx_eq ((Fin.heq_ext_iff (congrArg a hx_eq)).mpr rfl)
        exact heq ▸ hx1'
      exact Finset.disjoint_left.mp (hCdisj hK₁ hK₂ hne) hx₁ hx_in
  have hK_noEdge : ∀ K₁ ∈ Comps, ∀ K₂ ∈ Comps, K₁ ≠ K₂ →
      ∀ u ∈ K₁.image Sigma.fst, ∀ v ∈ K₂.image Sigma.fst, ¬ (graphGL L).Adj u v :=
    fun K₁ hK₁ K₂ hK₂ hne u hu v hv hadj ↦ by
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hv
      have hx₂D : x₂ ∈ D := (hCbasic K₂ hK₂).2.1 hx₂
      have hx₂K₁ : x₂ ∈ K₁ := hCclosed K₁ hK₁ x₁ hx₁ x₂ hx₂D
        ((parallelGraph_adj (graphGL L) a x₁ x₂).mpr hadj)
      exact Finset.disjoint_left.mp (hCdisj hK₁ hK₂ hne) hx₂K₁ hx₂
  change Comps.biUnion id = D at hCun
  have hComps_ge1 : 1 ≤ Comps.card := by
    obtain ⟨u, _, j, hjD⟩ := hdom (.path 0)
    rw [← hCun] at hjD
    obtain ⟨K, hK, _⟩ := Finset.mem_biUnion.mp hjD
    exact Finset.card_pos.mpr ⟨K, hK⟩
  have hComps_le2 : Comps.card ≤ 2 := by
    let tag : Finset (Σ v : GLVert L, Fin (a v)) → Fin 2 := fun K ↦
      if GLVert.path 0 ∈ K.image Sigma.fst then 0 else 1
    have hinj : Set.InjOn tag (Comps : Set _) := fun K₁ hK₁ K₂ hK₂ heq ↦ by
      by_contra hne
      rcases hK_tri K₁ hK₁ with h1L | h1R <;> rcases hK_tri K₂ hK₂ with h2L | h2R
      · exact Finset.disjoint_left.mp (hK_disjV K₁ hK₁ K₂ hK₂ hne) h1L.1 h2L.1
      · have h1 : tag K₁ = 0 := by simp only [tag, h1L.1, ↓reduceIte]
        have h0_not : GLVert.path 0 ∉ K₂.image Sigma.fst := fun h02 ↦
          Finset.disjoint_left.mp (hK_disjV K₁ hK₁ K₂ hK₂ hne) h1L.1 h02
        have h2 : tag K₂ = 1 := by simp only [tag, h0_not, ↓reduceIte]
        rw [h1, h2] at heq; cases heq
      · have h0_not : GLVert.path 0 ∉ K₁.image Sigma.fst := fun h01 ↦
          Finset.disjoint_left.mp (hK_disjV K₁ hK₁ K₂ hK₂ hne) h01 h2L.1
        have h1 : tag K₁ = 1 := by simp only [tag, h0_not, ↓reduceIte]
        have h2 : tag K₂ = 0 := by simp only [tag, h2L.1, ↓reduceIte]
        rw [h1, h2] at heq; cases heq
      · exact Finset.disjoint_left.mp (hK_disjV K₁ hK₁ K₂ hK₂ hne) h1R.1 h2R.1
    calc Comps.card = (Comps.image tag).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ _
      _ = 2 := Fintype.card_fin 2
  have hS_ge_DA : D.card + A.card ≤ S.card := by
    rw [← Finset.card_union_of_disjoint (H.disjoint_gallaiEdmondsD_gallaiEdmondsA S)]
    exact Finset.card_le_card (Finset.union_subset (H.gallaiEdmondsD_subset S)
      (H.gallaiEdmondsA_subset S))
  change S.card + A.card = H.maxMatchedOn S + Comps.card at hstruc
  change H.maxMatchedOn S + 2 ≤ 2 * t at hmax_le
  have hD_le_max : D.card ≤ H.maxMatchedOn S + Comps.card := by omega
  rcases Nat.lt_or_eq_of_le hComps_le2 with h1_or | hC2
  · have hC1 : Comps.card = 1 := by omega
    obtain ⟨K, hK⟩ := Finset.card_eq_one.mp hC1
    have hKm : K ∈ Comps := hK ▸ Finset.mem_singleton_self K
    have hKD : K = D := by rw [← hCun, hK, Finset.singleton_biUnion]; rfl
    have hK_ge : 2 * L + 3 ≤ K.card := by
      rcases hK_tri K hKm with ⟨h0, hL0, hL1⟩ | ⟨hLmem, hR0, hR1⟩
      · obtain ⟨u, hadj, j, hjD⟩ := hdom (.rightOuter 0)
        have huK : u ∈ K.image Sigma.fst := by
          rw [← hKD] at hjD
          exact Finset.mem_image.mpr ⟨⟨u, j⟩, hjD, rfl⟩
        have huL : glCoord L u = L := by
          rcases u with i | q | q
          · simp only [graphGL_adj_rightOuter_path] at hadj; simp [glCoord, hadj]
          · simp at hadj
          · simp [glCoord]
        have hconnG := graphGL_induce_connected_of_comp hKm
        obtain ⟨_, hLp_coe⟩ := graphGL_induce_path_mem_of_le hconnG h0 huK L (by omega)
        exact comp_left_card_ge a hKm (hKfib K hKm) h0 hL0 hL1 L le_rfl
          (Finset.mem_coe.mp hLp_coe) (fun v _ ↦ glCoord_le_L v)
      · obtain ⟨u, hadj, j, hjD⟩ := hdom (.leftOuter 0)
        have huK : u ∈ K.image Sigma.fst := by
          rw [← hKD] at hjD
          exact Finset.mem_image.mpr ⟨⟨u, j⟩, hjD, rfl⟩
        have hu0 : glCoord L u = 0 := by
          rcases u with i | q | q
          · simp only [graphGL_adj_leftOuter_path] at hadj; simp [glCoord, hadj]
          · simp [glCoord]
          · simp at hadj
        have hconnG := graphGL_induce_connected_of_comp hKm
        obtain ⟨_, h0p_coe⟩ := graphGL_induce_path_mem_of_ge hconnG hLmem huK 0
          (by omega) (Nat.zero_le L)
        simpa using comp_right_card_ge a hKm (hKfib K hKm) hLmem hR0 hR1 0 (Nat.zero_le L)
          (Finset.mem_coe.mp h0p_coe) (fun v _ ↦ Nat.zero_le _)
    have : D.card = K.card := by rw [hKD]
    omega
  · obtain ⟨K₁, K₂, hne, hCeq⟩ := Finset.card_eq_two.mp hC2
    have hK₁m : K₁ ∈ Comps := hCeq ▸ Finset.mem_insert_self _ _
    have hK₂m : K₂ ∈ Comps := hCeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have htri1 := hK_tri K₁ hK₁m
    have htri2 := hK_tri K₂ hK₂m
    suffices hpair : ∀ (KL KR : Finset (Σ v : GLVert L, Fin (a v))),
        KL ∈ Comps → KR ∈ Comps → KL ≠ KR →
        Comps = {KL, KR} →
        (GLVert.path 0 ∈ KL.image Sigma.fst ∧
          GLVert.leftOuter 0 ∈ KL.image Sigma.fst ∧
          GLVert.leftOuter 1 ∈ KL.image Sigma.fst) →
        (GLVert.path ⟨L, Nat.lt_succ_self L⟩ ∈ KR.image Sigma.fst ∧
          GLVert.rightOuter 0 ∈ KR.image Sigma.fst ∧
          GLVert.rightOuter 1 ∈ KR.image Sigma.fst) →
        2 * L ≤ KL.card + KR.card by
      have hD_eq : D.card = K₁.card + K₂.card := by
        rw [← hCun, hCeq, Finset.biUnion_insert, Finset.singleton_biUnion]
        simp only [id_eq]
        exact Finset.card_union_of_disjoint (hCdisj hK₁m hK₂m hne)
      rcases htri1 with h1L | h1R <;> rcases htri2 with h2L | h2R
      · exact False.elim (Finset.disjoint_left.mp (hK_disjV K₁ hK₁m K₂ hK₂m hne) h1L.1 h2L.1)
      · have := hpair K₁ K₂ hK₁m hK₂m hne hCeq h1L h2R; omega
      · have hCeq' : Comps = {K₂, K₁} := by rw [hCeq, Finset.pair_comm]
        have := hpair K₂ K₁ hK₂m hK₁m hne.symm hCeq' h2L h1R; omega
      · exact False.elim (Finset.disjoint_left.mp (hK_disjV K₁ hK₁m K₂ hK₂m hne) h1R.1 h2R.1)
    intro KL KR hKL hKR hneLR hCLR ⟨h0L, hL0L, hL1L⟩ ⟨hLmemR, hR0R, hR1R⟩
    let p : ℕ := (KL.image Sigma.fst).sup (glCoord L)
    let q : ℕ := ((KR.image Sigma.fst).image (glCoord L)).min'
      (Finset.image_nonempty.mpr ⟨_, hLmemR⟩)
    have hp_max : ∀ v ∈ KL.image Sigma.fst, glCoord L v ≤ p :=
      fun v hv ↦ Finset.le_sup hv
    have hp_mem_and_le : p ≤ L ∧ ∃ hp : p < L + 1, GLVert.path ⟨p, hp⟩ ∈ KL.image Sigma.fst := by
      obtain ⟨v, hv, hvp⟩ := Finset.exists_mem_eq_sup (KL.image Sigma.fst) ⟨_, h0L⟩ (glCoord L)
      have hvL : glCoord L v ≤ L := glCoord_le_L v
      have hpL : p ≤ L := by dsimp only [p]; rw [hvp]; exact hvL
      have hconnL := graphGL_induce_connected_of_comp hKL
      obtain ⟨hp, hmem⟩ := graphGL_induce_path_mem_of_le hconnL h0L hv p hvp.le
      exact ⟨hpL, hp, Finset.mem_coe.mp hmem⟩
    obtain ⟨hpL, _, hp_mem⟩ := hp_mem_and_le
    have hq_min : ∀ v ∈ KR.image Sigma.fst, q ≤ glCoord L v := fun v hv ↦
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv)
    have hq_mem_and_le : q ≤ L ∧ ∃ hq : q < L + 1, GLVert.path ⟨q, hq⟩ ∈ KR.image Sigma.fst := by
      have hq_in : q ∈ (KR.image Sigma.fst).image (glCoord L) :=
        Finset.min'_mem ((KR.image Sigma.fst).image (glCoord L))
          (Finset.image_nonempty.mpr ⟨_, hLmemR⟩)
      obtain ⟨v, hv, hvc⟩ := Finset.mem_image.mp hq_in
      have hvL : glCoord L v ≤ L := glCoord_le_L v
      have hqL : q ≤ L := hvc ▸ hvL
      have hconnR := graphGL_induce_connected_of_comp hKR
      obtain ⟨hq, hmem⟩ := graphGL_induce_path_mem_of_ge hconnR hLmemR hv q hvc.le hqL
      exact ⟨hqL, hq, Finset.mem_coe.mp hmem⟩
    obtain ⟨hqL, _, hq_mem⟩ := hq_mem_and_le
    have hp_lt_q : p < q := by
      by_contra! hqp
      have hconnR := graphGL_induce_connected_of_comp hKR
      obtain ⟨_, hmem⟩ := graphGL_induce_path_mem_of_ge hconnR hLmemR hq_mem p
        (by simpa [glCoord] using hqp) hpL
      exact Finset.disjoint_left.mp (hK_disjV KL hKL KR hKR hneLR) hp_mem (Finset.mem_coe.mp hmem)
    have hp_no_adj : p + 2 ≤ q := by
      by_contra! hlt
      have hqp1 : q = p + 1 := by omega
      have hadj : (graphGL L).Adj (.path ⟨p, by omega⟩) (.path ⟨q, by omega⟩) :=
        (graphGL_adj_path_path L _ _).mpr (Or.inl (by dsimp; omega))
      exact hK_noEdge KL hKL KR hKR hneLR _ hp_mem _ hq_mem hadj
    have hq_le_p3 : q ≤ p + 3 := by
      by_contra! hgt
      obtain ⟨u, hadj, j, hjD⟩ := hdom (.path ⟨p + 2, by omega⟩)
      rw [← hCun, hCLR, Finset.biUnion_insert, Finset.singleton_biUnion] at hjD
      simp only [id_eq, Finset.mem_union] at hjD
      have hu_eq : u = .path ⟨p + 1, by omega⟩ ∨ u = .path ⟨p + 3, by omega⟩ := by
        rcases u with i | r | r
        · rw [graphGL_adj_path_path] at hadj
          dsimp only at hadj
          rcases hadj with h | h
          · right; exact congrArg GLVert.path (Fin.ext (by dsimp only; omega))
          · left; exact congrArg GLVert.path (Fin.ext (by dsimp only; omega))
        · rw [graphGL_adj_path_leftOuter] at hadj; dsimp only at hadj; omega
        · rw [graphGL_adj_path_rightOuter] at hadj; dsimp only at hadj; omega
      rcases hjD with hjL | hjR
      · have hle := hp_max u (Finset.mem_image.mpr ⟨⟨u, j⟩, hjL, rfl⟩)
        rcases hu_eq with rfl | rfl <;> simp [glCoord] at hle
      · have hge := hq_min u (Finset.mem_image.mpr ⟨⟨u, j⟩, hjR, rfl⟩)
        rcases hu_eq with rfl | rfl <;> simp [glCoord] at hge <;> omega
    have hKL_ge := comp_left_card_ge a hKL (hKfib KL hKL) h0L hL0L hL1L p hpL hp_mem hp_max
    have hKR_ge := comp_right_card_ge a hKR (hKfib KR hKR) hLmemR hR0R hR1R q hqL hq_mem hq_min
    omega

/-- Exact value of `\iota_{\mathrm{ord}}(G_L)`: for `L ≥ 3`,
`ordinaryMaximalIndex (graphGL L) = L`. -/
theorem lem_sGL {k : Type*} [Field k] {L : ℕ} (hL : 3 ≤ L) :
    ordinaryMaximalIndex (k := k) (graphGL L) = L :=
  le_antisymm (lem_sGL_upper hL) (lem_sGL_lower hL)

end OrdinaryIndexGLLower

end Papers.arxiv_2610_31901
