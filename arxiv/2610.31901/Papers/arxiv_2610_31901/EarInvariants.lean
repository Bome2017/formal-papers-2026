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

public import Papers.arxiv_2610_31901.EarDecomposition

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Finset.Card

/-!
# Generalized Ear Invariants `φ*`, `μ*`, and the Two-Triangle-Path Family `G_L` (`arXiv:2610.31901`)

This module defines the Lam–Trung generalized ear decomposition invariants `\varphi^*` and `\mu^*`,
defines the graph family `graphGL L` (`G_L`, two triangles joined by a path of length `L`), proves
connectedness of `graphGL L`, and computes `\varphi^*(G_L) = L` and
`\mu^*(G_L) = L + 2` for `L ≥ 3`.

## Main declarations

- `phiStar`, `muStar`: generalized ear invariants `\varphi^*(G)` and `\mu^*(G)`.
- `GLVert`, `graphGL`: vertex type and graph `G_L` on `L + 5` vertices.
- `graphGL_connected`: connectedness of `graphGL L`.
- `lem_phi_GL`, `muStar_graphGL`: `phiStar (graphGL L) = L` and `muStar (graphGL L) = L + 2`
  for `L ≥ 3`.

## Source correspondence

Formalizes Section 3 (`VnumberIntegralClosures.tex:367-373, 426-461, 489-495, 518-520`) of
`VnumberIntegralClosures.tex` (`arXiv:2610.31901`):
- Definition of `\varphi^*` and `\mu^*` (`367-373`): `phiStar`, `muStar`.
- Definition of `G_L` and Figure 1 (`426-461`): `GLVert`, `graphGL`.
- `\label{lem_phi_GL}` (`489-495`): `lem_phi_GL`.
- `\mu^*(G_L) = L + 2` (`518-520`): `muStar_graphGL`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_31901

open MvPolynomial SimpleGraph

/-! ### 1. Generalized Ear Invariants `φ*` and `μ*` -/

section EarInvariants

variable {V : Type*}

/-- Component-wise minimum number of even-length walks in an odd-beginning generalized ear
decomposition of `G.induce C.supp`. -/
noncomputable def compPhiStar (G : SimpleGraph V) (C : G.ConnectedComponent) : ℕ :=
  sInf {n : ℕ | ∃ E : GeneralizedEarDecomposition (G.induce C.supp),
    E.IsOddBeginning ∧ E.evenWalkCount = n}

/-- Definitional unfolding of `compPhiStar`. -/
theorem compPhiStar_def (G : SimpleGraph V) (C : G.ConnectedComponent) :
    compPhiStar G C = sInf {n : ℕ | ∃ E : GeneralizedEarDecomposition (G.induce C.supp),
      E.IsOddBeginning ∧ E.evenWalkCount = n} := by
  rw [compPhiStar]

/-- The Lam–Trung ear-decomposition invariant `\varphi^*(G)`, defined as the sum over connected
components of the minimum number of even-length walks in an odd-beginning generalized ear
decomposition of each component. -/
noncomputable def phiStar (G : SimpleGraph V) : ℕ :=
  ∑ᶠ C : G.ConnectedComponent, compPhiStar G C

/-- Definitional unfolding of `phiStar`. -/
theorem phiStar_def (G : SimpleGraph V) :
    phiStar G = ∑ᶠ C : G.ConnectedComponent, compPhiStar G C := by
  rw [phiStar]

/-- The Lam–Trung invariant `\mu^*(G) = (\varphi^*(G) + |V(G)| - c(G)) / 2`. -/
noncomputable def muStar (G : SimpleGraph V) : ℕ :=
  (phiStar G + Nat.card V - Nat.card G.ConnectedComponent) / 2

/-- Definitional unfolding of `muStar`. -/
theorem muStar_def (G : SimpleGraph V) :
    muStar G = (phiStar G + Nat.card V - Nat.card G.ConnectedComponent) / 2 := by
  rw [muStar]

private lemma list_dropLast_map {α β : Type*} (f : α → β) (l : List α) :
    (l.map f).dropLast = l.dropLast.map f :=
  (List.map_dropLast).symm

private lemma list_tail_map {α β : Type*} (f : α → β) (l : List α) :
    (l.map f).tail = l.tail.map f := by
  cases l <;> rfl

private lemma walk_not_nil_map {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {a b : V} {w : G.Walk a b} (hw : ¬ w.Nil) : ¬ (w.map f).Nil := by
  intro h
  have hlen : (w.map f).length = 0 := Walk.length_eq_zero_iff.mpr h
  rw [Walk.length_map, Walk.length_eq_zero_iff] at hlen
  exact hw hlen

private def mapEarIso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (E : GeneralizedEarDecomposition G) : GeneralizedEarDecomposition H where
  base := e E.base
  firstWalk := E.firstWalk.map e.toHom
  firstWalk_not_nil := walk_not_nil_map e.toHom E.firstWalk_not_nil
  rest := E.rest.map fun w ↦ ⟨e w.1, e w.2.1, w.2.2.map e.toHom⟩
  rest_not_nil := by
    rintro w hw
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
    exact walk_not_nil_map e.toHom (E.rest_not_nil w₀ hw₀)
  endpoints_earlier := fun i ↦ by
    have hi_len : i.1 < E.rest.length := by simpa using i.2
    have hget : (E.rest.map fun w : Σ a b : V, G.Walk a b ↦
          (⟨e w.1, e w.2.1, w.2.2.map e.toHom⟩ : Σ a b : W, H.Walk a b))[i] =
        ⟨e (E.rest[i.1]'hi_len).1, e (E.rest[i.1]'hi_len).2.1,
          (E.rest[i.1]'hi_len).2.2.map e.toHom⟩ := List.getElem_map ..
    have hend := E.endpoints_earlier ⟨i.1, hi_len⟩
    refine ⟨?_, ?_⟩
    · rcases hend.1 with h1 | ⟨j, hj⟩
      · left; rw [hget, Walk.support_map]
        exact List.mem_map.mpr ⟨_, h1, rfl⟩
      · right
        have hj_get : (E.rest.map fun w : Σ a b : V, G.Walk a b ↦
              (⟨e w.1, e w.2.1, w.2.2.map e.toHom⟩ :
                Σ a b : W, H.Walk a b))[(⟨j.1, j.2⟩ : Fin i).1]'(Nat.lt_trans j.2 i.2) =
            ⟨e (E.rest[j.1]'(Nat.lt_trans j.2 hi_len)).1,
              e (E.rest[j.1]'(Nat.lt_trans j.2 hi_len)).2.1,
              (E.rest[j.1]'(Nat.lt_trans j.2 hi_len)).2.2.map e.toHom⟩ := List.getElem_map ..
        refine ⟨⟨j.1, j.2⟩, ?_⟩
        rw [hget, hj_get, Walk.support_map]
        exact List.mem_map.mpr ⟨_, hj, rfl⟩
    · rcases hend.2 with h1 | ⟨j, hj⟩
      · left; rw [hget, Walk.support_map]
        exact List.mem_map.mpr ⟨_, h1, rfl⟩
      · right
        have hj_get : (E.rest.map fun w : Σ a b : V, G.Walk a b ↦
              (⟨e w.1, e w.2.1, w.2.2.map e.toHom⟩ :
                Σ a b : W, H.Walk a b))[(⟨j.1, j.2⟩ : Fin i).1]'(Nat.lt_trans j.2 i.2) =
            ⟨e (E.rest[j.1]'(Nat.lt_trans j.2 hi_len)).1,
              e (E.rest[j.1]'(Nat.lt_trans j.2 hi_len)).2.1,
              (E.rest[j.1]'(Nat.lt_trans j.2 hi_len)).2.2.map e.toHom⟩ := List.getElem_map ..
        refine ⟨⟨j.1, j.2⟩, ?_⟩
        rw [hget, hj_get, Walk.support_map]
        exact List.mem_map.mpr ⟨_, hj, rfl⟩
  inner_nodup := by
    have hlist : (E.firstWalk.map e.toHom).support.dropLast ++
        ((E.rest.map fun w : Σ a b : V, G.Walk a b ↦
          (⟨e w.1, e w.2.1, w.2.2.map e.toHom⟩ : Σ a b : W, H.Walk a b)).flatMap
            fun w ↦ w.2.2.support.tail.dropLast) =
        (E.firstWalk.support.dropLast ++
          (E.rest.flatMap fun w ↦ w.2.2.support.tail.dropLast)).map e := by
      rw [Walk.support_map, list_dropLast_map, List.map_append, List.flatMap_map,
        List.map_flatMap]
      exact congrArg₂ (· ++ ·) rfl (congrArg (fun f ↦ E.rest.flatMap f) (funext fun w ↦ by
        simp only [Walk.support_map, list_tail_map, list_dropLast_map]; rfl))
    rw [hlist]
    exact E.inner_nodup.map e.injective
  inner_cover := fun v ↦ by
    have hlist : (E.firstWalk.map e.toHom).support.dropLast ++
        ((E.rest.map fun w : Σ a b : V, G.Walk a b ↦
          (⟨e w.1, e w.2.1, w.2.2.map e.toHom⟩ : Σ a b : W, H.Walk a b)).flatMap
            fun w ↦ w.2.2.support.tail.dropLast) =
        (E.firstWalk.support.dropLast ++
          (E.rest.flatMap fun w ↦ w.2.2.support.tail.dropLast)).map e := by
      rw [Walk.support_map, list_dropLast_map, List.map_append, List.flatMap_map,
        List.map_flatMap]
      exact congrArg₂ (· ++ ·) rfl (congrArg (fun f ↦ E.rest.flatMap f) (funext fun w ↦ by
        simp only [Walk.support_map, list_tail_map, list_dropLast_map]; rfl))
    rw [hlist, ← e.apply_symm_apply v]
    exact List.mem_map_of_mem (E.inner_cover (e.symm v))

private lemma mapEarIso_isOddBeginning {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (E : GeneralizedEarDecomposition G) (h : E.IsOddBeginning) :
    (mapEarIso e E).IsOddBeginning := by
  rw [GeneralizedEarDecomposition.isOddBeginning_iff] at h ⊢
  rw [Walk.isCycle_iff_isPath_dropLast_and_le_length] at h ⊢
  refine ⟨⟨?_, by simpa [mapEarIso, Walk.length_map] using h.1.2⟩,
    by simpa [mapEarIso, Walk.length_map] using h.2⟩
  dsimp only [mapEarIso]
  rw [Walk.isPath_def, Walk.support_dropLast (walk_not_nil_map e.toHom E.firstWalk_not_nil)]
  have hp := h.1.1
  rw [Walk.isPath_def, Walk.support_dropLast E.firstWalk_not_nil] at hp
  rw [Walk.support_map, list_dropLast_map]
  exact hp.map e.injective

private lemma mapEarIso_evenWalkCount {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (E : GeneralizedEarDecomposition G) :
    (mapEarIso e E).evenWalkCount = E.evenWalkCount := by
  simp only [GeneralizedEarDecomposition.evenWalkCount_def, mapEarIso, Walk.length_map,
    List.countP_map, Function.comp_def]

/-- For a connected graph `G`, `phiStar G` equals the minimum of `evenWalkCount` over all
odd-beginning generalized ear decompositions of `G`. -/
theorem phiStar_eq_sInf_of_connected {G : SimpleGraph V} (hconn : G.Connected) :
    phiStar G = sInf {n : ℕ | ∃ E : GeneralizedEarDecomposition G,
      E.IsOddBeginning ∧ E.evenWalkCount = n} := by
  obtain ⟨v₀⟩ := hconn.nonempty
  let C₀ : G.ConnectedComponent := G.connectedComponentMk v₀
  have huniq : ∀ C : G.ConnectedComponent, C = C₀ := fun C ↦ by
    obtain ⟨u, hu⟩ := C.nonempty_supp
    rw [← (ConnectedComponent.mem_supp_iff C u).mp hu]
    exact ConnectedComponent.eq.mpr (hconn u v₀)
  have hphi : phiStar G = compPhiStar G C₀ := by
    rw [phiStar_def, finsum_eq_single _ C₀ (fun C hne ↦ False.elim (hne (huniq C)))]
  have hsupp : ∀ v : V, v ∈ C₀.supp := fun v ↦
    (ConnectedComponent.mem_supp_iff C₀ v).mpr (ConnectedComponent.eq.mpr (hconn v v₀))
  let iso : G.induce C₀.supp ≃g G :=
    ⟨⟨fun x ↦ x.1, fun v ↦ ⟨v, hsupp v⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩,
      fun {u v} ↦ Iff.rfl⟩
  rw [hphi, compPhiStar_def]
  congr 1; ext n; constructor
  · rintro ⟨E, hE_odd, hE_cnt⟩
    exact ⟨mapEarIso iso E, mapEarIso_isOddBeginning iso E hE_odd,
      (mapEarIso_evenWalkCount iso E).trans hE_cnt⟩
  · rintro ⟨E, hE_odd, hE_cnt⟩
    exact ⟨mapEarIso iso.symm E, mapEarIso_isOddBeginning iso.symm E hE_odd,
      (mapEarIso_evenWalkCount iso.symm E).trans hE_cnt⟩

/-- For a connected graph `G`, `muStar G = (phiStar G + Nat.card V - 1) / 2`. -/
theorem muStar_eq_of_connected {G : SimpleGraph V} (hconn : G.Connected) :
    muStar G = (phiStar G + Nat.card V - 1) / 2 := by
  obtain ⟨v₀⟩ := hconn.nonempty
  let C₀ : G.ConnectedComponent := G.connectedComponentMk v₀
  have huniq : ∀ C : G.ConnectedComponent, C = C₀ := fun C ↦ by
    obtain ⟨u, hu⟩ := C.nonempty_supp
    rw [← (ConnectedComponent.mem_supp_iff C u).mp hu]
    exact ConnectedComponent.eq.mpr (hconn u v₀)
  have hcard : Nat.card G.ConnectedComponent = 1 := Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun C₁ C₂ ↦ (huniq C₁).trans (huniq C₂).symm⟩, ⟨C₀⟩⟩
  rw [muStar_def, hcard]

end EarInvariants

/-! ### 2. The Two-Triangle-Path Family `G_L` and `lem_phi_GL` -/

section GraphGL

/-- Vertex set of `G_L` (`L + 5` vertices): a path `v_0, …, v_L` together with outer vertices
`a_0, b_0` at `v_0` and `a_L, b_L` at `v_L`. -/
inductive GLVert (L : ℕ) : Type
  | path (i : Fin (L + 1)) : GLVert L
  | leftOuter (j : Fin 2) : GLVert L
  | rightOuter (j : Fin 2) : GLVert L
  deriving DecidableEq

/-- Equivalence between `GLVert L` and `Fin (L + 1) ⊕ Fin 2 ⊕ Fin 2`. -/
def glVertEquiv (L : ℕ) : GLVert L ≃ Fin (L + 1) ⊕ Fin 2 ⊕ Fin 2 where
  toFun
    | .path i => .inl i
    | .leftOuter j => .inr (.inl j)
    | .rightOuter j => .inr (.inr j)
  invFun
    | .inl i => .path i
    | .inr (.inl j) => .leftOuter j
    | .inr (.inr j) => .rightOuter j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | j | j <;> rfl

instance instFintypeGLVert (L : ℕ) : Fintype (GLVert L) :=
  Fintype.ofEquiv _ (glVertEquiv L).symm

instance instNonemptyGLVert (L : ℕ) : Nonempty (GLVert L) := ⟨.path 0⟩

@[simp]
theorem card_glVert (L : ℕ) : Fintype.card (GLVert L) = L + 5 := by
  rw [Fintype.card_congr (glVertEquiv L), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]

theorem natCard_glVert (L : ℕ) : Nat.card (GLVert L) = L + 5 := by
  rw [Nat.card_eq_fintype_card, card_glVert]

private def glAdj (L : ℕ) : GLVert L → GLVert L → Prop
  | .path i, .path j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  | .path i, .leftOuter _ => i.1 = 0
  | .leftOuter _, .path i => i.1 = 0
  | .leftOuter j₁, .leftOuter j₂ => j₁ ≠ j₂
  | .path i, .rightOuter _ => i.1 = L
  | .rightOuter _, .path i => i.1 = L
  | .rightOuter j₁, .rightOuter j₂ => j₁ ≠ j₂
  | _, _ => False

/-- The graph `G_L` consisting of two triangles attached to the ends of a path `v_0 - ⋯ - v_L`. -/
def graphGL (L : ℕ) : SimpleGraph (GLVert L) where
  Adj := glAdj L
  symm := ⟨fun x y h ↦ by
    rcases x with i | j₁ | j₁ <;> rcases y with k | j₂ | j₂ <;> simp only [glAdj] at h ⊢ <;>
      first | exact h | exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x <;> simp only [glAdj] at h
    · omega
    · exact h rfl
    · exact h rfl⟩

@[simp]
theorem graphGL_adj_path_path (L : ℕ) (i j : Fin (L + 1)) :
    (graphGL L).Adj (.path i) (.path j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Iff.rfl

@[simp]
theorem graphGL_adj_path_leftOuter (L : ℕ) (i : Fin (L + 1)) (j : Fin 2) :
    (graphGL L).Adj (.path i) (.leftOuter j) ↔ i.1 = 0 := Iff.rfl

@[simp]
theorem graphGL_adj_leftOuter_path (L : ℕ) (j : Fin 2) (i : Fin (L + 1)) :
    (graphGL L).Adj (.leftOuter j) (.path i) ↔ i.1 = 0 := Iff.rfl

@[simp]
theorem graphGL_adj_leftOuter_leftOuter (L : ℕ) (j₁ j₂ : Fin 2) :
    (graphGL L).Adj (.leftOuter j₁) (.leftOuter j₂) ↔ j₁ ≠ j₂ := Iff.rfl

@[simp]
theorem graphGL_adj_path_rightOuter (L : ℕ) (i : Fin (L + 1)) (j : Fin 2) :
    (graphGL L).Adj (.path i) (.rightOuter j) ↔ i.1 = L := Iff.rfl

@[simp]
theorem graphGL_adj_rightOuter_path (L : ℕ) (j : Fin 2) (i : Fin (L + 1)) :
    (graphGL L).Adj (.rightOuter j) (.path i) ↔ i.1 = L := Iff.rfl

@[simp]
theorem graphGL_adj_rightOuter_rightOuter (L : ℕ) (j₁ j₂ : Fin 2) :
    (graphGL L).Adj (.rightOuter j₁) (.rightOuter j₂) ↔ j₁ ≠ j₂ := Iff.rfl

@[simp]
theorem not_graphGL_adj_leftOuter_rightOuter (L : ℕ) (j₁ j₂ : Fin 2) :
    ¬ (graphGL L).Adj (.leftOuter j₁) (.rightOuter j₂) := id

@[simp]
theorem not_graphGL_adj_rightOuter_leftOuter (L : ℕ) (j₁ j₂ : Fin 2) :
    ¬ (graphGL L).Adj (.rightOuter j₁) (.leftOuter j₂) := id

/-- `graphGL L` is connected for every `L : ℕ`. -/
theorem graphGL_connected (L : ℕ) : (graphGL L).Connected := by
  have hreach0 : ∀ k : ℕ, (hk : k < L + 1) →
      (graphGL L).Reachable (.path ⟨k, hk⟩) (.path 0) := by
    intro k
    induction k with
    | zero => intro _; exact Reachable.refl _
    | succ k ih =>
      intro hk
      have hadj : (graphGL L).Adj (.path ⟨k + 1, hk⟩) (.path ⟨k, by omega⟩) := by simp
      exact hadj.reachable.trans (ih (by omega))
  have h0 : ∀ x : GLVert L, (graphGL L).Reachable x (.path 0) := by
    rintro (i | j | j)
    · exact hreach0 i.1 i.2
    · exact (by simp : (graphGL L).Adj (.leftOuter j) (.path 0)).reachable
    · exact (by simp : (graphGL L).Adj (.rightOuter j)
        (.path ⟨L, Nat.lt_succ_self L⟩)).reachable.trans (hreach0 L (Nat.lt_succ_self L))
  exact ⟨fun x y ↦ (h0 x).trans (h0 y).symm⟩

private lemma isBridge_pathEdge {L : ℕ} (i : Fin L) :
    (graphGL L).IsBridge
      s(.path ⟨i.1, by omega⟩, .path ⟨i.1 + 1, by omega⟩) := by
  let e : Sym2 (GLVert L) := s(.path ⟨i.1, by omega⟩, .path ⟨i.1 + 1, by omega⟩)
  let A : Set (GLVert L) := {x | match x with
    | .leftOuter _ => True
    | .path k => k.1 ≤ i.1
    | .rightOuter _ => False}
  have hclosed : ∀ x y : GLVert L, (graphGL L).Adj x y → s(x, y) ≠ e → (x ∈ A ↔ y ∈ A) := by
    intro x y hadj hne
    rcases x with k₁ | j₁ | j₁ <;> rcases y with k₂ | j₂ | j₂
    · simp only [graphGL_adj_path_path] at hadj
      simp only [Set.mem_ofPred_eq, A]
      rcases hadj with h12 | h21
      · have hne1 : k₁.1 ≠ i.1 := fun hk1 ↦ by
          apply hne; rw [Sym2.eq_iff]; left
          exact ⟨congrArg GLVert.path (Fin.ext hk1),
            congrArg GLVert.path (Fin.ext (by dsimp; omega))⟩
        omega
      · have hne2 : k₂.1 ≠ i.1 := fun hk2 ↦ by
          apply hne; rw [Sym2.eq_iff]; right
          exact ⟨congrArg GLVert.path (Fin.ext (by dsimp; omega)),
            congrArg GLVert.path (Fin.ext hk2)⟩
        omega
    · simp only [graphGL_adj_path_leftOuter] at hadj
      simp [A, hadj]
    · simp only [graphGL_adj_path_rightOuter] at hadj
      simp [A, hadj, show ¬ L ≤ i.1 by omega]
    · simp only [graphGL_adj_leftOuter_path] at hadj
      simp [A, hadj]
    · simp [A]
    · simp at hadj
    · simp only [graphGL_adj_rightOuter_path] at hadj
      simp [A, hadj, show ¬ L ≤ i.1 by omega]
    · simp at hadj
    · simp [A]
  rw [isBridge_iff]
  intro hreach
  obtain ⟨w⟩ := hreach
  have hkeep : ∀ {x y : GLVert L} (p : ((graphGL L).deleteEdges {e}).Walk x y),
      x ∈ A → y ∈ A := by
    intro x y p hx
    induction p with
    | nil => exact hx
    | cons hadj _ ih =>
      obtain ⟨h1, h2⟩ := deleteEdges_adj.mp hadj
      exact ih ((hclosed _ _ h1 (by simpa using h2)).mp hx)
  have h1 : GLVert.path ⟨i.1, by omega⟩ ∈ A := by simp [A]
  have h2 : GLVert.path ⟨i.1 + 1, by omega⟩ ∈ A := hkeep w h1
  simp [A] at h2

private lemma list_countP_eq_card_filter {α : Type*} (p : α → Bool) (l : List α) :
    l.countP p = (Finset.univ.filter fun j : Fin l.length ↦ p l[j] = true).card := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.countP_cons, ih]
    simp only [Finset.card_filter, List.length_cons, Fin.sum_univ_succ]
    change _ = (if p a = true then 1 else 0) +
      ∑ i : Fin tl.length, if p tl[i] = true then 1 else 0
    by_cases hp : p a = true <;> simp only [hp, ↓reduceIte, Bool.false_eq_true, add_comm]

private lemma length_two_closed_walk_edges {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hab : a = b) (hlen : w.length = 2) :
    ∃ u : V, G.Adj a u ∧ w.edges = [s(a, u), s(a, u)] := by
  subst hab
  cases w with
  | nil => simp at hlen
  | cons h1 q =>
    cases q with
    | nil => simp at hlen
    | cons h2 r =>
      cases r with
      | nil => exact ⟨_, h1, by simp [Walk.edges_cons, Sym2.eq_swap]⟩
      | cons _ _ => simp at hlen

private def glLeftTriWalk (L : ℕ) : (graphGL L).Walk (.path 0) (.path 0) :=
  Walk.cons (by simp : (graphGL L).Adj (.path 0) (.leftOuter 0))
    (Walk.cons (by simp : (graphGL L).Adj (.leftOuter 0) (.leftOuter 1))
      (Walk.cons (by simp : (graphGL L).Adj (.leftOuter 1) (.path 0)) Walk.nil))

private def glPathBridgeWalk (L : ℕ) (i : Fin L) :
    Σ a b : GLVert L, (graphGL L).Walk a b :=
  ⟨.path i.castSucc, .path i.castSucc,
    Walk.cons (by simp : (graphGL L).Adj (.path i.castSucc) (.path i.succ))
      (Walk.cons (by simp : (graphGL L).Adj (.path i.succ) (.path i.castSucc)) Walk.nil)⟩

private def glRightTriWalk (L : ℕ) : Σ a b : GLVert L, (graphGL L).Walk a b :=
  ⟨.path ⟨L, Nat.lt_succ_self L⟩, .path ⟨L, Nat.lt_succ_self L⟩,
    Walk.cons (by simp : (graphGL L).Adj (.path ⟨L, Nat.lt_succ_self L⟩) (.rightOuter 0))
      (Walk.cons (by simp : (graphGL L).Adj (.rightOuter 0) (.rightOuter 1))
        (Walk.cons (by simp : (graphGL L).Adj (.rightOuter 1)
          (.path ⟨L, Nat.lt_succ_self L⟩)) Walk.nil))⟩

private lemma list_flatMap_singleton_eq_map {α β : Type*} (l : List α) (f : α → β) :
    l.flatMap (fun x ↦ [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [ih]

private def earGL {L : ℕ} (hL : 1 ≤ L) : GeneralizedEarDecomposition (graphGL L) where
  base := .path 0
  firstWalk := glLeftTriWalk L
  firstWalk_not_nil := fun h ↦ by cases h
  rest := (List.finRange L).map (glPathBridgeWalk L) ++ [glRightTriWalk L]
  rest_not_nil := by
    intro w hw
    rw [List.mem_append, List.mem_map, List.mem_singleton] at hw
    rcases hw with ⟨i, -, rfl⟩ | rfl <;> intro h <;> cases h
  endpoints_earlier := fun i ↦ by
    have hlen : ((List.finRange L).map (glPathBridgeWalk L) ++ [glRightTriWalk L]).length =
        L + 1 := by simp
    have hi_lt : i.1 < L + 1 := by simpa [hlen] using i.2
    have hget_prefix : ∀ (j : ℕ) (hj : j < L),
        ((List.finRange L).map (glPathBridgeWalk L) ++ [glRightTriWalk L])[j]'(by
            simp; omega) =
          glPathBridgeWalk L ⟨j, hj⟩ := fun j hj ↦ by
      rw [List.getElem_append_left (by simp only [List.length_map, List.length_finRange]; exact hj),
        List.getElem_map, List.getElem_finRange]
      exact congrArg (glPathBridgeWalk L) (Fin.ext rfl)
    have hget_last :
        ((List.finRange L).map (glPathBridgeWalk L) ++ [glRightTriWalk L])[L]'(by simp) =
          glRightTriWalk L := by
      rw [List.getElem_append_right (by simp)]; simp
    dsimp only
    by_cases hiL : i.1 < L
    · have hw : ((List.finRange L).map (glPathBridgeWalk L) ++ [glRightTriWalk L])[i] =
          glPathBridgeWalk L ⟨i.1, hiL⟩ := hget_prefix i.1 hiL
      have hmem : GLVert.path ⟨i.1, by omega⟩ ∈ (glLeftTriWalk L).support ∨
          ∃ j : Fin i, GLVert.path ⟨i.1, by omega⟩ ∈
            (((List.finRange L).map (glPathBridgeWalk L) ++
              [glRightTriWalk L])[j.1]'(Nat.lt_trans j.2 i.2)).2.2.support := by
        by_cases hi0 : i.1 = 0
        · left; simp [glLeftTriWalk, hi0, Fin.zero_eta]
        · right
          refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
          rw [hget_prefix (i.1 - 1) (by omega)]
          simp [glPathBridgeWalk, show i.1 - 1 + 1 = i.1 by omega]
      rw [hw]
      exact ⟨by simpa [glPathBridgeWalk, Fin.castSucc] using hmem,
        by simpa [glPathBridgeWalk, Fin.castSucc] using hmem⟩
    · have hi_eq : i.1 = L := by omega
      have hget_i :
          ((List.finRange L).map (glPathBridgeWalk L) ++ [glRightTriWalk L])[i] =
          glRightTriWalk L := by
        have hfin : i = ⟨L, by simp⟩ := Fin.ext hi_eq
        cases hfin; exact hget_last
      have hmem : GLVert.path ⟨L, Nat.lt_succ_self L⟩ ∈ (glLeftTriWalk L).support ∨
          ∃ j : Fin i, GLVert.path ⟨L, Nat.lt_succ_self L⟩ ∈
            (((List.finRange L).map (glPathBridgeWalk L) ++
              [glRightTriWalk L])[j.1]'(Nat.lt_trans j.2 i.2)).2.2.support := by
        right
        refine ⟨⟨L - 1, by omega⟩, ?_⟩
        rw [hget_prefix (L - 1) (by omega)]
        simp [glPathBridgeWalk, show L - 1 + 1 = L by omega]
      rw [hget_i]; exact ⟨hmem, hmem⟩
  inner_nodup := by
    have hflat : ((List.finRange L).map (glPathBridgeWalk L) ++ [glRightTriWalk L]).flatMap
          (fun w ↦ w.2.2.support.tail.dropLast) =
        ((List.finRange L).map fun i : Fin L ↦ GLVert.path i.succ) ++
          [.rightOuter 0, .rightOuter 1] := by
      rw [List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
      have h1 :
          (List.finRange L).flatMap (fun i ↦ (glPathBridgeWalk L i).2.2.support.tail.dropLast) =
          (List.finRange L).map (fun i : Fin L ↦ GLVert.path i.succ) := by
        simp only [glPathBridgeWalk, Walk.support_cons, Walk.support_nil, List.tail_cons,
          List.dropLast_cons_of_ne_nil, ne_eq, reduceCtorEq, not_false_eq_true,
          List.dropLast_singleton]
        exact list_flatMap_singleton_eq_map _ _
      simp only [h1, glRightTriWalk, Walk.support_cons, Walk.support_nil,
        List.tail_cons, List.dropLast_cons_of_ne_nil, ne_eq, reduceCtorEq, not_false_eq_true,
        List.dropLast_singleton]
    simp only [glLeftTriWalk, Walk.support_cons, Walk.support_nil, List.dropLast_cons_of_ne_nil,
      ne_eq, reduceCtorEq, not_false_eq_true, List.dropLast_singleton, hflat]
    have hnodup_mid : ((List.finRange L).map fun i : Fin L ↦ GLVert.path i.succ).Nodup :=
      (List.nodup_finRange L).map fun i₁ i₂ h ↦ by
        have hv : i₁.1 + 1 = i₂.1 + 1 := congrArg Fin.val (GLVert.path.inj h)
        exact Fin.ext (by omega)
    rw [List.nodup_append]
    refine ⟨by simp, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnodup_mid, by simp, fun x hx1 y hy2 hxy ↦ ?_⟩
      subst hxy
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx1
      simp at hy2
    · intro x hx1 y hy2 hxy
      subst hxy
      rw [List.mem_append, List.mem_map] at hy2
      rcases hy2 with ⟨i, -, heq⟩ | hy2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
        rcases hx1 with rfl | rfl | rfl
        · have hv := congrArg Fin.val (GLVert.path.inj heq)
          simp at hv
        · exact absurd heq (by simp)
        · exact absurd heq (by simp)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
        rcases hx1 with rfl | rfl | rfl <;> simp at hy2
  inner_cover := fun v ↦ by
    have hflat : ((List.finRange L).map (glPathBridgeWalk L) ++ [glRightTriWalk L]).flatMap
          (fun w ↦ w.2.2.support.tail.dropLast) =
        ((List.finRange L).map fun i : Fin L ↦ GLVert.path i.succ) ++
          [.rightOuter 0, .rightOuter 1] := by
      rw [List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
      have h1 :
          (List.finRange L).flatMap (fun i ↦ (glPathBridgeWalk L i).2.2.support.tail.dropLast) =
          (List.finRange L).map (fun i : Fin L ↦ GLVert.path i.succ) := by
        simp only [glPathBridgeWalk, Walk.support_cons, Walk.support_nil, List.tail_cons,
          List.dropLast_cons_of_ne_nil, ne_eq, reduceCtorEq, not_false_eq_true,
          List.dropLast_singleton]
        exact list_flatMap_singleton_eq_map _ _
      simp only [h1, glRightTriWalk, Walk.support_cons, Walk.support_nil,
        List.tail_cons, List.dropLast_cons_of_ne_nil, ne_eq, reduceCtorEq, not_false_eq_true,
        List.dropLast_singleton]
    simp only [glLeftTriWalk, Walk.support_cons, Walk.support_nil, List.dropLast_cons_of_ne_nil,
      ne_eq, reduceCtorEq, not_false_eq_true, List.dropLast_singleton, hflat, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
    rcases v with i | j | j
    · cases hk : i.1 with
      | zero => left; left; congr 1; exact Fin.ext hk
      | succ k =>
        right; left
        refine ⟨⟨k, by omega⟩, List.mem_finRange _, congrArg GLVert.path (Fin.ext (by simp [hk]))⟩
    · fin_cases j <;> simp
    · fin_cases j <;> simp

private lemma earGL_isOddBeginning {L : ℕ} (hL : 1 ≤ L) : (earGL hL).IsOddBeginning := by
  rw [GeneralizedEarDecomposition.isOddBeginning_iff,
    Walk.isCycle_iff_isPath_dropLast_and_le_length]
  refine ⟨⟨?_, by simp [earGL, glLeftTriWalk]⟩, ?_⟩
  · dsimp only [earGL]
    rw [Walk.isPath_def,
      Walk.support_dropLast (show ¬(glLeftTriWalk L).Nil from fun h ↦ by cases h)]
    simp [glLeftTriWalk]
  · simp only [earGL, glLeftTriWalk, Walk.length_cons, Walk.length_nil, Nat.reduceAdd]; decide

private lemma earGL_evenWalkCount {L : ℕ} (hL : 1 ≤ L) : (earGL hL).evenWalkCount = L := by
  simp only [GeneralizedEarDecomposition.evenWalkCount_def, earGL, glLeftTriWalk,
    glRightTriWalk, Walk.length_cons, Walk.length_nil, Nat.reduceAdd,
    List.countP_append, List.countP_map, List.countP_cons, List.countP_nil]
  have h1 : ¬ Even 3 := by decide
  have h2 : Even 2 := by decide
  simp [h1, h2, Function.comp_def, glPathBridgeWalk, List.countP_eq_length_filter]

/-- **Even-walk count of `graphGL L`**:
for every `L ≥ 3`, `phiStar (graphGL L) = L`. -/
theorem lem_phi_GL {L : ℕ} (hL : 3 ≤ L) : phiStar (graphGL L) = L := by
  rw [phiStar_eq_sInf_of_connected (graphGL_connected L)]
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le ⟨earGL (by omega), earGL_isOddBeginning (by omega),
      earGL_evenWalkCount (by omega)⟩
  · refine le_csInf ⟨L, earGL (by omega), earGL_isOddBeginning (by omega),
      earGL_evenWalkCount (by omega)⟩ ?_
    rintro n ⟨E, hE_odd, rfl⟩
    rw [GeneralizedEarDecomposition.isOddBeginning_iff] at hE_odd
    have hnot2 : E.firstWalk.length ≠ 2 := fun h2 ↦
      (Nat.not_odd_iff_even.mpr (h2 ▸ (by decide : Even 2))) hE_odd.2
    have hbr : ∀ i : Fin L, ∃ j : Fin E.rest.length,
        E.rest[j].1 = E.rest[j].2.1 ∧ E.rest[j].2.2.length = 2 ∧
          s(.path ⟨i.1, by omega⟩, .path ⟨i.1 + 1, by omega⟩) ∈ E.rest[j].2.2.edges := by
      intro i
      rcases lem_bridge_edge (graphGL_connected L) (isBridge_pathEdge i) E with
        ⟨hlen2, _⟩ | ⟨w, hw, h12, hlen2, hedge⟩
      · exact False.elim (hnot2 hlen2)
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact ⟨⟨j, hj⟩, h12, hlen2, hedge⟩
    choose idx hidx_eq hidx_len hidx_edge using hbr
    have hinj : Function.Injective idx := fun i₁ i₂ hij ↦ by
      obtain ⟨u, _, hedges⟩ :=
        length_two_closed_walk_edges (E.rest[idx i₁]).2.2 (hidx_eq i₁) (hidx_len i₁)
      have he1 := hidx_edge i₁
      have he2 := hidx_edge i₂
      rw [← hij] at he2
      rw [hedges, List.mem_cons, List.mem_singleton, or_self] at he1 he2
      have hsym := he1.trans he2.symm
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨ha, _⟩ | ⟨ha, hb⟩
      · exact Fin.ext (by simpa using congrArg Fin.val (GLVert.path.inj ha))
      · have h1 := congrArg Fin.val (GLVert.path.inj ha)
        have h2 := congrArg Fin.val (GLVert.path.inj hb)
        dsimp at h1 h2; exact Fin.ext (by omega)
    rw [GeneralizedEarDecomposition.evenWalkCount_def, list_countP_eq_card_filter]
    have hsub : Finset.univ.image idx ⊆
        Finset.univ.filter fun j : Fin E.rest.length ↦ decide (Even E.rest[j].2.2.length) = true :=
      fun j hj ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        rw [hidx_len i]; decide
    have hcard : L ≤ (Finset.univ.filter fun j : Fin E.rest.length ↦
        decide (Even E.rest[j].2.2.length) = true).card := by
      calc L = (Finset.univ : Finset (Fin L)).card := (Finset.card_fin L).symm
        _ = (Finset.univ.image idx).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega

/-- For every `L ≥ 3`, `muStar (graphGL L) = L + 2`. -/
theorem muStar_graphGL {L : ℕ} (hL : 3 ≤ L) : muStar (graphGL L) = L + 2 := by
  rw [muStar_eq_of_connected (graphGL_connected L), lem_phi_GL hL, natCard_glVert]
  omega

end GraphGL

end Papers.arxiv_2610_31901
