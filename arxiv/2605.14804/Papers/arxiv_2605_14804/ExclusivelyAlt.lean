module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea C. Burgess, David A. Pike, Shahriyar
   Pourakbar-Saffar, "Uniquely 2-colourable 4-cycle decompositions", arXiv:2605.14804,
   https://arxiv.org/abs/2605.14804. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14804.BipartiteAlts

import Mathlib.Tactic.FinCases

/-!
# Exclusively Alt-Colourable 4-Cycle Decompositions

This module formalizes the multipartite patching construction `Δ`, the `α × β` exclusively
partially alt-colourable `4`-cycle decomposition, the exclusiviser `E_h`, and Theorem `thm: EA4CD`
(`exclusivelyAlt_four_cycle_decomp` and `exists_exclusivelyAltColorable_fin`).

## Main declarations

* Multipartite patching: `patchDecomp`, `patchDecompFin`, `isHDecomposition_patchDecomp`,
  `isHDecomposition_patchDecompFin`, `isWeakDecompColoring_patchDecomp_iff`,
  `isWeakDecompColoring_patchDecompFin_iff`, `alphaPatchDecomp`.
* Exclusively partially alt-colourable building blocks: `abDecomp`,
  `abDecomp_isExclusivelyPartiallyAltColorable`, `k4448_exclusivelyPartiallyAlt`,
  `blockABDecomp`, `blockABDecomp_isExclusivelyPartiallyAltColorable`.
* Exclusiviser and main theorem: `exclusiviserDecomp`, `exclusiviser_isExclusivelyAltColorable`,
  `exists_exclusivelyAltColorable_uniform`, `exclusivelyAlt_four_cycle_decomp`,
  `exists_exclusivelyAltColorable_fin`, `eaDecomp`, `eaDecompUniform`,
  `eaDecomp_part_trd_dichotomy`.

## Source correspondence

`U2C4CD_-_arXiv_submission.tex` (`arXiv:2605.14804`):
* Section 1 (lines 352–355, `thm: EA4CD`): `exclusivelyAlt_four_cycle_decomp`,
  `exists_exclusivelyAltColorable_fin`.
* Section 2 (lines 454–471, `Δ`, `E_h`, `lem: ex dec`): `patchDecomp`, `patchDecompFin`,
  `alphaPatchDecomp`, `exclusiviserDecomp`, `exclusiviser_isExclusivelyAltColorable`.
* Section 2 (lines 488–530, `lem: a b dec`, uniform theorem, `K_{4,4,4,8}`): `abDecomp`,
  `abDecomp_isExclusivelyPartiallyAltColorable`, `k4448_exclusivelyPartiallyAlt`,
  `blockABDecomp`, `exists_exclusivelyAltColorable_uniform`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14804

open SimpleGraph

section MultipartitePatching

private lemma spanningCoe_map_emb' {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : G ↪g G') (K : G.Subgraph) :
    (K.map f.toHom).spanningCoe = K.spanningCoe.map f.toEmbedding := by
  ext x y; change (∃ a b, K.Adj a b ∧ f a = x ∧ f b = y) ↔ _; rw [K.spanningCoe.map_adj]; rfl

/-- Canonical equivalence `(Σ j : Fin r, Fin (sizes j)) ≃ Fin h` when `∑ j, sizes j = h`. -/
def sigmaEquivFin {r h : ℕ} (sizes : Fin r → ℕ) (hh : ∑ j : Fin r, sizes j = h) :
    (Σ j : Fin r, Fin (sizes j)) ≃ Fin h :=
  finSigmaFinEquiv.trans (finCongr hh)

@[simp]
theorem sigmaEquivFin_val {r h : ℕ} (sizes : Fin r → ℕ) (hh : ∑ j : Fin r, sizes j = h)
    (p : Σ j : Fin r, Fin (sizes j)) :
    (sigmaEquivFin sizes hh p).val =
      ∑ i : Fin p.1, sizes (Fin.castLE p.1.2.le i) + p.2.val := by
  simp [sigmaEquivFin]

/-- Graph isomorphism transporting `completeMultipartiteGraph` across an equivalence `e` of the
part index type. -/
def mgCongrLeft {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (ls : ι₂ → ℕ) :
    completeMultipartiteGraph (fun p : ι₁ ↦ LPoint (ls (e p))) ≃g
      completeMultipartiteGraph (fun i : ι₂ ↦ LPoint (ls i)) where
  toFun := fun ⟨p, x⟩ ↦ ⟨e p, x⟩
  invFun := fun ⟨i, x⟩ ↦
    ⟨e.symm i, cast (congrArg LPoint (congrArg ls (e.apply_symm_apply i).symm)) x⟩
  left_inv := fun ⟨p, x⟩ ↦ Sigma.ext (e.symm_apply_apply p) (cast_heq _ x)
  right_inv := fun ⟨i, x⟩ ↦ Sigma.ext (e.apply_symm_apply i) (cast_heq _ x)
  map_rel_iff' := by rintro ⟨p₁, x₁⟩ ⟨p₂, x₂⟩; exact e.injective.ne_iff

@[simp]
theorem mgCongrLeft_apply {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (ls : ι₂ → ℕ)
    (p : ι₁) (x : LPoint (ls (e p))) :
    mgCongrLeft e ls ⟨p, x⟩ = ⟨e p, x⟩ := by rfl

/-- Order isomorphism `LPoint l₁ ≃o LPoint l₂` induced by an equality `l₁ = l₂`. -/
def lpointOrderCast {l₁ l₂ : ℕ} (h : l₁ = l₂) : LPoint l₁ ≃o LPoint l₂ := by
  subst h; exact OrderIso.refl _

@[simp]
theorem lpointOrderCast_trd {l₁ l₂ : ℕ} (h : l₁ = l₂) (x : LPoint l₁) :
    (lpointOrderCast h x).trd = x.trd := by
  subst h; rfl

/-- Graph isomorphism `MG l₁ ≃g MG l₂` induced by pointwise equality `∀ i, l₁ i = l₂ i`. -/
def mgCastIso {h : ℕ} {l₁ l₂ : Fin h → ℕ} (hl : ∀ i : Fin h, l₁ i = l₂ i) :
    MG l₁ ≃g MG l₂ where
  toFun := fun ⟨i, x⟩ ↦ ⟨i, lpointOrderCast (hl i) x⟩
  invFun := fun ⟨i, y⟩ ↦ ⟨i, (lpointOrderCast (hl i)).symm y⟩
  left_inv := fun ⟨i, x⟩ ↦ by simp
  right_inv := fun ⟨i, y⟩ ↦ by simp
  map_rel_iff' := by rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩; simp

@[simp]
theorem mgCastIso_apply {h : ℕ} {l₁ l₂ : Fin h → ℕ} (hl : ∀ i : Fin h, l₁ i = l₂ i)
    (i : Fin h) (x : LPoint (l₁ i)) :
    mgCastIso hl ⟨i, x⟩ = ⟨i, lpointOrderCast (hl i) x⟩ := by rfl

private lemma lpoint_trd_val' {l : ℕ} (x : LPoint l) :
    x.trd.val = (LPoint.equivFin l x).val % 2 := by
  rw [LPoint.equivFin_apply]; omega

private lemma isMax_lpoint_trd {l : ℕ} {u : LPoint l} (hu : IsMax u) : u.trd = 1 := by
  have hl : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 u.fst)
  let topPt : LPoint l := ⟨⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩, 1, 1⟩
  have hle : (LPoint.equivFin l topPt).val ≤ (LPoint.equivFin l u).val :=
    LPoint.le_iff.mp ((le_total topPt u).elim id (fun h ↦ hu h))
  have htop : (LPoint.equivFin l topPt).val = 4 * l - 1 := by
    rw [LPoint.equivFin_apply]; simp [topPt]; omega
  have ult := (LPoint.equivFin l u).isLt; have htrd := lpoint_trd_val' u
  exact Fin.ext (by change u.trd.val = 1; omega)

private lemma isMin_lpoint_trd {l : ℕ} {v : LPoint l} (hv : IsMin v) : v.trd = 0 := by
  have hl : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 v.fst)
  let botPt : LPoint l := ⟨⟨0, hl⟩, 0, 0⟩
  have hle : (LPoint.equivFin l v).val ≤ (LPoint.equivFin l botPt).val :=
    LPoint.le_iff.mp ((le_total v botPt).elim id (fun h ↦ hv h))
  have hbot : (LPoint.equivFin l botPt).val = 0 := by
    rw [LPoint.equivFin_apply]; simp [botPt]
  have htrd := lpoint_trd_val' v
  exact Fin.ext (by change v.trd.val = 0; omega)

/-- Canonical graph embedding of a block `MG` into the patched multipartite graph. -/
def patchBlockEmb {r : ℕ} {sizes : Fin r → ℕ}
    (ls : (Σ j : Fin r, Fin (sizes j)) → ℕ) (j : Fin r) :
    MG (fun k : Fin (sizes j) ↦ ls ⟨j, k⟩) ↪g
      completeMultipartiteGraph (fun p : (Σ j : Fin r, Fin (sizes j)) ↦ LPoint (ls p)) where
  toFun := fun ⟨k, x⟩ ↦ ⟨⟨j, k⟩, x⟩
  inj' := by rintro ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ h; cases h; rfl
  map_rel_iff' := by
    rintro ⟨k₁, x₁⟩ ⟨k₂, x₂⟩
    change (⟨j, k₁⟩ : Σ j : Fin r, Fin (sizes j)) ≠ ⟨j, k₂⟩ ↔ k₁ ≠ k₂; simp

@[simp]
theorem patchBlockEmb_apply {r : ℕ} {sizes : Fin r → ℕ}
    (ls : (Σ j : Fin r, Fin (sizes j)) → ℕ) (j : Fin r)
    (k : Fin (sizes j)) (x : LPoint (ls ⟨j, k⟩)) :
    patchBlockEmb ls j ⟨k, x⟩ = ⟨⟨j, k⟩, x⟩ := by rfl

/-- Canonical graph embedding of a bridge `BG` between distinct blocks into the patched
multipartite graph. -/
def patchBridgeEmb {r : ℕ} {sizes : Fin r → ℕ}
    (ls : (Σ j : Fin r, Fin (sizes j)) → ℕ)
    {j₁ j₂ : Fin r} (hne : j₁ ≠ j₂) (k₁ : Fin (sizes j₁)) (k₂ : Fin (sizes j₂)) :
    BG (ls ⟨j₁, k₁⟩) (ls ⟨j₂, k₂⟩) ↪g
      completeMultipartiteGraph (fun p : (Σ j : Fin r, Fin (sizes j)) ↦ LPoint (ls p)) where
  toFun := Sum.elim (fun x ↦ ⟨⟨j₁, k₁⟩, x⟩) (fun y ↦ ⟨⟨j₂, k₂⟩, y⟩)
  inj' := by
    rintro (x | y) (x' | y') hab
    · simp only [Sum.elim_inl, Sigma.mk.injEq, heq_eq_eq, true_and] at hab; rw [hab]
    · simp only [Sum.elim_inl, Sum.elim_inr, Sigma.mk.injEq] at hab; exact absurd hab.1.1 hne
    · simp only [Sum.elim_inr, Sum.elim_inl, Sigma.mk.injEq] at hab
      exact absurd hab.1.1.symm hne
    · simp only [Sum.elim_inr, Sigma.mk.injEq, heq_eq_eq, true_and] at hab; rw [hab]
  map_rel_iff' := by
    rintro (x | y) (x' | y')
    · change (⟨j₁, k₁⟩ : Σ j : Fin r, Fin (sizes j)) ≠ ⟨j₁, k₁⟩ ↔ _; simp
    · change (⟨j₁, k₁⟩ : Σ j : Fin r, Fin (sizes j)) ≠ ⟨j₂, k₂⟩ ↔ _; simp [Sigma.ext_iff, hne]
    · change (⟨j₂, k₂⟩ : Σ j : Fin r, Fin (sizes j)) ≠ ⟨j₁, k₁⟩ ↔ _
      simp [Sigma.ext_iff, hne.symm]
    · change (⟨j₂, k₂⟩ : Σ j : Fin r, Fin (sizes j)) ≠ ⟨j₂, k₂⟩ ↔ _; simp

@[simp]
theorem patchBridgeEmb_inl {r : ℕ} {sizes : Fin r → ℕ}
    (ls : (Σ j : Fin r, Fin (sizes j)) → ℕ)
    {j₁ j₂ : Fin r} (hne : j₁ ≠ j₂) (k₁ : Fin (sizes j₁)) (k₂ : Fin (sizes j₂))
    (x : LPoint (ls ⟨j₁, k₁⟩)) :
    patchBridgeEmb ls hne k₁ k₂ (.inl x) = ⟨⟨j₁, k₁⟩, x⟩ := by rfl

@[simp]
theorem patchBridgeEmb_inr {r : ℕ} {sizes : Fin r → ℕ}
    (ls : (Σ j : Fin r, Fin (sizes j)) → ℕ)
    {j₁ j₂ : Fin r} (hne : j₁ ≠ j₂) (k₁ : Fin (sizes j₁)) (k₂ : Fin (sizes j₂))
    (y : LPoint (ls ⟨j₂, k₂⟩)) :
    patchBridgeEmb ls hne k₁ k₂ (.inr y) = ⟨⟨j₂, k₂⟩, y⟩ := by rfl

/-- Index type for `patchDecomp` and `patchDecompFin`. -/
abbrev PatchIdx.{u₁, u₂} {r : ℕ} (sizes : Fin r → ℕ) (M : Digraph (Fin r))
    (ιBlock : Fin r → Type u₁)
    (ιBridge : ∀ j₁ j₂ : Fin r, Fin (sizes j₁) → Fin (sizes j₂) → Type u₂) :
    Type (max u₁ u₂) :=
  (Σ j : Fin r, ιBlock j) ⊕
    (Σ p : {p : (Σ j : Fin r, Fin (sizes j)) × (Σ j : Fin r, Fin (sizes j)) //
        M.Adj p.1.1 p.2.1},
      ιBridge p.1.1.1 p.1.2.1 p.1.1.2 p.1.2.2)

/-- Bridge index type for bipartite `α`/`β`/`γ` `4`-cycle decompositions. -/
abbrev PairBridgeIdx {r h : ℕ} (sizes : Fin r → ℕ) (hh : ∑ j : Fin r, sizes j = h)
    (ls : Fin h → ℕ) (j₁ j₂ : Fin r) (k₁ : Fin (sizes j₁)) (k₂ : Fin (sizes j₂)) : Type :=
  (Fin (ls (sigmaEquivFin sizes hh ⟨j₁, k₁⟩)) × Fin 2) ×
    (Fin (ls (sigmaEquivFin sizes hh ⟨j₂, k₂⟩)) × Fin 2)

/-- Multipartite patching construction `Δ(D_block; M; D_bridge)`: patches per-block
decompositions `D_block j` along a guiding tournament `M` using bipartite bridge decompositions
`D_bridge`. -/
def patchDecomp {r : ℕ} {sizes : Fin r → ℕ} {ls : (Σ j : Fin r, Fin (sizes j)) → ℕ}
    {ιBlock : Fin r → Type*}
    {ιBridge : ∀ j₁ j₂ : Fin r, Fin (sizes j₁) → Fin (sizes j₂) → Type*}
    {M : Digraph (Fin r)} (hM : M.IsTournament)
    (D_block : ∀ j : Fin r, ιBlock j → (MG (fun k : Fin (sizes j) ↦ ls ⟨j, k⟩)).Subgraph)
    (D_bridge : ∀ (j₁ j₂ : Fin r) (k₁ : Fin (sizes j₁)) (k₂ : Fin (sizes j₂)),
      M.Adj j₁ j₂ → ιBridge j₁ j₂ k₁ k₂ → (BG (ls ⟨j₁, k₁⟩) (ls ⟨j₂, k₂⟩)).Subgraph) :
    PatchIdx sizes M ιBlock ιBridge →
      (completeMultipartiteGraph (fun p : (Σ j : Fin r, Fin (sizes j)) ↦ LPoint (ls p))).Subgraph
  | .inl ⟨j, i⟩ => (D_block j i).map (patchBlockEmb ls j).toHom
  | .inr ⟨p, q⟩ =>
    (D_bridge p.1.1.1 p.1.2.1 p.1.1.2 p.1.2.2 p.2 q).map
      (patchBridgeEmb ls (hM.isLoopless.ne_of_adj p.2) p.1.1.2 p.1.2.2).toHom

@[simp]
theorem patchDecomp_inl {r : ℕ} {sizes : Fin r → ℕ} {ls : (Σ j : Fin r, Fin (sizes j)) → ℕ}
    {ιBlock : Fin r → Type*}
    {ιBridge : ∀ j₁ j₂ : Fin r, Fin (sizes j₁) → Fin (sizes j₂) → Type*}
    {M : Digraph (Fin r)} (hM : M.IsTournament)
    (D_block : ∀ j : Fin r, ιBlock j → (MG (fun k : Fin (sizes j) ↦ ls ⟨j, k⟩)).Subgraph)
    (D_bridge : ∀ (j₁ j₂ : Fin r) (k₁ : Fin (sizes j₁)) (k₂ : Fin (sizes j₂)),
      M.Adj j₁ j₂ → ιBridge j₁ j₂ k₁ k₂ → (BG (ls ⟨j₁, k₁⟩) (ls ⟨j₂, k₂⟩)).Subgraph)
    (j : Fin r) (i : ιBlock j) :
    patchDecomp hM D_block D_bridge (.inl ⟨j, i⟩) =
      (D_block j i).map (patchBlockEmb ls j).toHom := by rfl

@[simp]
theorem patchDecomp_inr {r : ℕ} {sizes : Fin r → ℕ} {ls : (Σ j : Fin r, Fin (sizes j)) → ℕ}
    {ιBlock : Fin r → Type*}
    {ιBridge : ∀ j₁ j₂ : Fin r, Fin (sizes j₁) → Fin (sizes j₂) → Type*}
    {M : Digraph (Fin r)} (hM : M.IsTournament)
    (D_block : ∀ j : Fin r, ιBlock j → (MG (fun k : Fin (sizes j) ↦ ls ⟨j, k⟩)).Subgraph)
    (D_bridge : ∀ (j₁ j₂ : Fin r) (k₁ : Fin (sizes j₁)) (k₂ : Fin (sizes j₂)),
      M.Adj j₁ j₂ → ιBridge j₁ j₂ k₁ k₂ → (BG (ls ⟨j₁, k₁⟩) (ls ⟨j₂, k₂⟩)).Subgraph)
    (p : {p : (Σ j : Fin r, Fin (sizes j)) × (Σ j : Fin r, Fin (sizes j)) //
      M.Adj p.1.1 p.2.1})
    (q : ιBridge p.1.1.1 p.1.2.1 p.1.1.2 p.1.2.2) :
    patchDecomp hM D_block D_bridge (.inr ⟨p, q⟩) =
      (D_bridge p.1.1.1 p.1.2.1 p.1.1.2 p.1.2.2 p.2 q).map
        (patchBridgeEmb ls (hM.isLoopless.ne_of_adj p.2) p.1.1.2 p.1.2.2).toHom := by rfl

private lemma mem_patchBlock_adj {r : ℕ} {sizes : Fin r → ℕ}
    {ls : (Σ j : Fin r, Fin (sizes j)) → ℕ} (j : Fin r)
    {K : (MG (fun k : Fin (sizes j) ↦ ls ⟨j, k⟩)).Subgraph}
    {u v : Σ p : (Σ j : Fin r, Fin (sizes j)), LPoint (ls p)}
    (huv : (K.map (patchBlockEmb ls j).toHom).spanningCoe.Adj u v) :
    u.1.1 = j ∧ v.1.1 = j := by
  rw [spanningCoe_map_emb', SimpleGraph.map_adj] at huv
  rcases huv with ⟨a, b, -, rfl, rfl⟩; exact ⟨rfl, rfl⟩

private lemma mem_patchBridge_adj {r : ℕ} {sizes : Fin r → ℕ}
    {ls : (Σ j : Fin r, Fin (sizes j)) → ℕ}
    {j₁ j₂ : Fin r} (hne : j₁ ≠ j₂) (k₁ : Fin (sizes j₁)) (k₂ : Fin (sizes j₂))
    {K : (BG (ls ⟨j₁, k₁⟩) (ls ⟨j₂, k₂⟩)).Subgraph}
    {u v : Σ p : (Σ j : Fin r, Fin (sizes j)), LPoint (ls p)}
    (huv : (K.map (patchBridgeEmb ls hne k₁ k₂).toHom).spanningCoe.Adj u v) :
    (u.1 = ⟨j₁, k₁⟩ ∧ v.1 = ⟨j₂, k₂⟩) ∨ (u.1 = ⟨j₂, k₂⟩ ∧ v.1 = ⟨j₁, k₁⟩) := by
  rw [spanningCoe_map_emb', SimpleGraph.map_adj] at huv
  rcases huv with ⟨a, b, hab, rfl, rfl⟩
  have hbg := Subgraph.adj_sub _ hab
  rcases a with x | y <;> rcases b with x' | y'
  · simp at hbg
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩
  · simp at hbg

private lemma patchBridge_pair_eq {r : ℕ} {sizes : Fin r → ℕ}
    {ls : (Σ j : Fin r, Fin (sizes j)) → ℕ}
    {M : Digraph (Fin r)} (hM : M.IsTournament)
    {p₁ p₂ : {p : (Σ j : Fin r, Fin (sizes j)) × (Σ j : Fin r, Fin (sizes j)) //
      M.Adj p.1.1 p.2.1}}
    {K₁ : (BG (ls p₁.1.1) (ls p₁.1.2)).Subgraph}
    {K₂ : (BG (ls p₂.1.1) (ls p₂.1.2)).Subgraph}
    {u v : Σ p : (Σ j : Fin r, Fin (sizes j)), LPoint (ls p)}
    (h₁ : (K₁.map (patchBridgeEmb ls (hM.isLoopless.ne_of_adj p₁.2)
      p₁.1.1.2 p₁.1.2.2).toHom).spanningCoe.Adj u v)
    (h₂ : (K₂.map (patchBridgeEmb ls (hM.isLoopless.ne_of_adj p₂.2)
      p₂.1.1.2 p₂.1.2.2).toHom).spanningCoe.Adj u v) :
    p₁ = p₂ := by
  apply Subtype.ext
  rcases mem_patchBridge_adj (hM.isLoopless.ne_of_adj p₁.2) p₁.1.1.2 p₁.1.2.2 h₁ with
    ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;>
  rcases mem_patchBridge_adj (hM.isLoopless.ne_of_adj p₂.2) p₂.1.1.2 p₂.1.2.2 h₂ with
    ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
  · exact Prod.ext (hu1.symm.trans hu2) (hv1.symm.trans hv2)
  · exact absurd (congrArg Sigma.fst (hu1.symm.trans hu2) ▸
      congrArg Sigma.fst (hv1.symm.trans hv2) ▸ p₁.2) (hM.isOriented.not_adj_symm p₂.2)
  · exact absurd (congrArg Sigma.fst (hu1.symm.trans hu2) ▸
      congrArg Sigma.fst (hv1.symm.trans hv2) ▸ p₁.2) (hM.isOriented.not_adj_symm p₂.2)
  · exact Prod.ext (hv1.symm.trans hv2) (hu1.symm.trans hu2)

/-- `patchDecomp` is an `H`-decomposition of the patched complete multipartite graph whenever
every block and bridge is an `H`-decomposition. -/
theorem isHDecomposition_patchDecomp {r : ℕ} {sizes : Fin r → ℕ}
    {ls : (Σ j : Fin r, Fin (sizes j)) → ℕ} {W : Type*} {H : SimpleGraph W}
    {ιBlock : Fin r → Type*}
    {ιBridge : ∀ j₁ j₂ : Fin r, Fin (sizes j₁) → Fin (sizes j₂) → Type*}
    {M : Digraph (Fin r)} (hM : M.IsTournament)
    {D_block : ∀ j : Fin r, ιBlock j → (MG (fun k : Fin (sizes j) ↦ ls ⟨j, k⟩)).Subgraph}
    {D_bridge : ∀ (j₁ j₂ : Fin r) (k₁ : Fin (sizes j₁)) (k₂ : Fin (sizes j₂)),
      M.Adj j₁ j₂ → ιBridge j₁ j₂ k₁ k₂ → (BG (ls ⟨j₁, k₁⟩) (ls ⟨j₂, k₂⟩)).Subgraph}
    (hBlock : ∀ j : Fin r,
      (MG (fun k : Fin (sizes j) ↦ ls ⟨j, k⟩)).IsHDecomposition H (D_block j))
    (hBridge : ∀ (j₁ j₂ : Fin r) (k₁ : Fin (sizes j₁)) (k₂ : Fin (sizes j₂))
      (hadj : M.Adj j₁ j₂),
      (BG (ls ⟨j₁, k₁⟩) (ls ⟨j₂, k₂⟩)).IsHDecomposition H (D_bridge j₁ j₂ k₁ k₂ hadj)) :
    (completeMultipartiteGraph
        (fun p : (Σ j : Fin r, Fin (sizes j)) ↦ LPoint (ls p))).IsHDecomposition
      H (patchDecomp hM D_block D_bridge) := by
  rw [isHDecomposition_iff]
  refine ⟨fun idx ↦ ?_, fun idx₁ idx₂ hne ↦ ?_,
    le_antisymm (iSup_le fun idx ↦ (patchDecomp hM D_block D_bridge idx).spanningCoe_le)
      fun u v huv ↦ ?_⟩
  · rcases idx with ⟨j, i⟩ | ⟨p, q⟩
    · obtain ⟨ei⟩ := (hBlock j).iso i
      exact ⟨((patchBlockEmb ls j).toCopy.isoSubgraphMap (D_block j i)).symm.trans ei⟩
    · obtain ⟨ei⟩ := (hBridge p.1.1.1 p.1.2.1 p.1.1.2 p.1.2.2 p.2).iso q
      exact ⟨((patchBridgeEmb ls (hM.isLoopless.ne_of_adj p.2)
        p.1.1.2 p.1.2.2).toCopy.isoSubgraphMap
        (D_bridge p.1.1.1 p.1.2.1 p.1.1.2 p.1.2.2 p.2 q)).symm.trans ei⟩
  · dsimp only; rw [SimpleGraph.disjoint_left]; intro u v h₁ h₂
    rcases idx₁ with ⟨j₁, i₁⟩ | ⟨p₁, q₁⟩ <;> rcases idx₂ with ⟨j₂, i₂⟩ | ⟨p₂, q₂⟩
    · rcases mem_patchBlock_adj j₁ h₁ with ⟨hu1, _⟩
      rcases mem_patchBlock_adj j₂ h₂ with ⟨hu2, _⟩
      have hj : j₁ = j₂ := hu1.symm.trans hu2; subst hj
      have hi : i₁ ≠ i₂ := fun heq ↦ hne (by rw [heq])
      let f := patchBlockEmb ls j₁
      change ((D_block j₁ i₁).map f.toHom).spanningCoe.Adj u v at h₁
      change ((D_block j₁ i₂).map f.toHom).spanningCoe.Adj u v at h₂
      rw [spanningCoe_map_emb', SimpleGraph.map_adj] at h₁ h₂
      rcases h₁ with ⟨a₁, b₁, ha₁, rfl, rfl⟩; rcases h₂ with ⟨a₂, b₂, ha₂, ha, hb⟩
      have ha' := f.injective ha; have hb' := f.injective hb; subst ha'; subst hb'
      exact SimpleGraph.disjoint_left.mp ((hBlock j₁).pairwise_disjoint hi) a₂ b₂ ha₁ ha₂
    · rcases mem_patchBlock_adj j₁ h₁ with ⟨hu1, hv1⟩
      rcases mem_patchBridge_adj (hM.isLoopless.ne_of_adj p₂.2) p₂.1.1.2 p₂.1.2.2 h₂ with
        ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
      · exact hM.isLoopless.ne_of_adj p₂.2 ((congrArg Sigma.fst hu2).symm.trans
          (hu1.trans (hv1.symm.trans (congrArg Sigma.fst hv2))))
      · exact hM.isLoopless.ne_of_adj p₂.2 ((congrArg Sigma.fst hu2).symm.trans
          (hu1.trans (hv1.symm.trans (congrArg Sigma.fst hv2)))).symm
    · rcases mem_patchBridge_adj (hM.isLoopless.ne_of_adj p₁.2) p₁.1.1.2 p₁.1.2.2 h₁ with
        ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;>
      rcases mem_patchBlock_adj j₂ h₂ with ⟨hu2, hv2⟩
      · exact hM.isLoopless.ne_of_adj p₁.2 ((congrArg Sigma.fst hu1).symm.trans
          (hu2.trans (hv2.symm.trans (congrArg Sigma.fst hv1))))
      · exact hM.isLoopless.ne_of_adj p₁.2 ((congrArg Sigma.fst hu1).symm.trans
          (hu2.trans (hv2.symm.trans (congrArg Sigma.fst hv1)))).symm
    · have hp : p₁ = p₂ := patchBridge_pair_eq hM h₁ h₂; subst hp
      have hq : q₁ ≠ q₂ := fun heq ↦ hne (by rw [heq])
      let f := patchBridgeEmb ls (hM.isLoopless.ne_of_adj p₁.2) p₁.1.1.2 p₁.1.2.2
      change ((D_bridge p₁.1.1.1 p₁.1.2.1 p₁.1.1.2 p₁.1.2.2 p₁.2 q₁).map
        f.toHom).spanningCoe.Adj u v at h₁
      change ((D_bridge p₁.1.1.1 p₁.1.2.1 p₁.1.1.2 p₁.1.2.2 p₁.2 q₂).map
        f.toHom).spanningCoe.Adj u v at h₂
      rw [spanningCoe_map_emb', SimpleGraph.map_adj] at h₁ h₂
      rcases h₁ with ⟨a₁, b₁, ha₁, rfl, rfl⟩; rcases h₂ with ⟨a₂, b₂, ha₂, ha, hb⟩
      have ha' := f.injective ha; have hb' := f.injective hb; subst ha'; subst hb'
      exact SimpleGraph.disjoint_left.mp
        ((hBridge p₁.1.1.1 p₁.1.2.1 p₁.1.1.2 p₁.1.2.2 p₁.2).pairwise_disjoint hq) a₂ b₂ ha₁ ha₂
  · rw [iSup_adj]; rcases u with ⟨⟨j₁, k₁⟩, x⟩; rcases v with ⟨⟨j₂, k₂⟩, y⟩
    have hne_pair : (⟨j₁, k₁⟩ : Σ j : Fin r, Fin (sizes j)) ≠ ⟨j₂, k₂⟩ := huv
    by_cases hj : j₁ = j₂
    · subst hj
      obtain ⟨i, hi⟩ := iSup_adj.mp (by
        rw [(hBlock j₁).iSup_eq]
        exact fun (heq : k₁ = k₂) ↦ hne_pair (congrArg (Sigma.mk j₁) heq) :
        (⨆ i, (D_block j₁ i).spanningCoe).Adj ⟨k₁, x⟩ ⟨k₂, y⟩)
      refine ⟨.inl ⟨j₁, i⟩, ?_⟩
      rw [patchDecomp_inl, spanningCoe_map_emb', SimpleGraph.map_adj]
      exact ⟨⟨k₁, x⟩, ⟨k₂, y⟩, hi, rfl, rfl⟩
    · rcases hM.adj_or_adj hj with hadj | hadj
      · obtain ⟨q, hq⟩ := iSup_adj.mp (by rw [(hBridge j₁ j₂ k₁ k₂ hadj).iSup_eq]; simp :
          (⨆ q, (D_bridge j₁ j₂ k₁ k₂ hadj q).spanningCoe).Adj (.inl x) (.inr y))
        refine ⟨.inr ⟨⟨(⟨j₁, k₁⟩, ⟨j₂, k₂⟩), hadj⟩, q⟩, ?_⟩
        rw [patchDecomp_inr, spanningCoe_map_emb', SimpleGraph.map_adj]
        exact ⟨.inl x, .inr y, hq, rfl, rfl⟩
      · obtain ⟨q, hq⟩ := iSup_adj.mp (by rw [(hBridge j₂ j₁ k₂ k₁ hadj).iSup_eq]; simp :
          (⨆ q, (D_bridge j₂ j₁ k₂ k₁ hadj q).spanningCoe).Adj (.inr x) (.inl y))
        refine ⟨.inr ⟨⟨(⟨j₂, k₂⟩, ⟨j₁, k₁⟩), hadj⟩, q⟩, ?_⟩
        rw [patchDecomp_inr, spanningCoe_map_emb', SimpleGraph.map_adj]
        exact ⟨.inr x, .inl y, hq, rfl, rfl⟩

/-- A colouring weakly colours `patchDecomp` iff its restrictions weakly colour every block
and every bridge. -/
theorem isWeakDecompColoring_patchDecomp_iff {r : ℕ} {sizes : Fin r → ℕ}
    {ls : (Σ j : Fin r, Fin (sizes j)) → ℕ} {α : Type*}
    {ιBlock : Fin r → Type*}
    {ιBridge : ∀ j₁ j₂ : Fin r, Fin (sizes j₁) → Fin (sizes j₂) → Type*}
    {M : Digraph (Fin r)} (hM : M.IsTournament)
    {D_block : ∀ j : Fin r, ιBlock j → (MG (fun k : Fin (sizes j) ↦ ls ⟨j, k⟩)).Subgraph}
    {D_bridge : ∀ (j₁ j₂ : Fin r) (k₁ : Fin (sizes j₁)) (k₂ : Fin (sizes j₂)),
      M.Adj j₁ j₂ → ιBridge j₁ j₂ k₁ k₂ → (BG (ls ⟨j₁, k₁⟩) (ls ⟨j₂, k₂⟩)).Subgraph}
    (φ : (Σ p : (Σ j : Fin r, Fin (sizes j)), LPoint (ls p)) → α) :
    IsWeakDecompColoring (patchDecomp hM D_block D_bridge) φ ↔
      (∀ j : Fin r, IsWeakDecompColoring (D_block j) (fun ⟨k, x⟩ ↦ φ ⟨⟨j, k⟩, x⟩)) ∧
      (∀ (j₁ j₂ : Fin r) (k₁ : Fin (sizes j₁)) (k₂ : Fin (sizes j₂)) (hadj : M.Adj j₁ j₂),
        IsWeakDecompColoring (D_bridge j₁ j₂ k₁ k₂ hadj)
          (Sum.elim (fun x ↦ φ ⟨⟨j₁, k₁⟩, x⟩) (fun y ↦ φ ⟨⟨j₂, k₂⟩, y⟩))) := by
  simp only [isWeakDecompColoring_iff]
  constructor
  · intro h; refine ⟨fun j i ↦ ?_, fun j₁ j₂ k₁ k₂ hadj q ↦ ?_⟩
    · obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, huv⟩ := h (.inl ⟨j, i⟩)
      exact ⟨a, ha, b, hb, huv⟩
    · obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, huv⟩ :=
        h (.inr ⟨⟨(⟨j₁, k₁⟩, ⟨j₂, k₂⟩), hadj⟩, q⟩)
      exact ⟨a, ha, b, hb, by rcases a with x | y <;> rcases b with x' | y' <;> exact huv⟩
  · rintro ⟨hBl, hBr⟩ (⟨j, i⟩ | ⟨p, q⟩)
    · obtain ⟨a, ha, b, hb, hab⟩ := hBl j i
      exact ⟨patchBlockEmb ls j a, ⟨a, ha, rfl⟩, patchBlockEmb ls j b, ⟨b, hb, rfl⟩, hab⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := hBr p.1.1.1 p.1.2.1 p.1.1.2 p.1.2.2 p.2 q
      exact ⟨patchBridgeEmb ls (hM.isLoopless.ne_of_adj p.2) p.1.1.2 p.1.2.2 a, ⟨a, ha, rfl⟩,
        patchBridgeEmb ls (hM.isLoopless.ne_of_adj p.2) p.1.1.2 p.1.2.2 b, ⟨b, hb, rfl⟩,
        by rcases a with x | y <;> rcases b with x' | y' <;> exact hab⟩

/-- Transported multipartite patching decomposition on `MG ls` (`Fin h`) along
`sigmaEquivFin sizes hh`. -/
def patchDecompFin {r h : ℕ} {sizes : Fin r → ℕ} (hh : ∑ j : Fin r, sizes j = h)
    {ls : Fin h → ℕ} {ιBlock : Fin r → Type*}
    {ιBridge : ∀ j₁ j₂ : Fin r, Fin (sizes j₁) → Fin (sizes j₂) → Type*}
    {M : Digraph (Fin r)} (hM : M.IsTournament)
    (D_block : ∀ j : Fin r, ιBlock j →
      (MG (fun k : Fin (sizes j) ↦ ls (sigmaEquivFin sizes hh ⟨j, k⟩))).Subgraph)
    (D_bridge : ∀ (j₁ j₂ : Fin r) (k₁ : Fin (sizes j₁)) (k₂ : Fin (sizes j₂)),
      M.Adj j₁ j₂ → ιBridge j₁ j₂ k₁ k₂ →
        (BG (ls (sigmaEquivFin sizes hh ⟨j₁, k₁⟩))
            (ls (sigmaEquivFin sizes hh ⟨j₂, k₂⟩))).Subgraph) :
    PatchIdx sizes M ιBlock ιBridge → (MG ls).Subgraph :=
  fun idx ↦ (patchDecomp hM D_block D_bridge idx).map
    (mgCongrLeft (sigmaEquivFin sizes hh) ls).toHom

theorem patchDecompFin_def {r h : ℕ} {sizes : Fin r → ℕ} (hh : ∑ j : Fin r, sizes j = h)
    {ls : Fin h → ℕ} {ιBlock : Fin r → Type*}
    {ιBridge : ∀ j₁ j₂ : Fin r, Fin (sizes j₁) → Fin (sizes j₂) → Type*}
    {M : Digraph (Fin r)} (hM : M.IsTournament)
    (D_block : ∀ j : Fin r, ιBlock j →
      (MG (fun k : Fin (sizes j) ↦ ls (sigmaEquivFin sizes hh ⟨j, k⟩))).Subgraph)
    (D_bridge : ∀ (j₁ j₂ : Fin r) (k₁ : Fin (sizes j₁)) (k₂ : Fin (sizes j₂)),
      M.Adj j₁ j₂ → ιBridge j₁ j₂ k₁ k₂ →
        (BG (ls (sigmaEquivFin sizes hh ⟨j₁, k₁⟩))
            (ls (sigmaEquivFin sizes hh ⟨j₂, k₂⟩))).Subgraph)
    (idx : PatchIdx sizes M ιBlock ιBridge) :
    patchDecompFin hh hM D_block D_bridge idx =
      (patchDecomp hM D_block D_bridge idx).map
        (mgCongrLeft (sigmaEquivFin sizes hh) ls).toHom := by rfl

/-- `patchDecompFin` is an `H`-decomposition of `MG ls`. -/
theorem isHDecomposition_patchDecompFin {r h : ℕ} {sizes : Fin r → ℕ}
    (hh : ∑ j : Fin r, sizes j = h) {ls : Fin h → ℕ} {W : Type*} {H : SimpleGraph W}
    {ιBlock : Fin r → Type*}
    {ιBridge : ∀ j₁ j₂ : Fin r, Fin (sizes j₁) → Fin (sizes j₂) → Type*}
    {M : Digraph (Fin r)} (hM : M.IsTournament)
    {D_block : ∀ j : Fin r, ιBlock j →
      (MG (fun k : Fin (sizes j) ↦ ls (sigmaEquivFin sizes hh ⟨j, k⟩))).Subgraph}
    {D_bridge : ∀ (j₁ j₂ : Fin r) (k₁ : Fin (sizes j₁)) (k₂ : Fin (sizes j₂)),
      M.Adj j₁ j₂ → ιBridge j₁ j₂ k₁ k₂ →
        (BG (ls (sigmaEquivFin sizes hh ⟨j₁, k₁⟩))
            (ls (sigmaEquivFin sizes hh ⟨j₂, k₂⟩))).Subgraph}
    (hBlock : ∀ j : Fin r,
      (MG (fun k : Fin (sizes j) ↦ ls (sigmaEquivFin sizes hh ⟨j, k⟩))).IsHDecomposition
        H (D_block j))
    (hBridge : ∀ (j₁ j₂ : Fin r) (k₁ : Fin (sizes j₁)) (k₂ : Fin (sizes j₂))
      (hadj : M.Adj j₁ j₂),
      (BG (ls (sigmaEquivFin sizes hh ⟨j₁, k₁⟩))
          (ls (sigmaEquivFin sizes hh ⟨j₂, k₂⟩))).IsHDecomposition
        H (D_bridge j₁ j₂ k₁ k₂ hadj)) :
    (MG ls).IsHDecomposition H (patchDecompFin hh hM D_block D_bridge) := by
  have hmap : patchDecompFin hh hM D_block D_bridge = fun idx ↦
      (patchDecomp hM D_block D_bridge idx).map (mgCongrLeft (sigmaEquivFin sizes hh) ls).toHom :=
    funext (patchDecompFin_def hh hM D_block D_bridge)
  rw [hmap]
  exact (isHDecomposition_patchDecomp hM hBlock hBridge).congr
    (mgCongrLeft (sigmaEquivFin sizes hh) ls) SimpleGraph.Iso.refl

/-- Weak colouring characterization for `patchDecompFin`. -/
theorem isWeakDecompColoring_patchDecompFin_iff {r h : ℕ} {sizes : Fin r → ℕ}
    (hh : ∑ j : Fin r, sizes j = h) {ls : Fin h → ℕ} {α : Type*}
    {ιBlock : Fin r → Type*}
    {ιBridge : ∀ j₁ j₂ : Fin r, Fin (sizes j₁) → Fin (sizes j₂) → Type*}
    {M : Digraph (Fin r)} (hM : M.IsTournament)
    {D_block : ∀ j : Fin r, ιBlock j →
      (MG (fun k : Fin (sizes j) ↦ ls (sigmaEquivFin sizes hh ⟨j, k⟩))).Subgraph}
    {D_bridge : ∀ (j₁ j₂ : Fin r) (k₁ : Fin (sizes j₁)) (k₂ : Fin (sizes j₂)),
      M.Adj j₁ j₂ → ιBridge j₁ j₂ k₁ k₂ →
        (BG (ls (sigmaEquivFin sizes hh ⟨j₁, k₁⟩))
            (ls (sigmaEquivFin sizes hh ⟨j₂, k₂⟩))).Subgraph}
    (φ : (Σ i : Fin h, LPoint (ls i)) → α) :
    IsWeakDecompColoring (patchDecompFin hh hM D_block D_bridge) φ ↔
      (∀ j : Fin r, IsWeakDecompColoring (D_block j)
        (fun ⟨k, x⟩ ↦ φ ⟨sigmaEquivFin sizes hh ⟨j, k⟩, x⟩)) ∧
      (∀ (j₁ j₂ : Fin r) (k₁ : Fin (sizes j₁)) (k₂ : Fin (sizes j₂)) (hadj : M.Adj j₁ j₂),
        IsWeakDecompColoring (D_bridge j₁ j₂ k₁ k₂ hadj)
          (Sum.elim (fun x ↦ φ ⟨sigmaEquivFin sizes hh ⟨j₁, k₁⟩, x⟩)
            (fun y ↦ φ ⟨sigmaEquivFin sizes hh ⟨j₂, k₂⟩, y⟩))) := by
  have hmap : patchDecompFin hh hM D_block D_bridge = fun idx ↦
      (patchDecomp hM D_block D_bridge idx).map (mgCongrLeft (sigmaEquivFin sizes hh) ls).toHom :=
    funext (patchDecompFin_def hh hM D_block D_bridge)
  rw [hmap, isWeakDecompColoring_map_iff, isWeakDecompColoring_patchDecomp_iff]; rfl

/-- Alt-colouring characterization for `patchDecompFin`. -/
theorem isAltColoring_patchDecompFin_iff {r h : ℕ} {sizes : Fin r → ℕ}
    (hh : ∑ j : Fin r, sizes j = h) {ls : Fin h → ℕ} {α : Type*}
    {ιBlock : Fin r → Type*}
    {ιBridge : ∀ j₁ j₂ : Fin r, Fin (sizes j₁) → Fin (sizes j₂) → Type*}
    {M : Digraph (Fin r)} (hM : M.IsTournament)
    {D_block : ∀ j : Fin r, ιBlock j →
      (MG (fun k : Fin (sizes j) ↦ ls (sigmaEquivFin sizes hh ⟨j, k⟩))).Subgraph}
    {D_bridge : ∀ (j₁ j₂ : Fin r) (k₁ : Fin (sizes j₁)) (k₂ : Fin (sizes j₂)),
      M.Adj j₁ j₂ → ιBridge j₁ j₂ k₁ k₂ →
        (BG (ls (sigmaEquivFin sizes hh ⟨j₁, k₁⟩))
            (ls (sigmaEquivFin sizes hh ⟨j₂, k₂⟩))).Subgraph}
    (φ : (Σ i : Fin h, LPoint (ls i)) → α) :
    IsAltColoring (patchDecompFin hh hM D_block D_bridge) φ ↔
      (∀ j : Fin r, IsAltColoring (D_block j)
        (fun ⟨k, x⟩ ↦ φ ⟨sigmaEquivFin sizes hh ⟨j, k⟩, x⟩)) ∧
      (∀ (j₁ j₂ : Fin r) (k₁ : Fin (sizes j₁)) (k₂ : Fin (sizes j₂)) (hadj : M.Adj j₁ j₂),
        IsWeakDecompColoring (D_bridge j₁ j₂ k₁ k₂ hadj)
          (Sum.elim (fun x ↦ φ ⟨sigmaEquivFin sizes hh ⟨j₁, k₁⟩, x⟩)
            (fun y ↦ φ ⟨sigmaEquivFin sizes hh ⟨j₂, k₂⟩, y⟩))) := by
  simp only [isAltColoring_iff, isWeakDecompColoring_patchDecompFin_iff]
  constructor
  · rintro ⟨⟨hBl, hBr⟩, halt⟩
    exact ⟨fun j ↦ ⟨hBl j, fun k x y hxy ↦ halt (sigmaEquivFin sizes hh ⟨j, k⟩) x y hxy⟩, hBr⟩
  · rintro ⟨hBl, hBr⟩
    refine ⟨⟨fun j ↦ (hBl j).1, hBr⟩, fun i x y hxy ↦ ?_⟩
    obtain ⟨⟨j, k⟩, rfl⟩ := (sigmaEquivFin sizes hh).surjective i
    exact (hBl j).2 k x y hxy

private lemma sigmaEquivFin_ones (m : ℕ) (j : Fin m) (k : Fin 1) :
    sigmaEquivFin (fun _ : Fin m ↦ 1) (by simp) ⟨j, k⟩ = j := by
  ext; simp [Fin.fin_one_eq_zero k]

/-- Index type for `alphaPatchDecomp m ls`. -/
abbrev AlphaPatchIdx (m : ℕ) (ls : Fin m → ℕ) : Type :=
  PatchIdx (fun _ : Fin m ↦ 1) (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin m)))
    (fun _ ↦ Empty) (PairBridgeIdx (fun _ : Fin m ↦ 1) (by simp) ls)

/-- The uniform-block `α`-patching decomposition `Δ_{[m]}(D_α)` on `MG ls` (`ls : Fin m → ℕ`). -/
def alphaPatchDecomp (m : ℕ) (ls : Fin m → ℕ) : AlphaPatchIdx m ls → (MG ls).Subgraph :=
  patchDecompFin (by simp) (ls := ls)
    (Digraph.isTournament_ofLinearOrder (inferInstance : LinearOrder (Fin m)))
    (fun _ (_ : Empty) ↦ ⊥)
    (fun j₁ j₂ k₁ k₂ _ ↦ alphaDecomp
      (ls (sigmaEquivFin (fun _ : Fin m ↦ 1) (by simp) ⟨j₁, k₁⟩))
      (ls (sigmaEquivFin (fun _ : Fin m ↦ 1) (by simp) ⟨j₂, k₂⟩)))

theorem alphaPatchDecomp_def (m : ℕ) (ls : Fin m → ℕ) :
    alphaPatchDecomp m ls = patchDecompFin (by simp) (ls := ls)
      (Digraph.isTournament_ofLinearOrder (inferInstance : LinearOrder (Fin m)))
      (fun _ (_ : Empty) ↦ ⊥)
      (fun j₁ j₂ k₁ k₂ _ ↦ alphaDecomp
        (ls (sigmaEquivFin (fun _ : Fin m ↦ 1) (by simp) ⟨j₁, k₁⟩))
        (ls (sigmaEquivFin (fun _ : Fin m ↦ 1) (by simp) ⟨j₂, k₂⟩))) := by rfl

/-- `alphaPatchDecomp m ls` is a `4`-cycle decomposition of `MG ls`. -/
theorem isHDecomposition_alphaPatchDecomp (m : ℕ) (ls : Fin m → ℕ) :
    (MG ls).IsHDecomposition (cycleGraph 4) (alphaPatchDecomp m ls) := by
  rw [alphaPatchDecomp_def]
  refine isHDecomposition_patchDecompFin (by simp)
    (Digraph.isTournament_ofLinearOrder inferInstance) (fun j ↦ ?_)
    (fun _ _ _ _ _ ↦ isHDecomposition_alphaDecomp _ _)
  rw [isHDecomposition_iff]
  refine ⟨fun i ↦ Empty.elim i, fun i ↦ Empty.elim i, ?_⟩
  ext ⟨k₁, x₁⟩ ⟨k₂, x₂⟩
  simp [Fin.fin_one_eq_zero k₁, Fin.fin_one_eq_zero k₂]

private lemma alphaDecomp_weak_cast' {h : ℕ} {ls : Fin h → ℕ} {α : Type*}
    {φ : (Σ i : Fin h, LPoint (ls i)) → α} {i₁ i₁' i₂ i₂' : Fin h}
    (h₁ : i₁ = i₁') (h₂ : i₂ = i₂') :
    IsWeakDecompColoring (alphaDecomp (ls i₁) (ls i₂))
      (Sum.elim (fun x ↦ φ ⟨i₁, x⟩) (fun y ↦ φ ⟨i₂, y⟩)) ↔
      IsWeakDecompColoring (alphaDecomp (ls i₁') (ls i₂'))
        (Sum.elim (fun x ↦ φ ⟨i₁', x⟩) (fun y ↦ φ ⟨i₂', y⟩)) := by
  subst h₁; subst h₂; rfl

/-- Weak colouring characterization for `alphaPatchDecomp`. -/
theorem isWeakDecompColoring_alphaPatchDecomp_iff (m : ℕ) (ls : Fin m → ℕ) {α : Type*}
    (φ : (Σ i : Fin m, LPoint (ls i)) → α) :
    IsWeakDecompColoring (alphaPatchDecomp m ls) φ ↔
      ∀ j₁ j₂ : Fin m, j₁ < j₂ →
        IsWeakDecompColoring (alphaDecomp (ls j₁) (ls j₂))
          (Sum.elim (fun x ↦ φ ⟨j₁, x⟩) (fun y ↦ φ ⟨j₂, y⟩)) := by
  rw [alphaPatchDecomp_def]
  simp only [isWeakDecompColoring_patchDecompFin_iff, Digraph.ofLinearOrder_adj]
  constructor
  · rintro ⟨_, hBr⟩ j₁ j₂ hlt
    exact (alphaDecomp_weak_cast' (sigmaEquivFin_ones m j₁ 0)
      (sigmaEquivFin_ones m j₂ 0)).mp (hBr j₁ j₂ 0 0 hlt)
  · intro h
    refine ⟨fun _ ↦ isWeakDecompColoring_iff.mpr Empty.elim, fun j₁ j₂ k₁ k₂ hlt ↦ ?_⟩
    exact (alphaDecomp_weak_cast' (sigmaEquivFin_ones m j₁ k₁)
      (sigmaEquivFin_ones m j₂ k₂)).mpr (h j₁ j₂ hlt)

/-- Every part-alternating `2`-colouring of `MG ls` is an alt-colouring of
`alphaPatchDecomp m ls`. -/
theorem isAltColoring_alphaPatchDecomp_of_alt {m : ℕ} {ls : Fin m → ℕ}
    {φ : (Σ i : Fin m, LPoint (ls i)) → Fin 2}
    (halt : ∀ (i : Fin m) (x y : LPoint (ls i)), x ⋖ y → φ ⟨i, x⟩ ≠ φ ⟨i, y⟩) :
    IsAltColoring (alphaPatchDecomp m ls) φ := by
  rw [isAltColoring_iff, isWeakDecompColoring_alphaPatchDecomp_iff]
  exact ⟨fun j₁ _ _ ↦ isWeakDecompColoring_alphaDecomp_of_inl (halt j₁), halt⟩

/-- Third-coordinate colouring is a super-alt-colouring of `alphaPatchDecomp m ls`. -/
theorem isSuperAltColoring_alphaPatchDecomp_trd (m : ℕ) (ls : Fin m → ℕ) :
    IsSuperAltColoring (alphaPatchDecomp m ls)
      (fun ⟨_, x⟩ ↦ x.trd : (Σ i : Fin m, LPoint (ls i)) → Fin 2) := by
  have htrd_alt : ∀ (i : Fin m) (x y : LPoint (ls i)), x ⋖ y → x.trd ≠ y.trd := by
    intro i x y hxy heq
    rw [LPoint.covBy_iff, LPoint.equivFin_apply, LPoint.equivFin_apply] at hxy
    have hval := congrArg Fin.val heq; have hx := x.trd.isLt; have hy := y.trd.isLt; omega
  rw [isSuperAltColoring_iff]
  refine ⟨isAltColoring_alphaPatchDecomp_of_alt htrd_alt, fun i hi u v hu hv ↦ ?_⟩
  change u.trd ≠ v.trd; rw [isMax_lpoint_trd hu, isMin_lpoint_trd hv]; decide

end MultipartitePatching

section AlphaBetaDecomp

private lemma sigmaEquivFin_two_two (j k : Fin 2) :
    sigmaEquivFin (fun _ : Fin 2 ↦ 2) (by decide : ∑ _j : Fin 2, 2 = 4) ⟨j, k⟩ =
      match j, k with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 3 := by
  fin_cases j <;> fin_cases k <;> decide

/-- Index type for `abDecomp ls`. -/
abbrev AbDecompIdx (ls : Fin 4 → ℕ) : Type :=
  PatchIdx (fun _ : Fin 2 ↦ 2) (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin 2)))
    (fun j ↦ AlphaPatchIdx 2
      (fun k ↦ ls (sigmaEquivFin (fun _ : Fin 2 ↦ 2) (by decide) ⟨j, k⟩)))
    (PairBridgeIdx (fun _ : Fin 2 ↦ 2) (by decide) ls)

/-- `D_{2,2}(D_{[2]}(D_α), D_{[2]}(D_α); D_β)` on `MG ls` (`ls : Fin 4 → ℕ`). -/
def abDecomp (ls : Fin 4 → ℕ) : AbDecompIdx ls → (MG ls).Subgraph :=
  patchDecompFin (by decide) (ls := ls)
    (Digraph.isTournament_ofLinearOrder (inferInstance : LinearOrder (Fin 2)))
    (fun j ↦ alphaPatchDecomp 2
      (fun k ↦ ls (sigmaEquivFin (fun _ : Fin 2 ↦ 2) (by decide) ⟨j, k⟩)))
    (fun j₁ j₂ k₁ k₂ _ ↦ betaDecomp
      (ls (sigmaEquivFin (fun _ : Fin 2 ↦ 2) (by decide) ⟨j₁, k₁⟩))
      (ls (sigmaEquivFin (fun _ : Fin 2 ↦ 2) (by decide) ⟨j₂, k₂⟩)))

theorem abDecomp_def (ls : Fin 4 → ℕ) :
    abDecomp ls = patchDecompFin (by decide) (ls := ls)
      (Digraph.isTournament_ofLinearOrder (inferInstance : LinearOrder (Fin 2)))
      (fun j ↦ alphaPatchDecomp 2
        (fun k ↦ ls (sigmaEquivFin (fun _ : Fin 2 ↦ 2) (by decide) ⟨j, k⟩)))
      (fun j₁ j₂ k₁ k₂ _ ↦ betaDecomp
        (ls (sigmaEquivFin (fun _ : Fin 2 ↦ 2) (by decide) ⟨j₁, k₁⟩))
        (ls (sigmaEquivFin (fun _ : Fin 2 ↦ 2) (by decide) ⟨j₂, k₂⟩))) := by rfl

/-- `abDecomp ls` is a `4`-cycle decomposition of `MG ls`. -/
theorem isHDecomposition_abDecomp (ls : Fin 4 → ℕ) :
    (MG ls).IsHDecomposition (cycleGraph 4) (abDecomp ls) := by
  rw [abDecomp_def]
  exact isHDecomposition_patchDecompFin (by decide)
    (Digraph.isTournament_ofLinearOrder inferInstance)
    (fun j ↦ isHDecomposition_alphaPatchDecomp _ _)
    (fun _ _ _ _ _ ↦ isHDecomposition_betaDecomp _ _)

private lemma betaDecomp_weak_cast' {h : ℕ} {ls : Fin h → ℕ} {α : Type*}
    {φ : (Σ i : Fin h, LPoint (ls i)) → α} {i₁ i₁' i₂ i₂' : Fin h}
    (h₁ : i₁ = i₁') (h₂ : i₂ = i₂') :
    IsWeakDecompColoring (betaDecomp (ls i₁) (ls i₂))
      (Sum.elim (fun x ↦ φ ⟨i₁, x⟩) (fun y ↦ φ ⟨i₂, y⟩)) ↔
      IsWeakDecompColoring (betaDecomp (ls i₁') (ls i₂'))
        (Sum.elim (fun x ↦ φ ⟨i₁', x⟩) (fun y ↦ φ ⟨i₂', y⟩)) := by
  subst h₁; subst h₂; rfl

/-- Weak colouring characterization of `abDecomp`: `alphaDecomp` on `(0, 1)` and `(2, 3)`, and
`betaDecomp` across `{0, 1} × {2, 3}`. -/
theorem isWeakDecompColoring_abDecomp_iff (ls : Fin 4 → ℕ) {α : Type*}
    (φ : (Σ i : Fin 4, LPoint (ls i)) → α) :
    IsWeakDecompColoring (abDecomp ls) φ ↔
      IsWeakDecompColoring (alphaDecomp (ls 0) (ls 1))
        (Sum.elim (fun x ↦ φ ⟨0, x⟩) (fun y ↦ φ ⟨1, y⟩)) ∧
      IsWeakDecompColoring (alphaDecomp (ls 2) (ls 3))
        (Sum.elim (fun x ↦ φ ⟨2, x⟩) (fun y ↦ φ ⟨3, y⟩)) ∧
      (∀ i j : Fin 4, i.val < 2 → 2 ≤ j.val →
        IsWeakDecompColoring (betaDecomp (ls i) (ls j))
          (Sum.elim (fun x ↦ φ ⟨i, x⟩) (fun y ↦ φ ⟨j, y⟩))) := by
  rw [abDecomp_def, isWeakDecompColoring_patchDecompFin_iff]
  simp only [Digraph.ofLinearOrder_adj, isWeakDecompColoring_alphaPatchDecomp_iff]
  constructor
  · rintro ⟨hBl, hBr⟩
    refine ⟨?_, ?_, fun i j hi hj ↦ ?_⟩
    · exact (alphaDecomp_weak_cast' (sigmaEquivFin_two_two 0 0)
        (sigmaEquivFin_two_two 0 1)).mp (hBl 0 0 1 (by decide))
    · exact (alphaDecomp_weak_cast' (sigmaEquivFin_two_two 1 0)
        (sigmaEquivFin_two_two 1 1)).mp (hBl 1 0 1 (by decide))
    · fin_cases i <;> fin_cases j
      all_goals
        first
        | exact absurd hi (by decide)
        | exact absurd hj (by decide)
        | exact (betaDecomp_weak_cast' (sigmaEquivFin_two_two 0 0)
            (sigmaEquivFin_two_two 1 0)).mp (hBr 0 1 0 0 (by decide))
        | exact (betaDecomp_weak_cast' (sigmaEquivFin_two_two 0 0)
            (sigmaEquivFin_two_two 1 1)).mp (hBr 0 1 0 1 (by decide))
        | exact (betaDecomp_weak_cast' (sigmaEquivFin_two_two 0 1)
            (sigmaEquivFin_two_two 1 0)).mp (hBr 0 1 1 0 (by decide))
        | exact (betaDecomp_weak_cast' (sigmaEquivFin_two_two 0 1)
            (sigmaEquivFin_two_two 1 1)).mp (hBr 0 1 1 1 (by decide))
  · rintro ⟨h01, h23, hBr⟩
    refine ⟨fun j k₁ k₂ hlt ↦ ?_, fun j₁ j₂ k₁ k₂ hlt ↦ ?_⟩
    · fin_cases j <;> fin_cases k₁ <;> fin_cases k₂
      all_goals
        first
        | exact absurd hlt (by decide)
        | exact (alphaDecomp_weak_cast' (sigmaEquivFin_two_two 0 0)
            (sigmaEquivFin_two_two 0 1)).mpr h01
        | exact (alphaDecomp_weak_cast' (sigmaEquivFin_two_two 1 0)
            (sigmaEquivFin_two_two 1 1)).mpr h23
    · fin_cases j₁ <;> fin_cases j₂ <;> fin_cases k₁ <;> fin_cases k₂
      all_goals
        first
        | exact absurd hlt (by decide)
        | exact (betaDecomp_weak_cast' (sigmaEquivFin_two_two 0 0)
            (sigmaEquivFin_two_two 1 0)).mpr (hBr 0 2 (by decide) (by decide))
        | exact (betaDecomp_weak_cast' (sigmaEquivFin_two_two 0 0)
            (sigmaEquivFin_two_two 1 1)).mpr (hBr 0 3 (by decide) (by decide))
        | exact (betaDecomp_weak_cast' (sigmaEquivFin_two_two 0 1)
            (sigmaEquivFin_two_two 1 0)).mpr (hBr 1 2 (by decide) (by decide))
        | exact (betaDecomp_weak_cast' (sigmaEquivFin_two_two 0 1)
            (sigmaEquivFin_two_two 1 1)).mpr (hBr 1 3 (by decide) (by decide))

private lemma not_alphaFree_of_two_beta {l₀ l₂ l₃ : ℕ}
    {φ₀ : LPoint l₀ → Fin 2} {φ₂ : LPoint l₂ → Fin 2} {φ₃ : LPoint l₃ → Fin 2}
    (h02 : IsWeakDecompColoring (betaDecomp l₀ l₂) (Sum.elim φ₀ φ₂))
    (h03 : IsWeakDecompColoring (betaDecomp l₀ l₃) (Sum.elim φ₀ φ₃))
    (h23 : IsWeakDecompColoring (alphaDecomp l₂ l₃) (Sum.elim φ₂ φ₃))
    (hn0 : ¬ (IsAlphaFree φ₀ ∧ IsBetaFree φ₀))
    (hn2 : ¬ (IsAlphaFree φ₂ ∧ IsBetaFree φ₂))
    (hn3 : ¬ (IsAlphaFree φ₃ ∧ IsBetaFree φ₃)) : ¬ IsAlphaFree φ₀ := by
  intro ha0
  have hb0 : ¬ IsBetaFree φ₀ := fun hb ↦ hn0 ⟨ha0, hb⟩
  have hb2 : IsBetaFree φ₂ := betaDecomp_isBetaFree_inr_of_isAlphaFree_inl h02 ha0 hb0
  have hb3 : IsBetaFree φ₃ := betaDecomp_isBetaFree_inr_of_isAlphaFree_inl h03 ha0 hb0
  exact hn3 ⟨alphaDecomp_isAlphaFree_inr_of_isBetaFree_inl h23 hb2 (fun ha ↦ hn2 ⟨ha, hb2⟩), hb3⟩

private lemma not_alphaFree_of_two_beta_right {l₀ l₁ l₂ : ℕ}
    {φ₀ : LPoint l₀ → Fin 2} {φ₁ : LPoint l₁ → Fin 2} {φ₂ : LPoint l₂ → Fin 2}
    (h02 : IsWeakDecompColoring (betaDecomp l₀ l₂) (Sum.elim φ₀ φ₂))
    (h12 : IsWeakDecompColoring (betaDecomp l₁ l₂) (Sum.elim φ₁ φ₂))
    (h01 : IsWeakDecompColoring (alphaDecomp l₀ l₁) (Sum.elim φ₀ φ₁))
    (hn2 : ¬ (IsAlphaFree φ₂ ∧ IsBetaFree φ₂))
    (hn0 : ¬ (IsAlphaFree φ₀ ∧ IsBetaFree φ₀))
    (hn1 : ¬ (IsAlphaFree φ₁ ∧ IsBetaFree φ₁)) : ¬ IsAlphaFree φ₂ := by
  intro ha2
  have hb2 : ¬ IsBetaFree φ₂ := fun hb ↦ hn2 ⟨ha2, hb⟩
  have hb0 : IsBetaFree φ₀ := betaDecomp_isBetaFree_inl_of_isAlphaFree_inr h02 ha2 hb2
  have hb1 : IsBetaFree φ₁ := betaDecomp_isBetaFree_inl_of_isAlphaFree_inr h12 ha2 hb2
  exact hn1 ⟨alphaDecomp_isAlphaFree_inr_of_isBetaFree_inl h01 hb0 (fun ha ↦ hn0 ⟨ha, hb0⟩), hb1⟩

private lemma exists_alphaTwinCount_pos {l : ℕ} {φ : LPoint l → Fin 2} (h : ¬ IsAlphaFree φ) :
    ∃ c : Fin 2, 0 < alphaTwinCount φ c := by
  rw [isAlphaFree_iff_alphaTwinCount_eq_zero] at h
  by_cases h0 : alphaTwinCount φ 0 = 0
  · exact ⟨1, Nat.pos_of_ne_zero fun h1 ↦ h ⟨h0, h1⟩⟩
  · exact ⟨0, Nat.pos_of_ne_zero h0⟩

private lemma alphaTwinCount_opp_pos {l₁ l₂ : ℕ} {φ₁ : LPoint l₁ → Fin 2} {φ₂ : LPoint l₂ → Fin 2}
    {c : Fin 2} (hweak : IsWeakDecompColoring (alphaDecomp l₁ l₂) (Sum.elim φ₁ φ₂))
    (hc : 0 < alphaTwinCount φ₁ c) (hn2 : ¬ IsAlphaFree φ₂) :
    ∃ d : Fin 2, d ≠ c ∧ 0 < alphaTwinCount φ₂ d := by
  have hd : ∃ d : Fin 2, d ≠ c := by fin_cases c <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩]
  obtain ⟨d, hdc⟩ := hd; refine ⟨d, hdc, ?_⟩
  have hc2_zero : alphaTwinCount φ₂ c = 0 := by
    by_contra hnz
    have hc2 : 0 < alphaTwinCount φ₂ c := Nat.pos_of_ne_zero hnz
    rw [alphaTwinCount_pos_iff] at hc hc2
    obtain ⟨i₁, j₁, h10, h11⟩ := hc; obtain ⟨i₂, j₂, h20, h21⟩ := hc2
    have hdef : alphaDecomp l₁ l₂ =
        bipartitePairFourCycleDecomp (LPoint.alphaEquiv l₁) (LPoint.alphaEquiv l₂) :=
      funext (alphaDecomp_def l₁ l₂)
    rw [hdef, isWeakDecompColoring_bipartitePairFourCycle_iff] at hweak
    exact hweak (i₁, j₁) (i₂, j₂) (by
      simp only [LPoint.alphaEquiv_apply, Sum.elim_inl, Sum.elim_inr]
      exact ⟨h10.trans h11.symm, h20.trans h21.symm, h10.trans h20.symm⟩)
  rw [isAlphaFree_iff_alphaTwinCount_eq_zero] at hn2
  exact Nat.pos_of_ne_zero fun hd0 ↦ hn2 (by fin_cases c <;> fin_cases d <;> simp_all)

private lemma not_both_betaTwinCount_pos {l₁ l₂ : ℕ} {φ₁ : LPoint l₁ → Fin 2}
    {φ₂ : LPoint l₂ → Fin 2} {c : Fin 2}
    (hweak : IsWeakDecompColoring (betaDecomp l₁ l₂) (Sum.elim φ₁ φ₂))
    (h1 : 0 < betaTwinCount φ₁ c) (h2 : 0 < betaTwinCount φ₂ c) : False := by
  rw [betaTwinCount_pos_iff] at h1 h2
  obtain ⟨i₁, j₁, h10, h11⟩ := h1; obtain ⟨i₂, j₂, h20, h21⟩ := h2
  have hdef : betaDecomp l₁ l₂ =
      bipartitePairFourCycleDecomp (LPoint.betaEquiv l₁) (LPoint.betaEquiv l₂) :=
    funext (betaDecomp_def l₁ l₂)
  rw [hdef, isWeakDecompColoring_bipartitePairFourCycle_iff] at hweak
  exact hweak (i₁, j₁) (i₂, j₂) (by
    simp only [LPoint.betaEquiv_zero, LPoint.betaEquiv_one, Sum.elim_inl, Sum.elim_inr]
    exact ⟨h10.trans h11.symm, h20.trans h21.symm, h10.trans h20.symm⟩)

/-- **Lemma `lem: a b dec`**: for any positive `ls : Fin 4 → ℕ`, `abDecomp ls` is exclusively
partially alt-colourable. -/
theorem abDecomp_isExclusivelyPartiallyAltColorable {ls : Fin 4 → ℕ}
    (hls : ∀ i : Fin 4, 0 < ls i) :
    IsExclusivelyPartiallyAltColorable (abDecomp ls) := by
  rw [isExclusivelyPartiallyAltColorable_iff]
  intro φ hφ; rw [isPartiallyAltColoring_iff]; refine ⟨hφ, ?_⟩
  rw [isWeakDecompColoring_abDecomp_iff] at hφ
  rcases hφ with ⟨h01, h23, hB⟩
  have h02 := hB 0 2 (by decide) (by decide); have h03 := hB 0 3 (by decide) (by decide)
  have h12 := hB 1 2 (by decide) (by decide); have h13 := hB 1 3 (by decide) (by decide)
  by_contra hnone; push Not at hnone
  have hn : ∀ i : Fin 4, ¬ (IsAlphaFree (fun x ↦ φ ⟨i, x⟩) ∧
      IsBetaFree (fun x ↦ φ ⟨i, x⟩)) := fun i ↦ by
    obtain ⟨x, y, hxy, heq⟩ := hnone i (by rw [LPoint.card]; have := hls i; omega)
    rw [← lpoint_covBy_ne_iff_isAlphaFree_and_isBetaFree]; exact fun h ↦ h x y hxy heq
  have hna0 : ¬ IsAlphaFree (fun x ↦ φ ⟨0, x⟩) :=
    not_alphaFree_of_two_beta h02 h03 h23 (hn 0) (hn 2) (hn 3)
  have hna1 : ¬ IsAlphaFree (fun x ↦ φ ⟨1, x⟩) :=
    not_alphaFree_of_two_beta h12 h13 h23 (hn 1) (hn 2) (hn 3)
  have hna2 : ¬ IsAlphaFree (fun x ↦ φ ⟨2, x⟩) :=
    not_alphaFree_of_two_beta_right h02 h12 h01 (hn 2) (hn 0) (hn 1)
  have hna3 : ¬ IsAlphaFree (fun x ↦ φ ⟨3, x⟩) :=
    not_alphaFree_of_two_beta_right h03 h13 h01 (hn 3) (hn 0) (hn 1)
  obtain ⟨c, hc0⟩ := exists_alphaTwinCount_pos hna0
  obtain ⟨d, hdc, hd1⟩ := alphaTwinCount_opp_pos h01 hc0 hna1
  have hbt0 := alphaDecomp_betaTwinCount_pos_inl h01 hc0 hna1
  have hbt1 := alphaDecomp_betaTwinCount_pos_inr h01 hd1 hna0
  have hnb2 := (alphaDecomp_not_isBetaFree_of_not_isAlphaFree h23 hna2 hna3).1
  rw [isBetaFree_iff_betaTwinCount_eq_zero] at hnb2
  have hz_c : betaTwinCount (fun x ↦ φ ⟨2, x⟩) c = 0 := by
    by_contra hnz; exact not_both_betaTwinCount_pos h02 hbt0 (Nat.pos_of_ne_zero hnz)
  have hz_d : betaTwinCount (fun x ↦ φ ⟨2, x⟩) d = 0 := by
    by_contra hnz; exact not_both_betaTwinCount_pos h12 hbt1 (Nat.pos_of_ne_zero hnz)
  fin_cases c <;> fin_cases d
  · exact absurd rfl hdc
  · exact hnb2 ⟨hz_c, hz_d⟩
  · exact hnb2 ⟨hz_d, hz_c⟩
  · exact absurd rfl hdc

/-- Explicit `K_{4,4,4,8}` exclusively partially alt-colourable `4`-cycle decomposition. -/
theorem k4448_exclusivelyPartiallyAlt :
    (MG ![1, 1, 1, 2]).IsHDecomposition (cycleGraph 4) (abDecomp ![1, 1, 1, 2]) ∧
      IsExclusivelyPartiallyAltColorable (abDecomp ![1, 1, 1, 2]) :=
  ⟨isHDecomposition_abDecomp _, abDecomp_isExclusivelyPartiallyAltColorable fun i ↦ by
    fin_cases i <;> decide⟩

/-- Block sizes `[2, h - 4]` for `blockABDecomp`. -/
@[expose] def twoH4Sizes (h : ℕ) : Fin 2 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => h - 4

@[simp] private lemma twoH4Sizes_zero (h : ℕ) : twoH4Sizes h 0 = 2 := rfl
@[simp] private lemma twoH4Sizes_one (h : ℕ) : twoH4Sizes h 1 = h - 4 := rfl

theorem two_h_sub_four_sum (h : ℕ) (hh : 6 ≤ h) : ∑ j : Fin 2, twoH4Sizes h j = h - 2 := by
  rw [Fin.sum_univ_two, twoH4Sizes_zero, twoH4Sizes_one]; omega

private lemma sigmaEquivFin_two_h4 (h : ℕ) (hh : 6 ≤ h) :
    sigmaEquivFin (twoH4Sizes h) (two_h_sub_four_sum h hh) ⟨0, ⟨0, by simp⟩⟩ = ⟨0, by omega⟩ ∧
    sigmaEquivFin (twoH4Sizes h) (two_h_sub_four_sum h hh) ⟨0, ⟨1, by simp⟩⟩ = ⟨1, by omega⟩ ∧
    sigmaEquivFin (twoH4Sizes h) (two_h_sub_four_sum h hh)
      ⟨1, ⟨0, by rw [twoH4Sizes_one]; omega⟩⟩ = ⟨2, by omega⟩ ∧
    sigmaEquivFin (twoH4Sizes h) (two_h_sub_four_sum h hh)
      ⟨1, ⟨1, by rw [twoH4Sizes_one]; omega⟩⟩ = ⟨3, by omega⟩ := by
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
  · simp [sigmaEquivFin_val]
  · simp [sigmaEquivFin_val]
  · rw [sigmaEquivFin_val, Fin.sum_univ_def]; simp [List.finRange]
  · rw [sigmaEquivFin_val, Fin.sum_univ_def]; simp [List.finRange]

/-- Index type for `blockABDecomp h hh ls`. -/
abbrev BlockABIdx (h : ℕ) (hh : 6 ≤ h) (ls : Fin (h - 2) → ℕ) : Type :=
  PatchIdx (twoH4Sizes h) (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin 2)))
    (fun j ↦ AlphaPatchIdx (twoH4Sizes h j)
      (fun k ↦ ls (sigmaEquivFin (twoH4Sizes h) (two_h_sub_four_sum h hh) ⟨j, k⟩)))
    (PairBridgeIdx (twoH4Sizes h) (two_h_sub_four_sum h hh) ls)

/-- `D_{2, h-4}(D_{[2]}(D_α), D_{[h-4]}(D_α); D_β)` on `MG ls` (`6 ≤ h`, `ls : Fin (h - 2) → ℕ`).
-/
def blockABDecomp (h : ℕ) (hh : 6 ≤ h) (ls : Fin (h - 2) → ℕ) :
    BlockABIdx h hh ls → (MG ls).Subgraph :=
  patchDecompFin (two_h_sub_four_sum h hh) (ls := ls)
    (Digraph.isTournament_ofLinearOrder (inferInstance : LinearOrder (Fin 2)))
    (fun j ↦ alphaPatchDecomp (twoH4Sizes h j)
      (fun k ↦ ls (sigmaEquivFin (twoH4Sizes h) (two_h_sub_four_sum h hh) ⟨j, k⟩)))
    (fun j₁ j₂ k₁ k₂ _ ↦ betaDecomp
      (ls (sigmaEquivFin (twoH4Sizes h) (two_h_sub_four_sum h hh) ⟨j₁, k₁⟩))
      (ls (sigmaEquivFin (twoH4Sizes h) (two_h_sub_four_sum h hh) ⟨j₂, k₂⟩)))

theorem blockABDecomp_def (h : ℕ) (hh : 6 ≤ h) (ls : Fin (h - 2) → ℕ) :
    blockABDecomp h hh ls = patchDecompFin (two_h_sub_four_sum h hh) (ls := ls)
      (Digraph.isTournament_ofLinearOrder (inferInstance : LinearOrder (Fin 2)))
      (fun j ↦ alphaPatchDecomp (twoH4Sizes h j)
        (fun k ↦ ls (sigmaEquivFin (twoH4Sizes h) (two_h_sub_four_sum h hh) ⟨j, k⟩)))
      (fun j₁ j₂ k₁ k₂ _ ↦ betaDecomp
        (ls (sigmaEquivFin (twoH4Sizes h) (two_h_sub_four_sum h hh) ⟨j₁, k₁⟩))
        (ls (sigmaEquivFin (twoH4Sizes h) (two_h_sub_four_sum h hh) ⟨j₂, k₂⟩))) := by rfl

/-- `blockABDecomp h hh ls` is a `4`-cycle decomposition of `MG ls`. -/
theorem isHDecomposition_blockABDecomp (h : ℕ) (hh : 6 ≤ h) (ls : Fin (h - 2) → ℕ) :
    (MG ls).IsHDecomposition (cycleGraph 4) (blockABDecomp h hh ls) := by
  rw [blockABDecomp_def]
  exact isHDecomposition_patchDecompFin (two_h_sub_four_sum h hh)
    (Digraph.isTournament_ofLinearOrder inferInstance)
    (fun j ↦ isHDecomposition_alphaPatchDecomp _ _)
    (fun _ _ _ _ _ ↦ isHDecomposition_betaDecomp _ _)

/-- Third-coordinate colouring is a super-alt-colouring of `blockABDecomp h hh ls`. -/
theorem blockABDecomp_isSuperAltColorable (h : ℕ) (hh : 6 ≤ h) (ls : Fin (h - 2) → ℕ) :
    ∃ ψ : (Σ i : Fin (h - 2), LPoint (ls i)) → Fin 2,
      IsSuperAltColoring (blockABDecomp h hh ls) ψ := by
  let ψ : (Σ i : Fin (h - 2), LPoint (ls i)) → Fin 2 := fun ⟨_, x⟩ ↦ x.trd
  have htrd_alt : ∀ (i : Fin (h - 2)) (x y : LPoint (ls i)), x ⋖ y → x.trd ≠ y.trd := by
    intro i x y hxy heq
    rw [LPoint.covBy_iff, LPoint.equivFin_apply, LPoint.equivFin_apply] at hxy
    have hval := congrArg Fin.val heq; have hx := x.trd.isLt; have hy := y.trd.isLt; omega
  refine ⟨ψ, isSuperAltColoring_iff.mpr ⟨isAltColoring_iff.mpr ⟨?_, htrd_alt⟩, ?_⟩⟩
  · rw [blockABDecomp_def, isWeakDecompColoring_patchDecompFin_iff]
    refine ⟨fun j ↦ ?_, fun j₁ j₂ k₁ k₂ _ ↦ isWeakDecompColoring_betaDecomp_of_inl (htrd_alt _)⟩
    exact (isAltColoring_iff.mp
      (isSuperAltColoring_iff.mp (isSuperAltColoring_alphaPatchDecomp_trd _ _)).1).1
  · intro i hi u v hu hv
    change u.trd ≠ v.trd; rw [isMax_lpoint_trd hu, isMin_lpoint_trd hv]; decide

/-- `blockABDecomp h hh ls` is exclusively partially alt-colourable when all part parameters are
positive. -/
theorem blockABDecomp_isExclusivelyPartiallyAltColorable (h : ℕ) (hh : 6 ≤ h)
    {ls : Fin (h - 2) → ℕ} (hls : ∀ i : Fin (h - 2), 0 < ls i) :
    IsExclusivelyPartiallyAltColorable (blockABDecomp h hh ls) := by
  rw [isExclusivelyPartiallyAltColorable_iff]
  intro φ hφ; rw [isPartiallyAltColoring_iff]; refine ⟨hφ, ?_⟩
  rw [blockABDecomp_def, isWeakDecompColoring_patchDecompFin_iff] at hφ
  simp only [Digraph.ofLinearOrder_adj, isWeakDecompColoring_alphaPatchDecomp_iff] at hφ
  rcases hφ with ⟨hBl, hBr⟩
  obtain ⟨he00, he01, he10, he11⟩ := sigmaEquivFin_two_h4 h hh
  let ls₄ : Fin 4 → ℕ := fun i ↦ ls ⟨i.val, by omega⟩
  let φ₄ : (Σ i : Fin 4, LPoint (ls₄ i)) → Fin 2 := fun ⟨i, x⟩ ↦ φ ⟨⟨i.val, by omega⟩, x⟩
  have hweak₄ : IsWeakDecompColoring (abDecomp ls₄) φ₄ := by
    rw [isWeakDecompColoring_abDecomp_iff]
    refine ⟨?_, ?_, fun i j hi hj ↦ ?_⟩
    · exact (alphaDecomp_weak_cast' he00 he01).mp
        (hBl 0 ⟨0, by simp⟩ ⟨1, by simp⟩ (Fin.mk_lt_mk.mpr (by decide)))
    · exact (alphaDecomp_weak_cast' he10 he11).mp
        (hBl 1 ⟨0, by rw [twoH4Sizes_one]; omega⟩ ⟨1, by rw [twoH4Sizes_one]; omega⟩
          (Fin.mk_lt_mk.mpr (by decide)))
    · fin_cases i <;> fin_cases j
      all_goals
        first
        | exact absurd hi (by decide)
        | exact absurd hj (by decide)
        | exact (betaDecomp_weak_cast' he00 he10).mp (hBr 0 1 ⟨0, by simp⟩
            ⟨0, by rw [twoH4Sizes_one]; omega⟩ (Fin.mk_lt_mk.mpr (by decide)))
        | exact (betaDecomp_weak_cast' he00 he11).mp (hBr 0 1 ⟨0, by simp⟩
            ⟨1, by rw [twoH4Sizes_one]; omega⟩ (Fin.mk_lt_mk.mpr (by decide)))
        | exact (betaDecomp_weak_cast' he01 he10).mp (hBr 0 1 ⟨1, by simp⟩
            ⟨0, by rw [twoH4Sizes_one]; omega⟩ (Fin.mk_lt_mk.mpr (by decide)))
        | exact (betaDecomp_weak_cast' he01 he11).mp (hBr 0 1 ⟨1, by simp⟩
            ⟨1, by rw [twoH4Sizes_one]; omega⟩ (Fin.mk_lt_mk.mpr (by decide)))
  obtain ⟨_, i, hcard, halt⟩ := isPartiallyAltColoring_iff.mp
    ((isExclusivelyPartiallyAltColorable_iff.mp
      (abDecomp_isExclusivelyPartiallyAltColorable (ls := ls₄) fun i ↦ hls _)) φ₄ hweak₄)
  exact ⟨⟨i.val, by omega⟩, hcard, halt⟩

end AlphaBetaDecomp

section ExclusiviserAndMain

private def flip2' (c : Fin 2) : Fin 2 := if c = 0 then 1 else 0

private lemma flip2'_ne (c : Fin 2) : flip2' c ≠ c := by fin_cases c <;> decide

private lemma fin2_eq_or_eq' (c : Fin 2) : c = 0 ∨ c = 1 := by fin_cases c <;> simp

private lemma lpointOrderCast_heq {l₁ l₂ : ℕ} (h : l₁ = l₂) (x : LPoint l₁) :
    HEq (lpointOrderCast h x) x := by
  subst h; rfl

/-- Block sizes `[h - 2, 1, 1]` for `exclusiviserDecomp`. -/
@[expose] def exSizes (h : ℕ) : Fin 3 → ℕ
  | ⟨0, _⟩ => h - 2
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1

@[simp] private lemma exSizes_zero (h : ℕ) : exSizes h 0 = h - 2 := rfl
@[simp] private lemma exSizes_one (h : ℕ) : exSizes h 1 = 1 := rfl
@[simp] private lemma exSizes_two (h : ℕ) : exSizes h 2 = 1 := rfl

theorem exSizes_sum (h : ℕ) (hh : 3 ≤ h) : ∑ j : Fin 3, exSizes h j = h := by
  rw [Fin.sum_univ_three, exSizes_zero, exSizes_one, exSizes_two]; omega

private lemma sigmaEquivFin_ex0 {h : ℕ} (hh : 3 ≤ h) (k : Fin (exSizes h 0)) :
    sigmaEquivFin (exSizes h) (exSizes_sum h hh) ⟨0, k⟩ =
      ⟨k.val, by have hlt : k.val < h - 2 := lt_of_lt_of_eq k.isLt (exSizes_zero h); omega⟩ := by
  ext; simp [sigmaEquivFin_val]

/-- Graph isomorphism from the first `h - 2` parts into block `0` of `exSizes h`. -/
def exBlock0Iso {h : ℕ} (hh : 3 ≤ h) (ls : Fin h → ℕ) :
    MG (fun k : Fin (h - 2) ↦ ls ⟨k.val, by omega⟩) ≃g
      MG (fun k : Fin (exSizes h 0) ↦
        ls (sigmaEquivFin (exSizes h) (exSizes_sum h hh) ⟨0, k⟩)) :=
  (mgCongrLeft (finCongr (exSizes_zero h).symm)
    (fun k : Fin (exSizes h 0) ↦ ls ⟨k.val, by
      have hlt : k.val < h - 2 := lt_of_lt_of_eq k.isLt (exSizes_zero h); omega⟩)).trans
    (mgCastIso fun k ↦ congrArg ls (sigmaEquivFin_ex0 hh k).symm)

private lemma exBlock0Iso_val {h : ℕ} (hh : 3 ≤ h) (ls : Fin h → ℕ)
    (k : Fin (h - 2)) (x : LPoint (ls ⟨k.val, by omega⟩)) :
    (exBlock0Iso hh ls ⟨k, x⟩).1.val = k.val := by
  dsimp only [exBlock0Iso, RelIso.trans_apply, mgCastIso_apply, mgCongrLeft_apply]
  rfl

private lemma exBlock0Iso_snd_heq {h : ℕ} (hh : 3 ≤ h) (ls : Fin h → ℕ)
    (k : Fin (h - 2)) (x : LPoint (ls ⟨k.val, by omega⟩)) :
    HEq (exBlock0Iso hh ls ⟨k, x⟩).2 x := by
  change HEq (lpointOrderCast _ x) x
  exact lpointOrderCast_heq _ x

private lemma sigma_exBlock0Iso {h : ℕ} (hh : 3 ≤ h) (ls : Fin h → ℕ)
    (k : Fin (h - 2)) (x : LPoint (ls ⟨k.val, by omega⟩)) :
    (⟨sigmaEquivFin (exSizes h) (exSizes_sum h hh) ⟨0, (exBlock0Iso hh ls ⟨k, x⟩).1⟩,
        (exBlock0Iso hh ls ⟨k, x⟩).2⟩ : Σ i : Fin h, LPoint (ls i)) =
      ⟨⟨k.val, by omega⟩, x⟩ := by
  refine Sigma.ext ?_ (exBlock0Iso_snd_heq hh ls k x)
  ext
  rw [sigmaEquivFin_val]
  simp only [Fin.isValue, exSizes_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Finset.univ_eq_empty,
    Finset.sum_empty, zero_add]
  exact exBlock0Iso_val hh ls k x

/-- Per-block index family `[ι, PEmpty, PEmpty]` for `exclusiviserDecomp`. -/
abbrev ExclusiviserBlockIdx.{u} (ι : Type u) : Fin 3 → Type u
  | ⟨0, _⟩ => ι
  | ⟨1, _⟩ => PEmpty.{u + 1}
  | ⟨2, _⟩ => PEmpty.{u + 1}

/-- Index type for `exclusiviserDecomp`. -/
abbrev ExclusiviserIdx.{u} {h : ℕ} (hh : 3 ≤ h) (ls : Fin h → ℕ) (ι : Type u) : Type u :=
  PatchIdx (exSizes h) Digraph.cycTournamentFinThree (ExclusiviserBlockIdx ι)
    (PairBridgeIdx (exSizes h) (exSizes_sum h hh) ls)

/-- Block subgraph family placing `D_sub` on block `0` and empty families on blocks `1, 2`. -/
def exclusiviserBlock {h : ℕ} (hh : 3 ≤ h) (ls : Fin h → ℕ) {ι : Type*}
    (D_sub : ι → (MG (fun k : Fin (h - 2) ↦ ls ⟨k.val, by omega⟩)).Subgraph) :
    ∀ j : Fin 3, ExclusiviserBlockIdx ι j →
      (MG (fun k : Fin (exSizes h j) ↦
        ls (sigmaEquivFin (exSizes h) (exSizes_sum h hh) ⟨j, k⟩))).Subgraph
  | ⟨0, _⟩, i => (D_sub i).map (exBlock0Iso hh ls).toHom
  | ⟨1, _⟩, i => PEmpty.elim i
  | ⟨2, _⟩, i => PEmpty.elim i

private lemma isWeakDecompColoring_exclusiviserBlock0 {h : ℕ} (hh : 3 ≤ h) (ls : Fin h → ℕ)
    {ι : Type*} (D_sub : ι → (MG (fun k : Fin (h - 2) ↦ ls ⟨k.val, by omega⟩)).Subgraph)
    (φ₀ : (Σ k : Fin (exSizes h 0),
      LPoint (ls (sigmaEquivFin (exSizes h) (exSizes_sum h hh) ⟨0, k⟩))) → Fin 2) :
    IsWeakDecompColoring (exclusiviserBlock hh ls D_sub 0) φ₀ ↔
      IsWeakDecompColoring D_sub (φ₀ ∘ exBlock0Iso hh ls) := by
  change IsWeakDecompColoring (fun i ↦ (D_sub i).map (exBlock0Iso hh ls).toHom) φ₀ ↔ _
  exact isWeakDecompColoring_map_iff (exBlock0Iso hh ls) φ₀

/-- The exclusiviser `E_h(D_sub) = Δ_{h-2,1,1}(D_sub, ∅, ∅; C_3; D_γ)` on `MG ls` (`3 ≤ h`). -/
def exclusiviserDecomp {h : ℕ} (hh : 3 ≤ h) (ls : Fin h → ℕ) {ι : Type*}
    (D_sub : ι → (MG (fun k : Fin (h - 2) ↦ ls ⟨k.val, by omega⟩)).Subgraph) :
    ExclusiviserIdx hh ls ι → (MG ls).Subgraph :=
  patchDecompFin (exSizes_sum h hh) (ls := ls)
    Digraph.isTournament_cycTournamentFinThree
    (exclusiviserBlock hh ls D_sub)
    (fun j₁ j₂ k₁ k₂ _ ↦ gammaDecomp
      (ls (sigmaEquivFin (exSizes h) (exSizes_sum h hh) ⟨j₁, k₁⟩))
      (ls (sigmaEquivFin (exSizes h) (exSizes_sum h hh) ⟨j₂, k₂⟩)))

theorem exclusiviserDecomp_def {h : ℕ} (hh : 3 ≤ h) (ls : Fin h → ℕ) {ι : Type*}
    (D_sub : ι → (MG (fun k : Fin (h - 2) ↦ ls ⟨k.val, by omega⟩)).Subgraph) :
    exclusiviserDecomp hh ls D_sub = patchDecompFin (exSizes_sum h hh) (ls := ls)
      Digraph.isTournament_cycTournamentFinThree
      (exclusiviserBlock hh ls D_sub)
      (fun j₁ j₂ k₁ k₂ _ ↦ gammaDecomp
        (ls (sigmaEquivFin (exSizes h) (exSizes_sum h hh) ⟨j₁, k₁⟩))
        (ls (sigmaEquivFin (exSizes h) (exSizes_sum h hh) ⟨j₂, k₂⟩))) := by rfl

private lemma isHDecomposition_pempty_fin1 {n : ℕ} (hn : n = 1) {ls : Fin n → ℕ} {W : Type*}
    {H : SimpleGraph W} {ι : Type*} (e : ι → PEmpty) (B : ι → (MG ls).Subgraph) :
    (MG ls).IsHDecomposition H B := by
  rw [isHDecomposition_iff]
  refine ⟨fun i ↦ PEmpty.elim (e i), fun i ↦ PEmpty.elim (e i), ?_⟩
  ext ⟨k₁, x₁⟩ ⟨k₂, x₂⟩
  simp only [SimpleGraph.iSup_adj]
  refine ⟨fun ⟨i, _⟩ ↦ PEmpty.elim (e i), fun hadj ↦ ?_⟩
  have hk₁ : k₁.val < 1 := lt_of_lt_of_eq k₁.isLt hn
  have hk₂ : k₂.val < 1 := lt_of_lt_of_eq k₂.isLt hn
  exact absurd (Fin.ext (by omega)) hadj

private lemma fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  fin_cases j <;> simp

/-- `exclusiviserDecomp hh ls D_sub` is a `4`-cycle decomposition of `MG ls` whenever `D_sub` is
a `4`-cycle decomposition of the first `h - 2` parts. -/
theorem isHDecomposition_exclusiviserDecomp {h : ℕ} (hh : 3 ≤ h) (ls : Fin h → ℕ) {ι : Type*}
    {D_sub : ι → (MG (fun k : Fin (h - 2) ↦ ls ⟨k.val, by omega⟩)).Subgraph}
    (hD : (MG (fun k : Fin (h - 2) ↦ ls ⟨k.val, by omega⟩)).IsHDecomposition
      (cycleGraph 4) D_sub) :
    (MG ls).IsHDecomposition (cycleGraph 4) (exclusiviserDecomp hh ls D_sub) := by
  rw [exclusiviserDecomp_def]
  refine isHDecomposition_patchDecompFin (exSizes_sum h hh)
    Digraph.isTournament_cycTournamentFinThree (fun j ↦ ?_)
    (fun _ _ _ _ _ ↦ isHDecomposition_gammaDecomp _ _)
  rcases fin3_cases j with rfl | rfl | rfl
  · exact hD.congr (exBlock0Iso hh ls) SimpleGraph.Iso.refl
  · exact isHDecomposition_pempty_fin1 (exSizes_one h) id _
  · exact isHDecomposition_pempty_fin1 (exSizes_two h) id _

/-- **Lemma `lem: ex dec`**: if `3 ≤ h`, `∀ i, 2 ≤ ls i`, and `D_sub` is exclusively partially
alt-colourable and admits a super-alt-colouring, then `exclusiviserDecomp hh ls D_sub` is
exclusively alt-colourable. -/
theorem exclusiviser_isExclusivelyAltColorable {h : ℕ} (hh : 3 ≤ h) {ls : Fin h → ℕ}
    (hls : ∀ i : Fin h, 2 ≤ ls i) {ι : Type*}
    {D_sub : ι → (MG (fun k : Fin (h - 2) ↦ ls ⟨k.val, by omega⟩)).Subgraph}
    (hExPart : IsExclusivelyPartiallyAltColorable D_sub)
    (hSuper : ∃ ψ_sub : (Σ k : Fin (h - 2), LPoint (ls ⟨k.val, by omega⟩)) → Fin 2,
      IsSuperAltColoring D_sub ψ_sub) :
    IsExclusivelyAltColorable (exclusiviserDecomp hh ls D_sub) := by
  rw [isExclusivelyAltColorable_iff]
  constructor
  · obtain ⟨ψ_sub, hψ_sub⟩ := hSuper
    rcases isSuperAltColoring_iff.mp hψ_sub with ⟨hAltSub, hBdSub⟩
    rcases isAltColoring_iff.mp hAltSub with ⟨hWeakSub, hPartSub⟩
    let k_last : Fin (h - 2) := ⟨h - 3, by omega⟩
    obtain ⟨c₀, hc₀⟩ := (lpoint_covBy_ne_iff_exists_color_trd _).mp (hPartSub k_last)
    let ψ : (Σ i : Fin h, LPoint (ls i)) → Fin 2 := fun ⟨i, x⟩ ↦
      if hi : i.val < h - 2 then ψ_sub ⟨⟨i.val, hi⟩, x⟩
      else if x.trd = 0 then c₀ else flip2' c₀
    have hψ_lt : ∀ {j : Fin h} (hj : j.val < h - 2) (z : LPoint (ls j)),
        ψ ⟨j, z⟩ = ψ_sub ⟨⟨j.val, hj⟩, z⟩ := fun hj z ↦ by
      dsimp only [ψ]; split_ifs; rfl
    have hψ_ge : ∀ {j : Fin h} (hj : ¬ j.val < h - 2) (z : LPoint (ls j)),
        ψ ⟨j, z⟩ = if z.trd = 0 then c₀ else flip2' c₀ := fun hj z ↦ by
      dsimp only [ψ]; simp only [hj, ↓reduceDIte]
    have hψ_alt : ∀ (i : Fin h) (x y : LPoint (ls i)), x ⋖ y → ψ ⟨i, x⟩ ≠ ψ ⟨i, y⟩ := by
      intro i x y hxy
      by_cases hi : i.val < h - 2
      · rw [hψ_lt hi, hψ_lt hi]; exact hPartSub ⟨i.val, hi⟩ x y hxy
      · rw [LPoint.covBy_iff] at hxy
        rw [hψ_ge hi, hψ_ge hi]
        have hx := lpoint_trd_val' x; have hy := lpoint_trd_val' y
        have htrd : x.trd ≠ y.trd := fun heq ↦ by have := congrArg Fin.val heq; omega
        by_cases hx0 : x.trd = 0
        · have hy0 : y.trd ≠ 0 := fun h ↦ htrd (hx0.trans h.symm)
          simp only [hx0, ↓reduceIte, hy0]; exact (flip2'_ne c₀).symm
        · have hy0 : y.trd = 0 := Fin.ext (by have := x.trd.isLt; have := y.trd.isLt; omega)
          simp only [hx0, ↓reduceIte, hy0]; exact flip2'_ne c₀
    refine ⟨ψ, isSuperAltColoring_iff.mpr ⟨isAltColoring_iff.mpr ⟨?_, hψ_alt⟩, ?_⟩⟩
    · rw [exclusiviserDecomp_def, isWeakDecompColoring_patchDecompFin_iff]
      refine ⟨fun j ↦ ?_, fun j₁ j₂ k₁ k₂ _ ↦ isWeakDecompColoring_gammaDecomp_of_inr (hψ_alt _)⟩
      rcases fin3_cases j with rfl | rfl | rfl
      · rw [isWeakDecompColoring_exclusiviserBlock0]
        have hfun : (fun ⟨k, x⟩ ↦ ψ ⟨sigmaEquivFin (exSizes h) (exSizes_sum h hh) ⟨0, k⟩, x⟩) ∘
            exBlock0Iso hh ls = ψ_sub := by
          funext ⟨k, x⟩
          dsimp only [Function.comp_apply]
          rcases heq : exBlock0Iso hh ls ⟨k, x⟩ with ⟨k', x'⟩
          have hsig : (⟨sigmaEquivFin (exSizes h) (exSizes_sum h hh) ⟨0, k'⟩, x'⟩ :
              Σ i : Fin h, LPoint (ls i)) = ⟨⟨k.val, by omega⟩, x⟩ := by
            have h0 := sigma_exBlock0Iso hh ls k x
            rwa [heq] at h0
          rw [hsig, hψ_lt k.isLt]
        rw [hfun]; exact hWeakSub
      · rw [isWeakDecompColoring_iff]; exact fun i ↦ PEmpty.elim i
      · rw [isWeakDecompColoring_iff]; exact fun i ↦ PEmpty.elim i
    · intro i hi u v hu hv
      have hu1 : u.trd = 1 := isMax_lpoint_trd hu
      have hv0 : v.trd = 0 := isMin_lpoint_trd hv
      by_cases hi1 : i.val + 1 < h - 2
      · have hi0 : i.val < h - 2 := by omega
        rw [hψ_lt hi0, hψ_lt hi1]; exact hBdSub ⟨i.val, hi0⟩ hi1 u v hu hv
      · by_cases hi0 : i.val < h - 2
        · rw [hψ_lt hi0, hψ_ge hi1]; simp only [hv0, ↓reduceIte]
          have hc : ∀ (k : Fin (h - 2)), k = k_last →
              ∀ x : LPoint (ls ⟨k.val, by omega⟩), ψ_sub ⟨k, x⟩ = c₀ ↔ x.trd = 0 := by
            rintro _ rfl; exact hc₀
          intro heq
          have hut : u.trd = 0 := (hc ⟨i.val, hi0⟩ (Fin.ext (by dsimp [k_last]; omega)) u).mp heq
          rw [hu1] at hut; exact absurd hut (by decide)
        · rw [hψ_ge hi0, hψ_ge hi1]; simp only [hu1, one_ne_zero, hv0, ↓reduceIte]
          exact flip2'_ne c₀
  · intro φ hφ
    rw [isAltColoring_iff]
    refine ⟨hφ, ?_⟩
    rw [exclusiviserDecomp_def, isWeakDecompColoring_patchDecompFin_iff] at hφ
    rcases hφ with ⟨hBl, hBr⟩
    have hBl0 := hBl 0
    rw [isWeakDecompColoring_exclusiviserBlock0] at hBl0
    obtain ⟨_, k₀, _, halt₀⟩ := isPartiallyAltColoring_iff.mp
      ((isExclusivelyPartiallyAltColorable_iff.mp hExPart) _ hBl0)
    have h_cast : ∀ {i₁ i₂ : Fin h} (heq : i₁ = i₂),
        (∀ x y : LPoint (ls i₁), x ⋖ y → φ ⟨i₁, x⟩ ≠ φ ⟨i₁, y⟩) →
        ∀ x y : LPoint (ls i₂), x ⋖ y → φ ⟨i₂, x⟩ ≠ φ ⟨i₂, y⟩ := by
      rintro i₁ _ rfl h; exact h
    have h0_raw : ∀ x y : LPoint (ls ⟨k₀.val, by omega⟩), x ⋖ y →
        φ ⟨⟨k₀.val, by omega⟩, x⟩ ≠ φ ⟨⟨k₀.val, by omega⟩, y⟩ := by
      intro x y hxy
      simpa only [Function.comp_apply, sigma_exBlock0Iso] using halt₀ x y hxy
    let k₀' : Fin (exSizes h 0) := ⟨k₀.val, by rw [exSizes_zero]; exact k₀.isLt⟩
    have h0_alt := h_cast (sigmaEquivFin_ex0 hh k₀').symm h0_raw
    have bridge : ∀ {j₁ j₂ : Fin 3} (k₁ : Fin (exSizes h j₁)) (k₂ : Fin (exSizes h j₂)),
        Digraph.cycTournamentFinThree.Adj j₁ j₂ →
        (∀ x y, x ⋖ y → φ ⟨sigmaEquivFin (exSizes h) (exSizes_sum h hh) ⟨j₁, k₁⟩, x⟩ ≠
          φ ⟨sigmaEquivFin (exSizes h) (exSizes_sum h hh) ⟨j₁, k₁⟩, y⟩) →
        ∀ x y, x ⋖ y → φ ⟨sigmaEquivFin (exSizes h) (exSizes_sum h hh) ⟨j₂, k₂⟩, x⟩ ≠
          φ ⟨sigmaEquivFin (exSizes h) (exSizes_sum h hh) ⟨j₂, k₂⟩, y⟩ := by
      intro j₁ j₂ k₁ k₂ hadj h1
      have hl : 1 < ls (sigmaEquivFin (exSizes h) (exSizes_sum h hh) ⟨j₁, k₁⟩) := by
        have := hls (sigmaEquivFin (exSizes h) (exSizes_sum h hh) ⟨j₁, k₁⟩); omega
      exact gammaDecomp_alt_inr_of_inl hl (hBr j₁ j₂ k₁ k₂ hadj) h1
    let z1 : Fin (exSizes h 1) := ⟨0, by rw [exSizes_one]; decide⟩
    let z2 : Fin (exSizes h 2) := ⟨0, by rw [exSizes_two]; decide⟩
    have h1_alt := bridge (j₁ := 0) (j₂ := 1) k₀' z1 (by decide) h0_alt
    have h2_alt := bridge (j₁ := 1) (j₂ := 2) z1 z2 (by decide) h1_alt
    have h0_all : ∀ k : Fin (exSizes h 0), ∀ x y, x ⋖ y →
        φ ⟨sigmaEquivFin (exSizes h) (exSizes_sum h hh) ⟨0, k⟩, x⟩ ≠
          φ ⟨sigmaEquivFin (exSizes h) (exSizes_sum h hh) ⟨0, k⟩, y⟩ := fun k ↦
      bridge (j₁ := 2) (j₂ := 0) z2 k (by decide) h2_alt
    intro i x y hxy
    obtain ⟨⟨j, k⟩, rfl⟩ := (sigmaEquivFin (exSizes h) (exSizes_sum h hh)).surjective i
    rcases fin3_cases j with rfl | rfl | rfl
    · exact h0_all k x y hxy
    · have hk : k = z1 := Fin.ext (by
        have hlt : k.val < 1 := lt_of_lt_of_eq k.isLt (exSizes_one h)
        have hz : z1.val = 0 := rfl; omega)
      subst hk; exact h1_alt x y hxy
    · have hk : k = z2 := Fin.ext (by
        have hlt : k.val < 1 := lt_of_lt_of_eq k.isLt (exSizes_two h)
        have hz : z2.val = 0 := rfl; omega)
      subst hk; exact h2_alt x y hxy

/-- Index type for `eaDecomp h ls`. -/
abbrev EaDecompIdx (h : ℕ) (ls : Fin h → ℕ) : Type :=
  Σ' hh : 6 ≤ h, ExclusiviserIdx (Nat.le_trans (by decide : 3 ≤ 6) hh) ls
    (BlockABIdx h hh (fun k ↦ ls ⟨k.val, by omega⟩))

/-- Explicit exclusively alt-colourable `4`-cycle decomposition `EA_h(ls)` of `MG ls` for
`6 ≤ h`. -/
def eaDecomp (h : ℕ) (ls : Fin h → ℕ) : EaDecompIdx h ls → (MG ls).Subgraph :=
  fun ⟨hh, q⟩ ↦ exclusiviserDecomp (Nat.le_trans (by decide : 3 ≤ 6) hh) ls
    (blockABDecomp h hh (fun k ↦ ls ⟨k.val, by omega⟩)) q

theorem eaDecomp_def (h : ℕ) (ls : Fin h → ℕ) (hh : 6 ≤ h)
    (q : ExclusiviserIdx (Nat.le_trans (by decide : 3 ≤ 6) hh) ls
      (BlockABIdx h hh (fun k ↦ ls ⟨k.val, by omega⟩))) :
    eaDecomp h ls ⟨hh, q⟩ =
      exclusiviserDecomp (Nat.le_trans (by decide : 3 ≤ 6) hh) ls
        (blockABDecomp h hh (fun k ↦ ls ⟨k.val, by omega⟩)) q := by
  rfl

private def eaDecompEquiv {h : ℕ} (hh : 6 ≤ h) (ls : Fin h → ℕ) :
    ExclusiviserIdx (Nat.le_trans (by decide : 3 ≤ 6) hh) ls
      (BlockABIdx h hh (fun k ↦ ls ⟨k.val, by omega⟩)) ≃ EaDecompIdx h ls where
  toFun q := ⟨hh, q⟩
  invFun p := p.2
  left_inv _ := rfl
  right_inv _ := rfl

private lemma isExclusivelyAltColorable_comp_equiv {h : ℕ} {V : Fin h → Type*}
    [∀ i, LinearOrder (V i)] {G : SimpleGraph (Σ i, V i)} {ι₁ ι₂ : Type*}
    {B : ι₂ → G.Subgraph} (e : ι₁ ≃ ι₂) :
    IsExclusivelyAltColorable (fun q ↦ B (e q)) ↔ IsExclusivelyAltColorable B := by
  have hw : ∀ φ : (Σ i, V i) → Fin 2,
      IsWeakDecompColoring (fun q ↦ B (e q)) φ ↔ IsWeakDecompColoring B φ := fun φ ↦ by
    simp only [isWeakDecompColoring_iff]
    exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h (e i)⟩
  simp only [isExclusivelyAltColorable_iff, isSuperAltColoring_iff, isAltColoring_iff, hw]

/-- `eaDecomp h ls` is a `4`-cycle decomposition of `MG ls` whenever `6 ≤ h`. -/
theorem eaDecomp_isHDecomposition {h : ℕ} (hh : 6 ≤ h) (ls : Fin h → ℕ) :
    (MG ls).IsHDecomposition (cycleGraph 4) (eaDecomp h ls) := by
  have hSub : (MG ls).IsHDecomposition (cycleGraph 4)
      (fun q ↦ eaDecomp h ls (eaDecompEquiv hh ls q)) :=
    isHDecomposition_exclusiviserDecomp (Nat.le_trans (by decide : 3 ≤ 6) hh) ls
      (isHDecomposition_blockABDecomp h hh _)
  exact hSub.comp_equiv (eaDecompEquiv hh ls).symm

/-- `eaDecomp h ls` is exclusively alt-colourable whenever `6 ≤ h` and `∀ i, 2 ≤ ls i`. -/
theorem eaDecomp_isExclusivelyAltColorable {h : ℕ} (hh : 6 ≤ h) {ls : Fin h → ℕ}
    (hls : ∀ i : Fin h, 2 ≤ ls i) :
    IsExclusivelyAltColorable (eaDecomp h ls) := by
  refine (isExclusivelyAltColorable_comp_equiv (eaDecompEquiv hh ls)).mp ?_
  exact exclusiviser_isExclusivelyAltColorable (Nat.le_trans (by decide : 3 ≤ 6) hh) hls
    (blockABDecomp_isExclusivelyPartiallyAltColorable h hh
      fun k ↦ by have := hls ⟨k.val, by omega⟩; omega)
    (blockABDecomp_isSuperAltColorable h hh _)

/-- Uniform specialization `EA_h` on `MG (fun _ : Fin h ↦ 2)` (parts of size `8`). -/
def eaDecompUniform (h : ℕ) :
    EaDecompIdx h (fun _ ↦ 2) → (MG (fun _ : Fin h ↦ 2)).Subgraph :=
  eaDecomp h (fun _ ↦ 2)

theorem eaDecompUniform_def (h : ℕ) : eaDecompUniform h = eaDecomp h (fun _ ↦ 2) := by rfl

/-- `eaDecompUniform h` is a `4`-cycle decomposition of `MG (fun _ : Fin h ↦ 2)` for `6 ≤ h`. -/
theorem eaDecompUniform_isHDecomposition {h : ℕ} (hh : 6 ≤ h) :
    (MG (fun _ : Fin h ↦ 2)).IsHDecomposition (cycleGraph 4) (eaDecompUniform h) :=
  eaDecomp_isHDecomposition hh (fun _ ↦ 2)

/-- `eaDecompUniform h` is exclusively alt-colourable for `6 ≤ h`. -/
theorem eaDecompUniform_isExclusivelyAltColorable {h : ℕ} (hh : 6 ≤ h) :
    IsExclusivelyAltColorable (eaDecompUniform h) :=
  eaDecomp_isExclusivelyAltColorable hh fun _ ↦ le_rfl

/-- **Theorem `thm: EA4CD` (uniform, Section 2)**: for `6 ≤ h` and `2 ≤ l`, `MG (fun _ ↦ l)`
admits an exclusively alt-colourable `4`-cycle decomposition. -/
theorem exists_exclusivelyAltColorable_uniform {h l : ℕ} (hh : 6 ≤ h) (hl : 2 ≤ l) :
    ∃ (ι : Type) (D : ι → (MG (fun _ : Fin h ↦ l)).Subgraph),
      (MG (fun _ : Fin h ↦ l)).IsHDecomposition (cycleGraph 4) D ∧
      IsExclusivelyAltColorable D :=
  ⟨_, eaDecomp h (fun _ ↦ l), eaDecomp_isHDecomposition hh _,
    eaDecomp_isExclusivelyAltColorable hh fun _ ↦ hl⟩

/-- **Theorem `thm: EA4CD`**: for `6 ≤ h` and `ls : Fin h → ℕ` with `∀ i, 2 ≤ ls i`, `MG ls`
admits an exclusively alt-colourable `4`-cycle decomposition. -/
theorem exclusivelyAlt_four_cycle_decomp {h : ℕ} (hh : 6 ≤ h) {ls : Fin h → ℕ}
    (hls : ∀ i : Fin h, 2 ≤ ls i) :
    ∃ (ι : Type) (D : ι → (MG ls).Subgraph),
      (MG ls).IsHDecomposition (cycleGraph 4) D ∧ IsExclusivelyAltColorable D :=
  ⟨_, eaDecomp h ls, eaDecomp_isHDecomposition hh ls,
    eaDecomp_isExclusivelyAltColorable hh hls⟩

private def mgFinIso {h : ℕ} (ls : Fin h → ℕ) :
    MG ls ≃g completeMultipartiteGraph (fun i : Fin h ↦ Fin (4 * ls i)) where
  toFun := fun ⟨i, x⟩ ↦ ⟨i, LPoint.orderIsoFin (ls i) x⟩
  invFun := fun ⟨i, y⟩ ↦ ⟨i, (LPoint.orderIsoFin (ls i)).symm y⟩
  left_inv := fun ⟨i, x⟩ ↦ by
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    exact (LPoint.orderIsoFin (ls i)).symm_apply_apply x
  right_inv := fun ⟨i, y⟩ ↦ by
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    exact (LPoint.orderIsoFin (ls i)).apply_symm_apply y
  map_rel_iff' := by rintro ⟨i, x⟩ ⟨j, y⟩; simp

/-- **Theorem `thm: EA4CD` (`Fin` multipartite form)**: for `6 ≤ h` and `ls : Fin h → ℕ` with
`∀ i, 2 ≤ ls i`, the complete `h`-partite graph with parts `Fin (4 * ls i)` admits an
exclusively alt-colourable `4`-cycle decomposition. -/
theorem exists_exclusivelyAltColorable_fin {h : ℕ} (hh : 6 ≤ h) {ls : Fin h → ℕ}
    (hls : ∀ i : Fin h, 2 ≤ ls i) :
    ∃ (ι : Type)
        (D : ι → (completeMultipartiteGraph (fun i : Fin h ↦ Fin (4 * ls i))).Subgraph),
      (completeMultipartiteGraph (fun i : Fin h ↦ Fin (4 * ls i))).IsHDecomposition
        (cycleGraph 4) D ∧ IsExclusivelyAltColorable D := by
  refine ⟨_, fun q ↦ (eaDecomp h ls q).map (mgFinIso ls).toHom,
    (eaDecomp_isHDecomposition hh ls).congr (mgFinIso ls) SimpleGraph.Iso.refl, ?_⟩
  exact (isExclusivelyAltColorable_congr (fun i ↦ LPoint.orderIsoFin (ls i))
    (mgFinIso ls) fun _ _ ↦ rfl).mp (eaDecomp_isExclusivelyAltColorable hh hls)

/-- Every alt-colouring of a decomposition of `MG ls` fixes a unique third-coordinate dichotomy
on each part `i`, making `{x | x.trd = 0}` and `{x | x.trd = 1}` heterochromatic. -/
theorem isAltColoring_part_trd_dichotomy {h : ℕ} {ls : Fin h → ℕ} {ι : Type*}
    {D : ι → (MG ls).Subgraph} {φ : (Σ i : Fin h, LPoint (ls i)) → Fin 2}
    (hφ : IsAltColoring D φ) (i : Fin h) :
    (∃ c₀ : Fin 2, ∀ x : LPoint (ls i), φ ⟨i, x⟩ = c₀ ↔ x.trd = 0) ∧
      AreHeterochromatic
        (fun c : Fin 2 ↦ {v | ∃ x : LPoint (ls i), v = ⟨i, x⟩ ∧ x.trd = c}) φ := by
  obtain ⟨c₀, hc₀⟩ := (lpoint_covBy_ne_iff_exists_color_trd _).mp ((isAltColoring_iff.mp hφ).2 i)
  refine ⟨⟨c₀, hc₀⟩, areHeterochromatic_iff.mpr ⟨?_, ?_⟩⟩
  · rintro j _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    fin_cases j
    · rw [(hc₀ x).mpr hx, (hc₀ y).mpr hy]
    · have hne_x : φ ⟨i, x⟩ ≠ c₀ := fun h ↦ by
        have ht := (hc₀ x).mp h; rw [hx] at ht; exact absurd ht (by decide)
      have hne_y : φ ⟨i, y⟩ ≠ c₀ := fun h ↦ by
        have ht := (hc₀ y).mp h; rw [hy] at ht; exact absurd ht (by decide)
      fin_cases c₀ <;>
        [exact ((fin2_eq_or_eq' (φ ⟨i, x⟩)).resolve_left hne_x).trans
          ((fin2_eq_or_eq' (φ ⟨i, y⟩)).resolve_left hne_y).symm;
         exact ((fin2_eq_or_eq' (φ ⟨i, x⟩)).resolve_right hne_x).trans
          ((fin2_eq_or_eq' (φ ⟨i, y⟩)).resolve_right hne_y).symm]
  · rintro j₁ j₂ hne _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl hne
    · intro heq; have ht := (hc₀ y).mp (heq.symm.trans ((hc₀ x).mpr hx))
      rw [hy] at ht; exact absurd ht (by decide)
    · intro heq; have ht := (hc₀ x).mp (heq.trans ((hc₀ y).mpr hy))
      rw [hx] at ht; exact absurd ht (by decide)
    · exact absurd rfl hne

/-- Every weak `2`-colouring of `eaDecomp h ls` (`6 ≤ h`, `∀ i, 2 ≤ ls i`) partitions each part
into heterochromatic third-coordinate classes. -/
theorem eaDecomp_part_trd_dichotomy {h : ℕ} (hh : 6 ≤ h) {ls : Fin h → ℕ}
    (hls : ∀ i : Fin h, 2 ≤ ls i) {φ : (Σ i : Fin h, LPoint (ls i)) → Fin 2}
    (hφ : IsWeakDecompColoring (eaDecomp h ls) φ) (i : Fin h) :
    (∃ c₀ : Fin 2, ∀ x : LPoint (ls i), φ ⟨i, x⟩ = c₀ ↔ x.trd = 0) ∧
      AreHeterochromatic
        (fun c : Fin 2 ↦ {v | ∃ x : LPoint (ls i), v = ⟨i, x⟩ ∧ x.trd = c}) φ :=
  isAltColoring_part_trd_dichotomy
    ((isExclusivelyAltColorable_iff.mp (eaDecomp_isExclusivelyAltColorable hh hls)).2 φ hφ) i

/-- Every weak `2`-colouring of `eaDecompUniform h` (`6 ≤ h`) partitions each part `i` into
heterochromatic third-coordinate classes `{x | x.trd = 0}` and `{x | x.trd = 1}`. -/
theorem eaDecompUniform_part_trd_dichotomy {h : ℕ} (hh : 6 ≤ h)
    {φ : (Σ _ : Fin h, LPoint 2) → Fin 2}
    (hφ : IsWeakDecompColoring (eaDecompUniform h) φ) (i : Fin h) :
    (∃ c₀ : Fin 2, ∀ x : LPoint 2, φ ⟨i, x⟩ = c₀ ↔ x.trd = 0) ∧
      AreHeterochromatic
        (fun c : Fin 2 ↦ {v | ∃ x : LPoint 2, v = ⟨i, x⟩ ∧ x.trd = c}) φ :=
  eaDecomp_part_trd_dichotomy hh (fun _ ↦ le_rfl) hφ i

end ExclusiviserAndMain

end Papers.arxiv_2605_14804
