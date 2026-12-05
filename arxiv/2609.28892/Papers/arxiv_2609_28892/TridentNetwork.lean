module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexuan Liu, "Trident Tableaux for
   Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall Tableaux",
   arXiv:2609.28892, https://arxiv.org/abs/2609.28892v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28892.NetworkEncoding

import Mathlib.Data.Fintype.Card

/-!
# Trident Characterization and Choice-Independence

Formalizes Section 2.2 (`lem:trident-network`) of Hexuan Liu, *Trident Tableaux for Tree-Child
Networks with One Reticulation Node: A Bijection with Two-Wall Tableaux* (`arXiv:2609.28892v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): `N` contains a trident
if and only if `encodeTableau N ch` is a trident tableau, independent of `ch`.

## Main declarations

- `Papers.arxiv_2609_28892.hasTrident_iff_isTridentTableau`
- `Papers.arxiv_2609_28892.isTridentTableau_encodeTableau_iff`

## Source correspondence

- `arxiv.tex` §2.2: local leaf-child correspondence for non-free
  read vertices, `hasTrident_iff_isTridentTableau`, and choice-independence
  `isTridentTableau_encodeTableau_iff`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2609_28892

/-! ### Section 4: Trident characterization and choice-independence -/

section TridentNetworkCharacterization
universe u
variable {V : Type u} [Fintype V]

private theorem not_lt_between_toLex_succ {a b : ℕ} (z : ℕ ×ₗ ℕ) :
    ¬ (toLex (a, b) < z ∧ z < toLex (a, b + 1)) := by
  obtain ⟨⟨c, d⟩, rfl⟩ := toLex.surjective z
  rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]; omega

private theorem pair_min'_max' {α : Type*} [LinearOrder α] {S : Finset α} {a b : α}
    (hne : S.Nonempty) (hab : a ≠ b) (hmem : ∀ x, x ∈ S ↔ x = a ∨ x = b) :
    S.min' hne < S.max' hne ∧
      ((S.min' hne = a ∧ S.max' hne = b) ∨ (S.min' hne = b ∧ S.max' hne = a)) := by
  have hlt : ∀ {x y : α}, x < y → (∀ z, z ∈ S ↔ z = x ∨ z = y) →
      S.min' hne = x ∧ S.max' hne = y := fun {x y} hxy hm ↦
    ⟨((hm _).mp (S.min'_mem hne)).resolve_right fun hy ↦
        not_lt_of_ge (hy ▸ S.min'_le x ((hm x).mpr (.inl rfl))) hxy,
     ((hm _).mp (S.max'_mem hne)).resolve_left fun hx ↦
        not_lt_of_ge (hx ▸ S.le_max' y ((hm y).mpr (.inr rfl))) hxy⟩
  rcases lt_or_gt_of_ne hab with h1 | h2
  · obtain ⟨hm, hM⟩ := hlt h1 hmem; exact ⟨hm.symm ▸ hM.symm ▸ h1, .inl ⟨hm, hM⟩⟩
  · obtain ⟨hm, hM⟩ := hlt h2 fun z ↦ (hmem z).trans or_comm
    exact ⟨hm.symm ▸ hM.symm ▸ h2, .inr ⟨hm, hM⟩⟩

private theorem nonFree_leaf_child_iff_succ_top_or_last {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) {v : V} (hrv : IsReadVertex N ch (.inl v))
    (hnf : ¬ IsFreeTreeNode N.1 v) (hnl : ¬ N.1.IsLeaf v) :
    (∃ ℓ : V, N.1.digraph.Adj v ℓ ∧ N.1.IsLeaf ℓ) ↔
      (∃ q : Fin n, ((encodeTableau N ch).top q).val =
        (readPosEquiv N ch ⟨.inl v, hrv⟩).val + 1) ∨
      (readPosEquiv N ch ⟨.inl v, hrv⟩).val = 2 * n := by
  obtain ⟨w, hvw, hw_nr⟩ := N.1.isTreeChild_iff.mp N.2.1 v hnl
  have hvw_M : (subdivideNetwork N.1 ch).digraph.Adj (.inl v) (.inl w) := by
    rw [subdivideNetwork_digraph]; exact (subdivideDigraph_adj_inl_inl N.1 ch v w).mpr ⟨hvw, hnf⟩
  have hnr_M : ¬ (subdivideNetwork N.1 ch).IsRetNode (.inl w) :=
    fun h ↦ hw_nr ((subdivideNetwork_isRetNode_inl N.1 ch w).mp h)
  have hex_iff : (∃ ℓ : V, N.1.digraph.Adj v ℓ ∧ N.1.IsLeaf ℓ) ↔ N.1.IsLeaf w := by
    refine ⟨fun ⟨ℓ, hvℓ, hℓ⟩ ↦ ?_, fun hw ↦ ⟨w, hvw, hw⟩⟩
    have hvℓ_M : (subdivideNetwork N.1 ch).digraph.Adj (.inl v) (.inl ℓ) := by
      rw [subdivideNetwork_digraph]; exact (subdivideDigraph_adj_inl_inl N.1 ch v ℓ).mpr ⟨hvℓ, hnf⟩
    have hnr_ℓ : ¬ (subdivideNetwork N.1 ch).IsRetNode (.inl ℓ) :=
      fun h ↦ h.not_isLeaf ((subdivideNetwork_isLeaf_inl N.1 ch ℓ).mpr hℓ)
    have hnl_M : ¬ (subdivideNetwork N.1 ch).IsLeaf (.inl v) :=
      fun h ↦ hnl ((subdivideNetwork_isLeaf_inl N.1 ch v).mp h)
    exact (Sum.inl.inj ((existsUnique_subdivide_adj_not_ret N ch hnl_M).unique
      ⟨hvℓ_M, hnr_ℓ⟩ ⟨hvw_M, hnr_M⟩)) ▸ hℓ
  rw [hex_iff]
  let idx := (compIndexEquiv N ch).symm (compStart (subdivideNetwork N.1 ch) (.inl v))
  let d := compDepth (subdivideNetwork N.1 ch) (.inl v)
  have hkv : vertexKey N ch (.inl v) = toLex (idx.val, d) := vertexKey_apply N ch (.inl v)
  have hkw_s := compStart_eq_of_adj_not_ret hvw_M hnr_M
  have hkw_d : compDepth (subdivideNetwork N.1 ch) (.inl w) = d + 1 :=
    compDepth_eq_succ_of_adj_not_ret hvw_M hnr_M
  rcases N.1.vertex_cases w with hroot | hleaf | htree | hret
  · exact (N.1.not_adj_root v (hroot ▸ hvw)).elim
  · refine ⟨fun _ ↦ ?_, fun _ ↦ hleaf⟩
    have hleaf_M := (subdivideNetwork_isLeaf_inl N.1 ch w).mpr hleaf
    have hleaf_eq : compLeaf N ch (compStart (subdivideNetwork N.1 ch) (.inl v)) =
        ⟨.inl w, hleaf_M⟩ := hkw_s ▸ compLeaf_compStart_of_isLeaf N ch hleaf_M
    have hall_le : ∀ c : ReadVertex N ch,
        compStart (subdivideNetwork N.1 ch) c.1 =
          compStart (subdivideNetwork N.1 ch) (.inl v) →
          compDepth (subdivideNetwork N.1 ch) c.1 ≤ d := fun c hsc ↦ by
      obtain ⟨hle, heq_iff⟩ := compDepth_le_compLeaf N ch c.1
      rw [hsc, hleaf_eq, hkw_d] at hle heq_iff
      exact Nat.lt_succ_iff.mp (lt_of_le_of_ne hle fun heq ↦ c.not_isLeaf (heq_iff.mp heq))
    by_cases hidx : idx.val < n
    · left; let q : Fin n := ⟨idx.val, hidx⟩
      have hq_val : q.succ.val = idx.val + 1 := rfl
      let rq : ReadVertex N ch :=
        ⟨(compIndexEquiv N ch q.succ).1,
          isReadVertex_of_isRetNode (isRetNode_compIndexEquiv_succ N ch q)⟩
      refine ⟨q, ?_⟩
      rw [encodeTableau_top]; exact (readPosEquiv_val_eq_succ_iff N ch
            (a := ⟨.inl v, hrv⟩) (b := rq)).mpr ⟨by
          rw [hkv, vertexKey_compIndexEquiv, hq_val, Prod.Lex.toLex_lt_toLex]
          exact .inl (Nat.lt_succ_self _), fun c ⟨h1, h2⟩ ↦ by
          rw [hkv, vertexKey_apply, Prod.Lex.toLex_lt_toLex] at h1
          rw [vertexKey_apply, vertexKey_compIndexEquiv, hq_val, Prod.Lex.toLex_lt_toLex] at h2
          rcases h1 with hlt1 | ⟨heq1, hgt_d⟩
          · rcases h2 with hlt2 | ⟨heq2, hlt0⟩ <;> omega
          · have := hall_le c ((compIndexEquiv N ch).symm.injective (Fin.ext heq1.symm)); omega⟩
    · right; have hidx_eq : idx.val = n := by have := idx.isLt; omega
      refine (readPosEquiv_val_eq_last_iff N ch).mpr fun c ↦ ?_
      rw [vertexKey_apply, hkv, Prod.Lex.toLex_le_toLex]
      let ic := (compIndexEquiv N ch).symm (compStart (subdivideNetwork N.1 ch) c.1)
      by_cases hic : ic.val < idx.val
      · exact .inl hic
      · have heq_i : ic.val = idx.val := by have := ic.isLt; omega
        exact .inr ⟨heq_i, hall_le c ((compIndexEquiv N ch).symm.injective (Fin.ext heq_i))⟩
  · refine ⟨fun hl ↦ (htree.not_isLeaf hl).elim, fun h ↦ ?_⟩
    let rw_w : ReadVertex N ch := ⟨.inl w, isReadVertex_of_isTreeNode htree⟩
    have hkw : vertexKey N ch rw_w.1 = toLex (idx.val, d + 1) := by
      dsimp only [rw_w]; rw [vertexKey_apply, hkw_s, hkw_d]
    have hsucc : (readPosEquiv N ch rw_w).val = (readPosEquiv N ch ⟨.inl v, hrv⟩).val + 1 := by
      refine (readPosEquiv_val_eq_succ_iff N ch).mpr ⟨?_, fun c hc ↦ ?_⟩
      · rw [hkv, hkw, Prod.Lex.toLex_lt_toLex]; exact .inr ⟨rfl, Nat.lt_succ_self d⟩
      · rw [hkv, hkw] at hc; exact not_lt_between_toLex_succ _ hc
    rcases h with ⟨q, hq⟩ | hlast
    · have hp_eq : (encodeTableau N ch).top q = readPosEquiv N ch rw_w :=
        Fin.ext (hq.trans hsucc.symm)
      have hret_w := (exists_encodeTableau_top_eq_iff N ch (readPosEquiv N ch rw_w)).mp ⟨q, hp_eq⟩
      rw [Equiv.symm_apply_apply] at hret_w; exact (hnr_M hret_w).elim
    · have := (readPosEquiv N ch rw_w).isLt; omega
  · exact (hw_nr hret).elim

/-- A one-reticulation tree-child network `N` contains a trident if and only if any encoded
tableau `encodeTableau N ch` is a trident tableau. -/
theorem hasTrident_iff_isTridentTableau {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) : HasTrident N.1 ↔ (encodeTableau N ch).IsTridentTableau := by
  let T := encodeTableau N ch
  obtain ⟨hρ, hc⟩ := compIndexEquiv_encodeBottomCol N ch
  let ρ := Classical.choose (existsUnique_isRetNode N.1 N.2.2).exists
  obtain ⟨_, p₁, p₂, ht₁, ht₂, hp_ne, hparents, hiff_r⟩ := readParents_inl_ret N ch hρ hc
  let r₁ : ReadVertex N ch := ⟨.inl p₁, isReadVertex_of_isTreeNode ht₁⟩
  let r₂ : ReadVertex N ch := ⟨.inl p₂, isReadVertex_of_isTreeNode ht₂⟩
  have hr_ne : readPosEquiv N ch r₁ ≠ readPosEquiv N ch r₂ := fun h ↦
    hp_ne (Sum.inl.inj (congrArg Subtype.val ((readPosEquiv N ch).injective h)))
  let S := (readParents N ch (encodeBottomCol N ch)).image (readPosEquiv N ch)
  have hmem : ∀ q, q ∈ S ↔ q = readPosEquiv N ch r₁ ∨ q = readPosEquiv N ch r₂ := fun q ↦ by
    simp only [S, mem_image, hiff_r]
    exact ⟨fun ⟨r, hr, hq⟩ ↦ hr.imp (fun h ↦ hq.symm.trans (congrArg _ h))
        (fun h ↦ hq.symm.trans (congrArg _ h)),
      fun h ↦ h.elim (fun h1 ↦ ⟨r₁, .inl rfl, h1.symm⟩) (fun h2 ↦ ⟨r₂, .inr rfl, h2.symm⟩)⟩
  have htrident_iff : HasTrident N.1 ↔
      (∃ ℓ₁, N.1.digraph.Adj p₁ ℓ₁ ∧ N.1.IsLeaf ℓ₁) ∧
      (∃ ℓ₂, N.1.digraph.Adj p₂ ℓ₂ ∧ N.1.IsLeaf ℓ₂) ∧
      (∃ ℓ₀, N.1.digraph.Adj ρ ℓ₀ ∧ N.1.IsLeaf ℓ₀) := by
    rw [hasTrident_iff]; refine ⟨?_, fun ⟨⟨ℓ₁, b1, h1⟩, ⟨ℓ₂, b2, h2⟩, ⟨ℓ₀, a0, h0⟩⟩ ↦
      ⟨ρ, p₁, p₂, ℓ₀, ℓ₁, ℓ₂, hρ, h0, h1, h2, a0, (hparents p₁).mpr (.inl rfl),
        (hparents p₂).mpr (.inr rfl), hp_ne, b1, b2⟩⟩
    rintro ⟨ρ', q₁, q₂, ℓ₀, ℓ₁, ℓ₂, hρ', h0, h1, h2, a0, a1, a2, hq_ne, b1, b2⟩
    have hρ'_eq : ρ' = ρ := (existsUnique_isRetNode N.1 N.2.2).unique hρ' hρ
    subst hρ'_eq
    rcases (hparents q₁).mp a1 with rfl | rfl <;> rcases (hparents q₂).mp a2 with rfl | rfl
    · exact (hq_ne rfl).elim
    · exact ⟨⟨ℓ₁, b1, h1⟩, ⟨ℓ₂, b2, h2⟩, ⟨ℓ₀, a0, h0⟩⟩
    · exact ⟨⟨ℓ₂, b2, h2⟩, ⟨ℓ₁, b1, h1⟩, ⟨ℓ₀, a0, h0⟩⟩
    · exact (hq_ne rfl).elim
  rw [htrident_iff, T.isTridentTableau_def]
  have iff₁ := nonFree_leaf_child_iff_succ_top_or_last N ch r₁.2
    (fun hf ↦ hf.not_isRetNode_of_adj ((hparents p₁).mpr (.inl rfl)) hρ) ht₁.not_isLeaf
  have iff₂ := nonFree_leaf_child_iff_succ_top_or_last N ch r₂.2
    (fun hf ↦ hf.not_isRetNode_of_adj ((hparents p₂).mpr (.inr rfl)) hρ) ht₂.not_isLeaf
  have iff_ρ := nonFree_leaf_child_iff_succ_top_or_last N ch
    (isReadVertex_of_isRetNode ((subdivideNetwork_isRetNode_inl N.1 ch ρ).mpr hρ))
    (fun hf ↦ hρ.not_isTreeNode hf.isTreeNode) hρ.not_isLeaf
  have hpos_t : readPosEquiv N ch
      ⟨.inl ρ, isReadVertex_of_isRetNode ((subdivideNetwork_isRetNode_inl N.1 ch ρ).mpr hρ)⟩ =
      T.top T.bottomCol := by
    dsimp only [T]; rw [encodeTableau_top, encodeTableau_bottomCol]
    exact congrArg (readPosEquiv N ch) (Subtype.ext hc.symm)
  rw [hpos_t] at iff_ρ
  have hb_lt2n : T.bottom.val ≠ 2 * n := by
    have := T.bottom_lt_middle; have := (T.middle T.bottomCol).isLt; omega
  have hm_lt2n : (T.middle T.bottomCol).val ≠ 2 * n := by
    have := T.middle_lt_top T.bottomCol; have := (T.top T.bottomCol).isLt; omega
  obtain ⟨_, hcases⟩ := pair_min'_max' ((readParents_nonempty N ch _).image _) hr_ne hmem
  rcases hcases with ⟨hb_eq, hm_eq⟩ | ⟨hb_eq, hm_eq⟩
  · have hb' : readPosEquiv N ch r₁ = T.bottom := by
      dsimp only [T]; rw [encodeTableau_bottom]; exact hb_eq.symm
    have hm' : readPosEquiv N ch r₂ = T.middle T.bottomCol := by
      dsimp only [T]; rw [encodeTableau_bottomCol, encodeTableau_middle]; exact hm_eq.symm
    rw [hb', or_iff_left hb_lt2n] at iff₁; rw [hm', or_iff_left hm_lt2n] at iff₂
    exact and_congr iff₁ (and_congr iff₂ iff_ρ)
  · have hb' : readPosEquiv N ch r₂ = T.bottom := by
      dsimp only [T]; rw [encodeTableau_bottom]; exact hb_eq.symm
    have hm' : readPosEquiv N ch r₁ = T.middle T.bottomCol := by
      dsimp only [T]; rw [encodeTableau_bottomCol, encodeTableau_middle]; exact hm_eq.symm
    rw [hm', or_iff_left hm_lt2n] at iff₁; rw [hb', or_iff_left hb_lt2n] at iff₂
    exact (and_congr iff₁ (and_congr iff₂ iff_ρ)).trans
      ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Choice-independence: whether `encodeTableau N ch` is a trident tableau does not depend on the
free-edge choice `ch`. -/
theorem isTridentTableau_encodeTableau_iff {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch₁ ch₂ : FreeEdgeChoice N.1) :
    (encodeTableau N ch₁).IsTridentTableau ↔ (encodeTableau N ch₂).IsTridentTableau :=
  (hasTrident_iff_isTridentTableau N ch₁).symm.trans (hasTrident_iff_isTridentTableau N ch₂)

end TridentNetworkCharacterization

end Papers.arxiv_2609_28892
