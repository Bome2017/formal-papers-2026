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

public import Papers.arxiv_2609_28892.NetworkDecodingProps
public import Papers.arxiv_2609_28892.TridentNetwork

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm

/-!
# Network–Tableau Bijection and Exact Enumerative Identities

Formalizes the full inverse proof and resulting enumeration formulas for Section 2.1, Section 2.2,
and Section 5 of Hexuan Liu,
*Trident Tableaux for Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall
Tableaux* (`arXiv:2609.28892v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2609_28892.decodeChoiceClass_encodeChoiceClass`:
  `decodeChoiceClass n (encodeChoiceClass C) = C`.
- `Papers.arxiv_2609_28892.networkTableauEquiv`:
  `OneRetTreeChildChoiceClass (n + 1) ≃ TridentShapeTableau n × Equiv.Perm (Fin (n + 1))`.
- `Papers.arxiv_2609_28892.hasTridentClass_toNetworkClass_iff` and
  `Papers.arxiv_2609_28892.networkTridentEquiv`: restriction to trident-containing classes and
  `TridentTableau n × Equiv.Perm (Fin (n + 1))`.
- `Papers.arxiv_2609_28892.two_pow_mul_tcCount_eq_factorial_mul_card_tridentShape`:
  $2^{m-2}\,\mathrm{TC}_{m,1} = m!\,|\mathcal{Y}_{m-1}|$ for `1 ≤ m`.
- `Papers.arxiv_2609_28892.two_pow_mul_trCount_eq_factorial_mul_aCount`:
  $2^{m-2}\,\mathrm{TR}_{m,1} = m!\,a_{m-1}$ for `1 ≤ m`.

## Source correspondence

- `arxiv.tex` §2.1: `networkTableauEquiv`.
- `arxiv.tex` §2.2 & §5 (`\label{cor:network-count}`, lines 459–468): `networkTridentEquiv`,
  `two_pow_mul_tcCount_eq_factorial_mul_card_tridentShape`,
  `two_pow_mul_trCount_eq_factorial_mul_aCount`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2609_28892

section NetworkTableauBijection

universe u
variable {V : Type u} [Fintype V]

private theorem not_isRetNode_readPos_symm {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1)
    (q : {q : Fin (2 * n + 1) // (encodeTableau N ch).rowSymbolAt q ≠ .top}) :
    ¬ (subdivideNetwork N.1 ch).IsRetNode ((readPosEquiv N ch).symm q.1).1 := by
  rw [← exists_encodeTableau_top_eq_iff N ch q.1]
  rintro ⟨c, hc⟩
  exact q.2 (((encodeTableau N ch).rowSymbolAt_eq_top_iff q.1).mpr ⟨c, hc⟩)

private theorem exists_isTreeNode_readPos_symm {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1)
    (q : {q : Fin (2 * n + 1) // (encodeTableau N ch).rowSymbolAt q ≠ .top}) :
    ∃ v : V, N.1.IsTreeNode v ∧ ((readPosEquiv N ch).symm q.1).1 = .inl v :=
  ((isReadVertex_def N ch _).mp ((readPosEquiv N ch).symm q.1).2).resolve_left
    (not_isRetNode_readPos_symm N ch q)

private noncomputable def origTreeVertex {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1)
    (q : {q : Fin (2 * n + 1) // (encodeTableau N ch).rowSymbolAt q ≠ .top}) :
    {v : V // N.1.IsTreeNode v} :=
  let hex := exists_isTreeNode_readPos_symm N ch q
  ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩

private theorem origTreeVertex_spec {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1)
    (q : {q : Fin (2 * n + 1) // (encodeTableau N ch).rowSymbolAt q ≠ .top}) :
    ((readPosEquiv N ch).symm q.1).1 = .inl (origTreeVertex N ch q).1 :=
  (Classical.choose_spec (exists_isTreeNode_readPos_symm N ch q)).2

private theorem origTreeVertex_injective {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) : Injective (origTreeVertex N ch) := by
  intro q₁ q₂ h
  have hinl : ((readPosEquiv N ch).symm q₁.1).1 = ((readPosEquiv N ch).symm q₂.1).1 := by
    rw [origTreeVertex_spec, origTreeVertex_spec, h]
  exact Subtype.ext ((readPosEquiv N ch).symm.injective (Subtype.ext hinl))

private theorem readPosEquiv_origTreeVertex {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1)
    (q : {q : Fin (2 * n + 1) // (encodeTableau N ch).rowSymbolAt q ≠ .top}) :
    readPosEquiv N ch
        ⟨.inl (origTreeVertex N ch q).1, isReadVertex_of_isTreeNode (origTreeVertex N ch q).2⟩ =
      q.1 := by
  have hsub :
      (⟨.inl (origTreeVertex N ch q).1,
        isReadVertex_of_isTreeNode (origTreeVertex N ch q).2⟩ : ReadVertex N ch) =
      (readPosEquiv N ch).symm q.1 := Subtype.ext (origTreeVertex_spec N ch q).symm
  rw [hsub, Equiv.apply_symm_apply]

private theorem compIdxT_readPosEquiv {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) (r : ReadVertex N ch) :
    compIdxT (encodeTableau N ch) (readPosEquiv N ch r) =
      (compIndexEquiv N ch).symm (compStart (subdivideNetwork N.1 ch) r.1) := by
  let idx := (compIndexEquiv N ch).symm (compStart (subdivideNetwork N.1 ch) r.1)
  apply Fin.ext
  rw [compIdxT_val]
  have hfilt :
      (Finset.univ.filter fun c : Fin n ↦ (encodeTableau N ch).top c ≤ readPosEquiv N ch r) =
        Finset.univ.filter fun c : Fin n ↦ c.val < idx.val := by
    ext c
    simp only [mem_filter, mem_univ, true_and, encodeTableau_top, readPosEquiv_le_iff]
    rw [vertexKey_compIndexEquiv, vertexKey_apply, Prod.Lex.toLex_le_toLex]
    change (c.val + 1 < idx.val ∨
      (c.val + 1 = idx.val ∧ 0 ≤ compDepth (subdivideNetwork N.1 ch) r.1)) ↔ c.val < idx.val
    omega
  rw [hfilt, ← Fintype.card_subtype (fun c : Fin n ↦ c.val < idx.val)]
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin idx.val)
  exact
    ⟨fun x ↦ ⟨x.1.val, x.2⟩,
      fun i ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ idx.isLt)⟩, i.isLt⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem compStart_origTreeVertex {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1)
    (q : {q : Fin (2 * n + 1) // (encodeTableau N ch).rowSymbolAt q ≠ .top}) :
    compStart (subdivideNetwork N.1 ch) (.inl (origTreeVertex N ch q).1) =
      compIndexEquiv N ch (compIdxT (encodeTableau N ch) q.1) := by
  have h := compIdxT_readPosEquiv N ch
    ⟨.inl (origTreeVertex N ch q).1, isReadVertex_of_isTreeNode (origTreeVertex N ch q).2⟩
  rw [readPosEquiv_origTreeVertex] at h
  exact (Equiv.symm_apply_eq _).mp h.symm

private noncomputable def decodeToOrigFun {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) : DecodeVertex (encodeTableau N ch) → V
  | .root => N.1.root
  | .leaf l => (N.1.leafLabel l).1
  | .ret => Classical.choose (existsUnique_isRetNode N.1 N.2.2).exists
  | .tree q => (origTreeVertex N ch q).1

private theorem decodeToOrigFun_bijective {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) : Bijective (decodeToOrigFun N ch) := by
  let ρ := Classical.choose (existsUnique_isRetNode N.1 N.2.2).exists
  have hρ : N.1.IsRetNode ρ := Classical.choose_spec (existsUnique_isRetNode N.1 N.2.2).exists
  have hinj : Injective (decodeToOrigFun N ch) := by
    intro a b hab
    rcases a with _ | l₁ | q₁ | _ <;> rcases b with _ | l₂ | q₂ | _ <;>
      dsimp only [decodeToOrigFun] at hab
    · rfl
    · exact ((N.1.isLeaf_leafLabel l₂).ne_root hab.symm).elim
    · exact ((origTreeVertex N ch q₂).2.ne_root hab.symm).elim
    · exact (hρ.ne_root hab.symm).elim
    · exact ((N.1.isLeaf_leafLabel l₁).ne_root hab).elim
    · exact congrArg DecodeVertex.leaf (N.1.leafLabel.injective (Subtype.ext hab))
    · exact ((origTreeVertex N ch q₂).2.not_isLeaf (hab ▸ N.1.isLeaf_leafLabel l₁)).elim
    · change (N.1.leafLabel l₁).1 = ρ at hab
      exact (hρ.not_isLeaf (hab ▸ N.1.isLeaf_leafLabel l₁)).elim
    · exact ((origTreeVertex N ch q₁).2.ne_root hab).elim
    · exact ((origTreeVertex N ch q₁).2.not_isLeaf (hab.symm ▸ N.1.isLeaf_leafLabel l₂)).elim
    · exact congrArg DecodeVertex.tree (origTreeVertex_injective N ch (Subtype.ext hab))
    · change (origTreeVertex N ch q₁).1 = ρ at hab
      exact (hρ.not_isTreeNode (hab ▸ (origTreeVertex N ch q₁).2)).elim
    · exact (hρ.ne_root hab).elim
    · change ρ = (N.1.leafLabel l₂).1 at hab
      exact (hρ.not_isLeaf (hab.symm ▸ N.1.isLeaf_leafLabel l₂)).elim
    · change ρ = (origTreeVertex N ch q₂).1 at hab
      exact (hρ.not_isTreeNode (hab.symm ▸ (origTreeVertex N ch q₂).2)).elim
    · rfl
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
  rw [card_decodeVertex, N.1.card_vertex_of_ret_one N.2.2, Fintype.card_fin]

private noncomputable def decodeToOrigEquiv {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) : DecodeVertex (encodeTableau N ch) ≃ V :=
  Equiv.ofBijective (decodeToOrigFun N ch) (decodeToOrigFun_bijective N ch)

@[simp] private theorem decodeToOrigEquiv_root {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) : decodeToOrigEquiv N ch .root = N.1.root := by rfl

@[simp] private theorem decodeToOrigEquiv_leaf {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) (l : Fin (n + 1)) :
    decodeToOrigEquiv N ch (.leaf l) = (N.1.leafLabel l).1 := by rfl

@[simp] private theorem decodeToOrigEquiv_ret {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) :
    decodeToOrigEquiv N ch .ret = Classical.choose (existsUnique_isRetNode N.1 N.2.2).exists := by
  rfl

@[simp] private theorem decodeToOrigEquiv_tree {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1)
    (q : {q : Fin (2 * n + 1) // (encodeTableau N ch).rowSymbolAt q ≠ .top}) :
    decodeToOrigEquiv N ch (.tree q) = (origTreeVertex N ch q).1 := by rfl

private theorem compDepth_pos_of_isTreeNode {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) {z : V} (hz : N.1.IsTreeNode z) :
    0 < compDepth (subdivideNetwork N.1 ch) (.inl z) := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rcases (isPathCompStart_iff _).mp (compDepth_eq_zero_iff.mp h0) with hroot | hret
  · rw [subdivideNetwork_root] at hroot
    exact hz.ne_root (Sum.inl.inj hroot)
  · rw [subdivideNetwork_isRetNode_inl] at hret
    exact hret.not_isTreeNode hz

private theorem phi_next_leaf_case {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) {i : Fin (n + 1)} {d₀ : ℕ} {w : V}
    (hwl : N.1.IsLeaf w)
    (hws : compStart (subdivideNetwork N.1 ch) (.inl w) = compIndexEquiv N ch i)
    (hwmin : ∀ z : V, N.1.IsTreeNode z →
      compStart (subdivideNetwork N.1 ch) (.inl z) = compIndexEquiv N ch i →
      d₀ < compDepth (subdivideNetwork N.1 ch) (.inl z) →
      compDepth (subdivideNetwork N.1 ch) (.inl w) ≤
        compDepth (subdivideNetwork N.1 ch) (.inl z)) :
    (∀ z : V, N.1.IsTreeNode z →
      compStart (subdivideNetwork N.1 ch) (.inl z) = compIndexEquiv N ch i →
      ¬ d₀ < compDepth (subdivideNetwork N.1 ch) (.inl z)) ∧
    decodeToOrigEquiv N ch (.leaf (encodeLeafPerm N ch i)) = w := by
  let M := subdivideNetwork N.1 ch
  have hleaf_M : M.IsLeaf (.inl w) := (subdivideNetwork_isLeaf_inl N.1 ch w).mpr hwl
  have hcleaf : compLeaf N ch (compIndexEquiv N ch i) = ⟨.inl w, hleaf_M⟩ := by
    simpa [hws] using compLeaf_compStart_of_isLeaf N ch hleaf_M
  refine ⟨fun z hz hzs hzd ↦ ?_, ?_⟩
  · have h1 : compDepth M (.inl w) ≤ compDepth M (.inl z) := hwmin z hz hzs hzd
    obtain ⟨hle, heq_iff⟩ := compDepth_le_compLeaf N ch (.inl z)
    change compDepth M (.inl z) ≤ compDepth M (compLeaf N ch (compStart M (.inl z))).1 at hle
    change compDepth M (.inl z) = compDepth M (compLeaf N ch (compStart M (.inl z))).1 ↔
      M.IsLeaf (.inl z) at heq_iff
    rw [hzs, hcleaf] at hle heq_iff
    dsimp only at hle heq_iff
    have hnl : ¬ M.IsLeaf (.inl z) := fun h ↦
      hz.not_isLeaf ((subdivideNetwork_isLeaf_inl N.1 ch z).mp h)
    have hlt := lt_of_le_of_ne hle fun heq ↦ hnl (heq_iff.mp heq)
    change d₀ < compDepth M (.inl z) at hzd
    omega
  · have hinl : (.inl (decodeToOrigEquiv N ch (.leaf (encodeLeafPerm N ch i))) :
        V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool)) = .inl w := by
      rw [decodeToOrigEquiv_leaf, ← subdivideNetwork_leafLabel_val N.1 ch,
        leafLabel_encodeLeafPerm, hcleaf]
    exact Sum.inl.inj hinl

private theorem phi_firstInComp_eq {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) {i : Fin (n + 1)} {w : V}
    (hw : N.1.IsTreeNode w ∨ N.1.IsLeaf w)
    (hws : compStart (subdivideNetwork N.1 ch) (.inl w) = compIndexEquiv N ch i)
    (hwmin : ∀ z : V, N.1.IsTreeNode z →
      compStart (subdivideNetwork N.1 ch) (.inl z) = compIndexEquiv N ch i →
      compDepth (subdivideNetwork N.1 ch) (.inl w) ≤
        compDepth (subdivideNetwork N.1 ch) (.inl z)) :
    decodeToOrigEquiv N ch (firstInComp (encodeTableau N ch) (encodeLeafPerm N ch) i) = w := by
  let M := subdivideNetwork N.1 ch
  let T := encodeTableau N ch
  let π := encodeLeafPerm N ch
  rcases hw with hwt | hwl
  · have hnr : ¬ M.IsRetNode (.inl w) := fun h ↦
      ((subdivideNetwork_isRetNode_inl N.1 ch w).mp h).not_isTreeNode hwt
    let rw_v : ReadVertex N ch := ⟨.inl w, isReadVertex_of_isTreeNode hwt⟩
    have hp_nt : T.rowSymbolAt (readPosEquiv N ch rw_v) ≠ .top := by
      intro htop
      obtain ⟨c, hc⟩ := (T.rowSymbolAt_eq_top_iff _).mp htop
      have hret := (exists_encodeTableau_top_eq_iff N ch (readPosEquiv N ch rw_v)).mp ⟨c, hc⟩
      rw [Equiv.symm_apply_apply] at hret
      exact hnr hret
    let pw : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top} := ⟨readPosEquiv N ch rw_v, hp_nt⟩
    have hidx_pw : compIdxT T pw.1 = i := by
      rw [show pw.1 = readPosEquiv N ch rw_v from rfl, compIdxT_readPosEquiv, hws,
        Equiv.symm_apply_apply]
    have hfirst : firstInComp T π i = .tree pw := by
      rw [firstInComp_eq_tree_iff]
      refine ⟨(mem_compNonTop T i pw.1).mpr ⟨hidx_pw, pw.2⟩, fun r hr ↦ ?_⟩
      obtain ⟨hr_idx, hr_nt⟩ := (mem_compNonTop T i r).mp hr
      let q : {x : Fin (2 * n + 1) // T.rowSymbolAt x ≠ .top} := ⟨r, hr_nt⟩
      let rz : ReadVertex N ch :=
        ⟨.inl (origTreeVertex N ch q).1, isReadVertex_of_isTreeNode (origTreeVertex N ch q).2⟩
      have hsz : compStart M rz.1 = compIndexEquiv N ch i := by
        dsimp only [M, rz]; rw [compStart_origTreeVertex, hr_idx]
      have hd_le := hwmin (origTreeVertex N ch q).1 (origTreeVertex N ch q).2 hsz
      have hkey_le : vertexKey N ch rw_v.1 ≤ vertexKey N ch rz.1 := by
        rw [vertexKey_apply, vertexKey_apply, hws, hsz, Equiv.symm_apply_apply,
          Prod.Lex.toLex_le_toLex]
        exact .inr ⟨rfl, hd_le⟩
      have hpos_le := (readPosEquiv_le_iff N ch).mpr hkey_le
      simpa [pw, rz, readPosEquiv_origTreeVertex] using hpos_le
    rw [hfirst, decodeToOrigEquiv_tree]
    have hinl : ((readPosEquiv N ch).symm pw.1).1 = .inl w := by
      dsimp only [pw]; rw [Equiv.symm_apply_apply]
    exact Sum.inl.inj ((origTreeVertex_spec N ch pw).symm.trans hinl)
  · obtain ⟨hno, hleaf⟩ := phi_next_leaf_case N ch hwl hws (d₀ := 0) fun z hz hzs _ ↦
      hwmin z hz hzs
    have hemp : compNonTop T i = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r hr
      obtain ⟨hr_idx, hr_nt⟩ := (mem_compNonTop T i r).mp hr
      let q : {x : Fin (2 * n + 1) // T.rowSymbolAt x ≠ .top} := ⟨r, hr_nt⟩
      have hzs := compStart_origTreeVertex N ch q
      dsimp only [T] at hr_idx; rw [hr_idx] at hzs
      exact hno _ (origTreeVertex N ch q).2 hzs
        (compDepth_pos_of_isTreeNode N ch (origTreeVertex N ch q).2)
    have hfirst : firstInComp T π i = .leaf (π i) :=
      (firstInComp_eq_leaf_iff T π i (π i)).mpr ⟨hemp, rfl⟩
    rw [hfirst]
    exact hleaf

private theorem phi_nextInComp_eq {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1)
    (q : {q : Fin (2 * n + 1) // (encodeTableau N ch).rowSymbolAt q ≠ .top}) {w : V}
    (hw : N.1.IsTreeNode w ∨ N.1.IsLeaf w)
    (hws : compStart (subdivideNetwork N.1 ch) (.inl w) =
      compIndexEquiv N ch (compIdxT (encodeTableau N ch) q.1))
    (hwd : compDepth (subdivideNetwork N.1 ch) (.inl (origTreeVertex N ch q).1) <
      compDepth (subdivideNetwork N.1 ch) (.inl w))
    (hwmin : ∀ z : V, N.1.IsTreeNode z →
      compStart (subdivideNetwork N.1 ch) (.inl z) =
        compIndexEquiv N ch (compIdxT (encodeTableau N ch) q.1) →
      compDepth (subdivideNetwork N.1 ch) (.inl (origTreeVertex N ch q).1) <
        compDepth (subdivideNetwork N.1 ch) (.inl z) →
      compDepth (subdivideNetwork N.1 ch) (.inl w) ≤
        compDepth (subdivideNetwork N.1 ch) (.inl z)) :
    decodeToOrigEquiv N ch (nextInComp (encodeTableau N ch) (encodeLeafPerm N ch) q) = w := by
  let M := subdivideNetwork N.1 ch
  let T := encodeTableau N ch
  let π := encodeLeafPerm N ch
  let i := compIdxT T q.1
  let vq := (origTreeVertex N ch q).1
  let rq : ReadVertex N ch :=
    ⟨.inl vq, isReadVertex_of_isTreeNode (origTreeVertex N ch q).2⟩
  have hsq : compStart M rq.1 = compIndexEquiv N ch i := compStart_origTreeVertex N ch q
  have hrq_pos : readPosEquiv N ch rq = q.1 := readPosEquiv_origTreeVertex N ch q
  rcases hw with hwt | hwl
  · have hnr : ¬ M.IsRetNode (.inl w) := fun h ↦
      ((subdivideNetwork_isRetNode_inl N.1 ch w).mp h).not_isTreeNode hwt
    let rw_v : ReadVertex N ch := ⟨.inl w, isReadVertex_of_isTreeNode hwt⟩
    have hp_nt : T.rowSymbolAt (readPosEquiv N ch rw_v) ≠ .top := by
      intro htop
      obtain ⟨c, hc⟩ := (T.rowSymbolAt_eq_top_iff _).mp htop
      have hret := (exists_encodeTableau_top_eq_iff N ch (readPosEquiv N ch rw_v)).mp ⟨c, hc⟩
      rw [Equiv.symm_apply_apply] at hret
      exact hnr hret
    let pw : {p : Fin (2 * n + 1) // T.rowSymbolAt p ≠ .top} := ⟨readPosEquiv N ch rw_v, hp_nt⟩
    have hidx_pw : compIdxT T pw.1 = i := by
      rw [show pw.1 = readPosEquiv N ch rw_v from rfl, compIdxT_readPosEquiv, hws,
        Equiv.symm_apply_apply]
    have hlt_pw : q.1 < pw.1 := by
      rw [← hrq_pos]; change readPosEquiv N ch rq < readPosEquiv N ch rw_v
      rw [readPosEquiv_lt_iff, vertexKey_apply, vertexKey_apply, hsq, hws, Equiv.symm_apply_apply,
        Prod.Lex.toLex_lt_toLex]
      exact .inr ⟨rfl, hwd⟩
    have hnext : nextInComp T π q = .tree pw := by
      rw [nextInComp_eq_tree_iff]
      refine ⟨(mem_nextNonTop T q.1 pw.1).mpr ⟨hlt_pw, hidx_pw, pw.2⟩, fun r hr ↦ ?_⟩
      obtain ⟨hqr, hr_idx, hr_nt⟩ := (mem_nextNonTop T q.1 r).mp hr
      let q' : {x : Fin (2 * n + 1) // T.rowSymbolAt x ≠ .top} := ⟨r, hr_nt⟩
      let rz : ReadVertex N ch :=
        ⟨.inl (origTreeVertex N ch q').1, isReadVertex_of_isTreeNode (origTreeVertex N ch q').2⟩
      have hsz : compStart M rz.1 = compIndexEquiv N ch i := by
        dsimp only [M, rz, i, T]; rw [compStart_origTreeVertex, hr_idx]
      have hkey_qz : vertexKey N ch rq.1 < vertexKey N ch rz.1 := by
        rw [← readPosEquiv_lt_iff, hrq_pos, readPosEquiv_origTreeVertex]
        exact hqr
      rw [vertexKey_apply, vertexKey_apply, hsq, hsz, Equiv.symm_apply_apply,
        Prod.Lex.toLex_lt_toLex] at hkey_qz
      have hzd : compDepth M (.inl vq) < compDepth M (.inl (origTreeVertex N ch q').1) := by
        rcases hkey_qz with hlt | ⟨_, hlt⟩
        · exact (lt_irrefl _ hlt).elim
        · exact hlt
      have hd_le := hwmin (origTreeVertex N ch q').1 (origTreeVertex N ch q').2 hsz hzd
      have hkey_le : vertexKey N ch rw_v.1 ≤ vertexKey N ch rz.1 := by
        rw [vertexKey_apply, vertexKey_apply, hws, hsz, Equiv.symm_apply_apply,
          Prod.Lex.toLex_le_toLex]
        exact .inr ⟨rfl, hd_le⟩
      have hpos_le := (readPosEquiv_le_iff N ch).mpr hkey_le
      simpa [pw, rz, readPosEquiv_origTreeVertex] using hpos_le
    rw [hnext, decodeToOrigEquiv_tree]
    have hinl : ((readPosEquiv N ch).symm pw.1).1 = .inl w := by
      dsimp only [pw]; rw [Equiv.symm_apply_apply]
    exact Sum.inl.inj ((origTreeVertex_spec N ch pw).symm.trans hinl)
  · obtain ⟨hno, hleaf⟩ := phi_next_leaf_case N ch hwl hws hwmin
    have hemp : nextNonTop T q.1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r hr
      obtain ⟨hqr, hr_idx, hr_nt⟩ := (mem_nextNonTop T q.1 r).mp hr
      let q' : {x : Fin (2 * n + 1) // T.rowSymbolAt x ≠ .top} := ⟨r, hr_nt⟩
      let rz : ReadVertex N ch :=
        ⟨.inl (origTreeVertex N ch q').1, isReadVertex_of_isTreeNode (origTreeVertex N ch q').2⟩
      have hsz : compStart M rz.1 = compIndexEquiv N ch i := by
        dsimp only [M, rz, i, T]; rw [compStart_origTreeVertex, hr_idx]
      have hkey_qz : vertexKey N ch rq.1 < vertexKey N ch rz.1 := by
        rw [← readPosEquiv_lt_iff, hrq_pos, readPosEquiv_origTreeVertex]
        exact hqr
      rw [vertexKey_apply, vertexKey_apply, hsq, hsz, Equiv.symm_apply_apply,
        Prod.Lex.toLex_lt_toLex] at hkey_qz
      have hzd : compDepth M (.inl vq) < compDepth M (.inl (origTreeVertex N ch q').1) := by
        rcases hkey_qz with hlt | ⟨_, hlt⟩
        · exact (lt_irrefl _ hlt).elim
        · exact hlt
      exact hno _ (origTreeVertex N ch q').2 hsz hzd
    have hnext : nextInComp T π q = .leaf (π i) :=
      (nextInComp_eq_leaf_iff T π q (π i)).mpr ⟨hemp, rfl⟩
    rw [hnext]
    exact hleaf

private theorem isTreeNode_or_isLeaf_of_not_isRet_of_adj {n : ℕ} (N : OneRetTreeChild V (n + 1))
    {u w : V} (hadj : N.1.digraph.Adj u w) (hnr : ¬ N.1.IsRetNode w) :
    N.1.IsTreeNode w ∨ N.1.IsLeaf w := by
  rcases N.1.vertex_cases w with rfl | hl | ht | hr
  · exact (N.1.not_adj_root u hadj).elim
  · exact .inr hl
  · exact .inl ht
  · exact (hnr hr).elim

private theorem nextInComp_free_eq {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1)
    (q : {q : Fin (2 * n + 1) // (encodeTableau N ch).rowSymbolAt q ≠ .top})
    (hf : IsFreeTreeNode N.1 (origTreeVertex N ch q).1) :
    decodeToOrigEquiv N ch (nextInComp (encodeTableau N ch) (encodeLeafPerm N ch) q) =
      (ch ⟨(origTreeVertex N ch q).1, hf⟩).1 := by
  let M := subdivideNetwork N.1 ch
  let u : {v : V // IsFreeTreeNode N.1 v} := ⟨(origTreeVertex N ch q).1, hf⟩
  let w := (ch u).1
  have hnr_u : ¬ N.1.IsRetNode w := u.2.not_isRetNode_of_adj (ch u).2
  have hw_case : N.1.IsTreeNode w ∨ N.1.IsLeaf w :=
    isTreeNode_or_isLeaf_of_not_isRet_of_adj N (ch u).2 hnr_u
  have ha1 : M.digraph.Adj (.inl u.1) (.inr (u, false)) := by
    rw [subdivideNetwork_digraph, subdivideDigraph_adj_inl_inr]
  have ha2 : M.digraph.Adj (.inr (u, false)) (.inl w) := by
    rw [subdivideNetwork_digraph, subdivideDigraph_adj_inr_false_inl]
  have hnr1 := subdivideNetwork_not_isRetNode_inr_false N.1 ch u
  have hnr2 : ¬ M.IsRetNode (.inl w) := fun h ↦
    hnr_u ((subdivideNetwork_isRetNode_inl N.1 ch w).mp h)
  have hs1 := compStart_eq_of_adj_not_ret ha1 hnr1
  have hd1 := compDepth_eq_succ_of_adj_not_ret ha1 hnr1
  have hs2 := compStart_eq_of_adj_not_ret ha2 hnr2
  have hd2 := compDepth_eq_succ_of_adj_not_ret ha2 hnr2
  have hsu := compStart_origTreeVertex N ch q
  have hws : compStart M (.inl w) = compIndexEquiv N ch (compIdxT (encodeTableau N ch) q.1) := by
    simpa [M, u] using hs2.trans (hs1.trans hsu)
  refine phi_nextInComp_eq N ch q hw_case hws (by dsimp only [M, u, w] at hd1 hd2 ⊢; omega) ?_
  intro z _ hzs hzd
  by_contra hlt; rw [not_le] at hlt
  have hzd' : compDepth M (.inl u.1) < compDepth M (.inl z) := hzd
  have hlt' : compDepth M (.inl z) < compDepth M (.inl w) := hlt
  have heq : compDepth M (.inl z) = compDepth M (.inr (u, false)) := by
    dsimp only [M, u, w] at hd1 hd2 hzd' hlt' ⊢; omega
  have heq1 : compStart M (.inl z) = compStart M (.inr (u, false)) := by
    dsimp only [M, u] at hs1 hzs ⊢; rw [hzs, hs1, hsu]
  have hv := eq_of_subdivide_compStart_depth_eq N ch heq1 heq
  cases hv

private theorem firstInComp_succ_nonBottom {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) {c : Fin n} (hc : c ≠ (encodeTableau N ch).bottomCol) :
    ∃ u : {u : V // IsFreeTreeNode N.1 u},
      (origTreeVertex N ch ⟨(encodeTableau N ch).middle c, by simp⟩).1 = u.1 ∧
      decodeToOrigEquiv N ch
        (firstInComp (encodeTableau N ch) (encodeLeafPerm N ch) c.succ) =
        (otherFreeChild N.1 u (ch u)).1 := by
  let M := subdivideNetwork N.1 ch
  let T := encodeTableau N ch
  obtain ⟨ρ, hρ, huniq⟩ := existsUnique_isRetNode N.1 N.2.2
  have hmem := M.mem_retNodes_iff.mpr (isRetNode_compIndexEquiv_succ N ch c)
  rw [subdivideNetwork_mem_retNodes_of_ret_one N.1 ch hρ huniq] at hmem
  rcases hmem with hc_eq | ⟨u, hu_eq⟩
  · obtain ⟨hρ', hcb⟩ := compIndexEquiv_encodeBottomCol N ch
    rw [huniq _ hρ'] at hcb
    have hinj := (compIndexEquiv N ch).injective (Subtype.ext (hc_eq.trans hcb.symm))
    exact (hc ((Fin.succ_inj.mp hinj).trans (encodeTableau_bottomCol N ch).symm)).elim
  · have hmax_mem : T.middle c ∈ (readParents N ch c).image (readPosEquiv N ch) := by
      dsimp only [T]; rw [encodeTableau_middle]; exact Finset.max'_mem _ _
    obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hmax_mem
    have hr_eq : r = (readPosEquiv N ch).symm (T.middle c) :=
      ((readPosEquiv N ch).symm_apply_eq.mpr hreq.symm).symm
    have hadj : M.digraph.Adj (.inl (origTreeVertex N ch ⟨T.middle c, by dsimp [T]; simp⟩).1)
        (.inr (u, true)) := by
      rw [← origTreeVertex_spec, ← hr_eq, ← hu_eq]; exact mem_readParents.mp hr
    rw [subdivideNetwork_digraph, subdivideDigraph_adj_inl_inr] at hadj
    refine ⟨u, hadj, ?_⟩
    let w := (otherFreeChild N.1 u (ch u)).1
    have hnr_w : ¬ N.1.IsRetNode w := u.2.not_isRetNode_of_adj (otherFreeChild N.1 u (ch u)).2
    have hw_case := isTreeNode_or_isLeaf_of_not_isRet_of_adj N (otherFreeChild N.1 u (ch u)).2 hnr_w
    have ha : M.digraph.Adj (.inr (u, true)) (.inl w) := by
      rw [subdivideNetwork_digraph, subdivideDigraph_adj_inr_true_inl]
    have hnr_M : ¬ M.IsRetNode (.inl w) := fun h ↦
      hnr_w ((subdivideNetwork_isRetNode_inl N.1 ch w).mp h)
    have hs : compStart M (.inl w) = compIndexEquiv N ch c.succ := by
      rw [compStart_eq_of_adj_not_ret ha hnr_M, ← hu_eq, compStart_val_mem]
    have hd : compDepth M (.inl w) = 1 := by
      rw [compDepth_eq_succ_of_adj_not_ret ha hnr_M, ← hu_eq, compDepth_val_mem]
    refine phi_firstInComp_eq N ch hw_case hs fun z hz _ ↦ ?_
    rw [hd]; exact compDepth_pos_of_isTreeNode N ch hz

private theorem decodeToOrigEquiv_adj_fwd {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) {x y : DecodeVertex (encodeTableau N ch)}
    (hxy : (decodeNetRaw (encodeTableau N ch) (encodeLeafPerm N ch)).1.digraph.Adj x y) :
    N.1.digraph.Adj (decodeToOrigEquiv N ch x) (decodeToOrigEquiv N ch y) := by
  let M := subdivideNetwork N.1 ch
  let T := encodeTableau N ch
  let π := encodeLeafPerm N ch
  let ρ := Classical.choose (existsUnique_isRetNode N.1 N.2.2).exists
  have hρ : N.1.IsRetNode ρ := Classical.choose_spec (existsUnique_isRetNode N.1 N.2.2).exists
  rw [decodeNetRaw_digraph] at hxy
  rcases x with _ | l | q | _
  · rw [decodeDigraph_adj_root] at hxy; subst hxy
    obtain ⟨w, hw, hnr⟩ := N.1.isTreeChild_iff.mp N.2.1 N.1.root N.1.not_isLeaf_root
    have ha : M.digraph.Adj (.inl N.1.root) (.inl w) := by
      rw [subdivideNetwork_digraph, subdivideDigraph_adj_inl_inl]
      exact ⟨hw, fun hf ↦ hf.isTreeNode.ne_root rfl⟩
    have hnr_M : ¬ M.IsRetNode (.inl w) := fun h ↦
      hnr ((subdivideNetwork_isRetNode_inl N.1 ch w).mp h)
    have hs : compStart M (.inl w) = compIndexEquiv N ch 0 := by
      rw [compStart_eq_of_adj_not_ret ha hnr_M, ← subdivideNetwork_root N.1 ch,
        ← rootStart_val M, compStart_val_mem, compIndexEquiv_zero]
    have hd : compDepth M (.inl w) = 1 := by
      rw [compDepth_eq_succ_of_adj_not_ret ha hnr_M, ← subdivideNetwork_root N.1 ch,
        ← rootStart_val M, compDepth_val_mem]
    have hphi := phi_firstInComp_eq N ch (isTreeNode_or_isLeaf_of_not_isRet_of_adj N hw hnr) hs
      fun z hz _ ↦ by rw [hd]; exact compDepth_pos_of_isTreeNode N ch hz
    simpa [hphi] using hw
  · exact (decodeDigraph_adj_leaf T π l y hxy).elim
  · rw [decodeDigraph_adj_tree] at hxy
    rcases hxy with rfl | rfl
    · let v := (origTreeVertex N ch q).1
      have hv : N.1.IsTreeNode v := (origTreeVertex N ch q).2
      by_cases hf : IsFreeTreeNode N.1 v
      · rw [nextInComp_free_eq N ch q hf]
        exact (ch ⟨v, hf⟩).2
      · obtain ⟨w, hw, hnr⟩ := N.1.isTreeChild_iff.mp N.2.1 v hv.not_isLeaf
        have ha : M.digraph.Adj (.inl v) (.inl w) := by
          rw [subdivideNetwork_digraph, subdivideDigraph_adj_inl_inl]; exact ⟨hw, hf⟩
        have hnr_M : ¬ M.IsRetNode (.inl w) := fun h ↦
          hnr ((subdivideNetwork_isRetNode_inl N.1 ch w).mp h)
        have hs : compStart M (.inl w) = compIndexEquiv N ch (compIdxT T q.1) := by
          rw [compStart_eq_of_adj_not_ret ha hnr_M]; exact compStart_origTreeVertex N ch q
        have hd : compDepth M (.inl w) = compDepth M (.inl v) + 1 :=
          compDepth_eq_succ_of_adj_not_ret ha hnr_M
        have hphi := phi_nextInComp_eq N ch q (isTreeNode_or_isLeaf_of_not_isRet_of_adj N hw hnr)
          hs (by rw [hd]; exact Nat.lt_succ_self _) fun z _ _ hzd ↦ by rw [hd]; exact hzd
        simpa [hphi] using hw
    · by_cases hret : otherTreeTarget T π q = .ret
      · rw [hret, decodeToOrigEquiv_ret, decodeToOrigEquiv_tree]
        have hbm := (otherTreeTarget_eq_ret_iff T π q).mp hret
        have hmem : q.1 ∈ (readParents N ch (encodeBottomCol N ch)).image (readPosEquiv N ch) := by
          rcases hbm with hb | hm
          · rw [hb]; dsimp only [T]; rw [encodeTableau_bottom]; exact Finset.min'_mem _ _
          · rw [hm]; dsimp only [T]; rw [encodeTableau_middle, encodeTableau_bottomCol]
            exact Finset.max'_mem _ _
        obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hmem
        have hr_eq : r = (readPosEquiv N ch).symm q.1 :=
          ((readPosEquiv N ch).symm_apply_eq.mpr hreq.symm).symm
        obtain ⟨hρ', hcb⟩ := compIndexEquiv_encodeBottomCol N ch
        have huniq := (existsUnique_isRetNode N.1 N.2.2).unique hρ' hρ
        have hadj_M : M.digraph.Adj (.inl (origTreeVertex N ch q).1) (.inl ρ) := by
          rw [← origTreeVertex_spec, ← hr_eq, ← huniq, ← hcb]; exact mem_readParents.mp hr
        rw [subdivideNetwork_digraph, subdivideDigraph_adj_inl_inl] at hadj_M
        exact hadj_M.1
      · rcases hc : T.cellEquiv.symm q.1 with c | (c | ⟨⟩)
        · have hm : q.1 = T.middle c := (T.cellEquiv_symm_eq_inl_iff q.1 c).mp hc
          have hq_eq : q = ⟨T.middle c, by dsimp only [T]; simp⟩ := Subtype.ext hm
          have hne : c ≠ T.bottomCol := fun heq ↦ hret (by
            rw [hq_eq, otherTreeTarget_middle]; simp [heq])
          have hoth : otherTreeTarget T π q = firstInComp T π c.succ := by
            rw [hq_eq, otherTreeTarget_middle]; simp [hne]
          rw [hoth]
          obtain ⟨u, hu_eq, hphi⟩ := firstInComp_succ_nonBottom N ch hne
          rw [decodeToOrigEquiv_tree, hq_eq, hu_eq, hphi]
          exact (otherFreeChild N.1 u (ch u)).2
        · exact absurd hc ((T.cellEquiv_symm_eq_inr_inl_iff q.1 c).not.mpr fun h ↦
            q.2 (h ▸ T.rowSymbolAt_top c))
        · have hb : q.1 = T.bottom := (T.cellEquiv_symm_eq_inr_inr_iff q.1).mp hc
          have hq_eq : q = ⟨T.bottom, by dsimp only [T]; simp⟩ := Subtype.ext hb
          exact absurd (by rw [hq_eq, otherTreeTarget_bottom]) hret
  · rw [decodeDigraph_adj_ret] at hxy; subst hxy
    obtain ⟨w, hw, hnr⟩ := N.1.isTreeChild_iff.mp N.2.1 ρ hρ.not_isLeaf
    obtain ⟨hρ', hcb⟩ := compIndexEquiv_encodeBottomCol N ch
    have hρ_eq : Classical.choose (existsUnique_isRetNode N.1 N.2.2).exists = ρ := rfl
    rw [hρ_eq, ← encodeTableau_bottomCol N ch] at hcb
    have ha : M.digraph.Adj (.inl ρ) (.inl w) := by
      rw [subdivideNetwork_digraph, subdivideDigraph_adj_inl_inl]
      exact ⟨hw, fun hf ↦ hρ.not_isTreeNode hf.isTreeNode⟩
    have hnr_M : ¬ M.IsRetNode (.inl w) := fun h ↦
      hnr ((subdivideNetwork_isRetNode_inl N.1 ch w).mp h)
    have hs : compStart M (.inl w) = compIndexEquiv N ch T.bottomCol.succ := by
      rw [compStart_eq_of_adj_not_ret ha hnr_M, ← hcb, compStart_val_mem]
    have hd : compDepth M (.inl w) = 1 := by
      rw [compDepth_eq_succ_of_adj_not_ret ha hnr_M, ← hcb, compDepth_val_mem]
    have hphi := phi_firstInComp_eq N ch (isTreeNode_or_isLeaf_of_not_isRet_of_adj N hw hnr) hs
      fun z hz _ ↦ by rw [hd]; exact compDepth_pos_of_isTreeNode N ch hz
    dsimp only [T, π, ρ] at hphi ⊢
    rw [decodeToOrigEquiv_ret]
    exact hphi ▸ hw

private noncomputable def decodeToOrigIso {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) :
    NetworkIso (decodeNetRaw (encodeTableau N ch) (encodeLeafPerm N ch)).1 N.1 := by
  classical
  let N₀ := decodeNetRaw (encodeTableau N ch) (encodeLeafPerm N ch)
  let φ₀ := decodeToOrigEquiv N ch
  let hρ : N.1.IsRetNode (φ₀ .ret) :=
    Classical.choose_spec (existsUnique_isRetNode N.1 N.2.2).exists
  have hout_eq : ∀ x : DecodeVertex (encodeTableau N ch),
      N₀.1.digraph.outDegree x = N.1.digraph.outDegree (φ₀ x) := by
    intro x
    rcases x with _ | l | q | _
    · rw [decodeNetRaw_digraph, decodeDigraph_outDegree_root, decodeToOrigEquiv_root,
        N.1.root_outDeg]
    · rw [decodeNetRaw_digraph, decodeDigraph_outDegree_leaf, decodeToOrigEquiv_leaf,
        (N.1.leafLabel l).2]
    · rw [decodeNetRaw_digraph, decodeDigraph_outDegree_tree, decodeToOrigEquiv_tree,
        (origTreeVertex N ch q).2.outDegree_eq]
    · rw [decodeNetRaw_digraph, decodeDigraph_outDegree_ret, hρ.outDegree_eq]
  have hadj_iff : ∀ x y : DecodeVertex (encodeTableau N ch),
      N.1.digraph.Adj (φ₀ x) (φ₀ y) ↔ N₀.1.digraph.Adj x y := fun x y ↦ by
    let S₁ := Finset.univ.filter fun z ↦ N₀.1.digraph.Adj x z
    let S₂ := Finset.univ.filter fun w ↦ N.1.digraph.Adj (φ₀ x) w
    have hsub : S₁.map φ₀.toEmbedding ⊆ S₂ := fun w hw ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hw
      exact mem_filter.mpr ⟨mem_univ _, decodeToOrigEquiv_adj_fwd N ch (mem_filter.mp hz).2⟩
    have hcard : S₂.card ≤ (S₁.map φ₀.toEmbedding).card := by
      rw [Finset.card_map, ← N₀.1.digraph.outDegree_eq_card_filter,
        ← N.1.digraph.outDegree_eq_card_filter, hout_eq x]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    have hin : φ₀ y ∈ S₂ ↔ y ∈ S₁ := by rw [← heq]; simp
    simpa [S₁, S₂] using hin
  exact
    { toIso := { toEquiv := φ₀, map_rel_iff' := hadj_iff _ _ }
      map_root := show φ₀ N₀.1.root = N.1.root by
        dsimp only [N₀, φ₀]; rw [decodeNetRaw_root, decodeToOrigEquiv_root]
      map_leaf := fun l ↦ show φ₀ (N₀.1.leafLabel l).1 = (N.1.leafLabel l).1 by
        dsimp only [N₀, φ₀]; rw [decodeNetRaw_leafLabel_val, decodeToOrigEquiv_leaf] }

private theorem decodeToOrigIso_freeEdgeChoice {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) :
    (decodeToOrigIso N ch).freeEdgeChoiceEquiv
        (decodeFreeChoiceRaw (encodeTableau N ch) (encodeLeafPerm N ch)) = ch := by
  let T := encodeTableau N ch
  let π := encodeLeafPerm N ch
  let φ := decodeToOrigIso N ch
  funext u
  apply Subtype.ext
  rw [NetworkIso.freeEdgeChoiceEquiv_apply]
  let rv : ReadVertex N ch := ⟨.inl u.1, isReadVertex_of_isTreeNode u.2.isTreeNode⟩
  have hnr : ¬ (subdivideNetwork N.1 ch).IsRetNode (.inl u.1) := fun h ↦
    ((subdivideNetwork_isRetNode_inl N.1 ch u.1).mp h).not_isTreeNode u.2.isTreeNode
  have hp_nt : T.rowSymbolAt (readPosEquiv N ch rv) ≠ .top := by
    intro htop
    obtain ⟨c, hc⟩ := (T.rowSymbolAt_eq_top_iff _).mp htop
    have hret := (exists_encodeTableau_top_eq_iff N ch (readPosEquiv N ch rv)).mp ⟨c, hc⟩
    rw [Equiv.symm_apply_apply] at hret
    exact hnr hret
  let q : {q : Fin (2 * n + 1) // T.rowSymbolAt q ≠ .top} := ⟨readPosEquiv N ch rv, hp_nt⟩
  have hq_orig : origTreeVertex N ch q = ⟨u.1, u.2.isTreeNode⟩ := by
    apply Subtype.ext
    have hinl : ((readPosEquiv N ch).symm q.1).1 = .inl u.1 := by
      dsimp only [q]; rw [Equiv.symm_apply_apply]
    exact Sum.inl.inj ((origTreeVertex_spec N ch q).symm.trans hinl)
  have hφq : φ (.tree q) = u.1 := by
    change decodeToOrigEquiv N ch (.tree q) = u.1
    rw [decodeToOrigEquiv_tree, hq_orig]
  have hsymm : (φ.freeTreeEquiv.symm u).1 = .tree q := by
    rw [NetworkIso.freeTreeEquiv_symm_apply]
    exact φ.toIso.injective ((φ.apply_symm_apply u.1).trans hφq.symm)
  have hfree_q : IsFreeTreeNode (decodeNetRaw T π).1 (.tree q) :=
    hsymm ▸ (φ.freeTreeEquiv.symm u).2
  have hsub : φ.freeTreeEquiv.symm u = ⟨.tree q, hfree_q⟩ := Subtype.ext hsymm
  rw [hsub, decodeFreeChoiceRaw_tree]
  have hf_q : IsFreeTreeNode N.1 (origTreeVertex N ch q).1 := hq_orig ▸ u.2
  have hnext := nextInComp_free_eq N ch q hf_q
  change decodeToOrigEquiv N ch (nextInComp T π q) = _ at hnext
  have hcoe : (ch ⟨(origTreeVertex N ch q).1, hf_q⟩).1 = (ch u).1 :=
    congrArg (fun x : {v : V // IsFreeTreeNode N.1 v} ↦ (ch x).1)
      (Subtype.ext (congrArg (Subtype.val (p := N.1.IsTreeNode)) hq_orig))
  exact hnext.trans hcoe

/-- Left inverse: `decodeChoiceClass n (encodeChoiceClass C) = C`. -/
@[simp] theorem decodeChoiceClass_encodeChoiceClass (n : ℕ)
    (C : OneRetTreeChildChoiceClass (n + 1)) :
    decodeChoiceClass n (encodeChoiceClass C) = C := by
  obtain ⟨⟨N, ch⟩, rfl⟩ := OneRetTreeChildChoiceClass.exists_rep C
  rw [encodeChoiceClass_mk, decodeChoiceClass_def]
  apply OneRetTreeChildChoiceClass.sound
  let T := encodeTableau N ch
  let π := encodeLeafPerm N ch
  refine ⟨(decodeNetIso T π).symm.trans (decodeToOrigIso N ch), ?_⟩
  rw [NetworkIso.freeEdgeChoiceEquiv_trans, Equiv.trans_apply,
    NetworkIso.freeEdgeChoiceEquiv_symm, decodeFreeChoice_def, Equiv.symm_apply_apply]
  exact decodeToOrigIso_freeEdgeChoice N ch

/-- Explicit bijection between `(N, ch)` isomorphism classes on `n + 1` leaves and pairs
`(T, π) : TridentShapeTableau n × Equiv.Perm (Fin (n + 1))`. -/
noncomputable def networkTableauEquiv (n : ℕ) :
    OneRetTreeChildChoiceClass (n + 1) ≃ TridentShapeTableau n × Equiv.Perm (Fin (n + 1)) where
  toFun := encodeChoiceClass
  invFun := decodeChoiceClass n
  left_inv := decodeChoiceClass_encodeChoiceClass n
  right_inv := encodeChoiceClass_decodeChoiceClass n

@[simp] theorem networkTableauEquiv_apply (n : ℕ) (C : OneRetTreeChildChoiceClass (n + 1)) :
    networkTableauEquiv n C = encodeChoiceClass C := by rfl

@[simp] theorem networkTableauEquiv_symm_apply (n : ℕ)
    (p : TridentShapeTableau n × Equiv.Perm (Fin (n + 1))) :
    (networkTableauEquiv n).symm p = decodeChoiceClass n p := by rfl

/-- A `(N, ch)` class projects to a trident-containing network iff its encoded tableau satisfies
the trident condition. -/
theorem hasTridentClass_toNetworkClass_iff {n : ℕ} (C : OneRetTreeChildChoiceClass (n + 1)) :
    HasTridentClass C.toNetworkClass ↔ (encodeChoiceClass C).1.IsTridentTableau := by
  obtain ⟨⟨N, ch⟩, rfl⟩ := OneRetTreeChildChoiceClass.exists_rep C
  rw [OneRetTreeChildChoiceClass.toNetworkClass_mk, hasTridentClass_mk, encodeChoiceClass_mk]
  exact hasTrident_iff_isTridentTableau N ch

/-- Restriction of `networkTableauEquiv` to trident-containing `(N, ch)` classes and
`TridentTableau n × Equiv.Perm (Fin (n + 1))`. -/
noncomputable def networkTridentEquiv (n : ℕ) :
    {C : OneRetTreeChildChoiceClass (n + 1) // HasTridentClass C.toNetworkClass} ≃
      TridentTableau n × Equiv.Perm (Fin (n + 1)) where
  toFun C := (⟨(encodeChoiceClass C.1).1, (hasTridentClass_toNetworkClass_iff C.1).mp C.2⟩,
    (encodeChoiceClass C.1).2)
  invFun p := ⟨decodeChoiceClass n (p.1.1, p.2), by
    rw [hasTridentClass_toNetworkClass_iff, encodeChoiceClass_decodeChoiceClass]; exact p.1.2⟩
  left_inv C := Subtype.ext (decodeChoiceClass_encodeChoiceClass n C.1)
  right_inv p := by
    ext <;> simp [encodeChoiceClass_decodeChoiceClass]

/-- Exact relation $2^{m-2}\,\mathrm{TC}_{m,1} = m!\,|\mathcal{Y}_{m-1}|$ for all `1 ≤ m`. -/
theorem two_pow_mul_tcCount_eq_factorial_mul_card_tridentShape {m : ℕ} (hm : 1 ≤ m) :
    2 ^ (m - 2) * tcCount m = Nat.factorial m * Fintype.card (TridentShapeTableau (m - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_sub_one, ← card_oneRetTreeChildChoiceClass,
    Fintype.card_congr (networkTableauEquiv n), Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fin, Nat.mul_comm]

/-- Exact relation $2^{m-2}\,\mathrm{TR}_{m,1} = m!\,a_{m-1}$ for all `1 ≤ m`. -/
theorem two_pow_mul_trCount_eq_factorial_mul_aCount {m : ℕ} (hm : 1 ≤ m) :
    2 ^ (m - 2) * trCount m = Nat.factorial m * aCount (m - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_sub_one, ← card_oneRetTreeChildChoiceClass_hasTrident,
    Fintype.card_congr (networkTridentEquiv n), Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fin, ← aCount_def, Nat.mul_comm]

end NetworkTableauBijection

end Papers.arxiv_2609_28892
