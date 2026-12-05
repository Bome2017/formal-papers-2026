module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yu, Louxin Zhang, "A Short
   Combinatorial Proof of the Pons-Batle Identity for Counting Tree-Child Networks",
   arXiv:2609.04979, https://arxiv.org/abs/2609.04979v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04979.RootSplitInverse

/-!
# Root-Split Recurrence for Counting Tree-Child Networks

Establishes the bijective root-split decomposition `RootSplitBundle L k ≃ RootSplitTC L k` and
deduces Proposition `prop:split` (`eq:formB`) of Yu and Zhang (`arXiv:2609.04979`):
$$
  2\,a_{n,k} = \sum_{\substack{m+p=n\\ i+j+c=k}} K_0\,a_{m,i}\,a_{p,j}.
$$

## Main declarations

- `RootSplitBundle`: canonical Σ-type of root-split insertion parameters `(S, i, j, A_src, A_tgt,
  b, tc)` over subsets `S : Finset L`.
- `rootSplitBundleEquiv`: explicit equivalence `RootSplitBundle L k ≃ RootSplitTC L k` for
  `2 ≤ Fintype.card L`.
- `rootSplit_recurrence`: Proposition `prop:split` (`eq:formB`) for `2 ≤ n` and `k < n`.
-/

public section

namespace Papers.arxiv_2609_04979

open Finset BinaryPhylogeneticNetwork

/-! ### 1. Canonical Root-Split Parameter Bundle -/

/-- Canonical Σ-type of root-split insertion parameters on taxon type `L` with `k` reticulations. -/
abbrev RootSplitBundle (L : Type*) [Fintype L] [DecidableEq L] (k : ℕ) : Type _ :=
  Σ (S : Finset L) (i : Fin (k + 1)) (j : Fin (k + 1 - i.1))
    (A_src : TCNetwork {x : L // x ∈ S} i.1)
    (A_tgt : TCNetwork {x : L // x ∉ S} j.1),
    BucketPartition (TreeEdges (Quotient.out A_src).1) (k - i.1 - j.1) ×
    TargetChoice (FreeTreeNodes (Quotient.out A_tgt).1) (k - i.1 - j.1)

/-- Weight `1` for Case **T** (`Sum.inl`) and `2` for Case **R** (`Sum.inr`) target choices. -/
@[expose] def targetChoiceWeight {U : Type*} {c : ℕ} (tc : TargetChoice U c) : ℕ :=
  match tc with
  | .inl _ => 1
  | .inr _ => 2

@[simp] theorem targetChoiceWeight_inl {U : Type*} {c : ℕ} (x : TargetChoiceT U c) :
    targetChoiceWeight (Sum.inl x) = 1 := rfl

@[simp] theorem targetChoiceWeight_inr {U : Type*} {c : ℕ} (x : TargetChoiceR U c) :
    targetChoiceWeight (Sum.inr x) = 2 := rfl

/-- Forward map from `RootSplitBundle L k` into `RootSplitTC L k`. -/
@[expose] noncomputable def rootSplitBundleMap (L : Type*) [Fintype L] [DecidableEq L] {k : ℕ} :
    RootSplitBundle L k → RootSplitTC L k
  | ⟨S, i, j, A_src, A_tgt, b, tc⟩ =>
    let M_src := Quotient.out A_src
    let M_tgt := Quotient.out A_tgt
    let eL : {a : L // a ∈ S} ⊕ {a : L // a ∉ S} ≃ L := Equiv.sumCompl (· ∈ S)
    have hTC := mergeInsertNet_isTreeChild M_src.1 M_tgt.1 eL b tc M_src.2.1 M_tgt.2.1
    have hk : (mergeInsertNet M_src.1 M_tgt.1 eL b tc).reticCount = k := by
      rw [mergeInsertNet_reticCount M_src.1 M_tgt.1 eL b tc, M_src.2.2, M_tgt.2.2]
      have hi := i.isLt; have hj := j.isLt; omega
    toRootSplitTC (mergeInsertNet M_src.1 M_tgt.1 eL b tc) hTC hk
      (mergeRootSplit M_src.1 M_tgt.1 eL b tc)

theorem rootSplitProj_rootSplitBundleMap (L : Type*) [Fintype L] [DecidableEq L] {k : ℕ}
    (S : Finset L) (i : Fin (k + 1)) (j : Fin (k + 1 - i.1))
    (A_src : TCNetwork {x : L // x ∈ S} i.1) (A_tgt : TCNetwork {x : L // x ∉ S} j.1)
    (b : BucketPartition (TreeEdges (Quotient.out A_src).1) (k - i.1 - j.1))
    (tc : TargetChoice (FreeTreeNodes (Quotient.out A_tgt).1) (k - i.1 - j.1)) :
    let M_src := Quotient.out A_src
    let M_tgt := Quotient.out A_tgt
    let eL : {a : L // a ∈ S} ⊕ {a : L // a ∉ S} ≃ L := Equiv.sumCompl (· ∈ S)
    rootSplitProj (rootSplitBundleMap L ⟨S, i, j, A_src, A_tgt, b, tc⟩) =
      toTCNetwork (mergeInsertNet M_src.1 M_tgt.1 eL b tc)
        (mergeInsertNet_isTreeChild M_src.1 M_tgt.1 eL b tc M_src.2.1 M_tgt.2.1)
        (by rw [mergeInsertNet_reticCount M_src.1 M_tgt.1 eL b tc, M_src.2.2, M_tgt.2.2]
            have := i.isLt; have := j.isLt; omega) :=
  rootSplitProj_toRootSplitTC _ _ _ _

theorem weight_rootSplitBundleMap (L : Type*) [Fintype L] [DecidableEq L] {k : ℕ}
    (S : Finset L) (i : Fin (k + 1)) (j : Fin (k + 1 - i.1))
    (A_src : TCNetwork {x : L // x ∈ S} i.1) (A_tgt : TCNetwork {x : L // x ∉ S} j.1)
    (b : BucketPartition (TreeEdges (Quotient.out A_src).1) (k - i.1 - j.1))
    (tc : TargetChoice (FreeTreeNodes (Quotient.out A_tgt).1) (k - i.1 - j.1)) :
    (@ite ℕ (rootSplitBundleMap L ⟨S, i, j, A_src, A_tgt, b, tc⟩).isCaseT
        (Classical.propDecidable _) 1 2) =
      targetChoiceWeight tc := by
  let M_src := Quotient.out A_src
  let M_tgt := Quotient.out A_tgt
  let eL : {a : L // a ∈ S} ⊕ {a : L // a ∉ S} ≃ L := Equiv.sumCompl (· ∈ S)
  have hTC := mergeInsertNet_isTreeChild M_src.1 M_tgt.1 eL b tc M_src.2.1 M_tgt.2.1
  have hk : (mergeInsertNet M_src.1 M_tgt.1 eL b tc).reticCount = k := by
    rw [mergeInsertNet_reticCount M_src.1 M_tgt.1 eL b tc, M_src.2.2, M_tgt.2.2]
    have hi := i.isLt; have hj := j.isLt; omega
  have hiff : (toRootSplitTC (mergeInsertNet M_src.1 M_tgt.1 eL b tc) hTC hk
      (mergeRootSplit M_src.1 M_tgt.1 eL b tc)).isCaseT ↔ ∃ s, tc = Sum.inl s :=
    (RootSplitTC.isCaseT_toRootSplitTC (mergeInsertNet M_src.1 M_tgt.1 eL b tc) hTC hk
      (mergeRootSplit M_src.1 M_tgt.1 eL b tc)).trans
      (mergeRootSplit_isCaseT_iff M_src.1 M_tgt.1 eL b tc)
  change (@ite ℕ (toRootSplitTC (mergeInsertNet M_src.1 M_tgt.1 eL b tc) hTC hk
      (mergeRootSplit M_src.1 M_tgt.1 eL b tc)).isCaseT
      (Classical.propDecidable _) 1 2) = targetChoiceWeight tc
  split_ifs with h
  · obtain ⟨s, rfl⟩ := hiff.mp h; rfl
  · cases tc with
    | inl s => exact (h (hiff.mpr ⟨s, rfl⟩)).elim
    | inr _ => rfl

/-! ### 2. Injectivity and Surjectivity of `rootSplitBundleMap` -/

private def srcNetworkIsoOfEq {V L : Type*} [Fintype V] [Fintype L]
    {N : BinaryPhylogeneticNetwork V L} (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L)
    {rs₁ rs₂ : RootSplit N} (h : rs₁ = rs₂) :
    (rs₁.srcNetwork hTC hn).Iso
      ((rs₂.srcNetwork hTC hn).relabel (Equiv.subtypeEquivRight fun a ↦ by rw [h])) := by
  subst h
  exact
    { toDigraphIso :=
        { toFun := fun v ↦ ⟨v.1, v.2⟩
          invFun := fun v ↦ ⟨v.1, v.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := by rw [relabel_digraph]; exact Iff.rfl }
      map_leafOf := fun a ↦ by rw [relabel_leafOf]; rfl }

private def tgtNetworkIsoOfEq {V L : Type*} [Fintype V] [Fintype L]
    {N : BinaryPhylogeneticNetwork V L} (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L)
    {rs₁ rs₂ : RootSplit N} (h : rs₁ = rs₂) :
    (rs₁.tgtNetwork hTC hn).Iso
      ((rs₂.tgtNetwork hTC hn).relabel (Equiv.subtypeEquivRight fun a ↦ by rw [h])) := by
  subst h
  exact
    { toDigraphIso :=
        { toFun := fun v ↦ ⟨v.1, v.2⟩
          invFun := fun v ↦ ⟨v.1, v.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := by rw [relabel_digraph]; exact Iff.rfl }
      map_leafOf := fun a ↦ by rw [relabel_leafOf]; rfl }

private def relabelDigraphIso {V L₁ L₂ : Type*} [Fintype V] [Fintype L₁] [Fintype L₂]
    (N : BinaryPhylogeneticNetwork V L₁) (e : L₁ ≃ L₂) :
    (N.relabel e).digraph.Iso N.digraph where
  toEquiv := Equiv.refl V
  map_rel_iff' := by rw [relabel_digraph]; exact Iff.rfl

private theorem mem_mergeRootSplit_srcSet_leafOf_iff {V₁ L₁ V₂ L₂ L : Type*}
    [Fintype V₁] [Fintype L₁] [Fintype V₂] [Fintype L₂] [Fintype L]
    [DecidableEq V₁] [DecidableEq V₂]
    (A_src : BinaryPhylogeneticNetwork V₁ L₁) (A_tgt : BinaryPhylogeneticNetwork V₂ L₂)
    (eL : L₁ ⊕ L₂ ≃ L) {c : ℕ} (b : BucketPartition (TreeEdges A_src) c)
    (tc : TargetChoice (FreeTreeNodes A_tgt) c) (a : L) :
    (mergeInsertNet A_src A_tgt eL b tc).leafOf a ∈
        (mergeRootSplit A_src A_tgt eL b tc).srcSet ↔
      ∃ a₁ : L₁, eL (.inl a₁) = a := by
  rw [mergeInsertNet_leafOf]
  cases h : eL.symm a with
  | inl a₁ =>
    rw [mergeRootSplit_srcSet_iff]
    exact iff_of_true (.inl ⟨_, rfl⟩) ⟨a₁, (eL.symm_apply_eq.mp h).symm⟩
  | inr a₂ =>
    refine iff_of_false ?_ ?_
    · intro hmem
      have htgt : MergeVert.tgt ⟨A_tgt.leafOf a₂,
          A_tgt.root_ne_of_isLeaf (A_tgt.isLeaf_leafOf a₂)⟩ ∈
          (mergeRootSplit A_src A_tgt eL b tc).tgtSet :=
        (mergeRootSplit_tgtSet_iff A_src A_tgt eL b tc _).mpr (.inl ⟨_, rfl⟩)
      exact Set.disjoint_left.mp (mergeRootSplit A_src A_tgt eL b tc).disjoint_srcSet_tgtSet
        hmem htgt
    · rintro ⟨a₁, ha₁⟩
      have h' : eL.symm a = .inl a₁ := eL.symm_apply_eq.mpr ha₁.symm
      rw [h] at h'; cases h'

private noncomputable def buildSrcIso
    {V₁ V₂ V₃ V₄ L₁ L₂ L : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃] [Fintype V₄]
    [Fintype L₁] [Fintype L₂] [Fintype L] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableEq V₃] [DecidableEq V₄]
    (A_src : BinaryPhylogeneticNetwork V₁ L₁) (A_tgt : BinaryPhylogeneticNetwork V₂ L₂)
    (B_src : BinaryPhylogeneticNetwork V₃ L₁) (B_tgt : BinaryPhylogeneticNetwork V₄ L₂)
    (hTC_As : A_src.IsTreeChild) (hTC_At : A_tgt.IsTreeChild)
    (hTC_Bs : B_src.IsTreeChild) (hTC_Bt : B_tgt.IsTreeChild)
    (eL : L₁ ⊕ L₂ ≃ L) {c₁ c₂ : ℕ}
    (b₁ : BucketPartition (TreeEdges A_src) c₁) (tc₁ : TargetChoice (FreeTreeNodes A_tgt) c₁)
    (b₂ : BucketPartition (TreeEdges B_src) c₂) (tc₂ : TargetChoice (FreeTreeNodes B_tgt) c₂)
    (φ : (mergeInsertNet A_src A_tgt eL b₁ tc₁).Iso (mergeInsertNet B_src B_tgt eL b₂ tc₂))
    (htgt : φ (mergeRootSplit A_src A_tgt eL b₁ tc₁).target =
      (mergeRootSplit B_src B_tgt eL b₂ tc₂).target)
    (hsrc : φ (mergeRootSplit A_src A_tgt eL b₁ tc₁).source =
      (mergeRootSplit B_src B_tgt eL b₂ tc₂).source) :
    A_src.Iso B_src :=
  let hn : 2 ≤ Fintype.card L := mergeInsertNet_two_le_card_taxa A_src A_tgt eL
  let hTC₁ := mergeInsertNet_isTreeChild A_src A_tgt eL b₁ tc₁ hTC_As hTC_At
  let hTC₂ := mergeInsertNet_isTreeChild B_src B_tgt eL b₂ tc₂ hTC_Bs hTC_Bt
  let rs₁ := mergeRootSplit A_src A_tgt eL b₁ tc₁
  let rs₂ := mergeRootSplit B_src B_tgt eL b₂ tc₂
  have hrs : rs₁.map φ = rs₂ :=
    RootSplit.ext ((RootSplit.map_target rs₁ φ).trans htgt)
      ((RootSplit.map_source rs₁ φ).trans hsrc)
  let f₁ := mergeSrcTaxaEquiv A_src A_tgt eL b₁ tc₁
  let f₂ := mergeSrcTaxaEquiv B_src B_tgt eL b₂ tc₂
  let iso₁ := mergeRootSplit_srcNetworkIso A_src A_tgt hTC_As hTC_At
    (eL := eL) (b := b₁) (tc := tc₁)
  let iso_mid := rs₁.srcNetworkIso hTC₁ hn φ
  let iso_hrs := srcNetworkIsoOfEq ((φ.isTreeChild_iff).mp hTC₁) hn hrs
  let iso₂ := mergeRootSplit_srcNetworkIso B_src B_tgt hTC_Bs hTC_Bt
    (eL := eL) (b := b₂) (tc := tc₂)
  { toDigraphIso :=
      ((relabelDigraphIso A_src f₁.symm).symm.trans iso₁.symm.toDigraphIso).trans
        ((iso_mid.toDigraphIso.trans
          (relabelDigraphIso ((rs₁.map φ).srcNetwork ((φ.isTreeChild_iff).mp hTC₁) hn)
            (rs₁.srcTaxaEquiv φ).symm)).trans
          ((iso_hrs.toDigraphIso.trans
            (relabelDigraphIso (rs₂.srcNetwork hTC₂ hn)
              (Equiv.subtypeEquivRight fun a ↦ by rw [hrs]))).trans
            (iso₂.toDigraphIso.trans (relabelDigraphIso B_src f₂.symm))))
    map_leafOf := fun a ↦ by
      have ha0 : A_src.leafOf a = (A_src.relabel f₁.symm).leafOf (f₁.symm a) := by
        rw [relabel_leafOf, Equiv.symm_symm, Equiv.apply_symm_apply]
      have ha1 := iso₁.symm.map_leafOf (f₁.symm a)
      have ha2 := iso_mid.map_leafOf (f₁.symm a)
      rw [relabel_leafOf, Equiv.symm_symm] at ha2
      have ha3 := iso_hrs.map_leafOf ((rs₁.srcTaxaEquiv φ) (f₁.symm a))
      rw [relabel_leafOf] at ha3
      let c : {x : L // (mergeInsertNet B_src B_tgt eL b₂ tc₂).leafOf x ∈
          (mergeRootSplit B_src B_tgt eL b₂ tc₂).srcSet} :=
        (Equiv.subtypeEquivRight fun x ↦ by rw [hrs]).symm ((rs₁.srcTaxaEquiv φ) (f₁.symm a))
      have ha4 : iso₂ ((rs₂.srcNetwork hTC₂ hn).leafOf c) = B_src.leafOf (f₂ c) := by
        have h := iso₂.map_leafOf c
        rw [relabel_leafOf B_src f₂.symm c, Equiv.symm_symm] at h
        exact h
      have hfc : f₂ c = a := by
        have heL_eq : eL (.inl (f₂ c)) = eL (.inl a) := by
          rw [eL_inl_mergeSrcTaxaEquiv B_src B_tgt eL b₂ tc₂ c]
          have hc_val : c.1 = ((mergeSrcTaxaEquiv A_src A_tgt eL b₁ tc₁).symm a).1 := rfl
          rw [hc_val]
          exact mergeSrcTaxaEquiv_symm_val A_src A_tgt eL b₁ tc₁ a
        exact Sum.inl.inj (eL.injective heL_eq)
      dsimp only [RelIso.trans, RelIso.coe_fn_mk, Equiv.trans_apply]
      change iso₂.toDigraphIso (iso_hrs.toDigraphIso (iso_mid.toDigraphIso
        (iso₁.symm.toDigraphIso (A_src.leafOf a)))) = B_src.leafOf a
      rw [ha0, ha1, ha2, ha3]
      change iso₂ ((rs₂.srcNetwork hTC₂ hn).leafOf c) = B_src.leafOf a
      rw [ha4, hfc] }

private noncomputable def buildTgtIso
    {V₁ V₂ V₃ V₄ L₁ L₂ L : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃] [Fintype V₄]
    [Fintype L₁] [Fintype L₂] [Fintype L] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableEq V₃] [DecidableEq V₄]
    (A_src : BinaryPhylogeneticNetwork V₁ L₁) (A_tgt : BinaryPhylogeneticNetwork V₂ L₂)
    (B_src : BinaryPhylogeneticNetwork V₃ L₁) (B_tgt : BinaryPhylogeneticNetwork V₄ L₂)
    (hTC_As : A_src.IsTreeChild) (hTC_At : A_tgt.IsTreeChild)
    (hTC_Bs : B_src.IsTreeChild) (hTC_Bt : B_tgt.IsTreeChild)
    (eL : L₁ ⊕ L₂ ≃ L) {c₁ c₂ : ℕ}
    (b₁ : BucketPartition (TreeEdges A_src) c₁) (tc₁ : TargetChoice (FreeTreeNodes A_tgt) c₁)
    (b₂ : BucketPartition (TreeEdges B_src) c₂) (tc₂ : TargetChoice (FreeTreeNodes B_tgt) c₂)
    (φ : (mergeInsertNet A_src A_tgt eL b₁ tc₁).Iso (mergeInsertNet B_src B_tgt eL b₂ tc₂))
    (htgt : φ (mergeRootSplit A_src A_tgt eL b₁ tc₁).target =
      (mergeRootSplit B_src B_tgt eL b₂ tc₂).target)
    (hsrc : φ (mergeRootSplit A_src A_tgt eL b₁ tc₁).source =
      (mergeRootSplit B_src B_tgt eL b₂ tc₂).source) :
    A_tgt.Iso B_tgt :=
  let hn : 2 ≤ Fintype.card L := mergeInsertNet_two_le_card_taxa A_src A_tgt eL
  let hTC₁ := mergeInsertNet_isTreeChild A_src A_tgt eL b₁ tc₁ hTC_As hTC_At
  let hTC₂ := mergeInsertNet_isTreeChild B_src B_tgt eL b₂ tc₂ hTC_Bs hTC_Bt
  let rs₁ := mergeRootSplit A_src A_tgt eL b₁ tc₁
  let rs₂ := mergeRootSplit B_src B_tgt eL b₂ tc₂
  have hrs : rs₁.map φ = rs₂ :=
    RootSplit.ext ((RootSplit.map_target rs₁ φ).trans htgt)
      ((RootSplit.map_source rs₁ φ).trans hsrc)
  let f₁ := mergeTgtTaxaEquiv A_src A_tgt eL b₁ tc₁
  let f₂ := mergeTgtTaxaEquiv B_src B_tgt eL b₂ tc₂
  let iso₁ := mergeRootSplit_tgtNetworkIso A_src A_tgt hTC_As hTC_At
    (eL := eL) (b := b₁) (tc := tc₁)
  let iso_mid := rs₁.tgtNetworkIso hTC₁ hn φ
  let iso_hrs := tgtNetworkIsoOfEq ((φ.isTreeChild_iff).mp hTC₁) hn hrs
  let iso₂ := mergeRootSplit_tgtNetworkIso B_src B_tgt hTC_Bs hTC_Bt
    (eL := eL) (b := b₂) (tc := tc₂)
  { toDigraphIso :=
      ((relabelDigraphIso A_tgt f₁.symm).symm.trans iso₁.symm.toDigraphIso).trans
        ((iso_mid.toDigraphIso.trans
          (relabelDigraphIso ((rs₁.map φ).tgtNetwork ((φ.isTreeChild_iff).mp hTC₁) hn)
            (rs₁.tgtTaxaEquiv φ).symm)).trans
          ((iso_hrs.toDigraphIso.trans
            (relabelDigraphIso (rs₂.tgtNetwork hTC₂ hn)
              (Equiv.subtypeEquivRight fun a ↦ by rw [hrs]))).trans
            (iso₂.toDigraphIso.trans (relabelDigraphIso B_tgt f₂.symm))))
    map_leafOf := fun a ↦ by
      have ha0 : A_tgt.leafOf a = (A_tgt.relabel f₁.symm).leafOf (f₁.symm a) := by
        rw [relabel_leafOf, Equiv.symm_symm, Equiv.apply_symm_apply]
      have ha1 := iso₁.symm.map_leafOf (f₁.symm a)
      have ha2 := iso_mid.map_leafOf (f₁.symm a)
      rw [relabel_leafOf, Equiv.symm_symm] at ha2
      have ha3 := iso_hrs.map_leafOf ((rs₁.tgtTaxaEquiv φ) (f₁.symm a))
      rw [relabel_leafOf] at ha3
      let c : {x : L // (mergeInsertNet B_src B_tgt eL b₂ tc₂).leafOf x ∈
          (mergeRootSplit B_src B_tgt eL b₂ tc₂).tgtSet} :=
        (Equiv.subtypeEquivRight fun x ↦ by rw [hrs]).symm ((rs₁.tgtTaxaEquiv φ) (f₁.symm a))
      have ha4 : iso₂ ((rs₂.tgtNetwork hTC₂ hn).leafOf c) = B_tgt.leafOf (f₂ c) := by
        have h := iso₂.map_leafOf c
        rw [relabel_leafOf B_tgt f₂.symm c, Equiv.symm_symm] at h
        exact h
      have hfc : f₂ c = a := by
        have heL_eq : eL (.inr (f₂ c)) = eL (.inr a) := by
          rw [eL_inr_mergeTgtTaxaEquiv B_src B_tgt eL b₂ tc₂ c]
          have hc_val : c.1 = ((mergeTgtTaxaEquiv A_src A_tgt eL b₁ tc₁).symm a).1 := rfl
          rw [hc_val]
          exact mergeTgtTaxaEquiv_symm_val A_src A_tgt eL b₁ tc₁ a
        exact Sum.inr.inj (eL.injective heL_eq)
      dsimp only [RelIso.trans, RelIso.coe_fn_mk, Equiv.trans_apply]
      change iso₂.toDigraphIso (iso_hrs.toDigraphIso (iso_mid.toDigraphIso
        (iso₁.symm.toDigraphIso (A_tgt.leafOf a)))) = B_tgt.leafOf a
      rw [ha0, ha1, ha2, ha3]
      change iso₂ ((rs₂.tgtNetwork hTC₂ hn).leafOf c) = B_tgt.leafOf a
      rw [ha4, hfc] }

theorem rootSplitBundleMap_injective (L : Type*) [Fintype L] [DecidableEq L] {k : ℕ} :
    Function.Injective (rootSplitBundleMap L (k := k)) := by
  rintro ⟨S₁, i₁, j₁, A_src₁, A_tgt₁, b₁, tc₁⟩ ⟨S₂, i₂, j₂, A_src₂, A_tgt₂, b₂, tc₂⟩ heq
  dsimp only [rootSplitBundleMap] at heq
  have hS : S₁ = S₂ := by
    let M_src₁ := Quotient.out A_src₁; let M_tgt₁ := Quotient.out A_tgt₁
    let M_src₂ := Quotient.out A_src₂; let M_tgt₂ := Quotient.out A_tgt₂
    let eL₁ : {a : L // a ∈ S₁} ⊕ {a : L // a ∉ S₁} ≃ L := Equiv.sumCompl (· ∈ S₁)
    let eL₂ : {a : L // a ∈ S₂} ⊕ {a : L // a ∉ S₂} ≃ L := Equiv.sumCompl (· ∈ S₂)
    have hTC₁₀ := mergeInsertNet_isTreeChild M_src₁.1 M_tgt₁.1 eL₁ b₁ tc₁ M_src₁.2.1 M_tgt₁.2.1
    have hTC₂₀ := mergeInsertNet_isTreeChild M_src₂.1 M_tgt₂.1 eL₂ b₂ tc₂ M_src₂.2.1 M_tgt₂.2.1
    have hk₁₀ : (mergeInsertNet M_src₁.1 M_tgt₁.1 eL₁ b₁ tc₁).reticCount = k := by
      rw [mergeInsertNet_reticCount M_src₁.1 M_tgt₁.1 eL₁ b₁ tc₁, M_src₁.2.2, M_tgt₁.2.2]
      have hi := i₁.isLt; have hj := j₁.isLt; omega
    have hk₂₀ : (mergeInsertNet M_src₂.1 M_tgt₂.1 eL₂ b₂ tc₂).reticCount = k := by
      rw [mergeInsertNet_reticCount M_src₂.1 M_tgt₂.1 eL₂ b₂ tc₂, M_src₂.2.2, M_tgt₂.2.2]
      have hi := i₂.isLt; have hj := j₂.isLt; omega
    obtain ⟨φ, htgt, hsrc⟩ := (toRootSplitTC_eq_iff hTC₁₀ hk₁₀
      (mergeRootSplit M_src₁.1 M_tgt₁.1 eL₁ b₁ tc₁) hTC₂₀ hk₂₀
      (mergeRootSplit M_src₂.1 M_tgt₂.1 eL₂ b₂ tc₂)).mp heq
    let N₁ := mergeInsertNet M_src₁.1 M_tgt₁.1 eL₁ b₁ tc₁
    let rs₁ := mergeRootSplit M_src₁.1 M_tgt₁.1 eL₁ b₁ tc₁
    let rs₂ := mergeRootSplit M_src₂.1 M_tgt₂.1 eL₂ b₂ tc₂
    have hrs : rs₁.map φ = rs₂ :=
      RootSplit.ext ((RootSplit.map_target rs₁ φ).trans htgt)
        ((RootSplit.map_source rs₁ φ).trans hsrc)
    ext a
    have h1 := mem_mergeRootSplit_srcSet_leafOf_iff M_src₁.1 M_tgt₁.1 eL₁ b₁ tc₁ a
    have h2 := mem_mergeRootSplit_srcSet_leafOf_iff M_src₂.1 M_tgt₂.1 eL₂ b₂ tc₂ a
    have h1' : (∃ a₁ : {x : L // x ∈ S₁}, eL₁ (.inl a₁) = a) ↔ a ∈ S₁ :=
      ⟨fun ⟨a₁, ha₁⟩ ↦ by simpa [eL₁] using ha₁ ▸ a₁.2,
       fun ha ↦ ⟨⟨a, ha⟩, rfl⟩⟩
    have h2' : (∃ a₂ : {x : L // x ∈ S₂}, eL₂ (.inl a₂) = a) ↔ a ∈ S₂ :=
      ⟨fun ⟨a₂, ha₂⟩ ↦ by simpa [eL₂] using ha₂ ▸ a₂.2,
       fun ha ↦ ⟨⟨a, ha⟩, rfl⟩⟩
    rw [← h1', ← h1, ← h2', ← h2]
    change N₁.leafOf a ∈ rs₁.srcSet ↔
      (mergeInsertNet M_src₂.1 M_tgt₂.1 eL₂ b₂ tc₂).leafOf a ∈ rs₂.srcSet
    rw [← hrs, ← φ.map_leafOf a, φ.coe_toDigraphIso]
    exact (rs₁.mem_map_srcSet_iff φ (N₁.leafOf a)).symm
  subst hS
  have hi : i₁ = i₂ := by
    let M_src₁ := Quotient.out A_src₁; let M_tgt₁ := Quotient.out A_tgt₁
    let M_src₂ := Quotient.out A_src₂; let M_tgt₂ := Quotient.out A_tgt₂
    let eL : {a : L // a ∈ S₁} ⊕ {a : L // a ∉ S₁} ≃ L := Equiv.sumCompl (· ∈ S₁)
    have hTC₁ := mergeInsertNet_isTreeChild M_src₁.1 M_tgt₁.1 eL b₁ tc₁ M_src₁.2.1 M_tgt₁.2.1
    have hTC₂ := mergeInsertNet_isTreeChild M_src₂.1 M_tgt₂.1 eL b₂ tc₂ M_src₂.2.1 M_tgt₂.2.1
    have hk₁ : (mergeInsertNet M_src₁.1 M_tgt₁.1 eL b₁ tc₁).reticCount = k := by
      rw [mergeInsertNet_reticCount M_src₁.1 M_tgt₁.1 eL b₁ tc₁, M_src₁.2.2, M_tgt₁.2.2]
      have hi := i₁.isLt; have hj := j₁.isLt; omega
    have hk₂ : (mergeInsertNet M_src₂.1 M_tgt₂.1 eL b₂ tc₂).reticCount = k := by
      rw [mergeInsertNet_reticCount M_src₂.1 M_tgt₂.1 eL b₂ tc₂, M_src₂.2.2, M_tgt₂.2.2]
      have hi := i₂.isLt; have hj := j₂.isLt; omega
    obtain ⟨φ, htgt, hsrc⟩ := (toRootSplitTC_eq_iff hTC₁ hk₁
      (mergeRootSplit M_src₁.1 M_tgt₁.1 eL b₁ tc₁) hTC₂ hk₂
      (mergeRootSplit M_src₂.1 M_tgt₂.1 eL b₂ tc₂)).mp heq
    have ψ_src := buildSrcIso M_src₁.1 M_tgt₁.1 M_src₂.1 M_tgt₂.1
      M_src₁.2.1 M_tgt₁.2.1 M_src₂.2.1 M_tgt₂.2.1 eL b₁ tc₁ b₂ tc₂ φ htgt hsrc
    exact Fin.ext (by rw [← M_src₁.2.2, ← M_src₂.2.2, ψ_src.reticCount_eq])
  subst hi
  have hA_src : A_src₁ = A_src₂ := by
    let M_src₁ := Quotient.out A_src₁; let M_tgt₁ := Quotient.out A_tgt₁
    let M_src₂ := Quotient.out A_src₂; let M_tgt₂ := Quotient.out A_tgt₂
    let eL : {a : L // a ∈ S₁} ⊕ {a : L // a ∉ S₁} ≃ L := Equiv.sumCompl (· ∈ S₁)
    have hTC₁ := mergeInsertNet_isTreeChild M_src₁.1 M_tgt₁.1 eL b₁ tc₁ M_src₁.2.1 M_tgt₁.2.1
    have hTC₂ := mergeInsertNet_isTreeChild M_src₂.1 M_tgt₂.1 eL b₂ tc₂ M_src₂.2.1 M_tgt₂.2.1
    have hk₁ : (mergeInsertNet M_src₁.1 M_tgt₁.1 eL b₁ tc₁).reticCount = k := by
      rw [mergeInsertNet_reticCount M_src₁.1 M_tgt₁.1 eL b₁ tc₁, M_src₁.2.2, M_tgt₁.2.2]
      have hi := i₁.isLt; have hj := j₁.isLt; omega
    have hk₂ : (mergeInsertNet M_src₂.1 M_tgt₂.1 eL b₂ tc₂).reticCount = k := by
      rw [mergeInsertNet_reticCount M_src₂.1 M_tgt₂.1 eL b₂ tc₂, M_src₂.2.2, M_tgt₂.2.2]
      have hi := i₁.isLt; have hj := j₂.isLt; omega
    obtain ⟨φ, htgt, hsrc⟩ := (toRootSplitTC_eq_iff hTC₁ hk₁
      (mergeRootSplit M_src₁.1 M_tgt₁.1 eL b₁ tc₁) hTC₂ hk₂
      (mergeRootSplit M_src₂.1 M_tgt₂.1 eL b₂ tc₂)).mp heq
    have ψ_src := buildSrcIso M_src₁.1 M_tgt₁.1 M_src₂.1 M_tgt₂.1
      M_src₁.2.1 M_tgt₁.2.1 M_src₂.2.1 M_tgt₂.2.1 eL b₁ tc₁ b₂ tc₂ φ htgt hsrc
    have hq : (⟦M_src₁⟧ : TCNetwork {x : L // x ∈ S₁} i₁.1) = ⟦M_src₂⟧ :=
      Quotient.sound ⟨ψ_src⟩
    rwa [Quotient.out_eq, Quotient.out_eq] at hq
  subst hA_src
  have hj : j₁ = j₂ := by
    let M_src := Quotient.out A_src₁
    let M_tgt₁ := Quotient.out A_tgt₁; let M_tgt₂ := Quotient.out A_tgt₂
    let eL : {a : L // a ∈ S₁} ⊕ {a : L // a ∉ S₁} ≃ L := Equiv.sumCompl (· ∈ S₁)
    have hTC₁ := mergeInsertNet_isTreeChild M_src.1 M_tgt₁.1 eL b₁ tc₁ M_src.2.1 M_tgt₁.2.1
    have hTC₂ := mergeInsertNet_isTreeChild M_src.1 M_tgt₂.1 eL b₂ tc₂ M_src.2.1 M_tgt₂.2.1
    have hk₁ : (mergeInsertNet M_src.1 M_tgt₁.1 eL b₁ tc₁).reticCount = k := by
      rw [mergeInsertNet_reticCount M_src.1 M_tgt₁.1 eL b₁ tc₁, M_src.2.2, M_tgt₁.2.2]
      have hi := i₁.isLt; have hj := j₁.isLt; omega
    have hk₂ : (mergeInsertNet M_src.1 M_tgt₂.1 eL b₂ tc₂).reticCount = k := by
      rw [mergeInsertNet_reticCount M_src.1 M_tgt₂.1 eL b₂ tc₂, M_src.2.2, M_tgt₂.2.2]
      have hi := i₁.isLt; have hj := j₂.isLt; omega
    obtain ⟨φ, htgt, hsrc⟩ := (toRootSplitTC_eq_iff hTC₁ hk₁
      (mergeRootSplit M_src.1 M_tgt₁.1 eL b₁ tc₁) hTC₂ hk₂
      (mergeRootSplit M_src.1 M_tgt₂.1 eL b₂ tc₂)).mp heq
    have ψ_tgt := buildTgtIso M_src.1 M_tgt₁.1 M_src.1 M_tgt₂.1
      M_src.2.1 M_tgt₁.2.1 M_src.2.1 M_tgt₂.2.1 eL b₁ tc₁ b₂ tc₂ φ htgt hsrc
    exact Fin.ext (by rw [← M_tgt₁.2.2, ← M_tgt₂.2.2, ψ_tgt.reticCount_eq])
  subst hj
  have hA_tgt : A_tgt₁ = A_tgt₂ := by
    let M_src := Quotient.out A_src₁
    let M_tgt₁ := Quotient.out A_tgt₁; let M_tgt₂ := Quotient.out A_tgt₂
    let eL : {a : L // a ∈ S₁} ⊕ {a : L // a ∉ S₁} ≃ L := Equiv.sumCompl (· ∈ S₁)
    have hTC₁ := mergeInsertNet_isTreeChild M_src.1 M_tgt₁.1 eL b₁ tc₁ M_src.2.1 M_tgt₁.2.1
    have hTC₂ := mergeInsertNet_isTreeChild M_src.1 M_tgt₂.1 eL b₂ tc₂ M_src.2.1 M_tgt₂.2.1
    have hk₁ : (mergeInsertNet M_src.1 M_tgt₁.1 eL b₁ tc₁).reticCount = k := by
      rw [mergeInsertNet_reticCount M_src.1 M_tgt₁.1 eL b₁ tc₁, M_src.2.2, M_tgt₁.2.2]
      have hi := i₁.isLt; have hj := j₁.isLt; omega
    have hk₂ : (mergeInsertNet M_src.1 M_tgt₂.1 eL b₂ tc₂).reticCount = k := by
      rw [mergeInsertNet_reticCount M_src.1 M_tgt₂.1 eL b₂ tc₂, M_src.2.2, M_tgt₂.2.2]
      have hi := i₁.isLt; have hj := j₁.isLt; omega
    obtain ⟨φ, htgt, hsrc⟩ := (toRootSplitTC_eq_iff hTC₁ hk₁
      (mergeRootSplit M_src.1 M_tgt₁.1 eL b₁ tc₁) hTC₂ hk₂
      (mergeRootSplit M_src.1 M_tgt₂.1 eL b₂ tc₂)).mp heq
    have ψ_tgt := buildTgtIso M_src.1 M_tgt₁.1 M_src.1 M_tgt₂.1
      M_src.2.1 M_tgt₁.2.1 M_src.2.1 M_tgt₂.2.1 eL b₁ tc₁ b₂ tc₂ φ htgt hsrc
    have hq : (⟦M_tgt₁⟧ : TCNetwork {x : L // x ∉ S₁} j₁.1) = ⟦M_tgt₂⟧ :=
      Quotient.sound ⟨ψ_tgt⟩
    rwa [Quotient.out_eq, Quotient.out_eq] at hq
  subst hA_tgt
  let M_src := Quotient.out A_src₁
  let M_tgt := Quotient.out A_tgt₁
  let eL : {a : L // a ∈ S₁} ⊕ {a : L // a ∉ S₁} ≃ L := Equiv.sumCompl (· ∈ S₁)
  have hTC₁ := mergeInsertNet_isTreeChild M_src.1 M_tgt.1 eL b₁ tc₁ M_src.2.1 M_tgt.2.1
  have hTC₂ := mergeInsertNet_isTreeChild M_src.1 M_tgt.1 eL b₂ tc₂ M_src.2.1 M_tgt.2.1
  have hk₁ : (mergeInsertNet M_src.1 M_tgt.1 eL b₁ tc₁).reticCount = k := by
    rw [mergeInsertNet_reticCount M_src.1 M_tgt.1 eL b₁ tc₁, M_src.2.2, M_tgt.2.2]
    have hi := i₁.isLt; have hj := j₁.isLt; omega
  have hk₂ : (mergeInsertNet M_src.1 M_tgt.1 eL b₂ tc₂).reticCount = k := by
    rw [mergeInsertNet_reticCount M_src.1 M_tgt.1 eL b₂ tc₂, M_src.2.2, M_tgt.2.2]
    have hi := i₁.isLt; have hj := j₁.isLt; omega
  obtain ⟨φ, htgt, hsrc⟩ := (toRootSplitTC_eq_iff hTC₁ hk₁
    (mergeRootSplit M_src.1 M_tgt.1 eL b₁ tc₁) hTC₂ hk₂
    (mergeRootSplit M_src.1 M_tgt.1 eL b₂ tc₂)).mp heq
  obtain ⟨_, htc, hb⟩ := mergeInsertNet_eq_of_iso M_src.2.1 M_tgt.2.1 φ htgt hsrc
  obtain rfl : tc₁ = tc₂ := eq_of_heq htc
  obtain rfl : b₁ = b₂ := eq_of_heq hb
  rfl

private def relabelTargetIso {V₁ V₂ L₁ L₂ : Type*} [Fintype V₁] [Fintype V₂] [Fintype L₁]
    [Fintype L₂]
    {A : BinaryPhylogeneticNetwork V₁ L₁} {B : BinaryPhylogeneticNetwork V₂ L₂}
    (e : L₁ ≃ L₂) (χ : (A.relabel e).Iso B) : A.Iso (B.relabel e.symm) where
  toDigraphIso := (relabelDigraphIso A e).symm.trans (χ.toDigraphIso.trans
    (relabelDigraphIso B e.symm).symm)
  map_leafOf a := by
    rw [relabel_leafOf, Equiv.symm_symm, ← χ.map_leafOf (e a), relabel_leafOf,
      Equiv.symm_apply_apply]
    rfl

theorem rootSplitBundleMap_surjective (L : Type*) [Fintype L] [DecidableEq L] {k : ℕ}
    (hn : 2 ≤ Fintype.card L) :
    Function.Surjective (rootSplitBundleMap L (k := k)) := by
  intro q
  let m := Quotient.out q
  let N := m.1.1
  have hTC : N.IsTreeChild := m.1.2.1
  have hk : N.reticCount = k := m.1.2.2
  let rs : RootSplit N := m.2
  let S : Finset L := Finset.univ.filter (fun a : L ↦ N.leafOf a ∈ rs.srcSet)
  have hpart : ∀ a : L, N.leafOf a ∈ rs.srcSet ∨ N.leafOf a ∈ rs.tgtSet := fun a ↦ by
    have hrc := isTreeNode_rootChild (N := N) hn
    rcases rs.vertex_partition hn (N.leafOf a) with hrt | hrc_eq | hsrc | htgt
    · exact (N.root_ne_of_isLeaf (N.isLeaf_leafOf a) hrt).elim
    · have hl := isLeaf_iff.mp (N.isLeaf_leafOf a); have := (isTreeNode_iff.mp hrc).2
      rw [hrc_eq] at hl; omega
    exacts [.inl hsrc, .inr htgt]
  let e_src : {a : L // N.leafOf a ∈ rs.srcSet} ≃ {x : L // x ∈ S} :=
    { toFun := fun a ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩
      invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e_tgt : {a : L // N.leafOf a ∈ rs.tgtSet} ≃ {x : L // x ∉ S} :=
    { toFun := fun a ↦ ⟨a.1, fun hmem ↦
        Set.disjoint_left.mp rs.disjoint_srcSet_tgtSet (Finset.mem_filter.mp hmem).2 a.2⟩
      invFun := fun x ↦ ⟨x.1, (hpart x.1).resolve_left
        fun hsrc ↦ x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc⟩)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eL : {x : L // x ∈ S} ⊕ {x : L // x ∉ S} ≃ L := Equiv.sumCompl (· ∈ S)
  have heL_src : ∀ a : {a : L // N.leafOf a ∈ rs.srcSet}, eL (.inl (e_src a)) = a.1 :=
    fun _ ↦ rfl
  have heL_tgt : ∀ a : {a : L // N.leafOf a ∈ rs.tgtSet}, eL (.inr (e_tgt a)) = a.1 :=
    fun _ ↦ rfl
  let i_nat := (rs.srcNetwork hTC hn).reticCount
  let j_nat := (rs.tgtNetwork hTC hn).reticCount
  have hret := rs.reticCount_src_add_tgt_add_cross hTC hn
  have hi_lt : i_nat < k + 1 := by omega
  have hj_lt : j_nat < k + 1 - i_nat := by omega
  have hc_eq : k - i_nat - j_nat = rs.crossCount := by omega
  let i : Fin (k + 1) := ⟨i_nat, hi_lt⟩
  let j : Fin (k + 1 - i.1) := ⟨j_nat, hj_lt⟩
  have hTC_src : ((rs.srcNetwork hTC hn).relabel e_src).IsTreeChild :=
    ((rs.srcNetwork hTC hn).relabel_isTreeChild_iff e_src).mpr (rs.srcNetwork_isTreeChild hTC hn)
  have hk_src : ((rs.srcNetwork hTC hn).relabel e_src).reticCount = i.1 :=
    (rs.srcNetwork hTC hn).relabel_reticCount e_src
  have hTC_tgt : ((rs.tgtNetwork hTC hn).relabel e_tgt).IsTreeChild :=
    ((rs.tgtNetwork hTC hn).relabel_isTreeChild_iff e_tgt).mpr (rs.tgtNetwork_isTreeChild hTC hn)
  have hk_tgt : ((rs.tgtNetwork hTC hn).relabel e_tgt).reticCount = j.1 :=
    (rs.tgtNetwork hTC hn).relabel_reticCount e_tgt
  let A_src : TCNetwork {x : L // x ∈ S} i.1 :=
    toTCNetwork ((rs.srcNetwork hTC hn).relabel e_src) hTC_src hk_src
  let A_tgt : TCNetwork {x : L // x ∉ S} j.1 :=
    toTCNetwork ((rs.tgtNetwork hTC hn).relabel e_tgt) hTC_tgt hk_tgt
  let M_src := Quotient.out A_src
  let M_tgt := Quotient.out A_tgt
  have hM_src_eq : toTCNetwork M_src.1 M_src.2.1 M_src.2.2 = A_src :=
    (toTCNetwork_self M_src).trans (Quotient.out_eq A_src)
  have hM_tgt_eq : toTCNetwork M_tgt.1 M_tgt.2.1 M_tgt.2.2 = A_tgt :=
    (toTCNetwork_self M_tgt).trans (Quotient.out_eq A_tgt)
  obtain ⟨χ_src⟩ := (toTCNetwork_eq_iff M_src.2.1 M_src.2.2 hTC_src hk_src).mp hM_src_eq
  obtain ⟨χ_tgt⟩ := (toTCNetwork_eq_iff M_tgt.2.1 M_tgt.2.2 hTC_tgt hk_tgt).mp hM_tgt_eq
  let ψ_src := relabelTargetIso e_src χ_src.symm
  let ψ_tgt := relabelTargetIso e_tgt χ_tgt.symm
  obtain ⟨b, tc, φ, htgt, hsrc⟩ := exists_mergeInsert_iso_of_rootSplit N hTC hn rs
    M_src.1 M_tgt.1 e_src e_tgt eL heL_src heL_tgt ψ_src ψ_tgt
  let b' : BucketPartition (TreeEdges M_src.1) (k - i.1 - j.1) := hc_eq ▸ b
  let tc' : TargetChoice (FreeTreeNodes M_tgt.1) (k - i.1 - j.1) := hc_eq ▸ tc
  refine ⟨⟨S, i, j, A_src, A_tgt, b', tc'⟩, ?_⟩
  dsimp only [rootSplitBundleMap]
  have hcong : ∀ {c₁ c₂ : ℕ} (hc : c₁ = c₂)
      (b₀ : BucketPartition (TreeEdges M_src.1) c₁)
      (tc₀ : TargetChoice (FreeTreeNodes M_tgt.1) c₁)
      (h1 : (mergeInsertNet M_src.1 M_tgt.1 eL (hc ▸ b₀) (hc ▸ tc₀)).IsTreeChild)
      (h2 : (mergeInsertNet M_src.1 M_tgt.1 eL (hc ▸ b₀) (hc ▸ tc₀)).reticCount = k)
      (h3 : (mergeInsertNet M_src.1 M_tgt.1 eL b₀ tc₀).IsTreeChild)
      (h4 : (mergeInsertNet M_src.1 M_tgt.1 eL b₀ tc₀).reticCount = k),
      toRootSplitTC (mergeInsertNet M_src.1 M_tgt.1 eL (hc ▸ b₀) (hc ▸ tc₀)) h1 h2
        (mergeRootSplit M_src.1 M_tgt.1 eL (hc ▸ b₀) (hc ▸ tc₀)) =
      toRootSplitTC (mergeInsertNet M_src.1 M_tgt.1 eL b₀ tc₀) h3 h4
        (mergeRootSplit M_src.1 M_tgt.1 eL b₀ tc₀) := by
    rintro c₁ c₂ rfl b₀ tc₀ h1 h2 h3 h4; rfl
  have hTC_m := mergeInsertNet_isTreeChild M_src.1 M_tgt.1 eL b tc M_src.2.1 M_tgt.2.1
  have hk_m : (mergeInsertNet M_src.1 M_tgt.1 eL b tc).reticCount = k := by
    rw [mergeInsertNet_reticCount M_src.1 M_tgt.1 eL b tc, M_src.2.2, M_tgt.2.2]
    exact hret.trans hk
  rw [hcong hc_eq.symm b tc _ _ hTC_m hk_m]
  have heq_m : toRootSplitTC N hTC hk rs =
      toRootSplitTC (mergeInsertNet M_src.1 M_tgt.1 eL b tc) hTC_m hk_m
        (mergeRootSplit M_src.1 M_tgt.1 eL b tc) :=
    (toRootSplitTC_eq_iff hTC hk rs hTC_m hk_m
      (mergeRootSplit M_src.1 M_tgt.1 eL b tc)).mpr ⟨φ, htgt, hsrc⟩
  exact heq_m.symm.trans ((toRootSplitTC_self m.1 m.2).trans (Quotient.out_eq q))

/-- Explicit equivalence `RootSplitBundle L k ≃ RootSplitTC L k` for any taxon type `L` with
`2 ≤ Fintype.card L`. -/
@[expose] noncomputable def rootSplitBundleEquiv {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 2 ≤ Fintype.card L) (k : ℕ) : RootSplitBundle L k ≃ RootSplitTC L k :=
  Equiv.ofBijective (rootSplitBundleMap L)
    ⟨rootSplitBundleMap_injective L, rootSplitBundleMap_surjective L hn⟩

/-! ### 3. Proposition `prop:split` (`eq:formB`) -/

/-- Proposition `prop:split` (`eq:formB`): root-split recurrence for counting tree-child networks
`2 a_{n,k} = ∑_{m+p=n, i+j+c=k} K₀ a_{m,i} a_{p,j}`. -/
theorem rootSplit_recurrence {n k : ℕ} (hn : 2 ≤ n) (_hk : k < n) :
    2 * tcCount n k = ∑ m ∈ Icc 1 (n - 1), ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i),
      kernelK0 n m (n - m) i j (k - i - j) * tcCount m i * tcCount (n - m) j := by
  classical
  have hn_fin : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  let inner : Finset (Fin n) → ℕ := fun S ↦
    ∑ i : Fin (k + 1), ∑ j : Fin (k + 1 - i.1),
      ∑ A_src : TCNetwork {x : Fin n // x ∈ S} i.1,
      ∑ A_tgt : TCNetwork {x : Fin n // x ∉ S} j.1,
      ∑ _b : BucketPartition (TreeEdges (Quotient.out A_src).1) (k - i.1 - j.1),
      ∑ tc : TargetChoice (FreeTreeNodes (Quotient.out A_tgt).1) (k - i.1 - j.1),
        targetChoiceWeight tc
  have h1 : 2 * tcCount n k = ∑ S : Finset (Fin n), inner S := by
    have hsw := sum_weighted_rootSplitTC_mul (k := k) hn_fin (fun _ ↦ 1)
    simp only [mul_one, sum_const, card_univ, smul_eq_mul, ← tcCount_def] at hsw
    have hbij : (∑ x : RootSplitBundle (Fin n) k, targetChoiceWeight x.2.2.2.2.2.2) =
        ∑ r : RootSplitTC (Fin n) k,
          (@ite ℕ r.isCaseT (Classical.propDecidable _) 1 2) :=
      Fintype.sum_equiv (rootSplitBundleEquiv hn_fin k) _ _ fun
        ⟨S, i, j, A_src, A_tgt, b, tc⟩ ↦
        (weight_rootSplitBundleMap (Fin n) S i j A_src A_tgt b tc).symm
    rw [← hsw, ← hbij]
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
    rfl
  rw [h1]
  -- Partition `S : Finset (Fin n)` by cardinality `m = S.card`.
  have huniv_S : (Finset.univ : Finset (Finset (Fin n))) =
      (range (n + 1)).biUnion (fun m ↦ powersetCard m Finset.univ) := by
    ext S
    simp only [mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨fun _ ↦ ⟨S.card, Nat.lt_succ_of_le (by simpa using card_le_univ S),
      subset_univ S, rfl⟩, fun _ ↦ mem_univ S⟩
  have hdisj_S : (range (n + 1) : Set ℕ).PairwiseDisjoint
      (fun m ↦ powersetCard m (Finset.univ : Finset (Fin n))) := fun m₁ _ m₂ _ hne ↦
    Finset.disjoint_left.mpr fun S h₁ h₂ ↦
      hne ((mem_powersetCard.mp h₁).2.symm.trans (mem_powersetCard.mp h₂).2)
  rw [huniv_S, sum_biUnion hdisj_S]
  -- Drop `m = 0` and `m = n` since their inner sums vanish (`tcCount 0 _ = 0`).
  rw [sum_range_succ]
  conv_lhs => arg 1; arg 1; rw [show n = (n - 1) + 1 by omega]
  rw [sum_range_succ']
  have hm0 : ∀ S ∈ powersetCard 0 (Finset.univ : Finset (Fin n)), inner S = 0 := fun S hS ↦ by
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
    have hcard0 : Fintype.card {x : Fin n // x ∈ S} = 0 := by
      rw [Fintype.card_coe]; exact (mem_powersetCard.mp hS).2
    have hemp : IsEmpty (TCNetwork {x : Fin n // x ∈ S} i.1) := by
      rw [← Fintype.card_eq_zero_iff, card_tcNetwork_eq, hcard0, tcCount_eq_zero_zero]
    exact Fintype.sum_eq_zero _ fun x ↦ hemp.elim x
  have hmn : ∀ S ∈ powersetCard n (Finset.univ : Finset (Fin n)), inner S = 0 := fun S hS ↦ by
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ sum_eq_zero fun A_src _ ↦ ?_
    have hcard0 : Fintype.card {x : Fin n // x ∉ S} = 0 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
        (mem_powersetCard.mp hS).2, Nat.sub_self]
    have hemp : IsEmpty (TCNetwork {x : Fin n // x ∉ S} j.1) := by
      rw [← Fintype.card_eq_zero_iff, card_tcNetwork_eq, hcard0, tcCount_eq_zero_zero]
    exact Fintype.sum_eq_zero _ fun x ↦ hemp.elim x
  rw [sum_eq_zero hm0, sum_eq_zero hmn, add_zero, add_zero]
  have hIcc : Icc 1 (n - 1) = (range (n - 1)).map ⟨(· + 1), Nat.succ_injective⟩ := by
    ext m; simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  rw [hIcc, sum_map]
  refine sum_congr rfl fun m' hm' ↦ ?_
  set m := m' + 1
  have hm_pos : 1 ≤ m := by omega
  have hm_lt : m < n := by rw [mem_range] at hm'; omega
  have hinner : ∀ S ∈ powersetCard m (Finset.univ : Finset (Fin n)),
      inner S =
      ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i),
        2 ^ (k - i - j) * Nat.choose ((n - m) - j) (k - i - j) *
          (2 * m + i - 1).ascFactorial (k - i - j) * tcCount m i * tcCount (n - m) j := by
    intro S hS
    have hSm : S.card = m := (mem_powersetCard.mp hS).2
    have hcard_src : Fintype.card {x : Fin n // x ∈ S} = m := by rw [Fintype.card_coe, hSm]
    have hcard_tgt : Fintype.card {x : Fin n // x ∉ S} = n - m := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hSm]
    dsimp only [inner]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j : Fin (k + 1 - i),
      ∑ A_src : TCNetwork {x : Fin n // x ∈ S} i,
      ∑ A_tgt : TCNetwork {x : Fin n // x ∉ S} j.1,
      ∑ _b : BucketPartition (TreeEdges (Quotient.out A_src).1) (k - i - j.1),
      ∑ tc : TargetChoice (FreeTreeNodes (Quotient.out A_tgt).1) (k - i - j.1),
        targetChoiceWeight tc)]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_eq_sum_range (fun j ↦
      ∑ A_src : TCNetwork {x : Fin n // x ∈ S} i,
      ∑ A_tgt : TCNetwork {x : Fin n // x ∉ S} j,
      ∑ _b : BucketPartition (TreeEdges (Quotient.out A_src).1) (k - i - j),
      ∑ tc : TargetChoice (FreeTreeNodes (Quotient.out A_tgt).1) (k - i - j),
        targetChoiceWeight tc)]
    refine sum_congr rfl fun j _ ↦ ?_
    rcases le_or_gt (n - m) j with hpj | hpj
    · have hemp : IsEmpty (TCNetwork {x : Fin n // x ∉ S} j) := by
        rw [← Fintype.card_eq_zero_iff, card_tcNetwork_eq, hcard_tgt, tcCount_eq_zero_of_le hpj]
      simp [tcCount_eq_zero_of_le hpj]
    · have hterm : ∀ (A_src : TCNetwork {x : Fin n // x ∈ S} i)
          (A_tgt : TCNetwork {x : Fin n // x ∉ S} j),
          (∑ _b : BucketPartition (TreeEdges (Quotient.out A_src).1) (k - i - j),
           ∑ tc : TargetChoice (FreeTreeNodes (Quotient.out A_tgt).1) (k - i - j),
             targetChoiceWeight tc) =
          2 ^ (k - i - j) * Nat.choose ((n - m) - j) (k - i - j) *
            (2 * m + i - 1).ascFactorial (k - i - j) := by
        intro A_src A_tgt
        set M_src := Quotient.out A_src
        set M_tgt := Quotient.out A_tgt
        set c := k - i - j
        rw [sum_const, card_univ, card_bucketPartition, card_treeEdges_eq, M_src.2.2,
          hcard_src, smul_eq_mul]
        have hft : Fintype.card (FreeTreeNodes M_tgt.1) = (n - m) - j - 1 := by
          rw [card_freeTreeNodes_eq M_tgt.2.1, M_tgt.2.2, hcard_tgt]
        have htc_sum : (∑ tc : TargetChoice (FreeTreeNodes M_tgt.1) c, targetChoiceWeight tc) =
            2 ^ c * Nat.choose ((n - m) - j) c := by
          rw [Fintype.sum_sum_type]
          simp only [targetChoiceWeight_inl, targetChoiceWeight_inr, sum_const, card_univ,
            smul_eq_mul, mul_one, card_targetChoiceT, card_targetChoiceR, hft]
          rw [← targetEdgeCountT_def (n - m) j c, ← targetEdgeCountR_def (n - m) j c,
            mul_comm _ 2]
          exact targetEdgeCountT_add_two_mul_R hpj c
        rw [htc_sum]
        ring
      simp_rw [hterm, sum_const, card_univ, card_tcNetwork_eq, hcard_src, hcard_tgt, smul_eq_mul]
      ring
  rw [sum_congr rfl hinner, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul,
    mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [kernelK0_def]
  ring

end Papers.arxiv_2609_04979
