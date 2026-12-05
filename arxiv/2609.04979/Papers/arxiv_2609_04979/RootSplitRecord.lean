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

public import Papers.arxiv_2609_04979.RootSplit
public import Papers.arxiv_2609_04979.EdgeInsertionChoices

/-!
# Root-Split Isomorphism Classes `RootSplitTC` and Suppressed-Chain Decomposition

This module defines the quotient space `RootSplitTC L k` of tree-child networks equipped with a
root split (`Section 3`, `PB_Proof.tex`) and develops the constructive suppressed-chain list API
needed to invert `(1, 1)`-suppression along source tree edges:

1. **Root-split quotient `RootSplitTC L k`**: `RootSplitRep`, `rootSplitSetoid`, `RootSplitTC`,
   `toRootSplitTC`, `rootSplitProj`, Case **T** and Case **R** predicates
   (`RootSplitTC.isCaseT`, `RootSplitTC.isCaseR`), fiber identification `fiberEquivRootSplit`, and
   the weighted projection identity `sum_weighted_rootSplitTC_mul`.
2. **Suppressed chains as ordered lists**: `suppChainList`, `mem_suppChainList_iff`,
   `suppChainList_nodup`, `inChain_suppChainList_iff`, and `supp_chain_entry_unique` for finite
   acyclic digraphs whose suppressed vertices have `(in, out) = (1, 1)`.

## Source correspondence

- `PB_Proof.tex`, Section 3 and Section 5.
-/

public section

namespace Papers.arxiv_2609_04979

open Digraph Finset Function Relation

/-! ### 1. Root-Split Isomorphism Classes `RootSplitTC` -/

section IsoTransportHelpers
variable {V₁ V₂ V₃ L : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃] [Fintype L]

private def rsIsoRefl (N : BinaryPhylogeneticNetwork V₁ L) : N.Iso N :=
  ⟨RelIso.refl N.digraph.Adj, fun _ ↦ rfl⟩

private lemma rsIsoRefl_apply (N : BinaryPhylogeneticNetwork V₁ L) (v : V₁) :
    rsIsoRefl N v = v := by
  rw [← (rsIsoRefl N).coe_toDigraphIso]; rfl

private def rsIsoSymm {N₁ : BinaryPhylogeneticNetwork V₁ L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    (φ : N₁.Iso N₂) : N₂.Iso N₁ :=
  ⟨φ.toDigraphIso.symm, fun a ↦ φ.toDigraphIso.symm_apply_eq.mpr (φ.map_leafOf a).symm⟩

private lemma rsIsoSymm_apply_apply {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (φ : N₁.Iso N₂) (v : V₁) : rsIsoSymm φ (φ v) = v := by
  rw [← (rsIsoSymm φ).coe_toDigraphIso, ← φ.coe_toDigraphIso]
  exact φ.toDigraphIso.symm_apply_apply v

private lemma rsIsoApply_symm_apply {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (φ : N₁.Iso N₂) (v : V₂) : φ (rsIsoSymm φ v) = v := by
  rw [← φ.coe_toDigraphIso, ← (rsIsoSymm φ).coe_toDigraphIso]
  exact φ.toDigraphIso.apply_symm_apply v

private lemma rsIsoSymm_apply_eq {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (φ : N₁.Iso N₂) {v : V₂} {u : V₁} :
    rsIsoSymm φ v = u ↔ v = φ u := by
  rw [← (rsIsoSymm φ).coe_toDigraphIso, ← φ.coe_toDigraphIso]
  exact φ.toDigraphIso.symm_apply_eq

private def rsIsoTrans {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} {N₃ : BinaryPhylogeneticNetwork V₃ L}
    (φ : N₁.Iso N₂) (ψ : N₂.Iso N₃) : N₁.Iso N₃ :=
  ⟨φ.toDigraphIso.trans ψ.toDigraphIso, fun a ↦ by
    change ψ.toDigraphIso (φ.toDigraphIso (N₁.leafOf a)) = N₃.leafOf a
    rw [φ.map_leafOf, ψ.map_leafOf]⟩

private lemma rsIsoTrans_apply {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} {N₃ : BinaryPhylogeneticNetwork V₃ L}
    (φ : N₁.Iso N₂) (ψ : N₂.Iso N₃) (v : V₁) : rsIsoTrans φ ψ v = ψ (φ v) := by
  rw [← (rsIsoTrans φ ψ).coe_toDigraphIso, ← φ.coe_toDigraphIso, ← ψ.coe_toDigraphIso]; rfl

end IsoTransportHelpers

section RootSplitQuotient

/-- Representatives of tree-child networks with `k` reticulations on taxon type `L` equipped with a
chosen root split. -/
abbrev RootSplitRep (L : Type*) [Fintype L] (k : ℕ) : Type _ :=
  Σ N : TreeChildNetworkRep L k, RootSplit N.1

/-- Leaf-preserving and root-split-preserving isomorphism equivalence on `RootSplitRep L k`. -/
def rootSplitSetoid (L : Type*) [Fintype L] (k : ℕ) : Setoid (RootSplitRep L k) where
  r x y := ∃ φ : x.1.1.Iso y.1.1, φ x.2.target = y.2.target ∧ φ x.2.source = y.2.source
  iseqv :=
    { refl := fun x ↦ ⟨rsIsoRefl x.1.1, rsIsoRefl_apply _ _, rsIsoRefl_apply _ _⟩
      symm := fun ⟨φ, h1, h2⟩ ↦ ⟨rsIsoSymm φ,
        (rsIsoSymm_apply_eq φ).mpr h1.symm, (rsIsoSymm_apply_eq φ).mpr h2.symm⟩
      trans := fun ⟨φ, h1, h2⟩ ⟨ψ, k1, k2⟩ ↦ ⟨rsIsoTrans φ ψ,
        by rw [rsIsoTrans_apply, h1, k1], by rw [rsIsoTrans_apply, h2, k2]⟩ }

/-- Isomorphism classes of tree-child networks with `k` reticulations on `L` equipped with a
distinguished root split (called *records* in `PB_Proof.tex`). -/
abbrev RootSplitTC (L : Type*) [Fintype L] (k : ℕ) : Type _ :=
  Quotient (rootSplitSetoid L k)

noncomputable instance instFintypeRootSplitTC (L : Type*) [Fintype L] (k : ℕ) :
    Fintype (RootSplitTC L k) := by
  classical exact @Fintype.ofFinite _ (Quotient.finite (rootSplitSetoid L k))

theorem rootSplitTC_eq_iff {L : Type*} [Fintype L] {k : ℕ} (x y : RootSplitRep L k) :
    (⟦x⟧ : RootSplitTC L k) = ⟦y⟧ ↔
      ∃ φ : x.1.1.Iso y.1.1, φ x.2.target = y.2.target ∧ φ x.2.source = y.2.source := by
  rw [Quotient.eq]; rfl

private noncomputable def stdRepIso {V L : Type*} [Fintype V] [Fintype L] {k : ℕ}
    (N : BinaryPhylogeneticNetwork V L) (hk : N.reticCount = k) :
    N.Iso (BinaryPhylogeneticNetwork.Iso.transport N
      (Fintype.equivFinOfCardEq (hk ▸ N.card_vertices_eq))) :=
  BinaryPhylogeneticNetwork.Iso.transportIso N _

/-- Push any `(N, rs)` on an arbitrary finite vertex type `V` into `RootSplitTC L k`. -/
noncomputable def toRootSplitTC {V L : Type*} [Fintype V] [Fintype L] {k : ℕ}
    (N : BinaryPhylogeneticNetwork V L) (hTC : N.IsTreeChild) (hk : N.reticCount = k)
    (rs : RootSplit N) : RootSplitTC L k :=
  let φ := stdRepIso N hk
  ⟦⟨⟨BinaryPhylogeneticNetwork.Iso.transport N _, φ.isTreeChild_iff.mp hTC,
    φ.reticCount_eq.symm.trans hk⟩, rs.map φ⟩⟧

theorem toRootSplitTC_eq_iff {V₁ V₂ L : Type*} [Fintype V₁] [Fintype V₂] [Fintype L] {k : ℕ}
    {N₁ : BinaryPhylogeneticNetwork V₁ L} (hTC₁ : N₁.IsTreeChild) (hk₁ : N₁.reticCount = k)
    (rs₁ : RootSplit N₁) {N₂ : BinaryPhylogeneticNetwork V₂ L} (hTC₂ : N₂.IsTreeChild)
    (hk₂ : N₂.reticCount = k) (rs₂ : RootSplit N₂) :
    toRootSplitTC N₁ hTC₁ hk₁ rs₁ = toRootSplitTC N₂ hTC₂ hk₂ rs₂ ↔
      ∃ ψ : N₁.Iso N₂, ψ rs₁.target = rs₂.target ∧ ψ rs₁.source = rs₂.source := by
  rw [toRootSplitTC, toRootSplitTC, rootSplitTC_eq_iff]; dsimp only
  let φ₁ := stdRepIso N₁ hk₁; let φ₂ := stdRepIso N₂ hk₂
  constructor
  · rintro ⟨χ, h1, h2⟩
    refine ⟨rsIsoTrans (rsIsoTrans φ₁ χ) (rsIsoSymm φ₂), ?_, ?_⟩
    · rw [rsIsoTrans_apply, rsIsoTrans_apply]
      rw [RootSplit.map_target] at h1
      rw [h1, RootSplit.map_target, rsIsoSymm_apply_apply]
    · rw [rsIsoTrans_apply, rsIsoTrans_apply]
      rw [RootSplit.map_source] at h2
      rw [h2, RootSplit.map_source, rsIsoSymm_apply_apply]
  · rintro ⟨ψ, h1, h2⟩
    refine ⟨rsIsoTrans (rsIsoSymm φ₁) (rsIsoTrans ψ φ₂), ?_, ?_⟩
    · rw [rsIsoTrans_apply, rsIsoTrans_apply, RootSplit.map_target, RootSplit.map_target,
        rsIsoSymm_apply_apply, h1]
    · rw [rsIsoTrans_apply, rsIsoTrans_apply, RootSplit.map_source, RootSplit.map_source,
        rsIsoSymm_apply_apply, h2]

theorem toRootSplitTC_self {L : Type*} [Fintype L] {k : ℕ}
    (N : TreeChildNetworkRep L k) (rs : RootSplit N.1) :
    toRootSplitTC N.1 N.2.1 N.2.2 rs = ⟦⟨N, rs⟩⟧ := by
  rw [toRootSplitTC, rootSplitTC_eq_iff]; dsimp only
  let φ := stdRepIso N.1 N.2.2
  exact ⟨rsIsoSymm φ, by rw [RootSplit.map_target, rsIsoSymm_apply_apply],
    by rw [RootSplit.map_source, rsIsoSymm_apply_apply]⟩

/-- Forgetful projection from `RootSplitTC L k` to `TCNetwork L k`. -/
def rootSplitProj {L : Type*} [Fintype L] {k : ℕ} (r : RootSplitTC L k) : TCNetwork L k :=
  Quotient.liftOn r (fun m ↦ ⟦m.1⟧) (fun _ _ h ↦ Quotient.sound ⟨h.choose⟩)

@[simp] theorem rootSplitProj_mk {L : Type*} [Fintype L] {k : ℕ} (m : RootSplitRep L k) :
    rootSplitProj ⟦m⟧ = ⟦m.1⟧ := by
  rw [rootSplitProj, Quotient.liftOn_mk]

theorem rootSplitProj_toRootSplitTC {V L : Type*} [Fintype V] [Fintype L] {k : ℕ}
    (N : BinaryPhylogeneticNetwork V L) (hTC : N.IsTreeChild) (hk : N.reticCount = k)
    (rs : RootSplit N) :
    rootSplitProj (toRootSplitTC N hTC hk rs) = toTCNetwork N hTC hk := by
  let φ := stdRepIso N hk
  let M : TreeChildNetworkRep L k := ⟨BinaryPhylogeneticNetwork.Iso.transport N _,
    φ.isTreeChild_iff.mp hTC, φ.reticCount_eq.symm.trans hk⟩
  change rootSplitProj ⟦⟨M, rs.map φ⟩⟧ = toTCNetwork N hTC hk
  rw [rootSplitProj_mk, ← toTCNetwork_self M, toTCNetwork_eq_iff]
  exact ⟨rsIsoSymm φ⟩

/-- Case **T** predicate lifted to `RootSplitTC L k`. -/
def RootSplitTC.isCaseT {L : Type*} [Fintype L] {k : ℕ} (r : RootSplitTC L k) : Prop :=
  Quotient.liftOn r (fun m ↦ m.2.isCaseT) (fun x y ⟨φ, h1, h2⟩ ↦ propext (by
    have hm : x.2.map φ = y.2 :=
      RootSplit.ext ((RootSplit.map_target _ _).trans h1) ((RootSplit.map_source _ _).trans h2)
    exact (hm ▸ (RootSplit.map_isCaseT_iff x.2 φ)).symm))

/-- Case **R** predicate lifted to `RootSplitTC L k`. -/
def RootSplitTC.isCaseR {L : Type*} [Fintype L] {k : ℕ} (r : RootSplitTC L k) : Prop :=
  Quotient.liftOn r (fun m ↦ m.2.isCaseR) (fun x y ⟨φ, h1, h2⟩ ↦ propext (by
    have hm : x.2.map φ = y.2 :=
      RootSplit.ext ((RootSplit.map_target _ _).trans h1) ((RootSplit.map_source _ _).trans h2)
    exact (hm ▸ (RootSplit.map_isCaseR_iff x.2 φ)).symm))

@[simp] theorem RootSplitTC.isCaseT_mk {L : Type*} [Fintype L] {k : ℕ} (m : RootSplitRep L k) :
    RootSplitTC.isCaseT (⟦m⟧ : RootSplitTC L k) ↔ m.2.isCaseT := by
  rw [RootSplitTC.isCaseT, Quotient.liftOn_mk]

@[simp] theorem RootSplitTC.isCaseR_mk {L : Type*} [Fintype L] {k : ℕ} (m : RootSplitRep L k) :
    RootSplitTC.isCaseR (⟦m⟧ : RootSplitTC L k) ↔ m.2.isCaseR := by
  rw [RootSplitTC.isCaseR, Quotient.liftOn_mk]

theorem RootSplitTC.isCaseT_toRootSplitTC {V L : Type*} [Fintype V] [Fintype L] {k : ℕ}
    (N : BinaryPhylogeneticNetwork V L) (hTC : N.IsTreeChild) (hk : N.reticCount = k)
    (rs : RootSplit N) : RootSplitTC.isCaseT (toRootSplitTC N hTC hk rs) ↔ rs.isCaseT := by
  rw [toRootSplitTC, RootSplitTC.isCaseT_mk, RootSplit.map_isCaseT_iff]

theorem RootSplitTC.isCaseR_toRootSplitTC {V L : Type*} [Fintype V] [Fintype L] {k : ℕ}
    (N : BinaryPhylogeneticNetwork V L) (hTC : N.IsTreeChild) (hk : N.reticCount = k)
    (rs : RootSplit N) : RootSplitTC.isCaseR (toRootSplitTC N hTC hk rs) ↔ rs.isCaseR := by
  rw [toRootSplitTC, RootSplitTC.isCaseR_mk, RootSplit.map_isCaseR_iff]

theorem RootSplitTC.isCaseT_iff_not_isCaseR {L : Type*} [Fintype L] {k : ℕ}
    (r : RootSplitTC L k) : r.isCaseT ↔ ¬ r.isCaseR :=
  Quotient.inductionOn r fun m ↦ by
    rw [RootSplitTC.isCaseT_mk, RootSplitTC.isCaseR_mk]; exact m.2.isCaseT_iff_not_isCaseR

private noncomputable def fiberIsoRoot {L : Type*} [Fintype L] {k : ℕ}
    (M : TreeChildNetworkRep L k) (x : {r : RootSplitTC L k // rootSplitProj r = ⟦M⟧}) :
    (Quotient.out x.1).1.1.Iso M.1 :=
  have hm : rootSplitProj ⟦Quotient.out x.1⟧ = ⟦M⟧ := by rw [Quotient.out_eq]; exact x.2
  Classical.choice (Quotient.exact hm : Nonempty ((Quotient.out x.1).1.1.Iso M.1))

/-- Equivalence between the `rootSplitProj`-fiber over `⟦M⟧` and `RootSplit M.1`. -/
noncomputable def fiberEquivRootSplit {L : Type*} [Fintype L] {k : ℕ}
    (M : TreeChildNetworkRep L k) :
    {r : RootSplitTC L k // rootSplitProj r = ⟦M⟧} ≃ RootSplit M.1 where
  toFun x := (Quotient.out x.1).2.map (fiberIsoRoot M x)
  invFun rs := ⟨⟦⟨M, rs⟩⟧, rootSplitProj_mk ⟨M, rs⟩⟩
  left_inv x := Subtype.ext (by
    refine ((rootSplitTC_eq_iff _ _).mpr ?_).trans (Quotient.out_eq x.1)
    exact ⟨rsIsoSymm (fiberIsoRoot M x),
      by dsimp only; rw [RootSplit.map_target, rsIsoSymm_apply_apply],
      by dsimp only; rw [RootSplit.map_source, rsIsoSymm_apply_apply]⟩)
  right_inv rs := by
    dsimp only; let m := Quotient.out (⟦⟨M, rs⟩⟧ : RootSplitTC L k)
    obtain ⟨ψ, h1, h2⟩ := (rootSplitTC_eq_iff m ⟨M, rs⟩).mp (Quotient.out_eq _)
    have hs := (BinaryPhylogeneticNetwork.Iso.subsingleton m.1.2.1).allEq
      (fiberIsoRoot M ⟨⟦⟨M, rs⟩⟧, rootSplitProj_mk ⟨M, rs⟩⟩) ψ
    exact RootSplit.ext
      ((RootSplit.map_target _ _).trans
        ((congrArg (fun χ : m.1.1.Iso M.1 ↦ χ m.2.target) hs).trans h1))
      ((RootSplit.map_source _ _).trans
        ((congrArg (fun χ : m.1.1.Iso M.1 ↦ χ m.2.source) hs).trans h2))

/-- Weighted sum identity over `RootSplitTC L k`: counting Case **T** with weight `1` and Case
**R** with weight `2` counts every isomorphism class in `TCNetwork L k` exactly twice. -/
theorem sum_weighted_rootSplitTC_mul {L : Type*} [Fintype L] {k : ℕ}
    (hn : 2 ≤ Fintype.card L) (f : TCNetwork L k → ℕ) :
    (∑ r : RootSplitTC L k,
        (@ite ℕ r.isCaseT (Classical.propDecidable _) 1 2) * f (rootSplitProj r)) =
      2 * ∑ q : TCNetwork L k, f q := by
  classical
  rw [Fintype.sum_equiv (Equiv.sigmaFiberEquiv rootSplitProj).symm
    (fun r ↦ (@ite ℕ r.isCaseT (Classical.propDecidable _) 1 2) * f (rootSplitProj r))
    (fun p ↦ (@ite ℕ p.2.1.isCaseT (Classical.propDecidable _) 1 2) * f (rootSplitProj p.2.1))
    (fun _ ↦ rfl), Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  induction q using Quotient.inductionOn with
  | h M =>
    have hconst : ∀ r : {r : RootSplitTC L k // rootSplitProj r = ⟦M⟧},
        (@ite ℕ r.1.isCaseT (Classical.propDecidable _) 1 2) * f (rootSplitProj r.1) =
          (@ite ℕ r.1.isCaseT (Classical.propDecidable _) 1 2) * f ⟦M⟧ :=
      fun r ↦ by rw [r.2]
    simp_rw [hconst, ← Finset.sum_mul]
    rw [← Fintype.sum_equiv (fiberEquivRootSplit M).symm
      (fun rs : RootSplit M.1 ↦ @ite ℕ rs.isCaseT (Classical.propDecidable _) 1 2)
      (fun r ↦ @ite ℕ r.1.isCaseT (Classical.propDecidable _) 1 2)
      (fun rs ↦ by
        simp only [fiberEquivRootSplit, Equiv.coe_fn_symm_mk]
        exact if_congr (RootSplitTC.isCaseT_mk ⟨M, rs⟩).symm rfl rfl)]
    congr 1
    obtain ⟨rs₀⟩ := RootSplit.exists_rootSplit M.2.1 hn
    by_cases hT : rs₀.isCaseT
    · have huniv : (Finset.univ : Finset (RootSplit M.1)) = {rs₀, rs₀.swap hT} :=
        Finset.ext fun rs' ↦ by simpa using RootSplit.eq_or_eq_swap_of_isCaseT hn hT rs'
      rw [huniv, Finset.sum_pair (rs₀.swap_ne hT).symm]
      simp only [hT, rs₀.swap_isCaseT hT, ↓reduceIte]
    · have hR : rs₀.isCaseR := rs₀.isCaseT_or_isCaseR.resolve_left hT
      have huniv : (Finset.univ : Finset (RootSplit M.1)) = {rs₀} :=
        Finset.ext fun rs' ↦ by simpa using RootSplit.eq_of_isCaseR hn hR rs'
      rw [huniv, Finset.sum_singleton]; simp only [hT, ↓reduceIte]

end RootSplitQuotient

/-! ### 2. Constructive Suppressed-Chain Lists -/

section SuppChainList
variable {V : Type*} {D : Digraph V}

private theorem suppChainWF [Finite V] (hacyc : D.IsAcyclic) :
    WellFounded (fun b a : V ↦ D.Adj a b) := by
  have hwf : WellFounded (fun b a : V ↦ TransGen D.Adj a b) := by
    have : IsTrans V (fun b a : V ↦ TransGen D.Adj a b) :=
      ⟨fun _ _ _ h₁ h₂ ↦ TransGen.trans h₂ h₁⟩
    have : Std.Irrefl (fun b a : V ↦ TransGen D.Adj a b) := ⟨fun x hx ↦ hacyc x hx⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  exact Subrelation.wf (fun h ↦ TransGen.single h) hwf

section SuppChainListBody
variable [Fintype V]

/-- Next vertex along a suppressed `(1, 1)`-chain starting from `u`. -/
noncomputable def suppStepNext (supp : V → Prop)
    (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1) (u : V) : V := by
  classical
  exact if hu : supp u then Classical.choose
    (Digraph.outDegree_pos_iff.mp ((hdeg u hu).2 ▸ Nat.zero_lt_one)) else u

theorem suppStepNext_adj (supp : V → Prop)
    (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1) {u : V} (hu : supp u) :
    D.Adj u (suppStepNext supp hdeg u) := by
  classical
  dsimp only [suppStepNext]; simp only [hu, ↓reduceDIte]
  exact Classical.choose_spec (Digraph.outDegree_pos_iff.mp ((hdeg u hu).2 ▸ Nat.zero_lt_one))

theorem eq_suppStepNext (supp : V → Prop)
    (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1) {u w : V} (hu : supp u)
    (huw : D.Adj u w) : w = suppStepNext supp hdeg u := by
  classical
  have hout := (hdeg u hu).2; rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_one] at hout
  obtain ⟨z, hz⟩ := hout
  have h1 : w ∈ Finset.univ.filter (D.Adj u ·) := by simpa using huw
  have h2 : suppStepNext supp hdeg u ∈ Finset.univ.filter (D.Adj u ·) := by
    simpa using suppStepNext_adj supp hdeg hu
  rw [hz, Finset.mem_singleton] at h1 h2; exact h1.trans h2.symm

/-- The ordered list of suppressed vertices along the unique `suppressStep`-chain starting at `u`.
-/
noncomputable def suppChainList (hacyc : D.IsAcyclic) (supp : V → Prop)
    (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1) (u : V) : List V :=
  (suppChainWF hacyc).fix (fun x rec ↦ by
    classical
    exact if hx : supp x then x :: rec (suppStepNext supp hdeg x) (suppStepNext_adj supp hdeg hx)
    else []) u

theorem suppChainList_of_not_supp (hacyc : D.IsAcyclic) (supp : V → Prop)
    (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1) {u : V} (hu : ¬ supp u) :
    suppChainList hacyc supp hdeg u = [] := by
  classical
  dsimp only [suppChainList]; rw [WellFounded.fix_eq]; simp only [hu, ↓reduceDIte]

theorem suppChainList_of_supp (hacyc : D.IsAcyclic) (supp : V → Prop)
    (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1) {u : V} (hu : supp u) :
    suppChainList hacyc supp hdeg u =
      u :: suppChainList hacyc supp hdeg (suppStepNext supp hdeg u) := by
  classical
  dsimp only [suppChainList]; rw [WellFounded.fix_eq]; simp only [hu, ↓reduceDIte]

theorem mem_suppChainList_iff (hacyc : D.IsAcyclic) (supp : V → Prop)
    (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1) {u x : V} :
    x ∈ suppChainList hacyc supp hdeg u ↔ supp x ∧ suppressChain D supp u x := by
  constructor
  · intro hx
    induction u using (suppChainWF hacyc).induction with
    | h u ih =>
      by_cases hu : supp u
      · rw [suppChainList_of_supp hacyc supp hdeg hu, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ⟨hu, suppressChain_refl D supp x⟩
        · obtain ⟨hxs, hch⟩ := ih _ (suppStepNext_adj supp hdeg hu) hx'
          exact ⟨hxs, hch.head hu (suppStepNext_adj supp hdeg hu)⟩
      · rw [suppChainList_of_not_supp hacyc supp hdeg hu] at hx; cases hx
  · rintro ⟨hx, hch⟩; rw [suppressChain_iff] at hch
    induction hch using ReflTransGen.head_induction_on with
    | refl => rw [suppChainList_of_supp hacyc supp hdeg hx]; exact List.mem_cons_self
    | @head a y hay _ ih =>
      rcases suppressStep_iff.mp hay with ⟨ha, hadj⟩
      rw [suppChainList_of_supp hacyc supp hdeg ha, ← eq_suppStepNext supp hdeg ha hadj]
      exact List.mem_cons_of_mem a ih

theorem suppChainList_nodup (hacyc : D.IsAcyclic) (supp : V → Prop)
    (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1) (u : V) :
    (suppChainList hacyc supp hdeg u).Nodup := by
  induction u using (suppChainWF hacyc).induction with
  | h u ih =>
    by_cases hu : supp u
    · rw [suppChainList_of_supp hacyc supp hdeg hu, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, ih _ (suppStepNext_adj supp hdeg hu)⟩
      obtain ⟨_, hch⟩ := (mem_suppChainList_iff hacyc supp hdeg).mp hmem
      exact hacyc u (TransGen.head' (suppStepNext_adj supp hdeg hu)
        (reflTransGen_of_suppressChain hch))
    · rw [suppChainList_of_not_supp hacyc supp hdeg hu]; exact List.nodup_nil

theorem inChain_suppChainList_iff (hacyc : D.IsAcyclic) (supp : V → Prop)
    (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1) (a_val u x y : V) :
    InChain a_val (suppressExit D supp hacyc hdeg u).1
        (suppChainList hacyc supp hdeg u) x y ↔
      (x = a_val ∧ y = u) ∨ (supp x ∧ suppressChain D supp u x ∧ D.Adj x y) := by
  induction u using (suppChainWF hacyc).induction generalizing a_val with
  | h u ih =>
    by_cases hu : supp u
    · have hex : suppressExit D supp hacyc hdeg u =
          suppressExit D supp hacyc hdeg (suppStepNext supp hdeg u) :=
        suppressExit_eq_of_adj hu (suppStepNext_adj supp hdeg hu)
      rw [suppChainList_of_supp hacyc supp hdeg hu, hex, InChain_cons,
        ih _ (suppStepNext_adj supp hdeg hu) u]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro (⟨rfl, rfl⟩ | ⟨hx, hch, hadj⟩)
        · exact ⟨hu, suppressChain_refl D supp x, suppStepNext_adj supp hdeg hu⟩
        · exact ⟨hx, hch.head hu (suppStepNext_adj supp hdeg hu), hadj⟩
      · rintro ⟨hx, hch, hadj⟩; rw [suppressChain_iff] at hch
        rcases ReflTransGen.cases_head hch with rfl | ⟨z, huz, hzx⟩
        · exact .inl ⟨rfl, eq_suppStepNext supp hdeg hu hadj⟩
        · rcases suppressStep_iff.mp huz with ⟨_, huz'⟩
          rw [eq_suppStepNext supp hdeg hu huz'] at hzx
          exact .inr ⟨hx, suppressChain_iff.mpr hzx, hadj⟩
    · rw [suppChainList_of_not_supp hacyc supp hdeg hu, suppressExit_eq_self hu, InChain_nil]
      exact ⟨.inl, fun h ↦ h.elim id fun ⟨hx, hch, _⟩ ↦
        ((suppressChain_of_not_supp hu hch ▸ hx : supp u) |> hu).elim⟩

theorem supp_chain_entry_unique (hacyc : D.IsAcyclic) (supp : V → Prop)
    (hdeg : ∀ z, supp z → D.inDegree z = 1 ∧ D.outDegree z = 1) {z a₁ u₁ a₂ u₂ : V}
    (hz : supp z) (ha₁ : ¬ supp a₁) (h₁ : D.Adj a₁ u₁) (hc₁ : suppressChain D supp u₁ z)
    (ha₂ : ¬ supp a₂) (h₂ : D.Adj a₂ u₂) (hc₂ : suppressChain D supp u₂ z) :
    a₁ = a₂ ∧ u₁ = u₂ := by
  classical
  have hin : ∀ (x y w : V), supp w → D.Adj x w → D.Adj y w → x = y := fun x y w hw hxw hyw ↦ by
    have hind := (hdeg w hw).1; rw [Digraph.inDegree_eq_card_filter, Finset.card_eq_one] at hind
    obtain ⟨p, hp⟩ := hind
    have hfx : x ∈ Finset.univ.filter (fun u ↦ D.Adj u w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩
    have hfy : y ∈ Finset.univ.filter (fun u ↦ D.Adj u w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyw⟩
    rw [hp, Finset.mem_singleton] at hfx hfy; exact hfx.trans hfy.symm
  have hwf : WellFounded (TransGen D.Adj) := by
    have : IsTrans V (TransGen D.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
    have : Std.Irrefl (TransGen D.Adj) := ⟨hacyc⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  induction z using hwf.induction generalizing u₁ u₂ with
  | h z ih =>
    rw [suppressChain_iff] at hc₁ hc₂
    rcases ReflTransGen.cases_tail hc₁ with heq₁ | ⟨y₁, hy₁, hy₁z⟩
    · subst heq₁
      rcases ReflTransGen.cases_tail hc₂ with heq₂ | ⟨y₂, _, hy₂z⟩
      · subst heq₂; exact ⟨hin a₁ a₂ z hz h₁ h₂, rfl⟩
      · rcases suppressStep_iff.mp hy₂z with ⟨hy₂s, hy₂z'⟩
        exact (ha₁ ((hin a₁ y₂ z hz h₁ hy₂z') ▸ hy₂s)).elim
    · rcases suppressStep_iff.mp hy₁z with ⟨hy₁s, hy₁z'⟩
      rcases ReflTransGen.cases_tail hc₂ with heq₂ | ⟨y₂, hy₂, hy₂z⟩
      · subst heq₂; exact (ha₂ ((hin a₂ y₁ z hz h₂ hy₁z') ▸ hy₁s)).elim
      · rcases suppressStep_iff.mp hy₂z with ⟨_, hy₂z'⟩
        obtain rfl : y₁ = y₂ := hin y₁ y₂ z hz hy₁z' hy₂z'
        exact ih y₁ (TransGen.single hy₁z') hy₁s h₁ (suppressChain_iff.mpr hy₁)
          h₂ (suppressChain_iff.mpr hy₂)

end SuppChainListBody
end SuppChainList

end Papers.arxiv_2609_04979
