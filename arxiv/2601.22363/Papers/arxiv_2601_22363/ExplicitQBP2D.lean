module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Yuan Li, "Quantum bootstrap product
   codes", arXiv:2601.22363 (v1), https://arxiv.org/abs/2601.22363. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode.HypergraphProduct
public import Papers.arxiv_2601_22363.HypergraphEquiv

import Mathlib.Tactic.FinCases

/-!
# Explicit Basis-Indexed QBP CSS Codes and `(2, 1, 0)` Bridge to Hypergraph Product

Formalizes the basis-indexed CSS matrix model of `(p, q, w)` QBP codes and the exact matrix
identification of `(2, 1, 0)` QBP with `QuantumCoding.CSSCode.hgpCode` (`arXiv:2601.22363v1`):

1. **Explicit coordinate CSS codes (`qbpExplicitForkComplex`, `qbpExplicitCSSCode`)**:
   explicit `hX` and `hZ` parity-check matrices in `globalBasis`, commutativity, and
   `logicalDim = dim qbpHomology1`.
2. **`(2, 1, 0)` QBP ↔ 2D HGP (`qbp210CSSCode`)**:
   canonical coordinate equivalences `tp1EquivProdSum`, `tp0EquivProd`, `sectorUnivEquivProd`,
   exact matrix identities `(qbp210CSSCode C₀ C₁).hX =`
   `(hgpCode C₀.parityMatrix C₁.parityMatrixᵀ).hZ` and `.hZ = .hX`, and equality of
   `logicalDim`, distances, and check weights.

## Main declarations

* `Papers.arxiv_2601_22363.tpBasisEquiv`, `sectorBasisEquiv`, `qbpExplicitForkComplex`,
  `qbpExplicitBinaryComplex`, `qbpExplicitCSSCode`, `qbpExplicitCSSCode_commutes`,
  `qbpExplicitCSSCode_hX_apply`, `qbpExplicitCSSCode_hZ_apply`,
  `qbpExplicitCSSCode_logicalDim`, `repr_tpBoundaryMap_globalBasis`.
* `Papers.arxiv_2601_22363.pairFam`, `pairCodeFam`, `tp1EquivProdSum`, `tp0EquivProd`,
  `sectorUnivEquivProd`, `qbp210CSSCode`, `qbp210CSSCode_hX_eq_hgpHZ`,
  `qbp210CSSCode_hZ_eq_hgpHX`, `qbp210CSSCode_commutes`, `qbp210CSSCode_dual_logicalDim_and_dists`.

## Source correspondence

* `QBP20260129.tex:180, 233, 246`: `(2, 1, 0)` QBP equivalence with 2D hypergraph product codes.
-/

public section

namespace Papers.arxiv_2601_22363

open Finset Matrix Module PiTensorProduct QuantumCoding
open scoped TensorProduct

/-! ### 1. Explicit Basis-Indexed QBP CSS Codes -/

section ExplicitQBPAnd2D

section ExplicitCoordinateModel

variable {p : ℕ} (Bit Check : Fin p → Type*) [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]

private noncomputable def tpBasisLocal (k : ℕ) :
    Basis (TPBasisIdx Bit Check k) (ZMod 2) (tpChainGroup Bit Check k) :=
  (Basis.span ((globalBasis (Bit := Bit) (Check := Check)).linearIndependent.comp
    Subtype.val Subtype.val_injective)).map (LinearEquiv.ofEq _ _ (tpChainGroup_def _ _ k).symm)

private noncomputable def sectorBasisLocal (I : Finset (Fin p)) :
    Basis (SectorBasisIdx Bit Check I) (ZMod 2) (sectorSubmodule Bit Check I) :=
  (Basis.span ((globalBasis (Bit := Bit) (Check := Check)).linearIndependent.comp
    Subtype.val Subtype.val_injective)).map
      (LinearEquiv.ofEq _ _ (sectorSubmodule_def _ _ I).symm)

/-- Explicit coordinate isomorphism `tpChainGroup Bit Check k ≃ₗ[ZMod 2] (TPBasisIdx → ZMod 2)`. -/
noncomputable def tpBasisEquiv (k : ℕ) :
    tpChainGroup Bit Check k ≃ₗ[ZMod 2] (TPBasisIdx Bit Check k → ZMod 2) :=
  (tpBasisLocal Bit Check k).equivFun

/-- Explicit coordinate isomorphism `sectorSubmodule I ≃ₗ[ZMod 2] (SectorBasisIdx I → ZMod 2)`. -/
noncomputable def sectorBasisEquiv (I : Finset (Fin p)) :
    sectorSubmodule Bit Check I ≃ₗ[ZMod 2] (SectorBasisIdx Bit Check I → ZMod 2) :=
  (sectorBasisLocal Bit Check I).equivFun

@[simp]
theorem tpBasisEquiv_symm_single (k : ℕ) [DecidableEq (TPBasisIdx Bit Check k)]
    (x : TPBasisIdx Bit Check k) :
    ((tpBasisEquiv Bit Check k).symm (Pi.single x 1) : GlobalSpace Bit Check) =
      globalBasis x.1 := by
  rw [tpBasisEquiv, Basis.equivFun_symm_single, tpBasisLocal, Module.Basis.map_apply,
    Module.Basis.span_apply]; rfl

@[simp]
theorem sectorBasisEquiv_symm_single (I : Finset (Fin p))
    [DecidableEq (SectorBasisIdx Bit Check I)] (x : SectorBasisIdx Bit Check I) :
    ((sectorBasisEquiv Bit Check I).symm (Pi.single x 1) : GlobalSpace Bit Check) =
      globalBasis x.1 := by
  rw [sectorBasisEquiv, Basis.equivFun_symm_single, sectorBasisLocal, Module.Basis.map_apply,
    Module.Basis.span_apply]; rfl

theorem tpBasisEquiv_apply (k : ℕ) (v : tpChainGroup Bit Check k) (x : TPBasisIdx Bit Check k) :
    tpBasisEquiv Bit Check k v x = (globalBasis (Bit := Bit) (Check := Check)).repr v.1 x.1 := by
  classical
  let _ := Fintype.ofFinite (TPBasisIdx Bit Check k)
  have hcoe : (v : GlobalSpace Bit Check) =
      ∑ y : TPBasisIdx Bit Check k, ((tpBasisLocal Bit Check k).repr v y) • globalBasis y.1 := by
    conv_lhs => rw [← (tpBasisLocal Bit Check k).sum_repr v]
    change (tpChainGroup Bit Check k).subtype _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_smul]; congr 1
    rw [tpBasisLocal, Module.Basis.map_apply, Module.Basis.span_apply]; rfl
  rw [hcoe, ← Module.Basis.coord_apply, map_sum]
  simp_rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single x (fun y _ hyx ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (fun h' ↦ hyx (Subtype.ext h')), mul_zero])
    (fun h ↦ absurd (Finset.mem_univ x) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
  rfl

variable {Bit Check}

/-- Explicit fork complex of `(p, q, w)` QBP using `tpBasisEquiv` and `sectorBasisEquiv`. -/
noncomputable def qbpExplicitForkComplex {q w : ℕ} {Index : Type*}
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (hwq : w ≤ q)
    (branches : Index → BootstrapBranch p q w) :
    ForkComplex (fun l ↦ SectorBasisIdx Bit Check (branches l).support)
      (TPBasisIdx Bit Check q) (TPBasisIdx Bit Check w) where
  d2 l := (tpBasisEquiv Bit Check q).toLinearMap.comp (((branches l).branchMap C).comp
    (sectorBasisEquiv Bit Check (branches l).support).symm.toLinearMap)
  d1 := (tpBasisEquiv Bit Check w).toLinearMap.comp
    ((qbpBoundary1 C q w hwq).comp (tpBasisEquiv Bit Check q).symm.toLinearMap)
  branch_cond l := LinearMap.ext fun z ↦ by
    have h0 := LinearMap.congr_fun (qbpBoundary1_comp_branchMap C hwq (branches l))
      ((sectorBasisEquiv Bit Check (branches l).support).symm z)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LinearMap.zero_apply] at h0 ⊢
    rw [h0, LinearEquiv.map_zero]

/-- Explicit combined length-3 `BinaryCSSComplex` of `(p, q, w)` QBP. -/
noncomputable def qbpExplicitBinaryComplex {q w : ℕ} {Index : Type*} [Fintype Index]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (hwq : w ≤ q)
    (branches : Index → BootstrapBranch p q w) :
    BinaryCSSComplex (Σ l : Index, SectorBasisIdx Bit Check (branches l).support)
      (TPBasisIdx Bit Check q) (TPBasisIdx Bit Check w) where
  d2 := (qbpExplicitForkComplex C hwq branches).combinedD2
  d1 := (qbpExplicitForkComplex C hwq branches).d1
  chain_cond := LinearMap.ext fun z ↦ by
    simp only [LinearMap.comp_apply, ForkComplex.combinedD2_apply, map_sum, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by
      simpa using LinearMap.congr_fun ((qbpExplicitForkComplex C hwq branches).branch_cond l)
        (fun b ↦ z ⟨l, b⟩)

/-- Explicit `QuantumCoding.CSSCode` of `(p, q, w)` QBP. -/
noncomputable def qbpExplicitCSSCode {q w : ℕ} {Index : Type*} [Fintype Index]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (hwq : w ≤ q)
    (branches : Index → BootstrapBranch p q w) [DecidableEq (TPBasisIdx Bit Check q)]
    [DecidableEq (Σ l : Index, SectorBasisIdx Bit Check (branches l).support)] :
    CSSCode (TPBasisIdx Bit Check q) (TPBasisIdx Bit Check w)
      (Σ l : Index, SectorBasisIdx Bit Check (branches l).support) :=
  (qbpExplicitBinaryComplex C hwq branches).toCSSCode

theorem qbpExplicitCSSCode_commutes {q w : ℕ} {Index : Type*} [Fintype Index]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (hwq : w ≤ q)
    (branches : Index → BootstrapBranch p q w) [Fintype (TPBasisIdx Bit Check q)]
    [DecidableEq (TPBasisIdx Bit Check q)]
    [DecidableEq (Σ l : Index, SectorBasisIdx Bit Check (branches l).support)] :
    (qbpExplicitCSSCode C hwq branches).Commutes :=
  (qbpExplicitBinaryComplex C hwq branches).toCSSCode_commutes

theorem qbpExplicitCSSCode_hX_apply {q w : ℕ} {Index : Type*} [Fintype Index]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (hwq : w ≤ q)
    (branches : Index → BootstrapBranch p q w) [DecidableEq (TPBasisIdx Bit Check q)]
    [DecidableEq (Σ l : Index, SectorBasisIdx Bit Check (branches l).support)]
    (c : TPBasisIdx Bit Check w) (q' : TPBasisIdx Bit Check q) :
    (qbpExplicitCSSCode C hwq branches).hX c q' =
      (globalBasis (Bit := Bit) (Check := Check)).repr
        (polyRep C (qbpBoundary1Poly p q w) (globalBasis q'.1)) c.1 := by
  rw [qbpExplicitCSSCode, BinaryCSSComplex.toCSSCode_def]
  dsimp only [qbpExplicitBinaryComplex, qbpExplicitForkComplex]
  rw [BinaryCSSComplex.linToMatrix_apply]
  change (tpBasisEquiv Bit Check w)
    (qbpBoundary1 C q w hwq ((tpBasisEquiv Bit Check q).symm (Pi.single q' 1))) c = _
  rw [tpBasisEquiv_apply, coe_qbpBoundary1_apply, tpBasisEquiv_symm_single]

theorem qbpExplicitCSSCode_hZ_apply {q w : ℕ} {Index : Type*} [Fintype Index]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (hwq : w ≤ q)
    (branches : Index → BootstrapBranch p q w) [DecidableEq (TPBasisIdx Bit Check q)]
    [DecidableEq (Σ l : Index, SectorBasisIdx Bit Check (branches l).support)]
    (l : Index) (z : SectorBasisIdx Bit Check (branches l).support)
    (q' : TPBasisIdx Bit Check q) :
    (qbpExplicitCSSCode C hwq branches).hZ ⟨l, z⟩ q' =
      (globalBasis (Bit := Bit) (Check := Check)).repr
        (polyRep C (branches l).poly (globalBasis z.1)) q'.1 := by
  classical
  rw [qbpExplicitCSSCode, BinaryCSSComplex.toCSSCode_def]
  dsimp only [qbpExplicitBinaryComplex]
  rw [Matrix.transpose_apply, BinaryCSSComplex.linToMatrix_apply]
  change ((qbpExplicitForkComplex C hwq branches).combinedD2
    (Pi.single (M := fun _ ↦ ZMod 2)
      (⟨l, z⟩ : Σ l : Index, SectorBasisIdx Bit Check (branches l).support) 1)) q' = _
  rw [ForkComplex.combinedD2_apply, Finset.sum_eq_single l
    (fun l' _ hl' ↦ by rw [show (fun b ↦ (Pi.single (M := fun _ ↦ ZMod 2)
      (⟨l, z⟩ : Σ l : Index, SectorBasisIdx Bit Check (branches l).support) 1) ⟨l', b⟩) = 0 from
      funext fun b ↦ by simp [hl'], map_zero]) (fun h ↦ absurd (Finset.mem_univ l) h),
    show (fun b ↦ (Pi.single (M := fun _ ↦ ZMod 2)
      (⟨l, z⟩ : Σ l : Index, SectorBasisIdx Bit Check (branches l).support) 1) ⟨l, b⟩) =
      Pi.single z 1 from funext fun b ↦ by simp [Pi.single_apply]]
  simp only [qbpExplicitForkComplex, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [tpBasisEquiv_apply, BootstrapBranch.coe_branchMap_apply, sectorBasisEquiv_symm_single]

theorem qbpExplicitCSSCode_zSyndrome {q w : ℕ} {Index : Type*} [Fintype Index]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (hwq : w ≤ q)
    (branches : Index → BootstrapBranch p q w) [Fintype (TPBasisIdx Bit Check q)]
    [DecidableEq (TPBasisIdx Bit Check q)]
    [DecidableEq (Σ l : Index, SectorBasisIdx Bit Check (branches l).support)]
    (e : TPBasisIdx Bit Check q → ZMod 2) :
    (qbpExplicitCSSCode C hwq branches).zSyndrome e =
      tpBasisEquiv Bit Check w (qbpBoundary1 C q w hwq ((tpBasisEquiv Bit Check q).symm e)) := by
  rw [CSSCode.zSyndrome_def, qbpExplicitCSSCode, BinaryCSSComplex.toCSSCode_def,
    BinaryCSSComplex.linToMatrix_mulVec]
  rfl

theorem qbpExplicitCSSCode_logicalDim {q w : ℕ} {Index : Type*} [Fintype Index]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (hwq : w ≤ q)
    (branches : Index → BootstrapBranch p q w) [Fintype (TPBasisIdx Bit Check q)]
    [DecidableEq (TPBasisIdx Bit Check q)]
    [DecidableEq (Σ l : Index, SectorBasisIdx Bit Check (branches l).support)] :
    (qbpExplicitCSSCode C hwq branches).logicalDim =
      Module.finrank (ZMod 2) (qbpHomology1 C hwq branches) := by
  classical
  let e := tpBasisEquiv Bit Check q
  have hker : LinearMap.ker (qbpExplicitBinaryComplex C hwq branches).d1 =
      (LinearMap.ker (qbpBoundary1 C q w hwq)).map e.toLinearMap := by
    ext y
    simp only [qbpExplicitBinaryComplex, qbpExplicitForkComplex, LinearMap.mem_ker,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.map_eq_zero_iff,
      Submodule.mem_map]
    exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
      fun ⟨x, hx, he⟩ ↦ by subst he; simpa [e] using hx⟩
  have him : (LinearMap.range (qbpExplicitBinaryComplex C hwq branches).d2).map
      e.symm.toLinearMap = ⨆ l : Index, LinearMap.range ((branches l).branchMap C) := by
    change (LinearMap.range (qbpExplicitForkComplex C hwq branches).combinedD2).map
      e.symm.toLinearMap = _
    rw [ForkComplex.range_combinedD2, Submodule.map_iSup]
    refine iSup_congr fun l ↦ ?_
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_range, qbpExplicitForkComplex,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e]
    exact ⟨fun ⟨_, ⟨z, rfl⟩, he⟩ ↦ ⟨(sectorBasisEquiv Bit Check _).symm z, by simpa [e] using he⟩,
      fun ⟨v, hv⟩ ↦ ⟨e x, ⟨sectorBasisEquiv Bit Check _ v, by subst hv; simp [e]⟩, by simp [e]⟩⟩
  let hker_equiv : LinearMap.ker (qbpExplicitBinaryComplex C hwq branches).d1 ≃ₗ[ZMod 2]
      LinearMap.ker (qbpBoundary1 C q w hwq) :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, by
        obtain ⟨x, hx, rfl⟩ := (hker ▸ hy : y ∈ _)
        change e.symm (e x) ∈ _
        rwa [e.symm_apply_apply]⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨e x, hker ▸ ⟨x, hx, rfl⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.apply_symm_apply _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.symm_apply_apply _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e.symm _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul e.symm _ _) }
  have hhom : (qbpExplicitBinaryComplex C hwq branches).homology1 ≃ₗ[ZMod 2]
      qbpHomology1 C hwq branches := Submodule.Quotient.equiv _ _ hker_equiv (by
    ext ⟨x, hx⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, Subtype.exists]
    refine ⟨fun ⟨a, _, ha_im, ha_eq⟩ ↦ ?_, fun hx_im ↦ ?_⟩
    · have hae : e.symm a = x := congrArg Subtype.val ha_eq
      rw [← hae, ← him]
      exact ⟨a, ha_im, rfl⟩
    · obtain ⟨a, ha_im, rfl⟩ := Submodule.mem_map.mp (him ▸ hx_im)
      refine ⟨a, hker ▸ ⟨e.symm a, LinearMap.mem_ker.mpr ?_, e.apply_symm_apply a⟩,
        ha_im, Subtype.ext rfl⟩
      have hle : (⨆ l : Index, LinearMap.range ((branches l).branchMap C)) ≤
          LinearMap.ker (qbpBoundary1 C q w hwq) :=
        iSup_le fun l _ ⟨v, hv⟩ ↦ hv ▸ LinearMap.mem_ker.mpr
          (LinearMap.congr_fun (qbpBoundary1_comp_branchMap C hwq (branches l)) v)
      exact LinearMap.mem_ker.mp (hle (him ▸ Submodule.mem_map_of_mem ha_im)))
  change (qbpExplicitBinaryComplex C hwq branches).toCSSCode.logicalDim = _
  rw [← (qbpExplicitBinaryComplex C hwq branches).finrank_homology1_eq_logicalDim, hhom.finrank_eq]

/-- Coordinate matrix entry of `tpBoundaryMap C` on `globalBasis x` at `y`. -/
theorem repr_tpBoundaryMap_globalBasis [∀ i, DecidableEq (Bit i)]
    [∀ i, DecidableEq (Check i)] (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (x y : Π i : Fin p, Bit i ⊕ Check i) :
    (globalBasis (Bit := Bit) (Check := Check)).repr (tpBoundaryMap C (globalBasis x)) y =
      ∑ k : Fin p, if ∀ i ≠ k, y i = x i then
        match x k, y k with | .inl b, .inr c => (C k).δ (Pi.single b 1) c | _, _ => 0 else 0 := by
  classical
  rw [tpBoundaryMap_def, tpBoundaryPoly_eq_sum_delta, map_sum, LinearMap.sum_apply,
    ← Module.Basis.coord_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Module.Basis.coord_apply, polyRep_delta, globalBasis_apply, monomialOp_tprod,
    globalBasis_repr_tprod]
  simp_rw [Finset.mem_singleton]
  by_cases hne : ∀ i ≠ k, y i = x i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h, Finset.prod_eq_single k (fun i _ hik ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik, hne i hik, Basis.repr_self,
          Finsupp.single_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h])
      (fun h ↦ absurd (Finset.mem_univ k) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    cases x k <;> cases y k <;> simp [extDiff_apply, localSpaceBasis_repr_apply]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    push Not at hne
    obtain ⟨i, hik, hne_i⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik, Basis.repr_self, Finsupp.single_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne_i])

end ExplicitCoordinateModel

/-! ### 2. `(2, 1, 0)` QBP Equivalence with `QuantumCoding.CSSCode.hgpCode` -/

section TwoDimHGPBridge

universe u

/-- Two-element type family `Fin 2 → Type u` pairing `X` (at `0`) and `Y` (at `1`). -/
@[expose] def pairFam (X Y : Type u) : Fin 2 → Type u
  | ⟨0, _⟩ => X | ⟨1, _⟩ => Y

/-- Two-code family `Π i : Fin 2, ClassicalCode (pairFam Bit₀ Bit₁ i) (pairFam Check₀ Check₁ i)`. -/
@[expose] def pairCodeFam {Bit₀ Bit₁ Check₀ Check₁ : Type u}
    (C₀ : ClassicalCode Bit₀ Check₀) (C₁ : ClassicalCode Bit₁ Check₁) :
    Π i : Fin 2, ClassicalCode (pairFam Bit₀ Bit₁ i) (pairFam Check₀ Check₁ i)
  | ⟨0, _⟩ => C₀ | ⟨1, _⟩ => C₁

private instance instFinitePairFam {X Y : Type u} [Finite X] [Finite Y] :
    ∀ i : Fin 2, Finite (pairFam X Y i) | ⟨0, _⟩ => ‹Finite X› | ⟨1, _⟩ => ‹Finite Y›

private instance instDecidableEqPairFam {X Y : Type u} [DecidableEq X] [DecidableEq Y] :
    ∀ i : Fin 2, DecidableEq (pairFam X Y i)
  | ⟨0, _⟩ => ‹DecidableEq X› | ⟨1, _⟩ => ‹DecidableEq Y›

variable {Bit₀ Bit₁ Check₀ Check₁ : Type u}

private def pairElem (u : Bit₀ ⊕ Check₀) (v : Bit₁ ⊕ Check₁) :
    ∀ i : Fin 2, pairFam Bit₀ Bit₁ i ⊕ pairFam Check₀ Check₁ i
  | ⟨0, _⟩ => u
  | ⟨1, _⟩ => v

@[simp]
private lemma pairElem_zero (u : Bit₀ ⊕ Check₀) (v : Bit₁ ⊕ Check₁) :
    pairElem u v 0 = u := rfl

@[simp]
private lemma pairElem_one (u : Bit₀ ⊕ Check₀) (v : Bit₁ ⊕ Check₁) :
    pairElem u v 1 = v := rfl

private lemma pair_bitSupport_eq
    (x : Π i : Fin 2, pairFam Bit₀ Bit₁ i ⊕ pairFam Check₀ Check₁ i) :
    bitSupport x = (if (x 0).isLeft then {0} else ∅) ∪ (if (x 1).isLeft then {1} else ∅) := by
  ext i
  fin_cases i
  · cases h : x 0 <;> simp [mem_bitSupport_iff, h]; split_ifs <;> simp
  · cases h : x 1 <;> simp [mem_bitSupport_iff, h]; split_ifs <;> simp

private lemma pair_bitSupport_card_eq
    (x : Π i : Fin 2, pairFam Bit₀ Bit₁ i ⊕ pairFam Check₀ Check₁ i) :
    (bitSupport x).card = (if (x 0).isLeft then 1 else 0) + (if (x 1).isLeft then 1 else 0) := by
  rw [pair_bitSupport_eq, Finset.card_union_of_disjoint
    (by cases (x 0).isLeft <;> cases (x 1).isLeft <;> simp)]
  cases (x 0).isLeft <;> cases (x 1).isLeft <;> simp

/-- Canonical identification of `C_1^{TP}` basis elements for `2` codes with
`(Bit₀ × Check₁) ⊕ (Check₀ × Bit₁)`. -/
def tp1EquivProdSum :
    TPBasisIdx (pairFam Bit₀ Bit₁) (pairFam Check₀ Check₁) 1 ≃
      (Bit₀ × Check₁) ⊕ (Check₀ × Bit₁) where
  toFun x := match h0 : x.1 0, h1 : x.1 1 with
    | .inl b₀, .inr c₁ => .inl (b₀, c₁) | .inr c₀, .inl b₁ => .inr (c₀, b₁)
    | .inl _, .inl _ => False.elim (by have := x.2; simp [pair_bitSupport_card_eq, h0, h1] at this)
    | .inr _, .inr _ => False.elim (by have := x.2; simp [pair_bitSupport_card_eq, h0, h1] at this)
  invFun y := ⟨y.elim (fun p ↦ pairElem (.inl p.1) (.inr p.2))
    (fun p ↦ pairElem (.inr p.1) (.inl p.2)), by
    rcases y with ⟨b₀, c₁⟩ | ⟨c₀, b₁⟩ <;>
      rw [pair_bitSupport_card_eq] <;> simp [pairElem_zero, pairElem_one, Sum.isLeft]⟩
  left_inv x := Subtype.ext (funext fun i ↦ by
    have h := x.2
    fin_cases i <;> dsimp only <;> split
    all_goals (first
      | (next h0 _ => exact h0.symm)
      | (next _ h1 => exact h1.symm)
      | (next h0 h1 => exact absurd h (by simp [pair_bitSupport_card_eq, h0, h1]))))
  right_inv := by rintro (⟨b₀, c₁⟩ | ⟨c₀, b₁⟩) <;> rfl

/-- Canonical identification of `C_0^{TP}` basis elements for `2` codes with `Check₀ × Check₁`. -/
def tp0EquivProd :
    TPBasisIdx (pairFam Bit₀ Bit₁) (pairFam Check₀ Check₁) 0 ≃ Check₀ × Check₁ where
  toFun x := match h0 : x.1 0, h1 : x.1 1 with
    | .inr c₀, .inr c₁ => (c₀, c₁)
    | .inl _, .inl _ => False.elim (by have := x.2; simp [pair_bitSupport_card_eq, h0, h1] at this)
    | .inl _, .inr _ => False.elim (by have := x.2; simp [pair_bitSupport_card_eq, h0, h1] at this)
    | .inr _, .inl _ => False.elim (by have := x.2; simp [pair_bitSupport_card_eq, h0, h1] at this)
  invFun p := ⟨pairElem (.inr p.1) (.inr p.2), by
    rw [pair_bitSupport_card_eq]; simp [pairElem_zero, pairElem_one, Sum.isLeft]⟩
  left_inv x := Subtype.ext (funext fun i ↦ by
    have h := x.2
    fin_cases i <;> dsimp only <;> split
    all_goals (first
      | (next h0 _ => exact h0.symm)
      | (next _ h1 => exact h1.symm)
      | (next h0 h1 => exact absurd h (by simp [pair_bitSupport_card_eq, h0, h1]))))
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Canonical identification of `C_2^{TP}` (`univ`-sector) basis elements with `Bit₀ × Bit₁`. -/
def sectorUnivEquivProd :
    SectorBasisIdx (pairFam Bit₀ Bit₁) (pairFam Check₀ Check₁) Finset.univ ≃ Bit₀ × Bit₁ where
  toFun x := match h0 : x.1 0, h1 : x.1 1 with
    | .inl b₀, .inl b₁ => (b₀, b₁)
    | .inr _, .inr _ => False.elim (by
      have := congrArg Finset.card x.2; simp [pair_bitSupport_card_eq, h0, h1] at this)
    | .inl _, .inr _ => False.elim (by
      have := congrArg Finset.card x.2; simp [pair_bitSupport_card_eq, h0, h1] at this)
    | .inr _, .inl _ => False.elim (by
      have := congrArg Finset.card x.2; simp [pair_bitSupport_card_eq, h0, h1] at this)
  invFun p := ⟨pairElem (.inl p.1) (.inl p.2), by
    rw [pair_bitSupport_eq]
    ext i
    fin_cases i <;> simp [pairElem_zero, pairElem_one, Sum.isLeft]⟩
  left_inv x := Subtype.ext (funext fun i ↦ by
    have h := congrArg Finset.card x.2
    fin_cases i <;> dsimp only <;> split
    all_goals (first
      | (next h0 _ => exact h0.symm)
      | (next _ h1 => exact h1.symm)
      | (next h0 h1 => exact absurd h (by simp [pair_bitSupport_card_eq, h0, h1]))))
  right_inv := fun ⟨_, _⟩ ↦ rfl

private lemma one_le_one : 1 ≤ 1 := le_rfl

private def zCheck210EquivProd :
    (Σ I : {I : Finset (Fin 2) // I.card = 2},
      SectorBasisIdx (pairFam Bit₀ Bit₁) (pairFam Check₀ Check₁)
        (hgpBranch one_le_one I.2).support) ≃ Bit₀ × Bit₁ where
  toFun z := sectorUnivEquivProd ⟨z.2.1, z.2.2.trans ((hgpBranch_support one_le_one z.1.2).trans
    (Finset.eq_univ_of_card z.1.1 (by simpa using z.1.2)))⟩
  invFun p := ⟨⟨Finset.univ, Finset.card_univ.trans (Fintype.card_fin 2)⟩,
    ⟨(sectorUnivEquivProd.symm p).1,
      (sectorUnivEquivProd.symm p).2.trans (hgpBranch_support one_le_one _).symm⟩⟩
  left_inv := fun ⟨⟨I, hI⟩, ⟨s, hs⟩⟩ ↦ by
    have hIu : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hI)
    subst hIu
    refine Sigma.ext rfl (heq_of_eq ?_)
    dsimp only
    apply Subtype.ext
    have hl : (sectorUnivEquivProd.symm
        (sectorUnivEquivProd ⟨s, hs.trans (hgpBranch_support one_le_one hI)⟩)).1 = s :=
      congrArg Subtype.val
        (sectorUnivEquivProd.left_inv ⟨s, hs.trans (hgpBranch_support one_le_one hI)⟩)
    exact hl
  right_inv _ := by simp

/-- The `(2, 1, 0)` QBP CSS code of `C₀, C₁` reindexed onto canonical HGP types. -/
noncomputable def qbp210CSSCode [Finite Bit₀] [Finite Bit₁] [Finite Check₀] [Finite Check₁]
    (C₀ : ClassicalCode Bit₀ Check₀) (C₁ : ClassicalCode Bit₁ Check₁) :
    CSSCode ((Bit₀ × Check₁) ⊕ (Check₀ × Bit₁)) (Check₀ × Check₁) (Bit₀ × Bit₁) :=
  let _ : DecidableEq (TPBasisIdx (pairFam Bit₀ Bit₁) (pairFam Check₀ Check₁) 1) :=
    Classical.typeDecidableEq _
  let _ : DecidableEq (Σ I : {I : Finset (Fin 2) // I.card = 2},
      SectorBasisIdx (pairFam Bit₀ Bit₁) (pairFam Check₀ Check₁)
        (hgpBranch one_le_one I.2).support) := Classical.typeDecidableEq _
  let E := qbpExplicitCSSCode (pairCodeFam C₀ C₁) (by decide : 0 ≤ 1)
    (fun I : {I : Finset (Fin 2) // I.card = 2} ↦ hgpBranch one_le_one I.2)
  { hX := Matrix.reindex tp0EquivProd tp1EquivProdSum E.hX
    hZ := Matrix.reindex zCheck210EquivProd tp1EquivProdSum E.hZ }

private lemma repr_tpBoundaryMap_pair [Finite Bit₀] [Finite Bit₁] [Finite Check₀] [Finite Check₁]
    [DecidableEq Bit₀] [DecidableEq Bit₁] [DecidableEq Check₀] [DecidableEq Check₁]
    (C₀ : ClassicalCode Bit₀ Check₀) (C₁ : ClassicalCode Bit₁ Check₁)
    (x y : Π i : Fin 2, pairFam Bit₀ Bit₁ i ⊕ pairFam Check₀ Check₁ i) :
    (globalBasis (Bit := pairFam Bit₀ Bit₁) (Check := pairFam Check₀ Check₁)).repr
        (tpBoundaryMap (pairCodeFam C₀ C₁) (globalBasis x)) y =
      (if y 1 = x 1 then match x 0, y 0 with
        | .inl b, .inr c => C₀.δ (Pi.single b 1) c | _, _ => 0 else 0) +
      (if y 0 = x 0 then match x 1, y 1 with
        | .inl b, .inr c => C₁.δ (Pi.single b 1) c | _, _ => 0 else 0) := by
  rw [repr_tpBoundaryMap_globalBasis, Fin.sum_univ_two]
  simp only [Fin.forall_fin_two, Fin.isValue, ne_eq, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff,
    OfNat.ofNat_ne_one, not_false_eq_true, not_true_eq_false, forall_const, IsEmpty.forall_iff,
    true_and, pairCodeFam]
  by_cases h1 : y 1 = x 1 <;> by_cases h0 : y 0 = x 0 <;>
    simp only [h1, h0, ↓reduceIte, zero_add, add_zero] <;>
    cases hx0 : x 0 <;> cases hy0 : y 0 <;> cases hx1 : x 1 <;> cases hy1 : y 1 <;> simp
  all_goals congr 1

private lemma tp0_0 {Bit₀ Bit₁ Check₀ Check₁ : Type u} (p : Check₀ × Check₁) :
    (tp0EquivProd (Bit₀ := Bit₀) (Bit₁ := Bit₁).symm p).1 0 = .inr p.1 := rfl
private lemma tp0_1 {Bit₀ Bit₁ Check₀ Check₁ : Type u} (p : Check₀ × Check₁) :
    (tp0EquivProd (Bit₀ := Bit₀) (Bit₁ := Bit₁).symm p).1 1 = .inr p.2 := rfl
private lemma tp1_inl_0 {Bit₀ Bit₁ Check₀ Check₁ : Type u} (p : Bit₀ × Check₁) :
    (tp1EquivProdSum (Bit₀ := Bit₀) (Bit₁ := Bit₁) (Check₀ := Check₀) (Check₁ := Check₁).symm
      (.inl p)).1 0 = .inl p.1 := rfl
private lemma tp1_inl_1 {Bit₀ Bit₁ Check₀ Check₁ : Type u} (p : Bit₀ × Check₁) :
    (tp1EquivProdSum (Bit₀ := Bit₀) (Bit₁ := Bit₁) (Check₀ := Check₀) (Check₁ := Check₁).symm
      (.inl p)).1 1 = .inr p.2 := rfl
private lemma tp1_inr_0 {Bit₀ Bit₁ Check₀ Check₁ : Type u} (p : Check₀ × Bit₁) :
    (tp1EquivProdSum (Bit₀ := Bit₀) (Bit₁ := Bit₁) (Check₀ := Check₀) (Check₁ := Check₁).symm
      (.inr p)).1 0 = .inr p.1 := rfl
private lemma tp1_inr_1 {Bit₀ Bit₁ Check₀ Check₁ : Type u} (p : Check₀ × Bit₁) :
    (tp1EquivProdSum (Bit₀ := Bit₀) (Bit₁ := Bit₁) (Check₀ := Check₀) (Check₁ := Check₁).symm
      (.inr p)).1 1 = .inl p.2 := rfl
private lemma sec_0 {Bit₀ Bit₁ Check₀ Check₁ : Type u} (p : Bit₀ × Bit₁) :
    (sectorUnivEquivProd (Bit₀ := Bit₀) (Bit₁ := Bit₁)
      (Check₀ := Check₀) (Check₁ := Check₁).symm p).1 0 = .inl p.1 := rfl
private lemma sec_1 {Bit₀ Bit₁ Check₀ Check₁ : Type u} (p : Bit₀ × Bit₁) :
    (sectorUnivEquivProd (Bit₀ := Bit₀) (Bit₁ := Bit₁)
      (Check₀ := Check₀) (Check₁ := Check₁).symm p).1 1 = .inl p.2 := rfl

/-- Exact matrix identity:
`(qbp210CSSCode C₀ C₁).hX = (hgpCode C₀.parityMatrix C₁.parityMatrixᵀ).hZ`. -/
theorem qbp210CSSCode_hX_eq_hgpHZ [Finite Bit₀] [Finite Bit₁] [Finite Check₀] [Finite Check₁]
    [DecidableEq Bit₀] [DecidableEq Bit₁] [DecidableEq Check₀] [DecidableEq Check₁]
    (C₀ : ClassicalCode Bit₀ Check₀) (C₁ : ClassicalCode Bit₁ Check₁) :
    (qbp210CSSCode C₀ C₁).hX = (CSSCode.hgpCode C₀.parityMatrix C₁.parityMatrixᵀ).hZ := by
  ext ⟨c₀, c₁⟩ (⟨b₀, c₁'⟩ | ⟨c₀', b₁⟩)
  all_goals
    rw [qbp210CSSCode]
    dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [qbpExplicitCSSCode_hX_apply, show qbpBoundary1Poly 2 1 0 = tpBoundaryPoly 2 by
      rw [qbpBoundary1Poly_def, tpBoundaryPoly_def], ← tpBoundaryMap_def, repr_tpBoundaryMap_pair]
  · by_cases hc : c₁ = c₁'
    · simp [tp0_0, tp0_1, tp1_inl_0, tp1_inl_1, hc]
    · have hne : (Sum.inr c₁ : pairFam Bit₀ Bit₁ 1 ⊕ pairFam Check₀ Check₁ 1) ≠ .inr c₁' :=
        fun h ↦ hc (Sum.inr.inj h)
      simp [tp0_0, tp0_1, tp1_inl_0, tp1_inl_1, hc, hne]
  · by_cases hc : c₀ = c₀'
    · simp [tp0_0, tp0_1, tp1_inr_0, tp1_inr_1, hc]
    · have hne : (Sum.inr c₀ : pairFam Bit₀ Bit₁ 0 ⊕ pairFam Check₀ Check₁ 0) ≠ .inr c₀' :=
        fun h ↦ hc (Sum.inr.inj h)
      simp [tp0_0, tp0_1, tp1_inr_0, tp1_inr_1, hc, hne]

/-- Exact matrix identity:
`(qbp210CSSCode C₀ C₁).hZ = (hgpCode C₀.parityMatrix C₁.parityMatrixᵀ).hX`. -/
theorem qbp210CSSCode_hZ_eq_hgpHX [Finite Bit₀] [Finite Bit₁] [Finite Check₀] [Finite Check₁]
    [DecidableEq Bit₀] [DecidableEq Bit₁] [DecidableEq Check₀] [DecidableEq Check₁]
    (C₀ : ClassicalCode Bit₀ Check₀) (C₁ : ClassicalCode Bit₁ Check₁) :
    (qbp210CSSCode C₀ C₁).hZ = (CSSCode.hgpCode C₀.parityMatrix C₁.parityMatrixᵀ).hX := by
  have hZ_eq (b₀ b₁ q') : (qbp210CSSCode C₀ C₁).hZ (b₀, b₁) q' =
      (globalBasis (Bit := pairFam Bit₀ Bit₁) (Check := pairFam Check₀ Check₁)).repr
        (tpBoundaryMap (pairCodeFam C₀ C₁) (globalBasis (sectorUnivEquivProd.symm (b₀, b₁)).1))
        (tp1EquivProdSum.symm q').1 := by
    rw [qbp210CSSCode]
    dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, zCheck210EquivProd]
    rw [qbpExplicitCSSCode_hZ_apply, hgpBranch_poly]
    change (globalBasis (Bit := pairFam Bit₀ Bit₁) (Check := pairFam Check₀ Check₁)).repr
        (polyRep (pairCodeFam C₀ C₁) (elemSym Finset.univ 1)
          (globalBasis (sectorUnivEquivProd.symm (b₀, b₁)).1))
        (tp1EquivProdSum.symm q').1 = _
    rw [← tpBoundaryPoly_def, ← tpBoundaryMap_def]
  ext ⟨b₀, b₁⟩ (⟨b₀', c₁⟩ | ⟨c₀, b₁'⟩)
  · rw [hZ_eq, repr_tpBoundaryMap_pair]
    by_cases hb : b₀ = b₀'
    · simp [sec_0, sec_1, tp1_inl_0, tp1_inl_1, hb]
    · have hne : (Sum.inl b₀' : pairFam Bit₀ Bit₁ 0 ⊕ pairFam Check₀ Check₁ 0) ≠ .inl b₀ :=
        fun h ↦ hb (Sum.inl.inj h).symm
      simp [sec_0, sec_1, tp1_inl_0, tp1_inl_1, hb, hne]
  · rw [hZ_eq, repr_tpBoundaryMap_pair]
    by_cases hb : b₁ = b₁'
    · simp [sec_0, sec_1, tp1_inr_0, tp1_inr_1, hb]
    · have hne : (Sum.inl b₁' : pairFam Bit₀ Bit₁ 1 ⊕ pairFam Check₀ Check₁ 1) ≠ .inl b₁ :=
        fun h ↦ hb (Sum.inl.inj h).symm
      simp [sec_0, sec_1, tp1_inr_0, tp1_inr_1, hb, hne]

theorem qbp210CSSCode_commutes [Fintype Bit₀] [Fintype Bit₁] [Fintype Check₀] [Fintype Check₁]
    (C₀ : ClassicalCode Bit₀ Check₀) (C₁ : ClassicalCode Bit₁ Check₁) :
    (qbp210CSSCode C₀ C₁).Commutes := by
  classical
  rw [CSSCode.commutes_iff_hZ_mul_hX_transpose, qbp210CSSCode_hX_eq_hgpHZ,
    qbp210CSSCode_hZ_eq_hgpHX]
  exact CSSCode.hgpCode_commutes C₀.parityMatrix C₁.parityMatrixᵀ

theorem qbp210CSSCode_dual_hX_eq_hgpHZ [Finite Bit₀] [Finite Bit₁] [Finite Check₀] [Fintype Check₁]
    [DecidableEq Bit₀] [DecidableEq Bit₁] [DecidableEq Check₀] [DecidableEq Check₁]
    (C₀ : ClassicalCode Bit₀ Check₀) (C₁ : ClassicalCode Bit₁ Check₁) :
    (qbp210CSSCode C₀ C₁.dual).hX = (CSSCode.hgpCode C₀.parityMatrix C₁.parityMatrix).hZ := by
  rw [qbp210CSSCode_hX_eq_hgpHZ, ClassicalCode.parityMatrix_dual, Matrix.transpose_transpose]

theorem qbp210CSSCode_dual_hZ_eq_hgpHX [Finite Bit₀] [Finite Bit₁] [Finite Check₀] [Fintype Check₁]
    [DecidableEq Bit₀] [DecidableEq Bit₁] [DecidableEq Check₀] [DecidableEq Check₁]
    (C₀ : ClassicalCode Bit₀ Check₀) (C₁ : ClassicalCode Bit₁ Check₁) :
    (qbp210CSSCode C₀ C₁.dual).hZ = (CSSCode.hgpCode C₀.parityMatrix C₁.parityMatrix).hX := by
  rw [qbp210CSSCode_hZ_eq_hgpHX, ClassicalCode.parityMatrix_dual, Matrix.transpose_transpose]

section TwoDimParams

variable [Fintype Bit₀] [Fintype Bit₁] [Fintype Check₀] [Fintype Check₁]
  [DecidableEq Bit₀] [DecidableEq Bit₁] [DecidableEq Check₀] [DecidableEq Check₁]

theorem qbp210CSSCode_logicalDim_eq_hgpCode
    (C₀ : ClassicalCode Bit₀ Check₀) (C₁ : ClassicalCode Bit₁ Check₁) :
    (qbp210CSSCode C₀ C₁).logicalDim =
      (CSSCode.hgpCode C₀.parityMatrix C₁.parityMatrixᵀ).logicalDim := by
  rw [CSSCode.logicalDim_def, CSSCode.logicalDim_def, qbp210CSSCode_hX_eq_hgpHZ,
    qbp210CSSCode_hZ_eq_hgpHX, Nat.sub_right_comm]

theorem qbp210CSSCode_dists_eq_hgpCode
    (C₀ : ClassicalCode Bit₀ Check₀) (C₁ : ClassicalCode Bit₁ Check₁) :
    (qbp210CSSCode C₀ C₁).xDistENat =
      (CSSCode.hgpCode C₀.parityMatrix C₁.parityMatrixᵀ).zDistENat ∧
    (qbp210CSSCode C₀ C₁).zDistENat =
      (CSSCode.hgpCode C₀.parityMatrix C₁.parityMatrixᵀ).xDistENat := by
  simp only [CSSCode.xDistENat_def, CSSCode.zDistENat_def, CSSCode.xNormalizerCode_def,
    CSSCode.xStabilizerCode_def, CSSCode.zNormalizerCode_def, CSSCode.zStabilizerCode_def,
    qbp210CSSCode_hX_eq_hgpHZ, qbp210CSSCode_hZ_eq_hgpHX, and_self]

theorem qbp210CSSCode_checkWeights_eq_hgpCode
    (C₀ : ClassicalCode Bit₀ Check₀) (C₁ : ClassicalCode Bit₁ Check₁) :
    (∀ c : Check₀ × Check₁, (qbp210CSSCode C₀ C₁).xCheckWeight c =
      (CSSCode.hgpCode C₀.parityMatrix C₁.parityMatrixᵀ).zCheckWeight c) ∧
    (∀ b : Bit₀ × Bit₁, (qbp210CSSCode C₀ C₁).zCheckWeight b =
      (CSSCode.hgpCode C₀.parityMatrix C₁.parityMatrixᵀ).xCheckWeight b) := by
  refine ⟨fun c ↦ ?_, fun b ↦ ?_⟩ <;>
    simp only [CSSCode.xCheckWeight_def, CSSCode.zCheckWeight_def, CSSCode.xSupport_def,
      CSSCode.zSupport_def, qbp210CSSCode_hX_eq_hgpHZ, qbp210CSSCode_hZ_eq_hgpHX]

theorem qbp210CSSCode_dual_logicalDim_and_dists
    (C₀ : ClassicalCode Bit₀ Check₀) (C₁ : ClassicalCode Bit₁ Check₁) :
    (qbp210CSSCode C₀ C₁.dual).logicalDim =
      (CSSCode.hgpCode C₀.parityMatrix C₁.parityMatrix).logicalDim ∧
    (qbp210CSSCode C₀ C₁.dual).xDistENat =
      (CSSCode.hgpCode C₀.parityMatrix C₁.parityMatrix).zDistENat ∧
    (qbp210CSSCode C₀ C₁.dual).zDistENat =
      (CSSCode.hgpCode C₀.parityMatrix C₁.parityMatrix).xDistENat :=
  ⟨by rw [qbp210CSSCode_logicalDim_eq_hgpCode, ClassicalCode.parityMatrix_dual,
      Matrix.transpose_transpose],
    by simpa [ClassicalCode.parityMatrix_dual] using qbp210CSSCode_dists_eq_hgpCode C₀ C₁.dual⟩

end TwoDimParams

end TwoDimHGPBridge

end ExplicitQBPAnd2D

end Papers.arxiv_2601_22363
