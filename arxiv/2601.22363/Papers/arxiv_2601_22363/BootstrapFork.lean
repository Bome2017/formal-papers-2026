module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Yuan Li, "Quantum bootstrap product
   codes", arXiv:2601.22363 (v1), https://arxiv.org/abs/2601.22363. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import Papers.arxiv_2601_22363.PolyAlgebra

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Quantum Bootstrap Product Formalism and Fork Chain Complexes

Formalizes the quantum bootstrap product (QBP) formalism and fork chain complexes from
*Quantum bootstrap product codes* (`arXiv:2601.22363v1`):

1. **Tensor-product boundary operator (`tpBoundaryPoly`, `tpBoundaryMap`)**:
   degree-1 elementary symmetric polynomial `∑ i, δ^i` and its global representation
   `∂^{TP} : GlobalSpace → GlobalSpace`, satisfying `∂^{TP} ∘ ∂^{TP} = 0` and lowering degree
   `k + 1` to `k`.
2. **QBP parameters `(p, q, w)`, boundary map `∂_1^{(p,q,w)}`, and bootstrap equation**:
   qubit space `qbpQubitSpace = tpChainGroup q`, `X`-check space `qbpXCheckSpace = tpChainGroup w`,
   boundary polynomial `qbpBoundary1Poly p q w = elemSym univ (q - w)`, linear boundary map
   `qbpBoundary1`, bootstrap solution predicate `IsBootstrapSolution`, and solution branches
   `BootstrapBranch p q w`, proving `qbpBoundary1 ∘ₗ branchMap = 0` for every branch.
3. **Fork chain complexes (`ForkComplex`, `qbpForkComplex`) and `QuantumCoding.CSSCode` bridge**:
   multi-branch complex `(C_2^l → C_1)^{⊕_l} → C_0` where every branch forms a valid length-3
   `BinaryCSSComplex`, combined `BinaryCSSComplex` and commuting `QuantumCoding.CSSCode`,
   homology identification `H₁ = ker ∂₁ / ∑_l im ∂₂^l`, and invariance under redundant branches
   (same-support linear combinations and larger-support monomial extensions).
4. **Non-vacuity and redundancy witnesses**:
   explicit `(3, 2, 0)` bootstrap branches `δ⁰ + δ¹`, `δ⁰ + δ²`, `δ¹ + δ²` with `δ¹ + δ²`
   proved redundant (`QBP20260129.tex:229`).

## Main declarations

* `Papers.arxiv_2601_22363.tpBoundaryPoly`, `tpBoundaryMap`, `tpBoundaryMap_comp_self`.
* `Papers.arxiv_2601_22363.qbpBoundary1Poly`, `qbpBoundary1`, `IsBootstrapSolution`,
  `BootstrapBranch`, `BootstrapBranch.branchMap`, `qbpBoundary1_comp_branchMap`.
* `Papers.arxiv_2601_22363.ForkComplex`, `ForkComplex.branchComplex`,
  `ForkComplex.toBinaryCSSComplex`, `ForkComplex.toCSSCode`, `ForkComplex.toCSSCode_commutes`.
* `Papers.arxiv_2601_22363.qbpForkComplex`, `qbp_branch_redundant_same_support`,
  `qbp_branch_redundant_extension`, `xcubeBranch01`, `xcubeBranch02`, `xcubeBranch12`.

## Source correspondence

* `QBP20260129.tex:185-193, 201-229`: fork complex definition, `(p, q, w)` QBP construction,
  bootstrap equation `R_{I_t^l}[∂₁^{(p,q,w)}] ∂₂^l = 0`, homology `H_1^{(p,q,w)}`, and solution
  redundancy.
* `QBP20260129.tex:1198-1203` (End Matter, Fig. 5): fork complex vs HGP structure.
-/

public section

namespace Papers.arxiv_2601_22363

open Finset Module PiTensorProduct QuantumCoding
open scoped TensorProduct

/-! ### 1. Tensor-Product Boundary Polynomial and Global Boundary Operator -/

section TensorProductBoundary

/-- Tensor-product boundary polynomial `∂^{TP} = ∑_{i : Fin p} δ^i = e_1(I_p)`. -/
noncomputable def tpBoundaryPoly (p : ℕ) : PolyAlg p :=
  elemSym Finset.univ 1

/-- Definitional unfolding of `tpBoundaryPoly`. -/
theorem tpBoundaryPoly_def (p : ℕ) :
    tpBoundaryPoly p = elemSym Finset.univ 1 := (rfl)

/-- Explicit sum representation `tpBoundaryPoly p = ∑ i : Fin p, delta p i`. -/
theorem tpBoundaryPoly_eq_sum_delta (p : ℕ) :
    tpBoundaryPoly p = ∑ i : Fin p, delta p i := by
  rw [tpBoundaryPoly_def, elemSym_one]

/-- `tpBoundaryPoly p` is homogeneous of degree `1`. -/
theorem tpBoundaryPoly_mem_polyGrade (p : ℕ) :
    tpBoundaryPoly p ∈ polyGrade p 1 :=
  elemSym_mem_polyGrade _ 1

/-- Squaring `tpBoundaryPoly p` vanishes over `ZMod 2`. -/
@[simp]
theorem tpBoundaryPoly_sq_zero (p : ℕ) :
    tpBoundaryPoly p * tpBoundaryPoly p = 0 := by
  rw [tpBoundaryPoly_eq_sum_delta]
  simpa using sum_delta_sq_zero (p := p) (fun _ ↦ (1 : ZMod 2))

/-- Tensor-product boundary operator `∂^{TP} = polyRep C (tpBoundaryPoly p)` on `GlobalSpace`. -/
noncomputable def tpBoundaryMap {p : ℕ} {Bit Check : Fin p → Type*}
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) :
    GlobalSpace Bit Check →ₗ[ZMod 2] GlobalSpace Bit Check :=
  polyRep C (tpBoundaryPoly p)

/-- Definitional unfolding of `tpBoundaryMap`. -/
theorem tpBoundaryMap_def {p : ℕ} {Bit Check : Fin p → Type*}
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) :
    tpBoundaryMap C = polyRep C (tpBoundaryPoly p) := (rfl)

/-- Composition `(tpBoundaryMap C) ∘ₗ (tpBoundaryMap C) = 0`. -/
@[simp]
theorem tpBoundaryMap_comp_self {p : ℕ} {Bit Check : Fin p → Type*}
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) :
    (tpBoundaryMap C).comp (tpBoundaryMap C) = 0 := by
  rw [tpBoundaryMap_def, ← Module.End.mul_eq_comp, ← map_mul, tpBoundaryPoly_sq_zero, map_zero]

/-- Pointwise vanishing `tpBoundaryMap C (tpBoundaryMap C v) = 0`. -/
@[simp]
theorem tpBoundaryMap_apply_self {p : ℕ} {Bit Check : Fin p → Type*}
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (v : GlobalSpace Bit Check) :
    tpBoundaryMap C (tpBoundaryMap C v) = 0 :=
  LinearMap.congr_fun (tpBoundaryMap_comp_self C) v

/-- `tpBoundaryMap C` maps `tpChainGroup (k + 1)` into `tpChainGroup k`. -/
theorem tpBoundaryMap_mem_tpChainGroup {p : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (k : ℕ) {v : GlobalSpace Bit Check}
    (hv : v ∈ tpChainGroup Bit Check (k + 1)) :
    tpBoundaryMap C v ∈ tpChainGroup Bit Check k := by
  have hmem := polyRep_mem_tpChainGroup C (Nat.le_add_left 1 k)
    (tpBoundaryPoly_mem_polyGrade p) hv
  simpa [tpBoundaryMap_def, Nat.add_sub_cancel] using hmem

/-- `tpBoundaryMap C` annihilates `tpChainGroup 0`. -/
theorem tpBoundaryMap_eq_zero_on_zero {p : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) {v : GlobalSpace Bit Check}
    (hv : v ∈ tpChainGroup Bit Check 0) :
    tpBoundaryMap C v = 0 := by
  have hmem := polyRep_mapsTo_tpChainGroup C (tpBoundaryPoly_mem_polyGrade p) hv
  simpa [tpBoundaryMap_def] using hmem

end TensorProductBoundary

/-! ### 2. QBP Qubit/`X`-Check Spaces, `∂₁^{(p,q,w)}`, and Bootstrap Branches -/

section QBPDefinition

/-- QBP boundary-1 polynomial `∂₁^{(p,q,w)} = e_{q-w}(I_p)` (`QBP20260129.tex:213`). -/
noncomputable def qbpBoundary1Poly (p q w : ℕ) : PolyAlg p :=
  elemSym Finset.univ (q - w)

/-- Definitional unfolding of `qbpBoundary1Poly`. -/
theorem qbpBoundary1Poly_def (p q w : ℕ) :
    qbpBoundary1Poly p q w = elemSym Finset.univ (q - w) := (rfl)

/-- `qbpBoundary1Poly p q w` is homogeneous of degree `q - w`. -/
theorem qbpBoundary1Poly_mem_polyGrade (p q w : ℕ) :
    qbpBoundary1Poly p q w ∈ polyGrade p (q - w) :=
  elemSym_mem_polyGrade _ _

/-- Restriction of `qbpBoundary1Poly p q w` to `I` equals `elemSym I (q - w)`. -/
@[simp]
theorem restrictPoly_qbpBoundary1Poly (p q w : ℕ) (I : Finset (Fin p)) :
    restrictPoly I (qbpBoundary1Poly p q w) = elemSym I (q - w) := by
  rw [qbpBoundary1Poly_def, restrictPoly_elemSym_univ]

/-- Qubit space `C_1^{(p,q,w)} = C_q^{TP}` (`QBP20260129.tex:208`). -/
noncomputable abbrev qbpQubitSpace {p : ℕ} (Bit Check : Fin p → Type*)
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] (q : ℕ) :
    Submodule (ZMod 2) (GlobalSpace Bit Check) :=
  tpChainGroup Bit Check q

/-- `X`-check space `C_0^{(p,q,w)} = C_w^{TP}` (`QBP20260129.tex:209`). -/
noncomputable abbrev qbpXCheckSpace {p : ℕ} (Bit Check : Fin p → Type*)
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] (w : ℕ) :
    Submodule (ZMod 2) (GlobalSpace Bit Check) :=
  tpChainGroup Bit Check w

/-- QBP first boundary linear map `∂₁^{(p,q,w)} : C_q^{TP} →ₗ[ZMod 2] C_w^{TP}` for `w ≤ q`. -/
noncomputable def qbpBoundary1 {p : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (q w : ℕ) (hwq : w ≤ q) :
    qbpQubitSpace Bit Check q →ₗ[ZMod 2] qbpXCheckSpace Bit Check w :=
  ((polyRep C (qbpBoundary1Poly p q w)).domRestrict (qbpQubitSpace Bit Check q)).codRestrict
    (qbpXCheckSpace Bit Check w) fun v ↦ by
      have hsub : q - (q - w) = w := by omega
      have hmem := polyRep_mem_tpChainGroup C (Nat.sub_le q w)
        (qbpBoundary1Poly_mem_polyGrade p q w) v.2
      rwa [hsub] at hmem

/-- Evaluation of `qbpBoundary1` in `GlobalSpace`. -/
@[simp, grind =]
theorem coe_qbpBoundary1_apply {p : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (q w : ℕ) (hwq : w ≤ q)
    (v : qbpQubitSpace Bit Check q) :
    (qbpBoundary1 C q w hwq v : GlobalSpace Bit Check) =
      polyRep C (qbpBoundary1Poly p q w) (v : GlobalSpace Bit Check) := (rfl)

/-- Predicate asserting that `ξ : PolyAlg p` is a valid QBP `(p, q, w)` bootstrap solution
supported on `I : Finset (Fin p)` (`QBP20260129.tex:218-221`). -/
def IsBootstrapSolution (p q w : ℕ) (I : Finset (Fin p)) (ξ : PolyAlg p) : Prop :=
  q < I.card ∧ ξ ∈ supportSubalg I ∧ ξ ∈ polyGrade p (I.card - q) ∧
    restrictPoly I (qbpBoundary1Poly p q w) * ξ = 0

/-- Definitional unfolding of `IsBootstrapSolution`. -/
theorem isBootstrapSolution_def (p q w : ℕ) (I : Finset (Fin p)) (ξ : PolyAlg p) :
    IsBootstrapSolution p q w I ξ ↔
      q < I.card ∧ ξ ∈ supportSubalg I ∧ ξ ∈ polyGrade p (I.card - q) ∧
        restrictPoly I (qbpBoundary1Poly p q w) * ξ = 0 := Iff.rfl

/-- Characterization of `IsBootstrapSolution`. -/
@[simp, grind =]
theorem isBootstrapSolution_iff (p q w : ℕ) (I : Finset (Fin p)) (ξ : PolyAlg p) :
    IsBootstrapSolution p q w I ξ ↔
      q < I.card ∧ ξ ∈ supportSubalg I ∧ ξ ∈ polyGrade p (I.card - q) ∧
        elemSym I (q - w) * ξ = 0 := by
  rw [isBootstrapSolution_def, restrictPoly_qbpBoundary1Poly]

/-- A solution branch `(I_t^l, ∂_2^l)` of the `(p, q, w)` bootstrap equation
(`QBP20260129.tex:218-227`). -/
@[ext]
structure BootstrapBranch (p q w : ℕ) where
  /-- Support index subset `I_t^l ⊆ Fin p`. -/
  support : Finset (Fin p)
  /-- Homogeneous boundary polynomial `∂_2^l` of degree `support.card - q` supported on
  `support`. -/
  poly : PolyAlg p
  /-- Strict degree requirement `q < support.card`. -/
  support_card_gt : q < support.card
  /-- Support containment `poly ∈ supportSubalg support`. -/
  mem_supportSubalg : poly ∈ supportSubalg support
  /-- Homogeneity `poly ∈ polyGrade p (support.card - q)`. -/
  mem_polyGrade : poly ∈ polyGrade p (support.card - q)
  /-- Bootstrap equation `R_{I_t^l}[∂_1^{(p,q,w)}] * ∂_2^l = 0`. -/
  bootstrap_eq : restrictPoly support (qbpBoundary1Poly p q w) * poly = 0

namespace BootstrapBranch

/-- A `BootstrapBranch p q w` satisfies `IsBootstrapSolution`. -/
theorem isBootstrapSolution {p q w : ℕ} (b : BootstrapBranch p q w) :
    IsBootstrapSolution p q w b.support b.poly :=
  ⟨b.support_card_gt, b.mem_supportSubalg, b.mem_polyGrade, b.bootstrap_eq⟩

/-- Construct a `BootstrapBranch` from a witness of `IsBootstrapSolution`. -/
def ofIsBootstrapSolution {p q w : ℕ} {I : Finset (Fin p)} {ξ : PolyAlg p}
    (h : IsBootstrapSolution p q w I ξ) : BootstrapBranch p q w where
  support := I
  poly := ξ
  support_card_gt := h.1
  mem_supportSubalg := h.2.1
  mem_polyGrade := h.2.2.1
  bootstrap_eq := h.2.2.2

/-- Sector subgroup `C_2^l = (⊗_{i∈I_t^l} C₁^i) ⊗ (⊗_{j∉I_t^l} C₀^j)` (`QBP20260129.tex:225`). -/
noncomputable abbrev domain {p q w : ℕ} (Bit Check : Fin p → Type*)
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] (b : BootstrapBranch p q w) :
    Submodule (ZMod 2) (GlobalSpace Bit Check) :=
  sectorSubmodule Bit Check b.support

/-- Definitional unfolding of `BootstrapBranch.domain`. -/
theorem domain_def {p q w : ℕ} (Bit Check : Fin p → Type*)
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] (b : BootstrapBranch p q w) :
    b.domain Bit Check = sectorSubmodule Bit Check b.support := (rfl)

/-- `b.domain` is contained in `tpChainGroup Bit Check b.support.card`. -/
theorem domain_le_tpChainGroup {p q w : ℕ} (Bit Check : Fin p → Type*)
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] (b : BootstrapBranch p q w) :
    b.domain Bit Check ≤ tpChainGroup Bit Check b.support.card := by
  rw [tpChainGroup_eq_iSup_sector]
  intro v hv
  refine Submodule.mem_iSup_of_mem b.support ?_
  exact Submodule.mem_iSup_of_mem (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩) hv

/-- Branch boundary map `∂_2^l : C_2^l →ₗ[ZMod 2] C_q^{TP}` induced by `polyRep C b.poly`. -/
noncomputable def branchMap {p q w : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (b : BootstrapBranch p q w) :
    b.domain Bit Check →ₗ[ZMod 2] qbpQubitSpace Bit Check q :=
  ((polyRep C b.poly).domRestrict (b.domain Bit Check)).codRestrict
    (qbpQubitSpace Bit Check q) fun v ↦ by
      have hqt : b.support.card - (b.support.card - q) = q := by
        have hlt := b.support_card_gt
        omega
      have hv_tp : (v : GlobalSpace Bit Check) ∈ tpChainGroup Bit Check b.support.card :=
        b.domain_le_tpChainGroup Bit Check v.2
      have hmem := polyRep_mem_tpChainGroup C (Nat.sub_le b.support.card q)
        b.mem_polyGrade hv_tp
      rwa [hqt] at hmem

/-- Evaluation of `b.branchMap C` in `GlobalSpace`. -/
@[simp, grind =]
theorem coe_branchMap_apply {p q w : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (b : BootstrapBranch p q w)
    (v : b.domain Bit Check) :
    (b.branchMap C v : GlobalSpace Bit Check) =
      polyRep C b.poly (v : GlobalSpace Bit Check) := (rfl)

end BootstrapBranch

/-- **Bootstrap soundness theorem**: for every `BootstrapBranch p q w` and every collection of
classical input codes `C`, `qbpBoundary1 ∘ₗ b.branchMap C = 0` (`QBP20260129.tex:218-227`). -/
theorem qbpBoundary1_comp_branchMap {p q w : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (hwq : w ≤ q)
    (b : BootstrapBranch p q w) :
    (qbpBoundary1 C q w hwq).comp (b.branchMap C) = 0 := by
  refine LinearMap.ext fun v ↦ Subtype.ext ?_
  change polyRep C (qbpBoundary1Poly p q w) (polyRep C b.poly (v : GlobalSpace Bit Check)) = 0
  exact bootstrap_eq_suffic C (qbpBoundary1Poly p q w) b.mem_supportSubalg b.bootstrap_eq v.2

end QBPDefinition

/-! ### 3. Fork Chain Complexes and QBP CSS Codes -/

section ForkComplexes

/-- A **fork chain complex** `(C_2^l →_{∂_2^l})^{⊕_l} C_1 →_{∂_1} C_0` (`QBP20260129.tex:192`):
a collection of `Z`-check branches `d2 l` mapping into a shared qubit space `Qubit → ZMod 2`,
each annihilated by `d1 : (Qubit → ZMod 2) →ₗ[ZMod 2] (XCheck → ZMod 2)`. -/
@[ext]
structure ForkComplex {Index : Type*} (ZBranch : Index → Type*) (Qubit XCheck : Type*) where
  /-- Branch boundary operators `∂₂^l : C₂^l → C₁`. -/
  d2 : ∀ l : Index, (ZBranch l → ZMod 2) →ₗ[ZMod 2] (Qubit → ZMod 2)
  /-- First boundary operator `∂₁ : C₁ → C₀`. -/
  d1 : (Qubit → ZMod 2) →ₗ[ZMod 2] (XCheck → ZMod 2)
  /-- Each branch forms a valid chain complex: `∂₁ ∘ ∂₂^l = 0`. -/
  branch_cond : ∀ l : Index, d1.comp (d2 l) = 0

namespace ForkComplex

section Core

variable {Index : Type*} {ZBranch : Index → Type*} {Qubit XCheck : Type*}

/-- Each individual branch `l` of a `ForkComplex` constitutes a valid length-3
`BinaryCSSComplex` (`QBP20260129.tex:192`). -/
def branchComplex (F : ForkComplex ZBranch Qubit XCheck) (l : Index) :
    BinaryCSSComplex (ZBranch l) Qubit XCheck where
  d2 := F.d2 l
  d1 := F.d1
  chain_cond := F.branch_cond l

/-- Definitional unfolding of `ForkComplex.branchComplex`. -/
theorem branchComplex_def (F : ForkComplex ZBranch Qubit XCheck) (l : Index) :
    F.branchComplex l = ⟨F.d2 l, F.d1, F.branch_cond l⟩ := (rfl)

/-- Combined `Z`-check boundary map `⊕_l C₂^l →ₗ[ZMod 2] C₁` on `Sigma ZBranch`. -/
def combinedD2 [Fintype Index] (F : ForkComplex ZBranch Qubit XCheck) :
    (Sigma ZBranch → ZMod 2) →ₗ[ZMod 2] (Qubit → ZMod 2) where
  toFun z := ∑ l : Index, F.d2 l (fun b ↦ z ⟨l, b⟩)
  map_add' z₁ z₂ := by
    simp only [Pi.add_apply]
    have hsum : ∀ l : Index,
        (fun b ↦ z₁ ⟨l, b⟩ + z₂ ⟨l, b⟩) = (fun b ↦ z₁ ⟨l, b⟩) + (fun b ↦ z₂ ⟨l, b⟩) :=
      fun _ ↦ rfl
    simp_rw [hsum, map_add, Finset.sum_add_distrib]
  map_smul' r z := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsm : ∀ l : Index, (fun b ↦ r * z ⟨l, b⟩) = r • (fun b ↦ z ⟨l, b⟩) := fun _ ↦ rfl
    simp_rw [hsm, map_smul, Finset.smul_sum]

/-- Evaluation of `combinedD2` on `z : Sigma ZBranch → ZMod 2`. -/
@[simp, grind =]
theorem combinedD2_apply [Fintype Index] (F : ForkComplex ZBranch Qubit XCheck)
    (z : Sigma ZBranch → ZMod 2) :
    F.combinedD2 z = ∑ l : Index, F.d2 l (fun b ↦ z ⟨l, b⟩) := (rfl)

/-- Range of `F.combinedD2` equals the supremum `⨆ l, range (F.d2 l)` (`∑_l im ∂₂^l`). -/
theorem range_combinedD2 [Fintype Index] (F : ForkComplex ZBranch Qubit XCheck) :
    LinearMap.range F.combinedD2 = ⨆ l : Index, LinearMap.range (F.d2 l) := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    rw [combinedD2_apply]
    refine Submodule.sum_mem _ fun l _ ↦ ?_
    exact Submodule.mem_iSup_of_mem l ⟨fun b ↦ z ⟨l, b⟩, rfl⟩
  · refine iSup_le fun l ↦ ?_
    rintro _ ⟨u, rfl⟩
    refine ⟨fun ⟨l', b⟩ ↦ if h : l' = l then u (h ▸ b) else 0, ?_⟩
    rw [combinedD2_apply, Finset.sum_eq_single l]
    · simp
    · intro l' _ hl'
      have h0 : (fun b ↦ if h : l' = l then u (h ▸ b) else 0) = 0 := by
        ext b
        simp [hl']
      rw [h0, map_zero]
    · intro h
      exact absurd (Finset.mem_univ l) h

/-- Combined length-3 `BinaryCSSComplex` on `C₂ = ⊕_l C₂^l` (`QBP20260129.tex:227`). -/
def toBinaryCSSComplex [Fintype Index] (F : ForkComplex ZBranch Qubit XCheck) :
    BinaryCSSComplex (Sigma ZBranch) Qubit XCheck where
  d2 := F.combinedD2
  d1 := F.d1
  chain_cond := by
    refine LinearMap.ext fun z ↦ ?_
    rw [LinearMap.comp_apply, combinedD2_apply, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have h0 := LinearMap.congr_fun (F.branch_cond l) (fun b ↦ z ⟨l, b⟩)
    simpa using h0

/-- Second boundary map `d2` of `F.toBinaryCSSComplex` is `F.combinedD2`. -/
theorem toBinaryCSSComplex_d2 [Fintype Index] (F : ForkComplex ZBranch Qubit XCheck) :
    F.toBinaryCSSComplex.d2 = F.combinedD2 := (rfl)

/-- First boundary map `d1` of `F.toBinaryCSSComplex` is `F.d1`. -/
theorem toBinaryCSSComplex_d1 [Fintype Index] (F : ForkComplex ZBranch Qubit XCheck) :
    F.toBinaryCSSComplex.d1 = F.d1 := (rfl)

/-- The CSS quantum code associated to a `ForkComplex`. -/
def toCSSCode [Fintype Index] [DecidableEq Qubit] [DecidableEq (Sigma ZBranch)]
    (F : ForkComplex ZBranch Qubit XCheck) :
    CSSCode Qubit XCheck (Sigma ZBranch) :=
  F.toBinaryCSSComplex.toCSSCode

/-- Definitional unfolding of `ForkComplex.toCSSCode`. -/
theorem toCSSCode_def [Fintype Index] [DecidableEq Qubit] [DecidableEq (Sigma ZBranch)]
    (F : ForkComplex ZBranch Qubit XCheck) :
    F.toCSSCode = F.toBinaryCSSComplex.toCSSCode := (rfl)

/-- Every `ForkComplex` yields a commuting `QuantumCoding.CSSCode`. -/
theorem toCSSCode_commutes [Fintype Index] [Fintype Qubit] [DecidableEq Qubit]
    [DecidableEq (Sigma ZBranch)] (F : ForkComplex ZBranch Qubit XCheck) :
    F.toCSSCode.Commutes :=
  F.toBinaryCSSComplex.toCSSCode_commutes

/-- The `Z`-stabilizer code of `F.toCSSCode` equals `⨆ l, range (F.d2 l)`. -/
theorem toCSSCode_zStabilizerCode [Fintype Index] [DecidableEq Qubit]
    [∀ l, Fintype (ZBranch l)] [DecidableEq (Sigma ZBranch)]
    (F : ForkComplex ZBranch Qubit XCheck) :
    F.toCSSCode.zStabilizerCode = ⨆ l : Index, LinearMap.range (F.d2 l) := by
  rw [toCSSCode, BinaryCSSComplex.toCSSCode_zStabilizerCode]
  exact F.range_combinedD2

/-- The `Z`-normalizer code of `F.toCSSCode` equals `LinearMap.ker F.d1`. -/
theorem toCSSCode_zNormalizerCode [Fintype Index] [Fintype Qubit] [DecidableEq Qubit]
    [DecidableEq (Sigma ZBranch)] (F : ForkComplex ZBranch Qubit XCheck) :
    F.toCSSCode.zNormalizerCode = LinearMap.ker F.d1 :=
  F.toBinaryCSSComplex.toCSSCode_zNormalizerCode

/-- `F.toCSSCode.logicalDim` equals the dimension of `H₁ = ker ∂₁ / ⨆ l, im ∂₂^l`. -/
theorem finrank_homology1_eq_logicalDim [Fintype Index] [Fintype Qubit] [DecidableEq Qubit]
    [∀ l, Finite (ZBranch l)] [DecidableEq (Sigma ZBranch)]
    (F : ForkComplex ZBranch Qubit XCheck) :
    Module.finrank (ZMod 2) F.toBinaryCSSComplex.homology1 = F.toCSSCode.logicalDim :=
  F.toBinaryCSSComplex.finrank_homology1_eq_logicalDim

end Core

end ForkComplex

end ForkComplexes

/-! ### 4. Basis-Indexed QBP Fork Complexes and Redundancy Invariance -/

section QBPForkComplex

/-- Basis index type of `tpChainGroup Bit Check k` (`k`-chain basis elements). -/
abbrev TPBasisIdx {p : ℕ} (Bit Check : Fin p → Type*) (k : ℕ) : Type _ :=
  {x : Π i : Fin p, Bit i ⊕ Check i // (bitSupport x).card = k}

/-- Basis index type of `sectorSubmodule Bit Check I` (`I`-sector basis elements). -/
abbrev SectorBasisIdx {p : ℕ} (Bit Check : Fin p → Type*) (I : Finset (Fin p)) : Type _ :=
  {x : Π i : Fin p, Bit i ⊕ Check i // bitSupport x = I}

/-- Linear equivalence between `tpChainGroup Bit Check k` and
`(TPBasisIdx Bit Check k → ZMod 2)`. -/
noncomputable def tpChainGroupEquiv {p : ℕ} (Bit Check : Fin p → Type*)
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] (k : ℕ) :
    tpChainGroup Bit Check k ≃ₗ[ZMod 2] (TPBasisIdx Bit Check k → ZMod 2) :=
  (tpChainGroupBasis (Bit := Bit) (Check := Check) k).equivFun

/-- Definitional unfolding of `tpChainGroupEquiv`. -/
theorem tpChainGroupEquiv_def {p : ℕ} (Bit Check : Fin p → Type*)
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] (k : ℕ) :
    tpChainGroupEquiv Bit Check k =
      (tpChainGroupBasis (Bit := Bit) (Check := Check) k).equivFun := (rfl)

/-- Coordinate evaluation of `tpChainGroupEquiv` at basis index `x`. -/
@[simp]
theorem tpChainGroupEquiv_apply {p : ℕ} (Bit Check : Fin p → Type*)
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] (k : ℕ)
    (v : tpChainGroup Bit Check k) (x : TPBasisIdx Bit Check k) :
    tpChainGroupEquiv Bit Check k v x =
      (globalBasis (Bit := Bit) (Check := Check)).repr (v : GlobalSpace Bit Check) x.1 := by
  classical
  let _ := Fintype.ofFinite (TPBasisIdx Bit Check k)
  have hv : ∑ y : TPBasisIdx Bit Check k,
      (tpChainGroupBasis (Bit := Bit) (Check := Check) k).repr v y •
        (tpChainGroupBasis (Bit := Bit) (Check := Check) k y : GlobalSpace Bit Check) =
      (v : GlobalSpace Bit Check) := by
    have hsum := congrArg Subtype.val
      ((tpChainGroupBasis (Bit := Bit) (Check := Check) k).sum_repr v)
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hsum
  rw [← hv]
  simp_rw [coe_tpChainGroupBasis_apply]
  rw [← Module.Basis.coord_apply, map_sum]
  simp_rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single x (fun y _ hyx ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hyx, mul_zero])
    (fun hm ↦ absurd (Finset.mem_univ x) hm)]
  simp [tpChainGroupEquiv_def, Basis.equivFun_apply]

/-- Inverse of `tpChainGroupEquiv` evaluated on a basis vector `Pi.single x 1`. -/
@[simp]
theorem coe_tpChainGroupEquiv_symm_single {p : ℕ} (Bit Check : Fin p → Type*)
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] (k : ℕ)
    [DecidableEq (TPBasisIdx Bit Check k)] (x : TPBasisIdx Bit Check k) :
    ((tpChainGroupEquiv Bit Check k).symm (Pi.single x 1) : GlobalSpace Bit Check) =
      globalBasis x.1 := by
  rw [tpChainGroupEquiv_def, Basis.equivFun_symm_single, coe_tpChainGroupBasis_apply]

/-- Linear equivalence between `sectorSubmodule Bit Check I` and
`(SectorBasisIdx Bit Check I → ZMod 2)`. -/
noncomputable def sectorEquiv {p : ℕ} (Bit Check : Fin p → Type*)
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] (I : Finset (Fin p)) :
    sectorSubmodule Bit Check I ≃ₗ[ZMod 2] (SectorBasisIdx Bit Check I → ZMod 2) :=
  (sectorBasis (Bit := Bit) (Check := Check) I).equivFun

/-- Definitional unfolding of `sectorEquiv`. -/
theorem sectorEquiv_def {p : ℕ} (Bit Check : Fin p → Type*)
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] (I : Finset (Fin p)) :
    sectorEquiv Bit Check I = (sectorBasis (Bit := Bit) (Check := Check) I).equivFun := (rfl)

/-- Construct the `ForkComplex` of a `(p, q, w)` QBP code from a family `branches` of
`BootstrapBranch p q w` solutions (`QBP20260129.tex:201-227`). -/
noncomputable def qbpForkComplex {p q w : ℕ} {Bit Check : Fin p → Type*} {Index : Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (hwq : w ≤ q)
    (branches : Index → BootstrapBranch p q w) :
    ForkComplex (fun l ↦ SectorBasisIdx Bit Check (branches l).support)
      (TPBasisIdx Bit Check q) (TPBasisIdx Bit Check w) where
  d2 l :=
    (tpChainGroupEquiv Bit Check q).toLinearMap.comp
      (((branches l).branchMap C).comp
        (sectorEquiv Bit Check (branches l).support).symm.toLinearMap)
  d1 :=
    (tpChainGroupEquiv Bit Check w).toLinearMap.comp
      ((qbpBoundary1 C q w hwq).comp
        (tpChainGroupEquiv Bit Check q).symm.toLinearMap)
  branch_cond l := by
    refine LinearMap.ext fun z ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LinearMap.zero_apply]
    have hcomp := LinearMap.congr_fun (qbpBoundary1_comp_branchMap C hwq (branches l))
      ((sectorEquiv Bit Check (branches l).support).symm z)
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at hcomp
    rw [hcomp, LinearEquiv.map_zero]

/-- Branch boundary map `d2 l` of `qbpForkComplex`. -/
theorem qbpForkComplex_d2 {p q w : ℕ} {Bit Check : Fin p → Type*} {Index : Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (hwq : w ≤ q)
    (branches : Index → BootstrapBranch p q w) (l : Index) :
    (qbpForkComplex C hwq branches).d2 l =
      (tpChainGroupEquiv Bit Check q).toLinearMap.comp
        (((branches l).branchMap C).comp
          (sectorEquiv Bit Check (branches l).support).symm.toLinearMap) := (rfl)

/-- First boundary map `d1` of `qbpForkComplex`. -/
theorem qbpForkComplex_d1 {p q w : ℕ} {Bit Check : Fin p → Type*} {Index : Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (hwq : w ≤ q)
    (branches : Index → BootstrapBranch p q w) :
    (qbpForkComplex C hwq branches).d1 =
      (tpChainGroupEquiv Bit Check w).toLinearMap.comp
        ((qbpBoundary1 C q w hwq).comp
          (tpChainGroupEquiv Bit Check q).symm.toLinearMap) := (rfl)

/-- Homology `H_1^{(p,q,w)} = ker ∂_1 / ∑_l im ∂_2^l` directly in `qbpQubitSpace Bit Check q`. -/
noncomputable abbrev qbpHomology1 {p q w : ℕ} {Bit Check : Fin p → Type*} {Index : Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (hwq : w ≤ q)
    (branches : Index → BootstrapBranch p q w) : Type _ :=
  LinearMap.ker (qbpBoundary1 C q w hwq) ⧸
    (⨆ l : Index, LinearMap.range ((branches l).branchMap C)).comap
      (LinearMap.ker (qbpBoundary1 C q w hwq)).subtype

/-- Equivalence between `(qbpForkComplex C hwq branches).toBinaryCSSComplex.homology1` and
`qbpHomology1 C hwq branches`. -/
noncomputable def qbpForkComplex_homology1_equiv {p q w : ℕ} {Bit Check : Fin p → Type*}
    {Index : Type*} [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] [Fintype Index]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (hwq : w ≤ q)
    (branches : Index → BootstrapBranch p q w) :
    (qbpForkComplex C hwq branches).toBinaryCSSComplex.homology1 ≃ₗ[ZMod 2]
      qbpHomology1 C hwq branches := by
  let e := (tpChainGroupEquiv Bit Check q).symm
  have hker : LinearMap.ker (qbpForkComplex C hwq branches).d1 =
      (LinearMap.ker (qbpBoundary1 C q w hwq)).map
        (tpChainGroupEquiv Bit Check q).toLinearMap := by
    ext y
    simp only [qbpForkComplex, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.map_eq_zero_iff, Submodule.mem_map]
    constructor
    · intro hy
      exact ⟨e y, hy, (tpChainGroupEquiv Bit Check q).apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      simpa [e] using hx
  have him : (LinearMap.range (qbpForkComplex C hwq branches).toBinaryCSSComplex.d2).map
      e.toLinearMap = ⨆ l : Index, LinearMap.range ((branches l).branchMap C) := by
    change (LinearMap.range (qbpForkComplex C hwq branches).combinedD2).map e.toLinearMap = _
    rw [ForkComplex.range_combinedD2, Submodule.map_iSup]
    refine iSup_congr fun l ↦ ?_
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_range, qbpForkComplex, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, e]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨(sectorEquiv Bit Check (branches l).support).symm z, by simp⟩
    · rintro ⟨v, rfl⟩
      refine ⟨(tpChainGroupEquiv Bit Check q) ((branches l).branchMap C v),
        ⟨sectorEquiv Bit Check (branches l).support v, by simp⟩, by simp⟩
  let hker_equiv :
      LinearMap.ker (qbpForkComplex C hwq branches).toBinaryCSSComplex.d1 ≃ₗ[ZMod 2]
        LinearMap.ker (qbpBoundary1 C q w hwq) :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨e a, by
        have ha' : a ∈ LinearMap.ker (qbpForkComplex C hwq branches).d1 := ha
        rw [hker] at ha'
        rcases ha' with ⟨x, hx, rfl⟩
        simpa [e] using hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨(tpChainGroupEquiv Bit Check q) x, by
        change (tpChainGroupEquiv Bit Check q) x ∈
          LinearMap.ker (qbpForkComplex C hwq branches).d1
        rw [hker]
        exact ⟨x, hx, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (e.map_add a.1 b.1)
      map_smul' := fun r a ↦ Subtype.ext (e.map_smul r a.1)
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext ((tpChainGroupEquiv Bit Check q).apply_symm_apply a)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext ((tpChainGroupEquiv Bit Check q).symm_apply_apply x) }
  refine Submodule.Quotient.equiv _ _ hker_equiv ?_
  ext ⟨x, hx⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, Subtype.exists]
  constructor
  · rintro ⟨a, _, ha_im, ha_eq⟩
    dsimp only [hker_equiv] at ha_eq
    have hae : e a = x := congrArg Subtype.val ha_eq
    rw [← hae, ← him]
    exact ⟨a, ha_im, rfl⟩
  · intro hx_im
    rw [← him, Submodule.mem_map] at hx_im
    obtain ⟨a, ha_im, ha_eq⟩ := hx_im
    have ha_ker : a ∈ LinearMap.ker (qbpForkComplex C hwq branches).toBinaryCSSComplex.d1 := by
      have ha_branch : e a ∈ LinearMap.ker (qbpBoundary1 C q w hwq) := by
        rw [LinearMap.mem_ker]
        have him_mem : e a ∈ ⨆ l : Index, LinearMap.range ((branches l).branchMap C) :=
          him ▸ ⟨a, ha_im, rfl⟩
        have hle : (⨆ l : Index, LinearMap.range ((branches l).branchMap C)) ≤
            LinearMap.ker (qbpBoundary1 C q w hwq) := by
          refine iSup_le fun l ↦ ?_
          rintro _ ⟨v, rfl⟩
          rw [LinearMap.mem_ker, ← LinearMap.comp_apply,
            qbpBoundary1_comp_branchMap C hwq (branches l), LinearMap.zero_apply]
        exact LinearMap.mem_ker.mp (hle him_mem)
      change a ∈ LinearMap.ker (qbpForkComplex C hwq branches).d1
      rw [hker]
      exact ⟨e a, ha_branch, (tpChainGroupEquiv Bit Check q).apply_symm_apply a⟩
    refine ⟨a, ha_ker, ha_im, Subtype.ext ?_⟩
    dsimp only [hker_equiv]
    exact ha_eq

/-- `logicalDim` of `(qbpForkComplex C hwq branches).toCSSCode` equals
`Module.finrank (ZMod 2) (qbpHomology1 C hwq branches)`. -/
theorem logicalDim_qbpForkComplex {p q w : ℕ} {Bit Check : Fin p → Type*} {Index : Type*}
    [Fintype Index] [∀ i, Fintype (Bit i)] [∀ i, Fintype (Check i)]
    [DecidableEq (TPBasisIdx Bit Check q)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (hwq : w ≤ q)
    (branches : Index → BootstrapBranch p q w)
    [DecidableEq (Sigma fun l : Index ↦ SectorBasisIdx Bit Check (branches l).support)] :
    (qbpForkComplex C hwq branches).toCSSCode.logicalDim =
      Module.finrank (ZMod 2) (qbpHomology1 C hwq branches) := by
  rw [← ForkComplex.finrank_homology1_eq_logicalDim (qbpForkComplex C hwq branches)]
  exact (qbpForkComplex_homology1_equiv C hwq branches).finrank_eq

/-! ### 5. Redundancy and Invariance of Bootstrap Solution Images -/

/-- **Same-support linear dependence invariance (`QBP20260129.tex:229`)**:
if a branch `b` has the same support `I` as a family `branches` and `b.poly` lies in the
`ZMod 2`-linear span of `{ (branches l).poly | (branches l).support = I }`, then adding `b`
does not enlarge `⨆ l, range (branchMap)`. -/
theorem qbp_branch_redundant_same_support {p q w : ℕ} {Bit Check : Fin p → Type*} {Index : Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (branches : Index → BootstrapBranch p q w) (b : BootstrapBranch p q w)
    (hspan : b.poly ∈ Submodule.span (ZMod 2)
      {ξ : PolyAlg p | ∃ l : Index, (branches l).support = b.support ∧ (branches l).poly = ξ}) :
    LinearMap.range (b.branchMap C) ≤ ⨆ l : Index, LinearMap.range ((branches l).branchMap C) := by
  rintro _ ⟨v, rfl⟩
  rw [Submodule.mem_span_set] at hspan
  obtain ⟨c, hc_supp, hc_sum⟩ := hspan
  have hglobal : (b.branchMap C v : GlobalSpace Bit Check) =
      ∑ ξ ∈ c.support, c ξ • polyRep C ξ (v : GlobalSpace Bit Check) := by
    rw [BootstrapBranch.coe_branchMap_apply, ← hc_sum, Finsupp.sum, map_sum,
      LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply]
  suffices hmem : ∀ ξ ∈ c.support,
      ∃ y ∈ ⨆ l : Index, LinearMap.range ((branches l).branchMap C),
        (y : GlobalSpace Bit Check) = polyRep C ξ (v : GlobalSpace Bit Check) by
    choose y hy_mem hy_eq using hmem
    have hy_sum : (∑ ξ ∈ c.support.attach, c ξ.1 • y ξ.1 ξ.2 : qbpQubitSpace Bit Check q) ∈
        ⨆ l : Index, LinearMap.range ((branches l).branchMap C) :=
      Submodule.sum_mem _ fun ξ _ ↦ Submodule.smul_mem _ _ (hy_mem ξ.1 ξ.2)
    have hcoe_eq :
        ((∑ ξ ∈ c.support.attach, c ξ.1 • y ξ.1 ξ.2 : qbpQubitSpace Bit Check q) :
          GlobalSpace Bit Check) = (b.branchMap C v : GlobalSpace Bit Check) := by
      rw [hglobal]
      change (qbpQubitSpace Bit Check q).subtype (∑ ξ ∈ c.support.attach, c ξ.1 • y ξ.1 ξ.2) = _
      rw [map_sum]
      simp only [map_smul, Submodule.coe_subtype]
      rw [← Finset.sum_attach (f := fun ξ ↦ c ξ • polyRep C ξ (v : GlobalSpace Bit Check))]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [hy_eq ξ.1 ξ.2]
    have hsub_eq : ∑ ξ ∈ c.support.attach, c ξ.1 • y ξ.1 ξ.2 = b.branchMap C v :=
      Subtype.ext hcoe_eq
    rwa [← hsub_eq]
  intro ξ hξ
  have hmem_set : ξ ∈ {η : PolyAlg p |
      ∃ l : Index, (branches l).support = b.support ∧ (branches l).poly = η} :=
    hc_supp hξ
  obtain ⟨l, hl_supp, rfl⟩ := hmem_set
  let v' : (branches l).domain Bit Check := ⟨v.1, by
    change (v : GlobalSpace Bit Check) ∈ sectorSubmodule Bit Check (branches l).support
    rw [hl_supp]
    exact v.2⟩
  refine ⟨(branches l).branchMap C v',
    Submodule.mem_iSup_of_mem l ⟨v', rfl⟩, rfl⟩

/-- **Larger-support extension redundancy (SM §S3)**:
if `b'.support ⊆ b.support` and `b.poly = b'.poly * monomial (b.support \ b'.support)`, then
`range (b.branchMap C) ≤ range (b'.branchMap C)`. -/
theorem qbp_branch_redundant_extension {p q w : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    {b b' : BootstrapBranch p q w} (hsub : b'.support ⊆ b.support)
    (hext : b.poly = b'.poly * monomial (b.support \ b'.support)) :
    LinearMap.range (b.branchMap C) ≤ LinearMap.range (b'.branchMap C) := by
  rintro _ ⟨v, rfl⟩
  let S : Finset (Fin p) := b.support \ b'.support
  have hmem_dom : monomialOp C S (v : GlobalSpace Bit Check) ∈ b'.domain Bit Check := by
    have hm := monomialOp_mem_sector_of_subset C (Finset.sdiff_subset : S ⊆ b.support) v.2
    have heq : b.support \ S = b'.support := Finset.sdiff_sdiff_eq_self hsub
    rwa [heq] at hm
  refine ⟨⟨monomialOp C S (v : GlobalSpace Bit Check), hmem_dom⟩, Subtype.ext ?_⟩
  simp only [BootstrapBranch.coe_branchMap_apply, hext, map_mul, Module.End.mul_eq_comp,
    LinearMap.comp_apply, polyRep_monomial, S]

end QBPForkComplex

/-! ### 5. Concrete `(3, 2, 0)` Branches and Dependency Witness (`QBP20260129.tex:229`) -/

section DependencyWitness

private lemma delta_mem_polyGrade_one {p : ℕ} (i : Fin p) :
    delta p i ∈ polyGrade p 1 := by
  rw [← monomial_singleton]
  exact monomial_mem_polyGrade {i}

private lemma delta_mem_supportSubalg {p : ℕ} {i : Fin p} {I : Finset (Fin p)} (hi : i ∈ I) :
    delta p i ∈ supportSubalg I := by
  rw [← monomial_singleton, monomial_mem_supportSubalg_iff]
  exact Finset.singleton_subset_iff.mpr hi

private lemma elemSym_univ_two_three :
    elemSym (Finset.univ : Finset (Fin 3)) 2 =
      monomial ({0, 1} : Finset (Fin 3)) + monomial ({0, 2} : Finset (Fin 3)) +
        monomial ({1, 2} : Finset (Fin 3)) := by
  rw [elemSym_def]
  have hset : (Finset.univ : Finset (Fin 3)).powersetCard 2 =
      {{0, 1}, {0, 2}, {1, 2}} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

private lemma elemSym_three_two_mul_delta (c : Fin 3) :
    elemSym (Finset.univ : Finset (Fin 3)) 2 * delta 3 c =
      monomial (Finset.univ : Finset (Fin 3)) := by
  rw [elemSym_univ_two_three, ← monomial_singleton]
  fin_cases c <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, add_mul, monomial_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
      show ({1, 2} : Finset (Fin 3)) ∪ {0} = Finset.univ by decide, zero_add, zero_add]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      show ({0, 2} : Finset (Fin 3)) ∪ {1} = Finset.univ by decide, zero_add, add_zero]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      show ({0, 1} : Finset (Fin 3)) ∪ {2} = Finset.univ by decide, add_zero, add_zero]

private lemma elemSym_three_two_mul_delta_add (a b : Fin 3) :
    elemSym (Finset.univ : Finset (Fin 3)) 2 * (delta 3 a + delta 3 b) = 0 := by
  rw [mul_add, elemSym_three_two_mul_delta a, elemSym_three_two_mul_delta b]
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  calc
    monomial (Finset.univ : Finset (Fin 3)) + monomial (Finset.univ : Finset (Fin 3))
        = ((1 + 1 : ZMod 2) • monomial (Finset.univ : Finset (Fin 3))) := by
          rw [add_smul, one_smul]
    _ = 0 := by rw [h2, zero_smul]

private noncomputable def xcubeBranchOfPair (a b : Fin 3) : BootstrapBranch 3 2 0 where
  support := Finset.univ
  poly := delta 3 a + delta 3 b
  support_card_gt := by decide
  mem_supportSubalg :=
    Submodule.add_mem _ (delta_mem_supportSubalg (Finset.mem_univ a))
      (delta_mem_supportSubalg (Finset.mem_univ b))
  mem_polyGrade := by
    have hcard : (Finset.univ : Finset (Fin 3)).card - 2 = 1 := by decide
    rw [hcard]
    exact Submodule.add_mem _ (delta_mem_polyGrade_one a) (delta_mem_polyGrade_one b)
  bootstrap_eq := by
    rw [restrictPoly_qbpBoundary1Poly, Nat.sub_zero, elemSym_three_two_mul_delta_add]

/-- Concrete `(3, 2, 0)` bootstrap branch `δ⁰ + δ¹` on `I₃ = {0, 1, 2}`
(`QBP20260129.tex:229`). -/
noncomputable def xcubeBranch01 : BootstrapBranch 3 2 0 :=
  xcubeBranchOfPair 0 1

/-- Concrete `(3, 2, 0)` bootstrap branch `δ⁰ + δ²` on `I₃ = {0, 1, 2}`
(`QBP20260129.tex:229`). -/
noncomputable def xcubeBranch02 : BootstrapBranch 3 2 0 :=
  xcubeBranchOfPair 0 2

/-- Concrete `(3, 2, 0)` bootstrap branch `δ¹ + δ²` on `I₃ = {0, 1, 2}`
(`QBP20260129.tex:229`). -/
noncomputable def xcubeBranch12 : BootstrapBranch 3 2 0 :=
  xcubeBranchOfPair 1 2

private lemma delta_add_cancel_three (a b c : Fin 3) :
    (delta 3 a + delta 3 b) + (delta 3 a + delta 3 c) = delta 3 b + delta 3 c := by
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  calc
    (delta 3 a + delta 3 b) + (delta 3 a + delta 3 c)
        = (delta 3 a + delta 3 a) + (delta 3 b + delta 3 c) := by abel
    _ = ((1 + 1 : ZMod 2) • delta 3 a) + (delta 3 b + delta 3 c) := by
        rw [add_smul, one_smul]
    _ = delta 3 b + delta 3 c := by rw [h2, zero_smul, zero_add]

/-- Redundancy of `xcubeBranch12` relative to `{xcubeBranch01, xcubeBranch02}`
(`QBP20260129.tex:229`): `(δ⁰ + δ¹) + (δ⁰ + δ²) = δ¹ + δ²`, so `range (xcubeBranch12.branchMap C)`
is contained in `range (xcubeBranch01.branchMap C) ⊔ range (xcubeBranch02.branchMap C)`. -/
theorem xcubeBranch12_redundant {Bit Check : Fin 3 → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin 3, ClassicalCode (Bit i) (Check i)) :
    LinearMap.range (xcubeBranch12.branchMap C) ≤
      ⨆ l : Bool, LinearMap.range ((cond l xcubeBranch01 xcubeBranch02).branchMap C) := by
  refine qbp_branch_redundant_same_support C (fun l ↦ cond l xcubeBranch01 xcubeBranch02)
    xcubeBranch12 ?_
  have h01 : xcubeBranch01.poly ∈ Submodule.span (ZMod 2)
      {ξ : PolyAlg 3 | ∃ l : Bool,
        (cond l xcubeBranch01 xcubeBranch02).support = xcubeBranch12.support ∧
          (cond l xcubeBranch01 xcubeBranch02).poly = ξ} :=
    Submodule.subset_span ⟨true, rfl, rfl⟩
  have h02 : xcubeBranch02.poly ∈ Submodule.span (ZMod 2)
      {ξ : PolyAlg 3 | ∃ l : Bool,
        (cond l xcubeBranch01 xcubeBranch02).support = xcubeBranch12.support ∧
          (cond l xcubeBranch01 xcubeBranch02).poly = ξ} :=
    Submodule.subset_span ⟨false, rfl, rfl⟩
  have heq : xcubeBranch01.poly + xcubeBranch02.poly = xcubeBranch12.poly :=
    delta_add_cancel_three 0 1 2
  simpa [heq] using Submodule.add_mem _ h01 h02

end DependencyWitness

end Papers.arxiv_2601_22363
