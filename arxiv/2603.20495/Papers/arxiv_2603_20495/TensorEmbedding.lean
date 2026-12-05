module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Chapman, Ilan Levin, "Central Products
   of Cayley-Dickson Loops", arXiv:2603.20495, https://arxiv.org/abs/2603.20495v3, DOI:
   https://doi.org/10.46298/jonas.17802. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Papers.arxiv_2603_20495.CentralProduct

/-!
# Tensor-Product Embedding and Generation of Central Products

This module formalizes the tensor-product subloop characterization of central products of
Cayley–Dickson loops from Section 2 (`jonas18583.tex`, §2, L47) of Adam Chapman and Ilan Levin,
*"Central Products of Cayley-Dickson Loops"* (`arXiv:2603.20495v3`, *Journal of Non-Associative
Structures* 1(1), 2026):

- The canonical `F`-bilinear componentwise multiplication `tensorMulBilin` on the `m`-fold tensor
  product `⨂[F] r : Fin m, Tower F n (fieldParams (γ r))` of the `n`-fold Cayley–Dickson algebras
  `A_r = (γ_{r, 1}, …, γ_{r, n})_F`.
- The injective multiplicative embedding `CentralProduct.toPiTensorProduct` mapping
  `D_1 ∗ ⋯ ∗ D_m` into `A_1 ⊗_F ⋯ ⊗_F A_m`, taking `Z` to scalar multiples of `1 ⊗ ⋯ ⊗ 1` and each
  factor `D_r` (and its generators `ℓ_{r, k}`) to the corresponding pure tensors.
- `CentralProduct.subloopClosure_center_union_generators`: `D_1 ∗ ⋯ ∗ D_m` is generated as a
  multiplicative subloop by `Z` together with the generators of the factor algebras `A_1, …, A_m`.
-/

public section

namespace Papers.arxiv_2603_20495

open PaperLib.CayleyDickson

namespace CentralProduct

section TensorProduct

/-- The `r`-th `n`-fold Cayley–Dickson algebra `A_r = (γ_{r, 1}, …, γ_{r, n})_F` over `F`
(`jonas18583.tex`, §2, L47). -/
abbrev FactorTower (F : Type*) [Field F] {m n : ℕ} {Z : Subgroup Fˣ}
    (γ : Fin m → Fin n → Z) (r : Fin m) : Type _ :=
  Tower F n (CayleyDicksonLoop.fieldParams (γ r))

/-- The `m`-fold tensor product `A_1 ⊗_F ⋯ ⊗_F A_m` of the Cayley–Dickson algebras over `F`
(`jonas18583.tex`, §2, L47). -/
abbrev TensorTower (F : Type*) [Field F] {m n : ℕ} {Z : Subgroup Fˣ}
    (γ : Fin m → Fin n → Z) : Type _ :=
  PiTensorProduct F (FactorTower F γ)

/-- The canonical identity element `1 ⊗ ⋯ ⊗ 1` of `A_1 ⊗_F ⋯ ⊗_F A_m`. -/
noncomputable def tensorOne (F : Type*) [Field F] {m n : ℕ} {Z : Subgroup Fˣ}
    (γ : Fin m → Fin n → Z) : TensorTower F γ :=
  PiTensorProduct.tprod F (fun _ : Fin m ↦ (1 : FactorTower F γ _))

/-- The canonical tensor-product basis of `A_1 ⊗_F ⋯ ⊗_F A_m` induced by the Cayley–Dickson bases
`Tower.basis` of the factor algebras `A_r`. -/
noncomputable def tensorBasis (F : Type*) [Field F] {m n : ℕ} {Z : Subgroup Fˣ}
    (γ : Fin m → Fin n → Z) :
    Module.Basis (Fin m → Fin (2 ^ n)) F (TensorTower F γ) :=
  Basis.piTensorProduct
    (fun r : Fin m ↦ Tower.basis F (CayleyDicksonLoop.fieldParams (γ r)))

variable {F : Type*} [Field F] {m n : ℕ} {Z : Subgroup Fˣ} {hneg : (-1 : Fˣ) ∈ Z}
  {γ : Fin m → Fin n → Z}

private noncomputable def tensorMulRightAux (x : ∀ r : Fin m, FactorTower F γ r) :
    (∀ r : Fin m, FactorTower F γ r) →ₘₗ[F] TensorTower F γ where
  toFun y := PiTensorProduct.tprod F (fun r ↦ x r * y r)
  map_update_add' y r a b := by
    have hfun : (fun s ↦ x s * Function.update y r (a + b) s) =
        Function.update (fun s ↦ x s * y s) r (x r * a + x r * b) := by
      funext s
      by_cases hsr : s = r
      · subst hsr
        simp [mul_add]
      · simp [hsr]
    have h1 : Function.update (fun s ↦ x s * y s) r (x r * a) =
        (fun s ↦ x s * Function.update y r a s) := by
      funext s
      by_cases hsr : s = r
      · subst hsr; simp
      · simp [hsr]
    have h2 : Function.update (fun s ↦ x s * y s) r (x r * b) =
        (fun s ↦ x s * Function.update y r b s) := by
      funext s
      by_cases hsr : s = r
      · subst hsr; simp
      · simp [hsr]
    rw [hfun, (PiTensorProduct.tprod F).map_update_add, h1, h2]
  map_update_smul' y r c a := by
    have hfun : (fun s ↦ x s * Function.update y r (c • a) s) =
        Function.update (fun s ↦ x s * y s) r (c • (x r * a)) := by
      funext s
      by_cases hsr : s = r
      · subst hsr
        simp [mul_smul_comm]
      · simp [hsr]
    have h1 : Function.update (fun s ↦ x s * y s) r (x r * a) =
        (fun s ↦ x s * Function.update y r a s) := by
      funext s
      by_cases hsr : s = r
      · subst hsr; simp
      · simp [hsr]
    rw [hfun, (PiTensorProduct.tprod F).map_update_smul, h1]

private noncomputable def tensorMulLeftAux :
    (∀ r : Fin m, FactorTower F γ r) →ₘₗ[F] TensorTower F γ →ₗ[F] TensorTower F γ where
  toFun x := PiTensorProduct.lift (tensorMulRightAux x)
  map_update_add' x r a b := by
    apply PiTensorProduct.ext
    ext y
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply, PiTensorProduct.lift.tprod,
      tensorMulRightAux, MultilinearMap.coe_mk]
    have hfun : (fun s ↦ Function.update x r (a + b) s * y s) =
        Function.update (fun s ↦ x s * y s) r (a * y r + b * y r) := by
      funext s
      by_cases hsr : s = r
      · subst hsr
        simp [add_mul]
      · simp [hsr]
    have h1 : Function.update (fun s ↦ x s * y s) r (a * y r) =
        (fun s ↦ Function.update x r a s * y s) := by
      funext s
      by_cases hsr : s = r
      · subst hsr; simp
      · simp [hsr]
    have h2 : Function.update (fun s ↦ x s * y s) r (b * y r) =
        (fun s ↦ Function.update x r b s * y s) := by
      funext s
      by_cases hsr : s = r
      · subst hsr; simp
      · simp [hsr]
    rw [hfun, (PiTensorProduct.tprod F).map_update_add, h1, h2]
  map_update_smul' x r c a := by
    apply PiTensorProduct.ext
    ext y
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, PiTensorProduct.lift.tprod,
      tensorMulRightAux, MultilinearMap.coe_mk]
    have hfun : (fun s ↦ Function.update x r (c • a) s * y s) =
        Function.update (fun s ↦ x s * y s) r (c • (a * y r)) := by
      funext s
      by_cases hsr : s = r
      · subst hsr
        simp [smul_mul_assoc]
      · simp [hsr]
    have h1 : Function.update (fun s ↦ x s * y s) r (a * y r) =
        (fun s ↦ Function.update x r a s * y s) := by
      funext s
      by_cases hsr : s = r
      · subst hsr; simp
      · simp [hsr]
    rw [hfun, (PiTensorProduct.tprod F).map_update_smul, h1]

/-- The canonical `F`-bilinear componentwise algebra multiplication on
`A_1 ⊗_F ⋯ ⊗_F A_m`, uniquely characterized on pure tensors by
`(⨂_r x_r) · (⨂_r y_r) = ⨂_r (x_r * y_r)` (`jonas18583.tex`, §2, L47). -/
noncomputable def tensorMulBilin :
    TensorTower F γ →ₗ[F] TensorTower F γ →ₗ[F] TensorTower F γ :=
  PiTensorProduct.lift tensorMulLeftAux

@[simp]
theorem tensorMulBilin_tprod (x y : ∀ r : Fin m, FactorTower F γ r) :
    tensorMulBilin (PiTensorProduct.tprod F x) (PiTensorProduct.tprod F y) =
      PiTensorProduct.tprod F (fun r ↦ x r * y r) := by
  simp [tensorMulBilin, tensorMulLeftAux, tensorMulRightAux]

@[simp]
theorem tensorBasis_apply (u : Fin m → Fin (2 ^ n)) :
    tensorBasis F γ u =
      PiTensorProduct.tprod F (fun r ↦ Tower.basis F (CayleyDicksonLoop.fieldParams (γ r)) (u r)) :=
  Basis.piTensorProduct_apply _ u

/-- Canonical embedding of the central product `D_1 ∗ ⋯ ∗ D_m` into the tensor product
`A_1 ⊗_F ⋯ ⊗_F A_m` of the `n`-fold Cayley–Dickson algebras (`jonas18583.tex`, §2, L47). -/
noncomputable def toPiTensorProduct (x : CentralProduct F m n Z hneg γ) : TensorTower F γ :=
  (((x.coeff : Z) : Fˣ) : F) • tensorBasis F γ x.idx

@[simp]
theorem toPiTensorProduct_one :
    toPiTensorProduct (1 : CentralProduct F m n Z hneg γ) = tensorOne F γ := by
  simp [toPiTensorProduct, tensorBasis_apply, tensorOne, Tower.basis_zero]

@[simp]
theorem toPiTensorProduct_mul (x y : CentralProduct F m n Z hneg γ) :
    toPiTensorProduct (x * y) =
      tensorMulBilin (toPiTensorProduct x) (toPiTensorProduct y) := by
  simp only [toPiTensorProduct, tensorBasis_apply, map_smul, LinearMap.smul_apply,
    tensorMulBilin_tprod]
  have hmul : (fun r : Fin m ↦
      Tower.basis F (CayleyDicksonLoop.fieldParams (γ r)) (x.idx r) *
        Tower.basis F (CayleyDicksonLoop.fieldParams (γ r)) (y.idx r)) =
      (fun r : Fin m ↦
        Tower.basisMulCoeff (CayleyDicksonLoop.fieldParams (γ r)) (x.idx r).val (y.idx r).val •
          Tower.basis F (CayleyDicksonLoop.fieldParams (γ r)) (xorIdx x.idx y.idx r)) := by
    funext r
    have hxor :
        (⟨(x.idx r).val ^^^ (y.idx r).val, Nat.xor_lt_two_pow (x.idx r).isLt (y.idx r).isLt⟩ :
          Fin (2 ^ n)) = xorIdx x.idx y.idx r :=
      Fin.ext (xorIdx_apply_val x.idx y.idx r).symm
    rw [← hxor]
    exact Tower.basis_mul (CayleyDicksonLoop.fieldParams (γ r)) (x.idx r) (y.idx r)
  rw [hmul, (PiTensorProduct.tprod F).map_smul_univ, smul_smul, smul_smul]
  congr 1
  simp only [mul_coeff, Subgroup.coe_mul, Units.val_mul, prodMulCoeff_def]
  have hprod :
      ((((∏ r : Fin m, loopMulCoeff hneg (γ r) (x.idx r).val (y.idx r).val : Z) : Fˣ) : F)) =
        ∏ r : Fin m, (((loopMulCoeff hneg (γ r) (x.idx r).val (y.idx r).val : Z) : Fˣ) : F) :=
    map_prod ((Units.coeHom F).comp Z.subtype) _ _
  have hcoeff :
      (∏ r : Fin m, (((loopMulCoeff hneg (γ r) (x.idx r).val (y.idx r).val : Z) : Fˣ) : F)) =
        ∏ r : Fin m,
          Tower.basisMulCoeff (CayleyDicksonLoop.fieldParams (γ r))
            (x.idx r).val (y.idx r).val := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hfp :
        (fun k : Fin n ↦ (((γ r k : Z) : Fˣ) : F)) = CayleyDicksonLoop.fieldParams (γ r) := by
      funext k
      exact (CayleyDicksonLoop.fieldParams_apply (γ r) k).symm
    rw [← hfp]
    exact coe_loopMulCoeff hneg (γ r) (x.idx r).val (y.idx r).val
  rw [hprod, hcoeff]
  simp only [RingHom.id_apply]
  ring

/-- `toPiTensorProduct` is injective: `D_1 ∗ ⋯ ∗ D_m` embeds faithfully as a multiplicative subset
of `A_1 ⊗_F ⋯ ⊗_F A_m` (`jonas18583.tex`, §2, L47). -/
theorem toPiTensorProduct_injective :
    Function.Injective
      (toPiTensorProduct (F := F) (m := m) (n := n) (Z := Z) (hneg := hneg) (γ := γ)) := by
  intro x y hxy
  have hrepr := congrArg (fun v ↦ (tensorBasis F γ).repr v x.idx) hxy
  simp only [toPiTensorProduct, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.single_apply, ↓reduceIte] at hrepr
  have hidx : x.idx = y.idx := by
    by_contra hne
    have hne' : y.idx ≠ x.idx := Ne.symm hne
    simp only [hne', ↓reduceIte] at hrepr
    exact Units.ne_zero (x.coeff : Fˣ) hrepr
  simp only [hidx, ↓reduceIte] at hrepr
  exact ext (Subtype.ext (Units.ext hrepr)) hidx

@[simp]
theorem toPiTensorProduct_centerEmbed (z : Z) :
    toPiTensorProduct (centerEmbed z : CentralProduct F m n Z hneg γ) =
      (((z : Z) : Fˣ) : F) • tensorOne F γ := by
  simp [toPiTensorProduct, tensorBasis_apply, tensorOne, Tower.basis_zero]

/-- On the `r`-th factor `D_r`, `toPiTensorProduct` places `CayleyDicksonLoop.toTower a` in tensor
slot `r` and `1` in every other slot `s ≠ r` (`jonas18583.tex`, §2, L47). -/
theorem toPiTensorProduct_factorEmbed (r : Fin m) (a : CayleyDicksonLoop F n Z hneg (γ r)) :
    toPiTensorProduct (factorEmbed r a : CentralProduct F m n Z hneg γ) =
      PiTensorProduct.tprod F (fun s : Fin m ↦
        if h : s = r then h ▸ CayleyDicksonLoop.toTower a else 1) := by
  have hupd : (fun s : Fin m ↦ if h : s = r then h ▸ CayleyDicksonLoop.toTower a else 1) =
      Function.update
        (fun s : Fin m ↦ Tower.basis F (CayleyDicksonLoop.fieldParams (γ s)) (singleIdx r a.idx s))
        r ((((a.coeff : Z) : Fˣ) : F) •
          Tower.basis F (CayleyDicksonLoop.fieldParams (γ r)) (singleIdx r a.idx r)) := by
    funext s
    by_cases hsr : s = r
    · subst hsr
      simp [CayleyDicksonLoop.toTower_def]
    · simp [hsr, Tower.basis_zero]
  rw [hupd, (PiTensorProduct.tprod F).map_update_smul, Function.update_eq_self]
  simp [toPiTensorProduct, tensorBasis_apply]

/-- On a factor generator `ℓ_{r, k} = factorEmbed r (CayleyDicksonLoop.generator k)`,
`toPiTensorProduct` places the basis element of index `2^k` in tensor slot `r` and `1` in every
other slot `s ≠ r` (`jonas18583.tex`, §2, L47). -/
@[simp]
theorem toPiTensorProduct_factorEmbed_generator (r : Fin m) (k : Fin n) :
    toPiTensorProduct
        (factorEmbed r (CayleyDicksonLoop.generator k) : CentralProduct F m n Z hneg γ) =
      PiTensorProduct.tprod F (fun s ↦
        if s = r then
          Tower.basis F (CayleyDicksonLoop.fieldParams (γ s))
            ⟨2 ^ k.val, Nat.pow_lt_pow_right (by decide) k.isLt⟩
        else 1) := by
  rw [toPiTensorProduct_factorEmbed]
  congr 1
  funext s
  by_cases h : s = r
  · subst h
    simp
  · simp [h]

private def factorPrefixProd (u : Fin m → Fin (2 ^ n)) :
    ∀ (k : ℕ), k ≤ m → CentralProduct F m n Z hneg γ
  | 0, _ => 1
  | k + 1, hkm =>
    factorPrefixProd u k (Nat.le_of_succ_le hkm) *
      factorEmbed ⟨k, hkm⟩ ⟨1, u ⟨k, hkm⟩⟩

private lemma factorPrefixProd_idx (u : Fin m → Fin (2 ^ n)) :
    ∀ (k : ℕ) (hkm : k ≤ m) (r : Fin m),
      (factorPrefixProd (F := F) (m := m) (n := n) (Z := Z) (hneg := hneg) (γ := γ) u k hkm).idx
        r = if r.val < k then u r else 0
  | 0, _, r => by simp [factorPrefixProd]
  | k + 1, hkm, r => by
    dsimp only [factorPrefixProd]
    have ih := factorPrefixProd_idx u k (Nat.le_of_succ_le hkm) r
    rw [mul_idx]
    by_cases hrk : r = ⟨k, hkm⟩
    · subst hrk
      have hlt : ¬ (k < k) := Nat.lt_irrefl k
      have hlt' : k < k + 1 := Nat.lt_succ_self k
      simp only [hlt, ↓reduceIte] at ih
      simp only [hlt', ↓reduceIte]
      apply Fin.ext
      simp [xorIdx_apply_val, ih]
    · have hrval : r.val ≠ k := fun h ↦ hrk (Fin.ext h)
      have hlt_iff : r.val < k + 1 ↔ r.val < k := by omega
      apply Fin.ext
      simp [xorIdx_apply_val, ih, hrk, hlt_iff]

/-- Every element of `CentralProduct F m n Z hneg γ` lies in the subloop generated by the central
subgroup `Z` and the Cayley–Dickson generators `ℓ_{r, k}` of the `m` factors `D_1, …, D_m`
(`jonas18583.tex`, §2, L47). Combined with `toPiTensorProduct_mul` and
`toPiTensorProduct_injective`, this identifies `D_1 ∗ ⋯ ∗ D_m` with the multiplicative subloop of
`A_1 ⊗_F ⋯ ⊗_F A_m` generated by `Z` and the generators of `A_1, …, A_m`. -/
theorem subloopClosure_center_union_generators :
    Loop.subloopClosure
        (Set.range (centerEmbed (F := F) (m := m) (n := n) (Z := Z) (hneg := hneg) (γ := γ)) ∪
          ⋃ r : Fin m, Set.range fun k : Fin n ↦
            factorEmbed (F := F) (m := m) (n := n) (Z := Z) (hneg := hneg) (γ := γ) r
              (CayleyDicksonLoop.generator k)) =
      Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  set S : Set (CentralProduct F m n Z hneg γ) :=
    Loop.subloopClosure
      (Set.range centerEmbed ∪
        ⋃ r : Fin m, Set.range fun k : Fin n ↦ factorEmbed r (CayleyDicksonLoop.generator k))
  have hS : Loop.IsSubloop S := Loop.isSubloop_subloopClosure _
  have hsub :
      (Set.range centerEmbed ∪
        ⋃ r : Fin m, Set.range fun k : Fin n ↦ factorEmbed r (CayleyDicksonLoop.generator k)) ⊆ S :=
    Loop.subset_subloopClosure _
  have hcenter : ∀ z : Z, centerEmbed z ∈ S := fun z ↦ hsub (Or.inl ⟨z, rfl⟩)
  have hfactor : ∀ (r : Fin m) (a : CayleyDicksonLoop F n Z hneg (γ r)), factorEmbed r a ∈ S := by
    intro r a
    let Sr : Set (CayleyDicksonLoop F n Z hneg (γ r)) := factorEmbed r ⁻¹' S
    have hSr : Loop.IsSubloop Sr := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · change factorEmbed r 1 ∈ S
        rw [map_one]
        exact hS.one_mem
      · intro u v hu hv
        change factorEmbed r (u * v) ∈ S
        rw [map_mul]
        exact hS.mul_mem hu hv
      · intro u v hu hv
        change factorEmbed r (Quasigroup.ldiv u v) ∈ S
        have hldiv : factorEmbed r (Quasigroup.ldiv u v) =
            Quasigroup.ldiv (factorEmbed r u) (factorEmbed r v) := by
          rw [Quasigroup.eq_ldiv_iff, ← map_mul, Quasigroup.mul_ldiv_cancel]
        rw [hldiv]
        exact hS.ldiv_mem hu hv
      · intro u v hu hv
        change factorEmbed r (Quasigroup.rdiv u v) ∈ S
        have hrdiv : factorEmbed r (Quasigroup.rdiv u v) =
            Quasigroup.rdiv (factorEmbed r u) (factorEmbed r v) := by
          rw [Quasigroup.eq_rdiv_iff, ← map_mul, Quasigroup.rdiv_mul_cancel]
        rw [hrdiv]
        exact hS.rdiv_mem hu hv
    have hSr_gen :
        (Set.range (CayleyDicksonLoop.scalarEmbed (F := F) (n := n) (Z := Z) (hneg := hneg)
            (γ := γ r)) ∪
          Set.range (CayleyDicksonLoop.generator (F := F) (n := n) (Z := Z) (hneg := hneg)
            (γ := γ r))) ⊆ Sr := by
      rintro w (⟨z, rfl⟩ | ⟨k, rfl⟩)
      · change factorEmbed r (CayleyDicksonLoop.scalarEmbed z) ∈ S
        have heq : factorEmbed r (CayleyDicksonLoop.scalarEmbed z) =
            (centerEmbed z : CentralProduct F m n Z hneg γ) := by
          apply ext
          · simp
          · simp
        rw [heq]
        exact hcenter z
      · change factorEmbed r (CayleyDicksonLoop.generator k) ∈ S
        exact hsub (Or.inr (Set.mem_iUnion.mpr ⟨r, ⟨k, rfl⟩⟩))
    have huniv : Loop.subloopClosure
        (Set.range (CayleyDicksonLoop.scalarEmbed (F := F) (n := n) (Z := Z) (hneg := hneg)
            (γ := γ r)) ∪
          Set.range (CayleyDicksonLoop.generator (F := F) (n := n) (Z := Z) (hneg := hneg)
            (γ := γ r))) ⊆ Sr :=
      Loop.subloopClosure_minimal hSr hSr_gen
    rw [CayleyDicksonLoop.subloopClosure_scalars_union_generators] at huniv
    exact huniv (Set.mem_univ a)
  have hprefix : ∀ (k : ℕ) (hkm : k ≤ m), factorPrefixProd x.idx k hkm ∈ S := by
    intro k
    induction k with
    | zero => exact fun _ ↦ hS.one_mem
    | succ k ih =>
      intro hkm
      exact hS.mul_mem (ih (Nat.le_of_succ_le hkm)) (hfactor ⟨k, hkm⟩ ⟨1, x.idx ⟨k, hkm⟩⟩)
  set g := factorPrefixProd (F := F) (m := m) (n := n) (Z := Z) (hneg := hneg) (γ := γ)
    x.idx m le_rfl
  have hgS : g ∈ S := hprefix m le_rfl
  have hg_idx : g.idx = x.idx := by
    funext r
    simpa [g, r.isLt] using factorPrefixProd_idx (F := F) (m := m) (n := n) (Z := Z) (hneg := hneg)
      (γ := γ) x.idx m le_rfl r
  have hscale : centerEmbed (x.coeff * g.coeff⁻¹) * g = x := by
    apply ext
    · rw [mul_coeff, centerEmbed_coeff, centerEmbed_idx, prodMulCoeff_zero_left, mul_one,
        inv_mul_cancel_right]
    · rw [mul_idx, centerEmbed_idx, xorIdx_zero_left, hg_idx]
  rw [← hscale]
  exact hS.mul_mem (hcenter (x.coeff * g.coeff⁻¹)) hgS

end TensorProduct

end CentralProduct

end Papers.arxiv_2603_20495
