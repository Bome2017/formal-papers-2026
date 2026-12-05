module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chencheng Zhang, "A note on inverse limits
   of injective modules", arXiv:2609.36089, https://arxiv.org/abs/2609.36089. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_36089/README.md.
-/

public import Papers.arxiv_2609_36089.DedekindSpectrum

import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Componentwise Module and Spectrum Decomposition over Binary Ring Products

Following Section 3.3 (`inverse_limits_note.tex:L528-537`) of Chencheng Zhang, *A note on inverse
limits of injective modules* (`arXiv:2609.36089`), this module establishes the Peirce componentwise
equivalence of modules, ideals, flatness, cotorsion, countable surjective inverse limits of
injectives (`𝓛`), direct summands (`𝓒`), and prime spectra across binary products `R₁ × R₂` of
commutative rings.

## Main declarations

- `Papers.arxiv_2609_36089.prod_forall_projective_ideal_iff`
- `Papers.arxiv_2609_36089.prod_isNoetherianRing_iff`
- `Papers.arxiv_2609_36089.prod_classC_eq_cotorsion_iff`
- `Papers.arxiv_2609_36089.prod_stabilization`
- `Papers.arxiv_2609_36089.primeSpectrumProdEquiv`
- `Papers.arxiv_2609_36089.prod_card_primeSpectrum_le_aleph0_iff`
-/

public section

noncomputable section

namespace Papers.arxiv_2609_36089

open scoped Cardinal

universe u

section BinaryProductTransport

@[ext]
private structure ProdMod (R₁ R₂ M₁ M₂ : Type u) where
  fst : M₁
  snd : M₂

@[reducible]
private instance instAddCommGroupProdMod {R₁ R₂ M₁ M₂ : Type u}
    [AddCommGroup M₁] [AddCommGroup M₂] : AddCommGroup (ProdMod R₁ R₂ M₁ M₂) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc _ _ _ := ProdMod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ProdMod.ext (zero_add _) (zero_add _)
  add_zero _ := ProdMod.ext (add_zero _) (add_zero _)
  nsmul_zero _ := ProdMod.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := ProdMod.ext (succ_nsmul x.fst n) (succ_nsmul x.snd n)
  sub_eq_add_neg _ _ := ProdMod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul_zero' x := ProdMod.ext (zero_zsmul x.fst) (zero_zsmul x.snd)
  zsmul_succ' n x :=
    ProdMod.ext (SubNegMonoid.zsmul_succ' n x.fst) (SubNegMonoid.zsmul_succ' n x.snd)
  zsmul_neg' n x :=
    ProdMod.ext (SubNegMonoid.zsmul_neg' n x.fst) (SubNegMonoid.zsmul_neg' n x.snd)
  neg_add_cancel _ := ProdMod.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := ProdMod.ext (add_comm _ _) (add_comm _ _)

@[reducible]
private instance instModuleProdMod {R₁ R₂ M₁ M₂ : Type u} [CommRing R₁] [CommRing R₂]
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂] :
    Module (R₁ × R₂) (ProdMod R₁ R₂ M₁ M₂) where
  smul r x := ⟨r.1 • x.fst, r.2 • x.snd⟩
  one_smul x := ProdMod.ext (one_smul R₁ x.fst) (one_smul R₂ x.snd)
  mul_smul r s x := ProdMod.ext (mul_smul r.1 s.1 x.fst) (mul_smul r.2 s.2 x.snd)
  smul_zero r := ProdMod.ext (smul_zero r.1) (smul_zero r.2)
  smul_add r x y := ProdMod.ext (smul_add r.1 x.fst y.fst) (smul_add r.2 x.snd y.snd)
  add_smul r s x := ProdMod.ext (add_smul r.1 s.1 x.fst) (add_smul r.2 s.2 x.snd)
  zero_smul x := ProdMod.ext (zero_smul R₁ x.fst) (zero_smul R₂ x.snd)

private def prodModMap {R₁ R₂ A₁ A₂ B₁ B₂ : Type u} [CommRing R₁] [CommRing R₂]
    [AddCommGroup A₁] [Module R₁ A₁] [AddCommGroup A₂] [Module R₂ A₂]
    [AddCommGroup B₁] [Module R₁ B₁] [AddCommGroup B₂] [Module R₂ B₂]
    (f₁ : A₁ →ₗ[R₁] B₁) (f₂ : A₂ →ₗ[R₂] B₂) :
    ProdMod R₁ R₂ A₁ A₂ →ₗ[R₁ × R₂] ProdMod R₁ R₂ B₁ B₂ where
  toFun x := ⟨f₁ x.fst, f₂ x.snd⟩
  map_add' x y := ProdMod.ext (map_add f₁ x.fst y.fst) (map_add f₂ x.snd y.snd)
  map_smul' r x := ProdMod.ext (map_smul f₁ r.1 x.fst) (map_smul f₂ r.2 x.snd)

private def prodModFstHom {R₁ R₂ A₁ A₂ B₁ B₂ : Type u} [CommRing R₁] [CommRing R₂]
    [AddCommGroup A₁] [Module R₁ A₁] [AddCommGroup A₂] [Module R₂ A₂]
    [AddCommGroup B₁] [Module R₁ B₁] [AddCommGroup B₂] [Module R₂ B₂]
    (f : ProdMod R₁ R₂ A₁ A₂ →ₗ[R₁ × R₂] ProdMod R₁ R₂ B₁ B₂) : A₁ →ₗ[R₁] B₁ where
  toFun a₁ := (f ⟨a₁, 0⟩).fst
  map_add' x y := by
    have h := congrArg ProdMod.fst (map_add f ⟨x, 0⟩ ⟨y, 0⟩)
    change (f ⟨x + y, 0 + 0⟩).fst = (f ⟨x, 0⟩).fst + (f ⟨y, 0⟩).fst at h
    rwa [add_zero] at h
  map_smul' r₁ x := by
    have h := congrArg ProdMod.fst (map_smul f (r₁, 0) ⟨x, 0⟩)
    change (f ⟨r₁ • x, (0 : R₂) • 0⟩).fst = r₁ • (f ⟨x, 0⟩).fst at h
    rwa [smul_zero] at h

private def prodModSndHom {R₁ R₂ A₁ A₂ B₁ B₂ : Type u} [CommRing R₁] [CommRing R₂]
    [AddCommGroup A₁] [Module R₁ A₁] [AddCommGroup A₂] [Module R₂ A₂]
    [AddCommGroup B₁] [Module R₁ B₁] [AddCommGroup B₂] [Module R₂ B₂]
    (f : ProdMod R₁ R₂ A₁ A₂ →ₗ[R₁ × R₂] ProdMod R₁ R₂ B₁ B₂) : A₂ →ₗ[R₂] B₂ where
  toFun a₂ := (f ⟨0, a₂⟩).snd
  map_add' x y := by
    have h := congrArg ProdMod.snd (map_add f ⟨0, x⟩ ⟨0, y⟩)
    change (f ⟨0 + 0, x + y⟩).snd = (f ⟨0, x⟩).snd + (f ⟨0, y⟩).snd at h
    rwa [add_zero] at h
  map_smul' r₂ x := by
    have h := congrArg ProdMod.snd (map_smul f (0, r₂) ⟨0, x⟩)
    change (f ⟨(0 : R₁) • 0, r₂ • x⟩).snd = r₂ • (f ⟨0, x⟩).snd at h
    rwa [smul_zero] at h

private theorem prodModMap_fst_snd {R₁ R₂ A₁ A₂ B₁ B₂ : Type u} [CommRing R₁] [CommRing R₂]
    [AddCommGroup A₁] [Module R₁ A₁] [AddCommGroup A₂] [Module R₂ A₂]
    [AddCommGroup B₁] [Module R₁ B₁] [AddCommGroup B₂] [Module R₂ B₂]
    (f : ProdMod R₁ R₂ A₁ A₂ →ₗ[R₁ × R₂] ProdMod R₁ R₂ B₁ B₂) :
    prodModMap (prodModFstHom f) (prodModSndHom f) = f := by
  apply LinearMap.ext
  intro x
  have hsplit : x = (⟨x.fst, 0⟩ : ProdMod R₁ R₂ A₁ A₂) + ⟨0, x.snd⟩ :=
    ProdMod.ext (add_zero x.fst).symm (zero_add x.snd).symm
  have h10 : (f ⟨0, x.snd⟩).fst = 0 := by
    have h := congrArg ProdMod.fst (map_smul f (0, 1) ⟨0, x.snd⟩)
    change (f ⟨(0 : R₁) • 0, (1 : R₂) • x.snd⟩).fst = (0 : R₁) • (f ⟨0, x.snd⟩).fst at h
    rw [smul_zero, one_smul, zero_smul] at h
    exact h
  have h01 : (f ⟨x.fst, 0⟩).snd = 0 := by
    have h := congrArg ProdMod.snd (map_smul f (1, 0) ⟨x.fst, 0⟩)
    change (f ⟨(1 : R₁) • x.fst, (0 : R₂) • 0⟩).snd = (0 : R₂) • (f ⟨x.fst, 0⟩).snd at h
    rw [one_smul, smul_zero, zero_smul] at h
    exact h
  refine ProdMod.ext ?_ ?_
  · change (f ⟨x.fst, 0⟩).fst = (f x).fst
    nth_rw 2 [hsplit]
    rw [map_add]
    change (f ⟨x.fst, 0⟩).fst = (f ⟨x.fst, 0⟩).fst + (f ⟨0, x.snd⟩).fst
    rw [h10, add_zero]
  · change (f ⟨0, x.snd⟩).snd = (f x).snd
    nth_rw 2 [hsplit]
    rw [map_add]
    change (f ⟨0, x.snd⟩).snd = (f ⟨x.fst, 0⟩).snd + (f ⟨0, x.snd⟩).snd
    rw [h01, zero_add]

@[ext]
private structure Comp₁ (R₁ R₂ M : Type u) [CommRing R₁] [CommRing R₂]
    [AddCommGroup M] [Module (R₁ × R₂) M] where
  val : M
  prop : ((1 : R₁), (0 : R₂)) • val = val

@[reducible]
private instance instAddCommGroupComp₁ {R₁ R₂ M : Type u} [CommRing R₁] [CommRing R₂]
    [AddCommGroup M] [Module (R₁ × R₂) M] : AddCommGroup (Comp₁ R₁ R₂ M) where
  zero := ⟨0, smul_zero _⟩
  add x y := ⟨x.val + y.val, by rw [smul_add, x.prop, y.prop]⟩
  neg x := ⟨-x.val, by rw [smul_neg, x.prop]⟩
  sub x y := ⟨x.val - y.val, by rw [smul_sub, x.prop, y.prop]⟩
  nsmul n x := ⟨n • x.val, by rw [smul_comm, x.prop]⟩
  zsmul n x := ⟨n • x.val, by rw [smul_comm, x.prop]⟩
  add_assoc _ _ _ := Comp₁.ext (add_assoc _ _ _)
  zero_add _ := Comp₁.ext (zero_add _)
  add_zero _ := Comp₁.ext (add_zero _)
  nsmul_zero _ := Comp₁.ext (zero_nsmul _)
  nsmul_succ n x := Comp₁.ext (succ_nsmul x.val n)
  sub_eq_add_neg _ _ := Comp₁.ext (sub_eq_add_neg _ _)
  zsmul_zero' x := Comp₁.ext (zero_zsmul x.val)
  zsmul_succ' n x := Comp₁.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := Comp₁.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel _ := Comp₁.ext (neg_add_cancel _)
  add_comm _ _ := Comp₁.ext (add_comm _ _)

@[reducible]
private instance instModuleComp₁ {R₁ R₂ M : Type u} [CommRing R₁] [CommRing R₂]
    [AddCommGroup M] [Module (R₁ × R₂) M] : Module R₁ (Comp₁ R₁ R₂ M) where
  smul r₁ x := ⟨(r₁, 0) • x.val, by
    rw [← mul_smul]
    have hm : ((1 : R₁), (0 : R₂)) * (r₁, 0) = (r₁, 0) := Prod.ext (one_mul r₁) (zero_mul 0)
    rw [hm]⟩
  one_smul x := Comp₁.ext x.prop
  mul_smul r s x := Comp₁.ext (by
    change (r * s, (0 : R₂)) • x.val = (r, 0) • (s, 0) • x.val
    rw [← mul_smul]
    have hm : (r, (0 : R₂)) * (s, 0) = (r * s, 0) := Prod.ext rfl (zero_mul 0)
    rw [hm])
  smul_zero r := Comp₁.ext (smul_zero (r, (0 : R₂)))
  smul_add r x y := Comp₁.ext (smul_add (r, (0 : R₂)) x.val y.val)
  add_smul r s x := Comp₁.ext (by
    change (r + s, (0 : R₂)) • x.val = (r, 0) • x.val + (s, 0) • x.val
    have ha : (r + s, (0 : R₂)) = (r, 0) + (s, 0) := Prod.ext rfl (add_zero 0).symm
    rw [ha, add_smul])
  zero_smul x := Comp₁.ext (by
    change ((0 : R₁), (0 : R₂)) • x.val = 0
    exact zero_smul (R₁ × R₂) x.val)

@[ext]
private structure Comp₂ (R₁ R₂ M : Type u) [CommRing R₁] [CommRing R₂]
    [AddCommGroup M] [Module (R₁ × R₂) M] where
  val : M
  prop : ((0 : R₁), (1 : R₂)) • val = val

@[reducible]
private instance instAddCommGroupComp₂ {R₁ R₂ M : Type u} [CommRing R₁] [CommRing R₂]
    [AddCommGroup M] [Module (R₁ × R₂) M] : AddCommGroup (Comp₂ R₁ R₂ M) where
  zero := ⟨0, smul_zero _⟩
  add x y := ⟨x.val + y.val, by rw [smul_add, x.prop, y.prop]⟩
  neg x := ⟨-x.val, by rw [smul_neg, x.prop]⟩
  sub x y := ⟨x.val - y.val, by rw [smul_sub, x.prop, y.prop]⟩
  nsmul n x := ⟨n • x.val, by rw [smul_comm, x.prop]⟩
  zsmul n x := ⟨n • x.val, by rw [smul_comm, x.prop]⟩
  add_assoc _ _ _ := Comp₂.ext (add_assoc _ _ _)
  zero_add _ := Comp₂.ext (zero_add _)
  add_zero _ := Comp₂.ext (add_zero _)
  nsmul_zero _ := Comp₂.ext (zero_nsmul _)
  nsmul_succ n x := Comp₂.ext (succ_nsmul x.val n)
  sub_eq_add_neg _ _ := Comp₂.ext (sub_eq_add_neg _ _)
  zsmul_zero' x := Comp₂.ext (zero_zsmul x.val)
  zsmul_succ' n x := Comp₂.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := Comp₂.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel _ := Comp₂.ext (neg_add_cancel _)
  add_comm _ _ := Comp₂.ext (add_comm _ _)

@[reducible]
private instance instModuleComp₂ {R₁ R₂ M : Type u} [CommRing R₁] [CommRing R₂]
    [AddCommGroup M] [Module (R₁ × R₂) M] : Module R₂ (Comp₂ R₁ R₂ M) where
  smul r₂ x := ⟨(0, r₂) • x.val, by
    rw [← mul_smul]
    have hm : ((0 : R₁), (1 : R₂)) * (0, r₂) = (0, r₂) := Prod.ext (zero_mul 0) (one_mul r₂)
    rw [hm]⟩
  one_smul x := Comp₂.ext x.prop
  mul_smul r s x := Comp₂.ext (by
    change ((0 : R₁), r * s) • x.val = (0, r) • (0, s) • x.val
    rw [← mul_smul]
    have hm : ((0 : R₁), r) * (0, s) = (0, r * s) := Prod.ext (zero_mul 0) rfl
    rw [hm])
  smul_zero r := Comp₂.ext (smul_zero ((0 : R₁), r))
  smul_add r x y := Comp₂.ext (smul_add ((0 : R₁), r) x.val y.val)
  add_smul r s x := Comp₂.ext (by
    change ((0 : R₁), r + s) • x.val = (0, r) • x.val + (0, s) • x.val
    have ha : ((0 : R₁), r + s) = (0, r) + (0, s) := Prod.ext (add_zero 0).symm rfl
    rw [ha, add_smul])
  zero_smul x := Comp₂.ext (by
    change ((0 : R₁), (0 : R₂)) • x.val = 0
    exact zero_smul (R₁ × R₂) x.val)

private def peirceEquiv {R₁ R₂ M : Type u} [CommRing R₁] [CommRing R₂]
    [AddCommGroup M] [Module (R₁ × R₂) M] :
    M ≃ₗ[R₁ × R₂] ProdMod R₁ R₂ (Comp₁ R₁ R₂ M) (Comp₂ R₁ R₂ M) where
  toFun m :=
    ⟨⟨((1 : R₁), (0 : R₂)) • m, by
        rw [← mul_smul]
        have hm : ((1 : R₁), (0 : R₂)) * (1, 0) = (1, 0) := Prod.ext (one_mul 1) (zero_mul 0)
        rw [hm]⟩,
     ⟨((0 : R₁), (1 : R₂)) • m, by
        rw [← mul_smul]
        have hm : ((0 : R₁), (1 : R₂)) * (0, 1) = (0, 1) := Prod.ext (zero_mul 0) (one_mul 1)
        rw [hm]⟩⟩
  invFun z := z.fst.val + z.snd.val
  map_add' m₁ m₂ := ProdMod.ext (Comp₁.ext (smul_add _ m₁ m₂)) (Comp₂.ext (smul_add _ m₁ m₂))
  map_smul' r m := ProdMod.ext
    (Comp₁.ext (by
      change ((1 : R₁), (0 : R₂)) • (r • m) = (r.1, 0) • (((1 : R₁), (0 : R₂)) • m)
      rw [← mul_smul, ← mul_smul]
      have hm : ((1 : R₁), (0 : R₂)) * r = (r.1, 0) * (1, 0) :=
        Prod.ext ((one_mul r.1).trans (mul_one r.1).symm) ((zero_mul r.2).trans (zero_mul 0).symm)
      rw [hm]))
    (Comp₂.ext (by
      change ((0 : R₁), (1 : R₂)) • (r • m) = (0, r.2) • (((0 : R₁), (1 : R₂)) • m)
      rw [← mul_smul, ← mul_smul]
      have hm : ((0 : R₁), (1 : R₂)) * r = (0, r.2) * (0, 1) :=
        Prod.ext ((zero_mul r.1).trans (zero_mul 0).symm) ((one_mul r.2).trans (mul_one r.2).symm)
      rw [hm]))
  left_inv m := by
    change ((1 : R₁), (0 : R₂)) • m + ((0 : R₁), (1 : R₂)) • m = m
    rw [← add_smul]
    have h1 : ((1 : R₁), (0 : R₂)) + (0, 1) = 1 := Prod.ext (add_zero 1) (zero_add 1)
    rw [h1, one_smul]
  right_inv z := ProdMod.ext
    (Comp₁.ext (by
      change ((1 : R₁), (0 : R₂)) • (z.fst.val + z.snd.val) = z.fst.val
      rw [smul_add, z.fst.prop, ← z.snd.prop, ← mul_smul]
      have h0 : ((1 : R₁), (0 : R₂)) * (0, 1) = 0 := Prod.ext (mul_zero 1) (zero_mul 1)
      rw [h0, zero_smul, add_zero]))
    (Comp₂.ext (by
      change ((0 : R₁), (1 : R₂)) • (z.fst.val + z.snd.val) = z.snd.val
      rw [smul_add, z.snd.prop, ← z.fst.prop, ← mul_smul]
      have h0 : ((0 : R₁), (1 : R₂)) * (1, 0) = 0 := Prod.ext (zero_mul 1) (mul_zero 1)
      rw [h0, zero_smul, zero_add]))

private theorem prodMod_injective_iff {R₁ R₂ E₁ E₂ : Type u} [CommRing R₁] [CommRing R₂]
    [AddCommGroup E₁] [Module R₁ E₁] [AddCommGroup E₂] [Module R₂ E₂] :
    Module.Injective (R₁ × R₂) (ProdMod R₁ R₂ E₁ E₂) ↔
      Module.Injective R₁ E₁ ∧ Module.Injective R₂ E₂ := by
  constructor
  · intro hE
    have _ := hE
    refine ⟨⟨fun X₁ Y₁ _ _ _ _ f₁ hf₁ g₁ ↦ ?_⟩, ⟨fun X₂ Y₂ _ _ _ _ f₂ hf₂ g₂ ↦ ?_⟩⟩
    · let f := prodModMap f₁ (0 : PUnit →ₗ[R₂] PUnit)
      have hf : Function.Injective f := fun x y h ↦
        ProdMod.ext (hf₁ (congrArg ProdMod.fst h)) (Subsingleton.elim _ _)
      let g := prodModMap g₁ (0 : PUnit →ₗ[R₂] E₂)
      obtain ⟨h, hh⟩ := Module.Injective.out f hf g
      exact ⟨prodModFstHom h, fun x₁ ↦ congrArg ProdMod.fst (hh ⟨x₁, PUnit.unit⟩)⟩
    · let f := prodModMap (0 : PUnit →ₗ[R₁] PUnit) f₂
      have hf : Function.Injective f := fun x y h ↦
        ProdMod.ext (Subsingleton.elim _ _) (hf₂ (congrArg ProdMod.snd h))
      let g := prodModMap (0 : PUnit →ₗ[R₁] E₁) g₂
      obtain ⟨h, hh⟩ := Module.Injective.out f hf g
      exact ⟨prodModSndHom h, fun x₂ ↦ congrArg ProdMod.snd (hh ⟨PUnit.unit, x₂⟩)⟩
  · rintro ⟨hE₁, hE₂⟩
    refine ⟨fun X Y _ _ _ _ f hf g ↦ ?_⟩
    let f' := (peirceEquiv (M := Y)).toLinearMap.comp
      (f.comp (peirceEquiv (M := X)).symm.toLinearMap)
    have hf' : Function.Injective f' :=
      (peirceEquiv (M := Y)).injective.comp (hf.comp (peirceEquiv (M := X)).symm.injective)
    let f₁ := prodModFstHom f'
    let f₂ := prodModSndHom f'
    have hf'_eq : prodModMap f₁ f₂ = f' := prodModMap_fst_snd f'
    have hf₁ : Function.Injective f₁ := fun a b h ↦ by
      have hab : f' ⟨a, 0⟩ = f' ⟨b, 0⟩ := by rw [← hf'_eq]; exact ProdMod.ext h rfl
      exact congrArg ProdMod.fst (hf' hab)
    have hf₂ : Function.Injective f₂ := fun a b h ↦ by
      have hab : f' ⟨0, a⟩ = f' ⟨0, b⟩ := by rw [← hf'_eq]; exact ProdMod.ext rfl h
      exact congrArg ProdMod.snd (hf' hab)
    let g' := g.comp (peirceEquiv (M := X)).symm.toLinearMap
    have _ := hE₁
    have _ := hE₂
    obtain ⟨h₁, hh₁⟩ := Module.Injective.out f₁ hf₁ (prodModFstHom g')
    obtain ⟨h₂, hh₂⟩ := Module.Injective.out f₂ hf₂ (prodModSndHom g')
    let hMap := (prodModMap h₁ h₂).comp (peirceEquiv (M := Y)).toLinearMap
    refine ⟨hMap, fun x ↦ ?_⟩
    have hcomp : (prodModMap h₁ h₂).comp f' = g' := by
      rw [← hf'_eq, ← prodModMap_fst_snd g']
      apply LinearMap.ext
      intro z
      refine ProdMod.ext ?_ ?_
      · change h₁ (f₁ z.fst) = (prodModFstHom g') z.fst
        exact hh₁ z.fst
      · change h₂ (f₂ z.snd) = (prodModSndHom g') z.snd
        exact hh₂ z.snd
    have hx := LinearMap.congr_fun hcomp (peirceEquiv x)
    change hMap (f ((peirceEquiv (R₁ := R₁) (R₂ := R₂) (M := X)).symm (peirceEquiv x))) =
      g ((peirceEquiv (R₁ := R₁) (R₂ := R₂) (M := X)).symm (peirceEquiv x)) at hx
    rw [LinearEquiv.symm_apply_apply] at hx
    exact hx

private theorem prodMod_projective {R₁ R₂ P₁ P₂ : Type u} [CommRing R₁] [CommRing R₂]
    [AddCommGroup P₁] [Module R₁ P₁] [AddCommGroup P₂] [Module R₂ P₂]
    (h₁ : Module.Projective R₁ P₁) (h₂ : Module.Projective R₂ P₂) :
    Module.Projective (R₁ × R₂) (ProdMod R₁ R₂ P₁ P₂) := by
  have _ := h₁
  have _ := h₂
  refine Module.Projective.of_lifting_property fun {A B} _ _ _ _ f g hf ↦ ?_
  let f' := (peirceEquiv (M := B)).toLinearMap.comp (f.comp (peirceEquiv (M := A)).symm.toLinearMap)
  have hf' : Function.Surjective f' :=
    (peirceEquiv (M := B)).surjective.comp (hf.comp (peirceEquiv (M := A)).symm.surjective)
  let f₁ := prodModFstHom f'
  let f₂ := prodModSndHom f'
  have hf'_eq : prodModMap f₁ f₂ = f' := prodModMap_fst_snd f'
  have hf₁ : Function.Surjective f₁ := fun b₁ ↦ by
    obtain ⟨z, hz⟩ := hf' ⟨b₁, 0⟩
    rw [← hf'_eq] at hz
    exact ⟨z.fst, congrArg ProdMod.fst hz⟩
  have hf₂ : Function.Surjective f₂ := fun b₂ ↦ by
    obtain ⟨z, hz⟩ := hf' ⟨0, b₂⟩
    rw [← hf'_eq] at hz
    exact ⟨z.snd, congrArg ProdMod.snd hz⟩
  let g' := (peirceEquiv (M := B)).toLinearMap.comp g
  obtain ⟨h₁', hh₁'⟩ := Module.projective_lifting_property f₁ (prodModFstHom g') hf₁
  obtain ⟨h₂', hh₂'⟩ := Module.projective_lifting_property f₂ (prodModSndHom g') hf₂
  refine ⟨(peirceEquiv (M := A)).symm.toLinearMap.comp (prodModMap h₁' h₂'), ?_⟩
  have hcomp : f'.comp (prodModMap h₁' h₂') = g' := by
    rw [← hf'_eq, ← prodModMap_fst_snd g']
    apply LinearMap.ext
    intro z
    refine ProdMod.ext ?_ ?_
    · change (f₁.comp h₁') z.fst = (prodModFstHom g') z.fst
      exact LinearMap.congr_fun hh₁' z.fst
    · change (f₂.comp h₂') z.snd = (prodModSndHom g') z.snd
      exact LinearMap.congr_fun hh₂' z.snd
  apply LinearMap.ext
  intro z
  apply (peirceEquiv (R₁ := R₁) (R₂ := R₂) (M := B)).injective
  exact LinearMap.congr_fun hcomp z

/-- Componentwise projectivity of ideals over a binary product `R₁ × R₂` of commutative rings
(`inverse_limits_note.tex:L529`). -/
theorem prod_forall_projective_ideal_iff {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] :
    (∀ I : Ideal (R₁ × R₂), Module.Projective (R₁ × R₂) I) ↔
      (∀ I₁ : Ideal R₁, Module.Projective R₁ I₁) ∧
      (∀ I₂ : Ideal R₂, Module.Projective R₂ I₂) := by
  constructor
  · intro hProd
    refine ⟨fun I₁ ↦ ?_, fun I₂ ↦ ?_⟩
    · let I : Ideal (R₁ × R₂) := I₁.comap (RingHom.fst R₁ R₂)
      have _ : Module.Projective (R₁ × R₂) I := hProd I
      refine Module.Projective.of_lifting_property fun {A₁ B₁} _ _ _ _ f₁ g₁ hf₁ ↦ ?_
      let f := prodModMap f₁ (LinearMap.id : R₂ →ₗ[R₂] R₂)
      have hf : Function.Surjective f := fun z ↦ by
        obtain ⟨a₁, ha₁⟩ := hf₁ z.fst
        exact ⟨⟨a₁, z.snd⟩, ProdMod.ext ha₁ rfl⟩
      let g : I →ₗ[R₁ × R₂] ProdMod R₁ R₂ B₁ R₂ :=
        { toFun := fun x ↦ ⟨g₁ ⟨x.1.1, x.2⟩, x.1.2⟩
          map_add' := fun x y ↦ ProdMod.ext (map_add g₁ ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩) rfl
          map_smul' := fun r x ↦ ProdMod.ext (map_smul g₁ r.1 ⟨x.1.1, x.2⟩) rfl }
      obtain ⟨h, hh⟩ := Module.projective_lifting_property f g hf
      refine ⟨{ toFun := fun x₁ ↦ (h ⟨(x₁.1, 0), x₁.2⟩).fst
                map_add' := fun x y ↦ by
                  have ha : (⟨((x + y).1, 0), (x + y).2⟩ : I) =
                      ⟨(x.1, 0), x.2⟩ + ⟨(y.1, 0), y.2⟩ :=
                    Subtype.ext (Prod.ext rfl (add_zero 0).symm)
                  rw [ha, map_add]; rfl
                map_smul' := fun r₁ x ↦ by
                  have hs : (⟨((r₁ • x).1, 0), (r₁ • x).2⟩ : I) =
                      (r₁, (0 : R₂)) • ⟨(x.1, 0), x.2⟩ :=
                    Subtype.ext (Prod.ext rfl (zero_mul 0).symm)
                  rw [hs, map_smul]; rfl }, ?_⟩
      ext x₁
      exact congrArg ProdMod.fst (LinearMap.congr_fun hh ⟨(x₁.1, 0), x₁.2⟩)
    · let I : Ideal (R₁ × R₂) := I₂.comap (RingHom.snd R₁ R₂)
      have _ : Module.Projective (R₁ × R₂) I := hProd I
      refine Module.Projective.of_lifting_property fun {A₂ B₂} _ _ _ _ f₂ g₂ hf₂ ↦ ?_
      let f := prodModMap (LinearMap.id : R₁ →ₗ[R₁] R₁) f₂
      have hf : Function.Surjective f := fun z ↦ by
        obtain ⟨a₂, ha₂⟩ := hf₂ z.snd
        exact ⟨⟨z.fst, a₂⟩, ProdMod.ext rfl ha₂⟩
      let g : I →ₗ[R₁ × R₂] ProdMod R₁ R₂ R₁ B₂ :=
        { toFun := fun x ↦ ⟨x.1.1, g₂ ⟨x.1.2, x.2⟩⟩
          map_add' := fun x y ↦ ProdMod.ext rfl (map_add g₂ ⟨x.1.2, x.2⟩ ⟨y.1.2, y.2⟩)
          map_smul' := fun r x ↦ ProdMod.ext rfl (map_smul g₂ r.2 ⟨x.1.2, x.2⟩) }
      obtain ⟨h, hh⟩ := Module.projective_lifting_property f g hf
      refine ⟨{ toFun := fun x₂ ↦ (h ⟨(0, x₂.1), x₂.2⟩).snd
                map_add' := fun x y ↦ by
                  have ha : (⟨(0, (x + y).1), (x + y).2⟩ : I) =
                      ⟨(0, x.1), x.2⟩ + ⟨(0, y.1), y.2⟩ :=
                    Subtype.ext (Prod.ext (add_zero 0).symm rfl)
                  rw [ha, map_add]; rfl
                map_smul' := fun r₂ x ↦ by
                  have hs : (⟨(0, (r₂ • x).1), (r₂ • x).2⟩ : I) =
                      ((0 : R₁), r₂) • ⟨(0, x.1), x.2⟩ :=
                    Subtype.ext (Prod.ext (zero_mul 0).symm rfl)
                  rw [hs, map_smul]; rfl }, ?_⟩
      ext x₂
      exact congrArg ProdMod.snd (LinearMap.congr_fun hh ⟨(0, x₂.1), x₂.2⟩)
  · rintro ⟨h₁, h₂⟩ I
    let I₁ : Ideal R₁ :=
      { carrier := { r₁ : R₁ | (r₁, (0 : R₂)) ∈ I }
        zero_mem' := I.zero_mem
        add_mem' := fun {a b} ha hb ↦ by
          have heq : (a + b, (0 : R₂)) = (a, 0) + (b, 0) := Prod.ext rfl (add_zero 0).symm
          change (a + b, (0 : R₂)) ∈ I
          rw [heq]
          exact I.add_mem ha hb
        smul_mem' := fun c {a} ha ↦ by
          have heq : (c • a, (0 : R₂)) = (c, 0) * (a, 0) := Prod.ext rfl (zero_mul 0).symm
          change (c • a, (0 : R₂)) ∈ I
          rw [heq]
          exact I.mul_mem_left (c, 0) ha }
    let I₂ : Ideal R₂ :=
      { carrier := { r₂ : R₂ | ((0 : R₁), r₂) ∈ I }
        zero_mem' := I.zero_mem
        add_mem' := fun {a b} ha hb ↦ by
          have heq : ((0 : R₁), a + b) = (0, a) + (0, b) := Prod.ext (add_zero 0).symm rfl
          change ((0 : R₁), a + b) ∈ I
          rw [heq]
          exact I.add_mem ha hb
        smul_mem' := fun c {a} ha ↦ by
          have heq : ((0 : R₁), c • a) = (0, c) * (0, a) := Prod.ext (zero_mul 0).symm rfl
          change ((0 : R₁), c • a) ∈ I
          rw [heq]
          exact I.mul_mem_left (0, c) ha }
    have hProjProd : Module.Projective (R₁ × R₂) (ProdMod R₁ R₂ I₁ I₂) :=
      prodMod_projective (h₁ I₁) (h₂ I₂)
    let eqI : ProdMod R₁ R₂ I₁ I₂ ≃ₗ[R₁ × R₂] I :=
      { toFun := fun z ↦ ⟨(z.fst.1, z.snd.1), by
          have heq : (z.fst.1, z.snd.1) = (z.fst.1, 0) + (0, z.snd.1) :=
            Prod.ext (add_zero _).symm (zero_add _).symm
          rw [heq]
          exact I.add_mem z.fst.2 z.snd.2⟩
        invFun := fun x ↦
          ⟨⟨x.1.1, by
              have heq : (x.1.1, (0 : R₂)) = (1, 0) * x.1 :=
                Prod.ext (one_mul x.1.1).symm (zero_mul x.1.2).symm
              change (x.1.1, (0 : R₂)) ∈ I
              rw [heq]
              exact I.mul_mem_left (1, 0) x.2⟩,
           ⟨x.1.2, by
              have heq : ((0 : R₁), x.1.2) = (0, 1) * x.1 :=
                Prod.ext (zero_mul x.1.1).symm (one_mul x.1.2).symm
              change ((0 : R₁), x.1.2) ∈ I
              rw [heq]
              exact I.mul_mem_left (0, 1) x.2⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have _ := hProjProd
    exact Module.Projective.of_equiv eqI

/-- A binary product `R₁ × R₂` of commutative rings is Noetherian if and only if both factors
are Noetherian. -/
theorem prod_isNoetherianRing_iff {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] :
    IsNoetherianRing (R₁ × R₂) ↔ IsNoetherianRing R₁ ∧ IsNoetherianRing R₂ := by
  classical
  simp only [isNoetherianRing_iff_ideal_fg]
  constructor
  · intro hProd
    refine ⟨fun I₁ ↦ ?_, fun I₂ ↦ ?_⟩
    · obtain ⟨s, hs⟩ := hProd (I₁.comap (RingHom.fst R₁ R₂))
      refine ⟨s.image Prod.fst, le_antisymm ?_ ?_⟩
      · rw [Ideal.span_le]
        rintro x hx
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨y, hy, rfl⟩
        have hyI : y ∈ I₁.comap (RingHom.fst R₁ R₂) := hs ▸ Ideal.subset_span hy
        exact hyI
      · intro x hx
        have hxProd : (x, (0 : R₂)) ∈ Ideal.span (s : Set (R₁ × R₂)) := hs.symm ▸ hx
        have hmem := Ideal.mem_map_of_mem (RingHom.fst R₁ R₂) hxProd
        rw [Ideal.map_span] at hmem
        have himg : (RingHom.fst R₁ R₂ '' (s : Set (R₁ × R₂))) = (s.image Prod.fst : Set R₁) := by
          ext a; simp
        rwa [himg] at hmem
    · obtain ⟨s, hs⟩ := hProd (I₂.comap (RingHom.snd R₁ R₂))
      refine ⟨s.image Prod.snd, le_antisymm ?_ ?_⟩
      · rw [Ideal.span_le]
        rintro x hx
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨y, hy, rfl⟩
        have hyI : y ∈ I₂.comap (RingHom.snd R₁ R₂) := hs ▸ Ideal.subset_span hy
        exact hyI
      · intro x hx
        have hxProd : ((0 : R₁), x) ∈ Ideal.span (s : Set (R₁ × R₂)) := hs.symm ▸ hx
        have hmem := Ideal.mem_map_of_mem (RingHom.snd R₁ R₂) hxProd
        rw [Ideal.map_span] at hmem
        have himg : (RingHom.snd R₁ R₂ '' (s : Set (R₁ × R₂))) = (s.image Prod.snd : Set R₂) := by
          ext a; simp
        rwa [himg] at hmem
  · rintro ⟨h₁, h₂⟩ I
    let I₁ : Ideal R₁ := I.map (RingHom.fst R₁ R₂)
    let I₂ : Ideal R₂ := I.map (RingHom.snd R₁ R₂)
    obtain ⟨s₁, hs₁⟩ := h₁ I₁
    obtain ⟨s₂, hs₂⟩ := h₂ I₂
    have hmem₁ : ∀ a ∈ I₁, (a, (0 : R₂)) ∈ I := fun a ha ↦ by
      refine Submodule.span_induction (fun _ ⟨x, hx, hxa⟩ ↦ ?_) I.zero_mem
        (fun x y _ _ ihx ihy ↦ ?_) (fun c x _ ihx ↦ ?_) ha
      · subst hxa
        have heq : (x.1, (0 : R₂)) = (1, 0) * x :=
          Prod.ext (one_mul x.1).symm (zero_mul x.2).symm
        exact heq ▸ I.mul_mem_left (1, 0) hx
      · have heq : (x + y, (0 : R₂)) = (x, 0) + (y, 0) := Prod.ext rfl (add_zero 0).symm
        exact heq ▸ I.add_mem ihx ihy
      · have heq : (c • x, (0 : R₂)) = (c, 0) * (x, 0) :=
          Prod.ext rfl (zero_mul 0).symm
        rw [heq]
        exact I.mul_mem_left (c, 0) ihx
    have hmem₂ : ∀ b ∈ I₂, ((0 : R₁), b) ∈ I := fun b hb ↦ by
      refine Submodule.span_induction (fun _ ⟨x, hx, hxb⟩ ↦ ?_) I.zero_mem
        (fun x y _ _ ihx ihy ↦ ?_) (fun c x _ ihx ↦ ?_) hb
      · subst hxb
        have heq : ((0 : R₁), x.2) = (0, 1) * x :=
          Prod.ext (zero_mul x.1).symm (one_mul x.2).symm
        exact heq ▸ I.mul_mem_left (0, 1) hx
      · have heq : ((0 : R₁), x + y) = (0, x) + (0, y) := Prod.ext (add_zero 0).symm rfl
        exact heq ▸ I.add_mem ihx ihy
      · have heq : ((0 : R₁), c • x) = (0, c) * (0, x) :=
          Prod.ext (zero_mul 0).symm rfl
        rw [heq]
        exact I.mul_mem_left (0, c) ihx
    let s : Finset (R₁ × R₂) := s₁.image (fun a ↦ (a, 0)) ∪ s₂.image (fun b ↦ (0, b))
    refine ⟨s, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      intro z hz
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hz₁ | hz₂
      · rcases Finset.mem_image.mp hz₁ with ⟨a, ha, rfl⟩
        exact hmem₁ a (hs₁ ▸ Ideal.subset_span ha)
      · rcases Finset.mem_image.mp hz₂ with ⟨b, hb, rfl⟩
        exact hmem₂ b (hs₂ ▸ Ideal.subset_span hb)
    · intro x hx
      have hx₁ : x.1 ∈ Ideal.span (s₁ : Set R₁) :=
        hs₁.symm ▸ Ideal.mem_map_of_mem (RingHom.fst R₁ R₂) hx
      have hx₂ : x.2 ∈ Ideal.span (s₂ : Set R₂) :=
        hs₂.symm ▸ Ideal.mem_map_of_mem (RingHom.snd R₁ R₂) hx
      have hspan₁ : (x.1, (0 : R₂)) ∈ Ideal.span (s : Set (R₁ × R₂)) := by
        refine Submodule.span_induction (fun a ha ↦ Ideal.subset_span ?_) (zero_mem _)
          (fun a b _ _ iha ihb ↦ ?_) (fun r₁ a _ iha ↦ ?_) hx₁
        · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
        · have heq : (a + b, (0 : R₂)) = (a, 0) + (b, 0) := Prod.ext rfl (add_zero 0).symm
          exact heq ▸ add_mem iha ihb
        · have heq : (r₁ • a, (0 : R₂)) = (r₁, 0) * (a, 0) := Prod.ext rfl (zero_mul 0).symm
          exact heq ▸ Ideal.mul_mem_left _ (r₁, 0) iha
      have hspan₂ : ((0 : R₁), x.2) ∈ Ideal.span (s : Set (R₁ × R₂)) := by
        refine Submodule.span_induction (fun b hb ↦ Ideal.subset_span ?_) (zero_mem _)
          (fun a b _ _ iha ihb ↦ ?_) (fun r₂ b _ ihb ↦ ?_) hx₂
        · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
        · have heq : ((0 : R₁), a + b) = (0, a) + (0, b) := Prod.ext (add_zero 0).symm rfl
          exact heq ▸ add_mem iha ihb
        · have heq : ((0 : R₁), r₂ • b) = (0, r₂) * (0, b) := Prod.ext (zero_mul 0).symm rfl
          exact heq ▸ Ideal.mul_mem_left _ (0, r₂) ihb
      have heq : x = (x.1, 0) + (0, x.2) := Prod.ext (add_zero x.1).symm (zero_add x.2).symm
      exact heq ▸ add_mem hspan₁ hspan₂

private theorem prodMod_classL_iff {R₁ R₂ L₁ L₂ : Type u} [CommRing R₁] [CommRing R₂]
    [AddCommGroup L₁] [Module R₁ L₁] [AddCommGroup L₂] [Module R₂ L₂] :
    IsCountableSurjectiveInjectiveLimit (R₁ × R₂) (ProdMod R₁ R₂ L₁ L₂) ↔
      IsCountableSurjectiveInjectiveLimit R₁ L₁ ∧ IsCountableSurjectiveInjectiveLimit R₂ L₂ := by
  constructor
  · intro hL
    obtain ⟨I, _, _, hInj, p, hp, ⟨eL⟩⟩ :=
      isCountableSurjectiveInjectiveLimit_iff_exists_tower.mp hL
    let I₁ : ℕ → Type u := fun n ↦ Comp₁ R₁ R₂ (I n)
    let I₂ : ℕ → Type u := fun n ↦ Comp₂ R₁ R₂ (I n)
    have hInjPair : ∀ n : ℕ, Module.Injective R₁ (I₁ n) ∧ Module.Injective R₂ (I₂ n) := fun n ↦ by
      have _ : Module.Injective (R₁ × R₂) (I n) := hInj n
      have hP : Module.Injective (R₁ × R₂) (ProdMod R₁ R₂ (I₁ n) (I₂ n)) :=
        Module.Injective.of_ringEquiv (RingEquiv.refl _) (peirceEquiv (M := I n))
      exact prodMod_injective_iff.mp hP
    let pPair : ∀ n : ℕ,
        ProdMod R₁ R₂ (I₁ (n + 1)) (I₂ (n + 1)) →ₗ[R₁ × R₂] ProdMod R₁ R₂ (I₁ n) (I₂ n) :=
      fun n ↦ (peirceEquiv (M := I n)).toLinearMap.comp
        ((p n).comp (peirceEquiv (M := I (n + 1))).symm.toLinearMap)
    let p₁ : ∀ n : ℕ, I₁ (n + 1) →ₗ[R₁] I₁ n := fun n ↦ prodModFstHom (pPair n)
    let p₂ : ∀ n : ℕ, I₂ (n + 1) →ₗ[R₂] I₂ n := fun n ↦ prodModSndHom (pPair n)
    have hp_eq : ∀ n : ℕ, prodModMap (p₁ n) (p₂ n) = pPair n :=
      fun n ↦ prodModMap_fst_snd (pPair n)
    have hpPair_surj : ∀ n : ℕ, Function.Surjective (pPair n) := fun n ↦
      (peirceEquiv (M := I n)).surjective.comp
        ((hp n).comp (peirceEquiv (M := I (n + 1))).symm.surjective)
    have hp₁ : ∀ n : ℕ, Function.Surjective (p₁ n) := fun n y₁ ↦ by
      obtain ⟨z, hz⟩ := hpPair_surj n ⟨y₁, 0⟩
      rw [← hp_eq n] at hz
      exact ⟨z.fst, congrArg ProdMod.fst hz⟩
    have hp₂ : ∀ n : ℕ, Function.Surjective (p₂ n) := fun n y₂ ↦ by
      obtain ⟨z, hz⟩ := hpPair_surj n ⟨0, y₂⟩
      rw [← hp_eq n] at hz
      exact ⟨z.snd, congrArg ProdMod.snd hz⟩
    let eLimProd : towerLimitSubmodule p ≃ₗ[R₁ × R₂]
        ProdMod R₁ R₂ (towerLimitSubmodule p₁) (towerLimitSubmodule p₂) :=
      { toFun := fun t ↦
          ⟨⟨fun n ↦ (peirceEquiv (t.1 n)).fst, fun n ↦ by
              have hc : pPair n (peirceEquiv (t.1 (n + 1))) = peirceEquiv (t.1 n) := by
                change peirceEquiv (p n ((peirceEquiv (M := I (n + 1))).symm
                  (peirceEquiv (t.1 (n + 1))))) = peirceEquiv (t.1 n)
                rw [LinearEquiv.symm_apply_apply, t.2 n]
              rw [← hp_eq n] at hc
              have hc1 : ((prodModMap (p₁ n) (p₂ n)) (peirceEquiv (t.1 (n + 1)))).fst =
                  (peirceEquiv (t.1 n)).fst := congrArg ProdMod.fst hc
              exact hc1⟩,
           ⟨fun n ↦ (peirceEquiv (t.1 n)).snd, fun n ↦ by
              have hc : pPair n (peirceEquiv (t.1 (n + 1))) = peirceEquiv (t.1 n) := by
                change peirceEquiv (p n ((peirceEquiv (M := I (n + 1))).symm
                  (peirceEquiv (t.1 (n + 1))))) = peirceEquiv (t.1 n)
                rw [LinearEquiv.symm_apply_apply, t.2 n]
              rw [← hp_eq n] at hc
              have hc2 : ((prodModMap (p₁ n) (p₂ n)) (peirceEquiv (t.1 (n + 1)))).snd =
                  (peirceEquiv (t.1 n)).snd := congrArg ProdMod.snd hc
              exact hc2⟩⟩
        invFun := fun z ↦
          ⟨fun n ↦ peirceEquiv.symm ⟨z.fst.1 n, z.snd.1 n⟩, fun n ↦ by
            apply (peirceEquiv (R₁ := R₁) (R₂ := R₂) (M := I n)).injective
            change pPair n ⟨z.fst.1 (n + 1), z.snd.1 (n + 1)⟩ =
              peirceEquiv (peirceEquiv.symm ⟨z.fst.1 n, z.snd.1 n⟩)
            rw [peirceEquiv.apply_symm_apply, ← hp_eq n]
            exact ProdMod.ext (z.fst.2 n) (z.snd.2 n)⟩
        map_add' := fun t₁ t₂ ↦ ProdMod.ext
          (Subtype.ext (funext fun n ↦ congrArg ProdMod.fst (map_add peirceEquiv _ _)))
          (Subtype.ext (funext fun n ↦ congrArg ProdMod.snd (map_add peirceEquiv _ _)))
        map_smul' := fun r t ↦ ProdMod.ext
          (Subtype.ext (funext fun n ↦ congrArg ProdMod.fst (map_smul peirceEquiv r _)))
          (Subtype.ext (funext fun n ↦ congrArg ProdMod.snd (map_smul peirceEquiv r _)))
        left_inv := fun t ↦ Subtype.ext (funext fun n ↦ peirceEquiv.symm_apply_apply (t.1 n))
        right_inv := fun z ↦ ProdMod.ext
          (Subtype.ext (funext fun n ↦
            congrArg ProdMod.fst (peirceEquiv.apply_symm_apply ⟨z.fst.1 n, z.snd.1 n⟩)))
          (Subtype.ext (funext fun n ↦
            congrArg ProdMod.snd (peirceEquiv.apply_symm_apply ⟨z.fst.1 n, z.snd.1 n⟩))) }
    let totEquiv := eL.trans eLimProd
    have htot_eq := prodModMap_fst_snd totEquiv.toLinearMap
    have hinv_eq := prodModMap_fst_snd totEquiv.symm.toLinearMap
    let e₁ : L₁ ≃ₗ[R₁] towerLimitSubmodule p₁ :=
      LinearEquiv.ofLinearMap (prodModFstHom totEquiv.toLinearMap)
        (prodModFstHom totEquiv.symm.toLinearMap)
        (LinearMap.ext fun y₁ ↦ by
          have h1 : totEquiv.toLinearMap (totEquiv.symm.toLinearMap ⟨y₁, 0⟩) = ⟨y₁, 0⟩ :=
            totEquiv.apply_symm_apply ⟨y₁, 0⟩
          rw [← htot_eq, ← hinv_eq] at h1
          change (prodModFstHom totEquiv.toLinearMap)
            ((prodModFstHom totEquiv.symm.toLinearMap) y₁) = y₁
          exact congrArg ProdMod.fst h1)
        (LinearMap.ext fun x₁ ↦ by
          have h1 : totEquiv.symm.toLinearMap (totEquiv.toLinearMap ⟨x₁, 0⟩) = ⟨x₁, 0⟩ :=
            totEquiv.symm_apply_apply ⟨x₁, 0⟩
          rw [← htot_eq, ← hinv_eq] at h1
          change (prodModFstHom totEquiv.symm.toLinearMap)
            ((prodModFstHom totEquiv.toLinearMap) x₁) = x₁
          exact congrArg ProdMod.fst h1)
    let e₂ : L₂ ≃ₗ[R₂] towerLimitSubmodule p₂ :=
      LinearEquiv.ofLinearMap (prodModSndHom totEquiv.toLinearMap)
        (prodModSndHom totEquiv.symm.toLinearMap)
        (LinearMap.ext fun y₂ ↦ by
          have h1 : totEquiv.toLinearMap (totEquiv.symm.toLinearMap ⟨0, y₂⟩) = ⟨0, y₂⟩ :=
            totEquiv.apply_symm_apply ⟨0, y₂⟩
          rw [← htot_eq, ← hinv_eq] at h1
          change (prodModSndHom totEquiv.toLinearMap)
            ((prodModSndHom totEquiv.symm.toLinearMap) y₂) = y₂
          exact congrArg ProdMod.snd h1)
        (LinearMap.ext fun x₂ ↦ by
          have h1 : totEquiv.symm.toLinearMap (totEquiv.toLinearMap ⟨0, x₂⟩) = ⟨0, x₂⟩ :=
            totEquiv.symm_apply_apply ⟨0, x₂⟩
          rw [← htot_eq, ← hinv_eq] at h1
          change (prodModSndHom totEquiv.symm.toLinearMap)
            ((prodModSndHom totEquiv.toLinearMap) x₂) = x₂
          exact congrArg ProdMod.snd h1)
    exact ⟨isCountableSurjectiveInjectiveLimit_iff_exists_tower.mpr
        ⟨I₁, inferInstance, inferInstance, fun n ↦ (hInjPair n).1, p₁, hp₁, ⟨e₁⟩⟩,
      isCountableSurjectiveInjectiveLimit_iff_exists_tower.mpr
        ⟨I₂, inferInstance, inferInstance, fun n ↦ (hInjPair n).2, p₂, hp₂, ⟨e₂⟩⟩⟩
  · rintro ⟨hL₁, hL₂⟩
    obtain ⟨I₁, _, _, hInj₁, p₁, hp₁, ⟨e₁⟩⟩ :=
      isCountableSurjectiveInjectiveLimit_iff_exists_tower.mp hL₁
    obtain ⟨I₂, _, _, hInj₂, p₂, hp₂, ⟨e₂⟩⟩ :=
      isCountableSurjectiveInjectiveLimit_iff_exists_tower.mp hL₂
    let I : ℕ → Type u := fun n ↦ ProdMod R₁ R₂ (I₁ n) (I₂ n)
    let p : ∀ n : ℕ, I (n + 1) →ₗ[R₁ × R₂] I n := fun n ↦ prodModMap (p₁ n) (p₂ n)
    have hInj : ∀ n : ℕ, Module.Injective (R₁ × R₂) (I n) :=
      fun n ↦ prodMod_injective_iff.mpr ⟨hInj₁ n, hInj₂ n⟩
    have hp : ∀ n : ℕ, Function.Surjective (p n) := fun n y ↦ by
      obtain ⟨x₁, hx₁⟩ := hp₁ n y.fst
      obtain ⟨x₂, hx₂⟩ := hp₂ n y.snd
      exact ⟨⟨x₁, x₂⟩, ProdMod.ext hx₁ hx₂⟩
    let eLim : ProdMod R₁ R₂ L₁ L₂ ≃ₗ[R₁ × R₂] towerLimitSubmodule p :=
      { toFun := fun x ↦
          ⟨fun n ↦ ⟨(e₁ x.fst).1 n, (e₂ x.snd).1 n⟩,
           fun n ↦ ProdMod.ext ((e₁ x.fst).2 n) ((e₂ x.snd).2 n)⟩
        invFun := fun t ↦
          ⟨e₁.symm ⟨fun n ↦ (t.1 n).fst, fun n ↦ congrArg ProdMod.fst (t.2 n)⟩,
           e₂.symm ⟨fun n ↦ (t.1 n).snd, fun n ↦ congrArg ProdMod.snd (t.2 n)⟩⟩
        map_add' := fun x y ↦ Subtype.ext (funext fun n ↦ ProdMod.ext
          (by change (e₁ (x.fst + y.fst)).1 n = _; rw [map_add]; rfl)
          (by change (e₂ (x.snd + y.snd)).1 n = _; rw [map_add]; rfl))
        map_smul' := fun r x ↦ Subtype.ext (funext fun n ↦ ProdMod.ext
          (by change (e₁ (r.1 • x.fst)).1 n = _; rw [map_smul]; rfl)
          (by change (e₂ (r.2 • x.snd)).1 n = _; rw [map_smul]; rfl))
        left_inv := fun x ↦ ProdMod.ext (e₁.symm_apply_apply x.fst) (e₂.symm_apply_apply x.snd)
        right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ ProdMod.ext (by simp) (by simp)) }
    exact isCountableSurjectiveInjectiveLimit_iff_exists_tower.mpr
      ⟨I, inferInstance, inferInstance, hInj, p, hp, ⟨eLim⟩⟩

private theorem prodMod_classC_iff {R₁ R₂ C₁ C₂ : Type u} [CommRing R₁] [CommRing R₂]
    [AddCommGroup C₁] [Module R₁ C₁] [AddCommGroup C₂] [Module R₂ C₂] :
    IsSummandOfCountableSurjectiveInjectiveLimit (R₁ × R₂) (ProdMod R₁ R₂ C₁ C₂) ↔
      IsSummandOfCountableSurjectiveInjectiveLimit R₁ C₁ ∧
      IsSummandOfCountableSurjectiveInjectiveLimit R₂ C₂ := by
  simp only [isSummandOfCountableSurjectiveInjectiveLimit_iff]
  constructor
  · rintro ⟨L, _, _, hL, i, r, hri⟩
    have hLP : IsCountableSurjectiveInjectiveLimit (R₁ × R₂)
        (ProdMod R₁ R₂ (Comp₁ R₁ R₂ L) (Comp₂ R₁ R₂ L)) :=
      hL.of_linearEquiv peirceEquiv
    obtain ⟨hL₁, hL₂⟩ := prodMod_classL_iff.mp hLP
    let i' := (peirceEquiv (M := L)).toLinearMap.comp i
    let r' := r.comp (peirceEquiv (M := L)).symm.toLinearMap
    have hr'i' : r'.comp i' = LinearMap.id := by
      apply LinearMap.ext
      intro z
      change r ((peirceEquiv (M := L)).symm (peirceEquiv (i z))) = z
      rw [LinearEquiv.symm_apply_apply]
      exact LinearMap.congr_fun hri z
    rw [← prodModMap_fst_snd i', ← prodModMap_fst_snd r'] at hr'i'
    exact ⟨⟨Comp₁ R₁ R₂ L, inferInstance, inferInstance, hL₁,
        prodModFstHom i', prodModFstHom r',
        LinearMap.ext fun c₁ ↦ by
          change ((prodModMap (prodModFstHom r') (prodModSndHom r')).comp
            (prodModMap (prodModFstHom i') (prodModSndHom i')) ⟨c₁, 0⟩).fst = c₁
          exact congrArg ProdMod.fst (LinearMap.congr_fun hr'i' ⟨c₁, 0⟩)⟩,
      ⟨Comp₂ R₁ R₂ L, inferInstance, inferInstance, hL₂,
        prodModSndHom i', prodModSndHom r',
        LinearMap.ext fun c₂ ↦ by
          change ((prodModMap (prodModFstHom r') (prodModSndHom r')).comp
            (prodModMap (prodModFstHom i') (prodModSndHom i')) ⟨0, c₂⟩).snd = c₂
          exact congrArg ProdMod.snd (LinearMap.congr_fun hr'i' ⟨0, c₂⟩)⟩⟩
  · rintro ⟨⟨L₁, _, _, hL₁, i₁, r₁, hri₁⟩, ⟨L₂, _, _, hL₂, i₂, r₂, hri₂⟩⟩
    refine ⟨ProdMod R₁ R₂ L₁ L₂, inferInstance, inferInstance, prodMod_classL_iff.mpr ⟨hL₁, hL₂⟩,
      prodModMap i₁ i₂, prodModMap r₁ r₂, ?_⟩
    apply LinearMap.ext
    intro z
    exact ProdMod.ext (LinearMap.congr_fun hri₁ z.fst) (LinearMap.congr_fun hri₂ z.snd)

private def finsuppProdEquiv (R₁ R₂ : Type u) [CommRing R₁] [CommRing R₂] (k : ℕ) :
    (Fin k →₀ (R₁ × R₂)) ≃ₗ[R₁ × R₂] ProdMod R₁ R₂ (Fin k →₀ R₁) (Fin k →₀ R₂) where
  toFun u := ⟨u.mapRange Prod.fst rfl, u.mapRange Prod.snd rfl⟩
  invFun z :=
    Finsupp.onFinset Finset.univ (fun i ↦ (z.fst i, z.snd i)) fun i _ ↦ Finset.mem_univ i
  map_add' u₁ u₂ := ProdMod.ext
    (Finsupp.ext fun i ↦ by
      change ((u₁ + u₂) i).1 = (u₁ i).1 + (u₂ i).1
      rfl)
    (Finsupp.ext fun i ↦ by
      change ((u₁ + u₂) i).2 = (u₁ i).2 + (u₂ i).2
      rfl)
  map_smul' r u := ProdMod.ext
    (Finsupp.ext fun i ↦ by
      change ((r • u) i).1 = r.1 • (u i).1
      rfl)
    (Finsupp.ext fun i ↦ by
      change ((r • u) i).2 = r.2 • (u i).2
      rfl)
  left_inv u := Finsupp.ext fun i ↦ by simp [Finsupp.onFinset_apply]
  right_inv z := ProdMod.ext
    (Finsupp.ext fun i ↦ by simp [Finsupp.onFinset_apply])
    (Finsupp.ext fun i ↦ by simp [Finsupp.onFinset_apply])

private theorem prodMod_finite_iff {R₁ R₂ P₁ P₂ : Type u} [CommRing R₁] [CommRing R₂]
    [AddCommGroup P₁] [Module R₁ P₁] [AddCommGroup P₂] [Module R₂ P₂] :
    Module.Finite (R₁ × R₂) (ProdMod R₁ R₂ P₁ P₂) ↔
      Module.Finite R₁ P₁ ∧ Module.Finite R₂ P₂ := by
  classical
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨⟨s.image ProdMod.fst, eq_top_iff.mpr fun x₁ _ ↦ ?_⟩,
      ⟨s.image ProdMod.snd, eq_top_iff.mpr fun x₂ _ ↦ ?_⟩⟩
    · have hx : (⟨x₁, 0⟩ : ProdMod R₁ R₂ P₁ P₂) ∈ Submodule.span (R₁ × R₂) s :=
        hs.symm ▸ Submodule.mem_top
      have hproj : ∀ z : ProdMod R₁ R₂ P₁ P₂,
          z ∈ Submodule.span (R₁ × R₂) s → z.fst ∈ Submodule.span R₁ (s.image ProdMod.fst) :=
        fun z hz ↦ Submodule.span_induction
          (fun y hy ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)))
          (zero_mem _) (fun _ _ _ _ ih₁ ih₂ ↦ add_mem ih₁ ih₂)
          (fun r _ _ ih ↦ Submodule.smul_mem _ r.1 ih) hz
      exact hproj ⟨x₁, 0⟩ hx
    · have hx : (⟨0, x₂⟩ : ProdMod R₁ R₂ P₁ P₂) ∈ Submodule.span (R₁ × R₂) s :=
        hs.symm ▸ Submodule.mem_top
      have hproj : ∀ z : ProdMod R₁ R₂ P₁ P₂,
          z ∈ Submodule.span (R₁ × R₂) s → z.snd ∈ Submodule.span R₂ (s.image ProdMod.snd) :=
        fun z hz ↦ Submodule.span_induction
          (fun y hy ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)))
          (zero_mem _) (fun _ _ _ _ ih₁ ih₂ ↦ add_mem ih₁ ih₂)
          (fun r _ _ ih ↦ Submodule.smul_mem _ r.2 ih) hz
      exact hproj ⟨0, x₂⟩ hx
  · rintro ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩
    let s : Finset (ProdMod R₁ R₂ P₁ P₂) :=
      s₁.image (fun x₁ ↦ ⟨x₁, 0⟩) ∪ s₂.image (fun x₂ ↦ ⟨0, x₂⟩)
    refine ⟨s, eq_top_iff.mpr fun z _ ↦ ?_⟩
    have hz₁ : (⟨z.fst, 0⟩ : ProdMod R₁ R₂ P₁ P₂) ∈ Submodule.span (R₁ × R₂) s := by
      have h1 : z.fst ∈ Submodule.span R₁ s₁ := hs₁.symm ▸ Submodule.mem_top
      refine Submodule.span_induction
        (fun x₁ hx₁ ↦ Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx₁))))
        (zero_mem _)
        (fun x y _ _ ih₁ ih₂ ↦ by
          have heq : (⟨x + y, 0⟩ : ProdMod R₁ R₂ P₁ P₂) = ⟨x, 0⟩ + ⟨y, 0⟩ :=
            ProdMod.ext rfl (add_zero 0).symm
          exact heq ▸ add_mem ih₁ ih₂)
        (fun r₁ x _ ih ↦ by
          have heq : (⟨r₁ • x, 0⟩ : ProdMod R₁ R₂ P₁ P₂) = (r₁, (0 : R₂)) • ⟨x, 0⟩ :=
            ProdMod.ext rfl (zero_smul R₂ (0 : P₂)).symm
          exact heq ▸ Submodule.smul_mem _ (r₁, 0) ih) h1
    have hz₂ : (⟨0, z.snd⟩ : ProdMod R₁ R₂ P₁ P₂) ∈ Submodule.span (R₁ × R₂) s := by
      have h2 : z.snd ∈ Submodule.span R₂ s₂ := hs₂.symm ▸ Submodule.mem_top
      refine Submodule.span_induction
        (fun x₂ hx₂ ↦ Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx₂))))
        (zero_mem _)
        (fun x y _ _ ih₁ ih₂ ↦ by
          have heq : (⟨0, x + y⟩ : ProdMod R₁ R₂ P₁ P₂) = ⟨0, x⟩ + ⟨0, y⟩ :=
            ProdMod.ext (add_zero 0).symm rfl
          exact heq ▸ add_mem ih₁ ih₂)
        (fun r₂ x _ ih ↦ by
          have heq : (⟨0, r₂ • x⟩ : ProdMod R₁ R₂ P₁ P₂) = ((0 : R₁), r₂) • ⟨0, x⟩ :=
            ProdMod.ext (zero_smul R₁ (0 : P₁)).symm rfl
          exact heq ▸ Submodule.smul_mem _ (0, r₂) ih) h2
    have heq : z = (⟨z.fst, 0⟩ : ProdMod R₁ R₂ P₁ P₂) + ⟨0, z.snd⟩ :=
      ProdMod.ext (add_zero z.fst).symm (zero_add z.snd).symm
    exact heq ▸ add_mem hz₁ hz₂

private theorem prodMod_isFlat_iff {R₁ R₂ F₁ F₂ : Type u} [CommRing R₁] [CommRing R₂]
    [IsNoetherianRing R₁] [IsNoetherianRing R₂]
    [AddCommGroup F₁] [Module R₁ F₁] [AddCommGroup F₂] [Module R₂ F₂] :
    Module.IsFlat (R₁ × R₂) (ProdMod R₁ R₂ F₁ F₂) ↔
      Module.IsFlat R₁ F₁ ∧ Module.IsFlat R₂ F₂ := by
  have _ : IsNoetherianRing (R₁ × R₂) :=
    prod_isNoetherianRing_iff.mpr ⟨inferInstance, inferInstance⟩
  constructor
  · intro hF
    refine ⟨(Module.isFlat_iff R₁ F₁).mpr fun {P₁} _ _ _ f₁ ↦ ?_,
      (Module.isFlat_iff R₂ F₂).mpr fun {P₂} _ _ _ f₂ ↦ ?_⟩
    · have _ : Module.Finite R₂ PUnit := inferInstance
      have _ : Module.Finite (R₁ × R₂) (ProdMod R₁ R₂ P₁ PUnit) :=
        prodMod_finite_iff.mpr ⟨inferInstance, inferInstance⟩
      have _ : Module.FinitePresentation (R₁ × R₂) (ProdMod R₁ R₂ P₁ PUnit) :=
        Module.finitePresentation_of_finite (R₁ × R₂) _
      obtain ⟨k, g, h, hgh⟩ :=
        (Module.isFlat_iff (R₁ × R₂) _).mp hF (prodModMap f₁ (0 : PUnit →ₗ[R₂] F₂))
      let g' := (finsuppProdEquiv R₁ R₂ k).toLinearMap.comp g
      let h' := h.comp (finsuppProdEquiv R₁ R₂ k).symm.toLinearMap
      have hgh' : prodModMap f₁ (0 : PUnit →ₗ[R₂] F₂) = h'.comp g' := by
        apply LinearMap.ext
        intro z
        change prodModMap f₁ (0 : PUnit →ₗ[R₂] F₂) z =
          h ((finsuppProdEquiv R₁ R₂ k).symm (finsuppProdEquiv R₁ R₂ k (g z)))
        rw [LinearEquiv.symm_apply_apply]
        exact LinearMap.congr_fun hgh z
      rw [← prodModMap_fst_snd g', ← prodModMap_fst_snd h'] at hgh'
      refine ⟨k, prodModFstHom g', prodModFstHom h', LinearMap.ext fun p₁ ↦ ?_⟩
      change f₁ p₁ =
        ((prodModMap (prodModFstHom h') (prodModSndHom h')).comp
          (prodModMap (prodModFstHom g') (prodModSndHom g')) ⟨p₁, PUnit.unit⟩).fst
      exact congrArg ProdMod.fst (LinearMap.congr_fun hgh' ⟨p₁, PUnit.unit⟩)
    · have _ : Module.Finite R₁ PUnit := inferInstance
      have _ : Module.Finite (R₁ × R₂) (ProdMod R₁ R₂ PUnit P₂) :=
        prodMod_finite_iff.mpr ⟨inferInstance, inferInstance⟩
      have _ : Module.FinitePresentation (R₁ × R₂) (ProdMod R₁ R₂ PUnit P₂) :=
        Module.finitePresentation_of_finite (R₁ × R₂) _
      obtain ⟨k, g, h, hgh⟩ :=
        (Module.isFlat_iff (R₁ × R₂) _).mp hF (prodModMap (0 : PUnit →ₗ[R₁] F₁) f₂)
      let g' := (finsuppProdEquiv R₁ R₂ k).toLinearMap.comp g
      let h' := h.comp (finsuppProdEquiv R₁ R₂ k).symm.toLinearMap
      have hgh' : prodModMap (0 : PUnit →ₗ[R₁] F₁) f₂ = h'.comp g' := by
        apply LinearMap.ext
        intro z
        change prodModMap (0 : PUnit →ₗ[R₁] F₁) f₂ z =
          h ((finsuppProdEquiv R₁ R₂ k).symm (finsuppProdEquiv R₁ R₂ k (g z)))
        rw [LinearEquiv.symm_apply_apply]
        exact LinearMap.congr_fun hgh z
      rw [← prodModMap_fst_snd g', ← prodModMap_fst_snd h'] at hgh'
      refine ⟨k, prodModSndHom g', prodModSndHom h', LinearMap.ext fun p₂ ↦ ?_⟩
      change f₂ p₂ =
        ((prodModMap (prodModFstHom h') (prodModSndHom h')).comp
          (prodModMap (prodModFstHom g') (prodModSndHom g')) ⟨PUnit.unit, p₂⟩).snd
      exact congrArg ProdMod.snd (LinearMap.congr_fun hgh' ⟨PUnit.unit, p₂⟩)
  · rintro ⟨hF₁, hF₂⟩
    rw [Module.isFlat_iff]
    intro P _ _ _ f
    have hFinP : Module.Finite (R₁ × R₂) (ProdMod R₁ R₂ (Comp₁ R₁ R₂ P) (Comp₂ R₁ R₂ P)) :=
      Module.Finite.equiv (peirceEquiv (M := P))
    obtain ⟨hFin₁, hFin₂⟩ := prodMod_finite_iff.mp hFinP
    have _ := hFin₁
    have _ := hFin₂
    have _ : Module.FinitePresentation R₁ (Comp₁ R₁ R₂ P) :=
      Module.finitePresentation_of_finite R₁ _
    have _ : Module.FinitePresentation R₂ (Comp₂ R₁ R₂ P) :=
      Module.finitePresentation_of_finite R₂ _
    let f' := f.comp (peirceEquiv (M := P)).symm.toLinearMap
    obtain ⟨k₁, g₁, h₁, hgh₁⟩ := (Module.isFlat_iff R₁ F₁).mp hF₁ (prodModFstHom f')
    obtain ⟨k₂, g₂, h₂, hgh₂⟩ := (Module.isFlat_iff R₂ F₂).mp hF₂ (prodModSndHom f')
    let k := max k₁ k₂
    let emb₁ : (Fin k₁ →₀ R₁) →ₗ[R₁] (Fin k →₀ R₁) :=
      { toFun := fun u ↦ Finsupp.onFinset Finset.univ
          (fun j ↦ if h : (j : ℕ) < k₁ then u ⟨j, h⟩ else 0) fun j _ ↦ Finset.mem_univ j
        map_add' := fun _ _ ↦ Finsupp.ext fun j ↦ by
          simp only [Finsupp.onFinset_apply, Finsupp.add_apply]
          split_ifs <;> simp
        map_smul' := fun _ _ ↦ Finsupp.ext fun j ↦ by
          simp only [Finsupp.onFinset_apply, Finsupp.smul_apply, RingHom.id_apply]
          split_ifs <;> simp }
    let ret₁ : (Fin k →₀ R₁) →ₗ[R₁] (Fin k₁ →₀ R₁) :=
      { toFun := fun u ↦ Finsupp.onFinset Finset.univ
          (fun i ↦ u (Fin.castLE (le_max_left k₁ k₂) i)) fun i _ ↦ Finset.mem_univ i
        map_add' := fun _ _ ↦ by ext i; simp [Finsupp.onFinset_apply]
        map_smul' := fun _ _ ↦ by ext i; simp [Finsupp.onFinset_apply] }
    have hret₁ : ∀ u : Fin k₁ →₀ R₁, ret₁ (emb₁ u) = u := fun u ↦
      Finsupp.ext fun i ↦ by
        simp only [ret₁, emb₁, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.onFinset_apply,
          Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta]
    let emb₂ : (Fin k₂ →₀ R₂) →ₗ[R₂] (Fin k →₀ R₂) :=
      { toFun := fun u ↦ Finsupp.onFinset Finset.univ
          (fun j ↦ if h : (j : ℕ) < k₂ then u ⟨j, h⟩ else 0) fun j _ ↦ Finset.mem_univ j
        map_add' := fun _ _ ↦ Finsupp.ext fun j ↦ by
          simp only [Finsupp.onFinset_apply, Finsupp.add_apply]
          split_ifs <;> simp
        map_smul' := fun _ _ ↦ Finsupp.ext fun j ↦ by
          simp only [Finsupp.onFinset_apply, Finsupp.smul_apply, RingHom.id_apply]
          split_ifs <;> simp }
    let ret₂ : (Fin k →₀ R₂) →ₗ[R₂] (Fin k₂ →₀ R₂) :=
      { toFun := fun u ↦ Finsupp.onFinset Finset.univ
          (fun i ↦ u (Fin.castLE (le_max_right k₁ k₂) i)) fun i _ ↦ Finset.mem_univ i
        map_add' := fun _ _ ↦ by ext i; simp [Finsupp.onFinset_apply]
        map_smul' := fun _ _ ↦ by ext i; simp [Finsupp.onFinset_apply] }
    have hret₂ : ∀ u : Fin k₂ →₀ R₂, ret₂ (emb₂ u) = u := fun u ↦
      Finsupp.ext fun i ↦ by
        simp only [ret₂, emb₂, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.onFinset_apply,
          Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta]
    let gTot := (finsuppProdEquiv R₁ R₂ k).symm.toLinearMap.comp
      ((prodModMap (emb₁.comp g₁) (emb₂.comp g₂)).comp (peirceEquiv (M := P)).toLinearMap)
    let hTot := (prodModMap (h₁.comp ret₁) (h₂.comp ret₂)).comp
      (finsuppProdEquiv R₁ R₂ k).toLinearMap
    refine ⟨k, gTot, hTot, ?_⟩
    have hf'_eq := prodModMap_fst_snd f'
    apply LinearMap.ext
    intro p
    have htot_p : hTot (gTot p) = (prodModMap (h₁.comp ret₁) (h₂.comp ret₂))
        ((prodModMap (emb₁.comp g₁) (emb₂.comp g₂)) (peirceEquiv p)) := by
      change (prodModMap (h₁.comp ret₁) (h₂.comp ret₂))
        ((finsuppProdEquiv R₁ R₂ k) ((finsuppProdEquiv R₁ R₂ k).symm _)) = _
      rw [LinearEquiv.apply_symm_apply]
      rfl
    have hp : f p = f' (peirceEquiv p) := by
      change f p = f ((peirceEquiv (M := P)).symm (peirceEquiv p))
      rw [LinearEquiv.symm_apply_apply]
    rw [hp, ← hf'_eq]
    refine Eq.trans ?_ htot_p.symm
    refine ProdMod.ext ?_ ?_
    · change (prodModFstHom f') (peirceEquiv p).fst = h₁ (ret₁ (emb₁ (g₁ (peirceEquiv p).fst)))
      rw [hret₁]
      exact LinearMap.congr_fun hgh₁ (peirceEquiv p).fst
    · change (prodModSndHom f') (peirceEquiv p).snd = h₂ (ret₂ (emb₂ (g₂ (peirceEquiv p).snd)))
      rw [hret₂]
      exact LinearMap.congr_fun hgh₂ (peirceEquiv p).snd

private def prodModCokerEquiv {R₁ R₂ A₁ A₂ B₁ B₂ : Type u} [CommRing R₁] [CommRing R₂]
    [AddCommGroup A₁] [Module R₁ A₁] [AddCommGroup A₂] [Module R₂ A₂]
    [AddCommGroup B₁] [Module R₁ B₁] [AddCommGroup B₂] [Module R₂ B₂]
    (i₁ : A₁ →ₗ[R₁] B₁) (i₂ : A₂ →ₗ[R₂] B₂) :
    (ProdMod R₁ R₂ B₁ B₂ ⧸ LinearMap.range (prodModMap i₁ i₂)) ≃ₗ[R₁ × R₂]
      ProdMod R₁ R₂ (B₁ ⧸ LinearMap.range i₁) (B₂ ⧸ LinearMap.range i₂) := by
  let qMap : ProdMod R₁ R₂ B₁ B₂ →ₗ[R₁ × R₂]
      ProdMod R₁ R₂ (B₁ ⧸ LinearMap.range i₁) (B₂ ⧸ LinearMap.range i₂) :=
    prodModMap (LinearMap.range i₁).mkQ (LinearMap.range i₂).mkQ
  have hq_surj : Function.Surjective qMap := fun y ↦ by
    obtain ⟨b₁, hb₁⟩ := Submodule.Quotient.mk_surjective _ y.fst
    obtain ⟨b₂, hb₂⟩ := Submodule.Quotient.mk_surjective _ y.snd
    exact ⟨⟨b₁, b₂⟩, ProdMod.ext hb₁ hb₂⟩
  have hq_ker : LinearMap.ker qMap = LinearMap.range (prodModMap i₁ i₂) := by
    ext b
    rw [LinearMap.mem_ker]
    change (⟨(LinearMap.range i₁).mkQ b.fst, (LinearMap.range i₂).mkQ b.snd⟩ :
      ProdMod R₁ R₂ _ _) = 0 ↔ b ∈ LinearMap.range (prodModMap i₁ i₂)
    constructor
    · intro hb0
      have hb₁ : (LinearMap.range i₁).mkQ b.fst = 0 := congrArg ProdMod.fst hb0
      have hb₂ : (LinearMap.range i₂).mkQ b.snd = 0 := congrArg ProdMod.snd hb0
      obtain ⟨a₁, ha₁⟩ := (Submodule.Quotient.mk_eq_zero _).mp hb₁
      obtain ⟨a₂, ha₂⟩ := (Submodule.Quotient.mk_eq_zero _).mp hb₂
      exact ⟨⟨a₁, a₂⟩, ProdMod.ext ha₁ ha₂⟩
    · rintro ⟨a, rfl⟩
      exact ProdMod.ext
        ((Submodule.Quotient.mk_eq_zero _).mpr ⟨a.fst, rfl⟩)
        ((Submodule.Quotient.mk_eq_zero _).mpr ⟨a.snd, rfl⟩)
  exact (Submodule.quotEquivOfEq _ _ hq_ker.symm).trans (qMap.quotKerEquivOfSurjective hq_surj)

private theorem prodMod_isCotorsion_iff {R₁ R₂ C₁ C₂ : Type u} [CommRing R₁] [CommRing R₂]
    [IsNoetherianRing R₁] [IsNoetherianRing R₂]
    [AddCommGroup C₁] [Module R₁ C₁] [AddCommGroup C₂] [Module R₂ C₂] :
    Module.IsCotorsion (R₁ × R₂) (ProdMod R₁ R₂ C₁ C₂) ↔
      Module.IsCotorsion R₁ C₁ ∧ Module.IsCotorsion R₂ C₂ := by
  simp only [Module.isCotorsion_iff, LinearMap.isRelInjective_iff]
  constructor
  · intro hCot
    refine ⟨fun A₁ B₁ _ _ _ _ i₁ hi₁ hFlat₁ φ₁ ↦ ?_, fun A₂ B₂ _ _ _ _ i₂ hi₂ hFlat₂ φ₂ ↦ ?_⟩
    · let i := prodModMap i₁ (LinearMap.id : PUnit →ₗ[R₂] PUnit)
      have hi : Function.Injective i := fun x y h ↦
        ProdMod.ext (hi₁ (congrArg ProdMod.fst h)) (Subsingleton.elim _ _)
      have hFlatZ :
          Module.IsFlat R₂ (PUnit ⧸ LinearMap.range (LinearMap.id : PUnit →ₗ[R₂] PUnit)) :=
        (Module.isFlat_iff _ _).mpr fun _ _ _ _ _ ↦
          ⟨0, 0, 0, LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
      have hFlatQ : Module.IsFlat (R₁ × R₂) (ProdMod R₁ R₂ B₁ PUnit ⧸ LinearMap.range i) :=
        (isFlat_congr (prodModCokerEquiv i₁ LinearMap.id)).mpr
          (prodMod_isFlat_iff.mpr ⟨hFlat₁, hFlatZ⟩)
      obtain ⟨ψ, hψ⟩ := hCot i hi hFlatQ (prodModMap φ₁ (0 : PUnit →ₗ[R₂] C₂))
      refine ⟨prodModFstHom ψ, LinearMap.ext fun a₁ ↦ ?_⟩
      exact congrArg ProdMod.fst (LinearMap.congr_fun hψ ⟨a₁, PUnit.unit⟩)
    · let i := prodModMap (LinearMap.id : PUnit →ₗ[R₁] PUnit) i₂
      have hi : Function.Injective i := fun x y h ↦
        ProdMod.ext (Subsingleton.elim _ _) (hi₂ (congrArg ProdMod.snd h))
      have hFlatZ :
          Module.IsFlat R₁ (PUnit ⧸ LinearMap.range (LinearMap.id : PUnit →ₗ[R₁] PUnit)) :=
        (Module.isFlat_iff _ _).mpr fun _ _ _ _ _ ↦
          ⟨0, 0, 0, LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
      have hFlatQ : Module.IsFlat (R₁ × R₂) (ProdMod R₁ R₂ PUnit B₂ ⧸ LinearMap.range i) :=
        (isFlat_congr (prodModCokerEquiv LinearMap.id i₂)).mpr
          (prodMod_isFlat_iff.mpr ⟨hFlatZ, hFlat₂⟩)
      obtain ⟨ψ, hψ⟩ := hCot i hi hFlatQ (prodModMap (0 : PUnit →ₗ[R₁] C₁) φ₂)
      refine ⟨prodModSndHom ψ, LinearMap.ext fun a₂ ↦ ?_⟩
      exact congrArg ProdMod.snd (LinearMap.congr_fun hψ ⟨PUnit.unit, a₂⟩)
  · rintro ⟨hCot₁, hCot₂⟩ A B _ _ _ _ i hi hFlatQ φ
    let i' := (peirceEquiv (M := B)).toLinearMap.comp
      (i.comp (peirceEquiv (M := A)).symm.toLinearMap)
    have hi' : Function.Injective i' :=
      (peirceEquiv (M := B)).injective.comp (hi.comp (peirceEquiv (M := A)).symm.injective)
    let i₁ := prodModFstHom i'
    let i₂ := prodModSndHom i'
    have hi'_eq : prodModMap i₁ i₂ = i' := prodModMap_fst_snd i'
    have hi₁ : Function.Injective i₁ := fun x y h ↦ by
      have hxy : i' ⟨x, 0⟩ = i' ⟨y, 0⟩ := by rw [← hi'_eq]; exact ProdMod.ext h rfl
      exact congrArg ProdMod.fst (hi' hxy)
    have hi₂ : Function.Injective i₂ := fun x y h ↦ by
      have hxy : i' ⟨0, x⟩ = i' ⟨0, y⟩ := by rw [← hi'_eq]; exact ProdMod.ext rfl h
      exact congrArg ProdMod.snd (hi' hxy)
    let qEquiv₁ : (B ⧸ LinearMap.range i) ≃ₗ[R₁ × R₂]
        (ProdMod R₁ R₂ (Comp₁ R₁ R₂ B) (Comp₂ R₁ R₂ B) ⧸ LinearMap.range (prodModMap i₁ i₂)) := by
      let fQ : B →ₗ[R₁ × R₂]
          (ProdMod R₁ R₂ (Comp₁ R₁ R₂ B) (Comp₂ R₁ R₂ B) ⧸ LinearMap.range (prodModMap i₁ i₂)) :=
        (LinearMap.range (prodModMap i₁ i₂)).mkQ.comp (peirceEquiv (M := B)).toLinearMap
      have hfQ_surj : Function.Surjective fQ :=
        (Submodule.Quotient.mk_surjective _).comp (peirceEquiv (M := B)).surjective
      have hfQ_ker : LinearMap.ker fQ = LinearMap.range i := by
        ext b
        rw [LinearMap.mem_ker]
        change (LinearMap.range (prodModMap i₁ i₂)).mkQ (peirceEquiv b) = 0 ↔ b ∈ LinearMap.range i
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hi'_eq]
        constructor
        · rintro ⟨z, hz⟩
          refine ⟨(peirceEquiv (R₁ := R₁) (R₂ := R₂) (M := A)).symm z, ?_⟩
          apply (peirceEquiv (R₁ := R₁) (R₂ := R₂) (M := B)).injective
          exact hz
        · rintro ⟨a, rfl⟩
          refine ⟨peirceEquiv a, ?_⟩
          change peirceEquiv (i ((peirceEquiv (M := A)).symm (peirceEquiv a))) = peirceEquiv (i a)
          rw [LinearEquiv.symm_apply_apply]
      exact (Submodule.quotEquivOfEq _ _ hfQ_ker.symm).trans (fQ.quotKerEquivOfSurjective hfQ_surj)
    have hFlatProd : Module.IsFlat (R₁ × R₂)
        (ProdMod R₁ R₂ (Comp₁ R₁ R₂ B ⧸ LinearMap.range i₁)
          (Comp₂ R₁ R₂ B ⧸ LinearMap.range i₂)) :=
      (isFlat_congr (qEquiv₁.trans (prodModCokerEquiv i₁ i₂))).mp hFlatQ
    obtain ⟨hFlat₁, hFlat₂⟩ := prodMod_isFlat_iff.mp hFlatProd
    let φ' := φ.comp (peirceEquiv (M := A)).symm.toLinearMap
    obtain ⟨ψ₁, hψ₁⟩ := hCot₁ i₁ hi₁ hFlat₁ (prodModFstHom φ')
    obtain ⟨ψ₂, hψ₂⟩ := hCot₂ i₂ hi₂ hFlat₂ (prodModSndHom φ')
    refine ⟨(prodModMap ψ₁ ψ₂).comp (peirceEquiv (M := B)).toLinearMap, ?_⟩
    have hcomp : (prodModMap ψ₁ ψ₂).comp i' = φ' := by
      rw [← hi'_eq, ← prodModMap_fst_snd φ']
      apply LinearMap.ext
      intro z
      refine ProdMod.ext ?_ ?_
      · change (ψ₁.comp i₁) z.fst = (prodModFstHom φ') z.fst
        exact LinearMap.congr_fun hψ₁ z.fst
      · change (ψ₂.comp i₂) z.snd = (prodModSndHom φ') z.snd
        exact LinearMap.congr_fun hψ₂ z.snd
    apply LinearMap.ext
    intro a
    have ha := LinearMap.congr_fun hcomp (peirceEquiv a)
    change (prodModMap ψ₁ ψ₂) (peirceEquiv (i ((peirceEquiv (M := A)).symm (peirceEquiv a)))) =
      φ ((peirceEquiv (M := A)).symm (peirceEquiv a)) at ha
    rw [LinearEquiv.symm_apply_apply] at ha
    exact ha

/-- Componentwise characterization of `𝓒_{R₁ × R₂} = Cot(R₁ × R₂)` over a binary product of
commutative Noetherian rings (`inverse_limits_note.tex:L529-530`). -/
theorem prod_classC_eq_cotorsion_iff {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    [IsNoetherianRing R₁] [IsNoetherianRing R₂] :
    (∀ (M : Type u) [AddCommGroup M] [Module (R₁ × R₂) M],
        IsSummandOfCountableSurjectiveInjectiveLimit (R₁ × R₂) M ↔
          Module.IsCotorsion (R₁ × R₂) M) ↔
      (∀ (M₁ : Type u) [AddCommGroup M₁] [Module R₁ M₁],
        IsSummandOfCountableSurjectiveInjectiveLimit R₁ M₁ ↔ Module.IsCotorsion R₁ M₁) ∧
      (∀ (M₂ : Type u) [AddCommGroup M₂] [Module R₂ M₂],
        IsSummandOfCountableSurjectiveInjectiveLimit R₂ M₂ ↔ Module.IsCotorsion R₂ M₂) := by
  constructor
  · intro hProd
    refine ⟨fun M₁ _ _ ↦ ?_, fun M₂ _ _ ↦ ?_⟩
    · have h1 := hProd (ProdMod R₁ R₂ M₁ PUnit)
      have hCPUnit : IsSummandOfCountableSurjectiveInjectiveLimit R₂ PUnit := by
        have _ : Module.Injective R₂ PUnit :=
          ⟨fun _ _ _ _ _ _ _ _ _ ↦ ⟨0, fun _ ↦ Subsingleton.elim _ _⟩⟩
        exact (IsCountableSurjectiveInjectiveLimit.of_injective
          ).isSummandOfCountableSurjectiveInjectiveLimit
      have hCotPUnit : Module.IsCotorsion R₂ PUnit :=
        (Module.isCotorsion_iff _ _).mpr fun _ _ _ _ _ _ _ _ _ ↦
          (LinearMap.isRelInjective_iff _ _).mpr fun _ ↦
            ⟨0, LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
      rw [prodMod_classC_iff, prodMod_isCotorsion_iff] at h1
      exact ⟨fun h ↦ (h1.mp ⟨h, hCPUnit⟩).1, fun h ↦ (h1.mpr ⟨h, hCotPUnit⟩).1⟩
    · have h2 := hProd (ProdMod R₁ R₂ PUnit M₂)
      have hCPUnit : IsSummandOfCountableSurjectiveInjectiveLimit R₁ PUnit := by
        have _ : Module.Injective R₁ PUnit :=
          ⟨fun _ _ _ _ _ _ _ _ _ ↦ ⟨0, fun _ ↦ Subsingleton.elim _ _⟩⟩
        exact (IsCountableSurjectiveInjectiveLimit.of_injective
          ).isSummandOfCountableSurjectiveInjectiveLimit
      have hCotPUnit : Module.IsCotorsion R₁ PUnit :=
        (Module.isCotorsion_iff _ _).mpr fun _ _ _ _ _ _ _ _ _ ↦
          (LinearMap.isRelInjective_iff _ _).mpr fun _ ↦
            ⟨0, LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
      rw [prodMod_classC_iff, prodMod_isCotorsion_iff] at h2
      exact ⟨fun h ↦ (h2.mp ⟨hCPUnit, h⟩).2, fun h ↦ (h2.mpr ⟨hCotPUnit, h⟩).2⟩
  · rintro ⟨h₁, h₂⟩ M _ _
    let eP := peirceEquiv (R₁ := R₁) (R₂ := R₂) (M := M)
    rw [IsSummandOfCountableSurjectiveInjectiveLimit.congr eP, isCotorsion_congr eP,
      prodMod_classC_iff, prodMod_isCotorsion_iff, h₁, h₂]

/-- Componentwise injective stabilization `D × C ∈ 𝓛_{R₁ × R₂}` for cotorsion modules over a
binary product of commutative Noetherian rings (`inverse_limits_note.tex:L529-530`). -/
theorem prod_stabilization {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    [IsNoetherianRing R₁] [IsNoetherianRing R₂]
    (hStab₁ : ∀ (C₁ : Type u) [AddCommGroup C₁] [Module R₁ C₁], Module.IsCotorsion R₁ C₁ →
      ∃ (D₁ : Type u) (_ : AddCommGroup D₁) (_ : Module R₁ D₁),
        Module.Injective R₁ D₁ ∧ IsCountableSurjectiveInjectiveLimit R₁ (D₁ × C₁))
    (hStab₂ : ∀ (C₂ : Type u) [AddCommGroup C₂] [Module R₂ C₂], Module.IsCotorsion R₂ C₂ →
      ∃ (D₂ : Type u) (_ : AddCommGroup D₂) (_ : Module R₂ D₂),
        Module.Injective R₂ D₂ ∧ IsCountableSurjectiveInjectiveLimit R₂ (D₂ × C₂))
    (C : Type u) [AddCommGroup C] [Module (R₁ × R₂) C]
    (hC : Module.IsCotorsion (R₁ × R₂) C) :
    ∃ (D : Type u) (_ : AddCommGroup D) (_ : Module (R₁ × R₂) D),
      Module.Injective (R₁ × R₂) D ∧
      IsCountableSurjectiveInjectiveLimit (R₁ × R₂) (D × C) := by
  have hCotP : Module.IsCotorsion (R₁ × R₂) (ProdMod R₁ R₂ (Comp₁ R₁ R₂ C) (Comp₂ R₁ R₂ C)) :=
    (isCotorsion_congr (peirceEquiv (M := C))).mp hC
  obtain ⟨hCot₁, hCot₂⟩ := prodMod_isCotorsion_iff.mp hCotP
  obtain ⟨D₁, _, _, hInj₁, hDC₁⟩ := hStab₁ (Comp₁ R₁ R₂ C) hCot₁
  obtain ⟨D₂, _, _, hInj₂, hDC₂⟩ := hStab₂ (Comp₂ R₁ R₂ C) hCot₂
  let D := ProdMod R₁ R₂ D₁ D₂
  have hInjD : Module.Injective (R₁ × R₂) D := prodMod_injective_iff.mpr ⟨hInj₁, hInj₂⟩
  have hLimProd : IsCountableSurjectiveInjectiveLimit (R₁ × R₂)
      (ProdMod R₁ R₂ (D₁ × Comp₁ R₁ R₂ C) (D₂ × Comp₂ R₁ R₂ C)) :=
    prodMod_classL_iff.mpr ⟨hDC₁, hDC₂⟩
  let eSwap : ProdMod R₁ R₂ (D₁ × Comp₁ R₁ R₂ C) (D₂ × Comp₂ R₁ R₂ C) ≃ₗ[R₁ × R₂] D × C :=
    { toFun := fun z ↦ (⟨z.fst.1, z.snd.1⟩, (peirceEquiv (M := C)).symm ⟨z.fst.2, z.snd.2⟩)
      invFun := fun w ↦
        ⟨(w.1.fst, (peirceEquiv w.2).fst), (w.1.snd, (peirceEquiv w.2).snd)⟩
      map_add' := fun x y ↦ Prod.ext rfl (by
        have ha : (⟨(x + y).fst.2, (x + y).snd.2⟩ : ProdMod R₁ R₂ _ _) =
            ⟨x.fst.2, x.snd.2⟩ + ⟨y.fst.2, y.snd.2⟩ := rfl
        rw [ha, map_add]
        rfl)
      map_smul' := fun r x ↦ Prod.ext rfl (by
        have hs : (⟨(r • x).fst.2, (r • x).snd.2⟩ : ProdMod R₁ R₂ _ _) =
            r • ⟨x.fst.2, x.snd.2⟩ := rfl
        rw [hs, map_smul]
        rfl)
      left_inv := fun z ↦ by
        ext <;> simp
      right_inv := fun w ↦ Prod.ext rfl (by
        change (peirceEquiv (M := C)).symm ⟨(peirceEquiv w.2).fst, (peirceEquiv w.2).snd⟩ = w.2
        have heq : (⟨(peirceEquiv w.2).fst, (peirceEquiv w.2).snd⟩ : ProdMod R₁ R₂ _ _) =
            peirceEquiv w.2 := rfl
        rw [heq, LinearEquiv.symm_apply_apply]) }
  exact ⟨D, inferInstance, inferInstance, hInjD, hLimProd.of_linearEquiv eSwap⟩

/-- Canonical equivalence `PrimeSpectrum (R₁ × R₂) ≃ PrimeSpectrum R₁ ⊕ PrimeSpectrum R₂`
(`inverse_limits_note.tex:L531`). -/
@[expose] def primeSpectrumProdEquiv (R₁ R₂ : Type u) [CommRing R₁] [CommRing R₂] :
    PrimeSpectrum (R₁ × R₂) ≃ PrimeSpectrum R₁ ⊕ PrimeSpectrum R₂ := by
  classical
  let sndIdeal : PrimeSpectrum (R₁ × R₂) → Ideal R₂ := fun P ↦
    { carrier := { r₂ : R₂ | ((0 : R₁), r₂) ∈ P.asIdeal }
      zero_mem' := P.asIdeal.zero_mem
      add_mem' := fun {a b} ha hb ↦ by
        have heq : ((0 : R₁), a + b) = (0, a) + (0, b) := Prod.ext (add_zero 0).symm rfl
        change ((0 : R₁), a + b) ∈ P.asIdeal
        rw [heq]
        exact P.asIdeal.add_mem ha hb
      smul_mem' := fun c {a} ha ↦ by
        have heq : ((0 : R₁), c • a) = (0, c) * (0, a) := Prod.ext (zero_mul 0).symm rfl
        change ((0 : R₁), c • a) ∈ P.asIdeal
        rw [heq]
        exact P.asIdeal.mul_mem_left (0, c) ha }
  let fstIdeal : PrimeSpectrum (R₁ × R₂) → Ideal R₁ := fun P ↦
    { carrier := { r₁ : R₁ | (r₁, (0 : R₂)) ∈ P.asIdeal }
      zero_mem' := P.asIdeal.zero_mem
      add_mem' := fun {a b} ha hb ↦ by
        have heq : (a + b, (0 : R₂)) = (a, 0) + (b, 0) := Prod.ext rfl (add_zero 0).symm
        change (a + b, (0 : R₂)) ∈ P.asIdeal
        rw [heq]
        exact P.asIdeal.add_mem ha hb
      smul_mem' := fun c {a} ha ↦ by
        have heq : (c • a, (0 : R₂)) = (c, 0) * (a, 0) := Prod.ext rfl (zero_mul 0).symm
        change (c • a, (0 : R₂)) ∈ P.asIdeal
        rw [heq]
        exact P.asIdeal.mul_mem_left (c, 0) ha }
  have hsnd_prime : ∀ (P : PrimeSpectrum (R₁ × R₂)),
      ((1 : R₁), (0 : R₂)) ∈ P.asIdeal → (sndIdeal P).IsPrime := fun P h10 ↦ by
    refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
    · have h01 : (1 : R₂) ∈ sndIdeal P := htop.symm ▸ Submodule.mem_top
      have h11 : (1 : R₁ × R₂) = ((1 : R₁), 0) + (0, 1) :=
        Prod.ext (add_zero 1).symm (zero_add 1).symm
      exact P.isPrime.one_notMem (h11 ▸ P.asIdeal.add_mem h10 h01)
    · have hmul : ((0 : R₁), a) * (0, b) ∈ P.asIdeal := by
        have heq : ((0 : R₁), a) * (0, b) = (0, a * b) := Prod.ext (zero_mul 0) rfl
        rw [heq]
        exact hab
      exact P.isPrime.mem_or_mem hmul
  have hfst_prime : ∀ (P : PrimeSpectrum (R₁ × R₂)),
      ((1 : R₁), (0 : R₂)) ∉ P.asIdeal → (fstIdeal P).IsPrime := fun P hn10 ↦ by
    refine ⟨fun htop ↦ hn10 (show (1 : R₁) ∈ fstIdeal P from htop.symm ▸ Submodule.mem_top),
      fun {a b} hab ↦ ?_⟩
    have hmul : (a, (0 : R₂)) * (b, 0) ∈ P.asIdeal := by
      have heq : (a, (0 : R₂)) * (b, 0) = (a * b, 0) := Prod.ext rfl (zero_mul 0)
      rw [heq]
      exact hab
    exact P.isPrime.mem_or_mem hmul
  refine
    { toFun := fun P ↦
        if h10 : ((1 : R₁), (0 : R₂)) ∈ P.asIdeal then
          Sum.inr ⟨sndIdeal P, hsnd_prime P h10⟩
        else
          Sum.inl ⟨fstIdeal P, hfst_prime P h10⟩
      invFun := fun s ↦ match s with
        | Sum.inl p₁ => ⟨p₁.asIdeal.comap (RingHom.fst R₁ R₂), p₁.isPrime.comap _⟩
        | Sum.inr p₂ => ⟨p₂.asIdeal.comap (RingHom.snd R₁ R₂), p₂.isPrime.comap _⟩
      left_inv := fun P ↦ by
        by_cases h10 : ((1 : R₁), (0 : R₂)) ∈ P.asIdeal
        · simp only [h10, ↓reduceDIte]
          apply PrimeSpectrum.ext
          ext ⟨r₁, r₂⟩
          change (0, r₂) ∈ P.asIdeal ↔ (r₁, r₂) ∈ P.asIdeal
          have hdec : (r₁, r₂) = (r₁, 0) * (1, 0) + (0, r₂) :=
            Prod.ext (by dsimp; ring) (by dsimp; ring)
          have hr10 : (r₁, (0 : R₂)) * (1, 0) ∈ P.asIdeal := P.asIdeal.mul_mem_left _ h10
          constructor
          · intro h0r
            exact hdec ▸ P.asIdeal.add_mem hr10 h0r
          · intro hrr
            have hsub : (0, r₂) = (r₁, r₂) - (r₁, 0) * (1, 0) :=
              Prod.ext (by dsimp; ring) (by dsimp; ring)
            exact hsub ▸ P.asIdeal.sub_mem hrr hr10
        · simp only [h10, ↓reduceDIte]
          have h01 : ((0 : R₁), (1 : R₂)) ∈ P.asIdeal := by
            have hprod0 : ((1 : R₁), (0 : R₂)) * (0, 1) ∈ P.asIdeal := by
              have hz : ((1 : R₁), (0 : R₂)) * (0, 1) = 0 := Prod.ext (mul_zero 1) (zero_mul 1)
              exact hz ▸ P.asIdeal.zero_mem
            exact (P.isPrime.mem_or_mem hprod0).resolve_left h10
          apply PrimeSpectrum.ext
          ext ⟨r₁, r₂⟩
          change (r₁, 0) ∈ P.asIdeal ↔ (r₁, r₂) ∈ P.asIdeal
          have hdec : (r₁, r₂) = (r₁, 0) + (0, r₂) * (0, 1) :=
            Prod.ext (by dsimp; ring) (by dsimp; ring)
          have h0r : ((0 : R₁), r₂) * (0, 1) ∈ P.asIdeal := P.asIdeal.mul_mem_left _ h01
          constructor
          · intro hr0
            exact hdec ▸ P.asIdeal.add_mem hr0 h0r
          · intro hrr
            have hsub : (r₁, (0 : R₂)) = (r₁, r₂) - (0, r₂) * (0, 1) :=
              Prod.ext (by dsimp; ring) (by dsimp; ring)
            exact hsub ▸ P.asIdeal.sub_mem hrr h0r
      right_inv := fun s ↦ by
        rcases s with p₁ | p₂
        · have hn10 : ((1 : R₁), (0 : R₂)) ∉ p₁.asIdeal.comap (RingHom.fst R₁ R₂) :=
            p₁.isPrime.one_notMem
          simp only [hn10, ↓reduceDIte]
          congr 1
        · have h10 : ((1 : R₁), (0 : R₂)) ∈ p₂.asIdeal.comap (RingHom.snd R₁ R₂) :=
            p₂.asIdeal.zero_mem
          simp only [h10, ↓reduceDIte]
          congr 1 }

/-- Countability of `PrimeSpectrum (R₁ × R₂)` decomposes componentwise across `R₁` and `R₂`
(`inverse_limits_note.tex:L531`). -/
theorem prod_card_primeSpectrum_le_aleph0_iff {R₁ R₂ : Type u}
    [CommRing R₁] [CommRing R₂] :
    #(PrimeSpectrum (R₁ × R₂)) ≤ ℵ₀ ↔
      #(PrimeSpectrum R₁) ≤ ℵ₀ ∧ #(PrimeSpectrum R₂) ≤ ℵ₀ := by
  simp only [Cardinal.mk_le_aleph0_iff,
    Equiv.countable_iff (primeSpectrumProdEquiv R₁ R₂)]
  exact ⟨fun _ ↦
    ⟨Function.Injective.countable
      (f := (Sum.inl : PrimeSpectrum R₁ → PrimeSpectrum R₁ ⊕ PrimeSpectrum R₂)) Sum.inl_injective,
     Function.Injective.countable
      (f := (Sum.inr : PrimeSpectrum R₂ → PrimeSpectrum R₁ ⊕ PrimeSpectrum R₂)) Sum.inr_injective⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

end BinaryProductTransport

end Papers.arxiv_2609_36089

end
