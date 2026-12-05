module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, Alexander Van Werde, "On the
   satisfaction frequency of spectral characterization conditions", arXiv:2603.26932v1,
   https://arxiv.org/abs/2603.26932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2603_26932.MaximalIdealsPoly

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# `p`-adic Group Pieces `G_p` and Local Module Pieces `𝓜_{p, β}`

This module formalizes the `p`-adic group piece `G_p := G ⊗_ℤ ℤ_[p]`, the local module piece
`𝓜_{p, β} := 𝓜 ⊗_{ℤ[X]} R_{p, β}`, cyclic `p`-adic group calculations, and the finite-group
splitting `G ≃+ ⨁_p G_p` in Section 2.3 (`sec: PrelimOnModules`) and Appendix A
(`apx: proofModuleMpMpbeta`) of Nikita Lvov and Alexander Van Werde, *On the satisfaction
frequency of spectral characterization conditions* (`arXiv:2603.26932v1`), under standard Lean
axioms.

## Main declarations

* `padicGroupPiece`, `localModulePiece`, `localModulePieceCongr`,
  `localModulePieceEquivPadicTensor`: `G_p := G ⊗_ℤ ℤ_[p]`, `𝓜_{p, β} := 𝓜 ⊗_{ℤ[X]} R_{p, β}`,
  their canonical `ℤ_[p]`-, `ℤ[X]`-, `ℤ_[p][X]`-, and `R_{p, β}`-module structures, lift
  invariance, and the associativity isomorphism `𝓜_{p, β} ≃ₗ[ℤ[X]] 𝓜_p ⊗_{ℤ_[p][X]} R_{p, β}`.
* `padicGroupPieceQuotPrimePowEquivZMod`, `padicGroupPieceQuotPrimePowEquivSelf`,
  `isUnit_natCast_padicInt_of_coprime`, `subsingleton_padicGroupPiece_quot_of_coprime`,
  `padicValNat_eq_sSup_dvd`, `padicCyclicPiece`, `padicGroupPieceQuotSpanNatEquiv`,
  `padicGroupPieceOfDirectSumCyclic`, `padicGroupPieceOfPiCyclic`,
  `finiteAddCommGroupEquivDirectSumPadicPiece`: cyclic `p`-adic piece calculations, `sSup`
  characterization of `p`-adic valuations, direct-sum decomposition of `G_p`, and canonical
  splitting `G ≃+ ⨁_p G_p` for finite commutative groups.

## Source correspondence

* Section 2.3 (`sec: PrelimOnModules`), Display `eq: Def_NotationGpMpbeta` and Appendix A line
  1820: `padicGroupPiece`, `localModulePiece`, `localModulePieceCongr`,
  `localModulePieceEquivPadicTensor`.
* Section 2.3, Lemma 2.2 (`lem: GroupGp`, lines 453–462) and finite-group splitting (line 463):
  `padicGroupPieceQuotPrimePowEquivZMod`, `padicGroupPieceQuotPrimePowEquivSelf`,
  `isUnit_natCast_padicInt_of_coprime`, `subsingleton_padicGroupPiece_quot_of_coprime`,
  `padicValNat_eq_sSup_dvd`, `padicCyclicPiece`, `padicGroupPieceQuotSpanNatEquiv`,
  `padicGroupPieceOfDirectSumCyclic`, `padicGroupPieceOfPiCyclic`,
  `finiteAddCommGroupEquivDirectSumPadicPiece`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_26932

open Polynomial TensorProduct DirectSum

universe u v

/-! ### `p`-adic group pieces `G_p := G ⊗_ℤ ℤ_[p]` and `ℤ_[p][X]`-module structure -/

/-- The `p`-adic piece `G_p := G ⊗_ℤ ℤ_[p]` of an additive commutative group `G`. -/
@[expose] def padicGroupPiece (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] : Type u :=
  TensorProduct ℤ G ℤ_[p]

theorem padicGroupPiece_def (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] :
    padicGroupPiece p G = TensorProduct ℤ G ℤ_[p] := rfl

namespace padicGroupPiece

section Group

variable (p : ℕ) [Fact p.Prime]

noncomputable instance instAddCommGroup (G : Type u) [AddCommGroup G] :
    AddCommGroup (padicGroupPiece p G) :=
  inferInstanceAs (AddCommGroup (TensorProduct ℤ G ℤ_[p]))

/-- Canonical `ℤ`-linear identification with `TensorProduct ℤ G ℤ_[p]`. -/
@[expose] noncomputable def equivTensorProduct (G : Type u) [AddCommGroup G] :
    padicGroupPiece p G ≃ₗ[ℤ] TensorProduct ℤ G ℤ_[p] :=
  LinearEquiv.refl ℤ _

/-- Elementary tensor `g ⊗ₜ[ℤ] z` inside `padicGroupPiece p G`. -/
@[expose] noncomputable def tmul {G : Type u} [AddCommGroup G] (g : G) (z : ℤ_[p]) :
    padicGroupPiece p G :=
  g ⊗ₜ[ℤ] z

/-- Induction principle on `padicGroupPiece p G` preserving the wrapper type. -/
@[elab_as_elim]
theorem induction_on {G : Type u} [AddCommGroup G] {motive : padicGroupPiece p G → Prop}
    (x : padicGroupPiece p G)
    (tmul : ∀ (g : G) (z : ℤ_[p]), motive (tmul p g z))
    (add : ∀ x y : padicGroupPiece p G, motive x → motive y → motive (x + y)) :
    motive x :=
  TensorProduct.inductionOn x tmul add

@[simp] theorem tmul_add_left {G : Type u} [AddCommGroup G] (g₁ g₂ : G) (z : ℤ_[p]) :
    tmul p (g₁ + g₂) z = tmul p g₁ z + tmul p g₂ z :=
  TensorProduct.add_tmul g₁ g₂ z

@[simp] theorem tmul_add_right {G : Type u} [AddCommGroup G] (g : G) (z₁ z₂ : ℤ_[p]) :
    tmul p g (z₁ + z₂) = tmul p g z₁ + tmul p g z₂ :=
  TensorProduct.tmul_add g z₁ z₂

@[simp] theorem tmul_zero_left (G : Type u) [AddCommGroup G] (z : ℤ_[p]) :
    tmul p (0 : G) z = 0 := by
  have h := tmul_add_left p (0 : G) 0 z
  simpa using h.symm

@[simp] theorem tmul_zero_right {G : Type u} [AddCommGroup G] (g : G) :
    tmul p g 0 = 0 :=
  TensorProduct.tmul_zero ℤ_[p] g

theorem zsmul_tmul {G : Type u} [AddCommGroup G] (n : ℤ) (g : G) (z : ℤ_[p]) :
    n • tmul p g z = tmul p (n • g) z :=
  TensorProduct.smul_tmul' n g z

theorem tmul_zsmul {G : Type u} [AddCommGroup G] (n : ℤ) (g : G) (z : ℤ_[p]) :
    tmul p g (n • z) = n • tmul p g z :=
  TensorProduct.tmul_smul n g z

noncomputable instance instModulePadicInt (G : Type u) [AddCommGroup G] :
    Module ℤ_[p] (padicGroupPiece p G) :=
  AddEquiv.module ℤ_[p] (TensorProduct.comm ℤ ℤ_[p] G).symm.toAddEquiv

@[simp] theorem padicInt_smul_tmul {G : Type u} [AddCommGroup G] (c : ℤ_[p]) (g : G) (z : ℤ_[p]) :
    c • tmul p g z = tmul p g (c * z) := rfl

instance instIsScalarTowerIntPadic (G : Type u) [AddCommGroup G] :
    IsScalarTower ℤ ℤ_[p] (padicGroupPiece p G) where
  smul_assoc n c x := by
    induction x using padicGroupPiece.induction_on with
    | tmul g z =>
        change tmul p g (((n : ℤ_[p]) * c) * z) = n • tmul p g (c * z)
        rw [mul_assoc, ← zsmul_eq_mul, tmul_zsmul]
    | add x y hx hy => rw [smul_add, smul_add, smul_add, hx, hy]

/-- Functorial `AddEquiv` on `padicGroupPiece p` induced by `e : G₁ ≃+ G₂`. -/
@[expose] noncomputable def mapAddEquiv {G₁ : Type u} {G₂ : Type v}
    [AddCommGroup G₁] [AddCommGroup G₂] (e : G₁ ≃+ G₂) :
    padicGroupPiece p G₁ ≃+ padicGroupPiece p G₂ :=
  (LinearEquiv.rTensor ℤ_[p] e.toIntLinearEquiv).toAddEquiv

@[simp] theorem mapAddEquiv_tmul {G₁ : Type u} {G₂ : Type v} [AddCommGroup G₁] [AddCommGroup G₂]
    (e : G₁ ≃+ G₂) (g : G₁) (z : ℤ_[p]) :
    mapAddEquiv p e (tmul p g z) = tmul p (e g) z := rfl

end Group

section PolyModule

variable (p : ℕ) [Fact p.Prime]

noncomputable instance instModulePolyInt (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (Polynomial ℤ) 𝓜] : Module (Polynomial ℤ) (padicGroupPiece p 𝓜) :=
  inferInstanceAs (Module (Polynomial ℤ) (TensorProduct ℤ 𝓜 ℤ_[p]))

@[simp] theorem polyInt_smul_tmul {𝓜 : Type u} [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜]
    (f : Polynomial ℤ) (m : 𝓜) (z : ℤ_[p]) :
    f • tmul p m z = tmul p (f • m) z := rfl

instance instSMulCommClassPadicPolyInt (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (Polynomial ℤ) 𝓜] :
    SMulCommClass ℤ_[p] (Polynomial ℤ) (padicGroupPiece p 𝓜) where
  smul_comm c f x := by
    induction x using padicGroupPiece.induction_on with
    | tmul m z => rfl
    | add x y hx hy => rw [smul_add, smul_add, smul_add, smul_add, hx, hy]

instance instSMulCommClassPolyIntPadic (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (Polynomial ℤ) 𝓜] :
    SMulCommClass (Polynomial ℤ) ℤ_[p] (padicGroupPiece p 𝓜) :=
  SMulCommClass.symm _ _ _

/-- The `ℤ_[p]`-linear endomorphism `v ↦ X • v` on `padicGroupPiece p 𝓜`. -/
@[expose] noncomputable def shiftEnd (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (Polynomial ℤ) 𝓜] : Module.End ℤ_[p] (padicGroupPiece p 𝓜) where
  toFun v := (Polynomial.X : Polynomial ℤ) • v
  map_add' u v := smul_add Polynomial.X u v
  map_smul' c v := (smul_comm c (Polynomial.X : Polynomial ℤ) v).symm

@[simp] theorem shiftEnd_apply {𝓜 : Type u} [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜]
    (v : padicGroupPiece p 𝓜) :
    shiftEnd p 𝓜 v = (Polynomial.X : Polynomial ℤ) • v := rfl

theorem shiftEnd_pow_apply {𝓜 : Type u} [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜]
    (k : ℕ) (v : padicGroupPiece p 𝓜) :
    ((shiftEnd p 𝓜) ^ k) v = ((Polynomial.X : Polynomial ℤ) ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, shiftEnd_apply, pow_succ', mul_smul]

noncomputable instance instModulePolyPadicInt (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (Polynomial ℤ) 𝓜] : Module (Polynomial ℤ_[p]) (padicGroupPiece p 𝓜) :=
  Module.compHom (padicGroupPiece p 𝓜) (Polynomial.aeval (shiftEnd p 𝓜)).toRingHom

theorem polyPadic_smul_def {𝓜 : Type u} [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜]
    (Q : Polynomial ℤ_[p]) (v : padicGroupPiece p 𝓜) :
    Q • v = Polynomial.aeval (shiftEnd p 𝓜) Q v := rfl

instance instIsScalarTowerPadicPolyPadic (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (Polynomial ℤ) 𝓜] :
    IsScalarTower ℤ_[p] (Polynomial ℤ_[p]) (padicGroupPiece p 𝓜) where
  smul_assoc c Q v := by
    change Polynomial.aeval (shiftEnd p 𝓜) (c • Q) v = c • Polynomial.aeval (shiftEnd p 𝓜) Q v
    rw [map_smul, LinearMap.smul_apply]

@[simp] theorem polyPadic_C_smul {𝓜 : Type u} [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜]
    (c : ℤ_[p]) (v : padicGroupPiece p 𝓜) :
    (Polynomial.C c : Polynomial ℤ_[p]) • v = c • v := by
  rw [polyPadic_smul_def, Polynomial.aeval_C]; rfl

@[simp] theorem polyPadic_X_smul {𝓜 : Type u} [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜]
    (v : padicGroupPiece p 𝓜) :
    (Polynomial.X : Polynomial ℤ_[p]) • v = (Polynomial.X : Polynomial ℤ) • v := by
  rw [polyPadic_smul_def, Polynomial.aeval_X, shiftEnd_apply]

/-- Compatibility `(f.map (algebraMap ℤ ℤ_[p])) • v = f • v` on `padicGroupPiece p 𝓜`. -/
theorem map_int_poly_smul {𝓜 : Type u} [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜]
    (f : Polynomial ℤ) (v : padicGroupPiece p 𝓜) :
    (f.map (algebraMap ℤ ℤ_[p])) • v = f • v := by
  induction f using Polynomial.induction_on' with
  | add g h hg hh => rw [Polynomial.map_add, add_smul, add_smul, hg, hh]
  | monomial k a =>
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, mul_smul, polyPadic_C_smul]
      have hXk : ((Polynomial.X : Polynomial ℤ_[p]) ^ k) • v =
          ((Polynomial.X : Polynomial ℤ) ^ k) • v := by
        rw [polyPadic_smul_def, map_pow, Polynomial.aeval_X, shiftEnd_pow_apply]
      rw [hXk]
      have ha : ∀ w : padicGroupPiece p 𝓜,
          (algebraMap ℤ ℤ_[p] a) • w = (Polynomial.C a : Polynomial ℤ) • w := fun w ↦ by
        induction w using padicGroupPiece.induction_on with
        | tmul m z =>
            change tmul p m (algebraMap ℤ ℤ_[p] a * z) = tmul p ((Polynomial.C a) • m) z
            have hC : (Polynomial.C a : Polynomial ℤ) • m = a • m := by
              change (algebraMap ℤ (Polynomial ℤ) a) • m = a • m
              rw [eq_intCast, Int.cast_smul_eq_zsmul]
            rw [eq_intCast, ← zsmul_eq_mul, tmul_zsmul, zsmul_tmul, hC]
        | add u₁ u₂ hu₁ hu₂ => rw [smul_add, smul_add, hu₁, hu₂]
      exact ha _

instance instSMulCommClassPolyPadicPolyInt (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (Polynomial ℤ) 𝓜] :
    SMulCommClass (Polynomial ℤ_[p]) (Polynomial ℤ) (padicGroupPiece p 𝓜) where
  smul_comm Q f v := by
    rw [← map_int_poly_smul p f (Q • v), ← map_int_poly_smul p f v, ← mul_smul, ← mul_smul,
      mul_comm]

instance instSMulCommClassPolyIntPolyPadic (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (Polynomial ℤ) 𝓜] :
    SMulCommClass (Polynomial ℤ) (Polynomial ℤ_[p]) (padicGroupPiece p 𝓜) :=
  SMulCommClass.symm _ _ _

/-- Functorial `ℤ[X]`-linear equivalence on `padicGroupPiece p` from `e : 𝓜₁ ≃ₗ[ℤ[X]] 𝓜₂`. -/
noncomputable def mapLinearEquiv {𝓜₁ : Type u} {𝓜₂ : Type v}
    [AddCommGroup 𝓜₁] [Module (Polynomial ℤ) 𝓜₁] [AddCommGroup 𝓜₂] [Module (Polynomial ℤ) 𝓜₂]
    (e : 𝓜₁ ≃ₗ[Polynomial ℤ] 𝓜₂) :
    padicGroupPiece p 𝓜₁ ≃ₗ[Polynomial ℤ] padicGroupPiece p 𝓜₂ :=
  let f : padicGroupPiece p 𝓜₁ ≃+ padicGroupPiece p 𝓜₂ := mapAddEquiv p e.toAddEquiv
  { f with
    map_smul' := fun P x ↦ by
      change f (P • x) = P • f x
      induction x using padicGroupPiece.induction_on with
      | tmul m z => change tmul p (e (P • m)) z = P • tmul p (e m) z; rw [e.map_smul]; rfl
      | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add] }

end PolyModule

end padicGroupPiece

/-! ### Local module pieces `𝓜_{p, β} := 𝓜 ⊗_{ℤ[X]} R_{p, β}` and associative bridge -/

/-- The `(p, β)`-local piece `𝓜_{p, β} := 𝓜 ⊗_{ℤ[X]} R_{p, β}` of a `ℤ[X]`-module `𝓜`. -/
@[expose] def localModulePiece (p : ℕ) (β : Polynomial ℤ) (𝓜 : Type u)
    [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] : Type u :=
  TensorProduct (Polynomial ℤ) 𝓜 (LocalPieceRing p β)

theorem localModulePiece_def (p : ℕ) (β : Polynomial ℤ) (𝓜 : Type u)
    [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] :
    localModulePiece p β 𝓜 = TensorProduct (Polynomial ℤ) 𝓜 (LocalPieceRing p β) := rfl

namespace localModulePiece

noncomputable instance instAddCommGroup (p : ℕ) (β : Polynomial ℤ) (𝓜 : Type u)
    [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] :
    AddCommGroup (localModulePiece p β 𝓜) :=
  inferInstanceAs (AddCommGroup (TensorProduct (Polynomial ℤ) 𝓜 (LocalPieceRing p β)))

noncomputable instance instModuleLocalPieceRing (p : ℕ) (β : Polynomial ℤ) (𝓜 : Type u)
    [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] :
    Module (LocalPieceRing p β) (localModulePiece p β 𝓜) :=
  AddEquiv.module (LocalPieceRing p β)
    (TensorProduct.comm (Polynomial ℤ) (LocalPieceRing p β) 𝓜).symm.toAddEquiv

noncomputable instance instModulePolyInt (p : ℕ) (β : Polynomial ℤ) (𝓜 : Type u)
    [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] :
    Module (Polynomial ℤ) (localModulePiece p β 𝓜) :=
  inferInstanceAs (Module (Polynomial ℤ) (TensorProduct (Polynomial ℤ) 𝓜 (LocalPieceRing p β)))

noncomputable instance instModulePadicInt (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ) (𝓜 : Type u)
    [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] :
    Module ℤ_[p] (localModulePiece p β 𝓜) :=
  Module.compHom (localModulePiece p β 𝓜) (algebraMap ℤ_[p] (LocalPieceRing p β))

noncomputable instance instModulePolyPadicInt (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (𝓜 : Type u) [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] :
    Module (Polynomial ℤ_[p]) (localModulePiece p β 𝓜) :=
  Module.compHom (localModulePiece p β 𝓜) (algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β))

/-- Canonical `ℤ[X]`-linear identification with
`TensorProduct (Polynomial ℤ) 𝓜 (LocalPieceRing p β)`. -/
@[expose] noncomputable def equivTensorProduct (p : ℕ) (β : Polynomial ℤ) (𝓜 : Type u)
    [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] :
    localModulePiece p β 𝓜 ≃ₗ[Polynomial ℤ]
      TensorProduct (Polynomial ℤ) 𝓜 (LocalPieceRing p β) :=
  LinearEquiv.refl (Polynomial ℤ) _

/-- Elementary tensor `m ⊗ₜ[ℤ[X]] r` inside `localModulePiece p β 𝓜`. -/
@[expose] noncomputable def tmul (p : ℕ) (β : Polynomial ℤ) {𝓜 : Type u}
    [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] (m : 𝓜) (r : LocalPieceRing p β) :
    localModulePiece p β 𝓜 :=
  m ⊗ₜ[Polynomial ℤ] r

/-- Induction principle on `localModulePiece p β 𝓜` preserving the wrapper type. -/
@[elab_as_elim]
theorem induction_on {p : ℕ} {β : Polynomial ℤ} {𝓜 : Type u}
    [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] {motive : localModulePiece p β 𝓜 → Prop}
    (x : localModulePiece p β 𝓜)
    (tmul : ∀ (m : 𝓜) (r : LocalPieceRing p β), motive (tmul p β m r))
    (add : ∀ x y : localModulePiece p β 𝓜, motive x → motive y → motive (x + y)) :
    motive x :=
  TensorProduct.inductionOn x tmul add

@[simp] theorem localPiece_smul_tmul (p : ℕ) (β : Polynomial ℤ) {𝓜 : Type u}
    [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] (s r : LocalPieceRing p β) (m : 𝓜) :
    s • tmul p β m r = tmul p β m (s * r) := rfl

@[simp] theorem polyInt_smul_tmul (p : ℕ) (β : Polynomial ℤ) {𝓜 : Type u}
    [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] (f : Polynomial ℤ) (m : 𝓜)
    (r : LocalPieceRing p β) :
    f • tmul p β m r = tmul p β (f • m) r := rfl

@[simp] theorem polyPadic_smul_tmul (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ) {𝓜 : Type u}
    [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] (Q : Polynomial ℤ_[p]) (m : 𝓜)
    (r : LocalPieceRing p β) :
    Q • tmul p β m r = tmul p β m (Q • r) := by
  change (algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β) Q) • tmul p β m r = _
  rw [localPiece_smul_tmul, Algebra.smul_def]

instance instIsScalarTowerPolyIntLocalPiece (p : ℕ) (β : Polynomial ℤ) (𝓜 : Type u)
    [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] :
    IsScalarTower (Polynomial ℤ) (LocalPieceRing p β) (localModulePiece p β 𝓜) where
  smul_assoc f s x := by
    induction x using localModulePiece.induction_on with
    | tmul m r =>
        change tmul p β m ((f • s) * r) = f • tmul p β m (s * r)
        rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def]
        exact (TensorProduct.smul_tmul f m (s * r)).symm
    | add u v hu hv => rw [smul_add, smul_add, smul_add, hu, hv]

/-- Functorial `LocalPieceRing p β`-linear equivalence from `e : 𝓜₁ ≃ₗ[ℤ[X]] 𝓜₂`. -/
noncomputable def mapLinearEquiv (p : ℕ) (β : Polynomial ℤ) {𝓜₁ : Type u} {𝓜₂ : Type v}
    [AddCommGroup 𝓜₁] [Module (Polynomial ℤ) 𝓜₁] [AddCommGroup 𝓜₂] [Module (Polynomial ℤ) 𝓜₂]
    (e : 𝓜₁ ≃ₗ[Polynomial ℤ] 𝓜₂) :
    localModulePiece p β 𝓜₁ ≃ₗ[LocalPieceRing p β] localModulePiece p β 𝓜₂ :=
  let f : localModulePiece p β 𝓜₁ ≃+ localModulePiece p β 𝓜₂ :=
    (LinearEquiv.rTensor (LocalPieceRing p β) e).toAddEquiv
  { f with
    map_smul' := fun s x ↦ by
      change f (s • x) = s • f x
      induction x using localModulePiece.induction_on with
      | tmul m r => rfl
      | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add] }

end localModulePiece

/-- Lift congruence `localModulePiece p β₁ 𝓜 ≃ₗ[ℤ[X]] localModulePiece p β₂ 𝓜` when
`β₁ ≡ β₂ (mod p)`. -/
@[expose] noncomputable def localModulePieceCongr {p : ℕ} {β₁ β₂ : Polynomial ℤ}
    (h : β₁.map (Int.castRingHom (ZMod p)) = β₂.map (Int.castRingHom (ZMod p)))
    (𝓜 : Type u) [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] :
    localModulePiece p β₁ 𝓜 ≃ₗ[Polynomial ℤ] localModulePiece p β₂ 𝓜 :=
  LinearEquiv.lTensor 𝓜 (localPieceRingCongr h).toLinearEquiv

@[simp] theorem localModulePieceCongr_tmul {p : ℕ} {β₁ β₂ : Polynomial ℤ}
    (h : β₁.map (Int.castRingHom (ZMod p)) = β₂.map (Int.castRingHom (ZMod p)))
    {𝓜 : Type u} [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜]
    (m : 𝓜) (r : LocalPieceRing p β₁) :
    localModulePieceCongr h 𝓜 (localModulePiece.tmul p β₁ m r) =
      localModulePiece.tmul p β₂ m (localPieceRingCongr h r) :=
  LinearEquiv.lTensor_tmul 𝓜 (localPieceRingCongr h).toLinearEquiv m r

private noncomputable def toPadicTensorLinearMap (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (𝓜 : Type u) [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] :
    localModulePiece p β 𝓜 →ₗ[Polynomial ℤ]
      TensorProduct (Polynomial ℤ_[p]) (padicGroupPiece p 𝓜) (LocalPieceRing p β) :=
  TensorProduct.lift
    { toFun := fun m ↦
        { toFun := fun r ↦ (padicGroupPiece.tmul p m 1) ⊗ₜ[Polynomial ℤ_[p]] r
          map_add' := fun r₁ r₂ ↦ TensorProduct.tmul_add _ r₁ r₂
          map_smul' := fun f r ↦ by
            simp only [RingHom.id_apply]
            have hf : f • r = (f.map (algebraMap ℤ ℤ_[p])) • r := by
              rw [Algebra.smul_def, Algebra.smul_def, LocalPieceRing.algebraMap_polyPadic_map_int]
            rw [hf, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
              padicGroupPiece.map_int_poly_smul]; rfl }
      map_add' := fun m₁ m₂ ↦ LinearMap.ext fun r ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          padicGroupPiece.tmul_add_left, TensorProduct.add_tmul]
      map_smul' := fun f m ↦ LinearMap.ext fun r ↦ rfl }

private theorem toPadicTensorLinearMap_tmul (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    {𝓜 : Type u} [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] (m : 𝓜) (r : LocalPieceRing p β) :
    toPadicTensorLinearMap p β 𝓜 (localModulePiece.tmul p β m r) =
      (padicGroupPiece.tmul p m 1) ⊗ₜ[Polynomial ℤ_[p]] r :=
  TensorProduct.lift.tmul m r

private noncomputable def ofPadicTensorStep (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (𝓜 : Type u) [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] (r : LocalPieceRing p β) :
    padicGroupPiece p 𝓜 →ₗ[ℤ] localModulePiece p β 𝓜 :=
  let blin : 𝓜 →ₗ[ℤ] (ℤ_[p] →ₗ[ℤ] localModulePiece p β 𝓜) :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun m ↦ AddMonoidHom.toIntLinearMap
          { toFun := fun z ↦
              localModulePiece.tmul p β m (algebraMap ℤ_[p] (LocalPieceRing p β) z * r)
            map_zero' := by
              change m ⊗ₜ[Polynomial ℤ] _ = (0 : TensorProduct _ _ _)
              rw [map_zero, zero_mul, TensorProduct.tmul_zero]
            map_add' := fun z₁ z₂ ↦ by
              change m ⊗ₜ[Polynomial ℤ] _ = _; rw [map_add, add_mul, TensorProduct.tmul_add]; rfl }
        map_zero' := LinearMap.ext fun z ↦ by
          change (0 : 𝓜) ⊗ₜ[Polynomial ℤ] _ = (0 : TensorProduct _ _ _)
          exact TensorProduct.zero_tmul _ _
        map_add' := fun m₁ m₂ ↦ LinearMap.ext fun z ↦ TensorProduct.add_tmul m₁ m₂ _ }
  TensorProduct.lift blin

private theorem ofPadicTensorStep_tmul (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    {𝓜 : Type u} [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] (r : LocalPieceRing p β)
    (m : 𝓜) (z : ℤ_[p]) :
    ofPadicTensorStep p β 𝓜 r (padicGroupPiece.tmul p m z) =
      localModulePiece.tmul p β m (algebraMap ℤ_[p] (LocalPieceRing p β) z * r) :=
  TensorProduct.lift.tmul m z

/-- Associative tensor-product bridge `𝓜_{p, β} ≃ₗ[ℤ[X]] 𝓜_p ⊗_{ℤ_[p][X]} R_{p, β}`. -/
noncomputable def localModulePieceEquivPadicTensor (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (𝓜 : Type u) [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] :
    localModulePiece p β 𝓜 ≃ₗ[Polynomial ℤ]
      TensorProduct (Polynomial ℤ_[p]) (padicGroupPiece p 𝓜) (LocalPieceRing p β) := by
  let fwd := toPadicTensorLinearMap p β 𝓜
  let invStep := ofPadicTensorStep p β 𝓜
  have hinv_polyPadic : ∀ (Q : Polynomial ℤ_[p]) (v : padicGroupPiece p 𝓜)
      (r : LocalPieceRing p β),
      invStep r (Q • v) = Q • invStep r v := fun Q v r ↦ by
    induction Q using Polynomial.induction_on' with
    | add g h hg hh => rw [add_smul, map_add, hg, hh, add_smul]
    | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        induction v using padicGroupPiece.induction_on with
        | tmul m z =>
            have h1 : (Polynomial.C c * Polynomial.X ^ k : Polynomial ℤ_[p]) •
                padicGroupPiece.tmul p m z =
                padicGroupPiece.tmul p (((Polynomial.X : Polynomial ℤ) ^ k) • m) (c * z) := by
              rw [mul_smul, padicGroupPiece.polyPadic_C_smul, padicGroupPiece.polyPadic_smul_def,
                map_pow, Polynomial.aeval_X, padicGroupPiece.shiftEnd_pow_apply,
                padicGroupPiece.polyInt_smul_tmul, padicGroupPiece.padicInt_smul_tmul]
            rw [h1]
            dsimp only [invStep]
            rw [ofPadicTensorStep_tmul, ofPadicTensorStep_tmul,
              localModulePiece.polyPadic_smul_tmul]
            change (((Polynomial.X : Polynomial ℤ) ^ k) • m) ⊗ₜ[Polynomial ℤ] _ =
              m ⊗ₜ[Polynomial ℤ] _
            rw [TensorProduct.smul_tmul, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
              map_pow, map_pow, LocalPieceRing.algebraMap_polyPadic_C,
              LocalPieceRing.algebraMap_polyPadic_X]
            congr 1; ring
        | add u₁ u₂ hu₁ hu₂ => rw [smul_add, map_add, hu₁, hu₂, map_add, smul_add]
  have hinv_right : ∀ (Q : Polynomial ℤ_[p]) (v : padicGroupPiece p 𝓜)
      (r : LocalPieceRing p β),
      invStep (Q • r) v = Q • invStep r v := fun Q v r ↦ by
    induction v using padicGroupPiece.induction_on with
    | tmul m z =>
        dsimp only [invStep]
        rw [ofPadicTensorStep_tmul, ofPadicTensorStep_tmul, localModulePiece.polyPadic_smul_tmul,
          Algebra.smul_def, Algebra.smul_def]
        congr 1; ring
    | add u₁ u₂ hu₁ hu₂ => rw [map_add, hu₁, hu₂, map_add, smul_add]
  let invPadic : TensorProduct (Polynomial ℤ_[p]) (padicGroupPiece p 𝓜) (LocalPieceRing p β) →ₗ[
      Polynomial ℤ_[p]] localModulePiece p β 𝓜 :=
    TensorProduct.lift
      { toFun := fun v ↦
          { toFun := fun r ↦ invStep r v
            map_add' := fun r₁ r₂ ↦ by
              induction v using padicGroupPiece.induction_on with
              | tmul m z =>
                  dsimp only [invStep]
                  rw [ofPadicTensorStep_tmul, ofPadicTensorStep_tmul, ofPadicTensorStep_tmul]
                  change m ⊗ₜ[Polynomial ℤ] (_ * (r₁ + r₂)) =
                    m ⊗ₜ[Polynomial ℤ] (_ * r₁) + m ⊗ₜ[Polynomial ℤ] (_ * r₂)
                  rw [mul_add, TensorProduct.tmul_add]
              | add u₁ u₂ hu₁ hu₂ => rw [map_add, map_add, map_add, hu₁, hu₂]; abel
            map_smul' := fun Q r ↦ hinv_right Q v r }
        map_add' := fun v₁ v₂ ↦ LinearMap.ext fun r ↦ map_add (invStep r) v₁ v₂
        map_smul' := fun Q v ↦ LinearMap.ext fun r ↦ hinv_polyPadic Q v r }
  let inv : TensorProduct (Polynomial ℤ_[p]) (padicGroupPiece p 𝓜) (LocalPieceRing p β) →ₗ[
      Polynomial ℤ] localModulePiece p β 𝓜 :=
    { invPadic.toAddMonoidHom with
      map_smul' := fun f x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul v r =>
            change invStep r (f • v) = f • invStep r v
            rw [← padicGroupPiece.map_int_poly_smul p f v, hinv_polyPadic]
            induction (invStep r v) using localModulePiece.induction_on with
            | tmul m s =>
                rw [localModulePiece.polyPadic_smul_tmul, localModulePiece.polyInt_smul_tmul]
                change m ⊗ₜ[Polynomial ℤ] ((f.map (algebraMap ℤ ℤ_[p])) • s) =
                  (f • m) ⊗ₜ[Polynomial ℤ] s
                rw [TensorProduct.smul_tmul, Algebra.smul_def, Algebra.smul_def,
                  LocalPieceRing.algebraMap_polyPadic_map_int]
            | add u₁ u₂ hu₁ hu₂ => rw [smul_add, smul_add, hu₁, hu₂]
        | add u₁ u₂ hu₁ hu₂ =>
            simp only [AddMonoidHom.toFun_eq_coe, LinearMap.toAddMonoidHom_coe] at hu₁ hu₂ ⊢
            rw [smul_add, map_add, hu₁, hu₂, map_add, smul_add] }
  refine LinearEquiv.ofLinearMap fwd inv (LinearMap.ext fun y ↦ ?_) (LinearMap.ext fun x ↦ ?_)
  · simp only [LinearMap.comp_apply, LinearMap.id_apply]
    induction y using TensorProduct.inductionOn with
    | tmul v r =>
        induction v using padicGroupPiece.induction_on with
        | tmul m z =>
            have hz : algebraMap ℤ_[p] (LocalPieceRing p β) z * r =
                (Polynomial.C z : Polynomial ℤ_[p]) • r := by
              rw [Algebra.smul_def, LocalPieceRing.algebraMap_polyPadic_C]
            have hinv_tmul : inv ((padicGroupPiece.tmul p m z) ⊗ₜ[Polynomial ℤ_[p]] r) =
                localModulePiece.tmul p β m (algebraMap ℤ_[p] (LocalPieceRing p β) z * r) :=
              ofPadicTensorStep_tmul p β r m z
            rw [hinv_tmul]
            dsimp only [fwd]
            rw [toPadicTensorLinearMap_tmul, hz, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
              padicGroupPiece.polyPadic_C_smul, padicGroupPiece.padicInt_smul_tmul, mul_one]
        | add u₁ u₂ hu₁ hu₂ =>
            rw [TensorProduct.add_tmul, map_add, map_add, hu₁, hu₂]
    | add y₁ y₂ hy₁ hy₂ => rw [map_add, map_add, hy₁, hy₂]
  · simp only [LinearMap.comp_apply, LinearMap.id_apply]
    induction x using localModulePiece.induction_on with
    | tmul m r =>
        dsimp only [fwd]
        rw [toPadicTensorLinearMap_tmul]
        change ofPadicTensorStep p β 𝓜 r (padicGroupPiece.tmul p m 1) = _
        rw [ofPadicTensorStep_tmul, map_one, one_mul]
    | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, hx₁, hx₂]

@[simp] theorem localModulePieceEquivPadicTensor_tmul (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    {𝓜 : Type u} [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] (m : 𝓜) (r : LocalPieceRing p β) :
    localModulePieceEquivPadicTensor p β 𝓜 (localModulePiece.tmul p β m r) =
      (padicGroupPiece.tmul p m 1) ⊗ₜ[Polynomial ℤ_[p]] r :=
  toPadicTensorLinearMap_tmul p β m r

/-! ### Cyclic `p`-adic pieces and finite-group splitting -/

private theorem isCoprime_span_singleton_of_isCoprime {R : Type*} [CommRing R] {a b : R}
    (h : IsCoprime a b) : IsCoprime (Ideal.span {a}) (Ideal.span {b}) := by
  obtain ⟨u, v, huv⟩ := h
  exact Ideal.isCoprime_iff_exists.mpr ⟨u * a, Ideal.mul_mem_left _ u
    (Ideal.mem_span_singleton_self a), v * b, Ideal.mul_mem_left _ v
    (Ideal.mem_span_singleton_self b), huv⟩

/-- Additive equivalence `(ℤ ⧸ (p^e)) ⊗_ℤ ℤ_[p] ≃+ ZMod (p^e)`. -/
noncomputable def padicGroupPieceQuotPrimePowEquivZMod (p : ℕ) [Fact p.Prime] (e : ℕ) :
    padicGroupPiece p (ℤ ⧸ Ideal.span {((p ^ e : ℕ) : ℤ)}) ≃+ ZMod (p ^ e) := by
  let I : Ideal ℤ := Ideal.span {((p ^ e : ℕ) : ℤ)}
  let qToZMod : (ℤ ⧸ I) →+ ZMod (p ^ e) := (Int.quotientSpanNatEquivZMod (p ^ e)).toAddMonoidHom
  let fwdLin : padicGroupPiece p (ℤ ⧸ I) →ₗ[ℤ] ZMod (p ^ e) :=
    TensorProduct.lift
      { toFun := fun q ↦
          { toFun := fun z ↦ qToZMod q * PadicInt.toZModPow e z
            map_add' := fun z₁ z₂ ↦ by rw [map_add, mul_add]
            map_smul' := fun n z ↦ by
              simp only [zsmul_eq_mul, map_mul, map_intCast, RingHom.id_apply]; ring }
        map_add' := fun q₁ q₂ ↦ LinearMap.ext fun z ↦ by simp [add_mul]
        map_smul' := fun n q ↦ LinearMap.ext fun z ↦ by
          change qToZMod (n • q) * PadicInt.toZModPow e z =
            n • (qToZMod q * PadicInt.toZModPow e z)
          rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul, mul_assoc] }
  let invHom : ZMod (p ^ e) →+ padicGroupPiece p (ℤ ⧸ I) :=
    { toFun := fun x ↦ padicGroupPiece.tmul p ((Int.quotientSpanNatEquivZMod (p ^ e)).symm x) 1
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [map_add, padicGroupPiece.tmul_add_left] }
  refine AddEquiv.ofBijective fwdLin.toAddMonoidHom ⟨?_, ?_⟩
  · have hleft : ∀ w : padicGroupPiece p (ℤ ⧸ I), invHom (fwdLin w) = w := fun w ↦ by
      induction w using padicGroupPiece.induction_on with
      | tmul q z =>
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
          obtain ⟨b, hb⟩ := ZMod.intCast_surjective (PadicInt.toZModPow e z)
          have hker : z - (b : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow e) := by
            rw [RingHom.mem_ker, map_sub, map_intCast, hb, sub_self]
          rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
          obtain ⟨u, hu⟩ := hker
          have hz_eq : z = (b : ℤ_[p]) + ((p ^ e : ℕ) : ℤ) • u := by
            rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_pow, ← hu]; abel
          have hpe0 : ((p ^ e : ℕ) : ℤ) • Ideal.Quotient.mk I a = 0 := by
            change Ideal.Quotient.mk I (((p ^ e : ℕ) : ℤ) * a) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.mul_mem_right a I (Ideal.mem_span_singleton_self _)
          have hqa : (Int.quotientSpanNatEquivZMod (p ^ e)) (Ideal.Quotient.mk I a) =
              (a : ZMod (p ^ e)) := rfl
          have hsymm : (Int.quotientSpanNatEquivZMod (p ^ e)).symm
              ((a : ZMod (p ^ e)) * (b : ZMod (p ^ e))) =
              b • Ideal.Quotient.mk I a := by
            apply (Int.quotientSpanNatEquivZMod (p ^ e)).injective
            rw [RingEquiv.apply_symm_apply, map_zsmul, zsmul_eq_mul, hqa, mul_comm]
          have hfwd : fwdLin (padicGroupPiece.tmul p (Ideal.Quotient.mk I a) z) =
              (a : ZMod (p ^ e)) * PadicInt.toZModPow e z := rfl
          rw [hfwd, ← hb]
          dsimp only [invHom]
          rw [AddMonoidHom.coe_mk, ZeroHom.coe_mk, hsymm,
            hz_eq, padicGroupPiece.tmul_add_right, padicGroupPiece.tmul_zsmul,
            padicGroupPiece.zsmul_tmul, hpe0, padicGroupPiece.tmul_zero_left, add_zero,
            ← padicGroupPiece.zsmul_tmul, ← padicGroupPiece.tmul_zsmul, zsmul_eq_mul, mul_one]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    exact Function.LeftInverse.injective hleft
  · intro x
    refine ⟨invHom x, ?_⟩
    change qToZMod ((Int.quotientSpanNatEquivZMod (p ^ e)).symm x) * PadicInt.toZModPow e 1 = x
    rw [map_one, mul_one]; exact (Int.quotientSpanNatEquivZMod (p ^ e)).apply_symm_apply x

/-- Additive equivalence `(ℤ ⧸ (p^e)) ⊗_ℤ ℤ_[p] ≃+ ℤ ⧸ (p^e)`. -/
noncomputable def padicGroupPieceQuotPrimePowEquivSelf (p : ℕ) [Fact p.Prime] (e : ℕ) :
    padicGroupPiece p (ℤ ⧸ Ideal.span {((p ^ e : ℕ) : ℤ)}) ≃+
      (ℤ ⧸ Ideal.span {((p ^ e : ℕ) : ℤ)}) :=
  (padicGroupPieceQuotPrimePowEquivZMod p e).trans
    (Int.quotientSpanNatEquivZMod (p ^ e)).symm.toAddEquiv

/-- An integer `k'` coprime to `p` casts to a unit in `ℤ_[p]`. -/
theorem isUnit_natCast_padicInt_of_coprime (p : ℕ) [Fact p.Prime] {k' : ℕ}
    (hcop : Nat.Coprime k' p) : IsUnit (k' : ℤ_[p]) := by
  by_contra hnu
  have hmem : (k' : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
    (IsLocalRing.mem_maximalIdeal (k' : ℤ_[p])).mpr (mem_nonunits_iff.mpr hnu)
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff] at hmem
  have hdvd1 : p ∣ Nat.gcd k' p := Nat.dvd_gcd hmem (dvd_refl p)
  rw [hcop.gcd_eq_one] at hdvd1
  exact (Fact.out : p.Prime).not_dvd_one hdvd1

/-- When `Nat.Coprime k' p`, `(ℤ ⧸ (k')) ⊗_ℤ ℤ_[p]` is trivial (`Subsingleton`). -/
theorem subsingleton_padicGroupPiece_quot_of_coprime (p : ℕ) [Fact p.Prime] {k' : ℕ}
    (hcop : Nat.Coprime k' p) :
    Subsingleton (padicGroupPiece p (ℤ ⧸ Ideal.span {(k' : ℤ)})) := by
  obtain ⟨u, hu⟩ := isUnit_natCast_padicInt_of_coprime p hcop
  have h0 : ∀ x : padicGroupPiece p (ℤ ⧸ Ideal.span {(k' : ℤ)}), x = 0 := fun x ↦ by
    induction x using padicGroupPiece.induction_on with
    | tmul q z =>
        have hk0 : (k' : ℤ) • q = 0 := by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
          change Ideal.Quotient.mk _ ((k' : ℤ) * a) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_right a _ (Ideal.mem_span_singleton_self _)
        have hz : z = (k' : ℤ) • (↑u⁻¹ * z) := by
          rw [zsmul_eq_mul, Int.cast_natCast, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
        rw [hz, padicGroupPiece.tmul_zsmul, padicGroupPiece.zsmul_tmul, hk0,
          padicGroupPiece.tmul_zero_left]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun x y ↦ (h0 x).trans (h0 y).symm⟩

/-- Characterization `padicValNat p k = sSup {j : ℕ | p ^ j ∣ k}` for `k ≠ 0`. -/
theorem padicValNat_eq_sSup_dvd (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ≠ 0) :
    padicValNat p k = sSup {j : ℕ | p ^ j ∣ k} := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hmem : padicValNat p k ∈ {j : ℕ | p ^ j ∣ k} :=
    Dvd.intro_left (k.divMaxPow p) (Nat.divMaxPow_mul_pow_padicValNat p k)
  have hub : ∀ j ∈ {j : ℕ | p ^ j ∣ k}, j ≤ padicValNat p k := fun j hj ↦ by
    by_contra hlt
    have hsucc : padicValNat p k + 1 ≤ j := by omega
    have hdvd1 : p ^ (padicValNat p k + 1) ∣ k.divMaxPow p * p ^ padicValNat p k := by
      rw [Nat.divMaxPow_mul_pow_padicValNat]
      exact (Nat.pow_dvd_pow p hsucc).trans hj
    rw [pow_succ', mul_comm p, mul_comm (k.divMaxPow p),
      Nat.mul_dvd_mul_iff_left (pow_pos (by omega) _)] at hdvd1
    exact Nat.not_dvd_divMaxPow hp1 hk hdvd1
  exact (IsGreatest.csSup_eq ⟨hmem, hub⟩).symm

/-- The `p`-adic cyclic piece `ℤ / p^{e_i} ℤ` of `ℤ / k_i ℤ`, equal to `ℤ_[p]` when `k = 0`
(`ℤ / p^∞ ℤ := ℤ_p`) and `ℤ ⧸ Ideal.span {((p ^ padicValNat p k : ℕ) : ℤ)}` when `k ≠ 0`. -/
@[expose] def padicCyclicPiece (p : ℕ) [Fact p.Prime] : ℕ → Type
  | 0 => ℤ_[p]
  | k + 1 => ℤ ⧸ Ideal.span {((p ^ padicValNat p (k + 1) : ℕ) : ℤ)}

@[simp] theorem padicCyclicPiece_zero (p : ℕ) [Fact p.Prime] :
    padicCyclicPiece p 0 = ℤ_[p] := rfl

theorem padicCyclicPiece_of_ne_zero (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ≠ 0) :
    padicCyclicPiece p k = (ℤ ⧸ Ideal.span {((p ^ padicValNat p k : ℕ) : ℤ)}) := by
  cases k with
  | zero => exact absurd rfl hk
  | succ _ => rfl

noncomputable instance instAddCommGroupPadicCyclicPiece (p : ℕ) [Fact p.Prime] :
    ∀ k : ℕ, AddCommGroup (padicCyclicPiece p k)
  | 0 => inferInstanceAs (AddCommGroup ℤ_[p])
  | _ + 1 => inferInstanceAs (AddCommGroup (ℤ ⧸ _))

/-- Single cyclic factor isomorphism `(ℤ ⧸ (k)) ⊗_ℤ ℤ_[p] ≃+ padicCyclicPiece p k`. -/
noncomputable def padicGroupPieceQuotSpanNatEquiv (p : ℕ) [Fact p.Prime] :
    ∀ k : ℕ, padicGroupPiece p (ℤ ⧸ Ideal.span {(k : ℤ)}) ≃+ padicCyclicPiece p k
  | 0 =>
      let e0 : (ℤ ⧸ Ideal.span {((0 : ℕ) : ℤ)}) ≃+ ℤ :=
        (Ideal.quotEquivOfEq (by simp : Ideal.span {((0 : ℕ) : ℤ)} = ⊥)).toAddEquiv.trans
          (RingEquiv.quotientBot ℤ).toAddEquiv
      (padicGroupPiece.mapAddEquiv p e0).trans (TensorProduct.lid ℤ ℤ_[p]).toAddEquiv
  | n + 1 => by
      let k := n + 1
      have hk : k ≠ 0 := Nat.succ_ne_zero n
      let e := padicValNat p k
      let m := k.divMaxPow p
      have hmul : m * p ^ e = k := Nat.divMaxPow_mul_pow_padicValNat p k
      have hnotdvd : ¬ p ∣ m := Nat.not_dvd_divMaxPow (Fact.out : p.Prime).one_lt hk
      have hcop_mp : Nat.Coprime m p :=
        ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hnotdvd).symm
      have hcop_ideal : IsCoprime (Ideal.span {((p ^ e : ℕ) : ℤ)}) (Ideal.span {(m : ℤ)}) :=
        isCoprime_span_singleton_of_isCoprime
          (Nat.isCoprime_iff_coprime.mpr (hcop_mp.symm.pow_left e))
      have hspan_eq : Ideal.span {(k : ℤ)} =
          Ideal.span {((p ^ e : ℕ) : ℤ)} ⊓ Ideal.span {(m : ℤ)} := by
        rw [← Ideal.mul_eq_inf_of_isCoprime hcop_ideal, Ideal.span_singleton_mul_span_singleton]
        rw [show (k : ℤ) = ((p ^ e : ℕ) : ℤ) * (m : ℤ) by rw [← Nat.cast_mul, mul_comm, hmul]]
      let eCRT : (ℤ ⧸ Ideal.span {(k : ℤ)}) ≃+
          (ℤ ⧸ Ideal.span {((p ^ e : ℕ) : ℤ)}) × (ℤ ⧸ Ideal.span {(m : ℤ)}) :=
        ((Ideal.quotEquivOfEq hspan_eq).trans
          (Ideal.quotientInfEquivQuotientProd _ _ hcop_ideal)).toAddEquiv
      have hsub : Subsingleton (padicGroupPiece p (ℤ ⧸ Ideal.span {(m : ℤ)})) :=
        subsingleton_padicGroupPiece_quot_of_coprime p hcop_mp
      let prodProj : padicGroupPiece p (ℤ ⧸ Ideal.span {((p ^ e : ℕ) : ℤ)}) ×
          padicGroupPiece p (ℤ ⧸ Ideal.span {(m : ℤ)}) ≃+
          padicGroupPiece p (ℤ ⧸ Ideal.span {((p ^ e : ℕ) : ℤ)}) :=
        { toFun := Prod.fst
          invFun := fun x ↦ (x, 0)
          left_inv := fun ⟨x, y⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 y)
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
      exact (padicGroupPiece.mapAddEquiv p eCRT).trans
        ((TensorProduct.prodLeft ℤ ℤ _ _ ℤ_[p]).toAddEquiv.trans
          (prodProj.trans (padicGroupPieceQuotPrimePowEquivSelf p e)))

/-- Direct-sum decomposition `G_p ≃+ ⨁_{i=1}^m padicCyclicPiece p (k_i)` from a cyclic-group
decomposition `G ≃+ ⨁_{i=1}^m (ℤ / k_i ℤ)`. -/
noncomputable def padicGroupPieceOfDirectSumCyclic (p : ℕ) [Fact p.Prime]
    {G : Type u} [AddCommGroup G] {m : ℕ} {k : Fin m → ℕ}
    (e : G ≃+ ⨁ i : Fin m, (ℤ ⧸ Ideal.span {(k i : ℤ)})) :
    padicGroupPiece p G ≃+ ⨁ i : Fin m, padicCyclicPiece p (k i) :=
  (padicGroupPiece.mapAddEquiv p e).trans
    ((TensorProduct.directSumLeft ℤ ℤ
      (fun i : Fin m ↦ ℤ ⧸ Ideal.span {(k i : ℤ)}) ℤ_[p]).toAddEquiv.trans
      (DirectSum.congrAddEquiv fun i ↦ padicGroupPieceQuotSpanNatEquiv p (k i)))

/-- Product-type version of `padicGroupPieceOfDirectSumCyclic` for `G ≃+ ∀ i : Fin m, ℤ / k_i ℤ`. -/
noncomputable def padicGroupPieceOfPiCyclic (p : ℕ) [Fact p.Prime]
    {G : Type u} [AddCommGroup G] {m : ℕ} {k : Fin m → ℕ}
    (e : G ≃+ ∀ i : Fin m, (ℤ ⧸ Ideal.span {(k i : ℤ)})) :
    padicGroupPiece p G ≃+ ⨁ i : Fin m, padicCyclicPiece p (k i) :=
  padicGroupPieceOfDirectSumCyclic p
    (e.trans (DirectSum.linearEquivFunOnFintype ℤ (Fin m)
      (fun i ↦ ℤ ⧸ Ideal.span {(k i : ℤ)})).symm.toAddEquiv)

private theorem tmul_eq_zero_of_nsmul_eq_zero_coprime (p : ℕ) [Fact p.Prime]
    {G : Type u} [AddCommGroup G] {M : ℕ} (hcop : Nat.Coprime M p) {g : G} (hg : M • g = 0)
    (z : ℤ_[p]) :
    padicGroupPiece.tmul p g z = 0 := by
  obtain ⟨u, hu⟩ := isUnit_natCast_padicInt_of_coprime p hcop
  have hz : z = (M : ℤ) • (↑u⁻¹ * z) := by
    rw [zsmul_eq_mul, Int.cast_natCast, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hz, padicGroupPiece.tmul_zsmul, padicGroupPiece.zsmul_tmul, natCast_zsmul, hg,
    padicGroupPiece.tmul_zero_left]

private noncomputable def finitePadicSingleHom (G : Type u) [AddCommGroup G] (q : Nat.Primes) :
    G →+ ⨁ p : Nat.Primes, padicGroupPiece (p : ℕ) G :=
  (DirectSum.lof ℤ Nat.Primes
      (fun p : Nat.Primes ↦ padicGroupPiece (p : ℕ) G) q).toAddMonoidHom.comp
    { toFun := fun g ↦ padicGroupPiece.tmul (q : ℕ) g 1
      map_zero' := padicGroupPiece.tmul_zero_left (q : ℕ) G 1
      map_add' := fun g₁ g₂ ↦ padicGroupPiece.tmul_add_left (q : ℕ) g₁ g₂ 1 }

private noncomputable def primeFactorsFinset (N : ℕ) : Finset Nat.Primes :=
  N.primeFactors.attach.map
    ⟨fun (q : { x // x ∈ N.primeFactors }) ↦ ⟨q.1, (Nat.mem_primeFactors.mp q.2).1⟩,
      fun _ _ h ↦ Subtype.ext (congr_arg (fun p : Nat.Primes ↦ (p : ℕ)) h)⟩

private noncomputable def finitePadicDiagHom (G : Type u) [AddCommGroup G] :
    G →+ ⨁ p : Nat.Primes, padicGroupPiece (p : ℕ) G := by
  classical
  exact ∑ q ∈ primeFactorsFinset (Nat.card G), finitePadicSingleHom G q

private theorem finitePadicDiagHom_apply {G : Type u} [AddCommGroup G] [Finite G]
    (g : G) (p : Nat.Primes) :
    finitePadicDiagHom G g p = padicGroupPiece.tmul (p : ℕ) g 1 := by
  classical
  let N := Nat.card G
  have hN_ne : N ≠ 0 := Nat.ne_of_gt Nat.card_pos
  let S := primeFactorsFinset N
  have hsum : ∀ T : Finset Nat.Primes,
      (∑ q ∈ T, finitePadicSingleHom G q) g p = ∑ q ∈ T, (finitePadicSingleHom G q g) p := by
    intro T; induction T using Finset.induction with
    | empty => rfl
    | insert a T' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidHom.add_apply,
          DirectSum.add_apply, ih]
  change (∑ q ∈ S, finitePadicSingleHom G q) g p = _
  rw [hsum]
  by_cases hp : p ∈ S
  · rw [Finset.sum_eq_single p
      (fun q' _ hq' ↦ by
        simp [finitePadicSingleHom, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hq'.symm])
      (fun h ↦ absurd hp h)]
    simp [finitePadicSingleHom, DirectSum.lof_eq_of]
  · rw [Finset.sum_eq_zero fun q' hq' ↦ by
      have hne : p ≠ q' := fun h ↦ hp (h ▸ hq')
      simp [finitePadicSingleHom, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne]]
    have hnotdvd : ¬ (p : ℕ) ∣ N := fun hdvd ↦ hp (by
      have hmem : (p : ℕ) ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨p.2, hdvd, hN_ne⟩
      exact Finset.mem_map.mpr ⟨⟨(p : ℕ), hmem⟩, Finset.mem_attach _ _,
        Nat.Primes.coe_nat_injective rfl⟩)
    exact (tmul_eq_zero_of_nsmul_eq_zero_coprime (p : ℕ)
      ((p.2.coprime_iff_not_dvd.mpr hnotdvd).symm) card_nsmul_eq_zero' 1).symm

/-- Canonical splitting `G ≃+ ⨁_{p : Nat.Primes} G_p` for every finite commutative group `G`,
sending `g : G` to `(g ⊗ₜ[ℤ] 1)_p`. -/
noncomputable def finiteAddCommGroupEquivDirectSumPadicPiece (G : Type u) [AddCommGroup G]
    [Finite G] :
    G ≃+ ⨁ p : Nat.Primes, padicGroupPiece (p : ℕ) G := by
  classical
  let N := Nat.card G
  have hN_ne : N ≠ 0 := Nat.ne_of_gt Nat.card_pos
  refine AddEquiv.ofBijective (finitePadicDiagHom G) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro g hg; by_contra hg0
    have hord_ne1 : addOrderOf g ≠ 1 :=
      fun h1 ↦ hg0 (by simpa [h1] using addOrderOf_nsmul_eq_zero g)
    obtain ⟨p₀, hp₀_prime, hp₀_dvd⟩ := Nat.exists_prime_and_dvd hord_ne1
    let q : Nat.Primes := ⟨p₀, hp₀_prime⟩
    let _ : Fact (q : ℕ).Prime := ⟨q.2⟩
    let e := padicValNat (q : ℕ) N
    let M := N.divMaxPow (q : ℕ)
    have hmul : M * (q : ℕ) ^ e = N := Nat.divMaxPow_mul_pow_padicValNat (q : ℕ) N
    have hnotdvd_M : ¬ (q : ℕ) ∣ M := Nat.not_dvd_divMaxPow q.2.one_lt hN_ne
    let I : Ideal ℤ := Ideal.span {(((q : ℕ) ^ e : ℕ) : ℤ)}
    let πZ : ℤ_[(q : ℕ)] →ₗ[ℤ] (ℤ ⧸ I) :=
      ((Int.quotientSpanNatEquivZMod ((q : ℕ) ^ e)).symm.toRingHom.comp
        (PadicInt.toZModPow e)).toIntLinearMap
    let μ (x : G) : (ℤ ⧸ I) →ₗ[ℤ] G :=
      Submodule.liftQ I (LinearMap.toSpanSingleton ℤ G (M • x)) fun a ha ↦ by
        obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp ha
        change ((((q : ℕ) ^ e : ℕ) : ℤ) * k) • (M • x) = 0
        rw [mul_comm, mul_zsmul, natCast_zsmul, ← mul_nsmul', mul_comm, hmul,
          card_nsmul_eq_zero', zsmul_zero]
    let blinProj : G →ₗ[ℤ] (ℤ_[(q : ℕ)] →ₗ[ℤ] G) :=
      AddMonoidHom.toIntLinearMap
        { toFun := fun x ↦ (μ x).comp πZ
          map_zero' := LinearMap.ext fun z ↦ by
            obtain ⟨a, hπz⟩ := Ideal.Quotient.mk_surjective (πZ z)
            simp only [LinearMap.comp_apply, LinearMap.zero_apply, ← hπz]
            change a • (M • (0 : G)) = 0
            rw [smul_zero, smul_zero]
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun z ↦ by
            obtain ⟨a, hπz⟩ := Ideal.Quotient.mk_surjective (πZ z)
            simp only [LinearMap.comp_apply, LinearMap.add_apply, ← hπz]
            change a • (M • (x₁ + x₂)) = a • (M • x₁) + a • (M • x₂)
            rw [nsmul_add, zsmul_add] }
    let proj : padicGroupPiece (q : ℕ) G →ₗ[ℤ] G := TensorProduct.lift blinProj
    have hq0 : finitePadicDiagHom G g q = 0 := by rw [hg]; rfl
    rw [finitePadicDiagHom_apply] at hq0
    have hMg0 : M • g = 0 := by
      have h1 : proj (padicGroupPiece.tmul (q : ℕ) g 1) = 0 := by rw [hq0, map_zero]
      have hπ1 : πZ 1 = Ideal.Quotient.mk I 1 :=
        map_one ((Int.quotientSpanNatEquivZMod _).symm.toRingHom.comp _)
      change μ g (πZ 1) = 0 at h1
      rw [hπ1] at h1
      change (1 : ℤ) • (M • g) = 0 at h1
      simpa using h1
    exact hnotdvd_M (hp₀_dvd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hMg0))
  · intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add y₁ y₂ ih₁ ih₂ =>
        rcases ih₁ with ⟨g₁, hg₁⟩; rcases ih₂ with ⟨g₂, hg₂⟩
        exact ⟨g₁ + g₂, by rw [map_add, hg₁, hg₂]⟩
    | of q w =>
        change ∃ g : G, finitePadicDiagHom G g =
          DirectSum.of (fun p : Nat.Primes ↦ padicGroupPiece (p : ℕ) G) q w
        induction w using padicGroupPiece.induction_on with
        | add u₁ u₂ ih₁ ih₂ =>
            rcases ih₁ with ⟨g₁, hg₁⟩; rcases ih₂ with ⟨g₂, hg₂⟩
            exact ⟨g₁ + g₂, by rw [map_add, map_add, hg₁, hg₂]⟩
        | tmul x z =>
            let e := padicValNat (q : ℕ) N
            let M := N.divMaxPow (q : ℕ)
            have hmul : M * (q : ℕ) ^ e = N := Nat.divMaxPow_mul_pow_padicValNat (q : ℕ) N
            have hnotdvd_M : ¬ (q : ℕ) ∣ M := Nat.not_dvd_divMaxPow q.2.one_lt hN_ne
            have hcop_Mq : Nat.Coprime M (q : ℕ) := (q.2.coprime_iff_not_dvd.mpr hnotdvd_M).symm
            obtain ⟨v₀, u₀, hbez⟩ : IsCoprime (M : ℤ) (((q : ℕ) ^ e : ℕ) : ℤ) :=
              Nat.isCoprime_iff_coprime.mpr (hcop_Mq.pow_right e)
            let b : ℕ := (PadicInt.toZModPow e z).val
            let g₀ : G := (b : ℤ) • (v₀ • (M • x))
            have hg₀_eq : g₀ = (b : ℤ) • (v₀ • (M • x)) := rfl
            refine ⟨g₀, DFinsupp.ext fun q' ↦ ?_⟩
            rw [finitePadicDiagHom_apply]
            by_cases hqq' : q = q'
            · subst hqq'; rw [DirectSum.of_eq_same]
              have hpe_kill : (((q : ℕ) ^ e : ℕ) : ℤ) • (v₀ • (M • x)) = 0 := by
                rw [smul_comm, natCast_zsmul, ← mul_nsmul', mul_comm, hmul,
                  card_nsmul_eq_zero', smul_zero]
              have hker : z - (b : ℤ_[(q : ℕ)]) ∈ RingHom.ker (PadicInt.toZModPow e) := by
                rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
              rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
              obtain ⟨w₀, hw₀⟩ := hker
              have hz_eq : z = (b : ℤ_[(q : ℕ)]) + (((q : ℕ) ^ e : ℕ) : ℤ) • w₀ := by
                rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_pow, ← hw₀]; abel
              have h1 : padicGroupPiece.tmul (q : ℕ) g₀ 1 =
                  padicGroupPiece.tmul (q : ℕ) (v₀ • (M • x)) z := by
                rw [hg₀_eq, ← padicGroupPiece.zsmul_tmul, ← padicGroupPiece.tmul_zsmul,
                  zsmul_eq_mul, mul_one, Int.cast_natCast]
                conv_rhs => rw [hz_eq]
                rw [padicGroupPiece.tmul_add_right, padicGroupPiece.tmul_zsmul,
                  padicGroupPiece.zsmul_tmul, hpe_kill, padicGroupPiece.tmul_zero_left, add_zero]
              rw [h1]
              have hx_eq : v₀ • (M • x) = x - u₀ • (((q : ℕ) ^ e) • x) := by
                rw [← natCast_zsmul x M, ← natCast_zsmul x ((q : ℕ) ^ e), smul_smul, smul_smul]
                have hbez' : v₀ * (M : ℤ) = 1 - u₀ * (((q : ℕ) ^ e : ℕ) : ℤ) := by
                  linear_combination hbez
                rw [hbez', sub_zsmul, one_zsmul]; abel
              have hkill2 : padicGroupPiece.tmul (q : ℕ) (u₀ • (((q : ℕ) ^ e) • x)) z = 0 := by
                have hM0 : M • (u₀ • (((q : ℕ) ^ e) • x)) = 0 := by
                  rw [← natCast_zsmul, smul_comm (M : ℤ) u₀, natCast_zsmul, ← mul_nsmul', hmul,
                    card_nsmul_eq_zero', smul_zero]
                exact tmul_eq_zero_of_nsmul_eq_zero_coprime (q : ℕ) hcop_Mq hM0 z
              rw [hx_eq, sub_eq_add_neg, padicGroupPiece.tmul_add_left, ← neg_one_zsmul,
                ← padicGroupPiece.zsmul_tmul, hkill2, smul_zero, add_zero]
            · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hqq')]
              have hpe0 : ((q : ℕ) ^ e) • g₀ = 0 := by
                rw [hg₀_eq, smul_comm ((q : ℕ) ^ e) (b : ℤ), smul_comm ((q : ℕ) ^ e) v₀,
                  ← mul_nsmul', mul_comm, hmul, card_nsmul_eq_zero', smul_zero, smul_zero]
              have hcop_qq' : Nat.Coprime ((q : ℕ) ^ e) (q' : ℕ) :=
                ((Nat.coprime_primes q.2 q'.2).mpr
                  (fun h ↦ hqq' (Nat.Primes.coe_nat_injective h))).pow_left e
              exact tmul_eq_zero_of_nsmul_eq_zero_coprime (q' : ℕ) hcop_qq' hpe0 1

@[simp] theorem finiteAddCommGroupEquivDirectSumPadicPiece_apply {G : Type u} [AddCommGroup G]
    [Finite G] (g : G) (p : Nat.Primes) :
    finiteAddCommGroupEquivDirectSumPadicPiece G g p = padicGroupPiece.tmul (p : ℕ) g 1 :=
  finitePadicDiagHom_apply g p

end Papers.arxiv_2603_26932

end
