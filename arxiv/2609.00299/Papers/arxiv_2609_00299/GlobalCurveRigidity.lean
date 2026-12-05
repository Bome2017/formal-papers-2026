module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alain Connes and Caterina Consani, "The Absolute Twistor Line and the Geometry of
\overline{\mathrm{Spec}\,\mathbf{Z}}", arXiv:2609.00299 (2026-08-31),
https://arxiv.org/abs/2609.00299. Original paper copyright (c) 2026 Alain Connes and Caterina
Consani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2609_00299.GlobalCurve

import Mathlib.CategoryTheory.Category.ULift
import Mathlib.Tactic.NormNum

/-!
# Odd Arithmetic Topos and Frobenius Rigidity of $\bar{\mathscr{C}}$

Formalizes the odd arithmetic topos formulation and global-section
Frobenius rigidity of Section 7.1 of Alain Connes and
Caterina Consani, *The Absolute Twistor Line and the Geometry of
$\overline{\mathrm{Spec}\,\mathbf{Z}}$*:

1. The odd arithmetic topos $\widehat{\mathbb{N}^\times_{\mathrm{odd}}}$ (`OddArithToposObj`,
   `OddArithToposHom`), terminal object `oddArithTerminal`, and global sections as simultaneous
   odd-Frobenius fixed points (`oddArithGlobalSectionsEquivFixed`).
2. The global absolute curve $\bar{\mathscr{C}}$ internal to
   $\widehat{\mathbb{N}^\times_{\mathrm{odd}}}$ (`globalCurveSpaceOddArithObj`,
   `globalCurveSectionsOddArithObj`).
3. Frobenius fixed-point rigidity locally at $\Omega_+$ (`xPlusFrobFixedIsoF12`), at finite primes
   $(p)$ (`finPrimeLocalStalkFrobFixedIsoF12`), over nonempty opens
   (`globalCurveOpenFrobFixedIsoF12`), and globally (`globalCurveTopFrobFixedIsoF12`,
   `globalCurveOddArithGlobalSectionsEquiv`, `globalCurveTop_frobFixed_stalk_compat`,
   `exists_globalCurveTop_not_frobFixed`).

## Source correspondence

Citing `CC.tex` (`arXiv:2609.00299`, Section 7.1):
- : `OddArithToposObj`, `OddArithToposHom`, `oddArithTerminal`,
  `oddArithGlobalSectionsEquivFixed`, `globalCurveSpaceOddArithObj`,
  `globalCurveSectionsOddArithObj`, `globalCurveSectionsOddArithMap`,
  `globalCurveSectionsOddArithLevelMap`.
- : `xPlusFrobFixedIsoF12`,
  `finPrimeLocalStalkFrobFixedIsoF12`, `globalCurveGenericSpec`, `globalCurveOpenFrobFixedIsoF12`,
  `globalCurveTopFrobFixedIsoF12`, `globalCurveOddArithGlobalSectionsEquiv`,
  `globalCurveTop_frobFixed_stalk_compat`, `exists_globalCurveTop_not_frobFixed`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_00299

open CategoryTheory TopologicalSpace SegalGammaSet
open CommSAlgebraOver (pullbackSnd pullbackFst_comp_eq_pullbackSnd_comp fixedSubalgebra
  fixedSubalgebraι fixedSubalgebraLift fixedSubalgebraι_comp_eq fixedSubalgebraLift_comp_ι)
open scoped Papers.arxiv_2609_00299

universe u

private lemma ulift_exp_eq {α : Type*} (x : ULift.{u} (WithZero (Multiplicative α))) :
    x = 0 ∨ ∃ a : α, x = ULift.up (WithZero.exp a) := by
  rcases x with ⟨x⟩; cases x with
  | zero => exact Or.inl rfl
  | coe a => exact Or.inr ⟨Multiplicative.toAdd a,
    ULift.ext (by rw [WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd])⟩

private lemma ulift_exp_pow {α : Type*} [AddMonoid α] (a : α) (n : ℕ) :
    (ULift.up (WithZero.exp a) : ULift.{u} (WithZero (Multiplicative α))) ^ n =
      ULift.up (WithZero.exp (n • a)) :=
  ULift.ext (by change (WithZero.exp a) ^ n = WithZero.exp (n • a); rw [← WithZero.exp_nsmul])

private lemma global_smashMk_ne_zero {C M : Type*} [Zero C] [Zero M] {c : C} {m : M}
    (hc : c ≠ 0) (hm : m ≠ 0) : MonoidWithZeroSmash.smashMk c m ≠ 0 := fun h ↦
  ((MonoidWithZeroSmash.smashMk_eq_zero_iff).1 h).elim hc hm

private lemma global_sphericalSmash_mk_inj {C M : Type*} [Zero C] [Zero M] {k : ℕ}
    {c₁ c₂ : C} {m₁ m₂ : M} {i₁ i₂ : Fin (k + 1)} (hc₁ : c₁ ≠ 0) (hm₁ : m₁ ≠ 0) (hi₁ : i₁ ≠ 0)
    (h : SphericalElem.mk (MonoidWithZeroSmash.smashMk c₁ m₁) i₁ =
      SphericalElem.mk (MonoidWithZeroSmash.smashMk c₂ m₂) i₂) :
    c₁ = c₂ ∧ m₁ = m₂ ∧ i₁ = i₂ := by
  obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq.mpr hi₁
  have hsm₁ := global_smashMk_ne_zero hc₁ hm₁
  have hi₂ : i₂ ≠ 0 := fun hi20 ↦ by
    subst hi20; rw [SphericalElem.mk_zero_right] at h
    exact (SphericalElem.mk_eq_zero_iff.1 h).elim hsm₁ (Fin.succ_ne_zero j₁)
  obtain ⟨j₂, rfl⟩ := Fin.exists_succ_eq.mpr hi₂
  obtain ⟨hsm_eq, rfl⟩ := SphericalElem.mk_inj hsm₁ h
  obtain ⟨rfl, rfl⟩ := MonoidWithZeroSmash.smashMk_inj hc₁ hm₁ hsm_eq; exact ⟨rfl, rfl, rfl⟩

/-! ### 1. Odd arithmetic topos $\widehat{\mathbb{N}^\times_{\mathrm{odd}}}$ and
`def:absolute_curve` -/

/-- Object of $\widehat{\mathbb{N}^\times_{\mathrm{odd}}}$: a type with a `MulAction OddNatPos`. -/
structure OddArithToposObj : Type (u + 1) where
  /-- Underlying set/carrier in $\widehat{\mathbb{N}^\times_{\mathrm{odd}}}$. -/
  carrier : Type u
  /-- Action of $\mathbb{N}^\times_{\mathrm{odd}}$ on `carrier`. -/
  mulAction : MulAction OddNatPos carrier

instance instMulActionOddArithToposCarrier (X : OddArithToposObj.{u}) :
    MulAction OddNatPos X.carrier := X.mulAction

/-- Equivariant morphism in $\widehat{\mathbb{N}^\times_{\mathrm{odd}}}$. -/
structure OddArithToposHom (X Y : OddArithToposObj.{u}) : Type u where
  /-- Underlying map `X.carrier → Y.carrier`. -/
  toFun : X.carrier → Y.carrier
  /-- Equivariance under the `OddNatPos` action. -/
  map_smul' : ∀ (n : OddNatPos) (x : X.carrier), toFun (n • x) = n • toFun x

@[ext] theorem OddArithToposHom.ext {X Y : OddArithToposObj.{u}} {f g : OddArithToposHom X Y}
    (h : ∀ x : X.carrier, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr 1; exact funext h

instance instCategoryOddArithToposObj : Category OddArithToposObj.{u} where
  Hom := OddArithToposHom
  id _ := ⟨fun x ↦ x, fun _ _ ↦ rfl⟩
  comp f g := ⟨fun x ↦ g.toFun (f.toFun x), fun n x ↦ by rw [f.map_smul', g.map_smul']⟩
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl

@[simp, grind =] theorem oddArithToposHom_id_toFun (X : OddArithToposObj.{u}) (x : X.carrier) :
    (𝟙 X : X ⟶ X).toFun x = x := by rfl

@[simp, grind =] theorem oddArithToposHom_comp_toFun {X Y Z : OddArithToposObj.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (x : X.carrier) : (f ≫ g).toFun x = g.toFun (f.toFun x) := by rfl

/-- Terminal object $\mathbf{1}$ of $\widehat{\mathbb{N}^\times_{\mathrm{odd}}}$. -/
@[expose] def oddArithTerminal : OddArithToposObj.{u} where
  carrier := PUnit.{u + 1}
  mulAction := { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }

/-- Categorical global sections $\Gamma(X) = \mathrm{Hom}(\mathbf{1}, X)$ as `OddNatPos` fixed
points. -/
def oddArithGlobalSectionsEquivFixed (X : OddArithToposObj.{u}) :
    (oddArithTerminal.{u} ⟶ X) ≃ {x : X.carrier // ∀ n : OddNatPos, n • x = x} where
  toFun f := ⟨f.toFun PUnit.unit, fun n ↦ (f.map_smul' n PUnit.unit).symm⟩
  invFun x := ⟨fun _ ↦ x.1, fun n _ ↦ (x.2 n).symm⟩
  left_inv _ := OddArithToposHom.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl

@[simp, grind =] theorem oddArithGlobalSectionsEquivFixed_apply (X : OddArithToposObj.{u})
    (f : oddArithTerminal.{u} ⟶ X) :
    (oddArithGlobalSectionsEquivFixed X f).1 = f.toFun PUnit.unit := by rfl

@[simp, grind =] theorem oddArithGlobalSectionsEquivFixed_symm_toFun (X : OddArithToposObj.{u})
    (x : {x : X.carrier // ∀ n : OddNatPos, n • x = x}) (u : PUnit.{u + 1}) :
    ((oddArithGlobalSectionsEquivFixed X).symm x).toFun u = x.1 := by rfl

/-- Topological space `GlobalCurveSpace` in $\widehat{\mathbb{N}^\times_{\mathrm{odd}}}$ with
the trivial `OddNatPos` action. -/
@[expose] def globalCurveSpaceOddArithObj : OddArithToposObj.{0} where
  carrier := GlobalCurveSpace
  mulAction := { smul := fun _ z ↦ z, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }

/-- Every `n : OddNatPos` acts continuously on `globalCurveSpaceOddArithObj`. -/
theorem continuous_globalCurveSpace_oddNatPos_smul (n : OddNatPos) :
    Continuous (fun z : GlobalCurveSpace ↦
      let z' : globalCurveSpaceOddArithObj.carrier := z
      show GlobalCurveSpace from n • z') := continuous_id

/-- Level-$k$ section object $\mathcal{O}_{\bar{\mathscr{C}}}(U)(k_+)$ in
$\widehat{\mathbb{N}^\times_{\mathrm{odd}}}$, with `n : OddNatPos` acting by
`globalCurveFrobenius`. -/
@[expose] def globalCurveSectionsOddArithObj (U : Opens (TopCat.of GlobalCurveSpace)) (k : ℕ) :
    OddArithToposObj.{u} where
  carrier := (globalCurveSheaf.{u}.obj.obj (Opposite.op U)).toSAlgebra.obj k
  mulAction :=
    { smul := fun n s ↦
        (globalCurveFrobenius.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) U).toHom.toHom.app k s
      one_smul := fun s ↦ by
        have h : globalCurveFrobenius.{u} (1 : OddNatPos).1
            (mem_oddNatPosSubmonoid_iff.1 (1 : OddNatPos).2) U = 𝟙 _ := by
          convert globalCurveFrobenius_one.{u} U using 2
        exact congrArg (fun ψ : globalCurveSheaf.{u}.obj.obj (Opposite.op U) ⟶ _ ↦
          ψ.toHom.toHom.app k s) h
      mul_smul := fun m n s ↦ by
        have hmn : globalCurveFrobenius.{u} (m * n).1
            (mem_oddNatPosSubmonoid_iff.1 (m * n).2) U =
            globalCurveFrobenius.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) U ≫
              globalCurveFrobenius.{u} m.1 (mem_oddNatPosSubmonoid_iff.1 m.2) U := by
          have heq : (m * n).1 = n.1 * m.1 := congrArg Subtype.val (mul_comm m n)
          convert globalCurveFrobenius_mul (mem_oddNatPosSubmonoid_iff.1 n.2)
            (mem_oddNatPosSubmonoid_iff.1 m.2) U using 2
        exact congrArg (fun ψ : globalCurveSheaf.{u}.obj.obj (Opposite.op U) ⟶ _ ↦
          ψ.toHom.toHom.app k s) hmn }

@[simp, grind =] theorem globalCurveSectionsOddArithObj_smul
    (U : Opens (TopCat.of GlobalCurveSpace)) (k : ℕ) (n : OddNatPos)
    (s : (globalCurveSectionsOddArithObj.{u} U k).carrier) :
    n • s = (globalCurveFrobenius.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) U).toHom.toHom.app
      k s := by rfl

/-- Sheaf restriction map lifted to a morphism in $\widehat{\mathbb{N}^\times_{\mathrm{odd}}}$. -/
def globalCurveSectionsOddArithMap {V U : Opens (TopCat.of GlobalCurveSpace)} (f : V ⟶ U)
    (k : ℕ) :
    globalCurveSectionsOddArithObj.{u} U k ⟶ globalCurveSectionsOddArithObj.{u} V k where
  toFun s := (globalCurveSheaf.{u}.obj.map f.op).toHom.toHom.app k s
  map_smul' n s := congrArg (fun ψ : globalCurveSheaf.{u}.obj.obj (Opposite.op U) ⟶ _ ↦
      ψ.toHom.toHom.app k s)
    (globalCurveFrobenius_naturality n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) f)

/-- Structural $\Gamma^{\mathrm{op}}$-map on `globalCurveSectionsOddArithObj` in
$\widehat{\mathbb{N}^\times_{\mathrm{odd}}}$. -/
def globalCurveSectionsOddArithLevelMap (U : Opens (TopCat.of GlobalCurveSpace)) {k ℓ : ℕ}
    (g : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) :
    globalCurveSectionsOddArithObj.{u} U k ⟶ globalCurveSectionsOddArithObj.{u} U ℓ where
  toFun s := (globalCurveSheaf.{u}.obj.obj (Opposite.op U)).toSAlgebra.map g s
  map_smul' n s := (SModule.naturality
    (globalCurveFrobenius.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) U).toHom.toHom g s).symm

/-! ### 2. Frobenius rigidity (`prop:global_sections_frobenius`) -/

private def isoF12OfStructureHomBijective_global (A : CommSAlgebraOver spmSAlgebraU.{u})
    (hbij : ∀ k : ℕ, Function.Bijective (A.structureHom.toHom.app k)) : A ≅ f12Base.{u} :=
  let e k := Equiv.ofBijective (A.structureHom.toHom.app k) (hbij k)
  have hre k y : A.structureHom.toHom.app k ((e k).symm y) = y := (e k).apply_symm_apply y
  have hinj k := (hbij k).1
  { hom := CommSAlgebraOver.homMk
      { toHom := SModule.homMk (fun k p ↦ f12Base.{u}.structureHom.toHom.app k ((e k).symm p))
          (fun k ↦ by rw [show (e k).symm (A.toSAlgebra.zero k) = spmSAlgebraU.{u}.zero k from
            hinj k (by rw [hre, SModule.app_zero]), SModule.app_zero])
          (fun f p ↦ by rw [show (e _).symm (A.toSAlgebra.map f p) = spmSAlgebraU.{u}.map f
            ((e _).symm p) from hinj _ (by rw [hre, SModule.naturality, hre]),
            SModule.naturality])
        map_one := by
          change f12Base.{u}.structureHom.toHom.app 1 ((e 1).symm A.toSAlgebra.one) = _
          rw [show (e 1).symm A.toSAlgebra.one = spmSAlgebraU.{u}.one from
            hinj 1 (by rw [hre, A.structureHom.map_one]), f12Base.{u}.structureHom.map_one]
        map_mul := fun x y ↦ by
          change f12Base.{u}.structureHom.toHom.app _ ((e _).symm (A.toSAlgebra.mul x y)) =
            f12Base.{u}.toSAlgebra.mul (f12Base.{u}.structureHom.toHom.app _ ((e _).symm x))
              (f12Base.{u}.structureHom.toHom.app _ ((e _).symm y))
          rw [show (e _).symm (A.toSAlgebra.mul x y) = spmSAlgebraU.{u}.mul ((e _).symm x)
              ((e _).symm y) from hinj _ (by rw [hre, A.structureHom.map_mul, hre, hre]),
            f12Base.{u}.structureHom.map_mul] }
      (SAlgebra.hom_ext fun k w ↦
        congrArg (f12Base.{u}.structureHom.toHom.app k) ((e k).symm_apply_apply w))
    inv := spmBaseOverInitialHom A
    hom_inv_id := CommSAlgebraOver.hom_ext fun k p ↦
      (congrArg (fun ψ : spmSAlgebraU.{u} ⟶ A.toSAlgebra ↦ ψ.toHom.app k ((e k).symm p))
        (spmBaseOverInitialHom A).map_structure).trans (hre k p)
    inv_hom_id := (spmBaseOver_hom_eq_initialHom f12Base.{u} _).trans
      (spmBaseOver_hom_eq_initialHom f12Base.{u} _).symm }

private lemma signToBombelliMu4_eq_zero_iff_global (c : SignType) :
    signToBombelliMu4.{u} c = 0 ↔ c = 0 := by
  cases c with
  | zero => exact iff_of_true (map_zero _) rfl
  | pos => exact iff_of_false (fun h ↦ WithZero.coe_ne_zero (congrArg ULift.down h)) (by decide)
  | neg => exact iff_of_false mu4Eps_ne_zero (by decide)

private lemma signToBombelliMu4_inj_global : Function.Injective (signToBombelliMu4.{u}) := by
  intro c₁ c₂ h; have hd := congrArg ULift.down h
  cases c₁ <;> cases c₂ <;> first | rfl | exact False.elim (by revert hd; decide)

private lemma bombelliAlg_structureHom_inj_global {M : Type u} [CommMonoidWithZero M] [Nontrivial M]
    (k : ℕ) : Function.Injective ((bombelliAlg M).structureHom.toHom.app k) := by
  intro w₁ w₂ hw; rcases w₁ with ⟨w₁⟩; rcases w₂ with ⟨w₂⟩
  obtain ⟨c₁, i₁, rfl⟩ := SpmElem.exists_mkSign w₁; obtain ⟨c₂, i₂, rfl⟩ := SpmElem.exists_mkSign w₂
  rw [bombelliAlg_structureHom_mkSign, bombelliAlg_structureHom_mkSign] at hw; apply ULift.ext
  by_cases h1 : c₁ = 0 ∨ i₁ = 0
  · have hz1 : SphericalElem.mk (MonoidWithZeroSmash.smashMk (signToBombelliMu4.{u} c₁) (1 : M))
        i₁ = SphericalElem.zero (MonoidWithZeroSmash BombelliMu4.{u} M) k := by
      rw [SphericalElem.mk_eq_zero_iff, MonoidWithZeroSmash.smashMk_eq_zero_iff]
      rcases h1 with rfl | rfl; exacts [Or.inl (Or.inl (map_zero _)), Or.inr rfl]
    have hw' : SphericalElem.mk (MonoidWithZeroSmash.smashMk (signToBombelliMu4.{u} c₂) (1 : M))
        i₂ = SphericalElem.zero _ k := hw.symm.trans hz1
    rw [SphericalElem.mk_eq_zero_iff, MonoidWithZeroSmash.smashMk_eq_zero_iff,
      signToBombelliMu4_eq_zero_iff_global] at hw'
    have h2 : c₂ = 0 ∨ i₂ = 0 := by
      rcases hw' with (hc | hm) | hi
      · exact Or.inl hc
      · exact False.elim (one_ne_zero hm)
      · exact Or.inr hi
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      simp [SpmElem.mkSign_zero_left, SpmElem.mkSign_zero_right] <;> rfl
  · push Not at h1
    obtain ⟨hc_eq, _, hi_eq⟩ := global_sphericalSmash_mk_inj
      (mt (signToBombelliMu4_eq_zero_iff_global c₁).mp h1.1) one_ne_zero h1.2 hw
    rw [signToBombelliMu4_inj_global hc_eq, hi_eq]

/-- Any positive spatial monomial $T^r$ ($r \neq 0$) on the archimedean stalk model is moved by
the cubic Frobenius ($n = 3$). -/
theorem bombelliGenM_pow_three_ne_self {r : ℕ} (hr : r ≠ 0) :
    bombelliGenM (coordTPlus.{u} ^ r) ^ 3 ≠ bombelliGenM (coordTPlus.{u} ^ r) := by
  intro h; rw [← bombelliGenM_pow ZGe0Mon.{u} (coordTPlus.{u} ^ r) 3] at h
  have hval := congrArg SAlgebra.Obj1.val h; rw [bombelliGenM_val, bombelliGenM_val] at hval
  have hpow (m : ℕ) : coordTPlus.{u} ^ m = ULift.up (WithZero.exp m) := by
    rw [coordTPlus_def, ulift_exp_pow, smul_eq_mul, mul_one]
  change SphericalElem.mk _ _ = SphericalElem.mk _ _ at hval; rw [← pow_mul] at hval
  obtain ⟨_, hexp, _⟩ := global_sphericalSmash_mk_inj
    (fun h0 ↦ WithZero.coe_ne_zero (congrArg ULift.down h0))
    (by rw [hpow]; exact fun hz ↦ WithZero.exp_ne_zero (congrArg ULift.down hz))
    (Fin.succ_ne_zero 0) hval
  rw [hpow, hpow] at hexp
  have heq := WithZero.exp_injective (congrArg ULift.down hexp); omega

/-- On the archimedean stalk model, $J_+^3 = \epsilon J_+$. -/
theorem bombelliGenJ_pow_three_eq_eps_mul :
    bombelliGenJ ZGe0Mon.{u} ^ 3 = f12AlgEps xAlgPlus.{u} * bombelliGenJ ZGe0Mon.{u} := by
  rw [← bombelliFrobenius_genJ ZGe0Mon.{u} 3 (by decide), bombelliFrobenius_genJ_eq_ite]
  simp [show (3 : ℕ) % 4 ≠ 1 by decide]

/-- On the archimedean stalk model, $J_+^3 \neq J_+$. -/
theorem bombelliGenJ_pow_three_ne_self :
    bombelliGenJ ZGe0Mon.{u} ^ 3 ≠ bombelliGenJ ZGe0Mon.{u} := by
  intro h; have hval := congrArg SAlgebra.Obj1.val h
  rw [bombelliGenJ_pow_three_eq_eps_mul, SAlgebra.Obj1.mul_val, f12AlgEps_val, bombelliGenJ_val]
    at hval
  change SphericalElem.mul ((bombelliAlg ZGe0Mon.{u}).structureHom.toHom.app 1
    (ULift.up (SpmElem.mkSign (-1) 1))) (SphericalElem.mk _ _) = _ at hval
  rw [bombelliAlg_structureHom_mkSign, signToBombelliMu4_neg_one, SphericalElem.mul_mk] at hval
  change SphericalElem.mk _ (0 : Fin 1).succ = _ at hval
  rw [MonoidWithZeroSmash.smashMk_mul_smashMk, mul_one] at hval
  obtain ⟨hc, _, _⟩ := global_sphericalSmash_mk_inj (mul_ne_zero mu4Eps_ne_zero mu4J_ne_zero)
    (fun hz ↦ WithZero.coe_ne_zero (congrArg ULift.down hz)) (Fin.succ_ne_zero 0) hval
  exact (by decide : (2 : ZMod 4) + 1 ≠ 1) (WithZero.exp_injective (congrArg ULift.down hc))

/-- Archimedean local place Frobenius rigidity (`prop:global_sections_frobenius`): the odd
Frobenius fixed subalgebra of $\mathcal{O}(\Omega_+)$ collapses to $\mathbf{F}_{1^2}$. -/
def xPlusFrobFixedIsoF12 :
    fixedSubalgebra xAlgPlus.{u}
        (Set.range fun n : OddNatPos ↦
          bombelliFrobenius ZGe0Mon.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2)) ≅
      f12Base.{u} := by
  refine isoF12OfStructureHomBijective_global _ fun k ↦
    ⟨fun _ _ hw ↦ bombelliAlg_structureHom_inj_global (M := ZGe0Mon.{u}) k
      (congrArg Subtype.val hw), ?_⟩
  rintro ⟨x, hx⟩; obtain ⟨w, i, rfl⟩ := SphericalElem.exists_mk x
  obtain ⟨c, m, rfl⟩ := MonoidWithZeroSmash.exists_smashMk w
  by_cases h0 : SphericalElem.mk (MonoidWithZeroSmash.smashMk c m) i =
      SphericalElem.zero (MonoidWithZeroSmash BombelliMu4.{u} ZGe0Mon.{u}) k
  · refine ⟨spmSAlgebraU.{u}.zero k, Subtype.ext ?_⟩
    change (bombelliAlg ZGe0Mon.{u}).structureHom.toHom.app k (spmSAlgebraU.{u}.zero k) = _
    rw [SModule.app_zero]; exact h0.symm
  · rw [SphericalElem.mk_eq_zero_iff, MonoidWithZeroSmash.smashMk_eq_zero_iff] at h0
    push Not at h0; rcases h0 with ⟨⟨hc, hm⟩, hi⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
    rcases ulift_exp_eq c with rfl | ⟨a, rfl⟩; · exact False.elim (hc rfl)
    rcases ulift_exp_eq m with rfl | ⟨r, rfl⟩; · exact False.elim (hm rfl)
    have h3 := hx (bombelliFrobenius ZGe0Mon.{u} 3 (by decide))
      ⟨⟨3, mem_oddNatPosSubmonoid_iff.2 (by decide)⟩, rfl⟩
    rw [bombelliFrobenius_app_mk, ulift_exp_pow, ulift_exp_pow] at h3
    obtain ⟨hc_eq, hm_eq, _⟩ := global_sphericalSmash_mk_inj
      (fun hz ↦ WithZero.exp_ne_zero (congrArg ULift.down hz))
      (fun hz ↦ WithZero.exp_ne_zero (congrArg ULift.down hz)) (Fin.succ_ne_zero j) h3
    have hr0 : r = 0 := by
      have h : 3 * r = r := WithZero.exp_injective (congrArg ULift.down hm_eq); omega
    have ha3 : 3 • a = a := WithZero.exp_injective (congrArg ULift.down hc_eq)
    rcases (by decide : ∀ z : ZMod 4, 3 • z = z → z = 0 ∨ z = 2) a ha3 with rfl | rfl
    · refine ⟨ULift.up (SpmElem.mkSign 1 j.succ), Subtype.ext ?_⟩
      dsimp only; change (bombelliAlg ZGe0Mon.{u}).structureHom.toHom.app k _ = _
      rw [bombelliAlg_structureHom_mkSign, hr0]; rfl
    · refine ⟨ULift.up (SpmElem.mkSign (-1) j.succ), Subtype.ext ?_⟩
      dsimp only; change (bombelliAlg ZGe0Mon.{u}).structureHom.toHom.app k _ = _
      rw [bombelliAlg_structureHom_mkSign, signToBombelliMu4_neg_one, hr0]; rfl

private lemma range_oddNatPos_eq_odd {α : Type*} (f : ∀ n : ℕ, Odd n → α) :
    (Set.range fun n : OddNatPos ↦ f n.1 (mem_oddNatPosSubmonoid_iff.1 n.2)) =
      (Set.range fun n : {n : ℕ // Odd n} ↦ f n.1 n.2) := by
  ext φ; constructor
  · rintro ⟨⟨n, hn⟩, rfl⟩; exact ⟨⟨n, mem_oddNatPosSubmonoid_iff.1 hn⟩, rfl⟩
  · rintro ⟨⟨n, hn⟩, rfl⟩; exact ⟨⟨n, mem_oddNatPosSubmonoid_iff.2 hn⟩, rfl⟩

/-- Finite-prime local stalk Frobenius rigidity at $(p) \in \mathrm{Spec}\,\mathbf{Z}$ on the
prime stalk $\mathbf{F}_{1^2}[T^{\mathbb{Z}[1/p]_{\ge 0}}]$ (`finPrimeStalkAlg p`, matching
`globalCurvePrimeStalkIso`). -/
def finPrimeLocalStalkFrobFixedIsoF12 (p : ℕ) :
    fixedSubalgebra (finPrimeStalkAlg.{u} p)
        (Set.range fun n : OddNatPos ↦
          spmSphericalFrobenius (FinPrimeMonoid.{u} p) n.1
            (mem_oddNatPosSubmonoid_iff.1 n.2)) ≅ f12Base.{u} :=
  (eqToIso (by rw [range_oddNatPos_eq_odd
    (fun n hn ↦ spmSphericalFrobenius (FinPrimeMonoid.{u} p) n hn)])).trans
    (finPrimeStalkFrobFixedIsoF12.{u} p)

/-- Generic-point specialization $\mathcal{O}_{\bar{\mathscr{C}}}(U) \longrightarrow
\mathbf{F}_{1^2}$ on nonempty $U \subseteq |\bar{\mathscr{C}}|$. -/
def globalCurveGenericSpec (U : Opens (TopCat.of GlobalCurveSpace))
    (hU : (U : Set GlobalCurveSpace).Nonempty) :
    globalCurveSheaf.{u}.obj.obj (Opposite.op U) ⟶ f12Base.{u} :=
  (globalCurveObjIsoFinCurve.{u} U hU).hom ≫
    finCurveToF12.{u} (finPreimage U) (finPreimage_nonempty_of_nonempty hU)

/-- `globalCurveGenericSpec` agrees with `cInftyToF12` via the Artin pullback square. -/
theorem globalCurveGenericSpec_eq_cInfty (U : Opens (TopCat.of GlobalCurveSpace))
    (hU : (U : Set GlobalCurveSpace).Nonempty) :
    globalCurveGenericSpec.{u} U hU =
      eqToHom (globalCurveSheaf_obj_of_nonempty hU) ≫
        pullbackSnd (finCurveToF12.{u} (finPreimage U) (finPreimage_nonempty_of_nonempty hU))
          (cInftyToF12.{u} (infPreimage U) (true_mem_infPreimage_of_nonempty hU)) ≫
        cInftyToF12.{u} (infPreimage U) (true_mem_infPreimage_of_nonempty hU) := by
  rw [globalCurveGenericSpec, globalCurveObjIsoFinCurve_hom, Category.assoc,
    pullbackFst_comp_eq_pullbackSnd_comp]

private lemma eq_of_comp_fixedSubalgebraι_global {A : CommSAlgebraOver spmSAlgebraU.{u}}
    {S : Set (A ⟶ A)} {D : CommSAlgebraOver spmSAlgebraU.{u}} {f g : D ⟶ fixedSubalgebra A S}
    (h : f ≫ fixedSubalgebraι A S = g ≫ fixedSubalgebraι A S) : f = g :=
  CommSAlgebraOver.hom_ext fun k x ↦ Subtype.ext
    (congrArg (fun ψ : D ⟶ A ↦ ψ.toHom.toHom.app k x) h)

private def fixedSubalgebraIsoOfIso_global {A B : CommSAlgebraOver spmSAlgebraU.{u}} (e : A ≅ B)
    {ι : Type*} (F : ι → (A ⟶ A)) (G : ι → (B ⟶ B)) (hFG : ∀ i, F i ≫ e.hom = e.hom ≫ G i) :
    fixedSubalgebra A (Set.range F) ≅ fixedSubalgebra B (Set.range G) where
  hom := fixedSubalgebraLift B (Set.range G) (fixedSubalgebraι A (Set.range F) ≫ e.hom) (by
    rintro _ ⟨i, rfl⟩; rw [Category.assoc, ← hFG i, ← Category.assoc,
      fixedSubalgebraι_comp_eq A (Set.range F) ⟨i, rfl⟩])
  inv := fixedSubalgebraLift A (Set.range F) (fixedSubalgebraι B (Set.range G) ≫ e.inv) (by
    rintro _ ⟨i, rfl⟩
    have hinv : e.inv ≫ F i = G i ≫ e.inv := (e.inv_comp_eq).2 (by
      rw [← Category.assoc, ← hFG i, Category.assoc, e.hom_inv_id, Category.comp_id])
    rw [Category.assoc, hinv, ← Category.assoc, fixedSubalgebraι_comp_eq B (Set.range G) ⟨i, rfl⟩])
  hom_inv_id := eq_of_comp_fixedSubalgebraι_global (by
    simp only [Category.assoc, fixedSubalgebraLift_comp_ι]; rw [← Category.assoc,
      fixedSubalgebraLift_comp_ι, Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp])
  inv_hom_id := eq_of_comp_fixedSubalgebraι_global (by
    simp only [Category.assoc, fixedSubalgebraLift_comp_ι]; rw [← Category.assoc,
      fixedSubalgebraLift_comp_ι, Category.assoc, e.inv_hom_id, Category.comp_id, Category.id_comp])

/-- Odd Frobenius fixed-point rigidity on sections of `globalCurveSheaf` over any nonempty open
subset $U \subseteq |\bar{\mathscr{C}}|$. -/
def globalCurveOpenFrobFixedIsoF12 (U : Opens (TopCat.of GlobalCurveSpace))
    (hU : (U : Set GlobalCurveSpace).Nonempty) :
    fixedSubalgebra (globalCurveSheaf.{u}.obj.obj (Opposite.op U))
        (Set.range fun n : OddNatPos ↦
          globalCurveFrobenius.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) U) ≅ f12Base.{u} :=
  (fixedSubalgebraIsoOfIso_global (globalCurveObjIsoFinCurve.{u} U hU)
    (fun n : OddNatPos ↦ globalCurveFrobenius.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) U)
    (fun n : OddNatPos ↦
      finCurveFrobenius.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) (finPreimage U))
    (fun n ↦ globalCurveFrobenius_comp_isoFinCurve n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) hU)).trans
    ((eqToIso (by rw [range_oddNatPos_eq_odd
      (fun n hn ↦ finCurveFrobenius.{u} n hn (finPreimage U))])).trans
      (finCurveOpenFrobFixedIsoF12 (finPreimage U) (finPreimage_nonempty_of_nonempty hU)))

/-- Proposition `prop:global_sections_frobenius` (algebra isomorphism): the simultaneous odd
Frobenius fixed subalgebra of $\mathcal{O}_{\bar{\mathscr{C}}}(\top)$ is $\mathbf{F}_{1^2}$. -/
def globalCurveTopFrobFixedIsoF12 :
    fixedSubalgebra (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤))
        (Set.range fun n : OddNatPos ↦
          globalCurveFrobenius.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) ⊤) ≅ f12Base.{u} :=
  globalCurveOpenFrobFixedIsoF12.{u} ⊤ ⟨etaGlobal, trivial⟩

@[simp] theorem globalCurveTopFrobFixedIsoF12_inv :
    globalCurveTopFrobFixedIsoF12.{u}.inv =
      spmBaseOverInitialHom (fixedSubalgebra (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤))
        (Set.range fun n : OddNatPos ↦
          globalCurveFrobenius.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) ⊤)) :=
  spmBaseOver_hom_eq_initialHom _ _

private abbrev globalTopFrobSet :
    Set (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤) ⟶
      globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)) :=
  Set.range fun n : OddNatPos ↦ globalCurveFrobenius.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) ⊤

/-- Stalk compatibility rigidity matching `prop:global_sections_frobenius`: any
odd-Frobenius-fixed global section agrees globally, at every finite prime stalk
$(p) \in \mathcal{P}$, and on both the finite and archimedean pullback projections with the
$\mathbf{F}_{1^2}$-image of its generic specialization $s_\eta \in \mathbf{F}_{1^2}(k_+)$, and
satisfies local-to-generic stalk compatibility $\rho_v(s_v) = s_\eta$ at every place. -/
theorem globalCurveTop_frobFixed_stalk_compat {k : ℕ}
    (s : (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).toSAlgebra.obj k)
    (hs : ∀ n : OddNatPos,
      (globalCurveFrobenius.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) ⊤).toHom.toHom.app k s =
        s) :
    let hTop : ((⊤ : Opens (TopCat.of GlobalCurveSpace)) : Set GlobalCurveSpace).Nonempty :=
      ⟨etaGlobal, trivial⟩
    let w : f12Base.{u}.toSAlgebra.obj k :=
      (globalCurveGenericSpec.{u} ⊤ hTop).toHom.toHom.app k s
    let sFin := (globalCurveObjIsoFinCurve.{u} ⊤ hTop).hom.toHom.toHom.app k s
    let sInf := (eqToHom (globalCurveSheaf_obj_of_nonempty hTop) ≫
        pullbackSnd (finCurveToF12.{u} (finPreimage ⊤) (finPreimage_nonempty_of_nonempty hTop))
          (cInftyToF12.{u} (infPreimage ⊤) (true_mem_infPreimage_of_nonempty hTop))).toHom.toHom.app
        k s
    s = (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).structureHom.toHom.app k w ∧
      (∀ (p : ℕ) (hp : p.Prime),
        let s_p := (globalCurveEvalPrime.{u} ⊤ p hp trivial).toHom.toHom.app k s
        s_p = (finPrimeStalkAlg.{u} p).structureHom.toHom.app k w ∧
          (finPrimeStalkAug.{u} p).toHom.toHom.app k s_p = w) ∧
      (sFin =
          (finCurveSheaf.{u}.obj.obj (Opposite.op (finPreimage ⊤))).structureHom.toHom.app k w ∧
        (finCurveToF12.{u} (finPreimage ⊤) (finPreimage_nonempty_of_nonempty hTop)).toHom.toHom.app
            k sFin = w) ∧
      (sInf =
          (cInftySheaf.{u}.obj.obj (Opposite.op (infPreimage ⊤))).structureHom.toHom.app k w ∧
        (cInftyToF12.{u} (infPreimage ⊤) (true_mem_infPreimage_of_nonempty hTop)).toHom.toHom.app
            k sInf = w) := by
  let hTop : ((⊤ : Opens (TopCat.of GlobalCurveSpace)) : Set GlobalCurveSpace).Nonempty :=
    ⟨etaGlobal, trivial⟩
  let A := fixedSubalgebra (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)) globalTopFrobSet.{u}
  let sFixed : A.toSAlgebra.obj k := ⟨s, by rintro _ ⟨n, rfl⟩; exact hs n⟩
  let w₀ := globalCurveTopFrobFixedIsoF12.{u}.hom.toHom.toHom.app k sFixed
  have hv := congrArg Subtype.val (congrArg (fun ψ : A ⟶ A ↦ ψ.toHom.toHom.app k sFixed)
    globalCurveTopFrobFixedIsoF12.{u}.hom_inv_id).symm
  rw [globalCurveTopFrobFixedIsoF12_inv] at hv
  have hs_eq_w0 : s = (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).structureHom.toHom.app k
      w₀ := hv.trans (congrArg Subtype.val (congrArg (fun ψ : spmSAlgebraU.{u} ⟶ A.toSAlgebra ↦
    ψ.toHom.app k w₀) (spmBaseOverInitialHom A).map_structure))
  have hs_main : s = (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).structureHom.toHom.app k
      ((globalCurveGenericSpec.{u} ⊤ hTop).toHom.toHom.app k s) := by
    rw [← show w₀ = (globalCurveGenericSpec.{u} ⊤ hTop).toHom.toHom.app k s from by
      conv_rhs => rw [hs_eq_w0]
      exact (congrArg (fun ψ : spmSAlgebraU.{u} ⟶ f12Base.{u}.toSAlgebra ↦ ψ.toHom.app k w₀)
        (globalCurveGenericSpec.{u} ⊤ hTop).map_structure).symm]
    exact hs_eq_w0
  refine ⟨hs_main, fun p hp ↦ ?_, ⟨?_, rfl⟩, ⟨?_, ?_⟩⟩
  · have hsp : (globalCurveEvalPrime.{u} ⊤ p hp trivial).toHom.toHom.app k s =
        (finPrimeStalkAlg.{u} p).structureHom.toHom.app k
          ((globalCurveGenericSpec.{u} ⊤ hTop).toHom.toHom.app k s) := by
      conv_lhs => rw [hs_main]
      exact congrArg (fun ψ : spmSAlgebraU.{u} ⟶ _ ↦ ψ.toHom.app k _)
        (globalCurveEvalPrime.{u} ⊤ p hp trivial).map_structure
    exact ⟨hsp, by rw [hsp]; exact finPrimeStalkAug_structureHom_app p k _⟩
  · conv_lhs => rw [hs_main]
    exact congrArg (fun ψ : spmSAlgebraU.{u} ⟶ _ ↦ ψ.toHom.app k _)
      (globalCurveObjIsoFinCurve.{u} ⊤ hTop).hom.map_structure
  · conv_lhs => rw [hs_main]
    exact congrArg (fun ψ : spmSAlgebraU.{u} ⟶ _ ↦ ψ.toHom.app k _)
      (eqToHom (globalCurveSheaf_obj_of_nonempty hTop) ≫ pullbackSnd _ _).map_structure
  · exact congrArg (fun ψ : globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤) ⟶ f12Base.{u} ↦
        ψ.toHom.toHom.app k s)
      ((Category.assoc _ _ _).trans (globalCurveGenericSpec_eq_cInfty.{u} ⊤ hTop).symm)

/-- Proposition `prop:global_sections_frobenius` (categorical global sections):
$\Gamma(\bar{\mathscr{C}}, \mathcal{O}_{\bar{\mathscr{C}}}) =
\mathrm{Hom}_{\widehat{\mathbb{N}^\times_{\mathrm{odd}}}}(\mathbf{1},
\mathcal{O}_{\bar{\mathscr{C}}}(\top)(k_+)) \simeq \mathbf{F}_{1^2}(k_+)$. -/
def globalCurveOddArithGlobalSectionsEquiv (k : ℕ) :
    (oddArithTerminal.{u} ⟶ globalCurveSectionsOddArithObj.{u} ⊤ k) ≃
      f12Base.{u}.toSAlgebra.obj k :=
  (oddArithGlobalSectionsEquivFixed (globalCurveSectionsOddArithObj.{u} ⊤ k)).trans
    { toFun := fun s ↦ globalCurveTopFrobFixedIsoF12.{u}.hom.toHom.toHom.app k
        ⟨s.1, by rintro _ ⟨n, rfl⟩; exact s.2 n⟩
      invFun := fun y ↦ ⟨(globalCurveTopFrobFixedIsoF12.{u}.inv.toHom.toHom.app k y).1,
        fun n ↦ (globalCurveTopFrobFixedIsoF12.{u}.inv.toHom.toHom.app k y).2 _ ⟨n, rfl⟩⟩
      left_inv := fun s ↦ Subtype.ext <| by
        let x : (fixedSubalgebra (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤))
            globalTopFrobSet.{u}).toSAlgebra.obj k :=
          ⟨s.1, by rintro _ ⟨n, rfl⟩; exact s.2 n⟩
        have h := congrArg Subtype.val (congrArg (fun ψ :
            fixedSubalgebra (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤))
              globalTopFrobSet.{u} ⟶ _ ↦ ψ.toHom.toHom.app k x)
          globalCurveTopFrobFixedIsoF12.{u}.hom_inv_id)
        exact h
      right_inv := fun y ↦ congrArg (fun ψ : f12Base.{u} ⟶ f12Base.{u} ↦ ψ.toHom.toHom.app k y)
        globalCurveTopFrobFixedIsoF12.{u}.inv_hom_id }

@[simp, grind =] theorem globalCurveOddArithGlobalSectionsEquiv_symm_apply_val (k : ℕ)
    (w : f12Base.{u}.toSAlgebra.obj k) :
    ((globalCurveOddArithGlobalSectionsEquiv.{u} k).symm w).toFun PUnit.unit =
      (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).structureHom.toHom.app k w := by
  let A := fixedSubalgebra (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)) globalTopFrobSet.{u}
  change (globalCurveTopFrobFixedIsoF12.{u}.inv.toHom.toHom.app k w).1 = _
  rw [globalCurveTopFrobFixedIsoF12_inv]
  exact congrArg Subtype.val (congrArg (fun ψ : spmSAlgebraU.{u} ⟶ A.toSAlgebra ↦
    ψ.toHom.app k w) (spmBaseOverInitialHom A).map_structure)

private lemma globalTop_equiv_eq_iff (k : ℕ)
    (φ : oddArithTerminal.{u} ⟶ globalCurveSectionsOddArithObj.{u} ⊤ k)
    (w : f12Base.{u}.toSAlgebra.obj k) :
    globalCurveOddArithGlobalSectionsEquiv.{u} k φ = w ↔
      φ.toFun PUnit.unit =
        (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).structureHom.toHom.app k w :=
  (Equiv.eq_symm_apply _).symm.trans
    ⟨fun h ↦ by rw [h, globalCurveOddArithGlobalSectionsEquiv_symm_apply_val],
     fun h ↦ OddArithToposHom.ext fun ⟨⟩ ↦ h.trans
       (globalCurveOddArithGlobalSectionsEquiv_symm_apply_val k w).symm⟩

/-- Compatibility of `globalCurveOddArithGlobalSectionsEquiv` with $\Gamma^{\mathrm{op}}$-maps. -/
theorem globalCurveOddArithGlobalSectionsEquiv_map {k ℓ : ℕ}
    (g : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ)
    (φ : oddArithTerminal.{u} ⟶ globalCurveSectionsOddArithObj.{u} ⊤ k) :
    globalCurveOddArithGlobalSectionsEquiv.{u} ℓ
        (φ ≫ globalCurveSectionsOddArithLevelMap.{u} ⊤ g) =
      f12Base.{u}.toSAlgebra.map g (globalCurveOddArithGlobalSectionsEquiv.{u} k φ) := by
  rw [globalTop_equiv_eq_iff]
  change (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).toSAlgebra.map g (φ.toFun PUnit.unit) = _
  rw [(globalTop_equiv_eq_iff k φ _).1 rfl]
  exact (SModule.naturality (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).structureHom.toHom
    g _).symm

/-- Compatibility of `globalCurveOddArithGlobalSectionsEquiv` with $\mathbb{S}$-algebra
multiplication. -/
theorem globalCurveOddArithGlobalSectionsEquiv_mul {k ℓ : ℕ}
    (φ₁ : oddArithTerminal.{u} ⟶ globalCurveSectionsOddArithObj.{u} ⊤ k)
    (φ₂ : oddArithTerminal.{u} ⟶ globalCurveSectionsOddArithObj.{u} ⊤ ℓ) :
    globalCurveOddArithGlobalSectionsEquiv.{u} (k * ℓ)
        ⟨fun _ ↦ (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).toSAlgebra.mul
            (φ₁.toFun PUnit.unit) (φ₂.toFun PUnit.unit),
          fun n _ ↦ (congrArg₂ (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).toSAlgebra.mul
              (φ₁.map_smul' n PUnit.unit) (φ₂.map_smul' n PUnit.unit)).trans
            ((globalCurveFrobenius.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) ⊤).toHom.map_mul
              _ _).symm⟩ =
      f12Base.{u}.toSAlgebra.mul (globalCurveOddArithGlobalSectionsEquiv.{u} k φ₁)
        (globalCurveOddArithGlobalSectionsEquiv.{u} ℓ φ₂) := by
  rw [globalTop_equiv_eq_iff]
  change (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).toSAlgebra.mul
    (φ₁.toFun PUnit.unit) (φ₂.toFun PUnit.unit) = _
  rw [(globalTop_equiv_eq_iff k φ₁ _).1 rfl, (globalTop_equiv_eq_iff ℓ φ₂ _).1 rfl]
  exact ((globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).structureHom.map_mul _ _).symm

private lemma isFiltered_op_openNhds_global (z : TopCat.of GlobalCurveSpace) :
    IsFiltered (OpenNhds z)ᵒᵖ where
  cocone_objs U V :=
    ⟨Opposite.op (U.unop ⊓ V.unop), (OpenNhds.infLELeft U.unop V.unop).op,
      (OpenNhds.infLERight U.unop V.unop).op, trivial⟩
  cocone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
  nonempty := ⟨Opposite.op ⊤⟩

private lemma exists_globalCurveTop_evalPrime_eq (p : ℕ) (hp : p.Prime) {k : ℕ}
    (a : (finPrimeStalkAlg.{u} p).toSAlgebra.obj k) :
    ∃ s : (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).toSAlgebra.obj k,
      (globalCurveEvalPrime.{u} ⊤ p hp trivial).toHom.toHom.app k s = a := by
  let z₀ : TopCat.of GlobalCurveSpace := toFin (primePoint p hp)
  have : IsFiltered (OpenNhds z₀)ᵒᵖ := isFiltered_op_openNhds_global z₀
  let eSmall : (OpenNhds z₀)ᵒᵖ ≌ AsSmall.{u} (OpenNhds z₀)ᵒᵖ := AsSmall.equiv
  have : IsFiltered (AsSmall.{u} (OpenNhds z₀)ᵒᵖ) := IsFiltered.of_equivalence eSmall
  let D := (OpenNhds.inclusion (X := TopCat.of GlobalCurveSpace) z₀).op ⋙ globalCurveSheaf.{u}.obj
  let D' := eSmall.symm.functor ⋙ D
  let hc₁ := CommSAlgebraOver.isColimitFilteredColimitCocone D'
  let hc₂ := (isColimit_globalCurvePrimeStalkCocone.{u} p hp).whiskerEquivalence eSmall.symm
  let iso : CommSAlgebraOver.filteredColimit D' ≅ finPrimeStalkAlg.{u} p :=
    hc₁.coconePointUniqueUpToIso hc₂
  obtain ⟨⟨j, sU⟩, hj⟩ := Quotient.exists_rep (iso.inv.toHom.toHom.app k a)
  let U : OpenNhds (X := TopCat.of GlobalCurveSpace) z₀ := (eSmall.symm.functor.obj j).unop
  have hsU : (globalCurveEvalPrime.{u} U.1 p hp U.2).toHom.toHom.app k sU = a := by
    have hι : (CommSAlgebraOver.filteredColimitCocone D').ι.app j ≫ iso.hom =
        ((globalCurvePrimeStalkCocone.{u} p hp).whisker eSmall.symm.functor).ι.app j :=
      hc₁.comp_coconePointUniqueUpToIso_hom hc₂ j
    have h1 : iso.hom.toHom.toHom.app k
        (_root_.Quotient.mk (CommSAlgebraOver.filteredColimitSetoid D' k) ⟨j, sU⟩) =
        (globalCurveEvalPrime.{u} U.1 p hp U.2).toHom.toHom.app k sU :=
      congrArg (fun ψ : D'.obj j ⟶ finPrimeStalkAlg.{u} p ↦ ψ.toHom.toHom.app k sU) hι
    have h2 : iso.hom.toHom.toHom.app k (iso.inv.toHom.toHom.app k a) = a :=
      congrArg (fun ψ : finPrimeStalkAlg.{u} p ⟶ finPrimeStalkAlg.{u} p ↦ ψ.toHom.toHom.app k a)
        iso.inv_hom_id
    exact h1.symm.trans ((congrArg (iso.hom.toHom.toHom.app k) hj).trans h2)
  have hU : (U.1 : Set GlobalCurveSpace).Nonempty := ⟨z₀, U.2⟩
  have hTop : ((⊤ : Opens (TopCat.of GlobalCurveSpace)) : Set GlobalCurveSpace).Nonempty :=
    ⟨etaGlobal, trivial⟩
  have hfinU := finPreimage_nonempty_of_nonempty hU
  have hfinTop := finPreimage_nonempty_of_nonempty hTop
  let eU : globalCurveSheaf.{u}.obj.obj (Opposite.op U.1) ≅ finCurveOpenAlg.{u} (finPreimage U.1) :=
    (globalCurveObjIsoFinCurve.{u} U.1 hU).trans (eqToIso (finCurveSheaf_obj_of_nonempty hfinU))
  let eTop : globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤) ≅
      finCurveOpenAlg.{u} (finPreimage ⊤) :=
    (globalCurveObjIsoFinCurve.{u} ⊤ hTop).trans (eqToIso (finCurveSheaf_obj_of_nonempty hfinTop))
  let sU' : FinCurveSection.{u} (finPreimage U.1) k := eU.hom.toHom.toHom.app k sU
  let sTop' : FinCurveSection.{u} (finPreimage ⊤) k := by
    classical
    exact
      { generic := sU'.generic
        atPrime := fun q hq _ ↦
          if hqU : primePoint q hq ∈ (finPreimage U.1 : Set (PrimeSpectrum ℤ)) then
            sU'.atPrime q hq hqU
          else (finPrimeStalkAlg.{u} q).structureHom.toHom.app k sU'.generic
        compat := fun q hq _ ↦ by
          by_cases hqU : primePoint q hq ∈ (finPreimage U.1 : Set (PrimeSpectrum ℤ))
          · rw [dite_eq_left hqU]; exact sU'.compat q hq hqU
          · rw [dite_eq_right hqU]; exact finPrimeStalkAug_structureHom_app q k sU'.generic
        finite_support := sU'.finite_support.subset fun q ⟨hq, _, hne⟩ ↦ by
          by_cases hqU : primePoint q hq ∈ (finPreimage U.1 : Set (PrimeSpectrum ℤ))
          · rw [dite_eq_left hqU] at hne; exact ⟨hq, hqU, hne⟩
          · rw [dite_eq_right hqU] at hne; exact False.elim (hne rfl) }
  let sTop : (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).toSAlgebra.obj k :=
    eTop.inv.toHom.toHom.app k sTop'
  refine ⟨sTop, ?_⟩
  have hcomm : globalCurveSheaf.{u}.obj.map (homOfLE (le_top : U.1 ≤ ⊤)).op ≫ eU.hom =
      eTop.hom ≫ finCurveOpenRes.{u}
        (SetLike.coe_subset_coe.2 (finPreimage_mono (le_top : U.1 ≤ ⊤))) := by
    dsimp only [eU, eTop]
    rw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom, ← Category.assoc,
      globalCurveSheaf_map_comp_isoFinCurve (homOfLE (le_top : U.1 ≤ ⊤)) hU, Category.assoc,
      finCurveSheaf_map_of_nonempty (homOfLE (finPreimage_mono (le_top : U.1 ≤ ⊤))) hfinU]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hres : (finCurveOpenRes.{u}
      (SetLike.coe_subset_coe.2 (finPreimage_mono (le_top : U.1 ≤ ⊤)))).toHom.toHom.app k sTop' =
      sU' :=
    FinCurveSection.ext (finCurveOpenRes_generic _ sTop') fun q hq hqU ↦
      (finCurveOpenRes_atPrime _ sTop' q hq hqU).trans (by classical exact dite_eq_left hqU)
  have hmap_eU : eU.hom.toHom.toHom.app k
      ((globalCurveSheaf.{u}.obj.map (homOfLE (le_top : U.1 ≤ ⊤)).op).toHom.toHom.app k sTop) =
      eU.hom.toHom.toHom.app k sU := by
    change (globalCurveSheaf.{u}.obj.map (homOfLE (le_top : U.1 ≤ ⊤)).op ≫ eU.hom).toHom.toHom.app
      k sTop = sU'
    rw [hcomm]
    change (finCurveOpenRes.{u} _).toHom.toHom.app k (eTop.hom.toHom.toHom.app k sTop) = sU'
    have hcancel : eTop.hom.toHom.toHom.app k sTop = sTop' :=
      congrArg (fun ψ : finCurveOpenAlg.{u} (finPreimage ⊤) ⟶ _ ↦ ψ.toHom.toHom.app k sTop')
        eTop.inv_hom_id
    rw [hcancel, hres]
  have hmap : (globalCurveSheaf.{u}.obj.map (homOfLE (le_top : U.1 ≤ ⊤)).op).toHom.toHom.app k
      sTop = sU := by
    have h1 := congrArg (eU.inv.toHom.toHom.app k) hmap_eU
    have hcancel (x : (globalCurveSheaf.{u}.obj.obj (Opposite.op U.1)).toSAlgebra.obj k) :
        eU.inv.toHom.toHom.app k (eU.hom.toHom.toHom.app k x) = x :=
      congrArg (fun ψ : globalCurveSheaf.{u}.obj.obj (Opposite.op U.1) ⟶ _ ↦
        ψ.toHom.toHom.app k x) eU.hom_inv_id
    exact (hcancel _).symm.trans (h1.trans (hcancel sU))
  have hnat := congrArg (fun ψ : globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤) ⟶ _ ↦
      ψ.toHom.toHom.app k sTop)
    (globalCurveSheaf_map_comp_evalPrime (homOfLE (le_top : U.1 ≤ ⊤)) p hp U.2)
  exact hnat.symm.trans ((congrArg ((globalCurveEvalPrime.{u} U.1 p hp U.2).toHom.toHom.app k)
    hmap).trans hsU)

/-- Non-constancy contrast between raw global sections $\mathcal{O}_{\bar{\mathscr{C}}}(\top)$
and Frobenius-equivariant global sections
$\Gamma(\bar{\mathscr{C}}, \mathcal{O}_{\bar{\mathscr{C}}}) \cong \mathbf{F}_{1^2}$: a
finitely-supported global section with germ $T^1$ at $(2)$ is moved by $F_3$ and is not in
$\mathbf{F}_{1^2}$. -/
theorem exists_globalCurveTop_not_frobFixed :
    ∃ s : (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).toSAlgebra.Obj1,
      (globalCurveFrobenius.{u} 3 (by decide) ⊤).toHom.toHom.app 1 s.val ≠ s.val ∧
      ¬ ∃ w : spmSAlgebraU.{u}.obj 1,
        (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).structureHom.toHom.app 1 w = s.val := by
  let q1 : zInvPNonneg 2 :=
    ⟨(1 : ℚ), (mem_zInvPNonneg_iff 2 1).2 ⟨1, 0, by norm_num, by norm_num⟩⟩
  let a : (finPrimeStalkAlg.{u} 2).toSAlgebra.obj 1 :=
    SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : SignType) (ULift.up (WithZero.exp q1)))
      (0 : Fin 1).succ
  obtain ⟨sVal, hs_eval2⟩ := exists_globalCurveTop_evalPrime_eq.{u} 2 Nat.prime_two a
  let s : (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).toSAlgebra.Obj1 := ⟨sVal⟩
  have hne : (globalCurveFrobenius.{u} 3 (by decide) ⊤).toHom.toHom.app 1 s.val ≠ s.val := by
    intro hfix
    have hfrob :
        (spmSphericalFrobenius (FinPrimeMonoid.{u} 2) 3 (by decide)).toHom.toHom.app 1 a = a := by
      conv_lhs => rw [← hs_eval2]
      change (globalCurveEvalPrime.{u} ⊤ 2 Nat.prime_two trivial ≫
          spmSphericalFrobenius (FinPrimeMonoid.{u} 2) 3 (by decide)).toHom.toHom.app 1 s.val = a
      rw [← globalCurveFrobenius_comp_evalPrime 3 (by decide) ⊤ 2 Nat.prime_two trivial]
      exact (congrArg ((globalCurveEvalPrime.{u} ⊤ 2 Nat.prime_two trivial).toHom.toHom.app 1)
        hfix).trans hs_eval2
    dsimp only [a] at hfrob; rw [spmSphericalFrobenius_app_mk, ulift_exp_pow] at hfrob
    obtain ⟨_, hm_eq, _⟩ := global_sphericalSmash_mk_inj (by decide : (1 : SignType) ≠ 0)
      (fun hz ↦ WithZero.coe_ne_zero (congrArg ULift.down hz)) (Fin.succ_ne_zero 0) hfrob.symm
    have hrat : (1 : ℚ) = 3 * 1 :=
      congrArg Subtype.val (WithZero.exp_injective (congrArg ULift.down hm_eq))
    norm_num at hrat
  refine ⟨s, hne, fun ⟨w, hw⟩ ↦ hne ?_⟩; rw [← hw]
  exact congrArg (fun ψ : spmSAlgebraU.{u} ⟶ _ ↦ ψ.toHom.app 1 w)
    (globalCurveFrobenius.{u} 3 (by decide) ⊤).map_structure

end Papers.arxiv_2609_00299

end
