module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alain Connes and Caterina Consani, "The Absolute Twistor Line and the Geometry of
\overline{\mathrm{Spec}\,\mathbf{Z}}", arXiv:2609.00299 (2026-08-31),
https://arxiv.org/abs/2609.00299. Original paper copyright (c) 2026 Alain Connes and Caterina
Consani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2609_00299.SphericalHopf
public import Mathlib.Algebra.GroupWithZero.ULift
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases

/-!
# Bombelli Imaginary Generator $J$ ($J^2 = \epsilon$) over Spherical $\mathbf{F}_{1^2}$-Algebras

This module formalizes the adjunction of the Bombelli formal imaginary generator $J$ ($J^2 =
\epsilon$) to any spherical $\mathbf{F}_{1^2}$-algebra $\mathbf{F}_{1^2}[M]$ from Section 3 of
Alain Connes and Caterina Consani, *The
Absolute Twistor Line and the Geometry of $\overline{\mathrm{Spec}\,\mathbf{Z}}$*.

## Main declarations

- `Papers.arxiv_2609_00299.BombelliMu4`, `Papers.arxiv_2609_00299.mu4J`,
  `Papers.arxiv_2609_00299.mu4Eps`, `Papers.arxiv_2609_00299.signToBombelliMu4`: the
  pointed cyclic group $\mu_4 \cup \{0\} = \{0, 1, J, \epsilon, \epsilon J\}$ with $J^2 =
  \epsilon$ and $\epsilon^2 = 1$.
- `Papers.arxiv_2609_00299.bombelliAlg`, `Papers.arxiv_2609_00299.bombelliGenJ`,
  `Papers.arxiv_2609_00299.bombelliGenM`, `Papers.arxiv_2609_00299.f12AlgEps`: the Bombelli
  $\mathbf{F}_{1^2}$-algebra $\mathbf{F}_{1^2}[M, J]/(J^2 = \epsilon)$, its generators, and the
  distinguished sign $\epsilon \in A(1_+)$.
- `Papers.arxiv_2609_00299.bombelliHomEquiv`, `Papers.arxiv_2609_00299.bombelliMap`,
  `Papers.arxiv_2609_00299.bombelliEmHomEquiv`: universal property, functoriality (with optional
  sign twist $J \mapsto \epsilon J$), and $HR$-evaluation equivalence.

## Source correspondence

Citing `CC.tex` (`arXiv:2609.00299`, Section 3):
- Section 3 (Eq. (8) and Eq. (9), `CC.tex:576-600`): `Papers.arxiv_2609_00299.BombelliMu4`,
  `Papers.arxiv_2609_00299.bombelliAlg`, `Papers.arxiv_2609_00299.bombelliGenJ`,
  `Papers.arxiv_2609_00299.bombelliGenM`, `Papers.arxiv_2609_00299.bombelliHomEquiv`,
  `Papers.arxiv_2609_00299.bombelliMap`, `Papers.arxiv_2609_00299.bombelliEmHomEquiv`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_00299

open CategoryTheory SegalGammaSet

universe u

/-! ### 1. Pointed cyclic group $\mu_4^0 = \{0, 1, J, \epsilon, \epsilon J\}$ -/

/-- The pointed cyclic group of order $4$, $\mu_4 \cup \{0\} = \{0, 1, J, \epsilon, \epsilon J\}$,
lifted to universe `u`, where `1 : ZMod 4` corresponds to $J$ and `2 : ZMod 4` corresponds to
$\epsilon = J^2$. -/
abbrev BombelliMu4 : Type u := ULift.{u} (WithZero (Multiplicative (ZMod 4)))

/-- The Bombelli imaginary element $J \in \mu_4 \cup \{0\}$ (order $4$, $J^2 = \epsilon$). -/
@[expose] def mu4J : BombelliMu4.{u} := ULift.up (WithZero.exp (1 : ZMod 4))

/-- The sign element $\epsilon = J^2 \in \mu_4 \cup \{0\}$ (order $2$, $\epsilon^2 = 1$). -/
@[expose] def mu4Eps : BombelliMu4.{u} := ULift.up (WithZero.exp (2 : ZMod 4))

@[simp, grind =] theorem mu4J_sq : mu4J.{u} ^ 2 = mu4Eps.{u} := by
  apply ULift.ext
  change (WithZero.exp (1 : ZMod 4)) ^ 2 = WithZero.exp (2 : ZMod 4)
  rw [← WithZero.exp_nsmul]
  rfl

@[simp, grind =] theorem mu4J_mul_self : mu4J.{u} * mu4J.{u} = mu4Eps.{u} := by
  rw [← sq]
  exact mu4J_sq

@[simp, grind =] theorem mu4Eps_sq : mu4Eps.{u} ^ 2 = 1 := by
  apply ULift.ext
  change (WithZero.exp (2 : ZMod 4)) ^ 2 = (1 : WithZero (Multiplicative (ZMod 4)))
  rw [← WithZero.exp_nsmul, ← WithZero.exp_zero]
  congr 1

@[simp] theorem mu4J_ne_zero : mu4J.{u} ≠ 0 := by
  intro h
  exact WithZero.exp_ne_zero (congrArg ULift.down h)

@[simp] theorem mu4Eps_ne_zero : mu4Eps.{u} ≠ 0 := by
  intro h
  exact WithZero.exp_ne_zero (congrArg ULift.down h)

/-- Canonical inclusion of `SignType` into `BombelliMu4` sending $0 \mapsto 0$, $1 \mapsto 1$, and
$-1 \mapsto \epsilon = J^2$. -/
@[expose] def signToBombelliMu4 : SignType →*₀ BombelliMu4.{u} where
  toFun
    | SignType.zero => 0
    | SignType.pos => 1
    | SignType.neg => mu4Eps.{u}
  map_zero' := rfl
  map_one' := rfl
  map_mul' a b := by
    cases a <;> cases b <;> rfl

@[simp, grind =] theorem signToBombelliMu4_neg_one :
    signToBombelliMu4.{u} (-1 : SignType) = mu4Eps.{u} := rfl

/-! ### 2. Bombelli algebra `bombelliAlg M` and its generators -/

/-- Given a commutative monoid with zero `M`, the Bombelli-enriched $\mathbf{F}_{1^2}$-algebra
$\mathbf{F}_{1^2}[M, J]/(J^2 = \epsilon)$ realized concretely as the spherical $\mathbb{S}$-algebra
of $\mu_4^0 \wedge M$ over $\mathbf{F}_{1^2}$ via $\epsilon \mapsto J^2 \wedge 1_M$. -/
@[expose] def bombelliAlg (M : Type u) [CommMonoidWithZero M] :
    CommSAlgebraOver spmSAlgebraU.{u} where
  toSAlgebra := sphericalSAlgebra (MonoidWithZeroSmash BombelliMu4.{u} M)
  isComm := isCommSAlgebra_sphericalSAlgebra (MonoidWithZeroSmash BombelliMu4.{u} M)
  structureHom :=
    spmSphericalStructureHom M ≫
      sphericalMap
        (MonoidWithZeroSmash.liftHom
          ((MonoidWithZeroSmash.smashInl BombelliMu4.{u} M).comp signToBombelliMu4.{u})
          (MonoidWithZeroSmash.smashInr BombelliMu4.{u} M))

/-- The level-$1$ Bombelli generator $J$ in `(bombelliAlg M).toSAlgebra.Obj1`. -/
def bombelliGenJ (M : Type u) [CommMonoidWithZero M] :
    (bombelliAlg M).toSAlgebra.Obj1 :=
  ⟨SphericalElem.mk (MonoidWithZeroSmash.smashMk mu4J.{u} (1 : M)) (0 : Fin 1).succ⟩

/-- Value of `bombelliGenJ M` at level $1$. -/
theorem bombelliGenJ_val (M : Type u) [CommMonoidWithZero M] :
    (bombelliGenJ M).val =
      SphericalElem.mk (MonoidWithZeroSmash.smashMk mu4J.{u} (1 : M)) (0 : Fin 1).succ := by
  rfl

/-- The level-$1$ monomial generator $m \in M$ in `(bombelliAlg M).toSAlgebra.Obj1`. -/
def bombelliGenM {M : Type u} [CommMonoidWithZero M] (m : M) :
    (bombelliAlg M).toSAlgebra.Obj1 :=
  ⟨SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : BombelliMu4.{u}) m) (0 : Fin 1).succ⟩

/-- Value of `bombelliGenM m` at level $1$. -/
theorem bombelliGenM_val {M : Type u} [CommMonoidWithZero M] (m : M) :
    (bombelliGenM m).val =
      SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : BombelliMu4.{u}) m) (0 : Fin 1).succ := by
  rfl

/-- The distinguished sign element $\sigma_A(\epsilon) \in A(1_+)$ of any
$\mathbf{F}_{1^2}$-algebra `A`. -/
def f12AlgEps (A : CommSAlgebraOver spmSAlgebraU.{u}) : A.toSAlgebra.Obj1 :=
  A.structureHom.toObj1Hom ⟨f12Eps.{u}⟩

@[simp, grind =] theorem f12AlgEps_val (A : CommSAlgebraOver spmSAlgebraU.{u}) :
    (f12AlgEps A).val = A.structureHom.toHom.app 1 f12Eps.{u} := by
  rfl

@[simp, grind =] theorem f12AlgEps_sq (A : CommSAlgebraOver spmSAlgebraU.{u}) :
    f12AlgEps A ^ 2 = 1 := by
  rw [f12AlgEps, ← map_pow, f12Eps_sq, map_one]

@[simp, grind =] theorem f12AlgEps_map {A B : CommSAlgebraOver spmSAlgebraU.{u}} (φ : A ⟶ B) :
    φ.toHom.toObj1Hom (f12AlgEps A) = f12AlgEps B := by
  apply SAlgebra.Obj1.ext
  exact congrArg (fun ψ : spmSAlgebraU.{u} ⟶ B.toSAlgebra ↦ ψ.toHom.app 1 f12Eps.{u})
    φ.map_structure

@[simp, grind =] theorem f12AlgEps_emOverF12 (R : Type u) [CommRing R] :
    emObj1Equiv R (f12AlgEps (emOverF12 R)) = (-1 : R) :=
  f12ToEmHom_obj1_eps R

/-- Structure morphism formula for `bombelliAlg M` on `SpmElem.mkSign`. -/
@[simp, grind =] theorem bombelliAlg_structureHom_mkSign (M : Type u) [CommMonoidWithZero M]
    {k : ℕ} (c : SignType) (i : Fin (k + 1)) :
    (bombelliAlg M).structureHom.toHom.app k (ULift.up (SpmElem.mkSign c i)) =
      SphericalElem.mk (MonoidWithZeroSmash.smashMk (signToBombelliMu4.{u} c) (1 : M)) i := by
  change (sphericalMap _).toHom.app k
      ((spmSphericalStructureHom M).toHom.app k (ULift.up (SpmElem.mkSign c i))) = _
  rw [spmSphericalStructureHom_mkSign, sphericalMap_toHom_app_mk,
    MonoidWithZeroSmash.liftHom_smashMk, map_one, mul_one]
  rfl

/-- The Bombelli relation $J^2 = \epsilon$ holds in `bombelliAlg M`. -/
@[simp, grind =] theorem bombelliGenJ_sq (M : Type u) [CommMonoidWithZero M] :
    bombelliGenJ M ^ 2 = f12AlgEps (bombelliAlg M) := by
  apply SAlgebra.Obj1.ext
  have hR := bombelliAlg_structureHom_mkSign M (-1) (0 : Fin 1).succ
  rw [signToBombelliMu4_neg_one] at hR
  have hmul := SphericalElem.mul_mk
    (MonoidWithZeroSmash.smashMk mu4J.{u} (1 : M))
    (MonoidWithZeroSmash.smashMk mu4J.{u} (1 : M))
    (0 : Fin 1).succ (0 : Fin 1).succ
  have hm := MonoidWithZeroSmash.smashMk_mul_smashMk mu4J.{u} mu4J.{u} (1 : M) (1 : M)
  rw [mu4J_mul_self, mul_one] at hm
  rw [pow_two, SAlgebra.Obj1.mul_val, bombelliGenJ_val, f12AlgEps_val]
  refine Eq.trans ?_ hR.symm
  change SphericalElem.mul _ _ = _
  rw [hmul, hm]
  rfl

/-! ### 3. Universal property, functoriality, and $HR$-evaluation of `bombelliAlg` -/

private def mu4HomOfSq {A : CommSAlgebraOver spmSAlgebraU.{u}}
    (j : A.toSAlgebra.Obj1) (hj : j ^ 2 = f12AlgEps A) :
    BombelliMu4.{u} →*₀ A.toSAlgebra.Obj1 where
  toFun x :=
    match x.down with
    | 0 => 0
    | (a : Multiplicative (ZMod 4)) => j ^ (Multiplicative.toAdd a).val
  map_zero' := rfl
  map_one' := by change j ^ (0 : ZMod 4).val = 1; simp
  map_mul' x y := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    cases x with
    | zero => simp
    | coe a =>
      cases y with
      | zero => simp
      | coe b =>
        have hj4 : j ^ 4 = 1 := by
          have h4 : (4 : ℕ) = 2 * 2 := rfl
          rw [h4, pow_mul, hj, f12AlgEps_sq]
        have hmod : ∀ n : ℕ, j ^ (n % 4) = j ^ n := fun n ↦ by
          have hdiv := Nat.div_add_mod n 4
          calc j ^ (n % 4) = 1 ^ (n / 4) * j ^ (n % 4) := by simp
            _ = (j ^ 4) ^ (n / 4) * j ^ (n % 4) := by rw [hj4]
            _ = j ^ (4 * (n / 4) + n % 4) := by rw [← pow_mul, ← pow_add]
            _ = j ^ n := by rw [hdiv]
        change j ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
          j ^ (Multiplicative.toAdd a).val * j ^ (Multiplicative.toAdd b).val
        rw [ZMod.val_add, hmod, pow_add]

/-- Universal property of `bombelliAlg M`: morphisms `bombelliAlg M ⟶ A` in
`CommSAlgebraOver spmSAlgebraU` are canonically in bijection with pairs `(f : M →*₀ A(1_+), j)`
such that $j^2 = \sigma_A(\epsilon)$. -/
def bombelliHomEquiv (M : Type u) [CommMonoidWithZero M]
    (A : CommSAlgebraOver spmSAlgebraU.{u}) :
    (bombelliAlg M ⟶ A) ≃
      (M →*₀ A.toSAlgebra.Obj1) × {j : A.toSAlgebra.Obj1 // j ^ 2 = f12AlgEps A} where
  toFun Φ :=
    ( (sphericalHomEquiv (MonoidWithZeroSmash BombelliMu4.{u} M) A.toSAlgebra Φ.toHom).comp
        (MonoidWithZeroSmash.smashInr BombelliMu4.{u} M),
      ⟨Φ.toHom.toObj1Hom (bombelliGenJ M), by
        rw [← map_pow, bombelliGenJ_sq, f12AlgEps_map]⟩ )
  invFun p :=
    let _ : CommMonoidWithZero A.toSAlgebra.Obj1 :=
      SAlgebra.commMonoidWithZeroObj1 A.toSAlgebra A.isComm
    let hM : MonoidWithZeroSmash BombelliMu4.{u} M →*₀ A.toSAlgebra.Obj1 :=
      MonoidWithZeroSmash.liftHom (mu4HomOfSq p.2.1 p.2.2) p.1
    CommSAlgebraOver.homMk ((sphericalHomEquiv _ A.toSAlgebra).symm hM) (by
      apply SAlgebra.hom_ext
      intro k w
      rcases w with ⟨w⟩
      obtain ⟨c, i, rfl⟩ := SpmElem.exists_mkSign w
      change ((sphericalLift hM).toHom.app k
          ((bombelliAlg M).structureHom.toHom.app k (ULift.up (SpmElem.mkSign c i)))) =
        A.structureHom.toHom.app k (ULift.up (SpmElem.mkSign c i))
      rw [bombelliAlg_structureHom_mkSign, sphericalLift_toHom_app_mk]
      have hc : hM (MonoidWithZeroSmash.smashMk (signToBombelliMu4.{u} c) (1 : M)) =
          spmSignHom A c := by
        rw [MonoidWithZeroSmash.liftHom_smashMk, map_one, mul_one]
        cases c with
        | zero => rfl
        | pos => rfl
        | neg =>
          apply SAlgebra.Obj1.ext
          change (p.2.1 ^ (2 : ZMod 4).val).val = (spmSignHom A (-1)).val
          rw [spmSignHom_neg_val]
          have h2val : (2 : ZMod 4).val = 2 := by decide
          rw [h2val, p.2.2]
          rfl
      rw [hc]
      refine Fin.cases ?_ (fun q ↦ ?_) i
      · rw [SpmElem.mkSign_zero_right]
        change A.toSAlgebra.map (SegalGammaOp.elemMap 0) _ = A.structureHom.toHom.app k
          (spmSAlgebraU.{u}.zero k)
        rw [SModule.app_zero]
        have hz : SegalGammaOp.elemMap (0 : Fin (k + 1)) =
            SegalGammaOp.zeroHom (SegalGammaOp.mk 1) (SegalGammaOp.mk k) := by
          ext j; fin_cases j <;> rfl
        rw [hz]
        have hcomp : SegalGammaOp.zeroHom (SegalGammaOp.mk 1) (SegalGammaOp.mk k) =
            SegalGammaOp.zeroHom (SegalGammaOp.mk 1) (SegalGammaOp.mk 0) ≫
            SegalGammaOp.zeroHom (SegalGammaOp.mk 0) (SegalGammaOp.mk k) := by simp
        have hz0 := A.toSAlgebra.eq_zero_of_zero
          (A.toSAlgebra.map (SegalGammaOp.zeroHom (SegalGammaOp.mk 1) (SegalGammaOp.mk 0))
            (spmSignHom A c).val)
        rw [hcomp, A.toSAlgebra.map_comp, hz0, A.toSAlgebra.map_zero]
      · cases c with
        | zero =>
          have h0 : SignType.zero = (0 : SignType) := rfl
          rw [h0, map_zero]
          change A.toSAlgebra.map _ (A.toSAlgebra.zero 1) =
            A.structureHom.toHom.app k (spmSAlgebraU.{u}.zero k)
          rw [A.toSAlgebra.map_zero, SModule.app_zero]
        | pos =>
          have h1 : SignType.pos = (1 : SignType) := rfl
          rw [h1, map_one]
          change A.toSAlgebra.map (SegalGammaOp.elemMap q.succ) A.toSAlgebra.one =
            A.structureHom.toHom.app k (ULift.up (SpmElem.pos q))
          have hpos : (ULift.up (SpmElem.pos q) : spmSAlgebraU.{u}.obj k) =
              spmSAlgebraU.{u}.map (SegalGammaOp.elemMap q.succ) spmSAlgebraU.{u}.one := by
            apply ULift.ext
            change SpmElem.pos q = SpmElem.map (SegalGammaOp.elemMap q.succ) (SpmElem.pos 0)
            rw [SpmElem.map_pos]
            rfl
          have hnat := SModule.naturality A.structureHom.toHom
            (SegalGammaOp.elemMap q.succ) spmSAlgebraU.{u}.one
          rw [A.structureHom.map_one] at hnat
          exact hnat.symm.trans (congrArg (A.structureHom.toHom.app k) hpos.symm)
        | neg =>
          have hn1 : SignType.neg = (-1 : SignType) := rfl
          rw [hn1, spmSignHom_neg_val]
          have hneg : (ULift.up (SpmElem.neg q) : spmSAlgebraU.{u}.obj k) =
              spmSAlgebraU.{u}.map (SegalGammaOp.elemMap q.succ) f12Eps.{u} := by
            apply ULift.ext
            change SpmElem.neg q = SpmElem.map (SegalGammaOp.elemMap q.succ) (SpmElem.neg 0)
            rw [SpmElem.map_neg]
            rfl
          have hnat := SModule.naturality A.structureHom.toHom
            (SegalGammaOp.elemMap q.succ) f12Eps.{u}
          exact hnat.symm.trans (congrArg (A.structureHom.toHom.app k) hneg.symm))
  left_inv Φ := by
    let _ : CommMonoidWithZero A.toSAlgebra.Obj1 :=
      SAlgebra.commMonoidWithZeroObj1 A.toSAlgebra A.isComm
    apply CommSAlgebraOver.hom_ext
    have hto : ((sphericalHomEquiv (MonoidWithZeroSmash BombelliMu4.{u} M) A.toSAlgebra).symm
        (MonoidWithZeroSmash.liftHom
          (mu4HomOfSq (Φ.toHom.toObj1Hom (bombelliGenJ M))
            (by rw [← map_pow, bombelliGenJ_sq, f12AlgEps_map]))
          ((sphericalHomEquiv _ A.toSAlgebra Φ.toHom).comp
            (MonoidWithZeroSmash.smashInr BombelliMu4.{u} M)))) = Φ.toHom := by
      apply (sphericalHomEquiv _ A.toSAlgebra).injective
      rw [Equiv.apply_symm_apply]
      ext z
      obtain ⟨c, m, rfl⟩ := MonoidWithZeroSmash.exists_smashMk z
      rw [MonoidWithZeroSmash.liftHom_smashMk]
      have hdecomp : MonoidWithZeroSmash.smashMk c m =
          MonoidWithZeroSmash.smashInl BombelliMu4.{u} M c *
          MonoidWithZeroSmash.smashInr BombelliMu4.{u} M m :=
        (MonoidWithZeroSmash.smashInl_mul_smashInr c m).symm
      rw [hdecomp, map_mul, MonoidWithZeroHom.comp_apply]
      refine congrArg SAlgebra.Obj1.val (congrArg₂ (fun x y : A.toSAlgebra.Obj1 ↦ x * y) ?_ rfl)
      rcases c with ⟨c⟩
      cases c with
      | zero =>
        change (0 : A.toSAlgebra.Obj1) = _
        rw [MonoidWithZeroSmash.smashInl_apply]
        have hz : MonoidWithZeroSmash.smashMk
            (ULift.up (0 : WithZero (Multiplicative (ZMod 4)))) (1 : M) = 0 :=
          MonoidWithZeroSmash.smashMk_zero_left 1
        exact (map_zero _).symm.trans (congrArg _ hz.symm)
      | coe a =>
        change (Φ.toHom.toObj1Hom (bombelliGenJ M)) ^ (Multiplicative.toAdd a).val =
          sphericalHomEquiv _ A.toSAlgebra Φ.toHom
            (MonoidWithZeroSmash.smashInl BombelliMu4.{u} M (ULift.up (a : WithZero _)))
        have ha : (ULift.up (a : WithZero (Multiplicative (ZMod 4))) : BombelliMu4.{u}) =
            mu4J.{u} ^ (Multiplicative.toAdd a).val := by
          apply ULift.ext
          change (a : WithZero (Multiplicative (ZMod 4))) =
            (WithZero.exp (1 : ZMod 4)) ^ (Multiplicative.toAdd a).val
          rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val,
            WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
        rw [ha, map_pow, map_pow]
        rfl
    intro k x
    exact congrArg (fun ψ : (bombelliAlg M).toSAlgebra ⟶ A.toSAlgebra ↦ ψ.toHom.app k x) hto
  right_inv p := by
    let _ : CommMonoidWithZero A.toSAlgebra.Obj1 :=
      SAlgebra.commMonoidWithZeroObj1 A.toSAlgebra A.isComm
    apply Prod.ext
    · ext m
      have h := DFunLike.congr_fun
        ((sphericalHomEquiv (MonoidWithZeroSmash BombelliMu4.{u} M) A.toSAlgebra).apply_symm_apply
          (MonoidWithZeroSmash.liftHom (mu4HomOfSq p.2.1 p.2.2) p.1))
        (MonoidWithZeroSmash.smashInr BombelliMu4.{u} M m)
      have h2 := DFunLike.congr_fun
        (MonoidWithZeroSmash.liftHom_comp_smashInr (mu4HomOfSq p.2.1 p.2.2) p.1) m
      exact congrArg SAlgebra.Obj1.val (h.trans h2)
    · apply Subtype.ext
      apply SAlgebra.Obj1.ext
      have h := DFunLike.congr_fun
        ((sphericalHomEquiv (MonoidWithZeroSmash BombelliMu4.{u} M) A.toSAlgebra).apply_symm_apply
          (MonoidWithZeroSmash.liftHom (mu4HomOfSq p.2.1 p.2.2) p.1))
        (MonoidWithZeroSmash.smashMk mu4J.{u} (1 : M))
      rw [MonoidWithZeroSmash.liftHom_smashMk, map_one, mul_one] at h
      have hval : ((sphericalHomEquiv (MonoidWithZeroSmash BombelliMu4.{u} M) A.toSAlgebra
          ((sphericalHomEquiv (MonoidWithZeroSmash BombelliMu4.{u} M) A.toSAlgebra).symm
            (MonoidWithZeroSmash.liftHom (mu4HomOfSq p.2.1 p.2.2) p.1)))
          (MonoidWithZeroSmash.smashMk mu4J.{u} (1 : M))).val =
          (p.2.1 ^ (1 : ZMod 4).val).val := by
        rw [h]
        rfl
      have h1 : (1 : ZMod 4).val = 1 := by decide
      rw [h1, pow_one] at hval
      exact hval

@[simp, grind =] theorem bombelliHomEquiv_apply_fst {M : Type u} [CommMonoidWithZero M]
    {A : CommSAlgebraOver spmSAlgebraU.{u}} (Φ : bombelliAlg M ⟶ A) (m : M) :
    ((bombelliHomEquiv M A Φ).1 m).val =
      Φ.toHom.toHom.app 1
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : BombelliMu4.{u}) m)
          (0 : Fin 1).succ) := by
  rfl

@[simp, grind =] theorem bombelliHomEquiv_apply_snd {M : Type u} [CommMonoidWithZero M]
    {A : CommSAlgebraOver spmSAlgebraU.{u}} (Φ : bombelliAlg M ⟶ A) :
    (bombelliHomEquiv M A Φ).2.1 = Φ.toHom.toObj1Hom (bombelliGenJ M) := by
  rfl

@[simp, grind =] theorem bombelliHomEquiv_symm_app_mk {M : Type u} [CommMonoidWithZero M]
    {A : CommSAlgebraOver spmSAlgebraU.{u}}
    (f : M →*₀ A.toSAlgebra.Obj1) (j : A.toSAlgebra.Obj1) (hj : j ^ 2 = f12AlgEps A)
    {k : ℕ} (a : ZMod 4) (m : M) (i : Fin (k + 1)) :
    ((bombelliHomEquiv M A).symm (f, ⟨j, hj⟩)).toHom.toHom.app k
        (SphericalElem.mk
          (MonoidWithZeroSmash.smashMk (ULift.up (WithZero.exp a)) m) i) =
      A.toSAlgebra.map (SegalGammaOp.elemMap i) (j ^ a.val * f m).val := by
  let _ : CommMonoidWithZero A.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 A.toSAlgebra A.isComm
  change (sphericalLift _).toHom.app k _ = _
  rw [sphericalLift_toHom_app_mk, MonoidWithZeroSmash.liftHom_smashMk]
  rfl

/-- Functoriality of `bombelliAlg`: a morphism `φ : M →*₀ N` and a boolean twist (`false` sending
$J \mapsto J$, `true` sending $J \mapsto \epsilon J$) induce a morphism
`bombelliAlg M ⟶ bombelliAlg N`. -/
def bombelliMap {M N : Type u} [CommMonoidWithZero M] [CommMonoidWithZero N]
    (φ : M →*₀ N) (twist : Bool) : bombelliAlg M ⟶ bombelliAlg N :=
  (bombelliHomEquiv M (bombelliAlg N)).symm
    ( { toFun := fun m ↦ bombelliGenM (φ m)
        map_zero' := by
          apply SAlgebra.Obj1.ext
          rw [bombelliGenM_val, SAlgebra.Obj1.zero_val, map_zero,
            MonoidWithZeroSmash.smashMk_zero_right, SphericalElem.mk_zero_left]
          rfl
        map_one' := by
          apply SAlgebra.Obj1.ext
          rw [bombelliGenM_val, SAlgebra.Obj1.one_val, map_one,
            MonoidWithZeroSmash.smashMk_one_one]
          rfl
        map_mul' := fun m₁ m₂ ↦ by
          apply SAlgebra.Obj1.ext
          rw [bombelliGenM_val, SAlgebra.Obj1.mul_val, bombelliGenM_val, bombelliGenM_val, map_mul]
          change _ = SphericalElem.mul
            (SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : BombelliMu4.{u}) (φ m₁))
              (0 : Fin 1).succ)
            (SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : BombelliMu4.{u}) (φ m₂))
              (0 : Fin 1).succ)
          rw [SphericalElem.mul_mk]
          have hm := MonoidWithZeroSmash.smashMk_mul_smashMk (1 : BombelliMu4.{u})
            (1 : BombelliMu4.{u}) (φ m₁) (φ m₂)
          rw [one_mul] at hm
          rw [hm]
          rfl },
      ⟨if twist then f12AlgEps (bombelliAlg N) * bombelliGenJ N else bombelliGenJ N, by
        let _ : CommMonoidWithZero (bombelliAlg N).toSAlgebra.Obj1 :=
          SAlgebra.commMonoidWithZeroObj1 (bombelliAlg N).toSAlgebra (bombelliAlg N).isComm
        cases twist
        · simp [bombelliGenJ_sq]
        · simp only [↓reduceIte, mul_pow, f12AlgEps_sq, bombelliGenJ_sq, one_mul]⟩ )

@[simp, grind =] theorem bombelliHomEquiv_comp_right {M : Type u} [CommMonoidWithZero M]
    {A B : CommSAlgebraOver spmSAlgebraU.{u}} (Φ : bombelliAlg M ⟶ A) (ψ : A ⟶ B) :
    bombelliHomEquiv M B (Φ ≫ ψ) =
      (ψ.toHom.toObj1Hom.comp (bombelliHomEquiv M A Φ).1,
        ⟨ψ.toHom.toObj1Hom (bombelliHomEquiv M A Φ).2.1, by
          rw [← map_pow, (bombelliHomEquiv M A Φ).2.2, f12AlgEps_map]⟩) := by
  apply Prod.ext
  · ext m
    have h := DFunLike.congr_fun
      (sphericalHomEquiv_comp_right
        (M := MonoidWithZeroSmash BombelliMu4.{u} M)
        (A := A.toSAlgebra) (B := B.toSAlgebra)
        (Φ.toHom : sphericalSAlgebra (MonoidWithZeroSmash BombelliMu4.{u} M) ⟶ A.toSAlgebra)
        ψ.toHom)
      (MonoidWithZeroSmash.smashInr BombelliMu4.{u} M m)
    exact congrArg SAlgebra.Obj1.val h
  · apply Subtype.ext
    change (Φ.toHom ≫ ψ.toHom).toObj1Hom (bombelliGenJ M) = _
    rw [SAlgebra.Hom.toObj1Hom_comp]
    rfl

@[grind =] theorem bombelliHomEquiv_comp_bombelliMap_false
    {M N : Type u} [CommMonoidWithZero M] [CommMonoidWithZero N]
    {A : CommSAlgebraOver spmSAlgebraU.{u}} (φ : M →*₀ N) (Ψ : bombelliAlg N ⟶ A) :
    bombelliHomEquiv M A (bombelliMap φ false ≫ Ψ) =
      ((bombelliHomEquiv N A Ψ).1.comp φ, (bombelliHomEquiv N A Ψ).2) := by
  rw [bombelliHomEquiv_comp_right]
  apply Prod.ext
  · ext m
    change (Ψ.toHom.toObj1Hom
      ((bombelliHomEquiv M (bombelliAlg N) (bombelliMap φ false)).1 m)).val = _
    rw [bombelliMap, Equiv.apply_symm_apply]
    rfl
  · apply Subtype.ext
    change Ψ.toHom.toObj1Hom
      ((bombelliHomEquiv M (bombelliAlg N) (bombelliMap φ false)).2.1) = _
    rw [bombelliMap, Equiv.apply_symm_apply]
    rfl

@[grind =] theorem bombelliHomEquiv_comp_bombelliMap_true
    {M N : Type u} [CommMonoidWithZero M] [CommMonoidWithZero N]
    {A : CommSAlgebraOver spmSAlgebraU.{u}} (φ : M →*₀ N) (Ψ : bombelliAlg N ⟶ A) :
    bombelliHomEquiv M A (bombelliMap φ true ≫ Ψ) =
      ((bombelliHomEquiv N A Ψ).1.comp φ,
        ⟨f12AlgEps A * (bombelliHomEquiv N A Ψ).2.1, by
          let _ : CommMonoidWithZero A.toSAlgebra.Obj1 :=
            SAlgebra.commMonoidWithZeroObj1 A.toSAlgebra A.isComm
          rw [mul_pow, f12AlgEps_sq, (bombelliHomEquiv N A Ψ).2.2, one_mul]⟩) := by
  rw [bombelliHomEquiv_comp_right]
  apply Prod.ext
  · ext m
    change (Ψ.toHom.toObj1Hom
      ((bombelliHomEquiv M (bombelliAlg N) (bombelliMap φ true)).1 m)).val = _
    rw [bombelliMap, Equiv.apply_symm_apply]
    rfl
  · apply Subtype.ext
    change Ψ.toHom.toObj1Hom
      ((bombelliHomEquiv M (bombelliAlg N) (bombelliMap φ true)).2.1) = _
    rw [bombelliMap, Equiv.apply_symm_apply]
    simp only [↓reduceIte, map_mul, f12AlgEps_map]
    rfl

@[simp, grind =] theorem bombelliMap_app_mk_false
    {M N : Type u} [CommMonoidWithZero M] [CommMonoidWithZero N] (φ : M →*₀ N)
    {k : ℕ} (a : ZMod 4) (m : M) (i : Fin (k + 1)) :
    (bombelliMap φ false).toHom.toHom.app k
        (SphericalElem.mk
          (MonoidWithZeroSmash.smashMk (ULift.up (WithZero.exp a)) m) i) =
      SphericalElem.mk
        (MonoidWithZeroSmash.smashMk (ULift.up (WithZero.exp a)) (φ m)) i := by
  rw [bombelliMap, bombelliHomEquiv_symm_app_mk]
  have hpow : ∀ n : ℕ, (bombelliGenJ N ^ n).val =
      SphericalElem.mk
        (MonoidWithZeroSmash.smashMk (ULift.up (WithZero.exp (n : ZMod 4))) (1 : N))
        (0 : Fin 1).succ := by
    intro n
    induction n with
    | zero =>
      change SphericalElem.mk (1 : MonoidWithZeroSmash BombelliMu4.{u} N) (0 : Fin 1).succ = _
      rw [← MonoidWithZeroSmash.smashMk_one_one]
      rfl
    | succ n ih =>
      rw [pow_succ, SAlgebra.Obj1.mul_val, ih]
      change SphericalElem.mul _
          (SphericalElem.mk (MonoidWithZeroSmash.smashMk mu4J.{u} (1 : N)) (0 : Fin 1).succ) = _
      rw [SphericalElem.mul_mk]
      change SphericalElem.mk _ (0 : Fin 1).succ = _
      rw [MonoidWithZeroSmash.smashMk_mul_smashMk, mul_one]
      have hexp : (ULift.up (WithZero.exp (n : ZMod 4)) : BombelliMu4.{u}) * mu4J.{u} =
          ULift.up (WithZero.exp ((n + 1 : ℕ) : ZMod 4)) := by
        apply ULift.ext
        change WithZero.exp (n : ZMod 4) * WithZero.exp (1 : ZMod 4) =
          WithZero.exp ((n + 1 : ℕ) : ZMod 4)
        rw [← WithZero.exp_add, Nat.cast_add, Nat.cast_one]
      rw [hexp]
  change SphericalElem.map (SegalGammaOp.elemMap i)
      (SphericalElem.mul ((if false then _ else bombelliGenJ N) ^ a.val).val
        (bombelliGenM (φ m)).val) = _
  simp only [Bool.false_eq_true, ↓reduceIte, hpow, ZMod.natCast_zmod_val]
  change SphericalElem.map (SegalGammaOp.elemMap i)
      (SphericalElem.mul
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (ULift.up (WithZero.exp a)) (1 : N))
          (0 : Fin 1).succ)
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : BombelliMu4.{u}) (φ m))
          (0 : Fin 1).succ)) = _
  rw [SphericalElem.mul_mk]
  change SphericalElem.map (SegalGammaOp.elemMap i) (SphericalElem.mk _ (0 : Fin 1).succ) = _
  rw [MonoidWithZeroSmash.smashMk_mul_smashMk, mul_one, one_mul, SphericalElem.map_mk]
  rfl

@[simp, grind =] theorem bombelliMap_app_mk_true
    {M N : Type u} [CommMonoidWithZero M] [CommMonoidWithZero N] (φ : M →*₀ N)
    {k : ℕ} (a : ZMod 4) (m : M) (i : Fin (k + 1)) :
    (bombelliMap φ true).toHom.toHom.app k
        (SphericalElem.mk
          (MonoidWithZeroSmash.smashMk (ULift.up (WithZero.exp a)) m) i) =
      SphericalElem.mk
        (MonoidWithZeroSmash.smashMk (ULift.up (WithZero.exp (-a))) (φ m)) i := by
  rw [bombelliMap, bombelliHomEquiv_symm_app_mk]
  have hej : (f12AlgEps (bombelliAlg N) * bombelliGenJ N).val =
      SphericalElem.mk
        (MonoidWithZeroSmash.smashMk (ULift.up (WithZero.exp (3 : ZMod 4))) (1 : N))
        (0 : Fin 1).succ := by
    rw [SAlgebra.Obj1.mul_val]
    change SphericalElem.mul
        ((bombelliAlg N).structureHom.toHom.app 1 (ULift.up (SpmElem.mkSign (-1) 1)))
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk mu4J.{u} (1 : N)) (0 : Fin 1).succ) = _
    rw [bombelliAlg_structureHom_mkSign, signToBombelliMu4_neg_one, SphericalElem.mul_mk]
    change SphericalElem.mk _ (0 : Fin 1).succ = _
    rw [MonoidWithZeroSmash.smashMk_mul_smashMk, mul_one]
    have h21 : mu4Eps.{u} * mu4J.{u} = ULift.up (WithZero.exp (3 : ZMod 4)) := by
      apply ULift.ext
      change WithZero.exp (2 : ZMod 4) * WithZero.exp (1 : ZMod 4) = WithZero.exp (3 : ZMod 4)
      rw [← WithZero.exp_add]
      rfl
    rw [h21]
  have hpow : ∀ n : ℕ, ((f12AlgEps (bombelliAlg N) * bombelliGenJ N) ^ n).val =
      SphericalElem.mk
        (MonoidWithZeroSmash.smashMk (ULift.up (WithZero.exp (-(n : ZMod 4)))) (1 : N))
        (0 : Fin 1).succ := by
    intro n
    induction n with
    | zero =>
      change SphericalElem.mk (1 : MonoidWithZeroSmash BombelliMu4.{u} N) (0 : Fin 1).succ = _
      rw [← MonoidWithZeroSmash.smashMk_one_one]
      simp [WithZero.exp_zero]
      rfl
    | succ n ih =>
      rw [pow_succ, SAlgebra.Obj1.mul_val, ih, hej]
      change SphericalElem.mul _ _ = _
      rw [SphericalElem.mul_mk]
      change SphericalElem.mk _ (0 : Fin 1).succ = _
      rw [MonoidWithZeroSmash.smashMk_mul_smashMk, mul_one]
      have hexp : (ULift.up (WithZero.exp (-(n : ZMod 4))) : BombelliMu4.{u}) *
            ULift.up (WithZero.exp (3 : ZMod 4)) =
          ULift.up (WithZero.exp (-((n + 1 : ℕ) : ZMod 4))) := by
        apply ULift.ext
        change WithZero.exp (-(n : ZMod 4)) * WithZero.exp (3 : ZMod 4) =
          WithZero.exp (-((n + 1 : ℕ) : ZMod 4))
        rw [← WithZero.exp_add]
        congr 1
        have h3 : (3 : ZMod 4) = -1 := by decide
        rw [h3, Nat.cast_add, Nat.cast_one]
        ring
      rw [hexp]
  change SphericalElem.map (SegalGammaOp.elemMap i)
      (SphericalElem.mul ((if true then _ else bombelliGenJ N) ^ a.val).val
        (bombelliGenM (φ m)).val) = _
  simp only [↓reduceIte, hpow, ZMod.natCast_zmod_val]
  change SphericalElem.map (SegalGammaOp.elemMap i)
      (SphericalElem.mul
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (ULift.up (WithZero.exp (-a))) (1 : N))
          (0 : Fin 1).succ)
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : BombelliMu4.{u}) (φ m))
          (0 : Fin 1).succ)) = _
  rw [SphericalElem.mul_mk]
  change SphericalElem.map (SegalGammaOp.elemMap i) (SphericalElem.mk _ (0 : Fin 1).succ) = _
  rw [MonoidWithZeroSmash.smashMk_mul_smashMk, mul_one, one_mul, SphericalElem.map_mk]
  rfl

/-- Evaluation of `bombelliAlg M` on $HR$: morphisms `bombelliAlg M ⟶ emOverF12 R` are canonically
in bijection with pairs `(f : M →*₀ R, j ∈ R)` satisfying $j^2 = -1_R$. -/
def bombelliEmHomEquiv (M R : Type u) [CommMonoidWithZero M] [CommRing R] :
    (bombelliAlg M ⟶ emOverF12 R) ≃ (M →*₀ R) × {j : R // j ^ 2 = -1} :=
  (bombelliHomEquiv M (emOverF12 R)).trans
    (Equiv.prodCongr
      { toFun := fun f ↦ (emObj1Equiv R : (emSAlgebra R).Obj1 →*₀ R).comp f
        invFun := fun g ↦ ((emObj1Equiv R).symm : R →*₀ (emSAlgebra R).Obj1).comp g
        left_inv := fun f ↦ MonoidWithZeroHom.ext fun m ↦ (emObj1Equiv R).symm_apply_apply (f m)
        right_inv := fun g ↦ MonoidWithZeroHom.ext fun m ↦ (emObj1Equiv R).apply_symm_apply (g m) }
      { toFun := fun j ↦ ⟨emObj1Equiv R j.1, by
          let j' : (emSAlgebra R).Obj1 := j.1
          have hmul := (emObj1Equiv R).map_mul j' j'
          change emObj1Equiv R (j.1 * j.1) = _ at hmul
          rw [← sq, j.2, f12AlgEps_emOverF12] at hmul
          rw [sq, ← hmul]⟩
        invFun := fun j ↦ ⟨(emObj1Equiv R).symm j.1, by
          let j' : (emSAlgebra R).Obj1 := (emObj1Equiv R).symm j.1
          have hmul := (emObj1Equiv R).map_mul j' j'
          rw [(emObj1Equiv R).apply_symm_apply] at hmul
          rw [← sq, ← sq, j.2, ← f12AlgEps_emOverF12] at hmul
          exact (emObj1Equiv R).injective hmul⟩
        left_inv := fun j ↦ Subtype.ext ((emObj1Equiv R).symm_apply_apply j.1)
        right_inv := fun j ↦ Subtype.ext ((emObj1Equiv R).apply_symm_apply j.1) })

@[simp, grind =] theorem bombelliEmHomEquiv_apply_fst (M R : Type u)
    [CommMonoidWithZero M] [CommRing R] (Φ : bombelliAlg M ⟶ emOverF12 R) (m : M) :
    (bombelliEmHomEquiv M R Φ).1 m = emObj1Equiv R ((bombelliHomEquiv M (emOverF12 R) Φ).1 m) := by
  rfl

@[simp, grind =] theorem bombelliEmHomEquiv_apply_snd (M R : Type u)
    [CommMonoidWithZero M] [CommRing R] (Φ : bombelliAlg M ⟶ emOverF12 R) :
    (bombelliEmHomEquiv M R Φ).2.1 = emObj1Equiv R ((bombelliHomEquiv M (emOverF12 R) Φ).2.1) := by
  rfl

end Papers.arxiv_2609_00299

end
