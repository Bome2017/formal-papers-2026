module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alain Connes and Caterina Consani, "The Absolute Twistor Line and the Geometry of
\overline{\mathrm{Spec}\,\mathbf{Z}}", arXiv:2609.00299 (2026-08-31),
https://arxiv.org/abs/2609.00299. Original paper copyright (c) 2026 Alain Connes and Caterina
Consani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.AlgebraicTopology.SegalGammaSet.SphericalAlgebra
public import Mathlib.Algebra.GroupWithZero.ULift
public import Mathlib.Algebra.GroupWithZero.WithZero
public import Mathlib.Algebra.Ring.PUnit
public import Mathlib.Basic.Complex.Basic

import Mathlib.Basic.Sign.Basic

/-!
# Spherical $\mathbf{F}_{1^2}$-Algebras, Lydakis--Day Products, and Hopf Convolution

This module formalizes Section 1 (Eq. (4), $s : \mathbf{F}_{1^2} \to HR$) and Section 2 of Alain
Connes and Caterina Consani,
*The Absolute Twistor Line and the Geometry of $\overline{\mathrm{Spec}\,\mathbf{Z}}$*, on top of
the Segal $\Gamma$-set, Lydakis--Day convolution, and spherical monoid algebra library in
`PaperLib.AlgebraicTopology.SegalGammaSet`.

## Main declarations

- `Papers.arxiv_2609_00299.f12Base`, `Papers.arxiv_2609_00299.f12Eps`,
  `Papers.arxiv_2609_00299.f12Eps_mul_self`, `Papers.arxiv_2609_00299.f12Eps_sq`,
  `Papers.arxiv_2609_00299.f12Eps_ne_one`, `Papers.arxiv_2609_00299.f12Eps_ne_zero`,
  `Papers.arxiv_2609_00299.f12Eps_comm`,
  `Papers.arxiv_2609_00299.spmSAlgebraIsoSphericalSignType`,
  `Papers.arxiv_2609_00299.spmBaseOverIsoWithZeroPUnit`: the quadratic absolute base
  $\mathbf{F}_{1^2}$, its distinguished central sign $\epsilon$ ($\epsilon^2 = 1$), and its
  identifications with $\mathbf{F}_1[\{0, 1, \epsilon\}]$ and $\mathbf{F}_{1^2}[\{0, 1\}]$.
- `Papers.arxiv_2609_00299.f12ToEmHom`, `Papers.arxiv_2609_00299.emOverF12`,
  `Papers.arxiv_2609_00299.f12ToEmHom_eps`, `Papers.arxiv_2609_00299.f12ToEmHom_obj1_eps`,
  `Papers.arxiv_2609_00299.emSAlgebra_mul_f12ToEmHom_eps`: the canonical morphism
  $s : \mathbf{F}_{1^2} \to HR$ sending $\epsilon \mapsto -1_R$ and inducing additive negation
  $x \mapsto -x$ on every ring $R$.
- `Papers.arxiv_2609_00299.sphericalF1TensorIso`,
  `Papers.arxiv_2609_00299.sphericalF12TensorIso`,
  `Papers.arxiv_2609_00299.f12Tensor_eps_inl_eq_inr`,
  `Papers.arxiv_2609_00299.f12Tensor_eps_map_tensorIso`: Lydakis--Day tensor equivalences
  $\mathbf{F}_1[M] \otimes_{\mathbf{F}_1} \mathbf{F}_1[N] \cong \mathbf{F}_1[M \wedge N]$ and
  $\mathbf{F}_{1^2}[M] \otimes_{\mathbf{F}_{1^2}} \mathbf{F}_{1^2}[N] \cong \mathbf{F}_{1^2}[M
  \wedge N]$, together with the $\mathbf{F}_{1^2}$-linearity identity $\epsilon \otimes 1 = 1
  \otimes \epsilon$.
- `Papers.arxiv_2609_00299.naivePointwiseProd`,
  `Papers.arxiv_2609_00299.naivePointwise_eps_ne_neg_one`,
  `Papers.arxiv_2609_00299.naivePointwise_eps_ne_neg_one_em`,
  `Papers.arxiv_2609_00299.naivePointwise_eps_ne_neg_one_int`,
  `Papers.arxiv_2609_00299.naivePointwise_eps_ne_neg_one_complex`,
  `Papers.arxiv_2609_00299.exists_naivePointwise_eps_ne_neg_one_int`,
  `Papers.arxiv_2609_00299.exists_naivePointwise_eps_ne_neg_one_complex`: obstruction showing that
  naive pointwise multiplication sends $\epsilon \mapsto (-1_A)(-1_A) = 1_A \neq -1_A$ whenever
  $-1_A \neq 1_A$ (in particular on $HR$ whenever $2 \neq 0$, such as $\mathbf{Z}$ and
  $\mathbf{C}$), together with non-vacuous point witnesses.
- `Papers.arxiv_2609_00299.f12Coproduct`, `Papers.arxiv_2609_00299.f12Coproduct_map_eps`,
  `Papers.arxiv_2609_00299.f12Coproduct_map_eps_inr`,
  `Papers.arxiv_2609_00299.f12Coproduct_map_gen`: diagonal Hopf coproduct $\Delta_M$ satisfying
  $\Delta(\epsilon) = \epsilon \otimes 1 = 1 \otimes \epsilon$ and $\Delta(m) = m \otimes m$.
- `Papers.arxiv_2609_00299.f12Points`, `Papers.arxiv_2609_00299.instCommSemigroupF12Points`,
  `Papers.arxiv_2609_00299.instCommMonoidF12Points`,
  `Papers.arxiv_2609_00299.instCommGroupF12Points`, `Papers.arxiv_2609_00299.f12ConvMul_def`,
  `Papers.arxiv_2609_00299.f12ConvMul_eps`, `Papers.arxiv_2609_00299.f12ConvMul_gen`,
  `Papers.arxiv_2609_00299.f12ConvMul_homEquiv`, `Papers.arxiv_2609_00299.f12ConvOne_homEquiv`,
  `Papers.arxiv_2609_00299.f12ConvInv_homEquiv`,
  `Papers.arxiv_2609_00299.f12ConvMul_emHomEquiv`: convolution product on $X(A) =
  \mathrm{Hom}_{\mathbf{F}_{1^2}}(\mathbf{F}_{1^2}[M], A)$ yielding a `CommSemigroup` for any
  `[CommMonoidWithZero M]`, a `CommMonoid` under `[Nontrivial M] [NoZeroDivisors M]`, and a
  `CommGroup` under `[CommGroupWithZero M]`.
- `Papers.arxiv_2609_00299.NilThree`, `Papers.arxiv_2609_00299.not_noZeroDivisors_nilThree`,
  `Papers.arxiv_2609_00299.nilThreeZeroPoint`, `Papers.arxiv_2609_00299.nilThreeTwoPoint`,
  `Papers.arxiv_2609_00299.nilThreeZeroPoint_ne_twoPoint`,
  `Papers.arxiv_2609_00299.not_exists_leftId_nilThree_zmodFour`,
  `Papers.arxiv_2609_00299.not_exists_twoSided_id_zmodTwoProd`,
  `Papers.arxiv_2609_00299.not_exists_twoSided_id_punit`: counterexamples showing necessity of
  `[Nontrivial M]` and `[NoZeroDivisors M]` for the convolution monoid identity.

## Source correspondence

Citing `CC.tex` (`arXiv:2609.00299`):
- Section 1 (Eq. (4) and $s : \mathbf{F}_{1^2} \to HR$, `CC.tex:321-345`):
  `Papers.arxiv_2609_00299.f12Base`,
  `Papers.arxiv_2609_00299.f12Eps`, `Papers.arxiv_2609_00299.f12Eps_mul_self`,
  `Papers.arxiv_2609_00299.f12Eps_sq`, `Papers.arxiv_2609_00299.f12Eps_ne_one`,
  `Papers.arxiv_2609_00299.f12Eps_ne_zero`, `Papers.arxiv_2609_00299.f12Eps_comm`,
  `Papers.arxiv_2609_00299.spmSAlgebraIsoSphericalSignType`,
  `Papers.arxiv_2609_00299.spmBaseOverIsoWithZeroPUnit`, `Papers.arxiv_2609_00299.f12ToEmHom`,
  `Papers.arxiv_2609_00299.emOverF12`, `Papers.arxiv_2609_00299.f12ToEmHom_eps`,
  `Papers.arxiv_2609_00299.f12ToEmHom_obj1_eps`,
  `Papers.arxiv_2609_00299.emSAlgebra_mul_f12ToEmHom_eps`.
- Section 2.1: `Papers.arxiv_2609_00299.sphericalF1TensorIso`,
  `Papers.arxiv_2609_00299.sphericalF12TensorIso`,
  `Papers.arxiv_2609_00299.f12Tensor_eps_inl_eq_inr`,
  `Papers.arxiv_2609_00299.f12Tensor_eps_map_tensorIso`.
- Section 2.2: `Papers.arxiv_2609_00299.naivePointwiseProd`,
  `Papers.arxiv_2609_00299.naivePointwise_eps_ne_neg_one`,
  `Papers.arxiv_2609_00299.naivePointwise_eps_ne_neg_one_em`,
  `Papers.arxiv_2609_00299.naivePointwise_eps_ne_neg_one_int`,
  `Papers.arxiv_2609_00299.naivePointwise_eps_ne_neg_one_complex`,
  `Papers.arxiv_2609_00299.exists_naivePointwise_eps_ne_neg_one_int`,
  `Papers.arxiv_2609_00299.exists_naivePointwise_eps_ne_neg_one_complex`,
  `Papers.arxiv_2609_00299.f12Coproduct`, `Papers.arxiv_2609_00299.f12Coproduct_map_eps`,
  `Papers.arxiv_2609_00299.f12Coproduct_map_eps_inr`,
  `Papers.arxiv_2609_00299.f12Coproduct_map_gen`, `Papers.arxiv_2609_00299.f12Points`,
  `Papers.arxiv_2609_00299.instCommSemigroupF12Points`,
  `Papers.arxiv_2609_00299.instCommMonoidF12Points`,
  `Papers.arxiv_2609_00299.instCommGroupF12Points`, `Papers.arxiv_2609_00299.f12ConvMul_def`,
  `Papers.arxiv_2609_00299.f12ConvMul_eps`, `Papers.arxiv_2609_00299.f12ConvMul_gen`,
  `Papers.arxiv_2609_00299.f12ConvMul_homEquiv`, `Papers.arxiv_2609_00299.f12ConvOne_homEquiv`,
  `Papers.arxiv_2609_00299.f12ConvInv_homEquiv`,
  `Papers.arxiv_2609_00299.f12ConvMul_emHomEquiv`, `Papers.arxiv_2609_00299.NilThree`,
  `Papers.arxiv_2609_00299.not_exists_leftId_nilThree_zmodFour`,
  `Papers.arxiv_2609_00299.not_exists_twoSided_id_zmodTwoProd`,
  `Papers.arxiv_2609_00299.not_exists_twoSided_id_punit`.

## Formalization notes

- Statement discrepancy in Proposition 2.2 (`CC.tex:471-489`): the source text asserts that
  $X(A) = \mathrm{Hom}_{\mathbf{F}_{1^2}}(\mathbf{F}_{1^2}[M], A)$ forms a monoid under
  convolution $\phi_1 \ast \phi_2 = (\phi_1 \otimes \phi_2) \circ \Delta$ for an arbitrary
  spherical algebra $\mathbf{F}_{1^2}[M]$. Without further hypotheses on $M$, convolution gives a
  commutative semigroup (`instCommSemigroupF12Points`), while an identity morphism sending
  $0 \mapsto 0$ and every $m \neq 0$ to $1$ requires `[Nontrivial M]` and `[NoZeroDivisors M]`
  (`instCommMonoidF12Points`). When $M$ is trivial (`PUnit`), $X(H\mathbf{Z})$ is empty
  (`not_exists_twoSided_id_punit`). When $M$ has zero divisors, $X(A)$ can be nonempty with
  multiple distinct points while admitting no convolution identity, both over a domain target
  (`M = ZMod 2 × ZMod 2`, `A = emOverF12 ℤ`, `not_exists_twoSided_id_zmodTwoProd`) and on the
  minimal $3$-element nilpotent monoid `NilThree` over `emOverF12 (ZMod 4)`
  (`not_exists_leftId_nilThree_zmodFour`). The second claim of Proposition 2.2—that $X(A)$ forms
  a group when $M \setminus \{0\}$ is a group—holds as stated (`instCommGroupF12Points`), since
  `[CommGroupWithZero M]` automatically supplies `[Nontrivial M]` and `[NoZeroDivisors M]`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_00299

open CategoryTheory SegalGammaSet

universe u

/-! ### 1. The quadratic base $\mathbf{F}_{1^2}$ and sign morphism $s : \mathbf{F}_{1^2} \to HR$
-/

/-- The quadratic spherical base $\mathbf{F}_{1^2}$, realized as `spmBaseOver` in
`CommSAlgebraOver spmSAlgebraU`. -/
abbrev f12Base : CommSAlgebraOver spmSAlgebraU.{u} := spmBaseOver.{u}

/-- The distinguished central sign element $\epsilon \in \mathbf{F}_{1^2}(1_+)$. -/
abbrev f12Eps : spmSAlgebraU.{u}.obj 1 := spmSAlgebraUEps.{u}

/-- In $\mathbf{F}_{1^2}$, the smash product $\epsilon \wedge \epsilon$ equals the unit $1$. -/
theorem f12Eps_mul_self :
    spmSAlgebraU.{u}.mul f12Eps.{u} f12Eps.{u} = spmSAlgebraU.{u}.one :=
  spmSAlgebraUEps_mul_self

/-- In the level-$1$ monoid $\mathbf{F}_{1^2}(1_+)$, the sign $\epsilon$ satisfies
$\epsilon^2 = 1$. -/
theorem f12Eps_sq :
    (⟨f12Eps.{u}⟩ : spmSAlgebraU.{u}.Obj1) ^ 2 = 1 :=
  (sq (⟨f12Eps.{u}⟩ : spmSAlgebraU.{u}.Obj1)).trans spmSAlgebraUEps_obj1_sq

/-- The distinguished sign element $\epsilon$ is distinct from $1$ in $\mathbf{F}_{1^2}(1_+)$. -/
theorem f12Eps_ne_one : f12Eps.{u} ≠ spmSAlgebraU.{u}.one := by
  intro h
  have hdown := congrArg ULift.down h
  exact (by decide : SpmElem.neg (0 : Fin 1) ≠ SpmElem.pos 0) hdown

/-- The distinguished sign element $\epsilon$ is distinct from $0$ in $\mathbf{F}_{1^2}(1_+)$. -/
theorem f12Eps_ne_zero : f12Eps.{u} ≠ spmSAlgebraU.{u}.zero 1 := by
  intro h
  have hdown := congrArg ULift.down h
  exact (by decide : SpmElem.neg (0 : Fin 1) ≠ SpmElem.zero) hdown

/-- The sign element $\epsilon$ is central in $\mathbf{F}_{1^2}(1_+)$. -/
theorem f12Eps_comm (x : spmSAlgebraU.{u}.Obj1) :
    (⟨f12Eps.{u}⟩ : spmSAlgebraU.{u}.Obj1) * x = x * ⟨f12Eps.{u}⟩ := by
  let _ : CommMonoidWithZero spmSAlgebraU.{u}.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 spmSAlgebraU.{u} isCommSAlgebra_spmSAlgebraU.{u}
  exact mul_comm _ _

private def spmToSphericalSignTypeFun {k : ℕ} : SpmElem k → SphericalElem SignType k
  | SpmElem.zero => SphericalElem.zero SignType k
  | SpmElem.pos i => SphericalElem.mk (1 : SignType) i.succ
  | SpmElem.neg i => SphericalElem.mk (-1 : SignType) i.succ

@[simp] private lemma spmToSphericalSignTypeFun_mkSign {k : ℕ} (c : SignType)
    (i : Fin (k + 1)) :
    spmToSphericalSignTypeFun (SpmElem.mkSign c i) = SphericalElem.mk c i := by
  refine Fin.cases rfl (fun q ↦ ?_) i
  cases c with
  | zero => simp [spmToSphericalSignTypeFun]
  | pos => rfl
  | neg => rfl

private def sphericalSignTypeToSpmFun {k : ℕ} : SphericalElem SignType k → SpmElem k
  | none => SpmElem.zero
  | some p => SpmElem.mkSign p.1.1 p.2.succ

@[simp] private lemma sphericalSignTypeToSpmFun_mk {k : ℕ} (c : SignType) (i : Fin (k + 1)) :
    sphericalSignTypeToSpmFun (SphericalElem.mk c i) = SpmElem.mkSign c i := by
  refine Fin.cases ?_ (fun q ↦ ?_) i
  · change sphericalSignTypeToSpmFun none = SpmElem.zero
    rfl
  · by_cases hc : c = 0
    · subst hc
      rw [SphericalElem.mk_zero_left]
      change sphericalSignTypeToSpmFun none = SpmElem.zero
      rfl
    · rw [SphericalElem.mk_of_ne_zero hc q]; rfl

/-- Canonical isomorphism $\mathbf{F}_{1^2} \cong \mathbf{F}_1[\{0, 1, \epsilon : \epsilon^2 = 1\}]$
identifying `spmSAlgebra` with `sphericalSAlgebra SignType`. -/
def spmSAlgebraIsoSphericalSignType : spmSAlgebra ≅ sphericalSAlgebra SignType where
  hom :=
    { toHom := SModule.homMk (fun _ ↦ spmToSphericalSignTypeFun) (fun _ ↦ rfl)
        (fun f w ↦ by
          obtain ⟨c, i, rfl⟩ := SpmElem.exists_mkSign w
          change spmToSphericalSignTypeFun (SpmElem.map f (SpmElem.mkSign c i)) =
            SphericalElem.map f (spmToSphericalSignTypeFun (SpmElem.mkSign c i))
          rw [SpmElem.map_mkSign, spmToSphericalSignTypeFun_mkSign,
            spmToSphericalSignTypeFun_mkSign, SphericalElem.map_mk])
      map_one := rfl
      map_mul := fun w₁ w₂ ↦ by
        obtain ⟨c₁, i₁, rfl⟩ := SpmElem.exists_mkSign w₁
        obtain ⟨c₂, i₂, rfl⟩ := SpmElem.exists_mkSign w₂
        change spmToSphericalSignTypeFun (SpmElem.mul (SpmElem.mkSign c₁ i₁)
              (SpmElem.mkSign c₂ i₂)) =
          SphericalElem.mul (spmToSphericalSignTypeFun (SpmElem.mkSign c₁ i₁))
            (spmToSphericalSignTypeFun (SpmElem.mkSign c₂ i₂))
        rw [SpmElem.mul_mkSign, spmToSphericalSignTypeFun_mkSign,
          spmToSphericalSignTypeFun_mkSign, spmToSphericalSignTypeFun_mkSign,
          SphericalElem.mul_mk] }
  inv :=
    { toHom := SModule.homMk (fun _ ↦ sphericalSignTypeToSpmFun) (fun _ ↦ rfl)
        (fun f x ↦ by
          obtain ⟨c, i, rfl⟩ := SphericalElem.exists_mk x
          change sphericalSignTypeToSpmFun (SphericalElem.map f (SphericalElem.mk c i)) =
            SpmElem.map f (sphericalSignTypeToSpmFun (SphericalElem.mk c i))
          rw [SphericalElem.map_mk, sphericalSignTypeToSpmFun_mk,
            sphericalSignTypeToSpmFun_mk, SpmElem.map_mkSign])
      map_one := by
        change sphericalSignTypeToSpmFun (SphericalElem.mk (1 : SignType) (0 : Fin 1).succ) =
          SpmElem.pos 0
        rw [sphericalSignTypeToSpmFun_mk]
        rfl
      map_mul := fun x₁ x₂ ↦ by
        obtain ⟨c₁, i₁, rfl⟩ := SphericalElem.exists_mk x₁
        obtain ⟨c₂, i₂, rfl⟩ := SphericalElem.exists_mk x₂
        change sphericalSignTypeToSpmFun (SphericalElem.mul (SphericalElem.mk c₁ i₁)
              (SphericalElem.mk c₂ i₂)) =
          SpmElem.mul (sphericalSignTypeToSpmFun (SphericalElem.mk c₁ i₁))
            (sphericalSignTypeToSpmFun (SphericalElem.mk c₂ i₂))
        rw [SphericalElem.mul_mk, sphericalSignTypeToSpmFun_mk, sphericalSignTypeToSpmFun_mk,
          sphericalSignTypeToSpmFun_mk, SpmElem.mul_mkSign] }
  hom_inv_id := SAlgebra.hom_ext fun _ w ↦ by
    obtain ⟨c, i, rfl⟩ := SpmElem.exists_mkSign w
    change sphericalSignTypeToSpmFun (spmToSphericalSignTypeFun (SpmElem.mkSign c i)) =
      SpmElem.mkSign c i
    rw [spmToSphericalSignTypeFun_mkSign, sphericalSignTypeToSpmFun_mk]
  inv_hom_id := SAlgebra.hom_ext fun _ x ↦ by
    obtain ⟨c, i, rfl⟩ := SphericalElem.exists_mk x
    change spmToSphericalSignTypeFun (sphericalSignTypeToSpmFun (SphericalElem.mk c i)) =
      SphericalElem.mk c i
    rw [sphericalSignTypeToSpmFun_mk, spmToSphericalSignTypeFun_mkSign]

/-- Canonical isomorphism $\mathbf{F}_{1^2} \cong \mathbf{F}_{1^2}[\{0, 1\}]$ in
`CommSAlgebraOver spmSAlgebraU`, realizing $\{0, 1\}$ as `WithZero PUnit`. -/
def spmBaseOverIsoWithZeroPUnit :
    f12Base.{u} ≅ spmSphericalOver (WithZero PUnit.{u + 1}) where
  hom := spmBaseOverInitialHom (spmSphericalOver (WithZero PUnit.{u + 1}))
  inv := (spmSphericalHomEquiv (WithZero PUnit.{u + 1}) f12Base.{u}).symm
    (WithZero.lift' (1 : PUnit.{u + 1} →* f12Base.{u}.toSAlgebra.Obj1))
  hom_inv_id := by
    rw [spmBaseOver_hom_eq_initialHom f12Base.{u} (_ ≫ _)]
    exact (spmBaseOver_hom_eq_initialHom f12Base.{u} (𝟙 f12Base.{u})).symm
  inv_hom_id := by
    apply (spmSphericalHomEquiv (WithZero PUnit.{u + 1})
      (spmSphericalOver (WithZero PUnit.{u + 1}))).injective
    ext x
    cases x
    change ((spmSphericalHomEquiv _ _ (_ ≫ _) 1).val) =
      ((spmSphericalHomEquiv _ _ (𝟙 _) 1).val)
    simp

private lemma spmSphericalStructureHom_eps (M : Type u) [CommMonoidWithZero M] :
    (spmSphericalStructureHom M).toHom.app 1 f12Eps.{u} =
      SphericalElem.mk (MonoidWithZeroSmash.smashMk (-1 : SignType) (1 : M))
        (0 : Fin 1).succ := by
  exact spmSphericalStructureHom_mkSign M (-1) (0 : Fin 1).succ

/-- Under `spmSAlgebraIsoSphericalSignType`, the sign element $-1$ maps to the sign generator in
$\mathbf{F}_1[\{-1, 0, 1\}]$. -/
@[simp, grind =] theorem spmSAlgebraIsoSphericalSignType_hom_eps :
    spmSAlgebraIsoSphericalSignType.hom.toHom.app 1 (SpmElem.neg 0) =
      SphericalElem.mk (-1 : SignType) 1 := by
  rfl

/-- Under `spmBaseOverIsoWithZeroPUnit.hom`, the sign $\epsilon$ maps to the level-$1$ sign
generator in $\mathbf{F}_{1^2}[\{0, 1\}]$. -/
@[grind =] theorem spmBaseOverIsoWithZeroPUnit_hom_eps :
    spmBaseOverIsoWithZeroPUnit.{u}.hom.toHom.toHom.app 1 f12Eps.{u} =
      SphericalElem.mk (MonoidWithZeroSmash.smashMk (-1 : SignType) (1 : WithZero PUnit.{u + 1}))
        1 := by
  change (spmSphericalStructureHom (WithZero PUnit.{u + 1})).toHom.app 1 f12Eps.{u} = _
  exact spmSphericalStructureHom_eps (WithZero PUnit.{u + 1})

/-- Under `spmBaseOverIsoWithZeroPUnit.inv`, the level-$1$ sign generator in
$\mathbf{F}_{1^2}[\{0, 1\}]$ maps back to $\epsilon \in \mathbf{F}_{1^2}(1_+)$. -/
@[simp, grind =] theorem spmBaseOverIsoWithZeroPUnit_inv_eps :
    spmBaseOverIsoWithZeroPUnit.{u}.inv.toHom.toHom.app 1
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (-1 : SignType) (1 : WithZero PUnit.{u + 1}))
          1) =
      f12Eps.{u} := by
  have h := congrArg (fun φ : f12Base.{u} ⟶ f12Base.{u} ↦ φ.toHom.toHom.app 1 f12Eps.{u})
    spmBaseOverIsoWithZeroPUnit.{u}.hom_inv_id
  change spmBaseOverIsoWithZeroPUnit.{u}.inv.toHom.toHom.app 1
      (spmBaseOverIsoWithZeroPUnit.{u}.hom.toHom.toHom.app 1 f12Eps.{u}) = f12Eps.{u} at h
  rwa [spmBaseOverIsoWithZeroPUnit_hom_eps] at h

/-- Canonical $\mathbf{F}_1$-algebra morphism $s : \mathbf{F}_{1^2} \longrightarrow HR$ for any
ring $R$, sending $\epsilon \mapsto -1_R$. -/
abbrev f12ToEmHom (R : Type u) [Ring R] : spmSAlgebraU.{u} ⟶ emSAlgebra R :=
  spmToEmSAlgebraHomU R

/-- Canonical $\mathbf{F}_{1^2}$-algebra structure on $HR$ for any commutative ring $R$, induced
by $s : \mathbf{F}_{1^2} \longrightarrow HR$. -/
abbrev emOverF12 (R : Type u) [CommRing R] : CommSAlgebraOver spmSAlgebraU.{u} :=
  emCommSAlgebraOverSpm R

/-- Evaluating $s : \mathbf{F}_{1^2} \to HR$ on $\epsilon \in \mathbf{F}_{1^2}(1_+)$ yields the
constant tuple $-1_R \in HR(1_+)$. -/
@[scoped grind =] theorem f12ToEmHom_eps (R : Type u) [Ring R] :
    (f12ToEmHom R).toHom.app 1 f12Eps.{u} = fun _ ↦ (-1 : R) :=
  spmToEmSAlgebraHomU_eps R

/-- Under the level-$1$ identification `emObj1Equiv R : HR(1_+) ≃* R`, the canonical morphism
$s : \mathbf{F}_{1^2} \to HR$ evaluates $\epsilon$ to $-1_R$. -/
@[scoped grind =] theorem f12ToEmHom_obj1_eps (R : Type u) [Ring R] :
    emObj1Equiv R ((f12ToEmHom R).toObj1Hom ⟨f12Eps.{u}⟩) = (-1 : R) := by
  change ((f12ToEmHom R).toHom.app 1 f12Eps.{u}) 0 = -1
  rw [f12ToEmHom_eps]

/-- Multiplication by $s(\epsilon)$ in $HR$ induces coordinatewise additive negation
$x \mapsto -x$ at every arity $k$. -/
theorem emSAlgebra_mul_f12ToEmHom_eps (R : Type u) [Ring R] (k : ℕ)
    (x : (emSAlgebra R).obj k) :
    (emSAlgebra R).map (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk k)).hom
        ((emSAlgebra R).mul ((f12ToEmHom R).toHom.app 1 f12Eps.{u}) x) =
      fun i ↦ -(x i) := by
  refine funext fun i ↦ ?_
  rw [f12ToEmHom_eps]
  have hmul : (emSAlgebra R).mul (fun _ : Fin 1 ↦ (-1 : R)) x =
      (emSAlgebra R).mul (emSAlgebra R).one (fun j ↦ -(x j)) := by
    refine funext fun p ↦ ?_
    obtain ⟨⟨u, j⟩, rfl⟩ := finProdFinEquiv.surjective p
    have hl : (emSAlgebra R).mul (fun _ : Fin 1 ↦ (-1 : R)) x (finProdFinEquiv (u, j)) =
        (-1 : R) * x j :=
      emSAlgebra_mul_finProdFinEquiv (R := R) (fun _ : Fin 1 ↦ (-1 : R)) x u j
    have hr : (emSAlgebra R).mul (emSAlgebra R).one (fun r ↦ -(x r))
          (finProdFinEquiv (u, j)) =
        (1 : R) * (-(x j)) :=
      emSAlgebra_mul_finProdFinEquiv (R := R) (emSAlgebra R).one (fun r ↦ -(x r)) u j
    rw [hl, hr, neg_one_mul, one_mul]
  rw [hmul]
  exact congrFun ((emSAlgebra R).one_mul (fun j ↦ -(x j))) i

/-! ### 2. Lydakis--Day convolution of spherical algebras -/

/-- Canonical isomorphism
$\mathbf{F}_1[M] \otimes_{\mathbf{F}_1} \mathbf{F}_1[N] \cong \mathbf{F}_1[M \wedge N]$
of commutative $\mathbf{F}_1$-algebras. -/
abbrev sphericalF1TensorIso (M N : Type u) [CommMonoidWithZero M] [CommMonoidWithZero N] :
    SAlgebra.dayTensor (sphericalSAlgebra M) (sphericalSAlgebra N)
        (isCommSAlgebra_sphericalSAlgebra M) (isCommSAlgebra_sphericalSAlgebra N) ≅
      sphericalSAlgebra (MonoidWithZeroSmash M N) :=
  sphericalDayTensorIso M N

/-- Left inclusion compatibility for `sphericalF1TensorIso`. -/
@[scoped grind =] theorem dayTensorInl_comp_sphericalF1TensorIso_hom (M N : Type u)
    [CommMonoidWithZero M] [CommMonoidWithZero N] :
    SAlgebra.dayTensorInl (sphericalSAlgebra M) (sphericalSAlgebra N)
        (isCommSAlgebra_sphericalSAlgebra M) (isCommSAlgebra_sphericalSAlgebra N) ≫
        (sphericalF1TensorIso M N).hom =
      sphericalMap (MonoidWithZeroSmash.smashInl M N) :=
  dayTensorInl_comp_sphericalDayTensorIso_hom M N

/-- Canonical isomorphism
$\mathbf{F}_{1^2}[M] \otimes_{\mathbf{F}_{1^2}} \mathbf{F}_{1^2}[N] \cong
\mathbf{F}_{1^2}[M \wedge N]$ of commutative $\mathbf{F}_{1^2}$-algebras. -/
abbrev sphericalF12TensorIso (M N : Type u) [CommMonoidWithZero M] [CommMonoidWithZero N] :
    (spmSphericalOver M).tensor (spmSphericalOver N) ≅
      spmSphericalOver (MonoidWithZeroSmash M N) :=
  spmSphericalTensorIso M N

/-- In $\mathbf{F}_{1^2}[M] \otimes_{\mathbf{F}_{1^2}} \mathbf{F}_{1^2}[N]$, the
$\mathbf{F}_{1^2}$-linearity relation identifies $\epsilon \otimes 1 = 1 \otimes \epsilon$. -/
theorem f12Tensor_eps_inl_eq_inr (M N : Type u) [CommMonoidWithZero M] [CommMonoidWithZero N] :
    (CommSAlgebraOver.tensorInl (spmSphericalOver M) (spmSphericalOver N)).toHom.toHom.app 1
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (-1 : SignType) (1 : M))
          (0 : Fin 1).succ) =
      (CommSAlgebraOver.tensorInr (spmSphericalOver M) (spmSphericalOver N)).toHom.toHom.app 1
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (-1 : SignType) (1 : N))
          (0 : Fin 1).succ) := by
  have h := CommSAlgebraOver.tensorInl_structureHom_app_eq_tensorInr
    (spmSphericalOver M) (spmSphericalOver N) 1 f12Eps.{u}
  change (CommSAlgebraOver.tensorInl (spmSphericalOver M) (spmSphericalOver N)).toHom.toHom.app 1
      ((spmSphericalStructureHom M).toHom.app 1 f12Eps.{u}) =
    (CommSAlgebraOver.tensorInr (spmSphericalOver M) (spmSphericalOver N)).toHom.toHom.app 1
      ((spmSphericalStructureHom N).toHom.app 1 f12Eps.{u}) at h
  rwa [spmSphericalStructureHom_eps M, spmSphericalStructureHom_eps N] at h

/-- Under `sphericalF12TensorIso`, the common class $\epsilon \otimes 1 = 1 \otimes \epsilon$
maps to $\epsilon \in \mathbf{F}_{1^2}[M \wedge N](1_+)$. -/
theorem f12Tensor_eps_map_tensorIso (M N : Type u) [CommMonoidWithZero M]
    [CommMonoidWithZero N] :
    (sphericalF12TensorIso M N).hom.toHom.toHom.app 1
        ((CommSAlgebraOver.tensorInl (spmSphericalOver M) (spmSphericalOver N)).toHom.toHom.app 1
          (SphericalElem.mk (MonoidWithZeroSmash.smashMk (-1 : SignType) (1 : M))
            (0 : Fin 1).succ)) =
      SphericalElem.mk (MonoidWithZeroSmash.smashMk (-1 : SignType) (1 : MonoidWithZeroSmash M N))
        (0 : Fin 1).succ := by
  have h := congrArg (fun ψ : spmSphericalOver M ⟶ spmSphericalOver (MonoidWithZeroSmash M N) ↦
      ψ.toHom.toHom.app 1
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (-1 : SignType) (1 : M))
          (0 : Fin 1).succ))
    (tensorInl_comp_spmSphericalTensorIso_hom M N)
  refine h.trans ?_
  rw [spmSphericalMap_app_mk]
  rfl

/-! ### 3. Naive pointwise obstruction, diagonal coproduct, and convolution of rational points -/

/-- Naive pointwise product of two $\mathbf{F}_{1^2}$-algebra morphisms
$\phi_1, \phi_2 : \mathbf{F}_{1^2}[M] \longrightarrow A$, constructed as an
$\mathbf{F}_1$-algebra morphism `SAlgebra.Hom` via level-$1$ pointwise multiplication. -/
def naivePointwiseProd {M : Type u} [CommMonoidWithZero M]
    {A : CommSAlgebraOver spmSAlgebraU.{u}} (φ₁ φ₂ : spmSphericalOver M ⟶ A) :
    (spmSphericalOver M).toSAlgebra ⟶ A.toSAlgebra :=
  let _ : CommMonoidWithZero A.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 A.toSAlgebra A.isComm
  let f₁ := sphericalHomEquiv (MonoidWithZeroSmash SignType M) A.toSAlgebra φ₁.toHom
  let f₂ := sphericalHomEquiv (MonoidWithZeroSmash SignType M) A.toSAlgebra φ₂.toHom
  (sphericalHomEquiv (MonoidWithZeroSmash SignType M) A.toSAlgebra).symm
    { toFun := fun x ↦ f₁ x * f₂ x
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun x y ↦ by rw [map_mul, map_mul, mul_mul_mul_comm] }

/-- Unfolding identity for `naivePointwiseProd`. -/
theorem naivePointwiseProd_def {M : Type u} [CommMonoidWithZero M]
    {A : CommSAlgebraOver spmSAlgebraU.{u}} (φ₁ φ₂ : spmSphericalOver M ⟶ A) :
    naivePointwiseProd φ₁ φ₂ =
      (let _ : CommMonoidWithZero A.toSAlgebra.Obj1 :=
        SAlgebra.commMonoidWithZeroObj1 A.toSAlgebra A.isComm
      let f₁ := sphericalHomEquiv (MonoidWithZeroSmash SignType M) A.toSAlgebra φ₁.toHom
      let f₂ := sphericalHomEquiv (MonoidWithZeroSmash SignType M) A.toSAlgebra φ₂.toHom
      (sphericalHomEquiv (MonoidWithZeroSmash SignType M) A.toSAlgebra).symm
        { toFun := fun x ↦ f₁ x * f₂ x
          map_zero' := by simp
          map_one' := by simp
          map_mul' := fun x y ↦ by rw [map_mul, map_mul, mul_mul_mul_comm] }) := by
  rfl

/-- At level $1_+$, `naivePointwiseProd` multiplies the images of $\phi_1$ and $\phi_2$
pointwise in $A(1_+)$. -/
@[simp, grind =] theorem naivePointwiseProd_obj1_apply {M : Type u} [CommMonoidWithZero M]
    {A : CommSAlgebraOver spmSAlgebraU.{u}} (φ₁ φ₂ : spmSphericalOver M ⟶ A)
    (w : MonoidWithZeroSmash SignType M) :
    (naivePointwiseProd φ₁ φ₂).toObj1Hom
        ⟨SphericalElem.mk w 1⟩ =
      φ₁.toHom.toObj1Hom ⟨SphericalElem.mk w 1⟩ *
        φ₂.toHom.toObj1Hom ⟨SphericalElem.mk w 1⟩ := by
  let _ : CommMonoidWithZero A.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 A.toSAlgebra A.isComm
  apply SAlgebra.Obj1.ext
  let f₁ := sphericalHomEquiv (MonoidWithZeroSmash SignType M) A.toSAlgebra φ₁.toHom
  let f₂ := sphericalHomEquiv (MonoidWithZeroSmash SignType M) A.toSAlgebra φ₂.toHom
  let fProd : MonoidWithZeroSmash SignType M →*₀ A.toSAlgebra.Obj1 :=
    { toFun := fun x ↦ f₁ x * f₂ x
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun x y ↦ by rw [map_mul, map_mul, mul_mul_mul_comm] }
  change ((sphericalLift fProd).toHom.app 1 (SphericalElem.mk w 1)) = _
  rw [sphericalLift_toHom_app_mk]
  change A.toSAlgebra.map (SegalGammaOp.elemMap (1 : Fin 2)) (fProd w).val = _
  rw [SegalGammaOp.elemMap_one_eq_id, A.toSAlgebra.map_id]
  rfl

/-- The naive pointwise product evaluates $\epsilon$ to $(-1_A)(-1_A) = 1_A$. -/
theorem naivePointwiseProd_eps {M : Type u} [CommMonoidWithZero M]
    {A : CommSAlgebraOver spmSAlgebraU.{u}} (φ₁ φ₂ : spmSphericalOver M ⟶ A) :
    (naivePointwiseProd φ₁ φ₂).toHom.app 1
        ((spmSphericalOver M).structureHom.toHom.app 1 f12Eps.{u}) =
      A.toSAlgebra.one := by
  let _ : CommMonoidWithZero A.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 A.toSAlgebra A.isComm
  have heps : (spmSphericalOver M).structureHom.toHom.app 1 f12Eps.{u} =
      SphericalElem.mk (MonoidWithZeroSmash.smashMk (-1 : SignType) (1 : M)) 1 :=
    spmSphericalStructureHom_eps M
  have h1 : φ₁.toHom.toObj1Hom ⟨(spmSphericalOver M).structureHom.toHom.app 1 f12Eps.{u}⟩ =
      spmSignHom A (-1) := SAlgebra.Obj1.ext (by
    exact congrArg (fun ψ : spmSAlgebraU.{u} ⟶ A.toSAlgebra ↦ ψ.toHom.app 1 f12Eps.{u})
      φ₁.map_structure)
  have h2 : φ₂.toHom.toObj1Hom ⟨(spmSphericalOver M).structureHom.toHom.app 1 f12Eps.{u}⟩ =
      spmSignHom A (-1) := SAlgebra.Obj1.ext (by
    exact congrArg (fun ψ : spmSAlgebraU.{u} ⟶ A.toSAlgebra ↦ ψ.toHom.app 1 f12Eps.{u})
      φ₂.map_structure)
  have hobj : (naivePointwiseProd φ₁ φ₂).toObj1Hom
      ⟨(spmSphericalOver M).structureHom.toHom.app 1 f12Eps.{u}⟩ = 1 := by
    rw [heps, naivePointwiseProd_obj1_apply, ← heps, h1, h2, ← map_mul,
      show (-1 : SignType) * -1 = 1 by decide, map_one]
  exact congrArg SAlgebra.Obj1.val hobj

/-- Obstruction to naive pointwise multiplication over $\mathbf{F}_{1^2}$: whenever $-1_A \neq 1_A$
in $A(1_+)$, the naive pointwise product of two $\mathbf{F}_{1^2}$-algebra morphisms evaluates
$\epsilon$ to $1_A \neq -1_A$ and thus fails to preserve the $\mathbf{F}_{1^2}$-structure. -/
theorem naivePointwise_eps_ne_neg_one {M : Type u} [CommMonoidWithZero M]
    {A : CommSAlgebraOver spmSAlgebraU.{u}}
    (hsign : A.structureHom.toHom.app 1 f12Eps.{u} ≠ A.toSAlgebra.one)
    (φ₁ φ₂ : spmSphericalOver M ⟶ A) :
    (naivePointwiseProd φ₁ φ₂).toHom.app 1
        ((spmSphericalOver M).structureHom.toHom.app 1 f12Eps.{u}) = A.toSAlgebra.one ∧
      (naivePointwiseProd φ₁ φ₂).toHom.app 1
        ((spmSphericalOver M).structureHom.toHom.app 1 f12Eps.{u}) ≠
        A.structureHom.toHom.app 1 f12Eps.{u} ∧
      (spmSphericalOver M).structureHom ≫ naivePointwiseProd φ₁ φ₂ ≠ A.structureHom := by
  have heq := naivePointwiseProd_eps φ₁ φ₂
  refine ⟨heq, heq.symm ▸ hsign.symm, fun hcomp ↦ ?_⟩
  have h1 := congrArg (fun ψ : spmSAlgebraU.{u} ⟶ A.toSAlgebra ↦ ψ.toHom.app 1 f12Eps.{u}) hcomp
  change (naivePointwiseProd φ₁ φ₂).toHom.app 1
      ((spmSphericalOver M).structureHom.toHom.app 1 f12Eps.{u}) =
    A.structureHom.toHom.app 1 f12Eps.{u} at h1
  exact hsign (h1.symm.trans heq)

private lemma emOverF12_eps_ne_one (R : Type u) [CommRing R] (h2 : (2 : R) ≠ 0) :
    (emOverF12 R).structureHom.toHom.app 1 f12Eps.{u} ≠ (emOverF12 R).toSAlgebra.one := by
  intro h
  have h0 := congrFun h 0
  change (f12ToEmHom R).toHom.app 1 f12Eps.{u} 0 = (1 : R) at h0
  rw [f12ToEmHom_eps] at h0
  have hsum : (1 : R) + 1 = 0 := neg_eq_iff_add_eq_zero.mp h0
  exact h2 ((one_add_one_eq_two (R := R)).symm.trans hsum)

/-- Instantiation of the naive pointwise obstruction on `emOverF12 R` whenever `(2 : R) ≠ 0`. -/
theorem naivePointwise_eps_ne_neg_one_em {M : Type u} [CommMonoidWithZero M]
    (R : Type u) [CommRing R] (h2 : (2 : R) ≠ 0) (φ₁ φ₂ : spmSphericalOver M ⟶ emOverF12 R) :
    (naivePointwiseProd φ₁ φ₂).toHom.app 1
        ((spmSphericalOver M).structureHom.toHom.app 1 f12Eps.{u}) = (emOverF12 R).toSAlgebra.one ∧
      (naivePointwiseProd φ₁ φ₂).toHom.app 1
        ((spmSphericalOver M).structureHom.toHom.app 1 f12Eps.{u}) ≠
        (emOverF12 R).structureHom.toHom.app 1 f12Eps.{u} ∧
      (spmSphericalOver M).structureHom ≫ naivePointwiseProd φ₁ φ₂ ≠
        (emOverF12 R).structureHom :=
  naivePointwise_eps_ne_neg_one (emOverF12_eps_ne_one R h2) φ₁ φ₂

/-- Concrete instantiation of the naive pointwise obstruction over $H\mathbf{Z}$. -/
theorem naivePointwise_eps_ne_neg_one_int {M : Type} [CommMonoidWithZero M]
    (φ₁ φ₂ : spmSphericalOver M ⟶ emOverF12 ℤ) :
    (naivePointwiseProd φ₁ φ₂).toHom.app 1
        ((spmSphericalOver M).structureHom.toHom.app 1 f12Eps.{0}) = (emOverF12 ℤ).toSAlgebra.one ∧
      (naivePointwiseProd φ₁ φ₂).toHom.app 1
        ((spmSphericalOver M).structureHom.toHom.app 1 f12Eps.{0}) ≠
        (emOverF12 ℤ).structureHom.toHom.app 1 f12Eps.{0} ∧
      (spmSphericalOver M).structureHom ≫ naivePointwiseProd φ₁ φ₂ ≠
        (emOverF12 ℤ).structureHom :=
  naivePointwise_eps_ne_neg_one_em ℤ (by decide) φ₁ φ₂

/-- Concrete instantiation of the naive pointwise obstruction over $H\mathbf{C}$. -/
theorem naivePointwise_eps_ne_neg_one_complex {M : Type} [CommMonoidWithZero M]
    (φ₁ φ₂ : spmSphericalOver M ⟶ emOverF12 ℂ) :
    (naivePointwiseProd φ₁ φ₂).toHom.app 1
        ((spmSphericalOver M).structureHom.toHom.app 1 f12Eps.{0}) = (emOverF12 ℂ).toSAlgebra.one ∧
      (naivePointwiseProd φ₁ φ₂).toHom.app 1
        ((spmSphericalOver M).structureHom.toHom.app 1 f12Eps.{0}) ≠
        (emOverF12 ℂ).structureHom.toHom.app 1 f12Eps.{0} ∧
      (spmSphericalOver M).structureHom ≫ naivePointwiseProd φ₁ φ₂ ≠
        (emOverF12 ℂ).structureHom :=
  naivePointwise_eps_ne_neg_one_em ℂ two_ne_zero φ₁ φ₂

/-- Non-vacuous witness of the naive pointwise obstruction over $H\mathbf{Z}$ on `SignType`. -/
theorem exists_naivePointwise_eps_ne_neg_one_int :
    ∃ φ₁ φ₂ : spmSphericalOver SignType ⟶ emOverF12 ℤ,
      (naivePointwiseProd φ₁ φ₂).toHom.app 1
          ((spmSphericalOver SignType).structureHom.toHom.app 1 f12Eps.{0}) =
        (emOverF12 ℤ).toSAlgebra.one ∧
      (spmSphericalOver SignType).structureHom ≫ naivePointwiseProd φ₁ φ₂ ≠
        (emOverF12 ℤ).structureHom := by
  let φ := (spmSphericalEmHomEquiv SignType ℤ).symm (SignType.castHom : SignType →*₀ ℤ)
  have h := naivePointwise_eps_ne_neg_one_int φ φ
  exact ⟨φ, φ, h.1, h.2.2⟩

/-- Non-vacuous witness of the naive pointwise obstruction over $H\mathbf{C}$ on `SignType`. -/
theorem exists_naivePointwise_eps_ne_neg_one_complex :
    ∃ φ₁ φ₂ : spmSphericalOver SignType ⟶ emOverF12 ℂ,
      (naivePointwiseProd φ₁ φ₂).toHom.app 1
          ((spmSphericalOver SignType).structureHom.toHom.app 1 f12Eps.{0}) =
        (emOverF12 ℂ).toSAlgebra.one ∧
      (spmSphericalOver SignType).structureHom ≫ naivePointwiseProd φ₁ φ₂ ≠
        (emOverF12 ℂ).structureHom := by
  let φ := (spmSphericalEmHomEquiv SignType ℂ).symm (SignType.castHom : SignType →*₀ ℂ)
  have h := naivePointwise_eps_ne_neg_one_complex φ φ
  exact ⟨φ, φ, h.1, h.2.2⟩

/-- Diagonal Hopf coproduct
$\Delta_M : \mathbf{F}_{1^2}[M] \longrightarrow \mathbf{F}_{1^2}[M] \otimes_{\mathbf{F}_{1^2}}
\mathbf{F}_{1^2}[M]$ induced by $m \mapsto m \wedge m$. -/
abbrev f12Coproduct (M : Type u) [CommMonoidWithZero M] :
    spmSphericalOver M ⟶ (spmSphericalOver M).tensor (spmSphericalOver M) :=
  spmSphericalCoproduct M

/-- The diagonal coproduct sends $\epsilon$ to $\epsilon \otimes 1$. -/
theorem f12Coproduct_map_eps (M : Type u) [CommMonoidWithZero M] :
    (f12Coproduct M).toHom.toHom.app 1
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (-1 : SignType) (1 : M))
          (0 : Fin 1).succ) =
      (CommSAlgebraOver.tensorInl (spmSphericalOver M) (spmSphericalOver M)).toHom.toHom.app 1
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (-1 : SignType) (1 : M))
          (0 : Fin 1).succ) := by
  have hcomp : (spmSphericalOver M).structureHom ≫ (f12Coproduct M).toHom =
      (spmSphericalOver M).structureHom ≫
        (CommSAlgebraOver.tensorInl (spmSphericalOver M) (spmSphericalOver M)).toHom :=
    (f12Coproduct M).map_structure.trans
      (CommSAlgebraOver.tensorInl (spmSphericalOver M) (spmSphericalOver M)).map_structure.symm
  have h1 := congrArg (fun ψ : spmSAlgebraU.{u} ⟶ _ ↦ ψ.toHom.app 1 f12Eps.{u}) hcomp
  change (f12Coproduct M).toHom.toHom.app 1
      ((spmSphericalStructureHom M).toHom.app 1 f12Eps.{u}) =
    (CommSAlgebraOver.tensorInl (spmSphericalOver M) (spmSphericalOver M)).toHom.toHom.app 1
      ((spmSphericalStructureHom M).toHom.app 1 f12Eps.{u}) at h1
  rwa [spmSphericalStructureHom_eps M] at h1

/-- The diagonal coproduct sends $\epsilon$ to $1 \otimes \epsilon$. -/
theorem f12Coproduct_map_eps_inr (M : Type u) [CommMonoidWithZero M] :
    (f12Coproduct M).toHom.toHom.app 1
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (-1 : SignType) (1 : M))
          (0 : Fin 1).succ) =
      (CommSAlgebraOver.tensorInr (spmSphericalOver M) (spmSphericalOver M)).toHom.toHom.app 1
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (-1 : SignType) (1 : M))
          (0 : Fin 1).succ) :=
  (f12Coproduct_map_eps M).trans (f12Tensor_eps_inl_eq_inr M M)

/-- The diagonal coproduct sends each spatial generator $m \in M$ to $m \otimes m$. -/
theorem f12Coproduct_map_gen (M : Type u) [CommMonoidWithZero M] (m : M) :
    (f12Coproduct M).toHom.toHom.app 1
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : SignType) m) (0 : Fin 1).succ) =
      ((spmSphericalOver M).tensor (spmSphericalOver M)).toSAlgebra.mul
        ((CommSAlgebraOver.tensorInl (spmSphericalOver M) (spmSphericalOver M)).toHom.toHom.app 1
          (SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : SignType) m) (0 : Fin 1).succ))
        ((CommSAlgebraOver.tensorInr (spmSphericalOver M) (spmSphericalOver M)).toHom.toHom.app 1
          (SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : SignType) m) (0 : Fin 1).succ)) := by
  let T := (spmSphericalOver M).tensor (spmSphericalOver M)
  let _ : CommMonoidWithZero T.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 T.toSAlgebra T.isComm
  have h1 : (f12Coproduct M).toHom.toHom.app 1
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : SignType) m) (0 : Fin 1).succ) =
      (spmSphericalTensorIso M M).inv.toHom.toHom.app 1
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : SignType)
          (MonoidWithZeroSmash.smashMk m m)) (0 : Fin 1).succ) := by
    change (spmSphericalTensorIso M M).inv.toHom.toHom.app 1
        ((spmSphericalMap (MonoidWithZeroSmash.diagHom M)).toHom.toHom.app 1
          (SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : SignType) m) (0 : Fin 1).succ)) = _
    rw [spmSphericalMap_app_mk, MonoidWithZeroSmash.diagHom_apply]
  let fL : M →*₀ T.toSAlgebra.Obj1 := spmSphericalHomEquiv M T (CommSAlgebraOver.tensorInl _ _)
  let fR : M →*₀ T.toSAlgebra.Obj1 := spmSphericalHomEquiv M T (CommSAlgebraOver.tensorInr _ _)
  have h2 : (spmSphericalTensorIso M M).inv =
      (spmSphericalHomEquiv (MonoidWithZeroSmash M M) T).symm
        (MonoidWithZeroSmash.liftHom fL fR) := by
    apply (spmSphericalHomEquiv (MonoidWithZeroSmash M M) T).injective
    rw [Equiv.apply_symm_apply]
    apply (MonoidWithZeroSmash.liftHomEquiv M M T.toSAlgebra.Obj1).injective
    rw [MonoidWithZeroSmash.liftHomEquiv_apply, MonoidWithZeroSmash.liftHomEquiv_apply]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [MonoidWithZeroSmash.liftHom_comp_smashInl, ← spmSphericalHomEquiv_comp_left,
        ← tensorInl_comp_spmSphericalTensorIso_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    · dsimp only
      rw [MonoidWithZeroSmash.liftHom_comp_smashInr, ← spmSphericalHomEquiv_comp_left,
        ← tensorInr_comp_spmSphericalTensorIso_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
  rw [h1, h2]
  have heval := spmSphericalHomEquiv_symm_app_mk (MonoidWithZeroSmash.liftHom fL fR)
    (1 : SignType) (MonoidWithZeroSmash.smashMk m m) (0 : Fin 1).succ
  rw [heval, show (0 : Fin 1).succ = (1 : Fin 2) from rfl, SegalGammaOp.elemMap_one_eq_id,
    T.toSAlgebra.map_id, map_one, MonoidWithZeroSmash.liftHom_smashMk]
  change T.toSAlgebra.mul T.toSAlgebra.one (T.toSAlgebra.mul (fL m).val (fR m).val) = _
  have hone := T.toSAlgebra.one_mul (T.toSAlgebra.mul (fL m).val (fR m).val)
  rw [SegalGammaOp.smashLeftUnitor_mk_one] at hone
  exact (T.toSAlgebra.map_id 1 _).symm.trans hone

/-- The set of $A$-rational points $X(A) = \mathrm{Hom}_{\mathbf{F}_{1^2}}(\mathbf{F}_{1^2}[M],
A)$ of a spherical $\mathbf{F}_{1^2}$-algebra $\mathbf{F}_{1^2}[M]$. -/
abbrev f12Points (M : Type u) [CommMonoidWithZero M]
    (A : CommSAlgebraOver spmSAlgebraU.{u}) : Type u :=
  spmSphericalOver M ⟶ A

/-- Commutative semigroup structure on `spmSphericalOver M ⟶ A` under the convolution product
$\phi_1 \ast \phi_2 = (\phi_1 \otimes \phi_2) \circ \Delta$ for any `[CommMonoidWithZero M]`. -/
scoped instance instCommSemigroupF12Points (M : Type u) [CommMonoidWithZero M]
    (A : CommSAlgebraOver spmSAlgebraU.{u}) :
    CommSemigroup (spmSphericalOver M ⟶ A) :=
  spmPointConvCommSemigroup M A

/-- Scoped `NoZeroDivisors` lift along `ULift` so all `ULift`-wrapped paper coordinate monoids
($T^{\mathbb{Z}_{\ge 0}}$, $T^{\mathbb{Z}_{\le 0}}$, $T^{\mathbb{Z}}$,
$T^{\mathbb{Z}[1/p]_{\ge 0}}$) synthesize `instCommMonoidF12Points`. -/
scoped instance instNoZeroDivisorsULift {α : Type*} [Mul α] [Zero α] [NoZeroDivisors α] :
    NoZeroDivisors (ULift.{u} α) :=
  Equiv.ulift.injective.noZeroDivisors ULift.down rfl (fun _ _ ↦ rfl)

/-- Commutative monoid structure on `spmSphericalOver M ⟶ A` under `[Nontrivial M]` and
`[NoZeroDivisors M]`. -/
scoped instance instCommMonoidF12Points (M : Type u) [CommMonoidWithZero M]
    [Nontrivial M] [NoZeroDivisors M] (A : CommSAlgebraOver spmSAlgebraU.{u}) :
    CommMonoid (spmSphericalOver M ⟶ A) :=
  spmPointConvCommMonoid M A

/-- Sanity witness confirming `instCommMonoidF12Points` synthesizes on `ULift`-wrapped
`WithZero (Multiplicative ℕ)`. -/
theorem instCommMonoidF12Points_ulift_nat_synthesizes
    (A : CommSAlgebraOver spmSAlgebraU.{u}) :
    Nonempty (CommMonoid (f12Points (ULift.{u} (WithZero (Multiplicative ℕ))) A)) :=
  ⟨inferInstance⟩

/-- Commutative group structure on `spmSphericalOver M ⟶ A` when $M$ is a `CommGroupWithZero`. -/
scoped instance instCommGroupF12Points (M : Type u) [CommGroupWithZero M]
    (A : CommSAlgebraOver spmSAlgebraU.{u}) :
    CommGroup (spmSphericalOver M ⟶ A) :=
  spmPointConvCommGroup M A

/-- Unfolding identity identifying convolution multiplication on `f12Points M A` with
`(\phi_1 \otimes \phi_2) \circ \Delta_M`. -/
theorem f12ConvMul_def (M : Type u) [CommMonoidWithZero M]
    (A : CommSAlgebraOver spmSAlgebraU.{u}) (φ₁ φ₂ : f12Points M A) :
    φ₁ * φ₂ = f12Coproduct M ≫
      (CommSAlgebraOver.tensorHomEquiv (spmSphericalOver M) (spmSphericalOver M) A).symm
        (φ₁, φ₂) :=
  rfl

/-- The convolution product $\phi_1 \ast \phi_2$ preserves the canonical sign $\epsilon$. -/
theorem f12ConvMul_eps (M : Type u) [CommMonoidWithZero M]
    (A : CommSAlgebraOver spmSAlgebraU.{u}) (φ₁ φ₂ : f12Points M A) :
    (φ₁ * φ₂).toHom.toHom.app 1
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (-1 : SignType) (1 : M))
          (0 : Fin 1).succ) =
      A.structureHom.toHom.app 1 f12Eps.{u} := by
  have h := congrArg (fun ψ : spmSAlgebraU.{u} ⟶ A.toSAlgebra ↦ ψ.toHom.app 1 f12Eps.{u})
    (φ₁ * φ₂).map_structure
  change (φ₁ * φ₂).toHom.toHom.app 1
      ((spmSphericalStructureHom M).toHom.app 1 f12Eps.{u}) =
    A.structureHom.toHom.app 1 f12Eps.{u} at h
  rwa [spmSphericalStructureHom_eps M] at h

/-- On an Eilenberg--MacLane target `emOverF12 R`, convolution multiplication preserves $-1_R$ at
$\epsilon$. -/
theorem f12ConvMul_eps_em (M : Type u) [CommMonoidWithZero M] (R : Type u) [CommRing R]
    (φ₁ φ₂ : f12Points M (emOverF12 R)) :
    (φ₁ * φ₂).toHom.toHom.app 1
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (-1 : SignType) (1 : M))
          (0 : Fin 1).succ) =
      fun _ ↦ (-1 : R) :=
  (f12ConvMul_eps M (emOverF12 R) φ₁ φ₂).trans (f12ToEmHom_eps R)

/-- On spatial generators $m \in M$, the convolution product multiplies values in $A(1_+)$:
$(\phi_1 \ast \phi_2)(m) = \phi_1(m) \phi_2(m)$. -/
theorem f12ConvMul_gen (M : Type u) [CommMonoidWithZero M]
    (A : CommSAlgebraOver spmSAlgebraU.{u}) (φ₁ φ₂ : f12Points M A) (m : M) :
    (φ₁ * φ₂).toHom.toHom.app 1
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : SignType) m) (0 : Fin 1).succ) =
      A.toSAlgebra.mul
        (φ₁.toHom.toHom.app 1
          (SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : SignType) m) (0 : Fin 1).succ))
        (φ₂.toHom.toHom.app 1
          (SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : SignType) m) (0 : Fin 1).succ)) :=
  congrArg SAlgebra.Obj1.val (spmPointConvMul_homEquiv M A φ₁ φ₂ m)

/-- Under `spmSphericalHomEquiv`, convolution multiplication on `f12Points M A` acts pointwise on
`M →*₀ A(1_+)`. -/
@[scoped simp, scoped grind =] theorem f12ConvMul_homEquiv (M : Type u) [CommMonoidWithZero M]
    (A : CommSAlgebraOver spmSAlgebraU.{u}) (φ₁ φ₂ : f12Points M A) (m : M) :
    spmSphericalHomEquiv M A (φ₁ * φ₂) m =
      spmSphericalHomEquiv M A φ₁ m * spmSphericalHomEquiv M A φ₂ m :=
  spmPointConvMul_homEquiv M A φ₁ φ₂ m

/-- Under `[Nontrivial M] [NoZeroDivisors M]`, the convolution identity maps every $m \neq 0$ to
$1 \in A(1_+)$. -/
@[scoped simp, scoped grind =] theorem f12ConvOne_homEquiv (M : Type u) [CommMonoidWithZero M]
    [Nontrivial M] [NoZeroDivisors M] (A : CommSAlgebraOver spmSAlgebraU.{u}) {m : M}
    (hm : m ≠ 0) :
    spmSphericalHomEquiv M A (1 : f12Points M A) m = 1 :=
  spmPointConvOne_homEquiv_of_ne_zero M A hm

/-- Under `[CommGroupWithZero M]`, the convolution inverse maps $m$ to $\phi(m^{-1})$ in
$A(1_+)$. -/
@[scoped simp, scoped grind =] theorem f12ConvInv_homEquiv (M : Type u) [CommGroupWithZero M]
    (A : CommSAlgebraOver spmSAlgebraU.{u}) (φ : f12Points M A) (m : M) :
    spmSphericalHomEquiv M A φ⁻¹ m = spmSphericalHomEquiv M A φ m⁻¹ := by
  let _ : CommMonoidWithZero A.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 A.toSAlgebra A.isComm
  by_cases hm : m = 0
  · subst hm; simp
  · have h1 : spmSphericalHomEquiv M A φ⁻¹ m * spmSphericalHomEquiv M A φ m = 1 := by
      rw [← f12ConvMul_homEquiv, inv_mul_cancel, f12ConvOne_homEquiv M A hm]
    have h2 : spmSphericalHomEquiv M A φ m * spmSphericalHomEquiv M A φ m⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hm, map_one]
    calc spmSphericalHomEquiv M A φ⁻¹ m
        = spmSphericalHomEquiv M A φ⁻¹ m * 1 := (mul_one _).symm
      _ = spmSphericalHomEquiv M A φ⁻¹ m *
            (spmSphericalHomEquiv M A φ m * spmSphericalHomEquiv M A φ m⁻¹) := by rw [h2]
      _ = (spmSphericalHomEquiv M A φ⁻¹ m * spmSphericalHomEquiv M A φ m) *
            spmSphericalHomEquiv M A φ m⁻¹ := (mul_assoc _ _ _).symm
      _ = spmSphericalHomEquiv M A φ m⁻¹ := by rw [h1, one_mul]

/-- Under `spmSphericalEmHomEquiv`, convolution multiplication on `f12Points M (emOverF12 R)` acts
pointwise on `M →*₀ R`. -/
@[scoped grind =] theorem f12ConvMul_emHomEquiv (M R : Type u) [CommMonoidWithZero M] [CommRing R]
    (φ₁ φ₂ : f12Points M (emOverF12 R)) (m : M) :
    spmSphericalEmHomEquiv M R (φ₁ * φ₂) m =
      spmSphericalEmHomEquiv M R φ₁ m * spmSphericalEmHomEquiv M R φ₂ m := by
  rw [spmSphericalEmHomEquiv_apply, f12ConvMul_homEquiv]
  exact (emObj1Equiv R).map_mul
    (spmSphericalHomEquiv M (emCommSAlgebraOverSpm R) φ₁ m)
    (spmSphericalHomEquiv M (emCommSAlgebraOverSpm R) φ₂ m)

/-- Under `[Nontrivial M] [NoZeroDivisors M]`, the convolution identity sends every $m \neq 0$
to $1 \in R$. -/
@[scoped grind =] theorem f12ConvOne_emHomEquiv (M R : Type u) [CommMonoidWithZero M]
    [Nontrivial M] [NoZeroDivisors M] [CommRing R] {m : M} (hm : m ≠ 0) :
    spmSphericalEmHomEquiv M R (1 : f12Points M (emOverF12 R)) m = 1 := by
  change spmSphericalEmHomEquiv M R (spmPointConvOne M (emOverF12 R)) m = 1
  rw [spmSphericalEmHomEquiv_apply, spmPointConvOne_homEquiv_of_ne_zero _ _ hm]
  exact (emObj1Equiv R).map_one

/-- Under `[CommGroupWithZero M]`, the convolution inverse sends $m$ to $\phi(m^{-1})$. -/
@[scoped grind =] theorem f12ConvInv_emHomEquiv (M R : Type u) [CommGroupWithZero M] [CommRing R]
    (φ : f12Points M (emOverF12 R)) (m : M) :
    spmSphericalEmHomEquiv M R φ⁻¹ m = spmSphericalEmHomEquiv M R φ m⁻¹ := by
  rw [spmSphericalEmHomEquiv_apply, f12ConvInv_homEquiv]
  rfl

/-! ### 4. Counterexamples to the unguarded convolution monoid claim -/

/-- The minimal $3$-element commutative monoid with zero $\{0, 1, \eta\}$ satisfying $\eta^2 = 0$,
witnessing failure of `NoZeroDivisors` in a nontrivial monoid with zero. -/
inductive NilThree : Type
  /-- Absorbing zero element. -/
  | zero : NilThree
  /-- Multiplicative identity element. -/
  | one : NilThree
  /-- Nilpotent element satisfying `nil * nil = zero`. -/
  | nil : NilThree

namespace NilThree

/-- Decidable equality on `NilThree`. -/
instance instDecidableEq : DecidableEq NilThree
  | zero, zero => isTrue rfl
  | one, one => isTrue rfl
  | nil, nil => isTrue rfl
  | zero, one | zero, nil | one, zero | one, nil | nil, zero | nil, one =>
    isFalse fun h ↦ nomatch h

/-- Zero element of `NilThree`. -/
instance instZero : Zero NilThree := ⟨zero⟩

/-- Identity element of `NilThree`. -/
instance instOne : One NilThree := ⟨one⟩

/-- Multiplication instance on `NilThree` with `nil * nil = zero`. -/
instance instMul : Mul NilThree where
  mul
    | zero, _ | _, zero => zero
    | one, x | x, one => x
    | nil, nil => zero

/-- Commutative monoid with zero structure on `NilThree`. -/
instance instCommMonoidWithZero : CommMonoidWithZero NilThree where
  zero_mul x := by cases x <;> rfl
  mul_zero x := by cases x <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl

/-- `NilThree` is nontrivial (`1 ≠ 0`). -/
instance instNontrivial : Nontrivial NilThree := ⟨⟨one, zero, fun h ↦ nomatch h⟩⟩

/-- The nilpotent generator `NilThree.nil` squares to `0`. -/
@[simp, grind =] theorem nil_mul_nil : nil * nil = (0 : NilThree) := by rfl

/-- The nilpotent generator `NilThree.nil` is nonzero. -/
@[simp] theorem nil_ne_zero : nil ≠ (0 : NilThree) := fun h ↦ nomatch h

end NilThree

/-- `NilThree` fails `NoZeroDivisors` because `nil ≠ 0` yet `nil * nil = 0`. -/
theorem not_noZeroDivisors_nilThree : ¬ NoZeroDivisors NilThree := fun _ ↦ by
  rcases eq_zero_or_eq_zero_of_mul_eq_zero NilThree.nil_mul_nil with h | h <;>
    exact NilThree.nil_ne_zero h

private def nilThreeZModFourZeroHom : NilThree →*₀ ZMod 4 where
  toFun
    | .zero => 0
    | .one => 1
    | .nil => 0
  map_zero' := rfl
  map_one' := rfl
  map_mul' x y := by cases x <;> cases y <;> decide

private def nilThreeZModFourTwoHom : NilThree →*₀ ZMod 4 where
  toFun
    | .zero => 0
    | .one => 1
    | .nil => 2
  map_zero' := rfl
  map_one' := rfl
  map_mul' x y := by cases x <;> cases y <;> decide

/-- Explicit `ZMod 4`-point of $\mathbf{F}_{1^2}[\mathrm{NilThree}]$ sending `nil ↦ 0`. -/
def nilThreeZeroPoint : f12Points NilThree (emOverF12 (ZMod 4)) :=
  (spmSphericalEmHomEquiv NilThree (ZMod 4)).symm nilThreeZModFourZeroHom

/-- Explicit `ZMod 4`-point of $\mathbf{F}_{1^2}[\mathrm{NilThree}]$ sending `nil ↦ 2`. -/
def nilThreeTwoPoint : f12Points NilThree (emOverF12 (ZMod 4)) :=
  (spmSphericalEmHomEquiv NilThree (ZMod 4)).symm nilThreeZModFourTwoHom

/-- The two explicit `ZMod 4`-points `nilThreeZeroPoint` and `nilThreeTwoPoint` are distinct, so
`f12Points NilThree (emOverF12 (ZMod 4))` has at least two elements. -/
theorem nilThreeZeroPoint_ne_twoPoint : nilThreeZeroPoint ≠ nilThreeTwoPoint := by
  intro h
  have hval := congrArg (fun φ ↦ spmSphericalEmHomEquiv NilThree (ZMod 4) φ .nil) h
  change spmSphericalEmHomEquiv NilThree (ZMod 4)
      ((spmSphericalEmHomEquiv NilThree (ZMod 4)).symm nilThreeZModFourZeroHom) .nil =
    spmSphericalEmHomEquiv NilThree (ZMod 4)
      ((spmSphericalEmHomEquiv NilThree (ZMod 4)).symm nilThreeZModFourTwoHom) .nil at hval
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hval
  exact (by decide : (0 : ZMod 4) ≠ 2) hval

/-- Sharpness counterexample over $\mathbf{Z}/4\mathbf{Z}$: `NilThree` is nontrivial and
`f12Points NilThree (emOverF12 (ZMod 4))` is nonempty (having distinct points `nil ↦ 0` and
`nil ↦ 2`), yet admits no left (hence no two-sided) identity under convolution `spmPointConvMul`. -/
theorem not_exists_leftId_nilThree_zmodFour :
    ¬ ∃ e : spmSphericalOver NilThree ⟶ emCommSAlgebraOverSpm (ZMod 4),
      ∀ φ : spmSphericalOver NilThree ⟶ emCommSAlgebraOverSpm (ZMod 4),
        spmPointConvMul NilThree (emCommSAlgebraOverSpm (ZMod 4)) e φ = φ := by
  rintro ⟨e, he⟩
  have hconv := congrArg (fun ψ ↦ spmSphericalEmHomEquiv NilThree (ZMod 4) ψ .nil)
    (he nilThreeTwoPoint)
  change spmSphericalEmHomEquiv NilThree (ZMod 4) (e * nilThreeTwoPoint) .nil =
    spmSphericalEmHomEquiv NilThree (ZMod 4) nilThreeTwoPoint .nil at hconv
  rw [f12ConvMul_emHomEquiv] at hconv
  have htwo : spmSphericalEmHomEquiv NilThree (ZMod 4) nilThreeTwoPoint .nil = 2 := by
    change spmSphericalEmHomEquiv NilThree (ZMod 4)
      ((spmSphericalEmHomEquiv NilThree (ZMod 4)).symm nilThreeZModFourTwoHom) .nil = 2
    rw [Equiv.apply_symm_apply]
    rfl
  rw [htwo] at hconv
  let g := spmSphericalEmHomEquiv NilThree (ZMod 4) e
  have hsq : g .nil * g .nil = 0 := by
    rw [← g.map_mul, NilThree.nil_mul_nil, g.map_zero]
  have hkill : ∀ x : ZMod 4, x * x = 0 → x * 2 ≠ 2 := by decide
  exact hkill (g .nil) hsq hconv

/-- Explicit nonemptiness of `f12Points (ZMod 2 × ZMod 2) (emOverF12 ℤ)` exhibiting two distinct
integral points via the two coordinate projections. -/
theorem nonempty_f12Points_zmodTwoProd_int :
    ∃ φ₁ φ₂ : f12Points (ZMod 2 × ZMod 2) (emOverF12 ℤ), φ₁ ≠ φ₂ := by
  have hmul : ∀ x y : ZMod 2,
      (if x * y = 0 then (0 : ℤ) else 1) = (if x = 0 then 0 else 1) * (if y = 0 then 0 else 1) := by
    decide
  let f₁ : (ZMod 2 × ZMod 2) →*₀ ℤ :=
    { toFun := fun p ↦ if p.1 = 0 then 0 else 1
      map_zero' := rfl
      map_one' := by decide
      map_mul' := fun a b ↦ hmul a.1 b.1 }
  let f₂ : (ZMod 2 × ZMod 2) →*₀ ℤ :=
    { toFun := fun p ↦ if p.2 = 0 then 0 else 1
      map_zero' := rfl
      map_one' := by decide
      map_mul' := fun a b ↦ hmul a.2 b.2 }
  refine ⟨(spmSphericalEmHomEquiv _ ℤ).symm f₁, (spmSphericalEmHomEquiv _ ℤ).symm f₂, fun h ↦ ?_⟩
  have hval := congrArg (fun ψ ↦ spmSphericalEmHomEquiv _ ℤ ψ (1, 0)) h
  change spmSphericalEmHomEquiv _ ℤ ((spmSphericalEmHomEquiv _ ℤ).symm f₁) (1, 0) =
    spmSphericalEmHomEquiv _ ℤ ((spmSphericalEmHomEquiv _ ℤ).symm f₂) (1, 0) at hval
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hval
  exact (by decide : (1 : ℤ) ≠ 0) hval

/-- Sharpness counterexample over the integral domain target `emCommSAlgebraOverSpm ℤ`
(`NoZeroDivisors` necessary): on `M = ZMod 2 × ZMod 2`, convolution admits no two-sided
identity. -/
theorem not_exists_twoSided_id_zmodTwoProd :
    ¬ ∃ e : spmSphericalOver (ZMod 2 × ZMod 2) ⟶ emCommSAlgebraOverSpm ℤ,
      ∀ φ : spmSphericalOver (ZMod 2 × ZMod 2) ⟶ emCommSAlgebraOverSpm ℤ,
        spmPointConvMul (ZMod 2 × ZMod 2) (emCommSAlgebraOverSpm ℤ) e φ = φ :=
  SegalGammaSet.not_exists_twoSided_id_zmodTwoProd

/-- On `M = PUnit` over `emCommSAlgebraOverSpm ℤ`, the point type is empty (`0 = 1` in `PUnit`
versus `0 ≠ 1` in `ℤ`). -/
theorem isEmpty_f12Points_punit_int : IsEmpty (f12Points PUnit.{1} (emOverF12 ℤ)) :=
  ⟨fun e ↦ by
    let g := spmSphericalEmHomEquiv PUnit.{1} ℤ e
    exact zero_ne_one ((g.map_zero.symm.trans (congrArg g (rfl : (0 : PUnit.{1}) = 1))).trans
      g.map_one)⟩

/-- Sharpness counterexample (`Nontrivial` necessary): on `M = PUnit` over
`emCommSAlgebraOverSpm ℤ`, no two-sided convolution identity exists. -/
theorem not_exists_twoSided_id_punit :
    ¬ ∃ e : spmSphericalOver PUnit.{1} ⟶ emCommSAlgebraOverSpm ℤ,
      ∀ φ : spmSphericalOver PUnit.{1} ⟶ emCommSAlgebraOverSpm ℤ,
        spmPointConvMul PUnit.{1} (emCommSAlgebraOverSpm ℤ) e φ = φ :=
  SegalGammaSet.not_exists_twoSided_id_punit

end Papers.arxiv_2609_00299

end
