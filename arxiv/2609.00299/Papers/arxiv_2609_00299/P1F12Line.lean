module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alain Connes and Caterina Consani, "The Absolute Twistor Line and the Geometry of
\overline{\mathrm{Spec}\,\mathbf{Z}}", arXiv:2609.00299 (2026-08-31),
https://arxiv.org/abs/2609.00299. Original paper copyright (c) 2026 Alain Connes and Caterina
Consani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2609_00299.P1SpaceSheaf
public import Papers.arxiv_2609_00299.SphericalHopf
public import Mathlib.Algebra.GroupWithZero.ULift
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# The Absolute Projective Line $\mathbb{P}^1_{\mathbf{F}_{1^2}}$ and its Field Points

This module constructs the structure sheaf $\mathcal{O}_X$ of $\mathbb{P}^1_{\mathbf{F}_{1^2}}$
from Section 3 of Alain Connes and Caterina Consani,
*The Absolute Twistor Line and the Geometry of $\overline{\mathrm{Spec}\,\mathbf{Z}}$*, proves
that its global sections reduce canonically to $\mathbf{F}_{1^2}$, and establishes the canonical
identification $\mathbb{P}^1_{\mathbf{F}_{1^2}}(K) \cong \mathbb{P}^1(K)$ for every field $K$.

## Main declarations

- `Papers.arxiv_2609_00299.ZGe0Mon`, `Papers.arxiv_2609_00299.ZLe0Mon`,
  `Papers.arxiv_2609_00299.ZIntMon`, `Papers.arxiv_2609_00299.coordTPlus`,
  `Papers.arxiv_2609_00299.coordTMinus`, `Papers.arxiv_2609_00299.coordTGen`: the coordinate
  monoids with zero $T^{\mathbb{Z}_{\ge 0}} \cup \{0\}$, $T^{\mathbb{Z}_{\le 0}} \cup \{0\}$, and
  $T^{\mathbb{Z}} \cup \{0\}$, together with their inclusions `zGe0ToZ`, `zLe0ToZ` and universal
  properties `zGe0HomEquiv`, `zIntHomEquiv`.
- `Papers.arxiv_2609_00299.p1AlgPlus`, `Papers.arxiv_2609_00299.p1AlgMinus`,
  `Papers.arxiv_2609_00299.p1AlgGeneric`, `Papers.arxiv_2609_00299.p1RhoPlus`,
  `Papers.arxiv_2609_00299.p1RhoMinus`, `Papers.arxiv_2609_00299.p1AlgTop`,
  `Papers.arxiv_2609_00299.p1StructurePresheaf`, `Papers.arxiv_2609_00299.p1StructureSheaf`,
  `Papers.arxiv_2609_00299.p1AlgTopIsoF12`: the structure sheaf $\mathcal{O}_X$ of
  $\mathbb{P}^1_{\mathbf{F}_{1^2}}$ and global sections $\mathcal{O}_X(\mathbb{P}^1) \cong
  \mathbf{F}_{1^2}$.
- `Papers.arxiv_2609_00299.P1F12Points`, `Papers.arxiv_2609_00299.p1F12PointsLift`,
  `Papers.arxiv_2609_00299.p1F12Points_ind`, `Papers.arxiv_2609_00299.P1AffineOpen`,
  `Papers.arxiv_2609_00299.p1AffinePointsFunctor`, `Papers.arxiv_2609_00299.p1F12PointsCocone`,
  `Papers.arxiv_2609_00299.isColimitP1F12PointsCocone`,
  `Papers.arxiv_2609_00299.p1F12PointsEquivColimit`,
  `Papers.arxiv_2609_00299.p1F12PointsEquivOnePoint`,
  `Papers.arxiv_2609_00299.p1F12PointsEquivProjLine`: Proposition 3.1 (`CC.tex:546-574`),
  realizing $\mathbb{P}^1_{\mathbf{F}_{1^2}}(K)$ as the categorical colimit
  $\varinjlim_{U \text{ affine}} \mathrm{Hom}_{\mathbf{F}_{1^2}}(\mathcal{O}_X(U), HK)$ and
  identifying it canonically with `OnePoint K` and `Projectivization K (Fin 2 → K)`.

## Source correspondence

Citing `CC.tex` (`arXiv:2609.00299`, Section 3):
- Structure sheaf $\mathcal{O}_X$:
  `Papers.arxiv_2609_00299.ZGe0Mon`, `Papers.arxiv_2609_00299.ZLe0Mon`,
  `Papers.arxiv_2609_00299.ZIntMon`, `Papers.arxiv_2609_00299.p1AlgPlus`,
  `Papers.arxiv_2609_00299.p1AlgMinus`, `Papers.arxiv_2609_00299.p1AlgGeneric`,
  `Papers.arxiv_2609_00299.p1RhoPlus`, `Papers.arxiv_2609_00299.p1RhoMinus`,
  `Papers.arxiv_2609_00299.p1AlgTop`, `Papers.arxiv_2609_00299.p1AlgTopIsoF12`,
  `Papers.arxiv_2609_00299.p1StructureSheaf`.
- Proposition 3.1 (`CC.tex:546-574`): `Papers.arxiv_2609_00299.P1F12Points`,
  `Papers.arxiv_2609_00299.P1AffineOpen`,
  `Papers.arxiv_2609_00299.p1AffinePointsFunctor`,
  `Papers.arxiv_2609_00299.p1F12PointsCocone`,
  `Papers.arxiv_2609_00299.isColimitP1F12PointsCocone`,
  `Papers.arxiv_2609_00299.p1F12PointsEquivColimit`,
  `Papers.arxiv_2609_00299.p1F12PointsEquivOnePoint`,
  `Papers.arxiv_2609_00299.p1F12PointsEquivProjLine`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_00299

open CategoryTheory TopologicalSpace SegalGammaSet
open scoped OnePoint

universe u

/-! ### 1. Coordinate monoids $T^{\mathbb{Z}_{\ge 0}}$, $T^{\mathbb{Z}_{\le 0}}$, $T^{\mathbb{Z}}$
-/

/-- The coordinate monoid with zero $T^{\mathbb{Z}_{\ge 0}} \cup \{0\}$, lifted to universe `u`. -/
abbrev ZGe0Mon : Type u := ULift.{u} (WithZero (Multiplicative ℕ))

/-- The coordinate monoid with zero $T^{\mathbb{Z}_{\le 0}} \cup \{0\}$ (with generator
$S = T^{-1}$), lifted to universe `u`. -/
abbrev ZLe0Mon : Type u := ULift.{u} (WithZero (Multiplicative ℕ))

/-- The Laurent coordinate group with zero $T^{\mathbb{Z}} \cup \{0\}$, lifted to universe `u`. -/
abbrev ZIntMon : Type u := ULift.{u} (WithZero (Multiplicative ℤ))

/-- The generator $T \in T^{\mathbb{Z}_{\ge 0}} \cup \{0\}$. -/
@[expose] def coordTPlus : ZGe0Mon.{u} := ULift.up (WithZero.exp (1 : ℕ))

/-- Unfolding identity for `coordTPlus`. -/
theorem coordTPlus_def : coordTPlus.{u} = ULift.up (WithZero.exp (1 : ℕ)) := by rfl

/-- The generator $S = T^{-1} \in T^{\mathbb{Z}_{\le 0}} \cup \{0\}$. -/
@[expose] def coordTMinus : ZLe0Mon.{u} := ULift.up (WithZero.exp (1 : ℕ))

/-- Unfolding identity for `coordTMinus`. -/
theorem coordTMinus_def : coordTMinus.{u} = ULift.up (WithZero.exp (1 : ℕ)) := by rfl

/-- The generator $T \in T^{\mathbb{Z}} \cup \{0\}$. -/
@[expose] def coordTGen : ZIntMon.{u} := ULift.up (WithZero.exp (1 : ℤ))

/-- Unfolding identity for `coordTGen`. -/
theorem coordTGen_def : coordTGen.{u} = ULift.up (WithZero.exp (1 : ℤ)) := by rfl

@[simp] theorem coordTPlus_ne_zero : coordTPlus.{u} ≠ 0 := by
  intro h
  exact WithZero.exp_ne_zero (congrArg ULift.down h)

@[simp] theorem coordTMinus_ne_zero : coordTMinus.{u} ≠ 0 := by
  intro h
  exact WithZero.exp_ne_zero (congrArg ULift.down h)

@[simp] theorem coordTGen_ne_zero : coordTGen.{u} ≠ 0 := by
  intro h
  exact WithZero.exp_ne_zero (congrArg ULift.down h)

/-- Canonical inclusion $T^{\mathbb{Z}_{\ge 0}} \cup \{0\} \hookrightarrow T^{\mathbb{Z}} \cup
\{0\}$ sending $T^n \mapsto T^n$. -/
@[expose] def zGe0ToZ : ZGe0Mon.{u} →*₀ ZIntMon.{u} where
  toFun x := ULift.up (WithZero.map'
    { toFun := fun a ↦ Multiplicative.ofAdd ((Multiplicative.toAdd a : ℕ) : ℤ)
      map_one' := rfl
      map_mul' := fun a b ↦ by
        have hadd :
            Multiplicative.toAdd (a * b) = Multiplicative.toAdd a + Multiplicative.toAdd b := rfl
        change Multiplicative.ofAdd ((Multiplicative.toAdd (a * b) : ℕ) : ℤ) =
          Multiplicative.ofAdd
            (((Multiplicative.toAdd a : ℕ) : ℤ) + ((Multiplicative.toAdd b : ℕ) : ℤ))
        rw [hadd, Nat.cast_add] } x.down)
  map_zero' := rfl
  map_one' := by
    apply ULift.ext
    change WithZero.map' _ (1 : WithZero (Multiplicative ℕ)) = 1
    exact map_one _
  map_mul' x y := by
    apply ULift.ext
    exact map_mul _ x.down y.down

/-- Canonical inclusion $T^{\mathbb{Z}_{\le 0}} \cup \{0\} \hookrightarrow T^{\mathbb{Z}} \cup
\{0\}$ sending $S^n = T^{-n} \mapsto T^{-n}$. -/
@[expose] def zLe0ToZ : ZLe0Mon.{u} →*₀ ZIntMon.{u} where
  toFun x := ULift.up (WithZero.map'
    { toFun := fun a ↦ Multiplicative.ofAdd (-((Multiplicative.toAdd a : ℕ) : ℤ))
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have hadd :
            Multiplicative.toAdd (a * b) = Multiplicative.toAdd a + Multiplicative.toAdd b := rfl
        change Multiplicative.ofAdd (-((Multiplicative.toAdd (a * b) : ℕ) : ℤ)) =
          Multiplicative.ofAdd
            (-((Multiplicative.toAdd a : ℕ) : ℤ) + -((Multiplicative.toAdd b : ℕ) : ℤ))
        rw [hadd, Nat.cast_add, neg_add] } x.down)
  map_zero' := rfl
  map_one' := by
    apply ULift.ext
    change WithZero.map' _ (1 : WithZero (Multiplicative ℕ)) = 1
    exact map_one _
  map_mul' x y := by
    apply ULift.ext
    exact map_mul _ x.down y.down

@[simp, grind =] theorem zGe0ToZ_exp (n : ℕ) :
    zGe0ToZ.{u} (ULift.up (WithZero.exp n)) = ULift.up (WithZero.exp (n : ℤ)) := by
  rfl

@[simp, grind =] theorem zLe0ToZ_exp (n : ℕ) :
    zLe0ToZ.{u} (ULift.up (WithZero.exp n)) = ULift.up (WithZero.exp (-(n : ℤ))) := by
  rfl

@[simp, grind =] theorem zGe0ToZ_coordTPlus :
    zGe0ToZ.{u} coordTPlus.{u} = coordTGen.{u} := by
  rfl

@[simp, grind =] theorem zLe0ToZ_coordTMinus :
    zLe0ToZ.{u} coordTMinus.{u} = coordTGen.{u}⁻¹ := by
  apply ULift.ext
  change WithZero.exp (-1 : ℤ) = (WithZero.exp (1 : ℤ))⁻¹
  rw [WithZero.exp_eq_coe_ofAdd, WithZero.exp_eq_coe_ofAdd, ← WithZero.coe_inv]
  rfl

@[simp] theorem zGe0ToZ_apply_coe (a : Multiplicative ℕ) :
    zGe0ToZ.{u} (ULift.up (a : WithZero (Multiplicative ℕ))) =
      ULift.up (((Multiplicative.ofAdd ((Multiplicative.toAdd a : ℕ) : ℤ) :
        Multiplicative ℤ) : WithZero (Multiplicative ℤ))) := by
  rfl

@[simp] theorem zLe0ToZ_apply_coe (a : Multiplicative ℕ) :
    zLe0ToZ.{u} (ULift.up (a : WithZero (Multiplicative ℕ))) =
      ULift.up (((Multiplicative.ofAdd (-((Multiplicative.toAdd a : ℕ) : ℤ)) :
        Multiplicative ℤ) : WithZero (Multiplicative ℤ))) := by
  rfl

/-- Evaluation bijection `(ZGe0Mon →*₀ M) ≃ M` sending a morphism to the image of $T$. -/
def zGe0HomEquiv (M : Type u) [CommMonoidWithZero M] : (ZGe0Mon.{u} →*₀ M) ≃ M where
  toFun f := f coordTPlus
  invFun m :=
    { toFun := fun x ↦
        match x.down with
        | 0 => 0
        | (a : Multiplicative ℕ) => m ^ Multiplicative.toAdd a
      map_zero' := rfl
      map_one' := by change m ^ (0 : ℕ) = 1; exact pow_zero m
      map_mul' := fun x y ↦ by
        rcases x with ⟨x⟩; rcases y with ⟨y⟩
        cases x with
        | zero => simp
        | coe a =>
          cases y with
          | zero => simp
          | coe b =>
            change m ^ (Multiplicative.toAdd a + Multiplicative.toAdd b) =
              m ^ Multiplicative.toAdd a * m ^ Multiplicative.toAdd b
            exact pow_add m _ _ }
  left_inv f := by
    ext x
    rcases x with ⟨x⟩
    cases x with
    | zero => exact (map_zero f).symm
    | coe a =>
      have hpow : (ULift.up (a : WithZero (Multiplicative ℕ)) : ZGe0Mon.{u}) =
          coordTPlus ^ Multiplicative.toAdd a := by
        apply ULift.ext
        rw [coordTPlus_def]
        change (a : WithZero (Multiplicative ℕ)) = (WithZero.exp (1 : ℕ)) ^ Multiplicative.toAdd a
        rw [← WithZero.exp_nsmul, smul_eq_mul, mul_one, WithZero.exp_eq_coe_ofAdd,
          ofAdd_toAdd]
      change (f coordTPlus) ^ Multiplicative.toAdd a =
        f (ULift.up (a : WithZero (Multiplicative ℕ)))
      rw [hpow, map_pow]
  right_inv m := by
    change m ^ (1 : ℕ) = m
    exact pow_one m

@[simp, grind =] theorem zGe0HomEquiv_apply {M : Type u} [CommMonoidWithZero M]
    (f : ZGe0Mon.{u} →*₀ M) :
    zGe0HomEquiv M f = f coordTPlus := by rfl

@[simp, grind =] theorem zGe0HomEquiv_symm_exp {M : Type u} [CommMonoidWithZero M]
    (m : M) (n : ℕ) :
    (zGe0HomEquiv M).symm m (ULift.up (WithZero.exp n)) = m ^ n := by rfl

@[simp, grind =] theorem zGe0HomEquiv_symm_coe {M : Type u} [CommMonoidWithZero M]
    (m : M) (a : Multiplicative ℕ) :
    (zGe0HomEquiv M).symm m (ULift.up (a : WithZero (Multiplicative ℕ))) =
      m ^ Multiplicative.toAdd a := by rfl

@[simp, grind =] theorem zGe0HomEquiv_symm_coordTPlus {M : Type u} [CommMonoidWithZero M]
    (m : M) :
    (zGe0HomEquiv M).symm m coordTPlus = m := pow_one m

/-- Evaluation bijection `(ZIntMon →*₀ M) ≃ Mˣ` sending a morphism to the unit image of $T$. -/
def zIntHomEquiv (M : Type u) [CommMonoidWithZero M] : (ZIntMon.{u} →*₀ M) ≃ Mˣ where
  toFun f :=
    { val := f coordTGen
      inv := f coordTGen⁻¹
      val_inv := by rw [← map_mul, mul_inv_cancel₀ coordTGen_ne_zero, map_one]
      inv_val := by rw [← map_mul, inv_mul_cancel₀ coordTGen_ne_zero, map_one] }
  invFun u :=
    { toFun := fun x ↦
        match x.down with
        | 0 => 0
        | (a : Multiplicative ℤ) => ((u ^ Multiplicative.toAdd a : Mˣ) : M)
      map_zero' := rfl
      map_one' := by change ((u ^ (0 : ℤ) : Mˣ) : M) = 1; simp
      map_mul' := fun x y ↦ by
        rcases x with ⟨x⟩; rcases y with ⟨y⟩
        cases x with
        | zero => simp
        | coe a =>
          cases y with
          | zero => simp
          | coe b =>
            change ((u ^ (Multiplicative.toAdd a + Multiplicative.toAdd b) : Mˣ) : M) =
              ((u ^ Multiplicative.toAdd a : Mˣ) : M) * ((u ^ Multiplicative.toAdd b : Mˣ) : M)
            rw [zpow_add, Units.val_mul] }
  left_inv f := by
    ext x
    rcases x with ⟨x⟩
    cases x with
    | zero => exact (map_zero f).symm
    | coe a =>
      have hpow : (ULift.up (a : WithZero (Multiplicative ℤ)) : ZIntMon.{u}) =
          coordTGen ^ Multiplicative.toAdd a := by
        apply ULift.ext
        rw [coordTGen_def]
        change (a : WithZero (Multiplicative ℤ)) = (WithZero.exp (1 : ℤ)) ^ Multiplicative.toAdd a
        rw [WithZero.exp_eq_coe_ofAdd, ← WithZero.coe_zpow]
        congr 1
        apply Multiplicative.toAdd.injective
        simp
      let uf : Mˣ :=
        { val := f coordTGen
          inv := f coordTGen⁻¹
          val_inv := by rw [← map_mul, mul_inv_cancel₀ coordTGen_ne_zero, map_one]
          inv_val := by rw [← map_mul, inv_mul_cancel₀ coordTGen_ne_zero, map_one] }
      have hval : ∀ k : ℤ, ((uf ^ k : Mˣ) : M) = f (coordTGen ^ k) := by
        intro k
        induction k using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [zpow_add_one, Units.val_mul, ih, zpow_add_one₀ coordTGen_ne_zero, map_mul]
        | pred n ih =>
          rw [zpow_sub_one, Units.val_mul, ih, zpow_sub_one₀ coordTGen_ne_zero, map_mul]
          rfl
      change ((uf ^ Multiplicative.toAdd a : Mˣ) : M) =
        f (ULift.up (a : WithZero (Multiplicative ℤ)))
      rw [hpow]
      exact hval (Multiplicative.toAdd a)
  right_inv u := by
    ext
    change ((u ^ (1 : ℤ) : Mˣ) : M) = u
    simp

@[simp, grind =] theorem zIntHomEquiv_apply_val {M : Type u} [CommMonoidWithZero M]
    (f : ZIntMon.{u} →*₀ M) :
    ((zIntHomEquiv M f : Mˣ) : M) = f coordTGen := by rfl

@[simp, grind =] theorem zIntHomEquiv_apply_inv_val {M : Type u} [CommMonoidWithZero M]
    (f : ZIntMon.{u} →*₀ M) :
    (((zIntHomEquiv M f)⁻¹ : Mˣ) : M) = f coordTGen⁻¹ := by rfl

@[simp, grind =] theorem zIntHomEquiv_symm_exp {M : Type u} [CommMonoidWithZero M]
    (u : Mˣ) (n : ℤ) :
    (zIntHomEquiv M).symm u (ULift.up (WithZero.exp n)) = ((u ^ n : Mˣ) : M) := by rfl

@[simp, grind =] theorem zIntHomEquiv_symm_coe {M : Type u} [CommMonoidWithZero M]
    (u : Mˣ) (a : Multiplicative ℤ) :
    (zIntHomEquiv M).symm u (ULift.up (a : WithZero (Multiplicative ℤ))) =
      ((u ^ Multiplicative.toAdd a : Mˣ) : M) := by rfl

@[simp, grind =] theorem zIntHomEquiv_symm_coordTGen {M : Type u} [CommMonoidWithZero M]
    (u : Mˣ) :
    (zIntHomEquiv M).symm u coordTGen = (u : M) := by
  change ((u ^ (1 : ℤ) : Mˣ) : M) = u
  simp

/-! ### 2. Structure sheaf $\mathcal{O}_X$ of $\mathbb{P}^1_{\mathbf{F}_{1^2}}$ -/

/-- The chart algebra $\mathcal{O}_X(\Omega_+) = \mathbf{F}_{1^2}[T^{\mathbb{Z}_{\ge 0}}]$. -/
abbrev p1AlgPlus : CommSAlgebraOver spmSAlgebraU.{u} :=
  spmSphericalOver ZGe0Mon.{u}

/-- The chart algebra $\mathcal{O}_X(\Omega_-) = \mathbf{F}_{1^2}[T^{\mathbb{Z}_{\le 0}}]$. -/
abbrev p1AlgMinus : CommSAlgebraOver spmSAlgebraU.{u} :=
  spmSphericalOver ZLe0Mon.{u}

/-- The generic overlap algebra $\mathcal{O}_X(\Omega) = \mathbf{F}_{1^2}[T^{\mathbb{Z}}]$. -/
abbrev p1AlgGeneric : CommSAlgebraOver spmSAlgebraU.{u} :=
  spmSphericalOver ZIntMon.{u}

/-- The restriction morphism $\rho_+ : \mathcal{O}_X(\Omega_+) \hookrightarrow
\mathcal{O}_X(\Omega)$. -/
def p1RhoPlus : p1AlgPlus.{u} ⟶ p1AlgGeneric.{u} :=
  spmSphericalMap zGe0ToZ.{u}

/-- Unfolding identity for `p1RhoPlus`. -/
theorem p1RhoPlus_def : p1RhoPlus.{u} = spmSphericalMap zGe0ToZ.{u} := by rfl

/-- The restriction morphism $\rho_- : \mathcal{O}_X(\Omega_-) \hookrightarrow
\mathcal{O}_X(\Omega)$. -/
def p1RhoMinus : p1AlgMinus.{u} ⟶ p1AlgGeneric.{u} :=
  spmSphericalMap zLe0ToZ.{u}

/-- Unfolding identity for `p1RhoMinus`. -/
theorem p1RhoMinus_def : p1RhoMinus.{u} = spmSphericalMap zLe0ToZ.{u} := by rfl

/-- The global sections algebra $\mathcal{O}_X(\mathbb{P}^1_{\mathbf{F}_{1^2}})$ realized as the
pullback $\mathcal{O}_X(\Omega_+) \times_{\mathcal{O}_X(\Omega)} \mathcal{O}_X(\Omega_-)$. -/
abbrev p1AlgTop : CommSAlgebraOver spmSAlgebraU.{u} :=
  CommSAlgebraOver.pullback p1RhoPlus.{u} p1RhoMinus.{u}

/-- The structure presheaf $\mathcal{O}_X$ of $\mathbb{P}^1_{\mathbf{F}_{1^2}}$. -/
def p1StructurePresheaf :
    TopCat.Presheaf (CommSAlgebraOver spmSAlgebraU.{u}) P1Space :=
  p1GluedPresheaf p1RhoPlus.{u} p1RhoMinus.{u}

/-- The structure presheaf $\mathcal{O}_X$ of $\mathbb{P}^1_{\mathbf{F}_{1^2}}$ is a sheaf. -/
theorem isSheaf_p1StructurePresheaf :
    TopCat.Presheaf.IsSheaf p1StructurePresheaf.{u} :=
  isSheaf_p1GluedPresheaf p1RhoPlus.{u} p1RhoMinus.{u}

/-- The structure sheaf $\mathcal{O}_X$ of $\mathbb{P}^1_{\mathbf{F}_{1^2}}$. -/
def p1StructureSheaf : TopCat.Sheaf (CommSAlgebraOver spmSAlgebraU.{u}) P1Space :=
  ⟨p1StructurePresheaf.{u}, isSheaf_p1StructurePresheaf.{u}⟩

@[simp] theorem p1StructureSheaf_obj :
    p1StructureSheaf.{u}.obj = p1StructurePresheaf.{u} := by rfl

@[simp] theorem p1StructurePresheaf_obj_omegaPlus :
    p1StructurePresheaf.{u}.obj (Opposite.op omegaPlus) = p1AlgPlus.{u} :=
  p1GluedPresheaf_obj_omegaPlus _ _

@[simp] theorem p1StructurePresheaf_obj_omegaMinus :
    p1StructurePresheaf.{u}.obj (Opposite.op omegaMinus) = p1AlgMinus.{u} :=
  p1GluedPresheaf_obj_omegaMinus _ _

@[simp] theorem p1StructurePresheaf_obj_omegaGeneric :
    p1StructurePresheaf.{u}.obj (Opposite.op omegaGeneric) = p1AlgGeneric.{u} :=
  p1GluedPresheaf_obj_omegaGeneric _ _

@[simp] theorem p1StructurePresheaf_obj_top :
    p1StructurePresheaf.{u}.obj (Opposite.op ⊤) = p1AlgTop.{u} :=
  p1GluedPresheaf_obj_top _ _

@[simp] theorem p1StructurePresheaf_map_plus_generic :
    p1StructurePresheaf.{u}.map (homOfLE omegaGeneric_le_omegaPlus).op =
      eqToHom p1StructurePresheaf_obj_omegaPlus ≫ p1RhoPlus.{u} ≫
        eqToHom p1StructurePresheaf_obj_omegaGeneric.symm :=
  p1GluedPresheaf_map_plus_generic p1RhoPlus.{u} p1RhoMinus.{u}

@[simp] theorem p1StructurePresheaf_map_minus_generic :
    p1StructurePresheaf.{u}.map (homOfLE omegaGeneric_le_omegaMinus).op =
      eqToHom p1StructurePresheaf_obj_omegaMinus ≫ p1RhoMinus.{u} ≫
        eqToHom p1StructurePresheaf_obj_omegaGeneric.symm :=
  p1GluedPresheaf_map_minus_generic p1RhoPlus.{u} p1RhoMinus.{u}

theorem p1StructureSheaf_obj_omegaPlus :
    p1StructureSheaf.{u}.obj.obj (Opposite.op omegaPlus) = p1AlgPlus.{u} :=
  p1StructurePresheaf_obj_omegaPlus

theorem p1StructureSheaf_obj_omegaMinus :
    p1StructureSheaf.{u}.obj.obj (Opposite.op omegaMinus) = p1AlgMinus.{u} :=
  p1StructurePresheaf_obj_omegaMinus

theorem p1StructureSheaf_obj_omegaGeneric :
    p1StructureSheaf.{u}.obj.obj (Opposite.op omegaGeneric) = p1AlgGeneric.{u} :=
  p1StructurePresheaf_obj_omegaGeneric

private lemma p1AlgTop_section_eq_base {k : ℕ} (p : p1AlgTop.{u}.toSAlgebra.obj k) :
    ∃ w : spmSAlgebraU.{u}.obj k,
      p1AlgTop.{u}.structureHom.toHom.app k w = p := by
  obtain ⟨⟨x, y⟩, hxy⟩ := p
  obtain ⟨s₁, i₁, hx⟩ := SphericalElem.exists_mk x
  obtain ⟨s₂, i₂, hy⟩ := SphericalElem.exists_mk y
  subst hx hy
  obtain ⟨c₁, m₁, hs₁⟩ := MonoidWithZeroSmash.exists_smashMk s₁
  obtain ⟨c₂, m₂, hs₂⟩ := MonoidWithZeroSmash.exists_smashMk s₂
  subst hs₁ hs₂
  change (spmSphericalMap zGe0ToZ.{u}).toHom.toHom.app k
      (SphericalElem.mk (MonoidWithZeroSmash.smashMk c₁ m₁) i₁) =
    (spmSphericalMap zLe0ToZ.{u}).toHom.toHom.app k
      (SphericalElem.mk (MonoidWithZeroSmash.smashMk c₂ m₂) i₂) at hxy
  rw [spmSphericalMap_app_mk, spmSphericalMap_app_mk] at hxy
  by_cases h0 : SphericalElem.mk (MonoidWithZeroSmash.smashMk c₁ m₁) i₁ =
      SphericalElem.zero (MonoidWithZeroSmash SignType ZGe0Mon.{u}) k
  · refine ⟨spmSAlgebraU.{u}.zero k, ?_⟩
    have hp1 : SphericalElem.mk (MonoidWithZeroSmash.smashMk c₁ m₁) i₁ =
        (p1AlgTop.{u}.structureHom.toHom.app k (spmSAlgebraU.{u}.zero k)).1.1 := by
      rw [h0, SModule.app_zero]
      rfl
    have h1 : SphericalElem.mk (MonoidWithZeroSmash.smashMk c₁ (zGe0ToZ.{u} m₁)) i₁ =
        SphericalElem.zero (MonoidWithZeroSmash SignType ZIntMon.{u}) k := by
      rw [SphericalElem.mk_eq_zero_iff, MonoidWithZeroSmash.smashMk_eq_zero_iff] at h0 ⊢
      rcases h0 with (hc | hm) | hi
      · exact Or.inl (Or.inl hc)
      · exact Or.inl (Or.inr (by rw [hm, map_zero]))
      · exact Or.inr hi
    rw [h1] at hxy
    have hxy' : SphericalElem.mk (MonoidWithZeroSmash.smashMk c₂ (zLe0ToZ.{u} m₂)) i₂ =
        SphericalElem.zero (MonoidWithZeroSmash SignType ZIntMon.{u}) k := hxy.symm
    have h2 : SphericalElem.mk (MonoidWithZeroSmash.smashMk c₂ m₂) i₂ =
        SphericalElem.zero (MonoidWithZeroSmash SignType ZLe0Mon.{u}) k := by
      rw [SphericalElem.mk_eq_zero_iff, MonoidWithZeroSmash.smashMk_eq_zero_iff] at hxy' ⊢
      rcases hxy' with (hc | hm) | hi
      · exact Or.inl (Or.inl hc)
      · left; right
        rcases m₂ with ⟨m₂⟩
        cases m₂ with
        | zero => rfl
        | coe b =>
          exfalso
          rw [zLe0ToZ_apply_coe] at hm
          exact WithZero.coe_ne_zero (congrArg ULift.down hm)
      · exact Or.inr hi
    have hp2 : SphericalElem.mk (MonoidWithZeroSmash.smashMk c₂ m₂) i₂ =
        (p1AlgTop.{u}.structureHom.toHom.app k (spmSAlgebraU.{u}.zero k)).1.2 := by
      rw [h2, SModule.app_zero]
      rfl
    exact Subtype.ext (Prod.ext hp1.symm hp2.symm)
  · rw [SphericalElem.mk_eq_zero_iff, MonoidWithZeroSmash.smashMk_eq_zero_iff] at h0
    push Not at h0
    rcases h0 with ⟨⟨hc₁, hm₁⟩, hi₁⟩
    obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq.mpr hi₁
    have hz₁ : zGe0ToZ.{u} m₁ ≠ 0 := by
      rcases m₁ with ⟨m₁⟩
      cases m₁ with
      | zero => exact False.elim (hm₁ rfl)
      | coe a =>
        intro h
        rw [zGe0ToZ_apply_coe] at h
        exact WithZero.coe_ne_zero (congrArg ULift.down h)
    have hsm₁ : MonoidWithZeroSmash.smashMk c₁ (zGe0ToZ.{u} m₁) ≠ 0 := fun h ↦ by
      rw [MonoidWithZeroSmash.smashMk_eq_zero_iff] at h
      rcases h with h | h
      · exact hc₁ h
      · exact hz₁ h
    have hi₂ : i₂ ≠ 0 := by
      intro hi20
      subst hi20
      rw [SphericalElem.mk_zero_right] at hxy
      have hxy0 : SphericalElem.mk (MonoidWithZeroSmash.smashMk c₁ (zGe0ToZ.{u} m₁)) j₁.succ =
          SphericalElem.zero (MonoidWithZeroSmash SignType ZIntMon.{u}) k := hxy
      rw [SphericalElem.mk_eq_zero_iff] at hxy0
      rcases hxy0 with h | h
      · exact hsm₁ h
      · exact Fin.succ_ne_zero j₁ h
    obtain ⟨j₂, rfl⟩ := Fin.exists_succ_eq.mpr hi₂
    obtain ⟨hsm_eq, hj_eq⟩ := SphericalElem.mk_inj hsm₁ hxy
    subst hj_eq
    obtain ⟨hc_eq, hm_eq⟩ := MonoidWithZeroSmash.smashMk_inj hc₁ hz₁ hsm_eq
    subst hc_eq
    rcases m₁ with ⟨m₁⟩; rcases m₂ with ⟨m₂⟩
    cases m₁ with
    | zero => exact False.elim (hm₁ rfl)
    | coe a =>
      cases m₂ with
      | zero =>
        exfalso
        have hm0 : ({ down := (0 : WithZero (Multiplicative ℕ)) } : ZLe0Mon.{u}) = 0 := rfl
        rw [hm0, map_zero] at hm_eq
        exact hz₁ hm_eq
      | coe b =>
        have hab : ((Multiplicative.toAdd a : ℕ) : ℤ) =
            -((Multiplicative.toAdd b : ℕ) : ℤ) := by
          rw [zGe0ToZ_apply_coe, zLe0ToZ_apply_coe] at hm_eq
          have hdown := congrArg ULift.down hm_eq
          have hcoe := WithZero.coe_inj.mp hdown
          exact Multiplicative.ofAdd.injective hcoe
        have ha0 : Multiplicative.toAdd a = 0 := by omega
        have hb0 : Multiplicative.toAdd b = 0 := by omega
        have ha1 : a = 1 := Multiplicative.toAdd.injective ha0
        have hb1 : b = 1 := Multiplicative.toAdd.injective hb0
        subst ha1 hb1
        refine ⟨ULift.up (SpmElem.mkSign c₁ j₁.succ), ?_⟩
        apply Subtype.ext
        apply Prod.ext
        · change (spmSphericalStructureHom ZGe0Mon.{u}).toHom.app k
              (ULift.up (SpmElem.mkSign c₁ j₁.succ)) = _
          rw [spmSphericalStructureHom_mkSign]
          rfl
        · change (spmSphericalStructureHom ZLe0Mon.{u}).toHom.app k
              (ULift.up (SpmElem.mkSign c₁ j₁.succ)) = _
          rw [spmSphericalStructureHom_mkSign]
          rfl

private lemma p1AlgTop_structureHom_inj {k : ℕ} :
    Function.Injective (p1AlgTop.{u}.structureHom.toHom.app k) := by
  intro w₁ w₂ hw
  have hf := congrArg (fun p ↦ p.1.1) hw
  rcases w₁ with ⟨w₁⟩; rcases w₂ with ⟨w₂⟩
  obtain ⟨c₁, i₁, rfl⟩ := SpmElem.exists_mkSign w₁
  obtain ⟨c₂, i₂, rfl⟩ := SpmElem.exists_mkSign w₂
  change (spmSphericalStructureHom ZGe0Mon.{u}).toHom.app k
      (ULift.up (SpmElem.mkSign c₁ i₁)) =
    (spmSphericalStructureHom ZGe0Mon.{u}).toHom.app k
      (ULift.up (SpmElem.mkSign c₂ i₂)) at hf
  rw [spmSphericalStructureHom_mkSign, spmSphericalStructureHom_mkSign] at hf
  apply ULift.ext
  by_cases h1 : c₁ = 0 ∨ i₁ = 0
  · have hzero1 : SphericalElem.mk (MonoidWithZeroSmash.smashMk c₁ (1 : ZGe0Mon.{u})) i₁ =
        SphericalElem.zero (MonoidWithZeroSmash SignType ZGe0Mon.{u}) k := by
      rw [SphericalElem.mk_eq_zero_iff, MonoidWithZeroSmash.smashMk_eq_zero_iff]
      rcases h1 with rfl | rfl <;> simp
    rw [hzero1] at hf
    have h2 : c₂ = 0 ∨ i₂ = 0 := by
      have hf' : SphericalElem.mk (MonoidWithZeroSmash.smashMk c₂ (1 : ZGe0Mon.{u})) i₂ =
          SphericalElem.zero (MonoidWithZeroSmash SignType ZGe0Mon.{u}) k := hf.symm
      rw [SphericalElem.mk_eq_zero_iff, MonoidWithZeroSmash.smashMk_eq_zero_iff] at hf'
      rcases hf' with (hc | h10) | hi
      · exact Or.inl hc
      · exfalso
        exact WithZero.coe_ne_zero (congrArg ULift.down h10)
      · exact Or.inr hi
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      simp [SpmElem.mkSign_zero_left, SpmElem.mkSign_zero_right] <;> rfl
  · push Not at h1
    rcases h1 with ⟨hc₁, hi₁⟩
    obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq.mpr hi₁
    have h1ne : (1 : ZGe0Mon.{u}) ≠ 0 := by
      intro h
      exact WithZero.coe_ne_zero (congrArg ULift.down h)
    have hsm1 : MonoidWithZeroSmash.smashMk c₁ (1 : ZGe0Mon.{u}) ≠ 0 := fun h ↦ by
      rw [MonoidWithZeroSmash.smashMk_eq_zero_iff] at h
      rcases h with h | h
      · exact hc₁ h
      · exact h1ne h
    have hi₂ : i₂ ≠ 0 := by
      intro hi20; subst hi20
      rw [SphericalElem.mk_zero_right] at hf
      have hf0 : SphericalElem.mk (MonoidWithZeroSmash.smashMk c₁ (1 : ZGe0Mon.{u})) j₁.succ =
          SphericalElem.zero (MonoidWithZeroSmash SignType ZGe0Mon.{u}) k := hf
      rw [SphericalElem.mk_eq_zero_iff] at hf0
      rcases hf0 with h | h
      · exact hsm1 h
      · exact Fin.succ_ne_zero j₁ h
    obtain ⟨j₂, rfl⟩ := Fin.exists_succ_eq.mpr hi₂
    obtain ⟨hsm_eq, hj_eq⟩ := SphericalElem.mk_inj hsm1 hf
    subst hj_eq
    obtain ⟨hc_eq, _⟩ := MonoidWithZeroSmash.smashMk_inj hc₁ h1ne hsm_eq
    subst hc_eq
    rfl

/-- Canonical isomorphism $\mathcal{O}_X(\mathbb{P}^1_{\mathbf{F}_{1^2}}) \cong \mathbf{F}_{1^2}$
of global sections of $\mathbb{P}^1_{\mathbf{F}_{1^2}}$. -/
def p1AlgTopIsoF12 : p1AlgTop.{u} ≅ f12Base.{u} := by
  let e : ∀ k : ℕ, spmSAlgebraU.{u}.obj k ≃ p1AlgTop.{u}.toSAlgebra.obj k := fun k ↦
    Equiv.ofBijective (p1AlgTop.{u}.structureHom.toHom.app k)
      ⟨p1AlgTop_structureHom_inj, p1AlgTop_section_eq_base⟩
  have he_symm_apply : ∀ (k : ℕ) (w : spmSAlgebraU.{u}.obj k),
      (e k).symm (p1AlgTop.{u}.structureHom.toHom.app k w) = w := fun k w ↦
    (e k).left_inv w
  have he_apply_symm : ∀ (k : ℕ) (p : p1AlgTop.{u}.toSAlgebra.obj k),
      p1AlgTop.{u}.structureHom.toHom.app k ((e k).symm p) = p := fun k p ↦
    (e k).right_inv p
  have hsymm_zero : ∀ k : ℕ, (e k).symm (p1AlgTop.{u}.toSAlgebra.zero k) =
      spmSAlgebraU.{u}.zero k := fun k ↦ p1AlgTop_structureHom_inj (by
    rw [he_apply_symm, SModule.app_zero])
  have hsymm_map : ∀ {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ)
      (p : p1AlgTop.{u}.toSAlgebra.obj k),
      (e ℓ).symm (p1AlgTop.{u}.toSAlgebra.map f p) =
        spmSAlgebraU.{u}.map f ((e k).symm p) := fun f p ↦ p1AlgTop_structureHom_inj (by
    rw [he_apply_symm, SModule.naturality, he_apply_symm])
  have hsymm_one : (e 1).symm p1AlgTop.{u}.toSAlgebra.one = spmSAlgebraU.{u}.one :=
    p1AlgTop_structureHom_inj (by rw [he_apply_symm, p1AlgTop.{u}.structureHom.map_one])
  have hsymm_mul : ∀ {k ℓ : ℕ} (x : p1AlgTop.{u}.toSAlgebra.obj k)
      (y : p1AlgTop.{u}.toSAlgebra.obj ℓ),
      (e (k * ℓ)).symm (p1AlgTop.{u}.toSAlgebra.mul x y) =
        spmSAlgebraU.{u}.mul ((e k).symm x) ((e ℓ).symm y) := fun x y ↦
    p1AlgTop_structureHom_inj (by
      rw [he_apply_symm, p1AlgTop.{u}.structureHom.map_mul, he_apply_symm, he_apply_symm])
  let invHom : p1AlgTop.{u} ⟶ f12Base.{u} :=
    CommSAlgebraOver.homMk
      { toHom := SModule.homMk
          (fun k p ↦ f12Base.{u}.structureHom.toHom.app k ((e k).symm p))
          (fun k ↦ by rw [hsymm_zero, SModule.app_zero])
          (fun f p ↦ by rw [hsymm_map, SModule.naturality])
        map_one := by
          change f12Base.{u}.structureHom.toHom.app 1
            ((e 1).symm p1AlgTop.{u}.toSAlgebra.one) = _
          rw [hsymm_one, f12Base.{u}.structureHom.map_one]
        map_mul := fun x y ↦ by
          change f12Base.{u}.structureHom.toHom.app _
              ((e _).symm (p1AlgTop.{u}.toSAlgebra.mul x y)) =
            f12Base.{u}.toSAlgebra.mul
              (f12Base.{u}.structureHom.toHom.app _ ((e _).symm x))
              (f12Base.{u}.structureHom.toHom.app _ ((e _).symm y))
          rw [hsymm_mul, f12Base.{u}.structureHom.map_mul] }
      (SAlgebra.hom_ext fun k w ↦ by
        change f12Base.{u}.structureHom.toHom.app k
            ((e k).symm (p1AlgTop.{u}.structureHom.toHom.app k w)) = _
        rw [he_symm_apply k w])
  exact
    { hom := invHom
      inv := spmBaseOverInitialHom p1AlgTop.{u}
      hom_inv_id := CommSAlgebraOver.hom_ext fun k p ↦ by
        change (spmBaseOverInitialHom p1AlgTop.{u}).toHom.toHom.app k
            (f12Base.{u}.structureHom.toHom.app k ((e k).symm p)) = p
        have hst := congrArg (fun ψ : spmSAlgebraU.{u} ⟶ p1AlgTop.{u}.toSAlgebra ↦
            ψ.toHom.app k ((e k).symm p))
          (spmBaseOverInitialHom p1AlgTop.{u}).map_structure
        exact hst.trans (he_apply_symm k p)
      inv_hom_id := by
        rw [spmBaseOver_hom_eq_initialHom f12Base.{u} (_ ≫ _)]
        exact (spmBaseOver_hom_eq_initialHom f12Base.{u} (𝟙 f12Base.{u})).symm }

@[simp] theorem p1AlgTopIsoF12_inv :
    p1AlgTopIsoF12.{u}.inv = spmBaseOverInitialHom p1AlgTop.{u} := by rfl

/-! ### 3. Proposition 3.1: $K$-valued points of $\mathbb{P}^1_{\mathbf{F}_{1^2}}$
-/

/-- Affine $K$-points of $\Omega_+ \subset \mathbb{P}^1_{\mathbf{F}_{1^2}}$ are canonically
identified with $K$. -/
def p1PlusPointsEquiv (K : Type u) [Field K] :
    (p1AlgPlus.{u} ⟶ emOverF12 K) ≃ K :=
  (spmSphericalEmHomEquiv ZGe0Mon.{u} K).trans (zGe0HomEquiv K)

/-- Affine $K$-points of $\Omega_- \subset \mathbb{P}^1_{\mathbf{F}_{1^2}}$ are canonically
identified with $K$. -/
def p1MinusPointsEquiv (K : Type u) [Field K] :
    (p1AlgMinus.{u} ⟶ emOverF12 K) ≃ K :=
  (spmSphericalEmHomEquiv ZLe0Mon.{u} K).trans (zGe0HomEquiv K)

/-- Affine $K$-points of the generic overlap $\Omega \subset \mathbb{P}^1_{\mathbf{F}_{1^2}}$
are canonically identified with $K^\times$. -/
def p1GenericPointsEquiv (K : Type u) [Field K] :
    (p1AlgGeneric.{u} ⟶ emOverF12 K) ≃ Kˣ :=
  (spmSphericalEmHomEquiv ZIntMon.{u} K).trans (zIntHomEquiv K)

@[simp, grind =] theorem p1PlusPointsEquiv_apply (K : Type u) [Field K]
    (φ : p1AlgPlus.{u} ⟶ emOverF12 K) :
    p1PlusPointsEquiv K φ = spmSphericalEmHomEquiv ZGe0Mon.{u} K φ coordTPlus := by rfl

@[simp, grind =] theorem p1MinusPointsEquiv_apply (K : Type u) [Field K]
    (φ : p1AlgMinus.{u} ⟶ emOverF12 K) :
    p1MinusPointsEquiv K φ = spmSphericalEmHomEquiv ZLe0Mon.{u} K φ coordTMinus := by rfl

@[simp, grind =] theorem p1GenericPointsEquiv_apply_val (K : Type u) [Field K]
    (ψ : p1AlgGeneric.{u} ⟶ emOverF12 K) :
    ((p1GenericPointsEquiv K ψ : Kˣ) : K) =
      spmSphericalEmHomEquiv ZIntMon.{u} K ψ coordTGen := by rfl

/-- Under `p1PlusPointsEquiv` and `p1GenericPointsEquiv`, restriction along $\rho_+$ is the
canonical inclusion $K^\times \hookrightarrow K$, $x \mapsto x$. -/
@[grind =] theorem p1PlusPointsEquiv_comp_rhoPlus (K : Type u) [Field K]
    (ψ : p1AlgGeneric.{u} ⟶ emOverF12 K) :
    p1PlusPointsEquiv K (p1RhoPlus.{u} ≫ ψ) = (p1GenericPointsEquiv K ψ : K) := by
  change emObj1Equiv K (spmSphericalHomEquiv ZGe0Mon.{u} (emOverF12 K)
    (spmSphericalMap zGe0ToZ.{u} ≫ ψ) coordTPlus) = _
  rw [spmSphericalHomEquiv_comp_left, MonoidWithZeroHom.comp_apply, zGe0ToZ_coordTPlus]
  rfl

/-- Under `p1MinusPointsEquiv` and `p1GenericPointsEquiv`, restriction along $\rho_-$ is the
inversion inclusion $K^\times \hookrightarrow K$, $x \mapsto x^{-1}$. -/
@[grind =] theorem p1MinusPointsEquiv_comp_rhoMinus (K : Type u) [Field K]
    (ψ : p1AlgGeneric.{u} ⟶ emOverF12 K) :
    p1MinusPointsEquiv K (p1RhoMinus.{u} ≫ ψ) = ((p1GenericPointsEquiv K ψ)⁻¹ : Kˣ) := by
  change emObj1Equiv K (spmSphericalHomEquiv ZLe0Mon.{u} (emOverF12 K)
    (spmSphericalMap zLe0ToZ.{u} ≫ ψ) coordTMinus) = _
  rw [spmSphericalHomEquiv_comp_left]
  change emObj1Equiv K (spmSphericalHomEquiv ZIntMon.{u} (emOverF12 K) ψ
    (zLe0ToZ.{u} coordTMinus)) = _
  rw [zLe0ToZ_coordTMinus]
  rfl

/-- Gluing relation on `(p1AlgPlus ⟶ emOverF12 K) ⊕ (p1AlgMinus ⟶ emOverF12 K)` identifying
the restrictions of every generic point `ψ : p1AlgGeneric ⟶ emOverF12 K`. -/
inductive P1F12PointsRel (K : Type u) [Field K] :
    ((p1AlgPlus.{u} ⟶ emOverF12 K) ⊕ (p1AlgMinus.{u} ⟶ emOverF12 K)) →
    ((p1AlgPlus.{u} ⟶ emOverF12 K) ⊕ (p1AlgMinus.{u} ⟶ emOverF12 K)) → Prop
  /-- Glue the positive and negative restrictions of a generic $K$-point. -/
  | glue (ψ : p1AlgGeneric.{u} ⟶ emOverF12 K) :
      P1F12PointsRel K (Sum.inl (p1RhoPlus.{u} ≫ ψ)) (Sum.inr (p1RhoMinus.{u} ≫ ψ))

/-- The set of $K$-valued points $\mathbb{P}^1_{\mathbf{F}_{1^2}}(K)$, constructed as the gluing
colimit of $\mathrm{Hom}_{\mathbf{F}_{1^2}}(\mathcal{O}_X(U), HK)$ over the affine cover
$\{\Omega_+, \Omega_-, \Omega\}$. -/
def P1F12Points (K : Type u) [Field K] : Type u :=
  Quot (P1F12PointsRel K)

/-- Canonical inclusion of the positive affine chart $\Omega_+(K) \to
\mathbb{P}^1_{\mathbf{F}_{1^2}}(K)$. -/
def p1F12PointsInl {K : Type u} [Field K] (φ : p1AlgPlus.{u} ⟶ emOverF12 K) :
    P1F12Points K :=
  Quot.mk (P1F12PointsRel K) (Sum.inl φ)

/-- Canonical inclusion of the negative affine chart $\Omega_-(K) \to
\mathbb{P}^1_{\mathbf{F}_{1^2}}(K)$. -/
def p1F12PointsInr {K : Type u} [Field K] (φ : p1AlgMinus.{u} ⟶ emOverF12 K) :
    P1F12Points K :=
  Quot.mk (P1F12PointsRel K) (Sum.inr φ)

/-- Gluing identity in `P1F12Points K` for any generic point `ψ`. -/
theorem p1F12PointsInl_rhoPlus_eq_inr_rhoMinus {K : Type u} [Field K]
    (ψ : p1AlgGeneric.{u} ⟶ emOverF12 K) :
    p1F12PointsInl (p1RhoPlus.{u} ≫ ψ) = p1F12PointsInr (p1RhoMinus.{u} ≫ ψ) :=
  Quot.sound (P1F12PointsRel.glue ψ)

/-- Universal quotient lift out of `P1F12Points K` defined on the affine cover
$\Omega_+(K) \sqcup \Omega_-(K)$ glued along $\Omega(K)$. -/
def p1F12PointsLift {K : Type u} [Field K] {α : Sort*}
    (fInl : (p1AlgPlus.{u} ⟶ emOverF12 K) → α)
    (fInr : (p1AlgMinus.{u} ⟶ emOverF12 K) → α)
    (hglue : ∀ ψ : p1AlgGeneric.{u} ⟶ emOverF12 K,
      fInl (p1RhoPlus.{u} ≫ ψ) = fInr (p1RhoMinus.{u} ≫ ψ)) :
    P1F12Points K → α :=
  Quot.lift (Sum.elim fInl fInr) fun _ _ hab ↦ by
    cases hab with
    | glue ψ => exact hglue ψ

@[simp, grind =] theorem p1F12PointsLift_inl {K : Type u} [Field K] {α : Sort*}
    (fInl : (p1AlgPlus.{u} ⟶ emOverF12 K) → α) (fInr : (p1AlgMinus.{u} ⟶ emOverF12 K) → α)
    (hglue : ∀ ψ : p1AlgGeneric.{u} ⟶ emOverF12 K,
      fInl (p1RhoPlus.{u} ≫ ψ) = fInr (p1RhoMinus.{u} ≫ ψ))
    (φ : p1AlgPlus.{u} ⟶ emOverF12 K) :
    p1F12PointsLift fInl fInr hglue (p1F12PointsInl φ) = fInl φ := by rfl

@[simp, grind =] theorem p1F12PointsLift_inr {K : Type u} [Field K] {α : Sort*}
    (fInl : (p1AlgPlus.{u} ⟶ emOverF12 K) → α) (fInr : (p1AlgMinus.{u} ⟶ emOverF12 K) → α)
    (hglue : ∀ ψ : p1AlgGeneric.{u} ⟶ emOverF12 K,
      fInl (p1RhoPlus.{u} ≫ ψ) = fInr (p1RhoMinus.{u} ≫ ψ))
    (φ : p1AlgMinus.{u} ⟶ emOverF12 K) :
    p1F12PointsLift fInl fInr hglue (p1F12PointsInr φ) = fInr φ := by rfl

/-- Induction principle on `P1F12Points K` along the chart maps `p1F12PointsInl` and
`p1F12PointsInr`. -/
@[elab_as_elim] theorem p1F12Points_ind {K : Type u} [Field K] {P : P1F12Points K → Prop}
    (hInl : ∀ φ : p1AlgPlus.{u} ⟶ emOverF12 K, P (p1F12PointsInl φ))
    (hInr : ∀ φ : p1AlgMinus.{u} ⟶ emOverF12 K, P (p1F12PointsInr φ))
    (p : P1F12Points K) : P p :=
  Quot.inductionOn p fun s ↦ by
    cases s with
    | inl φ => exact hInl φ
    | inr φ => exact hInr φ

private def p1F12PointsChartToOnePoint {K : Type u} [Field K] :
    ((p1AlgPlus.{u} ⟶ emOverF12 K) ⊕ (p1AlgMinus.{u} ⟶ emOverF12 K)) → OnePoint K
  | Sum.inl φ => (p1PlusPointsEquiv K φ : OnePoint K)
  | Sum.inr φ => by
    classical
    let sVal := p1MinusPointsEquiv K φ
    exact if sVal = 0 then (∞ : OnePoint K) else (sVal⁻¹ : K)

/-- Proposition 3.1 (one-point model): for any field $K$, the set of $K$-valued
points $\mathbb{P}^1_{\mathbf{F}_{1^2}}(K)$ is canonically in bijection with `OnePoint K`
($K \cup \{\infty\}$). -/
def p1F12PointsEquivOnePoint (K : Type u) [Field K] :
    P1F12Points K ≃ OnePoint K where
  toFun := Quot.lift p1F12PointsChartToOnePoint (fun _ _ hab ↦ by
    classical
    cases hab with
    | glue ψ =>
      dsimp only [p1F12PointsChartToOnePoint]
      rw [p1PlusPointsEquiv_comp_rhoPlus, p1MinusPointsEquiv_comp_rhoMinus]
      have hne : (((p1GenericPointsEquiv K ψ)⁻¹ : Kˣ) : K) ≠ 0 := Units.ne_zero _
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      congr 1
      rw [Units.val_inv_eq_inv_val, inv_inv])
  invFun p := match p with
    | (t : K) => p1F12PointsInl ((p1PlusPointsEquiv K).symm t)
    | (∞ : OnePoint K) => p1F12PointsInr ((p1MinusPointsEquiv K).symm 0)
  left_inv q := by
    classical
    refine Quot.inductionOn q fun s ↦ ?_
    cases s with
    | inl φ =>
      change p1F12PointsInl ((p1PlusPointsEquiv K).symm (p1PlusPointsEquiv K φ)) =
        p1F12PointsInl φ
      rw [Equiv.symm_apply_apply]
    | inr φ =>
      dsimp only [p1F12PointsChartToOnePoint]
      by_cases h0 : p1MinusPointsEquiv K φ = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
        change p1F12PointsInr ((p1MinusPointsEquiv K).symm 0) = p1F12PointsInr φ
        rw [← h0, Equiv.symm_apply_apply]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
        let u : Kˣ := Units.mk0 (p1MinusPointsEquiv K φ)⁻¹ (inv_ne_zero h0)
        let ψ : p1AlgGeneric.{u} ⟶ emOverF12 K := (p1GenericPointsEquiv K).symm u
        have h1 : p1RhoPlus.{u} ≫ ψ =
            (p1PlusPointsEquiv K).symm (p1MinusPointsEquiv K φ)⁻¹ := by
          apply (p1PlusPointsEquiv K).injective
          rw [p1PlusPointsEquiv_comp_rhoPlus, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rfl
        have h2 : p1RhoMinus.{u} ≫ ψ = φ := by
          apply (p1MinusPointsEquiv K).injective
          rw [p1MinusPointsEquiv_comp_rhoMinus, Equiv.apply_symm_apply]
          simp [u]
        calc p1F12PointsInl ((p1PlusPointsEquiv K).symm (p1MinusPointsEquiv K φ)⁻¹)
            = p1F12PointsInl (p1RhoPlus.{u} ≫ ψ) := by rw [h1]
          _ = p1F12PointsInr (p1RhoMinus.{u} ≫ ψ) := p1F12PointsInl_rhoPlus_eq_inr_rhoMinus ψ
          _ = p1F12PointsInr φ := by rw [h2]
  right_inv p := by
    classical
    cases p with
    | infty =>
      change p1F12PointsChartToOnePoint (Sum.inr ((p1MinusPointsEquiv K).symm 0)) = ∞
      dsimp only [p1F12PointsChartToOnePoint]
      rw [Equiv.apply_symm_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    | coe t =>
      change p1F12PointsChartToOnePoint (Sum.inl ((p1PlusPointsEquiv K).symm t)) = t
      dsimp only [p1F12PointsChartToOnePoint]
      rw [Equiv.apply_symm_apply]

@[simp, grind =] theorem p1F12PointsEquivOnePoint_inl (K : Type u) [Field K]
    (φ : p1AlgPlus.{u} ⟶ emOverF12 K) :
    p1F12PointsEquivOnePoint K (p1F12PointsInl φ) = (p1PlusPointsEquiv K φ : OnePoint K) := by
  rfl

@[simp, grind =] theorem p1F12PointsEquivOnePoint_inr_zero (K : Type u) [Field K]
    (φ : p1AlgMinus.{u} ⟶ emOverF12 K) (h : p1MinusPointsEquiv K φ = 0) :
    p1F12PointsEquivOnePoint K (p1F12PointsInr φ) = ∞ := by
  classical
  change p1F12PointsChartToOnePoint (Sum.inr φ) = ∞
  dsimp only [p1F12PointsChartToOnePoint]
  exact ite_eq_left_iff.mpr fun hne ↦ absurd h hne

@[grind =] theorem p1F12PointsEquivOnePoint_inr_ne_zero (K : Type u) [Field K]
    (φ : p1AlgMinus.{u} ⟶ emOverF12 K) (h : p1MinusPointsEquiv K φ ≠ 0) :
    p1F12PointsEquivOnePoint K (p1F12PointsInr φ) = ((p1MinusPointsEquiv K φ)⁻¹ : K) := by
  classical
  change p1F12PointsChartToOnePoint (Sum.inr φ) = _
  dsimp only [p1F12PointsChartToOnePoint]
  exact ite_eq_right_iff.mpr fun heq ↦ absurd heq h

@[simp, grind =] theorem p1F12PointsEquivOnePoint_symm_coe (K : Type u) [Field K] (t : K) :
    (p1F12PointsEquivOnePoint K).symm t = p1F12PointsInl ((p1PlusPointsEquiv K).symm t) := by
  rfl

@[simp, grind =] theorem p1F12PointsEquivOnePoint_symm_infty (K : Type u) [Field K] :
    (p1F12PointsEquivOnePoint K).symm ∞ = p1F12PointsInr ((p1MinusPointsEquiv K).symm 0) := by
  rfl

/-- Proposition 3.1 (projective line model): for any field $K$, the set of $K$-valued
points $\mathbb{P}^1_{\mathbf{F}_{1^2}}(K)$ is canonically in bijection with the classical
projective line $\mathbb{P}^1(K) = \mathrm{Projectivization}\;K\;(\mathrm{Fin}\;2 \to K)$. -/
def p1F12PointsEquivProjLine (K : Type u) [Field K] :
    P1F12Points K ≃ Projectivization K (Fin 2 → K) :=
  let _ : DecidableEq K := Classical.decEq K
  (p1F12PointsEquivOnePoint K).trans (OnePoint.equivProjectivization K)

@[simp, grind =] theorem p1F12PointsEquivProjLine_inl (K : Type u) [Field K]
    (φ : p1AlgPlus.{u} ⟶ emOverF12 K) :
    p1F12PointsEquivProjLine K (p1F12PointsInl φ) =
      Projectivization.mk K ![p1PlusPointsEquiv K φ, 1] (by simp) := by
  let _ : DecidableEq K := Classical.decEq K
  change OnePoint.equivProjectivization K (p1F12PointsEquivOnePoint K (p1F12PointsInl φ)) = _
  rw [p1F12PointsEquivOnePoint_inl, OnePoint.equivProjectivization_apply_coe]

@[simp, grind =] theorem p1F12PointsEquivProjLine_inr_zero (K : Type u) [Field K]
    (φ : p1AlgMinus.{u} ⟶ emOverF12 K) (h : p1MinusPointsEquiv K φ = 0) :
    p1F12PointsEquivProjLine K (p1F12PointsInr φ) =
      Projectivization.mk K ![1, 0] (by simp) := by
  let _ : DecidableEq K := Classical.decEq K
  change OnePoint.equivProjectivization K (p1F12PointsEquivOnePoint K (p1F12PointsInr φ)) = _
  rw [p1F12PointsEquivOnePoint_inr_zero K φ h, OnePoint.equivProjectivization_apply_infinity]

/-! ### 4. Categorical colimit characterization $\mathbb{P}^1_{\mathbf{F}_{1^2}}(K) \cong
\varinjlim_{U \text{ affine}} \mathrm{Hom}_{\mathbf{F}_{1^2}}(\mathcal{O}_X(U), HK)$ -/

/-- The object property selecting the three affine open subsets $\Omega_+$, $\Omega_-$, and
$\Omega$ of `P1Space`. -/
def isP1AffineOpen : ObjectProperty (Opens P1Space) :=
  fun U ↦ U = omegaPlus ∨ U = omegaMinus ∨ U = omegaGeneric

@[simp, grind =] theorem isP1AffineOpen_iff (U : Opens P1Space) :
    isP1AffineOpen U ↔ U = omegaPlus ∨ U = omegaMinus ∨ U = omegaGeneric := by rfl

/-- The full subcategory of `Opens P1Space` spanned by the three affine open subsets
$\Omega_+$, $\Omega_-$, and $\Omega$. -/
abbrev P1AffineOpen : Type :=
  isP1AffineOpen.FullSubcategory

/-- The positive affine chart $\Omega_+$ as an object of `P1AffineOpen`. -/
abbrev p1AffinePlus : P1AffineOpen :=
  ⟨omegaPlus, (isP1AffineOpen_iff omegaPlus).2 (Or.inl rfl)⟩

/-- The negative affine chart $\Omega_-$ as an object of `P1AffineOpen`. -/
abbrev p1AffineMinus : P1AffineOpen :=
  ⟨omegaMinus, (isP1AffineOpen_iff omegaMinus).2 (Or.inr (Or.inl rfl))⟩

/-- The generic overlap $\Omega$ as an object of `P1AffineOpen`. -/
abbrev p1AffineGeneric : P1AffineOpen :=
  ⟨omegaGeneric, (isP1AffineOpen_iff omegaGeneric).2 (Or.inr (Or.inr rfl))⟩

/-- The inclusion $\Omega \le \Omega_+$ as a morphism in `P1AffineOpen`. -/
@[expose] def p1AffineGenericToPlus : p1AffineGeneric ⟶ p1AffinePlus :=
  ObjectProperty.homMk (homOfLE omegaGeneric_le_omegaPlus)

/-- The inclusion $\Omega \le \Omega_-$ as a morphism in `P1AffineOpen`. -/
@[expose] def p1AffineGenericToMinus : p1AffineGeneric ⟶ p1AffineMinus :=
  ObjectProperty.homMk (homOfLE omegaGeneric_le_omegaMinus)

private lemma not_omegaPlus_le_omegaMinus : ¬ omegaPlus ≤ omegaMinus := by
  intro h
  have hmem : (P1Point.plus : P1Point) ∈ omegaMinus :=
    h ((mem_omegaPlus_iff P1Point.plus).2 (Or.inl rfl))
  rw [mem_omegaMinus_iff] at hmem
  simp at hmem

private lemma not_omegaPlus_le_omegaGeneric : ¬ omegaPlus ≤ omegaGeneric := by
  intro h
  have hmem : (P1Point.plus : P1Point) ∈ omegaGeneric :=
    h ((mem_omegaPlus_iff P1Point.plus).2 (Or.inl rfl))
  rw [mem_omegaGeneric_iff] at hmem
  simp at hmem

private lemma not_omegaMinus_le_omegaPlus : ¬ omegaMinus ≤ omegaPlus := by
  intro h
  have hmem : (P1Point.minus : P1Point) ∈ omegaPlus :=
    h ((mem_omegaMinus_iff P1Point.minus).2 (Or.inl rfl))
  rw [mem_omegaPlus_iff] at hmem
  simp at hmem

private lemma not_omegaMinus_le_omegaGeneric : ¬ omegaMinus ≤ omegaGeneric := by
  intro h
  have hmem : (P1Point.minus : P1Point) ∈ omegaGeneric :=
    h ((mem_omegaMinus_iff P1Point.minus).2 (Or.inl rfl))
  rw [mem_omegaGeneric_iff] at hmem
  simp at hmem

private lemma omegaPlus_ne_omegaMinus : omegaPlus ≠ omegaMinus :=
  fun h ↦ not_omegaPlus_le_omegaMinus h.le

private lemma omegaPlus_ne_omegaGeneric : omegaPlus ≠ omegaGeneric :=
  fun h ↦ not_omegaPlus_le_omegaGeneric h.le

private lemma omegaMinus_ne_omegaGeneric : omegaMinus ≠ omegaGeneric :=
  fun h ↦ not_omegaMinus_le_omegaGeneric h.le

/-- The covariant functor `P1AffineOpen ⥤ Type u` sending an affine open $U$ of
$\mathbb{P}^1_{\mathbf{F}_{1^2}}$ to $\mathrm{Hom}_{\mathbf{F}_{1^2}}(\mathcal{O}_X(U), HK)$
and an inclusion $V \le U$ to precomposition with the sheaf restriction morphism
$\mathcal{O}_X(U) \to \mathcal{O}_X(V)$. -/
@[expose] def p1AffinePointsFunctor (K : Type u) [Field K] : P1AffineOpen ⥤ Type u where
  obj U := p1StructureSheaf.{u}.obj.obj (Opposite.op U.obj) ⟶ emOverF12 K
  map f := TypeCat.ofHom fun φ ↦ p1StructureSheaf.{u}.obj.map f.hom.op ≫ φ
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro φ
    change p1StructureSheaf.{u}.obj.map (𝟙 (Opposite.op U.obj)) ≫ φ = φ
    rw [p1StructureSheaf.{u}.obj.map_id, Category.id_comp]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro φ
    change p1StructureSheaf.{u}.obj.map (f.hom ≫ g.hom).op ≫ φ =
      p1StructureSheaf.{u}.obj.map g.hom.op ≫ (p1StructureSheaf.{u}.obj.map f.hom.op ≫ φ)
    rw [op_comp, p1StructureSheaf.{u}.obj.map_comp, Category.assoc]

@[simp] theorem p1AffinePointsFunctor_obj (K : Type u) [Field K] (U : P1AffineOpen) :
    (p1AffinePointsFunctor K).obj U =
      (p1StructureSheaf.{u}.obj.obj (Opposite.op U.obj) ⟶ emOverF12 K) := by rfl

@[simp] theorem p1AffinePointsFunctor_map (K : Type u) [Field K]
    {V U : P1AffineOpen} (f : V ⟶ U) (φ : (p1AffinePointsFunctor K).obj V) :
    (p1AffinePointsFunctor K).map f φ =
      p1StructureSheaf.{u}.obj.map f.hom.op ≫ φ := by rfl

/-- Chart inclusion from the affine $K$-points of an affine open $U \in \{\Omega_+, \Omega_-,
\Omega\}$ into `P1F12Points K`. -/
def p1F12PointsCoconeApp (K : Type u) [Field K] (U : P1AffineOpen)
    (φ : (p1AffinePointsFunctor K).obj U) : P1F12Points K := by
  classical
  by_cases hP : U.obj = omegaPlus
  · have hEq : p1AlgPlus.{u} = p1StructureSheaf.{u}.obj.obj (Opposite.op U.obj) := by
      rw [hP, p1StructureSheaf_obj_omegaPlus]
    exact p1F12PointsInl (eqToHom hEq ≫ φ)
  · by_cases hM : U.obj = omegaMinus
    · have hEq : p1AlgMinus.{u} = p1StructureSheaf.{u}.obj.obj (Opposite.op U.obj) := by
        rw [hM, p1StructureSheaf_obj_omegaMinus]
      exact p1F12PointsInr (eqToHom hEq ≫ φ)
    · have hG : U.obj = omegaGeneric := by
        rcases U.property with h | h | h
        · exact absurd h hP
        · exact absurd h hM
        · exact h
      have hEq : p1AlgGeneric.{u} = p1StructureSheaf.{u}.obj.obj (Opposite.op U.obj) := by
        rw [hG, p1StructureSheaf_obj_omegaGeneric]
      exact p1F12PointsInl (p1RhoPlus.{u} ≫ eqToHom hEq ≫ φ)

private lemma p1F12PointsCoconeApp_plus (K : Type u) [Field K]
    (φ : (p1AffinePointsFunctor K).obj p1AffinePlus) :
    p1F12PointsCoconeApp K p1AffinePlus φ =
      p1F12PointsInl (eqToHom p1StructureSheaf_obj_omegaPlus.symm ≫ φ) := by
  classical
  unfold p1F12PointsCoconeApp
  split_ifs with hP hM
  · rfl
  · exact absurd rfl hP
  · exact absurd rfl hP

private lemma p1F12PointsCoconeApp_minus (K : Type u) [Field K]
    (φ : (p1AffinePointsFunctor K).obj p1AffineMinus) :
    p1F12PointsCoconeApp K p1AffineMinus φ =
      p1F12PointsInr (eqToHom p1StructureSheaf_obj_omegaMinus.symm ≫ φ) := by
  classical
  unfold p1F12PointsCoconeApp
  split_ifs with hP hM
  · exact absurd hP omegaPlus_ne_omegaMinus.symm
  · rfl
  · exact absurd rfl hM

private lemma p1F12PointsCoconeApp_generic (K : Type u) [Field K]
    (φ : (p1AffinePointsFunctor K).obj p1AffineGeneric) :
    p1F12PointsCoconeApp K p1AffineGeneric φ =
      p1F12PointsInl (p1RhoPlus.{u} ≫
        eqToHom p1StructureSheaf_obj_omegaGeneric.symm ≫ φ) := by
  classical
  unfold p1F12PointsCoconeApp
  split_ifs with hP hM
  · exact absurd hP omegaPlus_ne_omegaGeneric.symm
  · exact absurd hM omegaMinus_ne_omegaGeneric.symm
  · rfl

private lemma p1AffineOpen_hom_eq {V U : P1AffineOpen} (f g : V ⟶ U) : f = g := by
  cases f
  cases g
  congr
  exact Subsingleton.elim _ _

private lemma p1StructureSheaf_map_genericToPlus :
    p1StructureSheaf.{u}.obj.map p1AffineGenericToPlus.hom.op =
      eqToHom p1StructureSheaf_obj_omegaPlus ≫ p1RhoPlus.{u} ≫
        eqToHom p1StructureSheaf_obj_omegaGeneric.symm :=
  p1StructurePresheaf_map_plus_generic

private lemma p1StructureSheaf_map_genericToMinus :
    p1StructureSheaf.{u}.obj.map p1AffineGenericToMinus.hom.op =
      eqToHom p1StructureSheaf_obj_omegaMinus ≫ p1RhoMinus.{u} ≫
        eqToHom p1StructureSheaf_obj_omegaGeneric.symm :=
  p1StructurePresheaf_map_minus_generic

/-- Naturality of the chart inclusions `p1F12PointsCoconeApp` over `P1AffineOpen`. -/
theorem p1F12PointsCocone_naturality (K : Type u) [Field K]
    {V U : P1AffineOpen} (f : V ⟶ U) :
    (p1AffinePointsFunctor K).map f ≫ TypeCat.ofHom (p1F12PointsCoconeApp K U) =
      TypeCat.ofHom (p1F12PointsCoconeApp K V) ≫ 𝟙 (P1F12Points K) := by
  have hV : V = p1AffinePlus ∨ V = p1AffineMinus ∨ V = p1AffineGeneric := by
    rcases V.property with h | h | h
    · exact Or.inl (ObjectProperty.FullSubcategory.ext h)
    · exact Or.inr (Or.inl (ObjectProperty.FullSubcategory.ext h))
    · exact Or.inr (Or.inr (ObjectProperty.FullSubcategory.ext h))
  have hU : U = p1AffinePlus ∨ U = p1AffineMinus ∨ U = p1AffineGeneric := by
    rcases U.property with h | h | h
    · exact Or.inl (ObjectProperty.FullSubcategory.ext h)
    · exact Or.inr (Or.inl (ObjectProperty.FullSubcategory.ext h))
    · exact Or.inr (Or.inr (ObjectProperty.FullSubcategory.ext h))
  rcases hV with rfl | rfl | rfl <;> rcases hU with rfl | rfl | rfl
  · have hf : f = 𝟙 p1AffinePlus := p1AffineOpen_hom_eq f _
    subst hf
    simp
  · exact absurd (leOfHom f.hom) not_omegaPlus_le_omegaMinus
  · exact absurd (leOfHom f.hom) not_omegaPlus_le_omegaGeneric
  · exact absurd (leOfHom f.hom) not_omegaMinus_le_omegaPlus
  · have hf : f = 𝟙 p1AffineMinus := p1AffineOpen_hom_eq f _
    subst hf
    simp
  · exact absurd (leOfHom f.hom) not_omegaMinus_le_omegaGeneric
  · have hf : f = p1AffineGenericToPlus := p1AffineOpen_hom_eq f _
    subst hf
    apply ConcreteCategory.hom_ext
    intro φ
    simp only [types_comp_apply, types_id_apply, ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk]
    rw [p1F12PointsCoconeApp_plus, p1F12PointsCoconeApp_generic, p1AffinePointsFunctor_map,
      p1StructureSheaf_map_genericToPlus]
    change (p1StructureSheaf.{u}.obj.obj (Opposite.op omegaGeneric) ⟶ emOverF12 K) at φ
    rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · have hf : f = p1AffineGenericToMinus := p1AffineOpen_hom_eq f _
    subst hf
    apply ConcreteCategory.hom_ext
    intro φ
    simp only [types_comp_apply, types_id_apply, ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk]
    rw [p1F12PointsCoconeApp_minus, p1F12PointsCoconeApp_generic,
      p1F12PointsInl_rhoPlus_eq_inr_rhoMinus, p1AffinePointsFunctor_map,
      p1StructureSheaf_map_genericToMinus]
    change (p1StructureSheaf.{u}.obj.obj (Opposite.op omegaGeneric) ⟶ emOverF12 K) at φ
    rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · have hf : f = 𝟙 p1AffineGeneric := p1AffineOpen_hom_eq f _
    subst hf
    simp

/-- The canonical cocone over `p1AffinePointsFunctor K` with apex `P1F12Points K`. -/
@[expose] def p1F12PointsCocone (K : Type u) [Field K] :
    CategoryTheory.Limits.Cocone (p1AffinePointsFunctor K) where
  pt := P1F12Points K
  ι :=
    { app := fun U ↦ TypeCat.ofHom (p1F12PointsCoconeApp K U)
      naturality := fun _ _ f ↦ p1F12PointsCocone_naturality K f }

@[simp] theorem p1F12PointsCocone_pt (K : Type u) [Field K] :
    (p1F12PointsCocone K).pt = P1F12Points K := by rfl

theorem p1F12PointsCocone_ι_plus (K : Type u) [Field K]
    (φ : (p1AffinePointsFunctor K).obj p1AffinePlus) :
    (p1F12PointsCocone K).ι.app p1AffinePlus φ =
      p1F12PointsInl (eqToHom p1StructureSheaf_obj_omegaPlus.symm ≫ φ) :=
  p1F12PointsCoconeApp_plus K φ

theorem p1F12PointsCocone_ι_minus (K : Type u) [Field K]
    (φ : (p1AffinePointsFunctor K).obj p1AffineMinus) :
    (p1F12PointsCocone K).ι.app p1AffineMinus φ =
      p1F12PointsInr (eqToHom p1StructureSheaf_obj_omegaMinus.symm ≫ φ) :=
  p1F12PointsCoconeApp_minus K φ

theorem p1F12PointsCocone_ι_generic (K : Type u) [Field K]
    (φ : (p1AffinePointsFunctor K).obj p1AffineGeneric) :
    (p1F12PointsCocone K).ι.app p1AffineGeneric φ =
      p1F12PointsInl (p1RhoPlus.{u} ≫
        eqToHom p1StructureSheaf_obj_omegaGeneric.symm ≫ φ) :=
  p1F12PointsCoconeApp_generic K φ

/-- `p1F12PointsCocone K` is a colimit cocone, realizing `P1F12Points K` as the categorical
colimit $\varinjlim_{U \text{ affine}} \mathrm{Hom}_{\mathbf{F}_{1^2}}(\mathcal{O}_X(U), HK)$. -/
def isColimitP1F12PointsCocone (K : Type u) [Field K] :
    CategoryTheory.Limits.IsColimit (p1F12PointsCocone K) where
  desc s :=
    TypeCat.ofHom <| p1F12PointsLift
      (fun φ ↦ s.ι.app p1AffinePlus (eqToHom p1StructureSheaf_obj_omegaPlus ≫ φ))
      (fun φ ↦ s.ι.app p1AffineMinus (eqToHom p1StructureSheaf_obj_omegaMinus ≫ φ))
      (fun ψ ↦ by
        let ψ' : (p1AffinePointsFunctor K).obj p1AffineGeneric :=
          eqToHom p1StructureSheaf_obj_omegaGeneric ≫ ψ
        have hPlus := ConcreteCategory.congr_hom (s.w p1AffineGenericToPlus) ψ'
        have hMinus := ConcreteCategory.congr_hom (s.w p1AffineGenericToMinus) ψ'
        rw [types_comp_apply, p1AffinePointsFunctor_map] at hPlus hMinus
        have hPlusArg :
            p1StructureSheaf.{u}.obj.map p1AffineGenericToPlus.hom.op ≫ ψ' =
              eqToHom p1StructureSheaf_obj_omegaPlus ≫ p1RhoPlus.{u} ≫ ψ := by
          dsimp only [ψ']
          rw [p1StructureSheaf_map_genericToPlus, Category.assoc, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        have hMinusArg :
            p1StructureSheaf.{u}.obj.map p1AffineGenericToMinus.hom.op ≫ ψ' =
              eqToHom p1StructureSheaf_obj_omegaMinus ≫ p1RhoMinus.{u} ≫ ψ := by
          dsimp only [ψ']
          rw [p1StructureSheaf_map_genericToMinus, Category.assoc, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [hPlusArg] at hPlus
        rw [hMinusArg] at hMinus
        exact hPlus.trans hMinus.symm)
  fac s U := by
    have hU : U = p1AffinePlus ∨ U = p1AffineMinus ∨ U = p1AffineGeneric := by
      rcases U.property with h | h | h
      · exact Or.inl (ObjectProperty.FullSubcategory.ext h)
      · exact Or.inr (Or.inl (ObjectProperty.FullSubcategory.ext h))
      · exact Or.inr (Or.inr (ObjectProperty.FullSubcategory.ext h))
    rcases hU with rfl | rfl | rfl
    · apply ConcreteCategory.hom_ext
      intro φ
      rw [types_comp_apply, p1F12PointsCocone_ι_plus]
      change s.ι.app p1AffinePlus
          (eqToHom p1StructureSheaf_obj_omegaPlus ≫
            eqToHom p1StructureSheaf_obj_omegaPlus.symm ≫ φ) =
        s.ι.app p1AffinePlus φ
      congr 1
      change (p1StructureSheaf.{u}.obj.obj (Opposite.op omegaPlus) ⟶ emOverF12 K) at φ
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · apply ConcreteCategory.hom_ext
      intro φ
      rw [types_comp_apply, p1F12PointsCocone_ι_minus]
      change s.ι.app p1AffineMinus
          (eqToHom p1StructureSheaf_obj_omegaMinus ≫
            eqToHom p1StructureSheaf_obj_omegaMinus.symm ≫ φ) =
        s.ι.app p1AffineMinus φ
      congr 1
      change (p1StructureSheaf.{u}.obj.obj (Opposite.op omegaMinus) ⟶ emOverF12 K) at φ
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · apply ConcreteCategory.hom_ext
      intro φ
      rw [types_comp_apply, p1F12PointsCocone_ι_generic]
      have hPlus := ConcreteCategory.congr_hom (s.w p1AffineGenericToPlus) φ
      rw [types_comp_apply, p1AffinePointsFunctor_map] at hPlus
      have hArg :
          p1StructureSheaf.{u}.obj.map p1AffineGenericToPlus.hom.op ≫ φ =
            eqToHom p1StructureSheaf_obj_omegaPlus ≫ p1RhoPlus.{u} ≫
              eqToHom p1StructureSheaf_obj_omegaGeneric.symm ≫ φ := by
        change (p1StructureSheaf.{u}.obj.obj (Opposite.op omegaGeneric) ⟶ emOverF12 K) at φ
        rw [p1StructureSheaf_map_genericToPlus, Category.assoc, Category.assoc]
      exact (congrArg (s.ι.app p1AffinePlus) hArg.symm).trans hPlus
  uniq s m hm := by
    apply ConcreteCategory.hom_ext
    intro p
    refine p1F12Points_ind (fun φ ↦ ?_) (fun φ ↦ ?_) p
    · let φ' : (p1AffinePointsFunctor K).obj p1AffinePlus :=
        eqToHom p1StructureSheaf_obj_omegaPlus ≫ φ
      have h := ConcreteCategory.congr_hom (hm p1AffinePlus) φ'
      rw [types_comp_apply, p1F12PointsCocone_ι_plus] at h
      have hArg : eqToHom p1StructureSheaf_obj_omegaPlus.symm ≫ φ' = φ := by
        dsimp only [φ']
        rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [hArg] at h
      exact h
    · let φ' : (p1AffinePointsFunctor K).obj p1AffineMinus :=
        eqToHom p1StructureSheaf_obj_omegaMinus ≫ φ
      have h := ConcreteCategory.congr_hom (hm p1AffineMinus) φ'
      rw [types_comp_apply, p1F12PointsCocone_ι_minus] at h
      have hArg : eqToHom p1StructureSheaf_obj_omegaMinus.symm ≫ φ' = φ := by
        dsimp only [φ']
        rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [hArg] at h
      exact h

/-- Canonical equivalence identifying `P1F12Points K` with the categorical colimit
$\varinjlim_{U \text{ affine}} \mathrm{Hom}_{\mathbf{F}_{1^2}}(\mathcal{O}_X(U), HK)$. -/
def p1F12PointsEquivColimit (K : Type u) [Field K] :
    P1F12Points K ≃ CategoryTheory.Limits.colimit (p1AffinePointsFunctor K) :=
  ((isColimitP1F12PointsCocone K).coconePointUniqueUpToIso
    (CategoryTheory.Limits.colimit.isColimit (p1AffinePointsFunctor K))).toEquiv

theorem p1F12PointsEquivColimit_cocone_ι (K : Type u) [Field K] (U : P1AffineOpen)
    (φ : (p1AffinePointsFunctor K).obj U) :
    p1F12PointsEquivColimit K ((p1F12PointsCocone K).ι.app U φ) =
      CategoryTheory.Limits.colimit.ι (p1AffinePointsFunctor K) U φ := by
  have h := ConcreteCategory.congr_hom
    ((isColimitP1F12PointsCocone K).comp_coconePointUniqueUpToIso_hom
      (CategoryTheory.Limits.colimit.isColimit (p1AffinePointsFunctor K)) U) φ
  rw [types_comp_apply] at h
  exact h

end Papers.arxiv_2609_00299

end
