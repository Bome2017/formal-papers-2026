module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeo Koshitani and Taro Sakurai,
"Reciprocity for projective and injective direct summands", arXiv:2610.11276 (v1),
https://arxiv.org/abs/2610.11276.
Original paper copyright (c) 2026 Shigeo Koshitani and Taro Sakurai, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2610_11276/README.md.
-/

public import Mathlib.RingTheory.Finiteness.Prod
public import Papers.arxiv_2610_11276.OuterBimodule

/-!
# Example 4.2 and Non-Symmetric Split Algebra Witnesses

This module formalizes Example 4.2 ($N = D^* \otimes_F E$) and constructs a concrete
non-Frobenius, non-symmetric split algebra (`UpperTri2 F`) witnessing a skew bimodule $M \oplus N$
with nonzero reciprocity multiplicities that is not perfect (`st-cat.tex`, lines 587–642) in
`arXiv:2610.11276v1` (*Reciprocity for projective and injective direct summands*, by Shigeo
Koshitani and Taro Sakurai).

## Main declarations

- `Papers.arxiv_2610_11276.example42Bimodule`,
  `Papers.arxiv_2610_11276.isSkewBimodule_example42Bimodule`,
  `Papers.arxiv_2610_11276.reciprocity_example42Bimodule`: parametric Example 4.2.
- `Papers.arxiv_2610_11276.SimpleIsoClass`,
  `Papers.arxiv_2610_11276.example42CanonicalD`,
  `Papers.arxiv_2610_11276.example42CanonicalE`,
  `Papers.arxiv_2610_11276.example42CanonicalBimodule`: canonical semisimple modules $D$, $E$,
  and skew bimodule $N = D^* \otimes_F E$ (`st-cat.tex`, lines 591–601).
- `Papers.arxiv_2610_11276.example42Canonical_rightTensor_dichotomy`,
  `Papers.arxiv_2610_11276.example42Canonical_rightHom_dichotomy`,
  `Papers.arxiv_2610_11276.reciprocity_example42CanonicalBimodule`: exact piecewise dichotomies
  and zero multiplicities (`st-cat.tex`, lines 616–638).
- `Papers.arxiv_2610_11276.UpperTri2`,
  `Papers.arxiv_2610_11276.not_isFrobeniusAlgebra_upperTri2`,
  `Papers.arxiv_2610_11276.not_isSymmetricAlgebra_upperTri2`,
  `Papers.arxiv_2610_11276.exists_skew_not_perfect_nonzero_multiplicity`: non-symmetric split
  algebra witness showing $M \oplus N$ is skew, non-perfect, and has multiplicity $1$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_11276

open MulOpposite TauCeti

universe u

/-! ### Example 4.2: $N = D^* \otimes_F E$ (`st-cat.tex`, lines 588–639) -/

section Example42

/-- **Example 4.2 Bimodule (Parametric Form)**: $N = D^* \otimes_F E$ for a right `A`-module `D` and
a right `B`-module `E`. -/
def example42Bimodule (F D E : Type u) [CommRing F] [AddCommGroup D] [Module F D]
    [AddCommGroup E] [Module F E] : Type u :=
  OuterBimodule F (StandardDual F D) E

namespace Example42Instances

noncomputable instance instAddCommGroup {F D E : Type u} [CommRing F]
    [AddCommGroup D] [Module F D] [AddCommGroup E] [Module F E] :
    AddCommGroup (example42Bimodule F D E) :=
  OuterBimodule.instAddCommGroup

noncomputable instance instModuleBase {F D E : Type u} [CommRing F]
    [AddCommGroup D] [Module F D] [AddCommGroup E] [Module F E] :
    Module F (example42Bimodule F D E) :=
  OuterBimodule.instModuleBase

noncomputable instance instModuleLeft {F A D E : Type u} [CommRing F] [Ring A] [Algebra F A]
    [AddCommGroup D] [Module F D] [Module Aᵐᵒᵖ D] [IsScalarTower F Aᵐᵒᵖ D]
    [AddCommGroup E] [Module F E] :
    Module A (example42Bimodule F D E) :=
  OuterBimodule.instModuleLeft

noncomputable instance instModuleRight {F B D E : Type u} [CommRing F] [Ring B] [Algebra F B]
    [AddCommGroup D] [Module F D] [AddCommGroup E] [Module F E] [Module Bᵐᵒᵖ E]
    [IsScalarTower F Bᵐᵒᵖ E] :
    Module Bᵐᵒᵖ (example42Bimodule F D E) :=
  OuterBimodule.instModuleRight

instance instIsScalarTowerLeft {F A D E : Type u} [CommRing F] [Ring A] [Algebra F A]
    [AddCommGroup D] [Module F D] [Module Aᵐᵒᵖ D] [IsScalarTower F Aᵐᵒᵖ D]
    [AddCommGroup E] [Module F E] :
    IsScalarTower F A (example42Bimodule F D E) :=
  OuterBimodule.instIsScalarTowerLeft

instance instIsScalarTowerRight {F B D E : Type u} [CommRing F] [Ring B] [Algebra F B]
    [AddCommGroup D] [Module F D] [AddCommGroup E] [Module F E] [Module Bᵐᵒᵖ E]
    [IsScalarTower F Bᵐᵒᵖ E] :
    IsScalarTower F Bᵐᵒᵖ (example42Bimodule F D E) :=
  OuterBimodule.instIsScalarTowerRight

instance instSMulCommClassBimodule {F A B D E : Type u} [CommRing F]
    [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    [AddCommGroup D] [Module F D] [Module Aᵐᵒᵖ D] [IsScalarTower F Aᵐᵒᵖ D]
    [AddCommGroup E] [Module F E] [Module Bᵐᵒᵖ E] [IsScalarTower F Bᵐᵒᵖ E] :
    SMulCommClass A Bᵐᵒᵖ (example42Bimodule F D E) :=
  OuterBimodule.instSMulCommClassBimodule

instance instFinite {F B D E : Type u} [Field F] [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup D] [Module F D] [FiniteDimensional F D]
    [AddCommGroup E] [Module F E] [Module Bᵐᵒᵖ E] [IsScalarTower F Bᵐᵒᵖ E] [Module.Finite Bᵐᵒᵖ E] :
    Module.Finite Bᵐᵒᵖ (example42Bimodule F D E) :=
  OuterBimodule.instFiniteRight F B _ _

end Example42Instances

/-- Duality $\mathrm{Dual}_F(X \otimes_A D^*) \simeq_F \mathrm{Hom}_A(X, D)$ for a right `A`-module
`X` and finite-dimensional right `A`-module `D`. -/
noncomputable def dualBalancedStandardDualEquiv (F A X D : Type u) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup X] [Module F X] [Module Aᵐᵒᵖ X] [IsScalarTower F Aᵐᵒᵖ X]
    [AddCommGroup D] [Module F D] [Module Aᵐᵒᵖ D] [IsScalarTower F Aᵐᵒᵖ D] [FiniteDimensional F D] :
    have : SMulCommClass Aᵐᵒᵖ F D := SMulCommClass.symm F Aᵐᵒᵖ D
    Module.Dual F (BalancedTensorProduct F A X (StandardDual F D)) ≃ₗ[F] (X →ₗ[Aᵐᵒᵖ] D) := by
  let _ : SMulCommClass Aᵐᵒᵖ F D := SMulCommClass.symm F Aᵐᵒᵖ D
  let evD := StandardDual.bidualEquivRight F A D
  refine LinearEquiv.ofLinearMap
    { toFun := fun ψ ↦ evD.symm.toLinearMap ∘ₗ
        { toFun := fun x ↦ (StandardDual.equivDual F (StandardDual F D)).symm
            { toFun := fun δ ↦ ψ (BalancedTensorProduct.tmul F A x δ)
              map_add' := fun δ₁ δ₂ ↦ by rw [BalancedTensorProduct.tmul_add, map_add]
              map_smul' := fun c δ ↦ by simp }
          map_add' := fun x₁ x₂ ↦ StandardDual.ext fun δ ↦ by
            simp [BalancedTensorProduct.add_tmul]
          map_smul' := fun a x ↦ StandardDual.ext fun δ ↦ by
            simp only [RingHom.id_apply, LinearEquiv.apply_symm_apply, LinearMap.coe_mk,
              AddHom.coe_mk, StandardDual.smul_op_apply]
            rw [← BalancedTensorProduct.balance F A a.unop x δ, op_unop] }
      map_add' := fun ψ₁ ψ₂ ↦ LinearMap.ext fun x ↦ evD.injective <| StandardDual.ext fun δ ↦ by
        simp [evD]
      map_smul' := fun c ψ ↦ LinearMap.ext fun x ↦ evD.injective <| StandardDual.ext fun δ ↦ by
        dsimp only [evD]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
          LinearEquiv.apply_symm_apply, RingHom.id_apply, StandardDual.bidualEquivRight_apply,
          LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul]
        rw [← StandardDual.bidualEquivRight_apply F A D]
        simp }
    { toFun := fun g ↦ BalancedTensorProduct.lift
        { toFun := fun x ↦
            { toFun := fun δ ↦ StandardDual.equivDual F D δ (g x)
              map_add' := fun δ₁ δ₂ ↦ by simp
              map_smul' := fun c δ ↦ by simp }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun δ ↦ by simp
          map_smul' := fun c x ↦ LinearMap.ext fun δ ↦ by
            simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
            rw [← IsScalarTower.algebraMap_smul Aᵐᵒᵖ c x, g.map_smul,
              IsScalarTower.algebraMap_smul, map_smul] }
        (fun a x δ ↦ by simp [StandardDual.smul_left_apply])
      map_add' := fun g₁ g₂ ↦ BalancedTensorProduct.hom_ext fun x δ ↦ by simp
      map_smul' := fun c g ↦ BalancedTensorProduct.hom_ext fun x δ ↦ by simp }
    (LinearMap.ext fun g ↦ LinearMap.ext fun x ↦ evD.injective <| StandardDual.ext fun δ ↦ by
      simp [evD])
    (LinearMap.ext fun ψ ↦ BalancedTensorProduct.hom_ext fun x δ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        BalancedTensorProduct.lift_tmul, LinearEquiv.coe_coe, LinearMap.id_apply]
      rw [← StandardDual.bidualEquivRight_apply F A D]
      change StandardDual.equivDual F _ (evD (evD.symm _)) δ = _
      simp)

/-- Vanishing $N \otimes_B B^* \simeq 0$ (`Subsingleton`) when $\mathrm{Hom}_B(E, B) = 0$. -/
theorem subsingleton_leftTensor_example42Bimodule {F A B D E : Type u} [Field F]
    [Ring A] [Algebra F A] [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup D] [Module F D] [Module Aᵐᵒᵖ D] [IsScalarTower F Aᵐᵒᵖ D]
    [AddCommGroup E] [Module F E] [Module Bᵐᵒᵖ E] [IsScalarTower F Bᵐᵒᵖ E]
    (hE : Subsingleton (E →ₗ[Bᵐᵒᵖ] B)) :
    Subsingleton (LeftTensor F B (example42Bimodule F D E) (StandardDual F B)) := by
  have : SMulCommClass Bᵐᵒᵖ F B := SMulCommClass.symm F Bᵐᵒᵖ B
  have hsubD : Subsingleton (Module.Dual F (BalancedTensorProduct F B E (StandardDual F B))) :=
    (dualBalancedStandardDualEquiv F B E B).toEquiv.subsingleton
  have hsubB : Subsingleton (BalancedTensorProduct F B E (StandardDual F B)) :=
    ⟨fun x y ↦ sub_eq_zero.mp <| (Module.forall_dual_apply_eq_zero_iff F (x - y)).mp
      fun f ↦ by rw [Subsingleton.elim f 0]; rfl⟩
  exact (leftTensorOuterBimoduleEquiv F A B (StandardDual F D) E
    (StandardDual F B)).toEquiv.subsingleton

/-- Vanishing $A^* \otimes_A N \simeq 0$ (`Subsingleton`) when $\mathrm{Hom}_A(A^*, D) = 0$. -/
theorem subsingleton_rightTensor_example42Bimodule {F A B D E : Type u} [Field F]
    [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    [AddCommGroup D] [Module F D] [Module Aᵐᵒᵖ D] [IsScalarTower F Aᵐᵒᵖ D] [FiniteDimensional F D]
    [AddCommGroup E] [Module F E] [Module Bᵐᵒᵖ E] [IsScalarTower F Bᵐᵒᵖ E]
    (hD : Subsingleton (StandardDual F A →ₗ[Aᵐᵒᵖ] D)) :
    Subsingleton (RightTensor F A (StandardDual F A) (example42Bimodule F D E)) := by
  have : SMulCommClass Aᵐᵒᵖ F D := SMulCommClass.symm F Aᵐᵒᵖ D
  have hsubD : Subsingleton (Module.Dual F
      (BalancedTensorProduct F A (StandardDual F A) (StandardDual F D))) :=
    (dualBalancedStandardDualEquiv F A (StandardDual F A) D).toEquiv.subsingleton
  have hsubA : Subsingleton (BalancedTensorProduct F A (StandardDual F A) (StandardDual F D)) :=
    ⟨fun x y ↦ sub_eq_zero.mp <| (Module.forall_dual_apply_eq_zero_iff F (x - y)).mp
      fun f ↦ by rw [Subsingleton.elim f 0]; rfl⟩
  exact (rightTensorOuterBimoduleEquiv F A B (StandardDual F A)
    (StandardDual F D) E).toEquiv.subsingleton

/-- **Example 4.2 (Skewness)**: when $\mathrm{Hom}_A(A^*, D) = 0$ and $\mathrm{Hom}_B(E, B) = 0$,
$N = D^* \otimes_F E$ is a skew `(A, B)`-bimodule. -/
theorem isSkewBimodule_example42Bimodule {F A B D E : Type u} [Field F]
    [Ring A] [Algebra F A] [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup D] [Module F D] [Module Aᵐᵒᵖ D] [IsScalarTower F Aᵐᵒᵖ D] [FiniteDimensional F D]
    [AddCommGroup E] [Module F E] [Module Bᵐᵒᵖ E] [IsScalarTower F Bᵐᵒᵖ E]
    (hD : Subsingleton (StandardDual F A →ₗ[Aᵐᵒᵖ] D)) (hE : Subsingleton (E →ₗ[Bᵐᵒᵖ] B)) :
    IsSkewBimodule F A B (example42Bimodule F D E) := by
  have hL := subsingleton_leftTensor_example42Bimodule (F := F) (A := A) (D := D) hE
  have hR := subsingleton_rightTensor_example42Bimodule (F := F) (B := B) (E := E) hD
  exact ⟨Module.Projective.of_split (0 : _ →ₗ[A] (Fin 0 → A)) 0
      (LinearMap.ext fun x ↦ hL.elim _ x),
    Module.Projective.of_split (0 : _ →ₗ[Bᵐᵒᵖ] (Fin 0 → Bᵐᵒᵖ)) 0
      (LinearMap.ext fun x ↦ hR.elim _ x)⟩

/-- Every nontrivial finitely generated projective right `B`-module admits a nonzero right
`B`-linear map to `B`. -/
theorem exists_ne_zero_hom_self_of_projective {B P : Type u} [Ring B] [AddCommGroup P]
    [Module Bᵐᵒᵖ P] [Module.Finite Bᵐᵒᵖ P] [Module.Projective Bᵐᵒᵖ P] [Nontrivial P] :
    ∃ g : P →ₗ[Bᵐᵒᵖ] B, g ≠ 0 := by
  obtain ⟨d, p, s, -, hs_inj, -⟩ := Module.Finite.exists_comp_eq_id_of_projective Bᵐᵒᵖ P
  obtain ⟨x, hx⟩ := exists_ne (0 : P)
  have hsx : s x ≠ 0 := fun h0 ↦ hx (hs_inj (h0.trans s.map_zero.symm))
  have hex : ∃ i : Fin d, (s x i).unop ≠ 0 := by
    by_contra! hall
    exact hsx (funext fun i ↦ MulOpposite.unop_injective (hall i))
  obtain ⟨i, hi⟩ := hex
  let eOp : Bᵐᵒᵖ →ₗ[Bᵐᵒᵖ] B :=
    { toFun := MulOpposite.unop, map_add' := fun _ _ ↦ rfl
      map_smul' := fun b y ↦ by simp [MulOpposite.smul_eq_mul_unop] }
  refine ⟨eOp ∘ₗ LinearMap.proj i ∘ₗ s, fun h0 ↦ hi (by simpa [eOp] using LinearMap.congr_fun h0 x)⟩

/-- If $\mathrm{Hom}_B(E, B) = 0$ and `E` is finitely generated over a finite-dimensional algebra
`B`, then `E` is projective-free (`Module.IsProjectiveFree Bᵐᵒᵖ E`). -/
theorem isProjectiveFree_of_subsingleton_hom_self {F B E : Type u} [Field F] [Ring B] [Algebra F B]
    [FiniteDimensional F B] [AddCommGroup E] [Module F E] [Module Bᵐᵒᵖ E] [IsScalarTower F Bᵐᵒᵖ E]
    [Module.Finite Bᵐᵒᵖ E] (hE : Subsingleton (E →ₗ[Bᵐᵒᵖ] B)) :
    Module.IsProjectiveFree Bᵐᵒᵖ E :=
  Module.isProjectiveFree_iff_forall_split.mpr fun {Q} _ _ _ i r hri ↦ by
    let _ : Module F Q := Module.compHom Q (algebraMap F Bᵐᵒᵖ)
    have : IsScalarTower F Bᵐᵒᵖ Q := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have : FiniteDimensional F Bᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := B))
    have : FiniteDimensional F E := Module.Finite.trans Bᵐᵒᵖ E
    have hri_surj : Function.Surjective r := Function.LeftInverse.surjective
      fun q ↦ LinearMap.congr_fun hri q
    have : FiniteDimensional F Q := Module.Finite.of_surjective (r.restrictScalars F) hri_surj
    have : Module.Finite Bᵐᵒᵖ Q := Module.Finite.of_restrictScalars_finite F Bᵐᵒᵖ Q
    by_contra hQ
    have : Nontrivial Q := not_subsingleton_iff_nontrivial.mp hQ
    obtain ⟨g, hg⟩ := exists_ne_zero_hom_self_of_projective (B := B) (P := Q)
    have hgr0 : g ∘ₗ r = 0 := Subsingleton.elim _ 0
    exact hg <| LinearMap.ext fun q ↦ by
      have hrq : r (i q) = q := LinearMap.congr_fun hri q
      have hg0 : g (r (i q)) = 0 := LinearMap.congr_fun hgr0 (i q)
      simpa [hrq] using hg0

/-- **Example 4.2 (Zero Reciprocity Multiplicities)**: for $N = D^* \otimes_F E$ with
$\mathrm{Hom}_A(A^*, D) = 0$ and $\mathrm{Hom}_B(E, B) = 0$, both $[P(T) \mid S \otimes_A N]$ and
$[I(S) \mid \mathrm{Hom}_B(N, T)]$ vanish (`st-cat.tex`, lines 636–638). -/
theorem reciprocity_example42Bimodule {F A B D E S T : Type u} [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup D] [Module F D] [Module Aᵐᵒᵖ D] [IsScalarTower F Aᵐᵒᵖ D] [FiniteDimensional F D]
    [AddCommGroup E] [Module F E] [Module Bᵐᵒᵖ E] [IsScalarTower F Bᵐᵒᵖ E] [Module.Finite Bᵐᵒᵖ E]
    [AddCommGroup S] [Module F S] [Module Aᵐᵒᵖ S] [IsScalarTower F Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S]
    [AddCommGroup T] [Module F T] [Module Bᵐᵒᵖ T] [IsScalarTower F Bᵐᵒᵖ T] [IsSimpleModule Bᵐᵒᵖ T]
    (hD : Subsingleton (StandardDual F A →ₗ[Aᵐᵒᵖ] D)) (hE : Subsingleton (E →ₗ[Bᵐᵒᵖ] B)) :
    indecomposableMultiplicity Bᵐᵒᵖ (RightTensor F A S (example42Bimodule F D E))
        (projectiveCover F B T) = 0 ∧
    indecomposableMultiplicity Aᵐᵒᵖ (RightHom F B (example42Bimodule F D E) T)
        (injectiveHull F A S) = 0 := by
  have : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
  have : FiniteDimensional F S := finiteDimensional_of_isSimpleModule F A S
  have hcovT := isProjectiveCover_projectiveCoverπ F B T
  have hPF : Module.IsProjectiveFree Bᵐᵒᵖ E := isProjectiveFree_of_subsingleton_hom_self (F := F) hE
  let _ : IsArtinian Bᵐᵒᵖ E := isArtinian_right_of_finite F B E
  let _ : IsNoetherian Bᵐᵒᵖ E := isNoetherian_right_of_finite F B E
  have hE0 : indecomposableMultiplicity Bᵐᵒᵖ E (projectiveCover F B T) = 0 :=
    (indecomposableMultiplicity_eq_zero_iff_not_exists_split hcovT.isIndecomposableModule).mpr
      fun ⟨i, r, hri⟩ ↦ by
        have : Subsingleton (projectiveCover F B T) := hPF.subsingleton_of_split hri
        have : Nontrivial (projectiveCover F B T) := hcovT.isIndecomposableModule.nontrivial
        exact false_of_nontrivial_of_subsingleton (projectiveCover F B T)
  have hLHS : indecomposableMultiplicity Bᵐᵒᵖ (RightTensor F A S (example42Bimodule F D E))
      (projectiveCover F B T) = 0 := by
    change indecomposableMultiplicity Bᵐᵒᵖ
      (RightTensor F A S (OuterBimodule F (StandardDual F D) E)) (projectiveCover F B T) = 0
    rw [indecomposableMultiplicity_eq_of_linearEquiv (N := projectiveCover F B T)
        (rightTensorOuterBimoduleEquiv F A B S (StandardDual F D) E),
      indecomposableMultiplicity_outerBimodule_right, hE0, mul_zero]
  refine ⟨hLHS, ?_⟩
  have hrec := reciprocity_mul_finrank_end (S := S) (T := T)
    (isSkewBimodule_example42Bimodule (F := F) hD hE)
  rw [hLHS, zero_mul] at hrec
  let _ : SMulCommClass Aᵐᵒᵖ F S := SMulCommClass.symm F Aᵐᵒᵖ S
  have : FiniteDimensional F (Module.End Aᵐᵒᵖ S) := finiteDimensional_linearMap_right F A S S
  have _ : Nontrivial S := IsSimpleModule.nontrivial Aᵐᵒᵖ S
  have hEndPos : 0 < Module.finrank F (Module.End Aᵐᵒᵖ S) := Module.finrank_pos
  exact (mul_eq_zero.mp hrec.symm).resolve_right hEndPos.ne'

/-! ### Canonical semisimple construction of $D$, $E$, and $N$ (`st-cat.tex`, lines 591–632) -/

/-- Maximal right ideals of `A` packaged via simplicity of the quotient right `A`-module. -/
def MaxRightSubmodule (A : Type u) [Ring A] : Type u :=
  {I : Submodule Aᵐᵒᵖ Aᵐᵒᵖ // IsSimpleModule Aᵐᵒᵖ (Aᵐᵒᵖ ⧸ I)}

/-- Isomorphism equivalence relation on `MaxRightSubmodule A`. -/
def maxRightSubmoduleSetoid (A : Type u) [Ring A] : Setoid (MaxRightSubmodule A) where
  r I J := Nonempty ((Aᵐᵒᵖ ⧸ I.1) ≃ₗ[Aᵐᵒᵖ] (Aᵐᵒᵖ ⧸ J.1))
  iseqv :=
    { refl := fun _ ↦ ⟨LinearEquiv.refl Aᵐᵒᵖ _⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Set of isomorphism classes $\mathrm{Irr}(A)$ of simple right `A`-modules. -/
def SimpleIsoClass (A : Type u) [Ring A] : Type u :=
  Quotient (maxRightSubmoduleSetoid A)

/-- Canonical representative simple right `A`-module of a class in `SimpleIsoClass A`. -/
noncomputable def SimpleIsoClass.rep {A : Type u} [Ring A] (c : SimpleIsoClass A) : Type u :=
  Aᵐᵒᵖ ⧸ (Quotient.out c).1

namespace SimpleIsoClass

noncomputable instance {A : Type u} [Ring A] (c : SimpleIsoClass A) : AddCommGroup c.rep :=
  inferInstanceAs (AddCommGroup (Aᵐᵒᵖ ⧸ (Quotient.out c).1))

noncomputable instance {A : Type u} [Ring A] (c : SimpleIsoClass A) : Module Aᵐᵒᵖ c.rep :=
  inferInstanceAs (Module Aᵐᵒᵖ (Aᵐᵒᵖ ⧸ (Quotient.out c).1))

instance {A : Type u} [Ring A] (c : SimpleIsoClass A) : IsSimpleModule Aᵐᵒᵖ c.rep :=
  (Quotient.out c).2

noncomputable instance {F A : Type u} [CommRing F] [Ring A] [Algebra F A] (c : SimpleIsoClass A) :
    Module F c.rep :=
  inferInstanceAs (Module F (Aᵐᵒᵖ ⧸ (Quotient.out c).1))

instance {F A : Type u} [CommRing F] [Ring A] [Algebra F A] (c : SimpleIsoClass A) :
    IsScalarTower F Aᵐᵒᵖ c.rep :=
  inferInstanceAs (IsScalarTower F Aᵐᵒᵖ (Aᵐᵒᵖ ⧸ (Quotient.out c).1))

/-- Every simple right `A`-module is isomorphic to `c.rep` for a unique `c : SimpleIsoClass A`. -/
theorem existsUnique_equiv {A S : Type u} [Ring A] [AddCommGroup S] [Module Aᵐᵒᵖ S]
    [IsSimpleModule Aᵐᵒᵖ S] :
    ∃! c : SimpleIsoClass A, Nonempty (c.rep ≃ₗ[Aᵐᵒᵖ] S) := by
  have _ : Nontrivial S := IsSimpleModule.nontrivial Aᵐᵒᵖ S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  let f : Aᵐᵒᵖ →ₗ[Aᵐᵒᵖ] S := LinearMap.toSpanSingleton Aᵐᵒᵖ S s
  have hf_surj : Function.Surjective f := IsSimpleModule.toSpanSingleton_surjective Aᵐᵒᵖ hs
  let e : (Aᵐᵒᵖ ⧸ LinearMap.ker f) ≃ₗ[Aᵐᵒᵖ] S := f.quotKerEquivOfSurjective hf_surj
  let I₀ : MaxRightSubmodule A := ⟨LinearMap.ker f, IsSimpleModule.congr e⟩
  let c₀ : SimpleIsoClass A := Quotient.mk (maxRightSubmoduleSetoid A) I₀
  have hOut : maxRightSubmoduleSetoid A (Quotient.out c₀) I₀ :=
    @Quotient.mk_out _ (maxRightSubmoduleSetoid A) I₀
  obtain ⟨eOut⟩ := hOut
  refine ⟨c₀, ⟨eOut.trans e⟩, fun c₁ ⟨e₁⟩ ↦ ?_⟩
  exact Quotient.out_equiv_out.mp ⟨e₁.trans (eOut.trans e).symm⟩

/-- Over a finite-dimensional `F`-algebra `A`, `SimpleIsoClass A` is finite. -/
theorem finite_of_finiteDimensional (F A : Type u) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] : Finite (SimpleIsoClass A) := by
  have : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
  let _ : IsArtinian Aᵐᵒᵖ Aᵐᵒᵖ := isArtinian_of_tower F inferInstance
  let _ : IsNoetherian Aᵐᵒᵖ Aᵐᵒᵖ := isNoetherian_of_tower F inferInstance
  let hdecomp := exists_isInternal_isIndecomposableModule (A := Aᵐᵒᵖ) (M := Aᵐᵒᵖ)
  let s : Finset (Submodule Aᵐᵒᵖ Aᵐᵒᵖ) := hdecomp.choose
  have hex_mem : ∀ c : SimpleIsoClass A,
      ∃ P : s, Nonempty (P.1 ≃ₗ[Aᵐᵒᵖ] projectiveCover F A c.rep) := fun c ↦ by
    have hcov := isProjectiveCover_projectiveCoverπ F A c.rep
    let q : Aᵐᵒᵖ →ₗ[Aᵐᵒᵖ] c.rep := (Quotient.out c).1.mkQ
    have hq_surj : Function.Surjective q := Submodule.mkQ_surjective _
    obtain ⟨g, hg⟩ := Module.projective_lifting_property (projectiveCoverπ F A c.rep) q
      hcov.surjective
    have hsup_top : LinearMap.ker (projectiveCoverπ F A c.rep) ⊔ LinearMap.range g = ⊤ := by
      refine Submodule.eq_top_iff'.mpr fun p ↦ ?_
      obtain ⟨a, ha⟩ := hq_surj (projectiveCoverπ F A c.rep p)
      refine Submodule.mem_sup.mpr ⟨p - g a, ?_, g a, ⟨a, rfl⟩, sub_add_cancel p (g a)⟩
      have hga : projectiveCoverπ F A c.rep (g a) = q a := LinearMap.congr_fun hg a
      rw [LinearMap.mem_ker, map_sub, hga, ha, sub_self]
    have hg_surj : Function.Surjective g := LinearMap.range_eq_top.mp
      (isSuperfluous_iff.mp hcov.isSuperfluous_ker _ hsup_top)
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property g LinearMap.id hg_surj
    have hmult_ne : indecomposableMultiplicity Aᵐᵒᵖ Aᵐᵒᵖ (projectiveCover F A c.rep) ≠ 0 := by
      intro h0
      exact (indecomposableMultiplicity_eq_zero_iff_not_exists_split
        hcov.isIndecomposableModule).mp h0 ⟨σ, g, hσ⟩
    rw [← decompositionMultiplicity_eq_indecomposableMultiplicity hdecomp.choose_spec.1
      hdecomp.choose_spec.2, decompositionMultiplicity_def] at hmult_ne
    have hne : Nonempty {P : Submodule Aᵐᵒᵖ Aᵐᵒᵖ //
        P ∈ s ∧ Nonempty (P ≃ₗ[Aᵐᵒᵖ] projectiveCover F A c.rep)} := by
      by_contra hEmp
      have _ : IsEmpty {P : Submodule Aᵐᵒᵖ Aᵐᵒᵖ //
          P ∈ s ∧ Nonempty (P ≃ₗ[Aᵐᵒᵖ] projectiveCover F A c.rep)} := not_nonempty_iff.mp hEmp
      exact hmult_ne (Nat.card_eq_zero.mpr (Or.inl inferInstance))
    obtain ⟨⟨P, hPs, hPeq⟩⟩ := hne
    exact ⟨⟨P, hPs⟩, hPeq⟩
  refine Finite.of_injective (fun c : SimpleIsoClass A ↦ (hex_mem c).choose) fun c₁ c₂ hEq ↦ ?_
  obtain ⟨e₁⟩ := (hex_mem c₁).choose_spec
  obtain ⟨e₂⟩ := (hex_mem c₂).choose_spec
  have hEqSub : (hex_mem c₁).choose.1 = (hex_mem c₂).choose.1 := congrArg Subtype.val hEq
  let eSub : (hex_mem c₁).choose.1 ≃ₗ[Aᵐᵒᵖ] (hex_mem c₂).choose.1 := LinearEquiv.ofEq _ _ hEqSub
  obtain ⟨eRep⟩ := (nonempty_projectiveCover_linearEquiv_iff F A c₁.rep c₂.rep).mp
    ⟨e₁.symm.trans (eSub.trans e₂)⟩
  exact Quotient.out_equiv_out.mp ⟨eRep⟩

end SimpleIsoClass

/-- Index type $\{U \in \mathrm{Irr}(A) \mid \mathrm{Hom}_A(A^*, U) = 0\}$ from Example 4.2. -/
@[ext]
structure Example42IndexD (F A : Type u) [CommRing F] [Ring A] [Algebra F A] : Type u where
  /-- Underlying isomorphism class of simple right `A`-modules. -/
  cls : SimpleIsoClass A
  /-- Vanishing condition $\mathrm{Hom}_A(A^*, U) = 0$. -/
  sub : Subsingleton (StandardDual F A →ₗ[Aᵐᵒᵖ] cls.rep)

/-- Index type $\{V \in \mathrm{Irr}(B) \mid \mathrm{Hom}_B(V, B) = 0\}$ from Example 4.2. -/
@[ext]
structure Example42IndexE (F B : Type u) [CommRing F] [Ring B] [Algebra F B] : Type u where
  /-- Underlying isomorphism class of simple right `B`-modules. -/
  cls : SimpleIsoClass B
  /-- Vanishing condition $\mathrm{Hom}_B(V, B) = 0$. -/
  sub : Subsingleton (cls.rep →ₗ[Bᵐᵒᵖ] B)

/-- Canonical semisimple right `A`-module $D = \bigoplus_{U \in \mathrm{Irr}(A),\,
\mathrm{Hom}_A(A^*, U) = 0} U$ from Example 4.2 (`st-cat.tex`, line 592). -/
noncomputable def example42CanonicalD (F A : Type u) [CommRing F] [Ring A] [Algebra F A] : Type u :=
  ∀ i : Example42IndexD F A, i.cls.rep

/-- Canonical semisimple right `B`-module $E = \bigoplus_{V \in \mathrm{Irr}(B),\,
\mathrm{Hom}_B(V, B) = 0} V$ from Example 4.2 (`st-cat.tex`, line 594). -/
noncomputable def example42CanonicalE (F B : Type u) [CommRing F] [Ring B] [Algebra F B] : Type u :=
  ∀ j : Example42IndexE F B, j.cls.rep

namespace Example42CanonicalInstances

noncomputable instance instAddCommGroupD {F A : Type u} [CommRing F] [Ring A] [Algebra F A] :
    AddCommGroup (example42CanonicalD F A) := Pi.addCommGroup
noncomputable instance instModuleBaseD {F A : Type u} [CommRing F] [Ring A] [Algebra F A] :
    Module F (example42CanonicalD F A) := Pi.module _ _ _
noncomputable instance instModuleRightD {F A : Type u} [CommRing F] [Ring A] [Algebra F A] :
    Module Aᵐᵒᵖ (example42CanonicalD F A) := Pi.module _ _ _
instance instIsScalarTowerD {F A : Type u} [CommRing F] [Ring A] [Algebra F A] :
    IsScalarTower F Aᵐᵒᵖ (example42CanonicalD F A) := Pi.isScalarTower

noncomputable instance instAddCommGroupE {F B : Type u} [CommRing F] [Ring B] [Algebra F B] :
    AddCommGroup (example42CanonicalE F B) := Pi.addCommGroup
noncomputable instance instModuleBaseE {F B : Type u} [CommRing F] [Ring B] [Algebra F B] :
    Module F (example42CanonicalE F B) := Pi.module _ _ _
noncomputable instance instModuleRightE {F B : Type u} [CommRing F] [Ring B] [Algebra F B] :
    Module Bᵐᵒᵖ (example42CanonicalE F B) := Pi.module _ _ _
instance instIsScalarTowerE {F B : Type u} [CommRing F] [Ring B] [Algebra F B] :
    IsScalarTower F Bᵐᵒᵖ (example42CanonicalE F B) := Pi.isScalarTower

instance instFiniteIndexD {F A : Type u} [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] : Finite (Example42IndexD F A) := by
  have _ : Finite (SimpleIsoClass A) := SimpleIsoClass.finite_of_finiteDimensional F A
  exact Finite.of_injective Example42IndexD.cls fun _ _ h ↦ Example42IndexD.ext h

instance instFiniteIndexE {F B : Type u} [Field F] [Ring B] [Algebra F B]
    [FiniteDimensional F B] : Finite (Example42IndexE F B) := by
  have _ : Finite (SimpleIsoClass B) := SimpleIsoClass.finite_of_finiteDimensional F B
  exact Finite.of_injective Example42IndexE.cls fun _ _ h ↦ Example42IndexE.ext h

instance instFiniteDimensionalD {F A : Type u} [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] : FiniteDimensional F (example42CanonicalD F A) := by
  have _ : ∀ i : Example42IndexD F A, FiniteDimensional F i.cls.rep :=
    fun i ↦ finiteDimensional_of_isSimpleModule F A i.cls.rep
  exact Module.Finite.pi

instance instFiniteDimensionalE {F B : Type u} [Field F] [Ring B] [Algebra F B]
    [FiniteDimensional F B] : FiniteDimensional F (example42CanonicalE F B) := by
  have _ : ∀ j : Example42IndexE F B, FiniteDimensional F j.cls.rep :=
    fun j ↦ finiteDimensional_of_isSimpleModule F B j.cls.rep
  exact Module.Finite.pi

instance instFiniteRightE {F B : Type u} [Field F] [Ring B] [Algebra F B]
    [FiniteDimensional F B] : Module.Finite Bᵐᵒᵖ (example42CanonicalE F B) :=
  Module.Finite.of_restrictScalars_finite F Bᵐᵒᵖ (example42CanonicalE F B)

end Example42CanonicalInstances

/-- Canonical `j`-th direct-summand embedding into `example42CanonicalE F B`. -/
noncomputable def example42SingleE {F B : Type u} [CommRing F] [Ring B] [Algebra F B]
    [DecidableEq (Example42IndexE F B)] (j : Example42IndexE F B) :
    j.cls.rep →ₗ[Bᵐᵒᵖ] example42CanonicalE F B :=
  LinearMap.single Bᵐᵒᵖ (fun k : Example42IndexE F B ↦ k.cls.rep) j

theorem proj_comp_example42SingleE_eq_id {F B : Type u} [CommRing F] [Ring B] [Algebra F B]
    [DecidableEq (Example42IndexE F B)] (j : Example42IndexE F B) :
    LinearMap.proj (R := Bᵐᵒᵖ) (φ := fun k : Example42IndexE F B ↦ k.cls.rep) j ∘ₗ
      example42SingleE j = LinearMap.id :=
  LinearMap.ext fun x ↦ Pi.single_eq_same (M := fun k : Example42IndexE F B ↦ k.cls.rep) j x

theorem proj_example42SingleE_of_ne {F B : Type u} [CommRing F] [Ring B] [Algebra F B]
    [DecidableEq (Example42IndexE F B)] {j k : Example42IndexE F B} (hkj : k ≠ j)
    (x : j.cls.rep) :
    LinearMap.proj (R := Bᵐᵒᵖ) (φ := fun i : Example42IndexE F B ↦ i.cls.rep) k
      (example42SingleE j x) = 0 :=
  Pi.single_eq_of_ne (M := fun i : Example42IndexE F B ↦ i.cls.rep) hkj x

theorem example42CanonicalE_eq_sum {F B : Type u} [CommRing F] [Ring B] [Algebra F B]
    [Fintype (Example42IndexE F B)] [DecidableEq (Example42IndexE F B)]
    (e : example42CanonicalE F B) :
    e = ∑ j : Example42IndexE F B, example42SingleE j (e j) := by
  funext k
  have hproj : LinearMap.proj (R := Bᵐᵒᵖ) (φ := fun i : Example42IndexE F B ↦ i.cls.rep) k
      (∑ j : Example42IndexE F B, example42SingleE j (e j)) =
      ∑ j : Example42IndexE F B,
        LinearMap.proj (R := Bᵐᵒᵖ) (φ := fun i : Example42IndexE F B ↦ i.cls.rep) k
          (example42SingleE j (e j)) :=
    map_sum _ _ _
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ proj_example42SingleE_of_ne hjk.symm (e j))
    (fun hk ↦ absurd (Finset.mem_univ k) hk)] at hproj
  have hkk : LinearMap.proj (R := Bᵐᵒᵖ) (φ := fun i : Example42IndexE F B ↦ i.cls.rep) k
      (example42SingleE k (e k)) = e k :=
    LinearMap.congr_fun (proj_comp_example42SingleE_eq_id k) (e k)
  rw [hkk, LinearMap.proj_apply] at hproj
  exact hproj.symm

/-- `example42CanonicalD F A` satisfies $\mathrm{Hom}_A(A^*, D) = 0$. -/
theorem subsingleton_hom_example42CanonicalD (F A : Type u) [CommRing F] [Ring A] [Algebra F A] :
    Subsingleton (StandardDual F A →ₗ[Aᵐᵒᵖ] example42CanonicalD F A) :=
  ⟨fun f g ↦ LinearMap.ext fun φ ↦ funext fun i : Example42IndexD F A ↦ by
    have h : LinearMap.proj i ∘ₗ f = LinearMap.proj i ∘ₗ g := i.sub.elim _ _
    exact LinearMap.congr_fun h φ⟩

/-- `example42CanonicalE F B` satisfies $\mathrm{Hom}_B(E, B) = 0$. -/
theorem subsingleton_hom_example42CanonicalE (F B : Type u) [Field F] [Ring B] [Algebra F B]
    [FiniteDimensional F B] :
    Subsingleton (example42CanonicalE F B →ₗ[Bᵐᵒᵖ] B) := by
  classical
  let _ : Fintype (Example42IndexE F B) := Fintype.ofFinite _
  refine ⟨fun f g ↦ LinearMap.ext fun e ↦ ?_⟩
  rw [example42CanonicalE_eq_sum e, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : f ∘ₗ example42SingleE j = g ∘ₗ example42SingleE j := j.sub.elim _ _
  exact LinearMap.congr_fun hj (e j)

/-- `example42CanonicalD F A` is a semisimple right `A`-module. -/
theorem isSemisimpleModule_example42CanonicalD (F A : Type u) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] : IsSemisimpleModule Aᵐᵒᵖ (example42CanonicalD F A) :=
  inferInstanceAs (IsSemisimpleModule Aᵐᵒᵖ (∀ i : Example42IndexD F A, i.cls.rep))

/-- `example42CanonicalE F B` is a semisimple right `B`-module. -/
theorem isSemisimpleModule_example42CanonicalE (F B : Type u) [Field F] [Ring B] [Algebra F B]
    [FiniteDimensional F B] : IsSemisimpleModule Bᵐᵒᵖ (example42CanonicalE F B) :=
  inferInstanceAs (IsSemisimpleModule Bᵐᵒᵖ (∀ j : Example42IndexE F B, j.cls.rep))

/-- **Example 4.2 Canonical Bimodule**: $N = D^* \otimes_F E$ where
$D = \bigoplus_{\mathrm{Hom}_A(A^*, U)=0} U$ and $E = \bigoplus_{\mathrm{Hom}_B(V, B)=0} V$. -/
noncomputable def example42CanonicalBimodule (F A B : Type u) [Field F]
    [Ring A] [Algebra F A] [Ring B] [Algebra F B] : Type u :=
  example42Bimodule F (example42CanonicalD F A) (example42CanonicalE F B)

namespace Example42CanonicalBimoduleInstances

variable {F A B : Type u} [Field F]
  [Ring A] [Algebra F A] [FiniteDimensional F A]
  [Ring B] [Algebra F B] [FiniteDimensional F B]

noncomputable instance : AddCommGroup (example42CanonicalBimodule F A B) :=
  Example42Instances.instAddCommGroup
noncomputable instance : Module F (example42CanonicalBimodule F A B) :=
  Example42Instances.instModuleBase
noncomputable instance : Module A (example42CanonicalBimodule F A B) :=
  Example42Instances.instModuleLeft
noncomputable instance : Module Bᵐᵒᵖ (example42CanonicalBimodule F A B) :=
  Example42Instances.instModuleRight
instance : IsScalarTower F A (example42CanonicalBimodule F A B) :=
  Example42Instances.instIsScalarTowerLeft
instance : IsScalarTower F Bᵐᵒᵖ (example42CanonicalBimodule F A B) :=
  Example42Instances.instIsScalarTowerRight
instance : SMulCommClass A Bᵐᵒᵖ (example42CanonicalBimodule F A B) :=
  Example42Instances.instSMulCommClassBimodule
instance : Module.Finite Bᵐᵒᵖ (example42CanonicalBimodule F A B) :=
  Example42Instances.instFinite

end Example42CanonicalBimoduleInstances

/-- **Example 4.2 (Canonical Skewness)**: `example42CanonicalBimodule F A B` is a skew
`(A, B)`-bimodule. -/
theorem isSkewBimodule_example42CanonicalBimodule (F A B : Type u) [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B] :
    IsSkewBimodule F A B (example42CanonicalBimodule F A B) :=
  isSkewBimodule_example42Bimodule (subsingleton_hom_example42CanonicalD F A)
    (subsingleton_hom_example42CanonicalE F B)

/-- Schur's lemma on Hom-dimensions between simple right `A`-modules over a split algebra. -/
theorem finrank_hom_simple_eq_ite (F A S U : Type u) [Field F] [Ring A] [Algebra F A]
    [IsSplitAlgebra F A]
    [AddCommGroup S] [Module F S] [Module Aᵐᵒᵖ S] [IsScalarTower F Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S]
    [AddCommGroup U] [Module F U] [Module Aᵐᵒᵖ U] [IsScalarTower F Aᵐᵒᵖ U] [IsSimpleModule Aᵐᵒᵖ U]
    [Decidable (Nonempty (S ≃ₗ[Aᵐᵒᵖ] U))] :
    have : SMulCommClass Aᵐᵒᵖ F U := SMulCommClass.symm F Aᵐᵒᵖ U
    Module.finrank F (S →ₗ[Aᵐᵒᵖ] U) = if Nonempty (S ≃ₗ[Aᵐᵒᵖ] U) then 1 else 0 := by
  let _ : SMulCommClass Aᵐᵒᵖ F U := SMulCommClass.symm F Aᵐᵒᵖ U
  let _ : SMulCommClass Aᵐᵒᵖ F S := SMulCommClass.symm F Aᵐᵒᵖ S
  by_cases hSU : Nonempty (S ≃ₗ[Aᵐᵒᵖ] U)
  · simp only [hSU, ↓reduceIte]
    obtain ⟨e⟩ := hSU
    let eHom : (S →ₗ[Aᵐᵒᵖ] U) ≃ₗ[F] Module.End Aᵐᵒᵖ S :=
      LinearEquiv.ofLinearMap
        { toFun := fun g ↦ e.symm.toLinearMap ∘ₗ g
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
          map_smul' := fun c g ↦ LinearMap.ext fun s ↦ by
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
              RingHom.id_apply]
            rw [← IsScalarTower.algebraMap_smul Aᵐᵒᵖ c (g s), e.symm.map_smul,
              IsScalarTower.algebraMap_smul] }
        { toFun := fun h ↦ e.toLinearMap ∘ₗ h
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
          map_smul' := fun c h ↦ LinearMap.ext fun s ↦ by
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
              RingHom.id_apply]
            rw [← IsScalarTower.algebraMap_smul Aᵐᵒᵖ c (h s), e.map_smul,
              IsScalarTower.algebraMap_smul] }
        (LinearMap.ext fun h ↦ LinearMap.ext fun s ↦ by simp)
        (LinearMap.ext fun g ↦ LinearMap.ext fun s ↦ by simp)
    rw [eHom.finrank_eq, finrank_end_eq_one_of_isSplitAlgebra F A S]
  · simp only [hSU, ↓reduceIte]
    have _ : Subsingleton (S →ₗ[Aᵐᵒᵖ] U) := ⟨fun g₁ g₂ ↦ by
      by_contra hne
      have hg : g₁ - g₂ ≠ 0 := sub_ne_zero.mpr hne
      have hker : LinearMap.ker (g₁ - g₂) = ⊥ :=
        (eq_bot_or_eq_top (a := LinearMap.ker (g₁ - g₂))).resolve_right
          (LinearMap.ker_eq_top.not.mpr hg)
      have _ : Nontrivial S := IsSimpleModule.nontrivial Aᵐᵒᵖ S
      obtain ⟨s, hs⟩ := exists_ne (0 : S)
      have hgs : (g₁ - g₂) s ≠ 0 := fun h0 ↦ hs <|
        (LinearMap.ker_eq_bot.mp hker) (h0.trans (g₁ - g₂).map_zero.symm)
      have hrange : LinearMap.range (g₁ - g₂) = ⊤ :=
        (eq_bot_or_eq_top (a := LinearMap.range (g₁ - g₂))).resolve_left fun hb ↦
          hgs ((Submodule.mem_bot Aᵐᵒᵖ).mp (hb ▸ ⟨s, rfl⟩))
      exact hSU ⟨LinearEquiv.ofBijective (g₁ - g₂)
        ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩⟩⟩
    exact Module.finrank_zero_of_subsingleton

/-- **Example 4.2 Piecewise Dichotomy for $S \otimes_A N$** (`st-cat.tex`, lines 616–623):
$S \otimes_A N \simeq_B E$ if $\mathrm{Hom}_A(A^*, S) = 0$, and $S \otimes_A N = 0$ otherwise. -/
theorem example42Canonical_rightTensor_dichotomy (F A B S : Type u) [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSplitAlgebra F A]
    [Ring B] [Algebra F B]
    [AddCommGroup S] [Module F S] [Module Aᵐᵒᵖ S] [IsScalarTower F Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S] :
    (Subsingleton (StandardDual F A →ₗ[Aᵐᵒᵖ] S) →
      Nonempty (RightTensor F A S (example42CanonicalBimodule F A B) ≃ₗ[Bᵐᵒᵖ]
        example42CanonicalE F B)) ∧
    (¬ Subsingleton (StandardDual F A →ₗ[Aᵐᵒᵖ] S) →
      Subsingleton (RightTensor F A S (example42CanonicalBimodule F A B))) := by
  classical
  let _ : Fintype (Example42IndexD F A) := Fintype.ofFinite _
  have : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
  have : FiniteDimensional F S := finiteDimensional_of_isSimpleModule F A S
  let D := example42CanonicalD F A
  let E := example42CanonicalE F B
  let _ : SMulCommClass Aᵐᵒᵖ F D := SMulCommClass.symm F Aᵐᵒᵖ D
  let _ : ∀ i : Example42IndexD F A, SMulCommClass Aᵐᵒᵖ F i.cls.rep :=
    fun i ↦ SMulCommClass.symm F Aᵐᵒᵖ i.cls.rep
  have _ : ∀ i : Example42IndexD F A, FiniteDimensional F (S →ₗ[Aᵐᵒᵖ] i.cls.rep) := fun i ↦ by
    have : FiniteDimensional F i.cls.rep := finiteDimensional_of_isSimpleModule F A i.cls.rep
    exact finiteDimensional_linearMap_right F A S i.cls.rep
  let ePiHom : (S →ₗ[Aᵐᵒᵖ] D) ≃ₗ[F] ∀ i : Example42IndexD F A, (S →ₗ[Aᵐᵒᵖ] i.cls.rep) :=
    LinearEquiv.ofLinearMap
      { toFun := fun g i ↦ LinearMap.proj i ∘ₗ g
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      { toFun := fun φ ↦
          { toFun := fun s i ↦ φ i s
            map_add' := fun _ _ ↦ funext fun i ↦ map_add (φ i) _ _
            map_smul' := fun a s ↦ funext fun i ↦ (φ i).map_smul a s }
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (LinearMap.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl)
  let W := BalancedTensorProduct F A S (StandardDual F D)
  have hdimW : Module.finrank F W = Module.finrank F (S →ₗ[Aᵐᵒᵖ] D) := by
    rw [← Subspace.dual_finrank_eq, (dualBalancedStandardDualEquiv F A S D).finrank_eq]
  obtain ⟨cS, ⟨ecS⟩, hcS_uniq⟩ := SimpleIsoClass.existsUnique_equiv (A := A) (S := S)
  refine ⟨fun hSub ↦ ?_, fun hNotSub ↦ ?_⟩
  · have hcS_sub : Subsingleton (StandardDual F A →ₗ[Aᵐᵒᵖ] cS.rep) :=
      ⟨fun f₁ f₂ ↦ LinearMap.ext fun φ ↦ ecS.injective <| by
        have hEq : ecS.toLinearMap ∘ₗ f₁ = ecS.toLinearMap ∘ₗ f₂ := hSub.elim _ _
        exact LinearMap.congr_fun hEq φ⟩
    let i₀ : Example42IndexD F A := ⟨cS, hcS_sub⟩
    have hdim1 : Module.finrank F W = 1 := by
      have hi₀ : Nonempty (S ≃ₗ[Aᵐᵒᵖ] i₀.cls.rep) := ⟨ecS.symm⟩
      rw [hdimW, ePiHom.finrank_eq, Module.finrank_pi_fintype,
        Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h),
        finrank_hom_simple_eq_ite F A S i₀.cls.rep]
      · simp only [hi₀, ↓reduceIte]
      · have hne : ¬ Nonempty (S ≃ₗ[Aᵐᵒᵖ] i.cls.rep) :=
          fun ⟨eSi⟩ ↦ hi (Example42IndexD.ext (hcS_uniq i.cls ⟨eSi.symm⟩))
        simp [finrank_hom_simple_eq_ite F A S i.cls.rep, hne]
    exact ⟨(rightTensorOuterBimoduleEquiv F A B S (StandardDual F D) E).trans
      ((outerBimoduleEquivPiRight F B W E).trans
        ((LinearEquiv.funCongrLeft Bᵐᵒᵖ E (finCongr hdim1).symm).trans
          (LinearEquiv.funUnique (Fin 1) Bᵐᵒᵖ E)))⟩
  · have hdim0 : Module.finrank F W = 0 := by
      rw [hdimW, ePiHom.finrank_eq, Module.finrank_pi_fintype]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : ¬ Nonempty (S ≃ₗ[Aᵐᵒᵖ] i.cls.rep) := fun ⟨eSi⟩ ↦
        hNotSub ⟨fun f₁ f₂ ↦ LinearMap.ext fun φ ↦ eSi.injective <| by
          have hEq : eSi.toLinearMap ∘ₗ f₁ = eSi.toLinearMap ∘ₗ f₂ := i.sub.elim _ _
          exact LinearMap.congr_fun hEq φ⟩
      simp [finrank_hom_simple_eq_ite F A S i.cls.rep, hne]
    have _ : Subsingleton W := Module.finrank_zero_iff.mp hdim0
    exact (rightTensorOuterBimoduleEquiv F A B S (StandardDual F D) E).toEquiv.subsingleton

/-- **Example 4.2 Piecewise Dichotomy for $\mathrm{Hom}_B(N, T)$** (`st-cat.tex`, lines 624–631):
$\mathrm{Hom}_B(N, T) \simeq_A D$ if $\mathrm{Hom}_B(T, B) = 0$, and $\mathrm{Hom}_B(N, T) = 0$
otherwise. -/
theorem example42Canonical_rightHom_dichotomy (F A B T : Type u) [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B] [IsSplitAlgebra F B]
    [AddCommGroup T] [Module F T] [Module Bᵐᵒᵖ T] [IsScalarTower F Bᵐᵒᵖ T] [IsSimpleModule Bᵐᵒᵖ T] :
    (Subsingleton (T →ₗ[Bᵐᵒᵖ] B) →
      Nonempty (RightHom F B (example42CanonicalBimodule F A B) T ≃ₗ[Aᵐᵒᵖ]
        example42CanonicalD F A)) ∧
    (¬ Subsingleton (T →ₗ[Bᵐᵒᵖ] B) →
      Subsingleton (RightHom F B (example42CanonicalBimodule F A B) T)) := by
  classical
  let _ : Fintype (Example42IndexE F B) := Fintype.ofFinite _
  let D := example42CanonicalD F A
  let E := example42CanonicalE F B
  let _ : SMulCommClass Bᵐᵒᵖ F T := SMulCommClass.symm F Bᵐᵒᵖ T
  have _ : ∀ j : Example42IndexE F B, FiniteDimensional F (j.cls.rep →ₗ[Bᵐᵒᵖ] T) := fun j ↦ by
    have : FiniteDimensional F Bᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := B))
    have : FiniteDimensional F j.cls.rep := finiteDimensional_of_isSimpleModule F B j.cls.rep
    have : FiniteDimensional F T := finiteDimensional_of_isSimpleModule F B T
    exact finiteDimensional_linearMap_right F B j.cls.rep T
  let eCoprod : (E →ₗ[Bᵐᵒᵖ] T) ≃ₗ[F] ∀ j : Example42IndexE F B, (j.cls.rep →ₗ[Bᵐᵒᵖ] T) :=
    LinearEquiv.ofLinearMap
      { toFun := fun g j ↦ g ∘ₗ example42SingleE j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      { toFun := fun ψ ↦
          { toFun := fun e ↦ ∑ j : Example42IndexE F B,
              ψ j (LinearMap.proj (R := Bᵐᵒᵖ) (φ := fun i : Example42IndexE F B ↦ i.cls.rep) j e)
            map_add' := fun e₁ e₂ ↦ by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ (ψ j).map_add _ _
            map_smul' := fun b e ↦ by
              simp only [RingHom.id_apply, Finset.smul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ (ψ j).map_smul b _ }
        map_add' := fun ψ₁ ψ₂ ↦ LinearMap.ext fun e ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun c ψ ↦ LinearMap.ext fun e ↦ by simp [Finset.smul_sum] }
      (LinearMap.ext fun ψ ↦ funext fun j ↦ LinearMap.ext fun x ↦ by
        dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
        rw [Finset.sum_eq_single j
          (fun k _ hkj ↦ by rw [proj_example42SingleE_of_ne hkj, map_zero])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        have hjj : LinearMap.proj (R := Bᵐᵒᵖ) (φ := fun i : Example42IndexE F B ↦ i.cls.rep) j
            (example42SingleE j x) = x :=
          LinearMap.congr_fun (proj_comp_example42SingleE_eq_id j) x
        rw [hjj])
      (LinearMap.ext fun g ↦ LinearMap.ext fun e ↦ by
        dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
        conv_rhs => rw [example42CanonicalE_eq_sum e, map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ rfl)
  obtain ⟨cT, ⟨ecT⟩, hcT_uniq⟩ := SimpleIsoClass.existsUnique_equiv (A := B) (S := T)
  refine ⟨fun hSub ↦ ?_, fun hNotSub ↦ ?_⟩
  · have hcT_sub : Subsingleton (cT.rep →ₗ[Bᵐᵒᵖ] B) :=
      ⟨fun f₁ f₂ ↦ LinearMap.ext fun x ↦ by
        have hEq : f₁ ∘ₗ ecT.symm.toLinearMap = f₂ ∘ₗ ecT.symm.toLinearMap := hSub.elim _ _
        simpa using LinearMap.congr_fun hEq (ecT x)⟩
    let j₀ : Example42IndexE F B := ⟨cT, hcT_sub⟩
    have hdim1 : Module.finrank F (E →ₗ[Bᵐᵒᵖ] T) = 1 := by
      have hj₀ : Nonempty (j₀.cls.rep ≃ₗ[Bᵐᵒᵖ] T) := ⟨ecT⟩
      rw [eCoprod.finrank_eq, Module.finrank_pi_fintype,
        Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j₀) h),
        finrank_hom_simple_eq_ite F B j₀.cls.rep T]
      · simp only [hj₀, ↓reduceIte]
      · have hne : ¬ Nonempty (j.cls.rep ≃ₗ[Bᵐᵒᵖ] T) :=
          fun ⟨ejT⟩ ↦ hj (Example42IndexE.ext (hcT_uniq j.cls ⟨ejT⟩))
        simp [finrank_hom_simple_eq_ite F B j.cls.rep T, hne]
    exact ⟨(rightHomOuterBimoduleEquivStandardDual F A B (StandardDual F D) E T hdim1).trans
      (StandardDual.bidualEquivRight F A D).symm⟩
  · have hdim0 : Module.finrank F (E →ₗ[Bᵐᵒᵖ] T) = 0 := by
      rw [eCoprod.finrank_eq, Module.finrank_pi_fintype]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : ¬ Nonempty (j.cls.rep ≃ₗ[Bᵐᵒᵖ] T) := fun ⟨ejT⟩ ↦
        hNotSub ⟨fun f₁ f₂ ↦ LinearMap.ext fun t ↦ by
          have hEq : f₁ ∘ₗ ejT.toLinearMap = f₂ ∘ₗ ejT.toLinearMap := j.sub.elim _ _
          simpa using LinearMap.congr_fun hEq (ejT.symm t)⟩
      simp [finrank_hom_simple_eq_ite F B j.cls.rep T, hne]
    have : FiniteDimensional F Bᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := B))
    have : FiniteDimensional F T := finiteDimensional_of_isSimpleModule F B T
    have : FiniteDimensional F (E →ₗ[Bᵐᵒᵖ] T) := finiteDimensional_linearMap_right F B E T
    have _ : Subsingleton (E →ₗ[Bᵐᵒᵖ] T) := Module.finrank_zero_iff.mp hdim0
    exact (rightHomOuterBimoduleCurry F B (StandardDual F D) E T).toEquiv.subsingleton

/-- **Example 4.2 (Canonical Reciprocity Multiplicities)**: for `example42CanonicalBimodule F A B`,
both $[P(T) \mid S \otimes_A N]$ and $[I(S) \mid \mathrm{Hom}_B(N, T)]$ equal `0`. -/
theorem reciprocity_example42CanonicalBimodule (F A B S T : Type u) [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup S] [Module F S] [Module Aᵐᵒᵖ S] [IsScalarTower F Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S]
    [AddCommGroup T] [Module F T] [Module Bᵐᵒᵖ T] [IsScalarTower F Bᵐᵒᵖ T] [IsSimpleModule Bᵐᵒᵖ T] :
    indecomposableMultiplicity Bᵐᵒᵖ (RightTensor F A S (example42CanonicalBimodule F A B))
        (projectiveCover F B T) = 0 ∧
    indecomposableMultiplicity Aᵐᵒᵖ (RightHom F B (example42CanonicalBimodule F A B) T)
        (injectiveHull F A S) = 0 :=
  reciprocity_example42Bimodule (subsingleton_hom_example42CanonicalD F A)
    (subsingleton_hom_example42CanonicalE F B)

end Example42

/-! ### Non-symmetric split algebra witness (`UpperTri2 F`) and $M \oplus N$ (`st-cat.tex:641`) -/

section NonSymmetricSplitWitness

/-- The $3$-dimensional algebra $\begin{pmatrix} F & F \\ 0 & F \end{pmatrix}$ of $2 \times 2$
upper-triangular matrices over `F`. -/
@[ext]
structure UpperTri2 (F : Type u) where
  /-- `(1, 1)`-entry. -/
  a11 : F
  /-- `(1, 2)`-entry. -/
  a12 : F
  /-- `(2, 2)`-entry. -/
  a22 : F

namespace UpperTri2

section CommRingOps

variable {F : Type u} [CommRing F]

instance : Zero (UpperTri2 F) := ⟨⟨0, 0, 0⟩⟩
instance : One (UpperTri2 F) := ⟨⟨1, 0, 1⟩⟩
instance : Add (UpperTri2 F) := ⟨fun x y ↦ ⟨x.a11 + y.a11, x.a12 + y.a12, x.a22 + y.a22⟩⟩
instance : Neg (UpperTri2 F) := ⟨fun x ↦ ⟨-x.a11, -x.a12, -x.a22⟩⟩
instance : Sub (UpperTri2 F) := ⟨fun x y ↦ ⟨x.a11 - y.a11, x.a12 - y.a12, x.a22 - y.a22⟩⟩
instance : Mul (UpperTri2 F) :=
  ⟨fun x y ↦ ⟨x.a11 * y.a11, x.a11 * y.a12 + x.a12 * y.a22, x.a22 * y.a22⟩⟩
instance : SMul F (UpperTri2 F) := ⟨fun c x ↦ ⟨c * x.a11, c * x.a12, c * x.a22⟩⟩

@[simp] theorem zero_a11 : (0 : UpperTri2 F).a11 = 0 := rfl
@[simp] theorem zero_a12 : (0 : UpperTri2 F).a12 = 0 := rfl
@[simp] theorem zero_a22 : (0 : UpperTri2 F).a22 = 0 := rfl
@[simp] theorem one_a11 : (1 : UpperTri2 F).a11 = 1 := rfl
@[simp] theorem one_a12 : (1 : UpperTri2 F).a12 = 0 := rfl
@[simp] theorem one_a22 : (1 : UpperTri2 F).a22 = 1 := rfl
@[simp] theorem add_a11 (x y : UpperTri2 F) : (x + y).a11 = x.a11 + y.a11 := rfl
@[simp] theorem add_a12 (x y : UpperTri2 F) : (x + y).a12 = x.a12 + y.a12 := rfl
@[simp] theorem add_a22 (x y : UpperTri2 F) : (x + y).a22 = x.a22 + y.a22 := rfl
@[simp] theorem neg_a11 (x : UpperTri2 F) : (-x).a11 = -x.a11 := rfl
@[simp] theorem neg_a12 (x : UpperTri2 F) : (-x).a12 = -x.a12 := rfl
@[simp] theorem neg_a22 (x : UpperTri2 F) : (-x).a22 = -x.a22 := rfl
@[simp] theorem sub_a11 (x y : UpperTri2 F) : (x - y).a11 = x.a11 - y.a11 := rfl
@[simp] theorem sub_a12 (x y : UpperTri2 F) : (x - y).a12 = x.a12 - y.a12 := rfl
@[simp] theorem sub_a22 (x y : UpperTri2 F) : (x - y).a22 = x.a22 - y.a22 := rfl
@[simp] theorem mul_a11 (x y : UpperTri2 F) : (x * y).a11 = x.a11 * y.a11 := rfl
@[simp] theorem mul_a12 (x y : UpperTri2 F) : (x * y).a12 = x.a11 * y.a12 + x.a12 * y.a22 := rfl
@[simp] theorem mul_a22 (x y : UpperTri2 F) : (x * y).a22 = x.a22 * y.a22 := rfl
@[simp] theorem smul_a11 (c : F) (x : UpperTri2 F) : (c • x).a11 = c * x.a11 := rfl
@[simp] theorem smul_a12 (c : F) (x : UpperTri2 F) : (c • x).a12 = c * x.a12 := rfl
@[simp] theorem smul_a22 (c : F) (x : UpperTri2 F) : (c • x).a22 = c * x.a22 := rfl

instance instAddCommGroup : AddCommGroup (UpperTri2 F) where
  add_assoc _ _ _ := by ext <;> apply add_assoc
  zero_add _ := by ext <;> apply zero_add
  add_zero _ := by ext <;> apply add_zero
  add_comm _ _ := by ext <;> apply add_comm
  neg_add_cancel _ := by ext <;> apply neg_add_cancel
  sub_eq_add_neg _ _ := by ext <;> apply sub_eq_add_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instRing : Ring (UpperTri2 F) where
  __ := instAddCommGroup
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp

instance instModule : Module F (UpperTri2 F) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp <;> ring
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp <;> ring
  add_smul _ _ _ := by ext <;> simp <;> ring
  zero_smul _ := by ext <;> simp

instance instAlgebra : Algebra F (UpperTri2 F) :=
  Algebra.ofModule
    (fun c x y ↦ by ext <;> simp <;> ring)
    (fun c x y ↦ by ext <;> simp <;> ring)

@[simp] theorem algebraMap_apply (c : F) : algebraMap F (UpperTri2 F) c = ⟨c, 0, c⟩ := by
  ext <;> simp [Algebra.algebraMap_eq_smul_one]

end CommRingOps

/-- `F`-linear equivalence `UpperTri2 F ≃ₗ[F] (Fin 3 → F)`. -/
def equivFin3 (F : Type u) [CommRing F] : UpperTri2 F ≃ₗ[F] (Fin 3 → F) where
  toFun x := ![x.a11, x.a12, x.a22]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv x := by ext <;> rfl
  right_inv v := funext fun i ↦ by fin_cases i <;> rfl
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> rfl
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> simp

instance instFiniteDimensional (F : Type u) [Field F] : FiniteDimensional F (UpperTri2 F) :=
  LinearEquiv.finiteDimensional (equivFin3 F).symm

/-- `UpperTri2 F` is a split `F`-algebra over *every* field `F`. -/
instance instIsSplitAlgebra (F : Type u) [Field F] : IsSplitAlgebra F (UpperTri2 F) where
  algebraMap_end_bijective S _ _ _ _ _ := by
    let _ : SMulCommClass (UpperTri2 F)ᵐᵒᵖ F S := SMulCommClass.symm F (UpperTri2 F)ᵐᵒᵖ S
    let j : UpperTri2 F := ⟨0, 1, 0⟩
    let Kj : Submodule (UpperTri2 F)ᵐᵒᵖ S :=
      { carrier := {s : S | op j • s = 0}
        zero_mem' := smul_zero (op j)
        add_mem' := fun {x y} hx hy ↦ by
          change op j • (x + y) = 0; rw [smul_add, hx, hy, add_zero]
        smul_mem' := fun m {x} hx ↦ by
          change op j • (m • x) = 0
          rw [← mul_smul, ← op_unop m, ← op_mul]
          have hmj : m.unop * j = m.unop.a11 • j := by ext <;> simp [j]
          rw [hmj, MulOpposite.op_smul, IsScalarTower.smul_assoc,
            show op j • x = 0 from hx, smul_zero] }
    have _ : Nontrivial S := IsSimpleModule.nontrivial (UpperTri2 F)ᵐᵒᵖ S
    obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
    have hKj_top : Kj = ⊤ := (eq_bot_or_eq_top (a := Kj)).resolve_left fun hbot ↦ by
      have hjs₀ : op j • s₀ ∈ Kj := by
        change op j • (op j • s₀) = 0
        rw [← mul_smul, ← op_mul, show j * j = 0 by ext <;> simp [j], op_zero, zero_smul]
      rw [hbot] at hjs₀
      have hs₀_mem : s₀ ∈ Kj := (Submodule.mem_bot _).mp hjs₀
      rw [hbot] at hs₀_mem
      exact hs₀ ((Submodule.mem_bot _).mp hs₀_mem)
    have hj_zero : ∀ s : S, op j • s = 0 := fun s ↦ by
      have hs_mem : s ∈ Kj := by rw [hKj_top]; exact Submodule.mem_top
      exact hs_mem
    let e11 : UpperTri2 F := ⟨1, 0, 0⟩
    let e22 : UpperTri2 F := ⟨0, 0, 1⟩
    have hsum1 : e11 + e22 = 1 := by ext <;> simp [e11, e22]
    have hex_eigen : ∃ s₁ : S, s₁ ≠ 0 ∧ ∀ m : UpperTri2 F,
        op m • s₁ = m.a11 • s₁ ∨ ∀ m' : UpperTri2 F, op m' • s₁ = m'.a22 • s₁ := by
      by_cases he1 : op e11 • s₀ ≠ 0
      · refine ⟨op e11 • s₀, he1, fun m ↦ Or.inl ?_⟩
        have hm : e11 * m = m.a11 • e11 + m.a12 • j := by ext <;> simp [e11, j]
        rw [← mul_smul, ← op_mul, hm, op_add, add_smul, MulOpposite.op_smul,
          MulOpposite.op_smul, IsScalarTower.smul_assoc, IsScalarTower.smul_assoc,
          hj_zero, smul_zero, add_zero]
      · simp only [ne_eq, not_not] at he1
        have he2 : op e22 • s₀ ≠ 0 := fun he20 ↦ hs₀ <| by
          have := congrArg (fun u : UpperTri2 F ↦ op u • s₀) hsum1
          simpa [op_add, add_smul, he1, he20] using this.symm
        refine ⟨op e22 • s₀, he2, fun _ ↦ Or.inr fun m' ↦ ?_⟩
        have hm : e22 * m' = m'.a22 • e22 := by ext <;> simp [e22]
        rw [← mul_smul, ← op_mul, hm, MulOpposite.op_smul, IsScalarTower.smul_assoc]
    obtain ⟨s₁, hs₁, heig⟩ := hex_eigen
    have hspan_sub : ∀ m : UpperTri2 F, op m • s₁ ∈ Submodule.span F ({s₁} : Set S) := fun m ↦ by
      rcases heig m with h1 | h2
      · rw [h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton s₁))
      · rw [h2 m]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton s₁))
    let U₁ : Submodule (UpperTri2 F)ᵐᵒᵖ S :=
      { carrier := Submodule.span F ({s₁} : Set S)
        zero_mem' := (Submodule.span F ({s₁} : Set S)).zero_mem
        add_mem' := (Submodule.span F ({s₁} : Set S)).add_mem
        smul_mem' := fun m {x} hx ↦ by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
          rw [smul_comm m c s₁]
          exact Submodule.smul_mem _ c (by rw [← op_unop m]; exact hspan_sub m.unop) }
    have hU₁_top : U₁ = ⊤ := (eq_bot_or_eq_top (a := U₁)).resolve_left fun hb ↦ by
      have hs₁_mem : s₁ ∈ U₁ := Submodule.subset_span (Set.mem_singleton s₁)
      rw [hb] at hs₁_mem
      exact hs₁ ((Submodule.mem_bot _).mp hs₁_mem)
    have hf_surj : Function.Surjective (LinearMap.toSpanSingleton F S s₁) := fun s ↦ by
      have hs_mem : s ∈ U₁ := by rw [hU₁_top]; exact Submodule.mem_top
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs_mem
      exact ⟨c, rfl⟩
    refine ⟨RingHom.injective (algebraMap F (Module.End (UpperTri2 F)ᵐᵒᵖ S)), fun g ↦ ?_⟩
    obtain ⟨c, hc⟩ := hf_surj (g s₁)
    refine ⟨c, LinearMap.ext fun x ↦ ?_⟩
    obtain ⟨d, rfl⟩ := hf_surj x
    simp only [LinearMap.toSpanSingleton_apply] at hc ⊢
    rw [Module.algebraMap_end_apply, smul_comm c d s₁, hc,
      ← IsScalarTower.algebraMap_smul (UpperTri2 F)ᵐᵒᵖ d s₁, g.map_smul,
      IsScalarTower.algebraMap_smul]

end UpperTri2

/-- First simple right `UpperTri2 F`-module (`1`-dimensional over `F`, acted on via `a11`). -/
@[ext]
structure UpperTriSimple1 (F : Type u) where
  /-- Underlying `F`-coordinate. -/
  val : F

/-- Second simple right `UpperTri2 F`-module (`1`-dimensional over `F`, acted on via `a22`). -/
@[ext]
structure UpperTriSimple2 (F : Type u) where
  /-- Underlying `F`-coordinate. -/
  val : F

namespace UpperTriSimples

section FieldOps

variable {F : Type u} [Field F]

instance : Zero (UpperTriSimple1 F) := ⟨⟨0⟩⟩
instance : Add (UpperTriSimple1 F) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (UpperTriSimple1 F) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (UpperTriSimple1 F) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul F (UpperTriSimple1 F) := ⟨fun c x ↦ ⟨c * x.val⟩⟩
instance : SMul (UpperTri2 F)ᵐᵒᵖ (UpperTriSimple1 F) := ⟨fun m x ↦ ⟨m.unop.a11 * x.val⟩⟩

@[simp] theorem s1_zero_val : (0 : UpperTriSimple1 F).val = 0 := rfl
@[simp] theorem s1_add_val (x y : UpperTriSimple1 F) : (x + y).val = x.val + y.val := rfl
@[simp] theorem s1_neg_val (x : UpperTriSimple1 F) : (-x).val = -x.val := rfl
@[simp] theorem s1_sub_val (x y : UpperTriSimple1 F) : (x - y).val = x.val - y.val := rfl
@[simp] theorem s1_smul_base (c : F) (x : UpperTriSimple1 F) : (c • x).val = c * x.val := rfl
@[simp] theorem s1_smul_op (m : (UpperTri2 F)ᵐᵒᵖ) (x : UpperTriSimple1 F) :
    (m • x).val = m.unop.a11 * x.val := rfl

instance : AddCommGroup (UpperTriSimple1 F) where
  add_assoc _ _ _ := by ext; apply add_assoc
  zero_add _ := by ext; apply zero_add
  add_zero _ := by ext; apply add_zero
  add_comm _ _ := by ext; apply add_comm
  neg_add_cancel _ := by ext; apply neg_add_cancel
  sub_eq_add_neg _ _ := by ext; apply sub_eq_add_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module F (UpperTriSimple1 F) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [mul_add]
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp

instance : Module (UpperTri2 F)ᵐᵒᵖ (UpperTriSimple1 F) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp; ring
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [mul_add]
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp

instance : IsScalarTower F (UpperTri2 F)ᵐᵒᵖ (UpperTriSimple1 F) where
  smul_assoc _ _ _ := by ext; simp [mul_assoc]

instance : Nontrivial (UpperTriSimple1 F) :=
  ⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg UpperTriSimple1.val h)⟩

instance : IsSimpleModule (UpperTri2 F)ᵐᵒᵖ (UpperTriSimple1 F) where
  exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
  eq_bot_or_eq_top U := by
    by_cases h : U = ⊥
    · exact Or.inl h
    · refine Or.inr (Submodule.eq_top_iff'.mpr fun y ↦ ?_)
      obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      have hxval : x.val ≠ 0 := fun hv ↦ hx0 (UpperTriSimple1.ext hv)
      have h1 : (⟨1⟩ : UpperTriSimple1 F) ∈ U := by
        have heq : op (⟨x.val⁻¹, 0, 0⟩ : UpperTri2 F) • x = ⟨1⟩ := by
          ext; simp [inv_mul_cancel₀ hxval]
        exact heq ▸ U.smul_mem (op ⟨x.val⁻¹, 0, 0⟩) hxU
      have hy : op (⟨y.val, 0, 0⟩ : UpperTri2 F) • (⟨1⟩ : UpperTriSimple1 F) = y := by
        ext; simp
      exact hy ▸ U.smul_mem (op ⟨y.val, 0, 0⟩) h1

instance : Zero (UpperTriSimple2 F) := ⟨⟨0⟩⟩
instance : Add (UpperTriSimple2 F) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (UpperTriSimple2 F) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (UpperTriSimple2 F) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul F (UpperTriSimple2 F) := ⟨fun c x ↦ ⟨c * x.val⟩⟩
instance : SMul (UpperTri2 F)ᵐᵒᵖ (UpperTriSimple2 F) := ⟨fun m x ↦ ⟨m.unop.a22 * x.val⟩⟩

@[simp] theorem s2_zero_val : (0 : UpperTriSimple2 F).val = 0 := rfl
@[simp] theorem s2_add_val (x y : UpperTriSimple2 F) : (x + y).val = x.val + y.val := rfl
@[simp] theorem s2_neg_val (x : UpperTriSimple2 F) : (-x).val = -x.val := rfl
@[simp] theorem s2_sub_val (x y : UpperTriSimple2 F) : (x - y).val = x.val - y.val := rfl
@[simp] theorem s2_smul_base (c : F) (x : UpperTriSimple2 F) : (c • x).val = c * x.val := rfl
@[simp] theorem s2_smul_op (m : (UpperTri2 F)ᵐᵒᵖ) (x : UpperTriSimple2 F) :
    (m • x).val = m.unop.a22 * x.val := rfl

instance : AddCommGroup (UpperTriSimple2 F) where
  add_assoc _ _ _ := by ext; apply add_assoc
  zero_add _ := by ext; apply zero_add
  add_zero _ := by ext; apply add_zero
  add_comm _ _ := by ext; apply add_comm
  neg_add_cancel _ := by ext; apply neg_add_cancel
  sub_eq_add_neg _ _ := by ext; apply sub_eq_add_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module F (UpperTriSimple2 F) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [mul_add]
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp

instance : Module (UpperTri2 F)ᵐᵒᵖ (UpperTriSimple2 F) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp; ring
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [mul_add]
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp

instance : IsScalarTower F (UpperTri2 F)ᵐᵒᵖ (UpperTriSimple2 F) where
  smul_assoc _ _ _ := by ext; simp [mul_assoc]

instance : Nontrivial (UpperTriSimple2 F) :=
  ⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg UpperTriSimple2.val h)⟩

instance : IsSimpleModule (UpperTri2 F)ᵐᵒᵖ (UpperTriSimple2 F) where
  exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
  eq_bot_or_eq_top U := by
    by_cases h : U = ⊥
    · exact Or.inl h
    · refine Or.inr (Submodule.eq_top_iff'.mpr fun y ↦ ?_)
      obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      have hxval : x.val ≠ 0 := fun hv ↦ hx0 (UpperTriSimple2.ext hv)
      have h1 : (⟨1⟩ : UpperTriSimple2 F) ∈ U := by
        have heq : op (⟨0, 0, x.val⁻¹⟩ : UpperTri2 F) • x = ⟨1⟩ := by
          ext; simp [inv_mul_cancel₀ hxval]
        exact heq ▸ U.smul_mem (op ⟨0, 0, x.val⁻¹⟩) hxU
      have hy : op (⟨0, 0, y.val⟩ : UpperTri2 F) • (⟨1⟩ : UpperTriSimple2 F) = y := by
        ext; simp
      exact hy ▸ U.smul_mem (op ⟨0, 0, y.val⟩) h1

end FieldOps

end UpperTriSimples

/-- $\mathrm{Hom}_T(S_1, T) = 0$ for $T = \mathrm{UpperTri2}(F)$. -/
theorem subsingleton_hom_upperTriSimple1 (F : Type u) [Field F] :
    Subsingleton (UpperTriSimple1 F →ₗ[(UpperTri2 F)ᵐᵒᵖ] UpperTri2 F) :=
  ⟨fun f g ↦ LinearMap.ext fun x ↦ by
    have hzero : ∀ h : UpperTriSimple1 F →ₗ[(UpperTri2 F)ᵐᵒᵖ] UpperTri2 F,
        h ⟨1⟩ = 0 := fun h ↦ by
      have h22 := h.map_smul (op (⟨0, 0, 1⟩ : UpperTri2 F)) ⟨1⟩
      have h12 := h.map_smul (op (⟨0, 1, 0⟩ : UpperTri2 F)) ⟨1⟩
      have hs1 : op (⟨0, 0, 1⟩ : UpperTri2 F) • (⟨1⟩ : UpperTriSimple1 F) = 0 := by ext; simp
      have hs2 : op (⟨0, 1, 0⟩ : UpperTri2 F) • (⟨1⟩ : UpperTriSimple1 F) = 0 := by ext; simp
      rw [hs1, map_zero] at h22
      rw [hs2, map_zero] at h12
      ext
      · simpa [MulOpposite.smul_eq_mul_unop] using (congrArg UpperTri2.a12 h12).symm
      · simpa [MulOpposite.smul_eq_mul_unop] using (congrArg UpperTri2.a12 h22).symm
      · simpa [MulOpposite.smul_eq_mul_unop] using (congrArg UpperTri2.a22 h22).symm
    have hx : x = op (⟨x.val, 0, 0⟩ : UpperTri2 F) • (⟨1⟩ : UpperTriSimple1 F) := by ext; simp
    rw [hx, f.map_smul, g.map_smul, hzero f, hzero g]⟩

/-- $\mathrm{Hom}_T(T^*, S_2) = 0$ for $T = \mathrm{UpperTri2}(F)$. -/
theorem subsingleton_hom_standardDual_upperTriSimple2 (F : Type u) [Field F] :
    Subsingleton (StandardDual F (UpperTri2 F) →ₗ[(UpperTri2 F)ᵐᵒᵖ] UpperTriSimple2 F) :=
  ⟨fun f g ↦ LinearMap.ext fun φ ↦ by
    have hzero : ∀ h : StandardDual F (UpperTri2 F) →ₗ[(UpperTri2 F)ᵐᵒᵖ] UpperTriSimple2 F,
        h φ = 0 := fun h ↦ by
      let φ' : StandardDual F (UpperTri2 F) := (StandardDual.equivDual F (UpperTri2 F)).symm
        { toFun := fun y ↦ StandardDual.equivDual F (UpperTri2 F) φ ⟨0, 0, y.a12⟩
          map_add' := fun y₁ y₂ ↦ by
            rw [← map_add]; exact congrArg _ (by ext <;> simp)
          map_smul' := fun c y ↦ by
            rw [RingHom.id_apply, ← map_smul]; exact congrArg _ (by ext <;> simp) }
      have hdecomp : φ = op (⟨1, 0, 0⟩ : UpperTri2 F) • φ + op (⟨0, 1, 0⟩ : UpperTri2 F) • φ' :=
        StandardDual.ext fun x ↦ by
          simp only [map_add, LinearMap.add_apply, StandardDual.smul_op_apply, unop_op, φ',
            LinearEquiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk]
          rw [← map_add]
          exact congrArg _ (by ext <;> simp)
      rw [hdecomp, map_add, h.map_smul, h.map_smul]
      ext
      simp
    rw [hzero f, hzero g]⟩

/-- `UpperTri2 F` is **not** a Frobenius `F`-algebra over any field `F`. -/
theorem not_isFrobeniusAlgebra_upperTri2 (F : Type u) [Field F] :
    ¬ IsFrobeniusAlgebra F (UpperTri2 F) := fun hFrob ↦ by
  let e := frobeniusStandardDualEquivRight F (UpperTri2 F)
  let ψ₀ : StandardDual F (UpperTri2 F) := (StandardDual.equivDual F (UpperTri2 F)).symm
    { toFun := UpperTri2.a11, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ by simp }
  let ι : UpperTriSimple1 F →ₗ[(UpperTri2 F)ᵐᵒᵖ] StandardDual F (UpperTri2 F) :=
    { toFun := fun c ↦ c.val • ψ₀
      map_add' := fun c₁ c₂ ↦ add_smul c₁.val c₂.val ψ₀
      map_smul' := fun m c ↦ StandardDual.ext fun x ↦ by
        simp [ψ₀, StandardDual.smul_op_apply, mul_assoc, mul_left_comm] }
  have h0 : e.symm.toLinearMap ∘ₗ ι = 0 := (subsingleton_hom_upperTriSimple1 F).elim _ 0
  have hψ0 : ψ₀ = 0 := e.symm.injective <| by
    simpa [ι] using LinearMap.congr_fun h0 ⟨1⟩
  have h10 : (1 : F) = 0 := by
    simpa [ψ₀] using congrArg (fun φ ↦ StandardDual.equivDual F (UpperTri2 F) φ 1) hψ0
  exact one_ne_zero h10

/-- `UpperTri2 F` is **not** a symmetric `F`-algebra over any field `F`. -/
theorem not_isSymmetricAlgebra_upperTri2 (F : Type u) [Field F] :
    ¬ IsSymmetricAlgebra F (UpperTri2 F) :=
  fun _ ↦ not_isFrobeniusAlgebra_upperTri2 F inferInstance

/-- Over the non-symmetric split algebra `T = UpperTri2 F`, `M × N` from Examples 4.1 and 4.2 is a
finitely generated **skew** `(T, T)`-bimodule that is **not perfect** (`¬ IsPerfectBimodule`) and
has **nonzero reciprocity multiplicity** (`= 1`), formalizing `st-cat.tex`, lines 587 and 641. -/
theorem exists_skew_not_perfect_nonzero_multiplicity (F : Type u) [Field F] :
    IsSkewBimodule F (UpperTri2 F) (UpperTri2 F)
      (example41Bimodule F (UpperTri2 F) (UpperTri2 F) (UpperTriSimple1 F) (UpperTriSimple1 F) ×
        example42CanonicalBimodule F (UpperTri2 F) (UpperTri2 F)) ∧
    ¬ IsPerfectBimodule (UpperTri2 F) (UpperTri2 F)
      (example41Bimodule F (UpperTri2 F) (UpperTri2 F) (UpperTriSimple1 F) (UpperTriSimple1 F) ×
        example42CanonicalBimodule F (UpperTri2 F) (UpperTri2 F)) ∧
    indecomposableMultiplicity (UpperTri2 F)ᵐᵒᵖ
      (RightTensor F (UpperTri2 F) (UpperTriSimple1 F)
        (example41Bimodule F (UpperTri2 F) (UpperTri2 F) (UpperTriSimple1 F) (UpperTriSimple1 F) ×
          example42CanonicalBimodule F (UpperTri2 F) (UpperTri2 F)))
      (projectiveCover F (UpperTri2 F) (UpperTriSimple1 F)) = 1 ∧
    indecomposableMultiplicity (UpperTri2 F)ᵐᵒᵖ
      (RightHom F (UpperTri2 F)
        (example41Bimodule F (UpperTri2 F) (UpperTri2 F) (UpperTriSimple1 F) (UpperTriSimple1 F) ×
          example42CanonicalBimodule F (UpperTri2 F) (UpperTri2 F))
        (UpperTriSimple1 F))
      (injectiveHull F (UpperTri2 F) (UpperTriSimple1 F)) = 1 := by
  let T := UpperTri2 F
  let S₁ := UpperTriSimple1 F
  let M := example41Bimodule F T T S₁ S₁
  let N := example42CanonicalBimodule F T T
  have hSkewM : IsSkewBimodule F T T M := isSkewBimodule_example41Bimodule F T T S₁ S₁
  have hSkewN : IsSkewBimodule F T T N := isSkewBimodule_example42CanonicalBimodule F T T
  have hSkewMN : IsSkewBimodule F T T (M × N) := isSkewBimodule_prod hSkewM hSkewN
  have hNotPerf : ¬ IsPerfectBimodule T T (M × N) := fun ⟨_, hProjMN⟩ ↦ by
    have hProjN : Module.Projective Tᵐᵒᵖ
        (OuterBimodule F (StandardDual F (example42CanonicalD F T)) (example42CanonicalE F T)) :=
      Module.Projective.of_split (LinearMap.inr Tᵐᵒᵖ M N) (LinearMap.snd Tᵐᵒᵖ M N)
        (LinearMap.ext fun _ ↦ rfl)
    obtain ⟨c₂, ⟨ec₂⟩, -⟩ := SimpleIsoClass.existsUnique_equiv (A := T) (S := UpperTriSimple2 F)
    have hc₂_sub : Subsingleton (StandardDual F T →ₗ[Tᵐᵒᵖ] c₂.rep) :=
      ⟨fun f₁ f₂ ↦ LinearMap.ext fun φ ↦ ec₂.injective <| by
        have hEq := (subsingleton_hom_standardDual_upperTriSimple2 F).elim
          (ec₂.toLinearMap ∘ₗ f₁) (ec₂.toLinearMap ∘ₗ f₂)
        exact LinearMap.congr_fun hEq φ⟩
    let i₂ : Example42IndexD F T := ⟨c₂, hc₂_sub⟩
    have _ : Nontrivial i₂.cls.rep := IsSimpleModule.nontrivial Tᵐᵒᵖ i₂.cls.rep
    have _ : Nontrivial (example42CanonicalD F T) := by
      classical
      obtain ⟨x, hx⟩ := exists_ne (0 : i₂.cls.rep)
      refine ⟨0, Pi.single (M := fun k : Example42IndexD F T ↦ k.cls.rep) i₂ x, fun h ↦ hx ?_⟩
      have h1 : Pi.single (M := fun k : Example42IndexD F T ↦ k.cls.rep) i₂ x i₂ = x :=
        Pi.single_eq_same (M := fun k : Example42IndexD F T ↦ k.cls.rep) i₂ x
      have h2 : Pi.single (M := fun k : Example42IndexD F T ↦ k.cls.rep) i₂ x i₂ = 0 :=
        congrFun h.symm i₂
      exact h1.symm.trans h2
    have _ : Nontrivial (StandardDual F (example42CanonicalD F T)) :=
      not_subsingleton_iff_nontrivial.mp fun _ ↦ by
        have _ : Subsingleton (StandardDual F (StandardDual F (example42CanonicalD F T))) :=
          (StandardDual.equivDual F _).toEquiv.subsingleton
        have _ : Subsingleton (example42CanonicalD F T) :=
          (StandardDual.bidualEquivRight F T (example42CanonicalD F T)).toEquiv.subsingleton
        exact false_of_nontrivial_of_subsingleton (example42CanonicalD F T)
    have hpos : 0 < Module.finrank F (StandardDual F (example42CanonicalD F T)) :=
      Module.finrank_pos
    let idx0 : Fin (Module.finrank F (StandardDual F (example42CanonicalD F T))) := ⟨0, hpos⟩
    let ePi := outerBimoduleEquivPiRight F T (StandardDual F (example42CanonicalD F T))
      (example42CanonicalE F T)
    have _ : Module.Projective Tᵐᵒᵖ (Fin (Module.finrank F _) → example42CanonicalE F T) :=
      Module.Projective.of_equiv ePi
    have _ : Module.Projective Tᵐᵒᵖ (example42CanonicalE F T) := by
      classical
      exact Module.Projective.of_split
        (LinearMap.single Tᵐᵒᵖ (fun _ ↦ example42CanonicalE F T) idx0) (LinearMap.proj idx0)
        (LinearMap.ext fun x ↦ by simp)
    obtain ⟨c₁, ⟨ec₁⟩, -⟩ := SimpleIsoClass.existsUnique_equiv (A := T) (S := S₁)
    have hc₁_sub : Subsingleton (c₁.rep →ₗ[Tᵐᵒᵖ] T) :=
      ⟨fun f₁ f₂ ↦ LinearMap.ext fun x ↦ by
        have hEq := (subsingleton_hom_upperTriSimple1 F).elim
          (f₁ ∘ₗ ec₁.symm.toLinearMap) (f₂ ∘ₗ ec₁.symm.toLinearMap)
        simpa using LinearMap.congr_fun hEq (ec₁ x)⟩
    let j₁ : Example42IndexE F T := ⟨c₁, hc₁_sub⟩
    have _ : Module.Projective Tᵐᵒᵖ j₁.cls.rep := by
      classical
      exact Module.Projective.of_split (example42SingleE j₁) (LinearMap.proj j₁)
        (proj_comp_example42SingleE_eq_id j₁)
    have _ : Nontrivial j₁.cls.rep := IsSimpleModule.nontrivial Tᵐᵒᵖ j₁.cls.rep
    have _ : FiniteDimensional F j₁.cls.rep := finiteDimensional_of_isSimpleModule F T j₁.cls.rep
    have _ : Module.Finite Tᵐᵒᵖ j₁.cls.rep :=
      Module.Finite.of_restrictScalars_finite F Tᵐᵒᵖ j₁.cls.rep
    obtain ⟨g, hg⟩ := exists_ne_zero_hom_self_of_projective (B := T) (P := j₁.cls.rep)
    exact hg (j₁.sub.elim g 0)
  have hMult1 : indecomposableMultiplicity Tᵐᵒᵖ (RightTensor F T S₁ (M × N))
      (projectiveCover F T S₁) = 1 := by
    classical
    have hRefl : Nonempty (S₁ ≃ₗ[Tᵐᵒᵖ] S₁) := ⟨LinearEquiv.refl Tᵐᵒᵖ S₁⟩
    rw [indecomposableMultiplicity_eq_of_linearEquiv (N := projectiveCover F T S₁)
        (rightTensorProdEquiv F T T S₁ M N),
      indecomposableMultiplicity_prod, (reciprocity_example41Bimodule F T T S₁ S₁ S₁ S₁).1,
      (reciprocity_example42CanonicalBimodule F T T S₁ S₁).1]
    simp only [hRefl, ↓reduceIte, mul_one, add_zero]
  have hMult2 : indecomposableMultiplicity Tᵐᵒᵖ (RightHom F T (M × N) S₁)
      (injectiveHull F T S₁) = 1 := by
    rw [← reciprocity_projective_injective hSkewMN]
    exact hMult1
  exact ⟨hSkewMN, hNotPerf, hMult1, hMult2⟩

end NonSymmetricSplitWitness

end Papers.arxiv_2610_11276

end
