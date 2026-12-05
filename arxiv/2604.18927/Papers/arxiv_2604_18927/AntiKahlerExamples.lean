module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofiane Bouarroudj, Jiefeng Liu, Liwen
   Zhang, "Hyper relative differential operators on Lie algebras", arXiv:2604.18927,
   https://arxiv.org/abs/2604.18927v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2604_18927.HyperHessian

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Non-Abelian Hyper Anti-Kähler and Para-Hyper Anti-Kähler Pre-Lie Witnesses

Intended-domain non-vacuity witnesses for Section 5.2 of Sofiane Bouarroudj, Jiefeng Liu, and
Liwen Zhang, *Hyper relative differential operators on Lie algebras*, `arXiv:2604.18927v1`,
proved under standard Lean axioms:

1. **Six-dimensional hyperbolic left pre-Lie algebra (`HyperbolicPreLie6 R`)**:
   - Defined over any commutative ring $R$ on basis $\{e_1, \dots, e_6\}$ by
     $e_5 \cdot e_1 = e_1$, $e_5 \cdot e_2 = e_2$, $e_5 \cdot e_3 = -e_3$,
     $e_5 \cdot e_4 = -e_4$, with non-abelian sub-adjacent Lie algebra (`[e_5, e_1] = e_1`).
2. **Para-hyper anti-Kähler witness over $\mathbb{R}$**:
   - Explicit involutive Hessian triple $(\mathscr{B}_1, \mathscr{B}_2, \mathscr{B}_3)$ forming a
     $(1, 1, -1)$-hyper Hessian structure over every commutative ring $R$, inducing a genuine
     non-abelian `IsParaHyperAntiKahlerStructure` (and `IsParaAntiHermitianLieStructure`) on
     `HyperbolicPreLie6 ℝ` (`hyperbolicPreLie6_paraHyperAntiKahler_witness`).
3. **Hyper anti-Kähler witness over $\mathbb{C}$**:
   - Rescaling $\mathscr{B}_3$ by $i$ on `HyperbolicPreLie6 ℂ` yields a $(-1, -1, -1)$-hyper
     Hessian structure and a genuine non-abelian `IsHyperAntiKahlerStructure` on
     `HyperbolicPreLie6 ℂ` (`hyperbolicPreLie6Complex_hyperAntiKahler_witness`).

## Main declarations

- `Papers.arxiv_2604_18927.HyperbolicPreLie6`, `not_isLieAbelian_hyperbolicPreLie6`
- `Papers.arxiv_2604_18927.hyperbolicPreLie6HessForm`, `hyperbolicPreLie6HessEquiv`,
  `isHyperHessianWith_hyperbolicPreLie6`, `isHyperHessian_hyperbolicPreLie6`,
  `hyperbolicPreLie6_paraHyperAntiKahler_witness`
- `Papers.arxiv_2604_18927.hyperbolicPreLie6ComplexHessForm`,
  `hyperbolicPreLie6ComplexHessEquiv`, `isHyperHessianWith_hyperbolicPreLie6Complex`,
  `isHyperHessian_hyperbolicPreLie6Complex`, `hyperbolicPreLie6Complex_hyperAntiKahler_witness`

## Source correspondence

Instantiates Definitions 5.8, 5.10, and 5.12 and Proposition 5.13 (`pro:hyper-hes`, lines
1054–1126) of `Hyper-differential-operators0120-2.tex`
(`arXiv:2604.18927v1`) on non-abelian $6$-dimensional pre-Lie algebras over $\mathbb{R}$ and
$\mathbb{C}$.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2604_18927

section Helpers

private lemma zmod3_cases6 (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have h : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  exact h i

private def vec6 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) : Fin 6 → α := ![a₀, a₁, a₂, a₃, a₄, a₅]

@[simp] private lemma vec6_0 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 0 = a₀ := rfl
@[simp] private lemma vec6_1 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 1 = a₁ := rfl
@[simp] private lemma vec6_2 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 2 = a₂ := rfl
@[simp] private lemma vec6_3 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 3 = a₃ := rfl
@[simp] private lemma vec6_4 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 4 = a₄ := rfl
@[simp] private lemma vec6_5 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    vec6 a₀ a₁ a₂ a₃ a₄ a₅ 5 = a₅ := rfl

private lemma fin6_ext {α : Type*} {u v : Fin 6 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2)
    (h3 : u 3 = v 3) (h4 : u 4 = v 4) (h5 : u 5 = v 5) : u = v := by
  ext k; fin_cases k <;> assumption

private lemma sum_fin6 {R : Type*} [AddCommMonoid R] (f : Fin 6 → R) :
    (∑ i : Fin 6, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := Fin.sum_univ_six f

private def dualEquivVec6 {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (eA : A ≃ₗ[R] (Fin 6 → R)) : (Fin 6 → R) ≃ₗ[R] Module.Dual R A where
  toFun u :=
    { toFun := fun y ↦ ∑ j : Fin 6, u j * eA y j
      map_add' := fun _ _ ↦ by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  invFun ξ j := ξ (eA.symm (Pi.single j 1))
  left_inv u := by
    ext j
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  right_inv ξ := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hy : y = ∑ j : Fin 6, eA y j • eA.symm (Pi.single j 1) := eA.injective <| by
      rw [map_sum]; ext k
      simp only [map_smul, LinearEquiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    conv_rhs => rw [hy, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  map_add' _ _ := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_mul, Finset.sum_add_distrib,
      LinearMap.add_apply]
  map_smul' _ _ := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      LinearMap.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def bilinOfEnd6 {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (eA : A ≃ₗ[R] (Fin 6 → R)) (M : Module.End R (Fin 6 → R)) : LinearMap.BilinForm R A :=
  LinearMap.mk₂ R (fun x y ↦ ∑ j : Fin 6, M (eA x) j * eA y j)
    (fun _ _ _ ↦ by simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

@[simp] private lemma bilinOfEnd6_apply {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (eA : A ≃ₗ[R] (Fin 6 → R)) (M : Module.End R (Fin 6 → R)) (x y : A) :
    bilinOfEnd6 eA M x y = ∑ j : Fin 6, M (eA x) j * eA y j := by simp [bilinOfEnd6]

private def hessEquivOfAuto6 {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (eA : A ≃ₗ[R] (Fin 6 → R)) (φ : (Fin 6 → R) ≃ₗ[R] (Fin 6 → R)) :
    A ≃ₗ[R] CoregularDual R A :=
  (eA.trans (φ.trans (dualEquivVec6 eA))).trans (CoregularDual.equivDual R A).symm

@[simp] private lemma hessEquivOfAuto6_toDual_apply {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] (eA : A ≃ₗ[R] (Fin 6 → R)) (φ : (Fin 6 → R) ≃ₗ[R] (Fin 6 → R)) (x y : A) :
    (hessEquivOfAuto6 eA φ x).toDual y = ∑ j : Fin 6, φ (eA x) j * eA y j := by
  simp [hessEquivOfAuto6, dualEquivVec6]

private lemma hessEquivOfAuto6_toLinearMap {R A : Type*} [CommRing R] [LeftPreLieRing A]
    [LeftPreLieAlgebra R A] (eA : A ≃ₗ[R] (Fin 6 → R)) (φ : (Fin 6 → R) ≃ₗ[R] (Fin 6 → R)) :
    (hessEquivOfAuto6 eA φ).toLinearMap = hessFlat (bilinOfEnd6 eA φ.toLinearMap) := by
  ext x y; simp

private lemma nondegenerate_bilinOfAuto6_of_isSymm {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] (eA : A ≃ₗ[R] (Fin 6 → R)) (φ : (Fin 6 → R) ≃ₗ[R] (Fin 6 → R))
    (hsymm : (bilinOfEnd6 eA φ.toLinearMap).IsSymm) :
    (bilinOfEnd6 eA φ.toLinearMap).Nondegenerate := by
  have hsep : (bilinOfEnd6 eA φ.toLinearMap).SeparatingLeft := fun x hx ↦
    (eA.trans (φ.trans (dualEquivVec6 eA))).injective <| by
      rw [map_zero]; ext y; simpa [dualEquivVec6] using hx y
  exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ (hsymm.eq y x).trans (hy x)⟩

private lemma nijOp_hessEquivOfAuto6_apply {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (eA : A ≃ₗ[R] (Fin 6 → R)) (φ : ZMod 3 → (Fin 6 → R) ≃ₗ[R] (Fin 6 → R))
    (i : ZMod 3) (x : A) :
    nijOp (fun k ↦ hessEquivOfAuto6 eA (φ k)) i x =
      eA.symm ((φ (i - 1)).symm (φ (i + 1) (eA x))) := by
  simp [nijOp_apply, hessEquivOfAuto6]

end Helpers

/-! ### Six-Dimensional Hyperbolic Pre-Lie Algebra (`HyperbolicPreLie6`) -/

/-- Bilinear multiplication on $R^6$ defined by $e_5 \cdot e_1 = e_1$, $e_5 \cdot e_2 = e_2$,
$e_5 \cdot e_3 = -e_3$, and $e_5 \cdot e_4 = -e_4$. -/
def hyperbolicPreLie6Mul (R : Type*) [CommRing R] :
    (Fin 6 → R) →ₗ[R] (Fin 6 → R) →ₗ[R] (Fin 6 → R) :=
  LinearMap.mk₂ R
    (fun u v ↦ vec6 (u 4 * v 0) (u 4 * v 1) (-u 4 * v 2) (-u 4 * v 3) 0 0)
    (fun _ _ _ ↦ by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring)
    (fun _ _ _ ↦ by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring)

@[simp] private lemma hyperbolicPreLie6Mul_0 {R : Type*} [CommRing R] (u v : Fin 6 → R) :
    hyperbolicPreLie6Mul R u v 0 = u 4 * v 0 := by simp [hyperbolicPreLie6Mul]
@[simp] private lemma hyperbolicPreLie6Mul_1 {R : Type*} [CommRing R] (u v : Fin 6 → R) :
    hyperbolicPreLie6Mul R u v 1 = u 4 * v 1 := by simp [hyperbolicPreLie6Mul]
@[simp] private lemma hyperbolicPreLie6Mul_2 {R : Type*} [CommRing R] (u v : Fin 6 → R) :
    hyperbolicPreLie6Mul R u v 2 = -u 4 * v 2 := by simp [hyperbolicPreLie6Mul]
@[simp] private lemma hyperbolicPreLie6Mul_3 {R : Type*} [CommRing R] (u v : Fin 6 → R) :
    hyperbolicPreLie6Mul R u v 3 = -u 4 * v 3 := by simp [hyperbolicPreLie6Mul]
@[simp] private lemma hyperbolicPreLie6Mul_4 {R : Type*} [CommRing R] (u v : Fin 6 → R) :
    hyperbolicPreLie6Mul R u v 4 = 0 := by simp [hyperbolicPreLie6Mul]
@[simp] private lemma hyperbolicPreLie6Mul_5 {R : Type*} [CommRing R] (u v : Fin 6 → R) :
    hyperbolicPreLie6Mul R u v 5 = 0 := by simp [hyperbolicPreLie6Mul]

/-- `hyperbolicPreLie6Mul R` is left-symmetric over every commutative ring $R$. -/
theorem isLeftSymmetric_hyperbolicPreLie6Mul (R : Type*) [CommRing R] :
    LinearMap.IsLeftSymmetric (hyperbolicPreLie6Mul R) := by
  intro u v w
  refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [LinearMap.mulAssociator_apply] <;> ring

/-- Six-dimensional hyperbolic left pre-Lie algebra over $R$. -/
abbrev HyperbolicPreLie6 (R : Type*) [CommRing R] :=
  LinearMap.BilinAlg (hyperbolicPreLie6Mul R)

/-- `LeftPreLieRing` instance on `HyperbolicPreLie6 R`. -/
instance instLeftPreLieRingHyperbolicPreLie6 (R : Type*) [CommRing R] :
    LeftPreLieRing (HyperbolicPreLie6 R) :=
  LinearMap.BilinAlg.leftPreLieRing (isLeftSymmetric_hyperbolicPreLie6Mul R)

/-- `LeftPreLieAlgebra` instance on `HyperbolicPreLie6 R`. -/
instance instLeftPreLieAlgebraHyperbolicPreLie6 (R : Type*) [CommRing R] :
    LeftPreLieAlgebra R (HyperbolicPreLie6 R) :=
  LinearMap.BilinAlg.leftPreLieAlgebra (isLeftSymmetric_hyperbolicPreLie6Mul R)

/-- `FiniteDimensional` instance on `HyperbolicPreLie6 K` over any field $K$. -/
instance instFiniteDimensionalHyperbolicPreLie6 (K : Type*) [Field K] :
    FiniteDimensional K (HyperbolicPreLie6 K) :=
  Module.Finite.equiv (LinearMap.toBilinAlg (hyperbolicPreLie6Mul K))

/-- `HyperbolicPreLie6 R` has non-abelian sub-adjacent Lie algebra over every nontrivial ring. -/
theorem not_isLieAbelian_hyperbolicPreLie6 (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsLieAbelian (HyperbolicPreLie6 R) := by
  intro hab
  have h := LieModule.IsTrivial.trivial
    (L := HyperbolicPreLie6 R) (M := HyperbolicPreLie6 R)
    ⟨vec6 0 0 0 0 1 0⟩ ⟨vec6 1 0 0 0 0 0⟩
  have h0 : (hyperbolicPreLie6Mul R (vec6 0 0 0 0 1 0) (vec6 1 0 0 0 0 0) -
      hyperbolicPreLie6Mul R (vec6 1 0 0 0 0 0) (vec6 0 0 0 0 1 0)) 0 = 0 :=
    congrArg (fun x : HyperbolicPreLie6 R ↦ x.val 0) h
  simp at h0

private def hypAuto1 (R : Type*) [CommRing R] : (Fin 6 → R) ≃ₗ[R] (Fin 6 → R) where
  toFun u := vec6 (u 2) (-u 3) (u 0) (-u 1) (-u 5) (-u 4)
  invFun w := vec6 (w 2) (-w 3) (w 0) (-w 1) (-w 5) (-w 4)
  left_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  right_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  map_add' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_smul' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

private def hypAuto2 (R : Type*) [CommRing R] : (Fin 6 → R) ≃ₗ[R] (Fin 6 → R) where
  toFun u := vec6 (u 3) (u 2) (u 1) (u 0) (u 4) (-u 5)
  invFun w := vec6 (w 3) (w 2) (w 1) (w 0) (w 4) (-w 5)
  left_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  right_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  map_add' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp; ring
  map_smul' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

private def hypAuto3 (R : Type*) [CommRing R] : (Fin 6 → R) ≃ₗ[R] (Fin 6 → R) where
  toFun u := vec6 (u 3) (-u 2) (-u 1) (u 0) (-u 4) (-u 5)
  invFun w := vec6 (w 3) (-w 2) (-w 1) (w 0) (-w 4) (-w 5)
  left_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  right_inv _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  map_add' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_smul' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

private def hypAuto (R : Type*) [CommRing R] : ZMod 3 → (Fin 6 → R) ≃ₗ[R] (Fin 6 → R)
  | 0 => hypAuto3 R
  | 1 => hypAuto1 R
  | 2 => hypAuto2 R

/-- Triple of symmetric Hessian forms $(\mathscr{B}_1, \mathscr{B}_2, \mathscr{B}_3)$ on
`HyperbolicPreLie6 R`. -/
def hyperbolicPreLie6HessForm (R : Type*) [CommRing R] (i : ZMod 3) :
    LinearMap.BilinForm R (HyperbolicPreLie6 R) :=
  bilinOfEnd6 (LinearMap.ofBilinAlg (hyperbolicPreLie6Mul R)) (hypAuto R i).toLinearMap

/-- Coregular musical equivalences $\mathscr{B}_i^\natural$ on `HyperbolicPreLie6 R`. -/
def hyperbolicPreLie6HessEquiv (R : Type*) [CommRing R] (i : ZMod 3) :
    HyperbolicPreLie6 R ≃ₗ[R] CoregularDual R (HyperbolicPreLie6 R) :=
  hessEquivOfAuto6 (LinearMap.ofBilinAlg (hyperbolicPreLie6Mul R)) (hypAuto R i)

/-- Pointwise evaluation compatibility of `hyperbolicPreLie6HessEquiv`. -/
@[simp, grind =]
theorem hyperbolicPreLie6HessEquiv_toDual_apply {R : Type*} [CommRing R] (i : ZMod 3)
    (x y : HyperbolicPreLie6 R) :
    (hyperbolicPreLie6HessEquiv R i x).toDual y = hyperbolicPreLie6HessForm R i x y := by
  simp [hyperbolicPreLie6HessEquiv, hyperbolicPreLie6HessForm]

/-- Each `hyperbolicPreLie6HessForm R i` is a Hessian structure on `HyperbolicPreLie6 R`. -/
theorem isHessianStructure_hyperbolicPreLie6HessForm (R : Type*) [CommRing R] (i : ZMod 3) :
    IsHessianStructure (hyperbolicPreLie6HessForm R i) := by
  have hsymm : (hyperbolicPreLie6HessForm R i).IsSymm := ⟨fun x y ↦ by
    rcases zmod3_cases6 i with rfl | rfl | rfl <;>
      (simp [hyperbolicPreLie6HessForm, hypAuto, hypAuto1, hypAuto2, hypAuto3, sum_fin6]; ring)⟩
  refine ⟨hsymm, nondegenerate_bilinOfAuto6_of_isSymm _ _ hsymm, fun x y z ↦ ?_⟩
  rcases zmod3_cases6 i with rfl | rfl | rfl <;>
    (simp [hyperbolicPreLie6HessForm, hypAuto, hypAuto1, hypAuto2, hypAuto3, sum_fin6]; ring)

/-- Over every commutative ring $R$, `hyperbolicPreLie6HessForm R` and
`hyperbolicPreLie6HessEquiv R` form a $(1, 1, -1)$-hyper Hessian structure on
`HyperbolicPreLie6 R`. -/
theorem isHyperHessianWith_hyperbolicPreLie6 (R : Type*) [CommRing R] :
    IsHyperHessianWith (stdParaEps R)
      (hyperbolicPreLie6HessForm R) (hyperbolicPreLie6HessEquiv R) := by
  refine isHyperHessianWith_iff.mpr ⟨isHessianStructure_hyperbolicPreLie6HessForm R,
    hyperbolicPreLie6HessEquiv_toDual_apply, ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · rcases zmod3_cases6 i with rfl | rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl stdParaEps_one
    · exact Or.inl stdParaEps_two
  · have hh := isHessianStructure_hyperbolicPreLie6HessForm R i
    rw [hyperbolicPreLie6HessEquiv, hessEquivOfAuto6_toLinearMap]
    exact (isHessianStructure_iff_isRelativeDiffOp hh.1 hh.2.1).mp hh
  · refine LinearMap.ext fun x ↦ (LinearMap.ofBilinAlg _).injective ?_
    rcases zmod3_cases6 i with rfl | rfl | rfl
    · change (LinearMap.ofBilinAlg _) (nijOp (hyperbolicPreLie6HessEquiv R) 0
          (nijOp (hyperbolicPreLie6HessEquiv R) 0 x)) =
        (LinearMap.ofBilinAlg _) (stdParaEps R 0 • x)
      have h0 : stdParaEps R 0 = -1 := rfl
      unfold hyperbolicPreLie6HessEquiv
      rw [h0, neg_one_smul, map_neg, nijOp_hessEquivOfAuto6_apply, nijOp_hessEquivOfAuto6_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        show (0 : ZMod 3) - 1 = 2 by decide, show (0 : ZMod 3) + 1 = 1 by decide]
      ext k; fin_cases k <;> simp [hypAuto, hypAuto1, hypAuto2]
    · change (LinearMap.ofBilinAlg _) (nijOp (hyperbolicPreLie6HessEquiv R) 1
          (nijOp (hyperbolicPreLie6HessEquiv R) 1 x)) =
        (LinearMap.ofBilinAlg _) (stdParaEps R 1 • x)
      unfold hyperbolicPreLie6HessEquiv
      rw [stdParaEps_one, one_smul, nijOp_hessEquivOfAuto6_apply, nijOp_hessEquivOfAuto6_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        show (1 : ZMod 3) - 1 = 0 by decide, show (1 : ZMod 3) + 1 = 2 by decide]
      ext k; fin_cases k <;> simp [hypAuto, hypAuto2, hypAuto3]
    · change (LinearMap.ofBilinAlg _) (nijOp (hyperbolicPreLie6HessEquiv R) 2
          (nijOp (hyperbolicPreLie6HessEquiv R) 2 x)) =
        (LinearMap.ofBilinAlg _) (stdParaEps R 2 • x)
      unfold hyperbolicPreLie6HessEquiv
      rw [stdParaEps_two, one_smul, nijOp_hessEquivOfAuto6_apply, nijOp_hessEquivOfAuto6_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) + 1 = 0 by decide]
      ext k; fin_cases k <;> simp [hypAuto, hypAuto1, hypAuto3]

/-- Over every field $K$, `hyperbolicPreLie6HessForm K` is a $(1, 1, -1)$-hyper Hessian structure
on `HyperbolicPreLie6 K`. -/
theorem isHyperHessian_hyperbolicPreLie6 (K : Type*) [Field K] :
    IsHyperHessian (stdParaEps K) (hyperbolicPreLie6HessForm K) := by
  rw [isHyperHessian_iff_exists_isHyperHessianWith]
  exact ⟨hyperbolicPreLie6HessEquiv K, isHyperHessianWith_hyperbolicPreLie6 K⟩

/-- Non-abelian real witness for $(1, 1, -1)$-hyper Hessian and para-hyper anti-Kähler structures
on `HyperbolicPreLie6 ℝ`. -/
theorem hyperbolicPreLie6_paraHyperAntiKahler_witness :
    ¬ IsLieAbelian (HyperbolicPreLie6 ℝ) ∧
      IsHyperHessian (stdParaEps ℝ) (hyperbolicPreLie6HessForm ℝ) ∧
      IsParaHyperAntiKahlerStructure
        (hFlatBilinForm (stdParaEps ℝ) (hyperbolicPreLie6HessEquiv ℝ))
        (-nijOp (hyperbolicPreLie6HessEquiv ℝ) 1)
        (nijOp (hyperbolicPreLie6HessEquiv ℝ) 2)
        (-nijOp (hyperbolicPreLie6HessEquiv ℝ) 3) := by
  have h2 : IsSMulRegular ℝ (2 : ℕ) := fun a b (h : (2 : ℕ) • a = (2 : ℕ) • b) ↦
    mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
      (by simpa only [nsmul_eq_mul, Nat.cast_ofNat] using h)
  exact ⟨not_isLieAbelian_hyperbolicPreLie6 ℝ, isHyperHessian_hyperbolicPreLie6 ℝ,
    ((isHyperHessianWith_hyperbolicPreLie6 ℝ).isParaHyperAntiKahlerStructure h2).1⟩

private def hypAuto3Complex : (Fin 6 → ℂ) ≃ₗ[ℂ] (Fin 6 → ℂ) where
  toFun u := vec6 (Complex.I * u 3) (-Complex.I * u 2) (-Complex.I * u 1)
    (Complex.I * u 0) (-Complex.I * u 4) (-Complex.I * u 5)
  invFun w := vec6 (-Complex.I * w 3) (Complex.I * w 2) (Complex.I * w 1)
    (-Complex.I * w 0) (Complex.I * w 4) (Complex.I * w 5)
  left_inv u := by
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5];
       linear_combination -u _ * hI)
  right_inv w := by
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5];
       linear_combination -w _ * hI)
  map_add' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_smul' _ _ := by refine fin6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring

private def hypAutoComplex : ZMod 3 → (Fin 6 → ℂ) ≃ₗ[ℂ] (Fin 6 → ℂ)
  | 0 => hypAuto3Complex
  | 1 => hypAuto1 ℂ
  | 2 => hypAuto2 ℂ

/-- Rescaled Hessian triple $(\mathscr{B}_1, \mathscr{B}_2, i \mathscr{B}_3)$ on
`HyperbolicPreLie6 ℂ`. -/
def hyperbolicPreLie6ComplexHessForm (i : ZMod 3) :
    LinearMap.BilinForm ℂ (HyperbolicPreLie6 ℂ) :=
  bilinOfEnd6 (LinearMap.ofBilinAlg (hyperbolicPreLie6Mul ℂ)) (hypAutoComplex i).toLinearMap

/-- Coregular musical equivalences for `hyperbolicPreLie6ComplexHessForm`. -/
def hyperbolicPreLie6ComplexHessEquiv (i : ZMod 3) :
    HyperbolicPreLie6 ℂ ≃ₗ[ℂ] CoregularDual ℂ (HyperbolicPreLie6 ℂ) :=
  hessEquivOfAuto6 (LinearMap.ofBilinAlg (hyperbolicPreLie6Mul ℂ)) (hypAutoComplex i)

/-- Pointwise evaluation compatibility of `hyperbolicPreLie6ComplexHessEquiv`. -/
@[simp, grind =]
theorem hyperbolicPreLie6ComplexHessEquiv_toDual_apply (i : ZMod 3)
    (x y : HyperbolicPreLie6 ℂ) :
    (hyperbolicPreLie6ComplexHessEquiv i x).toDual y =
      hyperbolicPreLie6ComplexHessForm i x y := by
  simp [hyperbolicPreLie6ComplexHessEquiv, hyperbolicPreLie6ComplexHessForm]

/-- `hyperbolicPreLie6ComplexHessForm` and `hyperbolicPreLie6ComplexHessEquiv` form a
$(-1, -1, -1)$-hyper Hessian structure on `HyperbolicPreLie6 ℂ`. -/
theorem isHyperHessianWith_hyperbolicPreLie6Complex :
    IsHyperHessianWith (fun _ : ZMod 3 ↦ (-1 : ℂ))
      hyperbolicPreLie6ComplexHessForm hyperbolicPreLie6ComplexHessEquiv := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hhess : ∀ i : ZMod 3, IsHessianStructure (hyperbolicPreLie6ComplexHessForm i) := fun i ↦ by
    have hsymm : (hyperbolicPreLie6ComplexHessForm i).IsSymm := ⟨fun x y ↦ by
      rcases zmod3_cases6 i with rfl | rfl | rfl <;>
        (simp [hyperbolicPreLie6ComplexHessForm, hypAutoComplex, hypAuto1, hypAuto2,
          hypAuto3Complex, sum_fin6]; ring)⟩
    refine ⟨hsymm, nondegenerate_bilinOfAuto6_of_isSymm _ _ hsymm, fun x y z ↦ ?_⟩
    rcases zmod3_cases6 i with rfl | rfl | rfl <;>
      (simp [hyperbolicPreLie6ComplexHessForm, hypAutoComplex, hypAuto1, hypAuto2,
        hypAuto3Complex, sum_fin6]; ring)
  refine isHyperHessianWith_iff.mpr ⟨hhess, hyperbolicPreLie6ComplexHessEquiv_toDual_apply,
    ⟨fun _ ↦ Or.inr rfl, fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · rw [hyperbolicPreLie6ComplexHessEquiv, hessEquivOfAuto6_toLinearMap]
    exact (isHessianStructure_iff_isRelativeDiffOp (hhess i).1 (hhess i).2.1).mp (hhess i)
  · refine LinearMap.ext fun x ↦ (LinearMap.ofBilinAlg _).injective ?_
    rw [neg_one_smul]
    rcases zmod3_cases6 i with rfl | rfl | rfl
    · change (LinearMap.ofBilinAlg _) (nijOp hyperbolicPreLie6ComplexHessEquiv 0
          (nijOp hyperbolicPreLie6ComplexHessEquiv 0 x)) =
        (LinearMap.ofBilinAlg _) (-x)
      unfold hyperbolicPreLie6ComplexHessEquiv
      rw [map_neg, nijOp_hessEquivOfAuto6_apply, nijOp_hessEquivOfAuto6_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        show (0 : ZMod 3) - 1 = 2 by decide, show (0 : ZMod 3) + 1 = 1 by decide]
      ext k; fin_cases k <;> simp [hypAutoComplex, hypAuto1, hypAuto2]
    · change (LinearMap.ofBilinAlg _) (nijOp hyperbolicPreLie6ComplexHessEquiv 1
          (nijOp hyperbolicPreLie6ComplexHessEquiv 1 x)) =
        (LinearMap.ofBilinAlg _) (-x)
      unfold hyperbolicPreLie6ComplexHessEquiv
      rw [map_neg, nijOp_hessEquivOfAuto6_apply, nijOp_hessEquivOfAuto6_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        show (1 : ZMod 3) - 1 = 0 by decide, show (1 : ZMod 3) + 1 = 2 by decide]
      ext k; fin_cases k
      · simp [hypAutoComplex, hypAuto2, hypAuto3Complex]; linear_combination x.val 0 * hI
      · simp [hypAutoComplex, hypAuto2, hypAuto3Complex]; linear_combination x.val 1 * hI
      · simp [hypAutoComplex, hypAuto2, hypAuto3Complex]; linear_combination x.val 2 * hI
      · simp [hypAutoComplex, hypAuto2, hypAuto3Complex]; linear_combination x.val 3 * hI
      · simp [hypAutoComplex, hypAuto2, hypAuto3Complex]; linear_combination x.val 4 * hI
      · simp [hypAutoComplex, hypAuto2, hypAuto3Complex]; linear_combination x.val 5 * hI
    · change (LinearMap.ofBilinAlg _) (nijOp hyperbolicPreLie6ComplexHessEquiv 2
          (nijOp hyperbolicPreLie6ComplexHessEquiv 2 x)) =
        (LinearMap.ofBilinAlg _) (-x)
      unfold hyperbolicPreLie6ComplexHessEquiv
      rw [map_neg, nijOp_hessEquivOfAuto6_apply, nijOp_hessEquivOfAuto6_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) + 1 = 0 by decide]
      ext k; fin_cases k
      · simp [hypAutoComplex, hypAuto1, hypAuto3Complex]; linear_combination x.val 0 * hI
      · simp [hypAutoComplex, hypAuto1, hypAuto3Complex]; linear_combination x.val 1 * hI
      · simp [hypAutoComplex, hypAuto1, hypAuto3Complex]; linear_combination x.val 2 * hI
      · simp [hypAutoComplex, hypAuto1, hypAuto3Complex]; linear_combination x.val 3 * hI
      · simp [hypAutoComplex, hypAuto1, hypAuto3Complex]; linear_combination x.val 4 * hI
      · simp [hypAutoComplex, hypAuto1, hypAuto3Complex]; linear_combination x.val 5 * hI

/-- `hyperbolicPreLie6ComplexHessForm` is a $(-1, -1, -1)$-hyper Hessian structure on
`HyperbolicPreLie6 ℂ`. -/
theorem isHyperHessian_hyperbolicPreLie6Complex :
    IsHyperHessian (fun _ : ZMod 3 ↦ (-1 : ℂ)) hyperbolicPreLie6ComplexHessForm := by
  rw [isHyperHessian_iff_exists_isHyperHessianWith]
  exact ⟨hyperbolicPreLie6ComplexHessEquiv, isHyperHessianWith_hyperbolicPreLie6Complex⟩

/-- Non-abelian complex witness for $(-1, -1, -1)$-hyper Hessian and hyper anti-Kähler structures
on `HyperbolicPreLie6 ℂ`. -/
theorem hyperbolicPreLie6Complex_hyperAntiKahler_witness :
    ¬ IsLieAbelian (HyperbolicPreLie6 ℂ) ∧
      IsHyperHessian (fun _ : ZMod 3 ↦ (-1 : ℂ)) hyperbolicPreLie6ComplexHessForm ∧
      IsHyperAntiKahlerStructure
        (hFlatBilinForm (fun _ ↦ (-1 : ℂ)) hyperbolicPreLie6ComplexHessEquiv)
        (nijOp hyperbolicPreLie6ComplexHessEquiv 1)
        (nijOp hyperbolicPreLie6ComplexHessEquiv 2)
        (nijOp hyperbolicPreLie6ComplexHessEquiv 3) := by
  have h2 : IsSMulRegular ℂ (2 : ℕ) := fun a b (h : (2 : ℕ) • a = (2 : ℕ) • b) ↦
    mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
      (by simpa only [nsmul_eq_mul, Nat.cast_ofNat] using h)
  exact ⟨not_isLieAbelian_hyperbolicPreLie6 ℂ, isHyperHessian_hyperbolicPreLie6Complex,
    (isHyperHessianWith_hyperbolicPreLie6Complex.isHyperAntiKahlerStructure h2).1⟩

end Papers.arxiv_2604_18927
