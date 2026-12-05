module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Tâm Quang Trinh, "Free Immersions in
   Critical Dimension from Lie Groups", arXiv:2609.24777, https://arxiv.org/abs/2609.24777.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal
public import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialUnitary
public import TauCeti.RepresentationTheory.SU2.StandardBasis
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Lie Algebra Coordinates and Irreducible Representations of `U(1)`, `SU(2)`, and `SO(3)`

This module formalizes Sections 1.1, 1.2 (Examples 1–4), and 1.4 of Trinh, *Free Immersions in
Critical Dimension from Lie Groups* (`arXiv:2609.24777`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Lie algebra bases and $\mathfrak{su}(2) \simeq \mathfrak{so}(3)$ (Section 1.1)**:
   the standard basis $\{e, f, h\}$ of $\mathfrak{sl}_2(\mathbb{C})$, the Pauli-normalized basis
   $\{\Xi_1, \Xi_2, \Xi_3\}$ of $\mathfrak{su}(2)$, its isomorphism with the cross-product basis
   $\{\xi_1, \xi_2, \xi_3\}$ of $\mathfrak{so}(3)$, and compatibility with the double cover
   $\varpi : \mathrm{SU}(2) \to \mathrm{SO}(3)$.
2. **Circle and torus representations (Section 1.2, Examples 1–2)**:
   the complex characters $\psi_w$ of $\mathbb{R}/2\pi\mathbb{Z}$ and $\psi_{\vec{w}}$ of
   $(\mathbb{R}/2\pi\mathbb{Z})^d$, the real $2$-dimensional representations $\varphi_{\vec{w}}$,
   and the identification of $\varphi_1$ with $\mathrm{SO}(2)$.
3. **Irreducible representations of $\mathrm{SU}(2)$ and $\mathrm{SO}(3)$ and explicit matrices
   (Section 1.2, Examples 3–4, and Section 1.4)**:
   the homogeneous degree-$2\ell$ polynomial representations $W_{2\ell}$, the real basis
   $\{\mathsf{v}_0^\ell, \mathsf{u}_1^\ell, \mathsf{v}_1^\ell, \dots,
   \mathsf{u}_\ell^\ell, \mathsf{v}_\ell^\ell\}$ spanning the $\mathfrak{su}(2)$-stable real
   subspace $V_\ell \subset W_{2\ell}$, the descended real representations
   $\rho_\ell : \mathrm{SO}(3) \to \mathrm{GL}(V_\ell)$, the differential matrices
   $d\rho_\ell(\xi_\alpha)$, their cyclic bracket relations, and the explicit tables for
   $\ell = 1, 2, 3$.
-/

public section

namespace Papers.arxiv_2609_24777

open Matrix Complex MvPolynomial
open scoped Matrix.Norms.Operator

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  TauCeti.normedAlgebraRatOfReal

/-! ### Section 1.1: Coordinates for $\mathfrak{sl}_2(\mathbb{C})$, $\mathfrak{su}(2)$, and
$\mathfrak{so}(3)$ -/

/-- Standard nilpotent raising generator $e \in \mathfrak{sl}_2(\mathbb{C})$. -/
def sl2E : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 0, 0]

/-- Standard nilpotent lowering generator $f \in \mathfrak{sl}_2(\mathbb{C})$. -/
def sl2F : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 0; 1, 0]

/-- Standard semisimple Cartan generator $h \in \mathfrak{sl}_2(\mathbb{C})$. -/
def sl2H : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, -1]

/-- The standard basis $\{\Xi_1, \Xi_2, \Xi_3\}$ of $\mathfrak{su}(2)$, given by
$\Xi_\alpha = -\frac{i}{2}\sigma_\alpha$ via `TauCeti.suTwoEquiv`. -/
def su2Xi (i : Fin 3) : TauCeti.SU2.lieAlgebra :=
  TauCeti.suTwoEquiv (Pi.single i 1)

theorem toMatrix_su2Xi_zero :
    TauCeti.SU2.toMatrix (su2Xi 0) = -(Complex.I / 2) • (sl2E + sl2F) := by
  rw [su2Xi, TauCeti.toMatrix_suTwoEquiv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply, sl2E, sl2F]

theorem toMatrix_su2Xi_one :
    TauCeti.SU2.toMatrix (su2Xi 1) = -(1 / 2 : ℂ) • (sl2E - sl2F) := by
  rw [su2Xi, TauCeti.toMatrix_suTwoEquiv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply, sl2E, sl2F]
  · linear_combination (1 / 2 : ℂ) * Complex.I_sq
  · linear_combination -(1 / 2 : ℂ) * Complex.I_sq

theorem toMatrix_su2Xi_two :
    TauCeti.SU2.toMatrix (su2Xi 2) = -(Complex.I / 2) • sl2H := by
  rw [su2Xi, TauCeti.toMatrix_suTwoEquiv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply, sl2H]

private lemma cross_single_zero_one :
    (Pi.single 0 1 : Fin 3 → ℝ) ⨯₃ Pi.single 1 1 = Pi.single 2 1 := by
  ext i; fin_cases i <;> simp [crossProduct]
private lemma cross_single_one_two :
    (Pi.single 1 1 : Fin 3 → ℝ) ⨯₃ Pi.single 2 1 = Pi.single 0 1 := by
  ext i; fin_cases i <;> simp [crossProduct]
private lemma cross_single_two_zero :
    (Pi.single 2 1 : Fin 3 → ℝ) ⨯₃ Pi.single 0 1 = Pi.single 1 1 := by
  ext i; fin_cases i <;> simp [crossProduct]

theorem lie_su2Xi_zero_one : ⁅su2Xi 0, su2Xi 1⁆ = su2Xi 2 := by
  simp only [su2Xi, TauCeti.lie_suTwoEquiv, cross_single_zero_one]
theorem lie_su2Xi_one_two : ⁅su2Xi 1, su2Xi 2⁆ = su2Xi 0 := by
  simp only [su2Xi, TauCeti.lie_suTwoEquiv, cross_single_one_two]
theorem lie_su2Xi_two_zero : ⁅su2Xi 2, su2Xi 0⁆ = su2Xi 1 := by
  simp only [su2Xi, TauCeti.lie_suTwoEquiv, cross_single_two_zero]

/-- The corresponding basis $\{\xi_1, \xi_2, \xi_3\}$ of $\mathfrak{so}(3)$ under the Lie
algebra isomorphism `TauCeti.suTwoLieEquivSoThree : 𝔰𝔲(2) ≃ₗ⁅ℝ⁆ so(3)`. -/
def so3Xi (i : Fin 3) : LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  TauCeti.suTwoLieEquivSoThree (su2Xi i)

theorem so3Xi_eq_soThreeEquiv (i : Fin 3) :
    so3Xi i = TauCeti.soThreeEquiv ℝ (Pi.single i 1) := by
  rw [so3Xi, su2Xi, TauCeti.suTwoLieEquivSoThree_suTwoEquiv]

theorem lie_so3Xi_zero_one : ⁅so3Xi 0, so3Xi 1⁆ = so3Xi 2 := by
  simp only [so3Xi_eq_soThreeEquiv, TauCeti.lie_soThreeEquiv, cross_single_zero_one]
theorem lie_so3Xi_one_two : ⁅so3Xi 1, so3Xi 2⁆ = so3Xi 0 := by
  simp only [so3Xi_eq_soThreeEquiv, TauCeti.lie_soThreeEquiv, cross_single_one_two]
theorem lie_so3Xi_two_zero : ⁅so3Xi 2, so3Xi 0⁆ = so3Xi 1 := by
  simp only [so3Xi_eq_soThreeEquiv, TauCeti.lie_soThreeEquiv, cross_single_two_zero]

/-- The one-parameter subgroup $t \mapsto \exp(t \Xi_\alpha)$ in $\mathrm{SU}(2)$. -/
def su2Exp (α : Fin 3) (t : ℝ) : TauCeti.SU2 :=
  ⟨NormedSpace.exp (t • TauCeti.SU2.toMatrix (su2Xi α)),
    Matrix.exp_mem_specialUnitaryGroup_of_conjTranspose_eq_neg_of_trace_eq_zero
      (by rw [conjTranspose_smul, star_trivial, TauCeti.SU2.conjTranspose_toMatrix, smul_neg])
      (by rw [trace_smul, TauCeti.SU2.trace_toMatrix, smul_zero])⟩

/-- The one-parameter subgroup $t \mapsto \exp(t \xi_\alpha)$ in $\mathrm{SO}(3)$. -/
def so3Exp (α : Fin 3) (t : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨NormedSpace.exp (t • (so3Xi α : Matrix (Fin 3) (Fin 3) ℝ)),
    Matrix.exp_mem_specialOrthogonalGroup_of_mem_so _
      ((LieAlgebra.Orthogonal.so (Fin 3) ℝ).smul_mem t (so3Xi α).2)⟩

private lemma su2Exp_add (α : Fin 3) (s t : ℝ) :
    su2Exp α (s + t) = su2Exp α s * su2Exp α t := by
  apply Subtype.ext; simp only [su2Exp, Submonoid.coe_mul, add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)

private lemma su2Exp_zero (α : Fin 3) : su2Exp α 0 = 1 := by
  apply Subtype.ext; simp [su2Exp]

private lemma continuous_su2Exp (α : Fin 3) : Continuous (su2Exp α) :=
  continuous_induced_rng.mpr
    (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))

/-- The differential at `0` of `TauCeti.SU2.toSO3 ∘ su2Exp α` is `so3Xi α`. -/
theorem hasDerivAt_toSO3_su2Exp_zero (α : Fin 3) :
    HasDerivAt (fun t : ℝ => (TauCeti.SU2.toSO3 (su2Exp α t) : Matrix (Fin 3) (Fin 3) ℝ))
      (so3Xi α : Matrix (Fin 3) (Fin 3) ℝ) 0 := by
  set A : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.SU2.toMatrix (su2Xi α)
  let U : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t => NormedSpace.exp (t • A)
  have hU : HasDerivAt U A 0 := by simpa [U] using hasDerivAt_exp_smul_const A (0 : ℝ)
  have hUstar : HasDerivAt (fun t => star (U t)) (-A) 0 := by
    let fstar : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := star, map_add' := star_add, map_smul' := fun r x => by simp }
    have hfA : fstar A = -A := by
      change star A = -A; rw [Matrix.star_eq_conjTranspose]
      exact TauCeti.SU2.conjTranspose_toMatrix (su2Xi α)
    have h := fstar.hasFDerivAt.comp_hasDerivAt 0 hU; rw [hfA] at h; exact h
  have hvec (x : Fin 3 → ℝ) :
      HasDerivAt (fun t => (TauCeti.SU2.toSO3 (su2Exp α t) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x)
        ((so3Xi α : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) 0 := by
    have hconj : HasDerivAt (fun t => (U t * TauCeti.pauli x) * star (U t))
        (A * TauCeti.pauli x - TauCeti.pauli x * A) 0 := by
      change HasDerivAt ((fun t => U t * TauCeti.pauli x) * (fun t => star (U t))) _ 0
      simpa [U, sub_eq_add_neg, mul_assoc] using (hU.mul_const (TauCeti.pauli x)).mul hUstar
    have hcomm : A * TauCeti.pauli x - TauCeti.pauli x * A =
        TauCeti.pauli ((so3Xi α : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) := by
      rw [show A = -(Complex.I / 2) • TauCeti.pauli (Pi.single α 1) from
        TauCeti.toMatrix_suTwoEquiv (Pi.single α 1), smul_mul_assoc, mul_smul_comm, ← smul_sub,
        TauCeti.pauli_mul_sub_mul_pauli, smul_smul,
        show -(Complex.I / 2) * (2 * Complex.I) = 1 by linear_combination -Complex.I_sq,
        one_smul, so3Xi_eq_soThreeEquiv, TauCeti.coe_soThreeEquiv,
        TauCeti.crossProductMatrix_mulVec]
    rw [hcomm] at hconj
    let L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] (Fin 3 → ℝ) := TauCeti.pauliCoord.toContinuousLinearMap
    have h3 : HasDerivAt (fun t => L ((U t * TauCeti.pauli x) * star (U t)))
        (L (TauCeti.pauli ((so3Xi α : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x))) 0 :=
      L.hasFDerivAt.comp_hasDerivAt 0 hconj
    have hfun : (fun t => L ((U t * TauCeti.pauli x) * star (U t))) =
        fun t => (TauCeti.SU2.toSO3 (su2Exp α t) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x := by
      funext t; rw [TauCeti.SU2.coe_toSO3, TauCeti.pauliRotation_mulVec]; rfl
    rw [hfun] at h3; simpa [L] using h3
  change HasDerivAt (fun t : ℝ => fun i j : Fin 3 =>
    (TauCeti.SU2.toSO3 (su2Exp α t) : Matrix (Fin 3) (Fin 3) ℝ) i j)
    (fun i j : Fin 3 => (so3Xi α : Matrix (Fin 3) (Fin 3) ℝ) i j) 0
  rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
  convert (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
    |>.comp_hasDerivAt 0 (hvec (Pi.single j 1)) using 1
  · funext t; simp
  · simp

/-- The double cover $\varpi : \mathrm{SU}(2) \to \mathrm{SO}(3)$ maps $\exp(t\Xi_\alpha)$ to
$\exp(t\xi_\alpha)$. -/
theorem toSO3_su2Exp (α : Fin 3) (t : ℝ) :
    TauCeti.SU2.toSO3 (su2Exp α t) = so3Exp α t := by
  let φ : ContinuousMonoidHom (Multiplicative ℝ) (Matrix (Fin 3) (Fin 3) ℝ)ˣ :=
    { toFun := fun s => Unitary.toUnits
        ⟨(TauCeti.SU2.toSO3 (su2Exp α (Multiplicative.toAdd s)) : Matrix (Fin 3) (Fin 3) ℝ),
          (TauCeti.SU2.toSO3 (su2Exp α (Multiplicative.toAdd s))).2.1⟩
      map_one' := by apply Units.ext; simp [su2Exp_zero]
      map_mul' := fun s₁ s₂ => by apply Units.ext; simp [su2Exp_add]
      continuous_toFun := Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
        (continuous_subtype_val.comp
          (TauCeti.SU2.continuous_toSO3.comp ((continuous_su2Exp α).comp continuous_toAdd))) }
  have hφ := TauCeti.continuousMonoidHom_eq_expUnitHom_of_hasDerivAt φ _
    (hasDerivAt_toSO3_su2Exp_zero α)
  apply Subtype.ext
  simpa [φ, so3Exp] using congrArg
    (fun ψ : ContinuousMonoidHom (Multiplicative ℝ) (Matrix (Fin 3) (Fin 3) ℝ)ˣ =>
      (ψ (Multiplicative.ofAdd t) : Matrix (Fin 3) (Fin 3) ℝ)) hφ

/-! ### Section 1.2 (Examples 1 & 2): Circle and Torus Representations -/

private def unitOneMat (z : Circle) : GL (Fin 1) ℂ where
  val := !![(z : ℂ)]; inv := !![((z⁻¹ : Circle) : ℂ)]
  val_inv := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

/-- Complex $1$-dimensional representation $\psi_w : \mathbb{R}/2\pi\mathbb{Z} \to
\mathrm{GL}_1(\mathbb{C})$ of integer weight $w \in \mathbb{Z}$. -/
def circleComplexRep (w : ℤ) : Multiplicative (AddCircle (2 * Real.pi)) →* GL (Fin 1) ℂ where
  toFun x := unitOneMat (AddCircle.toCircle (Multiplicative.toAdd x) ^ w)
  map_one' := by apply Units.ext; ext i j; fin_cases i; fin_cases j; simp [unitOneMat]
  map_mul' x y := by
    apply Units.ext; ext i j; fin_cases i; fin_cases j
    simp [AddCircle.toCircle_add, mul_zpow, unitOneMat, Matrix.mul_apply]

theorem coe_circleComplexRep_mk (w : ℤ) (t : ℝ) :
    (circleComplexRep w (Multiplicative.ofAdd (t : AddCircle (2 * Real.pi))) :
        Matrix (Fin 1) (Fin 1) ℂ) =
      !![Complex.exp (Complex.I * (w : ℂ) * (t : ℂ))] := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  simp only [circleComplexRep, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    AddCircle.toCircle_apply_mk, div_self hpi, one_mul, unitOneMat, Circle.coe_zpow,
    Circle.coe_exp, ← Complex.exp_int_mul]
  ext i j; fin_cases i; fin_cases j
  simp only [of_apply, cons_val', cons_val_fin_one]; congr 1; ring

theorem circleComplexRep_one_injective : Function.Injective (circleComplexRep 1) := by
  intro x y hxy
  have hmat : (circleComplexRep 1 x : Matrix (Fin 1) (Fin 1) ℂ) =
      (circleComplexRep 1 y : Matrix (Fin 1) (Fin 1) ℂ) := congrArg Units.val hxy
  have hc : AddCircle.toCircle (Multiplicative.toAdd x) =
      AddCircle.toCircle (Multiplicative.toAdd y) :=
    Circle.ext (by
      simpa [circleComplexRep, unitOneMat, zpow_one] using congrFun (congrFun hmat 0) 0)
  exact Multiplicative.toAdd.injective
    (AddCircle.injective_toCircle (by positivity : (2 * Real.pi : ℝ) ≠ 0) hc)

/-- Complex $1$-dimensional representation $\psi_{\vec{w}} : (\mathbb{R}/2\pi\mathbb{Z})^d \to
\mathrm{GL}_1(\mathbb{C})$ of integer weight vector $\vec{w} \in \mathbb{Z}^d$. -/
def torusComplexRep {d : ℕ} (w : Fin d → ℤ) :
    Multiplicative (Fin d → AddCircle (2 * Real.pi)) →* GL (Fin 1) ℂ where
  toFun x := unitOneMat (∏ i : Fin d, AddCircle.toCircle (Multiplicative.toAdd x i) ^ w i)
  map_one' := by apply Units.ext; ext i j; fin_cases i; fin_cases j; simp [unitOneMat]
  map_mul' x y := by
    apply Units.ext; ext i j; fin_cases i; fin_cases j
    simp [AddCircle.toCircle_add, mul_zpow, Finset.prod_mul_distrib, unitOneMat, Matrix.mul_apply]

private lemma coe_circle_prod {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert ha, ih]

theorem coe_torusComplexRep_mk {d : ℕ} (w : Fin d → ℤ) (t : Fin d → ℝ) :
    (torusComplexRep w (Multiplicative.ofAdd fun i => (t i : AddCircle (2 * Real.pi))) :
        Matrix (Fin 1) (Fin 1) ℂ) =
      !![Complex.exp (Complex.I * ∑ i : Fin d, (w i : ℂ) * (t i : ℂ))] := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  simp only [torusComplexRep, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    AddCircle.toCircle_apply_mk, div_self hpi, one_mul, unitOneMat, coe_circle_prod,
    Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul, ← Complex.exp_sum]
  ext i j; fin_cases i; fin_cases j
  simp only [of_apply, cons_val', cons_val_fin_one, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

private def circleRotMat (z : Circle) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re]

private lemma circleRotMat_one : circleRotMat 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [circleRotMat]

private lemma circleRotMat_mul (z₁ z₂ : Circle) :
    circleRotMat (z₁ * z₂) = circleRotMat z₁ * circleRotMat z₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [circleRotMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private def unitRotMat (z : Circle) : GL (Fin 2) ℝ where
  val := circleRotMat z; inv := circleRotMat z⁻¹
  val_inv := by rw [← circleRotMat_mul, mul_inv_cancel, circleRotMat_one]
  inv_val := by rw [← circleRotMat_mul, inv_mul_cancel, circleRotMat_one]

/-- Real $2$-dimensional representation $\varphi_{\vec{w}} : (\mathbb{R}/2\pi\mathbb{Z})^d \to
\mathrm{GL}_2(\mathbb{R})$ of integer weight vector $\vec{w} \in \mathbb{Z}^d$. -/
def torusRealRep {d : ℕ} (w : Fin d → ℤ) :
    Multiplicative (Fin d → AddCircle (2 * Real.pi)) →* GL (Fin 2) ℝ where
  toFun x := unitRotMat (∏ i : Fin d, AddCircle.toCircle (Multiplicative.toAdd x i) ^ w i)
  map_one' := Units.ext (by
    change circleRotMat (∏ i : Fin d, AddCircle.toCircle (0 : AddCircle (2 * Real.pi)) ^ w i) = 1
    simp only [AddCircle.toCircle_zero, _root_.one_zpow, Finset.prod_const_one]
    exact circleRotMat_one)
  map_mul' x y := Units.ext (by
    simp only [toAdd_mul, Pi.add_apply, AddCircle.toCircle_add, mul_zpow, Finset.prod_mul_distrib]
    exact circleRotMat_mul _ _)

/-- The trivial $1$-dimensional real representation $\varphi_{\vec{0}}$ of the torus. -/
def torusTrivialRep {d : ℕ} :
    Multiplicative (Fin d → AddCircle (2 * Real.pi)) →* GL (Fin 1) ℝ := 1

theorem coe_torusRealRep_mk {d : ℕ} (w : Fin d → ℤ) (t : Fin d → ℝ) :
    (torusRealRep w (Multiplicative.ofAdd fun i => (t i : AddCircle (2 * Real.pi))) :
        Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.cos (∑ i : Fin d, (w i : ℝ) * t i), -Real.sin (∑ i : Fin d, (w i : ℝ) * t i);
        Real.sin (∑ i : Fin d, (w i : ℝ) * t i), Real.cos (∑ i : Fin d, (w i : ℝ) * t i)] := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hz : (∏ i : Fin d, AddCircle.toCircle (t i : AddCircle (2 * Real.pi)) ^ w i) =
      Circle.exp (∑ i : Fin d, (w i : ℝ) * t i) := by
    apply Circle.ext
    simp only [AddCircle.toCircle_apply_mk, div_self hpi, one_mul, coe_circle_prod,
      Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul, ← Complex.exp_sum,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
    congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  change circleRotMat (∏ i : Fin d, AddCircle.toCircle (t i : AddCircle (2 * Real.pi)) ^ w i) = _
  rw [hz, circleRotMat, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

theorem torusRealRep_mem_specialOrthogonalGroup {d : ℕ} (w : Fin d → ℤ)
    (x : Multiplicative (Fin d → AddCircle (2 * Real.pi))) :
    (torusRealRep w x : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  set z : Circle := ∏ i : Fin d, AddCircle.toCircle (Multiplicative.toAdd x i) ^ w i
  change circleRotMat z ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ
  have hnorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
  refine ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mpr ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [circleRotMat, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  · rw [SetLike.mem_coe, MonoidHom.mem_mker]
    change Matrix.det (circleRotMat z) = 1; rw [Matrix.det_fin_two]; simp [circleRotMat]; linarith

theorem torusRealRep_neg_conj {d : ℕ} (w : Fin d → ℤ)
    (x : Multiplicative (Fin d → AddCircle (2 * Real.pi))) :
    (torusRealRep (-w) x : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, 0; 0, -1] * (torusRealRep w x : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, -1] := by
  have hprod : (∏ i : Fin d, AddCircle.toCircle (Multiplicative.toAdd x i) ^ (-w i)) =
      (∏ i : Fin d, AddCircle.toCircle (Multiplicative.toAdd x i) ^ w i)⁻¹ := by
    simp only [_root_.zpow_neg, Finset.prod_inv_distrib]
  change circleRotMat (∏ i : Fin d, AddCircle.toCircle (Multiplicative.toAdd x i) ^ (-w i)) = _
  rw [hprod]; set z : Circle := ∏ i : Fin d, AddCircle.toCircle (Multiplicative.toAdd x i) ^ w i
  change circleRotMat z⁻¹ = !![1, 0; 0, -1] * circleRotMat z * !![1, 0; 0, -1]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [circleRotMat, Circle.coe_inv, Matrix.mul_apply, Fin.sum_univ_two]

theorem torusRealRep_single_one_injective : Function.Injective (torusRealRep ![1]) := by
  intro x y hxy
  have hmat : circleRotMat (AddCircle.toCircle (Multiplicative.toAdd x 0)) =
      circleRotMat (AddCircle.toCircle (Multiplicative.toAdd y 0)) := by
    simpa [torusRealRep, unitRotMat] using congrArg Units.val hxy
  have hc : AddCircle.toCircle (Multiplicative.toAdd x 0) =
      AddCircle.toCircle (Multiplicative.toAdd y 0) :=
    Circle.ext (Complex.ext
      (by simpa [circleRotMat] using congrFun (congrFun hmat 0) 0)
      (by simpa [circleRotMat] using congrFun (congrFun hmat 1) 0))
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  apply Multiplicative.toAdd.injective
  ext i; fin_cases i; exact AddCircle.injective_toCircle hpi hc

theorem torusRealRep_single_one_surjective_so2 :
    ∀ A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      ∃ x, (torusRealRep ![1] x : Matrix (Fin 2) (Fin 2) ℝ) = A := by
  intro A hA
  have horth := (Matrix.mem_orthogonalGroup_iff' _ _).mp hA.1
  have h00 : A 0 0 ^ 2 + A 1 0 ^ 2 = 1 := by
    have h := congrFun (congrFun horth 0) 0
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, one_apply_eq] at h; linarith
  have h01 : A 0 0 * A 0 1 + A 1 0 * A 1 1 = 0 := by
    have h := congrFun (congrFun horth 0) 1
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two,
      one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h; exact h
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa [Matrix.det_fin_two] using hA.2
  have h11 : A 1 1 = A 0 0 := by
    calc A 1 1 = A 1 1 * (A 0 0 ^ 2 + A 1 0 ^ 2) := by rw [h00, mul_one]
      _ = A 0 0 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) + A 1 0 * (A 0 0 * A 0 1 + A 1 0 * A 1 1)
        := by ring
      _ = A 0 0 := by rw [hdet, h01]; ring
  have h01' : A 0 1 = -A 1 0 := by
    calc A 0 1 = A 0 1 * (A 0 0 ^ 2 + A 1 0 ^ 2) := by rw [h00, mul_one]
      _ = -A 1 0 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) + A 0 0 * (A 0 0 * A 0 1 + A 1 0 * A 1 1)
        := by ring
      _ = -A 1 0 := by rw [hdet, h01]; ring
  have hz_norm : ‖(A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]; nlinarith
  let z : Circle := ⟨(A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I, by
    change dist ((A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I) 0 = 1
    rw [dist_zero_right]
    exact (sq_eq_one_iff.mp hz_norm).resolve_right
      (by linarith [norm_nonneg ((A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I)])⟩
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let θ : AddCircle (2 * Real.pi) := ((z : ℂ).arg : AddCircle (2 * Real.pi))
  refine ⟨Multiplicative.ofAdd fun _ => θ, ?_⟩
  have hcirc : AddCircle.toCircle θ = z := by
    simp only [θ, AddCircle.toCircle_apply_mk, div_self hpi, one_mul, Circle.exp_arg]
  have hval : (torusRealRep ![1] (Multiplicative.ofAdd fun _ => θ) : Matrix (Fin 2) (Fin 2) ℝ) =
      circleRotMat (AddCircle.toCircle θ) := by
    simp [torusRealRep, unitRotMat]
  rw [hval, hcirc]; ext i j; fin_cases i <;> fin_cases j <;> simp [circleRotMat, z, h11, h01']

/-! ### Section 1.2 (Examples 3 & 4) and Section 1.4: Homogeneous Polynomials, Real Basis,
and $d\rho_\ell(\xi_\alpha)$ -/

/-- Monomial basis $\mathsf{w}_j^\ell = \binom{2\ell}{\ell - j} \mathsf{x}^{\ell + j}
\mathsf{y}^{\ell - j}$ of the degree-$2\ell$ homogeneous polynomial space $W_{2\ell}$,
extended by zero for $|j| > \ell$. -/
def wBasis (ℓ : ℕ) (j : ℤ) : MvPolynomial (Fin 2) ℂ :=
  if -(ℓ : ℤ) ≤ j ∧ j ≤ (ℓ : ℤ) then
    (Nat.choose (2 * ℓ) (ℓ - j).toNat : ℂ) • (X 0 ^ (ℓ + j).toNat * X 1 ^ (ℓ - j).toNat)
  else 0

theorem wBasis_neg_succ (ℓ : ℕ) : wBasis ℓ (-(ℓ : ℤ) - 1) = 0 := by
  simp only [wBasis, ite_eq_right_iff]; omega
theorem wBasis_succ (ℓ : ℕ) : wBasis ℓ ((ℓ : ℤ) + 1) = 0 := by
  simp only [wBasis, ite_eq_right_iff]; omega
theorem wBasis_mem_homogeneousSubmodule (ℓ : ℕ) (j : ℤ) :
    wBasis ℓ j ∈ homogeneousSubmodule (Fin 2) ℂ (2 * ℓ) := by
  simp only [wBasis]; split_ifs with hj
  · rw [mem_homogeneousSubmodule, smul_eq_C_mul]; refine IsHomogeneous.C_mul ?_ _
    rw [← show 1 * (ℓ + j).toNat + 1 * (ℓ - j).toNat = 2 * ℓ by omega]
    exact ((isHomogeneous_X ℂ (0 : Fin 2)).pow _).mul ((isHomogeneous_X ℂ (1 : Fin 2)).pow _)
  · exact Submodule.zero_mem _

/-- Left polynomial pullback action of $M \in M_2(\mathbb{C})$ on $\mathbb{C}[\mathsf{x},
\mathsf{y}]$, given by $M \cdot \mathsf{x} = M_{00}\mathsf{x} + M_{10}\mathsf{y}$ and
$M \cdot \mathsf{y} = M_{01}\mathsf{x} + M_{11}\mathsf{y}$. -/
def matPolyAction (M : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  aeval ![M 0 0 • X 0 + M 1 0 • X 1, M 0 1 • X 0 + M 1 1 • X 1]

theorem matPolyAction_one : matPolyAction 1 = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
  apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [matPolyAction]
theorem matPolyAction_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    matPolyAction (M * N) = (matPolyAction M).comp (matPolyAction N) := by
  apply MvPolynomial.algHom_ext; intro i
  fin_cases i <;> (simp [matPolyAction, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_C_mul]; ring)

/-- Infinitesimal derivation $D_A$ of $A \in M_2(\mathbb{C})$ on $\mathbb{C}[\mathsf{x},
\mathsf{y}]$. -/
def sl2Deriv (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
  mkDerivation ℂ ![A 0 0 • X 0 + A 1 0 • X 1, A 0 1 • X 0 + A 1 1 • X 1]

private lemma sl2Deriv_add (A B : Matrix (Fin 2) (Fin 2) ℂ) (p : MvPolynomial (Fin 2) ℂ) :
    sl2Deriv (A + B) p = sl2Deriv A p + sl2Deriv B p := by
  have h : sl2Deriv (A + B) = sl2Deriv A + sl2Deriv B := by
    ext i; fin_cases i <;> simp [sl2Deriv, add_smul] <;> ring
  exact DFunLike.congr_fun h p
private lemma sl2Deriv_sub (A B : Matrix (Fin 2) (Fin 2) ℂ) (p : MvPolynomial (Fin 2) ℂ) :
    sl2Deriv (A - B) p = sl2Deriv A p - sl2Deriv B p := by
  have h : sl2Deriv (A - B) = sl2Deriv A - sl2Deriv B := by
    ext i; fin_cases i <;> simp [sl2Deriv, sub_smul] <;> ring
  exact DFunLike.congr_fun h p
private lemma sl2Deriv_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) (p : MvPolynomial (Fin 2) ℂ) :
    sl2Deriv (c • A) p = c • sl2Deriv A p := by
  have h : sl2Deriv (c • A) = c • sl2Deriv A := by
    ext i; fin_cases i <;> simp [sl2Deriv, mul_smul]
  exact DFunLike.congr_fun h p

private lemma sl2Deriv_sl2E_X_zero : sl2Deriv sl2E (X 0) = 0 := by simp [sl2Deriv, sl2E]
private lemma sl2Deriv_sl2E_X_one : sl2Deriv sl2E (X 1) = X 0 := by simp [sl2Deriv, sl2E]
private lemma sl2Deriv_sl2F_X_zero : sl2Deriv sl2F (X 0) = X 1 := by simp [sl2Deriv, sl2F]
private lemma sl2Deriv_sl2F_X_one : sl2Deriv sl2F (X 1) = 0 := by simp [sl2Deriv, sl2F]
private lemma sl2Deriv_sl2H_X_zero : sl2Deriv sl2H (X 0) = X 0 := by simp [sl2Deriv, sl2H]
private lemma sl2Deriv_sl2H_X_one : sl2Deriv sl2H (X 1) = -X 1 := by simp [sl2Deriv, sl2H]

private lemma choose_mul_sub (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Nat.choose n k * k = (n - k + 1) * Nat.choose n (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [Nat.add_comm 1 m] at hkn ⊢
  have h := Nat.choose_succ_right_eq n m
  rw [Nat.add_sub_cancel_right, show n - (m + 1) + 1 = n - m by omega,
    Nat.mul_comm (n - m)]
  exact h

theorem sl2Deriv_sl2E_wBasis (ℓ : ℕ) {j : ℤ} (hj1 : -(ℓ : ℤ) ≤ j) (hj2 : j ≤ (ℓ : ℤ)) :
    sl2Deriv sl2E (wBasis ℓ j) = ((ℓ + j + 1 : ℤ) : ℂ) • wBasis ℓ (j + 1) := by
  have hj : -(ℓ : ℤ) ≤ j ∧ j ≤ (ℓ : ℤ) := ⟨hj1, hj2⟩
  simp only [wBasis, hj, and_self, ↓reduceIte, Derivation.map_smul, Derivation.leibniz,
    Derivation.leibniz_pow, sl2Deriv_sl2E_X_zero, sl2Deriv_sl2E_X_one,
    nsmul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  by_cases htop : j = (ℓ : ℤ)
  · subst htop; simp
  · have hj' : -(ℓ : ℤ) ≤ j + 1 ∧ j + 1 ≤ (ℓ : ℤ) := ⟨by omega, by omega⟩
    simp only [hj', and_self, ↓reduceIte, smul_eq_C_mul]; set k : ℕ := ((ℓ : ℤ) - j).toNat
    have hcoeff : (C ((2 * ℓ - k + 1 : ℕ) : ℂ) : MvPolynomial (Fin 2) ℂ) =
        C ((ℓ + j + 1 : ℤ) : ℂ) := by
      congr 1; exact_mod_cast (show ((2 * ℓ - k + 1 : ℕ) : ℤ) = (ℓ : ℤ) + j + 1 by omega)
    have hchc : (C (Nat.choose (2 * ℓ) k : ℂ) : MvPolynomial (Fin 2) ℂ) *
        (k : MvPolynomial (Fin 2) ℂ) =
        C ((2 * ℓ - k + 1 : ℕ) : ℂ) * C (Nat.choose (2 * ℓ) (k - 1) : ℂ) := by
      simp only [map_natCast]; exact_mod_cast choose_mul_sub (2 * ℓ) k (by omega) (by omega)
    rw [show ((ℓ : ℤ) + (j + 1)).toNat = ((ℓ : ℤ) + j).toNat + 1 by omega,
      show ((ℓ : ℤ) - (j + 1)).toNat = k - 1 by omega, pow_succ]
    calc (C (Nat.choose (2 * ℓ) k : ℂ) : MvPolynomial (Fin 2) ℂ) *
          (X 0 ^ ((ℓ : ℤ) + j).toNat * ((k : MvPolynomial (Fin 2) ℂ) * (X 1 ^ (k - 1) * X 0)))
        = ((C (Nat.choose (2 * ℓ) k : ℂ) : MvPolynomial (Fin 2) ℂ) *
            (k : MvPolynomial (Fin 2) ℂ)) *
            (X 0 ^ ((ℓ : ℤ) + j).toNat * X 0 * X 1 ^ (k - 1)) := by ring
      _ = C ((ℓ + j + 1 : ℤ) : ℂ) * (C (Nat.choose (2 * ℓ) (k - 1) : ℂ) *
            (X 0 ^ ((ℓ : ℤ) + j).toNat * X 0 * X 1 ^ (k - 1))) := by
          rw [hchc, hcoeff]; ring

theorem sl2Deriv_sl2F_wBasis (ℓ : ℕ) {j : ℤ} (hj1 : -(ℓ : ℤ) ≤ j) (hj2 : j ≤ (ℓ : ℤ)) :
    sl2Deriv sl2F (wBasis ℓ j) = ((ℓ - j + 1 : ℤ) : ℂ) • wBasis ℓ (j - 1) := by
  have hj : -(ℓ : ℤ) ≤ j ∧ j ≤ (ℓ : ℤ) := ⟨hj1, hj2⟩
  simp only [wBasis, hj, and_self, ↓reduceIte, Derivation.map_smul, Derivation.leibniz,
    Derivation.leibniz_pow, sl2Deriv_sl2F_X_zero, sl2Deriv_sl2F_X_one,
    nsmul_eq_mul, smul_eq_mul, mul_zero, zero_add]
  by_cases hbot : j = -(ℓ : ℤ)
  · subst hbot; simp
  · have hj' : -(ℓ : ℤ) ≤ j - 1 ∧ j - 1 ≤ (ℓ : ℤ) := ⟨by omega, by omega⟩
    simp only [hj', and_self, ↓reduceIte, smul_eq_C_mul]; set a : ℕ := ((ℓ : ℤ) + j).toNat
    have hch_sym1 : Nat.choose (2 * ℓ) ((ℓ : ℤ) - j).toNat = Nat.choose (2 * ℓ) a := by
      rw [← Nat.choose_symm (by omega : a ≤ 2 * ℓ)]; congr 1; omega
    have hch_sym2 : Nat.choose (2 * ℓ) ((ℓ : ℤ) - (j - 1)).toNat = Nat.choose (2 * ℓ) (a - 1) := by
      rw [← Nat.choose_symm (by omega : ((ℓ : ℤ) - (j - 1)).toNat ≤ 2 * ℓ)]; congr 1; omega
    have hcoeff : (C ((2 * ℓ - a + 1 : ℕ) : ℂ) : MvPolynomial (Fin 2) ℂ) =
        C ((ℓ - j + 1 : ℤ) : ℂ) := by
      congr 1; exact_mod_cast (show ((2 * ℓ - a + 1 : ℕ) : ℤ) = (ℓ : ℤ) - j + 1 by omega)
    have hchc : (C (Nat.choose (2 * ℓ) a : ℂ) : MvPolynomial (Fin 2) ℂ) *
        (a : MvPolynomial (Fin 2) ℂ) =
        C ((2 * ℓ - a + 1 : ℕ) : ℂ) * C (Nat.choose (2 * ℓ) (a - 1) : ℂ) := by
      simp only [map_natCast]; exact_mod_cast choose_mul_sub (2 * ℓ) a (by omega) (by omega)
    rw [hch_sym1, hch_sym2, show ((ℓ : ℤ) + (j - 1)).toNat = a - 1 by omega,
      show ((ℓ : ℤ) - (j - 1)).toNat = ((ℓ : ℤ) - j).toNat + 1 by omega, pow_succ]
    calc (C (Nat.choose (2 * ℓ) a : ℂ) : MvPolynomial (Fin 2) ℂ) *
          (X 1 ^ ((ℓ : ℤ) - j).toNat * ((a : MvPolynomial (Fin 2) ℂ) * (X 0 ^ (a - 1) * X 1)))
        = ((C (Nat.choose (2 * ℓ) a : ℂ) : MvPolynomial (Fin 2) ℂ) *
            (a : MvPolynomial (Fin 2) ℂ)) *
            (X 0 ^ (a - 1) * (X 1 ^ ((ℓ : ℤ) - j).toNat * X 1)) := by ring
      _ = C ((ℓ - j + 1 : ℤ) : ℂ) * (C (Nat.choose (2 * ℓ) (a - 1) : ℂ) *
            (X 0 ^ (a - 1) * (X 1 ^ ((ℓ : ℤ) - j).toNat * X 1))) := by
          rw [hchc, hcoeff]; ring

private lemma cast_mul_X_pow_sub_one (n : ℕ) (x : MvPolynomial (Fin 2) ℂ) :
    (n : MvPolynomial (Fin 2) ℂ) * (x ^ (n - 1) * x) = (n : MvPolynomial (Fin 2) ℂ) * x ^ n := by
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, ← pow_succ]

theorem sl2Deriv_sl2H_wBasis (ℓ : ℕ) {j : ℤ} (hj1 : -(ℓ : ℤ) ≤ j) (hj2 : j ≤ (ℓ : ℤ)) :
    sl2Deriv sl2H (wBasis ℓ j) = ((2 * j : ℤ) : ℂ) • wBasis ℓ j := by
  have hj : -(ℓ : ℤ) ≤ j ∧ j ≤ (ℓ : ℤ) := ⟨hj1, hj2⟩
  simp only [wBasis, hj, and_self, ↓reduceIte, Derivation.map_smul, Derivation.leibniz,
    Derivation.leibniz_pow, sl2Deriv_sl2H_X_zero, sl2Deriv_sl2H_X_one, smul_eq_mul, nsmul_eq_mul]
  have ha : (((ℓ : ℤ) + j).toNat : MvPolynomial (Fin 2) ℂ) =
      (ℓ : MvPolynomial (Fin 2) ℂ) + (j : MvPolynomial (Fin 2) ℂ) := by
    exact_mod_cast (show (((ℓ : ℤ) + j).toNat : ℤ) = (ℓ : ℤ) + j by omega)
  have hb : (((ℓ : ℤ) - j).toNat : MvPolynomial (Fin 2) ℂ) =
      (ℓ : MvPolynomial (Fin 2) ℂ) - (j : MvPolynomial (Fin 2) ℂ) := by
    exact_mod_cast (show (((ℓ : ℤ) - j).toNat : ℤ) = (ℓ : ℤ) - j by omega)
  set a : ℕ := ((ℓ : ℤ) + j).toNat
  set b : ℕ := ((ℓ : ℤ) - j).toNat
  have h1 : X 0 ^ a * ((b : MvPolynomial (Fin 2) ℂ) * (X 1 ^ (b - 1) * -X 1)) =
      -(b : MvPolynomial (Fin 2) ℂ) * X 0 ^ a * X 1 ^ b := by
    calc X 0 ^ a * ((b : MvPolynomial (Fin 2) ℂ) * (X 1 ^ (b - 1) * -X 1))
        = -((b : MvPolynomial (Fin 2) ℂ) * (X 1 ^ (b - 1) * X 1)) * X 0 ^ a := by ring
      _ = -(b : MvPolynomial (Fin 2) ℂ) * X 0 ^ a * X 1 ^ b := by
          rw [cast_mul_X_pow_sub_one]; ring
  have h2 : X 1 ^ b * ((a : MvPolynomial (Fin 2) ℂ) * (X 0 ^ (a - 1) * X 0)) =
      (a : MvPolynomial (Fin 2) ℂ) * X 0 ^ a * X 1 ^ b := by
    calc X 1 ^ b * ((a : MvPolynomial (Fin 2) ℂ) * (X 0 ^ (a - 1) * X 0))
        = ((a : MvPolynomial (Fin 2) ℂ) * (X 0 ^ (a - 1) * X 0)) * X 1 ^ b := by ring
      _ = (a : MvPolynomial (Fin 2) ℂ) * X 0 ^ a * X 1 ^ b := by
          rw [cast_mul_X_pow_sub_one]
  rw [h1, h2, ha, hb]
  simp only [smul_eq_C_mul, Int.cast_mul, Int.cast_ofNat, map_mul, map_ofNat, map_intCast]; ring

theorem sl2Deriv_su2Xi_zero_wBasis (ℓ : ℕ) {j : ℤ} (hj1 : -(ℓ : ℤ) ≤ j) (hj2 : j ≤ (ℓ : ℤ)) :
    sl2Deriv (TauCeti.SU2.toMatrix (su2Xi 0)) (wBasis ℓ j) =
      -(Complex.I / 2) • (((ℓ + j + 1 : ℤ) : ℂ) • wBasis ℓ (j + 1) +
        ((ℓ - j + 1 : ℤ) : ℂ) • wBasis ℓ (j - 1)) := by
  rw [toMatrix_su2Xi_zero, sl2Deriv_smul, sl2Deriv_add,
    sl2Deriv_sl2E_wBasis ℓ hj1 hj2, sl2Deriv_sl2F_wBasis ℓ hj1 hj2]

theorem sl2Deriv_su2Xi_one_wBasis (ℓ : ℕ) {j : ℤ} (hj1 : -(ℓ : ℤ) ≤ j) (hj2 : j ≤ (ℓ : ℤ)) :
    sl2Deriv (TauCeti.SU2.toMatrix (su2Xi 1)) (wBasis ℓ j) =
      -(1 / 2 : ℂ) • (((ℓ + j + 1 : ℤ) : ℂ) • wBasis ℓ (j + 1) -
        ((ℓ - j + 1 : ℤ) : ℂ) • wBasis ℓ (j - 1)) := by
  rw [toMatrix_su2Xi_one, sl2Deriv_smul, sl2Deriv_sub,
    sl2Deriv_sl2E_wBasis ℓ hj1 hj2, sl2Deriv_sl2F_wBasis ℓ hj1 hj2]
theorem sl2Deriv_su2Xi_two_wBasis (ℓ : ℕ) {j : ℤ} (hj1 : -(ℓ : ℤ) ≤ j) (hj2 : j ≤ (ℓ : ℤ)) :
    sl2Deriv (TauCeti.SU2.toMatrix (su2Xi 2)) (wBasis ℓ j) =
      (-Complex.I * (j : ℂ)) • wBasis ℓ j := by
  rw [toMatrix_su2Xi_two, sl2Deriv_smul, sl2Deriv_sl2H_wBasis ℓ hj1 hj2, smul_smul]
  congr 1; push_cast; ring

/-- Real-structure basis elements $\mathsf{u}_j^\ell = \frac{i}{2}(\mathsf{w}_j^\ell -
(-1)^j \mathsf{w}_{-j}^\ell)$. -/
def uBasis (ℓ : ℕ) (j : ℤ) : MvPolynomial (Fin 2) ℂ :=
  (Complex.I / 2) • (wBasis ℓ j - ((-1 : ℂ) ^ j) • wBasis ℓ (-j))
/-- Real-structure basis elements $\mathsf{v}_j^\ell = \frac{1}{2}(\mathsf{w}_j^\ell +
(-1)^j \mathsf{w}_{-j}^\ell)$. -/
def vBasis (ℓ : ℕ) (j : ℤ) : MvPolynomial (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (wBasis ℓ j + ((-1 : ℂ) ^ j) • wBasis ℓ (-j))

theorem uBasis_zero (ℓ : ℕ) : uBasis ℓ 0 = 0 := by simp [uBasis]
theorem vBasis_zero (ℓ : ℕ) : vBasis ℓ 0 = wBasis ℓ 0 := by
  simp only [vBasis, zpow_zero, one_smul, neg_zero, ← two_smul ℂ, smul_smul]; norm_num
theorem uBasis_succ (ℓ : ℕ) : uBasis ℓ ((ℓ : ℤ) + 1) = 0 := by
  rw [uBasis, wBasis_succ, show -((ℓ : ℤ) + 1) = -(ℓ : ℤ) - 1 by omega, wBasis_neg_succ]; simp
theorem vBasis_succ (ℓ : ℕ) : vBasis ℓ ((ℓ : ℤ) + 1) = 0 := by
  rw [vBasis, wBasis_succ, show -((ℓ : ℤ) + 1) = -(ℓ : ℤ) - 1 by omega, wBasis_neg_succ]; simp

private lemma zpow_neg_one_pm (j : ℤ) :
    ((-1 : ℂ) ^ (j + 1)) = -((-1 : ℂ) ^ j) ∧ ((-1 : ℂ) ^ (j - 1)) = -((-1 : ℂ) ^ j) := by
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  simp only [zpow_one]; constructor <;> ring

private lemma zpow_neg_one_neg (j : ℤ) : ((-1 : ℂ) ^ (-j)) = (-1 : ℂ) ^ j := by
  have hne : (-1 : ℂ) ≠ 0 := by norm_num
  apply mul_right_cancel₀ (zpow_ne_zero j hne)
  rw [← zpow_add₀ hne, neg_add_cancel, zpow_zero, ← zpow_add₀ hne, ← two_mul,
    _root_.zpow_mul, zpow_two, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, _root_.one_zpow]

theorem sl2Deriv_su2Xi_zero_vBasis_zero (ℓ : ℕ) :
    sl2Deriv (TauCeti.SU2.toMatrix (su2Xi 0)) (vBasis ℓ 0) =
      -((ℓ + 1 : ℤ) : ℂ) • uBasis ℓ 1 := by
  rw [vBasis_zero, sl2Deriv_su2Xi_zero_wBasis ℓ (by omega) (by omega)]
  simp only [uBasis, zpow_one, neg_one_smul, sub_neg_eq_add, zero_add, sub_zero, zero_sub,
    smul_add, smul_smul, Int.cast_add, Int.cast_natCast, Int.cast_one]
  module

private lemma neg_j_shifts (ℓ : ℕ) (j : ℤ) :
    (-j + 1 = -(j - 1)) ∧ (-j - 1 = -(j + 1)) ∧
    ((ℓ : ℤ) + -j + 1 = ℓ - j + 1) ∧ ((ℓ : ℤ) - -j + 1 = ℓ + j + 1) := by omega

private lemma I_div_two_mul_neg_I_div_two_mul (c : ℂ) :
    (Complex.I / 2) * (-(Complex.I / 2) * c) = c / 4 := by
  rw [show (Complex.I / 2) * (-(Complex.I / 2) * c) = -(Complex.I * Complex.I) * c / 4 by ring,
    Complex.I_mul_I]; ring

private lemma I_div_two_mul_neg_I_mul (c : ℂ) : (Complex.I / 2) * (-Complex.I * c) = c / 2 := by
  rw [show (Complex.I / 2) * (-Complex.I * c) = -(Complex.I * Complex.I) * c / 2 by ring,
    Complex.I_mul_I]; ring

theorem sl2Deriv_su2Xi_zero_uBasis (ℓ : ℕ) {j : ℤ} (hj1 : 1 ≤ j) (hj2 : j ≤ (ℓ : ℤ)) :
    sl2Deriv (TauCeti.SU2.toMatrix (su2Xi 0)) (uBasis ℓ j) =
      (1 / 2 : ℂ) • (((ℓ + j + 1 : ℤ) : ℂ) • vBasis ℓ (j + 1) +
        ((ℓ - j + 1 : ℤ) : ℂ) • vBasis ℓ (j - 1)) := by
  obtain ⟨hp, hm⟩ := zpow_neg_one_pm j; obtain ⟨h1, h2, h3, h4⟩ := neg_j_shifts ℓ j
  simp only [uBasis, vBasis, Derivation.map_smul, Derivation.map_sub,
    sl2Deriv_su2Xi_zero_wBasis ℓ (j := j) (by omega) hj2,
    sl2Deriv_su2Xi_zero_wBasis ℓ (j := -j) (by omega) (by omega), hp, hm, h1, h2, h3, h4]
  generalize ((-1 : ℂ) ^ j) = ε
  have hcomm (x : ℂ) : (Complex.I / 2) * (ε * x) = ε * ((Complex.I / 2) * x) := mul_left_comm _ _ _
  simp only [smul_sub, smul_add, smul_smul, hcomm, I_div_two_mul_neg_I_div_two_mul]; module

theorem sl2Deriv_su2Xi_zero_vBasis (ℓ : ℕ) {j : ℤ} (hj1 : 1 ≤ j) (hj2 : j ≤ (ℓ : ℤ)) :
    sl2Deriv (TauCeti.SU2.toMatrix (su2Xi 0)) (vBasis ℓ j) =
      -(1 / 2 : ℂ) • (((ℓ + j + 1 : ℤ) : ℂ) • uBasis ℓ (j + 1) +
        ((ℓ - j + 1 : ℤ) : ℂ) • uBasis ℓ (j - 1)) := by
  obtain ⟨hp, hm⟩ := zpow_neg_one_pm j; obtain ⟨h1, h2, h3, h4⟩ := neg_j_shifts ℓ j
  simp only [uBasis, vBasis, Derivation.map_smul, Derivation.map_add,
    sl2Deriv_su2Xi_zero_wBasis ℓ (j := j) (by omega) hj2,
    sl2Deriv_su2Xi_zero_wBasis ℓ (j := -j) (by omega) (by omega), hp, hm, h1, h2, h3, h4]
  module

theorem sl2Deriv_su2Xi_one_vBasis_zero (ℓ : ℕ) :
    sl2Deriv (TauCeti.SU2.toMatrix (su2Xi 1)) (vBasis ℓ 0) =
      -((ℓ + 1 : ℤ) : ℂ) • vBasis ℓ 1 := by
  rw [vBasis_zero, sl2Deriv_su2Xi_one_wBasis ℓ (by omega) (by omega)]
  simp only [vBasis, zpow_one, neg_one_smul, zero_add, sub_zero, zero_sub,
    smul_sub, smul_smul, Int.cast_add, Int.cast_natCast, Int.cast_one]
  module

theorem sl2Deriv_su2Xi_one_uBasis (ℓ : ℕ) {j : ℤ} (hj1 : 1 ≤ j) (hj2 : j ≤ (ℓ : ℤ)) :
    sl2Deriv (TauCeti.SU2.toMatrix (su2Xi 1)) (uBasis ℓ j) =
      -(1 / 2 : ℂ) • (((ℓ + j + 1 : ℤ) : ℂ) • uBasis ℓ (j + 1) -
        ((ℓ - j + 1 : ℤ) : ℂ) • uBasis ℓ (j - 1)) := by
  obtain ⟨hp, hm⟩ := zpow_neg_one_pm j; obtain ⟨h1, h2, h3, h4⟩ := neg_j_shifts ℓ j
  simp only [uBasis, Derivation.map_smul, Derivation.map_sub,
    sl2Deriv_su2Xi_one_wBasis ℓ (j := j) (by omega) hj2,
    sl2Deriv_su2Xi_one_wBasis ℓ (j := -j) (by omega) (by omega), hp, hm, h1, h2, h3, h4]
  module

theorem sl2Deriv_su2Xi_one_vBasis (ℓ : ℕ) {j : ℤ} (hj1 : 1 ≤ j) (hj2 : j ≤ (ℓ : ℤ)) :
    sl2Deriv (TauCeti.SU2.toMatrix (su2Xi 1)) (vBasis ℓ j) =
      -(1 / 2 : ℂ) • (((ℓ + j + 1 : ℤ) : ℂ) • vBasis ℓ (j + 1) -
        ((ℓ - j + 1 : ℤ) : ℂ) • vBasis ℓ (j - 1)) := by
  obtain ⟨hp, hm⟩ := zpow_neg_one_pm j; obtain ⟨h1, h2, h3, h4⟩ := neg_j_shifts ℓ j
  simp only [vBasis, Derivation.map_smul, Derivation.map_add,
    sl2Deriv_su2Xi_one_wBasis ℓ (j := j) (by omega) hj2,
    sl2Deriv_su2Xi_one_wBasis ℓ (j := -j) (by omega) (by omega), hp, hm, h1, h2, h3, h4]
  module

theorem sl2Deriv_su2Xi_two_vBasis_zero (ℓ : ℕ) :
    sl2Deriv (TauCeti.SU2.toMatrix (su2Xi 2)) (vBasis ℓ 0) = 0 := by
  rw [vBasis_zero, sl2Deriv_su2Xi_two_wBasis ℓ (by omega) (by omega)]; simp

theorem sl2Deriv_su2Xi_two_uBasis (ℓ : ℕ) {j : ℤ} (hj1 : 1 ≤ j) (hj2 : j ≤ (ℓ : ℤ)) :
    sl2Deriv (TauCeti.SU2.toMatrix (su2Xi 2)) (uBasis ℓ j) = (j : ℂ) • vBasis ℓ j := by
  simp only [uBasis, vBasis, Derivation.map_smul, Derivation.map_sub,
    sl2Deriv_su2Xi_two_wBasis ℓ (j := j) (by omega) hj2,
    sl2Deriv_su2Xi_two_wBasis ℓ (j := -j) (by omega) (by omega), Int.cast_neg]
  generalize ((-1 : ℂ) ^ j) = ε
  have hcomm (x : ℂ) : (Complex.I / 2) * (ε * x) = ε * ((Complex.I / 2) * x) := mul_left_comm _ _ _
  simp only [smul_sub, smul_add, smul_smul, hcomm, I_div_two_mul_neg_I_mul]; module

theorem sl2Deriv_su2Xi_two_vBasis (ℓ : ℕ) {j : ℤ} (hj1 : 1 ≤ j) (hj2 : j ≤ (ℓ : ℤ)) :
    sl2Deriv (TauCeti.SU2.toMatrix (su2Xi 2)) (vBasis ℓ j) = -(j : ℂ) • uBasis ℓ j := by
  simp only [uBasis, vBasis, Derivation.map_smul, Derivation.map_add,
    sl2Deriv_su2Xi_two_wBasis ℓ (j := j) (by omega) hj2,
    sl2Deriv_su2Xi_two_wBasis ℓ (j := -j) (by omega) (by omega), Int.cast_neg]
  module

/-- The ordered real basis $\{\mathsf{v}_0^\ell, \mathsf{u}_1^\ell, \mathsf{v}_1^\ell, \dots,
\mathsf{u}_\ell^\ell, \mathsf{v}_\ell^\ell\}$ of $V_\ell \subset W_{2\ell}$. -/
def realBasis (ℓ : ℕ) (r : Fin (2 * ℓ + 1)) : MvPolynomial (Fin 2) ℂ :=
  if r.1 = 0 then vBasis ℓ 0
  else if r.1 % 2 = 1 then uBasis ℓ (((r.1 + 1) / 2 : ℕ) : ℤ)
  else vBasis ℓ ((r.1 / 2 : ℕ) : ℤ)

/-- Explicit $(2\ell + 1) \times (2\ell + 1)$ real matrix $d\rho_\ell(\xi_\alpha)$ representing
the action of $\xi_\alpha \in \mathfrak{so}(3)$ in the basis `realBasis ℓ`. -/
def dRhoMat (ℓ : ℕ) (α : Fin 3) : Matrix (Fin (2 * ℓ + 1)) (Fin (2 * ℓ + 1)) ℝ :=
  Matrix.of fun r c =>
    match α with
    | 0 =>
      if c.1 = 0 then if r.1 = 1 then -((ℓ : ℝ) + 1) else 0
      else if c.1 % 2 = 1 then
        if r.1 = c.1 + 3 then (1 / 2 : ℝ) * ((ℓ : ℝ) + (((c.1 + 1) / 2 : ℕ) : ℝ) + 1)
        else if r.1 = c.1 - 1 then (1 / 2 : ℝ) * ((ℓ : ℝ) - (((c.1 + 1) / 2 : ℕ) : ℝ) + 1)
        else 0
      else
        if r.1 = c.1 + 1 then -(1 / 2 : ℝ) * ((ℓ : ℝ) + ((c.1 / 2 : ℕ) : ℝ) + 1)
        else if 4 ≤ c.1 ∧ r.1 = c.1 - 3 then -(1 / 2 : ℝ) * ((ℓ : ℝ) - ((c.1 / 2 : ℕ) : ℝ) + 1)
        else 0
    | 1 =>
      if c.1 = 0 then if r.1 = 2 then -((ℓ : ℝ) + 1) else 0
      else if c.1 % 2 = 1 then
        if r.1 = c.1 + 2 then -(1 / 2 : ℝ) * ((ℓ : ℝ) + (((c.1 + 1) / 2 : ℕ) : ℝ) + 1)
        else if 3 ≤ c.1 ∧ r.1 = c.1 - 2 then
          (1 / 2 : ℝ) * ((ℓ : ℝ) - (((c.1 + 1) / 2 : ℕ) : ℝ) + 1)
        else 0
      else
        if r.1 = c.1 + 2 then -(1 / 2 : ℝ) * ((ℓ : ℝ) + ((c.1 / 2 : ℕ) : ℝ) + 1)
        else if r.1 = c.1 - 2 then (1 / 2 : ℝ) * ((ℓ : ℝ) - ((c.1 / 2 : ℕ) : ℝ) + 1)
        else 0
    | 2 =>
      if c.1 = 0 then 0
      else if c.1 % 2 = 1 then if r.1 = c.1 + 1 then (((c.1 + 1) / 2 : ℕ) : ℝ) else 0
      else if r.1 = c.1 - 1 then -((c.1 / 2 : ℕ) : ℝ) else 0

/-! ### Example 4: Explicit Matrices for $\ell = 1, 2, 3$ -/

theorem dRhoMat_one_zero : dRhoMat 1 0 = !![(0 : ℝ), 1 / 2, 0; -2, 0, 0; 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dRhoMat]; norm_num
theorem dRhoMat_one_one : dRhoMat 1 1 = !![(0 : ℝ), 0, 1 / 2; 0, 0, 0; -2, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dRhoMat]; norm_num
theorem dRhoMat_one_two : dRhoMat 1 2 = !![(0 : ℝ), 0, 0; 0, 0, -1; 0, 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dRhoMat]
theorem dRhoMat_two_zero : dRhoMat 2 0 = !![(0 : ℝ), 1, 0, 0, 0; -3, 0, 0, 0, -(1 / 2);
    0, 0, 0, 1 / 2, 0; 0, 0, -2, 0, 0; 0, 2, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dRhoMat] <;> norm_num
theorem dRhoMat_two_one : dRhoMat 2 1 = !![(0 : ℝ), 0, 1, 0, 0; 0, 0, 0, 1 / 2, 0;
    -3, 0, 0, 0, 1 / 2; 0, -2, 0, 0, 0; 0, 0, -2, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dRhoMat] <;> norm_num
theorem dRhoMat_two_two : dRhoMat 2 2 = !![(0 : ℝ), 0, 0, 0, 0; 0, 0, -1, 0, 0;
    0, 1, 0, 0, 0; 0, 0, 0, 0, -2; 0, 0, 0, 2, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dRhoMat]
theorem dRhoMat_three_zero : dRhoMat 3 0 = !![(0 : ℝ), 3 / 2, 0, 0, 0, 0, 0;
    -4, 0, 0, 0, -1, 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, 0, -(5 / 2), 0, 0, 0, -(1 / 2);
    0, 5 / 2, 0, 0, 0, 1 / 2, 0; 0, 0, 0, 0, -3, 0, 0; 0, 0, 0, 3, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dRhoMat] <;> norm_num
theorem dRhoMat_three_one : dRhoMat 3 1 = !![(0 : ℝ), 0, 3 / 2, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0; -4, 0, 0, 0, 1, 0, 0; 0, -(5 / 2), 0, 0, 0, 1 / 2, 0;
    0, 0, -(5 / 2), 0, 0, 0, 1 / 2; 0, 0, 0, -3, 0, 0, 0; 0, 0, 0, 0, -3, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dRhoMat] <;> norm_num
theorem dRhoMat_three_two : dRhoMat 3 2 = !![(0 : ℝ), 0, 0, 0, 0, 0, 0;
    0, 0, -1, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, -2, 0, 0;
    0, 0, 0, 2, 0, 0, 0; 0, 0, 0, 0, 0, 0, -3; 0, 0, 0, 0, 0, 3, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dRhoMat]

/-! ### Group Representations $\mathrm{SU}(2) \to \mathrm{GL}_{2\ell+1}(\mathbb{R})$ and
$\rho_\ell : \mathrm{SO}(3) \to \mathrm{GL}_{2\ell+1}(\mathbb{R})$ -/

private def realBasisIndex (ℓ : ℕ) (r : Fin (2 * ℓ + 1)) : ℕ :=
  if r.1 = 0 then 0 else if r.1 % 2 = 1 then (r.1 + 1) / 2 else r.1 / 2

private lemma realBasisIndex_le (ℓ : ℕ) (r : Fin (2 * ℓ + 1)) : realBasisIndex ℓ r ≤ ℓ := by
  simp only [realBasisIndex]; split_ifs <;> omega

private def basisMonom (ℓ : ℕ) (r : Fin (2 * ℓ + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (ℓ + realBasisIndex ℓ r) + Finsupp.single 1 (ℓ - realBasisIndex ℓ r)

private lemma wBasis_eq_monomial (ℓ : ℕ) {j : ℤ} (hj1 : -(ℓ : ℤ) ≤ j) (hj2 : j ≤ (ℓ : ℤ)) :
    wBasis ℓ j = monomial (Finsupp.single 0 (ℓ + j).toNat + Finsupp.single 1 (ℓ - j).toNat)
      (Nat.choose (2 * ℓ) (ℓ - j).toNat : ℂ) := by
  have hj : -(ℓ : ℤ) ≤ j ∧ j ≤ (ℓ : ℤ) := ⟨hj1, hj2⟩
  simp only [wBasis, hj, and_self, ↓reduceIte, X_pow_eq_monomial, monomial_mul_monomial,
    smul_monomial, smul_eq_mul, mul_one]

private lemma coeff_wBasis_monom (ℓ m : ℕ) (hm : m ≤ ℓ) (j : ℤ) :
    (wBasis ℓ j).coeff (Finsupp.single 0 (ℓ + m) + Finsupp.single 1 (ℓ - m)) =
      if j = (m : ℤ) then (Nat.choose (2 * ℓ) (ℓ - m) : ℂ) else 0 := by
  by_cases hj : -(ℓ : ℤ) ≤ j ∧ j ≤ (ℓ : ℤ)
  · rw [wBasis_eq_monomial ℓ hj.1 hj.2, coeff_monomial]
    have hiff : Finsupp.single (0 : Fin 2) (ℓ + j).toNat + Finsupp.single 1 (ℓ - j).toNat =
        Finsupp.single 0 (ℓ + m) + Finsupp.single 1 (ℓ - m) ↔ j = (m : ℤ) := by
      refine ⟨fun h => ?_, ?_⟩
      · have h0 := DFunLike.congr_fun h 0
        simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, one_ne_zero] at h0; omega
      · rintro rfl; rw [show ((ℓ : ℤ) + (m : ℤ)).toNat = ℓ + m by omega,
          show ((ℓ : ℤ) - (m : ℤ)).toNat = ℓ - m by omega]
    by_cases hjm : j = (m : ℤ)
    · rw [ite_eq_left_iff.mpr (fun h => (h (hiff.mpr hjm)).elim),
        ite_eq_left_iff.mpr (fun h => (h hjm).elim)]; subst hjm; congr 2; omega
    · rw [ite_eq_right_iff.mpr (fun h => (hjm (hiff.mp h)).elim),
        ite_eq_right_iff.mpr (fun h => (hjm h).elim)]
  · simp only [wBasis, hj, ↓reduceIte, AddMonoidAlgebra.coeff_zero]
    symm; exact ite_eq_right_iff.mpr fun h => (hj ⟨by omega, by omega⟩).elim

/-- Coordinate functional extracting the $r$-th real coordinate of a polynomial in
$V_\ell = \mathrm{span}_{\mathbb{R}}\{\mathsf{v}_0^\ell, \mathsf{u}_1^\ell, \mathsf{v}_1^\ell,
\dots, \mathsf{u}_\ell^\ell, \mathsf{v}_\ell^\ell\}$. -/
def realCoord (ℓ : ℕ) (r : Fin (2 * ℓ + 1)) (p : MvPolynomial (Fin 2) ℂ) : ℝ :=
  if r.1 = 0 then ((Nat.choose (2 * ℓ) ℓ : ℝ))⁻¹ * (p.coeff (basisMonom ℓ r)).re
  else if r.1 % 2 = 1 then
    2 * ((Nat.choose (2 * ℓ) (ℓ - (r.1 + 1) / 2) : ℝ))⁻¹ * (p.coeff (basisMonom ℓ r)).im
  else 2 * ((Nat.choose (2 * ℓ) (ℓ - r.1 / 2) : ℝ))⁻¹ * (p.coeff (basisMonom ℓ r)).re

private lemma realCoord_add (ℓ : ℕ) (r : Fin (2 * ℓ + 1)) (p q : MvPolynomial (Fin 2) ℂ) :
    realCoord ℓ r (p + q) = realCoord ℓ r p + realCoord ℓ r q := by
  simp only [realCoord, AddMonoidAlgebra.coeff_add]; split_ifs <;> simp <;> ring
private lemma realCoord_smul_real (ℓ : ℕ) (r : Fin (2 * ℓ + 1)) (a : ℝ)
    (p : MvPolynomial (Fin 2) ℂ) : realCoord ℓ r ((a : ℂ) • p) = a * realCoord ℓ r p := by
  simp only [realCoord, AddMonoidAlgebra.coeff_smul]; split_ifs <;> simp <;> ring
private lemma coeff_wBasis_basisMonom (ℓ : ℕ) (r : Fin (2 * ℓ + 1)) (j : ℤ) :
    (wBasis ℓ j).coeff (basisMonom ℓ r) = if j = (realBasisIndex ℓ r : ℤ) then
      (Nat.choose (2 * ℓ) (ℓ - realBasisIndex ℓ r) : ℂ) else 0 :=
  coeff_wBasis_monom ℓ (realBasisIndex ℓ r) (realBasisIndex_le ℓ r) j
private lemma realCoord_wBasis (ℓ : ℕ) (r : Fin (2 * ℓ + 1)) (j : ℤ) :
    realCoord ℓ r (wBasis ℓ j) = if r.1 = 0 then (if j = 0 then 1 else 0)
      else if r.1 % 2 = 1 then 0 else if j = ((r.1 / 2 : ℕ) : ℤ) then 2 else 0 := by
  have hidxle := realBasisIndex_le ℓ r
  have hpos : (Nat.choose (2 * ℓ) (ℓ - realBasisIndex ℓ r) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  simp only [realCoord, coeff_wBasis_basisMonom]; simp only [realBasisIndex] at hpos ⊢
  split_ifs with hr0 hr1 hj0 hj2 <;> simp_all
private lemma realCoord_I_wBasis (ℓ : ℕ) (r : Fin (2 * ℓ + 1)) (j : ℤ) :
    realCoord ℓ r (Complex.I • wBasis ℓ j) =
      if r.1 % 2 = 1 then (if j = (((r.1 + 1) / 2 : ℕ) : ℤ) then 2 else 0) else 0 := by
  have hidxle := realBasisIndex_le ℓ r
  have hpos : (Nat.choose (2 * ℓ) (ℓ - realBasisIndex ℓ r) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  simp only [realCoord, coeff_smul, coeff_wBasis_basisMonom]; simp only [realBasisIndex] at hpos ⊢
  split_ifs with hr0 hr1 hj1 <;> simp_all

private lemma realCoord_vBasis (ℓ m : ℕ) (hm : m ≤ ℓ + 1) (r : Fin (2 * ℓ + 1)) :
    realCoord ℓ r (vBasis ℓ (m : ℤ)) =
      if m = 0 then (if r.1 = 0 then 1 else 0)
      else if m ≤ ℓ then (if r.1 = 2 * m then 1 else 0) else 0 := by
  by_cases hmtop : m = ℓ + 1
  · subst hmtop; rw [Nat.cast_add, Nat.cast_one, vBasis_succ]; simp [realCoord]
  · have hmle : m ≤ ℓ := by omega
    have h1 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    have hneg : ((-1 : ℂ) ^ (m : ℤ)) = ((((-1 : ℝ) ^ m : ℝ)) : ℂ) := by
      rw [zpow_natCast]; push_cast; rfl
    simp only [vBasis, h1, hneg, realCoord_smul_real, realCoord_add, realCoord_wBasis]
    by_cases hm0 : m = 0 <;> simp only [hm0, ↓reduceIte] <;>
      split_ifs <;> first | omega | norm_num

private lemma realCoord_uBasis (ℓ m : ℕ) (hm : m ≤ ℓ + 1) (r : Fin (2 * ℓ + 1)) :
    realCoord ℓ r (uBasis ℓ (m : ℤ)) =
      if 1 ≤ m ∧ m ≤ ℓ then (if r.1 = 2 * m - 1 then 1 else 0) else 0 := by
  by_cases hm0 : m = 0
  · subst hm0; rw [Nat.cast_zero, uBasis_zero]; simp [realCoord]
  · by_cases hmtop : m = ℓ + 1
    · subst hmtop; rw [Nat.cast_add, Nat.cast_one, uBasis_succ]; simp [realCoord]
    · have hm1 : 1 ≤ m := by omega
      have hmle : m ≤ ℓ := by omega
      have h1 : (Complex.I / 2) • (wBasis ℓ (m : ℤ) - (-1 : ℂ) ^ (m : ℤ) • wBasis ℓ (-(m : ℤ))) =
          ((1 / 2 : ℝ) : ℂ) • (Complex.I • wBasis ℓ (m : ℤ) +
            (((-1 : ℝ) ^ (m + 1) : ℝ) : ℂ) • (Complex.I • wBasis ℓ (-(m : ℤ)))) := by
        rw [zpow_natCast, pow_succ']; push_cast; module
      simp only [uBasis, hm1, hmle, and_self, ↓reduceIte, h1, realCoord_smul_real,
        realCoord_add, realCoord_I_wBasis]
      split_ifs <;> first | omega | norm_num

private lemma realCoord_realBasis (ℓ : ℕ) (r s : Fin (2 * ℓ + 1)) :
    realCoord ℓ r (realBasis ℓ s) = if r = s then 1 else 0 := by
  simp only [realBasis]
  by_cases hs0 : s.1 = 0
  · simp only [hs0, ↓reduceIte]
    change realCoord ℓ r (vBasis ℓ ((0 : ℕ) : ℤ)) = if r = s then 1 else 0
    rw [realCoord_vBasis ℓ 0 (by omega) r]
    by_cases hr0 : r.1 = 0
    · have hrs : r = s := Fin.ext (hr0.trans hs0.symm)
      subst hrs; simp [hr0]
    · have hrs : r ≠ s := fun h => hr0 (h ▸ hs0); simp [hr0, hrs]
  · simp only [hs0, ↓reduceIte]
    by_cases hs1 : s.1 % 2 = 1
    · simp only [hs1, ↓reduceIte, realCoord_uBasis ℓ ((s.1 + 1) / 2) (by omega) r]
      rw [ite_eq_left_iff.mpr (fun h => (h ⟨by omega, by omega⟩).elim)]
      by_cases hrs : r = s
      · subst hrs
        rw [ite_eq_left_iff.mpr (fun h => (h (by omega)).elim),
          ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
      · have hrs1 : r.1 ≠ s.1 := fun h => hrs (Fin.ext h)
        rw [ite_eq_right_iff.mpr (fun h => by omega),
          ite_eq_right_iff.mpr (fun h => (hrs h).elim)]
    · simp only [hs1, ↓reduceIte, realCoord_vBasis ℓ (s.1 / 2) (by omega) r]
      rw [ite_eq_right_iff.mpr (fun h => by omega),
        ite_eq_left_iff.mpr (fun h => (h (by omega)).elim)]
      by_cases hrs : r = s
      · subst hrs
        rw [ite_eq_left_iff.mpr (fun h => (h (by omega)).elim),
          ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
      · have hrs1 : r.1 ≠ s.1 := fun h => hrs (Fin.ext h)
        rw [ite_eq_right_iff.mpr (fun h => by omega),
          ite_eq_right_iff.mpr (fun h => (hrs h).elim)]

private lemma realCoord_sum (ℓ : ℕ) (c : Fin (2 * ℓ + 1) → ℝ) (r : Fin (2 * ℓ + 1)) :
    realCoord ℓ r (∑ s : Fin (2 * ℓ + 1), (c s : ℂ) • realBasis ℓ s) = c r := by
  have hgen (S : Finset (Fin (2 * ℓ + 1))) :
      realCoord ℓ r (∑ s ∈ S, (c s : ℂ) • realBasis ℓ s) = if r ∈ S then c r else 0 := by
    induction S using Finset.induction_on with
    | empty => simp [realCoord]
    | @insert s S hs ih =>
      rw [Finset.sum_insert hs, realCoord_add, realCoord_smul_real, realCoord_realBasis, ih]
      by_cases hrs : r = s
      · subst hrs; simp [hs]
      · simp [hrs]
  simpa using hgen Finset.univ

private lemma sum_realBasis_u (ℓ m : ℕ) (hm : m ≤ ℓ + 1) (a : ℝ) :
    ∑ r : Fin (2 * ℓ + 1),
      ((if 1 ≤ m ∧ m ≤ ℓ ∧ r.1 = 2 * m - 1 then a else 0 : ℝ) : ℂ) • realBasis ℓ r =
    (a : ℂ) • uBasis ℓ m := by
  by_cases hm0 : m = 0
  · subst hm0; simp [uBasis_zero]
  · by_cases hmtop : m = ℓ + 1
    · subst hmtop; rw [Nat.cast_add, Nat.cast_one, uBasis_succ]; simp
    · have hlt : 2 * m - 1 < 2 * ℓ + 1 := by omega
      rw [Finset.sum_eq_single ⟨2 * m - 1, hlt⟩]
      · have hrb : realBasis ℓ ⟨2 * m - 1, hlt⟩ = uBasis ℓ m := by
          simp only [realBasis]; split_ifs <;> first | omega | (congr 1; omega)
        simp [(by omega : 1 ≤ m), (by omega : m ≤ ℓ), hrb]
      · intro r _ hr; have hr1 : r.1 ≠ 2 * m - 1 := fun h => hr (Fin.ext h); simp [hr1]
      · simp

private lemma sum_realBasis_v (ℓ m : ℕ) (hm : m ≤ ℓ + 1) (a : ℝ) :
    ∑ r : Fin (2 * ℓ + 1),
      ((if m = 0 then (if r.1 = 0 then a else 0)
        else if m ≤ ℓ ∧ r.1 = 2 * m then a else 0 : ℝ) : ℂ) • realBasis ℓ r =
    (a : ℂ) • vBasis ℓ m := by
  by_cases hm0 : m = 0
  · subst hm0; rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [realBasis]
    · intro r _ hr; have hr1 : r.1 ≠ 0 := fun h => hr (Fin.ext h); simp [hr1]
    · simp
  · by_cases hmtop : m = ℓ + 1
    · subst hmtop; rw [Nat.cast_add, Nat.cast_one, vBasis_succ]; simp
    · have hlt : 2 * m < 2 * ℓ + 1 := by omega
      rw [Finset.sum_eq_single ⟨2 * m, hlt⟩]
      · have hrb : realBasis ℓ ⟨2 * m, hlt⟩ = vBasis ℓ m := by
          simp only [realBasis]; split_ifs <;> first | omega | (congr 1; omega)
        simp [hm0, (by omega : m ≤ ℓ), hrb]
      · intro r _ hr; have hr1 : r.1 ≠ 2 * m := fun h => hr (Fin.ext h); simp [hm0, hr1]
      · simp

private lemma sum_realBasis_u_pm (ℓ j : ℕ) (hj : j ≤ ℓ) (a b : ℝ) :
    (a : ℂ) • uBasis ℓ ((j + 1 : ℕ) : ℤ) + (b : ℂ) • uBasis ℓ ((j - 1 : ℕ) : ℤ) =
      ∑ r : Fin (2 * ℓ + 1),
        (((if 1 ≤ j + 1 ∧ j + 1 ≤ ℓ ∧ r.1 = 2 * (j + 1) - 1 then a else 0) +
          if 1 ≤ j - 1 ∧ j - 1 ≤ ℓ ∧ r.1 = 2 * (j - 1) - 1 then b else 0 : ℝ) : ℂ) •
          realBasis ℓ r := by
  rw [← sum_realBasis_u ℓ (j + 1) (by omega) a, ← sum_realBasis_u ℓ (j - 1) (by omega) b,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by rw [← add_smul]; congr 1; push_cast; rfl

private lemma sum_realBasis_v_pm (ℓ j : ℕ) (hj : j ≤ ℓ) (a b : ℝ) :
    (a : ℂ) • vBasis ℓ ((j + 1 : ℕ) : ℤ) + (b : ℂ) • vBasis ℓ ((j - 1 : ℕ) : ℤ) =
      ∑ r : Fin (2 * ℓ + 1),
        (((if j + 1 = 0 then (if r.1 = 0 then a else 0)
            else if j + 1 ≤ ℓ ∧ r.1 = 2 * (j + 1) then a else 0) +
          if j - 1 = 0 then (if r.1 = 0 then b else 0)
            else if j - 1 ≤ ℓ ∧ r.1 = 2 * (j - 1) then b else 0 : ℝ) : ℂ) •
          realBasis ℓ r := by
  rw [← sum_realBasis_v ℓ (j + 1) (by omega) a, ← sum_realBasis_v ℓ (j - 1) (by omega) b,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by rw [← add_smul]; congr 1; push_cast; rfl

private lemma sl2Deriv_su2Xi_realBasis (ℓ : ℕ) (δ : Fin 3) (c : Fin (2 * ℓ + 1)) :
    sl2Deriv (TauCeti.SU2.toMatrix (su2Xi δ)) (realBasis ℓ c) =
      ∑ r : Fin (2 * ℓ + 1), (dRhoMat ℓ δ r c : ℂ) • realBasis ℓ r := by
  have hcp (j : ℕ) : (1 / 2 : ℂ) * (((ℓ : ℤ) + (j : ℤ) + 1 : ℤ) : ℂ) =
      (((1 / 2 : ℝ) * ((ℓ : ℝ) + j + 1) : ℝ) : ℂ) := by push_cast; ring
  have hcm (j : ℕ) : (1 / 2 : ℂ) * (((ℓ : ℤ) - (j : ℤ) + 1 : ℤ) : ℂ) =
      (((1 / 2 : ℝ) * ((ℓ : ℝ) - j + 1) : ℝ) : ℂ) := by push_cast; ring
  have hnp (j : ℕ) : -(1 / 2 : ℂ) * (((ℓ : ℤ) + (j : ℤ) + 1 : ℤ) : ℂ) =
      ((-(1 / 2 : ℝ) * ((ℓ : ℝ) + j + 1) : ℝ) : ℂ) := by push_cast; ring
  have hnm (j : ℕ) : -(1 / 2 : ℂ) * (((ℓ : ℤ) - (j : ℤ) + 1 : ℤ) : ℂ) =
      ((-(1 / 2 : ℝ) * ((ℓ : ℝ) - j + 1) : ℝ) : ℂ) := by push_cast; ring
  have hp1 (j : ℕ) : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
  have hm1 (j : ℕ) (hj : 1 ≤ j) : (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) := by omega
  rcases δ with ⟨_ | _ | _ | _, hδ⟩
  · change sl2Deriv (TauCeti.SU2.toMatrix (su2Xi 0)) (realBasis ℓ c) = _
    simp only [realBasis, dRhoMat, Matrix.of_apply]; split_ifs with hc0 hc1
    · rw [sl2Deriv_su2Xi_zero_vBasis_zero,
        show (-((ℓ + 1 : ℤ) : ℂ)) • uBasis ℓ 1 =
          ((-((ℓ : ℝ) + 1) : ℝ) : ℂ) • uBasis ℓ ((1 : ℕ) : ℤ) by push_cast; ring,
        ← sum_realBasis_u ℓ 1 (by omega)]
      exact Finset.sum_congr rfl fun r _ => by congr 1; split_ifs <;> first | (exfalso; omega) | rfl
    · obtain ⟨j, hj⟩ : ∃ j, j = (c.1 + 1) / 2 := ⟨_, rfl⟩; rw [← hj]
      rw [sl2Deriv_su2Xi_zero_uBasis ℓ (by omega) (by omega), hp1, hm1 j (by omega), smul_add,
        smul_smul, smul_smul, hcp, hcm, sum_realBasis_v_pm ℓ j (by omega)]
      exact Finset.sum_congr rfl fun r _ => by
        congr 1; split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
    · obtain ⟨j, hj⟩ : ∃ j, j = c.1 / 2 := ⟨_, rfl⟩; rw [← hj]
      rw [sl2Deriv_su2Xi_zero_vBasis ℓ (by omega) (by omega), hp1, hm1 j (by omega), smul_add,
        smul_smul, smul_smul, hnp, hnm, sum_realBasis_u_pm ℓ j (by omega)]
      exact Finset.sum_congr rfl fun r _ => by
        congr 1; split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
  · change sl2Deriv (TauCeti.SU2.toMatrix (su2Xi 1)) (realBasis ℓ c) = _
    simp only [realBasis, dRhoMat, Matrix.of_apply]; split_ifs with hc0 hc1
    · rw [sl2Deriv_su2Xi_one_vBasis_zero,
        show (-((ℓ + 1 : ℤ) : ℂ)) • vBasis ℓ 1 =
          ((-((ℓ : ℝ) + 1) : ℝ) : ℂ) • vBasis ℓ ((1 : ℕ) : ℤ) by push_cast; ring,
        ← sum_realBasis_v ℓ 1 (by omega)]
      exact Finset.sum_congr rfl fun r _ => by congr 1; split_ifs <;> first | (exfalso; omega) | rfl
    · obtain ⟨j, hj⟩ : ∃ j, j = (c.1 + 1) / 2 := ⟨_, rfl⟩; rw [← hj]
      rw [sl2Deriv_su2Xi_one_uBasis ℓ (by omega) (by omega), hp1, hm1 j (by omega), sub_eq_add_neg,
        smul_add, smul_smul, ← neg_smul, smul_smul, hnp, neg_mul_neg, hcm,
        sum_realBasis_u_pm ℓ j (by omega)]
      exact Finset.sum_congr rfl fun r _ => by
        congr 1; split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
    · obtain ⟨j, hj⟩ : ∃ j, j = c.1 / 2 := ⟨_, rfl⟩; rw [← hj]
      rw [sl2Deriv_su2Xi_one_vBasis ℓ (by omega) (by omega), hp1, hm1 j (by omega), sub_eq_add_neg,
        smul_add, smul_smul, ← neg_smul, smul_smul, hnp, neg_mul_neg, hcm,
        sum_realBasis_v_pm ℓ j (by omega)]
      exact Finset.sum_congr rfl fun r _ => by
        congr 1; split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
  · change sl2Deriv (TauCeti.SU2.toMatrix (su2Xi 2)) (realBasis ℓ c) = _
    simp only [realBasis, dRhoMat, Matrix.of_apply]; split_ifs with hc0 hc1
    · simp [sl2Deriv_su2Xi_two_vBasis_zero]
    · obtain ⟨j, hj⟩ : ∃ j, j = (c.1 + 1) / 2 := ⟨_, rfl⟩; rw [← hj]
      rw [sl2Deriv_su2Xi_two_uBasis ℓ (by omega) (by omega),
        show ((j : ℤ) : ℂ) = ((j : ℝ) : ℂ) by simp, ← sum_realBasis_v ℓ j (by omega)]
      exact Finset.sum_congr rfl fun r _ => by congr 1; split_ifs <;> first | (exfalso; omega) | rfl
    · obtain ⟨j, hj⟩ : ∃ j, j = c.1 / 2 := ⟨_, rfl⟩; rw [← hj]
      rw [sl2Deriv_su2Xi_two_vBasis ℓ (by omega) (by omega),
        show -((j : ℤ) : ℂ) = ((-(j : ℝ) : ℝ) : ℂ) by simp, ← sum_realBasis_u ℓ j (by omega)]
      exact Finset.sum_congr rfl fun r _ => by congr 1; split_ifs <;> first | (exfalso; omega) | rfl
  · omega

theorem dRhoMat_entry_eq_realCoord (ℓ : ℕ) (α : Fin 3) (r c : Fin (2 * ℓ + 1)) :
    dRhoMat ℓ α r c =
      realCoord ℓ r (sl2Deriv (TauCeti.SU2.toMatrix (su2Xi α)) (realBasis ℓ c)) := by
  rw [sl2Deriv_su2Xi_realBasis, realCoord_sum]

private lemma sl2Deriv_lie (A B : Matrix (Fin 2) (Fin 2) ℂ) (p : MvPolynomial (Fin 2) ℂ) :
    sl2Deriv (A * B - B * A) p = sl2Deriv A (sl2Deriv B p) - sl2Deriv B (sl2Deriv A p) := by
  have hX (P Q : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
      sl2Deriv (P * Q) (X i) = sl2Deriv P (sl2Deriv Q (X i)) := by
    fin_cases i <;> (simp [sl2Deriv, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_C_mul]; ring)
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp only [map_add, ihp, ihq]; abel
  | mul_X p i ih =>
    simp only [Derivation.leibniz, ih, sl2Deriv_sub, hX, map_add, smul_eq_mul]; ring

private lemma realCoord_sum_comb (ℓ : ℕ) (r : Fin (2 * ℓ + 1))
    (a : Fin (2 * ℓ + 1) → Fin (2 * ℓ + 1) → ℝ) (b : Fin (2 * ℓ + 1) → ℝ) :
    realCoord ℓ r (∑ k : Fin (2 * ℓ + 1), (b k : ℂ) •
      ∑ s : Fin (2 * ℓ + 1), (a s k : ℂ) • realBasis ℓ s) =
    ∑ k : Fin (2 * ℓ + 1), a r k * b k := by
  have hgen (S : Finset (Fin (2 * ℓ + 1))) :
      realCoord ℓ r (∑ k ∈ S, (b k : ℂ) •
        ∑ s : Fin (2 * ℓ + 1), (a s k : ℂ) • realBasis ℓ s) = ∑ k ∈ S, a r k * b k := by
    induction S using Finset.induction_on with
    | empty => simp [realCoord]
    | @insert k S hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, realCoord_add, realCoord_smul_real,
        realCoord_sum, ih, mul_comm]
  exact hgen Finset.univ

private lemma dRhoMat_lie_of_toMatrix_lie (ℓ : ℕ) {α β γ : Fin 3}
    (hlie : ⁅su2Xi α, su2Xi β⁆ = su2Xi γ) :
    dRhoMat ℓ α * dRhoMat ℓ β - dRhoMat ℓ β * dRhoMat ℓ α = dRhoMat ℓ γ := by
  ext r c
  have hmat : TauCeti.SU2.toMatrix (su2Xi α) * TauCeti.SU2.toMatrix (su2Xi β) -
      TauCeti.SU2.toMatrix (su2Xi β) * TauCeti.SU2.toMatrix (su2Xi α) =
      TauCeti.SU2.toMatrix (su2Xi γ) := by rw [← hlie, LieHom.map_lie, Ring.lie_def]
  have hder := congrArg (fun M => sl2Deriv M (realBasis ℓ c)) hmat
  rw [sl2Deriv_lie, sl2Deriv_su2Xi_realBasis ℓ β c, sl2Deriv_su2Xi_realBasis ℓ α c,
    sl2Deriv_su2Xi_realBasis ℓ γ c, map_sum, map_sum] at hder
  simp_rw [Derivation.map_smul, sl2Deriv_su2Xi_realBasis] at hder
  have hrc := congrArg (realCoord ℓ r) hder
  have hsub : ∀ p q, realCoord ℓ r (p - q) = realCoord ℓ r p - realCoord ℓ r q := fun p q => by
    rw [show p - q = p + ((-1 : ℝ) : ℂ) • q by simp [sub_eq_add_neg], realCoord_add,
      realCoord_smul_real]; ring
  rw [hsub, realCoord_sum, realCoord_sum_comb ℓ r (dRhoMat ℓ α) (fun x => dRhoMat ℓ β x c),
    realCoord_sum_comb ℓ r (dRhoMat ℓ β) (fun x => dRhoMat ℓ α x c)] at hrc
  simpa [Matrix.sub_apply, Matrix.mul_apply] using hrc

/-- Cyclic Lie bracket relations $[d\rho_\ell(\xi_1), d\rho_\ell(\xi_2)] = d\rho_\ell(\xi_3)$
and cyclic permutations. -/
theorem dRhoMat_lie_zero_one (ℓ : ℕ) :
    dRhoMat ℓ 0 * dRhoMat ℓ 1 - dRhoMat ℓ 1 * dRhoMat ℓ 0 = dRhoMat ℓ 2 :=
  dRhoMat_lie_of_toMatrix_lie ℓ lie_su2Xi_zero_one
theorem dRhoMat_lie_one_two (ℓ : ℕ) :
    dRhoMat ℓ 1 * dRhoMat ℓ 2 - dRhoMat ℓ 2 * dRhoMat ℓ 1 = dRhoMat ℓ 0 :=
  dRhoMat_lie_of_toMatrix_lie ℓ lie_su2Xi_one_two
theorem dRhoMat_lie_two_zero (ℓ : ℕ) :
    dRhoMat ℓ 2 * dRhoMat ℓ 0 - dRhoMat ℓ 0 * dRhoMat ℓ 2 = dRhoMat ℓ 1 :=
  dRhoMat_lie_of_toMatrix_lie ℓ lie_su2Xi_two_zero

/-! ### Real Structure Involution, $\mathrm{SU}(2)$ Action on $V_\ell$, Descent to
$\rho_\ell : \mathrm{SO}(3) \to \mathrm{GL}_{2\ell+1}(\mathbb{R})$, and Differential -/

private def realStructInv (p : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  matPolyAction !![(0 : ℂ), -1; 1, 0] (MvPolynomial.map (starRingEnd ℂ) p)

private lemma realStructInv_add (p q : MvPolynomial (Fin 2) ℂ) :
    realStructInv (p + q) = realStructInv p + realStructInv q := by simp [realStructInv]
private lemma realStructInv_sub (p q : MvPolynomial (Fin 2) ℂ) :
    realStructInv (p - q) = realStructInv p - realStructInv q := by simp [realStructInv]
private lemma realStructInv_smul (z : ℂ) (p : MvPolynomial (Fin 2) ℂ) :
    realStructInv (z • p) = star z • realStructInv p := by simp [realStructInv, smul_eq_C_mul]
private lemma realStructInv_sum {ι : Type*} (S : Finset ι) (f : ι → MvPolynomial (Fin 2) ℂ) :
    realStructInv (∑ i ∈ S, f i) = ∑ i ∈ S, realStructInv (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [realStructInv]
  | @insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, realStructInv_add, ih]

private lemma realStructInv_wBasis (ℓ : ℕ) {j : ℤ} (hj1 : -(ℓ : ℤ) ≤ j) (hj2 : j ≤ (ℓ : ℤ)) :
    realStructInv (wBasis ℓ j) = ((-1 : ℂ) ^ ((ℓ : ℤ) - j)) • wBasis ℓ (-j) := by
  have hj : -(ℓ : ℤ) ≤ j ∧ j ≤ (ℓ : ℤ) := ⟨hj1, hj2⟩
  have hnj : -(ℓ : ℤ) ≤ -j ∧ -j ≤ (ℓ : ℤ) := ⟨by omega, by omega⟩
  have hch : Nat.choose (2 * ℓ) (ℓ - j).toNat = Nat.choose (2 * ℓ) (ℓ - -j).toNat := by
    rw [← Nat.choose_symm (by omega : (ℓ - j).toNat ≤ 2 * ℓ)]; congr 1; omega
  simp only [realStructInv, wBasis, hj, hnj, and_self, ↓reduceIte, smul_eq_C_mul, map_mul,
    map_natCast, map_pow, map_X, matPolyAction, aeval_X, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, map_one, zero_mul, one_mul, zero_add,
    add_zero]
  rw [hch, show ((ℓ : ℤ) + -j).toNat = ((ℓ : ℤ) - j).toNat by omega,
    show ((ℓ : ℤ) - -j).toNat = ((ℓ : ℤ) + j).toNat by omega, mul_pow, ← map_pow,
    show (-1 : ℂ) ^ (ℓ - j).toNat = (-1 : ℂ) ^ ((ℓ : ℤ) - j) by
      rw [← zpow_natCast]; congr 1; omega]; ring

private lemma neg_one_zpow_sq (j : ℤ) : ((-1 : ℂ) ^ j) * ((-1 : ℂ) ^ j) = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, _root_.zpow_mul, zpow_two,
    show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, _root_.one_zpow]

private lemma realStructInv_realBasis (ℓ : ℕ) (r : Fin (2 * ℓ + 1)) :
    realStructInv (realBasis ℓ r) = ((-1 : ℂ) ^ ℓ) • realBasis ℓ r := by
  have hsign (j : ℤ) : ((-1 : ℂ) ^ ((ℓ : ℤ) - j)) = ((-1 : ℂ) ^ ℓ) * ((-1 : ℂ) ^ j) := by
    calc ((-1 : ℂ) ^ ((ℓ : ℤ) - j)) = ((-1 : ℂ) ^ ((ℓ : ℤ) - j)) *
          (((-1 : ℂ) ^ j) * ((-1 : ℂ) ^ j)) := by rw [neg_one_zpow_sq, mul_one]
      _ = ((-1 : ℂ) ^ ℓ) * ((-1 : ℂ) ^ j) := by
          rw [← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), sub_add_cancel, zpow_natCast]
  simp only [realBasis]; split_ifs with hr0 hr1
  · rw [vBasis_zero, realStructInv_wBasis ℓ (by omega) (by omega)]; simp
  · obtain ⟨j, hj⟩ : ∃ j, j = (r.1 + 1) / 2 := ⟨_, rfl⟩; rw [← hj]
    simp only [uBasis, realStructInv_smul, realStructInv_sub,
      realStructInv_wBasis ℓ (j := (j : ℤ)) (by omega) (by omega),
      realStructInv_wBasis ℓ (j := -(j : ℤ)) (by omega) (by omega),
      neg_neg, Complex.star_def, map_mul, map_div₀, conj_I, conj_ofNat, map_zpow₀,
      map_neg, map_one, zpow_neg_one_neg, hsign, smul_smul, smul_sub]
    rw [show -I / 2 * (((-1 : ℂ) ^ ℓ) * ((-1 : ℂ) ^ (j : ℤ))) =
          -((-1 : ℂ) ^ ℓ * (I / 2) * ((-1 : ℂ) ^ (j : ℤ))) by ring,
        show -I / 2 * ((-1 : ℂ) ^ (j : ℤ)) * (((-1 : ℂ) ^ ℓ) * ((-1 : ℂ) ^ (j : ℤ))) =
          -((-1 : ℂ) ^ ℓ * (I / 2)) * (((-1 : ℂ) ^ (j : ℤ)) * ((-1 : ℂ) ^ (j : ℤ))) by ring,
        neg_one_zpow_sq, mul_one]; module
  · obtain ⟨j, hj⟩ : ∃ j, j = r.1 / 2 := ⟨_, rfl⟩; rw [← hj]
    simp only [vBasis, realStructInv_smul, realStructInv_add,
      realStructInv_wBasis ℓ (j := (j : ℤ)) (by omega) (by omega),
      realStructInv_wBasis ℓ (j := -(j : ℤ)) (by omega) (by omega),
      neg_neg, Complex.star_def, map_mul, map_div₀, conj_ofNat, map_one, map_zpow₀,
      map_neg, zpow_neg_one_neg, hsign, smul_smul, smul_add]
    rw [show (1 / 2 : ℂ) * (((-1 : ℂ) ^ ℓ) * ((-1 : ℂ) ^ (j : ℤ))) =
          ((-1 : ℂ) ^ ℓ) * (1 / 2) * ((-1 : ℂ) ^ (j : ℤ)) by ring,
        show (1 / 2 : ℂ) * ((-1 : ℂ) ^ (j : ℤ)) * (((-1 : ℂ) ^ ℓ) * ((-1 : ℂ) ^ (j : ℤ))) =
          ((-1 : ℂ) ^ ℓ * (1 / 2)) * (((-1 : ℂ) ^ (j : ℤ)) * ((-1 : ℂ) ^ (j : ℤ))) by ring,
        neg_one_zpow_sq, mul_one]; module

private lemma matPolyAction_comm_realStructInv (g : TauCeti.SU2) (p : MvPolynomial (Fin 2) ℂ) :
    matPolyAction (g : Matrix (Fin 2) (Fin 2) ℂ) (realStructInv p) =
      realStructInv (matPolyAction (g : Matrix (Fin 2) (Fin 2) ℂ) p) := by
  have hmap (M : Matrix (Fin 2) (Fin 2) ℂ) (q : MvPolynomial (Fin 2) ℂ) :
      MvPolynomial.map (starRingEnd ℂ) (matPolyAction M q) =
        matPolyAction (M.map (starRingEnd ℂ)) (MvPolynomial.map (starRingEnd ℂ) q) := by
    induction q using MvPolynomial.induction_on with
    | C c => simp [matPolyAction]
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul_X a i iha =>
      rw [map_mul, map_mul, iha]
      fin_cases i <;>
        simp [matPolyAction, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_C_mul]
  have hstar : star g.1 = adjugate g.1 := Matrix.specialUnitaryGroup.star_eq_adjugate g
  have hsu2 : g.1 * !![(0 : ℂ), -1; 1, 0] = !![(0 : ℂ), -1; 1, 0] * g.1.map (starRingEnd ℂ) := by
    have h00 := congrFun (congrFun hstar 0) 0; have h01 := congrFun (congrFun hstar 0) 1
    have h10 := congrFun (congrFun hstar 1) 0; have h11 := congrFun (congrFun hstar 1) 1
    simp only [Matrix.star_eq_conjTranspose, conjTranspose_apply, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def] at h00 h01 h10 h11
    ext i j; fin_cases i <;> fin_cases j
    · suffices g.1 0 1 = -(starRingEnd ℂ) (g.1 1 0) by simpa [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h01]; ring
    · suffices -g.1 0 0 = -(starRingEnd ℂ) (g.1 1 1) by simpa [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h11]
    · suffices g.1 1 1 = (starRingEnd ℂ) (g.1 0 0) by simpa [Matrix.mul_apply, Fin.sum_univ_two]
      exact h00.symm
    · suffices -g.1 1 0 = (starRingEnd ℂ) (g.1 0 1) by simpa [Matrix.mul_apply, Fin.sum_univ_two]
      exact h10.symm
  simp only [realStructInv, hmap]
  have h1 := AlgHom.congr_fun (matPolyAction_mul (g : Matrix (Fin 2) (Fin 2) ℂ)
    !![(0 : ℂ), -1; 1, 0]) (MvPolynomial.map (starRingEnd ℂ) p)
  have h2 := AlgHom.congr_fun (matPolyAction_mul !![(0 : ℂ), -1; 1, 0]
    ((g : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ))) (MvPolynomial.map (starRingEnd ℂ) p)
  simp only [AlgHom.coe_comp, Function.comp_apply] at h1 h2; rw [← h1, hsu2, h2]

private def realSpanC (ℓ : ℕ) : Submodule ℂ (MvPolynomial (Fin 2) ℂ) :=
  Submodule.span ℂ (Set.range (realBasis ℓ))

private lemma realBasis_odd (ℓ k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ ℓ) :
    realBasis ℓ ⟨2 * k - 1, by omega⟩ = uBasis ℓ k := by
  simp only [realBasis]; split_ifs <;> first | omega | (congr 1; omega)

private lemma realBasis_even (ℓ k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ ℓ) :
    realBasis ℓ ⟨2 * k, by omega⟩ = vBasis ℓ k := by
  simp only [realBasis]; split_ifs <;> first | omega | (congr 1; omega)

private lemma monom_mem_realSpanC (ℓ m : ℕ) (hm : m ≤ 2 * ℓ) :
    (X (0 : Fin 2) ^ m * X 1 ^ (2 * ℓ - m) : MvPolynomial (Fin 2) ℂ) ∈ realSpanC ℓ := by
  set j : ℤ := (m : ℤ) - ℓ
  have hj : -(ℓ : ℤ) ≤ j ∧ j ≤ (ℓ : ℤ) := ⟨by omega, by omega⟩
  have hpos : (Nat.choose (2 * ℓ) (ℓ - j).toNat : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hw_eq : (X (0 : Fin 2) ^ m * X 1 ^ (2 * ℓ - m) : MvPolynomial (Fin 2) ℂ) =
      ((Nat.choose (2 * ℓ) (ℓ - j).toNat : ℂ))⁻¹ • wBasis ℓ j := by
    rw [← one_smul ℂ (X (0 : Fin 2) ^ m * X 1 ^ (2 * ℓ - m)), ← inv_mul_cancel₀ hpos, mul_smul]
    simp only [wBasis, hj, and_self, ↓reduceIte,
      show ((ℓ : ℤ) + j).toNat = m by omega, show ((ℓ : ℤ) - j).toNat = 2 * ℓ - m by omega]
  rw [hw_eq]; refine Submodule.smul_mem _ _ ?_
  have hI2 : Complex.I * (Complex.I / 2) = -(1 / 2 : ℂ) := by
    linear_combination (1 / 2 : ℂ) * Complex.I_sq
  by_cases hj0 : j = 0
  · rw [hj0, ← vBasis_zero]; exact Submodule.subset_span ⟨⟨0, by omega⟩, by simp [realBasis]⟩
  · by_cases hjpos : 0 < j
    · obtain ⟨k, hk⟩ : ∃ k, k = j.toNat := ⟨_, rfl⟩
      have hk1 : 1 ≤ k := by omega
      have hw : wBasis ℓ j = vBasis ℓ k - Complex.I • uBasis ℓ k := by
        rw [show (k : ℤ) = j by omega]; simp only [uBasis, vBasis, smul_smul, hI2]; module
      rw [hw, ← realBasis_odd ℓ k hk1 (by omega), ← realBasis_even ℓ k hk1 (by omega)]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    · obtain ⟨k, hk⟩ : ∃ k, k = (-j).toNat := ⟨_, rfl⟩
      have hk1 : 1 ≤ k := by omega
      have hI2' : Complex.I * (Complex.I / 2 * (-1 : ℂ) ^ (-j)) =
          -(1 / 2 : ℂ) * (-1 : ℂ) ^ (-j) := by
        linear_combination ((1 / 2 : ℂ) * (-1 : ℂ) ^ (-j)) * Complex.I_sq
      have hw : wBasis ℓ j = ((-1 : ℂ) ^ (k : ℤ)) • (vBasis ℓ k + Complex.I • uBasis ℓ k) := by
        rw [show (k : ℤ) = -j by omega]
        simp only [uBasis, vBasis, neg_neg, smul_add, smul_sub, smul_smul, hI2, hI2']
        rw [show ((-1 : ℂ) ^ (-j)) * ((1 / 2 : ℂ) * (-1 : ℂ) ^ (-j)) = 1 / 2 by
              rw [mul_left_comm, neg_one_zpow_sq, mul_one],
            show ((-1 : ℂ) ^ (-j)) * (-(1 / 2 : ℂ) * (-1 : ℂ) ^ (-j)) = -(1 / 2 : ℂ) by
              rw [mul_left_comm, neg_one_zpow_sq, mul_one]]; module
      rw [hw, ← realBasis_odd ℓ k hk1 (by omega), ← realBasis_even ℓ k hk1 (by omega)]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span ⟨_, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))

private lemma matPolyAction_wBasis_mem_realSpanC (ℓ : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (j : ℤ) :
    matPolyAction M (wBasis ℓ j) ∈ realSpanC ℓ := by
  simp only [wBasis]; split_ifs with hj
  · rw [map_smul, map_mul, map_pow, map_pow]; refine Submodule.smul_mem _ _ ?_
    simp only [matPolyAction, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hc0 : Commute (M 0 0 • X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) (M 1 0 • X 1) :=
      Commute.all _ _
    have hc1 : Commute (M 0 1 • X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) (M 1 1 • X 1) :=
      Commute.all _ _
    rw [hc0.add_pow, hc1.add_pow, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [Finset.mul_sum]; refine Submodule.sum_mem _ fun k hk => ?_
    rw [Finset.mem_range] at hi hk
    have hrew : ((M 0 0 • (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)) ^ i *
          (M 1 0 • X 1) ^ ((ℓ + j).toNat - i) *
          (Nat.choose (ℓ + j).toNat i : MvPolynomial (Fin 2) ℂ)) *
        ((M 0 1 • X 0) ^ k * (M 1 1 • X 1) ^ ((ℓ - j).toNat - k) *
          (Nat.choose (ℓ - j).toNat k : MvPolynomial (Fin 2) ℂ)) =
        (M 0 0 ^ i * M 1 0 ^ ((ℓ + j).toNat - i) * (Nat.choose (ℓ + j).toNat i : ℂ) *
          M 0 1 ^ k * M 1 1 ^ ((ℓ - j).toNat - k) * (Nat.choose (ℓ - j).toNat k : ℂ)) •
          (X 0 ^ (i + k) * X 1 ^ (2 * ℓ - (i + k))) := by
      simp only [smul_eq_C_mul]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, pow_add,
        show 2 * ℓ - (i + k) = ((ℓ + j).toNat - i) + ((ℓ - j).toNat - k) by omega, pow_add]
      simp only [map_mul, map_pow, map_natCast]; ring
    rw [hrew]; exact Submodule.smul_mem _ _ (monom_mem_realSpanC ℓ (i + k) (by omega))
  · exact Submodule.zero_mem _

private lemma matPolyAction_realBasis_mem_realSpanC (ℓ : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (c : Fin (2 * ℓ + 1)) : matPolyAction M (realBasis ℓ c) ∈ realSpanC ℓ := by
  simp only [realBasis]; split_ifs
  · rw [vBasis_zero]; exact matPolyAction_wBasis_mem_realSpanC ℓ M 0
  · simp only [uBasis, map_smul, map_sub]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (matPolyAction_wBasis_mem_realSpanC ℓ M _)
      (Submodule.smul_mem _ _ (matPolyAction_wBasis_mem_realSpanC ℓ M _)))
  · simp only [vBasis, map_smul, map_add]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (matPolyAction_wBasis_mem_realSpanC ℓ M _)
      (Submodule.smul_mem _ _ (matPolyAction_wBasis_mem_realSpanC ℓ M _)))

/-- Matrix representation of $g \in \mathrm{SU}(2)$ on $V_\ell$ in the ordered basis
`realBasis ℓ`. -/
def su2RepMat (ℓ : ℕ) (g : TauCeti.SU2) : Matrix (Fin (2 * ℓ + 1)) (Fin (2 * ℓ + 1)) ℝ :=
  Matrix.of fun r c =>
    realCoord ℓ r (matPolyAction (g : Matrix (Fin 2) (Fin 2) ℂ) (realBasis ℓ c))

theorem matPolyAction_realBasis (ℓ : ℕ) (g : TauCeti.SU2) (c : Fin (2 * ℓ + 1)) :
    matPolyAction (g : Matrix (Fin 2) (Fin 2) ℂ) (realBasis ℓ c) =
      ∑ r : Fin (2 * ℓ + 1), (su2RepMat ℓ g r c : ℂ) • realBasis ℓ r := by
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (matPolyAction_realBasis_mem_realSpanC ℓ (g : Matrix (Fin 2) (Fin 2) ℂ) c)
  have hinv : ((-1 : ℂ) ^ ℓ) • ∑ r : Fin (2 * ℓ + 1), star (z r) • realBasis ℓ r =
      ((-1 : ℂ) ^ ℓ) • ∑ r : Fin (2 * ℓ + 1), z r • realBasis ℓ r := by
    calc ((-1 : ℂ) ^ ℓ) • ∑ r : Fin (2 * ℓ + 1), star (z r) • realBasis ℓ r
        = realStructInv (∑ r : Fin (2 * ℓ + 1), z r • realBasis ℓ r) := by
          rw [realStructInv_sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun r _ => by
            rw [realStructInv_smul, realStructInv_realBasis, smul_comm]
      _ = ((-1 : ℂ) ^ ℓ) • ∑ r : Fin (2 * ℓ + 1), z r • realBasis ℓ r := by
          rw [hz, ← matPolyAction_comm_realStructInv g, realStructInv_realBasis, map_smul]
  have hunit : ((-1 : ℂ) ^ ℓ) * ((-1 : ℂ) ^ ℓ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h2 : ∑ r : Fin (2 * ℓ + 1), star (z r) • realBasis ℓ r =
      ∑ r : Fin (2 * ℓ + 1), z r • realBasis ℓ r := by
    simpa only [smul_smul, hunit, one_smul] using congrArg (fun q => ((-1 : ℂ) ^ ℓ) • q) hinv
  have him : ∑ r : Fin (2 * ℓ + 1), ((z r).im : ℂ) • realBasis ℓ r = 0 := by
    have hdiff : ((2 * Complex.I : ℂ)) •
        ∑ r : Fin (2 * ℓ + 1), ((z r).im : ℂ) • realBasis ℓ r = 0 := by
      rw [Finset.smul_sum]
      simpa only [mul_smul, sub_smul, Finset.sum_sub_distrib, h2, sub_self] using
        (Finset.sum_congr rfl fun r (_ : r ∈ Finset.univ) => by
          congr 1; apply Complex.ext <;> simp; ring :
          ∑ r : Fin (2 * ℓ + 1), ((2 * Complex.I : ℂ) * ((z r).im : ℂ)) • realBasis ℓ r =
            ∑ r : Fin (2 * ℓ + 1), (z r - star (z r)) • realBasis ℓ r)
    exact (smul_eq_zero.mp hdiff).resolve_left
      (mul_ne_zero (OfNat.ofNat_ne_zero 2) Complex.I_ne_zero)
  have hreal : ∀ r : Fin (2 * ℓ + 1), z r = ((z r).re : ℂ) := fun r => by
    have h0 := congrArg (realCoord ℓ r) him
    rw [realCoord_sum, show realCoord ℓ r 0 = 0 by simp [realCoord]] at h0
    apply Complex.ext <;> simp [h0]
  have hsum_eq : matPolyAction (g : Matrix (Fin 2) (Fin 2) ℂ) (realBasis ℓ c) =
      ∑ r : Fin (2 * ℓ + 1), ((z r).re : ℂ) • realBasis ℓ r := by
    rw [← hz]; exact Finset.sum_congr rfl fun r _ => by conv_lhs => rw [hreal r]
  rw [hsum_eq]
  exact Finset.sum_congr rfl fun r _ => by rw [su2RepMat, Matrix.of_apply, hsum_eq, realCoord_sum]

theorem su2RepMat_one (ℓ : ℕ) : su2RepMat ℓ 1 = 1 := by
  ext r c; simp [su2RepMat, matPolyAction_one, realCoord_realBasis, Matrix.one_apply]

theorem su2RepMat_mul (ℓ : ℕ) (g₁ g₂ : TauCeti.SU2) :
    su2RepMat ℓ (g₁ * g₂) = su2RepMat ℓ g₁ * su2RepMat ℓ g₂ := by
  ext r c
  have h1 := AlgHom.congr_fun
    (matPolyAction_mul (g₁ : Matrix (Fin 2) (Fin 2) ℂ) (g₂ : Matrix (Fin 2) (Fin 2) ℂ))
    (realBasis ℓ c)
  simp only [AlgHom.coe_comp, Function.comp_apply] at h1
  have hact : matPolyAction ((g₁ * g₂ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) (realBasis ℓ c) =
      ∑ k : Fin (2 * ℓ + 1), (su2RepMat ℓ g₂ k c : ℂ) •
        ∑ s : Fin (2 * ℓ + 1), (su2RepMat ℓ g₁ s k : ℂ) • realBasis ℓ s := by
    rw [Submonoid.coe_mul, h1, matPolyAction_realBasis ℓ g₂ c, map_sum]
    simp_rw [map_smul, matPolyAction_realBasis ℓ g₁]
  simp only [su2RepMat, Matrix.of_apply, Matrix.mul_apply, hact]
  exact realCoord_sum_comb ℓ r (su2RepMat ℓ g₁) (fun x => su2RepMat ℓ g₂ x c)

/-- Real $(2\ell + 1)$-dimensional matrix representation of $\mathrm{SU}(2)$ on $V_\ell$. -/
def su2RealRepMat (ℓ : ℕ) : TauCeti.SU2 →* GL (Fin (2 * ℓ + 1)) ℝ where
  toFun g :=
    { val := su2RepMat ℓ g, inv := su2RepMat ℓ g⁻¹
      val_inv := by rw [← su2RepMat_mul, mul_inv_cancel, su2RepMat_one]
      inv_val := by rw [← su2RepMat_mul, inv_mul_cancel, su2RepMat_one] }
  map_one' := Units.ext (su2RepMat_one ℓ)
  map_mul' g₁ g₂ := Units.ext (su2RepMat_mul ℓ g₁ g₂)

private lemma su2RealRepMat_eq_one_of_mem_ker (ℓ : ℕ) (g : TauCeti.SU2)
    (hg : g ∈ TauCeti.SU2.toSO3.ker) : su2RealRepMat ℓ g = 1 := by
  have hneg_X (i : Fin 2) : matPolyAction (-1) (X i) = -X i := by
    fin_cases i <;> simp [matPolyAction]
  have hneg_w (j : ℤ) : matPolyAction (-1) (wBasis ℓ j) = wBasis ℓ j := by
    simp only [wBasis]; split_ifs with hj
    · rw [map_smul, map_mul, map_pow, map_pow, hneg_X 0, hneg_X 1,
        ← neg_one_smul ℂ (X 0), ← neg_one_smul ℂ (X 1), smul_pow, smul_pow,
        smul_mul_smul_comm, smul_smul, ← pow_add,
        show ((ℓ : ℤ) + j).toNat + ((ℓ : ℤ) - j).toNat = 2 * ℓ by omega,
        pow_mul, neg_one_sq, one_pow, mul_one]
    · simp
  apply Units.ext; ext r c
  rcases (TauCeti.SU2.toSO3_eq_one_iff g).mp (MonoidHom.mem_ker.mp hg) with hpos | hneg
  · simp [su2RealRepMat, su2RepMat, hpos, matPolyAction_one, realCoord_realBasis, Matrix.one_apply]
  · have hact : matPolyAction (-1) (realBasis ℓ c) = realBasis ℓ c := by
      simp only [realBasis]; split_ifs
      · rw [vBasis_zero]; exact hneg_w 0
      all_goals simp [uBasis, vBasis, hneg_w]
    simp only [su2RealRepMat, MonoidHom.coe_mk, OneHom.coe_mk, su2RepMat, Matrix.of_apply, hneg,
      hact, realCoord_realBasis, Units.val_one, Matrix.one_apply]

/-- The $(2\ell + 1)$-dimensional irreducible real representation $\rho_\ell : \mathrm{SO}(3) \to
\mathrm{GL}_{2\ell+1}(\mathbb{R})$ descended along the double cover
`TauCeti.SU2.quotientKerToSO3 : SU(2) ⧸ toSO3.ker ≃ₜ* SO(3)`. -/
def rhoSO3 (ℓ : ℕ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ →* GL (Fin (2 * ℓ + 1)) ℝ :=
  (QuotientGroup.lift TauCeti.SU2.toSO3.ker (su2RealRepMat ℓ)
    (su2RealRepMat_eq_one_of_mem_ker ℓ)).comp TauCeti.SU2.quotientKerToSO3.symm.toMonoidHom

theorem rhoSO3_toSO3 (ℓ : ℕ) (g : TauCeti.SU2) :
    rhoSO3 ℓ (TauCeti.SU2.toSO3 g) = su2RealRepMat ℓ g := by
  have hsymm : TauCeti.SU2.quotientKerToSO3.symm (TauCeti.SU2.toSO3 g) =
      (g : TauCeti.SU2 ⧸ TauCeti.SU2.toSO3.ker) := by
    rw [← TauCeti.SU2.quotientKerToSO3_mk, ContinuousMulEquiv.symm_apply_apply]
  simpa [rhoSO3] using (congrArg _ hsymm).trans (QuotientGroup.lift_mk _ _ _)

private lemma hasDerivAt_coeff_matPolyAction {M : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hM0 : M 0 = 1) (hM : HasDerivAt M A 0)
    (p : MvPolynomial (Fin 2) ℂ) (μ : Fin 2 →₀ ℕ) :
    HasDerivAt (fun t : ℝ => (matPolyAction (M t) p).coeff μ) ((sl2Deriv A p).coeff μ) 0 := by
  have hentry (i j : Fin 2) : HasDerivAt (fun t : ℝ => M t i j) (A i j) 0 :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j
  have hX (i : Fin 2) (ν : Fin 2 →₀ ℕ) :
      HasDerivAt (fun t : ℝ => (matPolyAction (M t) (X i)).coeff ν)
        ((sl2Deriv A (X i)).coeff ν) 0 := by
    fin_cases i <;>
      (simp only [matPolyAction, sl2Deriv, aeval_X, mkDerivation_X]
       exact ((hentry _ _).mul_const _).add ((hentry _ _).mul_const _))
  revert μ; induction p using MvPolynomial.induction_on with
  | C c => intro μ; simpa [matPolyAction] using hasDerivAt_const (0 : ℝ) ((C c).coeff μ)
  | add p q ihp ihq =>
    intro μ; simp only [map_add, AddMonoidAlgebra.coeff_add]; exact (ihp μ).add (ihq μ)
  | mul_X p i ih =>
    intro μ
    have hsum0 := HasDerivAt.sum fun (x : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ))
      (_ : x ∈ Finset.antidiagonal μ) => (ih x.1).mul (hX i x.2)
    have h0 : matPolyAction (M 0) = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := hM0 ▸ matPolyAction_one
    simp only [h0, AlgHom.coe_id, id_eq] at hsum0
    convert hsum0 using 1
    · funext t; simp [map_mul, coeff_mul]
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (X i) (sl2Deriv A p),
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul, coeff_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => add_comm _ _

/-- Derivative of the $\mathrm{SU}(2)$ representation matrix at $t = 0$ along $\exp(t\Xi_\alpha)$
equals $d\rho_\ell(\xi_\alpha)$. -/
theorem hasDerivAt_su2RealRepMat_su2Exp (ℓ : ℕ) (α : Fin 3) :
    HasDerivAt (fun t : ℝ => (su2RealRepMat ℓ (su2Exp α t) :
      Matrix (Fin (2 * ℓ + 1)) (Fin (2 * ℓ + 1)) ℝ)) (dRhoMat ℓ α) 0 := by
  set A := TauCeti.SU2.toMatrix (su2Xi α)
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t => NormedSpace.exp (t • A)
  have hM : HasDerivAt M A 0 := by simpa [M] using hasDerivAt_exp_smul_const A (0 : ℝ)
  refine hasDerivAt_pi.2 fun r => hasDerivAt_pi.2 fun c => ?_
  rw [dRhoMat_entry_eq_realCoord]
  have hc := hasDerivAt_coeff_matPolyAction (by simp [M]) hM (realBasis ℓ c) (basisMonom ℓ r)
  simp only [su2RealRepMat, MonoidHom.coe_mk, OneHom.coe_mk, su2RepMat, Matrix.of_apply, su2Exp,
    realCoord]
  split_ifs <;> first
    | exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hc).const_mul _
    | exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hc).const_mul _

/-- Derivative of $\rho_\ell(\exp(t\xi_\alpha))$ at $t = 0$ equals $d\rho_\ell(\xi_\alpha)$. -/
theorem hasDerivAt_rhoSO3_so3Exp (ℓ : ℕ) (α : Fin 3) :
    HasDerivAt (fun t : ℝ => (rhoSO3 ℓ (so3Exp α t) :
      Matrix (Fin (2 * ℓ + 1)) (Fin (2 * ℓ + 1)) ℝ)) (dRhoMat ℓ α) 0 := by
  convert hasDerivAt_su2RealRepMat_su2Exp ℓ α using 2 with t; rw [← toSO3_su2Exp α t, rhoSO3_toSO3]

end

end Papers.arxiv_2609_24777
