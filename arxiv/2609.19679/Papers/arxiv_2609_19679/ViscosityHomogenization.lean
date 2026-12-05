module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Y. Zhong, "Contact Large Deviations of
   Stochastic Vector Bundles", arXiv:2609.19679 (v1), https://arxiv.org/abs/2609.19679. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Viscosity.StationaryHJExt
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2609_19679.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient

/-!
# Viscosity Ergodic Homogenization for the Tilted HJB Operator

Formalization of the viscosity-solution PDE backbone for Proposition 5 (`\label{prop:var-mu}`,
`\label{eq:lambda-var}`) of *Contact Large Deviations of Stochastic Vector Bundles*
(`arXiv:2609.19679v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Operators & test classes**: `IsUnitPeriodic`, `PerC1`, `BoundedC1`, `quadHamiltonian`,
  `discountedTiltedHJBF`, `ergodicTiltedHJBF`, `periodic_exists_isMaxOn_isMinOn`.
- **A priori Lipschitz regularity**: `lipschitzWith_of_viscosity_subsolution_coercive`.
- **Comparison principle**: `discounted_hjb_comparison_periodic`.
- **Discounted viscosity well-posedness (Perron)**: `existsUnique_discounted_tiltedHJB_viscosity`.
- **Lions–Papanicolaou–Varadhan ergodic homogenization & vanishing discount**:
  `exists_ergodic_tiltedHJB_viscosity_and_vanishing_discount`.

The viscosity inf-sup variational formula (`sInf_sSup_tiltedHJBOperator_eq_of_viscosity`) and
non-vacuous irreversible witness (`periodicIrreversibleWitness_prop5`) are proved in
`Papers.«arxiv-2609.19679».ViscosityInfSup`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_19679

open Filter Topology Set Real InnerProductSpace Viscosity TauCeti.PDE
open scoped ENNReal NNReal Matrix

/-! ### Stationary HJB operators and test-function classes -/

section Definitions

/-- Coordinatewise `1`-periodicity on `EuclideanSpace ℝ ι`: `f(y + eᵢ) = f(y)` for all `i`. -/
def IsUnitPeriodic {ι α : Type*} [DecidableEq ι] (f : EuclideanSpace ℝ ι → α) : Prop :=
  ∀ (y : EuclideanSpace ℝ ι) (i : ι), f (y + EuclideanSpace.single i 1) = f y

@[simp] theorem isUnitPeriodic_iff {ι α : Type*} [DecidableEq ι] {f : EuclideanSpace ℝ ι → α} :
    IsUnitPeriodic f ↔ ∀ (y : EuclideanSpace ℝ ι) (i : ι),
      f (y + EuclideanSpace.single i 1) = f y := by rfl

/-- The set `PerC1 ι` of `ℤ^ι`-periodic `C¹` scalar functions on `EuclideanSpace ℝ ι`. -/
def PerC1 (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (EuclideanSpace ℝ ι → ℝ) :=
  {W | ContDiff ℝ 1 W ∧ IsUnitPeriodic W}

@[simp] theorem mem_PerC1_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : EuclideanSpace ℝ ι → ℝ} : W ∈ PerC1 ι ↔ ContDiff ℝ 1 W ∧ IsUnitPeriodic W := by rfl

/-- Bounded $C^1$ scalar test functions on `EuclideanSpace ℝ ι` (not required to be periodic). -/
def BoundedC1 (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι → ℝ) :=
  {W | ContDiff ℝ 1 W ∧ ∃ C : ℝ, ∀ y, |W y| ≤ C}

@[simp] theorem mem_BoundedC1_iff {ι : Type*} [Fintype ι]
    {W : EuclideanSpace ℝ ι → ℝ} :
    W ∈ BoundedC1 ι ↔ ContDiff ℝ 1 W ∧ ∃ C : ℝ, ∀ y, |W y| ≤ C := by rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Abstract quadratic Hamiltonian
$H(y, p) = f(y) + \langle v(y), p\rangle + \frac{1}{2}\langle p, A(y) p\rangle$. -/
def quadHamiltonian (f : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (y p : EuclideanSpace ℝ ι) : ℝ :=
  f y + ⟪v y, p⟫_ℝ + (1 / 2 : ℝ) * ⟪p, (A y).toEuclideanLin p⟫_ℝ

theorem quadHamiltonian_def (f : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ) :
    quadHamiltonian f v A =
      fun y p ↦ f y + ⟪v y, p⟫_ℝ + (1 / 2 : ℝ) * ⟪p, (A y).toEuclideanLin p⟫_ℝ := by rfl

@[simp] theorem quadHamiltonian_apply (f : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (y p : EuclideanSpace ℝ ι) :
    quadHamiltonian f v A y p =
      f y + ⟪v y, p⟫_ℝ + (1 / 2 : ℝ) * ⟪p, (A y).toEuclideanLin p⟫_ℝ := by rfl

/-- First-order PDE operator for the discounted tilted HJB equation
$\delta W_\delta(y) + H_q^{\mathrm{stat}}(y, \nabla W_\delta(y)) = 0$. -/
def discountedTiltedHJBF (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (q δ : ℝ) : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → ℝ :=
  fun p ↦ δ * p.2.1 + statTiltedPotential γ₀ ρ₀ ρ v A q p.1 p.2.2

theorem discountedTiltedHJBF_def (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (q δ : ℝ) : discountedTiltedHJBF γ₀ ρ₀ ρ v A q δ =
      fun p ↦ δ * p.2.1 + statTiltedPotential γ₀ ρ₀ ρ v A q p.1 p.2.2 := by rfl

@[simp] theorem discountedTiltedHJBF_apply (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (q δ : ℝ) (y : EuclideanSpace ℝ ι) (s : ℝ) (p : EuclideanSpace ℝ ι) :
    discountedTiltedHJBF γ₀ ρ₀ ρ v A q δ (y, s, p) =
      δ * s + statTiltedPotential γ₀ ρ₀ ρ v A q y p := by rfl

/-- First-order PDE operator for the ergodic tilted HJB cell problem
$H_q^{\mathrm{stat}}(y, \nabla W_q(y)) - \mu = 0$. -/
def ergodicTiltedHJBF (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (q μ : ℝ) : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → ℝ :=
  fun p ↦ statTiltedPotential γ₀ ρ₀ ρ v A q p.1 p.2.2 - μ

theorem ergodicTiltedHJBF_def (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (q μ : ℝ) : ergodicTiltedHJBF γ₀ ρ₀ ρ v A q μ =
      fun p ↦ statTiltedPotential γ₀ ρ₀ ρ v A q p.1 p.2.2 - μ := by rfl

@[simp] theorem ergodicTiltedHJBF_apply (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (q μ : ℝ) (y : EuclideanSpace ℝ ι) (s : ℝ) (p : EuclideanSpace ℝ ι) :
    ergodicTiltedHJBF γ₀ ρ₀ ρ v A q μ (y, s, p) =
      statTiltedPotential γ₀ ρ₀ ρ v A q y p - μ := by rfl

end Definitions

/-! ### Auxiliary lattice-periodicity, calculus, and quadratic-Hamiltonian helpers -/

private abbrev Euc (ι : Type*) := EuclideanSpace ℝ ι
private abbrev e₁ {ι : Type*} [DecidableEq ι] (i : ι) : Euc ι := EuclideanSpace.single i 1
private abbrev toCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    Euc ι →L[ℝ] Euc ι := Matrix.toEuclideanCLM (𝕜 := ℝ) M
private abbrev SubSol {ι : Type*} [Fintype ι] :=
  IsFirstOrderViscositySubsolutionOn (E := Euc ι) Set.univ
private abbrev SupSol {ι : Type*} [Fintype ι] :=
  IsFirstOrderViscositySupersolutionOn (E := Euc ι) Set.univ
private abbrev Sol {ι : Type*} [Fintype ι] :=
  IsFirstOrderViscositySolutionOn (E := Euc ι) Set.univ
private abbrev discF {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Euc ι → ℝ) (v : Euc ι → Euc ι)
    (A : Euc ι → Matrix ι ι ℝ) (δ : ℝ) : Euc ι × ℝ × Euc ι → ℝ :=
  fun q ↦ δ * q.2.1 + quadHamiltonian f v A q.1 q.2.2
private abbrev ergF {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Euc ι → ℝ) (v : Euc ι → Euc ι)
    (A : Euc ι → Matrix ι ι ℝ) (μ : ℝ) : Euc ι × ℝ × Euc ι → ℝ :=
  fun q ↦ quadHamiltonian f v A q.1 q.2.2 - μ

private def unitCube (ι : Type*) : Set (Euc ι) :=
  (EuclideanSpace.equiv ι ℝ).symm '' Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

section HelpersLattice

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isUnitPeriodic_add_zsmul {α : Type*} {f : Euc ι → α} (hf : IsUnitPeriodic f)
    (y : Euc ι) (k : ι → ℤ) : f (y + ∑ i : ι, (k i : ℝ) • e₁ i) = f y := by
  have hb : ∀ (i : ι) (w : Euc ι), f (w - e₁ i) = f w :=
    fun i w ↦ (hf (w - e₁ i) i).symm.trans (by rw [sub_add_cancel])
  have hsingle : ∀ (i : ι) (n : ℤ) (z : Euc ι), f (z + (n : ℝ) • e₁ i) = f z := fun i n z ↦ by
    induction n generalizing z with
    | zero => simp
    | succ m ih => push_cast; rw [add_smul, one_smul, ← add_assoc, hf _ i]; simpa using ih z
    | pred m ih => push_cast; rw [sub_smul, one_smul, ← add_sub_assoc, hb i]; simpa using ih z
  have hfin : ∀ (s : Finset ι) (z : Euc ι), f (z + ∑ i ∈ s, (k i : ℝ) • e₁ i) = f z := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => intro z; simp
    | @insert a s ha ih => intro z; rw [Finset.sum_insert ha, ← add_assoc, ih, hsingle]
  exact hfin Finset.univ y

private lemma isUnitPeriodic_sub_zsmul {α : Type*} {f : Euc ι → α} (hf : IsUnitPeriodic f)
    (y : Euc ι) (k : ι → ℤ) : f (y - ∑ i : ι, (k i : ℝ) • e₁ i) = f y := by
  simpa [sub_eq_add_neg, Finset.sum_neg_distrib] using
    isUnitPeriodic_add_zsmul hf y (fun i ↦ -k i)

private lemma sum_zsmul_single_apply (k : ι → ℤ) (j : ι) :
    (∑ i : ι, (k i : ℝ) • e₁ i) j = (k j : ℝ) := by
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

omit [Fintype ι] [DecidableEq ι] in
private lemma isCompact_unitCube : IsCompact (unitCube ι) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (EuclideanSpace.equiv ι ℝ).symm.continuous

omit [Fintype ι] [DecidableEq ι] in
private lemma zero_mem_unitCube : (0 : Euc ι) ∈ unitCube ι :=
  ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, by ext i; simp [EuclideanSpace.equiv]⟩

private def fractVec (y : Euc ι) : Euc ι := (EuclideanSpace.equiv ι ℝ).symm fun i ↦ Int.fract (y i)

omit [Fintype ι] [DecidableEq ι] in
private lemma fractVec_mem_unitCube (y : Euc ι) : fractVec y ∈ unitCube ι :=
  ⟨fun i ↦ Int.fract (y i), fun i _ ↦ ⟨Int.fract_nonneg (y i), (Int.fract_lt_one (y i)).le⟩, rfl⟩

private lemma eq_fractVec_add_floor (y : Euc ι) :
    y = fractVec y + ∑ i : ι, (⌊y i⌋ : ℝ) • e₁ i := by
  ext j; simp only [PiLp.add_apply, sum_zsmul_single_apply, fractVec, EuclideanSpace.equiv]
  exact (Int.fract_add_floor (y j)).symm

end HelpersLattice

section HelpersGeneral

/-- Every continuous `ℤ^ι`-periodic scalar function attains a global maximum and global minimum on
`EuclideanSpace ℝ ι`, proved from compactness of `[0, 1]^ι` (`\label{prop:var-mu}`). -/
theorem periodic_exists_isMaxOn_isMinOn {ι : Type*} [DecidableEq ι] [Finite ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf_cont : Continuous f) (hf_per : IsUnitPeriodic f) :
    (∃ y_max, IsMaxOn f Set.univ y_max) ∧
      (∃ y_min, IsMinOn f Set.univ y_min) ∧
      BddAbove (Set.range f) ∧ BddBelow (Set.range f) := by
  cases nonempty_fintype ι
  obtain ⟨ym, _, hym⟩ :=
    isCompact_unitCube.exists_isMaxOn ⟨0, zero_mem_unitCube⟩ hf_cont.continuousOn
  obtain ⟨yn, _, hyn⟩ :=
    isCompact_unitCube.exists_isMinOn ⟨0, zero_mem_unitCube⟩ hf_cont.continuousOn
  have hmax : IsMaxOn f Set.univ ym := fun y _ ↦ by
    change f y ≤ f ym; conv_lhs => rw [eq_fractVec_add_floor y]
    rw [isUnitPeriodic_add_zsmul hf_per]; exact hym (fractVec_mem_unitCube y)
  have hmin : IsMinOn f Set.univ yn := fun y _ ↦ by
    change f yn ≤ f y; conv_rhs => rw [eq_fractVec_add_floor y]
    rw [isUnitPeriodic_add_zsmul hf_per]; exact hyn (fractVec_mem_unitCube y)
  exact ⟨⟨ym, hmax⟩, ⟨yn, hmin⟩, ⟨f ym, by rintro _ ⟨y, rfl⟩; exact hmax (mem_univ y)⟩,
    ⟨f yn, by rintro _ ⟨y, rfl⟩; exact hmin (mem_univ y)⟩⟩

/-- Any continuous `ℤ^ι`-periodic function into a seminormed group has globally bounded norm. -/
theorem isUnitPeriodic_bounded_norm {ι F : Type*} [Finite ι] [DecidableEq ι]
    [SeminormedAddCommGroup F] {f : EuclideanSpace ℝ ι → F} (hf_cont : Continuous f)
    (hf_per : IsUnitPeriodic f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖f y‖ ≤ M := by
  obtain ⟨⟨ym, hym⟩, _⟩ :=
    periodic_exists_isMaxOn_isMinOn hf_cont.norm fun y i ↦ congrArg norm (hf_per y i)
  exact ⟨‖f ym‖, norm_nonneg _, fun y ↦ hym (mem_univ y)⟩

/-- Any continuous `ℤ^ι`-periodic scalar function has globally bounded absolute value. -/
theorem isUnitPeriodic_bounded_abs {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf_cont : Continuous f) (hf_per : IsUnitPeriodic f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |f y| ≤ M := by
  simpa only [Real.norm_eq_abs] using isUnitPeriodic_bounded_norm hf_cont hf_per

/-- The inverse Riesz map sends `innerSL ℝ x` back to `x`. -/
theorem toDual_symm_innerSL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) : (toDual ℝ E).symm (innerSL ℝ x) = x :=
  ext_inner_right ℝ fun v ↦ by simp [toDual_symm_apply]

private lemma gradient_const_fun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) (x : E) : gradient (fun _ : E ↦ c) x = 0 := by
  rw [gradient, show (fun _ : E ↦ c) = Function.const E c from rfl, fderiv_const]; simp

private lemma gradient_add_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ} {x : E} (hφ : DifferentiableAt ℝ φ x) (c : ℝ) :
    gradient (fun z ↦ φ z + c) x = gradient φ x := by
  rw [gradient, gradient, (hφ.hasFDerivAt.add_const c).fderiv]

/-- If `0 ≤ a` and `√a < b`, then `a < b ^ 2`. -/
theorem sq_lt_of_sqrt_lt {a b : ℝ} (ha : 0 ≤ a) (h : √a < b) : a < b ^ 2 := by
  have h1 : (√a) ^ 2 < b ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg a]) h
  rwa [Real.sq_sqrt ha] at h1

/-- Fréchet derivative of the regularized Euclidean distance `y ↦ √(‖y - x₀‖² + η²)`. -/
theorem hasFDerivAt_sqrt_norm_sq_add {ι : Type*} [Fintype ι] (x₀ x : EuclideanSpace ℝ ι) {η : ℝ}
    (hη : 0 < η) : HasFDerivAt (fun y ↦ √(‖y - x₀‖ ^ 2 + η ^ 2))
      ((√(‖x - x₀‖ ^ 2 + η ^ 2))⁻¹ • innerSL ℝ (x - x₀)) x := by
  have hpos : 0 < ‖x - x₀‖ ^ 2 + η ^ 2 := by positivity
  refine ((Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x
    ((TauCeti.hasFDerivAt_norm_sq_sub x₀ x).add_const (η ^ 2))).congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hsq : √(‖x - x₀‖ ^ 2 + η ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'; field_simp [hsq]

/-- Smoothness (`C¹`) of the regularized Euclidean distance `y ↦ √(‖y - x₀‖² + η²)`. -/
theorem contDiff_sqrt_norm_sq_add {ι : Type*} [Fintype ι] (x₀ : EuclideanSpace ℝ ι) {η : ℝ}
    (hη : 0 < η) : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ ι ↦ √(‖y - x₀‖ ^ 2 + η ^ 2)) :=
  (((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const).sqrt fun _ ↦ by positivity

/-- Directional difference quotients along step size `1 / (n + 1)` converge to `L u`. -/
theorem tendsto_dir_slope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f L x) (u : E) :
    Tendsto (fun n : ℕ ↦ (f (x + (1 / (n + 1 : ℝ)) • u) - f x) / (1 / (n + 1 : ℝ)))
      atTop (𝓝 (L u)) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ f (x + t • u)) (L u) 0 := by
    have hg : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
    have hf' : HasFDerivAt f L (x + (0 : ℝ) • u) := by simpa using hf
    change HasDerivAt (f ∘ fun t : ℝ ↦ x + t • u) (L u) 0; simpa using hf'.comp_hasDerivAt 0 hg
  refine ((hasDerivAt_iff_tendsto_slope_zero.mp h1).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n ↦ ne_of_gt (by positivity)))).congr fun n ↦ ?_
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div]

end HelpersGeneral

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma lipschitzWith_of_contDiff_one_periodic {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Euc ι → F} (hf_c1 : ContDiff ℝ 1 f) (hf_per : IsUnitPeriodic f) :
    ∃ C : ℝ≥0, LipschitzWith C f := by
  have hfd_per : IsUnitPeriodic (fderiv ℝ f) := fun y i ↦ by
    rw [← fderiv_comp_add_right (𝕜 := ℝ) (e₁ i) (f := f) (x := y),
      show (fun z ↦ f (z + e₁ i)) = f from funext fun z ↦ hf_per z i]
  obtain ⟨M, hM0, hM⟩ := isUnitPeriodic_bounded_norm (hf_c1.continuous_fderiv one_ne_zero) hfd_per
  exact ⟨⟨M, hM0⟩, lipschitzWith_of_nnNorm_fderiv_le (hf_c1.differentiable one_ne_zero)
    fun y ↦ by exact_mod_cast hM y⟩

/-- Coercive momentum bound from an upper bound on the quadratic Hamiltonian. -/
theorem norm_le_of_quadHamiltonian_le {f : EuclideanSpace ℝ ι → ℝ}
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {M_f M_v c₀ M_H : ℝ} (hc₀ : 0 < c₀) (hf : ∀ y, |f y| ≤ M_f) (hv : ∀ y, ‖v y‖ ≤ M_v)
    (hA : ∀ y p, c₀ * ‖p‖ ^ 2 ≤ ⟪p, (A y).toEuclideanLin p⟫_ℝ)
    {y p : EuclideanSpace ℝ ι} (hH : quadHamiltonian f v A y p ≤ M_H) :
    ‖p‖ ≤ √(max 0 (4 * (M_H + M_f + M_v ^ 2 / c₀) / c₀)) := by
  have := (abs_le.mp (hf y)).1
  have : -(M_v * ‖p‖) ≤ ⟪v y, p⟫_ℝ := by
    linarith [(abs_le.mp ((abs_real_inner_le_norm (v y) p).trans
      (mul_le_mul_of_nonneg_right (hv y) (norm_nonneg p)))).1]
  have : -M_f - M_v * ‖p‖ + (c₀ / 2) * ‖p‖ ^ 2 ≤ M_H := by
    rw [quadHamiltonian_apply] at hH; linarith [hA y p]
  have : M_v * ‖p‖ ≤ (c₀ / 4) * ‖p‖ ^ 2 + M_v ^ 2 / c₀ := by
    nlinarith [sq_nonneg (c₀ * ‖p‖ - 2 * M_v), div_mul_cancel₀ (M_v ^ 2) hc₀.ne']
  have hsq : ‖p‖ ^ 2 ≤ 4 * (M_H + M_f + M_v ^ 2 / c₀) / c₀ := by rw [le_div_iff₀ hc₀]; linarith
  exact (Real.sqrt_sq (norm_nonneg p)).symm.trans_le
    (Real.sqrt_le_sqrt (hsq.trans (le_max_right _ _)))

/-- Spatial Lipschitz increment estimate for the quadratic Hamiltonian at fixed momentum `p`. -/
theorem quadHamiltonian_sub_le {f : EuclideanSpace ℝ ι → ℝ}
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {C_f C_v C_A : ℝ≥0} (hf : LipschitzWith C_f f) (hv : LipschitzWith C_v v)
    (hA : LipschitzWith C_A fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A y))
    (x y p : EuclideanSpace ℝ ι) :
    quadHamiltonian f v A y p - quadHamiltonian f v A x p ≤
      ((C_f : ℝ) + (C_v : ℝ) * ‖p‖ + (1 / 2 : ℝ) * (C_A : ℝ) * ‖p‖ ^ 2) * ‖y - x‖ := by
  have h1 : f y - f x ≤ (C_f : ℝ) * ‖y - x‖ := by
    have h := hf.dist_le_mul y x; rw [Real.dist_eq,
      dist_eq_norm] at h; exact (le_abs_self _).trans h
  have h2 : ⟪v y, p⟫_ℝ - ⟪v x, p⟫_ℝ ≤ (C_v : ℝ) * ‖p‖ * ‖y - x‖ := by
    rw [← inner_sub_left]; have h := hv.dist_le_mul y x; rw [dist_eq_norm, dist_eq_norm] at h
    calc ⟪v y - v x, p⟫_ℝ ≤ ((C_v : ℝ) * ‖y - x‖) * ‖p‖ :=
          (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg p))
      _ = (C_v : ℝ) * ‖p‖ * ‖y - x‖ := by ring
  have h3 : ⟪p, (A y).toEuclideanLin p⟫_ℝ - ⟪p, (A x).toEuclideanLin p⟫_ℝ ≤
      (C_A : ℝ) * ‖p‖ ^ 2 * ‖y - x‖ := by
    have h := hA.dist_le_mul y x; rw [dist_eq_norm, dist_eq_norm] at h
    rw [← inner_sub_right, show (A y).toEuclideanLin p - (A x).toEuclideanLin p =
      (toCLM (A y) - toCLM (A x)) p by simp [toCLM, Matrix.toEuclideanCLM_apply]]
    calc ⟪p, (toCLM (A y) - toCLM (A x)) p⟫_ℝ ≤ ‖p‖ * (‖toCLM (A y) - toCLM (A x)‖ * ‖p‖) :=
          (real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ p) (norm_nonneg p))
      _ ≤ ‖p‖ * (((C_A : ℝ) * ‖y - x‖) * ‖p‖) := by gcongr
      _ = (C_A : ℝ) * ‖p‖ ^ 2 * ‖y - x‖ := by ring
  simp only [quadHamiltonian_apply]; linarith

/-- Momentum perturbation bound for the quadratic Hamiltonian at fixed state `y`. -/
theorem quadHamiltonian_momentum_diff_le {f : EuclideanSpace ℝ ι → ℝ}
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {M_v M_A : ℝ} (hv : ∀ y, ‖v y‖ ≤ M_v)
    (hA : ∀ y, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A y)‖ ≤ M_A) (y p e : EuclideanSpace ℝ ι) :
    quadHamiltonian f v A y (p + e) - quadHamiltonian f v A y p ≤
      (M_v + M_A * ‖p‖) * ‖e‖ + (1 / 2 : ℝ) * M_A * ‖e‖ ^ 2 := by
  have h1 : ⟪v y, e⟫_ℝ ≤ M_v * ‖e‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hv y) (norm_nonneg e))
  have h2 : ∀ a b : Euc ι, ⟪a, (A y).toEuclideanLin b⟫_ℝ ≤ M_A * ‖a‖ * ‖b‖ := fun a b ↦ by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
    calc ⟪a, toCLM (A y) b⟫_ℝ ≤ ‖a‖ * (‖toCLM (A y)‖ * ‖b‖) := (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ b) (norm_nonneg a))
      _ ≤ ‖a‖ * (M_A * ‖b‖) := by gcongr; exact hA y
      _ = M_A * ‖a‖ * ‖b‖ := by ring
  rw [show quadHamiltonian f v A y (p + e) - quadHamiltonian f v A y p =
    ⟪v y, e⟫_ℝ + (1 / 2 : ℝ) * ⟪e, (A y).toEuclideanLin p⟫_ℝ +
      (1 / 2 : ℝ) * ⟪p, (A y).toEuclideanLin e⟫_ℝ + (1 / 2 : ℝ) * ⟪e, (A y).toEuclideanLin e⟫_ℝ by
    simp only [quadHamiltonian_apply, inner_add_right, inner_add_left, map_add]; ring]
  nlinarith [h1, h2 e p, h2 p e, h2 e e]

/-- Joint continuity of `(y, s, p) ↦ δ * s + quadHamiltonian f v A y p`. -/
theorem continuous_quadHamiltonian_triple {f : EuclideanSpace ℝ ι → ℝ}
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hf : Continuous f) (hv : Continuous v)
    (hA : Continuous fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A y)) (δ : ℝ) :
    Continuous (fun q : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι ↦
      δ * q.2.1 + quadHamiltonian f v A q.1 q.2.2) := by
  rw [show (fun q : Euc ι × ℝ × Euc ι ↦ δ * q.2.1 + quadHamiltonian f v A q.1 q.2.2) =
    fun q ↦ δ * q.2.1 + (f q.1 + ⟪v q.1, q.2.2⟫_ℝ +
      (1 / 2 : ℝ) * ⟪q.2.2, toCLM (A q.1) q.2.2⟫_ℝ) from
      funext fun q ↦ by simp [quadHamiltonian_apply, toCLM, Matrix.toEuclideanCLM_apply]]
  exact (continuous_const.mul (continuous_fst.comp continuous_snd)).add
    (((hf.comp continuous_fst).add
      ((hv.comp continuous_fst).inner (continuous_snd.comp continuous_snd))).add
        (continuous_const.mul ((continuous_snd.comp continuous_snd).inner
          ((hA.comp continuous_fst).clm_apply (continuous_snd.comp continuous_snd)))))

private def nearShift (x₀ y : Euc ι) : ι → ℤ := fun i ↦ ⌊y i - x₀ i + 1 / 2⌋
private def nearRem (x₀ y : Euc ι) : Euc ι := y - ∑ i : ι, (nearShift x₀ y i : ℝ) • e₁ i

private lemma nearRem_apply (x₀ y : Euc ι) (j : ι) :
    nearRem x₀ y j = y j - (nearShift x₀ y j : ℝ) := by
  simp only [nearRem, PiLp.sub_apply, sum_zsmul_single_apply]

private lemma nearRem_self (x₀ : Euc ι) : nearRem x₀ x₀ = x₀ := by
  ext j; have hfl : (⌊(1 / 2 : ℝ)⌋ : ℤ) = 0 := Int.floor_eq_iff.mpr (by norm_num)
  simp only [nearRem_apply, nearShift, sub_self, zero_add, hfl, Int.cast_zero, sub_zero]

private lemma nearRem_periodic (x₀ : Euc ι) : IsUnitPeriodic (nearRem x₀) := fun y i ↦ by
  ext j; simp only [nearRem_apply, nearShift, PiLp.add_apply, PiLp.single_apply]
  split_ifs with hji
  · subst hji; rw [show y j + 1 - x₀ j + 1 / 2 = (y j - x₀ j + 1 / 2) + (1 : ℤ) by push_cast; ring,
      Int.floor_add_intCast]; push_cast; ring
  · simp

private lemma nearRem_dist_le (x₀ y : Euc ι) (k : ι → ℤ) :
    ‖nearRem x₀ y - x₀‖ ≤ ‖y - (x₀ + ∑ i : ι, (k i : ℝ) • e₁ i)‖ := by
  set d : Euc ι := y - (x₀ + ∑ j : ι, (k j : ℝ) • e₁ j)
  have hsq : ‖nearRem x₀ y - x₀‖ ^ 2 ≤ ‖d‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show (nearRem x₀ y - x₀) i = (y i - x₀ i) - (⌊y i - x₀ i + 1 / 2⌋ : ℝ) by
        simp only [PiLp.sub_apply, nearRem_apply, nearShift]; ring,
      show d i = (y i - x₀ i) - (k i : ℝ) by
        simp only [d, PiLp.sub_apply, PiLp.add_apply, sum_zsmul_single_apply]; ring]
    set t := y i - x₀ i; set m : ℤ := ⌊t + 1 / 2⌋
    have := Int.floor_le (t + 1 / 2); have := Int.lt_floor_add_one (t + 1 / 2)
    have habs : |t - m| ≤ |t - k i| := by
      by_cases hmk : k i = m
      · rw [hmk]
      · have : (1 : ℝ) ≤ |(k i : ℝ) - m| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmk)
        have : |t - m| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have : |(k i : ℝ) - m| ≤ |t - m| + |t - k i| := by
          rw [show (k i : ℝ) - m = (t - m) - (t - k i) by ring]; exact abs_sub _ _
        linarith
    simpa only [Real.norm_eq_abs, sq_abs] using sq_le_sq.mpr habs
  nlinarith [norm_nonneg (nearRem x₀ y - x₀), norm_nonneg d]

private lemma nearShift_eq_of_ball {x₀ y : Euc ι} {k : ι → ℤ}
    (hy : ‖y - (x₀ + ∑ i : ι, (k i : ℝ) • e₁ i)‖ < 1 / 4) : nearShift x₀ y = k := by
  set d : Euc ι := y - (x₀ + ∑ j : ι, (k j : ℝ) • e₁ j); ext i
  have hle := PiLp.norm_apply_le d i
  rw [show d i = y i - x₀ i - (k i : ℝ) by
    simp only [d, PiLp.sub_apply, PiLp.add_apply, sum_zsmul_single_apply]; ring, Real.norm_eq_abs]
    at hle
  have := abs_lt.mp (hle.trans_lt hy); exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

end Helpers

/-! ### Theorem 1: A priori global Lipschitz bound -/

section AprioriLipschitz

private lemma lipschitzWith_of_viscosity_subsolution_grad_bound {ι : Type*} [Fintype ι]
    {H : Euc ι → Euc ι → ℝ} {M_H L : ℝ} (hL : 0 ≤ L) (hcoerc : ∀ y p, H y p ≤ M_H → ‖p‖ ≤ L)
    {w : Euc ι → ℝ} (hw_bdd : ∃ C : ℝ, ∀ y, |w y| ≤ C)
    (hw_sub : SubSol (fun q ↦ H q.1 q.2.2 - M_H) w) : LipschitzWith ⟨L, hL⟩ w := by
  obtain ⟨C, hC⟩ := hw_bdd; have hC0 : 0 ≤ C := (abs_nonneg (w 0)).trans (hC 0)
  have hw_cont : Continuous w := continuousOn_univ.mp hw_sub.continuousOn
  have hle_eps : ∀ (x₀ y : Euc ι) (ε : ℝ), 0 < ε → w y - w x₀ ≤ (L + ε) * ‖y - x₀‖ :=
    fun x₀ y ε hε ↦ by
      have hLε : 0 < L + ε := by linarith
      have hstep : ∀ η : ℝ, 0 < η → ∃ yStar : Euc ι, ‖yStar - x₀‖ ≤ (L / ε) * η ∧
          w y - w x₀ - (L + ε) * √(‖y - x₀‖ ^ 2 + η ^ 2) ≤ w yStar - w x₀ := fun η hη ↦ by
        let φ : Euc ι → ℝ := fun z ↦ w x₀ + (L + ε) * √(‖z - x₀‖ ^ 2 + η ^ 2)
        let g : Euc ι → ℝ := fun z ↦ w z - φ z
        have hφ_c1 : ContDiff ℝ 1 φ :=
          contDiff_const.add (contDiff_const.mul (contDiff_sqrt_norm_sq_add x₀ hη))
        let R : ℝ := (2 * C) / (L + ε) + η + 1; have hR : 0 ≤ R := by positivity
        obtain ⟨yStar, _, hyStar_max⟩ := (isCompact_closedBall x₀ R).exists_isMaxOn
          ⟨x₀, Metric.mem_closedBall_self hR⟩ (hw_cont.sub hφ_c1.continuous).continuousOn
        have hg_global : ∀ z, g z ≤ g yStar := fun z ↦ by
          by_cases hz : z ∈ Metric.closedBall x₀ R
          · exact hyStar_max hz
          · have hdist : R < ‖z - x₀‖ := by
              simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hz
            have hsq : ‖z - x₀‖ ≤ √(‖z - x₀‖ ^ 2 + η ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
            have hgx₀ : g x₀ = -((L + ε) * η) := by
              simp only [g, φ, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
                Real.sqrt_sq hη.le]; ring
            have : (L + ε) * R = 2 * C + (L + ε) * η + (L + ε) := by
              simp only [R]; field_simp [hLε.ne']
            refine (show g z ≤ g x₀ by
              have := mul_lt_mul_of_pos_left hdist hLε; have := mul_le_mul_of_nonneg_left hsq hLε.le
              have := (abs_le.mp (hC z)).2; have := (abs_le.mp (hC x₀)).1
              simp only [g,
                φ] at hgx₀ ⊢; linarith).trans (hyStar_max (Metric.mem_closedBall_self hR))
        let φS : Euc ι → ℝ := fun z ↦ φ z + g yStar
        have hsub := (isFirstOrderViscositySubsolutionOn_iff.mp hw_sub).2 φS yStar
          (hφ_c1.add contDiff_const).contDiffAt (touchesFromAboveOn_iff.mpr
            ⟨mem_univ _, by simp [φS, g], Eventually.of_forall fun z ↦ by
              have hz := hg_global z; simp only [φS, g] at hz ⊢; linarith⟩)
        have hgrad : gradient φS yStar =
            ((L + ε) * (√(‖yStar - x₀‖ ^ 2 + η ^ 2))⁻¹) • (yStar - x₀) := by
          have h1 : HasFDerivAt φS
              (((L + ε) * (√(‖yStar - x₀‖ ^ 2 + η ^ 2))⁻¹) • innerSL ℝ (yStar - x₀)) yStar := by
            convert (((hasFDerivAt_sqrt_norm_sq_add x₀ yStar hη).const_mul (L + ε)).const_add
              (w x₀)).add_const (g yStar) using 1; ext v; simp [mul_assoc]
          rw [gradient, h1.fderiv, map_smul, toDual_symm_innerSL]
        have hnorm_le : ‖gradient φS yStar‖ ≤ L := hcoerc yStar _ (by linarith)
        rw [hgrad, norm_smul, Real.norm_of_nonneg (by positivity)] at hnorm_le
        have hsqp : 0 < √(‖yStar - x₀‖ ^ 2 + η ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have h1 : (L + ε) * ‖yStar - x₀‖ ≤ L * √(‖yStar - x₀‖ ^ 2 + η ^ 2) := by
          have := mul_le_mul_of_nonneg_right hnorm_le hsqp.le
          have : (L + ε) * (√(‖yStar - x₀‖ ^ 2 + η ^ 2))⁻¹ * ‖yStar - x₀‖ *
              √(‖yStar - x₀‖ ^ 2 + η ^ 2) = (L + ε) * ‖yStar - x₀‖ := by field_simp [hsqp.ne']
          linarith
        have hsqrt_le : √(‖yStar - x₀‖ ^ 2 + η ^ 2) ≤ ‖yStar - x₀‖ + η :=
          (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [norm_nonneg (yStar - x₀)])
        refine ⟨yStar, ?_, ?_⟩
        · have := h1.trans (mul_le_mul_of_nonneg_left hsqrt_le hL)
          rw [div_mul_eq_mul_div, le_div_iff₀ hε]; linarith
        · have hgy := hg_global y; simp only [g, φ] at hgy
          linarith [show (0 : ℝ) ≤ (L + ε) * √(‖yStar - x₀‖ ^ 2 + η ^ 2) by positivity]
      choose ys hys_dist hys_le using fun n : ℕ ↦ hstep (1 / (n + 1 : ℝ)) (by positivity)
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hys_lim : Tendsto ys atTop (𝓝 x₀) := tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) hys_dist (by simpa using hinv.const_mul (L / ε)))
      have hlhs : Tendsto
          (fun n : ℕ ↦ w y - w x₀ - (L + ε) * √(‖y - x₀‖ ^ 2 + (1 / (n + 1 : ℝ)) ^ 2))
          atTop (𝓝 (w y - w x₀ - (L + ε) * ‖y - x₀‖)) := by
        have h1 : Tendsto (fun n : ℕ ↦ ‖y - x₀‖ ^ 2 + (1 / (n + 1 : ℝ)) ^ 2)
            atTop (𝓝 (‖y - x₀‖ ^ 2)) := by
          simpa using (tendsto_const_nhds (x := ‖y - x₀‖ ^ 2)).add (hinv.pow 2)
        have h2 := (Real.continuous_sqrt.tendsto (‖y - x₀‖ ^ 2)).comp h1
        rw [Real.sqrt_sq (norm_nonneg (y - x₀))] at h2
        exact tendsto_const_nhds.sub (h2.const_mul (L + ε))
      have hrhs : Tendsto (fun n : ℕ ↦ w (ys n) - w x₀) atTop (𝓝 0) := by
        simpa [sub_self] using
          ((hw_cont.tendsto x₀).comp hys_lim).sub (tendsto_const_nhds (x := w x₀))
      linarith [le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hys_le)]
  have hone : ∀ x₀ y : Euc ι, w y - w x₀ ≤ L * ‖y - x₀‖ := fun x₀ y ↦ by
    by_contra hlt; push Not at hlt
    by_cases hxy : ‖y - x₀‖ = 0
    · have : y = x₀ := sub_eq_zero.mp (norm_eq_zero.mp hxy); subst this; simp at hlt
    · have hpos : 0 < ‖y - x₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
      let ε := (w y - w x₀ - L * ‖y - x₀‖) / (2 * ‖y - x₀‖)
      have := hle_eps x₀ y ε (by positivity)
      have : ε * ‖y - x₀‖ = (w y - w x₀ - L * ‖y - x₀‖) / 2 := by
        simp only [ε]; field_simp [hpos.ne']
      linarith
  refine LipschitzWith.of_dist_le_mul fun y x₀ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]; change |w y - w x₀| ≤ L * ‖y - x₀‖
  exact abs_le.mpr ⟨by rw [← norm_sub_rev]; linarith [hone y x₀], hone x₀ y⟩

/-- **A priori global Lipschitz bound for uniformly coercive quadratic HJB subsolutions**:
any bounded viscosity subsolution of `H(y, ∇w) ≤ M_H` with uniformly positive-definite diffusion
`A ≥ c₀ I` (`c₀ > 0`) is globally `L`-Lipschitz for an explicit `L` depending only on
`c₀`, `M_f`, `M_v`, and `M_H`. -/
theorem lipschitzWith_of_viscosity_subsolution_coercive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {M_f M_v c₀ M_H : ℝ} (hc₀ : 0 < c₀)
    (hf : ∀ y, |f y| ≤ M_f) (hv : ∀ y, ‖v y‖ ≤ M_v)
    (hA : ∀ y p, c₀ * ‖p‖ ^ 2 ≤ ⟪p, (A y).toEuclideanLin p⟫_ℝ)
    {w : EuclideanSpace ℝ ι → ℝ} (hw_bdd : ∃ C : ℝ, ∀ y, |w y| ≤ C)
    (hw_sub : Viscosity.IsFirstOrderViscositySubsolutionOn Set.univ
      (fun q ↦ quadHamiltonian f v A q.1 q.2.2 - M_H) w) :
    LipschitzWith ⟨√(max 0 (4 * (M_H + M_f + M_v ^ 2 / c₀) / c₀)), Real.sqrt_nonneg _⟩ w :=
  lipschitzWith_of_viscosity_subsolution_grad_bound (H := quadHamiltonian f v A)
    (Real.sqrt_nonneg _) (fun _ _ hH ↦ norm_le_of_quadHamiltonian_le hc₀ hf hv hA hH) hw_bdd hw_sub

end AprioriLipschitz

/-! ### Theorem 2: Viscosity comparison principle for the discounted periodic equation -/

section ComparisonPrinciple

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Viscosity comparison principle for the discounted periodic quadratic HJB equation**:
for `δ > 0`, any continuous `ℤ^ι`-periodic viscosity subsolution lies below any continuous
`ℤ^ι`-periodic viscosity supersolution of `δ u + H(y, ∇u) = 0`. -/
theorem discounted_hjb_comparison_periodic
    {f : EuclideanSpace ℝ ι → ℝ} {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {C_f C_v C_A : ℝ≥0} {c₀ δ : ℝ}
    (hc₀ : 0 < c₀) (hδ : 0 < δ) (hf_per : IsUnitPeriodic f) (hv_per : IsUnitPeriodic v)
    (hf_lip : LipschitzWith C_f f) (hv_lip : LipschitzWith C_v v)
    (hA_lip : LipschitzWith C_A (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A y)))
    (hA_coerc : ∀ y p, c₀ * ‖p‖ ^ 2 ≤ ⟪p, (A y).toEuclideanLin p⟫_ℝ)
    {u w : EuclideanSpace ℝ ι → ℝ} (hu_per : IsUnitPeriodic u) (hw_per : IsUnitPeriodic w)
    (hu_sub : Viscosity.IsFirstOrderViscositySubsolutionOn Set.univ
      (fun q ↦ δ * q.2.1 + quadHamiltonian f v A q.1 q.2.2) u)
    (hw_sup : Viscosity.IsFirstOrderViscositySupersolutionOn Set.univ
      (fun q ↦ δ * q.2.1 + quadHamiltonian f v A q.1 q.2.2) w) :
    ∀ y, u y ≤ w y := by
  have hu_cont : Continuous u := continuousOn_univ.mp hu_sub.continuousOn
  have hw_cont : Continuous w := continuousOn_univ.mp hw_sup.continuousOn
  obtain ⟨C_u, hCu0, hCu⟩ := isUnitPeriodic_bounded_abs hu_cont hu_per
  obtain ⟨C_w, hCw0, hCw⟩ := isUnitPeriodic_bounded_abs hw_cont hw_per
  obtain ⟨M_f, _, hMf⟩ := isUnitPeriodic_bounded_abs hf_lip.continuous hf_per
  obtain ⟨M_v, _, hMv⟩ := isUnitPeriodic_bounded_norm hv_lip.continuous hv_per
  have hu_sub_M : SubSol (ergF f v A (δ * C_u)) u := isFirstOrderViscositySubsolutionOn_iff.mpr
    ⟨hu_sub.continuousOn, fun φ x₀ hφ htouch ↦ by
      have := (isFirstOrderViscositySubsolutionOn_iff.mp hu_sub).2 φ x₀ hφ htouch
      nlinarith [(abs_le.mp (hCu x₀)).1]⟩
  have hu_lip :=
    lipschitzWith_of_viscosity_subsolution_coercive hc₀ hMf hMv hA_coerc ⟨C_u, hCu⟩ hu_sub_M
  set L : ℝ := √(max 0 (4 * (δ * C_u + M_f + M_v ^ 2 / c₀) / c₀))
  obtain ⟨R_K, hRK⟩ := (isCompact_unitCube (ι := ι)).isBounded.subset_closedBall 0
  have hRK0 : 0 ≤ R_K := by simpa [Metric.mem_closedBall] using hRK (zero_mem_unitCube (ι := ι))
  let C_lip : ℝ := (C_f : ℝ) + (C_v : ℝ) * (2 * L) + (1 / 2 : ℝ) * (C_A : ℝ) * (2 * L) ^ 2
  have hstep : ∀ (z : Euc ι) (α : ℝ), 0 < α → u z - w z ≤ (C_lip * (2 * L) / δ) * α :=
    fun z α hα ↦ by
      let Φ : Euc ι × Euc ι → ℝ := fun p ↦ u p.1 - w p.2 - (1 / (2 * α)) * ‖p.1 - p.2‖ ^ 2
      have hΦ_cont : Continuous Φ := ((hu_cont.comp continuous_fst).sub
        (hw_cont.comp continuous_snd)).sub (continuous_const.mul ((continuous_fst.sub
          continuous_snd).norm.pow 2))
      let R_α : ℝ := √(4 * α * (C_u + C_w + 1))
      have h00 : ((0 : Euc ι), (0 : Euc ι)) ∈ unitCube ι ×ˢ Metric.closedBall 0 (R_K + R_α) :=
        ⟨zero_mem_unitCube, Metric.mem_closedBall_self (by positivity)⟩
      obtain ⟨⟨x_α, y_α⟩, _, hmax_S⟩ :=
        (isCompact_unitCube.prod (isCompact_closedBall 0 _)).exists_isMaxOn
          ⟨(0, 0), h00⟩ hΦ_cont.continuousOn
      have hmax_all : ∀ p : Euc ι × Euc ι, Φ p ≤ Φ (x_α, y_α) := by
        rintro ⟨x, y⟩; let k : ι → ℤ := fun i ↦ ⌊x i⌋
        let x' : Euc ι := fractVec x; let y' : Euc ι := y - ∑ i : ι, (k i : ℝ) • e₁ i
        have hx_eq : x = x' + ∑ i : ι, (k i : ℝ) • e₁ i := eq_fractVec_add_floor x
        rw [show Φ (x, y) = Φ (x', y') by
          simp only [Φ, show x - y = x' - y' by simp [y', hx_eq]; abel]
          rw [hx_eq, isUnitPeriodic_add_zsmul hu_per x' k, isUnitPeriodic_sub_zsmul hw_per y k]]
        by_cases hdist : ‖x' - y'‖ ≤ R_α
        · have hx'_n : ‖x'‖ ≤ R_K := by
            simpa [Metric.mem_closedBall] using hRK (fractVec_mem_unitCube x)
          refine hmax_S ⟨fractVec_mem_unitCube x, ?_⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (show ‖y'‖ = ‖x' - (x' - y')‖ by abel_nf).trans_le
            ((norm_sub_le _ _).trans (add_le_add hx'_n hdist))
        · push Not at hdist
          have hsq : 4 * α * (C_u + C_w + 1) < ‖x' - y'‖ ^ 2 :=
            sq_lt_of_sqrt_lt (by positivity) hdist
          have : 2 * (C_u + C_w + 1) < (1 / (2 * α)) * ‖x' - y'‖ ^ 2 := by
            rw [one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity)]; linarith
          refine (show Φ (x', y') ≤ Φ (0, 0) by
            have := (abs_le.mp (hCu x')).2; have := (abs_le.mp (hCw y')).1
            have := (abs_le.mp (hCu 0)).1; have := (abs_le.mp (hCw 0)).2
            simp only [Φ, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
            linarith).trans (hmax_S h00)
      have hcomp_yy := hmax_all (y_α, y_α)
      simp only [Φ, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hcomp_yy
      have hu_diff : u x_α - u y_α ≤ L * ‖x_α - y_α‖ := by
        have h := hu_lip.dist_le_mul x_α y_α; rw [Real.dist_eq, dist_eq_norm] at h
        exact (le_abs_self _).trans h
      have hdist_le : ‖x_α - y_α‖ ≤ 2 * L * α := by
        by_cases h0 : ‖x_α - y_α‖ = 0
        · rw [h0]; positivity
        · have hpos : 0 < ‖x_α - y_α‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          have := mul_le_mul_of_nonneg_left (show (1 / (2 * α)) * ‖x_α - y_α‖ ^ 2 ≤
            L * ‖x_α - y_α‖ by linarith) (show (0 : ℝ) ≤ 2 * α by positivity)
          have : 2 * α * ((1 / (2 * α)) * ‖x_α - y_α‖ ^ 2) = ‖x_α - y_α‖ ^ 2 := by
            field_simp [hα.ne']
          nlinarith
      let p_α : Euc ι := α⁻¹ • (x_α - y_α)
      have hp_norm : ‖p_α‖ ≤ 2 * L := by
        simp only [p_α, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]
        rw [inv_mul_le_iff₀ hα]; linarith
      let φ₁ : Euc ι → ℝ := fun x ↦ u x_α + (1 / (2 * α)) * (‖x - y_α‖ ^ 2 - ‖x_α - y_α‖ ^ 2)
      have hgrad₁ : gradient φ₁ x_α = p_α := by
        have hfd : HasFDerivAt φ₁ (innerSL ℝ p_α) x_α := by
          convert (((TauCeti.hasFDerivAt_norm_sq_sub y_α x_α).sub_const _).const_mul
            (1 / (2 * α))).const_add (u x_α) using 1; ext v; simp [p_α]; field_simp [hα.ne']
        rw [gradient, hfd.fderiv, toDual_symm_innerSL]
      have hsub_ineq := (isFirstOrderViscositySubsolutionOn_iff.mp hu_sub).2 φ₁ x_α
        (contDiff_const.add (contDiff_const.mul (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub
          contDiff_const))).contDiffAt (touchesFromAboveOn_iff.mpr
            ⟨mem_univ _, by simp [φ₁], Eventually.of_forall fun x ↦ by
              have hx := hmax_all (x, y_α); simp only [Φ, φ₁] at hx ⊢; linarith⟩)
      rw [hgrad₁] at hsub_ineq
      let φ₂ : Euc ι → ℝ := fun y ↦ w y_α - (1 / (2 * α)) * (‖x_α - y‖ ^ 2 - ‖x_α - y_α‖ ^ 2)
      have hgrad₂ : gradient φ₂ y_α = p_α := by
        have hfd : HasFDerivAt φ₂ (innerSL ℝ p_α) y_α := by
          have h1 : HasFDerivAt (fun y ↦ ‖x_α - y‖ ^ 2 - ‖x_α - y_α‖ ^ 2)
              (2 • innerSL ℝ (y_α - x_α)) y_α := by
            rw [show (fun y ↦ ‖x_α - y‖ ^ 2 - ‖x_α - y_α‖ ^ 2) =
              (fun y ↦ ‖y - x_α‖ ^ 2 - ‖x_α - y_α‖ ^ 2) from funext fun y ↦ by rw [norm_sub_rev]]
            exact (TauCeti.hasFDerivAt_norm_sq_sub x_α y_α).sub_const _
          convert (h1.const_mul (1 / (2 * α))).const_sub (w y_α) using 1; ext v; simp [p_α]; ring
        rw [gradient, hfd.fderiv, toDual_symm_innerSL]
      have hsup_ineq := (isFirstOrderViscositySupersolutionOn_iff.mp hw_sup).2 φ₂ y_α
        (contDiff_const.sub (contDiff_const.mul (((contDiff_const.sub contDiff_id).norm_sq ℝ).sub
          contDiff_const))).contDiffAt (touchesFromBelowOn_iff.mpr
            ⟨mem_univ _, by simp [φ₂], Eventually.of_forall fun y ↦ by
              have hy := hmax_all (x_α, y); simp only [Φ, φ₂] at hy ⊢; linarith⟩)
      rw [hgrad₂] at hsup_ineq
      have hHdiff := quadHamiltonian_sub_le hf_lip hv_lip hA_lip x_α y_α p_α
      have hC_mono : (C_f : ℝ) + (C_v : ℝ) * ‖p_α‖ + (1 / 2 : ℝ) * (C_A : ℝ) * ‖p_α‖ ^ 2 ≤ C_lip :=
        by dsimp only [C_lip]; have := sq_le_sq' (by linarith [norm_nonneg p_α]) hp_norm
           nlinarith [NNReal.coe_nonneg C_v, NNReal.coe_nonneg C_A]
      have hδ_le : δ * (u x_α - w y_α) ≤ C_lip * (2 * L * α) := by
        rw [norm_sub_rev] at hHdiff
        have := hHdiff.trans (mul_le_mul_of_nonneg_right hC_mono (norm_nonneg _))
        have := mul_le_mul_of_nonneg_left hdist_le (show 0 ≤
          C_lip by dsimp only [C_lip]; positivity)
        linarith
      have hz_le : u z - w z ≤ u x_α - w y_α := by
        have hzz := hmax_all (z, z)
        simp only [Φ, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hzz
        linarith [show (0 : ℝ) ≤ (1 / (2 * α)) * ‖x_α - y_α‖ ^ 2 by positivity]
      exact hz_le.trans (by rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith)
  intro z
  have hlim : Tendsto (fun n : ℕ ↦ (C_lip * (2 * L) / δ) * (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (C_lip * (2 * L) / δ)
  linarith [ge_of_tendsto hlim
    (Eventually.of_forall fun n ↦ hstep z (1 / (n + 1 : ℝ)) (by positivity))]

end ComparisonPrinciple

/-! ### Theorem 3: Perron existence & uniqueness for the discounted tilted HJB equation -/

section PerronExistence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma perron_sup_isSubsolution {F : Euc ι × ℝ × Euc ι → ℝ} (hF_cont : Continuous F)
    {ℱ : Set (Euc ι → ℝ)} {W : Euc ι → ℝ} (hW_cont : Continuous W)
    (hℱ_cont : ∀ w ∈ ℱ, Continuous w) (hℱ_sub : ∀ w ∈ ℱ, SubSol F w)
    (hW_ge : ∀ w ∈ ℱ, ∀ x, w x ≤ W x)
    (hW_approx : ∀ (x : Euc ι) (ε : ℝ), 0 < ε → ∃ w ∈ ℱ, W x - ε < w x) : SubSol F W := by
  refine isFirstOrderViscositySubsolutionOn_iff_strict.mpr
    ⟨hW_cont.continuousOn, fun φ x₀ hφ hstrict ↦ ?_⟩
  rw [strictTouchesFromAboveOn_iff, nhdsWithin_univ] at hstrict
  obtain ⟨_, hWx₀, hev⟩ := hstrict; obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set r : ℝ := r₀ / 2; have hr : 0 < r := half_pos hr₀
  choose ws hws_mem hws_gt using fun n : ℕ ↦ hW_approx x₀ (1 / (n + 1 : ℝ)) (by positivity)
  choose ys hys_mem hys_max using fun n : ℕ ↦
    (isCompact_closedBall x₀ r).exists_isMaxOn ⟨x₀, Metric.mem_closedBall_self hr.le⟩
      ((hℱ_cont _ (hws_mem n)).sub hφ.continuous).continuousOn
  obtain ⟨yStar, hyStar_mem, k, hk_mono, hyk_lim⟩ :=
    (isCompact_closedBall x₀ r).tendsto_subseq hys_mem
  have hinv_k : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (k n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hk_mono.tendsto_atTop
  have hge_n : ∀ n : ℕ, -(1 / (k n + 1 : ℝ)) ≤ ws (k n) (ys (k n)) - φ (ys (k n)) := fun n ↦ by
    have : ws (k n) x₀ - φ x₀ ≤ ws (k n) (ys (k n)) - φ (ys (k n)) :=
      hys_max (k n) (Metric.mem_closedBall_self hr.le)
    linarith [hws_gt (k n)]
  have hle_n : ∀ n : ℕ, ws (k n) (ys (k n)) - φ (ys (k n)) ≤ W (ys (k n)) - φ (ys (k n)) :=
    fun n ↦ sub_le_sub_right (hW_ge _ (hws_mem (k n)) _) _
  have hWφ_lim : Tendsto (fun n ↦ W (ys (k n)) - φ (ys (k n))) atTop (𝓝 (W yStar - φ yStar)) :=
    ((hW_cont.sub hφ.continuous).tendsto yStar).comp hyk_lim
  have hWφ_nn : 0 ≤ W yStar - φ yStar := le_of_tendsto_of_tendsto (by simpa using hinv_k.neg)
    hWφ_lim (Eventually.of_forall fun n ↦ (hge_n n).trans (hle_n n))
  have hyStar_eq : yStar = x₀ := by
    by_contra hne; linarith [hball (lt_of_le_of_lt hyStar_mem (half_lt_self hr₀)) hne]
  rw [hyStar_eq] at hyk_lim hWφ_lim
  have hdiff_lim : Tendsto (fun n ↦ ws (k n) (ys (k n)) - φ (ys (k n))) atTop (𝓝 0) := by
    rw [hWx₀, sub_self] at hWφ_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hinv_k.neg) hWφ_lim hge_n hle_n
  have hw_lim : Tendsto (fun n ↦ ws (k n) (ys (k n))) atTop (𝓝 (W x₀)) := by
    simpa [hWx₀] using hdiff_lim.add ((hφ.continuous.tendsto x₀).comp hyk_lim)
  have hgrad_lim := ((hφ.continuous_gradient one_ne_zero).tendsto x₀).comp hyk_lim
  refine le_of_tendsto
    ((hF_cont.tendsto _).comp (hyk_lim.prodMk_nhds (hw_lim.prodMk_nhds hgrad_lim))) ?_
  filter_upwards [hyk_lim (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))] with n hn
  let ψ : Euc ι → ℝ := fun z ↦ φ z + (ws (k n) (ys (k n)) - φ (ys (k n)))
  have htouch : TouchesFromAboveOn Set.univ (ws (k n)) ψ (ys (k n)) := by
    rw [touchesFromAboveOn_iff, nhdsWithin_univ]; refine ⟨mem_univ _, by simp [ψ], ?_⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds hn] with z hz
    have hmz : ws (k n) z - φ z ≤ ws (k n) (ys (k n)) - φ (ys (k n)) :=
      hys_max (k n) (Metric.ball_subset_closedBall hz)
    dsimp only [ψ]; linarith
  have hsub := (isFirstOrderViscositySubsolutionOn_iff.mp (hℱ_sub _ (hws_mem (k n)))).2
    ψ (ys (k n)) (hφ.add contDiff_const).contDiffAt htouch
  rwa [gradient_add_const (hφ.differentiable one_ne_zero _)] at hsub

private lemma perron_bump_periodic_subsolution {f : Euc ι → ℝ} {v : Euc ι → Euc ι}
    {A : Euc ι → Matrix ι ι ℝ} {δ : ℝ} (hf_per : IsUnitPeriodic f) (hv_per : IsUnitPeriodic v)
    (hA_per : IsUnitPeriodic A) {W φ : Euc ι → ℝ} {x₀ : Euc ι} {r ε : ℝ} (hr_pos : 0 < r)
    (hr_q : r < 1 / 4) (hε_pos : 0 < ε) (hW_per : IsUnitPeriodic W) (hW_cont : Continuous W)
    (hW_sub : SubSol (discF f v A δ) W) (hφ : ContDiff ℝ 1 φ) (hWx₀ : W x₀ = φ x₀)
    (hF_neg : ∀ y ∈ Metric.closedBall x₀ r,
      δ * (φ y + ε) + quadHamiltonian f v A y (gradient φ y) ≤ 0)
    (hann : ∀ y ∈ Metric.closedBall x₀ r, r / 2 ≤ ‖y - x₀‖ → φ y + ε ≤ W y) :
    ∃ w_bump : Euc ι → ℝ, IsUnitPeriodic w_bump ∧ (∀ y, W y ≤ w_bump y) ∧ w_bump x₀ = W x₀ + ε ∧
      SubSol (discF f v A δ) w_bump := by
  classical
  let w_bump : Euc ι → ℝ := fun y ↦
    if nearRem x₀ y ∈ Metric.ball x₀ r then max (W y) (φ (nearRem x₀ y) + ε) else W y
  have hwb_per : IsUnitPeriodic w_bump := fun y i ↦ by
    dsimp only [w_bump]; rw [nearRem_periodic x₀ y i, hW_per y i]
  have hwb_ge : ∀ y, W y ≤ w_bump y := fun y ↦ by dsimp only [w_bump]; split_ifs <;> simp
  have hwb_local : ∀ y₁ : Euc ι, (∀ᶠ y in 𝓝 y₁, w_bump y = W y) ∨
      (nearRem x₀ y₁ ∈ Metric.ball x₀ r ∧ ∀ᶠ y in 𝓝 y₁, w_bump y = max (W y)
        (φ (y - ∑ i : ι, (nearShift x₀ y₁ i : ℝ) • e₁ i) + ε)) := fun y₁ ↦ by
    by_cases hmem : nearRem x₀ y₁ ∈ Metric.ball x₀ r
    · right; refine ⟨hmem, ?_⟩
      set k := nearShift x₀ y₁; set s_k : Euc ι := ∑ i : ι, (k i : ℝ) • e₁ i
      have hy₁_ball : y₁ ∈ Metric.ball (x₀ + s_k) r := by
        rw [Metric.mem_ball, dist_eq_norm] at hmem ⊢
        rwa [show y₁ - (x₀ + s_k) = nearRem x₀ y₁ - x₀ by simp [nearRem, k, s_k]; abel]
      filter_upwards [Metric.isOpen_ball.mem_nhds hy₁_ball] with y hy
      have hsh : nearShift x₀ y = k := nearShift_eq_of_ball ((Metric.mem_ball.mp hy).trans hr_q)
      have hrem : nearRem x₀ y = y - s_k := by simp [nearRem, hsh, s_k]
      have hrb : nearRem x₀ y ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, hrem, show y - s_k - x₀ = y - (x₀ + s_k) by abel]
        exact Metric.mem_ball.mp hy
      dsimp only [w_bump]; rw [ite_eq_left_iff.mpr fun h ↦ (h hrb).elim, hrem]
    · left
      have hge_r : r ≤ ‖nearRem x₀ y₁ - x₀‖ := by
        simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hmem
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (show 0 < r / 4 by linarith))] with y hy
      have hrem_ge : r / 2 ≤ ‖nearRem x₀ y - x₀‖ := by
        set ky := nearShift x₀ y; set s_ky : Euc ι := ∑ i : ι, (ky i : ℝ) • e₁ i
        have := hge_r.trans (nearRem_dist_le x₀ y₁ ky)
        have : ‖y₁ - y‖ < r / 4 := by
          rw [norm_sub_rev]; simpa [Metric.mem_ball, dist_eq_norm] using hy
        have : ‖y₁ - (x₀ + s_ky)‖ ≤ ‖y₁ - y‖ + ‖y - (x₀ + s_ky)‖ := by
          rw [show y₁ - (x₀ + s_ky) = (y₁ - y) + (y - (x₀ + s_ky)) by abel]; exact norm_add_le _ _
        have : ‖y - (x₀ + s_ky)‖ = ‖nearRem x₀ y - x₀‖ := by congr 1; simp [nearRem, ky, s_ky]; abel
        linarith
      dsimp only [w_bump]; split_ifs with hby
      · exact max_eq_left ((isUnitPeriodic_sub_zsmul hW_per y (nearShift x₀ y)) ▸
          hann (nearRem x₀ y) (Metric.ball_subset_closedBall hby) hrem_ge)
      · rfl
  have hwb_cont : Continuous w_bump := continuous_iff_continuousAt.mpr fun y₁ ↦ by
    rcases hwb_local y₁ with hev | ⟨_, hev⟩
    · exact hW_cont.continuousAt.congr (Filter.EventuallyEq.symm hev)
    · exact (hW_cont.max ((hφ.continuous.comp (continuous_id.sub continuous_const)).add
        continuous_const)).continuousAt.congr (Filter.EventuallyEq.symm hev)
  have hwb_sub : SubSol (discF f v A δ) w_bump := by
    refine isFirstOrderViscositySubsolutionOn_iff.mpr
      ⟨hwb_cont.continuousOn, fun ψ y₁ hψ ht ↦ ?_⟩
    rw [touchesFromAboveOn_iff, nhdsWithin_univ] at ht; obtain ⟨_, hwy₁, hev_le⟩ := ht
    rcases hwb_local y₁ with hev_eq | ⟨hrem_mem, hev_max⟩
    · have hweq : w_bump y₁ = W y₁ := hev_eq.self_of_nhds; rw [hweq]
      exact (isFirstOrderViscositySubsolutionOn_iff.mp hW_sub).2 ψ y₁ hψ
        (touchesFromAboveOn_iff.mpr ⟨mem_univ _, hweq ▸ hwy₁, by
          rw [nhdsWithin_univ]; filter_upwards [hev_le, hev_eq] with y h1 h2; linarith⟩)
    · set s_k : Euc ι := ∑ i : ι, (nearShift x₀ y₁ i : ℝ) • e₁ i
      have hmax_y₁ : w_bump y₁ = max (W y₁) (φ (y₁ - s_k) + ε) := hev_max.self_of_nhds
      rcases max_choice (W y₁) (φ (y₁ - s_k) + ε) with hL | hR
      · have hweq : w_bump y₁ = W y₁ := hmax_y₁.trans hL; rw [hweq]
        exact (isFirstOrderViscositySubsolutionOn_iff.mp hW_sub).2 ψ y₁ hψ
          (touchesFromAboveOn_iff.mpr ⟨mem_univ _, hweq ▸ hwy₁, by
            rw [nhdsWithin_univ]; filter_upwards [hev_le] with y h1; exact (hwb_ge y).trans h1⟩)
      · have hweq : w_bump y₁ = φ (y₁ - s_k) + ε := hmax_y₁.trans hR
        have hloc_max : IsLocalMax ((fun y ↦ φ (y - s_k) + ε) - ψ) y₁ := by
          rw [IsLocalMax, IsMaxFilter]; filter_upwards [hev_le, hev_max] with y h1 h2
          have : φ (y - s_k) + ε ≤ w_bump y := by rw [h2]; exact le_max_right _ _
          change (φ (y - s_k) + ε) - ψ y ≤ (φ (y₁ - s_k) + ε) - ψ y₁; linarith
        have hfd_s : HasFDerivAt (fun y ↦ φ (y - s_k) + ε) (fderiv ℝ φ (y₁ - s_k)) y₁ := by
          simpa using (((hφ.differentiable one_ne_zero (y₁ - s_k)).hasFDerivAt.comp y₁
            ((hasFDerivAt_id y₁).sub_const s_k)).add_const ε)
        have hfd_eq : fderiv ℝ ψ y₁ = fderiv ℝ φ (y₁ - s_k) := by
          have h0 := hloc_max.fderiv_eq_zero
          rw [fderiv_sub hfd_s.differentiableAt (hψ.differentiableAt one_ne_zero),
            hfd_s.fderiv] at h0
          exact (sub_eq_zero.mp h0).symm
        rw [hweq, gradient, hfd_eq, ← gradient,
          show discF f v A δ (y₁, φ (y₁ - s_k) + ε, gradient φ (y₁ - s_k)) =
            discF f v A δ (y₁ - s_k, φ (y₁ - s_k) + ε, gradient φ (y₁ - s_k)) by
            simp only [discF, quadHamiltonian_apply]
            rw [isUnitPeriodic_sub_zsmul hf_per, isUnitPeriodic_sub_zsmul hv_per,
              isUnitPeriodic_sub_zsmul hA_per]]
        exact hF_neg (y₁ - s_k) (Metric.ball_subset_closedBall hrem_mem)
  refine ⟨w_bump, hwb_per, hwb_ge, ?_, hwb_sub⟩
  simp only [w_bump, nearRem_self, Metric.mem_ball_self hr_pos, ↓reduceIte, hWx₀]
  exact max_eq_right (by linarith)

private theorem existsUnique_discounted_quadHJB_viscosity {f : Euc ι → ℝ} {v : Euc ι → Euc ι}
    {A : Euc ι → Matrix ι ι ℝ} {C_f C_v C_A : ℝ≥0} {c₀ M M_v : ℝ} (hc₀ : 0 < c₀)
    (hf_per : IsUnitPeriodic f) (hv_per : IsUnitPeriodic v) (hA_per : IsUnitPeriodic A)
    (hf_lip : LipschitzWith C_f f) (hv_lip : LipschitzWith C_v v)
    (hA_lip : LipschitzWith C_A fun y ↦ toCLM (A y))
    (hA_coerc : ∀ y p, c₀ * ‖p‖ ^ 2 ≤ ⟪p, (A y).toEuclideanLin p⟫_ℝ)
    (hMf : ∀ y, |f y| ≤ M) (hMv : ∀ y, ‖v y‖ ≤ M_v) {δ : ℝ} (hδ : 0 < δ) :
    ∃! W : Euc ι → ℝ, IsUnitPeriodic W ∧ Sol (discF f v A δ) W ∧
      LipschitzWith ⟨√(max 0 (4 * (M + M + M_v ^ 2 / c₀) / c₀)), Real.sqrt_nonneg _⟩ W ∧
      ∀ y, |δ * W y| ≤ M := by
  have hF_cont := continuous_quadHamiltonian_triple hf_lip.continuous hv_lip.continuous
    hA_lip.continuous δ
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hMf 0)
  let L₀ : ℝ≥0 := ⟨√(max 0 (4 * (M + M + M_v ^ 2 / c₀) / c₀)), Real.sqrt_nonneg _⟩
  let ℱ : Set (Euc ι → ℝ) := {w | IsUnitPeriodic w ∧ LipschitzWith L₀ w ∧
    (∀ y, -M / δ ≤ w y ∧ w y ≤ M / δ) ∧ SubSol (discF f v A δ) w}
  have hw_minus_mem : (fun _ : Euc ι ↦ -M / δ) ∈ ℱ := by
    refine ⟨fun _ _ ↦ rfl, (LipschitzWith.const' (-M / δ)).weaken bot_le,
      fun _ ↦ ⟨le_rfl, by rw [neg_div]; linarith [div_nonneg hM0 hδ.le]⟩,
      (isFirstOrderViscositySubsolutionOn_iff_classical isOpen_univ
        contDiff_const.contDiffOn).mpr fun y _ ↦ ?_⟩
    simp only [discF, gradient_const_fun, quadHamiltonian_apply, inner_zero_right, map_zero,
      mul_zero, add_zero]; rw [mul_div_cancel₀ _ hδ.ne']; linarith [(abs_le.mp (hMf y)).2]
  have hw_plus_sup : SupSol (discF f v A δ) (fun _ : Euc ι ↦ M / δ) :=
    (isFirstOrderViscositySupersolutionOn_iff_classical isOpen_univ contDiff_const.contDiffOn).mpr
      fun y _ ↦ by
        simp only [discF, gradient_const_fun, quadHamiltonian_apply, inner_zero_right, map_zero,
          mul_zero, add_zero]; rw [mul_div_cancel₀ _ hδ.ne']; linarith [(abs_le.mp (hMf y)).1]
  let W : Euc ι → ℝ := fun x ↦ sSup ((fun w : Euc ι → ℝ ↦ w x) '' ℱ)
  have hS_ne : ∀ x, ((fun w : Euc ι → ℝ ↦ w x) '' ℱ).Nonempty :=
    fun x ↦ ⟨-M / δ, _, hw_minus_mem, rfl⟩
  have hS_bdd : ∀ x, BddAbove ((fun w : Euc ι → ℝ ↦ w x) '' ℱ) :=
    fun x ↦ ⟨M / δ, by rintro _ ⟨w, hw, rfl⟩; exact (hw.2.2.1 x).2⟩
  have hW_ge : ∀ w ∈ ℱ, ∀ x, w x ≤ W x := fun w hw x ↦ le_csSup (hS_bdd x) ⟨w, hw, rfl⟩
  have hW_bnd : ∀ x, -M / δ ≤ W x ∧ W x ≤ M / δ := fun x ↦
    ⟨hW_ge _ hw_minus_mem x, csSup_le (hS_ne x) (by rintro _ ⟨w, hw, rfl⟩; exact (hw.2.2.1 x).2)⟩
  have hW_abs : ∀ x, |δ * W x| ≤ M := fun x ↦ abs_le.mpr
    ⟨by nlinarith [(hW_bnd x).1, div_mul_cancel₀ (-M) hδ.ne'],
     by nlinarith [(hW_bnd x).2, div_mul_cancel₀ M hδ.ne']⟩
  have hW_per : IsUnitPeriodic W := fun x i ↦ by
    dsimp only [W]; congr 1; ext r; exact ⟨by rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, (hw.1 x i).symm⟩,
      by rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, hw.1 x i⟩⟩
  have hW_lip : LipschitzWith L₀ W := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, abs_le]
    have hstep : ∀ a b : Euc ι, W a - W b ≤ (L₀ : ℝ) * dist a b := fun a b ↦ by
      have : W a ≤ W b + (L₀ : ℝ) * dist a b := csSup_le (hS_ne a) (by
        rintro _ ⟨w, hw, rfl⟩; have hd := hw.2.1.dist_le_mul a b; rw [Real.dist_eq] at hd
        linarith [(abs_le.mp hd).2, hW_ge w hw b])
      linarith
    exact ⟨by rw [dist_comm]; linarith [hstep y x], hstep x y⟩
  have hW_sub : SubSol (discF f v A δ) W :=
    perron_sup_isSubsolution (ℱ := ℱ) hF_cont hW_lip.continuous (fun _ hw ↦ hw.2.1.continuous)
      (fun _ hw ↦ hw.2.2.2) hW_ge fun x ε hε ↦ by
        obtain ⟨_, ⟨w, hw, rfl⟩, hwx⟩ := exists_lt_of_lt_csSup (hS_ne x)
          (show W x - ε < sSup ((fun w ↦ w x) '' ℱ) by dsimp only [W]; linarith)
        exact ⟨w, hw, hwx⟩
  have hW_sup : SupSol (discF f v A δ) W := by
    refine isFirstOrderViscositySupersolutionOn_iff_strict.mpr
      ⟨hW_lip.continuous.continuousOn, fun φ x₀ hφ hstrict ↦ ?_⟩
    by_contra hlt; push Not at hlt
    rw [strictTouchesFromBelowOn_iff, nhdsWithin_univ] at hstrict
    obtain ⟨_, hWx₀, hev⟩ := hstrict; obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hG_cont : Continuous fun p : Euc ι × ℝ ↦ discF f v A δ (p.1, φ p.1 +
      p.2, gradient φ p.1) :=
      hF_cont.comp (continuous_fst.prodMk (((hφ.continuous.comp continuous_fst).add
        continuous_snd).prodMk ((hφ.continuous_gradient one_ne_zero).comp continuous_fst)))
    obtain ⟨r₁, hr₁, hr₁_neg⟩ := Metric.eventually_nhds_iff.mp
      ((hG_cont.tendsto (x₀, 0)).eventually (Iio_mem_nhds (by simpa [hWx₀] using hlt)))
    let r : ℝ := min (min (r₀ / 2) (r₁ / 2)) (1 / 8); have hr_pos : 0 < r := by positivity
    have hr_r0 : r < r₀ :=
      (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀))
    have hr_r1 : r < r₁ :=
      (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₁))
    have hr_q : r < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
    let K_ann : Set (Euc ι) := {y ∈ Metric.closedBall x₀ r | r / 2 ≤ ‖y - x₀‖}
    have hex_γ : ∃ γ : ℝ, 0 < γ ∧ ∀ y ∈ K_ann, φ y + γ ≤ W y := by
      by_cases hne : K_ann.Nonempty
      · obtain ⟨ym, hym, hmin⟩ := ((isCompact_closedBall x₀ r).inter_right
          (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)).exists_isMinOn
          hne (hW_lip.continuous.sub hφ.continuous).continuousOn
        have hne_x0 : ym ≠ x₀ := fun h ↦ by subst h; simp at hym; linarith
        refine ⟨W ym - φ ym, sub_pos.mpr (hball (lt_of_le_of_lt hym.1 hr_r0) hne_x0),
          fun y hy ↦ by have : W ym - φ ym ≤ W y - φ y := hmin hy; linarith⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, zero_lt_one, fun y hy ↦ by rw [hne] at hy; exact hy.elim⟩
    obtain ⟨γ, hγ_pos, hγ_le⟩ := hex_γ
    let ε : ℝ := min (r₁ / 2) (γ / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hr₁) (half_pos hγ_pos)
    have hF_le : ∀ y ∈ Metric.closedBall x₀ r,
        δ * (φ y + ε) + quadHamiltonian f v A y (gradient φ y) ≤ 0 := fun y hy ↦ by
      have hdist : dist (y, ε) (x₀, (0 : ℝ)) < r₁ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨lt_of_le_of_lt hy hr_r1, ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hr₁)
      exact (hr₁_neg hdist).le
    have hφ_ann : ∀ y ∈ Metric.closedBall x₀ r, r / 2 ≤ ‖y - x₀‖ → φ y + ε ≤ W y :=
      fun y hy hge ↦ by linarith [hγ_le y ⟨hy, hge⟩, min_le_right (r₁ / 2) (γ / 2)]
    obtain ⟨w_bump, hwb_per, hwb_ge, hwb_x₀, hwb_sub⟩ := perron_bump_periodic_subsolution
      hf_per hv_per hA_per hr_pos hr_q hε_pos hW_per hW_lip.continuous hW_sub hφ hWx₀ hF_le hφ_ann
    have hwb_bnd : ∀ y, -M / δ ≤ w_bump y ∧ w_bump y ≤ M / δ := fun y ↦
      ⟨(hW_bnd y).1.trans (hwb_ge y), discounted_hjb_comparison_periodic hc₀ hδ hf_per hv_per
        hf_lip hv_lip hA_lip hA_coerc hwb_per (fun _ _ ↦ rfl) hwb_sub hw_plus_sup y⟩
    have hwb_sub_M : SubSol (ergF f v A M) w_bump := isFirstOrderViscositySubsolutionOn_iff.mpr
      ⟨hwb_sub.continuousOn, fun ψ y₁ hψ ht ↦ by
        have h1 := (isFirstOrderViscositySubsolutionOn_iff.mp hwb_sub).2 ψ y₁ hψ ht
        have : -M ≤ δ * w_bump y₁ := by nlinarith [(hwb_bnd y₁).1, div_mul_cancel₀ (-M) hδ.ne']
        dsimp only [discF, ergF] at h1 ⊢; linarith⟩
    have hwb_lip : LipschitzWith L₀ w_bump :=
      lipschitzWith_of_viscosity_subsolution_coercive hc₀ hMf hMv hA_coerc
        ⟨M / δ, fun y ↦ abs_le.mpr ⟨by rw [← neg_div]; exact (hwb_bnd y).1, (hwb_bnd y).2⟩⟩
        hwb_sub_M
    linarith [hW_ge w_bump ⟨hwb_per, hwb_lip, hwb_bnd, hwb_sub⟩ x₀]
  refine ⟨W, ⟨hW_per, isFirstOrderViscositySolutionOn_iff.mpr ⟨hW_sub, hW_sup⟩, hW_lip, hW_abs⟩, ?_⟩
  rintro W' ⟨hW'_per, hW'_sol, _, _⟩; ext y
  exact le_antisymm
    (discounted_hjb_comparison_periodic hc₀ hδ hf_per hv_per hf_lip hv_lip hA_lip hA_coerc hW'_per
      hW_per (isFirstOrderViscositySolutionOn_iff.mp hW'_sol).1 hW_sup y)
    (discounted_hjb_comparison_periodic hc₀ hδ hf_per hv_per hf_lip hv_lip hA_lip hA_coerc hW_per
      hW'_per hW_sub (isFirstOrderViscositySolutionOn_iff.mp hW'_sol).2 y)

/-- Regularity, periodicity, and Lipschitz reduction of `statTiltedPotential` to
`quadHamiltonian`. -/
theorem statTiltedPotential_quad_regularity {γ₀ ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {ρ : EuclideanSpace ℝ ι → ℝ} {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hρ_c2 : ContDiff ℝ 2 ρ) (hρ_pos : ∀ y, 0 < ρ y) (hρ_per : IsUnitPeriodic ρ)
    (hv_c2 : ContDiff ℝ 2 v) (hv_per : IsUnitPeriodic v)
    (hA_c1 : ContDiff ℝ 1 fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A y))
    (hA_per : IsUnitPeriodic A) (q : ℝ) :
    let f_q : EuclideanSpace ℝ ι → ℝ :=
      fun y ↦ statZeroOrderPotential γ₀ ρ₀ ρ y + q * entropyProdRate ρ v A y
    (∀ y p, statTiltedPotential γ₀ ρ₀ ρ v A q y p = quadHamiltonian f_q v A y p) ∧
    ContDiff ℝ 1 f_q ∧ IsUnitPeriodic f_q ∧ (∃ C_f, LipschitzWith C_f f_q) ∧
    (∃ C_v, LipschitzWith C_v v) ∧
    (∃ C_A, LipschitzWith C_A fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A y)) := by
  intro f_q
  have heq_pot : ∀ y p, statTiltedPotential γ₀ ρ₀ ρ v A q y p = quadHamiltonian f_q v A y p :=
    fun y p ↦ by simp only [statTiltedPotential_apply, quadHamiltonian_apply, f_q]; ring
  have hg_c1 : ContDiff ℝ 1 (logDensityGrad ρ) := by
    rw [show logDensityGrad ρ = fun z ↦ (toDual ℝ (Euc ι)).symm.toContinuousLinearMap
      (fderiv ℝ (fun u ↦ Real.log (ρ u)) z) from
        funext fun z ↦ (by rw [logDensityGrad_apply, gradient]; rfl)]
    exact ((toDual ℝ (Euc ι)).symm.toContinuousLinearMap.contDiff).comp
      ((hρ_c2.log fun z ↦ (hρ_pos z).ne').fderiv_right (by norm_num))
  have hdiv_c1 : ContDiff ℝ 1 (spatialDivergence v) := by
    rw [show spatialDivergence v = fun y ↦ ∑ i : ι, (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i)
      ((fderiv ℝ v y) (e₁ i)) from funext fun y ↦ (by rw [spatialDivergence_def]; rfl)]
    exact ContDiff.sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i).contDiff.comp
      ((hv_c2.fderiv_right (by norm_num)).clm_apply contDiff_const)
  have he_c1 : ContDiff ℝ 1 (entropyProdRate ρ v A) := by
    rw [show entropyProdRate ρ v A = fun y ↦ (1 / 2 : ℝ) * ⟪logDensityGrad ρ y,
      toCLM (A y) (logDensityGrad ρ y)⟫_ℝ + spatialDivergence v y from
        funext fun y ↦ (by rw [entropyProdRate_def, toCLM, Matrix.toEuclideanCLM_apply]; ring)]
    exact (contDiff_const.mul (hg_c1.inner ℝ (hA_c1.clm_apply hg_c1))).add hdiv_c1
  have hH0_c1 : ContDiff ℝ 1 (statZeroOrderPotential γ₀ ρ₀ ρ) := by
    rw [show statZeroOrderPotential γ₀ ρ₀ ρ = fun y ↦ γ₀ * Real.log (ρ y / ρ₀) from
      funext fun y ↦ statZeroOrderPotential_apply γ₀ ρ₀ ρ y]
    exact contDiff_const.mul
      (((hρ_c2.of_le (by norm_num)).div_const ρ₀).log fun z ↦ (div_pos (hρ_pos z) hρ₀).ne')
  have hf_c1 : ContDiff ℝ 1 f_q := hH0_c1.add (contDiff_const.mul he_c1)
  have hper_g : IsUnitPeriodic (logDensityGrad ρ) := fun y i ↦ by
    have hfd : fderiv ℝ (fun z ↦ Real.log (ρ z)) (y + e₁ i) = fderiv ℝ (fun z ↦ Real.log (ρ z)) y :=
      by rw [← fderiv_comp_add_right (𝕜 := ℝ) (e₁ i) (f := fun z ↦ Real.log (ρ z)) (x := y),
        show (fun z ↦ Real.log (ρ (z + e₁ i))) = fun z ↦ Real.log (ρ z) from
          funext fun z ↦ by rw [hρ_per z i]]
    simp only [logDensityGrad_apply, gradient, hfd]
  have hper_div : IsUnitPeriodic (spatialDivergence v) := fun y i ↦ by
    have hfd : fderiv ℝ v (y + e₁ i) = fderiv ℝ v y := by
      rw [← fderiv_comp_add_right (𝕜 := ℝ) (e₁ i) (f := v) (x := y),
        show (fun z ↦ v (z + e₁ i)) = v from funext fun z ↦ hv_per z i]
    simp only [spatialDivergence_def, hfd]
  have hf_per : IsUnitPeriodic f_q := fun y i ↦ by
    simp only [f_q, statZeroOrderPotential_apply, entropyProdRate_def, hρ_per y i, hper_g y i,
      hA_per y i, hper_div y i]
  exact ⟨heq_pot, hf_c1, hf_per, lipschitzWith_of_contDiff_one_periodic hf_c1 hf_per,
    lipschitzWith_of_contDiff_one_periodic (hv_c2.of_le (by norm_num)) hv_per,
    lipschitzWith_of_contDiff_one_periodic hA_c1 fun y i ↦ congrArg toCLM (hA_per y i)⟩

/-- **Existence and uniqueness of the periodic discounted tilted HJB viscosity solution**
(`\label{prop:var-mu}`, `\label{eq:lambda-var}`): for every `q : ℝ` and `δ > 0`, there exists a
unique `ℤ^ι`-periodic continuous viscosity solution `W_δ` of
`δ W_δ + H_q^{stat}(y, ∇W_δ) = 0`, uniformly `L`-Lipschitz and with `|δ W_δ| ≤ M`
independently of `δ`. -/
theorem existsUnique_discounted_tiltedHJB_viscosity
    {γ₀ ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {ρ : EuclideanSpace ℝ ι → ℝ} {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hρ_c2 : ContDiff ℝ 2 ρ) (hρ_pos : ∀ y, 0 < ρ y) (hρ_per : IsUnitPeriodic ρ)
    (hv_c2 : ContDiff ℝ 2 v) (hv_per : IsUnitPeriodic v)
    (hA_c1 : ContDiff ℝ 1 (fun y ↦ Matrix.toEuclideanCLM (𝕜 :=
      ℝ) (A y))) (hA_per : IsUnitPeriodic A)
    (hA_coerc : ∃ c₀ > 0, ∀ y p, c₀ * ‖p‖ ^ 2 ≤ ⟪p, (A y).toEuclideanLin p⟫_ℝ) (q : ℝ) :
    ∃ (L : ℝ≥0) (M : ℝ), 0 ≤ M ∧ ∀ δ : ℝ, 0 < δ →
      ∃! W : EuclideanSpace ℝ ι → ℝ, IsUnitPeriodic W ∧
        Viscosity.IsFirstOrderViscositySolutionOn Set.univ
          (discountedTiltedHJBF γ₀ ρ₀ ρ v A q δ) W ∧
        LipschitzWith L W ∧ ∀ y, |δ * W y| ≤ M := by
  obtain ⟨c₀, hc₀, hcoerc⟩ := hA_coerc
  obtain ⟨heq_pot, hf_c1, hf_per, ⟨C_f, hf_lip⟩, ⟨C_v, hv_lip⟩, ⟨C_A, hA_lip⟩⟩ :=
    statTiltedPotential_quad_regularity hρ₀ hρ_c2 hρ_pos hρ_per hv_c2 hv_per hA_c1 hA_per q
  set f_q : Euc ι → ℝ := fun y ↦ statZeroOrderPotential γ₀ ρ₀ ρ y + q * entropyProdRate ρ v A y
  obtain ⟨M, hM0, hMf⟩ := isUnitPeriodic_bounded_abs hf_c1.continuous hf_per
  obtain ⟨M_v, _, hMv⟩ := isUnitPeriodic_bounded_norm hv_lip.continuous hv_per
  refine ⟨⟨√(max 0 (4 * (M + M + M_v ^ 2 / c₀) / c₀)), Real.sqrt_nonneg _⟩, M, hM0, fun δ hδ ↦ ?_⟩
  rw [show discountedTiltedHJBF γ₀ ρ₀ ρ v A q δ = discF f_q v A δ from
    funext fun r ↦ congrArg (δ * r.2.1 + ·) (heq_pot r.1 r.2.2)]
  exact existsUnique_discounted_quadHJB_viscosity hc₀ hf_per hv_per hA_per hf_lip hv_lip hA_lip
    hcoerc hMf hMv hδ

end PerronExistence

/-! ### Theorem 4: Lions–Papanicolaou–Varadhan ergodic homogenization & vanishing discount -/

section ErgodicHomogenization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma ergodic_vanishing_discount_barrier {f : Euc ι → ℝ} {v : Euc ι → Euc ι}
    {A : Euc ι → Matrix ι ι ℝ} {C_f C_v C_A : ℝ≥0} {c₀ μ' : ℝ} (hc₀ : 0 < c₀)
    (hf_per : IsUnitPeriodic f) (hv_per : IsUnitPeriodic v) (hf_lip : LipschitzWith C_f f)
    (hv_lip : LipschitzWith C_v v) (hA_lip : LipschitzWith C_A fun y ↦ toCLM (A y))
    (hA_coerc : ∀ y p, c₀ * ‖p‖ ^ 2 ≤ ⟪p, (A y).toEuclideanLin p⟫_ℝ) {W' : Euc ι → ℝ}
    (hW'_per : IsUnitPeriodic W') (hW'_sol : Sol (ergF f v A μ') W') :
    ∃ C_W : ℝ, 0 ≤ C_W ∧ ∀ (δ : ℝ), 0 < δ → ∀ (W_δ : Euc ι → ℝ), IsUnitPeriodic W_δ →
      Sol (discF f v A δ) W_δ → ∀ y, |-(δ * W_δ y) - μ'| ≤ 2 * δ * C_W := by
  have hW'_cont : Continuous W' := continuousOn_univ.mp hW'_sol.continuousOn
  obtain ⟨C_W, hCW0, hCW⟩ := isUnitPeriodic_bounded_abs hW'_cont hW'_per
  refine ⟨C_W, hCW0, fun δ hδ W_δ hWδ_per hWδ_sol y ↦ ?_⟩
  let u_lo : Euc ι → ℝ := fun z ↦ W' z - μ' / δ - C_W
  let u_hi : Euc ι → ℝ := fun z ↦ W' z - μ' / δ + C_W
  have hlo_sub : SubSol (discF f v A δ) u_lo := isFirstOrderViscositySubsolutionOn_iff.mpr
    ⟨((hW'_cont.sub continuous_const).sub continuous_const).continuousOn, fun φ x₀ hφ htouch ↦ by
      let φ' : Euc ι → ℝ := fun z ↦ φ z + (μ' / δ + C_W)
      have ht : TouchesFromAboveOn Set.univ W' φ' x₀ := by
        rw [touchesFromAboveOn_iff, nhdsWithin_univ] at htouch ⊢
        refine ⟨mem_univ _, by dsimp only [φ', u_lo] at htouch ⊢; linarith, ?_⟩
        filter_upwards [htouch.2.2] with z hz; dsimp only [φ', u_lo] at hz ⊢; linarith
      have h1 := (isFirstOrderViscositySubsolutionOn_iff.mp
        (isFirstOrderViscositySolutionOn_iff.mp hW'_sol).1).2 φ' x₀ (hφ.add contDiffAt_const) ht
      rw [gradient_add_const (hφ.differentiableAt one_ne_zero)] at h1
      nlinarith [(abs_le.mp (hCW x₀)).2, div_mul_cancel₀ μ' hδ.ne']⟩
  have hhi_sup : SupSol (discF f v A δ) u_hi := isFirstOrderViscositySupersolutionOn_iff.mpr
    ⟨((hW'_cont.sub continuous_const).add continuous_const).continuousOn, fun φ x₀ hφ htouch ↦ by
      let φ' : Euc ι → ℝ := fun z ↦ φ z + (μ' / δ - C_W)
      have ht : TouchesFromBelowOn Set.univ W' φ' x₀ := by
        rw [touchesFromBelowOn_iff, nhdsWithin_univ] at htouch ⊢
        refine ⟨mem_univ _, by dsimp only [φ', u_hi] at htouch ⊢; linarith, ?_⟩
        filter_upwards [htouch.2.2] with z hz; dsimp only [φ', u_hi] at hz ⊢; linarith
      have h1 := (isFirstOrderViscositySupersolutionOn_iff.mp
        (isFirstOrderViscositySolutionOn_iff.mp hW'_sol).2).2 φ' x₀ (hφ.add contDiffAt_const) ht
      rw [gradient_add_const (hφ.differentiableAt one_ne_zero)] at h1
      nlinarith [(abs_le.mp (hCW x₀)).1, div_mul_cancel₀ μ' hδ.ne']⟩
  have hle1 := discounted_hjb_comparison_periodic hc₀ hδ hf_per hv_per hf_lip hv_lip hA_lip hA_coerc
    (fun z i ↦ by simp [u_lo, hW'_per z i]) hWδ_per hlo_sub
    (isFirstOrderViscositySolutionOn_iff.mp hWδ_sol).2 y
  have hle2 := discounted_hjb_comparison_periodic hc₀ hδ hf_per hv_per hf_lip hv_lip hA_lip hA_coerc
    hWδ_per (fun z i ↦ by simp [u_hi, hW'_per z i])
    (isFirstOrderViscositySolutionOn_iff.mp hWδ_sol).1 hhi_sup y
  have := abs_le.mp (hCW y); dsimp only [u_lo, u_hi] at hle1 hle2
  exact abs_le.mpr ⟨by nlinarith [div_mul_cancel₀ μ' hδ.ne'],
    by nlinarith [div_mul_cancel₀ μ' hδ.ne']⟩

private theorem exists_ergodic_quadHJB_viscosity_and_vanishing_discount {f : Euc ι → ℝ}
    {v : Euc ι → Euc ι} {A : Euc ι → Matrix ι ι ℝ} {C_f C_v C_A : ℝ≥0} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hf_per : IsUnitPeriodic f) (hv_per : IsUnitPeriodic v) (hA_per : IsUnitPeriodic A)
    (hf_lip : LipschitzWith C_f f) (hv_lip : LipschitzWith C_v v)
    (hA_lip : LipschitzWith C_A fun y ↦ toCLM (A y))
    (hA_coerc : ∀ y p, c₀ * ‖p‖ ^ 2 ≤ ⟪p, (A y).toEuclideanLin p⟫_ℝ) :
    ∃ (μ : ℝ) (W_q : Euc ι → ℝ) (L : ℝ≥0), IsUnitPeriodic W_q ∧ LipschitzWith L W_q ∧
      Sol (ergF f v A μ) W_q ∧
      (∀ (μ' : ℝ) (W' : Euc ι → ℝ), IsUnitPeriodic W' → Sol (ergF f v A μ') W' → μ' = μ) ∧
      (∃ C_W : ℝ, 0 ≤ C_W ∧ ∀ (δ : ℝ), 0 < δ → ∀ (W_δ : Euc ι → ℝ), IsUnitPeriodic W_δ →
        Sol (discF f v A δ) W_δ → ∀ y, |-(δ * W_δ y) - μ| ≤ 2 * δ * C_W) := by
  obtain ⟨M, _, hMf⟩ := isUnitPeriodic_bounded_abs hf_lip.continuous hf_per
  obtain ⟨M_v, _, hMv⟩ := isUnitPeriodic_bounded_norm hv_lip.continuous hv_per
  let L₀ : ℝ≥0 := ⟨√(max 0 (4 * (M + M + M_v ^ 2 / c₀) / c₀)), Real.sqrt_nonneg _⟩
  let δn : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ); have hδn_pos : ∀ n, 0 < δn n := fun n ↦ by positivity
  choose Wn hWn_per hWn_sol hWn_lip hWn_bnd using fun n ↦
    (existsUnique_discounted_quadHJB_viscosity hc₀ hf_per hv_per hA_per hf_lip hv_lip hA_lip
      hA_coerc hMf hMv (hδn_pos n)).exists
  let vn : ℕ → Euc ι → ℝ := fun n y ↦ Wn n y - Wn n 0
  let cn : ℕ → ℝ := fun n ↦ -(δn n * Wn n 0)
  have hvn_per : ∀ n, IsUnitPeriodic (vn n) := fun n y i ↦ by simp [vn, hWn_per n y i]
  have hvn_lip : ∀ n, LipschitzWith L₀ (vn n) := fun n ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [vn, Real.dist_eq] using (hWn_lip n).dist_le_mul x y
  obtain ⟨R_K, hRK⟩ := (isCompact_unitCube (ι := ι)).isBounded.subset_closedBall 0
  let B : ℝ := (L₀ : ℝ) * R_K
  have hvn_bnd : ∀ n y, |vn n y| ≤ B := fun n y ↦ by
    rw [show vn n y = vn n (fractVec y) by
      conv_lhs => rw [eq_fractVec_add_floor y]
      exact isUnitPeriodic_add_zsmul (hvn_per n) (fractVec y) (fun i ↦ ⌊y i⌋)]
    have hd := (hvn_lip n).dist_le_mul (fractVec y) 0
    rw [Real.dist_eq] at hd; simp only [vn, sub_self, sub_zero, dist_zero_right] at hd
    have hn : ‖fractVec y‖ ≤ R_K := by
      simpa [Metric.mem_closedBall] using hRK (fractVec_mem_unitCube y)
    exact hd.trans (mul_le_mul_of_nonneg_left hn (NNReal.coe_nonneg L₀))
  have : CompactSpace (unitCube ι) := isCompact_iff_compactSpace.mp isCompact_unitCube
  let fn : ℕ → BoundedContinuousFunction (unitCube ι) ℝ := fun n ↦
    BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ vn n x.1, (hvn_lip n).continuous.comp continuous_subtype_val⟩ (2 * B) fun x y ↦ by
        rw [Real.dist_eq]; change |vn n x.1 - vn n y.1| ≤ 2 * B
        have := abs_le.mp (hvn_bnd n x.1); have := abs_le.mp (hvn_bnd n y.1)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hA_comp : IsCompact (closure (Set.range fn)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-B) B) isCompact_Icc (Set.range fn)
      (by rintro _ x ⟨n, rfl⟩; exact abs_le.mp (hvn_bnd n x.1)) fun x ↦ ?_
    rw [Metric.equicontinuousAt_iff]; intro ε hε
    refine ⟨ε / ((L₀ : ℝ) + 1), by positivity, fun y hy ⟨_, n, rfl⟩ ↦ ?_⟩
    have hpos : (0 : ℝ) < (L₀ : ℝ) + 1 := by positivity
    have h2 : ((L₀ : ℝ) + 1) * dist x y < ε := by
      rw [dist_comm]; simpa [mul_div_cancel₀ _ hpos.ne'] using mul_lt_mul_of_pos_left hy hpos
    exact ((hvn_lip n).dist_le_mul x.1 y.1).trans_lt
      ((mul_le_mul_of_nonneg_right (by linarith) dist_nonneg).trans_lt h2)
  obtain ⟨g, _, k₁, hk₁_mono, hfn_lim⟩ := hA_comp.tendsto_subseq (fun n ↦ subset_closure ⟨n, rfl⟩)
  obtain ⟨μ, _, k₂, hk₂_mono, hcn_lim⟩ :=
    (isCompact_Icc (a := -M) (b := M)).tendsto_subseq (x := fun n ↦ cn (k₁ n)) (fun n ↦ by
      have := abs_le.mp (hWn_bnd (k₁ n) 0)
      exact ⟨by dsimp only [cn]; linarith, by dsimp only [cn]; linarith⟩)
  let k : ℕ → ℕ := k₁ ∘ k₂
  have hfk_lim : Tendsto (fun m ↦ fn (k m)) atTop (𝓝 g) := hfn_lim.comp hk₂_mono.tendsto_atTop
  have hδk_lim : Tendsto (fun m ↦ δn (k m)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (hk₁_mono.comp hk₂_mono).tendsto_atTop
  let W_q : Euc ι → ℝ := fun y ↦ g ⟨fractVec y, fractVec_mem_unitCube y⟩
  have hvk_unif : TendstoUniformly (fun m ↦ vn (k m)) W_q atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hfk_lim) ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm y ↦ ?_⟩
    rw [dist_comm, show vn (k m) y = fn (k m) ⟨fractVec y, fractVec_mem_unitCube y⟩ by
      change vn (k m) y = vn (k m) (fractVec y); conv_lhs => rw [eq_fractVec_add_floor y]
      exact isUnitPeriodic_add_zsmul (hvn_per (k m)) (fractVec y) (fun i ↦ ⌊y i⌋)]
    exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt (hN m hm)
  have hvk_pt : ∀ y, Tendsto (fun m ↦ vn (k m) y) atTop (𝓝 (W_q y)) := fun y ↦ hvk_unif.tendsto_at y
  have hWq_per : IsUnitPeriodic W_q := fun y i ↦ by
    have h1 := hvk_pt (y + e₁ i)
    rw [show (fun m ↦ vn (k m) (y + e₁ i)) = fun m ↦ vn (k m) y from
      funext fun m ↦ hvn_per (k m) y i] at h1
    exact tendsto_nhds_unique h1 (hvk_pt y)
  have hWq_lip : LipschitzWith L₀ W_q := LipschitzWith.of_dist_le_mul fun x y ↦
    le_of_tendsto ((hvk_pt x).dist (hvk_pt y))
      (Eventually.of_forall fun m ↦ (hvn_lip (k m)).dist_le_mul x y)
  have hH_cont : Continuous fun q : Euc ι × ℝ × Euc ι ↦ quadHamiltonian f v A q.1 q.2.2 :=
    (continuous_quadHamiltonian_triple hf_lip.continuous hv_lip.continuous hA_lip.continuous
      0).congr fun q ↦ by simp
  have htot_lim : ∀ (φ : Euc ι → ℝ) (x₀ : Euc ι) (xs : ℕ → Euc ι), ContDiff ℝ 1 φ →
      Tendsto xs atTop (𝓝 x₀) → Tendsto (fun m ↦ δn (k m) * vn (k m) (xs m) +
        quadHamiltonian f v A (xs m) (gradient φ (xs m)) - cn (k m))
        atTop (𝓝 (quadHamiltonian f v A x₀ (gradient φ x₀) - μ)) := fun φ x₀ xs hφ hxs ↦ by
    have hδv : Tendsto (fun m ↦ δn (k m) * vn (k m) (xs m)) atTop (𝓝 0) :=
      squeeze_zero_norm (a := fun m ↦ δn (k m) * B) (fun m ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hδn_pos (k m)).le, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hvn_bnd (k m) (xs m)) (hδn_pos (k m)).le)
        (by simpa using hδk_lim.mul_const B)
    have hH := (hH_cont.tendsto (x₀, 0, gradient φ x₀)).comp (hxs.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (((hφ.continuous_gradient one_ne_zero).tendsto x₀).comp hxs)))
    simpa only [zero_add, k, Function.comp_apply] using (hδv.add hH).sub hcn_lim
  have hvk_loc := hvk_unif.tendstoLocallyUniformly.tendstoLocallyUniformlyOn (s := Set.univ)
  have hWq_sub : SubSol (ergF f v A μ) W_q := isFirstOrderViscositySubsolutionOn_iff_strict.mpr
    ⟨hWq_lip.continuous.continuousOn, fun φ x₀ hφ hstrict ↦ by
      obtain ⟨N, xs, hxs_lim, hxs_touch⟩ :=
        exists_touchesFromAboveOn_of_tendstoLocallyUniformlyOn isOpen_univ
          (fun m ↦ (hvn_lip (k m)).continuous.continuousOn) hvk_loc
          (Eventually.of_forall fun _ ↦ hφ.continuous.continuousAt) hstrict
      refine le_of_tendsto (htot_lim φ x₀ xs hφ hxs_lim) ?_
      filter_upwards [Filter.eventually_ge_atTop N] with m hm
      let ψW : Euc ι → ℝ := fun y ↦ φ y + ((vn (k m) (xs m) - φ (xs m)) + Wn (k m) 0)
      have ht : TouchesFromAboveOn Set.univ (Wn (k m)) ψW (xs m) := by
        have h := (hxs_touch m hm).2; rw [touchesFromAboveOn_iff, nhdsWithin_univ] at h ⊢
        refine ⟨mem_univ _, by simp only [ψW, vn]; ring, ?_⟩
        filter_upwards [h.2.2] with y hy; dsimp only [ψW, vn] at hy ⊢; linarith
      have hsub := (isFirstOrderViscositySubsolutionOn_iff.mp
        (isFirstOrderViscositySolutionOn_iff.mp (hWn_sol (k m))).1).2
        ψW (xs m) (hφ.add contDiff_const).contDiffAt ht
      rw [gradient_add_const (hφ.differentiable one_ne_zero _)] at hsub
      dsimp only [discF, vn, cn] at hsub ⊢; linarith⟩
  have hWq_sup : SupSol (ergF f v A μ) W_q := isFirstOrderViscositySupersolutionOn_iff_strict.mpr
    ⟨hWq_lip.continuous.continuousOn, fun φ x₀ hφ hstrict ↦ by
      obtain ⟨N, xs, hxs_lim, hxs_touch⟩ :=
        exists_touchesFromBelowOn_of_tendstoLocallyUniformlyOn isOpen_univ
          (fun m ↦ (hvn_lip (k m)).continuous.continuousOn) hvk_loc
          (Eventually.of_forall fun _ ↦ hφ.continuous.continuousAt) hstrict
      refine ge_of_tendsto (htot_lim φ x₀ xs hφ hxs_lim) ?_
      filter_upwards [Filter.eventually_ge_atTop N] with m hm
      let ψW : Euc ι → ℝ := fun y ↦ φ y + ((vn (k m) (xs m) - φ (xs m)) + Wn (k m) 0)
      have ht : TouchesFromBelowOn Set.univ (Wn (k m)) ψW (xs m) := by
        have h := (hxs_touch m hm).2; rw [touchesFromBelowOn_iff, nhdsWithin_univ] at h ⊢
        refine ⟨mem_univ _, by simp only [ψW, vn]; ring, ?_⟩
        filter_upwards [h.2.2] with y hy; dsimp only [ψW, vn] at hy ⊢; linarith
      have hsup := (isFirstOrderViscositySupersolutionOn_iff.mp
        (isFirstOrderViscositySolutionOn_iff.mp (hWn_sol (k m))).2).2
        ψW (xs m) (hφ.add contDiff_const).contDiffAt ht
      rw [gradient_add_const (hφ.differentiable one_ne_zero _)] at hsup
      dsimp only [discF, vn, cn] at hsup ⊢; linarith⟩
  have hWq_sol := isFirstOrderViscositySolutionOn_iff.mpr ⟨hWq_sub, hWq_sup⟩
  obtain ⟨C_W, hCW0, hrate⟩ :=
    ergodic_vanishing_discount_barrier hc₀ hf_per hv_per hf_lip hv_lip hA_lip hA_coerc
      hWq_per hWq_sol
  refine ⟨μ, W_q, L₀, hWq_per, hWq_lip, hWq_sol, ?_, ⟨C_W, hCW0, hrate⟩⟩
  intro μ' W' hW'_per hW'_sol
  obtain ⟨C_W', _, hrate'⟩ :=
    ergodic_vanishing_discount_barrier hc₀ hf_per hv_per hf_lip hv_lip hA_lip hA_coerc
      hW'_per hW'_sol
  have hlim_of : ∀ (a C : ℝ), (∀ n, |-(δn n * Wn n 0) - a| ≤ 2 * δn n * C) →
      Tendsto (fun n ↦ -(δn n * Wn n 0)) atTop (𝓝 a) := fun a C hbd ↦
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa [Real.norm_eq_abs] using hbd n)
      (by simpa [δn] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2).mul_const C))
  exact tendsto_nhds_unique
    (hlim_of μ' C_W' fun n ↦ hrate' (δn n) (hδn_pos n) (Wn n) (hWn_per n) (hWn_sol n) 0)
    (hlim_of μ C_W fun n ↦ hrate (δn n) (hδn_pos n) (Wn n) (hWn_per n) (hWn_sol n) 0)

/-- **Lions–Papanicolaou–Varadhan (1987) ergodic homogenization and vanishing-discount limit**
(`\label{prop:var-mu}`, `\label{eq:lambda-var}`): without assuming existence of any classical
`C¹` eigenfunction or discounted solution, there exists a unique ergodic eigenvalue `μ : ℝ` and a
`ℤ^ι`-periodic Lipschitz viscosity solution `W_q` of `H_q^{stat}(y, ∇W_q) = μ`, and for every
family `W_δ` of `ℤ^ι`-periodic continuous viscosity solutions of the discounted equation
`δ W_δ + H_q^{stat}(y, ∇W_δ) = 0`, `-(δ * W_δ(y)) → μ` uniformly in `y` as `δ → 0⁺`. -/
theorem exists_ergodic_tiltedHJB_viscosity_and_vanishing_discount
    {γ₀ ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {ρ : EuclideanSpace ℝ ι → ℝ} {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hρ_c2 : ContDiff ℝ 2 ρ) (hρ_pos : ∀ y, 0 < ρ y) (hρ_per : IsUnitPeriodic ρ)
    (hv_c2 : ContDiff ℝ 2 v) (hv_per : IsUnitPeriodic v)
    (hA_c1 : ContDiff ℝ 1 (fun y ↦ Matrix.toEuclideanCLM (𝕜 :=
      ℝ) (A y))) (hA_per : IsUnitPeriodic A)
    (hA_coerc : ∃ c₀ > 0, ∀ y p, c₀ * ‖p‖ ^ 2 ≤ ⟪p, (A y).toEuclideanLin p⟫_ℝ) (q : ℝ) :
    ∃ (μ : ℝ) (W_q : EuclideanSpace ℝ ι → ℝ) (L : ℝ≥0),
      IsUnitPeriodic W_q ∧ LipschitzWith L W_q ∧
      Viscosity.IsFirstOrderViscositySolutionOn Set.univ
        (ergodicTiltedHJBF γ₀ ρ₀ ρ v A q μ) W_q ∧
      (∀ (μ' : ℝ) (W' : EuclideanSpace ℝ ι → ℝ), IsUnitPeriodic W' →
        Viscosity.IsFirstOrderViscositySolutionOn Set.univ
          (ergodicTiltedHJBF γ₀ ρ₀ ρ v A q μ') W' → μ' = μ) ∧
      (∃ C_W : ℝ, 0 ≤ C_W ∧ ∀ (δ : ℝ), 0 < δ → ∀ (W_δ : EuclideanSpace ℝ ι → ℝ),
        IsUnitPeriodic W_δ →
        Viscosity.IsFirstOrderViscositySolutionOn Set.univ
          (discountedTiltedHJBF γ₀ ρ₀ ρ v A q δ) W_δ →
        ∀ y, |-(δ * W_δ y) - μ| ≤ 2 * δ * C_W) ∧
      (∀ (W_δ : ℝ → EuclideanSpace ℝ ι → ℝ),
        (∀ δ : ℝ, 0 < δ → IsUnitPeriodic (W_δ δ) ∧
          Viscosity.IsFirstOrderViscositySolutionOn Set.univ
            (discountedTiltedHJBF γ₀ ρ₀ ρ v A q δ) (W_δ δ)) →
        ∀ y, Tendsto (fun δ : ℝ ↦ -(δ * W_δ δ y)) (𝓝[>] 0) (𝓝 μ)) := by
  obtain ⟨c₀, hc₀, hcoerc⟩ := hA_coerc
  obtain ⟨heq_pot, _, hf_per, ⟨C_f, hf_lip⟩, ⟨C_v, hv_lip⟩, ⟨C_A, hA_lip⟩⟩ :=
    statTiltedPotential_quad_regularity hρ₀ hρ_c2 hρ_pos hρ_per hv_c2 hv_per hA_c1 hA_per q
  set f_q : Euc ι → ℝ := fun y ↦ statZeroOrderPotential γ₀ ρ₀ ρ y + q * entropyProdRate ρ v A y
  obtain ⟨μ, W_q, L, hWq_per, hWq_lip, hWq_sol, hμ_uniq, ⟨C_W, hCW0, hrate⟩⟩ :=
    exists_ergodic_quadHJB_viscosity_and_vanishing_discount hc₀ hf_per hv_per hA_per
      hf_lip hv_lip hA_lip hcoerc
  have hF_erg : ∀ μ' : ℝ, ergodicTiltedHJBF γ₀ ρ₀ ρ v A q μ' = ergF f_q v A μ' :=
    fun μ' ↦ funext fun r ↦ congrArg (· - μ') (heq_pot r.1 r.2.2)
  have hF_disc : ∀ δ : ℝ, discountedTiltedHJBF γ₀ ρ₀ ρ v A q δ = discF f_q v A δ :=
    fun δ ↦ funext fun r ↦ congrArg (δ * r.2.1 + ·) (heq_pot r.1 r.2.2)
  refine ⟨μ, W_q, L, hWq_per, hWq_lip, by rwa [hF_erg μ],
    fun μ' W' hW'_per hW'_sol ↦ hμ_uniq μ' W' hW'_per (by rwa [hF_erg μ'] at hW'_sol),
    ⟨C_W, hCW0, fun δ hδ W_δ hWδ_per hWδ_sol y ↦
      hrate δ hδ W_δ hWδ_per (by rwa [hF_disc δ] at hWδ_sol) y⟩, fun W_δ hWδ y ↦ ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  refine ⟨ε / (2 * C_W + 1), by positivity, fun δ hδ_pos hδ_lt ↦ ?_⟩
  have hpos : 0 < δ := Set.mem_Ioi.mp hδ_pos
  have hbound := hrate δ hpos (W_δ δ) (hWδ δ hpos).1 (by rw [← hF_disc δ]; exact (hWδ δ hpos).2) y
  rw [Real.dist_eq] at hδ_lt ⊢; rw [sub_zero, abs_of_pos hpos] at hδ_lt
  have hden : 0 < 2 * C_W + 1 := by positivity
  have : δ * (2 * C_W + 1) < ε := by
    simpa [div_mul_cancel₀ _ hden.ne'] using mul_lt_mul_of_pos_right hδ_lt hden
  exact hbound.trans_lt (by nlinarith)

end ErgodicHomogenization

end Papers.arxiv_2609_19679
