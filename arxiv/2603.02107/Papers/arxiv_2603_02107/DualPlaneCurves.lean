module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydın and Rafael López,
   "Generalization of the catenary in the Dual plane", arXiv:2603.02107 (v1),
   https://arxiv.org/abs/2603.02107. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.DualNumber
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Dual Plane Algebra, Admissible Curves, and Dual Frenet Apparatus

Foundational differential-geometric infrastructure under standard Lean axioms for curves in the
$n$-dimensional dual space $\mathbb{D}^n$ and the dual plane $\mathbb{D}^2$:

1. **Dual space & dual plane carriers**: `realPart` and `dualPart` as continuous $\mathbb{R}$-linear
   projections into `EuclideanSpace ℝ (Fin n)`, constructors `dualNum` and `mkDualVec`, planar
   helper `vec2`, counterclockwise rotations `rot90` and `dualRot90`, and hyperbolic secant `sech`.
2. **Dual Euclidean geometry & dual real powers**: $\mathbb{D}$-bilinear inner product `dualInner`,
   dual norm `dualNorm`, unit dual vectors `IsUnitDualVec` and orthonormal frame expansion,
   canonical vertical unit dual vector `canonicalUnitDualVec`, explicit dual division
   `dual_mul_inv_eq`, and first-order Taylor power `dualRpow` with its chain-rule derivative.
3. **Smooth & admissible curves on `[a, b]`**: velocity splitting, regular Euclidean curves
   `IsRealRegularCurveOn`, admissible dual curves `IsAdmissibleCurveOn`, real-valued dual speed,
   smooth arc-length reparametrization equivalence, and `dualGraphCurve` admissibility.
4. **Planar & dual Frenet apparatus**: `realUnitTangent`, `realUnitNormal`, `realSignedCurvature`,
   `dualUnitTangent`, `dualUnitNormal`, `normalDualSpeed`, `dualCurvature`, Frenet equations,
   unit-speed and orientation-preserving reparametrization formulas, and graph curvature formulas.

## Main declarations

- `Papers.arxiv_2603_02107.DualSpace`, `Papers.arxiv_2603_02107.DualPlane`,
  `Papers.arxiv_2603_02107.dualNum`, `Papers.arxiv_2603_02107.realPart`,
  `Papers.arxiv_2603_02107.dualPart`, `Papers.arxiv_2603_02107.mkDualVec`,
  `Papers.arxiv_2603_02107.vec2`, `Papers.arxiv_2603_02107.rot90`,
  `Papers.arxiv_2603_02107.dualRot90`, `Papers.arxiv_2603_02107.sech`.
- `Papers.arxiv_2603_02107.dualInner`, `Papers.arxiv_2603_02107.dualNorm`,
  `Papers.arxiv_2603_02107.IsUnitDualVec`, `Papers.arxiv_2603_02107.canonicalUnitDualVec`,
  `Papers.arxiv_2603_02107.dual_mul_inv_eq`, `Papers.arxiv_2603_02107.dualRpow`.
- `Papers.arxiv_2603_02107.IsRealRegularCurveOn`, `Papers.arxiv_2603_02107.IsAdmissibleCurveOn`,
  `Papers.arxiv_2603_02107.isAdmissibleCurveOn_iff_exists_arcLengthReparam`,
  `Papers.arxiv_2603_02107.dualGraphCurve`,
  `Papers.arxiv_2603_02107.isAdmissibleCurveOn_dualGraphCurve_iff`.
- `Papers.arxiv_2603_02107.realUnitTangent`, `Papers.arxiv_2603_02107.realUnitNormal`,
  `Papers.arxiv_2603_02107.realSignedCurvature`, `Papers.arxiv_2603_02107.dualUnitTangent`,
  `Papers.arxiv_2603_02107.dualUnitNormal`, `Papers.arxiv_2603_02107.dualCurvature`,
  `Papers.arxiv_2603_02107.IsAdmissibleCurveOn.dualCurvature_of_unitSpeed`,
  `Papers.arxiv_2603_02107.dualCurvature_dualGraphCurve`.

## Source correspondence

- `dualstationary.tex`: Section 1 (lines 76–103), Section 2
  (lines 121–133, 181–203), and Section 3 (lines 397–453, 469–484, Lemma 3.1, Eqs. (18), (19)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_02107

open Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace

/-! ### 1. Dual Space, Dual Plane, Planar Rotation, and Hyperbolic Secant -/

/-- The $n$-dimensional dual module $\mathbb{D}^n = (\mathbb{R}[\varepsilon])^n$. -/
abbrev DualSpace (n : ℕ) : Type := Fin n → DualNumber ℝ
/-- The dual plane $\mathbb{D}^2 = (\mathbb{R}[\varepsilon])^2$. -/
abbrev DualPlane : Type := DualSpace 2

/-- Constructs the dual number $a + \varepsilon b \in \mathbb{R}[\varepsilon]$. -/
def dualNum (a b : ℝ) : DualNumber ℝ := TrivSqZeroExt.inl a + TrivSqZeroExt.inr b

theorem dualNum_def (a b : ℝ) : dualNum a b = TrivSqZeroExt.inl a + TrivSqZeroExt.inr b := by rfl
@[simp, grind =] theorem fst_dualNum (a b : ℝ) : (dualNum a b).fst = a := add_zero a
@[simp, grind =] theorem snd_dualNum (a b : ℝ) : (dualNum a b).snd = b := zero_add b
@[simp, grind =] theorem dualNum_fst_snd (z : DualNumber ℝ) : dualNum z.fst z.snd = z :=
  TrivSqZeroExt.inl_fst_add_inr_snd_eq z

/-- Continuous $\mathbb{R}$-linear projection extracting the Euclidean real part
$\vec{u} \in \mathbb{R}^n$ of $\vec{u} + \varepsilon \vec{v} \in \mathbb{D}^n$. -/
noncomputable def realPartCLM (n : ℕ) : DualSpace n →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun u := WithLp.toLp 2 fun i ↦ (u i).fst
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  cont := (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun i ↦ TrivSqZeroExt.continuous_fst.comp (continuous_apply i)

/-- Continuous $\mathbb{R}$-linear projection extracting the Euclidean dual part
$\vec{v} \in \mathbb{R}^n$ of $\vec{u} + \varepsilon \vec{v} \in \mathbb{D}^n$. -/
noncomputable def dualPartCLM (n : ℕ) : DualSpace n →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun u := WithLp.toLp 2 fun i ↦ (u i).snd
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  cont := (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun i ↦ TrivSqZeroExt.continuous_snd.comp (continuous_apply i)

/-- The Euclidean real part $\mathrm{Re}(\mathbf{u}) \in \mathbb{R}^n$ of
$\mathbf{u} \in \mathbb{D}^n$. -/
noncomputable def realPart {n : ℕ} (u : DualSpace n) : EuclideanSpace ℝ (Fin n) := realPartCLM n u
/-- The Euclidean dual part $\mathrm{Du}(\mathbf{u}) \in \mathbb{R}^n$ of
$\mathbf{u} \in \mathbb{D}^n$. -/
noncomputable def dualPart {n : ℕ} (u : DualSpace n) : EuclideanSpace ℝ (Fin n) := dualPartCLM n u

theorem realPart_def {n : ℕ} (u : DualSpace n) : realPart u = realPartCLM n u := by rfl
theorem dualPart_def {n : ℕ} (u : DualSpace n) : dualPart u = dualPartCLM n u := by rfl
@[simp, grind =] theorem realPartCLM_apply {n : ℕ} (u : DualSpace n) :
    realPartCLM n u = realPart u := by rfl
@[simp, grind =] theorem dualPartCLM_apply {n : ℕ} (u : DualSpace n) :
    dualPartCLM n u = dualPart u := by rfl
@[simp, grind =] theorem realPart_apply {n : ℕ} (u : DualSpace n) (i : Fin n) :
    realPart u i = (u i).fst := by rfl
@[simp, grind =] theorem dualPart_apply {n : ℕ} (u : DualSpace n) (i : Fin n) :
    dualPart u i = (u i).snd := by rfl

/-- Constructs $\vec{u} + \varepsilon \vec{v} \in \mathbb{D}^n$ from $\vec{u}, \vec{v} \in
\mathbb{R}^n$. -/
def mkDualVec {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : DualSpace n := fun i ↦ dualNum (u i) (v i)

theorem mkDualVec_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    mkDualVec u v = fun i ↦ dualNum (u i) (v i) := by rfl
@[simp, grind =] theorem mkDualVec_apply {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    mkDualVec u v i = dualNum (u i) (v i) := by rfl

/-- Two dual vectors in $\mathbb{D}^n$ agree when their real and dual Euclidean parts agree. -/
@[ext] theorem dualSpace_ext {n : ℕ} {u w : DualSpace n}
    (hr : realPart u = realPart w) (hd : dualPart u = dualPart w) : u = w := by
  funext i
  exact TrivSqZeroExt.ext (congrArg (fun p : EuclideanSpace ℝ (Fin n) ↦ p i) hr)
    (congrArg (fun p : EuclideanSpace ℝ (Fin n) ↦ p i) hd)

@[simp, grind =] theorem realPart_mkDualVec {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    realPart (mkDualVec u v) = u := by ext i; simp
@[simp, grind =] theorem dualPart_mkDualVec {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    dualPart (mkDualVec u v) = v := by ext i; simp
@[simp, grind =] theorem mkDualVec_realPart_dualPart {n : ℕ} (u : DualSpace n) :
    mkDualVec (realPart u) (dualPart u) = u := by ext <;> simp
@[simp, grind =] theorem realPart_zero {n : ℕ} : realPart (0 : DualSpace n) = 0 :=
  (realPartCLM n).map_zero
@[simp, grind =] theorem dualPart_zero {n : ℕ} : dualPart (0 : DualSpace n) = 0 :=
  (dualPartCLM n).map_zero
@[simp, grind =] theorem mkDualVec_zero_zero {n : ℕ} :
    mkDualVec (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by ext <;> simp
@[simp, grind =] theorem realPart_add {n : ℕ} (u w : DualSpace n) :
    realPart (u + w) = realPart u + realPart w := (realPartCLM n).map_add u w
@[simp, grind =] theorem dualPart_add {n : ℕ} (u w : DualSpace n) :
    dualPart (u + w) = dualPart u + dualPart w := (dualPartCLM n).map_add u w
@[simp, grind =] theorem realPart_sub {n : ℕ} (u w : DualSpace n) :
    realPart (u - w) = realPart u - realPart w := (realPartCLM n).map_sub u w
@[simp, grind =] theorem dualPart_sub {n : ℕ} (u w : DualSpace n) :
    dualPart (u - w) = dualPart u - dualPart w := (dualPartCLM n).map_sub u w
@[simp, grind =] theorem realPart_neg {n : ℕ} (u : DualSpace n) :
    realPart (-u) = -realPart u := (realPartCLM n).map_neg u
@[simp, grind =] theorem dualPart_neg {n : ℕ} (u : DualSpace n) :
    dualPart (-u) = -dualPart u := (dualPartCLM n).map_neg u
@[simp, grind =] theorem realPart_smul {n : ℕ} (c : ℝ) (u : DualSpace n) :
    realPart (c • u) = c • realPart u := (realPartCLM n).map_smul c u
@[simp, grind =] theorem dualPart_smul {n : ℕ} (c : ℝ) (u : DualSpace n) :
    dualPart (c • u) = c • dualPart u := (dualPartCLM n).map_smul c u
@[simp, grind =] theorem realPart_dualSmul {n : ℕ} (z : DualNumber ℝ) (u : DualSpace n) :
    realPart (z • u) = z.fst • realPart u := by ext i; simp [Pi.smul_apply, smul_eq_mul]
@[simp, grind =] theorem dualPart_dualSmul {n : ℕ} (z : DualNumber ℝ) (u : DualSpace n) :
    dualPart (z • u) = z.fst • dualPart u + z.snd • realPart u := by
  ext i; simp [Pi.smul_apply, smul_eq_mul]
@[simp, grind =] theorem mkDualVec_add {n : ℕ} (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin n)) :
    mkDualVec (u₁ + u₂) (v₁ + v₂) = mkDualVec u₁ v₁ + mkDualVec u₂ v₂ := by ext <;> simp
@[simp, grind =] theorem mkDualVec_sub {n : ℕ} (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin n)) :
    mkDualVec (u₁ - u₂) (v₁ - v₂) = mkDualVec u₁ v₁ - mkDualVec u₂ v₂ := by ext <;> simp
@[simp, grind =] theorem mkDualVec_neg {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    mkDualVec (-u) (-v) = -mkDualVec u v := by ext <;> simp
@[simp, grind =] theorem mkDualVec_smul {n : ℕ} (c : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    mkDualVec (c • u) (c • v) = c • mkDualVec u v := by ext <;> simp
theorem mkDualVec_eq_add_eps_smul {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    mkDualVec u v = mkDualVec u 0 + (DualNumber.eps : DualNumber ℝ) • mkDualVec v 0 := by
  ext <;> simp

/-- Constructs the planar Euclidean vector $(x, y) \in \mathbb{R}^2$. -/
def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

theorem vec2_def (x y : ℝ) : vec2 x y = WithLp.toLp 2 ![x, y] := by rfl
@[simp, grind =] theorem vec2_apply_zero (x y : ℝ) : vec2 x y 0 = x := by rfl
@[simp, grind =] theorem vec2_apply_one (x y : ℝ) : vec2 x y 1 = y := by rfl
theorem vec2_eta (p : EuclideanSpace ℝ (Fin 2)) : vec2 (p 0) (p 1) = p := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] theorem inner_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪vec2 x₁ y₁, vec2 x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
@[grind =] theorem norm_sq_vec2 (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
@[simp, grind =] theorem norm_vec2 (x y : ℝ) : ‖vec2 x y‖ = √(x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (vec2 x y)), norm_sq_vec2]
@[simp, grind =] theorem vec2_zero : vec2 0 0 = 0 := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem vec2_add (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 (x₁ + x₂) (y₁ + y₂) = vec2 x₁ y₁ + vec2 x₂ y₂ := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem vec2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 (x₁ - x₂) (y₁ - y₂) = vec2 x₁ y₁ - vec2 x₂ y₂ := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem vec2_neg (x y : ℝ) : vec2 (-x) (-y) = -vec2 x y := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] theorem vec2_smul (c x y : ℝ) : vec2 (c * x) (c * y) = c • vec2 x y := by
  ext i; fin_cases i <;> simp
@[grind =] theorem vec2_eq_iff {x₁ y₁ x₂ y₂ : ℝ} :
    vec2 x₁ y₁ = vec2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h,
    by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h⟩,
    fun ⟨hx, hy⟩ ↦ by subst hx hy; rfl⟩
@[grind =] theorem vec2_eq_zero_iff {x y : ℝ} : vec2 x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← vec2_zero, vec2_eq_iff]

/-- Counterclockwise $+90^\circ$ planar rotation $(x, y) \mapsto (-y, x)$ on
`EuclideanSpace ℝ (Fin 2)` as a continuous $\mathbb{R}$-linear map. -/
noncomputable def rot90 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := vec2 (-p 1) (p 0)
  map_add' _ _ := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  cont := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1).continuous).neg
    · exact (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0).continuous

theorem rot90_apply (p : EuclideanSpace ℝ (Fin 2)) : rot90 p = vec2 (-p 1) (p 0) := by rfl
@[simp, grind =] theorem rot90_vec2 (x y : ℝ) : rot90 (vec2 x y) = vec2 (-y) x := by rfl
@[simp, grind =] theorem norm_rot90 (p : EuclideanSpace ℝ (Fin 2)) : ‖rot90 p‖ = ‖p‖ := by
  rw [← vec2_eta p, rot90_vec2, norm_vec2, norm_vec2, neg_sq, add_comm]
@[simp, grind =] theorem inner_rot90_self (p : EuclideanSpace ℝ (Fin 2)) : ⟪rot90 p, p⟫_ℝ = 0 := by
  rw [← vec2_eta p, rot90_vec2, inner_vec2]; ring
@[simp, grind =] theorem inner_self_rot90 (p : EuclideanSpace ℝ (Fin 2)) : ⟪p, rot90 p⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_rot90_self]
@[simp, grind =] theorem inner_rot90_rot90 (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪rot90 p, rot90 q⟫_ℝ = ⟪p, q⟫_ℝ := by
  rw [← vec2_eta p, ← vec2_eta q, rot90_vec2, rot90_vec2, inner_vec2, inner_vec2]; ring
@[simp, grind =] theorem rot90_rot90 (p : EuclideanSpace ℝ (Fin 2)) : rot90 (rot90 p) = -p := by
  ext i; fin_cases i <;> simp [rot90_apply]

/-- Orthonormal frame expansion in $\mathbb{R}^2$ along a unit vector `u` and `rot90 u`. -/
theorem orthonormal_pair_rot90 {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (w : EuclideanSpace ℝ (Fin 2)) :
    w = ⟪u, w⟫_ℝ • u + ⟪rot90 u, w⟫_ℝ • rot90 u := by
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu; rw [← vec2_eta u, norm_sq_vec2, one_pow] at h; exact h
  rw [← vec2_eta u, ← vec2_eta w, rot90_vec2, inner_vec2, inner_vec2, ← vec2_smul, ← vec2_smul,
    ← vec2_add, vec2_eq_iff]
  exact ⟨by linear_combination w 0 * hu_sq.symm, by linear_combination w 1 * hu_sq.symm⟩

/-- Counterclockwise $+90^\circ$ dual rotation on `DualPlane`. -/
noncomputable def dualRot90 : DualPlane →L[ℝ] DualPlane where
  toFun u := mkDualVec (rot90 (realPart u)) (rot90 (dualPart u))
  map_add' _ _ := by simp [map_add]
  map_smul' _ _ := by simp [map_smul]
  cont := by
    refine continuous_pi fun i ↦ ?_
    have hr := (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) i).continuous.comp
      (rot90.continuous.comp (realPartCLM 2).continuous)
    have hd := (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) i).continuous.comp
      (rot90.continuous.comp (dualPartCLM 2).continuous)
    exact (TrivSqZeroExt.continuous_inl.comp hr).add (TrivSqZeroExt.continuous_inr.comp hd)

theorem dualRot90_apply (u : DualPlane) :
    dualRot90 u = mkDualVec (rot90 (realPart u)) (rot90 (dualPart u)) := by rfl
@[simp, grind =] theorem realPart_dualRot90 (u : DualPlane) :
    realPart (dualRot90 u) = rot90 (realPart u) := by simp [dualRot90_apply]
@[simp, grind =] theorem dualPart_dualRot90 (u : DualPlane) :
    dualPart (dualRot90 u) = rot90 (dualPart u) := by simp [dualRot90_apply]
@[simp, grind =] theorem dualRot90_mkDualVec (u v : EuclideanSpace ℝ (Fin 2)) :
    dualRot90 (mkDualVec u v) = mkDualVec (rot90 u) (rot90 v) := by simp [dualRot90_apply]
@[simp, grind =] theorem dualRot90_apply_zero (u : DualPlane) : dualRot90 u 0 = -u 1 := by
  ext <;> simp [dualRot90_apply, rot90_apply]
@[simp, grind =] theorem dualRot90_apply_one (u : DualPlane) : dualRot90 u 1 = u 0 := by
  ext <;> simp [dualRot90_apply, rot90_apply]
@[simp, grind =] theorem dualRot90_dualRot90 (u : DualPlane) :
    dualRot90 (dualRot90 u) = -u := by ext <;> simp
@[simp, grind =] theorem dualRot90_dualSmul (z : DualNumber ℝ) (u : DualPlane) :
    dualRot90 (z • u) = z • dualRot90 u := by funext i; fin_cases i <;> simp [Pi.smul_apply]

/-- Hyperbolic secant $\mathrm{sech}(x) = (\cosh x)^{-1}$ on $\mathbb{R}$. -/
noncomputable def sech (x : ℝ) : ℝ := (Real.cosh x)⁻¹

theorem sech_def (x : ℝ) : sech x = (Real.cosh x)⁻¹ := by rfl
theorem sech_pos (x : ℝ) : 0 < sech x := inv_pos.mpr (Real.cosh_pos x)
theorem sech_ne_zero (x : ℝ) : sech x ≠ 0 := (sech_pos x).ne'
@[simp, grind =] theorem sech_zero : sech 0 = 1 := by simp [sech_def]
@[simp, grind =] theorem sech_neg (x : ℝ) : sech (-x) = sech x := by simp [sech_def]
theorem sech_sq_add_tanh_sq (x : ℝ) : sech x ^ 2 + Real.tanh x ^ 2 = 1 := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hid := Real.cosh_sq_sub_sinh_sq x
  rw [sech_def, Real.tanh_eq_sinh_div_cosh]; field_simp; linarith
theorem one_sub_tanh_sq (x : ℝ) : 1 - Real.tanh x ^ 2 = sech x ^ 2 := by
  linarith [sech_sq_add_tanh_sq x]
theorem hasDerivAt_sech (x : ℝ) : HasDerivAt sech (-sech x * Real.tanh x) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  refine ((Real.hasDerivAt_cosh x).inv hc).congr_deriv ?_
  rw [sech_def, Real.tanh_eq_sinh_div_cosh]; field_simp
theorem contDiff_sech {m : ℕ∞ω} : ContDiff ℝ m sech :=
  Real.contDiff_cosh.inv fun x ↦ (Real.cosh_pos x).ne'

/-! ### 2. Dual Inner Product, Dual Norm, Unit Dual Vectors, Division, and Real Power -/

/-- The $\mathbb{D}$-bilinear Euclidean inner product
$\langle \mathbf{u}, \mathbf{w} \rangle = \sum_{i=1}^n u_i w_i$ on $\mathbb{D}^n$. -/
def dualInner {n : ℕ} (u w : DualSpace n) : DualNumber ℝ := ∑ i : Fin n, u i * w i

theorem dualInner_def {n : ℕ} (u w : DualSpace n) : dualInner u w = ∑ i : Fin n, u i * w i := by rfl
@[simp, grind =] theorem fst_dualInner {n : ℕ} (u w : DualSpace n) :
    (dualInner u w).fst = ⟪realPart u, realPart w⟫_ℝ := by
  rw [dualInner_def, TrivSqZeroExt.fst_sum, PiLp.inner_apply]; simp [mul_comm]
@[simp, grind =] theorem snd_dualInner {n : ℕ} (u w : DualSpace n) :
    (dualInner u w).snd = ⟪realPart u, dualPart w⟫_ℝ + ⟪dualPart u, realPart w⟫_ℝ := by
  rw [dualInner_def, TrivSqZeroExt.snd_sum, PiLp.inner_apply, PiLp.inner_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

theorem dualInner_eq {n : ℕ} (u w : DualSpace n) :
    dualInner u w =
      dualNum ⟪realPart u, realPart w⟫_ℝ
        (⟪realPart u, dualPart w⟫_ℝ + ⟪dualPart u, realPart w⟫_ℝ) := by ext <;> simp
theorem dualInner_comm {n : ℕ} (u w : DualSpace n) : dualInner u w = dualInner w u := by
  simp_rw [dualInner_def, mul_comm]
@[simp, grind =] theorem dualInner_zero_left {n : ℕ} (w : DualSpace n) : dualInner 0 w = 0 := by
  simp [dualInner_def]
@[simp, grind =] theorem dualInner_zero_right {n : ℕ} (u : DualSpace n) : dualInner u 0 = 0 := by
  simp [dualInner_def]
@[simp, grind =] theorem dualInner_add_left {n : ℕ} (u₁ u₂ w : DualSpace n) :
    dualInner (u₁ + u₂) w = dualInner u₁ w + dualInner u₂ w := by
  simp [dualInner_def, add_mul, Finset.sum_add_distrib]
@[simp, grind =] theorem dualInner_add_right {n : ℕ} (u w₁ w₂ : DualSpace n) :
    dualInner u (w₁ + w₂) = dualInner u w₁ + dualInner u w₂ := by
  simp [dualInner_def, mul_add, Finset.sum_add_distrib]
@[simp, grind =] theorem dualInner_neg_left {n : ℕ} (u w : DualSpace n) :
    dualInner (-u) w = -dualInner u w := by simp [dualInner_def]
@[simp, grind =] theorem dualInner_neg_right {n : ℕ} (u w : DualSpace n) :
    dualInner u (-w) = -dualInner u w := by simp [dualInner_def]
@[simp, grind =] theorem dualInner_sub_left {n : ℕ} (u₁ u₂ w : DualSpace n) :
    dualInner (u₁ - u₂) w = dualInner u₁ w - dualInner u₂ w := by simp [sub_eq_add_neg]
@[simp, grind =] theorem dualInner_sub_right {n : ℕ} (u w₁ w₂ : DualSpace n) :
    dualInner u (w₁ - w₂) = dualInner u w₁ - dualInner u w₂ := by simp [sub_eq_add_neg]
@[simp, grind =] theorem dualInner_smul_left {n : ℕ} (c : ℝ) (u w : DualSpace n) :
    dualInner (c • u) w = c • dualInner u w := by ext <;> simp [real_inner_smul_left, mul_add]
@[simp, grind =] theorem dualInner_smul_right {n : ℕ} (c : ℝ) (u w : DualSpace n) :
    dualInner u (c • w) = c • dualInner u w := by
  rw [dualInner_comm, dualInner_smul_left, dualInner_comm]
@[simp, grind =] theorem dualInner_dualSmul_left {n : ℕ} (z : DualNumber ℝ) (u w : DualSpace n) :
    dualInner (z • u) w = z * dualInner u w := by
  simp_rw [dualInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
@[simp, grind =] theorem dualInner_dualSmul_right {n : ℕ} (z : DualNumber ℝ) (u w : DualSpace n) :
    dualInner u (z • w) = z * dualInner u w := by
  rw [dualInner_comm, dualInner_dualSmul_left, dualInner_comm]
@[simp, grind =] theorem dualInner_dualRot90_self (u : DualPlane) :
    dualInner (dualRot90 u) u = 0 := by
  rw [dualInner_def, Fin.sum_univ_two, dualRot90_apply_zero, dualRot90_apply_one]; ring
@[simp, grind =] theorem dualInner_self_dualRot90 (u : DualPlane) :
    dualInner u (dualRot90 u) = 0 := by rw [dualInner_comm, dualInner_dualRot90_self]
@[simp, grind =] theorem dualInner_dualRot90_dualRot90 (u w : DualPlane) :
    dualInner (dualRot90 u) (dualRot90 w) = dualInner u w := by
  rw [dualInner_def, dualInner_def, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [dualRot90_apply_zero, dualRot90_apply_one]; ring

/-- The dual norm $|\mathbf{u}| = |\vec{u}| + \varepsilon \frac{\langle \vec{u}, \vec{v} \rangle}
{|\vec{u}|}$ of $\mathbf{u} = \vec{u} + \varepsilon \vec{v} \in \mathbb{D}^n$. -/
noncomputable def dualNorm {n : ℕ} (u : DualSpace n) : DualNumber ℝ :=
  dualNum ‖realPart u‖ (⟪realPart u, dualPart u⟫_ℝ / ‖realPart u‖)

theorem dualNorm_def {n : ℕ} (u : DualSpace n) :
    dualNorm u = dualNum ‖realPart u‖ (⟪realPart u, dualPart u⟫_ℝ / ‖realPart u‖) := by rfl
@[simp, grind =] theorem fst_dualNorm {n : ℕ} (u : DualSpace n) :
    (dualNorm u).fst = ‖realPart u‖ := fst_dualNum _ _
@[simp, grind =] theorem snd_dualNorm {n : ℕ} (u : DualSpace n) :
    (dualNorm u).snd = ⟪realPart u, dualPart u⟫_ℝ / ‖realPart u‖ := snd_dualNum _ _

theorem dualNorm_sq_eq_dualInner_self {n : ℕ} {u : DualSpace n} (hu : realPart u ≠ 0) :
    dualNorm u ^ 2 = dualInner u u := by
  have hnorm : ‖realPart u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  rw [sq]; ext
  · simp [sq]
  · simp only [DualNumber.snd_mul, fst_dualNorm, snd_dualNorm, snd_dualInner]
    rw [real_inner_comm (dualPart u) (realPart u)]; field_simp

theorem dualNorm_smul_of_pos {n : ℕ} {c : ℝ} (hc : 0 < c) (u : DualSpace n) :
    dualNorm (c • u) = TrivSqZeroExt.inl c * dualNorm u := by
  ext
  · simp [norm_smul, abs_of_pos hc]
  · simp only [snd_dualNorm, realPart_smul, dualPart_smul, real_inner_smul_left,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc, DualNumber.snd_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_mul, add_zero]
    by_cases hu : ‖realPart u‖ = 0
    · rw [hu]; simp
    · field_simp [hc.ne']

/-- A dual vector $\mathbf{u} = \vec{u} + \varepsilon \vec{v} \in \mathbb{D}^n$ is a unit dual
vector if $|\vec{u}| = 1$ and $\langle \vec{u}, \vec{v} \rangle = 0$. -/
def IsUnitDualVec {n : ℕ} (u : DualSpace n) : Prop :=
  ‖realPart u‖ = 1 ∧ ⟪realPart u, dualPart u⟫_ℝ = 0

theorem isUnitDualVec_iff {n : ℕ} {u : DualSpace n} :
    IsUnitDualVec u ↔ ‖realPart u‖ = 1 ∧ ⟪realPart u, dualPart u⟫_ℝ = 0 := by rfl
theorem IsUnitDualVec.norm_realPart {n : ℕ} {u : DualSpace n} (hu : IsUnitDualVec u) :
    ‖realPart u‖ = 1 := hu.1
theorem IsUnitDualVec.inner_realPart_dualPart {n : ℕ} {u : DualSpace n} (hu : IsUnitDualVec u) :
    ⟪realPart u, dualPart u⟫_ℝ = 0 := hu.2
theorem IsUnitDualVec.realPart_ne_zero {n : ℕ} {u : DualSpace n} (hu : IsUnitDualVec u) :
    realPart u ≠ 0 := by
  intro h0; have : (0 : ℝ) = 1 := by simpa [h0] using hu.1
  norm_num at this

theorem isUnitDualVec_iff_dualNorm_eq_one {n : ℕ} {u : DualSpace n} :
    IsUnitDualVec u ↔ realPart u ≠ 0 ∧ dualNorm u = 1 := by
  refine ⟨fun hu ↦ ⟨hu.realPart_ne_zero, ?_⟩, fun ⟨_, hnorm⟩ ↦ ?_⟩
  · ext <;> simp [hu.1, hu.2]
  · have hfst : ‖realPart u‖ = 1 := by simpa using congrArg TrivSqZeroExt.fst hnorm
    have hsnd : ⟪realPart u, dualPart u⟫_ℝ / ‖realPart u‖ = 0 := by
      simpa using congrArg TrivSqZeroExt.snd hnorm
    rw [hfst, div_one] at hsnd; exact ⟨hfst, hsnd⟩

theorem isUnitDualVec_iff_dualInner_self {n : ℕ} {u : DualSpace n} :
    IsUnitDualVec u ↔ dualInner u u = 1 := by
  have hcomm : ⟪dualPart u, realPart u⟫_ℝ = ⟪realPart u, dualPart u⟫_ℝ := real_inner_comm _ _
  rw [TrivSqZeroExt.ext_iff]
  simp only [fst_dualInner, snd_dualInner, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one,
    real_inner_self_eq_norm_sq, hcomm]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by simp [h1], by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by nlinarith [norm_nonneg (realPart u)], by linarith⟩⟩

theorem IsUnitDualVec.dualRot90 {u : DualPlane} (hu : IsUnitDualVec u) :
    IsUnitDualVec (_root_.Papers.arxiv_2603_02107.dualRot90 u) := by
  rw [isUnitDualVec_iff_dualInner_self] at hu ⊢; rwa [dualInner_dualRot90_dualRot90]

/-- Dual orthonormal basis expansion on `DualPlane`: for any unit dual vector `e` and any
`w : DualPlane`, `w = dualInner e w • e + dualInner (dualRot90 e) w • dualRot90 e`. -/
theorem dual_orthonormal_expansion {e : DualPlane} (he : IsUnitDualVec e) (w : DualPlane) :
    w = dualInner e w • e + dualInner (dualRot90 e) w • dualRot90 e := by
  have he1 : e 0 * e 0 + e 1 * e 1 = 1 := by
    have h := isUnitDualVec_iff_dualInner_self.mp he; rwa [dualInner_def, Fin.sum_univ_two] at h
  funext i; fin_cases i
  · change w 0 = (dualInner e w • e + dualInner (dualRot90 e) w • dualRot90 e) 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dualInner_def, Fin.sum_univ_two,
      dualRot90_apply_zero, dualRot90_apply_one]
    linear_combination w 0 * he1.symm
  · change w 1 = (dualInner e w • e + dualInner (dualRot90 e) w • dualRot90 e) 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dualInner_def, Fin.sum_univ_two,
      dualRot90_apply_zero, dualRot90_apply_one]
    linear_combination w 1 * he1.symm

theorem IsUnitDualVec.orthonormal_expansion {e : DualPlane} (he : IsUnitDualVec e)
    (w : DualPlane) :
    w = dualInner e w • e +
      dualInner (_root_.Papers.arxiv_2603_02107.dualRot90 e) w •
        _root_.Papers.arxiv_2603_02107.dualRot90 e :=
  dual_orthonormal_expansion he w

/-- The canonical normalized unit dual vector $\mathbf{u} = (0, 1) + \varepsilon (v, 0) \in
\mathbb{D}^2$ parameterized by $v \in \mathbb{R}$. -/
def canonicalUnitDualVec (v : ℝ) : DualPlane := mkDualVec (vec2 0 1) (vec2 v 0)

theorem canonicalUnitDualVec_def (v : ℝ) :
    canonicalUnitDualVec v = mkDualVec (vec2 0 1) (vec2 v 0) := by rfl
@[simp, grind =] theorem realPart_canonicalUnitDualVec (v : ℝ) :
    realPart (canonicalUnitDualVec v) = vec2 0 1 := by simp [canonicalUnitDualVec_def]
@[simp, grind =] theorem dualPart_canonicalUnitDualVec (v : ℝ) :
    dualPart (canonicalUnitDualVec v) = vec2 v 0 := by simp [canonicalUnitDualVec_def]
@[simp] theorem isUnitDualVec_canonicalUnitDualVec (v : ℝ) :
    IsUnitDualVec (canonicalUnitDualVec v) := by simp [IsUnitDualVec]

/-- Explicit quotient formula $(a + b\varepsilon)(c + d\varepsilon)^{-1} = \frac{a}{c} +
\frac{bc - ad}{c^2}\varepsilon$ whenever $c \neq 0$. -/
theorem dual_mul_inv_eq {a b c d : ℝ} (hc : c ≠ 0) :
    dualNum a b * (dualNum c d)⁻¹ = dualNum (a / c) ((b * c - a * d) / c ^ 2) := by
  ext
  · simp [div_eq_mul_inv]
  · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_inv, TrivSqZeroExt.snd_inv, fst_dualNum,
      snd_dualNum, op_smul_eq_smul, smul_eq_mul]; field_simp; ring

/-- First-order Taylor power $(x + \varepsilon y)^\alpha = x^\alpha + \varepsilon \alpha y
x^{\alpha - 1}$ for $\alpha \in \mathbb{R}$. -/
noncomputable def dualRpow (z : DualNumber ℝ) (α : ℝ) : DualNumber ℝ :=
  dualNum (z.fst ^ α) (α * z.snd * z.fst ^ (α - 1))
theorem dualRpow_def (z : DualNumber ℝ) (α : ℝ) :
    dualRpow z α = dualNum (z.fst ^ α) (α * z.snd * z.fst ^ (α - 1)) := by rfl
@[simp, grind =] theorem fst_dualRpow (z : DualNumber ℝ) (α : ℝ) :
    (dualRpow z α).fst = z.fst ^ α := fst_dualNum _ _
@[simp, grind =] theorem snd_dualRpow (z : DualNumber ℝ) (α : ℝ) :
    (dualRpow z α).snd = α * z.snd * z.fst ^ (α - 1) := snd_dualNum _ _
theorem dualRpow_dualInner {n : ℕ} (u w : DualSpace n) (α : ℝ) :
    dualRpow (dualInner u w) α =
      dualNum (⟪realPart u, realPart w⟫_ℝ ^ α)
        (α * (⟪realPart u, dualPart w⟫_ℝ + ⟪dualPart u, realPart w⟫_ℝ) *
          ⟪realPart u, realPart w⟫_ℝ ^ (α - 1)) := by ext <;> simp
theorem dualRpow_zero {z : DualNumber ℝ} (hz : 0 < z.fst) : dualRpow z 0 = 1 := by
  have := hz.ne'; ext <;> simp
theorem dualRpow_one {z : DualNumber ℝ} (hz : 0 < z.fst) : dualRpow z 1 = z := by
  have := hz.ne'; ext <;> simp
theorem dualRpow_neg_one {z : DualNumber ℝ} (hz : 0 < z.fst) : dualRpow z (-1) = z⁻¹ := by
  ext
  · simp [Real.rpow_neg_one]
  · rw [snd_dualRpow, TrivSqZeroExt.snd_inv, op_smul_eq_smul, smul_eq_mul, smul_eq_mul,
      show (-1 - 1 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hz.le, Real.rpow_natCast]
    field_simp [hz.ne']
theorem dualRpow_mul_self_sub_one {z : DualNumber ℝ} (hz : 0 < z.fst) (α : ℝ) :
    dualRpow z (α - 1) * z = dualRpow z α := by
  have hpow : z.fst ^ (α - 1 - 1) * z.fst = z.fst ^ (α - 1) := by
    rw [← Real.rpow_add_one hz.ne', sub_add_cancel]
  ext
  · simp only [TrivSqZeroExt.fst_mul, fst_dualRpow]; rw [← Real.rpow_add_one hz.ne', sub_add_cancel]
  · simp only [DualNumber.snd_mul, fst_dualRpow, snd_dualRpow]
    linear_combination (α - 1) * z.snd * hpow

/-- Chain rule for `dualRpow` along a curve `g : ℝ → DualNumber ℝ` within `s : Set ℝ`. -/
theorem hasDerivWithinAt_dualRpow {g : ℝ → DualNumber ℝ} {g' : DualNumber ℝ} {s : Set ℝ} {t : ℝ}
    (hg0 : 0 < (g t).fst) (hg : HasDerivWithinAt g g' s t) (α : ℝ) :
    HasDerivWithinAt (fun x ↦ dualRpow (g x) α)
      (TrivSqZeroExt.inl α * dualRpow (g t) (α - 1) * g') s t := by
  have hgfst := (TrivSqZeroExt.fstCLM ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hg
  have hgsnd := (TrivSqZeroExt.sndCLM ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hg
  have h1 := hgfst.rpow_const (p := α) (Or.inl hg0.ne')
  have h2 := (hgsnd.const_mul α).mul (hgfst.rpow_const (p := α - 1) (Or.inl hg0.ne'))
  have hcomb := ((TrivSqZeroExt.inlCLM ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h1).add
    ((TrivSqZeroExt.inrCLM ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h2)
  refine (hcomb.congr (fun _ _ ↦ by ext <;> simp) (by ext <;> simp)).congr_deriv ?_
  ext <;> simp <;> ring
theorem hasDerivAt_dualRpow {g : ℝ → DualNumber ℝ} {g' : DualNumber ℝ} {t : ℝ}
    (hg0 : 0 < (g t).fst) (hg : HasDerivAt g g' t) (α : ℝ) :
    HasDerivAt (fun x ↦ dualRpow (g x) α)
      (TrivSqZeroExt.inl α * dualRpow (g t) (α - 1) * g') t := by
  rw [← hasDerivWithinAt_univ] at hg ⊢; exact hasDerivWithinAt_dualRpow hg0 hg α

/-! ### 3. Smooth & Admissible Curves on `[a, b]`, Arc-Length, and Graph Curves -/

private noncomputable def realInlCLM (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] DualSpace n where
  toFun u := mkDualVec u 0
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  cont := continuous_pi fun i ↦ (TrivSqZeroExt.continuous_inl.comp
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin n ↦ ℝ) i).continuous).add continuous_const

private noncomputable def dualInrCLM (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] DualSpace n where
  toFun v := mkDualVec 0 v
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  cont := continuous_pi fun i ↦ continuous_const.add (TrivSqZeroExt.continuous_inr.comp
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin n ↦ ℝ) i).continuous)

private theorem mkDualVec_eq_clm {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    mkDualVec u v = realInlCLM n u + dualInrCLM n v := by ext <;> simp [realInlCLM, dualInrCLM]
private theorem top_add_one_le_infty : (∞ : ℕ∞ω) + 1 ≤ ∞ := le_rfl
private theorem infty_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

theorem contDiffOn_dualSpace_iff {n : ℕ} {m : ℕ∞ω} {γ : ℝ → DualSpace n} {s : Set ℝ} :
    ContDiffOn ℝ m γ s ↔
      ContDiffOn ℝ m (fun t ↦ realPart (γ t)) s ∧ ContDiffOn ℝ m (fun t ↦ dualPart (γ t)) s := by
  refine ⟨fun hγ ↦ ⟨(realPartCLM n).contDiff.comp_contDiffOn hγ,
    (dualPartCLM n).contDiff.comp_contDiffOn hγ⟩, fun ⟨hr, hd⟩ ↦ ?_⟩
  refine (((realInlCLM n).contDiff.comp_contDiffOn hr).add
    ((dualInrCLM n).contDiff.comp_contDiffOn hd)).congr fun t _ ↦ ?_
  change γ t = realInlCLM n (realPart (γ t)) + dualInrCLM n (dualPart (γ t))
  rw [← mkDualVec_eq_clm, mkDualVec_realPart_dualPart]

theorem contDiffOn_mkDualVec_iff {n : ℕ} {m : ℕ∞ω} {ψ ϕ : ℝ → EuclideanSpace ℝ (Fin n)}
    {s : Set ℝ} :
    ContDiffOn ℝ m (fun t ↦ mkDualVec (ψ t) (ϕ t)) s ↔ ContDiffOn ℝ m ψ s ∧ ContDiffOn ℝ m ϕ s := by
  rw [contDiffOn_dualSpace_iff]; simp
theorem hasDerivWithinAt_dualSpace_iff {n : ℕ} {γ : ℝ → DualSpace n} {γ' : DualSpace n}
    {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt γ γ' s t ↔
      HasDerivWithinAt (fun r ↦ realPart (γ r)) (realPart γ') s t ∧
        HasDerivWithinAt (fun r ↦ dualPart (γ r)) (dualPart γ') s t := by
  refine ⟨fun h ↦ ⟨(realPartCLM n).hasFDerivAt.comp_hasDerivWithinAt t h,
    (dualPartCLM n).hasFDerivAt.comp_hasDerivWithinAt t h⟩, fun ⟨hr, hd⟩ ↦ ?_⟩
  have hsum := ((realInlCLM n).hasFDerivAt.comp_hasDerivWithinAt t hr).add
    ((dualInrCLM n).hasFDerivAt.comp_hasDerivWithinAt t hd)
  have heq : ∀ r, γ r = realInlCLM n (realPart (γ r)) + dualInrCLM n (dualPart (γ r)) := fun r ↦ by
    rw [← mkDualVec_eq_clm, mkDualVec_realPart_dualPart]
  exact (hsum.congr (fun r _ ↦ heq r) (heq t)).congr_deriv
    (by rw [← mkDualVec_eq_clm, mkDualVec_realPart_dualPart])
theorem hasDerivWithinAt_mkDualVec {n : ℕ} {ψ ϕ : ℝ → EuclideanSpace ℝ (Fin n)}
    {ψ' ϕ' : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hψ : HasDerivWithinAt ψ ψ' s t) (hϕ : HasDerivWithinAt ϕ ϕ' s t) :
    HasDerivWithinAt (fun r ↦ mkDualVec (ψ r) (ϕ r)) (mkDualVec ψ' ϕ') s t := by
  rw [hasDerivWithinAt_dualSpace_iff]; simpa using ⟨hψ, hϕ⟩
theorem differentiableWithinAt_dualSpace_iff {n : ℕ} {γ : ℝ → DualSpace n} {s : Set ℝ} {t : ℝ} :
    DifferentiableWithinAt ℝ γ s t ↔
      DifferentiableWithinAt ℝ (fun r ↦ realPart (γ r)) s t ∧
        DifferentiableWithinAt ℝ (fun r ↦ dualPart (γ r)) s t :=
  ⟨fun h ↦ ⟨(realPartCLM n).differentiableAt.comp_differentiableWithinAt t h,
    (dualPartCLM n).differentiableAt.comp_differentiableWithinAt t h⟩, fun ⟨hr, hd⟩ ↦
    ((hasDerivWithinAt_mkDualVec hr.hasDerivWithinAt hd.hasDerivWithinAt).congr
      (fun _ _ ↦ (mkDualVec_realPart_dualPart _).symm)
      (mkDualVec_realPart_dualPart _).symm).differentiableWithinAt⟩

theorem realPart_derivWithin {n : ℕ} {a b : ℝ} (hab : a < b) {γ : ℝ → DualSpace n}
    (hγ : ContDiffOn ℝ ∞ γ (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    realPart (derivWithin γ (Icc a b) t) = derivWithin (fun s ↦ realPart (γ s)) (Icc a b) t :=
  ((realPartCLM n).hasFDerivAt.comp_hasDerivWithinAt t
    ((hγ t ht).differentiableWithinAt infty_ne_zero).hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc hab t ht) |>.symm
theorem dualPart_derivWithin {n : ℕ} {a b : ℝ} (hab : a < b) {γ : ℝ → DualSpace n}
    (hγ : ContDiffOn ℝ ∞ γ (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    dualPart (derivWithin γ (Icc a b) t) = derivWithin (fun s ↦ dualPart (γ s)) (Icc a b) t :=
  ((dualPartCLM n).hasFDerivAt.comp_hasDerivWithinAt t
    ((hγ t ht).differentiableWithinAt infty_ne_zero).hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc hab t ht) |>.symm
theorem derivWithin_eq_mkDualVec {n : ℕ} {a b : ℝ} (hab : a < b) {γ : ℝ → DualSpace n}
    (hγ : ContDiffOn ℝ ∞ γ (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    derivWithin γ (Icc a b) t =
      mkDualVec (derivWithin (fun s ↦ realPart (γ s)) (Icc a b) t)
        (derivWithin (fun s ↦ dualPart (γ s)) (Icc a b) t) := by
  ext <;> simp [realPart_derivWithin hab hγ ht, dualPart_derivWithin hab hγ ht]

theorem contDiffOn_vec2_iff {m : ℕ∞ω} {x y : ℝ → ℝ} {s : Set ℝ} :
    ContDiffOn ℝ m (fun t ↦ vec2 (x t) (y t)) s ↔ ContDiffOn ℝ m x s ∧ ContDiffOn ℝ m y s := by
  rw [contDiffOn_piLp, Fin.forall_fin_two]; simp
theorem hasDerivWithinAt_vec2 {x y : ℝ → ℝ} {x' y' : ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x x' s t) (hy : HasDerivWithinAt y y' s t) :
    HasDerivWithinAt (fun r ↦ vec2 (x r) (y r)) (vec2 x' y') s t := by
  have heq : (fun r ↦ vec2 (x r) (y r)) = fun r ↦ x r • vec2 1 0 + y r • vec2 0 1 := by
    funext r; ext i; fin_cases i <;> simp
  have hval : x' • vec2 1 0 + y' • vec2 0 1 = vec2 x' y' := by ext i; fin_cases i <;> simp
  rw [heq, ← hval]; exact (hx.smul_const (vec2 1 0)).add (hy.smul_const (vec2 0 1))
theorem derivWithin_vec2 {x y : ℝ → ℝ} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hx : DifferentiableWithinAt ℝ x s t) (hy : DifferentiableWithinAt ℝ y s t) :
    derivWithin (fun r ↦ vec2 (x r) (y r)) s t = vec2 (derivWithin x s t) (derivWithin y s t) :=
  (hasDerivWithinAt_vec2 hx.hasDerivWithinAt hy.hasDerivWithinAt).derivWithin hs
theorem derivWithin_vec2_graph {a b : ℝ} (hab : a < b) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ ∞ y (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin (fun t ↦ vec2 t (y t)) (Icc a b) x = vec2 1 (derivWithin y (Icc a b) x) :=
  (hasDerivWithinAt_vec2 (hasDerivWithinAt_id x (Icc a b))
    ((hy x hx).differentiableWithinAt infty_ne_zero).hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc hab x hx)

/-- Smooth regular curve $\psi : [a, b] \to \mathbb{R}^n$ (`ContDiffOn ℝ ∞` and $\psi' \neq 0$). -/
def IsRealRegularCurveOn {n : ℕ} (a b : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiffOn ℝ ∞ ψ (Icc a b) ∧ ∀ t ∈ Icc a b, derivWithin ψ (Icc a b) t ≠ 0
theorem isRealRegularCurveOn_iff {n : ℕ} {a b : ℝ} {ψ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsRealRegularCurveOn a b ψ ↔
      ContDiffOn ℝ ∞ ψ (Icc a b) ∧ ∀ t ∈ Icc a b, derivWithin ψ (Icc a b) t ≠ 0 := by rfl
theorem IsRealRegularCurveOn.contDiffOn {n : ℕ} {a b : ℝ} {ψ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hψ : IsRealRegularCurveOn a b ψ) : ContDiffOn ℝ ∞ ψ (Icc a b) := hψ.1
theorem IsRealRegularCurveOn.derivWithin_ne_zero {n : ℕ} {a b : ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin n)} (hψ : IsRealRegularCurveOn a b ψ) {t : ℝ}
    (ht : t ∈ Icc a b) : derivWithin ψ (Icc a b) t ≠ 0 := hψ.2 t ht
theorem IsRealRegularCurveOn.norm_derivWithin_pos {n : ℕ} {a b : ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin n)} (hψ : IsRealRegularCurveOn a b ψ) {t : ℝ}
    (ht : t ∈ Icc a b) : 0 < ‖derivWithin ψ (Icc a b) t‖ :=
  norm_pos_iff.mpr (hψ.derivWithin_ne_zero ht)
theorem IsRealRegularCurveOn.contDiffOn_derivWithin {n : ℕ} {a b : ℝ} (hab : a < b)
    {ψ : ℝ → EuclideanSpace ℝ (Fin n)} (hψ : IsRealRegularCurveOn a b ψ) :
    ContDiffOn ℝ ∞ (derivWithin ψ (Icc a b)) (Icc a b) :=
  hψ.contDiffOn.derivWithin (uniqueDiffOn_Icc hab) top_add_one_le_infty
theorem IsRealRegularCurveOn.contDiffOn_norm_derivWithin {n : ℕ} {a b : ℝ} (hab : a < b)
    {ψ : ℝ → EuclideanSpace ℝ (Fin n)} (hψ : IsRealRegularCurveOn a b ψ) :
    ContDiffOn ℝ ∞ (fun t ↦ ‖derivWithin ψ (Icc a b) t‖) (Icc a b) :=
  (hψ.contDiffOn_derivWithin hab).norm ℝ hψ.2
theorem isRealRegularCurveOn_vec2_graph {a b : ℝ} (hab : a < b) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ ∞ y (Icc a b)) : IsRealRegularCurveOn a b (fun x ↦ vec2 x (y x)) :=
  ⟨contDiffOn_vec2_iff.mpr ⟨contDiffOn_id, hy⟩, fun x hx ↦ by
    rw [derivWithin_vec2_graph hab hy hx]; simp [vec2_eq_zero_iff]⟩

/-- Admissible dual curve $\gamma = \psi + \varepsilon \phi : [a, b] \to \mathbb{D}^n$: smooth,
regular real part, and $\langle \psi', \phi' \rangle = 0$ on $[a, b]$. -/
def IsAdmissibleCurveOn {n : ℕ} (a b : ℝ) (γ : ℝ → DualSpace n) : Prop :=
  ContDiffOn ℝ ∞ γ (Icc a b) ∧
    (∀ t ∈ Icc a b, derivWithin (fun s ↦ realPart (γ s)) (Icc a b) t ≠ 0) ∧
    ∀ t ∈ Icc a b,
      ⟪derivWithin (fun s ↦ realPart (γ s)) (Icc a b) t,
        derivWithin (fun s ↦ dualPart (γ s)) (Icc a b) t⟫_ℝ = 0
theorem isAdmissibleCurveOn_iff {n : ℕ} {a b : ℝ} {γ : ℝ → DualSpace n} :
    IsAdmissibleCurveOn a b γ ↔
      ContDiffOn ℝ ∞ γ (Icc a b) ∧
        (∀ t ∈ Icc a b, derivWithin (fun s ↦ realPart (γ s)) (Icc a b) t ≠ 0) ∧
        ∀ t ∈ Icc a b,
          ⟪derivWithin (fun s ↦ realPart (γ s)) (Icc a b) t,
            derivWithin (fun s ↦ dualPart (γ s)) (Icc a b) t⟫_ℝ = 0 := by rfl
theorem IsAdmissibleCurveOn.contDiffOn {n : ℕ} {a b : ℝ} {γ : ℝ → DualSpace n}
    (hγ : IsAdmissibleCurveOn a b γ) : ContDiffOn ℝ ∞ γ (Icc a b) := hγ.1
theorem IsAdmissibleCurveOn.contDiffOn_realPart {n : ℕ} {a b : ℝ} {γ : ℝ → DualSpace n}
    (hγ : IsAdmissibleCurveOn a b γ) :
    ContDiffOn ℝ ∞ (fun s ↦ realPart (γ s)) (Icc a b) := (contDiffOn_dualSpace_iff.mp hγ.1).1
theorem IsAdmissibleCurveOn.contDiffOn_dualPart {n : ℕ} {a b : ℝ} {γ : ℝ → DualSpace n}
    (hγ : IsAdmissibleCurveOn a b γ) :
    ContDiffOn ℝ ∞ (fun s ↦ dualPart (γ s)) (Icc a b) := (contDiffOn_dualSpace_iff.mp hγ.1).2
theorem IsAdmissibleCurveOn.isRealRegularCurveOn_realPart {n : ℕ} {a b : ℝ}
    {γ : ℝ → DualSpace n} (hγ : IsAdmissibleCurveOn a b γ) :
    IsRealRegularCurveOn a b (fun s ↦ realPart (γ s)) := ⟨hγ.contDiffOn_realPart, hγ.2.1⟩
theorem IsAdmissibleCurveOn.derivWithin_realPart_ne_zero {n : ℕ} {a b : ℝ}
    {γ : ℝ → DualSpace n} (hγ : IsAdmissibleCurveOn a b γ) {t : ℝ} (ht : t ∈ Icc a b) :
    derivWithin (fun s ↦ realPart (γ s)) (Icc a b) t ≠ 0 := hγ.2.1 t ht
theorem IsAdmissibleCurveOn.inner_derivWithin_eq_zero {n : ℕ} {a b : ℝ}
    {γ : ℝ → DualSpace n} (hγ : IsAdmissibleCurveOn a b γ) {t : ℝ} (ht : t ∈ Icc a b) :
    ⟪derivWithin (fun s ↦ realPart (γ s)) (Icc a b) t,
      derivWithin (fun s ↦ dualPart (γ s)) (Icc a b) t⟫_ℝ = 0 := hγ.2.2 t ht

/-- Along an admissible curve on `[a, b]`, the dual speed $|\gamma'(t)|$ equals $|\psi'(t)|$. -/
theorem IsAdmissibleCurveOn.dualNorm_derivWithin {n : ℕ} {a b : ℝ} (hab : a < b)
    {γ : ℝ → DualSpace n} (hγ : IsAdmissibleCurveOn a b γ) {t : ℝ} (ht : t ∈ Icc a b) :
    dualNorm (derivWithin γ (Icc a b) t) =
      TrivSqZeroExt.inl ‖derivWithin (fun s ↦ realPart (γ s)) (Icc a b) t‖ := by
  ext <;> simp [realPart_derivWithin hab hγ.contDiffOn ht,
    dualPart_derivWithin hab hγ.contDiffOn ht, hγ.inner_derivWithin_eq_zero ht]
theorem IsAdmissibleCurveOn.snd_dualNorm_derivWithin {n : ℕ} {a b : ℝ} (hab : a < b)
    {γ : ℝ → DualSpace n} (hγ : IsAdmissibleCurveOn a b γ) {t : ℝ} (ht : t ∈ Icc a b) :
    (dualNorm (derivWithin γ (Icc a b) t)).snd = 0 := by
  rw [hγ.dualNorm_derivWithin hab ht, TrivSqZeroExt.snd_inl]
theorem IsAdmissibleCurveOn.fst_dualNorm_derivWithin_pos {n : ℕ} {a b : ℝ} (hab : a < b)
    {γ : ℝ → DualSpace n} (hγ : IsAdmissibleCurveOn a b γ) {t : ℝ} (ht : t ∈ Icc a b) :
    0 < (dualNorm (derivWithin γ (Icc a b) t)).fst := by
  rw [hγ.dualNorm_derivWithin hab ht, TrivSqZeroExt.fst_inl]
  exact hγ.isRealRegularCurveOn_realPart.norm_derivWithin_pos ht

private theorem strictMonoOn_Icc_of_derivWithin_pos {a b : ℝ} {σ : ℝ → ℝ}
    (hσ : ContDiffOn ℝ ∞ σ (Icc a b)) (hσ' : ∀ t ∈ Icc a b, 0 < derivWithin σ (Icc a b) t) :
    StrictMonoOn σ (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) hσ.continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [(((hσ t (Ioo_subset_Icc_self ht)).differentiableWithinAt
    infty_ne_zero).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
  exact hσ' t (Ioo_subset_Icc_self ht)

private theorem exists_smooth_inverse_Icc {a b L : ℝ} (hab : a < b)
    {σ : ℝ → ℝ} (hσ : ContDiffOn ℝ ∞ σ (Icc a b))
    (hσ' : ∀ t ∈ Icc a b, 0 < derivWithin σ (Icc a b) t) (hσa : σ a = 0) (hσb : σ b = L) :
    0 < L ∧ Set.MapsTo σ (Icc a b) (Icc 0 L) ∧
      ∃ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Icc 0 L) ∧ Set.MapsTo f (Icc 0 L) (Icc a b) ∧
        (∀ t ∈ Icc a b, f (σ t) = t) ∧ (∀ s ∈ Icc 0 L, σ (f s) = s) ∧
        ∀ s ∈ Icc 0 L, derivWithin f (Icc 0 L) s = (derivWithin σ (Icc a b) (f s))⁻¹ := by
  have hmono := strictMonoOn_Icc_of_derivWithin_pos hσ hσ'
  have hL : 0 < L := by
    rw [← hσa, ← hσb]; exact hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have hmaps_σ : Set.MapsTo σ (Icc a b) (Icc 0 L) := fun t ht ↦
    ⟨hσa ▸ hmono.monotoneOn (left_mem_Icc.mpr hab.le) ht ht.1,
      hσb ▸ hmono.monotoneOn ht (right_mem_Icc.mpr hab.le) ht.2⟩
  have hsurj : Set.SurjOn σ (Icc a b) (Icc 0 L) := by
    have hivt := intermediate_value_Icc hab.le hσ.continuousOn; rwa [hσa, hσb] at hivt
  let _ : Nonempty ℝ := ⟨0⟩; let f : ℝ → ℝ := Function.invFunOn σ (Icc a b)
  have hleft : ∀ t ∈ Icc a b, f (σ t) = t := fun t ht ↦ hmono.injOn.leftInvOn_invFunOn ht
  have hmaps_f : Set.MapsTo f (Icc 0 L) (Icc a b) := fun s hs ↦ by
    obtain ⟨t, ht, rfl⟩ := hsurj hs; simpa [hleft t ht] using ht
  have hright : ∀ s ∈ Icc 0 L, σ (f s) = s := fun s hs ↦ by
    obtain ⟨t, ht, rfl⟩ := hsurj hs; rw [hleft t ht]
  let e : Icc a b ≃o Icc 0 L :=
    { toFun := fun t ↦ ⟨σ t.1, hmaps_σ t.2⟩, invFun := fun s ↦ ⟨f s.1, hmaps_f s.2⟩
      left_inv := fun t ↦ Subtype.ext (hleft t.1 t.2)
      right_inv := fun s ↦ Subtype.ext (hright s.1 s.2)
      map_rel_iff' := fun {x y} ↦ hmono.le_iff_le x.2 y.2 }
  have hf_cont : ContinuousOn f (Icc 0 L) := by
    let _ : OrderTopology (Icc a b) := orderTopology_of_ordConnected (t := Icc a b)
    let _ : OrderTopology (Icc 0 L) := orderTopology_of_ordConnected (t := Icc 0 L)
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp e.toHomeomorph.symm.continuous
  have hf_hasDeriv : ∀ s ∈ Icc 0 L,
      HasDerivWithinAt f (derivWithin σ (Icc a b) (f s))⁻¹ (Icc 0 L) s := by
    intro s hs; have hfs : f s ∈ Icc a b := hmaps_f hs
    let φ : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (hσ' (f s) hfs).ne')
    have hσ_fderiv : HasFDerivWithinAt σ (φ : ℝ →L[ℝ] ℝ) (Icc a b) (f s) :=
      ((hσ (f s) hfs).differentiableWithinAt infty_ne_zero).hasDerivWithinAt.hasFDerivWithinAt
    convert (hσ_fderiv.of_local_left_inverse
      ((hf_cont.continuousWithinAt hs).tendsto_nhdsWithin hmaps_f) hs
      (Filter.eventually_of_mem self_mem_nhdsWithin hright)).hasDerivWithinAt using 1
    simp [φ]
  have hf_deriv : ∀ s ∈ Icc 0 L, derivWithin f (Icc 0 L) s = (derivWithin σ (Icc a b) (f s))⁻¹ :=
    fun s hs ↦ (hf_hasDeriv s hs).derivWithin (uniqueDiffOn_Icc hL s hs)
  have hσ'_smooth : ContDiffOn ℝ ∞ (derivWithin σ (Icc a b)) (Icc a b) :=
    hσ.derivWithin (uniqueDiffOn_Icc hab) top_add_one_le_infty
  have hf_nat : ∀ m : ℕ, ContDiffOn ℝ m f (Icc 0 L) := fun m ↦ by
    induction m with
    | zero => exact contDiffOn_zero.mpr hf_cont
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hL)]
      refine ⟨fun s hs ↦ (hf_hasDeriv s hs).differentiableWithinAt, by simp, ?_⟩
      exact (((hσ'_smooth.of_le (by simp)).comp ih hmaps_f).inv
        fun s hs ↦ (hσ' (f s) (hmaps_f hs)).ne').congr fun s hs ↦ hf_deriv s hs
  exact ⟨hL, hmaps_σ, f, contDiffOn_infty.mpr hf_nat, hmaps_f, hleft, hright, hf_deriv⟩

/-- Arc-length reparametrization theorem for smooth dual curves: a smooth curve
$\gamma : [a, b] \to \mathbb{D}^n$ ($a < b$) is admissible on $[a, b]$ if and only if there exist
$L > 0$, a smooth strictly increasing arc-length map $\sigma : [a, b] \to [0, L]$ with
$\sigma(a) = 0$ and $\sigma(b) = L$, and its smooth inverse $f : [0, L] \to [a, b]$ such that the
reparametrized curve $\gamma \circ f$ has unit dual speed everywhere on $[0, L]$. -/
theorem isAdmissibleCurveOn_iff_exists_arcLengthReparam {n : ℕ} {a b : ℝ} (hab : a < b)
    {γ : ℝ → DualSpace n} (hγ : ContDiffOn ℝ ∞ γ (Icc a b)) :
    IsAdmissibleCurveOn a b γ ↔
      ∃ (L : ℝ) (σ f : ℝ → ℝ),
        0 < L ∧ ContDiffOn ℝ ∞ σ (Icc a b) ∧
        (∀ t ∈ Icc a b, 0 < derivWithin σ (Icc a b) t) ∧
        σ a = 0 ∧ σ b = L ∧ ContDiffOn ℝ ∞ f (Icc 0 L) ∧
        (∀ t ∈ Icc a b, f (σ t) = t) ∧ (∀ s ∈ Icc 0 L, σ (f s) = s) ∧
        ∀ s ∈ Icc 0 L,
          realPart (derivWithin (γ ∘ f) (Icc 0 L) s) ≠ 0 ∧
            dualNorm (derivWithin (γ ∘ f) (Icc 0 L) s) = 1 := by
  constructor
  · intro hadm
    let v : ℝ → ℝ := fun t ↦ ‖derivWithin (fun s ↦ realPart (γ s)) (Icc a b) t‖
    have hv_smooth := hadm.isRealRegularCurveOn_realPart.contDiffOn_norm_derivWithin hab
    have hv_pos := fun t (ht : t ∈ Icc a b) ↦
      hadm.isRealRegularCurveOn_realPart.norm_derivWithin_pos ht
    let σ : ℝ → ℝ := fun t ↦ ∫ u in a..t, v u
    have hσ_hasDeriv : ∀ t ∈ Icc a b, HasDerivWithinAt σ (v t) (Icc a b) t := fun t ht ↦ by
      have : Fact (t ∈ Icc a b) := ⟨ht⟩
      exact intervalIntegral.integral_hasDerivWithinAt_right
        ((hv_smooth.continuousOn.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
        (hv_smooth.continuousOn.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
        (hv_smooth.continuousOn.continuousWithinAt ht)
    have hσ_deriv : ∀ t ∈ Icc a b, derivWithin σ (Icc a b) t = v t :=
      fun t ht ↦ (hσ_hasDeriv t ht).derivWithin (uniqueDiffOn_Icc hab t ht)
    have hσ_smooth : ContDiffOn ℝ ∞ σ (Icc a b) := by
      rw [contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)]
      exact ⟨fun t ht ↦ (hσ_hasDeriv t ht).differentiableWithinAt,
        hv_smooth.congr fun t ht ↦ hσ_deriv t ht⟩
    have hσ_pos : ∀ t ∈ Icc a b, 0 < derivWithin σ (Icc a b) t := fun t ht ↦ by
      rw [hσ_deriv t ht]; exact hv_pos t ht
    have hσa : σ a = 0 := intervalIntegral.integral_same
    obtain ⟨hL, _, f, hf_smooth, hmaps_f, hleft, hright, hf_deriv⟩ :=
      exists_smooth_inverse_Icc hab hσ_smooth hσ_pos hσa rfl
    refine ⟨σ b, σ, f, hL, hσ_smooth, hσ_pos, hσa, rfl, hf_smooth, hleft, hright, fun s hs ↦ ?_⟩
    have hfs : f s ∈ Icc a b := hmaps_f hs
    have hcomp_deriv := derivWithin.scomp s ((hγ (f s) hfs).differentiableWithinAt infty_ne_zero)
      ((hf_smooth s hs).differentiableWithinAt infty_ne_zero) hmaps_f
    have hfd_pos : 0 < derivWithin f (Icc 0 (σ b)) s := by
      rw [hf_deriv s hs]; exact inv_pos.mpr (hσ_pos (f s) hfs)
    rw [hcomp_deriv]; refine ⟨?_, ?_⟩
    · rw [realPart_smul, realPart_derivWithin hab hγ hfs]
      exact smul_ne_zero hfd_pos.ne' (hadm.derivWithin_realPart_ne_zero hfs)
    · rw [dualNorm_smul_of_pos hfd_pos, hadm.dualNorm_derivWithin hab hfs, ← TrivSqZeroExt.inl_mul,
        hf_deriv s hs, hσ_deriv (f s) hfs, inv_mul_cancel₀ (hv_pos (f s) hfs).ne',
        TrivSqZeroExt.inl_one]
  · rintro ⟨L, σ, f, _, hσ_smooth, hσ_pos, hσa, hσb, hf_smooth, hleft, _, hunit⟩
    have hmono := strictMonoOn_Icc_of_derivWithin_pos hσ_smooth hσ_pos
    have hmaps_σ : Set.MapsTo σ (Icc a b) (Icc 0 L) := fun t ht ↦
      ⟨hσa ▸ hmono.monotoneOn (left_mem_Icc.mpr hab.le) ht ht.1,
        hσb ▸ hmono.monotoneOn ht (right_mem_Icc.mpr hab.le) ht.2⟩
    have hsurj : Set.SurjOn σ (Icc a b) (Icc 0 L) := by
      have hivt := intermediate_value_Icc hab.le hσ_smooth.continuousOn; rwa [hσa, hσb] at hivt
    have hmaps_f : Set.MapsTo f (Icc 0 L) (Icc a b) := fun u hu ↦ by
      obtain ⟨w, hw, rfl⟩ := hsurj hu; simpa [hleft w hw] using hw
    have hγf_smooth : ContDiffOn ℝ ∞ (γ ∘ f) (Icc 0 L) := hγ.comp hf_smooth hmaps_f
    have hγ_eq : EqOn ((γ ∘ f) ∘ σ) γ (Icc a b) := fun u hu ↦ by simp [hleft u hu]
    have hd_eq : ∀ t ∈ Icc a b, derivWithin γ (Icc a b) t =
        derivWithin σ (Icc a b) t • derivWithin (γ ∘ f) (Icc 0 L) (σ t) := fun t ht ↦ by
      rw [← derivWithin_congr hγ_eq (hγ_eq ht)]
      exact derivWithin.scomp t ((hγf_smooth (σ t) (hmaps_σ ht)).differentiableWithinAt
        infty_ne_zero) ((hσ_smooth t ht).differentiableWithinAt infty_ne_zero) hmaps_σ
    refine ⟨hγ, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [← realPart_derivWithin hab hγ ht, hd_eq t ht, realPart_smul]
      exact smul_ne_zero (hσ_pos t ht).ne' (hunit (σ t) (hmaps_σ ht)).1
    · have hu_unit := isUnitDualVec_iff_dualNorm_eq_one.mpr (hunit (σ t) (hmaps_σ ht))
      rw [← realPart_derivWithin hab hγ ht, ← dualPart_derivWithin hab hγ ht, hd_eq t ht,
        realPart_smul, dualPart_smul, real_inner_smul_left, real_inner_smul_right,
        hu_unit.inner_realPart_dualPart, mul_zero, mul_zero]

theorem IsRealRegularCurveOn.comp_reparam {n : ℕ} {a b c d : ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin n)} (hψ : IsRealRegularCurveOn a b ψ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc c d)) (hmaps : Set.MapsTo f (Icc c d) (Icc a b))
    (hf' : ∀ s ∈ Icc c d, 0 < derivWithin f (Icc c d) s) :
    IsRealRegularCurveOn c d (ψ ∘ f) := by
  refine ⟨hψ.contDiffOn.comp hf hmaps, fun s hs ↦ ?_⟩
  rw [derivWithin.scomp s ((hψ.contDiffOn (f s) (hmaps hs)).differentiableWithinAt infty_ne_zero)
    ((hf s hs).differentiableWithinAt infty_ne_zero) hmaps]
  exact smul_ne_zero (hf' s hs).ne' (hψ.derivWithin_ne_zero (hmaps hs))

theorem IsAdmissibleCurveOn.comp_reparam {n : ℕ} {a b c d : ℝ}
    {γ : ℝ → DualSpace n} (hγ : IsAdmissibleCurveOn a b γ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc c d)) (hmaps : Set.MapsTo f (Icc c d) (Icc a b))
    (hf' : ∀ s ∈ Icc c d, 0 < derivWithin f (Icc c d) s) :
    IsAdmissibleCurveOn c d (γ ∘ f) := by
  refine ⟨hγ.contDiffOn.comp hf hmaps,
    (hγ.isRealRegularCurveOn_realPart.comp_reparam hf hmaps hf').2, fun s hs ↦ ?_⟩
  have hr := derivWithin.scomp s
    ((hγ.contDiffOn_realPart (f s) (hmaps hs)).differentiableWithinAt infty_ne_zero)
    ((hf s hs).differentiableWithinAt infty_ne_zero) hmaps
  have hd := derivWithin.scomp s
    ((hγ.contDiffOn_dualPart (f s) (hmaps hs)).differentiableWithinAt infty_ne_zero)
    ((hf s hs).differentiableWithinAt infty_ne_zero) hmaps
  change ⟪derivWithin ((fun t ↦ realPart (γ t)) ∘ f) (Icc c d) s,
    derivWithin ((fun t ↦ dualPart (γ t)) ∘ f) (Icc c d) s⟫_ℝ = 0
  rw [hr, hd, real_inner_smul_left, real_inner_smul_right,
    hγ.inner_derivWithin_eq_zero (hmaps hs), mul_zero, mul_zero]

/-- Dual graph curve $\gamma(x) = (x, y(x)) + \varepsilon (w(x), z(x))$ in `DualPlane`. -/
def dualGraphCurve (y w z : ℝ → ℝ) (x : ℝ) : DualPlane :=
  mkDualVec (vec2 x (y x)) (vec2 (w x) (z x))

theorem dualGraphCurve_def (y w z : ℝ → ℝ) (x : ℝ) :
    dualGraphCurve y w z x = mkDualVec (vec2 x (y x)) (vec2 (w x) (z x)) := by rfl
@[simp, grind =] theorem realPart_dualGraphCurve (y w z : ℝ → ℝ) (x : ℝ) :
    realPart (dualGraphCurve y w z x) = vec2 x (y x) := by simp [dualGraphCurve_def]
@[simp, grind =] theorem dualPart_dualGraphCurve (y w z : ℝ → ℝ) (x : ℝ) :
    dualPart (dualGraphCurve y w z x) = vec2 (w x) (z x) := by simp [dualGraphCurve_def]

/-- Coordinate characterization of admissibility for `dualGraphCurve y w z` on `[a, b]` (`a < b`):
`y`, `w`, `z` are smooth on `[a, b]` and satisfy $w' + y' z' = 0$ everywhere on $[a, b]$. -/
theorem isAdmissibleCurveOn_dualGraphCurve_iff {a b : ℝ} (hab : a < b) {y w z : ℝ → ℝ} :
    IsAdmissibleCurveOn a b (dualGraphCurve y w z) ↔
      ContDiffOn ℝ ∞ y (Icc a b) ∧ ContDiffOn ℝ ∞ w (Icc a b) ∧ ContDiffOn ℝ ∞ z (Icc a b) ∧
        ∀ x ∈ Icc a b,
          derivWithin w (Icc a b) x +
            derivWithin y (Icc a b) x * derivWithin z (Icc a b) x = 0 := by
  constructor
  · intro hγ
    have hr := hγ.contDiffOn_realPart; have hd := hγ.contDiffOn_dualPart
    simp only [realPart_dualGraphCurve, contDiffOn_vec2_iff] at hr
    simp only [dualPart_dualGraphCurve, contDiffOn_vec2_iff] at hd
    refine ⟨hr.2, hd.1, hd.2, fun x hx ↦ ?_⟩
    have hort := hγ.inner_derivWithin_eq_zero hx
    simp only [realPart_dualGraphCurve, dualPart_dualGraphCurve] at hort
    rwa [derivWithin_vec2_graph hab hr.2 hx, derivWithin_vec2 (uniqueDiffOn_Icc hab x hx)
      ((hd.1 x hx).differentiableWithinAt infty_ne_zero)
      ((hd.2 x hx).differentiableWithinAt infty_ne_zero), inner_vec2, one_mul] at hort
  · rintro ⟨hy, hw, hz, hort⟩
    have hsmooth : ContDiffOn ℝ ∞ (dualGraphCurve y w z) (Icc a b) := by
      rw [contDiffOn_dualSpace_iff]
      simp only [realPart_dualGraphCurve, dualPart_dualGraphCurve, contDiffOn_vec2_iff]
      exact ⟨⟨contDiffOn_id, hy⟩, ⟨hw, hz⟩⟩
    refine ⟨hsmooth, ?_, fun x hx ↦ ?_⟩
    · simp only [realPart_dualGraphCurve]; exact (isRealRegularCurveOn_vec2_graph hab hy).2
    · simp only [realPart_dualGraphCurve, dualPart_dualGraphCurve]
      rw [derivWithin_vec2_graph hab hy hx, derivWithin_vec2 (uniqueDiffOn_Icc hab x hx)
        ((hw x hx).differentiableWithinAt infty_ne_zero)
        ((hz x hx).differentiableWithinAt infty_ne_zero), inner_vec2, one_mul]
      exact hort x hx

/-! ### 4. Planar and Dual Frenet Apparatus and Curvature Identities -/

/-- Unit tangent vector field $T_\psi(t) = |\psi'(t)|^{-1} \psi'(t)$ on $[a, b]$. -/
noncomputable def realUnitTangent (a b : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := ‖derivWithin ψ (Icc a b) t‖⁻¹ • derivWithin ψ (Icc a b) t
theorem realUnitTangent_def (a b : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    realUnitTangent a b ψ t = ‖derivWithin ψ (Icc a b) t‖⁻¹ • derivWithin ψ (Icc a b) t := by rfl

/-- Counterclockwise unit normal vector field $N_\psi(t) = \mathrm{rot}_{90}(T_\psi(t))$. -/
noncomputable def realUnitNormal (a b : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := rot90 (realUnitTangent a b ψ t)
theorem realUnitNormal_def (a b : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    realUnitNormal a b ψ t = rot90 (realUnitTangent a b ψ t) := by rfl

/-- Signed planar curvature $\kappa_\psi = \langle T_\psi', N_\psi \rangle / |\psi'|$. -/
noncomputable def realSignedCurvature (a b : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ⟪derivWithin (realUnitTangent a b ψ) (Icc a b) t, realUnitNormal a b ψ t⟫_ℝ /
    ‖derivWithin ψ (Icc a b) t‖
theorem realSignedCurvature_def (a b : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    realSignedCurvature a b ψ t =
      ⟪derivWithin (realUnitTangent a b ψ) (Icc a b) t, realUnitNormal a b ψ t⟫_ℝ /
        ‖derivWithin ψ (Icc a b) t‖ := by rfl

theorem IsRealRegularCurveOn.contDiffOn_realUnitTangent {a b : ℝ} (hab : a < b)
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2)} (hψ : IsRealRegularCurveOn a b ψ) :
    ContDiffOn ℝ ∞ (realUnitTangent a b ψ) (Icc a b) :=
  ((hψ.contDiffOn_norm_derivWithin hab).inv fun _ ht ↦
    (hψ.norm_derivWithin_pos ht).ne').smul (hψ.contDiffOn_derivWithin hab)
theorem IsRealRegularCurveOn.contDiffOn_realUnitNormal {a b : ℝ} (hab : a < b)
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2)} (hψ : IsRealRegularCurveOn a b ψ) :
    ContDiffOn ℝ ∞ (realUnitNormal a b ψ) (Icc a b) :=
  rot90.contDiff.comp_contDiffOn (hψ.contDiffOn_realUnitTangent hab)
theorem IsRealRegularCurveOn.contDiffOn_realSignedCurvature {a b : ℝ} (hab : a < b)
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2)} (hψ : IsRealRegularCurveOn a b ψ) :
    ContDiffOn ℝ ∞ (realSignedCurvature a b ψ) (Icc a b) :=
  ((((hψ.contDiffOn_realUnitTangent hab).derivWithin (uniqueDiffOn_Icc hab)
    top_add_one_le_infty).inner ℝ (hψ.contDiffOn_realUnitNormal hab)).div
    (hψ.contDiffOn_norm_derivWithin hab) fun _ ht ↦ (hψ.norm_derivWithin_pos ht).ne')
theorem IsRealRegularCurveOn.norm_realUnitTangent {a b : ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2)} (hψ : IsRealRegularCurveOn a b ψ) {t : ℝ}
    (ht : t ∈ Icc a b) : ‖realUnitTangent a b ψ t‖ = 1 := by
  have hp := hψ.norm_derivWithin_pos ht
  rw [realUnitTangent_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp,
    inv_mul_cancel₀ hp.ne']
theorem IsRealRegularCurveOn.norm_realUnitNormal {a b : ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2)} (hψ : IsRealRegularCurveOn a b ψ) {t : ℝ}
    (ht : t ∈ Icc a b) : ‖realUnitNormal a b ψ t‖ = 1 := by
  rw [realUnitNormal_def, norm_rot90, hψ.norm_realUnitTangent ht]
@[simp, grind =] theorem inner_realUnitTangent_realUnitNormal (a b : ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ⟪realUnitTangent a b ψ t, realUnitNormal a b ψ t⟫_ℝ = 0 := inner_self_rot90 _

/-- First planar Frenet equation $T_\psi'(t) = (|\psi'(t)| \kappa_\psi(t)) N_\psi(t)$. -/
theorem IsRealRegularCurveOn.derivWithin_realUnitTangent {a b : ℝ} (hab : a < b)
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2)} (hψ : IsRealRegularCurveOn a b ψ) {t : ℝ}
    (ht : t ∈ Icc a b) :
    derivWithin (realUnitTangent a b ψ) (Icc a b) t =
      (‖derivWithin ψ (Icc a b) t‖ * realSignedCurvature a b ψ t) • realUnitNormal a b ψ t := by
  let T := realUnitTangent a b ψ
  have hT_diff := ((hψ.contDiffOn_realUnitTangent hab) t ht).differentiableWithinAt infty_ne_zero
  have hnorm_const : EqOn (fun s ↦ ‖T s‖ ^ 2) (fun _ ↦ (1 : ℝ)) (Icc a b) := fun s hs ↦ by
    simp [T, hψ.norm_realUnitTangent hs]
  have hd_zero : derivWithin (fun s ↦ ‖T s‖ ^ 2) (Icc a b) t = 0 := by
    rw [derivWithin_congr hnorm_const (hnorm_const ht)]
    exact (hasDerivWithinAt_const t (Icc a b) (1 : ℝ)).derivWithin (uniqueDiffOn_Icc hab t ht)
  have hd_inner := hT_diff.hasDerivWithinAt.norm_sq.derivWithin (uniqueDiffOn_Icc hab t ht)
  have hort : ⟪T t, derivWithin T (Icc a b) t⟫_ℝ = 0 := by linarith
  have hexp := orthonormal_pair_rot90 (hψ.norm_realUnitTangent ht) (derivWithin T (Icc a b) t)
  rw [hort, zero_smul, zero_add] at hexp
  rw [hexp, realSignedCurvature_def, mul_div_cancel₀ _ (hψ.norm_derivWithin_pos ht).ne',
    real_inner_comm]; rfl

/-- Second planar Frenet equation $N_\psi'(t) = -(|\psi'(t)| \kappa_\psi(t)) T_\psi(t)$. -/
theorem IsRealRegularCurveOn.derivWithin_realUnitNormal {a b : ℝ} (hab : a < b)
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2)} (hψ : IsRealRegularCurveOn a b ψ) {t : ℝ}
    (ht : t ∈ Icc a b) :
    derivWithin (realUnitNormal a b ψ) (Icc a b) t =
      -(‖derivWithin ψ (Icc a b) t‖ * realSignedCurvature a b ψ t) • realUnitTangent a b ψ t := by
  have hT_diff := ((hψ.contDiffOn_realUnitTangent hab) t ht).differentiableWithinAt infty_ne_zero
  have hrot := (rot90.hasFDerivAt.comp_hasDerivWithinAt t hT_diff.hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc hab t ht)
  change derivWithin (rot90 ∘ realUnitTangent a b ψ) (Icc a b) t = _
  rw [hrot, hψ.derivWithin_realUnitTangent hab ht, map_smul, realUnitNormal_def, rot90_rot90,
    smul_neg, neg_smul]

/-- Explicit second-derivative formula $\kappa_\psi = \langle \psi'', \mathrm{rot}_{90}(\psi')
\rangle / |\psi'|^3$. -/
theorem IsRealRegularCurveOn.realSignedCurvature_eq {a b : ℝ} (hab : a < b)
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2)} (hψ : IsRealRegularCurveOn a b ψ) {t : ℝ}
    (ht : t ∈ Icc a b) :
    realSignedCurvature a b ψ t =
      ⟪derivWithin (derivWithin ψ (Icc a b)) (Icc a b) t,
        rot90 (derivWithin ψ (Icc a b) t)⟫_ℝ / ‖derivWithin ψ (Icc a b) t‖ ^ 3 := by
  let v := fun s ↦ ‖derivWithin ψ (Icc a b) s‖; let T := realUnitTangent a b ψ
  have hv_pos : ∀ s ∈ Icc a b, 0 < v s := fun s hs ↦ hψ.norm_derivWithin_pos hs
  have heq : EqOn (derivWithin ψ (Icc a b)) (v • T) (Icc a b) := fun s hs ↦ by
    simp [v, T, realUnitTangent_def, smul_smul, mul_inv_cancel₀ (hv_pos s hs).ne']
  have hv_diff := ((hψ.contDiffOn_norm_derivWithin hab) t ht).differentiableWithinAt infty_ne_zero
  have hT_diff := ((hψ.contDiffOn_realUnitTangent hab) t ht).differentiableWithinAt infty_ne_zero
  have hψ'' : derivWithin (derivWithin ψ (Icc a b)) (Icc a b) t =
      v t • derivWithin T (Icc a b) t + derivWithin v (Icc a b) t • T t := by
    rw [derivWithin_congr heq (heq ht)]
    exact (hv_diff.hasDerivWithinAt.smul hT_diff.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hab t ht)
  have hrot : rot90 (derivWithin ψ (Icc a b) t) = v t • realUnitNormal a b ψ t := by
    rw [heq ht]; exact map_smul rot90 (v t) (T t)
  have hp : ‖derivWithin ψ (Icc a b) t‖ ≠ 0 := (hv_pos t ht).ne'
  rw [hψ'', hrot, inner_add_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, inner_realUnitTangent_realUnitNormal, mul_zero,
    mul_zero, add_zero, realSignedCurvature_def]
  dsimp only [v, T]; field_simp

theorem realUnitTangent_vec2_graph {a b : ℝ} (hab : a < b) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ ∞ y (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    realUnitTangent a b (fun t ↦ vec2 t (y t)) x =
      (√(1 + derivWithin y (Icc a b) x ^ 2))⁻¹ • vec2 1 (derivWithin y (Icc a b) x) := by
  simp [realUnitTangent_def, derivWithin_vec2_graph hab hy hx]
theorem realUnitNormal_vec2_graph {a b : ℝ} (hab : a < b) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ ∞ y (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    realUnitNormal a b (fun t ↦ vec2 t (y t)) x =
      (√(1 + derivWithin y (Icc a b) x ^ 2))⁻¹ • vec2 (-derivWithin y (Icc a b) x) 1 := by
  rw [realUnitNormal_def, realUnitTangent_vec2_graph hab hy hx, map_smul, rot90_vec2]

/-- Signed curvature of a smooth planar graph `x ↦ vec2 x (y x)` on `[a, b]`. -/
theorem realSignedCurvature_vec2_graph {a b : ℝ} (hab : a < b) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ ∞ y (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    realSignedCurvature a b (fun t ↦ vec2 t (y t)) x =
      derivWithin (derivWithin y (Icc a b)) (Icc a b) x /
        √(1 + derivWithin y (Icc a b) x ^ 2) ^ 3 := by
  rw [(isRealRegularCurveOn_vec2_graph hab hy).realSignedCurvature_eq hab hx]
  have hd_eq : EqOn (derivWithin (fun t ↦ vec2 t (y t)) (Icc a b))
      (fun t ↦ vec2 1 (derivWithin y (Icc a b) t)) (Icc a b) :=
    fun t ht ↦ derivWithin_vec2_graph hab hy ht
  have hy' := hy.derivWithin (uniqueDiffOn_Icc hab) top_add_one_le_infty
  have hdd : derivWithin (derivWithin (fun t ↦ vec2 t (y t)) (Icc a b)) (Icc a b) x =
      vec2 0 (derivWithin (derivWithin y (Icc a b)) (Icc a b) x) := by
    rw [derivWithin_congr hd_eq (hd_eq hx)]
    exact (hasDerivWithinAt_vec2 (hasDerivWithinAt_const x (Icc a b) (1 : ℝ))
      ((hy' x hx).differentiableWithinAt infty_ne_zero).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hab x hx)
  rw [hdd, hd_eq hx, rot90_vec2, inner_vec2, norm_vec2]; simp

/-- Dual unit tangent vector field $T_\gamma(t) = |\psi'(t)|^{-1} \gamma'(t)$ on $[a, b]$. -/
noncomputable def dualUnitTangent (a b : ℝ) (γ : ℝ → DualPlane) (t : ℝ) : DualPlane :=
  ‖derivWithin (fun s ↦ realPart (γ s)) (Icc a b) t‖⁻¹ • derivWithin γ (Icc a b) t
theorem dualUnitTangent_def (a b : ℝ) (γ : ℝ → DualPlane) (t : ℝ) :
    dualUnitTangent a b γ t =
      ‖derivWithin (fun s ↦ realPart (γ s)) (Icc a b) t‖⁻¹ • derivWithin γ (Icc a b) t := by rfl

/-- Counterclockwise dual unit normal vector field $N_\gamma = \mathrm{dualRot}_{90}(T_\gamma)$. -/
noncomputable def dualUnitNormal (a b : ℝ) (γ : ℝ → DualPlane) (t : ℝ) : DualPlane :=
  dualRot90 (dualUnitTangent a b γ t)
theorem dualUnitNormal_def (a b : ℝ) (γ : ℝ → DualPlane) (t : ℝ) :
    dualUnitNormal a b γ t = dualRot90 (dualUnitTangent a b γ t) := by rfl

/-- Dual curvature $\kappa_\gamma = |\psi'|^{-1} \langle T_\gamma', N_\gamma \rangle$. -/
noncomputable def dualCurvature (a b : ℝ) (γ : ℝ → DualPlane) (t : ℝ) : DualNumber ℝ :=
  TrivSqZeroExt.inl ‖derivWithin (fun s ↦ realPart (γ s)) (Icc a b) t‖⁻¹ *
    dualInner (derivWithin (dualUnitTangent a b γ) (Icc a b) t) (dualUnitNormal a b γ t)
theorem dualCurvature_def (a b : ℝ) (γ : ℝ → DualPlane) (t : ℝ) :
    dualCurvature a b γ t =
      TrivSqZeroExt.inl ‖derivWithin (fun s ↦ realPart (γ s)) (Icc a b) t‖⁻¹ *
        dualInner (derivWithin (dualUnitTangent a b γ) (Icc a b) t)
          (dualUnitNormal a b γ t) := by rfl

/-- Normal component $\mu(t) = \langle \phi'(t), N_\psi(t) \rangle / |\psi'(t)|$ of $\gamma'$. -/
noncomputable def normalDualSpeed (a b : ℝ) (γ : ℝ → DualPlane) (t : ℝ) : ℝ :=
  ⟪derivWithin (fun s ↦ dualPart (γ s)) (Icc a b) t,
    realUnitNormal a b (fun s ↦ realPart (γ s)) t⟫_ℝ /
    ‖derivWithin (fun s ↦ realPart (γ s)) (Icc a b) t‖
theorem normalDualSpeed_def (a b : ℝ) (γ : ℝ → DualPlane) (t : ℝ) :
    normalDualSpeed a b γ t =
      ⟪derivWithin (fun s ↦ dualPart (γ s)) (Icc a b) t,
        realUnitNormal a b (fun s ↦ realPart (γ s)) t⟫_ℝ /
        ‖derivWithin (fun s ↦ realPart (γ s)) (Icc a b) t‖ := by rfl

theorem IsAdmissibleCurveOn.contDiffOn_normalDualSpeed {a b : ℝ} (hab : a < b)
    {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ) :
    ContDiffOn ℝ ∞ (normalDualSpeed a b γ) (Icc a b) :=
  (((hγ.contDiffOn_dualPart.derivWithin (uniqueDiffOn_Icc hab) top_add_one_le_infty).inner ℝ
    (hγ.isRealRegularCurveOn_realPart.contDiffOn_realUnitNormal hab)).div
    (hγ.isRealRegularCurveOn_realPart.contDiffOn_norm_derivWithin hab)
    fun _ ht ↦ (hγ.isRealRegularCurveOn_realPart.norm_derivWithin_pos ht).ne')
theorem IsAdmissibleCurveOn.contDiffOn_dualUnitTangent {a b : ℝ} (hab : a < b)
    {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ) :
    ContDiffOn ℝ ∞ (dualUnitTangent a b γ) (Icc a b) :=
  ((hγ.isRealRegularCurveOn_realPart.contDiffOn_norm_derivWithin hab).inv
    fun _ ht ↦ (hγ.isRealRegularCurveOn_realPart.norm_derivWithin_pos ht).ne').smul
    (hγ.contDiffOn.derivWithin (uniqueDiffOn_Icc hab) top_add_one_le_infty)
theorem IsAdmissibleCurveOn.contDiffOn_dualUnitNormal {a b : ℝ} (hab : a < b)
    {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ) :
    ContDiffOn ℝ ∞ (dualUnitNormal a b γ) (Icc a b) :=
  dualRot90.contDiff.comp_contDiffOn (hγ.contDiffOn_dualUnitTangent hab)
theorem IsAdmissibleCurveOn.isUnitDualVec_dualUnitTangent {a b : ℝ} (hab : a < b)
    {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ) {t : ℝ} (ht : t ∈ Icc a b) :
    IsUnitDualVec (dualUnitTangent a b γ t) :=
  ⟨by rw [dualUnitTangent_def, realPart_smul, realPart_derivWithin hab hγ.contDiffOn ht]
      exact hγ.isRealRegularCurveOn_realPart.norm_realUnitTangent ht,
   by rw [dualUnitTangent_def, realPart_smul, dualPart_smul,
        realPart_derivWithin hab hγ.contDiffOn ht, dualPart_derivWithin hab hγ.contDiffOn ht,
        real_inner_smul_left, real_inner_smul_right, hγ.inner_derivWithin_eq_zero ht, mul_zero,
        mul_zero]⟩
theorem IsAdmissibleCurveOn.isUnitDualVec_dualUnitNormal {a b : ℝ} (hab : a < b)
    {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ) {t : ℝ} (ht : t ∈ Icc a b) :
    IsUnitDualVec (dualUnitNormal a b γ t) :=
  (hγ.isUnitDualVec_dualUnitTangent hab ht).dualRot90
@[simp, grind =] theorem dualInner_dualUnitTangent_dualUnitNormal (a b : ℝ) (γ : ℝ → DualPlane)
    (t : ℝ) : dualInner (dualUnitTangent a b γ t) (dualUnitNormal a b γ t) = 0 :=
  dualInner_self_dualRot90 _

/-- Decomposition $T_\gamma(t) = T_\psi(t) + \varepsilon \mu(t) N_\psi(t)$ of `dualUnitTangent`. -/
theorem IsAdmissibleCurveOn.dualUnitTangent_eq {a b : ℝ} (hab : a < b)
    {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ) {t : ℝ} (ht : t ∈ Icc a b) :
    dualUnitTangent a b γ t =
      mkDualVec (realUnitTangent a b (fun s ↦ realPart (γ s)) t) 0 +
        (DualNumber.eps * TrivSqZeroExt.inl (normalDualSpeed a b γ t)) •
          mkDualVec (realUnitNormal a b (fun s ↦ realPart (γ s)) t) 0 := by
  let ψ := fun s ↦ realPart (γ s); let ϕ := fun s ↦ dualPart (γ s)
  have hreg := hγ.isRealRegularCurveOn_realPart
  have hexp := orthonormal_pair_rot90 (hreg.norm_realUnitTangent ht) (derivWithin ϕ (Icc a b) t)
  have hort : ⟪realUnitTangent a b ψ t, derivWithin ϕ (Icc a b) t⟫_ℝ = 0 := by
    rw [realUnitTangent_def, real_inner_smul_left, hγ.inner_derivWithin_eq_zero ht, mul_zero]
  rw [hort, zero_smul, zero_add, ← realUnitNormal_def] at hexp
  have hd_part : dualPart (dualUnitTangent a b γ t) =
      normalDualSpeed a b γ t • realUnitNormal a b ψ t := by
    rw [dualUnitTangent_def, dualPart_smul, dualPart_derivWithin hab hγ.contDiffOn ht]
    change ‖derivWithin ψ (Icc a b) t‖⁻¹ • derivWithin ϕ (Icc a b) t = _
    rw [hexp, smul_smul, normalDualSpeed_def, div_eq_inv_mul, real_inner_comm]
  apply dualSpace_ext
  · simp [dualUnitTangent_def, realPart_derivWithin hab hγ.contDiffOn ht, realUnitTangent_def]
  · rw [hd_part]; simp [ψ]

/-- Decomposition $N_\gamma(t) = N_\psi(t) - \varepsilon \mu(t) T_\psi(t)$ of `dualUnitNormal`. -/
theorem IsAdmissibleCurveOn.dualUnitNormal_eq {a b : ℝ} (hab : a < b)
    {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ) {t : ℝ} (ht : t ∈ Icc a b) :
    dualUnitNormal a b γ t =
      mkDualVec (realUnitNormal a b (fun s ↦ realPart (γ s)) t) 0 -
        (DualNumber.eps * TrivSqZeroExt.inl (normalDualSpeed a b γ t)) •
          mkDualVec (realUnitTangent a b (fun s ↦ realPart (γ s)) t) 0 := by
  rw [dualUnitNormal_def, hγ.dualUnitTangent_eq hab ht, map_add, dualRot90_dualSmul,
    dualRot90_mkDualVec, dualRot90_mkDualVec, map_zero, realUnitNormal_def, rot90_rot90]
  ext <;> simp

private theorem derivWithin_dualUnitTangent_eq_mkDualVec {a b : ℝ} (hab : a < b)
    {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ) {t : ℝ} (ht : t ∈ Icc a b) :
    derivWithin (dualUnitTangent a b γ) (Icc a b) t =
      mkDualVec (derivWithin (realUnitTangent a b fun s ↦ realPart (γ s)) (Icc a b) t)
        (normalDualSpeed a b γ t •
            derivWithin (realUnitNormal a b fun s ↦ realPart (γ s)) (Icc a b) t +
          derivWithin (normalDualSpeed a b γ) (Icc a b) t •
            realUnitNormal a b (fun s ↦ realPart (γ s)) t) := by
  have hreg := hγ.isRealRegularCurveOn_realPart
  have hT_eq : EqOn (dualUnitTangent a b γ)
      (fun s ↦ mkDualVec (realUnitTangent a b (fun r ↦ realPart (γ r)) s)
        ((normalDualSpeed a b γ • realUnitNormal a b fun r ↦ realPart (γ r)) s)) (Icc a b) := by
    intro s hs; rw [hγ.dualUnitTangent_eq hab hs]; ext <;> simp
  rw [derivWithin_congr hT_eq (hT_eq ht)]
  exact (hasDerivWithinAt_mkDualVec
    (((hreg.contDiffOn_realUnitTangent hab) t ht).differentiableWithinAt
      infty_ne_zero).hasDerivWithinAt
    ((((hγ.contDiffOn_normalDualSpeed hab) t ht).differentiableWithinAt
      infty_ne_zero).hasDerivWithinAt.smul
      (((hreg.contDiffOn_realUnitNormal hab) t ht).differentiableWithinAt
        infty_ne_zero).hasDerivWithinAt)).derivWithin (uniqueDiffOn_Icc hab t ht)

/-- Decomposition of `dualCurvature` along an admissible curve:
$\kappa_\gamma(t) = \kappa_\psi(t) + \varepsilon (\mu'(t) / |\psi'(t)|)$. -/
theorem IsAdmissibleCurveOn.dualCurvature_eq {a b : ℝ} (hab : a < b)
    {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ) {t : ℝ} (ht : t ∈ Icc a b) :
    dualCurvature a b γ t =
      dualNum (realSignedCurvature a b (fun s ↦ realPart (γ s)) t)
        (derivWithin (normalDualSpeed a b γ) (Icc a b) t /
          ‖derivWithin (fun s ↦ realPart (γ s)) (Icc a b) t‖) := by
  have hreg := hγ.isRealRegularCurveOn_realPart
  have hdTγ := derivWithin_dualUnitTangent_eq_mkDualVec hab hγ ht
  have hNγ : dualUnitNormal a b γ t =
      mkDualVec (realUnitNormal a b (fun s ↦ realPart (γ s)) t)
        (-(normalDualSpeed a b γ t • realUnitTangent a b (fun s ↦ realPart (γ s)) t)) := by
    rw [hγ.dualUnitNormal_eq hab ht]; ext <;> simp
  have hN_sq : ⟪realUnitNormal a b (fun s ↦ realPart (γ s)) t,
      realUnitNormal a b (fun s ↦ realPart (γ s)) t⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hreg.norm_realUnitNormal ht, one_pow]
  have hNT : ⟪realUnitNormal a b (fun s ↦ realPart (γ s)) t,
      realUnitTangent a b (fun s ↦ realPart (γ s)) t⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact inner_realUnitTangent_realUnitNormal a b _ t
  ext
  · rw [fst_dualNum, dualCurvature_def, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, hdTγ, hNγ,
      fst_dualInner, realPart_mkDualVec, realPart_mkDualVec, realSignedCurvature_def,
      div_eq_inv_mul]
  · rw [snd_dualNum, dualCurvature_def, DualNumber.snd_mul, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, zero_mul, add_zero, hdTγ, hNγ, snd_dualInner, realPart_mkDualVec,
      dualPart_mkDualVec, realPart_mkDualVec, dualPart_mkDualVec,
      hreg.derivWithin_realUnitTangent hab ht, hreg.derivWithin_realUnitNormal hab ht]
    simp only [inner_neg_right, inner_add_left, real_inner_smul_left, real_inner_smul_right,
      inner_realUnitTangent_realUnitNormal, hNT, hN_sq]; ring

/-- Dual Frenet equation $T_\gamma'(t) = (|\psi'(t)| \kappa_\gamma(t)) N_\gamma(t)$ on `[a, b]`. -/
theorem IsAdmissibleCurveOn.derivWithin_dualUnitTangent {a b : ℝ} (hab : a < b)
    {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ) {t : ℝ} (ht : t ∈ Icc a b) :
    derivWithin (dualUnitTangent a b γ) (Icc a b) t =
      (TrivSqZeroExt.inl ‖derivWithin (fun s ↦ realPart (γ s)) (Icc a b) t‖ *
        dualCurvature a b γ t) • dualUnitNormal a b γ t := by
  have hreg := hγ.isRealRegularCurveOn_realPart
  have hNγ : dualUnitNormal a b γ t =
      mkDualVec (realUnitNormal a b (fun s ↦ realPart (γ s)) t)
        (-(normalDualSpeed a b γ t • realUnitTangent a b (fun s ↦ realPart (γ s)) t)) := by
    rw [hγ.dualUnitNormal_eq hab ht]; ext <;> simp
  rw [derivWithin_dualUnitTangent_eq_mkDualVec hab hγ ht, hNγ, hγ.dualCurvature_eq hab ht]
  apply dualSpace_ext
  · simp [hreg.derivWithin_realUnitTangent hab ht]
  · simp only [dualPart_mkDualVec, dualPart_dualSmul, realPart_mkDualVec, TrivSqZeroExt.fst_mul,
      DualNumber.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, fst_dualNum, snd_dualNum,
      zero_mul, add_zero, hreg.derivWithin_realUnitNormal hab ht,
      mul_div_cancel₀ _ (hreg.norm_derivWithin_pos ht).ne']
    ext i; simp; ring

/-- Unit-speed dual curvature identity: if an admissible curve $\gamma = \psi + \varepsilon \phi$
is parametrized by arc-length on $[a, b]$ ($|\psi'(s)| = 1$ everywhere on $[a, b]$), then
$\kappa_\gamma(s) = \kappa_\psi(s) + \varepsilon \langle \phi''(s), N_\psi(s) \rangle$. -/
theorem IsAdmissibleCurveOn.dualCurvature_of_unitSpeed {a b : ℝ} (hab : a < b)
    {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ)
    (hunit : ∀ s ∈ Icc a b, ‖derivWithin (fun r ↦ realPart (γ r)) (Icc a b) s‖ = 1)
    {s : ℝ} (hs : s ∈ Icc a b) :
    dualCurvature a b γ s =
      dualNum (realSignedCurvature a b (fun r ↦ realPart (γ r)) s)
        ⟪derivWithin (derivWithin (fun r ↦ dualPart (γ r)) (Icc a b)) (Icc a b) s,
          realUnitNormal a b (fun r ↦ realPart (γ r)) s⟫_ℝ := by
  let ψ := fun r ↦ realPart (γ r); let ϕ := fun r ↦ dualPart (γ r)
  let N := realUnitNormal a b ψ; have hreg := hγ.isRealRegularCurveOn_realPart
  rw [hγ.dualCurvature_eq hab hs, hunit s hs, div_one]; congr 1
  have hμ_eq : EqOn (normalDualSpeed a b γ)
      (fun u ↦ ⟪derivWithin ϕ (Icc a b) u, N u⟫_ℝ) (Icc a b) := fun u hu ↦ by
    simp [normalDualSpeed_def, hunit u hu, ϕ, N, ψ]
  have hϕ'_diff := ((hγ.contDiffOn_dualPart.derivWithin (uniqueDiffOn_Icc hab)
    top_add_one_le_infty) s hs).differentiableWithinAt infty_ne_zero
  have hN_diff := ((hreg.contDiffOn_realUnitNormal hab) s hs).differentiableWithinAt infty_ne_zero
  have hort_symm : ⟪derivWithin ϕ (Icc a b) s, derivWithin ψ (Icc a b) s⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hγ.inner_derivWithin_eq_zero hs
  rw [derivWithin_congr hμ_eq (hμ_eq hs),
    (hϕ'_diff.hasDerivWithinAt.inner ℝ hN_diff.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hab s hs),
    hreg.derivWithin_realUnitNormal hab hs, realUnitTangent_def, hunit s hs, inv_one, one_smul,
    real_inner_smul_right]
  dsimp only [ψ, ϕ, N] at hort_symm ⊢; rw [hort_symm, mul_zero, zero_add]

theorem realUnitTangent_comp_reparam {a b c d : ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2)} (hψ : IsRealRegularCurveOn a b ψ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc c d)) (hmaps : Set.MapsTo f (Icc c d) (Icc a b))
    (hf' : ∀ s ∈ Icc c d, 0 < derivWithin f (Icc c d) s) {s : ℝ} (hs : s ∈ Icc c d) :
    realUnitTangent c d (ψ ∘ f) s = realUnitTangent a b ψ (f s) := by
  have hcomp := derivWithin.scomp s
    ((hψ.contDiffOn (f s) (hmaps hs)).differentiableWithinAt infty_ne_zero)
    ((hf s hs).differentiableWithinAt infty_ne_zero) hmaps
  have hpos := hf' s hs
  have hsc : (derivWithin f (Icc c d) s * ‖derivWithin ψ (Icc a b) (f s)‖)⁻¹ *
      derivWithin f (Icc c d) s = ‖derivWithin ψ (Icc a b) (f s)‖⁻¹ := by field_simp [hpos.ne']
  rw [realUnitTangent_def, hcomp, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, smul_smul, hsc,
    ← realUnitTangent_def]

theorem realUnitNormal_comp_reparam {a b c d : ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2)} (hψ : IsRealRegularCurveOn a b ψ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc c d)) (hmaps : Set.MapsTo f (Icc c d) (Icc a b))
    (hf' : ∀ s ∈ Icc c d, 0 < derivWithin f (Icc c d) s) {s : ℝ} (hs : s ∈ Icc c d) :
    realUnitNormal c d (ψ ∘ f) s = realUnitNormal a b ψ (f s) := by
  rw [realUnitNormal_def, realUnitTangent_comp_reparam hψ hf hmaps hf' hs, ← realUnitNormal_def]

theorem realSignedCurvature_comp_reparam {a b c d : ℝ} (hab : a < b)
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2)} (hψ : IsRealRegularCurveOn a b ψ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc c d)) (hmaps : Set.MapsTo f (Icc c d) (Icc a b))
    (hf' : ∀ s ∈ Icc c d, 0 < derivWithin f (Icc c d) s) {s : ℝ} (hs : s ∈ Icc c d) :
    realSignedCurvature c d (ψ ∘ f) s = realSignedCurvature a b ψ (f s) := by
  have hTeq : EqOn (realUnitTangent c d (ψ ∘ f)) ((realUnitTangent a b ψ) ∘ f) (Icc c d) :=
    fun u hu ↦ realUnitTangent_comp_reparam hψ hf hmaps hf' hu
  have hdT : derivWithin (realUnitTangent c d (ψ ∘ f)) (Icc c d) s =
      derivWithin f (Icc c d) s • derivWithin (realUnitTangent a b ψ) (Icc a b) (f s) := by
    rw [derivWithin_congr hTeq (hTeq hs)]
    exact derivWithin.scomp s
      (((hψ.contDiffOn_realUnitTangent hab) (f s) (hmaps hs)).differentiableWithinAt infty_ne_zero)
      ((hf s hs).differentiableWithinAt infty_ne_zero) hmaps
  have hdψ := derivWithin.scomp s
    ((hψ.contDiffOn (f s) (hmaps hs)).differentiableWithinAt infty_ne_zero)
    ((hf s hs).differentiableWithinAt infty_ne_zero) hmaps
  have hpos := hf' s hs
  rw [realSignedCurvature_def, hdT, realUnitNormal_comp_reparam hψ hf hmaps hf' hs, hdψ,
    real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
    mul_div_mul_left _ _ hpos.ne', ← realSignedCurvature_def]

theorem dualUnitTangent_comp_reparam {a b c d : ℝ}
    {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc c d)) (hmaps : Set.MapsTo f (Icc c d) (Icc a b))
    (hf' : ∀ s ∈ Icc c d, 0 < derivWithin f (Icc c d) s) {s : ℝ} (hs : s ∈ Icc c d) :
    dualUnitTangent c d (γ ∘ f) s = dualUnitTangent a b γ (f s) := by
  have hdγ := derivWithin.scomp s
    ((hγ.contDiffOn (f s) (hmaps hs)).differentiableWithinAt infty_ne_zero)
    ((hf s hs).differentiableWithinAt infty_ne_zero) hmaps
  have hdψ := derivWithin.scomp s
    ((hγ.contDiffOn_realPart (f s) (hmaps hs)).differentiableWithinAt infty_ne_zero)
    ((hf s hs).differentiableWithinAt infty_ne_zero) hmaps
  have hpos := hf' s hs
  have hsc : (derivWithin f (Icc c d) s *
      ‖derivWithin (fun t ↦ realPart (γ t)) (Icc a b) (f s)‖)⁻¹ * derivWithin f (Icc c d) s =
      ‖derivWithin (fun t ↦ realPart (γ t)) (Icc a b) (f s)‖⁻¹ := by field_simp [hpos.ne']
  rw [dualUnitTangent_def]
  change ‖derivWithin ((fun t ↦ realPart (γ t)) ∘ f) (Icc c d) s‖⁻¹ •
      derivWithin (γ ∘ f) (Icc c d) s = _
  rw [hdψ, hdγ, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, smul_smul, hsc,
    ← dualUnitTangent_def]

theorem dualUnitNormal_comp_reparam {a b c d : ℝ}
    {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc c d)) (hmaps : Set.MapsTo f (Icc c d) (Icc a b))
    (hf' : ∀ s ∈ Icc c d, 0 < derivWithin f (Icc c d) s) {s : ℝ} (hs : s ∈ Icc c d) :
    dualUnitNormal c d (γ ∘ f) s = dualUnitNormal a b γ (f s) := by
  rw [dualUnitNormal_def, dualUnitTangent_comp_reparam hγ hf hmaps hf' hs, ← dualUnitNormal_def]

/-- Orientation-preserving smooth reparametrization invariance of `dualCurvature`. -/
theorem dualCurvature_comp_reparam {a b c d : ℝ} (hab : a < b)
    {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc c d)) (hmaps : Set.MapsTo f (Icc c d) (Icc a b))
    (hf' : ∀ s ∈ Icc c d, 0 < derivWithin f (Icc c d) s) {s : ℝ} (hs : s ∈ Icc c d) :
    dualCurvature c d (γ ∘ f) s = dualCurvature a b γ (f s) := by
  have hTeq : EqOn (dualUnitTangent c d (γ ∘ f)) ((dualUnitTangent a b γ) ∘ f) (Icc c d) :=
    fun u hu ↦ dualUnitTangent_comp_reparam hγ hf hmaps hf' hu
  have hdT : derivWithin (dualUnitTangent c d (γ ∘ f)) (Icc c d) s =
      derivWithin f (Icc c d) s • derivWithin (dualUnitTangent a b γ) (Icc a b) (f s) := by
    rw [derivWithin_congr hTeq (hTeq hs)]
    exact derivWithin.scomp s
      (((hγ.contDiffOn_dualUnitTangent hab) (f s) (hmaps hs)).differentiableWithinAt infty_ne_zero)
      ((hf s hs).differentiableWithinAt infty_ne_zero) hmaps
  have hdψ := derivWithin.scomp s
    ((hγ.contDiffOn_realPart (f s) (hmaps hs)).differentiableWithinAt infty_ne_zero)
    ((hf s hs).differentiableWithinAt infty_ne_zero) hmaps
  have hpos := hf' s hs
  rw [dualCurvature_def]
  change TrivSqZeroExt.inl ‖derivWithin ((fun t ↦ realPart (γ t)) ∘ f) (Icc c d) s‖⁻¹ *
      dualInner (derivWithin (dualUnitTangent c d (γ ∘ f)) (Icc c d) s)
        (dualUnitNormal c d (γ ∘ f) s) = _
  rw [hdψ, hdT, dualUnitNormal_comp_reparam hγ hf hmaps hf' hs, dualInner_smul_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos hpos]
  ext
  · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_smul, smul_eq_mul,
      dualCurvature_def]; field_simp [hpos.ne']
  · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_smul, smul_eq_mul, zero_mul, add_zero, dualCurvature_def]
    field_simp [hpos.ne']

/-- Agreement of `dualCurvature` of an admissible curve with the unit-speed formula on `γ ∘ f`. -/
theorem IsAdmissibleCurveOn.dualCurvature_eq_arcLength {a b L : ℝ} (hab : a < b) (hL : 0 < L)
    {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 L)) (hmaps : Set.MapsTo f (Icc 0 L) (Icc a b))
    (hf' : ∀ s ∈ Icc 0 L, 0 < derivWithin f (Icc 0 L) s)
    (hunit : ∀ s ∈ Icc 0 L, ‖derivWithin (fun r ↦ realPart ((γ ∘ f) r)) (Icc 0 L) s‖ = 1)
    {s : ℝ} (hs : s ∈ Icc 0 L) :
    dualCurvature a b γ (f s) =
      dualNum (realSignedCurvature a b (fun t ↦ realPart (γ t)) (f s))
        ⟪derivWithin (derivWithin (fun r ↦ dualPart ((γ ∘ f) r)) (Icc 0 L)) (Icc 0 L) s,
          realUnitNormal 0 L (fun r ↦ realPart ((γ ∘ f) r)) s⟫_ℝ := by
  rw [← dualCurvature_comp_reparam hab hγ hf hmaps hf' hs,
    (hγ.comp_reparam hf hmaps hf').dualCurvature_of_unitSpeed hL hunit hs]
  congr 1
  exact realSignedCurvature_comp_reparam hab hγ.isRealRegularCurveOn_realPart hf hmaps hf' hs

/-- Along an admissible dual graph curve, `normalDualSpeed` equals `derivWithin z (Set.Icc a b)`. -/
theorem normalDualSpeed_dualGraphCurve {a b : ℝ} (hab : a < b) {y w z : ℝ → ℝ}
    (hγ : IsAdmissibleCurveOn a b (dualGraphCurve y w z)) {x : ℝ} (hx : x ∈ Icc a b) :
    normalDualSpeed a b (dualGraphCurve y w z) x = derivWithin z (Icc a b) x := by
  obtain ⟨hy, hw, hz, hort⟩ := (isAdmissibleCurveOn_dualGraphCurve_iff hab).mp hγ
  have hdψ : derivWithin (fun s ↦ realPart (dualGraphCurve y w z s)) (Icc a b) x =
      vec2 1 (derivWithin y (Icc a b) x) := by
    simp only [realPart_dualGraphCurve]; exact derivWithin_vec2_graph hab hy hx
  have hdϕ : derivWithin (fun s ↦ dualPart (dualGraphCurve y w z s)) (Icc a b) x =
      vec2 (derivWithin w (Icc a b) x) (derivWithin z (Icc a b) x) := by
    simp only [dualPart_dualGraphCurve]
    exact derivWithin_vec2 (uniqueDiffOn_Icc hab x hx)
      ((hw x hx).differentiableWithinAt infty_ne_zero)
      ((hz x hx).differentiableWithinAt infty_ne_zero)
  have hw' : derivWithin w (Icc a b) x = -derivWithin y (Icc a b) x * derivWithin z (Icc a b) x :=
    by linarith [hort x hx]
  have hpos : 0 < 1 + derivWithin y (Icc a b) x ^ 2 := by positivity
  have hsqrt : √(1 + derivWithin y (Icc a b) x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [normalDualSpeed_def, hdϕ, hdψ, norm_vec2]
  simp only [realPart_dualGraphCurve, realUnitNormal_vec2_graph hab hy hx, one_pow,
    real_inner_smul_right, inner_vec2, hw']
  have hsq : (-derivWithin y (Icc a b) x * derivWithin z (Icc a b) x *
        -derivWithin y (Icc a b) x + derivWithin z (Icc a b) x * 1) =
      derivWithin z (Icc a b) x * √(1 + derivWithin y (Icc a b) x ^ 2) ^ 2 := by
    rw [Real.sq_sqrt hpos.le]; ring
  rw [hsq]; field_simp [hsqrt]

/-- Dual unit tangent vector $T_\gamma = T_\psi + \varepsilon z' N_\psi$ of a dual graph curve. -/
theorem dualUnitTangent_dualGraphCurve {a b : ℝ} (hab : a < b) {y w z : ℝ → ℝ}
    (hγ : IsAdmissibleCurveOn a b (dualGraphCurve y w z)) {x : ℝ} (hx : x ∈ Icc a b) :
    dualUnitTangent a b (dualGraphCurve y w z) x =
      mkDualVec (realUnitTangent a b (fun t ↦ vec2 t (y t)) x) 0 +
        (DualNumber.eps * TrivSqZeroExt.inl (derivWithin z (Icc a b) x)) •
          mkDualVec (realUnitNormal a b (fun t ↦ vec2 t (y t)) x) 0 := by
  rw [hγ.dualUnitTangent_eq hab hx, normalDualSpeed_dualGraphCurve hab hγ hx]
  simp [realPart_dualGraphCurve]

/-- Dual unit normal vector $N_\gamma = N_\psi - \varepsilon z' T_\psi$ of a dual graph curve. -/
theorem dualUnitNormal_dualGraphCurve {a b : ℝ} (hab : a < b) {y w z : ℝ → ℝ}
    (hγ : IsAdmissibleCurveOn a b (dualGraphCurve y w z)) {x : ℝ} (hx : x ∈ Icc a b) :
    dualUnitNormal a b (dualGraphCurve y w z) x =
      mkDualVec (realUnitNormal a b (fun t ↦ vec2 t (y t)) x) 0 -
        (DualNumber.eps * TrivSqZeroExt.inl (derivWithin z (Icc a b) x)) •
          mkDualVec (realUnitTangent a b (fun t ↦ vec2 t (y t)) x) 0 := by
  rw [hγ.dualUnitNormal_eq hab hx, normalDualSpeed_dualGraphCurve hab hγ hx]
  simp [realPart_dualGraphCurve]

/-- Dual curvature $\kappa_\gamma = \kappa_\psi + \varepsilon z'' / \sqrt{1 + y'^2}$ of a dual graph
curve. -/
theorem dualCurvature_dualGraphCurve_eq_realSignedCurvature {a b : ℝ} (hab : a < b) {y w z : ℝ → ℝ}
    (hγ : IsAdmissibleCurveOn a b (dualGraphCurve y w z)) {x : ℝ} (hx : x ∈ Icc a b) :
    dualCurvature a b (dualGraphCurve y w z) x =
      dualNum (realSignedCurvature a b (fun t ↦ vec2 t (y t)) x)
        (derivWithin (derivWithin z (Icc a b)) (Icc a b) x /
          √(1 + derivWithin y (Icc a b) x ^ 2)) := by
  obtain ⟨hy, _, _, _⟩ := (isAdmissibleCurveOn_dualGraphCurve_iff hab).mp hγ
  have hμ_eq : EqOn (normalDualSpeed a b (dualGraphCurve y w z))
      (derivWithin z (Icc a b)) (Icc a b) := fun u hu ↦ normalDualSpeed_dualGraphCurve hab hγ hu
  have hdψ : derivWithin (fun s ↦ realPart (dualGraphCurve y w z s)) (Icc a b) x =
      vec2 1 (derivWithin y (Icc a b) x) := by
    simp only [realPart_dualGraphCurve]; exact derivWithin_vec2_graph hab hy hx
  rw [hγ.dualCurvature_eq hab hx, derivWithin_congr hμ_eq (hμ_eq hx), hdψ, norm_vec2, one_pow]
  simp only [realPart_dualGraphCurve]

/-- Coordinate formula $\kappa_\gamma = y'' / (\sqrt{1 + y'^2})^3 + \varepsilon z'' /
\sqrt{1 + y'^2}$ for an admissible dual graph curve. -/
theorem dualCurvature_dualGraphCurve {a b : ℝ} (hab : a < b) {y w z : ℝ → ℝ}
    (hγ : IsAdmissibleCurveOn a b (dualGraphCurve y w z)) {x : ℝ} (hx : x ∈ Icc a b) :
    dualCurvature a b (dualGraphCurve y w z) x =
      dualNum (derivWithin (derivWithin y (Icc a b)) (Icc a b) x /
          √(1 + derivWithin y (Icc a b) x ^ 2) ^ 3)
        (derivWithin (derivWithin z (Icc a b)) (Icc a b) x /
          √(1 + derivWithin y (Icc a b) x ^ 2)) := by
  obtain ⟨hy, _, _, _⟩ := (isAdmissibleCurveOn_dualGraphCurve_iff hab).mp hγ
  rw [dualCurvature_dualGraphCurve_eq_realSignedCurvature hab hγ hx,
    realSignedCurvature_vec2_graph hab hy hx]

end Papers.arxiv_2603_02107
