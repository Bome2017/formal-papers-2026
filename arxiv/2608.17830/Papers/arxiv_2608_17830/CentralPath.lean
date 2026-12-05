module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Oliver Stein, Alain
   Zemkoho, "A single loop method for quadratic minmax optimization", arXiv:2608.17830,
   https://arxiv.org/abs/2608.17830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17830.Basic
public import Papers.arxiv_2608_17830.NonDegeneracy
public import PaperLib.Optimization.InteriorPoint.StandardFormQP
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Central Path Existence, Non-Singularity, and Local Implicit Function Theorem

Formalization of Sections 3.1–3.2 (up to `(3.10)`) and Appendix B of Stefano Cipolla, Oliver Stein,
and Alain Zemkoho, *A single loop method for quadratic minmax optimization* (`arXiv:2608.17830`):

- **Euclidean primal-dual space**: `IPMIdx`, `IPMVec`, `packIPM`, `ipmZ`, `ipmLam`, `ipmS`,
  `eHatVec`, `dualityMeasure`, and norm bridges to `Optimization.InteriorPoint.vecNorm`.
- **Log-barrier & KKT maps (§3.1)**: `barrierObj`, `ipmF`, `ipmHatF`, `ipmHatFVec`, and
  `ipmHatF_eq_zero_iff_jointKKT`.
- **Central path & non-singularity (§3.2)**: `ipmH`,
  `centralPath`, `dHatF`, `dHatFLin`, `HasNonSingularityHyp`,
  and Lemma 3.2 (`hasNonSingularityHyp_iff_isNonDegenerateStationaryTuple`).
- **Differentiability & uniform invertibility**: `hasFDerivAt_ipmHatFVec`,
  `norm_dHatFLin_sub_le`, and Lemma 3.3 (`uniformBoundedness_dHatF`).
- **Local Implicit Function Theorem (Theorem 3.4, App. B)**: `centralPathSol`,
  `implicitFunctionTheorem_centralPath` via `ContractingWith (1 / 2)` on
  `Metric.closedBall vStar δ`.
- **Local positivity & convergence radii**: `complSumMin`, `complSumMin_pos`,
  `localPositivity_centralPath`, `deltaStar`, `muStar`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set
open scoped Topology BigOperators NNReal

namespace Papers.arxiv_2608_17830

/-! ### 1. Euclidean Primal-Dual Space `IPMVec`, Norms, and `dualityMeasure` -/

section IPMVecSpace

/-- Joint index type `(Fin n ⊕ Fin m) ⊕ (Fin p ⊕ Fin q) ⊕ (Fin n ⊕ Fin m)` for
primal-dual IPM vectors `(z, λ, s)`. -/
abbrev IPMIdx (n m p q : ℕ) : Type :=
  (Fin n ⊕ Fin m) ⊕ (Fin p ⊕ Fin q) ⊕ (Fin n ⊕ Fin m)

/-- Euclidean primal-dual iterate space `ℝ^{2(n+m)+p+q}` equipped with the `ℓ₂` norm. -/
abbrev IPMVec (n m p q : ℕ) : Type :=
  EuclideanSpace ℝ (IPMIdx n m p q)

/-- Pack primal, multiplier, and slack block vectors `(z, λ, s)` into `IPMVec n m p q`. -/
noncomputable def packIPM {n m p q : ℕ} (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ)
    (s : Fin n ⊕ Fin m → ℝ) : IPMVec n m p q :=
  WithLp.toLp 2 (Sum.elim z (Sum.elim lam s))

/-- Extract the primal block `z = (x, y)` from `v : IPMVec n m p q`. -/
def ipmZ {n m p q : ℕ} (v : IPMVec n m p q) : Fin n ⊕ Fin m → ℝ := fun i ↦ v (Sum.inl i)

/-- Extract the multiplier block `λ = (λ_O, λ_I)` from `v : IPMVec n m p q`. -/
def ipmLam {n m p q : ℕ} (v : IPMVec n m p q) : Fin p ⊕ Fin q → ℝ :=
  fun i ↦ v (Sum.inr (Sum.inl i))

/-- Extract the slack block `s = (s_O, s_I)` from `v : IPMVec n m p q`. -/
def ipmS {n m p q : ℕ} (v : IPMVec n m p q) : Fin n ⊕ Fin m → ℝ :=
  fun i ↦ v (Sum.inr (Sum.inr i))

/-- Canonical central-path perturbation vector `(0, 0, e) ∈ IPMVec n m p q`. -/
noncomputable def eHatVec (n m p q : ℕ) : IPMVec n m p q := packIPM 0 0 (fun _ ↦ 1)

@[simp] theorem ipmZ_packIPM {n m p q : ℕ} (z : Fin n ⊕ Fin m → ℝ) (l : Fin p ⊕ Fin q → ℝ)
    (s : Fin n ⊕ Fin m → ℝ) : ipmZ (packIPM z l s) = z := rfl
@[simp] theorem ipmLam_packIPM {n m p q : ℕ} (z : Fin n ⊕ Fin m → ℝ) (l : Fin p ⊕ Fin q → ℝ)
    (s : Fin n ⊕ Fin m → ℝ) : ipmLam (packIPM z l s) = l := rfl
@[simp] theorem ipmS_packIPM {n m p q : ℕ} (z : Fin n ⊕ Fin m → ℝ) (l : Fin p ⊕ Fin q → ℝ)
    (s : Fin n ⊕ Fin m → ℝ) : ipmS (packIPM z l s) = s := rfl
@[simp] theorem packIPM_eta {n m p q : ℕ} (v : IPMVec n m p q) :
    packIPM (ipmZ v) (ipmLam v) (ipmS v) = v := by ext (i | i | i) <;> rfl
@[simp] theorem ipmZ_zero {n m p q : ℕ} : ipmZ (0 : IPMVec n m p q) = 0 := rfl
@[simp] theorem ipmLam_zero {n m p q : ℕ} : ipmLam (0 : IPMVec n m p q) = 0 := rfl
@[simp] theorem ipmS_zero {n m p q : ℕ} : ipmS (0 : IPMVec n m p q) = 0 := rfl
@[simp] theorem ipmZ_sub {n m p q : ℕ} (u v : IPMVec n m p q) :
    ipmZ (u - v) = ipmZ u - ipmZ v := rfl
@[simp] theorem ipmLam_sub {n m p q : ℕ} (u v : IPMVec n m p q) :
    ipmLam (u - v) = ipmLam u - ipmLam v := rfl
@[simp] theorem ipmS_sub {n m p q : ℕ} (u v : IPMVec n m p q) :
    ipmS (u - v) = ipmS u - ipmS v := rfl
@[simp] theorem ipmZ_smul {n m p q : ℕ} (a : ℝ) (v : IPMVec n m p q) :
    ipmZ (a • v) = a • ipmZ v := rfl
@[simp] theorem ipmLam_smul {n m p q : ℕ} (a : ℝ) (v : IPMVec n m p q) :
    ipmLam (a • v) = a • ipmLam v := rfl
@[simp] theorem ipmS_smul {n m p q : ℕ} (a : ℝ) (v : IPMVec n m p q) :
    ipmS (a • v) = a • ipmS v := rfl

/-- Euclidean norm of `WithLp.toLp 2 v` equals `Optimization.InteriorPoint.vecNorm v`. -/
theorem norm_toLp_eq_vecNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ = Optimization.InteriorPoint.vecNorm v := by
  rw [EuclideanSpace.norm_eq, Optimization.InteriorPoint.vecNorm_def]
  exact congrArg Real.sqrt (by simp [dotProduct, sq])

/-- Squared Euclidean norm of `Sum.elim u w` equals the sum of squared `vecNorm`s. -/
theorem vecNorm_sumElim_sq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (u : ι₁ → ℝ) (w : ι₂ → ℝ) :
    Optimization.InteriorPoint.vecNorm (Sum.elim u w) ^ 2 =
      Optimization.InteriorPoint.vecNorm u ^ 2 + Optimization.InteriorPoint.vecNorm w ^ 2 := by
  rw [Optimization.InteriorPoint.vecNorm_sq, Optimization.InteriorPoint.vecNorm_sq,
    Optimization.InteriorPoint.vecNorm_sq, dotProduct, dotProduct, dotProduct,
    Fintype.sum_sum_type]
  simp

/-- `vecNorm u` is bounded by `vecNorm (Sum.elim u w)`. -/
theorem vecNorm_left_le_sumElim {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (u : ι₁ → ℝ) (w : ι₂ → ℝ) :
    Optimization.InteriorPoint.vecNorm u ≤ Optimization.InteriorPoint.vecNorm (Sum.elim u w) := by
  refine le_of_sq_le_sq ?_ (Optimization.InteriorPoint.vecNorm_nonneg _)
  rw [vecNorm_sumElim_sq]
  linarith [sq_nonneg (Optimization.InteriorPoint.vecNorm w)]

/-- `vecNorm w` is bounded by `vecNorm (Sum.elim u w)`. -/
theorem vecNorm_right_le_sumElim {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (u : ι₁ → ℝ) (w : ι₂ → ℝ) :
    Optimization.InteriorPoint.vecNorm w ≤ Optimization.InteriorPoint.vecNorm (Sum.elim u w) := by
  refine le_of_sq_le_sq ?_ (Optimization.InteriorPoint.vecNorm_nonneg _)
  rw [vecNorm_sumElim_sq]
  linarith [sq_nonneg (Optimization.InteriorPoint.vecNorm u)]

/-- Squared Euclidean norm decomposition of `v : IPMVec n m p q` into `z`, `λ`, and `s` blocks. -/
theorem norm_sq_ipmVec {n m p q : ℕ} (v : IPMVec n m p q) :
    ‖v‖ ^ 2 = ∑ k, (ipmZ v k) ^ 2 + ∑ j, (ipmLam v j) ^ 2 + ∑ k, (ipmS v k) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  conv_lhs => arg 2; rw [Fintype.sum_sum_type]
  rw [← add_assoc]; rfl

/-- Sum of squared norms of `ipmZ v` and `ipmS v` is bounded by `‖v‖ ^ 2`. -/
theorem sum_sq_ipmZ_add_ipmS_le {n m p q : ℕ} (v : IPMVec n m p q) :
    (∑ k, (ipmZ v k) ^ 2) + (∑ k, (ipmS v k) ^ 2) ≤ ‖v‖ ^ 2 := by
  rw [norm_sq_ipmVec]
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (ipmLam v j)]

/-- Norm of `eHatVec n m p q` equals `Real.sqrt (n + m)`. -/
theorem norm_eHatVec (n m p q : ℕ) : ‖eHatVec n m p q‖ = Real.sqrt ((n + m : ℕ) : ℝ) := by
  rw [eHatVec, packIPM, norm_toLp_eq_vecNorm, Optimization.InteriorPoint.vecNorm_def]
  exact congrArg Real.sqrt (by simp [dotProduct, Fintype.sum_sum_type])

private lemma hasDerivAt_ipmZ_coord {n m p q : ℕ} {g : ℝ → IPMVec n m p q} {g' : IPMVec n m p q}
    {μ : ℝ} (hg : HasDerivAt g g' μ) (k : Fin n ⊕ Fin m) :
    HasDerivAt (fun t ↦ ipmZ (g t) k) (ipmZ g' k) μ := by
  simpa [Function.comp_def, ipmZ] using
    (EuclideanSpace.proj (Sum.inl k)).hasFDerivAt.comp_hasDerivAt μ hg

private lemma hasDerivAt_ipmS_coord {n m p q : ℕ} {g : ℝ → IPMVec n m p q} {g' : IPMVec n m p q}
    {μ : ℝ} (hg : HasDerivAt g g' μ) (k : Fin n ⊕ Fin m) :
    HasDerivAt (fun t ↦ ipmS (g t) k) (ipmS g' k) μ := by
  simpa [Function.comp_def, ipmS] using
    (EuclideanSpace.proj (Sum.inr (Sum.inr k))).hasFDerivAt.comp_hasDerivAt μ hg

/-- Duality/complementarity measure `(z ⬝ᵥ s) / (n + m)`, delegating to
`Optimization.InteriorPoint.compMeasure`. -/
noncomputable def dualityMeasure {n m : ℕ} (z s : Fin n ⊕ Fin m → ℝ) : ℝ :=
  Optimization.InteriorPoint.compMeasure z s

theorem dualityMeasure_eq_div {n m : ℕ} [Nonempty (Fin n ⊕ Fin m)] (z s : Fin n ⊕ Fin m → ℝ) :
    dualityMeasure z s = (z ⬝ᵥ s) / ((n + m : ℕ) : ℝ) := by
  rw [dualityMeasure, Optimization.InteriorPoint.compMeasure_eq_div, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]

theorem dualityMeasure_pos {n m : ℕ} [Nonempty (Fin n ⊕ Fin m)] {z s : Fin n ⊕ Fin m → ℝ}
    (hz : ∀ k, 0 < z k) (hs : ∀ k, 0 < s k) : 0 < dualityMeasure z s :=
  Optimization.InteriorPoint.compMeasure_pos hz hs

theorem dualityMeasure_nonneg {n m : ℕ} {z s : Fin n ⊕ Fin m → ℝ}
    (hz : ∀ k, 0 ≤ z k) (hs : ∀ k, 0 ≤ s k) : 0 ≤ dualityMeasure z s :=
  Optimization.InteriorPoint.compMeasure_nonneg hz hs

end IPMVecSpace

namespace QuadraticMinMaxProblem

/-! ### 2. Barrier Objective, KKT Systems `F` and `\hat{F}`, and Central Path (§3.1–3.2) -/

section BarrierAndKKT

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

/-- Log-barrier minmax objective `f(x, y) - μ ∑_i log(x_i) + μ ∑_j log(y_j)` for `(P_μ)`. -/
noncomputable def barrierObj (μ : ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  P.obj x y - μ * ∑ i, Real.log (x i) + μ * ∑ j, Real.log (y j)

theorem barrierObj_def (μ : ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    P.barrierObj μ x y = P.obj x y - μ * ∑ i, Real.log (x i) + μ * ∑ j, Real.log (y j) := rfl

@[simp]
theorem barrierObj_zero (x : Fin n → ℝ) (y : Fin m → ℝ) : P.barrierObj 0 x y = P.obj x y := by
  simp [barrierObj_def]

/-- Primal-dual KKT equation mapping `F(z, λ, s)` in standard IPM form. -/
noncomputable def ipmF (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ)
    (s : Fin n ⊕ Fin m → ℝ) : IPMIdx n m p q → ℝ :=
  Sum.elim (P.jointQ *ᵥ z + P.jointC + P.jointAᵀ *ᵥ lam - signBlock n m *ᵥ s)
    (Sum.elim (P.jointA *ᵥ z - P.jointB) (z * s))

/-- Sign-adjusted KKT equation mapping `\hat{F}(z, λ, s)`. -/
noncomputable def ipmHatF (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ)
    (s : Fin n ⊕ Fin m → ℝ) : IPMIdx n m p q → ℝ :=
  Sum.elim (P.hatQ *ᵥ z + P.hatC + P.hatAT *ᵥ lam - s)
    (Sum.elim (P.jointA *ᵥ z - P.jointB) (z * s))

theorem ipmHatF_def (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ)
    (s : Fin n ⊕ Fin m → ℝ) :
    P.ipmHatF z lam s = Sum.elim (P.hatQ *ᵥ z + P.hatC + P.hatAT *ᵥ lam - s)
      (Sum.elim (P.jointA *ᵥ z - P.jointB) (z * s)) := rfl

/-- Vector-valued sign-adjusted KKT map `\hat{F} : IPMVec n m p q → IPMVec n m p q`. -/
noncomputable def ipmHatFVec (v : IPMVec n m p q) : IPMVec n m p q :=
  WithLp.toLp 2 (P.ipmHatF (ipmZ v) (ipmLam v) (ipmS v))

@[simp] theorem ipmZ_ipmHatFVec (v : IPMVec n m p q) :
    ipmZ (P.ipmHatFVec v) = P.hatQ *ᵥ ipmZ v + P.hatC + P.hatAT *ᵥ ipmLam v - ipmS v := rfl
@[simp] theorem ipmLam_ipmHatFVec (v : IPMVec n m p q) :
    ipmLam (P.ipmHatFVec v) = P.jointA *ᵥ ipmZ v - P.jointB := rfl
@[simp] theorem ipmS_ipmHatFVec (v : IPMVec n m p q) :
    ipmS (P.ipmHatFVec v) = ipmZ v * ipmS v := rfl

private lemma signBlock_mul_self (n m : ℕ) : signBlock n m * signBlock n m = 1 := by
  rw [signBlock_def, Matrix.fromBlocks_multiply]; simp

private lemma signBlock_mulVec_eq_zero_iff (n m : ℕ) (w : Fin n ⊕ Fin m → ℝ) :
    signBlock n m *ᵥ w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · calc
      w = (signBlock n m * signBlock n m) *ᵥ w := by rw [signBlock_mul_self, Matrix.one_mulVec]
      _ = signBlock n m *ᵥ (signBlock n m *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h, Matrix.mulVec_zero]
  · rintro rfl; exact Matrix.mulVec_zero _

/-- First block of `\hat{F}` is `signBlock` times the first block of `F`. -/
theorem ipmHatF_first_eq_signBlock_mulVec (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ)
    (s : Fin n ⊕ Fin m → ℝ) :
    P.hatQ *ᵥ z + P.hatC + P.hatAT *ᵥ lam - s =
      signBlock n m *ᵥ (P.jointQ *ᵥ z + P.jointC + P.jointAᵀ *ᵥ lam - signBlock n m *ᵥ s) := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, P.signBlock_mul_jointQ,
    P.signBlock_mulVec_jointC, P.signBlock_mul_jointAT, signBlock_mul_self, Matrix.one_mulVec]

/-- `\hat{F}(z, λ, s) = 0` holds if and only if `F(z, λ, s) = 0`. -/
theorem ipmHatF_eq_zero_iff_ipmF_eq_zero {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ}
    {s : Fin n ⊕ Fin m → ℝ} : P.ipmHatF z lam s = 0 ↔ P.ipmF z lam s = 0 := by
  rw [ipmHatF, ipmF, P.ipmHatF_first_eq_signBlock_mulVec]
  constructor <;> intro h <;> ext (k | j | k)
  · exact congrFun ((signBlock_mulVec_eq_zero_iff n m _).mp
      (funext fun i ↦ congrFun h (Sum.inl i))) k
  · exact congrFun h (Sum.inr (Sum.inl j))
  · exact congrFun h (Sum.inr (Sum.inr k))
  · exact congrFun ((signBlock_mulVec_eq_zero_iff n m _).mpr
      (funext fun i ↦ congrFun h (Sum.inl i))) k
  · exact congrFun h (Sum.inr (Sum.inl j))
  · exact congrFun h (Sum.inr (Sum.inr k))

/-- Under `z, s ≥ 0`, `\hat{F}(z, λ, s) = 0` is equivalent to the joint KKT system. -/
theorem ipmHatF_eq_zero_iff_jointKKT {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ}
    {s : Fin n ⊕ Fin m → ℝ} (hz : ∀ k, 0 ≤ z k) (hs : ∀ k, 0 ≤ s k) :
    P.ipmHatF z lam s = 0 ↔
      P.JointKKT (z ∘ Sum.inl) (z ∘ Sum.inr) (lam ∘ Sum.inl) (s ∘ Sum.inl)
        (lam ∘ Sum.inr) (s ∘ Sum.inr) := by
  have hz_e : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
  have hl_e : lam = Sum.elim (lam ∘ Sum.inl) (lam ∘ Sum.inr) := by ext (i | j) <;> rfl
  have hs_e : s = Sum.elim (s ∘ Sum.inl) (s ∘ Sum.inr) := by ext (i | j) <;> rfl
  rw [ipmHatF_def, jointKKT_iff, outerKKT_iff, innerKKT_iff, mem_outerSet_iff, mem_innerSet_iff]
  constructor
  · intro h
    have h1 : P.hatQ *ᵥ z + P.hatC + P.hatAT *ᵥ lam - s = 0 :=
      funext fun k ↦ congrFun h (Sum.inl k)
    have h2 : P.jointA *ᵥ z - P.jointB = 0 := funext fun j ↦ congrFun h (Sum.inr (Sum.inl j))
    have h3 : z * s = 0 := funext fun k ↦ congrFun h (Sum.inr (Sum.inr k))
    rw [hz_e, hl_e, hs_e] at h1
    rw [hz_e] at h2
    refine ⟨⟨⟨funext fun i ↦ ?_, fun i ↦ hz (Sum.inl i)⟩, fun i ↦ hs (Sum.inl i),
        fun i ↦ congrFun h3 (Sum.inl i), funext fun i ↦ ?_⟩,
      ⟨⟨funext fun j ↦ ?_, fun j ↦ hz (Sum.inr j)⟩, fun j ↦ hs (Sum.inr j),
        fun j ↦ congrFun h3 (Sum.inr j), funext fun j ↦ ?_⟩⟩
    · have hi := congrFun h2 (Sum.inl i)
      simp only [jointA_def, jointB_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
        Sum.elim_comp_inl, Sum.elim_inl, Pi.sub_apply, Pi.zero_apply] at hi
      linarith
    · have hi := congrFun h1 (Sum.inl i)
      simp only [hatQ_def, hatC_def, hatAT_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, Pi.sub_apply, Pi.add_apply,
        Pi.zero_apply] at hi ⊢
      linarith
    · have hj := congrFun h2 (Sum.inr j)
      simp only [jointA_def, jointB_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Sum.elim_inr, Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hj ⊢
      linarith
    · have hj := congrFun h1 (Sum.inr j)
      simp only [hatQ_def, hatC_def, hatAT_def, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec,
        Matrix.zero_mulVec, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr,
        Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hj ⊢
      linarith
  · rintro ⟨⟨⟨hO, _⟩, _, hcompO, hstatO⟩, ⟨⟨hI, _⟩, _, hcompI, hstatI⟩⟩
    ext (k | j | k)
    · rw [hz_e, hl_e, hs_e]
      rcases k with i | j
      · have hi := congrFun hstatO i
        simp only [Sum.elim_inl, hatQ_def, hatC_def, hatAT_def, Matrix.fromBlocks_mulVec,
          Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.sub_apply, Pi.add_apply,
          Pi.zero_apply] at hi ⊢
        linarith
      · have hj := congrFun hstatI j
        simp only [Sum.elim_inl, hatQ_def, hatC_def, hatAT_def, Matrix.fromBlocks_mulVec,
          Matrix.neg_mulVec, Matrix.zero_mulVec, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
          Sum.elim_inr, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hj ⊢
        linarith
    · rw [hz_e]
      rcases j with i | j
      · have hi := congrFun hO i
        simp only [Sum.elim_inr, Sum.elim_inl, jointA_def, jointB_def, Matrix.fromBlocks_mulVec,
          Matrix.zero_mulVec, add_zero, Sum.elim_comp_inl, Pi.sub_apply, Pi.zero_apply] at hi ⊢
        linarith
      · have hj := congrFun hI j
        simp only [Sum.elim_inr, Sum.elim_inl, jointA_def, jointB_def, Matrix.fromBlocks_mulVec,
          Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr, Pi.sub_apply, Pi.add_apply,
          Pi.zero_apply] at hj ⊢
        linarith
    · rcases k with i | j
      · simpa using hcompO i
      · simpa using hcompI j

/-- Homotopy equation mapping `H(v, μ) = \hat{F}(v) - μ (0, 0, e)`. -/
noncomputable def ipmH (v : IPMVec n m p q) (μ : ℝ) : IPMVec n m p q :=
  P.ipmHatFVec v - μ • eHatVec n m p q

theorem ipmH_def (v : IPMVec n m p q) (μ : ℝ) :
    P.ipmH v μ = P.ipmHatFVec v - μ • eHatVec n m p q := rfl

@[simp] theorem ipmH_zero_right (v : IPMVec n m p q) : P.ipmH v 0 = P.ipmHatFVec v := by
  simp [ipmH_def]

@[simp] theorem ipmZ_ipmH (v : IPMVec n m p q) (μ : ℝ) :
    ipmZ (P.ipmH v μ) = P.hatQ *ᵥ ipmZ v + P.hatC + P.hatAT *ᵥ ipmLam v - ipmS v := by
  simp [ipmH_def, eHatVec]

@[simp] theorem ipmLam_ipmH (v : IPMVec n m p q) (μ : ℝ) :
    ipmLam (P.ipmH v μ) = P.jointA *ᵥ ipmZ v - P.jointB := by
  simp [ipmH_def, eHatVec]

@[simp] theorem ipmS_ipmH (v : IPMVec n m p q) (μ : ℝ) :
    ipmS (P.ipmH v μ) = ipmZ v * ipmS v - μ • (fun _ ↦ 1) := by
  simp [ipmH_def, eHatVec]

/-- Central path `𝒞 = {(z_μ, λ_μ, s_μ) | z_μ > 0, s_μ > 0, H(z_μ, λ_μ, s_μ, μ) = 0, μ > 0}`. -/
def centralPath : Set ((Fin n ⊕ Fin m → ℝ) × (Fin p ⊕ Fin q → ℝ) × (Fin n ⊕ Fin m → ℝ)) :=
  {t | (∀ k, 0 < t.1 k) ∧ (∀ k, 0 < t.2.2 k) ∧
    ∃ μ > 0, P.ipmH (packIPM t.1 t.2.1 t.2.2) μ = 0}

theorem mem_centralPath_iff {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ}
    {s : Fin n ⊕ Fin m → ℝ} :
    (z, lam, s) ∈ P.centralPath ↔
      (∀ k, 0 < z k) ∧ (∀ k, 0 < s k) ∧ ∃ μ > 0, P.ipmH (packIPM z lam s) μ = 0 := Iff.rfl

end BarrierAndKKT

/-! ### 3. Nonsingularity Hypothesis and Jacobian Equivalence (Lemma 3.2) -/

section NonSingularity

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

/-- Jacobian matrix `D\hat{F}(z, λ, s) = ∂_v H(v, μ)` of the sign-adjusted KKT mapping. -/
def dHatF (z s : Fin n ⊕ Fin m → ℝ) : Matrix (IPMIdx n m p q) (IPMIdx n m p q) ℝ :=
  Matrix.fromBlocks P.hatQ (Matrix.fromCols P.hatAT (-1))
    (Matrix.fromRows P.jointA (Matrix.diagonal s))
    (Matrix.fromBlocks 0 0 0 (Matrix.diagonal z))

/-- Continuous linear map `IPMVec n m p q →L[ℝ] IPMVec n m p q` induced by `P.dHatF z s`. -/
noncomputable def dHatFLin (z s : Fin n ⊕ Fin m → ℝ) : IPMVec n m p q →L[ℝ] IPMVec n m p q :=
  (P.dHatF z s).toEuclideanLin.toContinuousLinearMap

theorem dHatFLin_apply (z s : Fin n ⊕ Fin m → ℝ) (h : IPMVec n m p q) :
    P.dHatFLin z s h = WithLp.toLp 2 (P.dHatF z s *ᵥ WithLp.ofLp h) := rfl

theorem dHatF_mulVec_elim (z s dz : Fin n ⊕ Fin m → ℝ) (dlam : Fin p ⊕ Fin q → ℝ)
    (ds : Fin n ⊕ Fin m → ℝ) :
    P.dHatF z s *ᵥ Sum.elim dz (Sum.elim dlam ds) =
      Sum.elim (P.hatQ *ᵥ dz + P.hatAT *ᵥ dlam - ds)
        (Sum.elim (P.jointA *ᵥ dz) (fun k ↦ s k * dz k + z k * ds k)) := by
  have hL : Sum.elim dz (Sum.elim dlam ds) ∘ Sum.inl = dz := by ext; rfl
  have hR : Sum.elim dz (Sum.elim dlam ds) ∘ Sum.inr = Sum.elim dlam ds := by ext; rfl
  rw [dHatF, Matrix.fromBlocks_mulVec, hL, hR, Matrix.fromCols_mulVec_sumElim,
    Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec]
  ext (k | j | k)
  · simp [Matrix.neg_mulVec, Matrix.one_mulVec]; ring
  · simp [Matrix.zero_mulVec]
  · simp [Matrix.zero_mulVec, Matrix.mulVec_diagonal]

@[simp] theorem ipmZ_dHatFLin (z s : Fin n ⊕ Fin m → ℝ) (h : IPMVec n m p q) :
    ipmZ (P.dHatFLin z s h) = P.hatQ *ᵥ ipmZ h + P.hatAT *ᵥ ipmLam h - ipmS h := by
  have hh : WithLp.ofLp h = Sum.elim (ipmZ h) (Sum.elim (ipmLam h) (ipmS h)) := by
    ext (k | j | k) <;> rfl
  change (P.dHatF z s *ᵥ WithLp.ofLp h) ∘ Sum.inl = _
  rw [hh, P.dHatF_mulVec_elim]; rfl

@[simp] theorem ipmLam_dHatFLin (z s : Fin n ⊕ Fin m → ℝ) (h : IPMVec n m p q) :
    ipmLam (P.dHatFLin z s h) = P.jointA *ᵥ ipmZ h := by
  have hh : WithLp.ofLp h = Sum.elim (ipmZ h) (Sum.elim (ipmLam h) (ipmS h)) := by
    ext (k | j | k) <;> rfl
  change (P.dHatF z s *ᵥ WithLp.ofLp h) ∘ Sum.inr ∘ Sum.inl = _
  rw [hh, P.dHatF_mulVec_elim]; rfl

@[simp] theorem ipmS_dHatFLin (z s : Fin n ⊕ Fin m → ℝ) (h : IPMVec n m p q) :
    ipmS (P.dHatFLin z s h) = fun k ↦ s k * ipmZ h k + z k * ipmS h k := by
  have hh : WithLp.ofLp h = Sum.elim (ipmZ h) (Sum.elim (ipmLam h) (ipmS h)) := by
    ext (k | j | k) <;> rfl
  change (P.dHatF z s *ᵥ WithLp.ofLp h) ∘ Sum.inr ∘ Sum.inr = _
  rw [hh, P.dHatF_mulVec_elim]; rfl

/-- Standing nonsingularity assumption (`hyp:non_singularity`): at `v* = (z*, λ*, s*)`,
`z*, s* ≥ 0`, `H(v*, 0) = 0`, and `D\hat{F}(v*)` is invertible. -/
def HasNonSingularityHyp (vStar : IPMVec n m p q) : Prop :=
  (∀ k, 0 ≤ ipmZ vStar k) ∧ (∀ k, 0 ≤ ipmS vStar k) ∧
    P.ipmH vStar 0 = 0 ∧ IsUnit (P.dHatF (ipmZ vStar) (ipmS vStar))

theorem hasNonSingularityHyp_iff {vStar : IPMVec n m p q} :
    P.HasNonSingularityHyp vStar ↔
      (∀ k, 0 ≤ ipmZ vStar k) ∧ (∀ k, 0 ≤ ipmS vStar k) ∧
        P.ipmH vStar 0 = 0 ∧ IsUnit (P.dHatF (ipmZ vStar) (ipmS vStar)) := Iff.rfl

private lemma isUnit_iff_forall_mulVec_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : IsUnit M ↔ ∀ v : ι → ℝ, M *ᵥ v = 0 → v = 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← Matrix.nullity_eq_zero_iff_det_ne_zero,
    ← show M.rank = Fintype.card ι ↔ M.nullity = 0 from by have h := M.rank_add_nullity; omega,
    Matrix.rank_eq_card_iff_mulVec_injective]
  exact ⟨fun hinj v hv ↦ hinj (hv.trans (Matrix.mulVec_zero M).symm),
    fun h v₁ v₂ hv ↦ sub_eq_zero.mp (h _ (by rw [Matrix.mulVec_sub, hv, sub_self]))⟩

private lemma dPhi_mulVec_elim (z s : Fin n ⊕ Fin m → ℝ) (dx dsO : Fin n → ℝ)
    (dlamO : Fin p → ℝ) (dy dsI : Fin m → ℝ) (dlamI : Fin q → ℝ) :
    P.dPhi (z ∘ Sum.inl) (s ∘ Sum.inl) (z ∘ Sum.inr) (s ∘ Sum.inr) *ᵥ
        Sum.elim (Sum.elim dx (Sum.elim dlamO dsO)) (Sum.elim dy (Sum.elim dlamI dsI)) =
      Sum.elim (Sum.elim (P.Q11 *ᵥ dx + P.Q12 *ᵥ dy + P.AOᵀ *ᵥ dlamO + P.AIᵀ *ᵥ dlamI - dsO)
        (Sum.elim (P.AO *ᵥ dx) (fun i ↦ s (Sum.inl i) * dx i + z (Sum.inl i) * dsO i)))
        (Sum.elim (P.Q12ᵀ *ᵥ dx - P.Q22 *ᵥ dy + P.BIᵀ *ᵥ dlamI + dsI)
          (Sum.elim (P.AI *ᵥ dx + P.BI *ᵥ dy)
            (fun j ↦ s (Sum.inr j) * dy j + z (Sum.inr j) * dsI j))) := by
  rw [dPhi_def, Matrix.fromBlocks_mulVec, dPhiO_def, dPhiCoupling_def, dPhiI_def]
  ext ((i | i | i) | (j | j | j)) <;>
    simp [Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec, Matrix.fromBlocks_transpose,
      Matrix.transpose_fromCols, Matrix.zero_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_diagonal, Sum.elim_comp_inl, Sum.elim_comp_inr] <;>
    ring

private lemma dHatF_mulVec_eq_zero_iff_dPhi (z s : Fin n ⊕ Fin m → ℝ) (dx dsO : Fin n → ℝ)
    (dlamO : Fin p → ℝ) (dy dsI : Fin m → ℝ) (dlamI : Fin q → ℝ) :
    P.dHatF z s *ᵥ Sum.elim (Sum.elim dx dy)
        (Sum.elim (Sum.elim dlamO dlamI) (Sum.elim dsO dsI)) = 0 ↔
      P.dPhi (z ∘ Sum.inl) (s ∘ Sum.inl) (z ∘ Sum.inr) (s ∘ Sum.inr) *ᵥ
        Sum.elim (Sum.elim dx (Sum.elim dlamO dsO))
          (Sum.elim dy (Sum.elim dlamI dsI)) = 0 := by
  rw [P.dHatF_mulVec_elim, P.dPhi_mulVec_elim]
  constructor
  · intro h; ext ((i | i | i) | (j | j | j))
    · have hi := congrFun h (Sum.inl (Sum.inl i))
      simp only [hatQ_def, hatAT_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Sum.elim_inl, Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi ⊢
      linarith
    · simpa [jointA_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec] using
        congrFun h (Sum.inr (Sum.inl (Sum.inl i)))
    · simpa using congrFun h (Sum.inr (Sum.inr (Sum.inl i)))
    · have hj := congrFun h (Sum.inl (Sum.inr j))
      simp only [hatQ_def, hatAT_def, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec,
        Matrix.zero_mulVec, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl,
        Sum.elim_inr, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hj ⊢
      linarith
    · simpa [jointA_def, Matrix.fromBlocks_mulVec] using
        congrFun h (Sum.inr (Sum.inl (Sum.inr j)))
    · simpa using congrFun h (Sum.inr (Sum.inr (Sum.inr j)))
  · intro h; ext ((i | j) | (i | j) | (i | j))
    · have hi := congrFun h (Sum.inl (Sum.inl i))
      simp only [hatQ_def, hatAT_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Sum.elim_inl, Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi ⊢
      linarith
    · have hj := congrFun h (Sum.inr (Sum.inl j))
      simp only [hatQ_def, hatAT_def, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec,
        Matrix.zero_mulVec, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl,
        Sum.elim_inr, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hj ⊢
      linarith
    · simpa [jointA_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec] using
        congrFun h (Sum.inl (Sum.inr (Sum.inl i)))
    · simpa [jointA_def, Matrix.fromBlocks_mulVec] using
        congrFun h (Sum.inr (Sum.inr (Sum.inl j)))
    · simpa using congrFun h (Sum.inl (Sum.inr (Sum.inr i)))
    · simpa using congrFun h (Sum.inr (Sum.inr (Sum.inr j)))

/-- Nonsingularity of `D\hat{F}(z, s)` is equivalent to nonsingularity of `DΦ(x, s_O, y, s_I)`. -/
theorem isUnit_dHatF_iff_isUnit_dPhi (z s : Fin n ⊕ Fin m → ℝ) :
    IsUnit (P.dHatF z s) ↔
      IsUnit (P.dPhi (z ∘ Sum.inl) (s ∘ Sum.inl) (z ∘ Sum.inr) (s ∘ Sum.inr)) := by
  rw [isUnit_iff_forall_mulVec_eq_zero, isUnit_iff_forall_mulVec_eq_zero]
  constructor
  · intro h v hv
    let dx := fun i ↦ v (Sum.inl (Sum.inl i))
    let dlamO := fun i ↦ v (Sum.inl (Sum.inr (Sum.inl i)))
    let dsO := fun i ↦ v (Sum.inl (Sum.inr (Sum.inr i)))
    let dy := fun j ↦ v (Sum.inr (Sum.inl j))
    let dlamI := fun j ↦ v (Sum.inr (Sum.inr (Sum.inl j)))
    let dsI := fun j ↦ v (Sum.inr (Sum.inr (Sum.inr j)))
    have hv_e : v = Sum.elim (Sum.elim dx (Sum.elim dlamO dsO))
        (Sum.elim dy (Sum.elim dlamI dsI)) := by ext ((i | i | i) | (j | j | j)) <;> rfl
    rw [hv_e, ← P.dHatF_mulVec_eq_zero_iff_dPhi] at hv
    have hz := h _ hv
    ext ((i | i | i) | (j | j | j)) <;>
      first
      | exact congrFun hz (Sum.inl (Sum.inl _)) | exact congrFun hz (Sum.inr (Sum.inl (Sum.inl _)))
      | exact congrFun hz (Sum.inr (Sum.inr (Sum.inl _))) | exact congrFun hz (Sum.inl (Sum.inr _))
      | exact congrFun hz (Sum.inr (Sum.inl (Sum.inr _)))
      | exact congrFun hz (Sum.inr (Sum.inr (Sum.inr _)))
  · intro h w hw
    let dx := fun i ↦ w (Sum.inl (Sum.inl i))
    let dy := fun j ↦ w (Sum.inl (Sum.inr j))
    let dlamO := fun i ↦ w (Sum.inr (Sum.inl (Sum.inl i)))
    let dlamI := fun j ↦ w (Sum.inr (Sum.inl (Sum.inr j)))
    let dsO := fun i ↦ w (Sum.inr (Sum.inr (Sum.inl i)))
    let dsI := fun j ↦ w (Sum.inr (Sum.inr (Sum.inr j)))
    have hw_e : w = Sum.elim (Sum.elim dx dy)
        (Sum.elim (Sum.elim dlamO dlamI) (Sum.elim dsO dsI)) := by
      ext ((i | j) | (i | j) | (i | j)) <;> rfl
    rw [hw_e, P.dHatF_mulVec_eq_zero_iff_dPhi] at hw
    have hz := h _ hw
    ext ((i | j) | (i | j) | (i | j)) <;>
      first
      | exact congrFun hz (Sum.inl (Sum.inl _)) | exact congrFun hz (Sum.inr (Sum.inl _))
      | exact congrFun hz (Sum.inl (Sum.inr (Sum.inl _)))
      | exact congrFun hz (Sum.inr (Sum.inr (Sum.inl _)))
      | exact congrFun hz (Sum.inl (Sum.inr (Sum.inr _)))
      | exact congrFun hz (Sum.inr (Sum.inr (Sum.inr _)))

/-- **Lemma 3.2**: `HasNonSingularityHyp` at `v*` is equivalent to `IsNonDegenerateStationaryTuple`
at the unpacked blocks `(x*, y*, λ_O*, λ_I*, s_O*, s_I*)`. -/
theorem hasNonSingularityHyp_iff_isNonDegenerateStationaryTuple (vStar : IPMVec n m p q) :
    P.HasNonSingularityHyp vStar ↔
      P.IsNonDegenerateStationaryTuple (ipmZ vStar ∘ Sum.inl) (ipmZ vStar ∘ Sum.inr)
        (ipmLam vStar ∘ Sum.inl) (ipmLam vStar ∘ Sum.inr)
        (ipmS vStar ∘ Sum.inl) (ipmS vStar ∘ Sum.inr) := by
  rw [hasNonSingularityHyp_iff, isNonDegenerateStationaryTuple_iff, P.ipmH_zero_right,
    P.isUnit_dHatF_iff_isUnit_dPhi]
  have hH0 : P.ipmHatFVec vStar = 0 ↔ P.ipmHatF (ipmZ vStar) (ipmLam vStar) (ipmS vStar) = 0 :=
    ⟨fun h ↦ funext fun k ↦ congrFun (congrArg WithLp.ofLp h) k, fun h ↦ WithLp.ofLp_injective 2 h⟩
  rw [hH0]
  constructor
  · rintro ⟨hz, hs, hF0, hU⟩
    have hJ := (P.ipmHatF_eq_zero_iff_jointKKT hz hs).mp hF0
    exact ⟨P.mem_innerOptSet_of_innerKKT hJ.2, hJ, hU⟩
  · rintro ⟨_, hJ, hU⟩
    have hz : ∀ k, 0 ≤ ipmZ vStar k := Sum.rec hJ.1.1.2 hJ.2.1.2
    have hs : ∀ k, 0 ≤ ipmS vStar k := Sum.rec hJ.1.2.1 hJ.2.2.1
    exact ⟨hz, hs, (P.ipmHatF_eq_zero_iff_jointKKT hz hs).mpr hJ, hU⟩

/-- Nonsingularity at `v*` implies `x*` with `y* ∈ S(x*)` is non-degenerate stationary. -/
theorem HasNonSingularityHyp.isNonDegenerateStationary {vStar : IPMVec n m p q}
    (h : P.HasNonSingularityHyp vStar) :
    P.IsNonDegenerateStationary (ipmZ vStar ∘ Sum.inl) (ipmZ vStar ∘ Sum.inr) := by
  have ht := (P.hasNonSingularityHyp_iff_isNonDegenerateStationaryTuple vStar).mp h
  exact ⟨⟨ht.1, _, _, _, _, ht.2.1⟩, _, _, _, _, ht⟩

private noncomputable def matrixToCLMEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ ≃ₐ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
  (Matrix.toLpLinAlgEquiv 2).trans (Module.End.toContinuousLinearMap _)

theorem isUnit_dHatFLin_iff_isUnit_dHatF (z s : Fin n ⊕ Fin m → ℝ) :
    IsUnit (P.dHatFLin z s) ↔ IsUnit (P.dHatF z s) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map (matrixToCLMEquiv (IPMIdx n m p q)).toMonoidHom⟩
  have h' := h.map (matrixToCLMEquiv (IPMIdx n m p q)).symm.toMonoidHom
  exact (AlgEquiv.symm_apply_apply (matrixToCLMEquiv (IPMIdx n m p q)) (P.dHatF z s)) ▸ h'

private lemma isInvertible_iff_isUnit_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) : T.IsInvertible ↔ IsUnit T := by
  refine ⟨fun hT ↦ ⟨⟨T, T.inverse, hT.self_comp_inverse, hT.inverse_comp_self⟩, rfl⟩, ?_⟩
  rintro ⟨U, rfl⟩
  exact ContinuousLinearMap.IsInvertible.of_inverse U.mul_inv U.inv_mul

theorem isInvertible_dHatFLin_iff_isUnit_dHatF (z s : Fin n ⊕ Fin m → ℝ) :
    (P.dHatFLin z s).IsInvertible ↔ IsUnit (P.dHatF z s) :=
  (isInvertible_iff_isUnit_clm (P.dHatFLin z s)).trans (P.isUnit_dHatFLin_iff_isUnit_dHatF z s)

theorem HasNonSingularityHyp.isInvertible_dHatFLin {vStar : IPMVec n m p q}
    (h : P.HasNonSingularityHyp vStar) : (P.dHatFLin (ipmZ vStar) (ipmS vStar)).IsInvertible :=
  (P.isInvertible_dHatFLin_iff_isUnit_dHatF (ipmZ vStar) (ipmS vStar)).mpr h.2.2.2

theorem dHatFLin_inverse_eq_of_isUnit {z s : Fin n ⊕ Fin m → ℝ} (h : IsUnit (P.dHatF z s)) :
    (P.dHatFLin z s).inverse = ((P.dHatF z s)⁻¹).toEuclideanLin.toContinuousLinearMap := by
  have hdet : IsUnit (P.dHatF z s).det := (Matrix.isUnit_iff_isUnit_det _).mp h
  refine ContinuousLinearMap.inverse_eq ?_ ?_ <;> ext v i
  · have hmul : P.dHatF z s * (P.dHatF z s)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
    simp [dHatFLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmul]
  · have hmul : (P.dHatF z s)⁻¹ * P.dHatF z s = 1 := Matrix.nonsing_inv_mul _ hdet
    simp [dHatFLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmul]

end NonSingularity

/-! ### 4. Differentiability, Global Lipschitz Bound, and Uniform Invertibility (Lemma 3.3) -/

section DerivativeAndUniformBounds

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

/-- Exact second-order Taylor remainder of `\hat{F}` at `v` in direction `w - v`. -/
theorem ipmHatFVec_sub_taylor_eq (v w : IPMVec n m p q) :
    P.ipmHatFVec w - P.ipmHatFVec v - P.dHatFLin (ipmZ v) (ipmS v) (w - v) =
      packIPM 0 0 (ipmZ (w - v) * ipmS (w - v)) := by
  have hwv : WithLp.ofLp (w - v) =
      Sum.elim (ipmZ (w - v)) (Sum.elim (ipmLam (w - v)) (ipmS (w - v))) := by
    ext (i | j | i) <;> rfl
  rw [dHatFLin_apply, hwv, P.dHatF_mulVec_elim]
  ext (k | j | k)
  · simp only [PiLp.sub_apply, ipmHatFVec, PiLp.toLp_apply, ipmHatF_def, packIPM,
      Sum.elim_inl, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, ipmZ_sub, ipmLam_sub, ipmS_sub,
      Matrix.mulVec_sub]
    ring
  · simp only [PiLp.sub_apply, ipmHatFVec, PiLp.toLp_apply, ipmHatF_def, packIPM,
      Sum.elim_inr, Sum.elim_inl, Pi.sub_apply, Pi.zero_apply, ipmZ_sub, Matrix.mulVec_sub]
    ring
  · simp only [PiLp.sub_apply, ipmHatFVec, PiLp.toLp_apply, ipmHatF_def, packIPM,
      Sum.elim_inr, Pi.mul_apply, ipmZ_sub, ipmS_sub, Pi.sub_apply]
    ring

private lemma sum_sq_mul_le_sum_sq_mul_sum_sq {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ∑ k, (a k * b k) ^ 2 ≤ (∑ k, (a k) ^ 2) * (∑ k, (b k) ^ 2) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Finset.mul_sum, mul_pow]
  exact Finset.single_le_sum (f := fun j ↦ a k ^ 2 * b j ^ 2)
    (fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ k)

private lemma norm_packIPM_zero_zero_prod_le {a b : Fin n ⊕ Fin m → ℝ} :
    ‖(packIPM 0 0 (a * b) : IPMVec n m p q)‖ ^ 2 ≤ (∑ k, (a k) ^ 2) * (∑ k, (b k) ^ 2) := by
  rw [norm_sq_ipmVec]
  simp only [ipmZ_packIPM, ipmLam_packIPM, ipmS_packIPM, Pi.zero_apply, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero, zero_add,
    Pi.mul_apply]
  exact sum_sq_mul_le_sum_sq_mul_sum_sq a b

private lemma norm_packIPM_zero_zero_mul_le (a b : Fin n ⊕ Fin m → ℝ) :
    ‖(packIPM 0 0 (fun k ↦ a k * b k) : IPMVec n m p q)‖ ≤
      Real.sqrt (∑ k, (a k) ^ 2) * Real.sqrt (∑ k, (b k) ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le
    (norm_packIPM_zero_zero_prod_le (n := n) (m := m) (p := p) (q := q))

/-- Remainder bound `‖\hat{F}(w) - \hat{F}(v) - D\hat{F}(v)(w - v)‖ ≤ (1 / 2) ‖w - v‖²`. -/
theorem norm_ipmHatFVec_sub_taylor_le (v w : IPMVec n m p q) :
    ‖P.ipmHatFVec w - P.ipmHatFVec v - P.dHatFLin (ipmZ v) (ipmS v) (w - v)‖ ≤
      (1 / 2 : ℝ) * ‖w - v‖ ^ 2 := by
  rw [P.ipmHatFVec_sub_taylor_eq]
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 := norm_packIPM_zero_zero_prod_le (n := n) (m := m) (p := p) (q := q)
    (a := ipmZ (w - v)) (b := ipmS (w - v))
  have hsum := sum_sq_ipmZ_add_ipmS_le (w - v)
  have h4 : 4 * ((∑ k, (ipmZ (w - v) k) ^ 2) * (∑ k, (ipmS (w - v) k) ^ 2)) ≤
      (∑ k, (ipmZ (w - v) k) ^ 2 + ∑ k, (ipmS (w - v) k) ^ 2) ^ 2 := by
    nlinarith [sq_nonneg ((∑ k, (ipmZ (w - v) k) ^ 2) - (∑ k, (ipmS (w - v) k) ^ 2))]
  have hsq : (∑ k, (ipmZ (w - v) k) ^ 2 + ∑ k, (ipmS (w - v) k) ^ 2) ^ 2 ≤ (‖w - v‖ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum 2
  nlinarith

/-- Explicit Fréchet derivative of `\hat{F}` at `v`: `HasFDerivAt \hat{F} (D\hat{F}(v)) v`. -/
theorem hasFDerivAt_ipmHatFVec (v : IPMVec n m p q) :
    HasFDerivAt P.ipmHatFVec (P.dHatFLin (ipmZ v) (ipmS v)) v := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun h ↦ P.ipmHatFVec (v + h) - P.ipmHatFVec v - P.dHatFLin (ipmZ v) (ipmS v) h)
      =O[𝓝 0] (fun h : IPMVec n m p q ↦ ‖h‖ ^ 2) :=
    Asymptotics.IsBigO.of_bound (1 / 2 : ℝ) (Filter.Eventually.of_forall fun h ↦ by
      simpa [add_sub_cancel_left, Real.norm_of_nonneg (sq_nonneg ‖h‖)] using
        P.norm_ipmHatFVec_sub_taylor_le v (v + h))
  exact hO.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)

/-- Explicit partial Fréchet derivative `∂_v H(v, μ) = D\hat{F}(v)` for fixed `μ`. -/
theorem hasFDerivAt_ipmH (v : IPMVec n m p q) (μ : ℝ) :
    HasFDerivAt (fun w ↦ P.ipmH w μ) (P.dHatFLin (ipmZ v) (ipmS v)) v := by
  simpa only [ipmH] using (P.hasFDerivAt_ipmHatFVec v).sub_const (μ • eHatVec n m p q)

/-- Explicit partial derivative `∂_μ H(v, μ) = -eHatVec`. -/
theorem hasDerivAt_ipmH_mu (v : IPMVec n m p q) (μ : ℝ) :
    HasDerivAt (fun t ↦ P.ipmH v t) (-eHatVec n m p q) μ := by
  simpa [ipmH] using ((hasDerivAt_id μ).smul_const (eHatVec n m p q)).const_sub (P.ipmHatFVec v)

/-- Global operator-norm Lipschitz bound `‖D\hat{F}(v) - D\hat{F}(v')‖ ≤ ‖v - v'‖`. -/
theorem norm_dHatFLin_sub_le (v v' : IPMVec n m p q) :
    ‖P.dHatFLin (ipmZ v) (ipmS v) - P.dHatFLin (ipmZ v') (ipmS v')‖ ≤ ‖v - v'‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (v - v')) fun h ↦ ?_
  let u₁ : Fin n ⊕ Fin m → ℝ := fun k ↦ ipmS (v - v') k * ipmZ h k
  let u₂ : Fin n ⊕ Fin m → ℝ := fun k ↦ ipmZ (v - v') k * ipmS h k
  have hdiff : (P.dHatFLin (ipmZ v) (ipmS v) - P.dHatFLin (ipmZ v') (ipmS v')) h =
      (packIPM 0 0 u₁ : IPMVec n m p q) + packIPM 0 0 u₂ := by
    ext (k | j | k)
    · simp only [sub_apply, PiLp.sub_apply, PiLp.add_apply, packIPM, Sum.elim_inl,
        Pi.zero_apply, add_zero]
      change ipmZ (P.dHatFLin (ipmZ v) (ipmS v) h) k -
        ipmZ (P.dHatFLin (ipmZ v') (ipmS v') h) k = 0
      rw [ipmZ_dHatFLin, ipmZ_dHatFLin]; ring
    · simp only [sub_apply, PiLp.sub_apply, PiLp.add_apply, packIPM, Sum.elim_inr,
        Sum.elim_inl, Pi.zero_apply, add_zero]
      change ipmLam (P.dHatFLin (ipmZ v) (ipmS v) h) j -
        ipmLam (P.dHatFLin (ipmZ v') (ipmS v') h) j = 0
      rw [ipmLam_dHatFLin, ipmLam_dHatFLin]; ring
    · simp only [sub_apply, PiLp.sub_apply, PiLp.add_apply, packIPM, Sum.elim_inr]
      change ipmS (P.dHatFLin (ipmZ v) (ipmS v) h) k -
        ipmS (P.dHatFLin (ipmZ v') (ipmS v') h) k = u₁ k + u₂ k
      rw [ipmS_dHatFLin, ipmS_dHatFLin]
      simp only [u₁, u₂, ipmZ_sub, ipmS_sub, Pi.sub_apply]; ring
  have h1 := norm_packIPM_zero_zero_mul_le (n := n) (m := m) (p := p) (q := q)
    (ipmS (v - v')) (ipmZ h)
  have h2 := norm_packIPM_zero_zero_mul_le (n := n) (m := m) (p := p) (q := q)
    (ipmZ (v - v')) (ipmS h)
  let A := Real.sqrt (∑ k, (ipmS (v - v') k) ^ 2)
  let B := Real.sqrt (∑ k, (ipmZ (v - v') k) ^ 2)
  let C := Real.sqrt (∑ k, (ipmZ h k) ^ 2)
  let D := Real.sqrt (∑ k, (ipmS h k) ^ 2)
  have hCS : A * C + B * D ≤ ‖v - v'‖ * ‖h‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hle : (A * C + B * D) ^ 2 ≤ (A ^ 2 + B ^ 2) * (C ^ 2 + D ^ 2) := by
      nlinarith [sq_nonneg (A * D - B * C)]
    have hv : A ^ 2 + B ^ 2 ≤ ‖v - v'‖ ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), add_comm]
      exact sum_sq_ipmZ_add_ipmS_le (v - v')
    have hh : C ^ 2 + D ^ 2 ≤ ‖h‖ ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact sum_sq_ipmZ_add_ipmS_le h
    calc
      (A * C + B * D) ^ 2 ≤ (A ^ 2 + B ^ 2) * (C ^ 2 + D ^ 2) := hle
      _ ≤ ‖v - v'‖ ^ 2 * ‖h‖ ^ 2 := mul_le_mul hv hh (by positivity) (by positivity)
      _ = (‖v - v'‖ * ‖h‖) ^ 2 := by ring
  calc
    ‖(P.dHatFLin (ipmZ v) (ipmS v) - P.dHatFLin (ipmZ v') (ipmS v')) h‖
        = ‖(packIPM 0 0 u₁ : IPMVec n m p q) + packIPM 0 0 u₂‖ := by rw [hdiff]
    _ ≤ ‖(packIPM 0 0 u₁ : IPMVec n m p q)‖ + ‖(packIPM 0 0 u₂ : IPMVec n m p q)‖ :=
        norm_add_le _ _
    _ ≤ A * C + B * D := add_le_add h1 h2
    _ ≤ ‖v - v'‖ * ‖h‖ := hCS

/-- Continuous linear map `D\hat{F}(v)` is continuous in `v`. -/
theorem continuous_dHatFLin :
    Continuous fun v : IPMVec n m p q ↦ P.dHatFLin (ipmZ v) (ipmS v) :=
  LipschitzWith.continuous (LipschitzWith.of_dist_le_mul (K := 1) fun v v' ↦ by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using P.norm_dHatFLin_sub_le v v')

/-- Neumann perturbation criterion: if `D\hat{F}(v*)` is invertible and
`‖I - D\hat{F}(v*)⁻¹ D\hat{F}(v)‖ < 1`, then `D\hat{F}(v)` is invertible with inverse norm bounded
by `(1 - ‖I - D\hat{F}(v*)⁻¹ D\hat{F}(v)‖)⁻¹ * ‖D\hat{F}(v*)⁻¹‖`. -/
theorem isUnit_dHatF_of_norm_id_sub_lt_one {vStar v : IPMVec n m p q}
    (hStar : IsUnit (P.dHatF (ipmZ vStar) (ipmS vStar)))
    (hR : ‖ContinuousLinearMap.id ℝ (IPMVec n m p q) -
      (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse.comp (P.dHatFLin (ipmZ v) (ipmS v))‖ < 1) :
    IsUnit (P.dHatF (ipmZ v) (ipmS v)) ∧
      ‖(P.dHatFLin (ipmZ v) (ipmS v)).inverse‖ ≤
        (1 - ‖ContinuousLinearMap.id ℝ (IPMVec n m p q) -
          (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse.comp
            (P.dHatFLin (ipmZ v) (ipmS v))‖)⁻¹ *
          ‖(P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse‖ := by
  let T₀ := P.dHatFLin (ipmZ vStar) (ipmS vStar)
  let T := P.dHatFLin (ipmZ v) (ipmS v)
  let R := ContinuousLinearMap.id ℝ (IPMVec n m p q) - T₀.inverse.comp T
  have hT₀_inv := (P.isInvertible_dHatFLin_iff_isUnit_dHatF (ipmZ vStar) (ipmS vStar)).mpr hStar
  have hsub : (1 : IPMVec n m p q →L[ℝ] IPMVec n m p q) - R = T₀.inverse.comp T := by
    change ContinuousLinearMap.id ℝ (IPMVec n m p q) -
      (ContinuousLinearMap.id ℝ (IPMVec n m p q) - T₀.inverse.comp T) = T₀.inverse.comp T; abel
  have hQ_inv : (T₀.inverse.comp T).IsInvertible :=
    (isInvertible_iff_isUnit_clm _).mpr (by rw [← hsub]; exact isUnit_one_sub_of_norm_lt_one hR)
  have hT_eq : T = T₀.comp (T₀.inverse.comp T) := by
    rw [← ContinuousLinearMap.comp_assoc, hT₀_inv.self_comp_inverse, ContinuousLinearMap.id_comp]
  have hT_inv : T.IsInvertible := by rw [hT_eq]; exact hT₀_inv.comp hQ_inv
  refine ⟨(P.isInvertible_dHatFLin_iff_isUnit_dHatF (ipmZ v) (ipmS v)).mp hT_inv, ?_⟩
  have hT_inv_eq : T.inverse = (T₀.inverse.comp T).inverse.comp T₀.inverse := by
    conv_lhs => rw [hT_eq]
    exact hT₀_inv.inverse_comp_of_left
  have hQ_inv_eq : (T₀.inverse.comp T).inverse = ∑' k : ℕ, R ^ k := by
    rw [← congrFun ContinuousLinearMap.ringInverse_eq_inverse _, ← hsub]
    exact (geom_series_eq_inverse R hR).symm
  have hQ_norm : ‖(T₀.inverse.comp T).inverse‖ ≤ (1 - ‖R‖)⁻¹ := by
    rw [hQ_inv_eq]
    have hle := tsum_geometric_le_of_norm_lt_one R hR
    have h1 : ‖(1 : IPMVec n m p q →L[ℝ] IPMVec n m p q)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith
  calc
    ‖T.inverse‖ = ‖(T₀.inverse.comp T).inverse.comp T₀.inverse‖ := by rw [hT_inv_eq]
    _ ≤ ‖(T₀.inverse.comp T).inverse‖ * ‖T₀.inverse‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 - ‖R‖)⁻¹ * ‖T₀.inverse‖ := mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg _)

/-- **Lemma 3.3 (`lem:uniform_boundedness`)**: under nonsingularity at `v*`, there exist
explicit `δ₁, L, K > 0` such that on `Metric.closedBall vStar δ₁`, `D\hat{F}` is `L`-Lipschitz,
invertible, satisfies the `1/2`-contraction condition, and has inverse norm bounded by `K`. -/
theorem uniformBoundedness_dHatF {vStar : IPMVec n m p q}
    (hStar : IsUnit (P.dHatF (ipmZ vStar) (ipmS vStar))) :
    ∃ δ₁ > 0, ∃ L > 0, ∃ K > 0,
      (∀ v ∈ Metric.closedBall vStar δ₁,
        ‖ContinuousLinearMap.id ℝ (IPMVec n m p q) -
          (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse.comp
            (P.dHatFLin (ipmZ v) (ipmS v))‖ ≤ 1 / 2) ∧
      (∀ v ∈ Metric.closedBall vStar δ₁,
        IsUnit (P.dHatF (ipmZ v) (ipmS v)) ∧ ‖(P.dHatFLin (ipmZ v) (ipmS v)).inverse‖ ≤ K) ∧
      (∀ v ∈ Metric.closedBall vStar δ₁, ∀ v' ∈ Metric.closedBall vStar δ₁,
        ‖P.dHatFLin (ipmZ v) (ipmS v) - P.dHatFLin (ipmZ v') (ipmS v')‖ ≤ L * ‖v - v'‖) := by
  let T₀ := P.dHatFLin (ipmZ vStar) (ipmS vStar)
  let M₀ : ℝ := max 1 ‖T₀.inverse‖
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hT₀_le : ‖T₀.inverse‖ ≤ M₀ := le_max_right 1 _
  have hT₀_inv := (P.isInvertible_dHatFLin_iff_isUnit_dHatF (ipmZ vStar) (ipmS vStar)).mpr hStar
  have hContr : ∀ v ∈ Metric.closedBall vStar (1 / (2 * M₀)),
      ‖ContinuousLinearMap.id ℝ (IPMVec n m p q) -
        T₀.inverse.comp (P.dHatFLin (ipmZ v) (ipmS v))‖ ≤ 1 / 2 := by
    intro v hv
    rw [Metric.mem_closedBall, dist_eq_norm] at hv
    rw [show ContinuousLinearMap.id ℝ (IPMVec n m p q) -
        T₀.inverse.comp (P.dHatFLin (ipmZ v) (ipmS v)) =
        T₀.inverse.comp (T₀ - P.dHatFLin (ipmZ v) (ipmS v)) by
      rw [ContinuousLinearMap.comp_sub, hT₀_inv.inverse_comp_self]]
    calc
      ‖T₀.inverse.comp (T₀ - P.dHatFLin (ipmZ v) (ipmS v))‖
          ≤ ‖T₀.inverse‖ * ‖T₀ - P.dHatFLin (ipmZ v) (ipmS v)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M₀ * ‖vStar - v‖ :=
          mul_le_mul hT₀_le (P.norm_dHatFLin_sub_le vStar v) (norm_nonneg _) hM₀_pos.le
      _ ≤ M₀ * (1 / (2 * M₀)) := by
          rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left hv hM₀_pos.le
      _ = 1 / 2 := by field_simp
  refine ⟨1 / (2 * M₀), by positivity, 1, zero_lt_one, 2 * M₀, by positivity, hContr, ?_, ?_⟩
  · intro v hv
    obtain ⟨hU, hnorm⟩ := P.isUnit_dHatF_of_norm_id_sub_lt_one hStar
      (lt_of_le_of_lt (hContr v hv) (by norm_num))
    refine ⟨hU, le_trans hnorm (mul_le_mul ?_ hT₀_le (norm_nonneg _) (by norm_num))⟩
    rw [inv_le_comm₀ (by linarith [hContr v hv]) (by norm_num)]; linarith [hContr v hv]
  · intro v _ v' _; simpa only [one_mul] using P.norm_dHatFLin_sub_le v v'

end DerivativeAndUniformBounds

/-! ### 5. Local Central Path via Contraction Mapping (Theorem 3.4 & Appendix B) -/

section ImplicitFunctionTheorem

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

/-- Constant `B_δ = max 1 ‖eHatVec‖` bounding `‖∂_μ H(v, μ)‖`. -/
noncomputable def iftRadiusB (n m p q : ℕ) : ℝ := max 1 ‖eHatVec n m p q‖
theorem one_le_iftRadiusB (n m p q : ℕ) : 1 ≤ iftRadiusB n m p q := le_max_left 1 _
theorem iftRadiusB_pos (n m p q : ℕ) : 0 < iftRadiusB n m p q :=
  lt_of_lt_of_le zero_lt_one (one_le_iftRadiusB n m p q)
theorem norm_eHatVec_le_iftRadiusB (n m p q : ℕ) : ‖eHatVec n m p q‖ ≤ iftRadiusB n m p q :=
  le_max_right 1 _

/-- Constant `M = max 1 ‖(D\hat{F}(v*))⁻¹‖`. -/
noncomputable def iftBoundM (vStar : IPMVec n m p q) : ℝ :=
  max 1 ‖(P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse‖
theorem one_le_iftBoundM (vStar : IPMVec n m p q) : 1 ≤ P.iftBoundM vStar := le_max_left 1 _
theorem iftBoundM_pos (vStar : IPMVec n m p q) : 0 < P.iftBoundM vStar :=
  lt_of_lt_of_le zero_lt_one (P.one_le_iftBoundM vStar)
theorem norm_inverse_le_iftBoundM (vStar : IPMVec n m p q) :
    ‖(P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse‖ ≤ P.iftBoundM vStar := le_max_right 1 _

/-- Parameter threshold `\bar{μ} = (2 M B_δ)⁻¹ δ` in the local implicit function theorem. -/
noncomputable def iftMuBar (vStar : IPMVec n m p q) (δ : ℝ) : ℝ :=
  δ / (2 * P.iftBoundM vStar * iftRadiusB n m p q)
theorem iftMuBar_pos {vStar : IPMVec n m p q} {δ : ℝ} (hδ : 0 < δ) : 0 < P.iftMuBar vStar δ := by
  have hM := P.iftBoundM_pos vStar; have hB := iftRadiusB_pos n m p q
  exact div_pos hδ (by positivity)

/-- Newton-chord map `Θ_μ(v) = v - D\hat{F}(v*)⁻¹ H(v, μ)`. -/
noncomputable def thetaMap (vStar : IPMVec n m p q) (μ : ℝ) (v : IPMVec n m p q) :
    IPMVec n m p q :=
  v - (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse (P.ipmH v μ)

theorem thetaMap_fixedPt_iff {vStar : IPMVec n m p q}
    (hNS : P.HasNonSingularityHyp vStar) (μ : ℝ) (v : IPMVec n m p q) :
    P.thetaMap vStar μ v = v ↔ P.ipmH v μ = 0 := by
  have hInv := hNS.isInvertible_dHatFLin
  rw [thetaMap, sub_eq_self]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  calc
    P.ipmH v μ = (P.dHatFLin (ipmZ vStar) (ipmS vStar))
        ((P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse (P.ipmH v μ)) :=
      (hInv.self_apply_inverse _).symm
    _ = 0 := by rw [h, map_zero]

private lemma hasFDerivAt_thetaMap (vStar v : IPMVec n m p q) (r : ℝ) :
    HasFDerivAt (P.thetaMap vStar r)
      (ContinuousLinearMap.id ℝ (IPMVec n m p q) -
        (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse.comp (P.dHatFLin (ipmZ v) (ipmS v))) v :=
  (hasFDerivAt_id v).sub
    ((P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse.hasFDerivAt.comp v (P.hasFDerivAt_ipmH v r))

private lemma thetaMap_lipschitz_on_closedBall {vStar : IPMVec n m p q} {δ : ℝ}
    (hContr : ∀ v ∈ Metric.closedBall vStar δ,
      ‖ContinuousLinearMap.id ℝ (IPMVec n m p q) -
        (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse.comp (P.dHatFLin (ipmZ v) (ipmS v))‖ ≤
        1 / 2)
    (μ : ℝ) {v₁ v₂ : IPMVec n m p q}
    (hv₁ : v₁ ∈ Metric.closedBall vStar δ) (hv₂ : v₂ ∈ Metric.closedBall vStar δ) :
    ‖P.thetaMap vStar μ v₁ - P.thetaMap vStar μ v₂‖ ≤ (1 / 2 : ℝ) * ‖v₁ - v₂‖ :=
  (convex_closedBall vStar δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun v _ ↦ (P.hasFDerivAt_thetaMap vStar v μ).hasFDerivWithinAt) hContr hv₂ hv₁

private lemma norm_thetaMap_vStar_sub_vStar {vStar : IPMVec n m p q}
    (hNS : P.HasNonSingularityHyp vStar) (μ : ℝ) :
    ‖P.thetaMap vStar μ vStar - vStar‖ ≤ P.iftBoundM vStar * iftRadiusB n m p q * |μ| := by
  have hH0 : P.ipmH vStar μ = -(μ • eHatVec n m p q) := by
    rw [ipmH_def, show P.ipmHatFVec vStar = 0 from by simpa using hNS.2.2.1, zero_sub]
  rw [thetaMap, sub_sub_cancel_left, norm_neg, hH0, map_neg, map_smul, norm_neg, norm_smul,
    Real.norm_eq_abs]
  have h1 : ‖(P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse (eHatVec n m p q)‖ ≤
      P.iftBoundM vStar * iftRadiusB n m p q :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (P.norm_inverse_le_iftBoundM vStar) (norm_eHatVec_le_iftRadiusB n m p q)
        (norm_nonneg _) (P.iftBoundM_pos vStar).le)
  calc
    |μ| * ‖(P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse (eHatVec n m p q)‖
        ≤ |μ| * (P.iftBoundM vStar * iftRadiusB n m p q) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg μ)
    _ = P.iftBoundM vStar * iftRadiusB n m p q * |μ| := by ring

theorem thetaMap_mapsTo_closedBall {vStar : IPMVec n m p q}
    (hNS : P.HasNonSingularityHyp vStar) {δ : ℝ} (hδ : 0 < δ)
    (hContr : ∀ v ∈ Metric.closedBall vStar δ,
      ‖ContinuousLinearMap.id ℝ (IPMVec n m p q) -
        (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse.comp (P.dHatFLin (ipmZ v) (ipmS v))‖ ≤
        1 / 2)
    {μ : ℝ} (hμ : |μ| ≤ P.iftMuBar vStar δ) {v : IPMVec n m p q}
    (hv : v ∈ Metric.closedBall vStar δ) : P.thetaMap vStar μ v ∈ Metric.closedBall vStar δ := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hv ⊢
  have h1 := P.thetaMap_lipschitz_on_closedBall hContr μ hv (Metric.mem_closedBall_self hδ.le)
  have h2 := P.norm_thetaMap_vStar_sub_vStar hNS μ
  have hM := P.iftBoundM_pos vStar
  have hB := iftRadiusB_pos n m p q
  have hμ_le : P.iftBoundM vStar * iftRadiusB n m p q * |μ| ≤ δ / 2 := calc
    P.iftBoundM vStar * iftRadiusB n m p q * |μ|
        ≤ P.iftBoundM vStar * iftRadiusB n m p q * P.iftMuBar vStar δ :=
        mul_le_mul_of_nonneg_left hμ (by positivity)
    _ = δ / 2 := by rw [iftMuBar]; field_simp
  calc
    ‖P.thetaMap vStar μ v - vStar‖
        = ‖(P.thetaMap vStar μ v - P.thetaMap vStar μ vStar) +
            (P.thetaMap vStar μ vStar - vStar)‖ := by abel_nf
    _ ≤ ‖P.thetaMap vStar μ v - P.thetaMap vStar μ vStar‖ +
          ‖P.thetaMap vStar μ vStar - vStar‖ := norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) * δ + δ / 2 := add_le_add (by linarith) (h2.trans hμ_le)
    _ = δ := by ring

/-- Restriction of `Θ_μ` to the closed ball `Metric.closedBall vStar δ`. -/
noncomputable def thetaBallMap {vStar : IPMVec n m p q}
    (hNS : P.HasNonSingularityHyp vStar) {δ : ℝ} (hδ : 0 < δ)
    (hContr : ∀ v ∈ Metric.closedBall vStar δ,
      ‖ContinuousLinearMap.id ℝ (IPMVec n m p q) -
        (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse.comp (P.dHatFLin (ipmZ v) (ipmS v))‖ ≤
        1 / 2)
    (μ : ℝ) (hμ : |μ| ≤ P.iftMuBar vStar δ) :
    Metric.closedBall vStar δ → Metric.closedBall vStar δ :=
  fun v ↦ ⟨P.thetaMap vStar μ v.1, P.thetaMap_mapsTo_closedBall hNS hδ hContr hμ v.2⟩

theorem contractingWith_thetaBallMap {vStar : IPMVec n m p q}
    (hNS : P.HasNonSingularityHyp vStar) {δ : ℝ} (hδ : 0 < δ)
    (hContr : ∀ v ∈ Metric.closedBall vStar δ,
      ‖ContinuousLinearMap.id ℝ (IPMVec n m p q) -
        (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse.comp (P.dHatFLin (ipmZ v) (ipmS v))‖ ≤
        1 / 2)
    (μ : ℝ) (hμ : |μ| ≤ P.iftMuBar vStar δ) :
    ContractingWith (1 / 2 : ℝ≥0) (P.thetaBallMap hNS hδ hContr μ hμ) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change dist (P.thetaMap vStar μ x.1) (P.thetaMap vStar μ y.1) ≤
    ((1 / 2 : ℝ≥0) : ℝ) * dist x.1 y.1
  rw [dist_eq_norm, dist_eq_norm]
  exact P.thetaMap_lipschitz_on_closedBall hContr μ x.2 y.2

/-- Local central path solution curve `g(μ)` obtained as the unique fixed point of `Θ_μ`
on `Metric.closedBall vStar δ` for `|μ| < \bar{μ}` (and defaulting to `vStar` outside). -/
noncomputable def centralPathSol {vStar : IPMVec n m p q}
    (hNS : P.HasNonSingularityHyp vStar) {δ : ℝ} (hδ : 0 < δ)
    (hContr : ∀ v ∈ Metric.closedBall vStar δ,
      ‖ContinuousLinearMap.id ℝ (IPMVec n m p q) -
        (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse.comp (P.dHatFLin (ipmZ v) (ipmS v))‖ ≤
        1 / 2)
    (μ : ℝ) : IPMVec n m p q :=
  if hμ : |μ| < P.iftMuBar vStar δ then
    have : Nonempty (Metric.closedBall vStar δ) := ⟨⟨vStar, Metric.mem_closedBall_self hδ.le⟩⟩
    have : CompleteSpace (Metric.closedBall vStar δ) := Metric.isClosed_closedBall.completeSpace_coe
    ((P.contractingWith_thetaBallMap hNS hδ hContr μ hμ.le).fixedPoint _ : IPMVec n m p q)
  else vStar

theorem centralPathSol_mem_closedBall {vStar : IPMVec n m p q}
    (hNS : P.HasNonSingularityHyp vStar) {δ : ℝ} (hδ : 0 < δ)
    (hContr : ∀ v ∈ Metric.closedBall vStar δ,
      ‖ContinuousLinearMap.id ℝ (IPMVec n m p q) -
        (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse.comp (P.dHatFLin (ipmZ v) (ipmS v))‖ ≤
        1 / 2)
    {μ : ℝ} (hμ : μ ∈ Metric.ball 0 (P.iftMuBar vStar δ)) :
    P.centralPathSol hNS hδ hContr μ ∈ Metric.closedBall vStar δ := by
  have hμ' : |μ| < P.iftMuBar vStar δ := by simpa [Metric.mem_ball, dist_eq_norm] using hμ
  simp only [centralPathSol, hμ', ↓reduceDIte]; exact Subtype.coe_prop _

theorem ipmH_centralPathSol {vStar : IPMVec n m p q}
    (hNS : P.HasNonSingularityHyp vStar) {δ : ℝ} (hδ : 0 < δ)
    (hContr : ∀ v ∈ Metric.closedBall vStar δ,
      ‖ContinuousLinearMap.id ℝ (IPMVec n m p q) -
        (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse.comp (P.dHatFLin (ipmZ v) (ipmS v))‖ ≤
        1 / 2)
    {μ : ℝ} (hμ : μ ∈ Metric.ball 0 (P.iftMuBar vStar δ)) :
    P.ipmH (P.centralPathSol hNS hδ hContr μ) μ = 0 := by
  have hμ' : |μ| < P.iftMuBar vStar δ := by simpa [Metric.mem_ball, dist_eq_norm] using hμ
  have : Nonempty (Metric.closedBall vStar δ) := ⟨⟨vStar, Metric.mem_closedBall_self hδ.le⟩⟩
  have : CompleteSpace (Metric.closedBall vStar δ) := Metric.isClosed_closedBall.completeSpace_coe
  simp only [centralPathSol, hμ', ↓reduceDIte, ← P.thetaMap_fixedPt_iff hNS]
  exact congrArg Subtype.val
    (P.contractingWith_thetaBallMap hNS hδ hContr μ hμ'.le).fixedPoint_isFixedPt

theorem centralPathSol_unique {vStar : IPMVec n m p q}
    (hNS : P.HasNonSingularityHyp vStar) {δ : ℝ} (hδ : 0 < δ)
    (hContr : ∀ v ∈ Metric.closedBall vStar δ,
      ‖ContinuousLinearMap.id ℝ (IPMVec n m p q) -
        (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse.comp (P.dHatFLin (ipmZ v) (ipmS v))‖ ≤
        1 / 2)
    {μ : ℝ} (hμ : μ ∈ Metric.ball 0 (P.iftMuBar vStar δ))
    {v : IPMVec n m p q} (hv : v ∈ Metric.closedBall vStar δ) (hH : P.ipmH v μ = 0) :
    v = P.centralPathSol hNS hδ hContr μ := by
  have hμ' : |μ| < P.iftMuBar vStar δ := by simpa [Metric.mem_ball, dist_eq_norm] using hμ
  have : Nonempty (Metric.closedBall vStar δ) := ⟨⟨vStar, Metric.mem_closedBall_self hδ.le⟩⟩
  have : CompleteSpace (Metric.closedBall vStar δ) := Metric.isClosed_closedBall.completeSpace_coe
  simp only [centralPathSol, hμ', ↓reduceDIte]
  exact congrArg Subtype.val
    ((P.contractingWith_thetaBallMap hNS hδ hContr μ hμ'.le).fixedPoint_unique
      (x := ⟨v, hv⟩)
      (Subtype.ext (by simpa [thetaBallMap] using (P.thetaMap_fixedPt_iff hNS μ v).mpr hH)))

theorem centralPathSol_zero {vStar : IPMVec n m p q}
    (hNS : P.HasNonSingularityHyp vStar) {δ : ℝ} (hδ : 0 < δ)
    (hContr : ∀ v ∈ Metric.closedBall vStar δ,
      ‖ContinuousLinearMap.id ℝ (IPMVec n m p q) -
        (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse.comp (P.dHatFLin (ipmZ v) (ipmS v))‖ ≤
        1 / 2) : P.centralPathSol hNS hδ hContr 0 = vStar :=
  (P.centralPathSol_unique hNS hδ hContr
    (by simpa [Metric.mem_ball, dist_self] using P.iftMuBar_pos (vStar := vStar) hδ)
    (Metric.mem_closedBall_self hδ.le) hNS.2.2.1).symm

theorem norm_centralPathSol_sub_le {vStar : IPMVec n m p q}
    (hNS : P.HasNonSingularityHyp vStar) {δ : ℝ} (hδ : 0 < δ)
    (hContr : ∀ v ∈ Metric.closedBall vStar δ,
      ‖ContinuousLinearMap.id ℝ (IPMVec n m p q) -
        (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse.comp (P.dHatFLin (ipmZ v) (ipmS v))‖ ≤
        1 / 2)
    {μ₁ μ₂ : ℝ} (hμ₁ : μ₁ ∈ Metric.ball 0 (P.iftMuBar vStar δ))
    (hμ₂ : μ₂ ∈ Metric.ball 0 (P.iftMuBar vStar δ)) :
    ‖P.centralPathSol hNS hδ hContr μ₁ - P.centralPathSol hNS hδ hContr μ₂‖ ≤
      (2 * P.iftBoundM vStar * iftRadiusB n m p q) * |μ₁ - μ₂| := by
  have h1' : |μ₁| < P.iftMuBar vStar δ := by simpa [Metric.mem_ball, dist_eq_norm] using hμ₁
  have h2' : |μ₂| < P.iftMuBar vStar δ := by simpa [Metric.mem_ball, dist_eq_norm] using hμ₂
  have : Nonempty (Metric.closedBall vStar δ) := ⟨⟨vStar, Metric.mem_closedBall_self hδ.le⟩⟩
  have : CompleteSpace (Metric.closedBall vStar δ) := Metric.isClosed_closedBall.completeSpace_coe
  simp only [centralPathSol, h1', h2', ↓reduceDIte]
  have hC : ∀ z : Metric.closedBall vStar δ,
      dist (P.thetaBallMap hNS hδ hContr μ₁ h1'.le z)
          (P.thetaBallMap hNS hδ hContr μ₂ h2'.le z) ≤
        P.iftBoundM vStar * iftRadiusB n m p q * |μ₁ - μ₂| := fun z ↦ by
    change dist (P.thetaMap vStar μ₁ z.1) (P.thetaMap vStar μ₂ z.1) ≤ _
    rw [dist_eq_norm, thetaMap, thetaMap]
    have hdiff : z.1 - (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse (P.ipmH z.1 μ₁) -
        (z.1 - (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse (P.ipmH z.1 μ₂)) =
        (μ₁ - μ₂) • (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse (eHatVec n m p q) := by
      simp only [ipmH_def, sub_sub_sub_cancel_left]
      rw [← map_sub, show P.ipmHatFVec z.1 - μ₂ • eHatVec n m p q -
          (P.ipmHatFVec z.1 - μ₁ • eHatVec n m p q) = (μ₁ - μ₂) • eHatVec n m p q by
        rw [sub_smul]; abel, map_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    have hinv := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (P.norm_inverse_le_iftBoundM vStar) (norm_eHatVec_le_iftRadiusB n m p q)
        (norm_nonneg _) (P.iftBoundM_pos vStar).le)
    nlinarith [abs_nonneg (μ₁ - μ₂)]
  have hfp := (P.contractingWith_thetaBallMap hNS hδ hContr μ₁ h1'.le).fixedPoint_lipschitz_in_map
    (P.contractingWith_thetaBallMap hNS hδ hContr μ₂ h2'.le) hC
  rw [show (1 - ((1 / 2 : ℝ≥0) : ℝ)) = 1 / 2 by norm_num] at hfp
  change dist
    ((P.contractingWith_thetaBallMap hNS hδ hContr μ₁ h1'.le).fixedPoint _ : IPMVec n m p q)
    ((P.contractingWith_thetaBallMap hNS hδ hContr μ₂ h2'.le).fixedPoint _ : IPMVec n m p q) ≤ _
    at hfp
  rw [dist_eq_norm] at hfp; linarith

theorem hasDerivAt_centralPathSol {vStar : IPMVec n m p q}
    (hNS : P.HasNonSingularityHyp vStar) {δ : ℝ} (hδ : 0 < δ)
    (hContr : ∀ v ∈ Metric.closedBall vStar δ,
      ‖ContinuousLinearMap.id ℝ (IPMVec n m p q) -
        (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse.comp (P.dHatFLin (ipmZ v) (ipmS v))‖ ≤
        1 / 2)
    {μ : ℝ} (hμ : μ ∈ Metric.ball 0 (P.iftMuBar vStar δ)) :
    HasDerivAt (P.centralPathSol hNS hδ hContr)
      ((P.dHatFLin (ipmZ (P.centralPathSol hNS hδ hContr μ))
        (ipmS (P.centralPathSol hNS hδ hContr μ))).inverse (eHatVec n m p q)) μ := by
  let g := P.centralPathSol hNS hδ hContr
  let v := g μ
  let J := P.dHatFLin (ipmZ v) (ipmS v)
  have hJ_unit := (P.isUnit_dHatF_of_norm_id_sub_lt_one hNS.2.2.2
    (lt_of_le_of_lt (hContr v (P.centralPathSol_mem_closedBall hNS hδ hContr hμ)) (by norm_num))).1
  have hJ_inv := (P.isInvertible_dHatFLin_iff_isUnit_dHatF (ipmZ v) (ipmS v)).mpr hJ_unit
  let C : ℝ := 2 * P.iftBoundM vStar * iftRadiusB n m p q
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hev : ∀ᶠ h in 𝓝 (0 : ℝ), μ + h ∈ Metric.ball 0 (P.iftMuBar vStar δ) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (by simpa using hμ))
  have hO : (fun h : ℝ ↦ g (μ + h) - g μ - h • J.inverse (eHatVec n m p q)) =O[𝓝 0]
      (fun h : ℝ ↦ ‖h‖ ^ 2) := by
    refine Asymptotics.IsBigO.of_bound ((‖J.inverse‖ * C ^ 2) / 2) ?_
    filter_upwards [hev] with h hh
    have hFdiff : P.ipmHatFVec (g (μ + h)) - P.ipmHatFVec v = h • eHatVec n m p q := by
      have h0 : P.ipmH (g (μ + h)) (μ + h) - P.ipmH v μ = 0 := by
        rw [P.ipmH_centralPathSol hNS hδ hContr hh,
          P.ipmH_centralPathSol hNS hδ hContr hμ, sub_zero]
      simp only [ipmH_def, add_smul] at h0
      calc
        P.ipmHatFVec (g (μ + h)) - P.ipmHatFVec v
            = (P.ipmHatFVec (g (μ + h)) - (μ • eHatVec n m p q + h • eHatVec n m p q) -
                (P.ipmHatFVec v - μ • eHatVec n m p q)) + h • eHatVec n m p q := by module
        _ = h • eHatVec n m p q := by rw [h0, zero_add]
    have hnorm_J : ‖J (g (μ + h) - v) - h • eHatVec n m p q‖ ≤
        (1 / 2 : ℝ) * ‖g (μ + h) - v‖ ^ 2 := by
      have htaylor := P.norm_ipmHatFVec_sub_taylor_le v (g (μ + h))
      rwa [hFdiff, show h • eHatVec n m p q - J (g (μ + h) - v) =
        -(J (g (μ + h) - v) - h • eHatVec n m p q) by abel, norm_neg] at htaylor
    have hinv_id : g (μ + h) - v - h • J.inverse (eHatVec n m p q) =
        J.inverse (J (g (μ + h) - v) - h • eHatVec n m p q) := by
      rw [map_sub, map_smul, hJ_inv.inverse_apply_self]
    have hLip : ‖g (μ + h) - v‖ ≤ C * |h| := by
      simpa [add_sub_cancel_left] using P.norm_centralPathSol_sub_le hNS hδ hContr hh hμ
    calc
      ‖g (μ + h) - g μ - h • J.inverse (eHatVec n m p q)‖
          = ‖J.inverse (J (g (μ + h) - v) - h • eHatVec n m p q)‖ := by rw [hinv_id]
      _ ≤ ‖J.inverse‖ * ‖J (g (μ + h) - v) - h • eHatVec n m p q‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖J.inverse‖ * ((1 / 2 : ℝ) * ‖g (μ + h) - v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_J (norm_nonneg _)
      _ ≤ ‖J.inverse‖ * ((1 / 2 : ℝ) * (C * |h|) ^ 2) := by gcongr
      _ = (‖J.inverse‖ * C ^ 2 / 2) * ‖‖h‖ ^ 2‖ := by
          rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]; ring
  exact hO.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)

theorem contDiffOn_centralPathSol {vStar : IPMVec n m p q}
    (hNS : P.HasNonSingularityHyp vStar) {δ : ℝ} (hδ : 0 < δ)
    (hContr : ∀ v ∈ Metric.closedBall vStar δ,
      ‖ContinuousLinearMap.id ℝ (IPMVec n m p q) -
        (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse.comp (P.dHatFLin (ipmZ v) (ipmS v))‖ ≤
        1 / 2) :
    ContDiffOn ℝ 1 (P.centralPathSol hNS hδ hContr) (Metric.ball 0 (P.iftMuBar vStar δ)) := by
  let g := P.centralPathSol hNS hδ hContr
  rw [contDiffOn_one_iff_derivWithin Metric.isOpen_ball.uniqueDiffOn]
  refine ⟨fun μ hμ ↦
      (P.hasDerivAt_centralPathSol hNS hδ hContr hμ).differentiableAt.differentiableWithinAt,
    ContinuousOn.congr
      (f := fun μ ↦ (P.dHatFLin (ipmZ (g μ)) (ipmS (g μ))).inverse (eHatVec n m p q))
      (fun μ hμ ↦ ?_) fun μ hμ ↦ ?_⟩
  · have hJ_unit := (P.isUnit_dHatF_of_norm_id_sub_lt_one hNS.2.2.2
      (lt_of_le_of_lt (hContr (g μ) (P.centralPathSol_mem_closedBall hNS hδ hContr hμ))
        (by norm_num))).1
    have hJ_inv := (P.isInvertible_dHatFLin_iff_isUnit_dHatF (ipmZ (g μ)) (ipmS (g μ))).mpr hJ_unit
    have hg_cont : ContinuousOn g (Metric.ball 0 (P.iftMuBar vStar δ)) := by
      refine (LipschitzOnWith.of_dist_le_mul
        (K := (2 * P.iftBoundM vStar * iftRadiusB n m p q).toNNReal) fun μ₁ hμ₁ μ₂ hμ₂ ↦ ?_)
          |>.continuousOn
      rw [dist_eq_norm, dist_eq_norm]
      have hM := (P.iftBoundM_pos vStar).le; have hB := (iftRadiusB_pos n m p q).le
      calc
        ‖g μ₁ - g μ₂‖ ≤ (2 * P.iftBoundM vStar * iftRadiusB n m p q) * |μ₁ - μ₂| :=
            P.norm_centralPathSol_sub_le hNS hδ hContr hμ₁ hμ₂
        _ = ((2 * P.iftBoundM vStar * iftRadiusB n m p q).toNNReal : ℝ) * ‖μ₁ - μ₂‖ := by
            rw [Real.coe_toNNReal _ (by positivity), Real.norm_eq_abs]
    have hinv_cont := (hJ_inv.contDiffAt_map_inverse (n := 1)).continuousAt
    have heval_cont : Continuous fun T : IPMVec n m p q →L[ℝ] IPMVec n m p q ↦
        T (eHatVec n m p q) :=
      (ContinuousLinearMap.apply ℝ (IPMVec n m p q) (eHatVec n m p q)).continuous
    have hcomp : ContinuousAt
        (fun v : IPMVec n m p q ↦ (P.dHatFLin (ipmZ v) (ipmS v)).inverse (eHatVec n m p q))
        (g μ) :=
      ContinuousAt.comp (f := fun v ↦ P.dHatFLin (ipmZ v) (ipmS v))
        (heval_cont.continuousAt.comp hinv_cont) P.continuous_dHatFLin.continuousAt
    exact hcomp.comp_continuousWithinAt (hg_cont μ hμ)
  · rw [derivWithin_of_isOpen Metric.isOpen_ball hμ]
    exact (P.hasDerivAt_centralPathSol hNS hδ hContr hμ).deriv

/-- **Theorem 3.4 (`Th:IFT`)**: under `HasNonSingularityHyp vStar` and any `δ > 0` satisfying
the `1/2`-contraction condition on `Metric.closedBall vStar δ`, there exists a `C^1` curve
`g : ℝ → IPMVec n m p q` on `Λ_{\bar{μ}} = Metric.ball 0 \bar{μ}` solving `H(g(μ), μ) = 0`,
uniquely on `Metric.closedBall vStar δ`, globally Lipschitz with constant `C = 2 M B_δ > 0`,
and satisfying `g'(μ) = -(∂_v H(g(μ), μ))⁻¹ (-eHatVec)`. -/
theorem implicitFunctionTheorem_centralPath {vStar : IPMVec n m p q}
    (hNS : P.HasNonSingularityHyp vStar) {δ : ℝ} (hδ : 0 < δ)
    (hContr : ∀ v ∈ Metric.closedBall vStar δ,
      ‖ContinuousLinearMap.id ℝ (IPMVec n m p q) -
        (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse.comp (P.dHatFLin (ipmZ v) (ipmS v))‖ ≤
        1 / 2) :
    ∃ g : ℝ → IPMVec n m p q, ∃ C > 0,
      g 0 = vStar ∧ ContDiffOn ℝ 1 g (Metric.ball 0 (P.iftMuBar vStar δ)) ∧
      (∀ μ ∈ Metric.ball 0 (P.iftMuBar vStar δ),
        g μ ∈ Metric.closedBall vStar δ ∧ P.ipmH (g μ) μ = 0) ∧
      (∀ μ ∈ Metric.ball 0 (P.iftMuBar vStar δ), ∀ v ∈ Metric.closedBall vStar δ,
        P.ipmH v μ = 0 → v = g μ) ∧
      (∀ μ₁ ∈ Metric.ball 0 (P.iftMuBar vStar δ), ∀ μ₂ ∈ Metric.ball 0 (P.iftMuBar vStar δ),
        ‖g μ₁ - g μ₂‖ ≤ C * |μ₁ - μ₂|) ∧
      (∀ μ ∈ Metric.ball 0 (P.iftMuBar vStar δ),
        HasDerivAt g (-((P.dHatFLin (ipmZ (g μ)) (ipmS (g μ))).inverse (-eHatVec n m p q))) μ) :=
  ⟨P.centralPathSol hNS hδ hContr, 2 * P.iftBoundM vStar * iftRadiusB n m p q,
    by have := P.iftBoundM_pos vStar; have := iftRadiusB_pos n m p q; positivity,
    P.centralPathSol_zero hNS hδ hContr, P.contDiffOn_centralPathSol hNS hδ hContr,
    fun _ hμ ↦ ⟨P.centralPathSol_mem_closedBall hNS hδ hContr hμ,
      P.ipmH_centralPathSol hNS hδ hContr hμ⟩,
    fun _ hμ _ hv hH ↦ P.centralPathSol_unique hNS hδ hContr hμ hv hH,
    fun _ hμ₁ _ hμ₂ ↦ P.norm_centralPathSol_sub_le hNS hδ hContr hμ₁ hμ₂,
    fun _ hμ ↦ by simpa only [map_neg, neg_neg] using
      P.hasDerivAt_centralPathSol hNS hδ hContr hμ⟩

/-- Constructive existence of a contraction radius `δ > 0` for Theorem 3.4 from
`HasNonSingularityHyp`. -/
theorem exists_ift_radius {vStar : IPMVec n m p q} (hNS : P.HasNonSingularityHyp vStar) :
    ∃ δ > 0, ∀ v ∈ Metric.closedBall vStar δ,
      ‖ContinuousLinearMap.id ℝ (IPMVec n m p q) -
        (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse.comp (P.dHatFLin (ipmZ v) (ipmS v))‖ ≤
        1 / 2 := by
  obtain ⟨δ₁, hδ₁, _, _, _, _, hContr, _⟩ := P.uniformBoundedness_dHatF hNS.2.2.2
  exact ⟨δ₁, hδ₁, hContr⟩

end ImplicitFunctionTheorem

/-! ### 6. Local Positivity and Radii `δ*`, `μ*` (Remark 3.5 & `(3.10)`) -/

section LocalPositivityAndRadii

/-- Strict complementarity gap `a = min_i (s*_i + z*_i)` from `(3.9)`. -/
noncomputable def complSumMin {n m : ℕ} [Nonempty (Fin n ⊕ Fin m)]
    (z s : Fin n ⊕ Fin m → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k ↦ s k + z k)

theorem complSumMin_le {n m : ℕ} [Nonempty (Fin n ⊕ Fin m)]
    (z s : Fin n ⊕ Fin m → ℝ) (k : Fin n ⊕ Fin m) : complSumMin z s ≤ s k + z k :=
  Finset.inf'_le _ (Finset.mem_univ k)

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

/-- Complementarity derivative equation `[s*]_i [z'(0)]_i + [z*]_i [s'(0)]_i = 1` from
`D\hat{F}(v*) v'(0) = (0, 0, e)`. -/
theorem compl_deriv_at_zero {vStar : IPMVec n m p q} (hNS : P.HasNonSingularityHyp vStar)
    (k : Fin n ⊕ Fin m) :
    ipmS vStar k * ipmZ ((P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse (eHatVec n m p q)) k +
      ipmZ vStar k * ipmS ((P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse (eHatVec n m p q)) k =
      1 := by
  have hApp : P.dHatFLin (ipmZ vStar) (ipmS vStar)
      ((P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse (eHatVec n m p q)) = eHatVec n m p q :=
    hNS.isInvertible_dHatFLin.self_apply_inverse _
  simpa [ipmS_dHatFLin, eHatVec] using congrFun (congrArg ipmS hApp) k

/-- Positivity of `a = min_i (s*_i + z*_i)` under `HasNonSingularityHyp` (`(3.9)`). -/
theorem complSumMin_pos [Nonempty (Fin n ⊕ Fin m)] {vStar : IPMVec n m p q}
    (hNS : P.HasNonSingularityHyp vStar) : 0 < complSumMin (ipmZ vStar) (ipmS vStar) := by
  rw [complSumMin, Finset.lt_inf'_iff]
  intro k _
  have hder := P.compl_deriv_at_zero hNS k
  by_contra hle
  have hz0 : ipmZ vStar k = 0 := by linarith [hNS.1 k, hNS.2.1 k]
  have hs0 : ipmS vStar k = 0 := by linarith [hNS.1 k, hNS.2.1 k]
  rw [hz0, hs0, zero_mul, zero_mul, add_zero] at hder
  exact zero_ne_one hder

theorem ipmS_deriv_pos_of_eq_zero {vStar : IPMVec n m p q} (hNS : P.HasNonSingularityHyp vStar)
    {k : Fin n ⊕ Fin m} (hs0 : ipmS vStar k = 0) :
    0 < ipmS ((P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse (eHatVec n m p q)) k := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  have hder := P.compl_deriv_at_zero hNS k
  rw [hs0, zero_mul, zero_add] at hder
  have hz_pos : 0 < ipmZ vStar k := by
    have ha := lt_of_lt_of_le (P.complSumMin_pos hNS) (complSumMin_le (ipmZ vStar) (ipmS vStar) k)
    linarith
  nlinarith

theorem ipmZ_deriv_pos_of_eq_zero {vStar : IPMVec n m p q} (hNS : P.HasNonSingularityHyp vStar)
    {k : Fin n ⊕ Fin m} (hz0 : ipmZ vStar k = 0) :
    0 < ipmZ ((P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse (eHatVec n m p q)) k := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  have hder := P.compl_deriv_at_zero hNS k
  rw [hz0, zero_mul, add_zero] at hder
  have hs_pos : 0 < ipmS vStar k := by
    have ha := lt_of_lt_of_le (P.complSumMin_pos hNS) (complSumMin_le (ipmZ vStar) (ipmS vStar) k)
    linarith
  nlinarith

private lemma eventually_pos_of_hasDerivAt_nonneg {f : ℝ → ℝ} {f' : ℝ}
    (hf0 : 0 ≤ f 0) (hd : HasDerivAt f f' 0) (hpos : f 0 = 0 → 0 < f') :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < f μ := by
  rcases eq_or_lt_of_le hf0 with hz | hgt
  · have hf' : 0 < f' := hpos hz.symm
    have hsl : Filter.Tendsto (fun μ ↦ (f μ - f 0) / μ) (𝓝[>] (0 : ℝ)) (𝓝 f') := by
      have ht := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))
      exact ht.congr' (Filter.Eventually.of_forall fun μ ↦ by
        simp [slope, sub_zero, div_eq_inv_mul])
    filter_upwards [hsl.eventually (Ioi_mem_nhds hf'), self_mem_nhdsWithin] with μ hdiv hμ
    rw [← hz, sub_zero] at hdiv
    exact (div_pos_iff_of_pos_right hμ).mp hdiv
  · exact (hd.continuousAt.tendsto.eventually (Ioi_mem_nhds hgt)).filter_mono nhdsWithin_le_nhds

/-- **Remark 3.5 (`rema:Local_Positivity`)**: along the local central path `g(μ)` emanating from
`v*` under `HasNonSingularityHyp`, for sufficiently small `μ > 0`, both `z(μ) > 0` and
`s(μ) > 0` componentwise, so `(z(μ), λ(μ), s(μ)) ∈ centralPath`. -/
theorem localPositivity_centralPath {vStar : IPMVec n m p q}
    (hNS : P.HasNonSingularityHyp vStar) {δ : ℝ} (hδ : 0 < δ)
    (hContr : ∀ v ∈ Metric.closedBall vStar δ,
      ‖ContinuousLinearMap.id ℝ (IPMVec n m p q) -
        (P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse.comp (P.dHatFLin (ipmZ v) (ipmS v))‖ ≤
        1 / 2) :
    ∃ μPos > 0, μPos ≤ P.iftMuBar vStar δ ∧ ∀ μ ∈ Set.Ioo 0 μPos,
      (∀ k, 0 < ipmZ (P.centralPathSol hNS hδ hContr μ) k) ∧
      (∀ k, 0 < ipmS (P.centralPathSol hNS hδ hContr μ) k) ∧
      (ipmZ (P.centralPathSol hNS hδ hContr μ), ipmLam (P.centralPathSol hNS hδ hContr μ),
        ipmS (P.centralPathSol hNS hδ hContr μ)) ∈ P.centralPath := by
  let g := P.centralPathSol hNS hδ hContr
  have hg0 : g 0 = vStar := P.centralPathSol_zero hNS hδ hContr
  have hμBar := P.iftMuBar_pos (vStar := vStar) hδ
  have hd0 : HasDerivAt g
      ((P.dHatFLin (ipmZ vStar) (ipmS vStar)).inverse (eHatVec n m p q)) 0 := by
    have h := P.hasDerivAt_centralPathSol hNS hδ hContr (μ := 0)
      (by simpa [Metric.mem_ball, dist_self] using hμBar)
    rwa [P.centralPathSol_zero hNS hδ hContr] at h
  have hz_ev : ∀ k : Fin n ⊕ Fin m, ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < ipmZ (g μ) k := fun k ↦
    eventually_pos_of_hasDerivAt_nonneg (by simpa [hg0] using hNS.1 k)
      (hasDerivAt_ipmZ_coord hd0 k) fun h0 ↦
        P.ipmZ_deriv_pos_of_eq_zero hNS (by simpa [hg0] using h0)
  have hs_ev : ∀ k : Fin n ⊕ Fin m, ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < ipmS (g μ) k := fun k ↦
    eventually_pos_of_hasDerivAt_nonneg (by simpa [hg0] using hNS.2.1 k)
      (hasDerivAt_ipmS_coord hd0 k) fun h0 ↦
        P.ipmS_deriv_pos_of_eq_zero hNS (by simpa [hg0] using h0)
  have hall : ∀ᶠ μ in 𝓝[>] (0 : ℝ),
      (∀ k, 0 < ipmZ (g μ) k) ∧ (∀ k, 0 < ipmS (g μ) k) ∧ μ < P.iftMuBar vStar δ :=
    (Filter.eventually_all.mpr hz_ev).and ((Filter.eventually_all.mpr hs_ev).and
      (nhdsWithin_le_nhds (Iio_mem_nhds hμBar)))
  obtain ⟨μPos, hμPos_gt, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hall
  refine ⟨min μPos (P.iftMuBar vStar δ), lt_min hμPos_gt hμBar, min_le_right _ _, fun μ hμ ↦ ?_⟩
  obtain ⟨hz, hs, hlt⟩ := hsub ⟨hμ.1, lt_of_lt_of_le hμ.2 (min_le_left _ _)⟩
  have hball : μ ∈ Metric.ball 0 (P.iftMuBar vStar δ) := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hμ.1]; exact hlt
  refine ⟨hz, hs, hz, hs, μ, hμ.1, ?_⟩
  simpa only [packIPM_eta] using P.ipmH_centralPathSol hNS hδ hContr hball

/-- Radius `δ* = min {δ, δ₁, (2 K L)⁻¹}` from `(3.10)`. -/
noncomputable def deltaStar (δ δ₁ L K : ℝ) : ℝ := min δ (min δ₁ (1 / (2 * K * L)))

/-- Parameter threshold `μ* = min {\bar{μ}, (δ* / C) (1 + √(1 + 2 K L δ*))⁻¹}` from `(3.10)`. -/
noncomputable def muStar (μBar C δ δ₁ L K : ℝ) : ℝ :=
  min μBar ((deltaStar δ δ₁ L K / C) * (1 + Real.sqrt (1 + 2 * K * L * deltaStar δ δ₁ L K))⁻¹)

theorem deltaStar_pos {δ δ₁ L K : ℝ} (hδ : 0 < δ) (hδ₁ : 0 < δ₁) (hL : 0 < L) (hK : 0 < K) :
    0 < deltaStar δ δ₁ L K := lt_min hδ (lt_min hδ₁ (by positivity))
theorem deltaStar_le_delta (δ δ₁ L K : ℝ) : deltaStar δ δ₁ L K ≤ δ := min_le_left _ _
theorem deltaStar_le_delta1 (δ δ₁ L K : ℝ) : deltaStar δ δ₁ L K ≤ δ₁ :=
  le_trans (min_le_right _ _) (min_le_left _ _)
theorem deltaStar_le_inv (δ δ₁ L K : ℝ) : deltaStar δ δ₁ L K ≤ 1 / (2 * K * L) :=
  le_trans (min_le_right _ _) (min_le_right _ _)

theorem muStar_pos {μBar C δ δ₁ L K : ℝ} (hμBar : 0 < μBar) (hC : 0 < C)
    (hδ : 0 < δ) (hδ₁ : 0 < δ₁) (hL : 0 < L) (hK : 0 < K) : 0 < muStar μBar C δ δ₁ L K := by
  have hd := deltaStar_pos hδ hδ₁ hL hK
  have hsqrt : 0 < 1 + Real.sqrt (1 + 2 * K * L * deltaStar δ δ₁ L K) := by positivity
  exact lt_min hμBar (mul_pos (div_pos hd hC) (inv_pos.mpr hsqrt))

theorem muStar_le_muBar (μBar C δ δ₁ L K : ℝ) : muStar μBar C δ δ₁ L K ≤ μBar := min_le_left _ _

/-- Key quadratic bound `(K L) (C μ)² + C μ ≤ δ* / 2` for `0 ≤ μ ≤ μ*`. -/
theorem mul_sq_add_le_half_deltaStar {μBar C δ δ₁ L K μ : ℝ}
    (hC : 0 < C) (hδ : 0 < δ) (hδ₁ : 0 < δ₁) (hL : 0 < L) (hK : 0 < K)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ muStar μBar C δ δ₁ L K) :
    K * L * (C * μ) ^ 2 + C * μ ≤ deltaStar δ δ₁ L K / 2 := by
  set d := deltaStar δ δ₁ L K
  have hd := deltaStar_pos hδ hδ₁ hL hK
  set s := Real.sqrt (1 + 2 * K * L * d)
  have hs_sq : s ^ 2 = 1 + 2 * K * L * d := Real.sq_sqrt (by positivity)
  have hs_pos : 0 < 1 + s := by positivity
  have hu : C * μ ≤ d * (1 + s)⁻¹ := calc
    C * μ ≤ C * ((d / C) * (1 + s)⁻¹) :=
        mul_le_mul_of_nonneg_left (le_trans hμ (min_le_right _ _)) hC.le
    _ = d * (1 + s)⁻¹ := by field_simp
  have hmono : K * L * (C * μ) ^ 2 + C * μ ≤ K * L * (d * (1 + s)⁻¹) ^ 2 + d * (1 + s)⁻¹ := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hC.le hμ0) hu 2
    nlinarith [mul_pos hK hL]
  have hid : K * L * (d * (1 + s)⁻¹) ^ 2 + d * (1 + s)⁻¹ = d / 2 := by
    have hne : 1 + s ≠ 0 := hs_pos.ne'
    field_simp; nlinarith [hs_sq]
  linarith

end LocalPositivityAndRadii

end QuadraticMinMaxProblem

end Papers.arxiv_2608_17830
