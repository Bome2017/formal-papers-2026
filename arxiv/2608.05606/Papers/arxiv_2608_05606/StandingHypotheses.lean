module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Fischer, Kaja Krhač, Timo Reis,
   Alexander Wierzba, "Analysis of a coupled magneto-quasistatic--mechanical model of an eddy
   current brake", arXiv:2608.05606, https://arxiv.org/abs/2608.05606. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Instances.Matrix

/-!
# Standing Hypotheses, Material Tensors, and Rigid-Body Kinematics

Formalizes Sections 1.2--1.3 and 2.2 of `paper_weak.tex`
(`arXiv:2608.05606`):

* **3D Euclidean helpers & matrix actions**: `unitAxisX`, `matAct`, `matActL`, `matActRect`,
  `vecCross`, and the Lorentz scalar triple product identity `vecCross_triple_inner`.
* **Uniformly positive definite symmetric matrix fields**: `UniformPosDefField`, spectral bounds
  (`UniformPosDefField.exists_spectral_bounds`), symmetric positive square roots
  (`symmPosDefSqrt`), and bounded $L^2$-multiplier operators (`lpMulMatrixL`, `lpMulMatrixEquiv`).
* **Standing hypotheses & derived fields** (`\label{hyp:geometry}`--`\label{hyp:disk}`,
  `\label{eq:model_abbreviations}`, `\label{eq:sigma_on_omega_c}`): `BrakeGeometry`,
  `EddyCurrentBrake`, `BrakeInputs`, combined conductivity $\sigma$ and square roots
  $\sigma^{\pm 1/2}$, rigid-body kinematics (`diskPosition`, `diskVelocity`), and
  `EddyCurrentBrake.lorentz_torque_cancellation`.
* **Concrete 3D non-vacuity witness**: `twoBallGeometry`, `twoBallBrake`, `twoBallBrakeLossless`,
  and `twoBallInputs`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_05606

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

/-! ### 1. Three-Dimensional Euclidean Helpers, Matrix Actions, and Cross Product -/

section Euclid3Algebra

/-- Unit vector $\bm e_x = (1, 0, 0) \in \mathbb{R}^3$ along the $x$-axis of rotation. -/
def unitAxisX : Euclid3 := EuclideanSpace.single 0 1
lemma unitAxisX_def : unitAxisX = EuclideanSpace.single 0 1 := by rfl
@[simp] lemma unitAxisX_apply_zero : unitAxisX 0 = 1 := by simp [unitAxisX]
@[simp] lemma unitAxisX_apply_one : unitAxisX 1 = 0 := by simp [unitAxisX]
@[simp] lemma unitAxisX_apply_two : unitAxisX 2 = 0 := by simp [unitAxisX]
@[simp] theorem norm_unitAxisX : ‖unitAxisX‖ = 1 := by simp [unitAxisX]

/-- Action of a real $3 \times 3$ matrix $M$ on a vector $v \in \mathbb{R}^3$. -/
def matAct (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Euclid3) : Euclid3 :=
  WithLp.toLp 2 (M.mulVec v.ofLp)
lemma matAct_def (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Euclid3) :
    matAct M v = WithLp.toLp 2 (M.mulVec v.ofLp) := by rfl
@[simp] lemma matAct_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Euclid3) (i : Fin 3) :
    matAct M v i = ∑ j : Fin 3, M i j * v j := by rfl
theorem matAct_eq_toEuclideanLin (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Euclid3) :
    matAct M v = Matrix.toEuclideanLin M v := by rfl
theorem matAct_eq_toEuclideanCLM (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Euclid3) :
    matAct M v = Matrix.toEuclideanCLM (𝕜 := ℝ) M v := by rfl
@[simp] theorem matAct_zero_left (v : Euclid3) : matAct 0 v = 0 := by ext i; simp
@[simp] theorem matAct_zero_right (M : Matrix (Fin 3) (Fin 3) ℝ) : matAct M 0 = 0 := by ext i; simp
@[simp] theorem matAct_one (v : Euclid3) : matAct 1 v = v := by ext i; simp [matAct_def]
theorem matAct_mul (M N : Matrix (Fin 3) (Fin 3) ℝ) (v : Euclid3) :
    matAct (M * N) v = matAct M (matAct N v) := by simp [matAct_def, Matrix.mulVec_mulVec]
theorem matAct_add (M : Matrix (Fin 3) (Fin 3) ℝ) (u v : Euclid3) :
    matAct M (u + v) = matAct M u + matAct M v := by ext i; simp [mul_add, Finset.sum_add_distrib]
theorem matAct_smul (M : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (v : Euclid3) :
    matAct M (c • v) = c • matAct M v := by
  ext i; simp only [matAct_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Transpose adjunction $\langle M u, v \rangle = \langle u, M^\top v \rangle$. -/
theorem matAct_transpose_inner (M : Matrix (Fin 3) (Fin 3) ℝ) (u v : Euclid3) :
    ⟪matAct M u, v⟫_ℝ = ⟪u, matAct Mᵀ v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matAct_apply,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Symmetry of `matAct M` with respect to the Euclidean inner product when $M^\top = M$. -/
theorem matAct_symm_inner {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) (u v : Euclid3) :
    ⟪matAct M u, v⟫_ℝ = ⟪u, matAct M v⟫_ℝ := by rw [matAct_transpose_inner, hM.eq]
/-- Euclidean operator-norm bound $\|M v\| \le \|M\| \|v\|$. -/
theorem norm_matAct_le (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Euclid3) :
    ‖matAct M v‖ ≤ ‖M‖ * ‖v‖ := M.l2_opNorm_mulVec v

/-- Bundled continuous linear map induced by a real $3 \times 3$ matrix on $\mathbb{R}^3$. -/
def matActL (M : Matrix (Fin 3) (Fin 3) ℝ) : Euclid3 →L[ℝ] Euclid3 :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) M
lemma matActL_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    matActL M = Matrix.toEuclideanCLM (𝕜 := ℝ) M := by rfl
@[simp] lemma matActL_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Euclid3) :
    matActL M v = matAct M v := by rfl
theorem norm_matActL (M : Matrix (Fin 3) (Fin 3) ℝ) : ‖matActL M‖ = ‖M‖ := by rfl
@[simp] theorem matActL_one : matActL 1 = ContinuousLinearMap.id ℝ Euclid3 := by ext v; simp
theorem matActL_mul (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    matActL (M * N) = (matActL M).comp (matActL N) := by ext v; simp [matAct_mul]

/-- Action of a rectangular $3 \times m$ real matrix on $\mathbb{R}^m$. -/
def matActRect {m : ℕ} (M : Matrix (Fin 3) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) : Euclid3 :=
  WithLp.toLp 2 (M.mulVec v.ofLp)
lemma matActRect_def {m : ℕ} (M : Matrix (Fin 3) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    matActRect M v = WithLp.toLp 2 (M.mulVec v.ofLp) := by rfl
@[simp] lemma matActRect_apply {m : ℕ} (M : Matrix (Fin 3) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (i : Fin 3) :
    matActRect M v i = ∑ j : Fin m, M i j * v j := by rfl
@[simp] theorem matActRect_zero_left {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    matActRect (0 : Matrix (Fin 3) (Fin m) ℝ) v = 0 := by ext i; simp
/-- Operator-norm bound $\|M v\| \le \|M\| \|v\|$ for rectangular $3 \times m$ matrices. -/
theorem norm_matActRect_le {m : ℕ} (M : Matrix (Fin 3) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : ‖matActRect M v‖ ≤ ‖M‖ * ‖v‖ := M.l2_opNorm_mulVec v

/-- Euclidean cross product $u \times v \in \mathbb{R}^3$ on `Euclid3`. -/
def vecCross (u v : Euclid3) : Euclid3 := WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)
lemma vecCross_def (u v : Euclid3) : vecCross u v = WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) := by rfl
@[simp] lemma vecCross_apply_zero (u v : Euclid3) : vecCross u v 0 = u 1 * v 2 - u 2 * v 1 := by rfl
@[simp] lemma vecCross_apply_one (u v : Euclid3) : vecCross u v 1 = u 2 * v 0 - u 0 * v 2 := by rfl
@[simp] lemma vecCross_apply_two (u v : Euclid3) : vecCross u v 2 = u 0 * v 1 - u 1 * v 0 := by rfl
@[simp] theorem vecCross_zero_left (v : Euclid3) : vecCross 0 v = 0 := by
  ext j; fin_cases j <;> simp
@[simp] theorem vecCross_zero_right (u : Euclid3) : vecCross u 0 = 0 := by
  ext j; fin_cases j <;> simp
/-- Skew-symmetry $u \times v = -(v \times u)$. -/
theorem vecCross_anticomm (u v : Euclid3) : vecCross u v = -vecCross v u := by
  rw [vecCross_def, vecCross_def, ← cross_anticomm]; rfl
/-- Self-annihilation $u \times u = 0$. -/
@[simp] theorem vecCross_self (u : Euclid3) : vecCross u u = 0 := by
  rw [vecCross_def, cross_self]; rfl
theorem vecCross_add_left (u₁ u₂ v : Euclid3) :
    vecCross (u₁ + u₂) v = vecCross u₁ v + vecCross u₂ v := by ext j; fin_cases j <;> simp <;> ring
theorem vecCross_add_right (u v₁ v₂ : Euclid3) :
    vecCross u (v₁ + v₂) = vecCross u v₁ + vecCross u v₂ := by ext j; fin_cases j <;> simp <;> ring
theorem vecCross_smul_left (c : ℝ) (u v : Euclid3) :
    vecCross (c • u) v = c • vecCross u v := by ext j; fin_cases j <;> simp <;> ring
theorem vecCross_smul_right (c : ℝ) (u v : Euclid3) :
    vecCross u (c • v) = c • vecCross u v := by ext j; fin_cases j <;> simp <;> ring

/-- Submultiplicative Euclidean norm inequality $\|u \times v\| \le \|u\| \|v\|$. -/
theorem norm_vecCross_le (u v : Euclid3) : ‖vecCross u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, vecCross_apply_zero, vecCross_apply_one, vecCross_apply_two]
  nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)]

/-- Joint continuity of the Euclidean cross product on $\mathbb{R}^3 \times \mathbb{R}^3$. -/
theorem continuous_vecCross : Continuous (fun p : Euclid3 × Euclid3 ↦ vecCross p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · change Continuous fun p : Euclid3 × Euclid3 ↦ p.1 1 * p.2 2 - p.1 2 * p.2 1; fun_prop
  · change Continuous fun p : Euclid3 × Euclid3 ↦ p.1 2 * p.2 0 - p.1 0 * p.2 2; fun_prop
  · change Continuous fun p : Euclid3 × Euclid3 ↦ p.1 0 * p.2 1 - p.1 1 * p.2 0; fun_prop

/-- Scalar triple product cyclic shift
$\langle a, b \times c \rangle = \langle a \times b, c \rangle$. -/
theorem inner_vecCross_left (a b c : Euclid3) : ⟪a, vecCross b c⟫_ℝ = ⟪vecCross a b, c⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    vecCross_apply_zero, vecCross_apply_one, vecCross_apply_two]; ring
/-- Scalar triple product cyclic shift
$\langle a \times b, c \rangle = \langle b, c \times a \rangle$. -/
theorem inner_vecCross_right (a b c : Euclid3) : ⟪vecCross a b, c⟫_ℝ = ⟪b, vecCross c a⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    vecCross_apply_zero, vecCross_apply_one, vecCross_apply_two]; ring
@[simp] theorem inner_vecCross_self_left (a b : Euclid3) : ⟪a, vecCross a b⟫_ℝ = 0 := by
  rw [inner_vecCross_left, vecCross_self, inner_zero_left]
@[simp] theorem inner_vecCross_self_right (a b : Euclid3) : ⟪b, vecCross a b⟫_ℝ = 0 := by
  rw [vecCross_anticomm, inner_neg_right, inner_vecCross_self_left, neg_zero]
/-- Vector quadruple inner-product identity
$\langle a, b \times (c \times d) \rangle = -\langle (a \times b) \times d, c \rangle$. -/
theorem vecCross_triple_inner (a b c d : Euclid3) :
    ⟪a, vecCross b (vecCross c d)⟫_ℝ = -⟪vecCross (vecCross a b) d, c⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    vecCross_apply_zero, vecCross_apply_one, vecCross_apply_two]; ring

end Euclid3Algebra

/-! ### 2. Uniformly Positive Definite Symmetric Matrix Fields and Square Roots -/

section UniformPosDefFields

open scoped MatrixOrder

private lemma ae_norm_le_of_memLp_top {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {f : Euclid3 → E} (hf : MemLp f ∞ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNormEssSup f μ).toReal := by
  have hne : eLpNormEssSup f μ ≠ ∞ := (eLpNormEssSup_le_eLpNorm_top.trans_lt hf.eLpNorm_lt_top).ne
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  simpa using ENNReal.toReal_mono hne hx

private lemma memLp_top_add_measure {E : Type*} [NormedAddCommGroup E] {μ ν : Measure Euclid3}
    {f : Euclid3 → E} (hμ : MemLp f ∞ μ) (hν : MemLp f ∞ ν) : MemLp f ∞ (μ + ν) := by
  refine memLp_top_of_bound (hμ.aestronglyMeasurable.add_measure hν.aestronglyMeasurable)
    (max (eLpNormEssSup f μ).toReal (eLpNormEssSup f ν).toReal) ?_
  rw [ae_add_measure_iff]
  exact ⟨(ae_norm_le_of_memLp_top hμ).mono fun _ hx ↦ hx.trans (le_max_left _ _),
    (ae_norm_le_of_memLp_top hν).mono fun _ hx ↦ hx.trans (le_max_right _ _)⟩

private lemma inner_matAct_eq_dotProduct (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Euclid3) :
    ⟪matAct M v, v⟫_ℝ = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [real_inner_comm, matAct_eq_toEuclideanCLM, Matrix.inner_toEuclideanCLM]

private lemma matrix_posDef_iff_isSymm_and_inner_pos (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.PosDef ↔ M.IsSymm ∧ ∀ v : Euclid3, v ≠ 0 → 0 < ⟪matAct M v, v⟫_ℝ := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨hH, hpos⟩ ↦ ⟨by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hH, fun v hv ↦ ?_⟩,
    fun ⟨hS, hpos⟩ ↦ ⟨by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hS, fun x hx ↦ ?_⟩⟩
  · rw [inner_matAct_eq_dotProduct]; exact hpos fun h0 ↦ hv (WithLp.ofLp_injective 2 h0)
  · simpa [inner_matAct_eq_dotProduct] using
      hpos (WithLp.toLp 2 x) fun h0 ↦ hx (by simpa using congrArg WithLp.ofLp h0)

private lemma isPositive_toEuclideanLin_iff_posSemidef (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (Matrix.toEuclideanLin M).IsPositive ↔ M.PosSemidef := by
  rw [LinearMap.IsPositive, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hS, hnn⟩
    have hM_H : M.IsHermitian := by
      have hT := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
      rw [hS.adjoint_eq] at hT; exact Matrix.toEuclideanLin.injective hT
    refine ⟨hM_H, fun x ↦ ?_⟩
    have h0 := hnn (WithLp.toLp 2 x)
    rw [RCLike.re_to_real, ← matAct_eq_toEuclideanLin, inner_matAct_eq_dotProduct] at h0
    simpa using h0
  · rintro ⟨hH, hnn⟩
    have hS : M.IsSymm := by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hH
    refine ⟨fun x y ↦ matAct_symm_inner hS x y, fun v ↦ ?_⟩
    rw [RCLike.re_to_real, ← matAct_eq_toEuclideanLin, inner_matAct_eq_dotProduct]
    exact hnn v.ofLp

/-- Pointwise symmetric positive square root of a real $3 \times 3$ matrix, constructed via
`LinearMap.IsPositive.sqrt` on positive-semidefinite matrices and extended by `0` outside. -/
def symmPosDefSqrt (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := by
  classical
  exact if h : (Matrix.toEuclideanLin M).IsPositive then Matrix.toEuclideanLin.symm h.sqrt else 0
lemma symmPosDefSqrt_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    symmPosDefSqrt M =
      (by classical exact if h : (Matrix.toEuclideanLin M).IsPositive then
        Matrix.toEuclideanLin.symm h.sqrt else 0) := by rfl
private lemma toEuclideanLin_mul_eq (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B = Matrix.toEuclideanLin (A * B) := by
  ext v i; exact congrArg (fun w : Euclid3 ↦ w i) (matAct_mul A B v).symm
private lemma symmPosDefSqrt_eq_cfc_sqrt (M : Matrix (Fin 3) (Fin 3) ℝ) :
    symmPosDefSqrt M = CFC.sqrt M := by
  classical
  rw [symmPosDefSqrt_def]
  split_ifs with hpos
  · have hpsd := (isPositive_toEuclideanLin_iff_posSemidef M).mp hpos
    have hcfc_pos : (Matrix.toEuclideanLin (CFC.sqrt M)).IsPositive :=
      (isPositive_toEuclideanLin_iff_posSemidef _).mpr
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M))
    have hsq : Matrix.toEuclideanLin (CFC.sqrt M) ∘ₗ Matrix.toEuclideanLin (CFC.sqrt M) =
        Matrix.toEuclideanLin M := by
      rw [toEuclideanLin_mul_eq, CFC.sqrt_mul_sqrt_self M hpsd.nonneg]
    exact Matrix.toEuclideanLin.injective (by simp [hpos.sqrt_unique hcfc_pos hsq])
  · have hnotnn : ¬ (0 : Matrix (Fin 3) (Fin 3) ℝ) ≤ M := fun h ↦
      hpos ((isPositive_toEuclideanLin_iff_posSemidef M).mpr (Matrix.nonneg_iff_posSemidef.mp h))
    symm; rw [CFC.sqrt_eq_cfc, cfc_apply_of_not_predicate M hnotnn]

/-- On PSD matrices, `Matrix.toEuclideanLin (symmPosDefSqrt M)` equals `hpos.sqrt`. -/
theorem toEuclideanLin_symmPosDefSqrt {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hpos : (Matrix.toEuclideanLin M).IsPositive) :
    Matrix.toEuclideanLin (symmPosDefSqrt M) = hpos.sqrt := by
  classical simp [symmPosDefSqrt_def, hpos]
/-- Borel measurability of `symmPosDefSqrt`. -/
theorem measurable_symmPosDefSqrt : Measurable symmPosDefSqrt := by
  rw [show symmPosDefSqrt = CFC.sqrt from funext symmPosDefSqrt_eq_cfc_sqrt]
  exact Matrix.measurable_cfc_sqrt
/-- `symmPosDefSqrt M` is always symmetric. -/
theorem symmPosDefSqrt_isSymm (M : Matrix (Fin 3) (Fin 3) ℝ) : (symmPosDefSqrt M).IsSymm := by
  rw [symmPosDefSqrt_eq_cfc_sqrt]
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
/-- For a positive-semidefinite matrix $M$, `symmPosDefSqrt M * symmPosDefSqrt M = M`. -/
theorem symmPosDefSqrt_mul_self {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.PosSemidef) :
    symmPosDefSqrt M * symmPosDefSqrt M = M := by
  rw [symmPosDefSqrt_eq_cfc_sqrt]; exact CFC.sqrt_mul_sqrt_self M hM.nonneg
/-- For a positive-definite matrix $M$, `symmPosDefSqrt M` is positive definite. -/
theorem symmPosDefSqrt_posDef {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.PosDef) :
    (symmPosDefSqrt M).PosDef := by
  have hS_sq := symmPosDefSqrt_mul_self hM.posSemidef
  have hS_pos : (Matrix.toEuclideanLin (symmPosDefSqrt M)).IsPositive :=
    (isPositive_toEuclideanLin_iff_posSemidef _).mpr <| by
      rw [symmPosDefSqrt_eq_cfc_sqrt]; exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  refine (matrix_posDef_iff_isSymm_and_inner_pos _).mpr ⟨symmPosDefSqrt_isSymm M, fun v hv ↦ ?_⟩
  have hnn : 0 ≤ ⟪matAct (symmPosDefSqrt M) v, v⟫_ℝ := by
    rw [matAct_eq_toEuclideanLin]; simpa [RCLike.re_to_real] using hS_pos.2 v
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  have hsqrt0 : hS_pos.sqrt v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by rw [hS_pos.norm_sqrt_apply_sq, RCLike.re_to_real]; exact hzero.symm))
  have hker : matAct (symmPosDefSqrt M) v = 0 := by
    have hcomp := congrArg (fun f : Euclid3 →ₗ[ℝ] Euclid3 ↦ f v) hS_pos.sqrt_sq
    rw [LinearMap.comp_apply, hsqrt0, map_zero] at hcomp; rw [matAct_eq_toEuclideanLin, ← hcomp]
  have hMv : ⟪matAct M v, v⟫_ℝ = 0 := by
    rw [← hS_sq, matAct_mul, hker, matAct_zero_right, inner_zero_left]
  linarith [((matrix_posDef_iff_isSymm_and_inner_pos M).mp hM).2 v hv]
/-- For a positive-definite matrix $M$, `(symmPosDefSqrt M)⁻¹ = symmPosDefSqrt M⁻¹`. -/
theorem symmPosDefSqrt_inv {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.PosDef) :
    (symmPosDefSqrt M)⁻¹ = symmPosDefSqrt M⁻¹ := by
  have hsq : (symmPosDefSqrt M)⁻¹ * (symmPosDefSqrt M)⁻¹ = M⁻¹ := by
    have hmul := congrArg Inv.inv (symmPosDefSqrt_mul_self hM.posSemidef)
    rwa [Matrix.mul_inv_rev] at hmul
  have hpos_Minv : (Matrix.toEuclideanLin M⁻¹).IsPositive :=
    (isPositive_toEuclideanLin_iff_posSemidef _).mpr hM.inv.posSemidef
  have hpos_Sinv : (Matrix.toEuclideanLin (symmPosDefSqrt M)⁻¹).IsPositive :=
    (isPositive_toEuclideanLin_iff_posSemidef _).mpr (symmPosDefSqrt_posDef hM).inv.posSemidef
  have huniq := hpos_Minv.sqrt_unique hpos_Sinv (by rw [toEuclideanLin_mul_eq, hsq])
  rw [← toEuclideanLin_symmPosDefSqrt hpos_Minv] at huniq
  exact Matrix.toEuclideanLin.injective huniq
/-- For a positive-semidefinite matrix $M$, `‖symmPosDefSqrt M‖ = √‖M‖`. -/
theorem norm_symmPosDefSqrt {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.PosSemidef) :
    ‖symmPosDefSqrt M‖ = Real.sqrt ‖M‖ := by
  rw [symmPosDefSqrt_eq_cfc_sqrt]
  simpa [Matrix.cstar_norm_def] using Matrix.opNorm_toEuclideanCLM_cfc_sqrt (𝕜 := ℝ) hM
private lemma norm_sq_le_norm_inv_mul_inner {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.PosDef)
    (v : Euclid3) : ‖v‖ ^ 2 ≤ ‖M⁻¹‖ * ⟪matAct M v, v⟫_ℝ := by
  set S : Matrix (Fin 3) (Fin 3) ℝ := symmPosDefSqrt M
  have hS_sq : S * S = M := symmPosDefSqrt_mul_self hM.posSemidef
  have hS_pd : S.PosDef := symmPosDefSqrt_posDef hM
  have hnorm_Sinv_sq : ‖S⁻¹‖ ^ 2 = ‖M⁻¹‖ := by
    rw [symmPosDefSqrt_inv hM, norm_symmPosDefSqrt hM.inv.posSemidef, Real.sq_sqrt (norm_nonneg _)]
  have hv_le : ‖v‖ ≤ ‖S⁻¹‖ * ‖matAct S v‖ := by
    conv_lhs => rw [show v = matAct S⁻¹ (matAct S v) by
      rw [← matAct_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS_pd.isUnit),
        matAct_one]]
    exact norm_matAct_le S⁻¹ (matAct S v)
  have hsq_le := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hv_le
  have hSv_sq : ‖matAct S v‖ ^ 2 = ⟪matAct M v, v⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, matAct_symm_inner (symmPosDefSqrt_isSymm M), ← matAct_mul,
      hS_sq, real_inner_comm]
  rwa [mul_pow, hnorm_Sinv_sq, hSv_sq] at hsq_le

/-- Predicate asserting that $M : \mathbb{R}^3 \to \mathbb{R}^{3 \times 3}$ is strongly measurable,
symmetric positive definite a.e. on $D$, and $M, M^{-1} \in L^\infty(D; \mathbb{R}^{3 \times 3})$
(Standing Hypotheses (b) and (c)). -/
def UniformPosDefField (D : Set Euclid3) (M : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  AEStronglyMeasurable M (volume.restrict D) ∧
  (∀ᵐ x ∂volume.restrict D, (M x).IsSymm) ∧
  (∀ᵐ x ∂volume.restrict D, ∀ v : Euclid3, v ≠ 0 → 0 < ⟪matAct (M x) v, v⟫_ℝ) ∧
  MemLp M ∞ (volume.restrict D) ∧
  MemLp (fun x ↦ (M x)⁻¹) ∞ (volume.restrict D)
lemma uniformPosDefField_def (D : Set Euclid3) (M : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) :
    UniformPosDefField D M =
      (AEStronglyMeasurable M (volume.restrict D) ∧
        (∀ᵐ x ∂volume.restrict D, (M x).IsSymm) ∧
        (∀ᵐ x ∂volume.restrict D, ∀ v : Euclid3, v ≠ 0 → 0 < ⟪matAct (M x) v, v⟫_ℝ) ∧
        MemLp M ∞ (volume.restrict D) ∧
        MemLp (fun x ↦ (M x)⁻¹) ∞ (volume.restrict D)) := by rfl
@[simp] theorem uniformPosDefField_iff {D : Set Euclid3}
    {M : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} :
    UniformPosDefField D M ↔
      AEStronglyMeasurable M (volume.restrict D) ∧
      (∀ᵐ x ∂volume.restrict D, (M x).IsSymm) ∧
      (∀ᵐ x ∂volume.restrict D, ∀ v : Euclid3, v ≠ 0 → 0 < ⟪matAct (M x) v, v⟫_ℝ) ∧
      MemLp M ∞ (volume.restrict D) ∧
      MemLp (fun x ↦ (M x)⁻¹) ∞ (volume.restrict D) := by exact Iff.rfl

section UniformPosDefAPI
variable {D : Set Euclid3} {M N : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}

theorem UniformPosDefField.aestronglyMeasurable (h : UniformPosDefField D M) :
    AEStronglyMeasurable M (volume.restrict D) := h.1
theorem UniformPosDefField.isSymm_ae (h : UniformPosDefField D M) :
    ∀ᵐ x ∂volume.restrict D, (M x).IsSymm := h.2.1
theorem UniformPosDefField.posDef_ae (h : UniformPosDefField D M) :
    ∀ᵐ x ∂volume.restrict D, ∀ v : Euclid3, v ≠ 0 → 0 < ⟪matAct (M x) v, v⟫_ℝ := h.2.2.1
theorem UniformPosDefField.matrixPosDef_ae (h : UniformPosDefField D M) :
    ∀ᵐ x ∂volume.restrict D, (M x).PosDef := by
  filter_upwards [h.isSymm_ae, h.posDef_ae] with x hS hp
  exact (matrix_posDef_iff_isSymm_and_inner_pos (M x)).mpr ⟨hS, hp⟩
theorem UniformPosDefField.memLp (h : UniformPosDefField D M) :
    MemLp M ∞ (volume.restrict D) := h.2.2.2.1
theorem UniformPosDefField.memLp_inv (h : UniformPosDefField D M) :
    MemLp (fun x ↦ (M x)⁻¹) ∞ (volume.restrict D) := h.2.2.2.2

/-- Uniform pointwise spectral coercivity and boundedness bounds for a `UniformPosDefField`. -/
theorem UniformPosDefField.exists_spectral_bounds (h : UniformPosDefField D M) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ x ∂volume.restrict D, ∀ v : Euclid3,
        c * ‖v‖ ^ 2 ≤ ⟪matAct (M x) v, v⟫_ℝ ∧ ‖matAct (M x) v‖ ≤ C * ‖v‖ := by
  set C : ℝ := max (eLpNormEssSup M (volume.restrict D)).toReal 1
  set K : ℝ := max (eLpNormEssSup (fun x ↦ (M x)⁻¹) (volume.restrict D)).toReal 1
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨K⁻¹, C, inv_pos.mpr hK_pos,
    (inv_le_one_of_one_le₀ (le_max_right _ _)).trans (le_max_right _ _), ?_⟩
  filter_upwards [h.matrixPosDef_ae, ae_norm_le_of_memLp_top h.memLp,
    ae_norm_le_of_memLp_top h.memLp_inv] with x hpd hMx hMinvx v
  refine ⟨?_, (norm_matAct_le (M x) v).trans
    (mul_le_mul_of_nonneg_right (hMx.trans (le_max_left _ _)) (norm_nonneg _))⟩
  have hinner_nn : 0 ≤ ⟪matAct (M x) v, v⟫_ℝ := by
    rw [matAct_eq_toEuclideanLin]
    simpa [RCLike.re_to_real] using
      ((isPositive_toEuclideanLin_iff_posSemidef (M x)).mpr hpd.posSemidef).2 v
  rw [inv_mul_le_iff₀ hK_pos]
  exact (norm_sq_le_norm_inv_mul_inner hpd v).trans
    (mul_le_mul_of_nonneg_right (hMinvx.trans (le_max_left _ _)) hinner_nn)

/-- Pointwise inversion preserves `UniformPosDefField`. -/
theorem UniformPosDefField.uniformPosDefField_inv (h : UniformPosDefField D M) :
    UniformPosDefField D (fun x ↦ (M x)⁻¹) := by
  have hpd_inv : ∀ᵐ x ∂volume.restrict D, (M x)⁻¹.PosDef := h.matrixPosDef_ae.mono fun _ hp ↦ hp.inv
  have hinv_inv : (fun x ↦ ((M x)⁻¹)⁻¹) =ᵐ[volume.restrict D] M := h.matrixPosDef_ae.mono fun x hp ↦
    Matrix.nonsing_inv_nonsing_inv (M x) (Matrix.isUnit_iff_isUnit_det _ |>.mp hp.isUnit)
  exact ⟨h.memLp_inv.aestronglyMeasurable,
    hpd_inv.mono fun _ hp ↦ ((matrix_posDef_iff_isSymm_and_inner_pos _).mp hp).1,
    hpd_inv.mono fun _ hp ↦ ((matrix_posDef_iff_isSymm_and_inner_pos _).mp hp).2,
    h.memLp_inv, h.memLp.ae_eq hinv_inv.symm⟩
/-- Uniform spectral coercivity and boundedness bounds for the pointwise inverse field $M^{-1}$. -/
theorem UniformPosDefField.exists_inv_spectral_bounds (h : UniformPosDefField D M) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ x ∂volume.restrict D, ∀ v : Euclid3,
        c * ‖v‖ ^ 2 ≤ ⟪matAct (M x)⁻¹ v, v⟫_ℝ ∧ ‖matAct (M x)⁻¹ v‖ ≤ C * ‖v‖ :=
  h.uniformPosDefField_inv.exists_spectral_bounds
theorem UniformPosDefField.sqrt_isSymm_ae (h : UniformPosDefField D M) :
    ∀ᵐ x ∂volume.restrict D, (symmPosDefSqrt (M x)).IsSymm :=
  h.matrixPosDef_ae.mono fun x _ ↦ symmPosDefSqrt_isSymm (M x)
theorem UniformPosDefField.sqrt_mul_sqrt_ae (h : UniformPosDefField D M) :
    ∀ᵐ x ∂volume.restrict D, symmPosDefSqrt (M x) * symmPosDefSqrt (M x) = M x :=
  h.matrixPosDef_ae.mono fun _ hpd ↦ symmPosDefSqrt_mul_self hpd.posSemidef
/-- The pointwise symmetric positive square root $x \mapsto M(x)^{1/2}$ of a `UniformPosDefField`
is again a `UniformPosDefField`, yielding $M^{\pm 1/2} \in L^\infty(D; \mathbb{R}^{3 \times 3})$. -/
theorem UniformPosDefField.uniformPosDefField_sqrt (h : UniformPosDefField D M) :
    UniformPosDefField D (fun x ↦ symmPosDefSqrt (M x)) := by
  have hmeas_sqrt : AEStronglyMeasurable (fun x ↦ symmPosDefSqrt (M x)) (volume.restrict D) :=
    (measurable_symmPosDefSqrt.comp_aemeasurable
      h.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hmem_sqrt : MemLp (fun x ↦ symmPosDefSqrt (M x)) ∞ (volume.restrict D) := by
    refine memLp_top_of_bound hmeas_sqrt (Real.sqrt (eLpNormEssSup M (volume.restrict D)).toReal) ?_
    filter_upwards [h.matrixPosDef_ae, ae_norm_le_of_memLp_top h.memLp] with x hpd hx
    rw [norm_symmPosDefSqrt hpd.posSemidef]; exact Real.sqrt_le_sqrt hx
  have hmem_invSqrt : MemLp (fun x ↦ (symmPosDefSqrt (M x))⁻¹) ∞ (volume.restrict D) := by
    have hmeas' : AEStronglyMeasurable (fun x ↦ symmPosDefSqrt (M x)⁻¹) (volume.restrict D) :=
      (measurable_symmPosDefSqrt.comp_aemeasurable
        h.memLp_inv.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    refine (memLp_top_of_bound hmeas'
      (Real.sqrt (eLpNormEssSup (fun x ↦ (M x)⁻¹) (volume.restrict D)).toReal) ?_).ae_eq
      (h.matrixPosDef_ae.mono fun _ hpd ↦ (symmPosDefSqrt_inv hpd).symm)
    filter_upwards [h.matrixPosDef_ae, ae_norm_le_of_memLp_top h.memLp_inv] with x hpd hx
    rw [norm_symmPosDefSqrt hpd.inv.posSemidef]; exact Real.sqrt_le_sqrt hx
  exact ⟨hmeas_sqrt, h.sqrt_isSymm_ae,
    h.matrixPosDef_ae.mono fun _ hpd ↦
      ((matrix_posDef_iff_isSymm_and_inner_pos _).mp (symmPosDefSqrt_posDef hpd)).2,
    hmem_sqrt, hmem_invSqrt⟩
/-- A constant positive-definite symmetric matrix defines a `UniformPosDefField` on any domain. -/
theorem uniformPosDefField_const (D : Set Euclid3) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.PosDef) : UniformPosDefField D (fun _ ↦ A) := by
  rcases (matrix_posDef_iff_isSymm_and_inner_pos A).mp hA with ⟨hS, hp⟩
  exact ⟨aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ hS,
    Eventually.of_forall fun _ ↦ hp, memLp_top_const A, memLp_top_const A⁻¹⟩

/-- Pointwise multiplication of two $L^\infty$ matrix fields stays in $L^\infty$. -/
theorem memLp_matrix_mul_top {μ : Measure Euclid3} (hM : MemLp M ∞ μ) (hN : MemLp N ∞ μ) :
    MemLp (fun x ↦ M x * N x) ∞ μ := by
  refine memLp_top_of_bound (hM.aestronglyMeasurable.mul hN.aestronglyMeasurable)
    ((eLpNormEssSup M μ).toReal * (eLpNormEssSup N μ).toReal) ?_
  filter_upwards [ae_norm_le_of_memLp_top hM, ae_norm_le_of_memLp_top hN] with x hxM hxN
  exact (Matrix.l2_opNorm_mul (M x) (N x)).trans
    (mul_le_mul hxM hxN (norm_nonneg _) ENNReal.toReal_nonneg)
/-- Pointwise action of an $L^\infty$ matrix field preserves $L^2(\mu; \mathbb{R}^3)$. -/
theorem memLp_matAct_of_memLp_top {μ : Measure Euclid3} {u : Euclid3 → Euclid3}
    (hM : MemLp M ∞ μ) (hu : MemLp u 2 μ) : MemLp (fun x ↦ matAct (M x) (u x)) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ matAct (M x) (u x)) μ :=
    (Matrix.continuous_uncurry_toEuclideanCLM.comp_aestronglyMeasurable
      (hM.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)).congr
      (Eventually.of_forall fun _ ↦ rfl)
  refine (hu.norm.const_mul (eLpNormEssSup M μ).toReal).mono' hmeas ?_
  filter_upwards [ae_norm_le_of_memLp_top hM] with x hx
  exact (norm_matAct_le (M x) (u x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
private lemma lp_norm_le_of_ae_norm_le {u v : Lp Euclid3 2 (volume.restrict D)} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ᵐ x ∂volume.restrict D, ‖v x‖ ≤ C * ‖u x‖) : ‖v‖ ≤ C * ‖u‖ := by
  have hle : eLpNorm (v : Euclid3 → Euclid3) 2 (volume.restrict D) ≤
      ENNReal.ofReal C * eLpNorm (u : Euclid3 → Euclid3) 2 (volume.restrict D) := by
    calc eLpNorm (v : Euclid3 → Euclid3) 2 (volume.restrict D)
        ≤ eLpNorm (C • (u : Euclid3 → Euclid3)) 2 (volume.restrict D) := by
          refine eLpNorm_mono_ae (Lp.aestronglyMeasurable v) ?_
          filter_upwards [h] with x hx
          simpa [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC] using hx
      _ = ENNReal.ofReal C * eLpNorm (u : Euclid3 → Euclid3) 2 (volume.restrict D) := by
          simpa [Real.eNorm_eq_ofReal hC] using
            eLpNorm_const_smul C (u : Euclid3 → Euclid3) 2 (volume.restrict D)
  rw [Lp.norm_def, Lp.norm_def]
  have hne := ENNReal.mul_ne_top (a := ENNReal.ofReal C) ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)
  exact (ENNReal.toReal_mono hne hle).trans_eq (by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC])
private def lpMulMatrixLin (hM : MemLp M ∞ (volume.restrict D)) :
    Lp Euclid3 2 (volume.restrict D) →ₗ[ℝ] Lp Euclid3 2 (volume.restrict D) where
  toFun u := (memLp_matAct_of_memLp_top hM (Lp.memLp u)).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(memLp_matAct_of_memLp_top hM (Lp.memLp (u + v))).coeFn_toLp,
      Lp.coeFn_add u v, Lp.coeFn_add ((memLp_matAct_of_memLp_top hM (Lp.memLp u)).toLp _)
        ((memLp_matAct_of_memLp_top hM (Lp.memLp v)).toLp _),
      (memLp_matAct_of_memLp_top hM (Lp.memLp u)).coeFn_toLp,
      (memLp_matAct_of_memLp_top hM (Lp.memLp v)).coeFn_toLp] with x h1 h2 h3 h4 h5
    rw [h1, h3, Pi.add_apply, h4, h5, h2, Pi.add_apply, matAct_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(memLp_matAct_of_memLp_top hM (Lp.memLp (c • u))).coeFn_toLp,
      Lp.coeFn_smul c u, Lp.coeFn_smul c ((memLp_matAct_of_memLp_top hM (Lp.memLp u)).toLp _),
      (memLp_matAct_of_memLp_top hM (Lp.memLp u)).coeFn_toLp] with x h1 h2 h3 h4
    simp only [RingHom.id_apply] at h3 ⊢
    rw [h1, h3, Pi.smul_apply, h4, h2, Pi.smul_apply, matAct_smul]

/-- Bounded $L^2$-multiplier operator $u \mapsto M u$ on $L^2(D; \mathbb{R}^3)$ for any
$M \in L^\infty(D; \mathbb{R}^{3 \times 3})$. -/
def lpMulMatrixL (hM : MemLp M ∞ (volume.restrict D)) :
    Lp Euclid3 2 (volume.restrict D) →L[ℝ] Lp Euclid3 2 (volume.restrict D) :=
  (lpMulMatrixLin hM).mkContinuous (eLpNormEssSup M (volume.restrict D)).toReal fun u ↦ by
    change ‖(memLp_matAct_of_memLp_top hM (Lp.memLp u)).toLp _‖ ≤ _
    refine lp_norm_le_of_ae_norm_le ENNReal.toReal_nonneg ?_
    filter_upwards [(memLp_matAct_of_memLp_top hM (Lp.memLp u)).coeFn_toLp,
      ae_norm_le_of_memLp_top hM] with x hx hMx
    rw [hx]
    exact (norm_matAct_le (M x) (u x)).trans (mul_le_mul_of_nonneg_right hMx (norm_nonneg _))
theorem lpMulMatrixL_apply_ae (hM : MemLp M ∞ (volume.restrict D))
    (u : Lp Euclid3 2 (volume.restrict D)) :
    ∀ᵐ x ∂volume.restrict D, (lpMulMatrixL hM u : Euclid3 → Euclid3) x = matAct (M x) (u x) :=
  (memLp_matAct_of_memLp_top hM (Lp.memLp u)).coeFn_toLp
theorem lpMulMatrixL_congr_ae (hM : MemLp M ∞ (volume.restrict D))
    (hN : MemLp N ∞ (volume.restrict D)) (heq : M =ᵐ[volume.restrict D] N) :
    lpMulMatrixL hM = lpMulMatrixL hN := by
  ext1 u; apply Lp.ext
  filter_upwards [lpMulMatrixL_apply_ae hM u, lpMulMatrixL_apply_ae hN u, heq] with x h1 h2 h3
  rw [h1, h2, h3]
theorem lpMulMatrixL_comp (hM : MemLp M ∞ (volume.restrict D))
    (hN : MemLp N ∞ (volume.restrict D))
    (hMN : MemLp (fun x ↦ M x * N x) ∞ (volume.restrict D)) :
    (lpMulMatrixL hM).comp (lpMulMatrixL hN) = lpMulMatrixL hMN := by
  ext1 u; apply Lp.ext
  filter_upwards [lpMulMatrixL_apply_ae hM (lpMulMatrixL hN u),
    lpMulMatrixL_apply_ae hN u, lpMulMatrixL_apply_ae hMN u] with x h1 h2 h3
  rw [ContinuousLinearMap.comp_apply, h1, h2, h3, matAct_mul]
theorem lpMulMatrixL_one (D : Set Euclid3) :
    lpMulMatrixL (D := D) (M := fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) (memLp_top_const 1) =
      ContinuousLinearMap.id ℝ (Lp Euclid3 2 (volume.restrict D)) := by
  ext1 u; apply Lp.ext
  filter_upwards [lpMulMatrixL_apply_ae (D := D) (memLp_top_const 1) u] with x hx
  simpa using hx
/-- Symmetry of `lpMulMatrixL` on $L^2(D; \mathbb{R}^3)$ for a.e. symmetric matrix fields. -/
theorem lpMulMatrixL_symm_inner (hM : MemLp M ∞ (volume.restrict D))
    (hSymm : ∀ᵐ x ∂volume.restrict D, (M x).IsSymm)
    (u v : Lp Euclid3 2 (volume.restrict D)) :
    ⟪lpMulMatrixL hM u, v⟫_ℝ = ⟪u, lpMulMatrixL hM v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [lpMulMatrixL_apply_ae hM u, lpMulMatrixL_apply_ae hM v, hSymm] with x hu hv hS
  rw [hu, hv, matAct_symm_inner hS]

/-- Continuous linear equivalence $u \mapsto M u$ on $L^2(D; \mathbb{R}^3)$ induced by a
`UniformPosDefField`. -/
def lpMulMatrixEquiv (hM : UniformPosDefField D M) :
    Lp Euclid3 2 (volume.restrict D) ≃L[ℝ] Lp Euclid3 2 (volume.restrict D) :=
  ContinuousLinearEquiv.equivOfInverse (lpMulMatrixL hM.memLp) (lpMulMatrixL hM.memLp_inv)
    (fun u ↦ by
      apply Lp.ext
      filter_upwards [lpMulMatrixL_apply_ae hM.memLp_inv (lpMulMatrixL hM.memLp u),
        lpMulMatrixL_apply_ae hM.memLp u, hM.matrixPosDef_ae] with x h1 h2 hpd
      rw [h1, h2, ← matAct_mul,
        Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hpd.isUnit), matAct_one])
    (fun u ↦ by
      apply Lp.ext
      filter_upwards [lpMulMatrixL_apply_ae hM.memLp (lpMulMatrixL hM.memLp_inv u),
        lpMulMatrixL_apply_ae hM.memLp_inv u, hM.matrixPosDef_ae] with x h1 h2 hpd
      rw [h1, h2, ← matAct_mul,
        Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hpd.isUnit), matAct_one])
@[simp] lemma lpMulMatrixEquiv_apply (hM : UniformPosDefField D M)
    (u : Lp Euclid3 2 (volume.restrict D)) :
    lpMulMatrixEquiv hM u = lpMulMatrixL hM.memLp u := by rfl
@[simp] lemma lpMulMatrixEquiv_symm_apply (hM : UniformPosDefField D M)
    (u : Lp Euclid3 2 (volume.restrict D)) :
    (lpMulMatrixEquiv hM).symm u = lpMulMatrixL hM.memLp_inv u := by rfl
/-- Factorization $\langle M u, u \rangle_{L^2} = \|M^{1/2} u\|_{L^2}^2$. -/
theorem lpMulMatrixL_inner_eq_norm_sqrt_sq (hM : UniformPosDefField D M)
    (u : Lp Euclid3 2 (volume.restrict D)) :
    ⟪lpMulMatrixL hM.memLp u, u⟫_ℝ = ‖lpMulMatrixL hM.uniformPosDefField_sqrt.memLp u‖ ^ 2 := by
  have hS := hM.uniformPosDefField_sqrt.memLp
  have hcomp : (lpMulMatrixL hS).comp (lpMulMatrixL hS) = lpMulMatrixL hM.memLp := by
    rw [lpMulMatrixL_comp hS hS (memLp_matrix_mul_top hS hS)]
    exact lpMulMatrixL_congr_ae _ hM.memLp hM.sqrt_mul_sqrt_ae
  rw [← real_inner_self_eq_norm_sq, lpMulMatrixL_symm_inner hS hM.sqrt_isSymm_ae,
    ← ContinuousLinearMap.comp_apply, hcomp, real_inner_comm]
/-- $L^2$-coercivity and boundedness for a `UniformPosDefField`. -/
theorem UniformPosDefField.exists_lp_coercive (hM : UniformPosDefField D M) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ u : Lp Euclid3 2 (volume.restrict D),
      c * ‖u‖ ^ 2 ≤ ⟪lpMulMatrixL hM.memLp u, u⟫_ℝ ∧
        ‖lpMulMatrixL hM.memLp u‖ ≤ C * ‖u‖ := by
  obtain ⟨c, C, hc, hcC, hbd⟩ := hM.exists_spectral_bounds
  refine ⟨c, C, hc, hcC, fun u ↦ ⟨?_, lp_norm_le_of_ae_norm_le (hc.le.trans hcC) <| by
    filter_upwards [hbd, lpMulMatrixL_apply_ae hM.memLp u] with x hx hu
    rw [hu]; exact (hx (u x)).2⟩⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner u u).const_mul c)
    (L2.integrable_inner (lpMulMatrixL hM.memLp u) u) ?_
  filter_upwards [hbd, lpMulMatrixL_apply_ae hM.memLp u] with x hx hu
  rw [hu, real_inner_self_eq_norm_sq]; exact (hx (u x)).1

end UniformPosDefAPI

end UniformPosDefFields

/-! ### 3. Standing Hypotheses: Geometry, Brake, Inputs, Conductivity, and Kinematics -/

section StandingHypotheses

/-- Every bounded Lipschitz domain in $\mathbb{R}^3$ has Lebesgue-null topological frontier. -/
theorem volume_frontier_eq_zero_of_isBoundedLipschitzDomain {D : Set Euclid3}
    (hD : IsBoundedLipschitzDomain D) : volume (frontier D) = 0 := by
  have hlt : μHE[2] (frontier D) < ⊤ := by
    have h := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hD
    simpa [TauCeti.PDE.euclideanSurfaceMeasure_apply D isClosed_frontier.measurableSet] using h
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 3]
  exact (Measure.euclideanHausdorffMeasure_zero_or_top (by decide : 2 < 3)
    (frontier D)).resolve_right hlt.ne

/-- Geometric standing hypothesis (a) (`\label{hyp:geometry}`) with rotation axis point $c$. -/
@[ext]
structure BrakeGeometry where
  /-- Outer bounded Lipschitz domain $\Omega \subset \mathbb{R}^3$. -/
  domain : Set Euclid3
  /-- Moving conducting disk domain $\Omega_{\mathrm d} \Subset \Omega$. -/
  disk : Set Euclid3
  /-- Conducting electromagnet domain $\Omega_{\mathrm{em}} \Subset \Omega$. -/
  electromagnet : Set Euclid3
  isBoundedLipschitz_domain : IsBoundedLipschitzDomain domain
  isBoundedLipschitz_disk : IsBoundedLipschitzDomain disk
  isBoundedLipschitz_electromagnet : IsBoundedLipschitzDomain electromagnet
  disjoint_disk_electromagnet : Disjoint disk electromagnet
  closure_disk_subset : closure disk ⊆ domain
  closure_electromagnet_subset : closure electromagnet ⊆ domain
  isConnected_nonconducting : IsConnected (domain \ closure (disk ∪ electromagnet))
  isBoundedLipschitz_nonconducting :
    IsBoundedLipschitzDomain (domain \ closure (disk ∪ electromagnet))
  /-- Fixed reference point $c$ on the rotation axis $\{c + s \bm e_x : s \in \mathbb{R}\}$. -/
  axisPoint : Euclid3

namespace BrakeGeometry

variable (g : BrakeGeometry)

/-- Total conducting region $\Omega_{\mathrm c} := \Omega_{\mathrm d} \cup \Omega_{\mathrm{em}}$.
-/
def conducting : Set Euclid3 := g.disk ∪ g.electromagnet
lemma conducting_def : g.conducting = g.disk ∪ g.electromagnet := by rfl
@[simp] lemma mem_conducting_iff {x : Euclid3} :
    x ∈ g.conducting ↔ x ∈ g.disk ∨ x ∈ g.electromagnet := by exact Iff.rfl

/-- Non-conducting region $\Omega_0 := \Omega \setminus \overline{\Omega_{\mathrm c}}$. -/
def nonconducting : Set Euclid3 := g.domain \ closure g.conducting
lemma nonconducting_def : g.nonconducting = g.domain \ closure g.conducting := by rfl
@[simp] lemma mem_nonconducting_iff {x : Euclid3} :
    x ∈ g.nonconducting ↔ x ∈ g.domain ∧ x ∉ closure g.conducting := by exact Iff.rfl

theorem isOpen_domain : IsOpen g.domain := g.isBoundedLipschitz_domain.isOpen
theorem isOpen_disk : IsOpen g.disk := g.isBoundedLipschitz_disk.isOpen
theorem isOpen_electromagnet : IsOpen g.electromagnet := g.isBoundedLipschitz_electromagnet.isOpen
theorem isOpen_conducting : IsOpen g.conducting := g.isOpen_disk.union g.isOpen_electromagnet
theorem isOpen_nonconducting : IsOpen g.nonconducting := g.isBoundedLipschitz_nonconducting.isOpen

theorem isBounded_domain : Bornology.IsBounded g.domain :=
  (isBoundedLipschitzDomain_iff.mp g.isBoundedLipschitz_domain).1
theorem isBounded_disk : Bornology.IsBounded g.disk :=
  (isBoundedLipschitzDomain_iff.mp g.isBoundedLipschitz_disk).1
theorem isBounded_electromagnet : Bornology.IsBounded g.electromagnet :=
  (isBoundedLipschitzDomain_iff.mp g.isBoundedLipschitz_electromagnet).1
theorem isBounded_conducting : Bornology.IsBounded g.conducting :=
  g.isBounded_disk.union g.isBounded_electromagnet
theorem isBounded_nonconducting : Bornology.IsBounded g.nonconducting :=
  (isBoundedLipschitzDomain_iff.mp g.isBoundedLipschitz_nonconducting).1

theorem measurableSet_domain : MeasurableSet g.domain := g.isOpen_domain.measurableSet
theorem measurableSet_disk : MeasurableSet g.disk := g.isOpen_disk.measurableSet
theorem measurableSet_electromagnet : MeasurableSet g.electromagnet :=
  g.isOpen_electromagnet.measurableSet
theorem measurableSet_conducting : MeasurableSet g.conducting := g.isOpen_conducting.measurableSet
theorem measurableSet_nonconducting : MeasurableSet g.nonconducting :=
  g.isOpen_nonconducting.measurableSet

theorem disk_subset_domain : g.disk ⊆ g.domain := subset_closure.trans g.closure_disk_subset
theorem electromagnet_subset_domain : g.electromagnet ⊆ g.domain :=
  subset_closure.trans g.closure_electromagnet_subset
theorem closure_conducting_subset : closure g.conducting ⊆ g.domain := by
  rw [conducting_def, closure_union]
  exact union_subset g.closure_disk_subset g.closure_electromagnet_subset
theorem conducting_subset_domain : g.conducting ⊆ g.domain :=
  subset_closure.trans g.closure_conducting_subset
theorem nonconducting_subset_domain : g.nonconducting ⊆ g.domain := sdiff_subset
theorem disjoint_conducting_nonconducting : Disjoint g.conducting g.nonconducting :=
  Set.disjoint_left.mpr fun _ hx h0 ↦ h0.2 (subset_closure hx)

/-- `Opens` wrapper for $\Omega$. -/
def domainOpens : Opens Euclid3 := ⟨g.domain, g.isOpen_domain⟩
/-- `Opens` wrapper for $\Omega_{\mathrm d}$. -/
def diskOpens : Opens Euclid3 := ⟨g.disk, g.isOpen_disk⟩
/-- `Opens` wrapper for $\Omega_{\mathrm{em}}$. -/
def electromagnetOpens : Opens Euclid3 := ⟨g.electromagnet, g.isOpen_electromagnet⟩
/-- `Opens` wrapper for $\Omega_{\mathrm c}$. -/
def conductingOpens : Opens Euclid3 := ⟨g.conducting, g.isOpen_conducting⟩
/-- `Opens` wrapper for $\Omega_0$. -/
def nonconductingOpens : Opens Euclid3 := ⟨g.nonconducting, g.isOpen_nonconducting⟩
@[simp] lemma coe_domainOpens : (g.domainOpens : Set Euclid3) = g.domain := by rfl
@[simp] lemma coe_diskOpens : (g.diskOpens : Set Euclid3) = g.disk := by rfl
@[simp] lemma coe_electromagnetOpens :
    (g.electromagnetOpens : Set Euclid3) = g.electromagnet := by rfl
@[simp] lemma coe_conductingOpens : (g.conductingOpens : Set Euclid3) = g.conducting := by rfl
@[simp] lemma coe_nonconductingOpens :
    (g.nonconductingOpens : Set Euclid3) = g.nonconducting := by rfl

/-- Lebesgue measure of $\partial\Omega_{\mathrm c}$ vanishes. -/
theorem volume_frontier_conducting_eq_zero : volume (frontier g.conducting) = 0 := by
  have hsub : frontier g.conducting ⊆ frontier g.disk ∪ frontier g.electromagnet :=
    (frontier_union_subset g.disk g.electromagnet).trans
      (union_subset_union inter_subset_left inter_subset_right)
  refine measure_mono_null hsub (le_antisymm ?_ bot_le)
  calc volume (frontier g.disk ∪ frontier g.electromagnet)
      ≤ volume (frontier g.disk) + volume (frontier g.electromagnet) := measure_union_le _ _
    _ = 0 := by
      rw [volume_frontier_eq_zero_of_isBoundedLipschitzDomain g.isBoundedLipschitz_disk,
        volume_frontier_eq_zero_of_isBoundedLipschitzDomain g.isBoundedLipschitz_electromagnet,
        add_zero]

/-- The interface $\Omega \setminus (\Omega_{\mathrm c} \cup \Omega_0)$ has Lebesgue measure $0$. -/
theorem volume_domain_sdiff_conducting_union_nonconducting_eq_zero :
    volume (g.domain \ (g.conducting ∪ g.nonconducting)) = 0 := by
  refine measure_mono_null ?_ g.volume_frontier_conducting_eq_zero
  intro x ⟨hxΩ, hxnot⟩
  have hcl : x ∈ closure g.conducting := by by_contra h; exact hxnot (Or.inr ⟨hxΩ, h⟩)
  exact ⟨hcl, by rw [g.isOpen_conducting.interior_eq]; exact fun hc ↦ hxnot (Or.inl hc)⟩

/-- Almost every point of $\Omega$ lies in either $\Omega_{\mathrm c}$ or $\Omega_0$. -/
theorem ae_mem_conducting_or_nonconducting :
    ∀ᵐ x ∂volume.restrict g.domain, x ∈ g.conducting ∨ x ∈ g.nonconducting := by
  rw [ae_iff, Measure.restrict_apply' g.measurableSet_domain]
  refine measure_mono_null ?_ g.volume_domain_sdiff_conducting_union_nonconducting_eq_zero
  intro x hx; exact ⟨hx.2, hx.1⟩

/-- Measure decomposition `volume.restrict Ω_c = volume.restrict Ω_d + volume.restrict Ω_em`. -/
theorem volume_restrict_conducting_eq_add :
    volume.restrict g.conducting = volume.restrict g.disk + volume.restrict g.electromagnet :=
  Measure.restrict_union g.disjoint_disk_electromagnet g.measurableSet_electromagnet

/-- Measure decomposition `volume.restrict Ω = volume.restrict Ω_c + volume.restrict Ω_0`. -/
theorem volume_restrict_domain_eq_add :
    volume.restrict g.domain = volume.restrict g.conducting + volume.restrict g.nonconducting := by
  have hae : (g.conducting ∪ g.nonconducting : Set Euclid3) =ᵐ[volume] g.domain :=
    ae_eq_set.mpr ⟨measure_mono_null (fun _ hx ↦
      absurd (union_subset g.conducting_subset_domain g.nonconducting_subset_domain hx.1) hx.2)
      measure_empty, g.volume_domain_sdiff_conducting_union_nonconducting_eq_zero⟩
  rw [← Measure.restrict_congr_set hae,
    Measure.restrict_union g.disjoint_conducting_nonconducting g.measurableSet_nonconducting]

/-- Relative position vector $\bm r(\xi) := \xi - c$ with respect to the rotation axis point $c$. -/
def diskPosition (ξ : Euclid3) : Euclid3 := ξ - g.axisPoint
lemma diskPosition_def (ξ : Euclid3) : g.diskPosition ξ = ξ - g.axisPoint := by rfl
@[simp] lemma diskPosition_apply (ξ : Euclid3) : g.diskPosition ξ = ξ - g.axisPoint := by rfl

/-- Spatial rigid-body velocity direction $\xi \mapsto \bm e_x \times \bm r(\xi)$. -/
def axisCrossPosition (ξ : Euclid3) : Euclid3 := vecCross unitAxisX (g.diskPosition ξ)
lemma axisCrossPosition_def (ξ : Euclid3) :
    g.axisCrossPosition ξ = vecCross unitAxisX (g.diskPosition ξ) := by rfl
@[simp] lemma axisCrossPosition_apply (ξ : Euclid3) :
    g.axisCrossPosition ξ = vecCross unitAxisX (g.diskPosition ξ) := by rfl
theorem continuous_axisCrossPosition : Continuous g.axisCrossPosition :=
  continuous_vecCross.comp (continuous_const.prodMk (continuous_id.sub continuous_const))

/-- Boundedness $\xi \mapsto \bm e_x \times \bm r(\xi) \in L^\infty(\Omega_{\mathrm d};
\mathbb{R}^3)$. -/
theorem memLp_axisCrossPosition_disk : MemLp g.axisCrossPosition ∞ (volume.restrict g.disk) := by
  obtain ⟨R, hR⟩ := g.isBounded_disk.subset_closedBall g.axisPoint
  refine memLp_top_of_bound g.continuous_axisCrossPosition.aestronglyMeasurable R ?_
  filter_upwards [ae_restrict_mem g.measurableSet_disk] with ξ hξ
  have hdist : ‖g.diskPosition ξ‖ ≤ R := by simpa [diskPosition_def, dist_eq_norm] using hR hξ
  calc ‖g.axisCrossPosition ξ‖ ≤ ‖unitAxisX‖ * ‖g.diskPosition ξ‖ := norm_vecCross_le _ _
    _ = ‖g.diskPosition ξ‖ := by rw [norm_unitAxisX, one_mul]
    _ ≤ R := hdist

end BrakeGeometry

/-- Coupled magneto-quasistatic--mechanical eddy current brake satisfying Standing Hypotheses
(a)--(f) (`\label{hyp:geometry}`--`\label{hyp:disk}`) with $m$ electromagnet windings. -/
@[ext]
structure EddyCurrentBrake (m : ℕ) where
  /-- Domain decomposition $(\Omega, \Omega_{\mathrm d}, \Omega_{\mathrm{em}}, c)$ (Hyp. (a)). -/
  geom : BrakeGeometry
  /-- Magnetic reluctivity tensor $\nu : \Omega \to \mathbb{R}^{3 \times 3}$ (Hyp. (b)). -/
  reluctivity : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ
  reluctivity_posDef : UniformPosDefField geom.domain reluctivity
  /-- Disk conductivity tensor $\sigma_{\mathrm d}$ (Hyp. (c)). -/
  diskConductivity : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ
  diskConductivity_posDef : UniformPosDefField geom.disk diskConductivity
  /-- Electromagnet conductivity tensor $\sigma_{\mathrm{em}}$ (Hyp. (c)). -/
  emConductivity : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ
  emConductivity_posDef : UniformPosDefField geom.electromagnet emConductivity
  /-- Boundary absorption coefficient $\zeta : \partial\Omega \to \mathbb{R}$ (Hyp. (d)). -/
  absorption : Euclid3 → ℝ
  absorption_lipschitz :
    ∃ ζ₀ : Euclid3 → ℝ,
      (∃ L : ℝ≥0, LipschitzOnWith L ζ₀ (frontier geom.domain)) ∧
      absorption =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure geom.domain] ζ₀
  absorption_nonneg : ∀ᵐ x ∂TauCeti.PDE.euclideanSurfaceMeasure geom.domain, 0 ≤ absorption x
  /-- Winding density $\chi : \Omega \to \mathbb{R}^{3 \times m}$ (Hyp. (e)). -/
  winding : Euclid3 → Matrix (Fin 3) (Fin m) ℝ
  winding_memLp : MemLp winding ∞ (volume.restrict geom.domain)
  winding_support : ∀ᵐ x ∂volume.restrict (geom.domain \ geom.electromagnet), winding x = 0
  /-- Moment of inertia $I_{\mathrm d} > 0$ of the rotating disk (Hyp. (f)). -/
  inertia : ℝ
  inertia_pos : 0 < inertia

/-- External actuation inputs $(i, M_{\mathrm{ext}})$ satisfying Standing Hypothesis (e)
(`\label{hyp:inputs}`). -/
@[ext]
structure BrakeInputs (m : ℕ) where
  /-- Injected coil current $i \in L^2_{\mathrm{loc}}(\mathbb{R}_{\ge 0}; \mathbb{R}^m)$. -/
  coilCurrent : ℝ → EuclideanSpace ℝ (Fin m)
  coilCurrent_locL2 : ∀ T : ℝ, 0 < T → MemLp coilCurrent 2 (volume.restrict (Set.Ioo 0 T))
  /-- Externally applied torque $M_{\mathrm{ext}} \in L^1_{\mathrm{loc}}(\mathbb{R}_{\ge 0})$. -/
  externalTorque : ℝ → ℝ
  externalTorque_locL1 : ∀ T : ℝ, 0 < T → IntegrableOn externalTorque (Set.Ioo 0 T) volume

namespace EddyCurrentBrake

variable {m : ℕ} (b : EddyCurrentBrake m)

/-- Combined conductivity $\sigma := \mathbb{1}_{\Omega_{\mathrm d}} \sigma_{\mathrm d} +
\mathbb{1}_{\Omega_{\mathrm{em}}} \sigma_{\mathrm{em}}$ (`\label{eq:sigma_on_omega_c}`). -/
def conductivity : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ :=
  b.geom.disk.indicator b.diskConductivity + b.geom.electromagnet.indicator b.emConductivity
lemma conductivity_def :
    b.conductivity = b.geom.disk.indicator b.diskConductivity +
      b.geom.electromagnet.indicator b.emConductivity := by rfl
theorem conductivity_apply_of_mem_disk {ξ : Euclid3} (hξ : ξ ∈ b.geom.disk) :
    b.conductivity ξ = b.diskConductivity ξ := by
  simp [conductivity_def, Set.indicator_of_mem hξ,
    Set.indicator_of_notMem (Set.disjoint_left.mp b.geom.disjoint_disk_electromagnet hξ)]
theorem conductivity_apply_of_mem_electromagnet {ξ : Euclid3} (hξ : ξ ∈ b.geom.electromagnet) :
    b.conductivity ξ = b.emConductivity ξ := by
  simp [conductivity_def, Set.indicator_of_mem hξ,
    Set.indicator_of_notMem (Set.disjoint_right.mp b.geom.disjoint_disk_electromagnet hξ)]
theorem conductivity_apply_of_notMem_conducting {ξ : Euclid3} (hξ : ξ ∉ b.geom.conducting) :
    b.conductivity ξ = 0 := by
  simp [conductivity_def, Set.indicator_of_notMem (fun h ↦ hξ (Or.inl h)),
    Set.indicator_of_notMem (fun h ↦ hξ (Or.inr h))]

/-- Pointwise inverse $\sigma^{-1} = \mathbb{1}_{\Omega_{\mathrm d}} \sigma_{\mathrm d}^{-1} +
\mathbb{1}_{\Omega_{\mathrm{em}}} \sigma_{\mathrm{em}}^{-1}$ on $\Omega_{\mathrm c}$. -/
theorem conductivity_inv_apply_of_mem_conducting {ξ : Euclid3} (hξ : ξ ∈ b.geom.conducting) :
    (b.conductivity ξ)⁻¹ =
      b.geom.disk.indicator (fun x ↦ (b.diskConductivity x)⁻¹) ξ +
        b.geom.electromagnet.indicator (fun x ↦ (b.emConductivity x)⁻¹) ξ := by
  rcases hξ with hd | hem
  · simp [b.conductivity_apply_of_mem_disk hd, Set.indicator_of_mem hd,
      Set.indicator_of_notMem (Set.disjoint_left.mp b.geom.disjoint_disk_electromagnet hd)]
  · simp [b.conductivity_apply_of_mem_electromagnet hem, Set.indicator_of_mem hem,
      Set.indicator_of_notMem (Set.disjoint_right.mp b.geom.disjoint_disk_electromagnet hem)]

theorem conductivity_ae_eq_disk :
    b.conductivity =ᵐ[volume.restrict b.geom.disk] b.diskConductivity :=
  (ae_restrict_mem b.geom.measurableSet_disk).mono fun _ hξ ↦ b.conductivity_apply_of_mem_disk hξ
theorem conductivity_ae_eq_electromagnet :
    b.conductivity =ᵐ[volume.restrict b.geom.electromagnet] b.emConductivity :=
  (ae_restrict_mem b.geom.measurableSet_electromagnet).mono fun _ hξ ↦
    b.conductivity_apply_of_mem_electromagnet hξ

/-- The combined conductivity $\sigma$ is a `UniformPosDefField` on $\Omega_{\mathrm c}$. -/
theorem conductivity_posDef : UniformPosDefField b.geom.conducting b.conductivity := by
  have hdec := b.geom.volume_restrict_conducting_eq_add
  have hd := b.conductivity_ae_eq_disk; have hem := b.conductivity_ae_eq_electromagnet
  have hmem : MemLp b.conductivity ∞ (volume.restrict b.geom.conducting) := hdec ▸
    memLp_top_add_measure (b.diskConductivity_posDef.memLp.ae_eq hd.symm)
      (b.emConductivity_posDef.memLp.ae_eq hem.symm)
  have hmem_inv : MemLp (fun x ↦ (b.conductivity x)⁻¹) ∞ (volume.restrict b.geom.conducting) :=
    hdec ▸ memLp_top_add_measure
      (b.diskConductivity_posDef.memLp_inv.ae_eq (hd.symm.mono fun _ hx ↦ congrArg Inv.inv hx))
      (b.emConductivity_posDef.memLp_inv.ae_eq (hem.symm.mono fun _ hx ↦ congrArg Inv.inv hx))
  refine ⟨hmem.aestronglyMeasurable, ?_, ?_, hmem, hmem_inv⟩
  · rw [hdec, ae_add_measure_iff]
    exact ⟨by filter_upwards [hd, b.diskConductivity_posDef.isSymm_ae] with _ hx hs; rwa [hx],
      by filter_upwards [hem, b.emConductivity_posDef.isSymm_ae] with _ hx hs; rwa [hx]⟩
  · rw [hdec, ae_add_measure_iff]
    exact ⟨by filter_upwards [hd, b.diskConductivity_posDef.posDef_ae] with _ hx hp; rwa [hx],
      by filter_upwards [hem, b.emConductivity_posDef.posDef_ae] with _ hx hp; rwa [hx]⟩

/-- Pointwise symmetric positive square root $\sigma^{1/2}$ on $\Omega_{\mathrm c}$. -/
def conductivitySqrt (ξ : Euclid3) : Matrix (Fin 3) (Fin 3) ℝ := symmPosDefSqrt (b.conductivity ξ)
lemma conductivitySqrt_def (ξ : Euclid3) :
    b.conductivitySqrt ξ = symmPosDefSqrt (b.conductivity ξ) := by rfl
/-- Pointwise inverse symmetric square root $\sigma^{-1/2} = (\sigma^{1/2})^{-1}$. -/
def conductivityInvSqrt (ξ : Euclid3) : Matrix (Fin 3) (Fin 3) ℝ := (b.conductivitySqrt ξ)⁻¹
lemma conductivityInvSqrt_def (ξ : Euclid3) :
    b.conductivityInvSqrt ξ = (b.conductivitySqrt ξ)⁻¹ := by rfl
/-- $\sigma^{1/2}$ is a `UniformPosDefField` on $\Omega_{\mathrm c}$ (hence $\sigma^{\pm 1/2} \in
L^\infty(\Omega_{\mathrm c}; \mathbb{R}^{3 \times 3})$). -/
theorem conductivitySqrt_posDef : UniformPosDefField b.geom.conducting b.conductivitySqrt :=
  b.conductivity_posDef.uniformPosDefField_sqrt
/-- $\sigma^{-1/2}$ is a `UniformPosDefField` on $\Omega_{\mathrm c}$. -/
theorem conductivityInvSqrt_posDef : UniformPosDefField b.geom.conducting b.conductivityInvSqrt :=
  b.conductivitySqrt_posDef.uniformPosDefField_inv
theorem conductivitySqrt_mul_self_ae :
    ∀ᵐ ξ ∂volume.restrict b.geom.conducting,
      b.conductivitySqrt ξ * b.conductivitySqrt ξ = b.conductivity ξ :=
  b.conductivity_posDef.sqrt_mul_sqrt_ae
theorem conductivityInvSqrt_mul_self_ae :
    ∀ᵐ ξ ∂volume.restrict b.geom.conducting,
      b.conductivityInvSqrt ξ * b.conductivityInvSqrt ξ = (b.conductivity ξ)⁻¹ :=
  b.conductivitySqrt_mul_self_ae.mono fun _ hξ ↦ by
    rw [conductivityInvSqrt_def, ← Matrix.mul_inv_rev, hξ]
theorem conductivitySqrt_apply_of_mem_disk {ξ : Euclid3} (hξ : ξ ∈ b.geom.disk) :
    b.conductivitySqrt ξ = symmPosDefSqrt (b.diskConductivity ξ) := by
  rw [conductivitySqrt_def, b.conductivity_apply_of_mem_disk hξ]
theorem conductivitySqrt_apply_of_mem_electromagnet {ξ : Euclid3} (hξ : ξ ∈ b.geom.electromagnet) :
    b.conductivitySqrt ξ = symmPosDefSqrt (b.emConductivity ξ) := by
  rw [conductivitySqrt_def, b.conductivity_apply_of_mem_electromagnet hξ]
theorem conductivityInvSqrt_apply_of_mem_disk {ξ : Euclid3} (hξ : ξ ∈ b.geom.disk) :
    b.conductivityInvSqrt ξ = (symmPosDefSqrt (b.diskConductivity ξ))⁻¹ := by
  rw [conductivityInvSqrt_def, b.conductivitySqrt_apply_of_mem_disk hξ]
theorem conductivityInvSqrt_apply_of_mem_electromagnet {ξ : Euclid3}
    (hξ : ξ ∈ b.geom.electromagnet) :
    b.conductivityInvSqrt ξ = (symmPosDefSqrt (b.emConductivity ξ))⁻¹ := by
  rw [conductivityInvSqrt_def, b.conductivitySqrt_apply_of_mem_electromagnet hξ]

/-- Boundary absorption coefficient $\zeta$ belongs to $L^\infty(\partial\Omega; \mathrm{d}S)$. -/
theorem absorption_memLp_top :
    MemLp b.absorption ∞ (TauCeti.PDE.euclideanSurfaceMeasure b.geom.domain) := by
  obtain ⟨ζ₀, ⟨_, hlip⟩, hae⟩ := b.absorption_lipschitz
  obtain ⟨R, hR⟩ := b.geom.isBounded_domain.subset_closedBall (0 : Euclid3)
  have hK : IsCompact (frontier b.geom.domain) :=
    (isCompact_closedBall (0 : Euclid3) R).of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (closure_minimal hR isClosed_closedBall))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hlip.continuousOn
  have hmeas₀ : AEStronglyMeasurable ζ₀ (TauCeti.PDE.euclideanSurfaceMeasure b.geom.domain) := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact hlip.continuousOn.aestronglyMeasurable isClosed_frontier.measurableSet
  refine (memLp_top_of_bound hmeas₀ (max C 0) ?_).ae_eq hae.symm
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
  exact (ae_restrict_mem isClosed_frontier.measurableSet).mono fun x hx ↦
    (hC x hx).trans (le_max_left _ _)

/-- Rigid-body velocity field $\bm v_L(\xi) := I_{\mathrm d}^{-1} L (\bm e_x \times \bm r(\xi))$
(`\label{eq:model_abbreviations}`). -/
def diskVelocity (L : ℝ) (ξ : Euclid3) : Euclid3 :=
  (b.inertia⁻¹ * L) • vecCross unitAxisX (b.geom.diskPosition ξ)
lemma diskVelocity_def (L : ℝ) (ξ : Euclid3) :
    b.diskVelocity L ξ = (b.inertia⁻¹ * L) • vecCross unitAxisX (b.geom.diskPosition ξ) := by rfl
@[simp] lemma diskVelocity_apply (L : ℝ) (ξ : Euclid3) :
    b.diskVelocity L ξ = (b.inertia⁻¹ * L) • vecCross unitAxisX (b.geom.diskPosition ξ) := by rfl
theorem diskVelocity_zero (ξ : Euclid3) : b.diskVelocity 0 ξ = 0 := by simp
theorem memLp_diskVelocity_disk (L : ℝ) :
    MemLp (b.diskVelocity L) ∞ (volume.restrict b.geom.disk) :=
  b.geom.memLp_axisCrossPosition_disk.const_smul (b.inertia⁻¹ * L)

/-- Uniform pointwise bound $\|\bm v_L(\xi)\| \le C |L|$ on $\Omega_{\mathrm d}$. -/
theorem exists_diskVelocity_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (ξ : Euclid3), ξ ∈ b.geom.disk →
      ‖b.diskVelocity L ξ‖ ≤ C * |L| := by
  obtain ⟨R, hR⟩ := b.geom.isBounded_disk.subset_closedBall b.geom.axisPoint
  refine ⟨b.inertia⁻¹ * (max R 0 + 1), mul_pos (inv_pos.mpr b.inertia_pos) (by positivity),
    fun L ξ hξ ↦ ?_⟩
  have hdist : ‖b.geom.diskPosition ξ‖ ≤ R := by
    simpa [BrakeGeometry.diskPosition_def, dist_eq_norm] using hR hξ
  have hcross : ‖vecCross unitAxisX (b.geom.diskPosition ξ)‖ ≤ max R 0 + 1 :=
    (norm_vecCross_le _ _).trans <| by
      rw [norm_unitAxisX, one_mul]; exact hdist.trans ((le_max_left _ _).trans (by linarith))
  rw [diskVelocity_apply, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr b.inertia_pos)]
  calc b.inertia⁻¹ * |L| * ‖vecCross unitAxisX (b.geom.diskPosition ξ)‖
      ≤ b.inertia⁻¹ * |L| * (max R 0 + 1) :=
        mul_le_mul_of_nonneg_left hcross (mul_nonneg (inv_pos.mpr b.inertia_pos).le (abs_nonneg _))
    _ = b.inertia⁻¹ * (max R 0 + 1) * |L| := by ring

/-- Pointwise Lorentz scalar triple product cancellation identity:
$I_{\mathrm d}^{-1} L \langle \bm e_x, \bm r(\xi) \times (\bm J \times \bm B) \rangle =
-\langle \bm v_L(\xi) \times \bm B, \bm J \rangle$. -/
theorem lorentz_torque_cancellation (L : ℝ) (ξ J B : Euclid3) :
    b.inertia⁻¹ * L * ⟪unitAxisX, vecCross (b.geom.diskPosition ξ) (vecCross J B)⟫_ℝ =
      -⟪vecCross (b.diskVelocity L ξ) B, J⟫_ℝ := by
  rw [vecCross_triple_inner, diskVelocity_apply, vecCross_smul_left, real_inner_smul_left]; ring

end EddyCurrentBrake

end StandingHypotheses

/-! ### 4. Concrete Three-Dimensional Witness (`twoBallBrake`) -/

section ConcreteWitness

/-- Outer domain $B(0, 10) \subset \mathbb{R}^3$ of the two-ball witness. -/
def twoBallDomain : Set Euclid3 := Metric.ball (0 : Euclid3) 10
/-- Center $(-3, 0, 0)$ of the conducting disk ball in the two-ball witness. -/
def twoBallDiskCenter : Euclid3 := WithLp.toLp 2 ![-3, 0, 0]
/-- Center $(3, 0, 0)$ of the conducting electromagnet ball in the two-ball witness. -/
def twoBallEmCenter : Euclid3 := WithLp.toLp 2 ![3, 0, 0]
/-- Conducting disk ball $B((-3, 0, 0), 1)$ of the two-ball witness. -/
def twoBallDisk : Set Euclid3 := Metric.ball twoBallDiskCenter 1
/-- Conducting electromagnet ball $B((3, 0, 0), 1)$ of the two-ball witness. -/
def twoBallElectromagnet : Set Euclid3 := Metric.ball twoBallEmCenter 1

private lemma norm_le_dist_add_norm (x c : Euclid3) : ‖x‖ ≤ dist x c + ‖c‖ := by
  simpa [dist_eq_norm] using norm_add_le (x - c) c
private lemma norm_twoBallDiskCenter : ‖twoBallDiskCenter‖ = 3 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]; norm_num [twoBallDiskCenter]
private lemma norm_twoBallEmCenter : ‖twoBallEmCenter‖ = 3 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]; norm_num [twoBallEmCenter]
private lemma dist_twoBall_centers : dist twoBallDiskCenter twoBallEmCenter = 6 := by
  rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 6),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num [twoBallDiskCenter, twoBallEmCenter]
private lemma twoBall_nonconducting_eq :
    twoBallDomain \ closure (twoBallDisk ∪ twoBallElectromagnet) =
      (twoBallDomain ∩ (closedBall twoBallDiskCenter 1)ᶜ) ∩ (closedBall twoBallEmCenter 1)ᶜ := by
  rw [closure_union, twoBallDisk, twoBallElectromagnet,
    closure_ball _ one_ne_zero, closure_ball _ one_ne_zero]; ext x; simp [and_assoc]

private lemma isConnected_halfBall_sdiff_ball {c : Euclid3} {s : ℝ} (hs : |s| = 1)
    (hc_norm : ‖c‖ = 3) (hc0 : s * c 0 = -3) :
    IsConnected {x : Euclid3 | x ∈ twoBallDomain ∧ s * x 0 < 1 ∧ 1 < dist x c} := by
  set S : Set Euclid3 := {x : Euclid3 | x ∈ twoBallDomain ∧ s * x 0 < 1 ∧ 1 < dist x c}
  have hrank : 1 < Module.rank ℝ Euclid3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have hsphere_sub : sphere c 2 ⊆ S := fun q hq ↦ by
    rw [mem_sphere] at hq
    have hq_norm : ‖q‖ ≤ 5 := by linarith [norm_le_dist_add_norm q c]
    have h1 : |s * (q - c) 0| ≤ 2 := by
      rw [abs_mul, hs, one_mul]
      exact (PiLp.norm_apply_le (q - c) 0).trans (by rw [← dist_eq_norm]; linarith)
    have hsub : s * q 0 = s * c 0 + s * (q - c) 0 := by simp [PiLp.sub_apply]; ring
    exact ⟨mem_ball_zero_iff.mpr (by linarith), by linarith [(abs_le.mp h1).2], by linarith⟩
  have hq₀ : c + (2 : ℝ) • unitAxisX ∈ sphere c 2 := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_unitAxisX]; norm_num
  refine IsPathConnected.isConnected ⟨c + (2 : ℝ) • unitAxisX, hsphere_sub hq₀, fun x hx ↦ ?_⟩
  set r : ℝ := dist x c; have hr : 1 < r := hx.2.2; have hr_pos : 0 < r := zero_lt_one.trans hr
  set p : Euclid3 := c + (2 / r) • (x - c)
  have hp_sph : p ∈ sphere c 2 := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), ← dist_eq_norm]; exact div_mul_cancel₀ 2 hr_pos.ne'
  have hp_S : p ∈ S := hsphere_sub hp_sph
  have hjoin_xp : JoinedIn S x p := by
    refine ⟨⟨⟨fun t ↦ (1 - (t : ℝ)) • x + (t : ℝ) • p, by fun_prop⟩, by simp, by simp⟩,
      fun t ↦ ?_⟩
    change (1 - (t : ℝ)) • x + (t : ℝ) • p ∈ S
    set u : ℝ := (t : ℝ)
    have hu0 : 0 ≤ u := t.2.1; have h1u : 0 ≤ 1 - u := sub_nonneg.mpr t.2.2
    refine ⟨(convex_ball (0 : Euclid3) 10) hx.1 hp_S.1 h1u hu0 (sub_add_cancel 1 u), ?_, ?_⟩
    · rw [show s * ((1 - u) • x + u • p) 0 = (1 - u) * (s * x 0) + u * (s * p 0) by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring]
      rcases eq_or_lt_of_le hu0 with hu0' | hu0'
      · rw [← hu0']; linarith [hx.2.1]
      · linarith [mul_le_mul_of_nonneg_left hx.2.1.le h1u, mul_lt_mul_of_pos_left hp_S.2.1 hu0']
    · have heq : (1 - u) • x + u • p - c = ((1 - u) + u * (2 / r)) • (x - c) := by
        simp only [p]; module
      rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm,
        show ((1 - u) + u * (2 / r)) * r = (1 - u) * r + 2 * u by
          rw [add_mul, mul_assoc, div_mul_cancel₀ 2 hr_pos.ne']; ring]
      rcases eq_or_lt_of_le hu0 with hu0' | hu0'
      · rw [← hu0']; linarith
      · linarith [mul_le_mul_of_nonneg_left hr.le h1u]
  exact (hjoin_xp.trans
    (((isPathConnected_sphere hrank c (by norm_num : (0 : ℝ) ≤ 2)).joinedIn p hp_sph _ hq₀).mono
      hsphere_sub)).symm

private lemma isConnected_twoBall_nonconducting :
    IsConnected (twoBallDomain \ closure (twoBallDisk ∪ twoBallElectromagnet)) := by
  rw [twoBall_nonconducting_eq]
  set S_L : Set Euclid3 :=
    {x | x ∈ twoBallDomain ∧ (1 : ℝ) * x 0 < 1 ∧ 1 < dist x twoBallDiskCenter}
  set S_R : Set Euclid3 := {x | x ∈ twoBallDomain ∧ (-1 : ℝ) * x 0 < 1 ∧ 1 < dist x twoBallEmCenter}
  have hCL : IsConnected S_L := isConnected_halfBall_sdiff_ball (by norm_num)
    norm_twoBallDiskCenter (by simp [twoBallDiskCenter])
  have hCR : IsConnected S_R := isConnected_halfBall_sdiff_ball (by norm_num)
    norm_twoBallEmCenter (by simp [twoBallEmCenter])
  have h0L : (0 : Euclid3) ∈ S_L :=
    ⟨mem_ball_self (by norm_num), by simp, by rw [dist_zero_left, norm_twoBallDiskCenter]; norm_num⟩
  have h0R : (0 : Euclid3) ∈ S_R :=
    ⟨mem_ball_self (by norm_num), by simp, by rw [dist_zero_left, norm_twoBallEmCenter]; norm_num⟩
  have hEq : (twoBallDomain ∩ (closedBall twoBallDiskCenter 1)ᶜ) ∩ (closedBall twoBallEmCenter 1)ᶜ =
      S_L ∪ S_R := by
    ext x; simp only [mem_inter_iff, mem_compl_iff, mem_closedBall, not_le, mem_union, S_L, S_R,
      mem_ofPred_eq]
    refine ⟨fun ⟨⟨hd, h1⟩, h2⟩ ↦ if hx0 : x 0 < 1 then Or.inl ⟨hd, by linarith, h1⟩ else
      Or.inr ⟨hd, by linarith, h2⟩, ?_⟩
    rintro (⟨hd, hx0, h1⟩ | ⟨hd, hx0, h2⟩)
    · have hle : |x 0 - 3| ≤ dist x twoBallEmCenter := by
        simpa [dist_eq_norm, PiLp.sub_apply, twoBallEmCenter] using
          PiLp.norm_apply_le (x - twoBallEmCenter) 0
      exact ⟨⟨hd, h1⟩, by linarith [(abs_le.mp hle).1, (abs_le.mp hle).2]⟩
    · have hle : |x 0 + 3| ≤ dist x twoBallDiskCenter := by
        simpa [dist_eq_norm, PiLp.sub_apply, twoBallDiskCenter, sub_neg_eq_add] using
          PiLp.norm_apply_le (x - twoBallDiskCenter) 0
      exact ⟨⟨hd, by linarith [(abs_le.mp hle).1, (abs_le.mp hle).2]⟩, h2⟩
  rw [hEq]; exact hCL.union ⟨0, h0L, h0R⟩ hCR
private lemma mem_frontier_inter_left {U V : Set Euclid3} (hU : IsOpen U) (hV : IsOpen V)
    (hfrUV : frontier U ⊆ V) {x : Euclid3} (hx : x ∈ frontier U) : x ∈ frontier (U ∩ V) := by
  refine ⟨mem_closure_iff_nhds.mpr fun t ht ↦ ?_,
    fun h ↦ hx.2 (by rw [hU.interior_eq]; exact (interior_subset h).1)⟩
  obtain ⟨y, hy⟩ :=
    (mem_closure_iff_nhds.mp hx.1) (t ∩ V) (Filter.inter_mem ht (hV.mem_nhds (hfrUV hx)))
  exact ⟨y, hy.1.1, hy.2, hy.1.2⟩
private lemma frontier_inter_eq_of_open {U V : Set Euclid3} (hU : IsOpen U) (hV : IsOpen V)
    (hfrUV : frontier U ⊆ V) (hfrVU : frontier V ⊆ U) :
    frontier (U ∩ V) = frontier U ∪ frontier V := by
  ext x; refine ⟨fun hx ↦ (frontier_inter_subset U V hx).imp And.left And.right, fun hx ↦ ?_⟩
  rcases hx with hx | hx
  · exact mem_frontier_inter_left hU hV hfrUV hx
  · rw [inter_comm]; exact mem_frontier_inter_left hV hU hfrVU hx
private lemma matchesCylinder_shrink_congr {r₀ M r₀' M' : ℝ} {Ω₁ Ω₂ : Set Euclid3}
    {C : BoundaryGraphChart 3} (hmatch : C.MatchesCylinder r₀ M Ω₁)
    (hr : r₀' ≤ r₀) (hMr : (2 * M' + 2) * r₀' ≤ (2 * M + 2) * r₀)
    (hΩ : ∀ y ∈ boundaryCylinder 3 r₀' M', C.fromCoord y ∈ Ω₁ ↔ C.fromCoord y ∈ Ω₂)
    (hfr : ∀ y ∈ boundaryCylinder 3 r₀' M',
      C.fromCoord y ∈ frontier Ω₁ ↔ C.fromCoord y ∈ frontier Ω₂) :
    C.MatchesCylinder r₀' M' Ω₂ := by
  have hsub : boundaryCylinder 3 r₀' M' ⊆ boundaryCylinder 3 r₀ M := fun y hy ↦
    mem_boundaryCylinder.mpr
      ⟨(mem_boundaryCylinder.mp hy).1.trans_le hr, (mem_boundaryCylinder.mp hy).2.trans_le hMr⟩
  have htr : ∀ {A₁ A₂ : Set Euclid3} {P : Euclid3 → Prop},
      C.toCoord '' A₁ ∩ boundaryCylinder 3 r₀ M = {y | y ∈ boundaryCylinder 3 r₀ M ∧ P y} →
      (∀ y ∈ boundaryCylinder 3 r₀' M', C.fromCoord y ∈ A₁ ↔ C.fromCoord y ∈ A₂) →
      C.toCoord '' A₂ ∩ boundaryCylinder 3 r₀' M' = {y | y ∈ boundaryCylinder 3 r₀' M' ∧ P y} := by
    intro A₁ A₂ P hEq hiff; ext y; have hy0 := Set.ext_iff.mp hEq y
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq] at hy0 ⊢
    exact ⟨fun ⟨h, hy⟩ ↦ ⟨hy, (hy0.mp ⟨(hiff y hy).mpr h, hsub hy⟩).2⟩,
      fun ⟨hy, hp⟩ ↦ ⟨(hiff y hy).mp (hy0.mpr ⟨hsub hy, hp⟩).1, hy⟩⟩
  rcases BoundaryGraphChart.matchesCylinder_iff.mp hmatch with ⟨h1, h2⟩
  exact BoundaryGraphChart.matchesCylinder_iff.mpr ⟨htr h1 hΩ, htr h2 hfr⟩
private lemma mem_boundaryCylinder3_norm_lt {r₀ M : ℝ} {y : Euclid3}
    (hy : y ∈ boundaryCylinder 3 r₀ M) : ‖y‖ < (2 * M + 3) * r₀ := by
  have hsq := norm_sq_euclideanSplitJoin (by omega : 0 < 3) (tangentialCoord y) (verticalCoord y)
  rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
  obtain ⟨ht, hv⟩ := mem_boundaryCylinder.mp hy
  have hr₀_pos : 0 < r₀ := (norm_nonneg _).trans_lt ht
  have hM_pos : 0 < (2 * M + 2) * r₀ := (abs_nonneg _).trans_lt hv
  have h1 : ‖tangentialCoord y‖ ^ 2 < r₀ ^ 2 := pow_lt_pow_left₀ ht (norm_nonneg _) two_ne_zero
  have h2 : verticalCoord y ^ 2 < ((2 * M + 2) * r₀) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hv (abs_nonneg _) two_ne_zero
  nlinarith [norm_nonneg y]
private lemma hasLipschitzBoundary_inter {U V : Set Euclid3} {r₁ M₁ r₂ M₂ δ : ℝ}
    (hU : HasLipschitzBoundary r₁ M₁ U) (hV : HasLipschitzBoundary r₂ M₂ V) (hδ : 0 < δ)
    (hUV : ∀ z ∈ frontier U, ball z δ ⊆ V) (hVU : ∀ z ∈ frontier V, ball z δ ⊆ U) :
    ∃ r₀ M : ℝ, HasLipschitzBoundary r₀ M (U ∩ V) := by
  rcases hasLipschitzBoundary_iff.mp hU with ⟨_, hr₁, hM₁, hopenU, hcU⟩
  rcases hasLipschitzBoundary_iff.mp hV with ⟨_, hr₂, hM₂, hopenV, hcV⟩
  have hfr : frontier (U ∩ V) = frontier U ∪ frontier V :=
    frontier_inter_eq_of_open hopenU hopenV
      (fun z hz ↦ hUV z hz (mem_ball_self hδ)) (fun z hz ↦ hVU z hz (mem_ball_self hδ))
  let M : ℝ := max M₁ M₂; have hM_pos : 0 < M := lt_of_lt_of_le hM₁ (le_max_left _ _)
  let s₁ : ℝ := min r₁ ((2 * M₁ + 2) * r₁ / (2 * M + 2))
  let s₂ : ℝ := min r₂ ((2 * M₂ + 2) * r₂ / (2 * M + 2))
  let r₀ : ℝ := min (min s₁ s₂) (δ / (2 * M + 3))
  have hr₀_pos : 0 < r₀ := lt_min (lt_min (lt_min hr₁ (by positivity))
    (lt_min hr₂ (by positivity))) (div_pos hδ (by positivity))
  have hdist : ∀ (C : BoundaryGraphChart 3) (y : Euclid3),
      y ∈ boundaryCylinder 3 r₀ M → dist (C.fromCoord y) C.center < δ := fun C y hy ↦ by
    rw [dist_eq_norm, BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left,
      C.rotation.symm.norm_map]
    exact (mem_boundaryCylinder3_norm_lt hy).trans_le
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
        (le_of_eq (mul_div_cancel₀ δ (by positivity))))
  have hstep : ∀ {A B : Set Euclid3} {rA MA : ℝ} (_ : IsOpen B)
      (_ : frontier (A ∩ B) = frontier A ∪ frontier B) (_ : ∀ z ∈ frontier A, ball z δ ⊆ B)
      (_ : MA ≤ M) (_ : r₀ ≤ rA) (_ : (2 * M + 2) * r₀ ≤ (2 * MA + 2) * rA)
      {z : Euclid3} (_ : z ∈ frontier A) {C : BoundaryGraphChart 3},
      C.center = z → C.profile 0 = 0 → (∀ a b, |C.profile a - C.profile b| ≤ MA * ‖a - b‖) →
      C.MatchesCylinder rA MA A →
      ∃ C' : BoundaryGraphChart 3, C'.center = z ∧ C'.profile 0 = 0 ∧
        (∀ a b, |C'.profile a - C'.profile b| ≤ M * ‖a - b‖) ∧
        C'.MatchesCylinder r₀ M (A ∩ B) := by
    intro A B rA MA hopenB hfrAB hAB hMA hrA hMrA z hz C hcent h0 hlip hmatch
    refine ⟨C, hcent, h0, fun a b ↦ (hlip a b).trans
        (mul_le_mul_of_nonneg_right hMA (norm_nonneg _)),
      matchesCylinder_shrink_congr hmatch hrA hMrA
        (fun y hy ↦ ⟨fun h ↦ ⟨h, hAB z hz (hcent ▸ hdist C y hy)⟩, And.left⟩) (fun y hy ↦ ?_)⟩
    have hyB : C.fromCoord y ∈ B := hAB z hz (hcent ▸ hdist C y hy)
    rw [hfrAB]; exact ⟨Or.inl, fun h ↦ h.resolve_right fun hf ↦ hf.2 (by rwa [hopenB.interior_eq])⟩
  refine ⟨r₀, M, hasLipschitzBoundary_iff.mpr
    ⟨by omega, hr₀_pos, hM_pos, hopenU.inter hopenV, fun z hz ↦ ?_⟩⟩
  have hle₁ : r₀ ≤ s₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₂ : r₀ ≤ s₂ := (min_le_left _ _).trans (min_le_right _ _)
  rcases hfr ▸ hz with hzU | hzV
  · obtain ⟨C, hcent, h0, hlip, hmatch⟩ := hcU z hzU
    exact hstep hopenV hfr hUV (le_max_left _ _) (hle₁.trans (min_le_left _ _))
      ((le_div_iff₀' (by positivity)).mp (hle₁.trans (min_le_right _ _))) hzU hcent h0 hlip hmatch
  · obtain ⟨C, hcent, h0, hlip, hmatch⟩ := hcV z hzV; rw [inter_comm]
    exact hstep hopenU (by rw [inter_comm, hfr, union_comm]) hVU (le_max_right _ _)
      (hle₂.trans (min_le_left _ _))
      ((le_div_iff₀' (by positivity)).mp (hle₂.trans (min_le_right _ _))) hzV hcent h0 hlip hmatch
private lemma exists_hasLipschitzBoundary_compl_closedBall3 (x₀ : Euclid3) {R : ℝ} (hR : 0 < R) :
    ∃ r₀ M : ℝ, HasLipschitzBoundary r₀ M (closedBall x₀ R)ᶜ := by
  obtain ⟨r₀, M, hck⟩ :=
    exists_hasCkHolderBoundary_ball3 (k := 1) (γ := 0) le_rfl le_rfl zero_le_one hR x₀
  rcases hasLipschitzBoundary_iff.mp hck.hasLipschitzBoundary with ⟨_, hr₀, hM, _, hcharts⟩
  have hfr_eq : frontier (closedBall x₀ R)ᶜ = frontier (ball x₀ R) := by
    rw [frontier_compl, frontier_closedBall x₀ hR.ne', frontier_ball x₀ hR.ne']
  refine ⟨r₀, M, hasLipschitzBoundary_iff.mpr
    ⟨by omega, hr₀, hM, isClosed_closedBall.isOpen_compl, fun z hz ↦ ?_⟩⟩
  obtain ⟨C, hcent, h0, hlip, hmatch⟩ := hcharts z (hfr_eq ▸ hz)
  let C' : BoundaryGraphChart 3 :=
    { center := C.center, rotation := C.rotation.trans (LinearIsometryEquiv.neg ℝ),
      profile := fun y' ↦ -C.profile (-y') }
  have hfrom : ∀ y : Euclid3, C'.fromCoord y = C.fromCoord (-y) := fun y ↦ by
    simp [C', BoundaryGraphChart.fromCoord_apply]
  have htan_neg : ∀ y : Euclid3, tangentialCoord (-y) = -tangentialCoord y := fun y ↦ by
    ext i; simp [tangentialCoord_apply]
  have hvis_neg : ∀ y : Euclid3, verticalCoord (-y) = -verticalCoord y := fun y ↦ by simp
  have hcyl_neg : ∀ y : Euclid3, -y ∈ boundaryCylinder 3 r₀ M ↔ y ∈ boundaryCylinder 3 r₀ M :=
    fun y ↦ by simp [mem_boundaryCylinder, htan_neg]
  refine ⟨C', hcent, by simp [C', h0], fun a b ↦ ?_, ?_⟩
  · simpa only [C', show |-C.profile (-a) - -C.profile (-b)| = |C.profile (-b) - C.profile (-a)|
      by congr 1; ring, show ‖-b - -a‖ = ‖a - b‖ by congr 1; abel] using hlip (-b) (-a)
  · rcases BoundaryGraphChart.matchesCylinder_iff.mp hmatch with ⟨h1, h2⟩
    have hm1 : ∀ y ∈ boundaryCylinder 3 r₀ M,
        C.fromCoord y ∈ ball x₀ R ↔ C.profile (tangentialCoord y) < verticalCoord y := fun y hy ↦ by
      simpa only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, hy, and_true, true_and] using
        Set.ext_iff.mp h1 y
    have hm2 : ∀ y ∈ boundaryCylinder 3 r₀ M,
        C.fromCoord y ∈ frontier (ball x₀ R) ↔ verticalCoord y = C.profile (tangentialCoord y) :=
      fun y hy ↦ by
      simpa only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, hy, and_true, true_and] using
        Set.ext_iff.mp h2 y
    rw [BoundaryGraphChart.matchesCylinder_iff, hfr_eq]
    refine ⟨?_, ?_⟩ <;> ext y <;>
      simp only [mem_inter_iff, C'.mem_image_toCoord, mem_ofPred_eq, hfrom]
    · refine ⟨fun ⟨hc, hy⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hlt⟩ ↦ ⟨?_, hy⟩⟩
      · have hny := (hcyl_neg y).mpr hy
        have hlt' : verticalCoord (-y) < C.profile (tangentialCoord (-y)) :=
          lt_of_le_of_ne (not_lt.mp ((hm1 (-y) hny).not.mp fun hb ↦ hc (ball_subset_closedBall hb)))
            ((hm2 (-y) hny).not.mp (by
              rw [frontier_ball x₀ hR.ne']; exact fun hs ↦ hc (sphere_subset_closedBall hs)))
        rw [hvis_neg, htan_neg] at hlt'; dsimp [C']; linarith
      · have hny := (hcyl_neg y).mpr hy
        have hlt' : verticalCoord (-y) < C.profile (tangentialCoord (-y)) := by
          rw [hvis_neg, htan_neg]; dsimp [C'] at hlt; linarith
        intro hcb; rcases eq_or_lt_of_le (mem_closedBall.mp hcb) with heq | hlt_b
        · linarith [(hm2 (-y) hny).mp (by rw [frontier_ball x₀ hR.ne']; exact mem_sphere.mpr heq)]
        · linarith [(hm1 (-y) hny).mp hlt_b]
    · refine ⟨fun ⟨hf, hy⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, heq⟩ ↦ ⟨?_, hy⟩⟩
      · have h := (hm2 (-y) ((hcyl_neg y).mpr hy)).mp hf
        rw [hvis_neg, htan_neg] at h; dsimp [C']; linarith
      · refine (hm2 (-y) ((hcyl_neg y).mpr hy)).mpr ?_
        rw [hvis_neg, htan_neg]; dsimp [C'] at heq; linarith

private lemma isBoundedLipschitz_twoBall_nonconducting :
    IsBoundedLipschitzDomain (twoBallDomain \ closure (twoBallDisk ∪ twoBallElectromagnet)) := by
  rw [twoBall_nonconducting_eq]
  obtain ⟨_, r_out, M_out, hL_out⟩ := isBoundedLipschitzDomain_iff.mp
    (isBoundedLipschitzDomain_ball3 (0 : Euclid3) (by norm_num : (0 : ℝ) < 10))
  change HasLipschitzBoundary r_out M_out twoBallDomain at hL_out
  obtain ⟨r₁, M₁, hL₁⟩ := exists_hasLipschitzBoundary_compl_closedBall3 twoBallDiskCenter one_pos
  obtain ⟨r₂, M₂, hL₂⟩ := exists_hasLipschitzBoundary_compl_closedBall3 twoBallEmCenter one_pos
  have hfr₀ : frontier twoBallDomain = sphere (0 : Euclid3) 10 := frontier_ball 0 (by norm_num)
  have hfr_c : ∀ c : Euclid3, frontier (closedBall c 1)ᶜ = sphere c 1 := fun c ↦ by
    rw [frontier_compl, frontier_closedBall _ one_ne_zero]
  have hsep_out : ∀ {c : Euclid3} (_ : ‖c‖ = 3) {z w : Euclid3},
      z ∈ sphere (0 : Euclid3) 10 → w ∈ ball z 1 → w ∈ (closedBall c 1)ᶜ :=
    fun {c} hc {z w} hz hw ↦ by
    rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball] at hw
    rw [mem_compl_iff, mem_closedBall, not_le]
    have h1 : ‖z‖ ≤ ‖w‖ + dist w z := by
      rw [dist_eq_norm, norm_sub_rev]; simpa using norm_add_le w (z - w)
    linarith [norm_le_dist_add_norm w c]
  have hsep_in : ∀ {c : Euclid3} (_ : ‖c‖ = 3) {z w : Euclid3},
      z ∈ sphere c 1 → w ∈ ball z 1 → w ∈ twoBallDomain := fun {c} hc {z w} hz hw ↦ by
    rw [mem_sphere] at hz; rw [mem_ball] at hw; rw [twoBallDomain, mem_ball_zero_iff]
    linarith [(dist_triangle w z c).trans_lt (by linarith : dist w z + dist z c < 2),
      norm_le_dist_add_norm w c]
  have hsep_cc : ∀ {c₁ c₂ : Euclid3} (_ : dist c₁ c₂ = 6) {z w : Euclid3},
      z ∈ sphere c₁ 1 → w ∈ ball z 1 → w ∈ (closedBall c₂ 1)ᶜ :=
    fun {c₁ c₂} hdist {z w} hz hw ↦ by
    rw [mem_sphere] at hz; rw [mem_ball] at hw; rw [mem_compl_iff, mem_closedBall, not_le]
    have h1 : dist w c₁ < 2 := (dist_triangle w z c₁).trans_lt (by linarith)
    have h2 := dist_triangle c₁ w c₂; rw [dist_comm c₁ w] at h2; linarith
  have hball_out_disk : ∀ z ∈ frontier twoBallDomain,
      ball z 1 ⊆ (closedBall twoBallDiskCenter 1)ᶜ := fun _ hz _ hw ↦
    hsep_out norm_twoBallDiskCenter (hfr₀ ▸ hz) hw
  have hball_disk_out : ∀ z ∈ frontier (closedBall twoBallDiskCenter 1)ᶜ,
      ball z 1 ⊆ twoBallDomain := fun _ hz _ hw ↦
    hsep_in norm_twoBallDiskCenter (hfr_c _ ▸ hz) hw
  obtain ⟨r01, M01, hL01⟩ :=
    hasLipschitzBoundary_inter hL_out hL₁ one_pos hball_out_disk hball_disk_out
  have hfr01 : frontier (twoBallDomain ∩ (closedBall twoBallDiskCenter 1)ᶜ) =
      sphere (0 : Euclid3) 10 ∪ sphere twoBallDiskCenter 1 := by
    rw [frontier_inter_eq_of_open hL_out.isOpen isClosed_closedBall.isOpen_compl
      (fun z hz ↦ hball_out_disk z hz (mem_ball_self one_pos))
      (fun z hz ↦ hball_disk_out z hz (mem_ball_self one_pos)), hfr₀, hfr_c]
  obtain ⟨r, M, hL⟩ := hasLipschitzBoundary_inter hL01 hL₂ one_pos
    (fun _ hz _ hw ↦ (hfr01 ▸ hz).elim (fun h ↦ hsep_out norm_twoBallEmCenter h hw)
      (fun h ↦ hsep_cc dist_twoBall_centers h hw))
    (fun _ hz _ hw ↦ ⟨hsep_in norm_twoBallEmCenter (hfr_c _ ▸ hz) hw,
      hsep_cc (by rw [dist_comm]; exact dist_twoBall_centers) (hfr_c _ ▸ hz) hw⟩)
  exact isBoundedLipschitzDomain_iff.mpr
    ⟨isBounded_ball.subset (inter_subset_left.trans inter_subset_left), r, M, hL⟩

/-- Concrete three-dimensional `BrakeGeometry` witness with $\Omega = B(0, 10)$,
$\Omega_{\mathrm d} = B((-3, 0, 0), 1)$, $\Omega_{\mathrm{em}} = B((3, 0, 0), 1)$, and
$c = (-3, 0, 0) \in \Omega_{\mathrm d}$. -/
def twoBallGeometry : BrakeGeometry where
  domain := twoBallDomain
  disk := twoBallDisk
  electromagnet := twoBallElectromagnet
  isBoundedLipschitz_domain := isBoundedLipschitzDomain_ball3 0 (by norm_num)
  isBoundedLipschitz_disk := isBoundedLipschitzDomain_ball3 twoBallDiskCenter one_pos
  isBoundedLipschitz_electromagnet := isBoundedLipschitzDomain_ball3 twoBallEmCenter one_pos
  disjoint_disk_electromagnet := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    have htri := dist_triangle twoBallDiskCenter x twoBallEmCenter
    rw [dist_comm twoBallDiskCenter x, dist_twoBall_centers] at htri
    linarith [mem_ball.mp h1, mem_ball.mp h2]
  closure_disk_subset := by
    rw [twoBallDisk, closure_ball _ one_ne_zero]; intro x hx; rw [twoBallDomain, mem_ball_zero_iff]
    linarith [norm_le_dist_add_norm x twoBallDiskCenter, mem_closedBall.mp hx,
      norm_twoBallDiskCenter]
  closure_electromagnet_subset := by
    rw [twoBallElectromagnet, closure_ball _ one_ne_zero]
    intro x hx; rw [twoBallDomain, mem_ball_zero_iff]
    linarith [norm_le_dist_add_norm x twoBallEmCenter, mem_closedBall.mp hx, norm_twoBallEmCenter]
  isConnected_nonconducting := isConnected_twoBall_nonconducting
  isBoundedLipschitz_nonconducting := isBoundedLipschitz_twoBall_nonconducting
  axisPoint := twoBallDiskCenter

/-- The rotation axis reference point of `twoBallGeometry` lies in the disk $\Omega_{\mathrm d}$. -/
theorem twoBallGeometry_axisPoint_mem_disk :
    twoBallGeometry.axisPoint ∈ twoBallGeometry.disk := mem_ball_self one_pos

private def twoBallWindingMatrix : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
private lemma twoBallWinding_memLp :
    MemLp (twoBallElectromagnet.indicator (fun _ ↦ twoBallWindingMatrix)) ∞
      (volume.restrict twoBallDomain) := by
  refine memLp_top_of_bound (aestronglyMeasurable_const.indicator isOpen_ball.measurableSet)
    ‖twoBallWindingMatrix‖ (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ twoBallElectromagnet <;> simp [hx]
private lemma twoBallWinding_support :
    ∀ᵐ x ∂volume.restrict (twoBallDomain \ twoBallElectromagnet),
      twoBallElectromagnet.indicator (fun _ ↦ twoBallWindingMatrix) x = 0 :=
  (ae_restrict_mem (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)).mono
    fun _ hx ↦ Set.indicator_of_notMem hx.2 _

/-- Concrete non-degenerate three-dimensional `EddyCurrentBrake 1` witness with $\zeta \equiv 1$,
unit material tensors, unit inertia, and nonzero winding density in $\Omega_{\mathrm{em}}$. -/
def twoBallBrake : EddyCurrentBrake 1 where
  geom := twoBallGeometry
  reluctivity := fun _ ↦ 1
  reluctivity_posDef := uniformPosDefField_const twoBallGeometry.domain Matrix.PosDef.one
  diskConductivity := fun _ ↦ 1
  diskConductivity_posDef := uniformPosDefField_const twoBallGeometry.disk Matrix.PosDef.one
  emConductivity := fun _ ↦ 1
  emConductivity_posDef := uniformPosDefField_const twoBallGeometry.electromagnet Matrix.PosDef.one
  absorption := fun _ ↦ 1
  absorption_lipschitz :=
    ⟨fun _ ↦ 1, ⟨0, (LipschitzWith.const 1).lipschitzOnWith⟩, EventuallyEq.rfl⟩
  absorption_nonneg := Eventually.of_forall fun _ ↦ zero_le_one
  winding := twoBallElectromagnet.indicator (fun _ ↦ twoBallWindingMatrix)
  winding_memLp := twoBallWinding_memLp
  winding_support := twoBallWinding_support
  inertia := 1
  inertia_pos := one_pos

/-- Concrete lossless three-dimensional `EddyCurrentBrake 1` witness with $\zeta \equiv 0$. -/
def twoBallBrakeLossless : EddyCurrentBrake 1 :=
  { twoBallBrake with
    absorption := fun _ ↦ 0
    absorption_lipschitz :=
      ⟨fun _ ↦ 0, ⟨0, (LipschitzWith.const 0).lipschitzOnWith⟩, EventuallyEq.rfl⟩
    absorption_nonneg := Eventually.of_forall fun _ ↦ le_rfl }

/-- Concrete nontrivial `BrakeInputs 1` witness with unit constant coil current and torque. -/
def twoBallInputs : BrakeInputs 1 where
  coilCurrent := fun _ ↦ EuclideanSpace.single 0 1
  coilCurrent_locL2 := fun T _ ↦ by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioo]⟩
    exact memLp_const (EuclideanSpace.single 0 (1 : ℝ))
  externalTorque := fun _ ↦ 1
  externalTorque_locL1 := fun T _ ↦ integrableOn_const (by simp [Real.volume_Ioo])

end ConcreteWitness

end Papers.arxiv_2608_05606

end
