module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nassim Athmouni, Nejib Brahmia, Tarek
   Fajraoui, Fehmi Mabrouk, "Operator-Norm Transfer and Cohomological Rigidity for Quaternionic
   Quasi-Lie Structures with Application to Sliding Mode $\beta$-Exponential Stability",
   arXiv:2605.28385, https://arxiv.org/abs/2605.28385. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28385.OperatorTransfer
public import PaperLib.LinearAlgebra.Quaternion.RealEmbedding
public import PaperLib.LinearAlgebra.Quaternion.SkewHermitian
public import PaperLib.LinearAlgebra.Quaternion.MatrixNorms
public import PaperLib.MeasureTheory.Constructions.CaratheodorySelection
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Real Representation, Hermitian Spectrum, and GOSL Jacobi Defect

This module formalizes Sections 2.4–2.6 of Athmouni, Brahmia, Fajraoui, and Mabrouk
(`arXiv:2605.28385`) under standard Lean axioms:

- Real-valued inner product $\langle x, y \rangle_{\mathbb{R}} = \mathrm{Re}(x^* y)$ on
  $\mathbb{H}^n$, Cauchy–Schwarz inequality, positive definite quaternionic matrices, and
  real-valued Hermitian quadratic forms.
- Isometric real coordinate embedding $\Phi : \mathbb{H}^n \xrightarrow{\sim} \mathbb{R}^{4n}$,
  block matrix representation $\Phi(A) \in \mathbb{R}^{4m \times 4n}$, operator-norm isometry,
  orthogonal projector $\Pi_{\mathrm{Im}(B)}$ onto the range of a full-column-rank matrix $B$,
  and spectral/Rayleigh quotient bounds for Hermitian quaternionic matrices.
- Carathéodory measurable selection for the projected Jacobi defect $\delta(x, t)$, Generalized
  One-Sided Lipschitz (GOSL) bounds on closed balls, small-domain asymptotic constants, and
  Filippov convexification of the quaternionic sign function.
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2605_28385

/-- Scoped Borel measurable space instance on $\mathbb{H}$. -/
noncomputable scoped instance instMeasurableSpaceQuaternion : MeasurableSpace ℍ := borel ℍ

/-- Scoped Borel space instance on $\mathbb{H}$. -/
noncomputable scoped instance instBorelSpaceQuaternion : BorelSpace ℍ := ⟨rfl⟩

/-! ### Section 2.4: Inner Product, Matrices, and Quadratic Forms -/

section InnerAndQuadratic

variable {ι : Type*} [Fintype ι]

/-- Real-valued inner product
$\langle x, y \rangle_{\mathbb{R}} = \mathrm{Re}\!\left(\sum_i \bar{x}_i y_i\right)$
on $\mathbb{H}^n$. -/
noncomputable def quatInner (x y : QuatVec ι) : ℝ :=
  @inner ℝ (QuatVec ι) _ x y

theorem quatInner_def (x y : QuatVec ι) :
    quatInner x y = @inner ℝ (QuatVec ι) _ x y :=
  rfl

private theorem re_mul_star_eq_re_star_mul (a b : ℍ) :
    (a * star b).re = (star a * b).re := by
  simp

/-- Componentwise sum formula for `quatInner`:
$\langle x, y \rangle_{\mathbb{R}} = \sum_i \mathrm{Re}(\bar{x}_i y_i)$. -/
theorem quatInner_eq_sum_re_star_mul (x y : QuatVec ι) :
    quatInner x y = ∑ i : ι, (star (x i) * y i).re := by
  rw [quatInner_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Quaternion.inner_def, re_mul_star_eq_re_star_mul]

/-- Dot-product formula for `quatInner`:
$\langle x, y \rangle_{\mathbb{R}} = \mathrm{Re}(x^* y)$. -/
theorem quatInner_eq_re_star_dotProduct (x y : QuatVec ι) :
    quatInner x y = (star x.ofLp ⬝ᵥ y.ofLp).re := by
  rw [quatInner_eq_sum_re_star_mul, dotProduct]
  exact (map_sum (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1))
    (fun i ↦ star (x.ofLp i) * y.ofLp i) Finset.univ).symm

/-- Matrix-vector dot-product identity in terms of `quatInner`. -/
theorem quatInner_mulVec_right {m : Type*} [Fintype m]
    (A : Matrix ι m ℍ) (x : ι → ℍ) (y : m → ℍ) :
    quatInner (WithLp.toLp 2 x) (WithLp.toLp 2 (A *ᵥ y)) = (star x ⬝ᵥ (A *ᵥ y)).re :=
  quatInner_eq_re_star_dotProduct (WithLp.toLp 2 x) (WithLp.toLp 2 (A *ᵥ y))

/-- Squared norm in terms of `quatInner`: $\|x\|^2 = \langle x, x \rangle_{\mathbb{R}}$. -/
theorem norm_sq_eq_quatInner (x : QuatVec ι) : ‖x‖ ^ 2 = quatInner x x :=
  (real_inner_self_eq_norm_sq x).symm

@[simp] theorem quatInner_self (x : QuatVec ι) : quatInner x x = ‖x‖ ^ 2 :=
  real_inner_self_eq_norm_sq x
theorem quatInner_symm (x y : QuatVec ι) : quatInner x y = quatInner y x := real_inner_comm y x

@[simp] theorem quatInner_zero_left (y : QuatVec ι) : quatInner 0 y = 0 := inner_zero_left y
@[simp] theorem quatInner_zero_right (x : QuatVec ι) : quatInner x 0 = 0 := inner_zero_right x
theorem quatInner_add_left (x₁ x₂ y : QuatVec ι) :
    quatInner (x₁ + x₂) y = quatInner x₁ y + quatInner x₂ y := inner_add_left x₁ x₂ y
theorem quatInner_add_right (x y₁ y₂ : QuatVec ι) :
    quatInner x (y₁ + y₂) = quatInner x y₁ + quatInner x y₂ := inner_add_right x y₁ y₂
theorem quatInner_sub_left (x₁ x₂ y : QuatVec ι) :
    quatInner (x₁ - x₂) y = quatInner x₁ y - quatInner x₂ y := inner_sub_left x₁ x₂ y
theorem quatInner_sub_right (x y₁ y₂ : QuatVec ι) :
    quatInner x (y₁ - y₂) = quatInner x y₁ - quatInner x y₂ := inner_sub_right x y₁ y₂
theorem quatInner_neg_left (x y : QuatVec ι) : quatInner (-x) y = -quatInner x y :=
  inner_neg_left x y
theorem quatInner_neg_right (x y : QuatVec ι) : quatInner x (-y) = -quatInner x y :=
  inner_neg_right x y
theorem quatInner_smul_left (r : ℝ) (x y : QuatVec ι) :
    quatInner (r • x) y = r * quatInner x y := real_inner_smul_left x y r
theorem quatInner_smul_right (r : ℝ) (x y : QuatVec ι) :
    quatInner x (r • y) = r * quatInner x y := real_inner_smul_right x y r

/-- Invariance of `quatInner` under componentwise conjugation $\Phi_{\mathrm{conj}}$. -/
@[simp]
theorem quatInner_phiConj (x y : QuatVec ι) :
    quatInner (phiConj ι x) (phiConj ι y) = quatInner x y :=
  (phiConj ι).inner_map_map x y

/-- Cauchy–Schwarz inequality for `quatInner`:
$|\langle x, y \rangle_{\mathbb{R}}| \le \|x\|\,\|y\|$. -/
theorem abs_quatInner_le (x y : QuatVec ι) : |quatInner x y| ≤ ‖x‖ * ‖y‖ :=
  abs_real_inner_le_norm x y

/-- Signed Cauchy–Schwarz inequality for `quatInner`:
$\langle x, y \rangle_{\mathbb{R}} \le \|x\|\,\|y\|$. -/
theorem quatInner_le_norm_mul_norm (x y : QuatVec ι) : quatInner x y ≤ ‖x‖ * ‖y‖ :=
  real_inner_le_norm x y

/-- A square quaternionic matrix $P \in M_n(\mathbb{H})$ is positive definite if it is
Hermitian and $x^* P x > 0$ for all $x \neq 0$. -/
def QuatPosDef (P : Matrix ι ι ℍ) : Prop :=
  P.IsHermitian ∧ ∀ x : ι → ℍ, x ≠ 0 → 0 < (star x ⬝ᵥ (P *ᵥ x)).re

theorem quatPosDef_def (P : Matrix ι ι ℍ) :
    QuatPosDef P ↔ P.IsHermitian ∧ ∀ x : ι → ℍ, x ≠ 0 → 0 < (star x ⬝ᵥ (P *ᵥ x)).re :=
  Iff.rfl

theorem QuatPosDef.isHermitian {P : Matrix ι ι ℍ} (hP : QuatPosDef P) : P.IsHermitian := hP.1

theorem QuatPosDef.re_star_dotProduct_mulVec_pos {P : Matrix ι ι ℍ} (hP : QuatPosDef P)
    {x : ι → ℍ} (hx : x ≠ 0) : 0 < (star x ⬝ᵥ (P *ᵥ x)).re :=
  hP.2 x hx

/-- For Hermitian $P \in M_n(\mathbb{H})$, the imaginary part of $x^* P x$ vanishes. -/
theorem quatQuadraticForm_im_eq_zero {P : Matrix ι ι ℍ} (hP : P.IsHermitian) (x : ι → ℍ) :
    (star x ⬝ᵥ (P *ᵥ x)).im = 0 :=
  hP.im_star_dotProduct_mulVec_eq_zero x

/-- For Hermitian $P \in M_n(\mathbb{H})$, $x^* P x$ is real-valued for all $x \in \mathbb{H}^n$. -/
theorem quatQuadraticForm_eq_coe_re {P : Matrix ι ι ℍ} (hP : P.IsHermitian) (x : ι → ℍ) :
    star x ⬝ᵥ (P *ᵥ x) = ((star x ⬝ᵥ (P *ᵥ x)).re : ℍ) :=
  hP.star_dotProduct_mulVec_eq_coe_re x

end InnerAndQuadratic

/-! ### Section 2.5: Real Representation, Orthogonal Projector, and Hermitian Spectrum -/

section RealRepresentation

/-- Real isometric coordinate equivalence
$\Phi : \mathbb{H}^n \xrightarrow{\sim} \mathbb{R}^{4n}$. -/
def phiVec (ι : Type*) [Fintype ι] :
    QuatVec ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4 × ι) where
  toFun x := WithLp.toLp 2 (Quaternion.vecToReal x.ofLp)
  invFun v := WithLp.toLp 2 ((Quaternion.vecToRealLinearEquiv ℝ ι).symm v.ofLp)
  map_add' x y := by ext p : 1; simp [Quaternion.vecToReal_add]
  map_smul' r x := by ext p : 1; simp [Quaternion.vecToReal_smul]
  left_inv x := by ext i : 1; simp
  right_inv v := by ext p : 1; simp
  norm_map' x := Quaternion.norm_toLp_vecToReal x.ofLp

@[simp] theorem phiVec_apply (ι : Type*) [Fintype ι] (x : QuatVec ι) :
    phiVec ι x = WithLp.toLp 2 (Quaternion.vecToReal x.ofLp) := rfl
@[simp] theorem phiVec_symm_apply (ι : Type*) [Fintype ι] (v : EuclideanSpace ℝ (Fin 4 × ι)) :
    (phiVec ι).symm v = WithLp.toLp 2 ((Quaternion.vecToRealLinearEquiv ℝ ι).symm v.ofLp) := rfl

/-- `phiVec` preserves the real inner product:
$\langle \Phi(x), \Phi(y) \rangle_{\mathbb{R}^{4n}} = \langle x, y \rangle_{\mathbb{R}}$. -/
theorem phiVec_inner {ι : Type*} [Fintype ι] (x y : QuatVec ι) :
    @inner ℝ (EuclideanSpace ℝ (Fin 4 × ι)) _ (phiVec ι x) (phiVec ι y) = quatInner x y := by
  rw [quatInner_def,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← map_add, (phiVec ι).norm_map, (phiVec ι).norm_map, (phiVec ι).norm_map]

/-- Real block matrix representation $\Phi(A) \in M_{(4m) \times (4n)}(\mathbb{R})$ of a
quaternionic matrix $A \in M_{m \times n}(\mathbb{H})$. -/
def phiMat {m n : Type*} (A : Matrix m n ℍ) : Matrix (Fin 4 × m) (Fin 4 × n) ℝ := A.quatToReal

theorem phiMat_def {m n : Type*} (A : Matrix m n ℍ) : phiMat A = A.quatToReal := rfl
@[simp] theorem phiMat_zero {m n : Type*} : phiMat (0 : Matrix m n ℍ) = 0 := Matrix.quatToReal_zero
@[simp] theorem phiMat_one {n : Type*} [DecidableEq n] : phiMat (1 : Matrix n n ℍ) = 1 :=
  Matrix.quatToReal_one
@[simp] theorem phiMat_add {m n : Type*} (A B : Matrix m n ℍ) :
    phiMat (A + B) = phiMat A + phiMat B := Matrix.quatToReal_add A B
@[simp] theorem phiMat_sub {m n : Type*} (A B : Matrix m n ℍ) :
    phiMat (A - B) = phiMat A - phiMat B := Matrix.quatToReal_sub A B
@[simp] theorem phiMat_neg {m n : Type*} (A : Matrix m n ℍ) : phiMat (-A) = -phiMat A :=
  Matrix.quatToReal_neg A
@[simp] theorem phiMat_smul {m n : Type*} (r : ℝ) (A : Matrix m n ℍ) :
    phiMat (r • A) = r • phiMat A := Matrix.quatToReal_smul r A

/-- Multiplicative homomorphism property $\Phi(AB) = \Phi(A)\Phi(B)$. -/
@[simp] theorem phiMat_mul {m n p : Type*} [Fintype n] (A : Matrix m n ℍ) (B : Matrix n p ℍ) :
    phiMat (A * B) = phiMat A * phiMat B := Matrix.quatToReal_mul A B

/-- Conjugate transpose compatibility $\Phi(A^*) = \Phi(A)^{\mathsf{T}}$. -/
@[simp] theorem phiMat_conjTranspose {m n : Type*} (A : Matrix m n ℍ) :
    phiMat Aᴴ = (phiMat A)ᵀ := Matrix.quatToReal_conjTranspose A

theorem phiMat_injective {m n : Type*} : Function.Injective (phiMat (m := m) (n := n)) :=
  Matrix.quatToReal_injective

/-- Matrix-vector intertwining: $\Phi(A x) = \Phi(A)\,\Phi(x)$. -/
theorem phiVec_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℍ) (x : QuatVec n) :
    phiVec m (WithLp.toLp 2 (A *ᵥ x.ofLp)) =
      WithLp.toLp 2 (phiMat A *ᵥ (phiVec n x).ofLp) := by
  ext p : 1; simp [phiMat_def, Matrix.vecToReal_mulVec]

/-- Bounded right-$\mathbb{H}$-linear operator $x \mapsto A x$ induced by a quaternionic matrix
$A \in M_{m \times n}(\mathbb{H})$. -/
noncomputable def quatMulVecCLM {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℍ) : QuatVec n →L[ℍᵐᵒᵖ] QuatVec m where
  toLinearMap :=
    { toFun := fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)
      map_add' := fun x y ↦ by ext i : 1; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by
        ext i : 1
        simp [Matrix.mulVec, dotProduct, MulOpposite.smul_eq_mul_unop, Finset.sum_mul,
          mul_assoc] }
  cont := by
    classical
    let L : EuclideanSpace ℝ (Fin 4 × n) →L[ℝ] EuclideanSpace ℝ (Fin 4 × m) :=
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (phiMat A)
    have h_eq : (fun x : QuatVec n ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)) =
        (phiVec m).symm ∘ L ∘ phiVec n := by
      funext x
      apply (phiVec m).injective
      rw [Function.comp_apply, Function.comp_apply, (phiVec m).apply_symm_apply]
      exact phiVec_mulVec A x
    rw [h_eq]
    exact (phiVec m).symm.continuous.comp (L.continuous.comp (phiVec n).continuous)

@[simp]
theorem quatMulVecCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℍ) (x : QuatVec n) :
    quatMulVecCLM A x = WithLp.toLp 2 (A *ᵥ x.ofLp) :=
  rfl

/-- Operator-norm equality between `quatMulVecCLM A` and `A.quatSpectralNorm`. -/
theorem opNorm_quatMulVecCLM_eq_quatSpectralNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℍ) :
    ‖(quatMulVecCLM A).restrictScalars ℝ‖ = A.quatSpectralNorm := by
  refine le_antisymm ?_ ?_
  · exact ContinuousLinearMap.opNorm_le_bound _ (Matrix.quatSpectralNorm_nonneg A) fun x ↦
      Matrix.norm_mulVec_le_quatSpectralNorm A x.ofLp
  · rw [Matrix.quatSpectralNorm_le_iff A
      (norm_nonneg ((quatMulVecCLM A).restrictScalars ℝ))]
    intro x
    exact ((quatMulVecCLM A).restrictScalars ℝ).le_opNorm (WithLp.toLp 2 x)

open scoped Matrix.Norms.L2Operator in
/-- Exact operator-norm isometry $\|T\|_{\mathrm{op}} = \|\Phi(A)\|_{\mathrm{op}}$. -/
theorem opNorm_quatMulVecCLM_eq_phiMat {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℍ) :
    ‖(quatMulVecCLM A).restrictScalars ℝ‖ = ‖phiMat A‖ := by
  rw [Matrix.l2_opNorm_def]
  let L : EuclideanSpace ℝ (Fin 4 × n) →L[ℝ] EuclideanSpace ℝ (Fin 4 × m) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (phiMat A)
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun x ↦ ?_
    change ‖quatMulVecCLM A x‖ ≤ ‖L‖ * ‖x‖
    rw [← (phiVec m).norm_map, quatMulVecCLM_apply, phiVec_mulVec]
    have hLx : L (phiVec n x) = WithLp.toLp 2 (phiMat A *ᵥ (phiVec n x).ofLp) := rfl
    rw [← hLx, ← (phiVec n).norm_map x]
    exact L.le_opNorm (phiVec n x)
  · refine ContinuousLinearMap.opNorm_le_bound _
      (norm_nonneg ((quatMulVecCLM A).restrictScalars ℝ)) fun v ↦ ?_
    let x : QuatVec n := (phiVec n).symm v
    have hv : phiVec n x = v := (phiVec n).apply_symm_apply v
    have hLv : L v = phiVec m (quatMulVecCLM A x) := by
      rw [← hv, quatMulVecCLM_apply, phiVec_mulVec]; rfl
    rw [hLv, (phiVec m).norm_map, ← hv, (phiVec n).norm_map]
    exact ((quatMulVecCLM A).restrictScalars ℝ).le_opNorm x

/-- A square quaternionic matrix $P$ is Hermitian if and only if $\Phi(P)$ is symmetric. -/
@[simp]
theorem isSymm_phiMat_iff {n : Type*} (P : Matrix n n ℍ) :
    (phiMat P).IsSymm ↔ P.IsHermitian :=
  Matrix.isSymm_quatToReal_iff

end RealRepresentation

/-! ### Orthogonal Projector onto $\mathrm{Im}(B)$ -/

section OrthogonalProjector

/-- Full column rank of $B \in M_{n \times m}(\mathbb{H})$ implies injectivity of $\Phi(B)$. -/
theorem phiMat_injective_mulVec {n m : Type*} [Fintype m]
    (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec) :
    Function.Injective (phiMat B).mulVec := by
  intro v₁ v₂ hv
  let u₁ : m → ℍ := (Quaternion.vecToRealLinearEquiv ℝ m).symm v₁
  let u₂ : m → ℍ := (Quaternion.vecToRealLinearEquiv ℝ m).symm v₂
  have hv₁ : Quaternion.vecToReal u₁ = v₁ :=
    Quaternion.vecToReal_vecToRealLinearEquiv_symm v₁
  have hv₂ : Quaternion.vecToReal u₂ = v₂ :=
    Quaternion.vecToReal_vecToRealLinearEquiv_symm v₂
  have hmul : Quaternion.vecToReal (B *ᵥ u₁) = Quaternion.vecToReal (B *ᵥ u₂) := by
    rw [Matrix.vecToReal_mulVec, Matrix.vecToReal_mulVec, ← phiMat_def, hv₁, hv₂, hv]
  have hu : u₁ = u₂ := hB (Quaternion.vecToReal_injective hmul)
  rw [← hv₁, ← hv₂, hu]

private theorem mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (v : n → ℝ) (w : m → ℝ) :
    (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Aᵀ *ᵥ w) := by
  rw [← Matrix.vecMul_transpose A v, Matrix.dotProduct_mulVec]

private theorem mulVec_dotProduct_symm {m : Type*} [Fintype m]
    (A : Matrix m m ℝ) (hA : A.IsSymm) (v w : m → ℝ) :
    (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (A *ᵥ w) := by
  rw [mulVec_dotProduct, hA.eq]

/-- Invertibility of $B_{\mathbb{R}}^{\mathsf{T}} B_{\mathbb{R}}$ when $B$ has full column rank. -/
theorem isUnit_phiMat_transpose_mul_self {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec) :
    IsUnit ((phiMat B)ᵀ * phiMat B) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hv
  set v : Fin 4 × m → ℝ := v₁ - v₂
  have hv0 : ((phiMat B)ᵀ * phiMat B) *ᵥ v = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
  have hdot : (phiMat B *ᵥ v) ⬝ᵥ (phiMat B *ᵥ v) = 0 := by
    rw [mulVec_dotProduct (phiMat B) v (phiMat B *ᵥ v), Matrix.mulVec_mulVec, hv0, dotProduct_zero]
  have hzero : phiMat B *ᵥ v = 0 := by
    funext i
    have hsq : (phiMat B *ᵥ v) i ^ 2 = 0 := by
      have hle : (phiMat B *ᵥ v) i ^ 2 ≤ ∑ j : Fin 4 × n, (phiMat B *ᵥ v) j ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hsum : ∑ j : Fin 4 × n, (phiMat B *ᵥ v) j ^ 2 = 0 := by
        simpa [dotProduct, sq] using hdot
      nlinarith [sq_nonneg ((phiMat B *ᵥ v) i)]
    exact sq_eq_zero_iff.mp hsq
  exact sub_eq_zero.mp (phiMat_injective_mulVec B hB (hzero.trans (Matrix.mulVec_zero _).symm))

/-- Real Moore–Penrose pseudoinverse
$B_{\mathbb{R}}^+ := (B_{\mathbb{R}}^{\mathsf{T}} B_{\mathbb{R}})^{-1} B_{\mathbb{R}}^{\mathsf{T}}$.
-/
noncomputable def realPseudoInv {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) : Matrix (Fin 4 × m) (Fin 4 × n) ℝ :=
  ((phiMat B)ᵀ * phiMat B)⁻¹ * (phiMat B)ᵀ

theorem realPseudoInv_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) : realPseudoInv B = ((phiMat B)ᵀ * phiMat B)⁻¹ * (phiMat B)ᵀ := rfl

/-- Real orthogonal projection matrix
$\Pi_{B_{\mathbb{R}}} := B_{\mathbb{R}} (B_{\mathbb{R}}^{\mathsf{T}} B_{\mathbb{R}})^{-1}
B_{\mathbb{R}}^{\mathsf{T}}$ onto $\mathrm{Im}(\Phi(B))$. -/
noncomputable def realProj {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) : Matrix (Fin 4 × n) (Fin 4 × n) ℝ :=
  phiMat B * realPseudoInv B

theorem realProj_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) : realProj B = phiMat B * realPseudoInv B := rfl

theorem realPseudoInv_mul_phiMat {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec) :
    realPseudoInv B * phiMat B = 1 := by
  have hunit : IsUnit ((phiMat B)ᵀ * phiMat B).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_phiMat_transpose_mul_self B hB)
  rw [realPseudoInv_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit]

theorem realProj_mul_phiMat {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec) :
    realProj B * phiMat B = phiMat B := by
  rw [realProj_def, Matrix.mul_assoc, realPseudoInv_mul_phiMat B hB, Matrix.mul_one]

theorem realProj_mul_self {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec) :
    realProj B * realProj B = realProj B := by
  nth_rw 2 [realProj_def]
  rw [← Matrix.mul_assoc, realProj_mul_phiMat B hB]
  rfl

theorem isSymm_realProj {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) : (realProj B).IsSymm := by
  rw [Matrix.IsSymm, realProj_def, realPseudoInv_def, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv]
  have hsymm : ((phiMat B)ᵀ * phiMat B)ᵀ = (phiMat B)ᵀ * phiMat B := by
    simp [Matrix.transpose_mul]
  rw [hsymm, Matrix.mul_assoc]

/-- Quaternionic orthogonal projector $\Pi_{\mathrm{Im}(B)} : \mathbb{H}^n \to \mathbb{H}^n$
defined by pulling back $\Pi_{B_{\mathbb{R}}}$ along $\Phi$. -/
noncomputable def quatProj {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) : QuatVec n →L[ℝ] QuatVec n where
  toLinearMap :=
    { toFun := fun x ↦ (phiVec n).symm (WithLp.toLp 2 (realProj B *ᵥ (phiVec n x).ofLp))
      map_add' := fun x y ↦ by apply (phiVec n).injective; ext p : 1; simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by
        apply (phiVec n).injective; ext p : 1; simp [Matrix.mulVec_smul] }
  cont := by
    classical
    let L : EuclideanSpace ℝ (Fin 4 × n) →L[ℝ] EuclideanSpace ℝ (Fin 4 × n) :=
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (realProj B)
    have h_eq : (fun x : QuatVec n ↦
        (phiVec n).symm (WithLp.toLp 2 (realProj B *ᵥ (phiVec n x).ofLp))) =
        (phiVec n).symm ∘ L ∘ phiVec n := rfl
    rw [h_eq]
    exact (phiVec n).symm.continuous.comp (L.continuous.comp (phiVec n).continuous)

theorem quatProj_apply {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (x : QuatVec n) :
    quatProj B x = (phiVec n).symm (WithLp.toLp 2 (realProj B *ᵥ (phiVec n x).ofLp)) :=
  rfl

/-- Idempotence of the projector $\Pi_{\mathrm{Im}(B)}^2 = \Pi_{\mathrm{Im}(B)}$. -/
theorem quatProj_idem {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec) (x : QuatVec n) :
    quatProj B (quatProj B x) = quatProj B x := by
  apply (phiVec n).injective
  simp only [quatProj_apply, (phiVec n).apply_symm_apply, WithLp.ofLp_toLp,
    Matrix.mulVec_mulVec, realProj_mul_self B hB]

/-- Range containment $\mathrm{Im}(\Pi_{\mathrm{Im}(B)}) \subseteq \mathrm{Im}(B)$. -/
theorem quatProj_mem_range {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (x : QuatVec n) :
    ∃ u : m → ℍ, quatProj B x = WithLp.toLp 2 (B *ᵥ u) := by
  let u : m → ℍ :=
    (Quaternion.vecToRealLinearEquiv ℝ m).symm (realPseudoInv B *ᵥ (phiVec n x).ofLp)
  refine ⟨u, (phiVec n).injective ?_⟩
  rw [quatProj_apply, (phiVec n).apply_symm_apply, phiVec_mulVec]
  ext p : 1
  simp [realProj_def, Matrix.mulVec_mulVec]

/-- Fixpoint property $\Pi_{\mathrm{Im}(B)}(Bu) = Bu$ for all $u \in \mathbb{H}^m$. -/
theorem quatProj_mulVec {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec) (u : m → ℍ) :
    quatProj B (WithLp.toLp 2 (B *ᵥ u)) = WithLp.toLp 2 (B *ᵥ u) := by
  apply (phiVec n).injective
  rw [quatProj_apply, (phiVec n).apply_symm_apply, phiVec_mulVec]
  ext p : 1
  simp [Matrix.mulVec_mulVec, realProj_mul_phiMat B hB]

/-- Nonexpansiveness of the orthogonal projector: $\|\Pi_{\mathrm{Im}(B)}\|_{\mathrm{op}} \le 1$.
-/
theorem opNorm_quatProj_le_one {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec) :
    ‖quatProj B‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← (phiVec n).norm_map, ← (phiVec n).norm_map x]
  let v : EuclideanSpace ℝ (Fin 4 × n) := phiVec n x
  let Pv : EuclideanSpace ℝ (Fin 4 × n) := WithLp.toLp 2 (realProj B *ᵥ v.ofLp)
  have hPv_eq : phiVec n (quatProj B x) = Pv := by simp [quatProj_apply, v, Pv]
  rw [hPv_eq]
  have horth : @inner ℝ (EuclideanSpace ℝ (Fin 4 × n)) _ Pv (v - Pv) = 0 := by
    rw [inner_sub_right, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Pv]
    have h2 : (realProj B *ᵥ v.ofLp) ⬝ᵥ (realProj B *ᵥ v.ofLp) =
        v.ofLp ⬝ᵥ (realProj B *ᵥ v.ofLp) := by
      rw [mulVec_dotProduct (realProj B) v.ofLp (realProj B *ᵥ v.ofLp),
        (isSymm_realProj B).eq, Matrix.mulVec_mulVec, realProj_mul_self B hB]
    rw [h2, sub_self]
  have hpyth : ‖v‖ ^ 2 = ‖Pv‖ ^ 2 + ‖v - Pv‖ ^ 2 := by
    have hv_decomp : v = Pv + (v - Pv) := (add_sub_cancel Pv v).symm
    conv_lhs => rw [hv_decomp]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have hsq : ‖Pv‖ ^ 2 ≤ ‖v‖ ^ 2 := by linarith [sq_nonneg ‖v - Pv‖]
  exact le_of_sq_le_sq hsq (norm_nonneg v)

end OrthogonalProjector

/-! ### Hermitian Spectrum and Rayleigh Quotient Bounds -/

section HermitianSpectrum

/-- Real Hermitian witness for $\Phi(P)$ when $P \in M_n(\mathbb{H})$ is Hermitian. -/
theorem phiMat_isHermitian {n : Type*} {P : Matrix n n ℍ} (hP : P.IsHermitian) :
    (phiMat P).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_quatToReal_iff.mpr hP)

/-- Largest real eigenvalue $\lambda_{\max}(P) := \lambda_{\max}(\Phi(P))$ of a Hermitian
quaternionic matrix $P \in M_n(\mathbb{H})$. -/
noncomputable def quatLambdaMax {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {P : Matrix n n ℍ} (hP : P.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (phiMat_isHermitian hP).eigenvalues

/-- Smallest real eigenvalue $\lambda_{\min}(P) := \lambda_{\min}(\Phi(P))$ of a Hermitian
quaternionic matrix $P \in M_n(\mathbb{H})$. -/
noncomputable def quatLambdaMin {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {P : Matrix n n ℍ} (hP : P.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (phiMat_isHermitian hP).eigenvalues

theorem quatLambdaMax_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {P : Matrix n n ℍ} (hP : P.IsHermitian) :
    quatLambdaMax hP = Finset.univ.sup' Finset.univ_nonempty (phiMat_isHermitian hP).eigenvalues :=
  rfl

theorem quatLambdaMin_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {P : Matrix n n ℍ} (hP : P.IsHermitian) :
    quatLambdaMin hP = Finset.univ.inf' Finset.univ_nonempty (phiMat_isHermitian hP).eigenvalues :=
  rfl

theorem quatLambdaMin_le_eigenvalues {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {P : Matrix n n ℍ} (hP : P.IsHermitian) (i : Fin 4 × n) :
    quatLambdaMin hP ≤ (phiMat_isHermitian hP).eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)

theorem eigenvalues_le_quatLambdaMax {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {P : Matrix n n ℍ} (hP : P.IsHermitian) (i : Fin 4 × n) :
    (phiMat_isHermitian hP).eigenvalues i ≤ quatLambdaMax hP := Finset.le_sup' _ (Finset.mem_univ i)

theorem quatLambdaMin_le_quatLambdaMax {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {P : Matrix n n ℍ} (hP : P.IsHermitian) : quatLambdaMin hP ≤ quatLambdaMax hP :=
  (quatLambdaMin_le_eigenvalues hP (0, Classical.arbitrary n)).trans
    (eigenvalues_le_quatLambdaMax hP (0, Classical.arbitrary n))

/-- The real spectrum of $\Phi(P)$ coincides with the range of its real eigenvalues. -/
theorem spectrum_phiMat_eq_range_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℍ} (hP : P.IsHermitian) :
    spectrum ℝ (phiMat P) = Set.range (phiMat_isHermitian hP).eigenvalues :=
  (phiMat_isHermitian hP).spectrum_real_eq_range_eigenvalues

/-- Every real eigenvalue of $\Phi(P)$ lies in $[\lambda_{\min}(P), \lambda_{\max}(P)]$. -/
theorem mem_spectrum_phiMat_bounds {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {P : Matrix n n ℍ} (hP : P.IsHermitian) {μ : ℝ} (hμ : μ ∈ spectrum ℝ (phiMat P)) :
    quatLambdaMin hP ≤ μ ∧ μ ≤ quatLambdaMax hP := by
  rw [spectrum_phiMat_eq_range_eigenvalues hP] at hμ
  obtain ⟨i, rfl⟩ := hμ
  exact ⟨quatLambdaMin_le_eigenvalues hP i, eigenvalues_le_quatLambdaMax hP i⟩

/-- Orthogonal diagonalizability of $\Phi(P)$ for Hermitian $P \in M_n(\mathbb{H})$. -/
theorem phiMat_spectral_theorem {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℍ} (hP : P.IsHermitian) :
    phiMat P = Unitary.conjStarAlgAut ℝ _ (phiMat_isHermitian hP).eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ (phiMat_isHermitian hP).eigenvalues)) :=
  (phiMat_isHermitian hP).spectral_theorem

private theorem eigenbasis_repr_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℍ} (hP : P.IsHermitian) (v : EuclideanSpace ℝ (Fin 4 × n))
    (i : Fin 4 × n) :
    (phiMat_isHermitian hP).eigenvectorBasis.repr
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (phiMat P) v) i =
      (phiMat_isHermitian hP).eigenvalues i *
        (phiMat_isHermitian hP).eigenvectorBasis.repr v i := by
  let hM := phiMat_isHermitian hP
  let b := hM.eigenvectorBasis
  rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, Matrix.ofLp_toEuclideanCLM]
  rw [mulVec_dotProduct_symm (phiMat P) ((isSymm_phiMat_iff P).mpr hP) v.ofLp (b i).ofLp,
    hM.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul,
    ← star_trivial (b i).ofLp, ← EuclideanSpace.inner_eq_star_dotProduct, b.repr_apply_apply]

private theorem norm_sq_eq_sum_eigenbasis {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℍ} (hP : P.IsHermitian) (x : QuatVec n) :
    ‖x‖ ^ 2 = ∑ i : Fin 4 × n,
      ((phiMat_isHermitian hP).eigenvectorBasis.repr (phiVec n x) i) ^ 2 := by
  rw [← (phiVec n).norm_map x, ← (phiMat_isHermitian hP).eigenvectorBasis.repr.norm_map
    (phiVec n x), PiLp.norm_sq_eq_of_L2]
  simp [sq]

private theorem re_quadForm_eq_sum_eigenbasis {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℍ} (hP : P.IsHermitian) (x : QuatVec n) :
    (star x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)).re = ∑ i : Fin 4 × n,
      (phiMat_isHermitian hP).eigenvalues i *
        ((phiMat_isHermitian hP).eigenvectorBasis.repr (phiVec n x) i) ^ 2 := by
  let b := (phiMat_isHermitian hP).eigenvectorBasis
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (phiMat P)
  have h1 : (star x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)).re = @inner ℝ _ _ (phiVec n x) (T (phiVec n x)) := by
    rw [← quatInner_mulVec_right P x.ofLp x.ofLp, ← phiVec_inner]
    congr 1; rw [phiVec_mulVec]; rfl
  rw [h1, ← b.repr.inner_map_map (phiVec n x) (T (phiVec n x)), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, eigenbasis_repr_mulVec hP (phiVec n x) i]
  ring

private theorem norm_sq_mulVec_eq_sum_eigenbasis {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℍ} (hP : P.IsHermitian) (x : QuatVec n) :
    ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 = ∑ i : Fin 4 × n,
      ((phiMat_isHermitian hP).eigenvalues i) ^ 2 *
        ((phiMat_isHermitian hP).eigenvectorBasis.repr (phiVec n x) i) ^ 2 := by
  let b := (phiMat_isHermitian hP).eigenvectorBasis
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (phiMat P)
  have h1 : ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ = ‖T (phiVec n x)‖ := by
    rw [← (phiVec n).norm_map, phiVec_mulVec]; rfl
  rw [h1, ← b.repr.norm_map (T (phiVec n x)), PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, eigenbasis_repr_mulVec hP (phiVec n x) i, mul_pow]

private theorem re_quadForm_sq_eq_norm_sq_mulVec {n : Type*} [Fintype n]
    {P : Matrix n n ℍ} (hP : P.IsHermitian) (x : QuatVec n) :
    (star x.ofLp ⬝ᵥ ((P * P) *ᵥ x.ofLp)).re = ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 := by
  rw [← quatInner_mulVec_right (P * P) x.ofLp x.ofLp, ← phiVec_inner,
    ← (phiVec n).norm_map (WithLp.toLp 2 (P *ᵥ x.ofLp)), phiVec_mulVec, phiVec_mulVec,
    phiMat_mul, ← Matrix.mulVec_mulVec, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rw [mulVec_dotProduct_symm (phiMat P) ((isSymm_phiMat_iff P).mpr hP)
    (phiMat P *ᵥ (phiVec n x).ofLp) (phiVec n (WithLp.toLp 2 x.ofLp)).ofLp]

/-- Lower Rayleigh quotient bound: $\lambda_{\min}(P)\,\|x\|^2 \le \mathrm{Re}(x^* P x)$. -/
theorem quatLambdaMin_mul_norm_sq_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {P : Matrix n n ℍ} (hP : P.IsHermitian) (x : QuatVec n) :
    quatLambdaMin hP * ‖x‖ ^ 2 ≤ (star x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)).re := by
  rw [norm_sq_eq_sum_eigenbasis hP x, re_quadForm_eq_sum_eigenbasis hP x, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (quatLambdaMin_le_eigenvalues hP i) (sq_nonneg _)

/-- Upper Rayleigh quotient bound: $\mathrm{Re}(x^* P x) \le \lambda_{\max}(P)\,\|x\|^2$. -/
theorem re_star_dotProduct_mulVec_le_quatLambdaMax {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {P : Matrix n n ℍ} (hP : P.IsHermitian) (x : QuatVec n) :
    (star x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)).re ≤ quatLambdaMax hP * ‖x‖ ^ 2 := by
  rw [norm_sq_eq_sum_eigenbasis hP x, re_quadForm_eq_sum_eigenbasis hP x, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (eigenvalues_le_quatLambdaMax hP i) (sq_nonneg _)

/-- Rayleigh quotient sandwich for nonzero $x \in \mathbb{H}^n$:
$\lambda_{\min}(P) \le \frac{\mathrm{Re}(x^* P x)}{\|x\|^2} \le \lambda_{\max}(P)$. -/
theorem rayleigh_quotient_bounds {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {P : Matrix n n ℍ} (hP : P.IsHermitian) {x : QuatVec n} (hx : x ≠ 0) :
    quatLambdaMin hP ≤ (star x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)).re / ‖x‖ ^ 2 ∧
      (star x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)).re / ‖x‖ ^ 2 ≤ quatLambdaMax hP := by
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  exact ⟨(le_div_iff₀ hpos).mpr (quatLambdaMin_mul_norm_sq_le hP x),
    (div_le_iff₀ hpos).mpr (re_star_dotProduct_mulVec_le_quatLambdaMax hP x)⟩

/-- Strict positivity of $\lambda_{\min}(P)$ when $P \succ 0$. -/
theorem quatLambdaMin_pos_of_quatPosDef {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {P : Matrix n n ℍ} (hP : QuatPosDef P) :
    0 < quatLambdaMin hP.isHermitian := by
  rw [quatLambdaMin_def, Finset.lt_inf'_iff]
  intro i _
  let hM := phiMat_isHermitian hP.isHermitian
  let x : QuatVec n := (phiVec n).symm (hM.eigenvectorBasis i)
  have hx_norm : ‖x‖ = 1 := by
    rw [(phiVec n).symm.norm_map]; exact hM.eigenvectorBasis.orthonormal.1 i
  have hx_ne : x.ofLp ≠ 0 := fun h0 ↦ by
    have hx0 : x = 0 := by ext j : 1; exact congr_fun h0 j
    rw [hx0, norm_zero] at hx_norm
    exact zero_ne_one hx_norm
  have hpos : 0 < (star x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)).re := hP.2 x.ofLp hx_ne
  have hmv : WithLp.toLp 2 (phiMat P *ᵥ (hM.eigenvectorBasis i).ofLp) =
      hM.eigenvalues i • hM.eigenvectorBasis i := by
    ext p : 1; simp [hM.mulVec_eigenvectorBasis i]
  have heig : (star x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)).re = hM.eigenvalues i := by
    rw [← quatInner_mulVec_right P x.ofLp x.ofLp, ← phiVec_inner,
      (phiVec n).apply_symm_apply, phiVec_mulVec, (phiVec n).apply_symm_apply,
      hmv, inner_smul_right, real_inner_self_eq_norm_sq,
      hM.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one]
  rwa [← heig]

/-- Operator bound $\|P x\| \le \lambda_{\max}(P)\,\|x\|$ for positive definite $P \succ 0$. -/
theorem norm_mulVec_le_quatLambdaMax_of_quatPosDef {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {P : Matrix n n ℍ} (hP : QuatPosDef P) (x : QuatVec n) :
    ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ≤ quatLambdaMax hP.isHermitian * ‖x‖ := by
  have hmax_nonneg : 0 ≤ quatLambdaMax hP.isHermitian :=
    ((quatLambdaMin_pos_of_quatPosDef hP).le).trans
      (quatLambdaMin_le_quatLambdaMax hP.isHermitian)
  refine le_of_sq_le_sq ?_ (mul_nonneg hmax_nonneg (norm_nonneg x))
  rw [mul_pow, norm_sq_mulVec_eq_sum_eigenbasis hP.isHermitian x,
    norm_sq_eq_sum_eigenbasis hP.isHermitian x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have heig_pos : 0 ≤ (phiMat_isHermitian hP.isHermitian).eigenvalues i :=
    (quatLambdaMin_pos_of_quatPosDef hP).le.trans
      (quatLambdaMin_le_eigenvalues hP.isHermitian i)
  have hsq : ((phiMat_isHermitian hP.isHermitian).eigenvalues i) ^ 2 ≤
      quatLambdaMax hP.isHermitian ^ 2 :=
    sq_le_sq' (by linarith) (eigenvalues_le_quatLambdaMax hP.isHermitian i)
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Quadratic bound
$\mathrm{Re}(x^* P^2 x) \le \frac{\lambda_{\max}(P)^2}{\lambda_{\min}(P)}\,\mathrm{Re}(x^* P x)$
for positive definite $P \succ 0$. -/
theorem re_star_dotProduct_mul_mulVec_le_of_quatPosDef {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {P : Matrix n n ℍ} (hP : QuatPosDef P) (x : QuatVec n) :
    (star x.ofLp ⬝ᵥ ((P * P) *ᵥ x.ofLp)).re ≤
      (quatLambdaMax hP.isHermitian ^ 2 / quatLambdaMin hP.isHermitian) *
        (star x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)).re := by
  have hmin_pos : 0 < quatLambdaMin hP.isHermitian := quatLambdaMin_pos_of_quatPosDef hP
  have hmax_nn : 0 ≤ quatLambdaMax hP.isHermitian :=
    hmin_pos.le.trans (quatLambdaMin_le_quatLambdaMax hP.isHermitian)
  rw [div_mul_eq_mul_div, le_div_iff₀ hmin_pos,
    re_quadForm_sq_eq_norm_sq_mulVec hP.isHermitian x,
    norm_sq_mulVec_eq_sum_eigenbasis hP.isHermitian x,
    re_quadForm_eq_sum_eigenbasis hP.isHermitian x, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hmin_le := quatLambdaMin_le_eigenvalues hP.isHermitian i
  have hi_nn : 0 ≤ (phiMat_isHermitian hP.isHermitian).eigenvalues i := hmin_pos.le.trans hmin_le
  have hsq_le : ((phiMat_isHermitian hP.isHermitian).eigenvalues i) ^ 2 ≤
      quatLambdaMax hP.isHermitian ^ 2 :=
    sq_le_sq' (by linarith) (eigenvalues_le_quatLambdaMax hP.isHermitian i)
  have h1 := mul_le_mul_of_nonneg_left hmin_le
    (sq_nonneg ((phiMat_isHermitian hP.isHermitian).eigenvectorBasis.repr (phiVec n x) i *
      (phiMat_isHermitian hP.isHermitian).eigenvalues i))
  have h2 := mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hi_nn
    (sq_nonneg ((phiMat_isHermitian hP.isHermitian).eigenvectorBasis.repr (phiVec n x) i)))
  linarith

/-- General Hermitian operator norm bound:
$\|P x\| \le \max\{|\lambda_{\max}(P)|, |\lambda_{\min}(P)|\}\,\|x\|$. -/
theorem norm_mulVec_le_max_abs_eigenvalues {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {P : Matrix n n ℍ} (hP : P.IsHermitian) (x : QuatVec n) :
    ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ≤
      max |quatLambdaMax hP| |quatLambdaMin hP| * ‖x‖ := by
  have hM_nonneg : 0 ≤ max |quatLambdaMax hP| |quatLambdaMin hP| :=
    le_max_of_le_left (abs_nonneg _)
  refine le_of_sq_le_sq ?_ (mul_nonneg hM_nonneg (norm_nonneg x))
  rw [mul_pow, norm_sq_mulVec_eq_sum_eigenbasis hP x, norm_sq_eq_sum_eigenbasis hP x,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have habs : |(phiMat_isHermitian hP).eigenvalues i| ≤
      max |quatLambdaMax hP| |quatLambdaMin hP| := by
    rw [abs_le]
    refine ⟨?_, (eigenvalues_le_quatLambdaMax hP i).trans
      ((le_abs_self _).trans (le_max_left _ _))⟩
    exact (neg_le_neg (le_max_right |quatLambdaMax hP| |quatLambdaMin hP|)).trans
      ((neg_abs_le _).trans (quatLambdaMin_le_eigenvalues hP i))
  have hsq : ((phiMat_isHermitian hP).eigenvalues i) ^ 2 ≤
      (max |quatLambdaMax hP| |quatLambdaMin hP|) ^ 2 := by
    have hnn : 0 ≤ max |quatLambdaMax hP| |quatLambdaMin hP| +
        |(phiMat_isHermitian hP).eigenvalues i| :=
      add_nonneg hM_nonneg (abs_nonneg _)
    simpa [sq_abs] using sq_le_sq' (by linarith) habs
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Exact operator norm formula for Hermitian $P$:
$\|P\|_{\mathrm{op}} = \max\{|\lambda_{\max}(P)|, |\lambda_{\min}(P)|\}$. -/
theorem opNorm_quatMulVecCLM_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {P : Matrix n n ℍ} (hP : P.IsHermitian) :
    ‖(quatMulVecCLM P).restrictScalars ℝ‖ = max |quatLambdaMax hP| |quatLambdaMin hP| := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (abs_nonneg _))
      (norm_mulVec_le_max_abs_eigenvalues hP)) ?_
  let hM := phiMat_isHermitian hP
  have h_eig_le : ∀ i : Fin 4 × n,
      |hM.eigenvalues i| ≤ ‖(quatMulVecCLM P).restrictScalars ℝ‖ := by
    intro i
    let x : QuatVec n := (phiVec n).symm (hM.eigenvectorBasis i)
    have hx : ‖x‖ = 1 := by
      rw [(phiVec n).symm.norm_map]; exact hM.eigenvectorBasis.orthonormal.1 i
    have hPx : ‖quatMulVecCLM P x‖ = |hM.eigenvalues i| := by
      rw [quatMulVecCLM_apply, ← (phiVec n).norm_map, phiVec_mulVec,
        (phiVec n).apply_symm_apply]
      have hvec : WithLp.toLp 2 (phiMat P *ᵥ (hM.eigenvectorBasis i).ofLp) =
          hM.eigenvalues i • hM.eigenvectorBasis i := by
        ext p : 1; simp [hM.mulVec_eigenvectorBasis i]
      rw [hvec, norm_smul, Real.norm_eq_abs, hM.eigenvectorBasis.orthonormal.1 i, mul_one]
    have hbound := ((quatMulVecCLM P).restrictScalars ℝ).le_opNorm x
    change ‖quatMulVecCLM P x‖ ≤ ‖(quatMulVecCLM P).restrictScalars ℝ‖ * ‖x‖ at hbound
    rw [hx, hPx, mul_one] at hbound
    exact hbound
  obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hM.eigenvalues
  obtain ⟨imin, _, himin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hM.eigenvalues
  rw [quatLambdaMax_def, quatLambdaMin_def, himax, himin, max_le_iff]
  exact ⟨h_eig_le imax, h_eig_le imin⟩

/-- Sharpness witness: for $P = -1 \in M_1(\mathbb{H})$, $P$ is Hermitian with
$\lambda_{\max}(P) = -1$, so $\|P x\| \le \lambda_{\max}(P)\,\|x\|$ fails. -/
theorem exists_hermitian_norm_mulVec_gt_lambdaMax :
    ∃ (P : Matrix (Fin 1) (Fin 1) ℍ) (hP : P.IsHermitian) (x : QuatVec (Fin 1)),
      quatLambdaMax hP * ‖x‖ < ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ := by
  let P : Matrix (Fin 1) (Fin 1) ℍ := -1
  have hP : P.IsHermitian := by simp [P, Matrix.IsHermitian]
  let hM := phiMat_isHermitian hP
  have heig : ∀ i : Fin 4 × Fin 1, hM.eigenvalues i = -1 := by
    intro i
    have hphi : phiMat P = -1 := by simp [P]
    have hmul : phiMat P *ᵥ (hM.eigenvectorBasis i).ofLp = -(hM.eigenvectorBasis i).ofLp := by
      simp only [hphi, Matrix.neg_mulVec, Matrix.one_mulVec]
    have hdot : (hM.eigenvectorBasis i).ofLp ⬝ᵥ (hM.eigenvectorBasis i).ofLp = 1 := by
      have hn := real_inner_self_eq_norm_sq (hM.eigenvectorBasis i)
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        hM.eigenvectorBasis.orthonormal.1 i, one_pow] at hn
      exact hn
    rw [hM.eigenvalues_eq i, hmul, dotProduct_neg]
    simp [hdot]
  have hlmax : quatLambdaMax hP = -1 := by
    rw [quatLambdaMax_def]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (heig i).le)
      ((heig (0, 0)).symm.le.trans (Finset.le_sup' _ (Finset.mem_univ (0, 0))))
  let x : QuatVec (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℍ))
  have hx : ‖x‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [x]
  have hPx : ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ = 1 := by
    have h_eq : WithLp.toLp 2 (P *ᵥ x.ofLp) = -x := by
      ext i : 1
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp [P, x, Matrix.mulVec, dotProduct]
    rw [h_eq, norm_neg, hx]
  refine ⟨P, hP, x, ?_⟩
  rw [hlmax, hx, hPx]
  norm_num

end HermitianSpectrum

/-! ### Section 2.6: Carathéodory Selection and GOSL Characterization of the Jacobi Defect -/

section JacobiDefectAndGOSL

/-- Trilinear Jacobiator
$\mathcal{J}(x, y, z) = \mathcal{L}(x, \mathcal{L}(y, z)) + \mathcal{L}(y, \mathcal{L}(z, x)) +
\mathcal{L}(z, \mathcal{L}(x, y))$. -/
def quatJacobi {n : Type*}
    (L : QuatVec n → QuatVec n → QuatVec n) (x y z : QuatVec n) : QuatVec n :=
  L x (L y z) + L y (L z x) + L z (L x y)

theorem quatJacobi_def {n : Type*}
    (L : QuatVec n → QuatVec n → QuatVec n) (x y z : QuatVec n) :
    quatJacobi L x y z = L x (L y z) + L y (L z x) + L z (L x y) :=
  rfl

/-- Time-dependent quasi-Lie bracket family $\mathcal{L}(x, y, t)$ with Jacobiator constant
$C_2 > 0$. -/
def IsQuasiLieFamily {n : Type*} [Fintype n]
    (L : QuatVec n → QuatVec n → ℝ → QuatVec n) (C₂ : ℝ) : Prop :=
  0 < C₂ ∧
  (∀ t x₁ x₂ y, L (x₁ + x₂) y t = L x₁ y t + L x₂ y t) ∧
  (∀ t (r : ℝ) x y, L (r • x) y t = r • L x y t) ∧
  (∀ t x y₁ y₂, L x (y₁ + y₂) t = L x y₁ t + L x y₂ t) ∧
  (∀ t (r : ℝ) x y, L x (r • y) t = r • L x y t) ∧
  (∀ t x y, L x y t = -L y x t) ∧
  (∀ t, 0 ≤ t → ∀ x y z,
    ‖quatJacobi (fun a b ↦ L a b t) x y z‖ ≤ 6 * C₂ * ‖x‖ * ‖y‖ * ‖z‖)

/-- Carathéodory regularity of the shifted Jacobiator map
$(x, \xi_1, \xi_2, t) \mapsto \mathcal{J}(x, x + \xi_1, x + \xi_2, t)$. -/
def IsCaratheodoryJacobi {n : Type*}
    (L : QuatVec n → QuatVec n → ℝ → QuatVec n) : Prop :=
  (∀ ξ₁ ξ₂ : QuatVec n,
    Measurable fun xt : QuatVec n × ℝ ↦
      quatJacobi (fun a b ↦ L a b xt.2) xt.1 (xt.1 + ξ₁) (xt.1 + ξ₂)) ∧
  (∀ (x : QuatVec n) (t : ℝ),
    Continuous fun ξ : QuatVec n × QuatVec n ↦
      quatJacobi (fun a b ↦ L a b t) x (x + ξ.1) (x + ξ.2))

/-- Worst-case projected Jacobi defect
$\bar{\delta}(x, t) := \sup_{\|\xi_i\| \le \varepsilon^*}
\|\Pi_{\mathrm{Im}(B)}[\mathcal{J}(x, x + \xi_1, x + \xi_2, t)]\|$. -/
noncomputable def deltaBar {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (L : QuatVec n → QuatVec n → ℝ → QuatVec n)
    (εStar : ℝ) (x : QuatVec n) (t : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ ξ₁ ξ₂ : QuatVec n, ‖ξ₁‖ ≤ εStar ∧ ‖ξ₂‖ ≤ εStar ∧
    r = ‖quatProj B (quatJacobi (fun a b ↦ L a b t) x (x + ξ₁) (x + ξ₂))‖}

/-- Uniform a priori upper bound
$\bar{\delta}_{\max} := 6 C_2 M_{\mathcal{X}}^{\mathrm{prior}}
(M_{\mathcal{X}}^{\mathrm{prior}} + \varepsilon^*)^2$. -/
def deltaBarMax (C₂ MXprior εStar : ℝ) : ℝ :=
  6 * C₂ * MXprior * (MXprior + εStar) ^ 2

theorem deltaBarMax_def (C₂ MXprior εStar : ℝ) :
    deltaBarMax C₂ MXprior εStar = 6 * C₂ * MXprior * (MXprior + εStar) ^ 2 :=
  rfl

/-- Projected Jacobi defect vector
$\delta(x, t) := \Pi_{\mathrm{Im}(B)}[\mathcal{J}(x, x + \xi_1^*(x, t),
x + \xi_2^*(x, t), t)]$. -/
noncomputable def deltaProj {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (L : QuatVec n → QuatVec n → ℝ → QuatVec n)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n)
    (x : QuatVec n) (t : ℝ) : QuatVec n :=
  quatProj B
    (quatJacobi (fun a b ↦ L a b t) x (x + (ξStar (x, t)).1) (x + (ξStar (x, t)).2))

theorem deltaProj_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (L : QuatVec n → QuatVec n → ℝ → QuatVec n)
    (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n)
    (x : QuatVec n) (t : ℝ) :
    deltaProj B L ξStar x t = quatProj B
      (quatJacobi (fun a b ↦ L a b t) x (x + (ξStar (x, t)).1) (x + (ξStar (x, t)).2)) :=
  rfl

/-- Existence of a jointly Borel measurable argmax selection
$\xi^*(x, t) = (\xi_1^*(x, t), \xi_2^*(x, t)) \in \overline{B}_{\varepsilon^*} \times
\overline{B}_{\varepsilon^*}$ attaining $\bar{\delta}(x, t)$ everywhere. -/
theorem exists_measurable_defect_selection {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (L : QuatVec n → QuatVec n → ℝ → QuatVec n)
    (h_car : IsCaratheodoryJacobi L) {εStar : ℝ} (hε : 0 ≤ εStar) :
    ∃ ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n,
      Measurable ξStar ∧
      (∀ x t, ξStar (x, t) ∈
        Metric.closedBall (0 : QuatVec n) εStar ×ˢ Metric.closedBall (0 : QuatVec n) εStar) ∧
      (∀ x t, ‖deltaProj B L ξStar x t‖ = deltaBar B L εStar x t) := by
  let K : Set (QuatVec n × QuatVec n) :=
    Metric.closedBall (0 : QuatVec n) εStar ×ˢ Metric.closedBall (0 : QuatVec n) εStar
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : QuatVec n) εStar).prod
      (isCompact_closedBall (0 : QuatVec n) εStar)
  have hK_ne : K.Nonempty := ⟨(0, 0), by simp [K, hε]⟩
  let f : QuatVec n × ℝ → QuatVec n × QuatVec n → ℝ := fun xt ξ ↦
    ‖quatProj B (quatJacobi (fun a b ↦ L a b xt.2) xt.1 (xt.1 + ξ.1) (xt.1 + ξ.2))‖
  have hf_meas : ∀ ξ ∈ K, Measurable (fun xt ↦ f xt ξ) := fun ξ _ ↦
    continuous_norm.measurable.comp ((quatProj B).continuous.measurable.comp (h_car.1 ξ.1 ξ.2))
  have hf_cont : ∀ xt, ContinuousOn (f xt) K := fun xt ↦
    (continuous_norm.comp ((quatProj B).continuous.comp (h_car.2 xt.1 xt.2))).continuousOn
  obtain ⟨ξStar, hξ_meas, hξ_mem, hξ_max⟩ :=
    PaperLib.MeasureTheory.exists_measurable_mem_argmaxOn_of_caratheodory
      hK_comp hK_ne hf_meas hf_cont
  refine ⟨ξStar, hξ_meas, fun x t ↦ hξ_mem (x, t), fun x t ↦ ?_⟩
  let S : Set ℝ := {r : ℝ | ∃ ξ₁ ξ₂ : QuatVec n, ‖ξ₁‖ ≤ εStar ∧ ‖ξ₂‖ ≤ εStar ∧
    r = ‖quatProj B (quatJacobi (fun a b ↦ L a b t) x (x + ξ₁) (x + ξ₂))‖}
  have hS_ne : S.Nonempty := ⟨f (x, t) (0, 0), 0, 0, by simp [hε], by simp [hε], rfl⟩
  have hS_bdd : BddAbove S := ⟨f (x, t) (ξStar (x, t)), by
    rintro r ⟨ξ₁, ξ₂, h₁, h₂, rfl⟩
    exact hξ_max (x, t) (ξ₁, ξ₂) ⟨by simpa using h₁, by simpa using h₂⟩⟩
  have hmem_S : f (x, t) (ξStar (x, t)) ∈ S := by
    obtain ⟨h₁, h₂⟩ := hξ_mem (x, t)
    exact ⟨(ξStar (x, t)).1, (ξStar (x, t)).2, by simpa using h₁, by simpa using h₂, rfl⟩
  exact le_antisymm (le_csSup hS_bdd hmem_S) (csSup_le hS_ne fun r ⟨ξ₁, ξ₂, h₁, h₂, hr⟩ ↦
    hr ▸ hξ_max (x, t) (ξ₁, ξ₂) ⟨by simpa using h₁, by simpa using h₂⟩)

/-- Joint Borel measurability of $(x, t) \mapsto \delta(x, t)$ for any measurable selection
$\xi^*$. -/
theorem measurable_deltaProj {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (L : QuatVec n → QuatVec n → ℝ → QuatVec n)
    (h_car : IsCaratheodoryJacobi L)
    {ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n} (hξ_meas : Measurable ξStar) :
    Measurable fun xt : QuatVec n × ℝ ↦ deltaProj B L ξStar xt.1 xt.2 := by
  let g : QuatVec n × ℝ → QuatVec n × QuatVec n → QuatVec n := fun xt ξ ↦
    quatProj B (quatJacobi (fun a b ↦ L a b xt.2) xt.1 (xt.1 + ξ.1) (xt.1 + ξ.2))
  have hg : MeasureTheory.IsCaratheodoryMap g :=
    ⟨fun xt ↦ (quatProj B).continuous.comp (h_car.2 xt.1 xt.2),
     fun ξ ↦ (quatProj B).continuous.measurable.comp (h_car.1 ξ.1 ξ.2)⟩
  exact hg.measurable_comp hξ_meas

private theorem norm_quatProj_jacobi_le_deltaBarMax {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec)
    (L : QuatVec n → QuatVec n → ℝ → QuatVec n) {C₂ : ℝ} (hL : IsQuasiLieFamily L C₂)
    {MX MXprior εStar t : ℝ} (hMX : MX ≤ MXprior) (ht : 0 ≤ t)
    {x ξ₁ ξ₂ : QuatVec n} (hx : x ∈ Metric.closedBall (0 : QuatVec n) MX)
    (hξ₁ : ξ₁ ∈ Metric.closedBall (0 : QuatVec n) εStar)
    (hξ₂ : ξ₂ ∈ Metric.closedBall (0 : QuatVec n) εStar) :
    ‖quatProj B (quatJacobi (fun a b ↦ L a b t) x (x + ξ₁) (x + ξ₂))‖ ≤
      deltaBarMax C₂ MXprior εStar := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx hξ₁ hξ₂
  have hx_prior : ‖x‖ ≤ MXprior := hx.trans hMX
  have h1 : ‖x + ξ₁‖ ≤ MXprior + εStar := (norm_add_le x ξ₁).trans (add_le_add hx_prior hξ₁)
  have h2 : ‖x + ξ₂‖ ≤ MXprior + εStar := (norm_add_le x ξ₂).trans (add_le_add hx_prior hξ₂)
  have hproj : ‖quatProj B (quatJacobi (fun a b ↦ L a b t) x (x + ξ₁) (x + ξ₂))‖ ≤
      ‖quatJacobi (fun a b ↦ L a b t) x (x + ξ₁) (x + ξ₂)‖ :=
    ((quatProj B).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (opNorm_quatProj_le_one B hB) (norm_nonneg _)).trans_eq
        (one_mul _))
  have hjac := hL.2.2.2.2.2.2 t ht x (x + ξ₁) (x + ξ₂)
  have hC₂ : 0 ≤ 6 * C₂ := by linarith [hL.1]
  have hx_nn : 0 ≤ ‖x‖ := norm_nonneg x
  have h1_nn : 0 ≤ ‖x + ξ₁‖ := norm_nonneg (x + ξ₁)
  have h2_nn : 0 ≤ ‖x + ξ₂‖ := norm_nonneg (x + ξ₂)
  have hprod : 6 * C₂ * ‖x‖ * ‖x + ξ₁‖ * ‖x + ξ₂‖ ≤ deltaBarMax C₂ MXprior εStar := by
    rw [deltaBarMax_def, sq, ← mul_assoc (6 * C₂ * MXprior)]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hx_prior hC₂) h1 h1_nn
      (mul_nonneg hC₂ (hx_nn.trans hx_prior))) h2 h2_nn
      (mul_nonneg (mul_nonneg hC₂ (hx_nn.trans hx_prior)) (h1_nn.trans h1))
  exact hproj.trans (hjac.trans hprod)

/-- Uniform bound $\|\delta(x, t)\| \le \bar{\delta}_{\max}$ on $\overline{B}_{M_{\mathcal{X}}}$
when $M_{\mathcal{X}} \le M_{\mathcal{X}}^{\mathrm{prior}}$. -/
theorem norm_deltaProj_le_deltaBarMax {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec)
    (L : QuatVec n → QuatVec n → ℝ → QuatVec n) {C₂ : ℝ} (hL : IsQuasiLieFamily L C₂)
    {MX MXprior εStar t : ℝ} (hMX : MX ≤ MXprior) (ht : 0 ≤ t)
    {ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n}
    (hξ_mem : ∀ y, ξStar (y, t) ∈
      Metric.closedBall (0 : QuatVec n) εStar ×ˢ Metric.closedBall (0 : QuatVec n) εStar)
    {x : QuatVec n} (hx : x ∈ Metric.closedBall (0 : QuatVec n) MX) :
    ‖deltaProj B L ξStar x t‖ ≤ deltaBarMax C₂ MXprior εStar :=
  norm_quatProj_jacobi_le_deltaBarMax B hB L hL hMX ht hx (hξ_mem x).1 (hξ_mem x).2

/-- Generalized One-Sided Lipschitz (GOSL) condition on $S \subseteq \mathbb{H}^n$:
$\ell_f \ge 0$ and $\langle f(x) - f(z), x - z \rangle_{\mathbb{R}} \le
\rho\,\|x - z\|^2 + \ell_f\,\|x - z\|$ for all $x, z \in S$. -/
def IsGOSL {n : Type*} [Fintype n] (f : QuatVec n → QuatVec n) (S : Set (QuatVec n))
    (ρ ℓ : ℝ) : Prop :=
  0 ≤ ℓ ∧ ∀ x ∈ S, ∀ z ∈ S, quatInner (f x - f z) (x - z) ≤ ρ * ‖x - z‖ ^ 2 + ℓ * ‖x - z‖

theorem isGOSL_def {n : Type*} [Fintype n] (f : QuatVec n → QuatVec n) (S : Set (QuatVec n))
    (ρ ℓ : ℝ) : IsGOSL f S ρ ℓ ↔
      0 ≤ ℓ ∧ ∀ x ∈ S, ∀ z ∈ S, quatInner (f x - f z) (x - z) ≤ ρ * ‖x - z‖ ^ 2 + ℓ * ‖x - z‖ :=
  Iff.rfl

/-- Base trilinear GOSL coefficient
$\rho_\delta := 6 C_2 (M_{\mathcal{X}} + \varepsilon^*)(3 M_{\mathcal{X}} + \varepsilon^*)$. -/
def rhoDelta (C₂ MX εStar : ℝ) : ℝ := 6 * C₂ * (MX + εStar) * (3 * MX + εStar)

/-- Definitional formula for `rhoDelta`. -/
theorem rhoDelta_def (C₂ MX εStar : ℝ) :
    rhoDelta C₂ MX εStar = 6 * C₂ * (MX + εStar) * (3 * MX + εStar) := rfl

/-- Tight quadratic GOSL constant $\rho_\delta^{\mathrm{tight}} := 2 \rho_\delta$. -/
def rhoDeltaTight (C₂ MX εStar : ℝ) : ℝ := 2 * rhoDelta C₂ MX εStar

/-- Definitional formula for `rhoDeltaTight`. -/
theorem rhoDeltaTight_def (C₂ MX εStar : ℝ) :
    rhoDeltaTight C₂ MX εStar = 2 * rhoDelta C₂ MX εStar := rfl

/-- Tight affine GOSL constant $\ell_\delta^{\mathrm{tight}} := 4 \bar{\delta}_{\max}$. -/
def ellDeltaTight (C₂ MXprior εStar : ℝ) : ℝ := 4 * deltaBarMax C₂ MXprior εStar

/-- Definitional formula for `ellDeltaTight`. -/
theorem ellDeltaTight_def (C₂ MXprior εStar : ℝ) :
    ellDeltaTight C₂ MXprior εStar = 4 * deltaBarMax C₂ MXprior εStar := rfl

private theorem quatJacobi_add_fst {n : Type*}
    {L₀ : QuatVec n → QuatVec n → QuatVec n}
    (hadd₁ : ∀ u₁ u₂ v, L₀ (u₁ + u₂) v = L₀ u₁ v + L₀ u₂ v)
    (hadd₂ : ∀ u v₁ v₂, L₀ u (v₁ + v₂) = L₀ u v₁ + L₀ u v₂)
    (u₁ u₂ v w : QuatVec n) :
    quatJacobi L₀ (u₁ + u₂) v w = quatJacobi L₀ u₁ v w + quatJacobi L₀ u₂ v w := by
  simp only [quatJacobi_def, hadd₁, hadd₂]; abel

private theorem quatJacobi_cycle {n : Type*}
    (L₀ : QuatVec n → QuatVec n → QuatVec n) (u v w : QuatVec n) :
    quatJacobi L₀ u v w = quatJacobi L₀ v w u := by
  simp only [quatJacobi_def]; abel

private theorem quatJacobi_add_snd {n : Type*}
    {L₀ : QuatVec n → QuatVec n → QuatVec n}
    (hadd₁ : ∀ u₁ u₂ v, L₀ (u₁ + u₂) v = L₀ u₁ v + L₀ u₂ v)
    (hadd₂ : ∀ u v₁ v₂, L₀ u (v₁ + v₂) = L₀ u v₁ + L₀ u v₂)
    (u v₁ v₂ w : QuatVec n) :
    quatJacobi L₀ u (v₁ + v₂) w = quatJacobi L₀ u v₁ w + quatJacobi L₀ u v₂ w := by
  simp only [quatJacobi_def, hadd₁, hadd₂]; abel

private theorem quatJacobi_add_thd {n : Type*}
    {L₀ : QuatVec n → QuatVec n → QuatVec n}
    (hadd₁ : ∀ u₁ u₂ v, L₀ (u₁ + u₂) v = L₀ u₁ v + L₀ u₂ v)
    (hadd₂ : ∀ u v₁ v₂, L₀ u (v₁ + v₂) = L₀ u v₁ + L₀ u v₂)
    (u v w₁ w₂ : QuatVec n) :
    quatJacobi L₀ u v (w₁ + w₂) = quatJacobi L₀ u v w₁ + quatJacobi L₀ u v w₂ := by
  simp only [quatJacobi_def, hadd₁, hadd₂]; abel

private theorem quatJacobi_self_fst {n : Type*}
    {L₀ : QuatVec n → QuatVec n → QuatVec n}
    (hsmul₂ : ∀ (r : ℝ) u v, L₀ u (r • v) = r • L₀ u v)
    (hskew : ∀ u v, L₀ u v = -L₀ v u) (u v : QuatVec n) :
    quatJacobi L₀ u u v = 0 := by
  have huu : L₀ u u = 0 := by
    have h2 : (2 : ℝ) • L₀ u u = 0 := by
      rw [two_smul]
      conv_lhs => rhs; rw [hskew u u]
      exact add_neg_cancel _
    rcases smul_eq_zero.mp h2 with h20 | h0
    · norm_num at h20
    · exact h0
  have hneg : L₀ u (L₀ v u) = -L₀ u (L₀ u v) := by
    rw [hskew v u, ← neg_one_smul ℝ (L₀ u v), hsmul₂, neg_one_smul]
  have hzero : L₀ v (L₀ u u) = 0 := by rw [huu]; simpa using hsmul₂ 0 v 0
  rw [quatJacobi_def, hneg, hzero, add_neg_cancel, zero_add]

private theorem quatJacobi_shift_diff {n : Type*}
    {L₀ : QuatVec n → QuatVec n → QuatVec n}
    (hadd₁ : ∀ u₁ u₂ v, L₀ (u₁ + u₂) v = L₀ u₁ v + L₀ u₂ v)
    (hadd₂ : ∀ u v₁ v₂, L₀ u (v₁ + v₂) = L₀ u v₁ + L₀ u v₂)
    (hsmul₂ : ∀ (r : ℝ) u v, L₀ u (r • v) = r • L₀ u v)
    (hskew : ∀ u v, L₀ u v = -L₀ v u) (a b c h : QuatVec n) :
    quatJacobi L₀ (a + h) (b + h) (c + h) - quatJacobi L₀ a b c =
      quatJacobi L₀ h b c + quatJacobi L₀ a h c + quatJacobi L₀ a b h := by
  have hhhc : quatJacobi L₀ h h c = 0 := quatJacobi_self_fst hsmul₂ hskew h c
  have hhbh : quatJacobi L₀ h b h = 0 := by
    rw [quatJacobi_cycle, quatJacobi_cycle]; exact quatJacobi_self_fst hsmul₂ hskew h b
  have hahh : quatJacobi L₀ a h h = 0 := by
    rw [quatJacobi_cycle]; exact quatJacobi_self_fst hsmul₂ hskew h a
  have hhhh : quatJacobi L₀ h h h = 0 := quatJacobi_self_fst hsmul₂ hskew h h
  rw [quatJacobi_add_fst hadd₁ hadd₂, quatJacobi_add_snd hadd₁ hadd₂,
    quatJacobi_add_snd hadd₁ hadd₂, quatJacobi_add_thd hadd₁ hadd₂,
    quatJacobi_add_thd hadd₁ hadd₂, quatJacobi_add_thd hadd₁ hadd₂,
    quatJacobi_add_thd hadd₁ hadd₂, hhhc, hhbh, hahh, hhhh]
  abel

private theorem norm_frozen_diff_le {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec)
    (L : QuatVec n → QuatVec n → ℝ → QuatVec n) {C₂ : ℝ} (hL : IsQuasiLieFamily L C₂)
    {MX εStar t : ℝ} (hε : 0 ≤ εStar) (hMX₀ : 0 ≤ MX) (ht : 0 ≤ t)
    {x z ξ₁ ξ₂ : QuatVec n}
    (hz : z ∈ Metric.closedBall (0 : QuatVec n) MX)
    (hξ₁ : ξ₁ ∈ Metric.closedBall (0 : QuatVec n) εStar)
    (hξ₂ : ξ₂ ∈ Metric.closedBall (0 : QuatVec n) εStar) :
    ‖quatProj B (quatJacobi (fun a b ↦ L a b t) x (x + ξ₁) (x + ξ₂)) -
      quatProj B (quatJacobi (fun a b ↦ L a b t) z (z + ξ₁) (z + ξ₂))‖ ≤
      rhoDelta C₂ MX εStar * ‖x - z‖ := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz hξ₁ hξ₂
  let h : QuatVec n := x - z
  have hx_eq : x = z + h := (add_sub_cancel z x).symm
  have hdiff : quatJacobi (fun a b ↦ L a b t) x (x + ξ₁) (x + ξ₂) -
      quatJacobi (fun a b ↦ L a b t) z (z + ξ₁) (z + ξ₂) =
      quatJacobi (fun a b ↦ L a b t) h (z + ξ₁) (z + ξ₂) +
      quatJacobi (fun a b ↦ L a b t) z h (z + ξ₂) +
      quatJacobi (fun a b ↦ L a b t) z (z + ξ₁) h := by
    rw [hx_eq, add_right_comm z h ξ₁, add_right_comm z h ξ₂]
    exact quatJacobi_shift_diff (hL.2.1 t) (hL.2.2.2.1 t) (hL.2.2.2.2.1 t)
      (hL.2.2.2.2.2.1 t) z (z + ξ₁) (z + ξ₂) h
  have hmap : quatProj B (quatJacobi (fun a b ↦ L a b t) x (x + ξ₁) (x + ξ₂)) -
      quatProj B (quatJacobi (fun a b ↦ L a b t) z (z + ξ₁) (z + ξ₂)) =
      quatProj B (quatJacobi (fun a b ↦ L a b t) x (x + ξ₁) (x + ξ₂) -
        quatJacobi (fun a b ↦ L a b t) z (z + ξ₁) (z + ξ₂)) :=
    (map_sub (quatProj B) _ _).symm
  have hC₂ : 0 ≤ 6 * C₂ := by linarith [hL.1]
  have hMε : 0 ≤ MX + εStar := add_nonneg hMX₀ hε
  have hz1 : ‖z + ξ₁‖ ≤ MX + εStar := (norm_add_le z ξ₁).trans (add_le_add hz hξ₁)
  have hz2 : ‖z + ξ₂‖ ≤ MX + εStar := (norm_add_le z ξ₂).trans (add_le_add hz hξ₂)
  have h12 : ‖z + ξ₁‖ * ‖z + ξ₂‖ ≤ (MX + εStar) ^ 2 := by
    rw [sq]; exact mul_le_mul hz1 hz2 (norm_nonneg _) hMε
  have h02 : ‖z‖ * ‖z + ξ₂‖ ≤ MX * (MX + εStar) := mul_le_mul hz hz2 (norm_nonneg _) hMX₀
  have h01 : ‖z‖ * ‖z + ξ₁‖ ≤ MX * (MX + εStar) := mul_le_mul hz hz1 (norm_nonneg _) hMX₀
  have hb1 : ‖quatJacobi (fun a b ↦ L a b t) h (z + ξ₁) (z + ξ₂)‖ ≤
      6 * C₂ * (MX + εStar) ^ 2 * ‖h‖ :=
    (hL.2.2.2.2.2.2 t ht h (z + ξ₁) (z + ξ₂)).trans
      (le_of_eq_of_le (by ring)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 hC₂) (norm_nonneg h)))
  have hb2 : ‖quatJacobi (fun a b ↦ L a b t) z h (z + ξ₂)‖ ≤
      6 * C₂ * MX * (MX + εStar) * ‖h‖ :=
    (hL.2.2.2.2.2.2 t ht z h (z + ξ₂)).trans
      (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right
        (le_of_le_of_eq (mul_le_mul_of_nonneg_left h02 hC₂) (by ring)) (norm_nonneg h)))
  have hb3 : ‖quatJacobi (fun a b ↦ L a b t) z (z + ξ₁) h‖ ≤
      6 * C₂ * MX * (MX + εStar) * ‖h‖ :=
    (hL.2.2.2.2.2.2 t ht z (z + ξ₁) h).trans
      (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right
        (le_of_le_of_eq (mul_le_mul_of_nonneg_left h01 hC₂) (by ring)) (norm_nonneg h)))
  have hJ_norm : ‖quatJacobi (fun a b ↦ L a b t) x (x + ξ₁) (x + ξ₂) -
      quatJacobi (fun a b ↦ L a b t) z (z + ξ₁) (z + ξ₂)‖ ≤
      rhoDelta C₂ MX εStar * ‖h‖ := by
    rw [hdiff]
    have htri : ‖quatJacobi (fun a b ↦ L a b t) h (z + ξ₁) (z + ξ₂) +
        quatJacobi (fun a b ↦ L a b t) z h (z + ξ₂) +
        quatJacobi (fun a b ↦ L a b t) z (z + ξ₁) h‖ ≤
        ‖quatJacobi (fun a b ↦ L a b t) h (z + ξ₁) (z + ξ₂)‖ +
        ‖quatJacobi (fun a b ↦ L a b t) z h (z + ξ₂)‖ +
        ‖quatJacobi (fun a b ↦ L a b t) z (z + ξ₁) h‖ :=
      (norm_add_le (quatJacobi (fun a b ↦ L a b t) h (z + ξ₁) (z + ξ₂) +
        quatJacobi (fun a b ↦ L a b t) z h (z + ξ₂))
        (quatJacobi (fun a b ↦ L a b t) z (z + ξ₁) h)).trans
        (add_le_add (norm_add_le _ _) le_rfl)
    have hsum : 6 * C₂ * (MX + εStar) ^ 2 * ‖h‖ + 6 * C₂ * MX * (MX + εStar) * ‖h‖ +
        6 * C₂ * MX * (MX + εStar) * ‖h‖ = rhoDelta C₂ MX εStar * ‖h‖ := by
      rw [rhoDelta]; ring
    linarith
  rw [hmap]
  have hop := (quatProj B).le_opNorm
    (quatJacobi (fun a b ↦ L a b t) x (x + ξ₁) (x + ξ₂) -
      quatJacobi (fun a b ↦ L a b t) z (z + ξ₁) (z + ξ₂))
  exact (hop.trans (mul_le_mul (opNorm_quatProj_le_one B hB) hJ_norm (norm_nonneg _)
    zero_le_one)).trans_eq (by simp [h])

/-- GOSL bound for the projected Jacobi defect $\delta(\cdot, t)$ on
$\overline{B}_{M_{\mathcal{X}}}$ with tight constants
$(\rho_\delta^{\mathrm{tight}}, \ell_\delta^{\mathrm{tight}})$. -/
theorem isGOSL_deltaProj {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec)
    (L : QuatVec n → QuatVec n → ℝ → QuatVec n) {C₂ : ℝ} (hL : IsQuasiLieFamily L C₂)
    {MX MXprior εStar t : ℝ} (hε : 0 ≤ εStar) (hMX₀ : 0 ≤ MX) (hMX : MX ≤ MXprior)
    (ht : 0 ≤ t) (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n)
    (hξ_mem : ∀ y, ξStar (y, t) ∈
      Metric.closedBall (0 : QuatVec n) εStar ×ˢ Metric.closedBall (0 : QuatVec n) εStar) :
    IsGOSL (fun x ↦ deltaProj B L ξStar x t) (Metric.closedBall (0 : QuatVec n) MX)
      (rhoDeltaTight C₂ MX εStar) (ellDeltaTight C₂ MXprior εStar) := by
  have hC₂_nn : 0 ≤ C₂ := hL.1.le
  have hMXp_nn : 0 ≤ MXprior := hMX₀.trans hMX
  have hMε_nn : 0 ≤ MXprior + εStar := add_nonneg hMXp_nn hε
  have hdb_nn : 0 ≤ deltaBarMax C₂ MXprior εStar := by rw [deltaBarMax_def]; positivity
  have hrho_nn : 0 ≤ rhoDelta C₂ MX εStar :=
    mul_nonneg (mul_nonneg (by positivity) (add_nonneg hMX₀ hε)) (by linarith)
  refine ⟨mul_nonneg (by norm_num) hdb_nn, fun x hx z hz ↦ ?_⟩
  let Gx := quatProj B
    (quatJacobi (fun a b ↦ L a b t) x (x + (ξStar (x, t)).1) (x + (ξStar (x, t)).2))
  let Gzx := quatProj B
    (quatJacobi (fun a b ↦ L a b t) x (x + (ξStar (z, t)).1) (x + (ξStar (z, t)).2))
  let Gz := quatProj B
    (quatJacobi (fun a b ↦ L a b t) z (z + (ξStar (z, t)).1) (z + (ξStar (z, t)).2))
  have hsplit : deltaProj B L ξStar x t - deltaProj B L ξStar z t = (Gx - Gzx) + (Gzx - Gz) := by
    change Gx - Gz = (Gx - Gzx) + (Gzx - Gz); abel
  rw [hsplit, quatInner_add_left]
  have hE_norm : ‖Gx - Gzx‖ ≤ 2 * deltaBarMax C₂ MXprior εStar := by
    have h1 := norm_quatProj_jacobi_le_deltaBarMax B hB L hL hMX ht hx (hξ_mem x).1 (hξ_mem x).2
    have h2 := norm_quatProj_jacobi_le_deltaBarMax B hB L hL hMX ht hx (hξ_mem z).1 (hξ_mem z).2
    linarith [norm_sub_le Gx Gzx]
  have hE_inner : quatInner (Gx - Gzx) (x - z) ≤
      2 * deltaBarMax C₂ MXprior εStar * ‖x - z‖ :=
    (quatInner_le_norm_mul_norm _ _).trans (mul_le_mul_of_nonneg_right hE_norm (norm_nonneg _))
  have hD_norm : ‖Gzx - Gz‖ ≤ rhoDelta C₂ MX εStar * ‖x - z‖ :=
    norm_frozen_diff_le B hB L hL hε hMX₀ ht hz (hξ_mem z).1 (hξ_mem z).2
  have hD_inner : quatInner (Gzx - Gz) (x - z) ≤ rhoDelta C₂ MX εStar * ‖x - z‖ ^ 2 :=
    ((quatInner_le_norm_mul_norm _ _).trans
      (mul_le_mul_of_nonneg_right hD_norm (norm_nonneg _))).trans_eq (by ring)
  have h1 : rhoDelta C₂ MX εStar * ‖x - z‖ ^ 2 ≤ rhoDeltaTight C₂ MX εStar * ‖x - z‖ ^ 2 := by
    rw [rhoDeltaTight]; nlinarith [sq_nonneg ‖x - z‖]
  have h2 : 2 * deltaBarMax C₂ MXprior εStar * ‖x - z‖ ≤
      ellDeltaTight C₂ MXprior εStar * ‖x - z‖ := by
    rw [ellDeltaTight]; nlinarith [norm_nonneg (x - z)]
  linarith

/-- State-independent maximizer sharpening: when $\xi^*(x, t) = \xi_0$ is independent of $x$,
the GOSL constant factors $2$ and $4$ collapse to $1$. -/
theorem isGOSL_deltaProj_of_stateIndependent {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℍ) (hB : Function.Injective B.mulVec)
    (L : QuatVec n → QuatVec n → ℝ → QuatVec n) {C₂ : ℝ} (hL : IsQuasiLieFamily L C₂)
    {MX MXprior εStar t : ℝ} (hε : 0 ≤ εStar) (hMX₀ : 0 ≤ MX) (hMX : MX ≤ MXprior)
    (ht : 0 ≤ t) (ξStar : QuatVec n × ℝ → QuatVec n × QuatVec n)
    (ξ₀ : QuatVec n × QuatVec n)
    (hξ₀ : ξ₀ ∈ Metric.closedBall (0 : QuatVec n) εStar ×ˢ Metric.closedBall (0 : QuatVec n) εStar)
    (hindep : ∀ y, ξStar (y, t) = ξ₀) :
    IsGOSL (fun x ↦ deltaProj B L ξStar x t) (Metric.closedBall (0 : QuatVec n) MX)
      (rhoDelta C₂ MX εStar) (deltaBarMax C₂ MXprior εStar) := by
  have hC₂_nn : 0 ≤ C₂ := hL.1.le
  have hMXp_nn : 0 ≤ MXprior := hMX₀.trans hMX
  have hMε_nn : 0 ≤ MXprior + εStar := add_nonneg hMXp_nn hε
  have hdb_nn : 0 ≤ deltaBarMax C₂ MXprior εStar := by rw [deltaBarMax_def]; positivity
  refine ⟨hdb_nn, fun x _hx z hz ↦ ?_⟩
  have hD_norm : ‖deltaProj B L ξStar x t - deltaProj B L ξStar z t‖ ≤
      rhoDelta C₂ MX εStar * ‖x - z‖ := by
    simp only [deltaProj_def, hindep]
    exact norm_frozen_diff_le B hB L hL hε hMX₀ ht hz hξ₀.1 hξ₀.2
  have hD_inner : quatInner (deltaProj B L ξStar x t - deltaProj B L ξStar z t) (x - z) ≤
      rhoDelta C₂ MX εStar * ‖x - z‖ ^ 2 :=
    ((quatInner_le_norm_mul_norm _ _).trans
      (mul_le_mul_of_nonneg_right hD_norm (norm_nonneg _))).trans_eq (by ring)
  linarith [mul_nonneg hdb_nn (norm_nonneg (x - z))]

/-- Exact algebraic ratio identity for $\rho_\delta^{\mathrm{tight}} / (12 C_2 (\varepsilon^*)^2)$.
-/
theorem rhoDeltaTight_div_eq {C₂ MX εStar : ℝ} (hC₂ : C₂ ≠ 0) (hε : εStar ≠ 0) :
    rhoDeltaTight C₂ MX εStar / (12 * C₂ * εStar ^ 2) =
      (1 + MX / εStar) * (1 + 3 * MX / εStar) := by
  rw [rhoDeltaTight_def, rhoDelta_def]; field_simp; ring

/-- Exact algebraic ratio identity for
$\ell_\delta^{\mathrm{tight}} / (24 C_2 M_{\mathcal{X}} (\varepsilon^*)^2)$. -/
theorem ellDeltaTight_div_eq {C₂ MX εStar : ℝ} (hC₂ : C₂ ≠ 0) (hMX : MX ≠ 0) (hε : εStar ≠ 0) :
    ellDeltaTight C₂ MX εStar / (24 * C₂ * MX * εStar ^ 2) = (1 + MX / εStar) ^ 2 := by
  rw [ellDeltaTight_def, deltaBarMax_def]; field_simp; ring

/-- Small-domain asymptotic limit
$\rho_\delta^{\mathrm{tight}} / (12 C_2 (\varepsilon^*)^2) \to 1$ as
$M_{\mathcal{X}} \to 0^+$. -/
theorem tendsto_rhoDeltaTight_div {C₂ εStar : ℝ} (hC₂ : C₂ ≠ 0) (hε : εStar ≠ 0) :
    Filter.Tendsto (fun MX : ℝ ↦ rhoDeltaTight C₂ MX εStar / (12 * C₂ * εStar ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  rw [show (fun MX : ℝ ↦ rhoDeltaTight C₂ MX εStar / (12 * C₂ * εStar ^ 2)) =
      fun MX : ℝ ↦ (1 + MX / εStar) * (1 + 3 * MX / εStar) from
    funext fun MX ↦ rhoDeltaTight_div_eq hC₂ hε]
  have h0 : ContinuousAt (fun MX : ℝ ↦ (1 + MX / εStar) * (1 + 3 * MX / εStar)) 0 :=
    (by fun_prop : Continuous _).continuousAt
  rw [ContinuousAt, show (1 + (0 : ℝ) / εStar) * (1 + 3 * 0 / εStar) = 1 by simp] at h0
  exact h0.mono_left nhdsWithin_le_nhds

/-- Small-domain asymptotic limit
$\ell_\delta^{\mathrm{tight}} / (24 C_2 M_{\mathcal{X}} (\varepsilon^*)^2) \to 1$ as
$M_{\mathcal{X}} \to 0^+$. -/
theorem tendsto_ellDeltaTight_div {C₂ εStar : ℝ} (hC₂ : C₂ ≠ 0) (hε : εStar ≠ 0) :
    Filter.Tendsto (fun MX : ℝ ↦ ellDeltaTight C₂ MX εStar / (24 * C₂ * MX * εStar ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hcont : Continuous fun MX : ℝ ↦ (1 + MX / εStar) ^ 2 := by fun_prop
  have h0 : ContinuousAt (fun MX : ℝ ↦ (1 + MX / εStar) ^ 2) 0 := hcont.continuousAt
  rw [ContinuousAt, show (1 + (0 : ℝ) / εStar) ^ 2 = 1 by simp] at h0
  refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with MX hMX
  exact (ellDeltaTight_div_eq hC₂ (ne_of_gt hMX) hε).symm

end JacobiDefectAndGOSL

/-! ### Quaternionic Sign Function and Filippov Regularization -/

section QuaternionicSignAndFilippov

/-- Quaternionic sign function $\mathrm{sgn}_{\mathbb{H}}(s) = s / \|s\|$ for $s \neq 0$,
and $0$ for $s = 0$. -/
noncomputable def quatSgn {ι : Type*} [Fintype ι] (s : QuatVec ι) : QuatVec ι := by
  classical
  exact if s = 0 then 0 else (‖s‖⁻¹ : ℝ) • s

@[simp]
theorem quatSgn_zero {ι : Type*} [Fintype ι] :
    quatSgn (0 : QuatVec ι) = 0 := by
  classical
  simp [quatSgn]

theorem quatSgn_of_ne_zero {ι : Type*} [Fintype ι] {s : QuatVec ι} (hs : s ≠ 0) :
    quatSgn s = (‖s‖⁻¹ : ℝ) • s := by
  classical
  rw [quatSgn, ite_eq_right_iff]
  intro h
  exact absurd h hs

/-- Unit norm property $\|\mathrm{sgn}_{\mathbb{H}}(s)\| = 1$ for $s \neq 0$. -/
theorem norm_quatSgn_of_ne_zero {ι : Type*} [Fintype ι] {s : QuatVec ι} (hs : s ≠ 0) :
    ‖quatSgn s‖ = 1 := by
  rw [quatSgn_of_ne_zero hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg s)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs)]

theorem norm_quatSgn_le_one {ι : Type*} [Fintype ι] (s : QuatVec ι) :
    ‖quatSgn s‖ ≤ 1 := by
  by_cases hs : s = 0
  · subst hs; simp
  · rw [norm_quatSgn_of_ne_zero hs]

/-- Inner product identity $\langle s, \mathrm{sgn}_{\mathbb{H}}(s) \rangle_{\mathbb{R}} =
\|s\|$. -/
@[simp]
theorem quatInner_self_quatSgn {ι : Type*} [Fintype ι] (s : QuatVec ι) :
    quatInner s (quatSgn s) = ‖s‖ := by
  by_cases hs : s = 0
  · subst hs; simp
  · rw [quatSgn_of_ne_zero hs, quatInner_smul_right, quatInner_self, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs), one_mul]

/-- Variational characterization: $\mathrm{sgn}_{\mathbb{H}}(s)$ maximizes
$\langle s, v \rangle_{\mathbb{R}}$ over the unit ball $\{v : \|v\| \le 1\}$. -/
theorem quatInner_le_quatInner_quatSgn {ι : Type*} [Fintype ι] (s v : QuatVec ι) (hv : ‖v‖ ≤ 1) :
    quatInner s v ≤ quatInner s (quatSgn s) := by
  rw [quatInner_self_quatSgn]
  exact (quatInner_le_norm_mul_norm s v).trans
    ((mul_le_mul_of_nonneg_left hv (norm_nonneg s)).trans_eq (mul_one ‖s‖))

/-- Uniqueness of the maximizer $\mathrm{sgn}_{\mathbb{H}}(s)$ on $\{v : \|v\| \le 1\}$
for $s \neq 0$. -/
theorem eq_quatSgn_of_quatInner_eq {ι : Type*} [Fintype ι] {s v : QuatVec ι}
    (hs : s ≠ 0) (hv : ‖v‖ ≤ 1) (heq : quatInner s v = quatInner s (quatSgn s)) :
    v = quatSgn s := by
  rw [quatInner_self_quatSgn] at heq
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hv_ge : 1 ≤ ‖v‖ := by
    have hle : ‖s‖ ≤ ‖s‖ * ‖v‖ := heq ▸ quatInner_le_norm_mul_norm s v
    nlinarith
  have hv_eq : ‖v‖ = 1 := le_antisymm hv hv_ge
  have hsq : ‖v - quatSgn s‖ ^ 2 = 0 := by
    rw [norm_sq_eq_quatInner, quatInner_sub_left, quatInner_sub_right, quatInner_sub_right,
      quatInner_self, quatInner_self, norm_quatSgn_of_ne_zero hs, hv_eq,
      quatSgn_of_ne_zero hs, quatInner_smul_right, quatInner_smul_left,
      quatInner_symm v s, heq, inv_mul_cancel₀ hs_pos.ne']
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- In $\mathbb{R}^{4m}$ with $m$ nonempty and $\eta \ge 0$, the convex hull of the sphere of
radius $\eta$ equals the closed ball of radius $\eta$. -/
theorem convexHull_sphere_eq_closedBall {m : Type*} [Fintype m] [Nonempty m]
    {η : ℝ} (hη : 0 ≤ η) :
    convexHull ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4 × m)) η) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4 × m)) η := by
  classical
  refine le_antisymm (convexHull_min Metric.sphere_subset_closedBall (convex_closedBall 0 η)) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rcases eq_or_lt_of_le hη with rfl | hη_pos
  · rw [norm_le_zero_iff.mp hx]
    exact subset_convexHull ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4 × m)) 0) (by simp)
  · obtain ⟨i₀⟩ := ‹Nonempty m›
    let e₀ : EuclideanSpace ℝ (Fin 4 × m) := WithLp.toLp 2 (Pi.single (0, i₀) (1 : ℝ))
    let e₁ : EuclideanSpace ℝ (Fin 4 × m) := WithLp.toLp 2 (Pi.single (1, i₀) (1 : ℝ))
    have he₀ : ‖e₀‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e₀, Pi.single_apply]
    have he₁ : ‖e₁‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e₁, Pi.single_apply]
    have he₀₁ : @inner ℝ (EuclideanSpace ℝ (Fin 4 × m)) _ e₀ e₁ = 0 := by
      rw [PiLp.inner_apply]; simp [e₀, e₁, Pi.single_apply]
    have hex_orth : ∃ u : EuclideanSpace ℝ (Fin 4 × m),
        ‖u‖ = 1 ∧ @inner ℝ (EuclideanSpace ℝ (Fin 4 × m)) _ x u = 0 := by
      by_cases hx0 : x = 0
      · exact ⟨e₀, he₀, by simp [hx0]⟩
      · have hx_sq_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0)
        let c₀ : ℝ := @inner ℝ (EuclideanSpace ℝ (Fin 4 × m)) _ e₀ x / ‖x‖ ^ 2
        let c₁ : ℝ := @inner ℝ (EuclideanSpace ℝ (Fin 4 × m)) _ e₁ x / ‖x‖ ^ 2
        let y₀ : EuclideanSpace ℝ (Fin 4 × m) := e₀ - c₀ • x
        let y₁ : EuclideanSpace ℝ (Fin 4 × m) := e₁ - c₁ • x
        have hy₀_orth : @inner ℝ (EuclideanSpace ℝ (Fin 4 × m)) _ x y₀ = 0 := by
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm e₀ x]
          dsimp only [c₀]
          exact sub_eq_zero.mpr (div_mul_cancel₀ _ hx_sq_ne).symm
        have hy₁_orth : @inner ℝ (EuclideanSpace ℝ (Fin 4 × m)) _ x y₁ = 0 := by
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm e₁ x]
          dsimp only [c₁]
          exact sub_eq_zero.mpr (div_mul_cancel₀ _ hx_sq_ne).symm
        have hunit : ∀ y : EuclideanSpace ℝ (Fin 4 × m),
            y ≠ 0 → @inner ℝ (EuclideanSpace ℝ (Fin 4 × m)) _ x y = 0 →
            ∃ u : EuclideanSpace ℝ (Fin 4 × m),
              ‖u‖ = 1 ∧ @inner ℝ (EuclideanSpace ℝ (Fin 4 × m)) _ x u = 0 := fun y hy horth ↦
          ⟨(‖y‖⁻¹ : ℝ) • y, by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)],
            by rw [inner_smul_right, horth, mul_zero]⟩
        by_cases hy₀ : y₀ = 0
        · have he₀_eq : e₀ = c₀ • x := sub_eq_zero.mp hy₀
          have hc₀ : c₀ ≠ 0 := fun h0 ↦ by
            have h := he₀; rw [he₀_eq, h0, zero_smul, norm_zero] at h; exact zero_ne_one h
          have hy₁ : y₁ ≠ 0 := fun h1 ↦ by
            have he₁_eq : e₁ = c₁ • x := sub_eq_zero.mp h1
            have hc₁ : c₁ ≠ 0 := fun h0 ↦ by
              have h := he₁; rw [he₁_eq, h0, zero_smul, norm_zero] at h; exact zero_ne_one h
            have hdot : @inner ℝ (EuclideanSpace ℝ (Fin 4 × m)) _ e₀ e₁ = c₀ * c₁ * ‖x‖ ^ 2 := by
              rw [he₀_eq, he₁_eq, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
              simp only [RCLike.conj_to_real]; ring
            rw [he₀₁] at hdot
            rcases mul_eq_zero.mp hdot.symm with hc | hx2
            · exact (mul_eq_zero.mp hc).elim hc₀ hc₁
            · exact hx_sq_ne hx2
          exact hunit y₁ hy₁ hy₁_orth
        · exact hunit y₀ hy₀ hy₀_orth
    obtain ⟨u, hu_norm, hu_orth⟩ := hex_orth
    let t : ℝ := Real.sqrt (η ^ 2 - ‖x‖ ^ 2)
    have ht_sq : t ^ 2 = η ^ 2 - ‖x‖ ^ 2 :=
      Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq' (by linarith [norm_nonneg x]) hx))
    let p₁ : EuclideanSpace ℝ (Fin 4 × m) := x + t • u
    let p₂ : EuclideanSpace ℝ (Fin 4 × m) := x - t • u
    have hp₁_sq : ‖p₁‖ ^ 2 = η ^ 2 := by
      have h := norm_add_sq_real x (t • u)
      rw [inner_smul_right, hu_orth, mul_zero, mul_zero, add_zero, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, hu_norm, one_pow, mul_one, ht_sq] at h
      linarith
    have hp₂_sq : ‖p₂‖ ^ 2 = η ^ 2 := by
      have h := norm_sub_sq_real x (t • u)
      rw [inner_smul_right, hu_orth, mul_zero, mul_zero, sub_zero, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, hu_norm, one_pow, mul_one, ht_sq] at h
      linarith
    have hp₁_mem : p₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4 × m)) η := by
      rw [Metric.mem_sphere, dist_zero_right]; nlinarith [norm_nonneg p₁]
    have hp₂_mem : p₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4 × m)) η := by
      rw [Metric.mem_sphere, dist_zero_right]; nlinarith [norm_nonneg p₂]
    have hx_comb : x = (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ := by
      simp only [p₁, p₂, smul_add, smul_sub]; module
    rw [hx_comb]
    exact (convex_convexHull ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4 × m)) η))
      (subset_convexHull ℝ _ hp₁_mem) (subset_convexHull ℝ _ hp₂_mem)
      (by norm_num) (by norm_num) (by norm_num)

/-- Filippov convexification identity:
$\mathrm{co}(\overline{\{-\eta\,\Phi(\mathrm{sgn}_{\mathbb{H}}(s)) :
s \in \mathbb{H}^m\}}) = \overline{B}_\eta(0) \subseteq \mathbb{R}^{4m}$
for nonempty $m$ and $\eta \ge 0$. -/
theorem convexHull_closure_filippov_sgn_eq_closedBall {m : Type*} [Fintype m] [Nonempty m]
    {η : ℝ} (hη : 0 ≤ η) :
    convexHull ℝ (closure (Set.range fun s : QuatVec m ↦ -η • phiVec m (quatSgn s))) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4 × m)) η := by
  let E := EuclideanSpace ℝ (Fin 4 × m)
  let R : Set E := Set.range fun s : QuatVec m ↦ -η • phiVec m (quatSgn s)
  refine le_antisymm ?_ ?_
  · have hR_sub : R ⊆ Metric.closedBall (0 : E) η := by
      rintro y ⟨s, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_neg,
        Real.norm_of_nonneg hη, (phiVec m).norm_map]
      exact (mul_le_mul_of_nonneg_left (norm_quatSgn_le_one s) hη).trans_eq (mul_one η)
    exact convexHull_min (Metric.isClosed_closedBall.closure_subset_iff.mpr hR_sub)
      (convex_closedBall 0 η)
  · rw [← convexHull_sphere_eq_closedBall hη]
    refine convexHull_mono (subset_trans ?_ subset_closure)
    rintro y hy
    rw [Metric.mem_sphere, dist_zero_right] at hy
    rcases eq_or_lt_of_le hη with rfl | hη_pos
    · exact ⟨0, by simp [norm_le_zero_iff.mp hy.le]⟩
    · let s : QuatVec m := (phiVec m).symm ((-η⁻¹ : ℝ) • y)
      have hs_norm : ‖s‖ = 1 := by
        rw [(phiVec m).symm.norm_map, norm_smul, norm_neg,
          Real.norm_of_nonneg (inv_nonneg.mpr hη), hy, inv_mul_cancel₀ hη_pos.ne']
      have hs_ne : s ≠ 0 := fun h0 ↦ by
        have h := hs_norm; rw [h0, norm_zero] at h; exact zero_ne_one h
      refine ⟨s, ?_⟩
      change -η • phiVec m (quatSgn s) = y
      rw [quatSgn_of_ne_zero hs_ne, hs_norm, inv_one, one_smul,
        (phiVec m).apply_symm_apply, smul_smul]
      have hmul : -η * -η⁻¹ = 1 := by field_simp [hη_pos.ne']
      rw [hmul, one_smul]

/-- Zero lies in the Filippov convexification of
$s \mapsto -\eta\,\Phi(\mathrm{sgn}_{\mathbb{H}}(s))$ for $\eta \ge 0$. -/
theorem zero_mem_convexHull_filippov_sgn {m : Type*} [Fintype m] [Nonempty m]
    {η : ℝ} (hη : 0 ≤ η) :
    (0 : EuclideanSpace ℝ (Fin 4 × m)) ∈
      convexHull ℝ (closure (Set.range fun s : QuatVec m ↦ -η • phiVec m (quatSgn s))) := by
  rw [convexHull_closure_filippov_sgn_eq_closedBall hη]
  exact Metric.mem_closedBall_self hη

/-- Every matched disturbance vector $-\tilde{w}$ with $\|\tilde{w}\| \le \eta$ lies in the
Filippov convexification of $s \mapsto -\eta\,\Phi(\mathrm{sgn}_{\mathbb{H}}(s))$. -/
theorem neg_mem_convexHull_filippov_sgn {m : Type*} [Fintype m] [Nonempty m]
    {η : ℝ} (hη : 0 ≤ η) {w : EuclideanSpace ℝ (Fin 4 × m)} (hw : ‖w‖ ≤ η) :
    -w ∈ convexHull ℝ (closure (Set.range fun s : QuatVec m ↦ -η • phiVec m (quatSgn s))) := by
  rw [convexHull_closure_filippov_sgn_eq_closedBall hη, Metric.mem_closedBall, dist_zero_right,
    norm_neg]
  exact hw

end QuaternionicSignAndFilippov

end Papers.arxiv_2605_28385
