module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Devriendt, Ignacio Echave-Sustaeta
   Rodríguez, Frank Röttger, "Extremal conditional independence for Hüsler-Reiss distributions
   via modular functions", arXiv:2601.21931, https://arxiv.org/abs/2601.21931. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockBorder
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Core Definitions and Fiedler–Bapat Parameterization for Hüsler–Reiss Distributions

This module formalizes the foundational definitions and parameterization identities from Section
2 of Devriendt, Echave-Sustaeta Rodríguez, and Röttger,
*Extremal conditional independence for Hüsler–Reiss distributions via modular functions*
(`arXiv:2601.21931v1`):

1. **Multivariate Pareto supports (§2.1)**:
   the $L$-shaped support $\mathcal{L} = \{\mathbf{y} \in \mathbb{R}^d : \max_i y_i > 0\}$
   (`paretoSupport`) and the positive canonical halfspaces
   $\mathcal{L}^k = \{\mathbf{y} \in \mathcal{L} : y_k > 0\}$ (`canonicalHalfspace`).
2. **Variograms and Cayley–Menger matrices (§2.2)**:
   conditionally negative definite variogram matrices $\Gamma \in \mathcal{D}^d$ (`IsVariogram`,
   `variogramSpace`), the Cayley–Menger matrix
   $\mathrm{CM}(\Gamma) = \begin{pmatrix} -\Gamma/2 & \mathbf{1} \\ \mathbf{1}^\top & 0
   \end{pmatrix}$ (`cayleyMenger`), general rectangular submatrix Cayley–Menger matrices
   $\mathrm{CM}(\Gamma_{I,J})$ (`cayleyMengerSubmatrix`), and the signed Cayley–Menger matrix
   $\begin{pmatrix} -\Gamma/2 & \mathbf{1} \\ -\mathbf{1}^\top & 0 \end{pmatrix}$
   (`signedCayleyMenger`).
3. **Anchor-conditioned covariance $\Sigma^{(k)}$ and invertibility of
   $\mathrm{CM}(\Gamma)$**:
   for any $k \in I$, the Schur-complement covariance matrix $\Sigma^{(k)}$ (`sigmaK`) with entries
   $\frac{1}{2}(\Gamma_{ik} + \Gamma_{jk} - \Gamma_{ij})$ on $I \setminus \{k\}$, its positive
   definiteness (`posDef_sigmaK`), and the determinant factorization
   $\det \mathrm{CM}(\Gamma) = -\det \Sigma^{(k)} < 0$
   (`det_cayleyMenger_eq_neg_det_sigmaK`, `det_cayleyMenger_neg`, `isUnit_cayleyMenger`).
4. **Fiedler–Bapat parameterization ($\Theta, \mathbf{p}, \sigma^2$) and marginals**:
   the precision matrix $\Theta$ (`precisionMatrix`), resistance curvature vector $\mathbf{p}$
   (`resistanceCurvature`), and resistance radius $\sigma^2$ (`resistanceRadius`) defined by the
   Fiedler–Bapat inverse identity
   $\begin{pmatrix} \Theta & \mathbf{p} \\ \mathbf{p}^\top & \sigma^2 \end{pmatrix} =
   \mathrm{CM}(\Gamma)^{-1}$, together with their subset marginalizations $\Gamma_{I,I}$,
   $\Theta(I)$, $\mathbf{p}(I)$, and $\sigma^2(I)$ (`marginalVariogram`, `marginalPrecision`,
   `marginalCurvature`, `marginalSigmaSq`).
5. **Hüsler–Reiss exponent measure densities, conditional Gaussian parameters, and extremal
   conditional independence (Definition 1)**:
   the exponent measure density $\lambda(\mathbf{y})$ (`hrExponentDensity`), marginal exponent
   measure density $\lambda_I(\mathbf{y}_I)$ (`hrMarginalDensity`), conditional covariance and mean
   $(\Sigma^*, \mu^*)$ (`condCovMatrix`, `condMeanVec`), conditional exponent measure density
   $\lambda(\mathbf{y}_A \mid \mathbf{y}_C)$ (`hrConditionalDensity`), extremal conditional
   independence $\mathbf{Y}_A \perp_e \mathbf{Y}_B \mid \mathbf{Y}_C$ (`ExtremalCondIndep`),
   extremal graphical Markov properties (`HasExtremalGlobalMarkov`, `HasExtremalPairwiseMarkov`),
   and extremal multivariate total positivity of order $2$ (`IsEMTP2`).
-/

public section

noncomputable section

open Matrix Real

namespace Papers.arxiv_2601_21931

/-! ### 1. All-ones vectors, all-ones matrices, and multivariate Pareto supports -/

/-- The all-ones vector $\mathbf{1} = (1, \dots, 1)^\top \in \mathbb{R}^\iota$. -/
def onesVec (ι : Type*) : ι → ℝ := fun _ ↦ 1

theorem onesVec_def (ι : Type*) : onesVec ι = fun _ ↦ 1 := by rfl

@[simp]
theorem onesVec_apply {ι : Type*} (i : ι) : onesVec ι i = 1 := by rfl

/-- The all-ones matrix $\mathbf{1}\mathbf{1}^\top \in \mathbb{R}^{\iota \times \iota}$. -/
def onesMatrix (ι : Type*) : Matrix ι ι ℝ := Matrix.of fun _ _ ↦ 1

theorem onesMatrix_def (ι : Type*) : onesMatrix ι = Matrix.of fun _ _ ↦ 1 := by rfl

@[simp]
theorem onesMatrix_apply {ι : Type*} (i j : ι) : onesMatrix ι i j = 1 := by rfl

theorem onesMatrix_eq_vecMulVec (ι : Type*) :
    onesMatrix ι = Matrix.vecMulVec (onesVec ι) (onesVec ι) := by
  ext i j
  simp [onesMatrix, onesVec, Matrix.vecMulVec_apply]

@[simp]
theorem isSymm_onesMatrix (ι : Type*) : (onesMatrix ι).IsSymm := by
  ext i j; simp

@[simp]
theorem onesVec_dotProduct {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    onesVec ι ⬝ᵥ x = ∑ i : ι, x i := by
  simp [dotProduct, onesVec]

@[simp]
theorem dotProduct_onesVec {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    x ⬝ᵥ onesVec ι = ∑ i : ι, x i := by
  simp [dotProduct, onesVec]

/-- The $L$-shaped support $\mathcal{L} := \{\mathbf{y} \in \mathbb{R}^\iota : \max_i y_i > 0\}$
of an asymptotically dependent multivariate Pareto distribution (`arxiv_v1.tex:194`). -/
def paretoSupport (ι : Type*) : Set (ι → ℝ) :=
  {y | ∃ i : ι, 0 < y i}

theorem paretoSupport_def (ι : Type*) :
    paretoSupport ι = {y | ∃ i : ι, 0 < y i} := by rfl

@[simp]
theorem mem_paretoSupport_iff {ι : Type*} {y : ι → ℝ} :
    y ∈ paretoSupport ι ↔ ∃ i : ι, 0 < y i := by rfl

/-- The positive canonical halfspace
$\mathcal{L}^k := \{\mathbf{y} \in \mathcal{L} : y_k > 0\} = \{\mathbf{y} \in \mathbb{R}^\iota :
y_k > 0\}$ (`arxiv_v1.tex:198`). -/
def canonicalHalfspace {ι : Type*} (k : ι) : Set (ι → ℝ) :=
  {y | 0 < y k}

theorem canonicalHalfspace_def {ι : Type*} (k : ι) :
    canonicalHalfspace k = {y | 0 < y k} := by rfl

@[simp]
theorem mem_canonicalHalfspace_iff {ι : Type*} {k : ι} {y : ι → ℝ} :
    y ∈ canonicalHalfspace k ↔ 0 < y k := by rfl

theorem canonicalHalfspace_subset_paretoSupport {ι : Type*} (k : ι) :
    canonicalHalfspace k ⊆ paretoSupport ι := fun _ hy ↦ ⟨k, hy⟩

theorem iUnion_canonicalHalfspace (ι : Type*) :
    (⋃ k : ι, canonicalHalfspace k) = paretoSupport ι := by
  ext y
  simp [paretoSupport, canonicalHalfspace]

/-! ### 2. Variogram matrices $\mathcal{D}^d$ -/

/-- A matrix $\Gamma \in \mathbb{R}^{\iota \times \iota}$ is a *variogram* (conditionally negative
definite matrix with zero diagonal, $\Gamma \in \mathcal{D}^d$, `arxiv_v1.tex:219`) if
$\Gamma = \Gamma^\top$, $\mathrm{diag}(\Gamma) = 0$, and
$\mathbf{x}^\top \Gamma \mathbf{x} < 0$ for all $\mathbf{0} \neq \mathbf{x} \perp \mathbf{1}$. -/
def IsVariogram {ι : Type*} [Fintype ι] (Γ : Matrix ι ι ℝ) : Prop :=
  Γ.IsSymm ∧ (∀ i : ι, Γ i i = 0) ∧
    ∀ x : ι → ℝ, x ≠ 0 → onesVec ι ⬝ᵥ x = 0 → x ⬝ᵥ (Γ *ᵥ x) < 0

theorem isVariogram_def {ι : Type*} [Fintype ι] (Γ : Matrix ι ι ℝ) :
    IsVariogram Γ ↔
      Γ.IsSymm ∧ (∀ i : ι, Γ i i = 0) ∧
        ∀ x : ι → ℝ, x ≠ 0 → onesVec ι ⬝ᵥ x = 0 → x ⬝ᵥ (Γ *ᵥ x) < 0 := by rfl

/-- The space $\mathcal{D}^\iota$ of variogram matrices on $\iota$ (`arxiv_v1.tex:219`). -/
def variogramSpace (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℝ) :=
  {Γ | IsVariogram Γ}

theorem variogramSpace_def (ι : Type*) [Fintype ι] :
    variogramSpace ι = {Γ | IsVariogram Γ} := by rfl

@[simp]
theorem mem_variogramSpace_iff {ι : Type*} [Fintype ι] {Γ : Matrix ι ι ℝ} :
    Γ ∈ variogramSpace ι ↔ IsVariogram Γ := by rfl

namespace IsVariogram

variable {ι : Type*} [Fintype ι] {Γ : Matrix ι ι ℝ}

theorem isSymm (hΓ : IsVariogram Γ) : Γ.IsSymm := hΓ.1

theorem diag_eq_zero (hΓ : IsVariogram Γ) (i : ι) : Γ i i = 0 := hΓ.2.1 i

theorem quad_neg (hΓ : IsVariogram Γ) {x : ι → ℝ} (hx : x ≠ 0) (horth : onesVec ι ⬝ᵥ x = 0) :
    x ⬝ᵥ (Γ *ᵥ x) < 0 :=
  hΓ.2.2 x hx horth

theorem quad_nonpos (hΓ : IsVariogram Γ) {x : ι → ℝ} (horth : onesVec ι ⬝ᵥ x = 0) :
    x ⬝ᵥ (Γ *ᵥ x) ≤ 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact (hΓ.quad_neg hx horth).le

theorem quad_eq_zero_iff (hΓ : IsVariogram Γ) {x : ι → ℝ} (horth : onesVec ι ⬝ᵥ x = 0) :
    x ⬝ᵥ (Γ *ᵥ x) = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ by subst hx; simp⟩
  by_contra hx
  exact (hΓ.quad_neg hx horth).ne h0

theorem apply_comm (hΓ : IsVariogram Γ) (i j : ι) : Γ i j = Γ j i :=
  (hΓ.isSymm.apply i j).symm

/-- Off-diagonal entries of a variogram matrix are strictly positive: taking
$\mathbf{x} = \mathbf{e}_i - \mathbf{e}_j \perp \mathbf{1}$ gives
$\mathbf{x}^\top \Gamma \mathbf{x} = -2\Gamma_{ij} < 0$. -/
theorem pos_of_ne (hΓ : IsVariogram Γ) {i j : ι} (hij : i ≠ j) :
    0 < Γ i j := by
  classical
  let x : ι → ℝ := Pi.single i 1 - Pi.single j 1
  have hx : x ≠ 0 := by
    intro h0
    have hi : x i = 0 := congrFun h0 i
    simp [x, hij] at hi
  have horth : onesVec ι ⬝ᵥ x = 0 := by
    simp [x, dotProduct_sub]
  have hneg := hΓ.quad_neg hx horth
  have hval : x ⬝ᵥ (Γ *ᵥ x) = -2 * Γ i j := by
    simp only [x, mulVec_sub, mulVec_single, MulOpposite.op_one, one_smul, sub_dotProduct,
      dotProduct_sub, single_dotProduct, Matrix.col_apply, hΓ.diag_eq_zero]
    rw [hΓ.apply_comm j i]
    ring
  linarith

theorem nonneg (hΓ : IsVariogram Γ) (i j : ι) : 0 ≤ Γ i j := by
  by_cases hij : i = j
  · subst hij; simp [hΓ.diag_eq_zero]
  · exact (hΓ.pos_of_ne hij).le

/-- Any principal submatrix of a variogram along an injective index map is again a variogram. -/
theorem submatrix {κ : Type*} [Fintype κ] (hΓ : IsVariogram Γ)
    {e : κ → ι} (he : Function.Injective e) :
    IsVariogram (Γ.submatrix e e) := by
  classical
  refine ⟨hΓ.isSymm.submatrix e, fun i ↦ hΓ.diag_eq_zero (e i), fun x hx horth ↦ ?_⟩
  let y : ι → ℝ := fun i ↦ ∑ k : κ, if e k = i then x k else 0
  have hy_apply : ∀ k : κ, y (e k) = x k := fun k ↦ by
    simp only [y]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      simp [he.ne hk']
    · simp
  have hy_sum : ∀ f : ι → ℝ, (∑ i : ι, y i * f i) = ∑ k : κ, x k * f (e k) := fun f ↦ by
    simp only [y, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hx
    ext k
    have hk := congrFun hy0 (e k)
    rw [hy_apply k] at hk
    exact hk
  have hy_orth : onesVec ι ⬝ᵥ y = 0 := by
    rw [onesVec_dotProduct]
    have h1 := hy_sum (fun _ ↦ 1)
    simp only [mul_one] at h1
    rw [h1, ← onesVec_dotProduct]
    exact horth
  have hquad : x ⬝ᵥ (Γ.submatrix e e *ᵥ x) = y ⬝ᵥ (Γ *ᵥ y) := by
    simp only [dotProduct, mulVec, submatrix_apply]
    rw [hy_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have h2 : (∑ j : ι, Γ (e k) j * y j) = ∑ l : κ, Γ (e k) (e l) * x l := by
      simp_rw [mul_comm (Γ (e k) _)]
      exact hy_sum (fun j ↦ Γ (e k) j)
    exact h2.symm
  rw [hquad]
  exact hΓ.quad_neg hy_ne hy_orth

/-- Positive scalar multiples of a variogram are variograms. -/
theorem smul (hΓ : IsVariogram Γ) {c : ℝ} (hc : 0 < c) : IsVariogram (c • Γ) := by
  refine ⟨hΓ.isSymm.smul c, fun i ↦ by simp [hΓ.diag_eq_zero i], fun x hx horth ↦ ?_⟩
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_neg_of_pos_of_neg hc (hΓ.quad_neg hx horth)

end IsVariogram

/-! ### 3. Cayley–Menger matrices $\mathrm{CM}(\Gamma)$ -/

/-- The Cayley–Menger matrix
$\mathrm{CM}(\Gamma) := \begin{pmatrix} -\Gamma/2 & \mathbf{1} \\ \mathbf{1}^\top & 0
\end{pmatrix}$ of a matrix $\Gamma \in \mathbb{R}^{\iota \times \iota}$ (`arxiv_v1.tex:227`),
realized on the canonical shared carrier `Matrix.blockBorder`. -/
def cayleyMenger {ι : Type*} (Γ : Matrix ι ι ℝ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.blockBorder (-(1 / 2 : ℝ) • Γ) (onesVec ι) 0

theorem cayleyMenger_def {ι : Type*} (Γ : Matrix ι ι ℝ) :
    cayleyMenger Γ = Matrix.blockBorder (-(1 / 2 : ℝ) • Γ) (onesVec ι) 0 := by rfl

@[simp]
theorem cayleyMenger_inl_inl {ι : Type*} (Γ : Matrix ι ι ℝ) (i j : ι) :
    cayleyMenger Γ (Sum.inl i) (Sum.inl j) = -(1 / 2 : ℝ) * Γ i j := by
  simp [cayleyMenger]

@[simp]
theorem cayleyMenger_inl_inr {ι : Type*} (Γ : Matrix ι ι ℝ) (i : ι) (u : Unit) :
    cayleyMenger Γ (Sum.inl i) (Sum.inr u) = 1 := by
  simp [cayleyMenger]

@[simp]
theorem cayleyMenger_inr_inl {ι : Type*} (Γ : Matrix ι ι ℝ) (u : Unit) (j : ι) :
    cayleyMenger Γ (Sum.inr u) (Sum.inl j) = 1 := by
  simp [cayleyMenger]

@[simp]
theorem cayleyMenger_inr_inr {ι : Type*} (Γ : Matrix ι ι ℝ) (u v : Unit) :
    cayleyMenger Γ (Sum.inr u) (Sum.inr v) = 0 := by
  simp [cayleyMenger]

theorem isSymm_cayleyMenger {ι : Type*} {Γ : Matrix ι ι ℝ} (hΓ : Γ.IsSymm) :
    (cayleyMenger Γ).IsSymm := by
  rw [cayleyMenger_def, Matrix.isSymm_blockBorder_iff]
  exact hΓ.smul _

/-- General rectangular submatrix Cayley–Menger matrix
$\mathrm{CM}(\Gamma_{I,J}) = \begin{pmatrix} -\Gamma_{I,J}/2 & \mathbf{1} \\
\mathbf{1}^\top & 0 \end{pmatrix}$ (`arxiv_v1.tex:286`). -/
def cayleyMengerSubmatrix {ι κ₁ κ₂ : Type*} (Γ : Matrix ι ι ℝ) (r : κ₁ → ι) (c : κ₂ → ι) :
    Matrix (κ₁ ⊕ Unit) (κ₂ ⊕ Unit) ℝ :=
  Matrix.fromBlocks (-(1 / 2 : ℝ) • Γ.submatrix r c)
    (Matrix.replicateCol Unit (onesVec κ₁))
    (Matrix.replicateRow Unit (onesVec κ₂)) 0

theorem cayleyMengerSubmatrix_def {ι κ₁ κ₂ : Type*} (Γ : Matrix ι ι ℝ) (r : κ₁ → ι) (c : κ₂ → ι) :
    cayleyMengerSubmatrix Γ r c =
      Matrix.fromBlocks (-(1 / 2 : ℝ) • Γ.submatrix r c)
        (Matrix.replicateCol Unit (onesVec κ₁))
        (Matrix.replicateRow Unit (onesVec κ₂)) 0 := by rfl

@[simp]
theorem cayleyMengerSubmatrix_self {ι κ : Type*} (Γ : Matrix ι ι ℝ) (e : κ → ι) :
    cayleyMengerSubmatrix Γ e e = cayleyMenger (Γ.submatrix e e) := by
  ext (i | _) (j | _) <;> simp [cayleyMengerSubmatrix, cayleyMenger]

theorem cayleyMengerSubmatrix_eq_submatrix {ι κ₁ κ₂ : Type*} (Γ : Matrix ι ι ℝ)
    (r : κ₁ → ι) (c : κ₂ → ι) :
    cayleyMengerSubmatrix Γ r c =
      (cayleyMenger Γ).submatrix (Sum.map r id) (Sum.map c id) := by
  ext (i | _) (j | _) <;> simp [cayleyMengerSubmatrix]

/-- The signed Cayley–Menger matrix
$\begin{pmatrix} -\Gamma/2 & \mathbf{1} \\ -\mathbf{1}^\top & 0 \end{pmatrix}$ appearing in the
definition of $m^{\mathrm{HR}}$ (`arxiv_v1.tex:362`). -/
def signedCayleyMenger {ι : Type*} (Γ : Matrix ι ι ℝ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.fromBlocks (-(1 / 2 : ℝ) • Γ)
    (Matrix.replicateCol Unit (onesVec ι))
    (-Matrix.replicateRow Unit (onesVec ι)) 0

theorem signedCayleyMenger_def {ι : Type*} (Γ : Matrix ι ι ℝ) :
    signedCayleyMenger Γ =
      Matrix.fromBlocks (-(1 / 2 : ℝ) • Γ)
        (Matrix.replicateCol Unit (onesVec ι))
        (-Matrix.replicateRow Unit (onesVec ι)) 0 := by rfl

/-- Negating the bottom row of $\mathrm{CM}(\Gamma)$ negates its determinant:
$\det \begin{pmatrix} -\Gamma/2 & \mathbf{1} \\ -\mathbf{1}^\top & 0 \end{pmatrix} =
-\det \mathrm{CM}(\Gamma)$. -/
theorem det_signedCayleyMenger {ι : Type*} [Fintype ι] [DecidableEq ι] (Γ : Matrix ι ι ℝ) :
    (signedCayleyMenger Γ).det = -(cayleyMenger Γ).det := by
  have hmul : signedCayleyMenger Γ =
      Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 0 (-1 : Matrix Unit Unit ℝ) * cayleyMenger Γ := by
    ext (i | _) (j | _) <;>
      simp [signedCayleyMenger_def, cayleyMenger_def, Matrix.blockBorder_def,
        Matrix.fromBlocks_multiply]
  rw [hmul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    Matrix.det_unique]
  simp

/-! ### 4. Anchor covariance $\Sigma^{(k)}$ and invertibility of $\mathrm{CM}(\Gamma)$ -/

/-- The anchor-conditioned covariance matrix $\Sigma^{(k)}$ on `{i : ι // i ≠ k}` with entries
$\Sigma^{(k)}_{ij} = \frac{1}{2}(\Gamma_{ik} + \Gamma_{kj} - \Gamma_{ij})$, which is the Schur
complement of $\mathrm{CM}(\Gamma_{\{k\},\{k\}}) = \begin{pmatrix} 0 & 1 \\ 1 & 0
\end{pmatrix}$ in $\mathrm{CM}(\Gamma)$ (`arxiv_v1.tex:394`). -/
def sigmaK {ι : Type*} (Γ : Matrix ι ι ℝ) (k : ι) :
    Matrix {i : ι // i ≠ k} {i : ι // i ≠ k} ℝ :=
  Matrix.of fun i j ↦ (1 / 2 : ℝ) * (Γ i.1 k + Γ k j.1 - Γ i.1 j.1)

theorem sigmaK_def {ι : Type*} (Γ : Matrix ι ι ℝ) (k : ι) :
    sigmaK Γ k = Matrix.of fun i j ↦ (1 / 2 : ℝ) * (Γ i.1 k + Γ k j.1 - Γ i.1 j.1) := by rfl

@[simp]
theorem sigmaK_apply {ι : Type*} (Γ : Matrix ι ι ℝ) (k : ι) (i j : {i : ι // i ≠ k}) :
    sigmaK Γ k i j = (1 / 2 : ℝ) * (Γ i.1 k + Γ k j.1 - Γ i.1 j.1) := by rfl

theorem isSymm_sigmaK {ι : Type*} {Γ : Matrix ι ι ℝ} (hΓ : Γ.IsSymm) (k : ι) :
    (sigmaK Γ k).IsSymm := by
  ext i j
  simp only [transpose_apply, sigmaK_apply, hΓ.apply i.1 k, hΓ.apply k j.1, hΓ.apply i.1 j.1]
  ring

/-- Extending a vector $x \in \mathbb{R}^{\iota \setminus \{k\}}$ to a zero-sum vector
$\tilde{x} \in \mathbb{R}^\iota$ by setting $\tilde{x}_k = -\sum_{i \neq k} x_i$ identifies the
quadratic form of $\Sigma^{(k)}$ with $-\frac{1}{2}\tilde{x}^\top \Gamma \tilde{x}$. -/
theorem dotProduct_sigmaK_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hdiag : ∀ i, Γ i i = 0) (k : ι) (x : {i : ι // i ≠ k} → ℝ) :
    let xExt : ι → ℝ := fun i ↦ if h : i ≠ k then x ⟨i, h⟩ else -∑ j : {i : ι // i ≠ k}, x j
    x ⬝ᵥ (sigmaK Γ k *ᵥ x) = -(1 / 2 : ℝ) * (xExt ⬝ᵥ (Γ *ᵥ xExt)) := by
  intro xExt
  have hsplit : ∀ f : ι → ℝ, (∑ i : ι, f i) = f k + ∑ i : {i : ι // i ≠ k}, f i.1 := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1
    exact Finset.sum_subtype (p := fun i ↦ i ≠ k) (Finset.univ.erase k) (fun _ ↦ by simp) f
  have hxExt_k : xExt k = -∑ j : {i : ι // i ≠ k}, x j := by simp [xExt]
  have hxExt_ne : ∀ i : {i : ι // i ≠ k}, xExt i.1 = x i := fun i ↦ by simp [xExt, i.2]
  have hmul_k : (Γ *ᵥ xExt) k = ∑ j : {i : ι // i ≠ k}, Γ k j.1 * x j := by
    change (∑ j : ι, Γ k j * xExt j) = _
    rw [hsplit (fun j ↦ Γ k j * xExt j)]
    simp [hdiag k, hxExt_ne]
  have hmul_ne : ∀ i : {i : ι // i ≠ k},
      (Γ *ᵥ xExt) i.1 - (Γ *ᵥ xExt) k = -2 * (sigmaK Γ k *ᵥ x) i := fun i ↦ by
    rw [hmul_k]
    change (∑ j : ι, Γ i.1 j * xExt j) - (∑ j : {i : ι // i ≠ k}, Γ k j.1 * x j) =
      -2 * ∑ j : {i : ι // i ≠ k}, sigmaK Γ k i j * x j
    rw [hsplit (fun j ↦ Γ i.1 j * xExt j)]
    simp only [hxExt_k, hxExt_ne, sigmaK_apply, mul_neg, Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad : xExt ⬝ᵥ (Γ *ᵥ xExt) = -2 * (x ⬝ᵥ (sigmaK Γ k *ᵥ x)) := by
    change (∑ i : ι, xExt i * (Γ *ᵥ xExt) i) =
      -2 * ∑ i : {i : ι // i ≠ k}, x i * (sigmaK Γ k *ᵥ x) i
    rw [hsplit (fun i ↦ xExt i * (Γ *ᵥ xExt) i), hxExt_k]
    simp only [hxExt_ne, neg_mul, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      -(x i * (Γ *ᵥ xExt) k) + x i * (Γ *ᵥ xExt) i.1
          = x i * ((Γ *ᵥ xExt) i.1 - (Γ *ᵥ xExt) k) := by ring
      _ = -(2 * (x i * (sigmaK Γ k *ᵥ x) i)) := by rw [hmul_ne i]; ring
  rw [hquad]
  ring

/-- For any variogram $\Gamma \in \mathcal{D}^\iota$ and anchor $k \in \iota$, the matrix
$\Sigma^{(k)}$ is positive definite. -/
theorem posDef_sigmaK {ι : Type*} [Fintype ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (k : ι) :
    (sigmaK Γ k).PosDef := by
  classical
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_sigmaK hΓ.isSymm k)) fun x hx ↦ ?_
  rw [star_trivial, dotProduct_sigmaK_mulVec hΓ.diag_eq_zero k x]
  let xExt : ι → ℝ := fun i ↦ if h : i ≠ k then x ⟨i, h⟩ else -∑ j : {i : ι // i ≠ k}, x j
  have hxExt_ne : xExt ≠ 0 := by
    intro h0
    apply hx
    ext i
    have hi := congrFun h0 i.1
    simpa [xExt, i.2] using hi
  have hxExt_orth : onesVec ι ⬝ᵥ xExt = 0 := by
    rw [onesVec_dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hk : xExt k = -∑ j : {i : ι // i ≠ k}, x j := by simp [xExt]
    have hrest : ∑ i ∈ Finset.univ.erase k, xExt i = ∑ j : {i : ι // i ≠ k}, x j := by
      rw [Finset.sum_subtype (p := fun i ↦ i ≠ k) (Finset.univ.erase k) (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [xExt, i.2]
    rw [hk, hrest, neg_add_cancel]
  have hneg := hΓ.quad_neg hxExt_ne hxExt_orth
  linarith

/-- Equivalence partitioning `ι ⊕ Unit` into `{i : ι // i ≠ k} ⊕ (Unit ⊕ Unit)` by grouping the
anchor index `k` with the border index `Unit`. -/
def anchorSplitEquiv {ι : Type*} [DecidableEq ι] (k : ι) :
    {i : ι // i ≠ k} ⊕ (Unit ⊕ Unit) ≃ ι ⊕ Unit where
  toFun
    | Sum.inl i => Sum.inl i.1
    | Sum.inr (Sum.inl ()) => Sum.inl k
    | Sum.inr (Sum.inr ()) => Sum.inr ()
  invFun
    | Sum.inl i => if h : i ≠ k then Sum.inl ⟨i, h⟩ else Sum.inr (Sum.inl ())
    | Sum.inr () => Sum.inr (Sum.inr ())
  left_inv x := by
    rcases x with i | (⟨⟩ | ⟨⟩)
    · simp [i.2]
    · simp
    · rfl
  right_inv y := by
    rcases y with i | ⟨⟩
    · by_cases h : i ≠ k
      · simp [h]
      · simp only [h, ↓reduceDIte]
        rw [ne_eq, Decidable.not_not] at h
        subst h; rfl
    · rfl

/-- **Schur-complement determinant factorization of the Cayley–Menger matrix**: for any matrix
$\Gamma$ with $\Gamma_{kk} = 0$, $\det \mathrm{CM}(\Gamma) = -\det \Sigma^{(k)}$. -/
theorem det_cayleyMenger_eq_neg_det_sigmaK {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} {k : ι} (hkk : Γ k k = 0) :
    (cayleyMenger Γ).det = -(sigmaK Γ k).det := by
  let A : Matrix {i : ι // i ≠ k} {i : ι // i ≠ k} ℝ :=
    Matrix.of fun i j ↦ -(1 / 2 : ℝ) * Γ i.1 j.1
  let B : Matrix {i : ι // i ≠ k} (Unit ⊕ Unit) ℝ :=
    Matrix.of fun i j ↦ Sum.casesOn j (fun _ ↦ -(1 / 2 : ℝ) * Γ i.1 k) (fun _ ↦ 1)
  let C : Matrix (Unit ⊕ Unit) {i : ι // i ≠ k} ℝ :=
    Matrix.of fun i j ↦ Sum.casesOn i (fun _ ↦ -(1 / 2 : ℝ) * Γ k j.1) (fun _ ↦ 1)
  let D : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
    Matrix.fromBlocks 0 1 1 0
  have hsub : (cayleyMenger Γ).submatrix (anchorSplitEquiv k) (anchorSplitEquiv k) =
      Matrix.fromBlocks A B C D := by
    ext (i | (⟨⟩ | ⟨⟩)) (j | (⟨⟩ | ⟨⟩)) <;>
      simp [anchorSplitEquiv, cayleyMenger, A, B, C, D, hkk]
  have hD_sq : D * D = 1 := by
    simp [D, Matrix.fromBlocks_multiply]
  let _ : Invertible D := ⟨D, hD_sq, hD_sq⟩
  have hD_det : D.det = -1 := by
    let e : Fin 2 ≃ Unit ⊕ Unit :=
      { toFun := fun i ↦ if i = 0 then Sum.inl () else Sum.inr ()
        invFun := fun s ↦ Sum.casesOn s (fun _ ↦ 0) (fun _ ↦ 1)
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun s ↦ by rcases s with ⟨⟩ | ⟨⟩ <;> rfl }
    rw [← Matrix.det_submatrix_equiv_self e D, Matrix.det_fin_two]
    simp [D, e]
  have hschur : A - B * ⅟D * C = sigmaK Γ k := by
    change A - B * D * C = sigmaK Γ k
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
      A, B, C, D, sigmaK_apply, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply_eq]
    ring
  rw [← Matrix.det_submatrix_equiv_self (anchorSplitEquiv k) (cayleyMenger Γ), hsub,
    Matrix.det_fromBlocks₂₂, hschur, hD_det, neg_one_mul]

/-- For every variogram $\Gamma \in \mathcal{D}^\iota$ on a nonempty index set $\iota$,
$\det \mathrm{CM}(\Gamma) < 0$. -/
theorem det_cayleyMenger_neg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) :
    (cayleyMenger Γ).det < 0 := by
  obtain ⟨k⟩ := ‹Nonempty ι›
  rw [det_cayleyMenger_eq_neg_det_sigmaK (hΓ.diag_eq_zero k)]
  exact neg_neg_of_pos (posDef_sigmaK hΓ k).det_pos

theorem det_cayleyMenger_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) :
    (cayleyMenger Γ).det ≠ 0 :=
  (det_cayleyMenger_neg hΓ).ne

theorem isUnit_cayleyMenger {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) :
    IsUnit (cayleyMenger Γ) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_cayleyMenger_ne_zero hΓ))

theorem det_signedCayleyMenger_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) :
    0 < (signedCayleyMenger Γ).det := by
  rw [det_signedCayleyMenger]
  exact neg_pos.mpr (det_cayleyMenger_neg hΓ)

/-! ### 5. Fiedler–Bapat parameterization ($\Theta, \mathbf{p}, \sigma^2$) and marginals -/

/-- The Hüsler–Reiss precision matrix $\Theta(\Gamma)$, defined via the Fiedler–Bapat identity
(`arxiv_v1.tex:231`) as the top-left $\iota \times \iota$ block of
$\mathrm{CM}(\Gamma)^{-1}$. -/
def precisionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (cayleyMenger Γ)⁻¹.toBlocks₁₁

theorem precisionMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Γ : Matrix ι ι ℝ) :
    precisionMatrix Γ = (cayleyMenger Γ)⁻¹.toBlocks₁₁ := by rfl

@[simp]
theorem precisionMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (i j : ι) :
    precisionMatrix Γ i j = (cayleyMenger Γ)⁻¹ (Sum.inl i) (Sum.inl j) := by rfl

/-- The resistance curvature vector $\mathbf{p}(\Gamma) \in \mathbb{R}^\iota$, defined via the
Fiedler–Bapat identity (`arxiv_v1.tex:231`) as the top-right border column of
$\mathrm{CM}(\Gamma)^{-1}$. -/
def resistanceCurvature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) : ι → ℝ :=
  fun i ↦ (cayleyMenger Γ)⁻¹ (Sum.inl i) (Sum.inr ())

theorem resistanceCurvature_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Γ : Matrix ι ι ℝ) :
    resistanceCurvature Γ = fun i ↦ (cayleyMenger Γ)⁻¹ (Sum.inl i) (Sum.inr ()) := by rfl

@[simp]
theorem resistanceCurvature_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (i : ι) :
    resistanceCurvature Γ i = (cayleyMenger Γ)⁻¹ (Sum.inl i) (Sum.inr ()) := by rfl

/-- The resistance radius invariant $\sigma^2(\Gamma) \in \mathbb{R}$, defined via the
Fiedler–Bapat identity (`arxiv_v1.tex:231`) as the bottom-right scalar entry of
$\mathrm{CM}(\Gamma)^{-1}$. -/
def resistanceRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) : ℝ :=
  (cayleyMenger Γ)⁻¹ (Sum.inr ()) (Sum.inr ())

theorem resistanceRadius_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Γ : Matrix ι ι ℝ) :
    resistanceRadius Γ = (cayleyMenger Γ)⁻¹ (Sum.inr ()) (Sum.inr ()) := by rfl

/-- **Fiedler–Bapat block decomposition** (`arxiv_v1.tex:231`, Eq. (3)):
for a symmetric matrix $\Gamma$, $\mathrm{CM}(\Gamma)^{-1}$ is the block-bordered matrix
$\begin{pmatrix} \Theta & \mathbf{p} \\ \mathbf{p}^\top & \sigma^2 \end{pmatrix}$. -/
theorem inv_cayleyMenger_eq_blockBorder {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.IsSymm) :
    (cayleyMenger Γ)⁻¹ =
      Matrix.blockBorder (precisionMatrix Γ) (resistanceCurvature Γ) (resistanceRadius Γ) := by
  have hsymm : (cayleyMenger Γ)⁻¹.IsSymm := (isSymm_cayleyMenger hΓ).inv
  exact Matrix.eq_blockBorder_of_isSymm hsymm

theorem isSymm_precisionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.IsSymm) :
    (precisionMatrix Γ).IsSymm := by
  have hsymm : (cayleyMenger Γ)⁻¹.IsSymm := (isSymm_cayleyMenger hΓ).inv
  rw [inv_cayleyMenger_eq_blockBorder hΓ, Matrix.isSymm_blockBorder_iff] at hsymm
  exact hsymm

section FiedlerBapatIdentities

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {Γ : Matrix ι ι ℝ}

/-- Right inverse identity $\mathrm{CM}(\Gamma) \mathrm{CM}(\Gamma)^{-1} = I$. -/
theorem cayleyMenger_mul_inv (hΓ : IsVariogram Γ) :
    cayleyMenger Γ * (cayleyMenger Γ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_cayleyMenger hΓ))

/-- Left inverse identity $\mathrm{CM}(\Gamma)^{-1} \mathrm{CM}(\Gamma) = I$. -/
theorem inv_mul_cayleyMenger (hΓ : IsVariogram Γ) :
    (cayleyMenger Γ)⁻¹ * cayleyMenger Γ = 1 :=
  Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (isUnit_cayleyMenger hΓ))

/-- Top-left Fiedler–Bapat identity: $-\frac{1}{2}\Gamma \Theta + \mathbf{1}\mathbf{p}^\top = I$. -/
theorem neg_half_variogram_mul_precisionMatrix_add_vecMulVec (hΓ : IsVariogram Γ) :
    -(1 / 2 : ℝ) • (Γ * precisionMatrix Γ) +
        Matrix.vecMulVec (onesVec ι) (resistanceCurvature Γ) = 1 := by
  have hmul := cayleyMenger_mul_inv hΓ
  rw [inv_cayleyMenger_eq_blockBorder hΓ.isSymm, cayleyMenger_def, Matrix.blockBorder_def,
    Matrix.blockBorder_def, Matrix.fromBlocks_multiply] at hmul
  have h11 := congrArg Matrix.toBlocks₁₁ hmul
  ext i j
  have hij := congrFun (congrFun h11 i) j
  simpa [Matrix.vecMulVec_eq Unit, Matrix.toBlocks₁₁, Matrix.one_apply] using hij

/-- Transpose top-left Fiedler–Bapat identity:
$-\frac{1}{2}\Theta \Gamma + \mathbf{p}\mathbf{1}^\top = I$. -/
theorem neg_half_precisionMatrix_mul_variogram_add_vecMulVec (hΓ : IsVariogram Γ) :
    -(1 / 2 : ℝ) • (precisionMatrix Γ * Γ) +
        Matrix.vecMulVec (resistanceCurvature Γ) (onesVec ι) = 1 := by
  have hmul := inv_mul_cayleyMenger hΓ
  rw [inv_cayleyMenger_eq_blockBorder hΓ.isSymm, cayleyMenger_def, Matrix.blockBorder_def,
    Matrix.blockBorder_def, Matrix.fromBlocks_multiply] at hmul
  have h11 := congrArg Matrix.toBlocks₁₁ hmul
  ext i j
  have hij := congrFun (congrFun h11 i) j
  simpa [Matrix.vecMulVec_eq Unit, Matrix.toBlocks₁₁, Matrix.one_apply] using hij

/-- The all-ones vector lies in the kernel of the precision matrix:
$\Theta \mathbf{1} = \mathbf{0}$. -/
@[simp]
theorem precisionMatrix_mulVec_onesVec (hΓ : IsVariogram Γ) :
    precisionMatrix Γ *ᵥ onesVec ι = 0 := by
  have hmul := congrArg (· *ᵥ Sum.elim (0 : ι → ℝ) (fun _ : Unit ↦ (1 : ℝ)))
    (inv_mul_cayleyMenger hΓ)
  rw [← mulVec_mulVec, inv_cayleyMenger_eq_blockBorder hΓ.isSymm, cayleyMenger_def,
    Matrix.blockBorder_mulVec, Matrix.blockBorder_mulVec, one_mulVec] at hmul
  ext i
  have hi := congrFun hmul (Sum.inl i)
  simpa using hi

/-- Left multiplication of $\Theta$ by $\mathbf{1}^\top$ vanishes:
$\mathbf{1}^\top \Theta = \mathbf{0}$. -/
@[simp]
theorem onesVec_vecMul_precisionMatrix (hΓ : IsVariogram Γ) :
    onesVec ι ᵥ* precisionMatrix Γ = 0 := by
  rw [← mulVec_transpose, (isSymm_precisionMatrix hΓ.isSymm).eq,
    precisionMatrix_mulVec_onesVec hΓ]

/-- The entries of the resistance curvature vector sum to $1$: $\mathbf{1}^\top \mathbf{p} = 1$. -/
theorem onesVec_dotProduct_resistanceCurvature (hΓ : IsVariogram Γ) :
    onesVec ι ⬝ᵥ resistanceCurvature Γ = 1 := by
  have hmul := congrArg (· *ᵥ Sum.elim (0 : ι → ℝ) (fun _ : Unit ↦ (1 : ℝ)))
    (cayleyMenger_mul_inv hΓ)
  rw [← mulVec_mulVec, inv_cayleyMenger_eq_blockBorder hΓ.isSymm, cayleyMenger_def,
    Matrix.blockBorder_mulVec, Matrix.blockBorder_mulVec, one_mulVec] at hmul
  have h2 := congrFun hmul (Sum.inr ())
  simpa using h2

theorem resistanceCurvature_dotProduct_onesVec (hΓ : IsVariogram Γ) :
    resistanceCurvature Γ ⬝ᵥ onesVec ι = 1 := by
  rw [dotProduct_comm, onesVec_dotProduct_resistanceCurvature hΓ]

/-- Top-right Fiedler–Bapat identity:
$-\frac{1}{2}\Gamma \mathbf{p} + \sigma^2 \mathbf{1} = \mathbf{0}$, i.e.,
$\Gamma \mathbf{p} = 2\sigma^2 \mathbf{1}$. -/
theorem variogram_mulVec_resistanceCurvature (hΓ : IsVariogram Γ) :
    Γ *ᵥ resistanceCurvature Γ = (2 * resistanceRadius Γ) • onesVec ι := by
  have hmul := congrArg (· *ᵥ Sum.elim (0 : ι → ℝ) (fun _ : Unit ↦ (1 : ℝ)))
    (cayleyMenger_mul_inv hΓ)
  rw [← mulVec_mulVec, inv_cayleyMenger_eq_blockBorder hΓ.isSymm, cayleyMenger_def,
    Matrix.blockBorder_mulVec, Matrix.blockBorder_mulVec, one_mulVec] at hmul
  ext i
  have hi := congrFun hmul (Sum.inl i)
  simp only [Sum.elim_inl, mulVec_zero, one_smul, zero_add, dotProduct_zero, one_mul,
    smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, Pi.zero_apply] at hi ⊢
  linarith

/-- Sandwich identity $\Gamma \Theta \Gamma = -2\Gamma + 4\sigma^2 \mathbf{1}\mathbf{1}^\top$. -/
theorem variogram_mul_precisionMatrix_mul_variogram (hΓ : IsVariogram Γ) :
    Γ * precisionMatrix Γ * Γ = (-2 : ℝ) • Γ + (4 * resistanceRadius Γ) • onesMatrix ι := by
  have h1 := neg_half_precisionMatrix_mul_variogram_add_vecMulVec hΓ
  have h2 : precisionMatrix Γ * Γ =
      (-2 : ℝ) • (1 : Matrix ι ι ℝ) +
        (2 : ℝ) • Matrix.vecMulVec (resistanceCurvature Γ) (onesVec ι) := by
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linarith
  rw [Matrix.mul_assoc, h2, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
    Matrix.mul_vecMulVec, variogram_mulVec_resistanceCurvature hΓ]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul, onesVec_apply, onesMatrix_apply]
  ring

/-- Sandwich identity $\Theta \Gamma \Theta = -2\Theta$. -/
theorem precisionMatrix_mul_variogram_mul_precisionMatrix (hΓ : IsVariogram Γ) :
    precisionMatrix Γ * Γ * precisionMatrix Γ = (-2 : ℝ) • precisionMatrix Γ := by
  have h1 := neg_half_variogram_mul_precisionMatrix_add_vecMulVec hΓ
  have h2 : Γ * precisionMatrix Γ =
      (-2 : ℝ) • (1 : Matrix ι ι ℝ) +
        (2 : ℝ) • Matrix.vecMulVec (onesVec ι) (resistanceCurvature Γ) := by
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linarith
  have h0 : precisionMatrix Γ * Matrix.vecMulVec (onesVec ι) (resistanceCurvature Γ) = 0 := by
    rw [Matrix.mul_vecMulVec, precisionMatrix_mulVec_onesVec hΓ]
    ext i j
    simp [Matrix.vecMulVec_apply]
  rw [Matrix.mul_assoc, h2, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, h0,
    smul_zero, add_zero]

/-- For every vector $x \in \mathbb{R}^\iota$,
$x^\top \Theta x = \frac{1}{2}(\Theta x)^\top (-\Gamma) (\Theta x) \ge 0$, with
$x^\top \Theta x = 0$ if and only if $\Theta x = 0$, which holds if and only if
$x \in \mathrm{span}(\mathbf{1})$. -/
theorem dotProduct_precisionMatrix_mulVec_eq (hΓ : IsVariogram Γ) (x : ι → ℝ) :
    x ⬝ᵥ (precisionMatrix Γ *ᵥ x) =
      -(1 / 2 : ℝ) * ((precisionMatrix Γ *ᵥ x) ⬝ᵥ (Γ *ᵥ (precisionMatrix Γ *ᵥ x))) := by
  have h := precisionMatrix_mul_variogram_mul_precisionMatrix hΓ
  calc
    x ⬝ᵥ (precisionMatrix Γ *ᵥ x)
        = -(1 / 2 : ℝ) * (x ⬝ᵥ (((-2 : ℝ) • precisionMatrix Γ) *ᵥ x)) := by
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
    _ = -(1 / 2 : ℝ) * (x ⬝ᵥ ((precisionMatrix Γ * Γ * precisionMatrix Γ) *ᵥ x)) := by rw [h]
    _ = -(1 / 2 : ℝ) * ((precisionMatrix Γ *ᵥ x) ⬝ᵥ (Γ *ᵥ (precisionMatrix Γ *ᵥ x))) := by
          rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
            (isSymm_precisionMatrix hΓ.isSymm).eq, mulVec_mulVec]

/-- The Hüsler–Reiss precision matrix $\Theta(\Gamma)$ is positive semidefinite. -/
theorem posSemidef_precisionMatrix (hΓ : IsVariogram Γ) :
    (precisionMatrix Γ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_precisionMatrix hΓ.isSymm)) fun x ↦ ?_
  rw [star_trivial, dotProduct_precisionMatrix_mulVec_eq hΓ x]
  have horth : onesVec ι ⬝ᵥ (precisionMatrix Γ *ᵥ x) = 0 := by
    rw [dotProduct_mulVec, onesVec_vecMul_precisionMatrix hΓ, zero_dotProduct]
  have hle := hΓ.quad_nonpos horth
  linarith

/-- Characterization of $\ker(\Theta) = \mathrm{span}(\mathbf{1})$ (`arxiv_v1.tex:229`):
$\Theta x = 0$ if and only if $x = (\mathbf{p}^\top x)\mathbf{1}$, i.e. $x$ is a scalar multiple of
$\mathbf{1}$. -/
theorem precisionMatrix_mulVec_eq_zero_iff (hΓ : IsVariogram Γ) (x : ι → ℝ) :
    precisionMatrix Γ *ᵥ x = 0 ↔ ∃ c : ℝ, x = c • onesVec ι := by
  refine ⟨fun h0 ↦ ⟨resistanceCurvature Γ ⬝ᵥ x, ?_⟩, ?_⟩
  · have h1 := congrArg (· *ᵥ x) (neg_half_variogram_mul_precisionMatrix_add_vecMulVec hΓ)
    rw [add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, h0, mulVec_zero, smul_zero, zero_add]
      at h1
    ext i
    have hi := congrFun h1 i
    simpa [Matrix.vecMulVec_apply, mulVec, dotProduct, mul_comm] using hi.symm
  · rintro ⟨c, rfl⟩
    rw [mulVec_smul, precisionMatrix_mulVec_onesVec hΓ, smul_zero]

theorem dotProduct_precisionMatrix_mulVec_eq_zero_iff (hΓ : IsVariogram Γ) (x : ι → ℝ) :
    x ⬝ᵥ (precisionMatrix Γ *ᵥ x) = 0 ↔ ∃ c : ℝ, x = c • onesVec ι := by
  rw [dotProduct_precisionMatrix_mulVec_eq hΓ x]
  have horth : onesVec ι ⬝ᵥ (precisionMatrix Γ *ᵥ x) = 0 := by
    rw [dotProduct_mulVec, onesVec_vecMul_precisionMatrix hΓ, zero_dotProduct]
  rw [mul_eq_zero, iff_false_intro (by norm_num : -(1 / 2 : ℝ) ≠ 0), false_or,
    hΓ.quad_eq_zero_iff horth]
  exact precisionMatrix_mulVec_eq_zero_iff hΓ x

end FiedlerBapatIdentities

/-! ### 6. Subset marginals $\Gamma_{I,I}$, $\Theta(I)$, $\mathbf{p}(I)$, and $\sigma^2(I)$ -/

/-- The principal $I$-submatrix $\Gamma_{I,I}$ of a variogram $\Gamma$, which is the variogram of
the marginal Hüsler–Reiss vector $\mathbf{Y}_{(I)}$ (`arxiv_v1.tex:247`). -/
def marginalVariogram {ι : Type*} (Γ : Matrix ι ι ℝ) (I : Finset ι) : Matrix I I ℝ :=
  Γ.submatrix Subtype.val Subtype.val

theorem marginalVariogram_def {ι : Type*} (Γ : Matrix ι ι ℝ) (I : Finset ι) :
    marginalVariogram Γ I = Γ.submatrix Subtype.val Subtype.val := by rfl

@[simp]
theorem marginalVariogram_apply {ι : Type*} (Γ : Matrix ι ι ℝ) (I : Finset ι) (i j : I) :
    marginalVariogram Γ I i j = Γ i.1 j.1 := by rfl

theorem isVariogram_marginalVariogram {ι : Type*} [Fintype ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (I : Finset ι) :
    IsVariogram (marginalVariogram Γ I) :=
  hΓ.submatrix Subtype.val_injective

/-- The marginal precision matrix $\Theta(I)$ (`arxiv_v1.tex:250`). -/
def marginalPrecision {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (I : Finset ι) : Matrix I I ℝ :=
  precisionMatrix (marginalVariogram Γ I)

theorem marginalPrecision_def {ι : Type*} [DecidableEq ι] (Γ : Matrix ι ι ℝ) (I : Finset ι) :
    marginalPrecision Γ I = precisionMatrix (marginalVariogram Γ I) := by rfl

/-- The marginal resistance curvature vector $\mathbf{p}(I)$ (`arxiv_v1.tex:250`). -/
def marginalCurvature {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (I : Finset ι) : I → ℝ :=
  resistanceCurvature (marginalVariogram Γ I)

theorem marginalCurvature_def {ι : Type*} [DecidableEq ι] (Γ : Matrix ι ι ℝ) (I : Finset ι) :
    marginalCurvature Γ I = resistanceCurvature (marginalVariogram Γ I) := by rfl

/-- The marginal resistance radius $\sigma^2(I)$ (`arxiv_v1.tex:250`, `arxiv_v1.tex:155`). -/
def marginalSigmaSq {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (I : Finset ι) : ℝ :=
  resistanceRadius (marginalVariogram Γ I)

theorem marginalSigmaSq_def {ι : Type*} [DecidableEq ι] (Γ : Matrix ι ι ℝ) (I : Finset ι) :
    marginalSigmaSq Γ I = resistanceRadius (marginalVariogram Γ I) := by rfl

/-! ### 7. Exponent measure densities, conditional parameters, and extremal CI -/

/-- The Hüsler–Reiss exponent measure density (`arxiv_v1.tex:223`, Eq. (2)):
$$\lambda(\mathbf{y}) := \sqrt{\frac{-(2\pi)^{1-d}}{\det \mathrm{CM}(\Gamma)}}
\exp\left(-\frac{1}{2}\begin{pmatrix}\mathbf{y} & 1\end{pmatrix}
\mathrm{CM}(\Gamma)^{-1}\begin{pmatrix}\mathbf{y} \\ 1\end{pmatrix}\right).$$ -/
def hrExponentDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (y : ι → ℝ) : ℝ :=
  Real.sqrt (-(2 * Real.pi) ^ (1 - (Fintype.card ι : ℤ)) / (cayleyMenger Γ).det) *
    Real.exp (-(1 / 2 : ℝ) *
      (Sum.elim y (fun _ : Unit ↦ 1) ⬝ᵥ
        ((cayleyMenger Γ)⁻¹ *ᵥ Sum.elim y (fun _ : Unit ↦ 1))))

theorem hrExponentDensity_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (y : ι → ℝ) :
    hrExponentDensity Γ y =
      Real.sqrt (-(2 * Real.pi) ^ (1 - (Fintype.card ι : ℤ)) / (cayleyMenger Γ).det) *
        Real.exp (-(1 / 2 : ℝ) *
          (Sum.elim y (fun _ : Unit ↦ 1) ⬝ᵥ
            ((cayleyMenger Γ)⁻¹ *ᵥ Sum.elim y (fun _ : Unit ↦ 1)))) := by rfl

theorem hrExponentDensity_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (y : ι → ℝ) :
    0 < hrExponentDensity Γ y := by
  rw [hrExponentDensity_def]
  refine mul_pos (Real.sqrt_pos.mpr ?_) (Real.exp_pos _)
  have hpi : 0 < (2 * Real.pi) ^ (1 - (Fintype.card ι : ℤ)) :=
    zpow_pos (by positivity) _
  exact div_pos_of_neg_of_neg (neg_neg_of_pos hpi) (det_cayleyMenger_neg hΓ)

/-- The marginal exponent measure density $\lambda_I(\mathbf{y}_I)$ of $\mathbf{Y}_{(I)}$
(`arxiv_v1.tex:200`, `arxiv_v1.tex:247`). -/
def hrMarginalDensity {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (I : Finset ι) (y : I → ℝ) : ℝ :=
  hrExponentDensity (marginalVariogram Γ I) y

theorem hrMarginalDensity_def {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (I : Finset ι) (y : I → ℝ) :
    hrMarginalDensity Γ I y = hrExponentDensity (marginalVariogram Γ I) y := by rfl

/-- The conditional exponent measure density
$\lambda(\mathbf{y}_A \mid \mathbf{y}_C) :=
\frac{\lambda_{AC}(\mathbf{y}_{AC})}{\lambda_C(\mathbf{y}_C)}$
for disjoint subsets $A, C \subseteq [d]$ (`arxiv_v1.tex:200`). -/
def hrConditionalDensity {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (A C : Finset ι) (y : ι → ℝ) : ℝ :=
  hrMarginalDensity Γ (A ∪ C) (fun i ↦ y i.1) / hrMarginalDensity Γ C (fun i ↦ y i.1)

theorem hrConditionalDensity_def {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (A C : Finset ι) (y : ι → ℝ) :
    hrConditionalDensity Γ A C y =
      hrMarginalDensity Γ (A ∪ C) (fun i ↦ y i.1) / hrMarginalDensity Γ C (fun i ↦ y i.1) := by
  rfl

/-- Explicit definition of the $A \times (C \oplus \mathrm{Unit})$ cross-block
$\begin{pmatrix} -\frac{1}{2}\Gamma_{A,C} & \mathbf{1} \end{pmatrix}$ (`arxiv_v1.tex:260`). -/
def condBorderBlock {ι : Type*} (Γ : Matrix ι ι ℝ) (A C : Finset ι) :
    Matrix A (C ⊕ Unit) ℝ :=
  Matrix.of fun i j ↦ Sum.casesOn j (fun c ↦ -(1 / 2 : ℝ) * Γ i.1 c.1) (fun _ ↦ 1)

theorem condBorderBlock_def {ι : Type*} (Γ : Matrix ι ι ℝ) (A C : Finset ι) :
    condBorderBlock Γ A C =
      Matrix.of fun i j ↦ Sum.casesOn j (fun c ↦ -(1 / 2 : ℝ) * Γ i.1 c.1) (fun _ ↦ 1) := by
  rfl

@[simp]
theorem condBorderBlock_inl {ι : Type*} (Γ : Matrix ι ι ℝ) (A C : Finset ι) (a : A) (c : C) :
    condBorderBlock Γ A C a (Sum.inl c) = -(1 / 2 : ℝ) * Γ a.1 c.1 := by rfl

@[simp]
theorem condBorderBlock_inr {ι : Type*} (Γ : Matrix ι ι ℝ) (A C : Finset ι) (a : A) (u : Unit) :
    condBorderBlock Γ A C a (Sum.inr u) = 1 := by rfl

/-- The conditional Gaussian covariance matrix $\Sigma^*(A \mid C)$ (`arxiv_v1.tex:260`):
$$\Sigma^* = -\frac{1}{2}\Gamma_{A,A} -
\begin{pmatrix} -\frac{1}{2}\Gamma_{A,C} & \mathbf{1} \end{pmatrix}
\mathrm{CM}(\Gamma_{C,C})^{-1}
\begin{pmatrix} -\frac{1}{2}\Gamma_{C,A} \\ \mathbf{1}^\top \end{pmatrix}.$$ -/
def condCovMatrix {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (A C : Finset ι) : Matrix A A ℝ :=
  -(1 / 2 : ℝ) • marginalVariogram Γ A -
    condBorderBlock Γ A C * (cayleyMenger (marginalVariogram Γ C))⁻¹ * (condBorderBlock Γ A C)ᵀ

theorem condCovMatrix_def {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (A C : Finset ι) :
    condCovMatrix Γ A C =
      -(1 / 2 : ℝ) • marginalVariogram Γ A -
        condBorderBlock Γ A C * (cayleyMenger (marginalVariogram Γ C))⁻¹ *
          (condBorderBlock Γ A C)ᵀ := by rfl

/-- The conditional Gaussian mean vector $\mu^*(A \mid C)(\mathbf{y}_C)$ (`arxiv_v1.tex:269`):
$$\mu^* = \begin{pmatrix} -\frac{1}{2}\Gamma_{A,C} & \mathbf{1} \end{pmatrix}
\mathrm{CM}(\Gamma_{C,C})^{-1}
\begin{pmatrix} \mathbf{y}_C \\ 1 \end{pmatrix}.$$ -/
def condMeanVec {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (A C : Finset ι) (yC : C → ℝ) : A → ℝ :=
  (condBorderBlock Γ A C * (cayleyMenger (marginalVariogram Γ C))⁻¹) *ᵥ
    Sum.elim yC (fun _ : Unit ↦ 1)

theorem condMeanVec_def {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (A C : Finset ι) (yC : C → ℝ) :
    condMeanVec Γ A C yC =
      (condBorderBlock Γ A C * (cayleyMenger (marginalVariogram Γ C))⁻¹) *ᵥ
        Sum.elim yC (fun _ : Unit ↦ 1) := by rfl

/-- **Definition 1 (`\label{definition: extremal CI}`, `arxiv_v1.tex:205-212`)**:
For a Hüsler–Reiss vector with variogram $\Gamma$ and subsets $A, B, C \subseteq [d]$,
$\mathbf{Y}_A$ is *extremal conditionally independent* of $\mathbf{Y}_B$ given $\mathbf{Y}_C$,
denoted $\mathbf{Y}_A \perp_e \mathbf{Y}_B \mid \mathbf{Y}_C$, if and only if the exponent measure
density of $\mathbf{Y}_{(ABC)}$ factors as
$$\lambda_{ABC}(\mathbf{y}_{ABC}) \lambda_C(\mathbf{y}_C) =
\lambda_{AC}(\mathbf{y}_{AC}) \lambda_{BC}(\mathbf{y}_{BC})
\quad \text{for all } \mathbf{y}_{ABC} \in \mathcal{L}_{ABC}.$$ -/
def ExtremalCondIndep {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (A B C : Finset ι) : Prop :=
  ∀ y : ι → ℝ, (fun i : ↥(A ∪ B ∪ C) ↦ y i.1) ∈ paretoSupport ↥(A ∪ B ∪ C) →
    hrMarginalDensity Γ (A ∪ B ∪ C) (fun i ↦ y i.1) *
        hrMarginalDensity Γ C (fun i ↦ y i.1) =
      hrMarginalDensity Γ (A ∪ C) (fun i ↦ y i.1) *
        hrMarginalDensity Γ (B ∪ C) (fun i ↦ y i.1)

theorem extremalCondIndep_def {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) (A B C : Finset ι) :
    ExtremalCondIndep Γ A B C ↔
      ∀ y : ι → ℝ, (fun i : ↥(A ∪ B ∪ C) ↦ y i.1) ∈ paretoSupport ↥(A ∪ B ∪ C) →
        hrMarginalDensity Γ (A ∪ B ∪ C) (fun i ↦ y i.1) *
            hrMarginalDensity Γ C (fun i ↦ y i.1) =
          hrMarginalDensity Γ (A ∪ C) (fun i ↦ y i.1) *
            hrMarginalDensity Γ (B ∪ C) (fun i ↦ y i.1) := by rfl

/-- Two vertex subsets $A, B \subseteq V$ are separated by $C \subseteq V$ in an undirected graph
$G$ if every walk in $G$ from a vertex in $A$ to a vertex in $B$ passes through $C$. -/
def GraphSeparates {V : Type*} (G : SimpleGraph V) (A B C : Finset V) : Prop :=
  ∀ ⦃a : V⦄, a ∈ A → ∀ ⦃b : V⦄, b ∈ B → ∀ w : G.Walk a b, ∃ c ∈ C, c ∈ w.support

theorem graphSeparates_def {V : Type*} (G : SimpleGraph V) (A B C : Finset V) :
    GraphSeparates G A B C ↔
      ∀ ⦃a : V⦄, a ∈ A → ∀ ⦃b : V⦄, b ∈ B → ∀ w : G.Walk a b, ∃ c ∈ C, c ∈ w.support := by rfl

/-- The *undirected extremal global Markov property* with respect to an undirected graph
$G = (V, E)$ (`arxiv_v1.tex:213`): for any nonempty disjoint $A, B, C \subseteq V$ such that $C$
separates $A$ and $B$ in $G$, $\mathbf{Y}_A \perp_e \mathbf{Y}_B \mid \mathbf{Y}_C$. -/
def HasExtremalGlobalMarkov {V : Type*} [DecidableEq V]
    (Γ : Matrix V V ℝ) (G : SimpleGraph V) : Prop :=
  ∀ A B C : Finset V, A.Nonempty → B.Nonempty → C.Nonempty →
    Disjoint A B → Disjoint A C → Disjoint B C →
    GraphSeparates G A B C → ExtremalCondIndep Γ A B C

theorem hasExtremalGlobalMarkov_def {V : Type*} [DecidableEq V]
    (Γ : Matrix V V ℝ) (G : SimpleGraph V) :
    HasExtremalGlobalMarkov Γ G ↔
      ∀ A B C : Finset V, A.Nonempty → B.Nonempty → C.Nonempty →
        Disjoint A B → Disjoint A C → Disjoint B C →
        GraphSeparates G A B C → ExtremalCondIndep Γ A B C := by rfl

/-- The *undirected extremal pairwise Markov property* with respect to an undirected graph
$G = (V, E)$ (`arxiv_v1.tex:213`): for every distinct non-edge $ij \notin E(G)$,
$Y_i \perp_e Y_j \mid \mathbf{Y}_{V \setminus \{i, j\}}$. -/
def HasExtremalPairwiseMarkov {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : Matrix V V ℝ) (G : SimpleGraph V) : Prop :=
  ∀ i j : V, i ≠ j → ¬G.Adj i j →
    ExtremalCondIndep Γ {i} {j} (Finset.univ \ {i, j})

theorem hasExtremalPairwiseMarkov_def {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : Matrix V V ℝ) (G : SimpleGraph V) :
    HasExtremalPairwiseMarkov Γ G ↔
      ∀ i j : V, i ≠ j → ¬G.Adj i j →
        ExtremalCondIndep Γ {i} {j} (Finset.univ \ {i, j}) := by rfl

/-- A Hüsler–Reiss distribution with variogram $\Gamma$ satisfies *extremal multivariate total
positivity of order 2* ($\mathrm{EMTP}_2$, `arxiv_v1.tex:311`) if all off-diagonal entries of its
precision matrix $\Theta(\Gamma)$ are non-positive (i.e. $\Theta(\Gamma)$ is a $Z$-matrix). -/
def IsEMTP2 {ι : Type*} [Fintype ι] [DecidableEq ι] (Γ : Matrix ι ι ℝ) : Prop :=
  (precisionMatrix Γ).IsZMatrix

theorem isEMTP2_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Γ : Matrix ι ι ℝ) :
    IsEMTP2 Γ ↔ (precisionMatrix Γ).IsZMatrix := by rfl

theorem isEMTP2_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : Matrix ι ι ℝ} :
    IsEMTP2 Γ ↔ ∀ i j : ι, i ≠ j → precisionMatrix Γ i j ≤ 0 := by
  rw [isEMTP2_def, Matrix.isZMatrix_iff]

attribute [irreducible] resistanceCurvature

end Papers.arxiv_2601_21931

end
