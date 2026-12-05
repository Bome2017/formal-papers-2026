module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Swart, Johannes Brust, "A Nonmonotone
   Gradient-Based Algorithm for Symmetric Nonnegative Matrix Factorization and Graph
   Clustering", arXiv:2606.02887 (v1), https://arxiv.org/abs/2606.02887. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02887.SNMPBB

/-!
# Graph-Regularized SNMPBB (Graph-SNMPBB)

Formalization of the normalized graph Laplacian `L = I - D^{-1/2} V D^{-1/2}`, its edge-difference
quadratic form and positive semidefiniteness, the Graph-SNMPBB objective and partial gradients,
exact Fréchet gradients, convexity, Sylvester-operator Lipschitz continuity with constant
`‖Wᵀ W‖₂ + λ + γ ‖L‖₂`, and global convergence (Sections 2.2 and 3.2).

## Main declarations

* `Papers.«arxiv-2606.02887».rowDegree`, `Papers.«arxiv-2606.02887».invSqrtDegreeDiag`, and
  `Papers.«arxiv-2606.02887».normGraphLaplacian`: row-sum vertex degree, inverse square-root degree
  diagonal matrix `D^{-1/2}`, and normalized graph Laplacian `L = I - D^{-1/2} V D^{-1/2}`.
* `Papers.«arxiv-2606.02887».dotProduct_normGraphLaplacian_mulVec_nonneg` and
  `Papers.«arxiv-2606.02887».posSemidef_normGraphLaplacian`: edge-difference quadratic form,
  nonnegativity, and positive semidefiniteness of `L` for symmetric nonnegative `V` with positive
  degrees.
* `Papers.«arxiv-2606.02887».graphSnmpbbObj`, `Papers.«arxiv-2606.02887».graphSnmpbbGradW`, and
  `Papers.«arxiv-2606.02887».graphSnmpbbGradH`: the Graph-SNMPBB objective and partial gradients.
* `Papers.«arxiv-2606.02887».graphSnmpbbGradH_sub_eq` and
  `Papers.«arxiv-2606.02887».graphSnmpbbGradH_lipschitz`: sharp Sylvester-operator difference
  identity `(Wᵀ W + λ I_r)(H₁ - H₂) + γ (H₁ - H₂) L` and Lipschitz bound `‖Wᵀ W‖₂ + λ + γ ‖L‖₂`.
* `Papers.«arxiv-2606.02887».graphSnmpbb_convergence_W` and
  `Papers.«arxiv-2606.02887».graphSnmpbb_convergence_H`: global convergence of Graph-SNMPBB.
* `Papers.«arxiv-2606.02887».exists_graphSnmpbbGradH_sub_ne_rightMul`: genuine-carrier witness
  showing that `(Wᵀ W + λ I_r)(H₁ - H₂) + γ (H₁ - H₂) L` need not equal the right-multiplied
  expression `(H₁ - H₂)(Wᵀ W + λ I + γ L)` written in `article_v3.tex:999,1001`.

## Source correspondence

* Section 2.2 (`sec:reg`, `eq:gsnmp`, Eqs. (7)–(9)): Graph-SNMPBB objective, normalized graph
  Laplacian, and partial gradients.
* Section 3.2 (lines 990–1009): Graph-SNMPBB convexity, gradient Lipschitz continuity, and global
  convergence.
-/

public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace Papers.arxiv_2606_02887

section NormalizedGraphLaplacian

variable {n : Type*} [Fintype n]

/-- Row-sum vertex degree `d_i = ∑_j V_{ij}` of a similarity matrix `V`. -/
def rowDegree (V : Matrix n n ℝ) (i : n) : ℝ :=
  ∑ j : n, V i j

theorem rowDegree_def (V : Matrix n n ℝ) (i : n) :
    rowDegree V i = ∑ j : n, V i j := by
  unfold rowDegree; rfl

theorem rowDegree_nonneg {V : Matrix n n ℝ} (hV : IsNonnegMatrix V) (i : n) :
    0 ≤ rowDegree V i := by
  rw [rowDegree_def]
  rw [isNonnegMatrix_iff] at hV
  exact Finset.sum_nonneg fun j _ ↦ hV i j

/-- Diagonal inverse square-root degree matrix `D^{-1/2} = diag((√d_i)⁻¹)`. -/
def invSqrtDegreeDiag [DecidableEq n] (V : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (rowDegree V i))⁻¹

theorem invSqrtDegreeDiag_def [DecidableEq n] (V : Matrix n n ℝ) :
    invSqrtDegreeDiag V = Matrix.diagonal fun i ↦ (Real.sqrt (rowDegree V i))⁻¹ := by
  unfold invSqrtDegreeDiag; rfl

theorem isSymm_invSqrtDegreeDiag [DecidableEq n] (V : Matrix n n ℝ) :
    (invSqrtDegreeDiag V).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Normalized graph Laplacian `L = I - D^{-1/2} V D^{-1/2}` of a similarity matrix `V`. -/
def normGraphLaplacian [DecidableEq n] (V : Matrix n n ℝ) : Matrix n n ℝ :=
  1 - invSqrtDegreeDiag V * V * invSqrtDegreeDiag V

theorem normGraphLaplacian_def [DecidableEq n] (V : Matrix n n ℝ) :
    normGraphLaplacian V = 1 - invSqrtDegreeDiag V * V * invSqrtDegreeDiag V := by
  unfold normGraphLaplacian; rfl

theorem isSymm_normGraphLaplacian [DecidableEq n] {V : Matrix n n ℝ} (hSymm : V.IsSymm) :
    (normGraphLaplacian V).IsSymm := by
  rw [Matrix.IsSymm, normGraphLaplacian_def, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_invSqrtDegreeDiag V).eq, hSymm.eq,
    Matrix.mul_assoc]

theorem isHermitian_normGraphLaplacian [DecidableEq n] {V : Matrix n n ℝ} (hSymm : V.IsSymm) :
    (normGraphLaplacian V).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_normGraphLaplacian hSymm

/-- Weighted edge-difference identity for the normalized graph Laplacian quadratic form when every
vertex has positive row degree `d_i > 0`:
`xᵀ L x = (1 / 2) ∑_{i, j} V_{ij} (x_i / √d_i - x_j / √d_j)²`. -/
theorem dotProduct_normGraphLaplacian_mulVec_eq_half_sum [DecidableEq n]
    {V : Matrix n n ℝ} (hSymm : V.IsSymm) (hDeg : ∀ i, 0 < rowDegree V i) (x : n → ℝ) :
    dotProduct x (normGraphLaplacian V *ᵥ x) =
      (1 / 2) * ∑ i : n, ∑ j : n,
        V i j * (x i / Real.sqrt (rowDegree V i) - x j / Real.sqrt (rowDegree V j)) ^ 2 := by
  set y : n → ℝ := fun i ↦ x i / Real.sqrt (rowDegree V i)
  have hdiag : ∀ i : n, ∑ j : n, V i j * y i ^ 2 = x i ^ 2 := by
    intro i
    rw [← Finset.sum_mul, ← rowDegree_def]
    dsimp only [y]
    rw [div_pow, Real.sq_sqrt (hDeg i).le, mul_div_cancel₀ _ (hDeg i).ne']
  have hdiag_symm : ∑ i : n, ∑ j : n, V i j * y j ^ 2 = ∑ i : n, x i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcol : ∑ i : n, V i j * y j ^ 2 = ∑ i : n, V j i * y j ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : V i j = V j i := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hSymm.eq j) i
      rw [hij]
    rw [hcol, hdiag j]
  have hdiag_left : ∑ i : n, ∑ j : n, V i j * y i ^ 2 = ∑ i : n, x i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ hdiag i
  have hcross : dotProduct x ((invSqrtDegreeDiag V * V * invSqrtDegreeDiag V) *ᵥ x) =
      ∑ i : n, ∑ j : n, V i j * (y i * y j) := by
    simp only [dotProduct, Matrix.mulVec, invSqrtDegreeDiag_def, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [y]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hlhs : dotProduct x (normGraphLaplacian V *ᵥ x) =
      (∑ i : n, x i ^ 2) - ∑ i : n, ∑ j : n, V i j * (y i * y j) := by
    rw [normGraphLaplacian_def, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hcross]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hrhs : ∑ i : n, ∑ j : n, V i j * (y i - y j) ^ 2 =
      (∑ i : n, ∑ j : n, V i j * y i ^ 2) -
        2 * (∑ i : n, ∑ j : n, V i j * (y i * y j)) +
        (∑ i : n, ∑ j : n, V i j * y j ^ 2) := by
    have hexp : ∀ i j : n,
        V i j * (y i - y j) ^ 2 =
          (V i j * y i ^ 2 - 2 * (V i j * (y i * y j))) + V i j * y j ^ 2 := fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hlhs]
  dsimp only [y] at hrhs hdiag_left hdiag_symm ⊢
  linarith

/-- Nonnegativity of `xᵀ L x` for symmetric nonnegative `V` with positive vertex degrees. -/
theorem dotProduct_normGraphLaplacian_mulVec_nonneg [DecidableEq n]
    {V : Matrix n n ℝ} (hSymm : V.IsSymm) (hNonneg : IsNonnegMatrix V)
    (hDeg : ∀ i, 0 < rowDegree V i) (x : n → ℝ) :
    0 ≤ dotProduct x (normGraphLaplacian V *ᵥ x) := by
  rw [dotProduct_normGraphLaplacian_mulVec_eq_half_sum hSymm hDeg]
  rw [isNonnegMatrix_iff] at hNonneg
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (hNonneg i j) (sq_nonneg _)

/-- Positive semidefiniteness of the normalized graph Laplacian `L = I - D^{-1/2} V D^{-1/2}`. -/
theorem posSemidef_normGraphLaplacian [DecidableEq n]
    {V : Matrix n n ℝ} (hSymm : V.IsSymm) (hNonneg : IsNonnegMatrix V)
    (hDeg : ∀ i, 0 < rowDegree V i) :
    (normGraphLaplacian V).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_normGraphLaplacian hSymm)
    fun x ↦ ?_
  rw [star_trivial]
  exact dotProduct_normGraphLaplacian_mulVec_nonneg hSymm hNonneg hDeg x

/-- Nonnegativity of the regularizer trace `tr(H L Hᵀ) ≥ 0` for any positive semidefinite `L`. -/
theorem trace_mul_posSemidef_mul_transpose_nonneg {r : Type*} [Fintype r]
    {L : Matrix n n ℝ} (hPSD : L.PosSemidef) (H : Matrix r n ℝ) :
    0 ≤ (H * L * Hᵀ).trace := by
  have htrace : (H * L * Hᵀ).trace = ∑ k : r, dotProduct (H k) (L *ᵥ H k) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [htrace]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  simpa [star_trivial] using hPSD.dotProduct_mulVec_nonneg (H k)

end NormalizedGraphLaplacian

section GraphSNMPBB

/-- Graph-regularized `W`-gradient `∇_W f(W, H; λ, γ) = W H Hᵀ - V Hᵀ + λ W - λ Hᵀ`,
identical to `snmpbbGradW`. -/
def graphSnmpbbGradW {n r : Type*} [Fintype n] [Fintype r]
    (V : Matrix n n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam : ℝ) :
    Matrix n r ℝ :=
  snmpbbGradW V W H lam

/-- Graph-regularized `H`-gradient `∇_H f(W, H; λ, γ) = Wᵀ W H - Wᵀ V + λ H - λ Wᵀ + γ H L`. -/
def graphSnmpbbGradH {n r : Type*} [Fintype n] [Fintype r]
    (V L : Matrix n n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam γ : ℝ) :
    Matrix r n ℝ :=
  snmpbbGradH V W H lam + γ • (H * L)

theorem graphSnmpbbGradW_def {n r : Type*} [Fintype n] [Fintype r]
    (V : Matrix n n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam : ℝ) :
    graphSnmpbbGradW V W H lam = snmpbbGradW V W H lam := by
  unfold graphSnmpbbGradW; rfl

theorem graphSnmpbbGradH_def {n r : Type*} [Fintype n] [Fintype r]
    (V L : Matrix n n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam γ : ℝ) :
    graphSnmpbbGradH V L W H lam γ = snmpbbGradH V W H lam + γ • (H * L) := by
  unfold graphSnmpbbGradH; rfl

private lemma isSymm_of_posSemidef {ι : Type*} {L : Matrix ι ι ℝ} (hPSD : L.PosSemidef) :
    L.IsSymm := by
  have h := hPSD.isHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

variable {n r : Type*} [Fintype n] [Fintype r]

/-- Graph-regularized Symmetric NMF objective
`f(W, H; λ, γ) = (1/2) ‖V - WH‖_F² + (λ/2) ‖W - Hᵀ‖_F² + (γ/2) tr(H L Hᵀ)`. -/
def graphSnmpbbObj (V L : Matrix n n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam γ : ℝ) : ℝ :=
  snmpbbObj V W H lam + (γ / 2) * (H * L * Hᵀ).trace

theorem graphSnmpbbObj_def (V L : Matrix n n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ)
    (lam γ : ℝ) :
    graphSnmpbbObj V L W H lam γ = snmpbbObj V W H lam + (γ / 2) * (H * L * Hᵀ).trace := by
  unfold graphSnmpbbObj; rfl

theorem graphSnmpbbObj_zero_reg (V L : Matrix n n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ)
    (lam : ℝ) :
    graphSnmpbbObj V L W H lam 0 = snmpbbObj V W H lam := by
  rw [graphSnmpbbObj_def]
  ring

theorem graphSnmpbbObj_nonneg (V : Matrix n n ℝ) {L : Matrix n n ℝ} (hPSD : L.PosSemidef)
    (W : Matrix n r ℝ) (H : Matrix r n ℝ) {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 ≤ γ) :
    0 ≤ graphSnmpbbObj V L W H lam γ := by
  rw [graphSnmpbbObj_def]
  exact add_nonneg (snmpbbObj_nonneg V W H hlam)
    (mul_nonneg (by positivity) (trace_mul_posSemidef_mul_transpose_nonneg hPSD H))

/-- Exact quadratic Taylor expansion of `W ↦ f(W, H; λ, γ)`: since the graph regularizer depends
only on `H`, the `W`-increment matches `snmpbbObj_add_left_eq`. -/
theorem graphSnmpbbObj_add_left_eq (V L : Matrix n n ℝ) (W Δ : Matrix n r ℝ)
    (H : Matrix r n ℝ) (lam γ : ℝ) :
    graphSnmpbbObj V L (W + Δ) H lam γ - graphSnmpbbObj V L W H lam γ =
      frobeniusInner (graphSnmpbbGradW V W H lam) Δ +
        (1 / 2) * frobeniusNorm (Δ * H) ^ 2 + (lam / 2) * frobeniusNorm Δ ^ 2 := by
  rw [graphSnmpbbObj_def, graphSnmpbbObj_def, graphSnmpbbGradW_def]
  have h := snmpbbObj_add_left_eq V W Δ H lam
  linarith

/-- Exact quadratic Taylor expansion of `H ↦ f(W, H; λ, γ)` for symmetric `L`:
`f(W, H + Δ; λ, γ) - f(W, H; λ, γ) = ⟪∇_H f(W, H; λ, γ), Δ⟫_F + (1/2) ‖W Δ‖_F² +
(λ/2) ‖Δ‖_F² + (γ/2) tr(Δ L Δᵀ)`. -/
theorem graphSnmpbbObj_add_right_eq (V : Matrix n n ℝ) {L : Matrix n n ℝ} (hSymm : L.IsSymm)
    (W : Matrix n r ℝ) (H Δ : Matrix r n ℝ) (lam γ : ℝ) :
    graphSnmpbbObj V L W (H + Δ) lam γ - graphSnmpbbObj V L W H lam γ =
      frobeniusInner (graphSnmpbbGradH V L W H lam γ) Δ +
        (1 / 2) * frobeniusNorm (W * Δ) ^ 2 + (lam / 2) * frobeniusNorm Δ ^ 2 +
        (γ / 2) * (Δ * L * Δᵀ).trace := by
  rw [graphSnmpbbObj_def, graphSnmpbbObj_def, graphSnmpbbGradH_def]
  have hbase := snmpbbObj_add_right_eq V W H Δ lam
  have hexp : (H + Δ) * L * (H + Δ)ᵀ =
      H * L * Hᵀ + H * L * Δᵀ + Δ * L * Hᵀ + Δ * L * Δᵀ := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    abel
  have hcross1 : (H * L * Δᵀ).trace = frobeniusInner (H * L) Δ := by
    rw [frobeniusInner_eq_trace_transpose_mul, Matrix.trace_mul_comm (H * L)ᵀ Δ,
      ← Matrix.trace_transpose (Δ * (H * L)ᵀ), Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  have hcross2 : (Δ * L * Hᵀ).trace = (H * L * Δᵀ).trace := by
    calc
      (Δ * L * Hᵀ).trace = ((Δ * L * Hᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (H * Lᵀ * Δᵀ).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (H * L * Δᵀ).trace := by rw [hSymm.eq]
  have htr : ((H + Δ) * L * (H + Δ)ᵀ).trace =
      (H * L * Hᵀ).trace + 2 * frobeniusInner (H * L) Δ + (Δ * L * Δᵀ).trace := by
    rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hcross2, hcross1]
    ring
  rw [htr, frobeniusInner_add_left, frobeniusInner_smul_left]
  linarith

section GraphHasGrad
open scoped Matrix.Norms.Frobenius

/-- `graphSnmpbbGradW V W H lam` is the exact Fréchet gradient of
`W ↦ graphSnmpbbObj V L W H lam γ`. -/
theorem hasGradientAt_graphSnmpbbObj_left (V L : Matrix n n ℝ) (W : Matrix n r ℝ)
    (H : Matrix r n ℝ) (lam γ : ℝ) :
    let _ := Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := n) (n := r)
    HasGradientAt (fun X ↦ graphSnmpbbObj V L X H lam γ) (graphSnmpbbGradW V W H lam) W := by
  let _ := Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := n) (n := r)
  have h := hasGradientAt_snmpbbObj_left V W H lam
  rw [hasGradientAt_iff_isLittleO] at h ⊢
  have heq : (fun X ↦ graphSnmpbbObj V L X H lam γ - graphSnmpbbObj V L W H lam γ -
      inner ℝ (graphSnmpbbGradW V W H lam) (X - W)) =
      (fun X ↦ snmpbbObj V X H lam - snmpbbObj V W H lam -
        inner ℝ (snmpbbGradW V W H lam) (X - W)) := by
    funext X
    rw [graphSnmpbbObj_def, graphSnmpbbObj_def, graphSnmpbbGradW_def]
    ring
  rwa [heq]

/-- `graphSnmpbbGradH V L W H lam γ` is the exact Fréchet gradient of
`H ↦ graphSnmpbbObj V L W H lam γ` when `L` is symmetric. -/
theorem hasGradientAt_graphSnmpbbObj_right (V : Matrix n n ℝ) {L : Matrix n n ℝ}
    (hSymm : L.IsSymm) (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam γ : ℝ) :
    let _ := Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := r) (n := n)
    HasGradientAt (fun Y ↦ graphSnmpbbObj V L W Y lam γ)
      (graphSnmpbbGradH V L W H lam γ) H := by
  let _ := Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := r) (n := n)
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set C := (1 / 2) * frobeniusNorm W ^ 2 + |lam| / 2 + (|γ| / 2) * spectralNorm L + 1
  have hC : 0 < C := by
    dsimp only [C]
    have h1 : 0 ≤ (1 / 2) * frobeniusNorm W ^ 2 + |lam| / 2 := by positivity
    have h2 : 0 ≤ (|γ| / 2) * spectralNorm L :=
      mul_nonneg (by positivity) (spectralNorm_nonneg L)
    linarith
  refine Metric.eventually_nhds_iff.mpr ⟨c / C, div_pos hc hC, fun Y hYdist ↦ ?_⟩
  rw [dist_eq_norm] at hYdist
  have hbound :
      ‖graphSnmpbbObj V L W Y lam γ - graphSnmpbbObj V L W H lam γ -
        inner ℝ (graphSnmpbbGradH V L W H lam γ) (Y - H)‖ ≤
      C * ‖Y - H‖ ^ 2 := by
    have hY : Y = H + (Y - H) := (add_sub_cancel H Y).symm
    have hquad : graphSnmpbbObj V L W Y lam γ - graphSnmpbbObj V L W H lam γ =
        frobeniusInner (graphSnmpbbGradH V L W H lam γ) (Y - H) +
          (1 / 2) * frobeniusNorm (W * (Y - H)) ^ 2 + (lam / 2) * frobeniusNorm (Y - H) ^ 2 +
          (γ / 2) * ((Y - H) * L * (Y - H)ᵀ).trace := by
      conv_lhs => rw [hY]
      exact graphSnmpbbObj_add_right_eq V hSymm W H (Y - H) lam γ
    rw [hquad, ← frobeniusInner_eq_inner]
    have hdiff : frobeniusInner (graphSnmpbbGradH V L W H lam γ) (Y - H) +
        (1 / 2) * frobeniusNorm (W * (Y - H)) ^ 2 + (lam / 2) * frobeniusNorm (Y - H) ^ 2 +
        (γ / 2) * ((Y - H) * L * (Y - H)ᵀ).trace -
        frobeniusInner (graphSnmpbbGradH V L W H lam γ) (Y - H) =
        (1 / 2) * frobeniusNorm (W * (Y - H)) ^ 2 + (lam / 2) * frobeniusNorm (Y - H) ^ 2 +
        (γ / 2) * ((Y - H) * L * (Y - H)ᵀ).trace := by
      ring
    rw [hdiff, Real.norm_eq_abs, ← frobeniusNorm_eq_norm]
    have hmul : frobeniusNorm (W * (Y - H)) ^ 2 ≤
        frobeniusNorm W ^ 2 * frobeniusNorm (Y - H) ^ 2 := by
      rw [← mul_pow]
      exact sq_le_sq₀ (frobeniusNorm_nonneg _)
        (mul_nonneg (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)) |>.2
        (frobeniusNorm_mul_le W (Y - H))
    have htr : |((Y - H) * L * (Y - H)ᵀ).trace| ≤
        spectralNorm L * frobeniusNorm (Y - H) ^ 2 := by
      have heq : ((Y - H) * L * (Y - H)ᵀ).trace = frobeniusInner (Y - H) ((Y - H) * Lᵀ) := by
        rw [← frobeniusInner_mul_right (Y - H) L (Y - H), frobeniusInner_eq_trace_transpose_mul,
          Matrix.trace_mul_comm ((Y - H) * L)ᵀ (Y - H), Matrix.transpose_mul,
          Matrix.mul_assoc, ← Matrix.trace_transpose ((Y - H) * (Lᵀ * (Y - H)ᵀ))]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [heq]
      calc
        |frobeniusInner (Y - H) ((Y - H) * Lᵀ)|
          ≤ frobeniusNorm (Y - H) * frobeniusNorm ((Y - H) * Lᵀ) := abs_frobeniusInner_le _ _
        _ ≤ frobeniusNorm (Y - H) * (frobeniusNorm (Y - H) * spectralNorm Lᵀ) :=
            mul_le_mul_of_nonneg_left (frobeniusNorm_mul_le_mul_spectralNorm _ _)
              (frobeniusNorm_nonneg _)
        _ = spectralNorm L * frobeniusNorm (Y - H) ^ 2 := by
            rw [spectralNorm_transpose]
            ring
    have hγtr : |(γ / 2) * ((Y - H) * L * (Y - H)ᵀ).trace| ≤
        (|γ| / 2) * (spectralNorm L * frobeniusNorm (Y - H) ^ 2) := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left htr (by positivity)
    have hγhi := (abs_le.mp hγtr).2
    have hγlo := (abs_le.mp hγtr).1
    have hlam : lam * frobeniusNorm (Y - H) ^ 2 ≤ |lam| * frobeniusNorm (Y - H) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self lam) (sq_nonneg _)
    have hlamNeg : -lam * frobeniusNorm (Y - H) ^ 2 ≤ |lam| * frobeniusNorm (Y - H) ^ 2 :=
      mul_le_mul_of_nonneg_right (neg_le_abs lam) (sq_nonneg _)
    rw [abs_le]
    dsimp only [C]
    constructor <;> nlinarith [sq_nonneg (frobeniusNorm (W * (Y - H))),
      sq_nonneg (frobeniusNorm (Y - H)), sq_nonneg (frobeniusNorm W)]
  calc
    ‖graphSnmpbbObj V L W Y lam γ - graphSnmpbbObj V L W H lam γ -
        inner ℝ (graphSnmpbbGradH V L W H lam γ) (Y - H)‖
      ≤ C * ‖Y - H‖ ^ 2 := hbound
    _ = (C * ‖Y - H‖) * ‖Y - H‖ := by ring
    _ ≤ (C * (c / C)) * ‖Y - H‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYdist.le hC.le) (norm_nonneg _)
    _ = c * ‖Y - H‖ := by rw [mul_div_cancel₀ _ hC.ne']

end GraphHasGrad

/-- Convexity of `W ↦ f(W, H; λ, γ)` for `λ ≥ 0`. -/
theorem convexOn_graphSnmpbbObj_left (V L : Matrix n n ℝ) (H : Matrix r n ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (γ : ℝ) :
    ConvexOn ℝ Set.univ (fun W : Matrix n r ℝ ↦ graphSnmpbbObj V L W H lam γ) := by
  refine ⟨convex_univ, fun W₁ hW₁ W₂ hW₂ a b ha hb hab ↦ ?_⟩
  have hbase := (convexOn_snmpbbObj_left V H hlam).2 hW₁ hW₂ ha hb hab
  dsimp only at hbase ⊢
  rw [graphSnmpbbObj_def, graphSnmpbbObj_def, graphSnmpbbObj_def, smul_eq_mul, smul_eq_mul]
  rw [smul_eq_mul, smul_eq_mul] at hbase
  set c := (γ / 2) * (H * L * Hᵀ).trace
  have hc : a * c + b * c = c := by linear_combination c * hab
  linarith

/-- Convexity of `H ↦ f(W, H; λ, γ)` for positive semidefinite `L`, `λ ≥ 0`, and `γ ≥ 0`. -/
theorem convexOn_graphSnmpbbObj_right (V : Matrix n n ℝ) {L : Matrix n n ℝ}
    (hPSD : L.PosSemidef) (W : Matrix n r ℝ) {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 ≤ γ) :
    ConvexOn ℝ Set.univ (fun H : Matrix r n ℝ ↦ graphSnmpbbObj V L W H lam γ) := by
  have hSymm : L.IsSymm := isSymm_of_posSemidef hPSD
  refine ⟨convex_univ, fun H₁ _ H₂ _ a b ha hb hab ↦ ?_⟩
  set H := a • H₁ + b • H₂
  have hΔ₁ : H₁ = H + (H₁ - H) := (add_sub_cancel H H₁).symm
  have hΔ₂ : H₂ = H + (H₂ - H) := (add_sub_cancel H H₂).symm
  have hlin : a • (H₁ - H) + b • (H₂ - H) = 0 := by
    dsimp only [H]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    linear_combination -(a * H₁ i j + b * H₂ i j) * hab
  have hq₁ : graphSnmpbbObj V L W H₁ lam γ = graphSnmpbbObj V L W H lam γ +
      frobeniusInner (graphSnmpbbGradH V L W H lam γ) (H₁ - H) +
        (1 / 2) * frobeniusNorm (W * (H₁ - H)) ^ 2 + (lam / 2) * frobeniusNorm (H₁ - H) ^ 2 +
        (γ / 2) * ((H₁ - H) * L * (H₁ - H)ᵀ).trace := by
    have := graphSnmpbbObj_add_right_eq V hSymm W H (H₁ - H) lam γ
    rw [← hΔ₁] at this
    linarith
  have hq₂ : graphSnmpbbObj V L W H₂ lam γ = graphSnmpbbObj V L W H lam γ +
      frobeniusInner (graphSnmpbbGradH V L W H lam γ) (H₂ - H) +
        (1 / 2) * frobeniusNorm (W * (H₂ - H)) ^ 2 + (lam / 2) * frobeniusNorm (H₂ - H) ^ 2 +
        (γ / 2) * ((H₂ - H) * L * (H₂ - H)ᵀ).trace := by
    have := graphSnmpbbObj_add_right_eq V hSymm W H (H₂ - H) lam γ
    rw [← hΔ₂] at this
    linarith
  have hgrad0 : a * frobeniusInner (graphSnmpbbGradH V L W H lam γ) (H₁ - H) +
      b * frobeniusInner (graphSnmpbbGradH V L W H lam γ) (H₂ - H) = 0 := by
    rw [← frobeniusInner_smul_right, ← frobeniusInner_smul_right, ← frobeniusInner_add_right,
      hlin, frobeniusInner_zero_right]
  have habH : a * graphSnmpbbObj V L W H lam γ + b * graphSnmpbbObj V L W H lam γ =
      graphSnmpbbObj V L W H lam γ := by
    linear_combination graphSnmpbbObj V L W H lam γ * hab
  have htr1 : 0 ≤ ((H₁ - H) * L * (H₁ - H)ᵀ).trace :=
    trace_mul_posSemidef_mul_transpose_nonneg hPSD (H₁ - H)
  have htr2 : 0 ≤ ((H₂ - H) * L * (H₂ - H)ᵀ).trace :=
    trace_mul_posSemidef_mul_transpose_nonneg hPSD (H₂ - H)
  have hpos1 : 0 ≤ a * ((1 / 2) * frobeniusNorm (W * (H₁ - H)) ^ 2 +
      (lam / 2) * frobeniusNorm (H₁ - H) ^ 2 +
      (γ / 2) * ((H₁ - H) * L * (H₁ - H)ᵀ).trace) :=
    mul_nonneg ha (by positivity)
  have hpos2 : 0 ≤ b * ((1 / 2) * frobeniusNorm (W * (H₂ - H)) ^ 2 +
      (lam / 2) * frobeniusNorm (H₂ - H) ^ 2 +
      (γ / 2) * ((H₂ - H) * L * (H₂ - H)ᵀ).trace) :=
    mul_nonneg hb (by positivity)
  dsimp only
  rw [hq₁, hq₂, smul_eq_mul, smul_eq_mul]
  linarith

/-- Sharp Sylvester-operator difference identity for `∇_H f(W, ·; λ, γ)`:
`∇_H f(W, H₁; λ, γ) - ∇_H f(W, H₂; λ, γ) = (Wᵀ W + λ I_r)(H₁ - H₂) + γ (H₁ - H₂) L`. -/
theorem graphSnmpbbGradH_sub_eq [DecidableEq r] (V L : Matrix n n ℝ) (W : Matrix n r ℝ)
    (H₁ H₂ : Matrix r n ℝ) (lam γ : ℝ) :
    graphSnmpbbGradH V L W H₁ lam γ - graphSnmpbbGradH V L W H₂ lam γ =
      (Wᵀ * W + lam • 1) * (H₁ - H₂) + γ • ((H₁ - H₂) * L) := by
  rw [graphSnmpbbGradH_def, graphSnmpbbGradH_def]
  have h1 := snmpbbGradH_sub_eq V W H₁ H₂ lam
  have h2 : γ • (H₁ * L) - γ • (H₂ * L) = γ • ((H₁ - H₂) * L) := by
    rw [Matrix.sub_mul, smul_sub]
  calc
    (snmpbbGradH V W H₁ lam + γ • (H₁ * L)) - (snmpbbGradH V W H₂ lam + γ • (H₂ * L))
      = (snmpbbGradH V W H₁ lam - snmpbbGradH V W H₂ lam) + (γ • (H₁ * L) - γ • (H₂ * L)) := by
          abel
    _ = (Wᵀ * W + lam • 1) * (H₁ - H₂) + γ • ((H₁ - H₂) * L) := by rw [h1, h2]

/-- Lipschitz continuity of `∇_H f(W, ·; λ, γ)` with constant `L_H = ‖Wᵀ W‖₂ + λ + γ ‖L‖₂`. -/
theorem graphSnmpbbGradH_lipschitz (V L : Matrix n n ℝ) (W : Matrix n r ℝ)
    (H₁ H₂ : Matrix r n ℝ) {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 ≤ γ) :
    frobeniusNorm (graphSnmpbbGradH V L W H₁ lam γ - graphSnmpbbGradH V L W H₂ lam γ) ≤
      (spectralNorm (Wᵀ * W) + lam + γ * spectralNorm L) * frobeniusNorm (H₁ - H₂) := by
  classical
  rw [graphSnmpbbGradH_sub_eq]
  calc
    frobeniusNorm ((Wᵀ * W + lam • 1) * (H₁ - H₂) + γ • ((H₁ - H₂) * L))
      ≤ frobeniusNorm ((Wᵀ * W + lam • 1) * (H₁ - H₂)) +
          frobeniusNorm (γ • ((H₁ - H₂) * L)) := frobeniusNorm_add_le _ _
    _ ≤ (spectralNorm (Wᵀ * W) + lam) * frobeniusNorm (H₁ - H₂) +
          γ * (frobeniusNorm (H₁ - H₂) * spectralNorm L) := by
          gcongr
          · rw [← snmpbbGradH_sub_eq V W H₁ H₂ lam]
            exact snmpbbGradH_lipschitz V W H₁ H₂ hlam
          · rw [frobeniusNorm_smul, abs_of_nonneg hγ]
            exact mul_le_mul_of_nonneg_left (frobeniusNorm_mul_le_mul_spectralNorm _ _) hγ
    _ = (spectralNorm (Wᵀ * W) + lam + γ * spectralNorm L) * frobeniusNorm (H₁ - H₂) := by ring

/-- Upper-descent bound for `W ↦ f(W, H; λ, γ)` with smoothness constant `L_W = ‖H Hᵀ‖₂ + λ`. -/
theorem isDescentUpperBound_graphSnmpbbObj_left (V L : Matrix n n ℝ) (H : Matrix r n ℝ)
    (lam γ : ℝ) :
    IsDescentUpperBound (fun W ↦ graphSnmpbbObj V L W H lam γ)
      (fun W ↦ graphSnmpbbGradW V W H lam) (spectralNorm (H * Hᵀ) + lam) := by
  rw [isDescentUpperBound_iff]
  intro W₁ W₂
  have h := (isDescentUpperBound_iff _ _ _).mp
    (isDescentUpperBound_snmpbbObj_left V H lam) W₁ W₂
  dsimp only [graphSnmpbbObj, graphSnmpbbGradW] at h ⊢
  linarith

/-- Upper-descent bound for `H ↦ f(W, H; λ, γ)` with smoothness constant
`L_H = ‖Wᵀ W‖₂ + λ + γ ‖L‖₂`. -/
theorem isDescentUpperBound_graphSnmpbbObj_right (V : Matrix n n ℝ) {L : Matrix n n ℝ}
    (hSymm : L.IsSymm) (W : Matrix n r ℝ) (lam : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsDescentUpperBound (fun H ↦ graphSnmpbbObj V L W H lam γ)
      (fun H ↦ graphSnmpbbGradH V L W H lam γ)
      (spectralNorm (Wᵀ * W) + lam + γ * spectralNorm L) := by
  rw [isDescentUpperBound_iff]
  intro H₁ H₂
  have hH₂ : H₂ = H₁ + (H₂ - H₁) := (add_sub_cancel H₁ H₂).symm
  have hquad : graphSnmpbbObj V L W H₂ lam γ - graphSnmpbbObj V L W H₁ lam γ =
      frobeniusInner (graphSnmpbbGradH V L W H₁ lam γ) (H₂ - H₁) +
        (1 / 2) * frobeniusNorm (W * (H₂ - H₁)) ^ 2 + (lam / 2) * frobeniusNorm (H₂ - H₁) ^ 2 +
        (γ / 2) * ((H₂ - H₁) * L * (H₂ - H₁)ᵀ).trace := by
    conv_lhs => rw [hH₂]
    exact graphSnmpbbObj_add_right_eq V hSymm W H₁ (H₂ - H₁) lam γ
  have hmul : frobeniusNorm (W * (H₂ - H₁)) ^ 2 ≤
      spectralNorm (Wᵀ * W) * frobeniusNorm (H₂ - H₁) ^ 2 := by
    have hinner : frobeniusNorm (W * (H₂ - H₁)) ^ 2 =
        frobeniusInner (H₂ - H₁) ((Wᵀ * W) * (H₂ - H₁)) := by
      rw [frobeniusNorm_sq, frobeniusInner_mul_left, Matrix.mul_assoc]
    rw [hinner]
    calc
      frobeniusInner (H₂ - H₁) ((Wᵀ * W) * (H₂ - H₁))
        ≤ |frobeniusInner (H₂ - H₁) ((Wᵀ * W) * (H₂ - H₁))| := le_abs_self _
      _ ≤ frobeniusNorm (H₂ - H₁) * frobeniusNorm ((Wᵀ * W) * (H₂ - H₁)) :=
          abs_frobeniusInner_le _ _
      _ ≤ frobeniusNorm (H₂ - H₁) * (spectralNorm (Wᵀ * W) * frobeniusNorm (H₂ - H₁)) :=
          mul_le_mul_of_nonneg_left (frobeniusNorm_mul_le_spectralNorm_mul _ _)
            (frobeniusNorm_nonneg _)
      _ = spectralNorm (Wᵀ * W) * frobeniusNorm (H₂ - H₁) ^ 2 := by ring
  have htr : ((H₂ - H₁) * L * (H₂ - H₁)ᵀ).trace ≤
      spectralNorm L * frobeniusNorm (H₂ - H₁) ^ 2 := by
    have heq : ((H₂ - H₁) * L * (H₂ - H₁)ᵀ).trace =
        frobeniusInner (H₂ - H₁) ((H₂ - H₁) * Lᵀ) := by
      rw [← frobeniusInner_mul_right (H₂ - H₁) L (H₂ - H₁), frobeniusInner_eq_trace_transpose_mul,
        Matrix.trace_mul_comm ((H₂ - H₁) * L)ᵀ (H₂ - H₁), Matrix.transpose_mul,
        Matrix.mul_assoc, ← Matrix.trace_transpose ((H₂ - H₁) * (Lᵀ * (H₂ - H₁)ᵀ))]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [heq]
    calc
      frobeniusInner (H₂ - H₁) ((H₂ - H₁) * Lᵀ)
        ≤ |frobeniusInner (H₂ - H₁) ((H₂ - H₁) * Lᵀ)| := le_abs_self _
      _ ≤ frobeniusNorm (H₂ - H₁) * frobeniusNorm ((H₂ - H₁) * Lᵀ) := abs_frobeniusInner_le _ _
      _ ≤ frobeniusNorm (H₂ - H₁) * (frobeniusNorm (H₂ - H₁) * spectralNorm Lᵀ) :=
          mul_le_mul_of_nonneg_left (frobeniusNorm_mul_le_mul_spectralNorm _ _)
            (frobeniusNorm_nonneg _)
      _ = spectralNorm L * frobeniusNorm (H₂ - H₁) ^ 2 := by
          rw [spectralNorm_transpose]
          ring
  have hγtr : (γ / 2) * ((H₂ - H₁) * L * (H₂ - H₁)ᵀ).trace ≤
      (γ / 2) * (spectralNorm L * frobeniusNorm (H₂ - H₁) ^ 2) :=
    mul_le_mul_of_nonneg_left htr (by positivity)
  linarith

theorem continuous_graphSnmpbbGradH (V L : Matrix n n ℝ) (W : Matrix n r ℝ) (lam γ : ℝ) :
    let _ := Matrix.frobeniusSeminormedAddCommGroup (m := r) (n := n) (α := ℝ)
    Continuous (fun H : Matrix r n ℝ ↦ graphSnmpbbGradH V L W H lam γ) := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := r) (n := n) (α := ℝ)
  refine Metric.continuous_iff.mpr fun H ε hε ↦ ?_
  set K := spectralNorm (Wᵀ * W) + |lam| + |γ| * spectralNorm L
  have hK : 0 < K + 1 := by
    dsimp only [K]
    have h1 : 0 ≤ spectralNorm (Wᵀ * W) + |lam| :=
      add_nonneg (spectralNorm_nonneg _) (abs_nonneg _)
    have h2 : 0 ≤ |γ| * spectralNorm L := mul_nonneg (abs_nonneg _) (spectralNorm_nonneg _)
    linarith
  refine ⟨ε / (K + 1), div_pos hε hK, fun H' hH' ↦ ?_⟩
  rw [dist_eq_norm, ← frobeniusNorm_eq_norm] at hH' ⊢
  have hdiff : graphSnmpbbGradH V L W H' lam γ - graphSnmpbbGradH V L W H lam γ =
      (Wᵀ * W) * (H' - H) + lam • (H' - H) + γ • ((H' - H) * L) := by
    rw [graphSnmpbbGradH_def, graphSnmpbbGradH_def, snmpbbGradH_def, snmpbbGradH_def,
      Matrix.mul_sub, Matrix.sub_mul, smul_sub, smul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
    abel
  have hnorm : frobeniusNorm (graphSnmpbbGradH V L W H' lam γ -
      graphSnmpbbGradH V L W H lam γ) ≤ K * frobeniusNorm (H' - H) := by
    rw [hdiff]
    calc
      frobeniusNorm ((Wᵀ * W) * (H' - H) + lam • (H' - H) + γ • ((H' - H) * L))
        ≤ frobeniusNorm ((Wᵀ * W) * (H' - H) + lam • (H' - H)) +
            frobeniusNorm (γ • ((H' - H) * L)) := frobeniusNorm_add_le _ _
      _ ≤ (frobeniusNorm ((Wᵀ * W) * (H' - H)) + frobeniusNorm (lam • (H' - H))) +
            |γ| * frobeniusNorm ((H' - H) * L) := by
            gcongr
            · exact frobeniusNorm_add_le _ _
            · exact (frobeniusNorm_smul _ _).le
      _ ≤ (spectralNorm (Wᵀ * W) * frobeniusNorm (H' - H) + |lam| * frobeniusNorm (H' - H)) +
            |γ| * (frobeniusNorm (H' - H) * spectralNorm L) := by
            gcongr
            · exact frobeniusNorm_mul_le_spectralNorm_mul _ _
            · exact (frobeniusNorm_smul _ _).le
            · exact frobeniusNorm_mul_le_mul_spectralNorm _ _
      _ = K * frobeniusNorm (H' - H) := by dsimp only [K]; ring
  calc
    frobeniusNorm (graphSnmpbbGradH V L W H' lam γ - graphSnmpbbGradH V L W H lam γ)
      ≤ K * frobeniusNorm (H' - H) := hnorm
    _ ≤ (K + 1) * frobeniusNorm (H' - H) :=
        mul_le_mul_of_nonneg_right (by linarith) (frobeniusNorm_nonneg _)
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hH' hK
    _ = ε := mul_div_cancel₀ _ hK.ne'

/-- **Global convergence of Graph-SNMPBB (`W`-subproblem)**:
under positive semidefinite `L`, `λ ≥ 0`, `γ ≥ 0`, and `L_W = ‖H Hᵀ‖₂ + λ < 2 ρ₀`, every
accumulation point of `{W_k}_{k ≥ 0}` is a first-order stationary point of `W ↦ f(W, H; λ, γ)` on
the nonnegative orthant. -/
theorem graphSnmpbb_convergence_W (V : Matrix n n ℝ) {L : Matrix n n ℝ} (hPSD : L.PosSemidef)
    (H : Matrix r n ℝ) {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    {W₀ : Matrix n r ℝ} (hW₀ : IsNonnegMatrix W₀)
    {α₀ αMin αMax ρ₀ φ τ : ℝ}
    (hαMin : 0 < αMin) (hα₀ : αMin ≤ α₀ ∧ α₀ ≤ αMax)
    (hρ₀ : 0 < ρ₀) (hLρStrict : spectralNorm (H * Hᵀ) + lam < 2 * ρ₀)
    {η θ : ℕ → ℝ} {ηMax : ℝ} (hη0 : ∀ k, 0 ≤ η k) (hηhi : ∀ k, η k ≤ ηMax) (hηMax : ηMax < 1)
    {θMin θMax : ℝ} (hθMin : 0 < θMin) (hθlo : ∀ k, θMin ≤ θ k) (hθhi : ∀ k, θ k ≤ θMax)
    (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hφθ : θMax < φ) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let f : Matrix n r ℝ → ℝ := fun W ↦ graphSnmpbbObj V L W H lam γ
    let g : Matrix n r ℝ → Matrix n r ℝ := fun W ↦ graphSnmpbbGradW V W H lam
    let W := nmpbbIterate f g W₀ α₀ αMin αMax ρ₀ φ τ η θ
    let D := nmpbbDir f g W₀ α₀ αMin αMax ρ₀ φ τ η θ
    let F := nmpbbRef f g W₀ α₀ αMin αMax ρ₀ φ τ η θ
    (∀ k, IsNonnegMatrix (W k)) ∧
    Tendsto (fun k ↦ frobeniusNorm (D k)) atTop (𝓝 0) ∧
    (∃ FStar : ℝ, 0 ≤ FStar ∧ Tendsto F atTop (𝓝 FStar) ∧
      Tendsto (fun k ↦ f (W k)) atTop (𝓝 FStar)) ∧
    (∀ {ψ : ℕ → ℕ} {WStar : Matrix n r ℝ}, StrictMono ψ →
      (let _ := Matrix.frobeniusSeminormedAddCommGroup (m := n) (n := r) (α := ℝ)
       Tendsto (fun j ↦ W (ψ j)) atTop (𝓝 WStar)) →
      IsFirstOrderStationary g WStar) := by
  intro f g W D F
  have hdesc := isDescentUpperBound_graphSnmpbbObj_left V L H lam γ
  have hWfeas : ∀ k, IsNonnegMatrix (W k) :=
    isNonnegMatrix_nmpbbIterate hW₀ hφ0 hφ1 hτ0 hτ1.le η θ
  have hfNonneg : ∀ k, 0 ≤ f (W k) := fun k ↦ graphSnmpbbObj_nonneg V hPSD (W k) H hlam hγ
  obtain ⟨_, hDZero, hFex⟩ :=
    nmpbb_tendsto_dir_zero hdesc hαMin hα₀ hρ₀ hLρStrict.le
      hη0 hηhi hηMax hθMin hθlo hθhi hφ0 hφθ hτ0 hτ1 hWfeas hfNonneg
  refine ⟨hWfeas, hDZero, hFex, fun {ψ WStar} hψ hSubseq ↦ ?_⟩
  exact nmpbb_isFirstOrderStationary_of_subseq (continuous_snmpbbGradW V H lam)
    hdesc hαMin hα₀ hρ₀ hLρStrict
    hη0 hηhi hηMax hθMin hθlo hθhi hφ0 hφθ hτ0 hτ1 hWfeas hfNonneg hψ hSubseq

/-- **Global convergence of Graph-SNMPBB (`H`-subproblem)**:
for positive semidefinite `L`, `λ ≥ 0`, `γ ≥ 0`, and `L_H = ‖Wᵀ W‖₂ + λ + γ ‖L‖₂ < 2 ρ₀`, the
Graph-SNMPBB `H`-iterates remain nonnegative, satisfy `‖D_k‖_F → 0`, have converging objective
values, and every accumulation point is a first-order stationary point of `H ↦ f(W, H; λ, γ)` on
the nonnegative orthant. -/
theorem graphSnmpbb_convergence_H (V : Matrix n n ℝ) {L : Matrix n n ℝ} (hPSD : L.PosSemidef)
    (W : Matrix n r ℝ) {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    {H₀ : Matrix r n ℝ} (hH₀ : IsNonnegMatrix H₀)
    {α₀ αMin αMax ρ₀ φ τ : ℝ}
    (hαMin : 0 < αMin) (hα₀ : αMin ≤ α₀ ∧ α₀ ≤ αMax)
    (hρ₀ : 0 < ρ₀)
    (hLρStrict : spectralNorm (Wᵀ * W) + lam + γ * spectralNorm L < 2 * ρ₀)
    {η θ : ℕ → ℝ} {ηMax : ℝ} (hη0 : ∀ k, 0 ≤ η k) (hηhi : ∀ k, η k ≤ ηMax) (hηMax : ηMax < 1)
    {θMin θMax : ℝ} (hθMin : 0 < θMin) (hθlo : ∀ k, θMin ≤ θ k) (hθhi : ∀ k, θ k ≤ θMax)
    (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hφθ : θMax < φ) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let f : Matrix r n ℝ → ℝ := fun H ↦ graphSnmpbbObj V L W H lam γ
    let g : Matrix r n ℝ → Matrix r n ℝ := fun H ↦ graphSnmpbbGradH V L W H lam γ
    let Hseq := nmpbbIterate f g H₀ α₀ αMin αMax ρ₀ φ τ η θ
    let D := nmpbbDir f g H₀ α₀ αMin αMax ρ₀ φ τ η θ
    let F := nmpbbRef f g H₀ α₀ αMin αMax ρ₀ φ τ η θ
    (∀ k, IsNonnegMatrix (Hseq k)) ∧
    Tendsto (fun k ↦ frobeniusNorm (D k)) atTop (𝓝 0) ∧
    (∃ FStar : ℝ, 0 ≤ FStar ∧ Tendsto F atTop (𝓝 FStar) ∧
      Tendsto (fun k ↦ f (Hseq k)) atTop (𝓝 FStar)) ∧
    (∀ {ψ : ℕ → ℕ} {HStar : Matrix r n ℝ}, StrictMono ψ →
      (let _ := Matrix.frobeniusSeminormedAddCommGroup (m := r) (n := n) (α := ℝ)
       Tendsto (fun j ↦ Hseq (ψ j)) atTop (𝓝 HStar)) →
      IsFirstOrderStationary g HStar) := by
  intro f g Hseq D F
  have hSymm : L.IsSymm := isSymm_of_posSemidef hPSD
  have hdesc := isDescentUpperBound_graphSnmpbbObj_right V hSymm W lam hγ
  have hHfeas : ∀ k, IsNonnegMatrix (Hseq k) :=
    isNonnegMatrix_nmpbbIterate hH₀ hφ0 hφ1 hτ0 hτ1.le η θ
  have hfNonneg : ∀ k, 0 ≤ f (Hseq k) := fun k ↦ graphSnmpbbObj_nonneg V hPSD W (Hseq k) hlam hγ
  obtain ⟨_, hDZero, hFex⟩ :=
    nmpbb_tendsto_dir_zero hdesc hαMin hα₀ hρ₀ hLρStrict.le
      hη0 hηhi hηMax hθMin hθlo hθhi hφ0 hφθ hτ0 hτ1 hHfeas hfNonneg
  refine ⟨hHfeas, hDZero, hFex, fun {ψ HStar} hψ hSubseq ↦ ?_⟩
  exact nmpbb_isFirstOrderStationary_of_subseq (continuous_graphSnmpbbGradH V L W lam γ)
    hdesc hαMin hα₀ hρ₀ hLρStrict
    hη0 hηhi hηMax hθMin hθlo hθhi hφ0 hφθ hτ0 hτ1 hHfeas hfNonneg hψ hSubseq

/-- Intended-domain joint non-vacuity witness for `graphSnmpbb_convergence_H` on a connected
`3`-vertex similarity graph `V` (`n = 3, r = 2`) with `φ = 4 / 5 < 1` and asymmetric initial
factor `H₀` satisfying `H₀ * L ≠ 0`, proving non-stationarity of `H₀`, `‖D_k‖_F → 0`, and
existence of a convergent subsequence whose limit `HStar` is first-order stationary. -/
theorem graphSnmpbb_convergence_H_nonvacuous :
    let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let L : Matrix (Fin 3) (Fin 3) ℝ := normGraphLaplacian V
    let W : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let H₀ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun p j ↦ if p.val = j.val then 2 else 1
    let ρ₀ : ℝ := spectralNorm (Wᵀ * W) + 1 / 2 + (1 / 4) * spectralNorm L + 1
    let f : Matrix (Fin 2) (Fin 3) ℝ → ℝ := fun H ↦ graphSnmpbbObj V L W H (1 / 2) (1 / 4)
    let g : Matrix (Fin 2) (Fin 3) ℝ → Matrix (Fin 2) (Fin 3) ℝ :=
      fun H ↦ graphSnmpbbGradH V L W H (1 / 2) (1 / 4)
    let Hseq := nmpbbIterate f g H₀ (1 : ℝ) (1 / 10 : ℝ) (10 : ℝ) ρ₀ (4 / 5 : ℝ) (1 / 2 : ℝ)
      (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 1000 : ℝ))
    let D := nmpbbDir f g H₀ (1 : ℝ) (1 / 10 : ℝ) (10 : ℝ) ρ₀ (4 / 5 : ℝ) (1 / 2 : ℝ)
      (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 1000 : ℝ))
    L.PosSemidef ∧
    H₀ * L ≠ 0 ∧
    ¬ IsFirstOrderStationary g H₀ ∧
    Tendsto (fun k ↦ frobeniusNorm (D k)) atTop (𝓝 0) ∧
    ∃ (ψ : ℕ → ℕ) (HStar : Matrix (Fin 2) (Fin 3) ℝ),
      StrictMono ψ ∧
      (let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin 2) (n := Fin 3) (α := ℝ)
       Tendsto (fun j ↦ Hseq (ψ j)) atTop (𝓝 HStar)) ∧
      IsFirstOrderStationary g HStar := by
  intro V L W H₀ ρ₀ f g Hseq D
  have hSymmV : V.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V]
  have hNonnegV : IsNonnegMatrix V := by
    rw [isNonnegMatrix_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [V]
  have hDegEq : ∀ i : Fin 3, rowDegree V i = 2 := by
    intro i; fin_cases i <;> simp [rowDegree_def, V, Fin.sum_univ_three] <;> norm_num
  have hDegV : ∀ i : Fin 3, 0 < rowDegree V i := fun i ↦ by rw [hDegEq i]; norm_num
  have hPSD : L.PosSemidef := posSemidef_normGraphLaplacian hSymmV hNonnegV hDegV
  have hlam : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hWspec : 0 ≤ spectralNorm (Wᵀ * W) := spectralNorm_nonneg _
  have hLspec : 0 ≤ spectralNorm L := spectralNorm_nonneg _
  have hH₀ : IsNonnegMatrix H₀ := by
    rw [isNonnegMatrix_iff]
    intro p j
    simp only [H₀, Matrix.of_apply]
    split_ifs <;> norm_num
  have hρ₀ : 0 < ρ₀ := by dsimp only [ρ₀]; linarith
  have hLρ : spectralNorm (Wᵀ * W) + 1 / 2 + (1 / 4) * spectralNorm L < 2 * ρ₀ := by
    dsimp only [ρ₀]; linarith
  have hconv := graphSnmpbb_convergence_H V hPSD W hlam hγ hH₀
    (α₀ := 1) (αMin := 1 / 10) (αMax := 10) (ρ₀ := ρ₀) (φ := 4 / 5) (τ := 1 / 2)
    (η := fun _ ↦ 1 / 2) (θ := fun _ ↦ 1 / 1000) (ηMax := 1 / 2)
    (θMin := 1 / 1000) (θMax := 1 / 1000)
    (by norm_num) ⟨by norm_num, by norm_num⟩ hρ₀ hLρ
    (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (by norm_num)
    (by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hInvSq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hL00 : L 0 0 = 1 := by
    simp [L, normGraphLaplacian_def, invSqrtDegreeDiag_def, V, hDegEq,
      Matrix.mul_apply, Fin.sum_univ_three]
  have hL10 : L 1 0 = -1 / 2 := by
    simp only [L, normGraphLaplacian_def, invSqrtDegreeDiag_def, V, hDegEq,
      Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
      one_ne_zero, zero_ne_one, Fin.reduceEq]
    linear_combination -hInvSq
  have hL20 : L 2 0 = -1 / 2 := by
    simp only [L, normGraphLaplacian_def, invSqrtDegreeDiag_def, V, hDegEq,
      Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
      one_ne_zero, zero_ne_one, Fin.reduceEq]
    linear_combination -hInvSq
  have hHL_ne : H₀ * L ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_three, H₀, Matrix.of_apply, Matrix.zero_apply,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, zero_ne_one,
      Nat.reduceEqDiff, hL00, hL10, hL20] at h00
    norm_num at h00
  have hNonStat : ¬ IsFirstOrderStationary g H₀ := by
    rw [isFirstOrderStationary_iff_kkt]
    rintro ⟨_, _, hcomp⟩
    have h00 := hcomp 0 0
    simp only [g, graphSnmpbbGradH_def, snmpbbGradH_def, H₀, W, V,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_two,
      smul_eq_mul, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
      zero_ne_one, one_ne_zero, Nat.reduceEqDiff, hL00, hL10, hL20] at h00
    norm_num at h00
  -- Coercivity bound `frobeniusNorm (Hseq k) ≤ R` via `(1 / 4) ‖W - (Hseq k)ᵀ‖_F² ≤ f (Hseq k)`.
  have hSymmL : L.IsSymm := isSymm_of_posSemidef hPSD
  set Lmax := max (spectralNorm (Wᵀ * W) + 1 / 2 + (1 / 4) * spectralNorm L) ρ₀
  have hdesc := (isDescentUpperBound_graphSnmpbbObj_right V hSymmL W (1 / 2) hγ).mono
    (le_max_left _ ρ₀)
  have hL' : 0 < Lmax := lt_of_lt_of_le hρ₀ (le_max_right _ _)
  have hLρ' : Lmax ≤ 2 * ρ₀ := max_le hLρ.le (by linarith)
  have href := nmpbb_ref_and_step_properties hdesc hL' (by norm_num) ⟨by norm_num, by norm_num⟩
    hρ₀ hLρ' (η := fun _ ↦ 1 / 2) (θ := fun _ ↦ 1 / 1000)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (θMin := 1 / 1000) (θMax := 1 / 1000) (by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hconv.1
  have hFmono : Antitone (nmpbbRef f g H₀ 1 (1 / 10) 10 ρ₀ (4 / 5) (1 / 2)
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 1000)) :=
    antitone_nat_of_succ_le fun k ↦ (href k).2.2.2
  set R : ℝ := Real.sqrt (4 * f H₀) + frobeniusNorm Wᵀ
  have hHbnd : ∀ k, frobeniusNorm (Hseq k) ≤ R := by
    intro k
    have hfk : f (Hseq k) ≤ f H₀ := by
      have h1 := (href k).1
      have h2 := hFmono (Nat.zero_le k)
      rw [nmpbbRef_zero] at h2
      exact h1.trans h2
    have hpen : (1 / 4 : ℝ) * frobeniusNorm (Hseq k - Wᵀ) ^ 2 ≤ f (Hseq k) := by
      dsimp only [f]
      rw [graphSnmpbbObj_def, snmpbbObj_def]
      have heq : frobeniusNorm (W - (Hseq k)ᵀ) = frobeniusNorm (Hseq k - Wᵀ) := by
        rw [← frobeniusNorm_transpose (W - (Hseq k)ᵀ), Matrix.transpose_sub,
          Matrix.transpose_transpose, ← frobeniusNorm_neg (Wᵀ - Hseq k), neg_sub]
      rw [heq]
      have hp1 : 0 ≤ (1 / 2 : ℝ) * frobeniusNorm (V - W * Hseq k) ^ 2 := by positivity
      have hp2 : 0 ≤ ((1 / 4 : ℝ) / 2) * (Hseq k * L * (Hseq k)ᵀ).trace :=
        mul_nonneg (by norm_num) (trace_mul_posSemidef_mul_transpose_nonneg hPSD (Hseq k))
      linarith
    have hsq : frobeniusNorm (Hseq k - Wᵀ) ^ 2 ≤ 4 * f H₀ := by linarith
    have hsub : frobeniusNorm (Hseq k - Wᵀ) ≤ Real.sqrt (4 * f H₀) := by
      rw [← Real.sqrt_sq (frobeniusNorm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    have htri : frobeniusNorm (Hseq k) ≤ frobeniusNorm (Hseq k - Wᵀ) + frobeniusNorm Wᵀ := by
      have heq : Hseq k = (Hseq k - Wᵀ) + Wᵀ := (sub_add_cancel (Hseq k) Wᵀ).symm
      conv_lhs => rw [heq]
      exact frobeniusNorm_add_le _ _
    dsimp only [R]
    linarith
  obtain ⟨ψ, HStar, hψ, hSubseq⟩ := exists_subseq_of_frobeniusNorm_le hHbnd
  exact ⟨hPSD, hHL_ne, hNonStat, hconv.2.1, ψ, HStar, hψ, hSubseq, hconv.2.2.2 hψ hSubseq⟩

/-- Genuine-carrier `2 × 2` counterexample showing that replacing row-sum degrees `d_i = ∑_j V_{ij}`
by diagonal entries `d_i = V_{ii}` (as written in `e_iᵀ V e_i`) destroys positive semidefiniteness
of `I - D^{-1/2} V D^{-1/2}` even on a symmetric strictly positive similarity matrix `V`. -/
theorem exists_diagDegree_laplacian_not_posSemidef :
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
    let DinvSqrt : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (V i i))⁻¹
    let Ldiag : Matrix (Fin 2) (Fin 2) ℝ := 1 - DinvSqrt * V * DinvSqrt
    V.IsSymm ∧ IsNonnegMatrix V ∧ (∀ i, 0 < V i i) ∧ (∀ i, 0 < rowDegree V i) ∧
    (normGraphLaplacian V).PosSemidef ∧ ¬ Ldiag.PosSemidef := by
  intro V DinvSqrt Ldiag
  have hSymm : V.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V]
  have hNonneg : IsNonnegMatrix V := by
    rw [isNonnegMatrix_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [V]
  have hDiagPos : ∀ i : Fin 2, 0 < V i i := by
    intro i; fin_cases i <;> simp [V]
  have hDegPos : ∀ i : Fin 2, 0 < rowDegree V i := by
    intro i; fin_cases i <;> simp [rowDegree_def, V, Fin.sum_univ_two] <;> norm_num
  refine ⟨hSymm, hNonneg, hDiagPos, hDegPos,
    posSemidef_normGraphLaplacian hSymm hNonneg hDegPos, ?_⟩
  intro hPSD
  have hquad := hPSD.dotProduct_mulVec_nonneg (fun _ : Fin 2 ↦ (1 : ℝ))
  simp only [star_trivial, dotProduct, Matrix.mulVec, Ldiag, DinvSqrt, V,
    Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, zero_ne_one, Real.sqrt_one, inv_one] at hquad
  norm_num at hquad

/-- Genuine-carrier `2 × 2` counterexample showing that even when `r = n = 2` (so
`Wᵀ W + λ I + γ L` is well-typed) and `V` is a symmetric nonnegative similarity matrix with
positive vertex degrees, `λ > 0`, `γ > 0`, and `H₁, H₂ ≥ 0`, the true gradient difference
`(Wᵀ W + λ I)(H₁ - H₂) + γ (H₁ - H₂) L` need not equal `(H₁ - H₂)(Wᵀ W + λ I + γ L)` because
`Wᵀ W` acts on the left while `L` acts on the right. -/
theorem exists_graphSnmpbbGradH_sub_ne_rightMul :
    ∃ (V : Matrix (Fin 2) (Fin 2) ℝ) (W H₁ H₂ : Matrix (Fin 2) (Fin 2) ℝ) (lam γ : ℝ),
      V.IsSymm ∧ IsNonnegMatrix V ∧ (∀ i, 0 < rowDegree V i) ∧
      IsNonnegMatrix W ∧ IsNonnegMatrix H₁ ∧ IsNonnegMatrix H₂ ∧
      0 < lam ∧ 0 < γ ∧
      (let L := normGraphLaplacian V
       graphSnmpbbGradH V L W H₁ lam γ - graphSnmpbbGradH V L W H₂ lam γ ≠
         (H₁ - H₂) * (Wᵀ * W + lam • 1 + γ • L)) := by
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let H₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let H₂ : Matrix (Fin 2) (Fin 2) ℝ := 0
  refine ⟨V, W, H₁, H₂, 1, 1, ?_, ?_, ?_, ?_, ?_, isNonnegMatrix_zero, zero_lt_one,
    zero_lt_one, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [V]
  · rw [isNonnegMatrix_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [V]
  · intro i; fin_cases i <;> simp [rowDegree_def, V, Fin.sum_univ_two]
  · rw [isNonnegMatrix_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [W]
  · rw [isNonnegMatrix_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [H₁]
  · dsimp only
    intro hEq
    rw [graphSnmpbbGradH_sub_eq] at hEq
    have h01 := congr_fun (congr_fun hEq 0) 1
    simp [V, W, H₁, H₂, Matrix.mul_apply, Fin.sum_univ_two] at h01

end GraphSNMPBB

end Papers.arxiv_2606_02887
