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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Topology.Sequences
public import Papers.arxiv_2606_02887.Basic
public import Papers.arxiv_2606_02887.NMPBB

/-!
# Symmetric Nonnegative Matrix Factorization via NMPBB (SNMPBB)

Formalization of the penalty-coupled Symmetric NMF objective, its partial gradients, convexity,
gradient Lipschitz continuity, and global convergence theorem (Theorem 3.1).

## Main declarations

* `Papers.«arxiv-2606.02887».nmfObj`, `Papers.«arxiv-2606.02887».symNmfObj`, and
  `Papers.«arxiv-2606.02887».snmpbbObj`: the standard NMF, exact Symmetric NMF, and
  penalty-coupled Symmetric NMF objective functions.
* `Papers.«arxiv-2606.02887».snmpbbGradW` and `Papers.«arxiv-2606.02887».snmpbbGradH`: the
  partial gradients `∇_W f(W, H; λ)` and `∇_H f(W, H; λ)`.
* `Papers.«arxiv-2606.02887».hasGradientAt_snmpbbObj_left`,
  `Papers.«arxiv-2606.02887».convexOn_snmpbbObj_left`, and
  `Papers.«arxiv-2606.02887».snmpbbGradW_lipschitz`: exact Fréchet gradient, convexity, and
  `‖H Hᵀ‖₂ + λ` Lipschitz continuity of `∇_W f(·, H; λ)`.
* `Papers.«arxiv-2606.02887».snmpbb_convergence_W` and
  `Papers.«arxiv-2606.02887».snmpbb_convergence_H`: global convergence of SNMPBB to first-order
  stationary points (Theorem 3.1).

## Source correspondence

* Section 1.1 (`nmf_original_objective`): standard NMF objective `f(W, H) = (1/2) ‖V - WH‖_F²`.
* Section 1.3 (`original_symnmf_objective`, `sym_obj_func`): Symmetric NMF objective and
  penalty-coupled objective `f(W, H; λ) = (1/2) ‖V - WH‖_F² + (λ/2) ‖W - Hᵀ‖_F²`.
* Section 2.1 (`eq:snmpbb_grada`, `eq:snmpbb_gradb`): partial gradients of `f(W, H; λ)`.
* Section 3.1 (`thm:convergence`, `eq:thrmobj`, lines 723–776): Theorem 3.1 and proof.
-/

public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace Papers.arxiv_2606_02887

section ObjectivesAndGradients

/-- Partial gradient `∇_W f(W, H; λ) = W H Hᵀ - V Hᵀ + λ W - λ Hᵀ`. -/
def snmpbbGradW {n r : Type*} [Fintype n] [Fintype r]
    (V : Matrix n n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam : ℝ) :
    Matrix n r ℝ :=
  W * H * Hᵀ - V * Hᵀ + lam • W - lam • Hᵀ

/-- Partial gradient `∇_H f(W, H; λ) = Wᵀ W H - Wᵀ V + λ H - λ Wᵀ`. -/
def snmpbbGradH {n r : Type*} [Fintype n] [Fintype r]
    (V : Matrix n n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam : ℝ) :
    Matrix r n ℝ :=
  Wᵀ * W * H - Wᵀ * V + lam • H - lam • Wᵀ

theorem snmpbbGradW_def {n r : Type*} [Fintype n] [Fintype r]
    (V : Matrix n n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam : ℝ) :
    snmpbbGradW V W H lam = W * H * Hᵀ - V * Hᵀ + lam • W - lam • Hᵀ := by
  unfold snmpbbGradW; rfl

theorem snmpbbGradH_def {n r : Type*} [Fintype n] [Fintype r]
    (V : Matrix n n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam : ℝ) :
    snmpbbGradH V W H lam = Wᵀ * W * H - Wᵀ * V + lam • H - lam • Wᵀ := by
  unfold snmpbbGradH; rfl

theorem snmpbbGradH_eq_transpose_gradW {n r : Type*} [Fintype n] [Fintype r]
    (V : Matrix n n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam : ℝ) :
    snmpbbGradH V W H lam = (snmpbbGradW Vᵀ Hᵀ Wᵀ lam)ᵀ := by
  rw [snmpbbGradH_def, snmpbbGradW_def]
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.mul_assoc]

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]

/-- Standard NMF objective `f(W, H) = (1 / 2) ‖V - W H‖_F²`. -/
def nmfObj (V : Matrix m n ℝ) (W : Matrix m r ℝ) (H : Matrix r n ℝ) : ℝ :=
  (1 / 2) * frobeniusNorm (V - W * H) ^ 2

/-- Exact Symmetric NMF objective `f(W, W) = (1 / 2) ‖V - W Wᵀ‖_F²`. -/
def symNmfObj (V : Matrix n n ℝ) (W : Matrix n r ℝ) : ℝ :=
  (1 / 2) * frobeniusNorm (V - W * Wᵀ) ^ 2

/-- Penalty-coupled Symmetric NMF objective
`f(W, H; λ) = (1 / 2) ‖V - W H‖_F² + (λ / 2) ‖W - Hᵀ‖_F²`. -/
def snmpbbObj (V : Matrix n n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam : ℝ) : ℝ :=
  (1 / 2) * frobeniusNorm (V - W * H) ^ 2 + (lam / 2) * frobeniusNorm (W - Hᵀ) ^ 2

theorem nmfObj_def (V : Matrix m n ℝ) (W : Matrix m r ℝ) (H : Matrix r n ℝ) :
    nmfObj V W H = (1 / 2) * frobeniusNorm (V - W * H) ^ 2 := by
  unfold nmfObj; rfl

theorem symNmfObj_def (V : Matrix n n ℝ) (W : Matrix n r ℝ) :
    symNmfObj V W = (1 / 2) * frobeniusNorm (V - W * Wᵀ) ^ 2 := by
  unfold symNmfObj; rfl

theorem snmpbbObj_def (V : Matrix n n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam : ℝ) :
    snmpbbObj V W H lam =
      (1 / 2) * frobeniusNorm (V - W * H) ^ 2 + (lam / 2) * frobeniusNorm (W - Hᵀ) ^ 2 := by
  unfold snmpbbObj; rfl

theorem symNmfObj_eq_nmfObj (V : Matrix n n ℝ) (W : Matrix n r ℝ) :
    symNmfObj V W = nmfObj V W Wᵀ := by
  rw [symNmfObj_def, nmfObj_def]

theorem snmpbbObj_zero_penalty (V : Matrix n n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ) :
    snmpbbObj V W H 0 = nmfObj V W H := by
  rw [snmpbbObj_def, nmfObj_def]
  ring

theorem snmpbbObj_symmetric_factors (V : Matrix n n ℝ) (W : Matrix n r ℝ) (lam : ℝ) :
    snmpbbObj V W Wᵀ lam = symNmfObj V W := by
  rw [snmpbbObj_def, symNmfObj_def, Matrix.transpose_transpose, sub_self, frobeniusNorm_zero]
  ring

theorem snmpbbObj_nonneg (V : Matrix n n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ snmpbbObj V W H lam := by
  rw [snmpbbObj_def]
  positivity

/-- Exact quadratic Taylor expansion of `W ↦ f(W, H; λ)`:
`f(W + Δ, H; λ) - f(W, H; λ) = ⟪∇_W f(W, H; λ), Δ⟫_F + (1 / 2) ‖Δ H‖_F² + (λ / 2) ‖Δ‖_F²`. -/
theorem snmpbbObj_add_left_eq (V : Matrix n n ℝ) (W Δ : Matrix n r ℝ)
    (H : Matrix r n ℝ) (lam : ℝ) :
    snmpbbObj V (W + Δ) H lam - snmpbbObj V W H lam =
      frobeniusInner (snmpbbGradW V W H lam) Δ +
        (1 / 2) * frobeniusNorm (Δ * H) ^ 2 + (lam / 2) * frobeniusNorm Δ ^ 2 := by
  rw [snmpbbObj_def, snmpbbObj_def, snmpbbGradW_def]
  have h1 : V - (W + Δ) * H = (V - W * H) - Δ * H := by
    rw [Matrix.add_mul]
    abel
  have h2 : W + Δ - Hᵀ = (W - Hᵀ) + Δ := by abel
  rw [h1, h2, frobeniusNorm_sq_sub, frobeniusNorm_sq_add]
  have h3 : frobeniusInner (V - W * H) (Δ * H) =
      frobeniusInner ((V - W * H) * Hᵀ) Δ := by
    rw [frobeniusInner_symm, frobeniusInner_mul_right, frobeniusInner_symm]
  rw [h3, Matrix.sub_mul]
  have h4 : frobeniusInner (W * H * Hᵀ - V * Hᵀ + lam • W - lam • Hᵀ) Δ =
      frobeniusInner (W * H * Hᵀ - V * Hᵀ) Δ + lam * frobeniusInner (W - Hᵀ) Δ := by
    simp only [frobeniusInner_sub_left, frobeniusInner_add_left, frobeniusInner_smul_left]
    ring
  rw [h4]
  simp only [frobeniusInner_sub_left]
  ring

/-- Exact quadratic Taylor expansion of `H ↦ f(W, H; λ)`:
`f(W, H + Δ; λ) - f(W, H; λ) = ⟪∇_H f(W, H; λ), Δ⟫_F + (1 / 2) ‖W Δ‖_F² + (λ / 2) ‖Δ‖_F²`. -/
theorem snmpbbObj_add_right_eq (V : Matrix n n ℝ) (W : Matrix n r ℝ)
    (H Δ : Matrix r n ℝ) (lam : ℝ) :
    snmpbbObj V W (H + Δ) lam - snmpbbObj V W H lam =
      frobeniusInner (snmpbbGradH V W H lam) Δ +
        (1 / 2) * frobeniusNorm (W * Δ) ^ 2 + (lam / 2) * frobeniusNorm Δ ^ 2 := by
  rw [snmpbbObj_def, snmpbbObj_def, snmpbbGradH_def]
  have h1 : V - W * (H + Δ) = (V - W * H) - W * Δ := by
    rw [Matrix.mul_add]
    abel
  have h2 : W - (H + Δ)ᵀ = (W - Hᵀ) - Δᵀ := by
    rw [Matrix.transpose_add]
    abel
  have hsub2 : frobeniusNorm ((W - Hᵀ) - Δᵀ) ^ 2 =
      frobeniusNorm (W - Hᵀ) ^ 2 - 2 * frobeniusInner (W - Hᵀ) Δᵀ + frobeniusNorm Δ ^ 2 := by
    rw [frobeniusNorm_sq_sub, frobeniusNorm_transpose]
  rw [h1, h2, frobeniusNorm_sq_sub, hsub2]
  have h3 : frobeniusInner (V - W * H) (W * Δ) =
      frobeniusInner (Wᵀ * (V - W * H)) Δ := by
    rw [frobeniusInner_symm, frobeniusInner_mul_left, frobeniusInner_symm]
  have h4 : frobeniusInner (W - Hᵀ) Δᵀ = frobeniusInner (Wᵀ - H) Δ := by
    rw [frobeniusInner_def, frobeniusInner_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [h3, h4, Matrix.mul_sub, ← Matrix.mul_assoc]
  have h5 : frobeniusInner (Wᵀ * W * H - Wᵀ * V + lam • H - lam • Wᵀ) Δ =
      frobeniusInner (Wᵀ * W * H - Wᵀ * V) Δ - lam * frobeniusInner (Wᵀ - H) Δ := by
    simp only [frobeniusInner_sub_left, frobeniusInner_add_left, frobeniusInner_smul_left]
    ring
  rw [h5]
  simp only [frobeniusInner_sub_left]
  ring

end ObjectivesAndGradients

section CalculusConvexityAndLipschitz

variable {n r : Type*} [Fintype n] [Fintype r]

section HasGrad
open scoped Matrix.Norms.Frobenius

/-- `snmpbbGradW V W H lam` is the exact Fréchet gradient of `W ↦ snmpbbObj V W H lam`
with respect to the Frobenius inner product. -/
theorem hasGradientAt_snmpbbObj_left (V : Matrix n n ℝ) (W : Matrix n r ℝ)
    (H : Matrix r n ℝ) (lam : ℝ) :
    let _ := Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := n) (n := r)
    HasGradientAt (fun X ↦ snmpbbObj V X H lam) (snmpbbGradW V W H lam) W := by
  let _ := Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := n) (n := r)
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set C := (1 / 2) * frobeniusNorm H ^ 2 + |lam| / 2 + 1
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  refine Metric.eventually_nhds_iff.mpr ⟨c / C, div_pos hc hC, fun X hXdist ↦ ?_⟩
  rw [dist_eq_norm] at hXdist
  have hbound :
      ‖snmpbbObj V X H lam - snmpbbObj V W H lam -
        inner ℝ (snmpbbGradW V W H lam) (X - W)‖ ≤
      C * ‖X - W‖ ^ 2 := by
    have hX : X = W + (X - W) := (add_sub_cancel W X).symm
    have hquad : snmpbbObj V X H lam - snmpbbObj V W H lam =
        frobeniusInner (snmpbbGradW V W H lam) (X - W) +
          (1 / 2) * frobeniusNorm ((X - W) * H) ^ 2 + (lam / 2) * frobeniusNorm (X - W) ^ 2 := by
      conv_lhs => rw [hX]
      exact snmpbbObj_add_left_eq V W (X - W) H lam
    rw [hquad, ← frobeniusInner_eq_inner]
    have hdiff : frobeniusInner (snmpbbGradW V W H lam) (X - W) +
        (1 / 2) * frobeniusNorm ((X - W) * H) ^ 2 + (lam / 2) * frobeniusNorm (X - W) ^ 2 -
        frobeniusInner (snmpbbGradW V W H lam) (X - W) =
        (1 / 2) * frobeniusNorm ((X - W) * H) ^ 2 + (lam / 2) * frobeniusNorm (X - W) ^ 2 := by
      ring
    rw [hdiff, Real.norm_eq_abs, ← frobeniusNorm_eq_norm]
    have hmul : frobeniusNorm ((X - W) * H) ^ 2 ≤
        frobeniusNorm (X - W) ^ 2 * frobeniusNorm H ^ 2 := by
      rw [← mul_pow]
      exact sq_le_sq₀ (frobeniusNorm_nonneg _)
        (mul_nonneg (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)) |>.2
        (frobeniusNorm_mul_le (X - W) H)
    have hlam : lam * frobeniusNorm (X - W) ^ 2 ≤ |lam| * frobeniusNorm (X - W) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self lam) (sq_nonneg _)
    have hlamNeg : -lam * frobeniusNorm (X - W) ^ 2 ≤ |lam| * frobeniusNorm (X - W) ^ 2 :=
      mul_le_mul_of_nonneg_right (neg_le_abs lam) (sq_nonneg _)
    rw [abs_le]
    dsimp only [C]
    constructor <;> nlinarith [sq_nonneg (frobeniusNorm ((X - W) * H)),
      sq_nonneg (frobeniusNorm (X - W)), sq_nonneg (frobeniusNorm H)]
  calc
    ‖snmpbbObj V X H lam - snmpbbObj V W H lam -
        inner ℝ (snmpbbGradW V W H lam) (X - W)‖
      ≤ C * ‖X - W‖ ^ 2 := hbound
    _ = (C * ‖X - W‖) * ‖X - W‖ := by ring
    _ ≤ (C * (c / C)) * ‖X - W‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXdist.le hC.le) (norm_nonneg _)
    _ = c * ‖X - W‖ := by rw [mul_div_cancel₀ _ hC.ne']

/-- `snmpbbGradH V W H lam` is the exact Fréchet gradient of `H ↦ snmpbbObj V W H lam`
with respect to the Frobenius inner product. -/
theorem hasGradientAt_snmpbbObj_right (V : Matrix n n ℝ) (W : Matrix n r ℝ)
    (H : Matrix r n ℝ) (lam : ℝ) :
    let _ := Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := r) (n := n)
    HasGradientAt (fun Y ↦ snmpbbObj V W Y lam) (snmpbbGradH V W H lam) H := by
  let _ := Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := r) (n := n)
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set C := (1 / 2) * frobeniusNorm W ^ 2 + |lam| / 2 + 1
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  refine Metric.eventually_nhds_iff.mpr ⟨c / C, div_pos hc hC, fun Y hYdist ↦ ?_⟩
  rw [dist_eq_norm] at hYdist
  have hbound :
      ‖snmpbbObj V W Y lam - snmpbbObj V W H lam -
        inner ℝ (snmpbbGradH V W H lam) (Y - H)‖ ≤
      C * ‖Y - H‖ ^ 2 := by
    have hY : Y = H + (Y - H) := (add_sub_cancel H Y).symm
    have hquad : snmpbbObj V W Y lam - snmpbbObj V W H lam =
        frobeniusInner (snmpbbGradH V W H lam) (Y - H) +
          (1 / 2) * frobeniusNorm (W * (Y - H)) ^ 2 + (lam / 2) * frobeniusNorm (Y - H) ^ 2 := by
      conv_lhs => rw [hY]
      exact snmpbbObj_add_right_eq V W H (Y - H) lam
    rw [hquad, ← frobeniusInner_eq_inner]
    have hdiff : frobeniusInner (snmpbbGradH V W H lam) (Y - H) +
        (1 / 2) * frobeniusNorm (W * (Y - H)) ^ 2 + (lam / 2) * frobeniusNorm (Y - H) ^ 2 -
        frobeniusInner (snmpbbGradH V W H lam) (Y - H) =
        (1 / 2) * frobeniusNorm (W * (Y - H)) ^ 2 + (lam / 2) * frobeniusNorm (Y - H) ^ 2 := by
      ring
    rw [hdiff, Real.norm_eq_abs, ← frobeniusNorm_eq_norm]
    have hmul : frobeniusNorm (W * (Y - H)) ^ 2 ≤
        frobeniusNorm W ^ 2 * frobeniusNorm (Y - H) ^ 2 := by
      rw [← mul_pow]
      exact sq_le_sq₀ (frobeniusNorm_nonneg _)
        (mul_nonneg (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)) |>.2
        (frobeniusNorm_mul_le W (Y - H))
    have hlam : lam * frobeniusNorm (Y - H) ^ 2 ≤ |lam| * frobeniusNorm (Y - H) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self lam) (sq_nonneg _)
    have hlamNeg : -lam * frobeniusNorm (Y - H) ^ 2 ≤ |lam| * frobeniusNorm (Y - H) ^ 2 :=
      mul_le_mul_of_nonneg_right (neg_le_abs lam) (sq_nonneg _)
    rw [abs_le]
    dsimp only [C]
    constructor <;> nlinarith [sq_nonneg (frobeniusNorm (W * (Y - H))),
      sq_nonneg (frobeniusNorm (Y - H)), sq_nonneg (frobeniusNorm W)]
  calc
    ‖snmpbbObj V W Y lam - snmpbbObj V W H lam -
        inner ℝ (snmpbbGradH V W H lam) (Y - H)‖
      ≤ C * ‖Y - H‖ ^ 2 := hbound
    _ = (C * ‖Y - H‖) * ‖Y - H‖ := by ring
    _ ≤ (C * (c / C)) * ‖Y - H‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYdist.le hC.le) (norm_nonneg _)
    _ = c * ‖Y - H‖ := by rw [mul_div_cancel₀ _ hC.ne']

end HasGrad

/-- Convexity of `W ↦ f(W, H; λ)` for fixed `H` and `λ ≥ 0`. -/
theorem convexOn_snmpbbObj_left (V : Matrix n n ℝ) (H : Matrix r n ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (fun W : Matrix n r ℝ ↦ snmpbbObj V W H lam) := by
  refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb hab ↦ ?_⟩
  set W := a • W₁ + b • W₂
  have hΔ₁ : W₁ = W + (W₁ - W) := (add_sub_cancel W W₁).symm
  have hΔ₂ : W₂ = W + (W₂ - W) := (add_sub_cancel W W₂).symm
  have hlin : a • (W₁ - W) + b • (W₂ - W) = 0 := by
    dsimp only [W]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    linear_combination -(a * W₁ i j + b * W₂ i j) * hab
  have hq₁ : snmpbbObj V W₁ H lam = snmpbbObj V W H lam +
      frobeniusInner (snmpbbGradW V W H lam) (W₁ - W) +
        (1 / 2) * frobeniusNorm ((W₁ - W) * H) ^ 2 + (lam / 2) * frobeniusNorm (W₁ - W) ^ 2 := by
    have := snmpbbObj_add_left_eq V W (W₁ - W) H lam
    rw [← hΔ₁] at this
    linarith
  have hq₂ : snmpbbObj V W₂ H lam = snmpbbObj V W H lam +
      frobeniusInner (snmpbbGradW V W H lam) (W₂ - W) +
        (1 / 2) * frobeniusNorm ((W₂ - W) * H) ^ 2 + (lam / 2) * frobeniusNorm (W₂ - W) ^ 2 := by
    have := snmpbbObj_add_left_eq V W (W₂ - W) H lam
    rw [← hΔ₂] at this
    linarith
  have hgrad0 : a * frobeniusInner (snmpbbGradW V W H lam) (W₁ - W) +
      b * frobeniusInner (snmpbbGradW V W H lam) (W₂ - W) = 0 := by
    rw [← frobeniusInner_smul_right, ← frobeniusInner_smul_right, ← frobeniusInner_add_right,
      hlin, frobeniusInner_zero_right]
  have habW : a * snmpbbObj V W H lam + b * snmpbbObj V W H lam = snmpbbObj V W H lam := by
    linear_combination snmpbbObj V W H lam * hab
  have hpos1 : 0 ≤ a * ((1 / 2) * frobeniusNorm ((W₁ - W) * H) ^ 2 +
      (lam / 2) * frobeniusNorm (W₁ - W) ^ 2) :=
    mul_nonneg ha (by positivity)
  have hpos2 : 0 ≤ b * ((1 / 2) * frobeniusNorm ((W₂ - W) * H) ^ 2 +
      (lam / 2) * frobeniusNorm (W₂ - W) ^ 2) :=
    mul_nonneg hb (by positivity)
  dsimp only
  rw [hq₁, hq₂, smul_eq_mul, smul_eq_mul]
  linarith

/-- Convexity of `H ↦ f(W, H; λ)` for fixed `W` and `λ ≥ 0`. -/
theorem convexOn_snmpbbObj_right (V : Matrix n n ℝ) (W : Matrix n r ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (fun H : Matrix r n ℝ ↦ snmpbbObj V W H lam) := by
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
  have hq₁ : snmpbbObj V W H₁ lam = snmpbbObj V W H lam +
      frobeniusInner (snmpbbGradH V W H lam) (H₁ - H) +
        (1 / 2) * frobeniusNorm (W * (H₁ - H)) ^ 2 + (lam / 2) * frobeniusNorm (H₁ - H) ^ 2 := by
    have := snmpbbObj_add_right_eq V W H (H₁ - H) lam
    rw [← hΔ₁] at this
    linarith
  have hq₂ : snmpbbObj V W H₂ lam = snmpbbObj V W H lam +
      frobeniusInner (snmpbbGradH V W H lam) (H₂ - H) +
        (1 / 2) * frobeniusNorm (W * (H₂ - H)) ^ 2 + (lam / 2) * frobeniusNorm (H₂ - H) ^ 2 := by
    have := snmpbbObj_add_right_eq V W H (H₂ - H) lam
    rw [← hΔ₂] at this
    linarith
  have hgrad0 : a * frobeniusInner (snmpbbGradH V W H lam) (H₁ - H) +
      b * frobeniusInner (snmpbbGradH V W H lam) (H₂ - H) = 0 := by
    rw [← frobeniusInner_smul_right, ← frobeniusInner_smul_right, ← frobeniusInner_add_right,
      hlin, frobeniusInner_zero_right]
  have habH : a * snmpbbObj V W H lam + b * snmpbbObj V W H lam = snmpbbObj V W H lam := by
    linear_combination snmpbbObj V W H lam * hab
  have hpos1 : 0 ≤ a * ((1 / 2) * frobeniusNorm (W * (H₁ - H)) ^ 2 +
      (lam / 2) * frobeniusNorm (H₁ - H) ^ 2) :=
    mul_nonneg ha (by positivity)
  have hpos2 : 0 ≤ b * ((1 / 2) * frobeniusNorm (W * (H₂ - H)) ^ 2 +
      (lam / 2) * frobeniusNorm (H₂ - H) ^ 2) :=
    mul_nonneg hb (by positivity)
  dsimp only
  rw [hq₁, hq₂, smul_eq_mul, smul_eq_mul]
  linarith

/-- Algebraic difference identity for `∇_W f(·, H; λ)`:
`∇_W f(W₁, H; λ) - ∇_W f(W₂, H; λ) = (W₁ - W₂)(H Hᵀ + λ I_r)`. -/
theorem snmpbbGradW_sub_eq [DecidableEq r] (V : Matrix n n ℝ) (W₁ W₂ : Matrix n r ℝ)
    (H : Matrix r n ℝ) (lam : ℝ) :
    snmpbbGradW V W₁ H lam - snmpbbGradW V W₂ H lam =
      (W₁ - W₂) * (H * Hᵀ + lam • 1) := by
  rw [snmpbbGradW_def, snmpbbGradW_def, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- Algebraic difference identity for `∇_H f(W, ·; λ)`:
`∇_H f(W, H₁; λ) - ∇_H f(W, H₂; λ) = (Wᵀ W + λ I_r)(H₁ - H₂)`. -/
theorem snmpbbGradH_sub_eq [DecidableEq r] (V : Matrix n n ℝ) (W : Matrix n r ℝ)
    (H₁ H₂ : Matrix r n ℝ) (lam : ℝ) :
    snmpbbGradH V W H₁ lam - snmpbbGradH V W H₂ lam =
      (Wᵀ * W + lam • 1) * (H₁ - H₂) := by
  rw [snmpbbGradH_def, snmpbbGradH_def, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
  abel

/-- Lipschitz continuity of `∇_W f(·, H; λ)` with constant `L_W = ‖H Hᵀ‖₂ + λ`. -/
theorem snmpbbGradW_lipschitz (V : Matrix n n ℝ) (W₁ W₂ : Matrix n r ℝ)
    (H : Matrix r n ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    frobeniusNorm (snmpbbGradW V W₁ H lam - snmpbbGradW V W₂ H lam) ≤
      (spectralNorm (H * Hᵀ) + lam) * frobeniusNorm (W₁ - W₂) := by
  classical
  rw [snmpbbGradW_sub_eq]
  calc
    frobeniusNorm ((W₁ - W₂) * (H * Hᵀ + lam • 1))
      ≤ frobeniusNorm (W₁ - W₂) * spectralNorm (H * Hᵀ + lam • 1) :=
        frobeniusNorm_mul_le_mul_spectralNorm _ _
    _ ≤ frobeniusNorm (W₁ - W₂) * (spectralNorm (H * Hᵀ) + lam) :=
        mul_le_mul_of_nonneg_left (spectralNorm_add_smul_one_le _ hlam) (frobeniusNorm_nonneg _)
    _ = (spectralNorm (H * Hᵀ) + lam) * frobeniusNorm (W₁ - W₂) := mul_comm _ _

/-- Lipschitz continuity of `∇_H f(W, ·; λ)` with constant `L_H = ‖Wᵀ W‖₂ + λ`. -/
theorem snmpbbGradH_lipschitz (V : Matrix n n ℝ) (W : Matrix n r ℝ)
    (H₁ H₂ : Matrix r n ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    frobeniusNorm (snmpbbGradH V W H₁ lam - snmpbbGradH V W H₂ lam) ≤
      (spectralNorm (Wᵀ * W) + lam) * frobeniusNorm (H₁ - H₂) := by
  classical
  rw [snmpbbGradH_sub_eq]
  calc
    frobeniusNorm ((Wᵀ * W + lam • 1) * (H₁ - H₂))
      ≤ spectralNorm (Wᵀ * W + lam • 1) * frobeniusNorm (H₁ - H₂) :=
        frobeniusNorm_mul_le_spectralNorm_mul _ _
    _ ≤ (spectralNorm (Wᵀ * W) + lam) * frobeniusNorm (H₁ - H₂) :=
        mul_le_mul_of_nonneg_right (spectralNorm_add_smul_one_le _ hlam) (frobeniusNorm_nonneg _)

/-- Upper-descent bound for `W ↦ f(W, H; λ)` with smoothness constant `L_W = ‖H Hᵀ‖₂ + λ`. -/
theorem isDescentUpperBound_snmpbbObj_left (V : Matrix n n ℝ) (H : Matrix r n ℝ) (lam : ℝ) :
    IsDescentUpperBound (fun W ↦ snmpbbObj V W H lam) (fun W ↦ snmpbbGradW V W H lam)
      (spectralNorm (H * Hᵀ) + lam) := by
  rw [isDescentUpperBound_iff]
  intro W₁ W₂
  have hW₂ : W₂ = W₁ + (W₂ - W₁) := (add_sub_cancel W₁ W₂).symm
  have hquad : snmpbbObj V W₂ H lam - snmpbbObj V W₁ H lam =
      frobeniusInner (snmpbbGradW V W₁ H lam) (W₂ - W₁) +
        (1 / 2) * frobeniusNorm ((W₂ - W₁) * H) ^ 2 + (lam / 2) * frobeniusNorm (W₂ - W₁) ^ 2 := by
    conv_lhs => rw [hW₂]
    exact snmpbbObj_add_left_eq V W₁ (W₂ - W₁) H lam
  have hmul : frobeniusNorm ((W₂ - W₁) * H) ^ 2 ≤
      spectralNorm (H * Hᵀ) * frobeniusNorm (W₂ - W₁) ^ 2 := by
    have hinner : frobeniusNorm ((W₂ - W₁) * H) ^ 2 =
        frobeniusInner (W₂ - W₁) ((W₂ - W₁) * (H * Hᵀ)) := by
      rw [frobeniusNorm_sq, frobeniusInner_mul_right, Matrix.mul_assoc]
    rw [hinner]
    calc
      frobeniusInner (W₂ - W₁) ((W₂ - W₁) * (H * Hᵀ))
        ≤ |frobeniusInner (W₂ - W₁) ((W₂ - W₁) * (H * Hᵀ))| := le_abs_self _
      _ ≤ frobeniusNorm (W₂ - W₁) * frobeniusNorm ((W₂ - W₁) * (H * Hᵀ)) :=
          abs_frobeniusInner_le _ _
      _ ≤ frobeniusNorm (W₂ - W₁) * (frobeniusNorm (W₂ - W₁) * spectralNorm (H * Hᵀ)) :=
          mul_le_mul_of_nonneg_left (frobeniusNorm_mul_le_mul_spectralNorm _ _)
            (frobeniusNorm_nonneg _)
      _ = spectralNorm (H * Hᵀ) * frobeniusNorm (W₂ - W₁) ^ 2 := by ring
  linarith

/-- Upper-descent bound for `H ↦ f(W, H; λ)` with smoothness constant `L_H = ‖Wᵀ W‖₂ + λ`. -/
theorem isDescentUpperBound_snmpbbObj_right (V : Matrix n n ℝ) (W : Matrix n r ℝ) (lam : ℝ) :
    IsDescentUpperBound (fun H ↦ snmpbbObj V W H lam) (fun H ↦ snmpbbGradH V W H lam)
      (spectralNorm (Wᵀ * W) + lam) := by
  rw [isDescentUpperBound_iff]
  intro H₁ H₂
  have hH₂ : H₂ = H₁ + (H₂ - H₁) := (add_sub_cancel H₁ H₂).symm
  have hquad : snmpbbObj V W H₂ lam - snmpbbObj V W H₁ lam =
      frobeniusInner (snmpbbGradH V W H₁ lam) (H₂ - H₁) +
        (1 / 2) * frobeniusNorm (W * (H₂ - H₁)) ^ 2 + (lam / 2) * frobeniusNorm (H₂ - H₁) ^ 2 := by
    conv_lhs => rw [hH₂]
    exact snmpbbObj_add_right_eq V W H₁ (H₂ - H₁) lam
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
  linarith

theorem continuous_snmpbbGradW (V : Matrix n n ℝ) (H : Matrix r n ℝ) (lam : ℝ) :
    let _ := Matrix.frobeniusSeminormedAddCommGroup (m := n) (n := r) (α := ℝ)
    Continuous (fun W : Matrix n r ℝ ↦ snmpbbGradW V W H lam) := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := n) (n := r) (α := ℝ)
  refine Metric.continuous_iff.mpr fun W ε hε ↦ ?_
  set L := spectralNorm (H * Hᵀ) + |lam|
  have hL : 0 < L + 1 := by
    dsimp only [L]
    exact add_pos_of_nonneg_of_pos (add_nonneg (spectralNorm_nonneg _) (abs_nonneg _)) zero_lt_one
  refine ⟨ε / (L + 1), div_pos hε hL, fun W' hW' ↦ ?_⟩
  rw [dist_eq_norm, ← frobeniusNorm_eq_norm] at hW' ⊢
  have hdiff : snmpbbGradW V W' H lam - snmpbbGradW V W H lam =
      (W' - W) * (H * Hᵀ) + lam • (W' - W) := by
    rw [snmpbbGradW_def, snmpbbGradW_def, Matrix.sub_mul, smul_sub, Matrix.mul_assoc,
      Matrix.mul_assoc]
    abel
  have hnorm : frobeniusNorm (snmpbbGradW V W' H lam - snmpbbGradW V W H lam) ≤
      L * frobeniusNorm (W' - W) := by
    rw [hdiff]
    calc
      frobeniusNorm ((W' - W) * (H * Hᵀ) + lam • (W' - W))
        ≤ frobeniusNorm ((W' - W) * (H * Hᵀ)) + frobeniusNorm (lam • (W' - W)) :=
          frobeniusNorm_add_le _ _
      _ ≤ frobeniusNorm (W' - W) * spectralNorm (H * Hᵀ) + |lam| * frobeniusNorm (W' - W) := by
          gcongr
          · exact frobeniusNorm_mul_le_mul_spectralNorm _ _
          · exact (frobeniusNorm_smul _ _).le
      _ = L * frobeniusNorm (W' - W) := by dsimp only [L]; ring
  calc
    frobeniusNorm (snmpbbGradW V W' H lam - snmpbbGradW V W H lam)
      ≤ L * frobeniusNorm (W' - W) := hnorm
    _ ≤ (L + 1) * frobeniusNorm (W' - W) :=
        mul_le_mul_of_nonneg_right (by linarith) (frobeniusNorm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hW' hL
    _ = ε := mul_div_cancel₀ _ hL.ne'

theorem continuous_snmpbbGradH (V : Matrix n n ℝ) (W : Matrix n r ℝ) (lam : ℝ) :
    let _ := Matrix.frobeniusSeminormedAddCommGroup (m := r) (n := n) (α := ℝ)
    Continuous (fun H : Matrix r n ℝ ↦ snmpbbGradH V W H lam) := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := r) (n := n) (α := ℝ)
  refine Metric.continuous_iff.mpr fun H ε hε ↦ ?_
  set L := spectralNorm (Wᵀ * W) + |lam|
  have hL : 0 < L + 1 := by
    dsimp only [L]
    exact add_pos_of_nonneg_of_pos (add_nonneg (spectralNorm_nonneg _) (abs_nonneg _)) zero_lt_one
  refine ⟨ε / (L + 1), div_pos hε hL, fun H' hH' ↦ ?_⟩
  rw [dist_eq_norm, ← frobeniusNorm_eq_norm] at hH' ⊢
  have hdiff : snmpbbGradH V W H' lam - snmpbbGradH V W H lam =
      (Wᵀ * W) * (H' - H) + lam • (H' - H) := by
    rw [snmpbbGradH_def, snmpbbGradH_def, Matrix.mul_sub, smul_sub, Matrix.mul_assoc,
      Matrix.mul_assoc]
    abel
  have hnorm : frobeniusNorm (snmpbbGradH V W H' lam - snmpbbGradH V W H lam) ≤
      L * frobeniusNorm (H' - H) := by
    rw [hdiff]
    calc
      frobeniusNorm ((Wᵀ * W) * (H' - H) + lam • (H' - H))
        ≤ frobeniusNorm ((Wᵀ * W) * (H' - H)) + frobeniusNorm (lam • (H' - H)) :=
          frobeniusNorm_add_le _ _
      _ ≤ spectralNorm (Wᵀ * W) * frobeniusNorm (H' - H) + |lam| * frobeniusNorm (H' - H) := by
          gcongr
          · exact frobeniusNorm_mul_le_spectralNorm_mul _ _
          · exact (frobeniusNorm_smul _ _).le
      _ = L * frobeniusNorm (H' - H) := by dsimp only [L]; ring
  calc
    frobeniusNorm (snmpbbGradH V W H' lam - snmpbbGradH V W H lam)
      ≤ L * frobeniusNorm (H' - H) := hnorm
    _ ≤ (L + 1) * frobeniusNorm (H' - H) :=
        mul_le_mul_of_nonneg_right (by linarith) (frobeniusNorm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hH' hL
    _ = ε := mul_div_cancel₀ _ hL.ne'

end CalculusConvexityAndLipschitz

section ConvergenceTheorem

/-- Every sequence of matrices bounded in Frobenius norm admits a subsequence converging in
Frobenius norm. -/
theorem exists_subseq_of_frobeniusNorm_le {m r : Type*} [Fintype m] [Fintype r]
    {X : ℕ → Matrix m r ℝ} {R : ℝ} (hX : ∀ k, frobeniusNorm (X k) ≤ R) :
    ∃ (ψ : ℕ → ℕ) (XStar : Matrix m r ℝ),
      StrictMono ψ ∧
      (let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := r) (α := ℝ)
       Tendsto (fun j ↦ X (ψ j)) atTop (𝓝 XStar)) := by
  have hEntry : ∀ k i j, X k i j ∈ Set.Icc (-R) R := by
    intro k i j
    have hij : |X k i j| ≤ R := by
      have hsq : (X k i j) ^ 2 ≤ frobeniusNorm (X k) ^ 2 := by
        rw [frobeniusNorm_sq, frobeniusInner_def]
        have hcol : (X k i j) ^ 2 ≤ ∑ b : r, X k i b * X k i b := by
          rw [sq]
          exact Finset.single_le_sum (fun b _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
        exact hcol.trans (Finset.single_le_sum
          (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _) (Finset.mem_univ i))
      have habs : |X k i j| ≤ frobeniusNorm (X k) := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (frobeniusNorm_nonneg _)]
        exact Real.sqrt_le_sqrt hsq
      exact habs.trans (hX k)
    exact abs_le.mp hij
  have hK : IsCompact (Set.pi Set.univ fun _ : m ↦ Set.pi Set.univ fun _ : r ↦ Set.Icc (-R) R) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem : ∀ k, (fun i j ↦ X k i j) ∈
      (Set.pi Set.univ fun _ : m ↦ Set.pi Set.univ fun _ : r ↦ Set.Icc (-R) R) :=
    fun k i _ j _ ↦ hEntry k i j
  obtain ⟨Y, _, ψ, hψ, hlim⟩ := hK.tendsto_subseq hmem
  refine ⟨ψ, Matrix.of Y, hψ, ?_⟩
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := r) (α := ℝ)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hentryLim : ∀ i j, Tendsto (fun t ↦ X (ψ t) i j) atTop (𝓝 (Y i j)) := by
    intro i j
    exact ((continuous_apply j).comp (continuous_apply i)).tendsto Y |>.comp hlim
  set N : ℝ := (Fintype.card m * Fintype.card r : ℕ) + 1
  have hNpos : 0 < N := by dsimp only [N]; positivity
  have hδ : 0 < ε / Real.sqrt N := div_pos hε (Real.sqrt_pos.mpr hNpos)
  have hall : ∀ᶠ t in atTop, ∀ i : m, ∀ j : r, |X (ψ t) i j - Y i j| < ε / Real.sqrt N := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (hentryLim i j) _ hδ
  filter_upwards [hall] with t ht
  rw [dist_eq_norm, ← frobeniusNorm_eq_norm]
  have hsum : frobeniusNorm (X (ψ t) - Matrix.of Y) ^ 2 < ε ^ 2 := by
    rw [frobeniusNorm_sq, frobeniusInner_def]
    have hle : ∑ i : m, ∑ j : r, (X (ψ t) - Matrix.of Y) i j * (X (ψ t) - Matrix.of Y) i j ≤
        (Fintype.card m * Fintype.card r : ℕ) * (ε / Real.sqrt N) ^ 2 := by
      calc
        ∑ i : m, ∑ j : r, (X (ψ t) - Matrix.of Y) i j * (X (ψ t) - Matrix.of Y) i j
          ≤ ∑ _i : m, ∑ _j : r, (ε / Real.sqrt N) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              simp only [Matrix.sub_apply, Matrix.of_apply]
              have h1 := (ht i j).le
              calc
                (X (ψ t) i j - Y i j) * (X (ψ t) i j - Y i j)
                  = |X (ψ t) i j - Y i j| ^ 2 := by rw [sq_abs, sq]
                _ ≤ (ε / Real.sqrt N) ^ 2 :=
                    sq_le_sq₀ (abs_nonneg _) hδ.le |>.2 h1
        _ = (Fintype.card m * Fintype.card r : ℕ) * (ε / Real.sqrt N) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hlt : (Fintype.card m * Fintype.card r : ℕ) * (ε / Real.sqrt N) ^ 2 <
        N * (ε / Real.sqrt N) ^ 2 := by
      have hcard : ((Fintype.card m * Fintype.card r : ℕ) : ℝ) < N := by
        dsimp only [N]; linarith
      exact mul_lt_mul_of_pos_right hcard (sq_pos_of_pos hδ)
    have heq : N * (ε / Real.sqrt N) ^ 2 = ε ^ 2 := by
      rw [div_pow, Real.sq_sqrt hNpos.le, mul_div_cancel₀ _ hNpos.ne']
    linarith
  have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsum
  rwa [Real.sqrt_sq (frobeniusNorm_nonneg _), Real.sqrt_sq hε.le] at hsqrt

variable {n r : Type*} [Fintype n] [Fintype r]

/-- **Global convergence of SNMPBB (`W`-subproblem)**:
for `f(W, H; λ) = (1/2) ‖V - WH‖_F² + (λ/2) ‖W - Hᵀ‖_F²` with `λ ≥ 0` and
`L_W = ‖H Hᵀ‖₂ + λ < 2 ρ₀`, the SNMPBB iterates `{W_k}_{k ≥ 0}` remain feasible (`W_k ≥ 0`),
satisfy `‖D_k‖_F → 0`, have converging objective values `f(W_k, H; λ) → F* ≥ 0`, and every
accumulation point `W*` of `{W_k}_{k ≥ 0}` is a first-order stationary point on the nonnegative
orthant. -/
theorem snmpbb_convergence_W (V : Matrix n n ℝ) (H : Matrix r n ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam)
    {W₀ : Matrix n r ℝ} (hW₀ : IsNonnegMatrix W₀)
    {α₀ αMin αMax ρ₀ φ τ : ℝ}
    (hαMin : 0 < αMin) (hα₀ : αMin ≤ α₀ ∧ α₀ ≤ αMax)
    (hρ₀ : 0 < ρ₀) (hLρStrict : spectralNorm (H * Hᵀ) + lam < 2 * ρ₀)
    {η θ : ℕ → ℝ} {ηMax : ℝ} (hη0 : ∀ k, 0 ≤ η k) (hηhi : ∀ k, η k ≤ ηMax) (hηMax : ηMax < 1)
    {θMin θMax : ℝ} (hθMin : 0 < θMin) (hθlo : ∀ k, θMin ≤ θ k) (hθhi : ∀ k, θ k ≤ θMax)
    (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hφθ : θMax < φ) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let f : Matrix n r ℝ → ℝ := fun W ↦ snmpbbObj V W H lam
    let g : Matrix n r ℝ → Matrix n r ℝ := fun W ↦ snmpbbGradW V W H lam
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
  have hdesc := isDescentUpperBound_snmpbbObj_left V H lam
  have hWfeas : ∀ k, IsNonnegMatrix (W k) :=
    isNonnegMatrix_nmpbbIterate hW₀ hφ0 hφ1 hτ0 hτ1.le η θ
  have hfNonneg : ∀ k, 0 ≤ f (W k) := fun k ↦ snmpbbObj_nonneg V (W k) H hlam
  obtain ⟨_, hDZero, hFex⟩ :=
    nmpbb_tendsto_dir_zero hdesc hαMin hα₀ hρ₀ hLρStrict.le
      hη0 hηhi hηMax hθMin hθlo hθhi hφ0 hφθ hτ0 hτ1 hWfeas hfNonneg
  refine ⟨hWfeas, hDZero, hFex, fun {ψ WStar} hψ hSubseq ↦ ?_⟩
  exact nmpbb_isFirstOrderStationary_of_subseq (continuous_snmpbbGradW V H lam)
    hdesc hαMin hα₀ hρ₀ hLρStrict
    hη0 hηhi hηMax hθMin hθlo hθhi hφ0 hφθ hτ0 hτ1 hWfeas hfNonneg hψ hSubseq

/-- Specialization of `snmpbb_convergence_W` to the unshifted scaling `ρ₀ = ‖H Hᵀ‖₂` when
`0 ≤ λ < ‖H Hᵀ‖₂` (which guarantees both `0 < ρ₀` and `‖H Hᵀ‖₂ + λ < 2 ρ₀`). -/
theorem snmpbb_convergence_W_algRho (V : Matrix n n ℝ) (H : Matrix r n ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (hlamLt : lam < spectralNorm (H * Hᵀ))
    {W₀ : Matrix n r ℝ} (hW₀ : IsNonnegMatrix W₀)
    {α₀ αMin αMax φ τ : ℝ}
    (hαMin : 0 < αMin) (hα₀ : αMin ≤ α₀ ∧ α₀ ≤ αMax)
    {η θ : ℕ → ℝ} {ηMax : ℝ} (hη0 : ∀ k, 0 ≤ η k) (hηhi : ∀ k, η k ≤ ηMax) (hηMax : ηMax < 1)
    {θMin θMax : ℝ} (hθMin : 0 < θMin) (hθlo : ∀ k, θMin ≤ θ k) (hθhi : ∀ k, θ k ≤ θMax)
    (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hφθ : θMax < φ) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let ρ₀ : ℝ := spectralNorm (H * Hᵀ)
    let f : Matrix n r ℝ → ℝ := fun W ↦ snmpbbObj V W H lam
    let g : Matrix n r ℝ → Matrix n r ℝ := fun W ↦ snmpbbGradW V W H lam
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
  have hρ₀ : 0 < spectralNorm (H * Hᵀ) := lt_of_le_of_lt hlam hlamLt
  have hLρStrict : spectralNorm (H * Hᵀ) + lam < 2 * spectralNorm (H * Hᵀ) := by linarith
  exact snmpbb_convergence_W V H hlam hW₀ hαMin hα₀ hρ₀ hLρStrict
    hη0 hηhi hηMax hθMin hθlo hθhi hφ0 hφ1 hφθ hτ0 hτ1

/-- **Global convergence of SNMPBB (`H`-subproblem)**:
symmetric counterpart of `snmpbb_convergence_W` when updating `H` with `W` held fixed. -/
theorem snmpbb_convergence_H (V : Matrix n n ℝ) (W : Matrix n r ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam)
    {H₀ : Matrix r n ℝ} (hH₀ : IsNonnegMatrix H₀)
    {α₀ αMin αMax ρ₀ φ τ : ℝ}
    (hαMin : 0 < αMin) (hα₀ : αMin ≤ α₀ ∧ α₀ ≤ αMax)
    (hρ₀ : 0 < ρ₀) (hLρStrict : spectralNorm (Wᵀ * W) + lam < 2 * ρ₀)
    {η θ : ℕ → ℝ} {ηMax : ℝ} (hη0 : ∀ k, 0 ≤ η k) (hηhi : ∀ k, η k ≤ ηMax) (hηMax : ηMax < 1)
    {θMin θMax : ℝ} (hθMin : 0 < θMin) (hθlo : ∀ k, θMin ≤ θ k) (hθhi : ∀ k, θ k ≤ θMax)
    (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hφθ : θMax < φ) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let f : Matrix r n ℝ → ℝ := fun H ↦ snmpbbObj V W H lam
    let g : Matrix r n ℝ → Matrix r n ℝ := fun H ↦ snmpbbGradH V W H lam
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
  have hdesc := isDescentUpperBound_snmpbbObj_right V W lam
  have hHfeas : ∀ k, IsNonnegMatrix (Hseq k) :=
    isNonnegMatrix_nmpbbIterate hH₀ hφ0 hφ1 hτ0 hτ1.le η θ
  have hfNonneg : ∀ k, 0 ≤ f (Hseq k) := fun k ↦ snmpbbObj_nonneg V W (Hseq k) hlam
  obtain ⟨_, hDZero, hFex⟩ :=
    nmpbb_tendsto_dir_zero hdesc hαMin hα₀ hρ₀ hLρStrict.le
      hη0 hηhi hηMax hθMin hθlo hθhi hφ0 hφθ hτ0 hτ1 hHfeas hfNonneg
  refine ⟨hHfeas, hDZero, hFex, fun {ψ HStar} hψ hSubseq ↦ ?_⟩
  exact nmpbb_isFirstOrderStationary_of_subseq (continuous_snmpbbGradH V W lam)
    hdesc hαMin hα₀ hρ₀ hLρStrict
    hη0 hηhi hηMax hθMin hθlo hθhi hφ0 hφθ hτ0 hτ1 hHfeas hfNonneg hψ hSubseq

/-- Genuine-carrier `2 × 2` counterexample showing that when `ρ₀ = ‖H Hᵀ‖₂` omits the penalty `λ`
and `λ ≥ 2 ‖H Hᵀ‖₂`, the first-stage trial point `Z₀ = W₀ + D_{1/ρ₀}(W₀)` can strictly increase
`f(Z₀) > f(W₀) = F₀` and cause the Armijo condition `ArmijoCond f g Z₀ D₀ (f W₀) θ φ (τ ^ n)` to
fail for every backtracking power `n : ℕ`. -/
theorem exists_unshifted_rho_fails_armijo :
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun _ ↦ 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun _ ↦ 1
    let W₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun _ ↦ (11 / 10 : ℝ)
    let lam : ℝ := 5
    let ρ₀ : ℝ := spectralNorm (H * Hᵀ)
    let f : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun W ↦ snmpbbObj V W H lam
    let g : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun W ↦ snmpbbGradW V W H lam
    let Z₀ : Matrix (Fin 2) (Fin 2) ℝ := W₀ + scaledProjGrad g (1 / ρ₀) W₀
    let D₀ : Matrix (Fin 2) (Fin 2) ℝ := scaledProjGrad g (1 / 10 : ℝ) Z₀
    IsNonnegMatrix V ∧ IsNonnegMatrix H ∧ IsNonnegMatrix W₀ ∧
    0 < ρ₀ ∧ 2 * ρ₀ ≤ lam ∧
    f W₀ < f Z₀ ∧
    ∀ n : ℕ, ¬ ArmijoCond f g Z₀ D₀ (f W₀) (1 / 10 : ℝ) (4 / 5 : ℝ) ((1 / 2 : ℝ) ^ n) := by
  intro V H W₀ lam ρ₀ f g Z₀ D₀
  have hHH : H * Hᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply, Fin.sum_univ_two]
  have hρ₀_eq : ρ₀ = 1 := by
    dsimp only [ρ₀]
    rw [hHH, spectralNorm_def]
    open scoped Matrix.Norms.L2Operator in
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by
      ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
    rw [h1, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · exact pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun _ ↦ by norm_num
    · simp
  have hZ₀ : Z₀ = Matrix.diagonal fun _ ↦ (1 / 2 : ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z₀, W₀, V, H, lam, g, hρ₀_eq, snmpbbGradW_def, scaledProjGrad_def,
        nonnegProj_apply] <;>
      norm_num
  have hD₀ : D₀ = Matrix.diagonal fun _ ↦ (3 / 10 : ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D₀, hZ₀, V, H, lam, g, snmpbbGradW_def, scaledProjGrad_def, nonnegProj_apply] <;>
      norm_num
  have hfW₀ : f W₀ = 3 / 50 := by
    dsimp only [f]
    rw [snmpbbObj_def]
    simp only [V, H, W₀, lam, frobeniusNorm_def, frobeniusInner_def, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hfZ₀ : f Z₀ = 3 / 2 := by
    dsimp only [f]
    rw [snmpbbObj_def, hZ₀]
    simp only [V, H, lam, frobeniusNorm_def, frobeniusInner_def, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, by linarith, by dsimp only [lam]; linarith, by linarith, ?_⟩
  · rw [isNonnegMatrix_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [V]
  · rw [isNonnegMatrix_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [H]
  · rw [isNonnegMatrix_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [W₀] <;> norm_num
  · intro n harm
    rw [armijoCond_iff, hfW₀] at harm
    set β : ℝ := (1 / 2 : ℝ) ^ n
    have hβ0 : 0 < β := pow_pos (by norm_num) n
    have hβ1 : β ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hgZ₀D₀ : frobeniusInner (g Z₀) D₀ = -9 / 5 := by
      rw [hZ₀, hD₀]
      simp only [g, V, H, lam, snmpbbGradW_def, frobeniusInner_def, Fin.sum_univ_two,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.diagonal_apply, smul_eq_mul,
        ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one]
      norm_num
    have hD₀H : D₀ * H = D₀ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D₀, H]
    have hD₀sq : frobeniusNorm D₀ ^ 2 = 9 / 50 := by
      rw [frobeniusNorm_sq, hD₀]
      simp only [frobeniusInner_def, Fin.sum_univ_two, Matrix.diagonal_apply,
        ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one]
      norm_num
    have hfStep : f (Z₀ + ((4 / 5 : ℝ) * β) • D₀) =
        3 / 2 - 36 / 25 * β + 864 / 2500 * β ^ 2 := by
      have hquad := snmpbbObj_add_left_eq V Z₀ (((4 / 5 : ℝ) * β) • D₀) H lam
      change f (Z₀ + ((4 / 5 : ℝ) * β) • D₀) - f Z₀ =
        frobeniusInner (g Z₀) (((4 / 5 : ℝ) * β) • D₀) +
          (1 / 2) * frobeniusNorm ((((4 / 5 : ℝ) * β) • D₀) * H) ^ 2 +
          (lam / 2) * frobeniusNorm (((4 / 5 : ℝ) * β) • D₀) ^ 2 at hquad
      rw [frobeniusInner_smul_right, Matrix.smul_mul, hD₀H, frobeniusNorm_smul,
        abs_of_pos (mul_pos (by norm_num) hβ0), mul_pow, hD₀sq, hgZ₀D₀, hfZ₀] at hquad
      dsimp only [lam] at hquad
      linarith
    rw [hgZ₀D₀, hfStep] at harm
    nlinarith [sq_nonneg β]

/-- Intended-domain joint non-vacuity witness for `snmpbb_convergence_W` on `3 × 2` factors
(`n = 3, r = 2`) with `φ = 4 / 5 < 1` and `λ = 1 / 2 > 0`, establishing non-stationary initial
iterate, `‖D_k‖_F → 0`, and existence of a convergent subsequence whose limit `WStar` is
first-order stationary. -/
theorem snmpbb_convergence_W_nonvacuous :
    let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let H : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun p j ↦ if p.val = j.val then 1 else 0
    let W₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let ρ₀ : ℝ := spectralNorm (H * Hᵀ) + 1
    let f : Matrix (Fin 3) (Fin 2) ℝ → ℝ := fun W ↦ snmpbbObj V W H (1 / 2)
    let g : Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 3) (Fin 2) ℝ :=
      fun W ↦ snmpbbGradW V W H (1 / 2)
    let W := nmpbbIterate f g W₀ (1 : ℝ) (1 / 10 : ℝ) (10 : ℝ) ρ₀ (4 / 5 : ℝ) (1 / 2 : ℝ)
      (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 1000 : ℝ))
    let D := nmpbbDir f g W₀ (1 : ℝ) (1 / 10 : ℝ) (10 : ℝ) ρ₀ (4 / 5 : ℝ) (1 / 2 : ℝ)
      (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 1000 : ℝ))
    ¬ IsFirstOrderStationary g W₀ ∧
    Tendsto (fun k ↦ frobeniusNorm (D k)) atTop (𝓝 0) ∧
    ∃ (ψ : ℕ → ℕ) (WStar : Matrix (Fin 3) (Fin 2) ℝ),
      StrictMono ψ ∧
      (let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin 3) (n := Fin 2) (α := ℝ)
       Tendsto (fun j ↦ W (ψ j)) atTop (𝓝 WStar)) ∧
      IsFirstOrderStationary g WStar := by
  intro V H W₀ ρ₀ f g W D
  have hlam : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hHspec : 0 ≤ spectralNorm (H * Hᵀ) := spectralNorm_nonneg _
  have hW₀ : IsNonnegMatrix W₀ := (isNonnegMatrix_iff _).mpr fun _ _ ↦ zero_le_one
  have hρ₀ : 0 < ρ₀ := by dsimp only [ρ₀]; linarith
  have hLρ : spectralNorm (H * Hᵀ) + 1 / 2 < 2 * ρ₀ := by dsimp only [ρ₀]; linarith
  have hconv := snmpbb_convergence_W V H hlam hW₀
    (α₀ := 1) (αMin := 1 / 10) (αMax := 10) (ρ₀ := ρ₀) (φ := 4 / 5) (τ := 1 / 2)
    (η := fun _ ↦ 1 / 2) (θ := fun _ ↦ 1 / 1000) (ηMax := 1 / 2)
    (θMin := 1 / 1000) (θMax := 1 / 1000)
    (by norm_num) ⟨by norm_num, by norm_num⟩ hρ₀ hLρ
    (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (by norm_num)
    (by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hNonStat : ¬ IsFirstOrderStationary g W₀ := by
    rw [isFirstOrderStationary_iff_kkt]
    rintro ⟨_, _, hcomp⟩
    have h00 := hcomp 0 0
    simp only [W₀, g, V, H, snmpbbGradW_def, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_three, Fin.sum_univ_two, smul_eq_mul, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, zero_ne_one, one_ne_zero] at h00
    norm_num at h00
  -- Coercivity bound `frobeniusNorm (W k) ≤ R` via `(1 / 4) ‖W k - Hᵀ‖_F² ≤ f (W k) ≤ f W₀`.
  have hdesc := (isDescentUpperBound_snmpbbObj_left V H (1 / 2)).mono
    (le_max_left (spectralNorm (H * Hᵀ) + 1 / 2) ρ₀)
  have hL' : 0 < max (spectralNorm (H * Hᵀ) + 1 / 2) ρ₀ :=
    lt_of_lt_of_le hρ₀ (le_max_right _ _)
  have hLρ' : max (spectralNorm (H * Hᵀ) + 1 / 2) ρ₀ ≤ 2 * ρ₀ :=
    max_le hLρ.le (by linarith)
  have href := nmpbb_ref_and_step_properties hdesc hL' (by norm_num) ⟨by norm_num, by norm_num⟩
    hρ₀ hLρ' (η := fun _ ↦ 1 / 2) (θ := fun _ ↦ 1 / 1000)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (θMin := 1 / 1000) (θMax := 1 / 1000) (by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hconv.1
  have hFmono : Antitone (nmpbbRef f g W₀ 1 (1 / 10) 10 ρ₀ (4 / 5) (1 / 2)
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 1000)) :=
    antitone_nat_of_succ_le fun k ↦ (href k).2.2.2
  set R : ℝ := Real.sqrt (4 * f W₀) + frobeniusNorm Hᵀ
  have hWbnd : ∀ k, frobeniusNorm (W k) ≤ R := by
    intro k
    have hfk : f (W k) ≤ f W₀ := by
      have h1 := (href k).1
      have h2 := hFmono (Nat.zero_le k)
      rw [nmpbbRef_zero] at h2
      exact h1.trans h2
    have hpen : (1 / 4 : ℝ) * frobeniusNorm (W k - Hᵀ) ^ 2 ≤ f (W k) := by
      dsimp only [f]
      rw [snmpbbObj_def]
      have hpos : 0 ≤ (1 / 2 : ℝ) * frobeniusNorm (V - W k * H) ^ 2 := by positivity
      linarith
    have hsq : frobeniusNorm (W k - Hᵀ) ^ 2 ≤ 4 * f W₀ := by linarith
    have hsub : frobeniusNorm (W k - Hᵀ) ≤ Real.sqrt (4 * f W₀) := by
      rw [← Real.sqrt_sq (frobeniusNorm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    have htri : frobeniusNorm (W k) ≤ frobeniusNorm (W k - Hᵀ) + frobeniusNorm Hᵀ := by
      have heq : W k = (W k - Hᵀ) + Hᵀ := (sub_add_cancel (W k) Hᵀ).symm
      conv_lhs => rw [heq]
      exact frobeniusNorm_add_le _ _
    dsimp only [R]
    linarith
  obtain ⟨ψ, WStar, hψ, hSubseq⟩ := exists_subseq_of_frobeniusNorm_le hWbnd
  exact ⟨hNonStat, hconv.2.1, ψ, WStar, hψ, hSubseq, hconv.2.2.2 hψ hSubseq⟩

end ConvergenceTheorem

end Papers.arxiv_2606_02887
