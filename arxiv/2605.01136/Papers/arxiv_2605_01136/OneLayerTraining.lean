module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjukta Krishnagopal, "Spectral Graph
   Sparsification Preserves Representation Geometry in Graph Neural Networks", arXiv:2605.01136
   (v2), https://arxiv.org/abs/2605.01136. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2605_01136.OperatorStability

/-!
# One-Layer GNN Training Dynamics and Gradient Stability

This module formalizes the one-layer polynomial-filter GNN training objective, its exact
Frobenius-inner-product gradient derivation using `deriv σ`, the weight- and operator-Lipschitz
gradient bounds (Lemmas 3–4), the linear-geometric recursion unrolling lemma, finite-time
gradient-descent trajectory stability under $\varepsilon$-spectral graph sparsification
(Theorem 4), and a non-degenerate nonlinear `Real.sin` witness from Sanjukta Krishnagopal,
*Spectral Graph Sparsification Preserves Representation Geometry in Graph Neural Networks*
(`arXiv:2605.01136v2`), under standard Lean axioms.

## Source correspondence

* Section 2.5, Assumptions (A6)–(A8) and Equations (10)–(11): `oneLayerForward`, `oneLayerLoss`,
  `oneLayerGrad`, `oneLayerGDIter`, `hasGradientAt_oneLayerLoss`, `gradient_oneLayerLoss`,
  `hasDerivAt_oneLayerLoss`.
* Appendix A.6, Lemma 3 (`\label{lem:grad_lipschitz_W}`): `oneLayerGradLipWConst`,
  `frobNorm_oneLayerGrad_sub_left_le`, `oneLayerGrad_lipschitz_weights`.
* Appendix A.6, Lemma 4 (`\label{lem:grad_lipschitz_S}`): `oneLayerGradLipSConst`,
  `frobNorm_oneLayerGrad_sub_right_le`, `oneLayerGrad_lipschitz_operator`.
* Section 2.5, Theorem 4 (`\label{thm:training_stability}`,
  `\label{eq:theorem_training_one_layer_main}`) and Appendix A.6
  (`\label{app:training_stability}`): `linear_recursion_unroll`,
  `frobNorm_oneLayerGDIter_succ_sub_le`, `frobNorm_oneLayerGDIter_sub_le`,
  `oneLayerTrainStabilityConst`, `frobNorm_oneLayerGDIter_sub_le_of_isSpectralSparsifier`,
  `one_layer_training_stability`, `witness_one_layer_training_stability`,
  `witness_one_layer_training_stability_traj`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_01136

open Matrix
open scoped BigOperators Matrix

/-! ### Reusable Matrix-Difference and Hadamard Residual Perturbation Helpers -/

section MatrixPerturbationHelpers

variable {k l m n : Type*} [Fintype k] [Fintype l] [Fintype m] [Fintype n]

private theorem opNorm_transpose_le [DecidableEq m] [DecidableEq n] {A : Matrix m n ℝ} {r : ℝ}
    (h : opNorm A ≤ r) : opNorm Aᵀ ≤ r := (opNorm_transpose A).symm ▸ h
private theorem frobNorm_transpose_le {A : Matrix m n ℝ} {r : ℝ} (h : frobNorm A ≤ r) :
    frobNorm Aᵀ ≤ r := (frobNorm_transpose A).symm ▸ h
/-- Perturbation bound on `A * (B₁ * C₁) - A * (B₂ * C₂)` with fixed left factor `A`. -/
theorem frobNorm_mul3_sub_assoc_right_le [DecidableEq l] [DecidableEq n] {A : Matrix k l ℝ}
    {B₁ B₂ : Matrix l m ℝ} {C₁ C₂ : Matrix m n ℝ} {a b db c dc : ℝ} (hA : opNorm A ≤ a)
    (hB : frobNorm B₂ ≤ b) (hdB : frobNorm (B₁ - B₂) ≤ db) (hC : opNorm C₁ ≤ c)
    (hdC : frobNorm (C₁ - C₂) ≤ dc) :
    frobNorm (A * (B₁ * C₁) - A * (B₂ * C₂)) ≤ a * db * c + a * b * dc := by
  rw [show A * (B₁ * C₁) - A * (B₂ * C₂) = A * (B₁ - B₂) * C₁ + A * B₂ * (C₁ - C₂) by
    simp only [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub]; abel]
  exact (frobNorm_add_le _ _).trans (add_le_add (frobNorm_mul3_op_frob_op hA hdB hC)
    (frobNorm_mul3_op_frob_frob hA hB hdC))
/-- Perturbation bound on `A₁ * (B₁ * C) - A₂ * (B₂ * C)` with fixed right factor `C`. -/
theorem frobNorm_mul3_sub_assoc_first_two_le [DecidableEq l] [DecidableEq n]
    {A₁ A₂ : Matrix k l ℝ} {B₁ B₂ : Matrix l m ℝ} {C : Matrix m n ℝ} {a da b db c : ℝ}
    (hA : opNorm A₂ ≤ a) (hdA : opNorm (A₁ - A₂) ≤ da) (hB : frobNorm B₁ ≤ b)
    (hdB : frobNorm (B₁ - B₂) ≤ db) (hC : opNorm C ≤ c) :
    frobNorm (A₁ * (B₁ * C) - A₂ * (B₂ * C)) ≤ da * b * c + a * db * c := by
  rw [show A₁ * (B₁ * C) - A₂ * (B₂ * C) = (A₁ - A₂) * B₁ * C + A₂ * (B₁ - B₂) * C by
    simp only [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub]; abel]
  exact (frobNorm_add_le _ _).trans (add_le_add (frobNorm_mul3_op_frob_op hdA hB hC)
    (frobNorm_mul3_op_frob_op hA hdB hC))
/-- Perturbation bound on `A₁ * B * C₁ - A₂ * B * C₂` with fixed middle factor `B`. -/
theorem frobNorm_mul3_sub_outer_le [DecidableEq m] {A₁ A₂ : Matrix k l ℝ} {B : Matrix l m ℝ}
    {C₁ C₂ : Matrix m n ℝ} {a da b c dc : ℝ} (hA : frobNorm A₁ ≤ a) (hdA : frobNorm (A₁ - A₂) ≤ da)
    (hB : opNorm B ≤ b) (hC : frobNorm C₂ ≤ c) (hdC : frobNorm (C₁ - C₂) ≤ dc) :
    frobNorm (A₁ * B * C₁ - A₂ * B * C₂) ≤ da * b * c + a * b * dc := by
  rw [show A₁ * B * C₁ - A₂ * B * C₂ = (A₁ - A₂) * B * C₂ + A₁ * B * (C₁ - C₂) by
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel]
  exact (frobNorm_add_le _ _).trans (add_le_add (frobNorm_mul3_frob_op_frob hdA hB hC)
    (frobNorm_mul3_frob_op_frob hA hB hdC))
/-- Perturbation bound on `A₁ * B₁ * C₁ - A₂ * B₂ * C₂` varying all three factors. -/
theorem frobNorm_mul3_sub_all_le [DecidableEq m] {A₁ A₂ : Matrix k l ℝ} {B₁ B₂ : Matrix l m ℝ}
    {C₁ C₂ : Matrix m n ℝ} {a da b₁ b₂ db c dc : ℝ} (hA : frobNorm A₂ ≤ a)
    (hdA : frobNorm (A₁ - A₂) ≤ da) (hB₁ : opNorm B₁ ≤ b₁) (hB₂ : opNorm B₂ ≤ b₂)
    (hdB : opNorm (B₁ - B₂) ≤ db) (hC : frobNorm C₁ ≤ c) (hdC : frobNorm (C₁ - C₂) ≤ dc) :
    frobNorm (A₁ * B₁ * C₁ - A₂ * B₂ * C₂) ≤ da * b₁ * c + a * db * c + a * b₂ * dc := by
  rw [show A₁ * B₁ * C₁ - A₂ * B₂ * C₂ = (A₁ - A₂) * B₁ * C₁ + A₂ * (B₁ - B₂) * C₁ +
    A₂ * B₂ * (C₁ - C₂) by simp only [Matrix.sub_mul, Matrix.mul_sub]; abel]
  exact (frobNorm_add_le _ _).trans (add_le_add ((frobNorm_add_le _ _).trans (add_le_add
    (frobNorm_mul3_frob_op_frob hdA hB₁ hC) (frobNorm_mul3_frob_op_frob hA hdB hC)))
    (frobNorm_mul3_frob_op_frob hA hB₂ hdC))
/-- Frobenius-norm bound on the Hadamard residual `(σ(U) - Y) ⊙ σ'(U)` when `|deriv σ| ≤ B_σ'`. -/
theorem frobNorm_hadamard_residual_le {σ : ℝ → ℝ} {B_σ' B_err : ℝ} (hB_σ' : 0 ≤ B_σ')
    (hσ'_bdd : ∀ u : ℝ, |deriv σ u| ≤ B_σ') {U Y : Matrix m n ℝ}
    (herr : frobNorm (U.map σ - Y) ≤ B_err) :
    frobNorm ((U.map σ - Y) ⊙ U.map (deriv σ)) ≤ B_σ' * B_err :=
  (frobNorm_hadamard_le_of_abs_le (U.map σ - Y) (U.map (deriv σ)) hB_σ'
    (fun i j ↦ hσ'_bdd (U i j))).trans (mul_le_mul_of_nonneg_left herr hB_σ')
/-- Lipschitz perturbation bound for the Hadamard residual `(σ(U) - Y) ⊙ σ'(U)` in `U` under
a `C¹` activation with bounded, Lipschitz derivative. -/
theorem frobNorm_hadamard_residual_sub_le {σ : ℝ → ℝ} {B_σ' L_σ' B_err : ℝ}
    (hσ_c1 : ContDiff ℝ 1 σ) (hB_σ' : 0 ≤ B_σ') (hσ'_bdd : ∀ u : ℝ, |deriv σ u| ≤ B_σ')
    (hL_σ' : 0 ≤ L_σ') (hσ'_lip : ∀ u v : ℝ, |deriv σ u - deriv σ v| ≤ L_σ' * |u - v|)
    {U₁ U₂ Y : Matrix m n ℝ} (herr : frobNorm (U₁.map σ - Y) ≤ B_err) :
    frobNorm (((U₁.map σ - Y) ⊙ U₁.map (deriv σ)) - ((U₂.map σ - Y) ⊙ U₂.map (deriv σ))) ≤
      (B_err * L_σ' + B_σ' ^ 2) * frobNorm (U₁ - U₂) := by
  have hσ_lip := abs_sub_le_of_contDiff_one_abs_deriv_le hσ_c1 hσ'_bdd
  rw [show (U₁.map σ - Y) ⊙ U₁.map (deriv σ) - (U₂.map σ - Y) ⊙ U₂.map (deriv σ) =
    (U₁.map σ - Y) ⊙ (U₁.map (deriv σ) - U₂.map (deriv σ)) +
      (U₁.map σ - U₂.map σ) ⊙ U₂.map (deriv σ) by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.hadamard_apply, Matrix.map_apply]
    ring]
  have h1 := (frobNorm_hadamard_le_mul (U₁.map σ - Y) (U₁.map (deriv σ) - U₂.map (deriv σ))).trans
    (mul_le_mul herr (frobNorm_map_sub_map_le hL_σ' hσ'_lip U₁ U₂) (frobNorm_nonneg _)
      ((frobNorm_nonneg _).trans herr))
  have h2 := (frobNorm_hadamard_le_of_abs_le (U₁.map σ - U₂.map σ) (U₂.map (deriv σ)) hB_σ'
    (fun i j ↦ hσ'_bdd (U₂ i j))).trans
    (mul_le_mul_of_nonneg_left (frobNorm_map_sub_map_le hB_σ' hσ_lip U₁ U₂) hB_σ')
  exact (frobNorm_add_le _ _).trans (by nlinarith)

end MatrixPerturbationHelpers

/-! ### One-Layer Model, Objective, Gradient, and Gradient-Descent Iterates -/

variable {V : Type*} [Fintype V] [DecidableEq V] {d₀ d₁ : ℕ}

/-- Forward prediction map `f(W; L) = σ(p(L) X W)` of a one-layer polynomial-filter GNN. -/
def oneLayerForward (p : Polynomial ℝ) (σ : ℝ → ℝ) (L : Matrix V V ℝ)
    (X : Matrix V (Fin d₀) ℝ) (W : Matrix (Fin d₀) (Fin d₁) ℝ) : Matrix V (Fin d₁) ℝ :=
  (polyFilter p L * X * W).map σ
/-- Definitional unfolding of `oneLayerForward`. -/
theorem oneLayerForward_def (p : Polynomial ℝ) (σ : ℝ → ℝ) (L : Matrix V V ℝ)
    (X : Matrix V (Fin d₀) ℝ) (W : Matrix (Fin d₀) (Fin d₁) ℝ) :
    oneLayerForward p σ L X W = (polyFilter p L * X * W).map σ := by rfl

/-- Squared Frobenius training objective `J(W; L) = (1/2) ‖f(W; L) - Y‖_F^2`. -/
def oneLayerLoss (p : Polynomial ℝ) (σ : ℝ → ℝ) (L : Matrix V V ℝ) (X : Matrix V (Fin d₀) ℝ)
    (Y : Matrix V (Fin d₁) ℝ) (W : Matrix (Fin d₀) (Fin d₁) ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobNorm (oneLayerForward p σ L X W - Y) ^ 2
/-- Definitional unfolding of `oneLayerLoss`. -/
theorem oneLayerLoss_def (p : Polynomial ℝ) (σ : ℝ → ℝ) (L : Matrix V V ℝ)
    (X : Matrix V (Fin d₀) ℝ) (Y : Matrix V (Fin d₁) ℝ) (W : Matrix (Fin d₀) (Fin d₁) ℝ) :
    oneLayerLoss p σ L X Y W = (1 / 2 : ℝ) * frobNorm (oneLayerForward p σ L X W - Y) ^ 2 := by rfl
/-- The one-layer squared Frobenius loss is always nonnegative. -/
theorem oneLayerLoss_nonneg (p : Polynomial ℝ) (σ : ℝ → ℝ) (L : Matrix V V ℝ)
    (X : Matrix V (Fin d₀) ℝ) (Y : Matrix V (Fin d₁) ℝ) (W : Matrix (Fin d₀) (Fin d₁) ℝ) :
    0 ≤ oneLayerLoss p σ L X Y W := by
  rw [oneLayerLoss_def]; exact mul_nonneg (by norm_num) (sq_nonneg _)

/-- Exact weight gradient `∇_W J(W; L) = Xᵀ p(L)ᵀ ((σ(p(L) X W) - Y) ⊙ σ'(p(L) X W))`
expressed directly with `deriv σ`. -/
def oneLayerGrad (p : Polynomial ℝ) (σ : ℝ → ℝ) (L : Matrix V V ℝ) (X : Matrix V (Fin d₀) ℝ)
    (Y : Matrix V (Fin d₁) ℝ) (W : Matrix (Fin d₀) (Fin d₁) ℝ) : Matrix (Fin d₀) (Fin d₁) ℝ :=
  let S := polyFilter p L; let U := S * X * W
  Xᵀ * Sᵀ * ((U.map σ - Y) ⊙ U.map (deriv σ))
/-- Definitional unfolding of `oneLayerGrad`. -/
theorem oneLayerGrad_def (p : Polynomial ℝ) (σ : ℝ → ℝ) (L : Matrix V V ℝ)
    (X : Matrix V (Fin d₀) ℝ) (Y : Matrix V (Fin d₁) ℝ) (W : Matrix (Fin d₀) (Fin d₁) ℝ) :
    oneLayerGrad p σ L X Y W = Xᵀ * (polyFilter p L)ᵀ *
      (((polyFilter p L * X * W).map σ - Y) ⊙ (polyFilter p L * X * W).map (deriv σ)) := by rfl
/-- For a symmetric (Hermitian) graph operator `L`, `(p(L))ᵀ = p(L)` in `oneLayerGrad`. -/
theorem oneLayerGrad_of_isHermitian (p : Polynomial ℝ) (σ : ℝ → ℝ) {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (X : Matrix V (Fin d₀) ℝ) (Y : Matrix V (Fin d₁) ℝ)
    (W : Matrix (Fin d₀) (Fin d₁) ℝ) :
    oneLayerGrad p σ L X Y W = Xᵀ * polyFilter p L *
      (((polyFilter p L * X * W).map σ - Y) ⊙ (polyFilter p L * X * W).map (deriv σ)) := by
  simp only [oneLayerGrad_def, polyFilter_transpose_of_isHermitian p hL]

/-- Gradient-descent trajectory `W_{t+1} = W_t - η ∇_W J(W_t; L)` for the one-layer GNN. -/
def oneLayerGDIter (p : Polynomial ℝ) (σ : ℝ → ℝ) (L : Matrix V V ℝ) (X : Matrix V (Fin d₀) ℝ)
    (Y : Matrix V (Fin d₁) ℝ) (η : ℝ) (W₀ : Matrix (Fin d₀) (Fin d₁) ℝ) :
    ℕ → Matrix (Fin d₀) (Fin d₁) ℝ
  | 0 => W₀
  | t + 1 => let W_t := oneLayerGDIter p σ L X Y η W₀ t; W_t - η • oneLayerGrad p σ L X Y W_t
/-- At step `0`, the one-layer gradient-descent iterate equals the initialization `W₀`. -/
@[simp, grind =]
theorem oneLayerGDIter_zero (p : Polynomial ℝ) (σ : ℝ → ℝ) (L : Matrix V V ℝ)
    (X : Matrix V (Fin d₀) ℝ) (Y : Matrix V (Fin d₁) ℝ) (η : ℝ) (W₀ : Matrix (Fin d₀) (Fin d₁) ℝ) :
    oneLayerGDIter p σ L X Y η W₀ 0 = W₀ := by rfl
/-- At step `t + 1`, the one-layer gradient-descent iterate performs a gradient step from `t`. -/
@[simp, grind =]
theorem oneLayerGDIter_succ (p : Polynomial ℝ) (σ : ℝ → ℝ) (L : Matrix V V ℝ)
    (X : Matrix V (Fin d₀) ℝ) (Y : Matrix V (Fin d₁) ℝ) (η : ℝ) (W₀ : Matrix (Fin d₀) (Fin d₁) ℝ)
    (t : ℕ) : oneLayerGDIter p σ L X Y η W₀ (t + 1) = oneLayerGDIter p σ L X Y η W₀ t -
      η • oneLayerGrad p σ L X Y (oneLayerGDIter p σ L X Y η W₀ t) := by rfl

/-! ### Exact Calculus Gradient Derivation for the One-Layer Loss -/

private theorem frobInner_oneLayerGrad_eq_sum (p : Polynomial ℝ) (σ : ℝ → ℝ) (L : Matrix V V ℝ)
    (X : Matrix V (Fin d₀) ℝ) (Y : Matrix V (Fin d₁) ℝ) (W H : Matrix (Fin d₀) (Fin d₁) ℝ) :
    frobInner (oneLayerGrad p σ L X Y W) H =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : Fin d₁, (polyFilter p L * X * H) i j *
        (2 * (σ ((polyFilter p L * X * W) i j) - Y i j) *
          deriv σ ((polyFilter p L * X * W) i j)) := by
  let A : Matrix V (Fin d₀) ℝ := polyFilter p L * X
  rw [frobInner_eq_sum, Finset.mul_sum]
  have hlhs : ∑ a : Fin d₀, ∑ j : Fin d₁, oneLayerGrad p σ L X Y W a j * H a j =
      ∑ a : Fin d₀, ∑ j : Fin d₁, ∑ i : V,
        (σ ((A * W) i j) - Y i j) * deriv σ ((A * W) i j) * A i a * H a j := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [oneLayerGrad_def, ← Matrix.transpose_mul, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Matrix.transpose_apply, Matrix.hadamard_apply, Matrix.sub_apply, Matrix.map_apply]
      ring
  have hrhs : ∑ i : V, (1 / 2 : ℝ) * ∑ j : Fin d₁,
        (A * H) i j * (2 * (σ ((A * W) i j) - Y i j) * deriv σ ((A * W) i j)) =
      ∑ i : V, ∑ j : Fin d₁, ∑ a : Fin d₀,
        (σ ((A * W) i j) - Y i j) * deriv σ ((A * W) i j) * A i a * H a j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hlhs, hrhs, Finset.sum_comm (s := (Finset.univ : Finset (Fin d₀)))
    (t := (Finset.univ : Finset (Fin d₁))),
    Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin d₁)))]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

private theorem isLittleO_finset_sum {α ι E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {l : Filter α} {s : Finset ι} {f : ι → α → E} {g : α → F}
    (h : ∀ i ∈ s, f i =o[l] g) : (fun x ↦ ∑ i ∈ s, f i x) =o[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius-inner-product gradient of `oneLayerLoss p σ L X Y` at `W` is
`oneLayerGrad p σ L X Y W` whenever `σ` is differentiable. -/
theorem hasGradientAt_oneLayerLoss (p : Polynomial ℝ) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (L : Matrix V V ℝ) (X : Matrix V (Fin d₀) ℝ) (Y : Matrix V (Fin d₁) ℝ)
    (W : Matrix (Fin d₀) (Fin d₁) ℝ) :
    HasGradientAt (oneLayerLoss p σ L X Y) (oneLayerGrad p σ L X Y W) W := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  let A : Matrix V (Fin d₀) ℝ := polyFilter p L * X
  have hmain : ∀ {l : Filter (Matrix (Fin d₀) (Fin d₁) ℝ)},
      Filter.Tendsto (fun H : Matrix (Fin d₀) (Fin d₁) ℝ ↦ ‖H‖) l (nhds 0) →
      (fun H : Matrix (Fin d₀) (Fin d₁) ℝ ↦ oneLayerLoss p σ L X Y (W + H) -
        oneLayerLoss p σ L X Y W - inner ℝ (oneLayerGrad p σ L X Y W) H) =o[l] fun H ↦ H := by
    intro l hnorm0
    have hentry : ∀ (i : V) (j : Fin d₁),
        (fun H : Matrix (Fin d₀) (Fin d₁) ℝ ↦ (σ ((A * (W + H)) i j) - Y i j) ^ 2 -
          (σ ((A * W) i j) - Y i j) ^ 2 -
          (A * H) i j * (2 * (σ ((A * W) i j) - Y i j) * deriv σ ((A * W) i j))) =o[l]
          fun H ↦ H := by
      intro i j
      have hg : HasDerivAt (fun t : ℝ ↦ (σ t - Y i j) ^ 2)
          (2 * (σ ((A * W) i j) - Y i j) * deriv σ ((A * W) i j)) ((A * W) i j) := by
        convert ((hσ ((A * W) i j)).hasDerivAt.sub_const (Y i j)).pow 2 using 1; ring
      have hbound : ∀ H : Matrix (Fin d₀) (Fin d₁) ℝ, ‖(A * H) i j‖ ≤ frobNorm A * ‖H‖ := fun H ↦ by
        rw [Real.norm_eq_abs, ← frobNorm_def]
        exact (abs_apply_le_frobNorm (A * H) i j).trans (frobNorm_mul_le A H)
      have hbig : (fun H : Matrix (Fin d₀) (Fin d₁) ℝ ↦ (A * H) i j) =O[l] fun H ↦ H :=
        Asymptotics.IsBigO.of_bound (frobNorm A) (Filter.Eventually.of_forall hbound)
      have htend : Filter.Tendsto (fun H : Matrix (Fin d₀) (Fin d₁) ℝ ↦ (A * H) i j) l (nhds 0) :=
        squeeze_zero_norm hbound (by simpa only [mul_zero] using hnorm0.const_mul (frobNorm A))
      refine (((hasDerivAt_iff_isLittleO_nhds_zero.mp hg).comp_tendsto htend).trans_isBigO
        hbig).congr' (Filter.Eventually.of_forall fun H ↦ ?_) Filter.EventuallyEq.rfl
      simp only [Function.comp_def, smul_eq_mul, Matrix.mul_add, Matrix.add_apply]
    refine ((isLittleO_finset_sum (s := (Finset.univ : Finset V)) fun i _ ↦
      isLittleO_finset_sum (s := (Finset.univ : Finset (Fin d₁))) fun j _ ↦
        hentry i j).const_mul_left (1 / 2 : ℝ)).congr'
      (Filter.Eventually.of_forall fun H ↦ ?_) Filter.EventuallyEq.rfl
    dsimp only
    rw [oneLayerLoss_def, oneLayerLoss_def, frobNorm_sq_eq_sum, frobNorm_sq_eq_sum,
      oneLayerForward_def, oneLayerForward_def, ← frobInner_def, frobInner_oneLayerGrad_eq_sum]
    simp only [Matrix.sub_apply, Matrix.map_apply, Finset.sum_sub_distrib, A]; ring
  exact hmain tendsto_norm_zero

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius gradient `gradient (oneLayerLoss p σ L X Y) W` equals
`oneLayerGrad p σ L X Y W` whenever `σ` is differentiable. -/
theorem gradient_oneLayerLoss (p : Polynomial ℝ) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (L : Matrix V V ℝ) (X : Matrix V (Fin d₀) ℝ) (Y : Matrix V (Fin d₁) ℝ)
    (W : Matrix (Fin d₀) (Fin d₁) ℝ) :
    gradient (oneLayerLoss p σ L X Y) W = oneLayerGrad p σ L X Y W :=
  (hasGradientAt_oneLayerLoss p hσ L X Y W).gradient

/-- Directional derivative of `oneLayerLoss p σ L X Y` at `W` along any direction `H` equals
the Frobenius inner product `frobInner (oneLayerGrad p σ L X Y W) H`. -/
theorem hasDerivAt_oneLayerLoss (p : Polynomial ℝ) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (L : Matrix V V ℝ) (X : Matrix V (Fin d₀) ℝ) (Y : Matrix V (Fin d₁) ℝ)
    (W H : Matrix (Fin d₀) (Fin d₁) ℝ) :
    HasDerivAt (fun t : ℝ ↦ oneLayerLoss p σ L X Y (W + t • H))
      (frobInner (oneLayerGrad p σ L X Y W) H) 0 := by
  let A : Matrix V (Fin d₀) ℝ := polyFilter p L * X
  have hfun : (fun t : ℝ ↦ oneLayerLoss p σ L X Y (W + t • H)) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * ∑ i : V, ∑ j : Fin d₁,
        (σ ((A * W) i j + t * (A * H) i j) - Y i j) ^ 2 := by
    funext t; rw [oneLayerLoss_def, frobNorm_sq_eq_sum, oneLayerForward_def]
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.mul_add, Matrix.mul_smul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, A]
  have hentry : ∀ (i : V) (j : Fin d₁),
      HasDerivAt (fun t : ℝ ↦ (σ ((A * W) i j + t * (A * H) i j) - Y i j) ^ 2)
        ((A * H) i j * (2 * (σ ((A * W) i j) - Y i j) * deriv σ ((A * W) i j))) 0 := fun i j ↦ by
    have haff : HasDerivAt (fun t : ℝ ↦ (A * W) i j + t * (A * H) i j) ((A * H) i j) 0 := by
      simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const ((A * H) i j)).const_add _
    have hσ_at : HasDerivAt σ (deriv σ ((A * W) i j)) ((A * W) i j + 0 * (A * H) i j) := by
      simpa only [zero_mul, add_zero] using (hσ ((A * W) i j)).hasDerivAt
    have hpow := ((hσ_at.comp 0 haff).sub_const (Y i j)).fun_pow 2
    have hderiv : ((2 : ℕ) : ℝ) * ((σ ∘ fun t ↦ (A * W) i j + t * (A * H) i j) 0 - Y i j) ^
          (2 - 1) * (deriv σ ((A * W) i j) * (A * H) i j) =
        (A * H) i j * (2 * (σ ((A * W) i j) - Y i j) * deriv σ ((A * W) i j)) := by
      simp only [Function.comp_apply, zero_mul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
    rw [hderiv] at hpow; exact hpow
  rw [hfun, frobInner_oneLayerGrad_eq_sum]
  exact (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hentry i j).const_mul (1 / 2)

/-! ### One-Layer Gradient Lipschitz Bounds -/

/-- Upper bound on the one-layer residual Frobenius norm `‖σ(p(L) X W) - Y‖_F`. -/
def oneLayerResidualBound (n d₁ : ℕ) (p : Polynomial ℝ) (σ : ℝ → ℝ)
    (B_σ' B_X B_Y B_L R : ℝ) : ℝ :=
  B_σ' * (polyNormBound p B_L * B_X * R) + |σ 0| * Real.sqrt ((n : ℝ) * (d₁ : ℝ)) + B_Y
/-- Definitional unfolding of `oneLayerResidualBound`. -/
theorem oneLayerResidualBound_def (n d₁ : ℕ) (p : Polynomial ℝ) (σ : ℝ → ℝ)
    (B_σ' B_X B_Y B_L R : ℝ) :
    oneLayerResidualBound n d₁ p σ B_σ' B_X B_Y B_L R = B_σ' * (polyNormBound p B_L * B_X * R) +
      |σ 0| * Real.sqrt ((n : ℝ) * (d₁ : ℝ)) + B_Y := by rfl
/-- The one-layer residual bound is nonnegative under nonnegative parameter bounds. -/
theorem oneLayerResidualBound_nonneg (n d₁ : ℕ) (p : Polynomial ℝ) (σ : ℝ → ℝ)
    {B_σ' B_X B_Y B_L R : ℝ} (hB_σ' : 0 ≤ B_σ') (hB_X : 0 ≤ B_X) (hB_Y : 0 ≤ B_Y)
    (hB_L : 0 ≤ B_L) (hR : 0 ≤ R) : 0 ≤ oneLayerResidualBound n d₁ p σ B_σ' B_X B_Y B_L R := by
  rw [oneLayerResidualBound_def]; have hMp := polyNormBound_nonneg p hB_L; positivity

/-- The one-layer prediction residual `(p(L) X W).map σ - Y` is bounded in Frobenius norm by
`oneLayerResidualBound`. -/
theorem frobNorm_oneLayerResidual_le (p : Polynomial ℝ) {σ : ℝ → ℝ} {B_σ' B_X B_Y B_L R : ℝ}
    (hσ_c1 : ContDiff ℝ 1 σ) (hB_σ' : 0 ≤ B_σ') (hσ'_bdd : ∀ u : ℝ, |deriv σ u| ≤ B_σ')
    {L : Matrix V V ℝ} (hL : opNorm L ≤ B_L) {X : Matrix V (Fin d₀) ℝ} (hX : frobNorm X ≤ B_X)
    {Y : Matrix V (Fin d₁) ℝ} (hY : frobNorm Y ≤ B_Y) {W : Matrix (Fin d₀) (Fin d₁) ℝ}
    (hW : opNorm W ≤ R) :
    frobNorm ((polyFilter p L * X * W).map σ - Y) ≤
      oneLayerResidualBound (Fintype.card V) d₁ p σ B_σ' B_X B_Y B_L R := by
  have hU := frobNorm_mul3_op_frob_op (opNorm_polyFilter_le p hL) hX hW
  have hmap : frobNorm ((polyFilter p L * X * W).map σ) ≤ B_σ' * frobNorm (polyFilter p L * X * W) +
      |σ 0| * Real.sqrt ((Fintype.card V : ℝ) * (d₁ : ℝ)) := by
    simpa only [Fintype.card_fin] using frobNorm_map_le hB_σ'
      (abs_sub_le_of_contDiff_one_abs_deriv_le hσ_c1 hσ'_bdd) (polyFilter p L * X * W)
  have hsub := frobNorm_sub_le ((polyFilter p L * X * W).map σ) Y
  rw [oneLayerResidualBound_def]; nlinarith

/-- Explicit Lipschitz constant `L_W > 0` for the one-layer weight gradient in `W`. -/
def oneLayerGradLipWConst (n d₁ : ℕ) (p : Polynomial ℝ) (σ : ℝ → ℝ)
    (B_σ' L_σ' B_X B_Y B_L R : ℝ) : ℝ :=
  B_X ^ 2 * polyNormBound p B_L ^ 2 *
    (oneLayerResidualBound n d₁ p σ B_σ' B_X B_Y B_L R * L_σ' + B_σ' ^ 2) + 1
/-- Definitional unfolding of `oneLayerGradLipWConst`. -/
theorem oneLayerGradLipWConst_def (n d₁ : ℕ) (p : Polynomial ℝ) (σ : ℝ → ℝ)
    (B_σ' L_σ' B_X B_Y B_L R : ℝ) :
    oneLayerGradLipWConst n d₁ p σ B_σ' L_σ' B_X B_Y B_L R = B_X ^ 2 * polyNormBound p B_L ^ 2 *
      (oneLayerResidualBound n d₁ p σ B_σ' B_X B_Y B_L R * L_σ' + B_σ' ^ 2) + 1 := by rfl
/-- The one-layer weight-gradient Lipschitz constant `oneLayerGradLipWConst` is positive. -/
theorem oneLayerGradLipWConst_pos (n d₁ : ℕ) (p : Polynomial ℝ) (σ : ℝ → ℝ)
    {B_σ' L_σ' B_X B_Y B_L R : ℝ} (hB_σ' : 0 ≤ B_σ') (hL_σ' : 0 ≤ L_σ')
    (hB_X : 0 ≤ B_X) (hB_Y : 0 ≤ B_Y) (hB_L : 0 ≤ B_L) (hR : 0 ≤ R) :
    0 < oneLayerGradLipWConst n d₁ p σ B_σ' L_σ' B_X B_Y B_L R := by
  rw [oneLayerGradLipWConst_def]
  have hBerr := oneLayerResidualBound_nonneg n d₁ p σ hB_σ' hB_X hB_Y hB_L hR; positivity

/-- Explicit weight-Lipschitz bound for the one-layer GNN gradient:
`‖∇_W J(W; L) - ∇_W J(W'; L)‖_F ≤ L_W ‖W - W'‖_F`. -/
theorem frobNorm_oneLayerGrad_sub_left_le (p : Polynomial ℝ) {σ : ℝ → ℝ}
    {B_σ' L_σ' B_X B_Y B_L R : ℝ} (hσ_c1 : ContDiff ℝ 1 σ) (hB_σ' : 0 ≤ B_σ')
    (hσ'_bdd : ∀ u : ℝ, |deriv σ u| ≤ B_σ') (hL_σ' : 0 ≤ L_σ')
    (hσ'_lip : ∀ u v : ℝ, |deriv σ u - deriv σ v| ≤ L_σ' * |u - v|) {L : Matrix V V ℝ}
    (hL : opNorm L ≤ B_L) {X : Matrix V (Fin d₀) ℝ} (hX : frobNorm X ≤ B_X)
    {Y : Matrix V (Fin d₁) ℝ} (hY : frobNorm Y ≤ B_Y) {W : Matrix (Fin d₀) (Fin d₁) ℝ}
    (hW : opNorm W ≤ R) (W' : Matrix (Fin d₀) (Fin d₁) ℝ) :
    frobNorm (oneLayerGrad p σ L X Y W - oneLayerGrad p σ L X Y W') ≤
      oneLayerGradLipWConst (Fintype.card V) d₁ p σ B_σ' L_σ' B_X B_Y B_L R *
        frobNorm (W - W') := by
  have hBerr := oneLayerResidualBound_nonneg (Fintype.card V) d₁ p σ hB_σ'
    ((frobNorm_nonneg X).trans hX) ((frobNorm_nonneg Y).trans hY)
    ((opNorm_nonneg L).trans hL) ((opNorm_nonneg W).trans hW)
  have hS := opNorm_polyFilter_le p hL
  have hUU' : frobNorm (polyFilter p L * X * W - polyFilter p L * X * W') ≤
      polyNormBound p B_L * B_X * frobNorm (W - W') := by
    rw [← Matrix.mul_sub]; exact frobNorm_mul3_op_frob_frob hS hX le_rfl
  have hres := (frobNorm_hadamard_residual_sub_le hσ_c1 hB_σ' hσ'_bdd hL_σ' hσ'_lip
    (frobNorm_oneLayerResidual_le p hσ_c1 hB_σ' hσ'_bdd hL hX hY hW)).trans
    (mul_le_mul_of_nonneg_left hUU' (by positivity))
  rw [show oneLayerGrad p σ L X Y W - oneLayerGrad p σ L X Y W' = Xᵀ * (polyFilter p L)ᵀ *
    ((((polyFilter p L * X * W).map σ - Y) ⊙ (polyFilter p L * X * W).map (deriv σ)) -
      (((polyFilter p L * X * W').map σ - Y) ⊙ (polyFilter p L * X * W').map (deriv σ))) by
    simp only [oneLayerGrad_def, ← Matrix.mul_sub]]
  have hmain := frobNorm_mul3_frob_op_frob (frobNorm_transpose_le hX) (opNorm_transpose_le hS) hres
  have hW_nonneg : 0 ≤ frobNorm (W - W') := frobNorm_nonneg _
  rw [oneLayerGradLipWConst_def]; linarith

/-- Existential weight-Lipschitz bound for the one-layer GNN gradient on `{‖W‖₂ ≤ R}`. -/
theorem oneLayerGrad_lipschitz_weights (p : Polynomial ℝ) {σ : ℝ → ℝ}
    {B_σ' L_σ' B_X B_Y B_L R : ℝ} (hσ_c1 : ContDiff ℝ 1 σ) (hB_σ' : 0 ≤ B_σ')
    (hσ'_bdd : ∀ u : ℝ, |deriv σ u| ≤ B_σ') (hL_σ' : 0 ≤ L_σ')
    (hσ'_lip : ∀ u v : ℝ, |deriv σ u - deriv σ v| ≤ L_σ' * |u - v|) (hR : 0 ≤ R)
    {L : Matrix V V ℝ} (hL : opNorm L ≤ B_L) {X : Matrix V (Fin d₀) ℝ} (hX : frobNorm X ≤ B_X)
    {Y : Matrix V (Fin d₁) ℝ} (hY : frobNorm Y ≤ B_Y) :
    ∃ L_W > 0, ∀ {W W' : Matrix (Fin d₀) (Fin d₁) ℝ}, opNorm W ≤ R → opNorm W' ≤ R →
      frobNorm (oneLayerGrad p σ L X Y W - oneLayerGrad p σ L X Y W') ≤
        L_W * frobNorm (W - W') :=
  ⟨oneLayerGradLipWConst (Fintype.card V) d₁ p σ B_σ' L_σ' B_X B_Y B_L R,
    oneLayerGradLipWConst_pos (Fintype.card V) d₁ p σ hB_σ' hL_σ'
      ((frobNorm_nonneg X).trans hX) ((frobNorm_nonneg Y).trans hY) ((opNorm_nonneg L).trans hL) hR,
    fun hW _ ↦ frobNorm_oneLayerGrad_sub_left_le p hσ_c1 hB_σ' hσ'_bdd hL_σ' hσ'_lip hL hX hY hW _⟩

/-- Explicit Lipschitz constant `L_S > 0` for the one-layer weight gradient in `p(L)`. -/
def oneLayerGradLipSConst (n d₁ : ℕ) (p : Polynomial ℝ) (σ : ℝ → ℝ)
    (B_σ' L_σ' B_X B_Y B_L R : ℝ) : ℝ :=
  let B_err := oneLayerResidualBound n d₁ p σ B_σ' B_X B_Y B_L R
  B_X * B_σ' * B_err + B_X ^ 2 * polyNormBound p B_L * R * (B_err * L_σ' + B_σ' ^ 2) + 1
/-- Definitional unfolding of `oneLayerGradLipSConst`. -/
theorem oneLayerGradLipSConst_def (n d₁ : ℕ) (p : Polynomial ℝ) (σ : ℝ → ℝ)
    (B_σ' L_σ' B_X B_Y B_L R : ℝ) :
    oneLayerGradLipSConst n d₁ p σ B_σ' L_σ' B_X B_Y B_L R =
      B_X * B_σ' * oneLayerResidualBound n d₁ p σ B_σ' B_X B_Y B_L R +
        B_X ^ 2 * polyNormBound p B_L * R *
          (oneLayerResidualBound n d₁ p σ B_σ' B_X B_Y B_L R * L_σ' + B_σ' ^ 2) + 1 := by rfl
/-- The one-layer operator-Lipschitz constant `oneLayerGradLipSConst` is positive. -/
theorem oneLayerGradLipSConst_pos (n d₁ : ℕ) (p : Polynomial ℝ) (σ : ℝ → ℝ)
    {B_σ' L_σ' B_X B_Y B_L R : ℝ} (hB_σ' : 0 ≤ B_σ') (hL_σ' : 0 ≤ L_σ')
    (hB_X : 0 ≤ B_X) (hB_Y : 0 ≤ B_Y) (hB_L : 0 ≤ B_L) (hR : 0 ≤ R) :
    0 < oneLayerGradLipSConst n d₁ p σ B_σ' L_σ' B_X B_Y B_L R := by
  rw [oneLayerGradLipSConst_def]; have hMp := polyNormBound_nonneg p hB_L
  have hBerr := oneLayerResidualBound_nonneg n d₁ p σ hB_σ' hB_X hB_Y hB_L hR; positivity

/-- Explicit operator-Lipschitz bound for the one-layer GNN gradient:
`‖∇_W J(W; L) - ∇_W J(W; Ltilde)‖_F ≤ L_S ‖p(L) - p(Ltilde)‖₂`. -/
theorem frobNorm_oneLayerGrad_sub_right_le (p : Polynomial ℝ) {σ : ℝ → ℝ}
    {B_σ' L_σ' B_X B_Y B_L R : ℝ} (hσ_c1 : ContDiff ℝ 1 σ) (hB_σ' : 0 ≤ B_σ')
    (hσ'_bdd : ∀ u : ℝ, |deriv σ u| ≤ B_σ') (hL_σ' : 0 ≤ L_σ')
    (hσ'_lip : ∀ u v : ℝ, |deriv σ u - deriv σ v| ≤ L_σ' * |u - v|)
    {L Ltilde : Matrix V V ℝ} (hL : opNorm L ≤ B_L) (hLtilde : opNorm Ltilde ≤ B_L)
    {X : Matrix V (Fin d₀) ℝ} (hX : frobNorm X ≤ B_X) {Y : Matrix V (Fin d₁) ℝ}
    (hY : frobNorm Y ≤ B_Y) {W : Matrix (Fin d₀) (Fin d₁) ℝ} (hW : opNorm W ≤ R) :
    frobNorm (oneLayerGrad p σ L X Y W - oneLayerGrad p σ Ltilde X Y W) ≤
      oneLayerGradLipSConst (Fintype.card V) d₁ p σ B_σ' L_σ' B_X B_Y B_L R *
        opNorm (polyFilter p L - polyFilter p Ltilde) := by
  have hBerr := oneLayerResidualBound_nonneg (Fintype.card V) d₁ p σ hB_σ'
    ((frobNorm_nonneg X).trans hX) ((frobNorm_nonneg Y).trans hY)
    ((opNorm_nonneg L).trans hL) ((opNorm_nonneg W).trans hW)
  let S := polyFilter p L; let Stilde := polyFilter p Ltilde
  let U := S * X * W; let Utilde := Stilde * X * W
  let E := (U.map σ - Y) ⊙ U.map (deriv σ); let Etilde := (Utilde.map σ - Y) ⊙ Utilde.map (deriv σ)
  have herr := frobNorm_oneLayerResidual_le p hσ_c1 hB_σ' hσ'_bdd hL hX hY hW
  have hUUtilde : frobNorm (U - Utilde) ≤ opNorm (S - Stilde) * B_X * R := by
    rw [show U - Utilde = (S - Stilde) * X * W by dsimp [U, Utilde]; simp [Matrix.sub_mul]]
    exact frobNorm_mul3_op_frob_op le_rfl hX hW
  have hEEtilde := (frobNorm_hadamard_residual_sub_le hσ_c1 hB_σ' hσ'_bdd hL_σ' hσ'_lip
    herr).trans (mul_le_mul_of_nonneg_left hUUtilde (by positivity))
  have hsplit : oneLayerGrad p σ L X Y W - oneLayerGrad p σ Ltilde X Y W =
      Xᵀ * (S - Stilde)ᵀ * E + Xᵀ * Stildeᵀ * (E - Etilde) := by
    rw [oneLayerGrad_def, oneLayerGrad_def]
    change Xᵀ * Sᵀ * E - Xᵀ * Stildeᵀ * Etilde = _
    rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [hsplit]
  have hadd := frobNorm_add_le (Xᵀ * (S - Stilde)ᵀ * E) (Xᵀ * Stildeᵀ * (E - Etilde))
  have hterm1 := frobNorm_mul3_frob_op_frob (frobNorm_transpose_le hX)
    (opNorm_transpose_le (A := S - Stilde) le_rfl)
    (frobNorm_hadamard_residual_le hB_σ' hσ'_bdd herr)
  have hterm2 := frobNorm_mul3_frob_op_frob (frobNorm_transpose_le hX)
    (opNorm_transpose_le (opNorm_polyFilter_le p hLtilde)) hEEtilde
  have hS_nonneg : 0 ≤ opNorm (S - Stilde) := opNorm_nonneg _
  rw [oneLayerGradLipSConst_def]; linarith

/-- Existential operator-Lipschitz bound for the one-layer GNN gradient on `{‖W‖₂ ≤ R}`. -/
theorem oneLayerGrad_lipschitz_operator (p : Polynomial ℝ) {σ : ℝ → ℝ}
    {B_σ' L_σ' B_X B_Y B_L R : ℝ} (hσ_c1 : ContDiff ℝ 1 σ) (hB_σ' : 0 ≤ B_σ')
    (hσ'_bdd : ∀ u : ℝ, |deriv σ u| ≤ B_σ') (hL_σ' : 0 ≤ L_σ')
    (hσ'_lip : ∀ u v : ℝ, |deriv σ u - deriv σ v| ≤ L_σ' * |u - v|) (hR : 0 ≤ R)
    {L Ltilde : Matrix V V ℝ} (hL : opNorm L ≤ B_L) (hLtilde : opNorm Ltilde ≤ B_L)
    {X : Matrix V (Fin d₀) ℝ} (hX : frobNorm X ≤ B_X) {Y : Matrix V (Fin d₁) ℝ}
    (hY : frobNorm Y ≤ B_Y) :
    ∃ L_S > 0, ∀ {W : Matrix (Fin d₀) (Fin d₁) ℝ}, opNorm W ≤ R →
      frobNorm (oneLayerGrad p σ L X Y W - oneLayerGrad p σ Ltilde X Y W) ≤
        L_S * opNorm (polyFilter p L - polyFilter p Ltilde) :=
  ⟨oneLayerGradLipSConst (Fintype.card V) d₁ p σ B_σ' L_σ' B_X B_Y B_L R,
    oneLayerGradLipSConst_pos (Fintype.card V) d₁ p σ hB_σ' hL_σ'
      ((frobNorm_nonneg X).trans hX) ((frobNorm_nonneg Y).trans hY) ((opNorm_nonneg L).trans hL) hR,
    fun hW ↦ frobNorm_oneLayerGrad_sub_right_le p hσ_c1 hB_σ' hσ'_bdd hL_σ' hσ'_lip
      hL hLtilde hX hY hW⟩

/-! ### Linear-Geometric Recursion Unrolling and One-Layer Training Stability -/

/-- General unrolling lemma for a linear recurrence `a (t + 1) ≤ c * a t + b` with `a 0 ≤ 0`
and `0 ≤ c`: for every `t ≤ T`, `a t ≤ b * ∑ j ∈ range t, c ^ j`. -/
theorem linear_recursion_unroll {a : ℕ → ℝ} {c b : ℝ} {T : ℕ}
    (ha0 : a 0 ≤ 0) (hc : 0 ≤ c) (hstep : ∀ t < T, a (t + 1) ≤ c * a t + b) :
    ∀ t ≤ T, a t ≤ b * ∑ j ∈ Finset.range t, c ^ j := by
  intro t
  induction t with
  | zero => intro _; simpa using ha0
  | succ t ih =>
    intro ht; have ht_lt := Nat.lt_of_succ_le ht
    have h1 := hstep t ht_lt; have h2 := mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt ht_lt)) hc
    have hsum : c * ∑ j ∈ Finset.range t, c ^ j = ∑ j ∈ Finset.range t, c ^ (j + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ (pow_succ' c j).symm
    have h3 : b * ∑ j ∈ Finset.range (t + 1), c ^ j =
        b * (∑ j ∈ Finset.range t, c ^ (j + 1) + c ^ 0) := by
      rw [Finset.sum_range_succ' (fun j ↦ c ^ j) t]
    rw [← hsum, pow_zero] at h3; linarith

/-- One-step Frobenius-norm perturbation bound for one-layer gradient-descent iterates. -/
theorem frobNorm_oneLayerGDIter_succ_sub_le (p : Polynomial ℝ) {σ : ℝ → ℝ}
    {B_σ' L_σ' B_X B_Y B_L R η : ℝ} (hσ_c1 : ContDiff ℝ 1 σ) (hB_σ' : 0 ≤ B_σ')
    (hσ'_bdd : ∀ u : ℝ, |deriv σ u| ≤ B_σ') (hL_σ' : 0 ≤ L_σ')
    (hσ'_lip : ∀ u v : ℝ, |deriv σ u - deriv σ v| ≤ L_σ' * |u - v|) (hη : 0 ≤ η)
    {L Ltilde : Matrix V V ℝ} (hL : opNorm L ≤ B_L) (hLtilde : opNorm Ltilde ≤ B_L)
    {X : Matrix V (Fin d₀) ℝ} (hX : frobNorm X ≤ B_X) {Y : Matrix V (Fin d₁) ℝ}
    (hY : frobNorm Y ≤ B_Y) (W₀ : Matrix (Fin d₀) (Fin d₁) ℝ) (t : ℕ)
    (hWt : opNorm (oneLayerGDIter p σ L X Y η W₀ t) ≤ R)
    (hWt_tilde : opNorm (oneLayerGDIter p σ Ltilde X Y η W₀ t) ≤ R) :
    frobNorm (oneLayerGDIter p σ L X Y η W₀ (t + 1) -
        oneLayerGDIter p σ Ltilde X Y η W₀ (t + 1)) ≤
      (1 + η * oneLayerGradLipWConst (Fintype.card V) d₁ p σ B_σ' L_σ' B_X B_Y B_L R) *
          frobNorm (oneLayerGDIter p σ L X Y η W₀ t - oneLayerGDIter p σ Ltilde X Y η W₀ t) +
        η * oneLayerGradLipSConst (Fintype.card V) d₁ p σ B_σ' L_σ' B_X B_Y B_L R *
          opNorm (polyFilter p L - polyFilter p Ltilde) := by
  let Wt := oneLayerGDIter p σ L X Y η W₀ t; let Wt_tilde := oneLayerGDIter p σ Ltilde X Y η W₀ t
  let G₁ := oneLayerGrad p σ L X Y Wt - oneLayerGrad p σ L X Y Wt_tilde
  let G₂ := oneLayerGrad p σ L X Y Wt_tilde - oneLayerGrad p σ Ltilde X Y Wt_tilde
  rw [show oneLayerGDIter p σ L X Y η W₀ (t + 1) - oneLayerGDIter p σ Ltilde X Y η W₀ (t + 1) =
    (Wt - Wt_tilde) - η • (G₁ + G₂) by
    rw [oneLayerGDIter_succ, oneLayerGDIter_succ]; dsimp [Wt, Wt_tilde, G₁, G₂]
    rw [sub_add_sub_cancel, smul_sub]; abel]
  have hsub := frobNorm_sub_le (Wt - Wt_tilde) (η • (G₁ + G₂))
  rw [frobNorm_smul, abs_of_nonneg hη] at hsub
  have hadd := mul_le_mul_of_nonneg_left ((frobNorm_add_le G₁ G₂).trans (add_le_add
    (frobNorm_oneLayerGrad_sub_left_le p hσ_c1 hB_σ' hσ'_bdd hL_σ' hσ'_lip hL hX hY hWt Wt_tilde)
    (frobNorm_oneLayerGrad_sub_right_le p hσ_c1 hB_σ' hσ'_bdd hL_σ' hσ'_lip hL hLtilde hX hY
      hWt_tilde))) hη
  linarith

/-- Unrolled finite-time trajectory bound for one-layer gradient descent in terms of
`‖p(L) - p(Ltilde)‖₂`. -/
theorem frobNorm_oneLayerGDIter_sub_le (p : Polynomial ℝ) {σ : ℝ → ℝ}
    {B_σ' L_σ' B_X B_Y B_L R η : ℝ} (hσ_c1 : ContDiff ℝ 1 σ) (hB_σ' : 0 ≤ B_σ')
    (hσ'_bdd : ∀ u : ℝ, |deriv σ u| ≤ B_σ') (hL_σ' : 0 ≤ L_σ')
    (hσ'_lip : ∀ u v : ℝ, |deriv σ u - deriv σ v| ≤ L_σ' * |u - v|) (hR : 0 ≤ R) (hη : 0 ≤ η)
    {L Ltilde : Matrix V V ℝ} (hL : opNorm L ≤ B_L) (hLtilde : opNorm Ltilde ≤ B_L)
    {X : Matrix V (Fin d₀) ℝ} (hX : frobNorm X ≤ B_X) {Y : Matrix V (Fin d₁) ℝ}
    (hY : frobNorm Y ≤ B_Y) (W₀ : Matrix (Fin d₀) (Fin d₁) ℝ) {T : ℕ}
    (hW_bdd : ∀ s < T, opNorm (oneLayerGDIter p σ L X Y η W₀ s) ≤ R)
    (hWtilde_bdd : ∀ s < T, opNorm (oneLayerGDIter p σ Ltilde X Y η W₀ s) ≤ R)
    {t : ℕ} (ht : t ≤ T) :
    frobNorm (oneLayerGDIter p σ L X Y η W₀ t - oneLayerGDIter p σ Ltilde X Y η W₀ t) ≤
      (η * oneLayerGradLipSConst (Fintype.card V) d₁ p σ B_σ' L_σ' B_X B_Y B_L R *
          opNorm (polyFilter p L - polyFilter p Ltilde)) *
        ∑ j ∈ Finset.range t,
          (1 + η * oneLayerGradLipWConst (Fintype.card V) d₁ p σ B_σ' L_σ' B_X B_Y B_L R) ^ j := by
  have hLW_pos := oneLayerGradLipWConst_pos (Fintype.card V) d₁ p σ hB_σ' hL_σ'
    ((frobNorm_nonneg X).trans hX) ((frobNorm_nonneg Y).trans hY) ((opNorm_nonneg L).trans hL) hR
  exact linear_recursion_unroll (a := fun s ↦ frobNorm (oneLayerGDIter p σ L X Y η W₀ s -
      oneLayerGDIter p σ Ltilde X Y η W₀ s)) (by simp) (by positivity)
    (fun s hs ↦ frobNorm_oneLayerGDIter_succ_sub_le p hσ_c1 hB_σ' hσ'_bdd hL_σ' hσ'_lip
      hη hL hLtilde hX hY W₀ s (hW_bdd s hs) (hWtilde_bdd s hs)) t ht

/-- Explicit trajectory stability constant `C_train = η L_S C_p` for one-layer gradient descent. -/
def oneLayerTrainStabilityConst (n d₁ : ℕ) (p : Polynomial ℝ) (σ : ℝ → ℝ)
    (B_σ' L_σ' B_X B_Y B_L R η : ℝ) : ℝ :=
  η * oneLayerGradLipSConst n d₁ p σ B_σ' L_σ' B_X B_Y B_L R * polyStabilityConst p B_L
/-- Definitional unfolding of `oneLayerTrainStabilityConst`. -/
theorem oneLayerTrainStabilityConst_def (n d₁ : ℕ) (p : Polynomial ℝ) (σ : ℝ → ℝ)
    (B_σ' L_σ' B_X B_Y B_L R η : ℝ) :
    oneLayerTrainStabilityConst n d₁ p σ B_σ' L_σ' B_X B_Y B_L R η =
      η * oneLayerGradLipSConst n d₁ p σ B_σ' L_σ' B_X B_Y B_L R *
        polyStabilityConst p B_L := by rfl
/-- `oneLayerTrainStabilityConst` is nonnegative under nonnegative parameter bounds. -/
theorem oneLayerTrainStabilityConst_nonneg (n d₁ : ℕ) (p : Polynomial ℝ) (σ : ℝ → ℝ)
    {B_σ' L_σ' B_X B_Y B_L R η : ℝ} (hB_σ' : 0 ≤ B_σ') (hL_σ' : 0 ≤ L_σ')
    (hB_X : 0 ≤ B_X) (hB_Y : 0 ≤ B_Y) (hB_L : 0 ≤ B_L) (hR : 0 ≤ R) (hη : 0 ≤ η) :
    0 ≤ oneLayerTrainStabilityConst n d₁ p σ B_σ' L_σ' B_X B_Y B_L R η :=
  mul_nonneg (mul_nonneg hη (oneLayerGradLipSConst_pos n d₁ p σ hB_σ' hL_σ' hB_X hB_Y hB_L hR).le)
    (polyStabilityConst_nonneg p hB_L)

/-- Finite-time stability of one-layer gradient descent under `ε`-spectral sparsification. -/
theorem frobNorm_oneLayerGDIter_sub_le_of_isSpectralSparsifier (p : Polynomial ℝ) {σ : ℝ → ℝ}
    {B_σ' L_σ' B_X B_Y B_L R η ε : ℝ} (hσ_c1 : ContDiff ℝ 1 σ) (hB_σ' : 0 ≤ B_σ')
    (hσ'_bdd : ∀ u : ℝ, |deriv σ u| ≤ B_σ') (hL_σ' : 0 ≤ L_σ')
    (hσ'_lip : ∀ u v : ℝ, |deriv σ u - deriv σ v| ≤ L_σ' * |u - v|) (hR : 0 ≤ R) (hη : 0 ≤ η)
    {L Ltilde : Matrix V V ℝ} (hL_psd : L.PosSemidef) (hsp : IsSpectralSparsifier L Ltilde ε)
    (hL : opNorm L ≤ B_L) (hLtilde : opNorm Ltilde ≤ B_L) {X : Matrix V (Fin d₀) ℝ}
    (hX : frobNorm X ≤ B_X) {Y : Matrix V (Fin d₁) ℝ} (hY : frobNorm Y ≤ B_Y)
    (W₀ : Matrix (Fin d₀) (Fin d₁) ℝ) {T : ℕ}
    (hW_bdd : ∀ s < T, opNorm (oneLayerGDIter p σ L X Y η W₀ s) ≤ R)
    (hWtilde_bdd : ∀ s < T, opNorm (oneLayerGDIter p σ Ltilde X Y η W₀ s) ≤ R)
    {t : ℕ} (ht : t ≤ T) :
    frobNorm (oneLayerGDIter p σ L X Y η W₀ t - oneLayerGDIter p σ Ltilde X Y η W₀ t) ≤
      oneLayerTrainStabilityConst (Fintype.card V) d₁ p σ B_σ' L_σ' B_X B_Y B_L R η * ε *
        ∑ j ∈ Finset.range t,
          (1 + η * oneLayerGradLipWConst (Fintype.card V) d₁ p σ B_σ' L_σ' B_X B_Y B_L R) ^ j := by
  have hLW_pos := oneLayerGradLipWConst_pos (Fintype.card V) d₁ p σ hB_σ' hL_σ'
    ((frobNorm_nonneg X).trans hX) ((frobNorm_nonneg Y).trans hY) ((opNorm_nonneg L).trans hL) hR
  have hLS_pos := oneLayerGradLipSConst_pos (Fintype.card V) d₁ p σ hB_σ' hL_σ'
    ((frobNorm_nonneg X).trans hX) ((frobNorm_nonneg Y).trans hY) ((opNorm_nonneg L).trans hL) hR
  rw [oneLayerTrainStabilityConst_def]
  refine (frobNorm_oneLayerGDIter_sub_le p hσ_c1 hB_σ' hσ'_bdd hL_σ' hσ'_lip hR hη hL hLtilde
    hX hY W₀ hW_bdd hWtilde_bdd ht).trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by positivity) _))
  rw [mul_assoc (η * _)]
  exact mul_le_mul_of_nonneg_left (poly_filter_stability p hL_psd hsp hL hLtilde)
    (mul_nonneg hη hLS_pos.le)

/-- Existential finite-time training stability for one-layer polynomial-filter GNNs under
`ε`-spectral graph sparsification. -/
theorem one_layer_training_stability (p : Polynomial ℝ) {σ : ℝ → ℝ}
    {B_σ' L_σ' B_X B_Y B_L R η : ℝ} (hσ_c1 : ContDiff ℝ 1 σ) (hB_σ' : 0 ≤ B_σ')
    (hσ'_bdd : ∀ u : ℝ, |deriv σ u| ≤ B_σ') (hL_σ' : 0 ≤ L_σ')
    (hσ'_lip : ∀ u v : ℝ, |deriv σ u - deriv σ v| ≤ L_σ' * |u - v|)
    (hB_X : 0 ≤ B_X) (hB_Y : 0 ≤ B_Y) (hB_L : 0 ≤ B_L) (hR : 0 ≤ R) (hη : 0 ≤ η) :
    ∃ L_W > 0, ∃ L_S > 0, ∃ C_train ≥ 0,
      ∀ {L Ltilde : Matrix V V ℝ} {ε : ℝ} {X : Matrix V (Fin d₀) ℝ} {Y : Matrix V (Fin d₁) ℝ}
        (W₀ : Matrix (Fin d₀) (Fin d₁) ℝ) {T : ℕ},
        L.PosSemidef → IsSpectralSparsifier L Ltilde ε →
        opNorm L ≤ B_L → opNorm Ltilde ≤ B_L → frobNorm X ≤ B_X → frobNorm Y ≤ B_Y →
        (∀ s ≤ T, opNorm (oneLayerGDIter p σ L X Y η W₀ s) ≤ R) →
        (∀ s ≤ T, opNorm (oneLayerGDIter p σ Ltilde X Y η W₀ s) ≤ R) →
        (∀ t ≤ T,
          frobNorm (oneLayerGDIter p σ L X Y η W₀ (t + 1) -
              oneLayerGDIter p σ Ltilde X Y η W₀ (t + 1)) ≤
            (1 + η * L_W) * frobNorm (oneLayerGDIter p σ L X Y η W₀ t -
                oneLayerGDIter p σ Ltilde X Y η W₀ t) +
              η * L_S * opNorm (polyFilter p L - polyFilter p Ltilde)) ∧
        (∀ t ≤ T,
          frobNorm (oneLayerGDIter p σ L X Y η W₀ t - oneLayerGDIter p σ Ltilde X Y η W₀ t) ≤
            C_train * ε * ∑ j ∈ Finset.range t, (1 + η * L_W) ^ j) := by
  refine ⟨oneLayerGradLipWConst (Fintype.card V) d₁ p σ B_σ' L_σ' B_X B_Y B_L R,
    oneLayerGradLipWConst_pos (Fintype.card V) d₁ p σ hB_σ' hL_σ' hB_X hB_Y hB_L hR,
    oneLayerGradLipSConst (Fintype.card V) d₁ p σ B_σ' L_σ' B_X B_Y B_L R,
    oneLayerGradLipSConst_pos (Fintype.card V) d₁ p σ hB_σ' hL_σ' hB_X hB_Y hB_L hR,
    oneLayerTrainStabilityConst (Fintype.card V) d₁ p σ B_σ' L_σ' B_X B_Y B_L R η,
    oneLayerTrainStabilityConst_nonneg (Fintype.card V) d₁ p σ hB_σ' hL_σ' hB_X hB_Y hB_L hR hη,
    ?_⟩
  intro L Ltilde ε X Y W₀ T hL_psd hsp hL hLtilde hX hY hW hWt
  exact ⟨fun t ht ↦ frobNorm_oneLayerGDIter_succ_sub_le p hσ_c1 hB_σ' hσ'_bdd hL_σ' hσ'_lip
      hη hL hLtilde hX hY W₀ t (hW t ht) (hWt t ht),
    fun t ht ↦ frobNorm_oneLayerGDIter_sub_le_of_isSpectralSparsifier p hσ_c1 hB_σ' hσ'_bdd
      hL_σ' hσ'_lip hR hη hL_psd hsp hL hLtilde hX hY W₀
      (fun s hs ↦ hW s (Nat.le_of_lt hs)) (fun s hs ↦ hWt s (Nat.le_of_lt hs)) ht⟩

/-! ### Non-Degenerate Nonlinear Witness -/

private theorem frobNorm_one_fin3_le : frobNorm (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤ 2 := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (by norm_num)).mp ?_
  rw [frobNorm_sq_eq_sum]; simp [Matrix.one_apply]; norm_num

open scoped Matrix.Norms.Frobenius in
/-- Non-degenerate nonlinear witness instantiating `hasGradientAt_oneLayerLoss` and
`frobNorm_oneLayerGDIter_sub_le_of_isSpectralSparsifier` for `σ = Real.sin`,
`p = syntheticFilterPoly`, the 3-node combinatorial graph Laplacian witness pair
(`witnessLaplacian`, `witnessSparsifier`), and nonzero `X = Y = W₀ = 1` over horizon `T = 1`. -/
theorem witness_one_layer_training_stability :
    let I : Matrix (Fin 3) (Fin 3) ℝ := 1
    I ≠ 0 ∧ witnessLaplacian * I ≠ witnessSparsifier * I ∧
      HasGradientAt (oneLayerLoss syntheticFilterPoly Real.sin witnessLaplacian I I)
        (oneLayerGrad syntheticFilterPoly Real.sin witnessLaplacian I I I) I ∧
      ∀ t ≤ 1,
        frobNorm (oneLayerGDIter syntheticFilterPoly Real.sin witnessLaplacian I I (1 / 10 : ℝ) I t
            - oneLayerGDIter syntheticFilterPoly Real.sin witnessSparsifier I I (1 / 10 : ℝ) I t) ≤
          oneLayerTrainStabilityConst 3 3 syntheticFilterPoly Real.sin 1 1 2 2 5 1 (1 / 10 : ℝ) *
            (1 / 4 : ℝ) * ∑ j ∈ Finset.range t, (1 + (1 / 10 : ℝ) *
              oneLayerGradLipWConst 3 3 syntheticFilterPoly Real.sin 1 1 2 2 5 1) ^ j := by
  let I : Matrix (Fin 3) (Fin 3) ℝ := 1
  have hI_ne : I ≠ 0 := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; simp [I] at h00
  have hLI_ne : witnessLaplacian * I ≠ witnessSparsifier * I := by
    simpa [I, Matrix.mul_one] using witnessLaplacian_ne_witnessSparsifier
  have hsin_bdd : ∀ u : ℝ, |deriv Real.sin u| ≤ 1 := fun u ↦ by
    rw [Real.deriv_sin]; exact Real.abs_cos_le_one u
  have hsin_lip : ∀ u v : ℝ, |deriv Real.sin u - deriv Real.sin v| ≤ 1 * |u - v| := fun u v ↦ by
    rw [Real.deriv_sin, one_mul]; exact Real.abs_cos_sub_cos_le u v
  have hbdd : ∀ M s, s < 1 →
      opNorm (oneLayerGDIter syntheticFilterPoly Real.sin M I I (1 / 10 : ℝ) I s) ≤ 1 := by
    intro M s hs; obtain rfl := Nat.lt_one_iff.mp hs; simpa [I] using opNorm_one_le (n := Fin 3)
  refine ⟨hI_ne, hLI_ne,
    hasGradientAt_oneLayerLoss syntheticFilterPoly Real.differentiable_sin witnessLaplacian I I I,
    fun t ht ↦ ?_⟩
  simpa only [Fintype.card_fin] using
    frobNorm_oneLayerGDIter_sub_le_of_isSpectralSparsifier syntheticFilterPoly
      (Real.contDiff_sin.of_le le_top) zero_le_one hsin_bdd zero_le_one hsin_lip zero_le_one
      (by norm_num) witnessLaplacian_posSemidef witness_isSpectralSparsifier
      opNorm_witnessLaplacian_le opNorm_witnessSparsifier_le
      frobNorm_one_fin3_le frobNorm_one_fin3_le I (hbdd _) (hbdd _) ht

private theorem polyNormBound_syntheticFilterPoly_five :
    polyNormBound syntheticFilterPoly 5 = 31 / 4 := by
  have hcoeff : ∀ r : ℕ, syntheticFilterPoly.coeff r =
      (if r = 0 then (1 : ℝ) else 0) - (3 / 5 : ℝ) * (if 1 = r then 1 else 0) +
        (3 / 20 : ℝ) * (if r = 2 then 1 else 0) := fun r ↦ by
    rw [syntheticFilterPoly_def]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hdeg : syntheticFilterPoly.natDegree = 2 := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      rw [hcoeff m]
      simp [show m ≠ 0 by omega, show 1 ≠ m by omega, show m ≠ 2 by omega]
    · rw [hcoeff 2]; norm_num
  rw [polyNormBound_def, hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hcoeff 0, hcoeff 1, hcoeff 2]
  norm_num

private theorem opNorm_oneLayerGDIter_witness_le {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : opNorm M ≤ 5) {s : ℕ} (hs : s ≤ 1) :
    opNorm (oneLayerGDIter syntheticFilterPoly Real.sin M
      (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 / 10 : ℝ)
      (1 : Matrix (Fin 3) (Fin 3) ℝ) s) ≤ 30 := by
  let I : Matrix (Fin 3) (Fin 3) ℝ := 1
  change opNorm (oneLayerGDIter syntheticFilterPoly Real.sin M I I (1 / 10 : ℝ) I s) ≤ 30
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
  · rw [oneLayerGDIter_zero]; exact (opNorm_one_le (n := Fin 3)).trans (by norm_num)
  · rw [oneLayerGDIter_succ, oneLayerGDIter_zero]
    have hsin_bdd : ∀ u : ℝ, |deriv Real.sin u| ≤ 1 := fun u ↦ by
      rw [Real.deriv_sin]; exact Real.abs_cos_le_one u
    have hres_bnd : oneLayerResidualBound 3 3 syntheticFilterPoly Real.sin 1 2 2 5 1 = 35 / 2 := by
      rw [oneLayerResidualBound_def, polyNormBound_syntheticFilterPoly_five, Real.sin_zero,
        abs_zero, zero_mul, add_zero]
      norm_num
    have hres : frobNorm ((polyFilter syntheticFilterPoly M * I * I).map Real.sin - I) ≤
        35 / 2 := by
      simpa only [Fintype.card_fin, hres_bnd] using
        frobNorm_oneLayerResidual_le syntheticFilterPoly (Real.contDiff_sin.of_le le_top)
          zero_le_one hsin_bdd hM frobNorm_one_fin3_le frobNorm_one_fin3_le
          (opNorm_one_le (n := Fin 3))
    have hhad : frobNorm (((polyFilter syntheticFilterPoly M * I * I).map Real.sin - I) ⊙
        (polyFilter syntheticFilterPoly M * I * I).map (deriv Real.sin)) ≤ 35 / 2 := by
      simpa only [one_mul] using frobNorm_hadamard_residual_le zero_le_one hsin_bdd hres
    have hS : opNorm (polyFilter syntheticFilterPoly M)ᵀ ≤ 31 / 4 := by
      rw [← polyNormBound_syntheticFilterPoly_five]
      exact opNorm_transpose_le (opNorm_polyFilter_le syntheticFilterPoly hM)
    have hgrad : frobNorm (oneLayerGrad syntheticFilterPoly Real.sin M I I I) ≤ 1085 / 4 := by
      rw [oneLayerGrad_def]
      exact (frobNorm_mul3_frob_op_frob (frobNorm_transpose_le frobNorm_one_fin3_le) hS
        hhad).trans (by norm_num)
    have hstep : opNorm ((1 / 10 : ℝ) • oneLayerGrad syntheticFilterPoly Real.sin M I I I) ≤
        217 / 8 := by
      rw [opNorm_smul, abs_of_nonneg (by norm_num)]
      exact (mul_le_mul_of_nonneg_left
        ((opNorm_le_frobNorm _).trans hgrad) (by norm_num)).trans (by norm_num)
    exact (opNorm_sub_le _ _).trans (by linarith [opNorm_one_le (n := Fin 3)])

private theorem polyFilter_witnessLaplacian_eq :
    polyFilter syntheticFilterPoly witnessLaplacian =
      Matrix.of ![![(7 / 10 : ℝ), 3 / 20, 3 / 20],
        ![3 / 20, 7 / 10, 3 / 20], ![3 / 20, 3 / 20, 7 / 10]] := by
  rw [polyFilter_syntheticFilterPoly, witnessLaplacian_eq, sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private theorem polyFilter_witnessSparsifier_eq :
    polyFilter syntheticFilterPoly witnessSparsifier =
      Matrix.of ![![(127 / 160 : ℝ), 21 / 320, 9 / 64],
        ![21 / 320, 23 / 32, 69 / 320], ![9 / 64, 69 / 320, 103 / 160]] := by
  rw [polyFilter_syntheticFilterPoly, witnessSparsifier_eq, sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private theorem sin_mul_cos_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.sin x * Real.cos x ≤ x := by
  have hcos0 : 0 ≤ Real.cos x :=
    (by nlinarith : 0 ≤ 1 - x ^ 2 / 2).trans Real.one_sub_sq_div_two_le_cos
  simpa only [mul_one] using mul_le_mul (Real.sin_le hx0) (Real.cos_le_one x) hcos0 hx0

private theorem sin_mul_cos_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (x - x ^ 3 / 6) * (1 - x ^ 2 / 2) ≤ Real.sin x * Real.cos x := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hx3 : x ^ 3 ≤ x := by nlinarith
  have hsin0 : 0 ≤ x - x ^ 3 / 6 := by linarith
  exact mul_le_mul (Real.sin_ge_sub_cube hx0) Real.one_sub_sq_div_two_le_cos
    (by linarith) (hsin0.trans (Real.sin_ge_sub_cube hx0))

private theorem sin_sub_one_mul_cos_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (Real.sin x - 1) * Real.cos x ≤ (x - 1) * (1 - x ^ 2 / 2) := by
  have hsin_le : Real.sin x - 1 ≤ x - 1 := sub_le_sub_right (Real.sin_le hx0) 1
  have hcos0 : 0 ≤ Real.cos x :=
    (by nlinarith : 0 ≤ 1 - x ^ 2 / 2).trans Real.one_sub_sq_div_two_le_cos
  have h1 : (Real.sin x - 1) * Real.cos x ≤ (x - 1) * Real.cos x :=
    mul_le_mul_of_nonneg_right hsin_le hcos0
  have h2 : (x - 1) * Real.cos x ≤ (x - 1) * (1 - x ^ 2 / 2) := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  exact h1.trans h2

private theorem sin_sub_one_mul_cos_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x - x ^ 3 / 6 - 1 ≤ (Real.sin x - 1) * Real.cos x := by
  have hsin_ge : x - x ^ 3 / 6 - 1 ≤ Real.sin x - 1 :=
    sub_le_sub_right (Real.sin_ge_sub_cube hx0) 1
  have hsin_nonpos : Real.sin x - 1 ≤ 0 := sub_nonpos.mpr ((Real.sin_le hx0).trans hx1)
  have hcos0 : 0 ≤ Real.cos x :=
    (by nlinarith : 0 ≤ 1 - x ^ 2 / 2).trans Real.one_sub_sq_div_two_le_cos
  nlinarith [Real.cos_le_one x]

private theorem oneLayerGrad_witness_entry_one_zero_sum (M : Matrix (Fin 3) (Fin 3) ℝ) :
    let S := polyFilter syntheticFilterPoly M
    oneLayerGrad syntheticFilterPoly Real.sin M
        (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ)
        (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 =
      S 0 1 * ((Real.sin (S 0 0) - 1) * Real.cos (S 0 0)) +
        S 1 1 * (Real.sin (S 1 0) * Real.cos (S 1 0)) +
        S 2 1 * (Real.sin (S 2 0) * Real.cos (S 2 0)) := by
  dsimp only
  rw [oneLayerGrad_def]
  simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.hadamard_apply, Matrix.sub_apply, Matrix.map_apply,
    Real.deriv_sin, Fin.sum_univ_three]
  simp only [Matrix.one_apply]
  norm_num [Fin.ext_iff]

private theorem oneLayerGDIter_witness_one_ne :
    oneLayerGDIter syntheticFilterPoly Real.sin witnessLaplacian
        (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 / 10 : ℝ)
        (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 ≠
      oneLayerGDIter syntheticFilterPoly Real.sin witnessSparsifier
        (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 / 10 : ℝ)
        (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 := by
  let I : Matrix (Fin 3) (Fin 3) ℝ := 1
  have hL_grad : 7 / 100 ≤
      oneLayerGrad syntheticFilterPoly Real.sin witnessLaplacian I I I 1 0 := by
    rw [oneLayerGrad_witness_entry_one_zero_sum, polyFilter_witnessLaplacian_eq]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    have h0 := sin_sub_one_mul_cos_ge (x := (7 / 10 : ℝ)) (by norm_num) (by norm_num)
    have h1 := sin_mul_cos_ge (x := (3 / 20 : ℝ)) (by norm_num) (by norm_num)
    linarith
  have hLt_grad :
      oneLayerGrad syntheticFilterPoly Real.sin witnessSparsifier I I I 1 0 ≤ 69 / 1000 := by
    rw [oneLayerGrad_witness_entry_one_zero_sum, polyFilter_witnessSparsifier_eq]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    have h0 := sin_sub_one_mul_cos_le (x := (127 / 160 : ℝ)) (by norm_num) (by norm_num)
    have h1 := sin_mul_cos_le (x := (21 / 320 : ℝ)) (by norm_num) (by norm_num)
    have h2 := sin_mul_cos_le (x := (9 / 64 : ℝ)) (by norm_num) (by norm_num)
    linarith
  intro hEq
  have h10 := congrFun (congrFun hEq 1) 0
  rw [oneLayerGDIter_succ, oneLayerGDIter_zero, oneLayerGDIter_succ, oneLayerGDIter_zero] at h10
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h10
  linarith

/-- Stronger non-degenerate nonlinear trajectory witness at `T = 1` with `R = 30`: establishes
the uniform iterate bound `opNorm (oneLayerGDIter ... s) ≤ 30` for all `s ≤ 1` whenever
`opNorm M ≤ 5`, directly instantiates `one_layer_training_stability` at `T = 1` (yielding both the
one-step recurrence and unrolled bound for `t ≤ 1`), and proves genuine trajectory separation
`W₁ ≠ W̃₁` at `t = 1`. -/
theorem witness_one_layer_training_stability_traj :
    let I : Matrix (Fin 3) (Fin 3) ℝ := 1
    I ≠ 0 ∧ witnessLaplacian * I ≠ witnessSparsifier * I ∧
      (∀ M : Matrix (Fin 3) (Fin 3) ℝ, opNorm M ≤ 5 →
        ∀ s ≤ 1, opNorm (oneLayerGDIter syntheticFilterPoly Real.sin M I I (1 / 10 : ℝ) I s) ≤
          30) ∧
      oneLayerGDIter syntheticFilterPoly Real.sin witnessLaplacian I I (1 / 10 : ℝ) I 1 ≠
        oneLayerGDIter syntheticFilterPoly Real.sin witnessSparsifier I I (1 / 10 : ℝ) I 1 ∧
      ∃ L_W > 0, ∃ L_S > 0, ∃ C_train ≥ 0,
        (∀ t ≤ 1,
          frobNorm (oneLayerGDIter syntheticFilterPoly Real.sin witnessLaplacian I I (1 / 10 : ℝ)
                I (t + 1) -
              oneLayerGDIter syntheticFilterPoly Real.sin witnessSparsifier I I (1 / 10 : ℝ)
                I (t + 1)) ≤
            (1 + (1 / 10 : ℝ) * L_W) *
              frobNorm (oneLayerGDIter syntheticFilterPoly Real.sin witnessLaplacian I I
                  (1 / 10 : ℝ) I t -
                oneLayerGDIter syntheticFilterPoly Real.sin witnessSparsifier I I
                  (1 / 10 : ℝ) I t) +
              (1 / 10 : ℝ) * L_S *
                opNorm (polyFilter syntheticFilterPoly witnessLaplacian -
                  polyFilter syntheticFilterPoly witnessSparsifier)) ∧
        (∀ t ≤ 1,
          frobNorm (oneLayerGDIter syntheticFilterPoly Real.sin witnessLaplacian I I (1 / 10 : ℝ)
                I t -
              oneLayerGDIter syntheticFilterPoly Real.sin witnessSparsifier I I (1 / 10 : ℝ)
                I t) ≤
            C_train * (1 / 4 : ℝ) * ∑ j ∈ Finset.range t, (1 + (1 / 10 : ℝ) * L_W) ^ j) := by
  let I : Matrix (Fin 3) (Fin 3) ℝ := 1
  have hI_ne : I ≠ 0 := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; simp [I] at h00
  have hLI_ne : witnessLaplacian * I ≠ witnessSparsifier * I := by
    simpa [I, Matrix.mul_one] using witnessLaplacian_ne_witnessSparsifier
  have hsin_bdd : ∀ u : ℝ, |deriv Real.sin u| ≤ 1 := fun u ↦ by
    rw [Real.deriv_sin]; exact Real.abs_cos_le_one u
  have hsin_lip : ∀ u v : ℝ, |deriv Real.sin u - deriv Real.sin v| ≤ 1 * |u - v| := fun u v ↦ by
    rw [Real.deriv_sin, one_mul]; exact Real.abs_cos_sub_cos_le u v
  have hbdd : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, opNorm M ≤ 5 →
      ∀ s ≤ 1, opNorm (oneLayerGDIter syntheticFilterPoly Real.sin M I I (1 / 10 : ℝ) I s) ≤ 30 :=
    fun M hM s hs ↦ opNorm_oneLayerGDIter_witness_le hM hs
  obtain ⟨L_W, hLW, L_S, hLS, C_train, hC, hstab⟩ :=
    one_layer_training_stability (V := Fin 3) (d₀ := 3) (d₁ := 3) syntheticFilterPoly
      (B_σ' := 1) (L_σ' := 1) (B_X := 2) (B_Y := 2) (B_L := 5) (R := 30) (η := 1 / 10)
      (Real.contDiff_sin.of_le le_top) zero_le_one hsin_bdd zero_le_one hsin_lip
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hrec, hunroll⟩ := hstab I (T := 1) witnessLaplacian_posSemidef
    witness_isSpectralSparsifier opNorm_witnessLaplacian_le opNorm_witnessSparsifier_le
    frobNorm_one_fin3_le frobNorm_one_fin3_le
    (hbdd witnessLaplacian opNorm_witnessLaplacian_le)
    (hbdd witnessSparsifier opNorm_witnessSparsifier_le)
  exact ⟨hI_ne, hLI_ne, hbdd, oneLayerGDIter_witness_one_ne,
    L_W, hLW, L_S, hLS, C_train, hC, hrec, hunroll⟩

end Papers.arxiv_2605_01136
