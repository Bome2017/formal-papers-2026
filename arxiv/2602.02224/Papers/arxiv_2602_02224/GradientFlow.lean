module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgi Ivanov, Narmeen Oozeer, Shivam
   Raval, Tasana Pejovic, Shriyash Upadhyay, Amir Abdullah, "Spectral Superposition: A Theory of
   Feature Geometry", arXiv:2602.02224 (v1), https://arxiv.org/abs/2602.02224. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2602_02224.KatoPerturbation
public import Papers.arxiv_2602_02224.OrbitScheme
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gradient Flow Dynamics, Association Scheme Reduction, and Capacity Saturation Stability

Formalizes Theorem 6 ($\dot{M} = -\{M, \Phi\}$), the ReLU autoencoder gradient kernel, orbital and
association-scheme ODE reductions, $\Gamma$-equivariance and Grönwall closure of
$\mathcal{A}_\Gamma$, and Corollary 10 plus its tight-frame counterexample (`arXiv:2602.02224v1`,
`paper_components/7_appendix.tex`, lines 1151–1586).

## Main declarations

* `frobeniusInnerCLM`, `HasFrobeniusGradAt`, `hasFrobeniusGradAt_comp_gramMatrix`,
  `gramFlow_of_weightGradientFlow`: Frobenius gradient and Theorem 6.
* `reluRecon`, `pointwiseReluLoss`, `discreteReluLoss`, `expectedReluLoss`, `effectiveError`,
  `discreteReluGrad`, `discreteReluKernel`, `hasFrobeniusGradAt_discreteReluLoss`: ReLU kernel.
* `orbital_gramFlow_coeff_ode`, `scheme_gramFlow_coeff_ode`: association-scheme ODE reduction.
* `frobeniusGrad_conj_permMat`, `frobeniusGrad_mem_orbitCentralizer`,
  `orbitCentralizer_invariant_of_gramFlow`: $\Gamma$-equivariance and Grönwall closure.
* `commute_spectralProj_imp_zero_drift`, `commute_spectralProj_of_comm_orbitCentralizer`,
  `expectedReluLoss_conj_permMat`, `corollary10_tightFrame_noncommute_counterexample`: Corollary 10.
-/

@[expose] public noncomputable section
namespace Papers.arxiv_2602_02224
open Filter MeasureTheory Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Frobenius Gradient and Induced Gram Flow (Theorem 6) -/
section FrobeniusGradient
variable {r c m n V : Type*}
/-- Linear map $G \mapsto (H \mapsto \langle G, H \rangle_F)$ on `Matrix r c ℝ`. -/
def frobeniusInnerCLM [Fintype r] [Fintype c] : Matrix r c ℝ →ₗ[ℝ] Matrix r c ℝ →L[ℝ] ℝ where
  toFun G :=
    { toFun := fun H ↦ ⟪G, H⟫_ℝ, map_add' := fun H₁ H₂ ↦ inner_add_right G H₁ H₂
      map_smul' := fun a H ↦ by
        simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      cont := by simp only [Matrix.frobenius_real_inner_eq_sum_mul]; fun_prop }
  map_add' G₁ G₂ := by ext H; exact inner_add_left G₁ G₂ H
  map_smul' a G := by
    ext H; change ⟪a • G, H⟫_ℝ = a * ⟪G, H⟫_ℝ
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] lemma frobeniusInnerCLM_apply [Fintype r] [Fintype c] (G H : Matrix r c ℝ) :
    frobeniusInnerCLM G H = ⟪G, H⟫_ℝ := rfl
/-- `HasFrobeniusGradAt L G A` states $dL(A)(H) = \langle G, H \rangle_F$. -/
def HasFrobeniusGradAt [Fintype r] [Fintype c] (L : Matrix r c ℝ → ℝ) (G A : Matrix r c ℝ) :
    Prop := HasFDerivAt L (frobeniusInnerCLM G) A
lemma hasFrobeniusGradAt_def [Fintype r] [Fintype c] (L : Matrix r c ℝ → ℝ) (G A : Matrix r c ℝ) :
    HasFrobeniusGradAt L G A = HasFDerivAt L (frobeniusInnerCLM G) A := rfl
lemma HasFrobeniusGradAt.hasFDerivAt [Fintype r] [Fintype c] {L : Matrix r c ℝ → ℝ}
    {G A : Matrix r c ℝ} (h : HasFrobeniusGradAt L G A) : HasFDerivAt L (frobeniusInnerCLM G) A := h
/-- Uniqueness of the Frobenius gradient at `A`. -/
theorem HasFrobeniusGradAt.unique [Fintype r] [Fintype c] {L : Matrix r c ℝ → ℝ}
    {G₁ G₂ A : Matrix r c ℝ} (h₁ : HasFrobeniusGradAt L G₁ A) (h₂ : HasFrobeniusGradAt L G₂ A) :
    G₁ = G₂ := ext_inner_right ℝ fun H ↦ DFunLike.congr_fun (h₁.hasFDerivAt.unique h₂.hasFDerivAt) H
private lemma hasFrobeniusGradAt_sum {ι : Type*} [Fintype r] [Fintype c] (u : Finset ι)
    {f : ι → Matrix r c ℝ → ℝ} {g : ι → Matrix r c ℝ} {A : Matrix r c ℝ}
    (hf : ∀ i ∈ u, HasFrobeniusGradAt (f i) (g i) A) :
    HasFrobeniusGradAt (fun X ↦ ∑ i ∈ u, f i X) (∑ i ∈ u, g i) A := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [HasFrobeniusGradAt, Finset.sum_empty, map_zero]; exact hasFDerivAt_const 0 A
  | insert a u hau ih =>
    simp_rw [Finset.sum_insert hau]
    refine ((hf a (Finset.mem_insert_self a u)).hasFDerivAt.fun_add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr_fderiv ?_
    ext H; exact (inner_add_left (g a) (∑ i ∈ u, g i) H).symm
private lemma frobenius_real_inner_eq_trace_transpose_mul [Fintype r] [Fintype c]
    (A B : Matrix r c ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
/-- Orthogonal-conjugation adjointness of the Frobenius inner product. -/
theorem frobenius_inner_conj_permMat [Fintype V] [DecidableEq V] (γ : Equiv.Perm V)
    (A H : Matrix V V ℝ) :
    ⟪A, permMat γ * H * (permMat γ)ᵀ⟫_ℝ = ⟪(permMat γ)ᵀ * A * permMat γ, H⟫_ℝ := by
  rw [frobenius_real_inner_eq_trace_transpose_mul, frobenius_real_inner_eq_trace_transpose_mul]
  calc (Aᵀ * (permMat γ * H * (permMat γ)ᵀ)).trace
      = ((Aᵀ * permMat γ * H) * (permMat γ)ᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = ((permMat γ)ᵀ * (Aᵀ * permMat γ * H)).trace := Matrix.trace_mul_comm _ _
    _ = (((permMat γ)ᵀ * A * permMat γ)ᵀ * H).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
/-- Relation $G + G^\top = 2\,\mathrm{Sym}(G)$ between matrix symmetrization conventions. -/
lemma add_transpose_eq_two_smul_symmPart (G : Matrix V V ℝ) : G + Gᵀ = (2 : ℝ) • symmPart G := by
  ext i j; simp [symmPart_apply]
private def gramMatrixFDerivCLM [Fintype m] (W : Matrix m n ℝ) :
    Matrix m n ℝ →L[ℝ] Matrix n n ℝ where
  toFun H := Hᵀ * W + Wᵀ * H
  map_add' H₁ H₂ := by simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' a H := by
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply, smul_add]
  cont := continuous_pi fun _ ↦ continuous_pi fun _ ↦ by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
private lemma hasFDerivAt_gramMatrix [Fintype m] [Finite n] (W : Matrix m n ℝ) :
    HasFDerivAt gramMatrix (gramMatrixFDerivCLM W) W := by
  cases nonempty_fintype n; classical
  let proj (a : m) (k : n) : Matrix m n ℝ →L[ℝ] ℝ :=
    { toFun := fun X ↦ X a k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_apply_apply a k }
  let pairCLM (s : Finset m) (i j : n) : Matrix m n ℝ →L[ℝ] ℝ :=
    { toFun := fun H ↦ ∑ a ∈ s, (W a i * H a j + W a j * H a i)
      map_add' := fun H₁ H₂ ↦ by
        simp only [Matrix.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      map_smul' := fun c H ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      cont := by fun_prop }
  have hsum (s : Finset m) (i j : n) :
      HasFDerivAt (fun X : Matrix m n ℝ ↦ ∑ a ∈ s, X a i * X a j) (pairCLM s i j) W := by
    induction s using Finset.induction_on with
    | empty => refine (hasFDerivAt_const (0 : ℝ) W).congr_fderiv ?_; ext H
               change (0 : ℝ) = ∑ a ∈ (∅ : Finset m), (W a i * H a j + W a j * H a i); simp
    | insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      refine (((proj a i).hasFDerivAt.mul (proj a j).hasFDerivAt).fun_add ih).congr_fderiv ?_
      ext H; change (W a i * H a j + W a j * H a i) + ∑ b ∈ s, (W b i * H b j + W b j * H b i) =
        ∑ b ∈ insert a s, (W b i * H b j + W b j * H b i); rw [Finset.sum_insert has]
  have hij (i j : n) : HasFDerivAt (fun X : Matrix m n ℝ ↦ gramMatrix X i j)
      (pairCLM Finset.univ i j) W := by
    rw [show (fun X : Matrix m n ℝ ↦ gramMatrix X i j) = fun X ↦ ∑ a : m, X a i * X a j from
      funext fun X ↦ by rw [gramMatrix_def, Matrix.mul_apply]; rfl]; exact hsum Finset.univ i j
  refine (hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr (hij i)).congr_fderiv ?_
  ext H i j; change ∑ a : m, (W a i * H a j + W a j * H a i) = (Hᵀ * W + Wᵀ * H) i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_add_distrib, mul_comm]; exact add_comm _ _
/-- Weight-to-Gram gradient identity $\nabla_W (L \circ \mathrm{gramMatrix})(W) = W(G + G^\top)$. -/
theorem hasFrobeniusGradAt_comp_gramMatrix [Fintype m] [Fintype n]
    {L : Matrix n n ℝ → ℝ} {G : Matrix n n ℝ} {W : Matrix m n ℝ}
    (hL : HasFrobeniusGradAt L G (gramMatrix W)) :
    HasFrobeniusGradAt (L ∘ gramMatrix) (W * (G + Gᵀ)) W := by
  refine (hL.hasFDerivAt.comp W (hasFDerivAt_gramMatrix W)).congr_fderiv ?_
  ext H; change ⟪G, Hᵀ * W + Wᵀ * H⟫_ℝ = ⟪W * (G + Gᵀ), H⟫_ℝ
  rw [frobenius_real_inner_eq_trace_transpose_mul, frobenius_real_inner_eq_trace_transpose_mul,
    Matrix.mul_add, Matrix.trace_add]
  have h1 : (Gᵀ * (Hᵀ * W)).trace = ((W * Gᵀ)ᵀ * H).trace := by
    rw [← Matrix.trace_transpose (Gᵀ * (Hᵀ * W))]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ G]
  have h2 : (Gᵀ * (Wᵀ * H)).trace = ((W * G)ᵀ * H).trace := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h1, h2, ← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.transpose_add, ← Matrix.mul_add,
    add_comm Gᵀ G]
/-- **Theorem 6 (Gradient Flow)**: along $\dot{W}(t_0) = -G_W$ for `L ∘ gramMatrix`,
$G_W = W(t_0)(G + G^\top)$ and $\dot{M}(t_0) = -\{M(t_0), G + G^\top\}$. -/
theorem gramFlow_of_weightGradientFlow [Fintype m] [Fintype n]
    {L : Matrix n n ℝ → ℝ} {G : Matrix n n ℝ} {G_W : Matrix m n ℝ} {W : ℝ → Matrix m n ℝ}
    {t₀ : ℝ} (hLM : HasFrobeniusGradAt L G (gramMatrix (W t₀)))
    (hLW : HasFrobeniusGradAt (L ∘ gramMatrix) G_W (W t₀)) (hW : HasDerivAt W (-G_W) t₀) :
    G_W = W t₀ * (G + Gᵀ) ∧
      HasDerivAt (fun t ↦ gramMatrix (W t)) (gramFlowRHS (gramMatrix (W t₀)) (G + Gᵀ)) t₀ := by
  have hGW : G_W = W t₀ * (G + Gᵀ) := hLW.unique (hasFrobeniusGradAt_comp_gramMatrix hLM)
  have hsymm : (G + Gᵀ).IsSymm := by
    change (G + Gᵀ)ᵀ = G + Gᵀ; rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  exact ⟨hGW, hasDerivAt_gramMatrix_of_mul_symm hsymm (hGW ▸ hW)⟩
end FrobeniusGradient

/-! ### Explicit ReLU Autoencoder Gradient Kernel -/
section ReluGradientKernel
variable {α n : Type*} [Fintype n]
/-- ReLU autoencoder reconstruction $x'_i = \max((M x)_i + b_i, 0)$. -/
def reluRecon (M : Matrix n n ℝ) (b x : n → ℝ) : n → ℝ := fun i ↦ max ((M *ᵥ x) i + b i) 0
lemma reluRecon_def (M : Matrix n n ℝ) (b x : n → ℝ) :
    reluRecon M b x = fun i ↦ max ((M *ᵥ x) i + b i) 0 := rfl
@[simp, grind =] lemma reluRecon_apply (M : Matrix n n ℝ) (b x : n → ℝ) (i : n) :
    reluRecon M b x i = max ((M *ᵥ x) i + b i) 0 := rfl
/-- Pointwise importance-weighted MSE ReLU reconstruction loss. -/
def pointwiseReluLoss (imp b x : n → ℝ) (M : Matrix n n ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ i : n, imp i * (x i - reluRecon M b x i) ^ 2
lemma pointwiseReluLoss_def (imp b x : n → ℝ) (M : Matrix n n ℝ) :
    pointwiseReluLoss imp b x M = (2 : ℝ)⁻¹ * ∑ i : n, imp i * (x i - reluRecon M b x i) ^ 2 := rfl
/-- Discrete expectation $\sum_{a \in s} p(a)\,\ell(X(a); M)$ of the ReLU autoencoder loss. -/
def discreteReluLoss (s : Finset α) (p : α → ℝ) (X : α → n → ℝ) (imp b : n → ℝ)
    (M : Matrix n n ℝ) : ℝ := ∑ a ∈ s, p a * pointwiseReluLoss imp b (X a) M
lemma discreteReluLoss_def (s : Finset α) (p : α → ℝ) (X : α → n → ℝ) (imp b : n → ℝ)
    (M : Matrix n n ℝ) : discreteReluLoss s p X imp b M =
      ∑ a ∈ s, p a * pointwiseReluLoss imp b (X a) M := rfl
/-- Measure-theoretic expectation $\int \ell(x; M)\,d\mu(x)$ of the ReLU autoencoder loss. -/
def expectedReluLoss (μ : Measure (n → ℝ)) (imp b : n → ℝ) (M : Matrix n n ℝ) : ℝ :=
  ∫ x, pointwiseReluLoss imp b x M ∂μ
lemma expectedReluLoss_def (μ : Measure (n → ℝ)) (imp b : n → ℝ) (M : Matrix n n ℝ) :
    expectedReluLoss μ imp b M = ∫ x, pointwiseReluLoss imp b x M ∂μ := rfl
/-- Effective error vector $\boldsymbol{\delta}_{(x)}$ on active pre-activations. -/
def effectiveError (imp b : n → ℝ) (M : Matrix n n ℝ) (x : n → ℝ) : n → ℝ :=
  fun i ↦ if 0 < (M *ᵥ x) i + b i then imp i * (x i - reluRecon M b x i) else 0
lemma effectiveError_def (imp b : n → ℝ) (M : Matrix n n ℝ) (x : n → ℝ) : effectiveError imp b M x =
    fun i ↦ if 0 < (M *ᵥ x) i + b i then imp i * (x i - reluRecon M b x i) else 0 := rfl
@[simp, grind =] lemma effectiveError_apply (imp b : n → ℝ) (M : Matrix n n ℝ) (x : n → ℝ) (i : n) :
    effectiveError imp b M x i =
      if 0 < (M *ᵥ x) i + b i then imp i * (x i - reluRecon M b x i) else 0 := rfl
/-- Explicit discrete Gram-space gradient $\nabla_M L$. -/
def discreteReluGrad (s : Finset α) (p : α → ℝ) (X : α → n → ℝ) (imp b : n → ℝ)
    (M : Matrix n n ℝ) : Matrix n n ℝ :=
  -∑ a ∈ s, p a • Matrix.vecMulVec (effectiveError imp b M (X a)) (X a)
lemma discreteReluGrad_def (s : Finset α) (p : α → ℝ) (X : α → n → ℝ) (imp b : n → ℝ)
    (M : Matrix n n ℝ) : discreteReluGrad s p X imp b M =
      -∑ a ∈ s, p a • Matrix.vecMulVec (effectiveError imp b M (X a)) (X a) := rfl
@[simp, grind =] lemma discreteReluGrad_apply (s : Finset α) (p : α → ℝ) (X : α → n → ℝ)
    (imp b : n → ℝ) (M : Matrix n n ℝ) (i j : n) : discreteReluGrad s p X imp b M i j =
      -∑ a ∈ s, p a * (effectiveError imp b M (X a) i * X a j) := by
  simp only [discreteReluGrad, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
/-- Explicit symmetrized ReLU gradient kernel $\Phi$. -/
def discreteReluKernel (s : Finset α) (p : α → ℝ) (X : α → n → ℝ) (imp b : n → ℝ)
    (M : Matrix n n ℝ) : Matrix n n ℝ :=
  -∑ a ∈ s, p a • (Matrix.vecMulVec (effectiveError imp b M (X a)) (X a) +
    Matrix.vecMulVec (X a) (effectiveError imp b M (X a)))
lemma discreteReluKernel_def (s : Finset α) (p : α → ℝ) (X : α → n → ℝ) (imp b : n → ℝ)
    (M : Matrix n n ℝ) : discreteReluKernel s p X imp b M =
      -∑ a ∈ s, p a • (Matrix.vecMulVec (effectiveError imp b M (X a)) (X a) +
        Matrix.vecMulVec (X a) (effectiveError imp b M (X a))) := rfl
/-- Entrywise formula $\Phi_{ij} = -\sum_{a \in s} p(a)(\delta_i x_j + x_i \delta_j)$. -/
@[simp, grind =] theorem discreteReluKernel_apply (s : Finset α) (p : α → ℝ) (X : α → n → ℝ)
    (imp b : n → ℝ) (M : Matrix n n ℝ) (i j : n) : discreteReluKernel s p X imp b M i j =
      -∑ a ∈ s, p a * (effectiveError imp b M (X a) i * X a j +
        X a i * effectiveError imp b M (X a) j) := by
  simp only [discreteReluKernel, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
/-- Diagonal feature-benefit formula $\Phi_{ii} = -2 \sum_{a \in s} p(a)\,\delta_i x_i$. -/
theorem discreteReluKernel_diag (s : Finset α) (p : α → ℝ) (X : α → n → ℝ) (imp b : n → ℝ)
    (M : Matrix n n ℝ) (i : n) : discreteReluKernel s p X imp b M i i =
      -2 * ∑ a ∈ s, p a * (effectiveError imp b M (X a) i * X a i) := by
  rw [discreteReluKernel_apply, neg_mul, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Decomposition $\Phi = \nabla_M L + (\nabla_M L)^\top$ of the discrete ReLU gradient kernel. -/
theorem discreteReluKernel_eq_add_transpose (s : Finset α) (p : α → ℝ) (X : α → n → ℝ)
    (imp b : n → ℝ) (M : Matrix n n ℝ) : discreteReluKernel s p X imp b M =
      discreteReluGrad s p X imp b M + (discreteReluGrad s p X imp b M)ᵀ := by
  ext i j; simp only [discreteReluKernel_apply, Matrix.add_apply, Matrix.transpose_apply,
    discreteReluGrad_apply, ← neg_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Symmetrization relation $\Phi = 2\,\mathrm{Sym}(\nabla_M L)$ for the discrete ReLU kernel. -/
theorem discreteReluKernel_eq_two_smul_symmPart (s : Finset α) (p : α → ℝ) (X : α → n → ℝ)
    (imp b : n → ℝ) (M : Matrix n n ℝ) :
    discreteReluKernel s p X imp b M = (2 : ℝ) • symmPart (discreteReluGrad s p X imp b M) := by
  rw [discreteReluKernel_eq_add_transpose, add_transpose_eq_two_smul_symmPart]
/-- The discrete ReLU gradient kernel $\Phi$ is symmetric. -/
theorem isSymm_discreteReluKernel (s : Finset α) (p : α → ℝ) (X : α → n → ℝ)
    (imp b : n → ℝ) (M : Matrix n n ℝ) : (discreteReluKernel s p X imp b M).IsSymm := by
  rw [discreteReluKernel_eq_two_smul_symmPart]
  change ((2 : ℝ) • symmPart _)ᵀ = _; rw [Matrix.transpose_smul, transpose_symmPart]
private lemma hasDerivAt_relu_sq_term {I₀ : ℝ} (x₀ : ℝ) {u₀ : ℝ} (h : I₀ ≠ 0 → u₀ ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (2 : ℝ)⁻¹ * (I₀ * (x₀ - max u 0) ^ 2))
      (-(if 0 < u₀ then I₀ * (x₀ - max u₀ 0) else 0)) u₀ := by
  by_cases hI : I₀ = 0
  · subst hI; simpa using hasDerivAt_const u₀ (0 : ℝ)
  · rcases lt_trichotomy 0 u₀ with hpos | rfl | hneg
    · have hev : (fun u : ℝ ↦ (2 : ℝ)⁻¹ * (I₀ * (x₀ - max u 0) ^ 2)) =ᶠ[𝓝 u₀]
          fun u : ℝ ↦ (2 : ℝ)⁻¹ * (I₀ * (x₀ - u) ^ 2) := by
        filter_upwards [lt_mem_nhds hpos] with u hu; rw [max_eq_left hu.le]
      have hd : HasDerivAt (fun u : ℝ ↦ (2 : ℝ)⁻¹ * (I₀ * (x₀ - u) ^ 2))
          (-(I₀ * (x₀ - u₀))) u₀ := by
        convert ((((hasDerivAt_const u₀ x₀).fun_sub (hasDerivAt_id' u₀)).fun_pow 2).const_mul
          I₀).const_mul (2 : ℝ)⁻¹ using 1; ring
      simpa [hpos, max_eq_left hpos.le] using hd.congr_of_eventuallyEq hev
    · exact absurd rfl (h hI)
    · have hev : (fun u : ℝ ↦ (2 : ℝ)⁻¹ * (I₀ * (x₀ - max u 0) ^ 2)) =ᶠ[𝓝 u₀]
          fun _ : ℝ ↦ (2 : ℝ)⁻¹ * (I₀ * (x₀ - 0) ^ 2) := by
        filter_upwards [gt_mem_nhds hneg] with u hu; rw [max_eq_right hu.le]
      simpa [not_lt.mpr hneg.le] using
        (hasDerivAt_const u₀ ((2 : ℝ)⁻¹ * (I₀ * (x₀ - 0) ^ 2))).congr_of_eventuallyEq hev
/-- Frobenius gradient of `pointwiseReluLoss` away from zero pre-activations. -/
theorem hasFrobeniusGradAt_pointwiseReluLoss {imp b x : n → ℝ} {M : Matrix n n ℝ}
    (hact : ∀ i : n, imp i ≠ 0 → (M *ᵥ x) i + b i ≠ 0) :
    HasFrobeniusGradAt (pointwiseReluLoss imp b x)
      (-Matrix.vecMulVec (effectiveError imp b M x) x) M := by
  classical
  let rowMat : n → Matrix n n ℝ := fun i ↦ Matrix.of fun r c ↦ if r = i then x c else 0
  have hinner (i : n) (N : Matrix n n ℝ) : frobeniusInnerCLM (rowMat i) N = (N *ᵥ x) i := by
    rw [frobeniusInnerCLM_apply, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_eq_single i
      (fun r _ hri ↦ by simp [rowMat, hri]) fun hi ↦ absurd (Finset.mem_univ i) hi]
    simp [rowMat, Matrix.mulVec, dotProduct, mul_comm]
  have hterm (i : n) : HasFrobeniusGradAt
      (fun N : Matrix n n ℝ ↦ (2 : ℝ)⁻¹ * (imp i * (x i - reluRecon N b x i) ^ 2))
      ((-effectiveError imp b M x i) • rowMat i) M := by
    have hu : HasFDerivAt (fun N : Matrix n n ℝ ↦ (N *ᵥ x) i + b i)
        (frobeniusInnerCLM (rowMat i)) M := by
      simp_rw [← hinner i]; exact (frobeniusInnerCLM (rowMat i)).hasFDerivAt.add_const (b i)
    refine ((hasDerivAt_relu_sq_term (x i) (hact i)).comp_hasFDerivAt M hu).congr_fderiv ?_
    ext N
    change (-(if 0 < (M *ᵥ x) i + b i then imp i * (x i - max ((M *ᵥ x) i + b i) 0) else 0)) *
        ⟪rowMat i, N⟫_ℝ = ⟪(-effectiveError imp b M x i) • rowMat i, N⟫_ℝ
    rw [Matrix.frobenius_inner_smul_left, conj_trivial, effectiveError_apply, reluRecon_apply]
  have hsum := hasFrobeniusGradAt_sum Finset.univ fun i _ ↦ hterm i
  have hfn : pointwiseReluLoss imp b x = fun N ↦
      ∑ i : n, (2 : ℝ)⁻¹ * (imp i * (x i - reluRecon N b x i) ^ 2) :=
    funext fun _ ↦ by rw [pointwiseReluLoss_def, Finset.mul_sum]
  have hmat : ∑ i : n, (-effectiveError imp b M x i) • rowMat i =
      -Matrix.vecMulVec (effectiveError imp b M x) x := by
    ext r c; rw [Matrix.sum_apply, Finset.sum_eq_single r
      (fun i _ hir ↦ by simp [rowMat, Ne.symm hir]) fun hr ↦ absurd (Finset.mem_univ r) hr]
    simp [rowMat, Matrix.vecMulVec_apply]
  rwa [← hfn, hmat] at hsum
/-- **Lemma**: away from ReLU kinks on active samples/features,
`discreteReluGrad` is the exact Frobenius gradient of `discreteReluLoss`. -/
theorem hasFrobeniusGradAt_discreteReluLoss {s : Finset α} {p : α → ℝ} {X : α → n → ℝ}
    {imp b : n → ℝ} {M : Matrix n n ℝ}
    (hact : ∀ a ∈ s, ∀ i : n, p a ≠ 0 → imp i ≠ 0 → (M *ᵥ X a) i + b i ≠ 0) :
    HasFrobeniusGradAt (discreteReluLoss s p X imp b) (discreteReluGrad s p X imp b M) M := by
  have hterm : ∀ a ∈ s, HasFrobeniusGradAt (fun N ↦ p a * pointwiseReluLoss imp b (X a) N)
      (-(p a • Matrix.vecMulVec (effectiveError imp b M (X a)) (X a))) M := fun a ha ↦ by
    by_cases hpa : p a = 0
    · simpa [HasFrobeniusGradAt, hpa] using hasFDerivAt_const (0 : ℝ) M
    · refine (((hasFrobeniusGradAt_pointwiseReluLoss fun i hi ↦
          hact a ha i hpa hi).hasFDerivAt).const_mul (p a)).congr_fderiv ?_
      ext N; change p a * ⟪-Matrix.vecMulVec (effectiveError imp b M (X a)) (X a), N⟫_ℝ =
        ⟪-(p a • Matrix.vecMulVec (effectiveError imp b M (X a)) (X a)), N⟫_ℝ
      rw [← smul_neg, Matrix.frobenius_inner_smul_left, conj_trivial]
  have hsum := hasFrobeniusGradAt_sum s hterm
  rwa [Finset.sum_neg_distrib, ← discreteReluGrad_def] at hsum
end ReluGradientKernel
/-! ### Association Scheme and Orbital ODE Reduction -/
section SchemeODEReduction
private lemma gramFlow_coeff_ode_of_linearIndependent {n κ : Type*} [Fintype n] [Fintype κ]
    {B : κ → Matrix n n ℝ} (hli : LinearIndependent ℝ B) {c : κ → κ → κ → ℝ}
    (hmul : ∀ r s : κ, B r * B s = ∑ u : κ, c r s u • B u) {θ : κ → ℝ → ℝ} {dθ : κ → ℝ}
    (φ : κ → ℝ) {t₀ : ℝ} (hθ : ∀ r : κ, HasDerivAt (θ r) (dθ r) t₀) :
    HasDerivAt (fun t ↦ ∑ r : κ, θ r t • B r)
      (gramFlowRHS (∑ r : κ, θ r t₀ • B r) (∑ s : κ, φ s • B s)) t₀ ↔
      ∀ u : κ, dθ u = -∑ r : κ, ∑ s : κ, θ r t₀ * φ s * (c r s u + c s r u) := by
  have hM_deriv : HasDerivAt (fun t ↦ ∑ r : κ, θ r t • B r) (∑ u : κ, dθ u • B u) t₀ := by
    rw [hasDerivAt_matrix_iff]; intro i j; simp only [Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]; exact HasDerivAt.fun_sum fun r _ ↦ (hθ r).mul_const (B r i j)
  have hprod (α β : κ → ℝ) : (∑ r : κ, α r • B r) * (∑ s : κ, β s • B s) =
      ∑ u : κ, (∑ r : κ, ∑ s : κ, α r * β s * c r s u) • B u := by
    have hexp : (∑ r : κ, α r • B r) * (∑ s : κ, β s • B s) =
        ∑ r : κ, ∑ s : κ, ∑ u : κ, (α r * β s * c r s u) • B u := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, mul_assoc]
    rw [hexp]; trans ∑ r : κ, ∑ u : κ, ∑ s : κ, (α r * β s * c r s u) • B u
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul.symm
  have hRHS : gramFlowRHS (∑ r : κ, θ r t₀ • B r) (∑ s : κ, φ s • B s) =
      ∑ u : κ, (-∑ r : κ, ∑ s : κ, θ r t₀ * φ s * (c r s u + c s r u)) • B u := by
    rw [gramFlowRHS_def, hprod (fun r ↦ θ r t₀) φ, hprod φ (fun s ↦ θ s t₀),
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [← add_smul, ← neg_smul]; congr 1
    rw [Finset.sum_comm (f := fun r s ↦ φ r * θ s t₀ * c r s u), ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨fun hflow u ↦ ?_, fun hcoeff ↦ ?_⟩
  · have heq := hM_deriv.unique hflow; rw [hRHS] at heq
    have hzero : ∑ v : κ,
        (dθ v - (-∑ r : κ, ∑ s : κ, θ r t₀ * φ s * (c r s v + c s r v))) • B v = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, heq, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hzero u)
  · exact (hRHS.trans (Finset.sum_congr rfl fun u _ ↦ by rw [← hcoeff u])).symm ▸ hM_deriv
/-- **Orbital Coefficient ODE**: on $\mathcal{A}_\Gamma$,
$\dot{M}=-\{M,\Phi_0\}$ iff $\dot{\theta}_u=-\sum_{r,s}\theta_r\varphi_s(c_{rs}^u+c_{sr}^u)$. -/
theorem orbital_gramFlow_coeff_ode {n : Type*} [Fintype n] (Γ : Subgroup (Equiv.Perm n))
    {θ : Orbital Γ → ℝ → ℝ} {dθ φ : Orbital Γ → ℝ} {t₀ : ℝ}
    (hθ : ∀ r : Orbital Γ, HasDerivAt (θ r) (dθ r) t₀) :
    let M : ℝ → Matrix n n ℝ := fun t ↦ ∑ r : Orbital Γ, θ r t • orbitalMatrix Γ r
    let Φ₀ : Matrix n n ℝ := ∑ s : Orbital Γ, φ s • orbitalMatrix Γ s
    HasDerivAt M (gramFlowRHS (M t₀) Φ₀) t₀ ↔
      ∀ u : Orbital Γ, dθ u = -∑ r : Orbital Γ, ∑ s : Orbital Γ,
        θ r t₀ * φ s * ((orbitalIntersectionNumber Γ r s u : ℝ) +
          (orbitalIntersectionNumber Γ s r u : ℝ)) :=
  gramFlow_coeff_ode_of_linearIndependent (linearIndependent_orbitalMatrix Γ)
    (orbitalMatrix_mul_eq_sum Γ) φ hθ
/-- **Association-Scheme Coefficient ODE**: for any real symmetric association scheme `A`,
$\dot{M} = -\{M, \Phi_0\}$ iff $\dot{\theta}_u = -2\sum_{r,s}\theta_r\varphi_s p_{rs}^u$. -/
theorem scheme_gramFlow_coeff_ode {n I : Type*} [Fintype n] [DecidableEq n] [Fintype I]
    {i₀ : I} {A : I → Matrix n n ℝ} (hA : IsRealSymmAssociationScheme i₀ A)
    {θ : I → ℝ → ℝ} {dθ φ : I → ℝ} {t₀ : ℝ} (hθ : ∀ r : I, HasDerivAt (θ r) (dθ r) t₀) :
    let M : ℝ → Matrix n n ℝ := fun t ↦ ∑ r : I, θ r t • A r
    let Φ₀ : Matrix n n ℝ := ∑ s : I, φ s • A s
    let Aℂ : I → Matrix n n ℂ := fun k ↦ (A k).map Complex.ofRealHom
    HasDerivAt M (gramFlowRHS (M t₀) Φ₀) t₀ ↔
      ∀ u : I, dθ u = -2 * ∑ r : I, ∑ s : I,
        θ r t₀ * φ s * (AssociationScheme.intersectionNumber Aℂ r s u : ℝ) := by
  intro M Φ₀ Aℂ
  have hli : LinearIndependent ℝ A := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    have hgℂ : ∑ k : I, (g k : ℂ) • Aℂ k = 0 := Matrix.ext fun x y ↦ by
      simpa [Aℂ, Matrix.sum_apply] using
        congrArg (Complex.ofRealHom : ℝ →+* ℂ) (congrFun (congrFun hg x) y)
    exact Complex.ofReal_eq_zero.mp
      (Fintype.linearIndependent_iff.mp hA.toComplex.1.linearIndependent _ hgℂ i)
  have hmul (r s : I) :
      A r * A s = ∑ u : I, (AssociationScheme.intersectionNumber Aℂ r s u : ℝ) • A u :=
    Matrix.ext fun x y ↦ by
      have hxy := congrFun (congrFun (hA.toComplex.1.mul_eq_sum_intersectionNumber r s) x) y
      simpa [Aℂ, Matrix.mul_apply, Matrix.sum_apply, Complex.re_sum] using congrArg Complex.re hxy
  refine (gramFlow_coeff_ode_of_linearIndependent hli hmul φ hθ).trans (forall_congr' fun u ↦ ?_)
  suffices hrhs : (-∑ r : I, ∑ s : I, θ r t₀ * φ s *
        ((AssociationScheme.intersectionNumber Aℂ r s u : ℝ) +
          (AssociationScheme.intersectionNumber Aℂ s r u : ℝ))) =
      -2 * ∑ r : I, ∑ s : I,
        θ r t₀ * φ s * (AssociationScheme.intersectionNumber Aℂ r s u : ℝ) by rw [hrhs]
  rw [neg_mul, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hA.toComplex.isCommAssociationScheme.intersectionNumber_comm s _ u]; ring
end SchemeODEReduction
/-! ### Gradient Equivariance, $\mathcal{A}_\Gamma$-Membership, and Gronwall Block Closure -/
section EquivarianceAndClosure
variable {n : Type*} [Fintype n] [DecidableEq n]
private def conjPermMatCLM (γ : Equiv.Perm n) : Matrix n n ℝ →L[ℝ] Matrix n n ℝ where
  toFun X := permMat γ * X * (permMat γ)ᵀ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' a X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  cont := continuous_pi fun _ ↦ continuous_pi fun _ ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
private lemma conj_permMat_mul (γ : Equiv.Perm n) (A B : Matrix n n ℝ) :
    permMat γ * (A * B) * (permMat γ)ᵀ =
      (permMat γ * A * (permMat γ)ᵀ) * (permMat γ * B * (permMat γ)ᵀ) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (permMat γ)ᵀ (permMat γ), transpose_mul_permMat, Matrix.one_mul]
private lemma conj_permMat_inv_cancel (γ : Equiv.Perm n) (X : Matrix n n ℝ) :
    permMat γ⁻¹ * (permMat γ * X * (permMat γ)ᵀ) * (permMat γ⁻¹)ᵀ = X := by
  rw [permMat_inv, Matrix.transpose_transpose]
  calc (permMat γ)ᵀ * (permMat γ * X * (permMat γ)ᵀ) * permMat γ
      = ((permMat γ)ᵀ * permMat γ) * X * ((permMat γ)ᵀ * permMat γ) := by
          simp only [Matrix.mul_assoc]
    _ = X := by rw [transpose_mul_permMat, Matrix.one_mul, Matrix.mul_one]
/-- Conjugation invariance of `L` transports gradients by $P_\gamma (\cdot) P_\gamma^\top$. -/
theorem hasFrobeniusGradAt_conj_permMat {L : Matrix n n ℝ → ℝ} {G M : Matrix n n ℝ}
    {γ : Equiv.Perm n} (hinv : ∀ X, L (permMat γ * X * (permMat γ)ᵀ) = L X)
    (hG : HasFrobeniusGradAt L G M) :
    HasFrobeniusGradAt L (permMat γ * G * (permMat γ)ᵀ) (permMat γ * M * (permMat γ)ᵀ) := by
  let Ψinv := conjPermMatCLM γ⁻¹
  have hΨM : Ψinv (permMat γ * M * (permMat γ)ᵀ) = M := conj_permMat_inv_cancel γ M
  have hL_eq : L ∘ Ψinv = L := funext fun X ↦ by
    change L (permMat γ⁻¹ * X * (permMat γ⁻¹)ᵀ) = L X
    have hc := conj_permMat_inv_cancel γ⁻¹ X; rw [inv_inv] at hc; rw [← hinv _, hc]
  have hcomp := (hΨM ▸ hG.hasFDerivAt).comp (permMat γ * M * (permMat γ)ᵀ) Ψinv.hasFDerivAt
  rw [hL_eq] at hcomp; refine hcomp.congr_fderiv ?_
  ext H; change ⟪G, permMat γ⁻¹ * H * (permMat γ⁻¹)ᵀ⟫_ℝ = ⟪permMat γ * G * (permMat γ)ᵀ, H⟫_ℝ
  rw [frobenius_inner_conj_permMat γ⁻¹ G H, permMat_inv, Matrix.transpose_transpose]
/-- **Lemma**: $\Gamma$-equivariance of $\nabla L$. -/
theorem frobeniusGrad_conj_permMat {L : Matrix n n ℝ → ℝ} {G₁ G₂ M : Matrix n n ℝ}
    {γ : Equiv.Perm n} (hinv : ∀ X, L (permMat γ * X * (permMat γ)ᵀ) = L X)
    (hG₁ : HasFrobeniusGradAt L G₁ M)
    (hG₂ : HasFrobeniusGradAt L G₂ (permMat γ * M * (permMat γ)ᵀ)) :
    G₂ = permMat γ * G₁ * (permMat γ)ᵀ := hG₂.unique (hasFrobeniusGradAt_conj_permMat hinv hG₁)
/-- **$\mathcal{A}_\Gamma$-Membership of the (Symmetrized) Gradient**. -/
theorem frobeniusGrad_mem_orbitCentralizer {Γ : Subgroup (Equiv.Perm n)} {L : Matrix n n ℝ → ℝ}
    {G M : Matrix n n ℝ} (hinv : ∀ γ ∈ Γ, ∀ X, L (permMat γ * X * (permMat γ)ᵀ) = L X)
    (hM : M ∈ orbitCentralizer Γ) (hG : HasFrobeniusGradAt L G M) :
    G ∈ orbitCentralizer Γ ∧ symmPart G ∈ orbitCentralizer Γ ∧ G + Gᵀ ∈ orbitCentralizer Γ := by
  have hG_mem : G ∈ orbitCentralizer Γ := mem_orbitCentralizer_iff.mpr fun γ hγ ↦ by
    have hMγ : permMat γ * M * (permMat γ)ᵀ = M := mem_orbitCentralizer_iff.mp hM γ hγ
    exact (frobeniusGrad_conj_permMat (hinv γ hγ) hG (hMγ.symm ▸ hG)).symm
  exact ⟨hG_mem, symmPart_mem_orbitCentralizer hG_mem,
    (orbitCentralizer Γ).add_mem hG_mem (transpose_mem_orbitCentralizer hG_mem)⟩
/-- **Invariant-Block Closure**: $\mathcal{A}_\Gamma$ is forward-invariant under Gram flow. -/
theorem orbitCentralizer_invariant_of_gramFlow {Γ : Subgroup (Equiv.Perm n)}
    {M Φ : ℝ → Matrix n n ℝ} {t₀ : ℝ} (hΦ_cont : ContinuousOn Φ (Set.Ici t₀))
    (hΦ_mem : ∀ t ≥ t₀, Φ t ∈ orbitCentralizer Γ)
    (hderiv : ∀ t ≥ t₀, HasDerivWithinAt M (gramFlowRHS (M t) (Φ t)) (Set.Ici t₀) t)
    (hM₀ : M t₀ ∈ orbitCentralizer Γ) : ∀ t ≥ t₀, M t ∈ orbitCentralizer Γ := by
  intro T hT; rw [mem_orbitCentralizer_iff]; intro γ hγ
  let Ψ := conjPermMatCLM γ; let D : ℝ → Matrix n n ℝ := fun t ↦ Ψ (M t) - M t
  have hM_cont : ContinuousOn M (Set.Icc t₀ T) :=
    ContinuousOn.mono (fun t ht ↦ (hderiv t ht).continuousWithinAt) Set.Icc_subset_Ici_self
  have hD_cont : ContinuousOn D (Set.Icc t₀ T) :=
    (Ψ.continuous.comp_continuousOn hM_cont).sub hM_cont
  have hD₀ : D t₀ = 0 := sub_eq_zero.mpr (mem_orbitCentralizer_iff.mp hM₀ γ hγ)
  have hD_deriv : ∀ t ∈ Set.Ico t₀ T,
      HasDerivWithinAt D (gramFlowRHS (D t) (Φ t)) (Set.Ici t) t := fun t ht ↦ by
    have hMt := (hderiv t ht.1).mono (Set.Ici_subset_Ici.mpr ht.1)
    have hΨMt := Ψ.hasFDerivAt.comp_hasDerivWithinAt t hMt
    have hΦγ := mem_orbitCentralizer_iff.mp (hΦ_mem t ht.1) γ hγ
    have hrhs : Ψ (gramFlowRHS (M t) (Φ t)) - gramFlowRHS (M t) (Φ t) =
        gramFlowRHS (D t) (Φ t) := by
      change permMat γ * gramFlowRHS (M t) (Φ t) * (permMat γ)ᵀ - gramFlowRHS (M t) (Φ t) =
        gramFlowRHS (permMat γ * M t * (permMat γ)ᵀ - M t) (Φ t)
      rw [gramFlowRHS_def, gramFlowRHS_def]; simp only [Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, conj_permMat_mul, hΦγ]; abel
    exact hrhs ▸ hΨMt.sub hMt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hΦ_cont.mono Set.Icc_subset_Ici_self)
  let B : ℝ := max C 0
  have hbound : ∀ t ∈ Set.Ico t₀ T, ‖gramFlowRHS (D t) (Φ t)‖ ≤ (2 * B) * ‖D t‖ + 0 := fun t ht ↦ by
    have hΦB : ‖Φ t‖ ≤ B := (hC t ⟨ht.1, ht.2.le⟩).trans (le_max_left C 0)
    rw [gramFlowRHS_def, norm_neg, add_zero]
    calc ‖D t * Φ t + Φ t * D t‖ ≤ ‖D t * Φ t‖ + ‖Φ t * D t‖ := norm_add_le _ _
      _ ≤ ‖D t‖ * ‖Φ t‖ + ‖Φ t‖ * ‖D t‖ :=
          add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
      _ ≤ ‖D t‖ * B + B * ‖D t‖ := add_le_add (mul_le_mul_of_nonneg_left hΦB (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hΦB (norm_nonneg _))
      _ = 2 * B * ‖D t‖ := by ring
  have hle := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) hD_cont hD_deriv
    (by simp [hD₀]) hbound T ⟨hT, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
/-- `HasDerivAt` specialization of `orbitCentralizer_invariant_of_gramFlow`. -/
theorem orbitCentralizer_invariant_of_hasDerivAt_gramFlow {Γ : Subgroup (Equiv.Perm n)}
    {M Φ : ℝ → Matrix n n ℝ} {t₀ : ℝ} (hΦ_cont : ContinuousOn Φ (Set.Ici t₀))
    (hΦ_mem : ∀ t ≥ t₀, Φ t ∈ orbitCentralizer Γ)
    (hderiv : ∀ t ≥ t₀, HasDerivAt M (gramFlowRHS (M t) (Φ t)) t)
    (hM₀ : M t₀ ∈ orbitCentralizer Γ) : ∀ t ≥ t₀, M t ∈ orbitCentralizer Γ :=
  orbitCentralizer_invariant_of_gramFlow hΦ_cont hΦ_mem
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hM₀
end EquivarianceAndClosure
/-! ### Stability of Capacity Saturation (Corollary 10) -/
section CapacitySaturationStability
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- **Corollary 10(a)**: if $[E_\mu, \Phi] = 0$ for all $\mu$, then $\dot{E}_\lambda = 0$ and
$\dot{q}_{i,\lambda} = 0$. -/
theorem commute_spectralProj_imp_zero_drift {M : ℝ → Matrix n n ℝ} {Φ : Matrix n n ℝ}
    {t₀ lam δ : ℝ} (hM_herm : ∀ t, (M t).IsHermitian)
    (hM_deriv : HasDerivAt M (gramFlowRHS (M t₀) Φ) t₀) (hδ : 0 < δ)
    (hgap : ∀ μ ∈ eigenvalueFinset (M t₀), μ ≠ lam → 2 * δ < |μ - lam|)
    (hcomm : ∀ μ ∈ eigenvalueFinset (M t₀), Commute (spectralProj (M t₀) μ) Φ) :
    HasDerivAt (fun t ↦ groupSpectralProj (M t) lam δ) 0 t₀ ∧
      ∀ i : n, HasDerivAt (groupSpectralMass M lam δ i) 0 t₀ := by
  have hproj : HasDerivAt (fun t ↦ groupSpectralProj (M t) lam δ) 0 t₀ := by
    refine (hasDerivAt_groupSpectralProj_gramFlow hM_herm
      (by rwa [← gramFlowRHS_def]) hδ hgap).congr_deriv (Finset.sum_eq_zero fun μ hμ ↦ ?_)
    obtain ⟨hμ_ne, hμ_mem⟩ := Finset.mem_erase.mp hμ
    have hc : spectralProj (M t₀) μ * Φ = Φ * spectralProj (M t₀) μ := hcomm μ hμ_mem
    have h1 : spectralProj (M t₀) lam * Φ * spectralProj (M t₀) μ = 0 := by
      rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, spectralProj_mul_of_ne (M t₀) hμ_ne.symm,
        Matrix.zero_mul]
    have h2 : spectralProj (M t₀) μ * Φ * spectralProj (M t₀) lam = 0 := by
      rw [hc, Matrix.mul_assoc, spectralProj_mul_of_ne (M t₀) hμ_ne, Matrix.mul_zero]
    rw [h1, h2, add_zero, smul_zero]
  exact ⟨hproj, fun i ↦ by
    rw [show groupSpectralMass M lam δ i = fun t ↦ groupSpectralProj (M t) lam δ i i from
      funext fun t ↦ groupSpectralMass_def M lam δ i t]
    simpa using hasDerivAt_matrix_iff.mp hproj i i⟩
/-- Spectral projectors of symmetric $M \in \mathcal{A}_\Gamma$ belong to $\mathcal{A}_\Gamma$. -/
theorem spectralProj_mem_orbitCentralizer {Γ : Subgroup (Equiv.Perm n)} {M : Matrix n n ℝ}
    (hM_herm : M.IsHermitian) (hM : M ∈ orbitCentralizer Γ) (μ : ℝ) :
    spectralProj M μ ∈ orbitCentralizer Γ := by
  by_cases hμ : μ ∈ eigenvalueFinset M
  · rw [spectralProj_eq_aeval_lagrangeBasis hM_herm hμ]
    refine Polynomial.induction_on' (Lagrange.basis (eigenvalueFinset M) id μ)
      (fun p q hp hq ↦ by rw [map_add]; exact (orbitCentralizer Γ).add_mem hp hq) fun k a ↦ ?_
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact Subalgebra.smul_mem _ ((orbitCentralizer Γ).pow_mem hM k) a
  · rw [spectralProj_eq_zero_of_notMem hμ]; exact (orbitCentralizer Γ).zero_mem
/-- **Corollary 10(b)**: commutative $\mathcal{A}_\Gamma$ implies $[E_\mu, \Phi] = 0$. -/
theorem commute_spectralProj_of_comm_orbitCentralizer {Γ : Subgroup (Equiv.Perm n)}
    {M Φ : Matrix n n ℝ} (hM_herm : M.IsHermitian) (hM : M ∈ orbitCentralizer Γ)
    (hΦ : Φ ∈ orbitCentralizer Γ)
    (hcomm : ∀ X ∈ orbitCentralizer Γ, ∀ Y ∈ orbitCentralizer Γ, Commute X Y) :
    Commute M Φ ∧ ∀ μ : ℝ, Commute (spectralProj M μ) Φ :=
  ⟨hcomm M hM Φ hΦ, fun μ ↦ hcomm (spectralProj M μ)
    (spectralProj_mem_orbitCentralizer hM_herm hM μ) Φ hΦ⟩
/-- Pointwise $\Gamma$-covariance of `pointwiseReluLoss` under uniform importance and bias. -/
theorem pointwiseReluLoss_conj_permMat {I₀ : ℝ} {b : n → ℝ} {γ : Equiv.Perm n}
    (hb : ∀ i : n, b (γ i) = b i) (x : n → ℝ) (M : Matrix n n ℝ) :
    pointwiseReluLoss (fun _ ↦ I₀) b x (permMat γ * M * (permMat γ)ᵀ) =
      pointwiseReluLoss (fun _ ↦ I₀) b (fun j ↦ x (γ j)) M := by
  have hrecon (i : n) : reluRecon (permMat γ * M * (permMat γ)ᵀ) b x i =
      reluRecon M b (fun j ↦ x (γ j)) (γ⁻¹ i) := by
    have hmul : ((permMat γ * M * (permMat γ)ᵀ) *ᵥ x) i = (M *ᵥ fun j ↦ x (γ j)) (γ⁻¹ i) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, permMat_mulVec, ← Matrix.mulVec_mulVec]
      congr 1; ext j; rw [← permMat_inv, permMat_mulVec, inv_inv]
    rw [reluRecon_apply, reluRecon_apply, hmul, show b i = b (γ⁻¹ i) by simpa using hb (γ⁻¹ i)]
  rw [pointwiseReluLoss_def, pointwiseReluLoss_def]; congr 1; simp_rw [hrecon]
  conv_lhs => arg 2; ext i; rw [show x i = x (γ (γ⁻¹ i)) by simp]
  exact Equiv.sum_comp γ⁻¹ fun k ↦ I₀ * (x (γ k) - reluRecon M b (fun j ↦ x (γ j)) k) ^ 2
/-- Discrete $\Gamma$-conjugation invariance of `discreteReluLoss`. -/
theorem discreteReluLoss_conj_permMat {α : Type*} {Γ : Subgroup (Equiv.Perm n)}
    {s : Finset α} {p : α → ℝ} {X : α → n → ℝ} {I₀ : ℝ} {b : n → ℝ}
    (hb : ∀ γ ∈ Γ, ∀ i : n, b (γ i) = b i)
    (hX : ∀ γ ∈ Γ, ∃ σ : Equiv.Perm α, (∀ a, σ a ∈ s ↔ a ∈ s) ∧
      (∀ a ∈ s, p (σ a) = p a) ∧ (∀ a ∈ s, ∀ j : n, X (σ a) j = X a (γ j)))
    {γ : Equiv.Perm n} (hγ : γ ∈ Γ) (M : Matrix n n ℝ) :
    discreteReluLoss s p X (fun _ ↦ I₀) b (permMat γ * M * (permMat γ)ᵀ) =
      discreteReluLoss s p X (fun _ ↦ I₀) b M := by
  obtain ⟨σ, hs, hp, hXσ⟩ := hX γ hγ; rw [discreteReluLoss_def, discreteReluLoss_def]
  refine Finset.sum_bij (fun a _ ↦ σ a) (fun a ha ↦ (hs a).mpr ha) (fun _ _ _ _ h ↦ σ.injective h)
    (fun a ha ↦ ⟨σ.symm a, (hs _).mp (by simpa using ha), σ.apply_symm_apply a⟩) fun a ha ↦ ?_
  rw [hp a ha, pointwiseReluLoss_conj_permMat (hb γ hγ) (X a) M,
    show (fun j ↦ X a (γ j)) = X (σ a) from funext fun j ↦ (hXσ a ha j).symm]
/-- Measure-theoretic $\Gamma$-conjugation invariance of `expectedReluLoss`. -/
theorem expectedReluLoss_conj_permMat {Γ : Subgroup (Equiv.Perm n)} {μ : Measure (n → ℝ)}
    {I₀ : ℝ} {b : n → ℝ} (hb : ∀ γ ∈ Γ, ∀ i : n, b (γ i) = b i)
    (hμ : ∀ γ ∈ Γ, Measure.map (fun x i ↦ x (γ⁻¹ i)) μ = μ)
    {γ : Equiv.Perm n} (hγ : γ ∈ Γ) (M : Matrix n n ℝ) :
    expectedReluLoss μ (fun _ ↦ I₀) b (permMat γ * M * (permMat γ)ᵀ) =
      expectedReluLoss μ (fun _ ↦ I₀) b M := by
  let T : (n → ℝ) → (n → ℝ) := fun x j ↦ x (γ j)
  have hT_meas : Measurable T := Measurable.of_eval fun j ↦ measurable_pi_apply (γ j)
  have hmap : Measure.map T μ = μ := by simpa [T] using hμ γ⁻¹ (Γ.inv_mem hγ)
  have hf_cont : Continuous fun x : n → ℝ ↦ pointwiseReluLoss (fun _ ↦ I₀) b x M := by
    simp only [pointwiseReluLoss_def, reluRecon_apply, Matrix.mulVec, dotProduct]; fun_prop
  rw [expectedReluLoss_def, expectedReluLoss_def]
  simp_rw [pointwiseReluLoss_conj_permMat (hb γ hγ) _ M]
  have hint := MeasureTheory.integral_map (μ := μ) (φ := T)
    (f := fun y ↦ pointwiseReluLoss (fun _ ↦ I₀) b y M)
    hT_meas.aemeasurable (hmap.symm ▸ hf_cont.aestronglyMeasurable)
  rw [hmap] at hint; exact hint.symm
end CapacitySaturationStability
/-! ### Erratum 3 Counterexample to Unqualified Tight-Frame Commutation in Corollary 10 -/
section TightFrameCounterexample
/-- Unit-column $1 \times 3$ tight frame $W = [1, 1, -1] \in \mathbb{R}^{1 \times 3}$ ($A = 3$). -/
def counterexampleTightFrameW : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 1, -1]]
lemma counterexampleTightFrameW_def : counterexampleTightFrameW = Matrix.of ![![1, 1, -1]] := rfl
/-- Exact expected ReLU gradient kernel on $\mathrm{Unif}(0, 1)^3$ at $S = 0, I_i = 1, b_i = 0$. -/
def unifCubeReluKernel (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ -∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1,
    (effectiveError (fun _ ↦ 1) 0 M ![x₀, x₁, x₂] i * (![x₀, x₁, x₂] : Fin 3 → ℝ) j +
      (![x₀, x₁, x₂] : Fin 3 → ℝ) i * effectiveError (fun _ ↦ 1) 0 M ![x₀, x₁, x₂] j)
lemma unifCubeReluKernel_def (M : Matrix (Fin 3) (Fin 3) ℝ) : unifCubeReluKernel M =
    Matrix.of fun i j ↦ -∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1,
      (effectiveError (fun _ ↦ 1) 0 M ![x₀, x₁, x₂] i * (![x₀, x₁, x₂] : Fin 3 → ℝ) j +
        (![x₀, x₁, x₂] : Fin 3 → ℝ) i * effectiveError (fun _ ↦ 1) 0 M ![x₀, x₁, x₂] j) := rfl
@[simp, grind =] lemma unifCubeReluKernel_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    unifCubeReluKernel M i j = -∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1,
      (effectiveError (fun _ ↦ 1) 0 M ![x₀, x₁, x₂] i * (![x₀, x₁, x₂] : Fin 3 → ℝ) j +
        (![x₀, x₁, x₂] : Fin 3 → ℝ) i * effectiveError (fun _ ↦ 1) 0 M ![x₀, x₁, x₂] j) := rfl
private lemma integral_poly4_eq {f : ℝ → ℝ} (c₀ c₁ c₂ c₃ c₄ a b : ℝ)
    (hf : ∀ x, f x = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4) : (∫ x in a..b, f x) =
      (c₀ * b + c₁ / 2 * b ^ 2 + c₂ / 3 * b ^ 3 + c₃ / 4 * b ^ 4 + c₄ / 5 * b ^ 5) -
      (c₀ * a + c₁ / 2 * a ^ 2 + c₂ / 3 * a ^ 3 + c₃ / 4 * a ^ 4 + c₄ / 5 * a ^ 5) := by
  rw [intervalIntegral.integral_congr fun x _ ↦ hf x]
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun x ↦ c₀ * x + c₁ / 2 * x ^ 2 + c₂ / 3 * x ^ 3 + c₃ / 4 * x ^ 4 +
        c₄ / 5 * x ^ 5) (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4) x := fun x _ ↦ by
    have h1 := hasDerivAt_id' x
    exact (((((h1.const_mul c₀).fun_add ((h1.fun_pow 2).const_mul (c₁ / 2))).fun_add
      ((h1.fun_pow 3).const_mul (c₂ / 3))).fun_add ((h1.fun_pow 4).const_mul (c₃ / 4))).fun_add
      ((h1.fun_pow 5).const_mul (c₄ / 5))).congr_deriv (by ring)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable a b)
private abbrev Cont2 (p : ℝ → ℝ → ℝ) : Prop := Continuous fun z : ℝ × ℝ ↦ p z.1 z.2
private def quadSplitLow (p₀ p₁ p₂ q₀ q₁ q₂ : ℝ → ℝ → ℝ) (x₀ x₁ : ℝ) : ℝ :=
  (p₀ x₀ x₁ * (x₀ + x₁) + p₁ x₀ x₁ / 2 * (x₀ + x₁) ^ 2 + p₂ x₀ x₁ / 3 * (x₀ + x₁) ^ 3) +
    ((q₀ x₀ x₁ + q₁ x₀ x₁ / 2 + q₂ x₀ x₁ / 3) -
      (q₀ x₀ x₁ * (x₀ + x₁) + q₁ x₀ x₁ / 2 * (x₀ + x₁) ^ 2 + q₂ x₀ x₁ / 3 * (x₀ + x₁) ^ 3))
private lemma unifCube_piecewise_quad (p₀ p₁ p₂ q₀ q₁ q₂ : ℝ → ℝ → ℝ)
    (hp₀ : Cont2 p₀) (hp₁ : Cont2 p₁) (hp₂ : Cont2 p₂)
    (hq₀ : Cont2 q₀) (hq₁ : Cont2 q₁) (hq₂ : Cont2 q₂) :
    (∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
      if z < x₀ + x₁ then p₀ x₀ x₁ + p₁ x₀ x₁ * z + p₂ x₀ x₁ * z ^ 2
      else if x₀ + x₁ < z then q₀ x₀ x₁ + q₁ x₀ x₁ * z + q₂ x₀ x₁ * z ^ 2 else 0) =
    ∫ x₀ in (0 : ℝ)..1, ((∫ x₁ in (0 : ℝ)..(1 - x₀), quadSplitLow p₀ p₁ p₂ q₀ q₁ q₂ x₀ x₁) +
      (∫ x₁ in (1 - x₀)..1, p₀ x₀ x₁ + p₁ x₀ x₁ / 2 + p₂ x₀ x₁ / 3)) := by
  let f (x₀ x₁ z : ℝ) : ℝ := if z < x₀ + x₁ then p₀ x₀ x₁ + p₁ x₀ x₁ * z + p₂ x₀ x₁ * z ^ 2
    else if x₀ + x₁ < z then q₀ x₀ x₁ + q₁ x₀ x₁ * z + q₂ x₀ x₁ * z ^ 2 else 0
  let G₂ (x₀ x₁ : ℝ) : ℝ := p₀ x₀ x₁ + p₁ x₀ x₁ / 2 + p₂ x₀ x₁ / 3
  refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x₀ hx₀ ↦ ?_
  have hx₀0 : 0 ≤ 1 - x₀ := by linarith [hx₀.2]
  have hx₀1 : 1 - x₀ ≤ 1 := by linarith [hx₀.1]
  have hlow : ∀ x₁ ∈ Set.Ioo (0 : ℝ) (1 - x₀),
      (∫ z in (0 : ℝ)..1, f x₀ x₁ z) = quadSplitLow p₀ p₁ p₂ q₀ q₁ q₂ x₀ x₁ := by
    intro x₁ hx₁; set a := x₀ + x₁
    have ha0 : 0 ≤ a := by linarith [hx₀.1, hx₁.1]
    have ha1 : a ≤ 1 := by linarith [hx₁.2]
    have hf1 : Set.EqOn (f x₀ x₁) (fun z ↦ p₀ x₀ x₁ + p₁ x₀ x₁ * z + p₂ x₀ x₁ * z ^ 2)
        (Set.Ioo 0 a) := fun _ hz ↦ ite_eq_left_iff.mpr fun h ↦ absurd hz.2 h
    have hf2 : Set.EqOn (f x₀ x₁) (fun z ↦ q₀ x₀ x₁ + q₁ x₀ x₁ * z + q₂ x₀ x₁ * z ^ 2)
        (Set.Ioo a 1) := fun _ hz ↦
      (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hz.1.le)).trans
        (ite_eq_left_iff.mpr fun h ↦ absurd hz.1 h)
    have hi1 : IntervalIntegrable (f x₀ x₁) volume 0 a :=
      ((by fun_prop : Continuous _).intervalIntegrable 0 a).congr_uIoo
        (Set.uIoo_of_le ha0 ▸ hf1.symm)
    have hi2 : IntervalIntegrable (f x₀ x₁) volume a 1 :=
      ((by fun_prop : Continuous _).intervalIntegrable a 1).congr_uIoo
        (Set.uIoo_of_le ha1 ▸ hf2.symm)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_congr_Ioo_of_le ha0 hf1,
      intervalIntegral.integral_congr_Ioo_of_le ha1 hf2,
      integral_poly4_eq (p₀ x₀ x₁) (p₁ x₀ x₁) (p₂ x₀ x₁) 0 0 0 a (fun _ ↦ by ring),
      integral_poly4_eq (q₀ x₀ x₁) (q₁ x₀ x₁) (q₂ x₀ x₁) 0 0 a 1 (fun _ ↦ by ring)]
    simp only [quadSplitLow, a]; ring
  have hhigh : ∀ x₁ ∈ Set.Ioo (1 - x₀) 1, (∫ z in (0 : ℝ)..1, f x₀ x₁ z) = G₂ x₀ x₁ := by
    intro x₁ hx₁
    have hf_eq : Set.EqOn (f x₀ x₁) (fun z ↦ p₀ x₀ x₁ + p₁ x₀ x₁ * z + p₂ x₀ x₁ * z ^ 2)
        (Set.Ioo 0 1) := fun z hz ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hz.2, hx₁.1] : z < x₀ + x₁) h
    rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one hf_eq,
      integral_poly4_eq (p₀ x₀ x₁) (p₁ x₀ x₁) (p₂ x₀ x₁) 0 0 0 1 (fun _ ↦ by ring)]
    dsimp only [G₂]; ring
  have hmk : Continuous fun x₁ : ℝ ↦ (x₀, x₁) := Continuous.prodMk_right x₀
  have hG₁_c : Continuous (quadSplitLow p₀ p₁ p₂ q₀ q₁ q₂ x₀) := by
    have := hp₀.comp hmk; have := hp₁.comp hmk; have := hp₂.comp hmk
    have := hq₀.comp hmk; have := hq₁.comp hmk; have := hq₂.comp hmk; unfold quadSplitLow; fun_prop
  have hG₂_c : Continuous (G₂ x₀) := by
    have := hp₀.comp hmk; have := hp₁.comp hmk; have := hp₂.comp hmk; dsimp only [G₂]; fun_prop
  have hg1 : IntervalIntegrable (fun x₁ ↦ ∫ z in (0 : ℝ)..1, f x₀ x₁ z) volume 0 (1 - x₀) :=
    (hG₁_c.intervalIntegrable 0 (1 - x₀)).congr_uIoo (Set.uIoo_of_le hx₀0 ▸ Set.EqOn.symm hlow)
  have hg2 : IntervalIntegrable (fun x₁ ↦ ∫ z in (0 : ℝ)..1, f x₀ x₁ z) volume (1 - x₀) 1 :=
    (hG₂_c.intervalIntegrable (1 - x₀) 1).congr_uIoo (Set.uIoo_of_le hx₀1 ▸ Set.EqOn.symm hhigh)
  rw [← intervalIntegral.integral_add_adjacent_intervals hg1 hg2,
    intervalIntegral.integral_congr_Ioo_of_le hx₀0 hlow,
    intervalIntegral.integral_congr_Ioo_of_le hx₀1 hhigh]
private lemma gramMatrix_counterexampleTightFrameW :
    gramMatrix counterexampleTightFrameW = !![1, 1, -1; 1, 1, -1; -1, -1, 1] := by
  rw [gramMatrix_def, counterexampleTightFrameW_def]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
private lemma spectralProj_counterexampleTightFrameW :
    (3 : ℝ) ∈ eigenvalueFinset (gramMatrix counterexampleTightFrameW) ∧
      spectralProj (gramMatrix counterexampleTightFrameW) 3 =
        (3 : ℝ)⁻¹ • !![1, 1, -1; 1, 1, -1; -1, -1, 1] := by
  set M₀ := gramMatrix counterexampleTightFrameW
  have hM₀_herm : M₀.IsHermitian := isHermitian_gramMatrix counterexampleTightFrameW
  set E₃ : Matrix (Fin 3) (Fin 3) ℝ := (3 : ℝ)⁻¹ • !![1, 1, -1; 1, 1, -1; -1, -1, 1]
  set E₀ : Matrix (Fin 3) (Fin 3) ℝ := 1 - E₃
  have hME₃ : M₀ * E₃ = (3 : ℝ) • E₃ := by
    rw [show M₀ = _ from gramMatrix_counterexampleTightFrameW]; ext i j
    fin_cases i <;> fin_cases j <;> simp [E₃, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hME₀ : M₀ * E₀ = (0 : ℝ) • E₀ := by
    dsimp only [E₀]; rw [Matrix.mul_sub, Matrix.mul_one, hME₃, zero_smul,
      show M₀ = _ from gramMatrix_counterexampleTightFrameW]
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₃]
  have hkill (E : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (hME : M₀ * E = c • E) (μ : ℝ)
      (hμ : μ ≠ c) : spectralProj M₀ μ * E = 0 := by
    have hsub : (μ - c) • (spectralProj M₀ μ * E) = 0 := by
      rw [sub_smul, ← Matrix.smul_mul, ← spectralProj_mul hM₀_herm μ, Matrix.mul_assoc, hME,
        Matrix.mul_smul, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hμ)
  have hsub_fin : eigenvalueFinset M₀ ⊆ ({3, 0} : Finset ℝ) := fun μ hμ ↦ by
    by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    refine (spectralProj_ne_zero_iff hM₀_herm).mpr hμ ?_
    calc spectralProj M₀ μ = spectralProj M₀ μ * (E₃ + E₀) := by simp [E₀]
      _ = 0 := by rw [Matrix.mul_add, hkill E₃ 3 hME₃ μ hnot.1, hkill E₀ 0 hME₀ μ hnot.2, add_zero]
  have hsum30 : spectralProj M₀ 3 + spectralProj M₀ 0 = 1 := by
    have hs := Finset.sum_subset hsub_fin (fun μ _ hn ↦ spectralProj_eq_zero_of_notMem (A := M₀) hn)
    rw [sum_spectralProj hM₀_herm, Finset.sum_pair (by norm_num : (3 : ℝ) ≠ 0)] at hs; exact hs.symm
  have hP₃ : spectralProj M₀ 3 = E₃ := by
    calc spectralProj M₀ 3 = spectralProj M₀ 3 * (E₃ + E₀) := by simp [E₀]
      _ = (spectralProj M₀ 3 + spectralProj M₀ 0) * E₃ := by
            rw [Matrix.mul_add, hkill E₀ 0 hME₀ 3 (by norm_num), Matrix.add_mul,
              hkill E₃ 3 hME₃ 0 (by norm_num)]
      _ = E₃ := by rw [hsum30, Matrix.one_mul]
  have hE₃_ne : E₃ ≠ 0 := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; norm_num [E₃] at h00
  exact ⟨(spectralProj_ne_zero_iff hM₀_herm).mp (hP₃ ▸ hE₃_ne), hP₃⟩
private lemma effectiveError_counterexample (x₀ x₁ z : ℝ) :
    effectiveError (fun _ ↦ 1) 0 (gramMatrix counterexampleTightFrameW) ![x₀, x₁, z] =
      if z < x₀ + x₁ then ![z - x₁, z - x₀, 0]
      else if x₀ + x₁ < z then ![0, 0, x₀ + x₁] else 0 := by
  have hmul : gramMatrix counterexampleTightFrameW *ᵥ ![x₀, x₁, z] =
      ![x₀ + x₁ - z, x₀ + x₁ - z, z - (x₀ + x₁)] := by
    rw [gramMatrix_counterexampleTightFrameW]; ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  ext i; rw [effectiveError_apply, reluRecon_apply, hmul]
  rcases lt_trichotomy z (x₀ + x₁) with hlt | rfl | hgt
  · have hn : ¬ x₀ + x₁ < z := not_lt.mpr hlt.le
    have hp : 0 ≤ x₀ + x₁ - z := sub_nonneg.mpr hlt.le
    simp only [hlt, ↓reduceIte]; fin_cases i <;> simp [hlt, hn, max_eq_left hp] <;> ring
  · fin_cases i <;> simp
  · have hn : ¬ z < x₀ + x₁ := not_lt.mpr hgt.le
    have hp : 0 ≤ z - (x₀ + x₁) := sub_nonneg.mpr hgt.le
    simp only [hn, ↓reduceIte, hgt]; fin_cases i <;> simp [hgt, hn, max_eq_left hp]
private lemma unifCubeReluKernel_entry_eq (i j : Fin 3) (p₀ p₁ p₂ q₀ q₁ q₂ : ℝ → ℝ → ℝ)
    (c₀ c₁ c₂ c₃ c₄ val : ℝ)
    (hmid : ∀ x₀ : ℝ, (∫ x₁ in (0 : ℝ)..(1 - x₀), quadSplitLow p₀ p₁ p₂ q₀ q₁ q₂ x₀ x₁) +
      (∫ x₁ in (1 - x₀)..1, p₀ x₀ x₁ + p₁ x₀ x₁ / 2 + p₂ x₀ x₁ / 3) =
      c₀ + c₁ * x₀ + c₂ * x₀ ^ 2 + c₃ * x₀ ^ 3 + c₄ * x₀ ^ 4)
    (hp₀ : Cont2 p₀ := by dsimp [Cont2]; fun_prop) (hp₁ : Cont2 p₁ := by dsimp [Cont2]; fun_prop)
    (hp₂ : Cont2 p₂ := by dsimp [Cont2]; fun_prop) (hq₀ : Cont2 q₀ := by dsimp [Cont2]; fun_prop)
    (hq₁ : Cont2 q₁ := by dsimp [Cont2]; fun_prop) (hq₂ : Cont2 q₂ := by dsimp [Cont2]; fun_prop)
    (hker : ∀ x₀ x₁ z : ℝ,
      effectiveError (fun _ ↦ 1) 0 (gramMatrix counterexampleTightFrameW) ![x₀, x₁, z] i *
        (![x₀, x₁, z] : Fin 3 → ℝ) j + (![x₀, x₁, z] : Fin 3 → ℝ) i *
        effectiveError (fun _ ↦ 1) 0 (gramMatrix counterexampleTightFrameW) ![x₀, x₁, z] j =
      if z < x₀ + x₁ then p₀ x₀ x₁ + p₁ x₀ x₁ * z + p₂ x₀ x₁ * z ^ 2
      else if x₀ + x₁ < z then q₀ x₀ x₁ + q₁ x₀ x₁ * z + q₂ x₀ x₁ * z ^ 2 else 0 := by
      intro x₀ x₁ z; rw [effectiveError_counterexample x₀ x₁ z]; split_ifs <;> simp; ring)
    (hval : -(c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 + c₄ / 5) = val := by norm_num) :
    unifCubeReluKernel (gramMatrix counterexampleTightFrameW) i j = val := by
  rw [unifCubeReluKernel_apply,
    intervalIntegral.integral_congr fun x₀ _ ↦ intervalIntegral.integral_congr fun x₁ _ ↦
      intervalIntegral.integral_congr fun z _ ↦ hker x₀ x₁ z,
    unifCube_piecewise_quad p₀ p₁ p₂ q₀ q₁ q₂ hp₀ hp₁ hp₂ hq₀ hq₁ hq₂,
    integral_poly4_eq c₀ c₁ c₂ c₃ c₄ 0 1 hmid]; linarith
private lemma integral_poly3_eq {f : ℝ → ℝ} (c₀ c₁ c₂ c₃ a b : ℝ)
    (hf : ∀ x, f x = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 := by
      intro _; (try dsimp only [quadSplitLow]); ring) :
    (∫ x in a..b, f x) = (c₀ * b + c₁ / 2 * b ^ 2 + c₂ / 3 * b ^ 3 + c₃ / 4 * b ^ 4) -
      (c₀ * a + c₁ / 2 * a ^ 2 + c₂ / 3 * a ^ 3 + c₃ / 4 * a ^ 4) := by
  simpa using integral_poly4_eq c₀ c₁ c₂ c₃ 0 a b fun x ↦ by rw [hf x]; ring
/-- **Erratum 3 Counterexample (`arXiv:2602.02224v1`, Corollary 10)**: the unit-column $3$-tight
frame $W = [1, 1, -1] \in \mathbb{R}^{1 \times 3}$ has $3 \in \mathcal{E}(W^\top W)$, yet $E_3$
does **not** commute with the dense uniform-cube ReLU gradient kernel $\Phi(W^\top W)$. -/
theorem corollary10_tightFrame_noncommute_counterexample :
    (∀ j : Fin 3, ‖Matrix.frameCol counterexampleTightFrameW j‖ = 1) ∧
      InnerProductSpace.IsTightFrame ℝ (Matrix.frameCol counterexampleTightFrameW) 3 ∧
      (3 : ℝ) ∈ eigenvalueFinset (gramMatrix counterexampleTightFrameW) ∧
      ¬ Commute (spectralProj (gramMatrix counterexampleTightFrameW) 3)
          (unifCubeReluKernel (gramMatrix counterexampleTightFrameW)) := by
  set M₀ := gramMatrix counterexampleTightFrameW
  have hunit (j : Fin 3) : ‖Matrix.frameCol counterexampleTightFrameW j‖ = 1 := by
    have hsq : ‖Matrix.frameCol counterexampleTightFrameW j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, counterexampleTightFrameW_def]; fin_cases j <;> simp
    nlinarith [norm_nonneg (Matrix.frameCol counterexampleTightFrameW j)]
  have htf : InnerProductSpace.IsTightFrame ℝ (Matrix.frameCol counterexampleTightFrameW) 3 := by
    rw [Matrix.isTightFrame_frameCol_iff_isTightFrameMatrix, Matrix.isTightFrameMatrix_iff]
    refine ⟨by norm_num, ?_⟩; rw [Matrix.conjTranspose_eq_transpose_of_trivial,
      counterexampleTightFrameW_def]
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  obtain ⟨heig, hE₃⟩ := spectralProj_counterexampleTightFrameW
  refine ⟨hunit, htf, heig, fun hcomm ↦ ?_⟩
  have h00 : unifCubeReluKernel M₀ 0 0 = 1 / 20 := unifCubeReluKernel_entry_eq 0 0
    (fun x₀ x₁ ↦ -2 * x₀ * x₁) (fun x₀ _ ↦ 2 * x₀) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    (fun _ _ ↦ 0) 0 (-(1 / 3)) 0 1 (-(2 / 3)) (1 / 20) fun x₀ ↦ by
      rw [integral_poly3_eq (x₀ ^ 3) 0 (-x₀) 0 0 (1 - x₀),
        integral_poly3_eq x₀ (-2 * x₀) 0 0 (1 - x₀) 1]; ring
  have h01 : unifCubeReluKernel M₀ 0 1 = 1 / 5 := unifCubeReluKernel_entry_eq 0 1
    (fun x₀ x₁ ↦ -(x₀ ^ 2 + x₁ ^ 2)) (fun x₀ x₁ ↦ x₀ + x₁) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (-(1 / 8)) (1 / 6) (1 / 4) (-(4 / 3)) (11 / 24) (1 / 5) fun x₀ ↦ by
      rw [integral_poly3_eq (-(1 / 2) * x₀ ^ 3) ((1 / 2) * x₀ ^ 2) ((1 / 2) * x₀) (-(1 / 2))
          0 (1 - x₀), integral_poly3_eq (-x₀ ^ 2 + (1 / 2) * x₀) (1 / 2) (-1) 0 (1 - x₀) 1]; ring
  have h02 : unifCubeReluKernel M₀ 0 2 = -(1 / 24) := unifCubeReluKernel_entry_eq 0 2
    (fun _ _ ↦ 0) (fun _ x₁ ↦ -x₁) (fun _ _ ↦ 1) (fun x₀ x₁ ↦ x₀ * (x₀ + x₁)) (fun _ _ ↦ 0)
    (fun _ _ ↦ 0) (-(1 / 24)) (1 / 6) (1 / 4) (-(1 / 2)) (5 / 24) (-(1 / 24)) fun x₀ ↦ by
      rw [integral_poly3_eq (x₀ ^ 2 - (2 / 3) * x₀ ^ 3) (x₀ - (3 / 2) * x₀ ^ 2) (-x₀) (-(1 / 6))
          0 (1 - x₀), integral_poly3_eq (1 / 3) (-(1 / 2)) 0 0 (1 - x₀) 1]; ring
  have h12 : unifCubeReluKernel M₀ 1 2 = -(1 / 24) := unifCubeReluKernel_entry_eq 1 2
    (fun _ _ ↦ 0) (fun x₀ _ ↦ -x₀) (fun _ _ ↦ 1) (fun x₀ x₁ ↦ x₁ * (x₀ + x₁)) (fun _ _ ↦ 0)
    (fun _ _ ↦ 0) (1 / 6) 0 (-(1 / 2)) (1 / 6) 0 (-(1 / 24)) fun x₀ ↦ by
      rw [integral_poly3_eq (-(1 / 6) * x₀ ^ 3) (x₀ - x₀ ^ 2) (1 - (3 / 2) * x₀) (-(2 / 3))
          0 (1 - x₀), integral_poly3_eq ((1 / 3) - (1 / 2) * x₀) 0 0 0 (1 - x₀) 1]; ring
  have h22 : unifCubeReluKernel M₀ 2 2 = -(2 / 15) := unifCubeReluKernel_entry_eq 2 2
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun x₀ x₁ ↦ 2 * (x₀ + x₁))
    (fun _ _ ↦ 0) (1 / 4) 0 (-(1 / 2)) 0 (1 / 4) (-(2 / 15)) fun x₀ ↦ by
      rw [integral_poly3_eq (x₀ - x₀ ^ 3) (1 - 3 * x₀ ^ 2) (-3 * x₀) (-1) 0 (1 - x₀),
        integral_poly3_eq 0 0 0 0 (1 - x₀) 1]; ring
  have h02_eq := congrFun (congrFun (show spectralProj M₀ 3 * unifCubeReluKernel M₀ =
    unifCubeReluKernel M₀ * spectralProj M₀ 3 from hcomm) 0) 2
  rw [hE₃, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three,
    h00, h01, h02, h12, h22] at h02_eq
  norm_num [Matrix.of_apply, smul_eq_mul] at h02_eq
end TightFrameCounterexample
end Papers.arxiv_2602_02224
