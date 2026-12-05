module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Gugat, "Exact ensemble
   controllability for neural differential equations via neural interpolation",
   arXiv:2607.21112, https://arxiv.org/abs/2607.21112. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Auxiliary Bump Functions and Depth-Two Localized Kernels (`arXiv:2607.21112`)

Formalization of Sections 1 and 2 (prior to the approximate delta-sequence subsection) of
Martin Gugat, *"Exact ensemble controllability for neural differential equations via neural
interpolation"* (`arXiv:2607.21112`).

We formalize single-layer and deep neural network architectures, the neural ordinary differential
equation solution predicate on $[0, T]$, the depth-$1$ rank obstruction for three-point symmetric
interpolation with $\tanh$ activation, the one-dimensional hyperbolic-tangent bump $g_0(x, h)$
together with its $\cosh$ representation, derivative estimates, and neighborhood bounds, and the
depth-$2$ localized kernel $G_0(y, y^{\mathrm{desi}})$ together with its parameter regimes and
quantitative off-diagonal exponential decay and near-center lower bounds in the $\ell_\infty$
norm on $\mathrm{Fin}\, d \to \mathbb{R}$.

## Main declarations

- `Papers.arxiv_2607_21112.neuralLayer`: single neural network layer
  $y \mapsto W \sigma(A y + b)$.
- `Papers.arxiv_2607_21112.NeuralArch` and `Papers.arxiv_2607_21112.NeuralArch.eval`:
  inductive deep neural network architecture of arbitrary depth and its evaluation map.
- `Papers.arxiv_2607_21112.IsNeuralODESolution`: solution predicate on $[0, T]$ for the
  neural differential equation $y'(t) = L(y(t)) + F(t, y(t))$.
- `Papers.arxiv_2607_21112.depth1_interpolation_obstruction`: depth-$1$ interpolation
  obstruction showing $\ker W \neq \bot$ and $1 \le \mathrm{finrank}_{\mathbb{R}}(\ker W)$ for
  asymmetric three-point targets with $\sigma = \tanh$.
- `Papers.arxiv_2607_21112.g0` and `Papers.arxiv_2607_21112.g0_eq_one_add_cosh_div`:
  one-dimensional $\tanh$-difference bump $g_0(x, h)$ and its hyperbolic-cosine quotient identity.
- `Papers.arxiv_2607_21112.cosh_div_le_inv_mul_cosh`,
  `Papers.arxiv_2607_21112.div_add_one_le_g0_div`,
  `Papers.arxiv_2607_21112.abs_deriv_g0_le`,
  `Papers.arxiv_2607_21112.abs_deriv_g0_le_four_mul_exp_neg`,
  `Papers.arxiv_2607_21112.one_sub_two_mul_exp_neg_le_g0`: quantitative estimates for $g_0$
  and $g_0'$.
- `Papers.arxiv_2607_21112.innerSum`, `Papers.arxiv_2607_21112.kernelG0`, and
  `Papers.arxiv_2607_21112.depth2KernelArch`: coordinate sum, localized kernel $G_0$, and its
  explicit realization as a depth-$2$ $\tanh$ neural network of inner width $2d$ and outer width
  $2$.
- `Papers.arxiv_2607_21112.h2Param` and `Papers.arxiv_2607_21112.kappaParam`: outer
  shift parameter $h_2$ and exponential decay rate $\kappa(\gamma_1)$.
- `Papers.arxiv_2607_21112.kernelG0_le_four_mul_exp_of_norm_ge` and
  `Papers.arxiv_2607_21112.half_le_kernelG0_of_norm_le`: off-diagonal exponential upper bound
  and near-center lower bound $1/2 \le G_0(y, y^{\mathrm{desi}})$.

## Source correspondence

- `\label{ode}`: `Papers.arxiv_2607_21112.IsNeuralODESolution`.
- `\label{fidefinition}`, `\label{fdefinition}`: `Papers.arxiv_2607_21112.neuralLayer`,
  `Papers.arxiv_2607_21112.NeuralArch`, `Papers.arxiv_2607_21112.NeuralArch.eval`.
- Depth-$1$ obstruction example (`main__5_.tex`, Section 1):
  `Papers.arxiv_2607_21112.depth1_bias_ne_zero`,
  `Papers.arxiv_2607_21112.depth1_tanh_bias_ne_zero`,
  `Papers.arxiv_2607_21112.depth1_mulVec_tanh_bias_eq_zero`,
  `Papers.arxiv_2607_21112.depth1_ker_mulVecLin_ne_bot`,
  `Papers.arxiv_2607_21112.depth1_one_le_finrank_ker_mulVecLin`,
  `Papers.arxiv_2607_21112.depth1_interpolation_obstruction`.
- `\label{2gl}`: `Papers.arxiv_2607_21112.g0_eq_one_add_cosh_div`.
- `\label{lemma1}`,
  `\label{hilfsungleichung}`: `Papers.arxiv_2607_21112.half_le_g0_self`,
  `Papers.arxiv_2607_21112.div_add_one_le_g0_div`,
  `Papers.arxiv_2607_21112.abs_deriv_g0_le`,
  `Papers.arxiv_2607_21112.abs_deriv_g0_le_four_mul_exp_neg`,
  `Papers.arxiv_2607_21112.one_sub_two_mul_exp_neg_le_g0`,
  `Papers.arxiv_2607_21112.one_sub_two_exp_neg_one_le_g0`,
  `Papers.arxiv_2607_21112.cosh_div_le_inv_mul_cosh`.
- `\label{g0definition}`, `\label{kappadefinition}`:
  `Papers.arxiv_2607_21112.kernelG0`, `Papers.arxiv_2607_21112.h2Param`,
  `Papers.arxiv_2607_21112.kappaParam`.
- `\label{lemma2}`, `\label{ungleichun202502}`:
  `Papers.arxiv_2607_21112.kernelG0_nonneg`,
  `Papers.arxiv_2607_21112.kernelG0_self`,
  `Papers.arxiv_2607_21112.tendsto_kappaParam_atTop`,
  `Papers.arxiv_2607_21112.kernelG0_le_cosh_ratio_of_norm_ge`,
  `Papers.arxiv_2607_21112.kernelG0_le_four_mul_exp_of_norm_ge`,
  `Papers.arxiv_2607_21112.half_le_kernelG0_of_norm_le`,
  `Papers.arxiv_2607_21112.one_sub_kernelG0_le_half_of_norm_le`.

## Formalization Notes

- In `\label{hilfsungleichung}`, the inequality $\cosh(x/d) \le \frac{1}{d}\cosh(x)$ is stated
  and proved strictly for $d \ge 2$ (`cosh_div_le_inv_mul_cosh`), and subsequently applied in the
  proof of `\label{ungleichun202502}` for general $d \ge 1$; for $d = 1$ the non-strict bound
  holds with equality (`cosh_div_le_inv_mul_cosh_of_one_le`), so `\label{ungleichun202502}` holds
  for all $d \ge 1$.
- Inside the proof of `\label{ungleichun202501}`, the inline restatement of $\kappa$ writes
  $\cosh(2(\mu - 1)\lambda \gamma_1 \Delta)$ in place of $\cosh(2\lambda \Delta \gamma_1)$; the
  definition in `\label{kappadefinition}` and the preceding display use
  $\cosh(2\lambda \Delta \gamma_1)$, from which `\label{ungleichun202501}` follows directly.
-/

@[expose] public section

namespace Papers.arxiv_2607_21112

/-! ### Section 1: Neural layers, deep architectures, neural ODEs, and depth-1 obstruction -/

/-- A single neural network layer $y \mapsto W \sigma(A y + b)$ with activation $\sigma : \mathbb{R}
\to \mathbb{R}$, input dimension `nIn`, hidden width `width`, and output dimension `nOut`. -/
def neuralLayer (σ : ℝ → ℝ) {nIn width nOut : ℕ}
    (W : Matrix (Fin nOut) (Fin width) ℝ) (A : Matrix (Fin width) (Fin nIn) ℝ)
    (b : Fin width → ℝ) (y : Fin nIn → ℝ) : Fin nOut → ℝ :=
  W.mulVec (fun k ↦ σ ((A.mulVec y) k + b k))

/-- Definitional unfolding of `neuralLayer` in matrix-vector form. -/
theorem neuralLayer_def (σ : ℝ → ℝ) {nIn width nOut : ℕ}
    (W : Matrix (Fin nOut) (Fin width) ℝ) (A : Matrix (Fin width) (Fin nIn) ℝ)
    (b : Fin width → ℝ) (y : Fin nIn → ℝ) :
    neuralLayer σ W A b y = W.mulVec (fun k ↦ σ ((A.mulVec y) k + b k)) :=
  rfl

/-- Coordinate evaluation of `neuralLayer σ W A b y` at output index `i`. -/
@[simp, grind =]
theorem neuralLayer_apply (σ : ℝ → ℝ) {nIn width nOut : ℕ}
    (W : Matrix (Fin nOut) (Fin width) ℝ) (A : Matrix (Fin width) (Fin nIn) ℝ)
    (b : Fin width → ℝ) (y : Fin nIn → ℝ) (i : Fin nOut) :
    neuralLayer σ W A b y i =
      ∑ k : Fin width, W i k * σ (∑ j : Fin nIn, A k j * y j + b k) := by
  simp [neuralLayer_def, Matrix.mulVec, dotProduct]

/-- Inductive representation of a deep neural network architecture of depth `depth ≥ 1`, mapping
inputs in `Fin nIn → ℝ` to outputs in `Fin nOut → ℝ`. -/
inductive NeuralArch : ℕ → ℕ → ℕ → Type
  /-- A depth-$1$ neural network consisting of a single layer `(W, A, b)`. -/
  | single {nIn width nOut : ℕ} (W : Matrix (Fin nOut) (Fin width) ℝ)
      (A : Matrix (Fin width) (Fin nIn) ℝ) (b : Fin width → ℝ) : NeuralArch 1 nIn nOut
  /-- Precomposition of a depth-`depth` architecture `rest` with an input layer `(W, A, b)`. -/
  | cons {depth nIn width nMid nOut : ℕ} (W : Matrix (Fin nMid) (Fin width) ℝ)
      (A : Matrix (Fin width) (Fin nIn) ℝ) (b : Fin width → ℝ)
      (rest : NeuralArch depth nMid nOut) : NeuralArch (depth + 1) nIn nOut

/-- Evaluation of a deep neural network architecture `NeuralArch depth nIn nOut` with scalar
activation function `σ` by composing its layers from input to output. -/
def NeuralArch.eval (σ : ℝ → ℝ) :
    {depth nIn nOut : ℕ} → NeuralArch depth nIn nOut → (Fin nIn → ℝ) → (Fin nOut → ℝ)
  | _, _, _, .single W A b => neuralLayer σ W A b
  | _, _, _, .cons W A b rest => fun y ↦ rest.eval σ (neuralLayer σ W A b y)

/-- Evaluation of a single-layer architecture reduces to `neuralLayer`. -/
@[simp, grind =]
theorem NeuralArch.eval_single (σ : ℝ → ℝ) {nIn width nOut : ℕ}
    (W : Matrix (Fin nOut) (Fin width) ℝ) (A : Matrix (Fin width) (Fin nIn) ℝ)
    (b : Fin width → ℝ) (y : Fin nIn → ℝ) :
    (NeuralArch.single W A b).eval σ y = neuralLayer σ W A b y :=
  rfl

/-- Evaluation of a `cons` architecture composes `rest.eval` after `neuralLayer`. -/
@[simp, grind =]
theorem NeuralArch.eval_cons (σ : ℝ → ℝ) {depth nIn width nMid nOut : ℕ}
    (W : Matrix (Fin nMid) (Fin width) ℝ) (A : Matrix (Fin width) (Fin nIn) ℝ)
    (b : Fin width → ℝ) (rest : NeuralArch depth nMid nOut) (y : Fin nIn → ℝ) :
    (NeuralArch.cons W A b rest).eval σ y = rest.eval σ (neuralLayer σ W A b y) :=
  rfl

/-- Predicate stating that $y : \mathbb{R} \to (\mathrm{Fin}\, d \to \mathbb{R})$ solves the
neural ordinary differential equation $y'(t) = L(y(t)) + F(t, y(t))$ on $[0, T]$ with derivatives
taken within $[0, T]$. -/
def IsNeuralODESolution {d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (F : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (T : ℝ) (y : ℝ → (Fin d → ℝ)) : Prop :=
  ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (L (y t) + F t (y t)) (Set.Icc 0 T) t

/-- Definitional unfolding of `IsNeuralODESolution`. -/
theorem isNeuralODESolution_def {d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (F : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (T : ℝ) (y : ℝ → (Fin d → ℝ)) :
    IsNeuralODESolution L F T y =
      ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (L (y t) + F t (y t)) (Set.Icc 0 T) t :=
  rfl

/-- Logical characterization of `IsNeuralODESolution` on $[0, T]$. -/
@[simp, grind =]
theorem isNeuralODESolution_iff {d : ℕ} {L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)}
    {F : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {T : ℝ} {y : ℝ → (Fin d → ℝ)} :
    IsNeuralODESolution L F T y ↔
      ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (L (y t) + F t (y t)) (Set.Icc 0 T) t :=
  Iff.rfl

private lemma tanh_eq_zero_iff {x : ℝ} : Real.tanh x = 0 ↔ x = 0 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff]
  exact ⟨fun h ↦ h.elim Real.sinh_eq_zero.mp fun hc ↦ absurd hc (Real.cosh_pos x).ne',
    fun hx ↦ Or.inl (by simp [hx])⟩

/-- If a single $\tanh$ layer maps $z_2$ to $\mathrm{target}_2$ and $-z_2$ to
$\mathrm{target}_3 \neq -\mathrm{target}_2$, then its bias vector $b$ cannot vanish. -/
theorem depth1_bias_ne_zero {d width : ℕ} (W : Matrix (Fin d) (Fin width) ℝ)
    (A : Matrix (Fin width) (Fin d) ℝ) (b : Fin width → ℝ)
    {z₂ target₂ target₃ : Fin d → ℝ}
    (h₂ : neuralLayer Real.tanh W A b z₂ = target₂)
    (h₃ : neuralLayer Real.tanh W A b (-z₂) = target₃)
    (hne : target₃ ≠ -target₂) :
    b ≠ 0 := by
  intro hb
  apply hne
  rw [← h₃, ← h₂, hb]
  ext i
  simp [neuralLayer_apply, Real.tanh_neg]

/-- Under asymmetric antipodal targets for a single $\tanh$ layer, the activated bias vector
$k \mapsto \tanh(b_k)$ is nonzero. -/
theorem depth1_tanh_bias_ne_zero {d width : ℕ} (W : Matrix (Fin d) (Fin width) ℝ)
    (A : Matrix (Fin width) (Fin d) ℝ) (b : Fin width → ℝ)
    {z₂ target₂ target₃ : Fin d → ℝ}
    (h₂ : neuralLayer Real.tanh W A b z₂ = target₂)
    (h₃ : neuralLayer Real.tanh W A b (-z₂) = target₃)
    (hne : target₃ ≠ -target₂) :
    (fun k ↦ Real.tanh (b k)) ≠ 0 := by
  have hb := depth1_bias_ne_zero W A b h₂ h₃ hne
  intro htb
  apply hb
  ext k
  exact tanh_eq_zero_iff.mp (congr_fun htb k)

/-- If a single $\tanh$ layer vanishes at $0$, then the activated bias vector lies in the kernel
of multiplication by the outer matrix $W$. -/
theorem depth1_mulVec_tanh_bias_eq_zero {d width : ℕ} (W : Matrix (Fin d) (Fin width) ℝ)
    (A : Matrix (Fin width) (Fin d) ℝ) (b : Fin width → ℝ)
    (h0 : neuralLayer Real.tanh W A b 0 = 0) :
    W.mulVec (fun k ↦ Real.tanh (b k)) = 0 := by
  simpa [neuralLayer_def] using h0

/-- If a single $\tanh$ layer maps $0 \mapsto 0$, $z_2 \mapsto \mathrm{target}_2$, and
$-z_2 \mapsto \mathrm{target}_3 \neq -\mathrm{target}_2$, then $\ker(W.\mathrm{mulVecLin}) \neq
\bot$. -/
theorem depth1_ker_mulVecLin_ne_bot {d width : ℕ} (W : Matrix (Fin d) (Fin width) ℝ)
    (A : Matrix (Fin width) (Fin d) ℝ) (b : Fin width → ℝ)
    {z₂ target₂ target₃ : Fin d → ℝ}
    (h0 : neuralLayer Real.tanh W A b 0 = 0)
    (h₂ : neuralLayer Real.tanh W A b z₂ = target₂)
    (h₃ : neuralLayer Real.tanh W A b (-z₂) = target₃)
    (hne : target₃ ≠ -target₂) :
    LinearMap.ker W.mulVecLin ≠ ⊥ := by
  rw [ne_eq, Matrix.ker_mulVecLin_eq_bot_iff, not_forall]
  exact ⟨fun k ↦ Real.tanh (b k), fun h ↦
    depth1_tanh_bias_ne_zero W A b h₂ h₃ hne (h (depth1_mulVec_tanh_bias_eq_zero W A b h0))⟩

/-- If a single $\tanh$ layer maps $0 \mapsto 0$, $z_2 \mapsto \mathrm{target}_2$, and
$-z_2 \mapsto \mathrm{target}_3 \neq -\mathrm{target}_2$, then the kernel of $W$ has dimension
at least $1$. -/
theorem depth1_one_le_finrank_ker_mulVecLin {d width : ℕ} (W : Matrix (Fin d) (Fin width) ℝ)
    (A : Matrix (Fin width) (Fin d) ℝ) (b : Fin width → ℝ)
    {z₂ target₂ target₃ : Fin d → ℝ}
    (h0 : neuralLayer Real.tanh W A b 0 = 0)
    (h₂ : neuralLayer Real.tanh W A b z₂ = target₂)
    (h₃ : neuralLayer Real.tanh W A b (-z₂) = target₃)
    (hne : target₃ ≠ -target₂) :
    1 ≤ Module.finrank ℝ (LinearMap.ker W.mulVecLin) := by
  have hv_mem : (fun k ↦ Real.tanh (b k)) ∈ LinearMap.ker W.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact depth1_mulVec_tanh_bias_eq_zero W A b h0
  have hv_ne : (⟨fun k ↦ Real.tanh (b k), hv_mem⟩ : LinearMap.ker W.mulVecLin) ≠ 0 :=
    Subtype.coe_ne_coe.mp (depth1_tanh_bias_ne_zero W A b h₂ h₃ hne)
  exact Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hv_ne⟩)

/-- Depth-$1$ interpolation obstruction: any single $\tanh$ layer mapping $0 \mapsto 0$,
$z_2 \mapsto \mathrm{target}_2$, and $-z_2 \mapsto \mathrm{target}_3 \neq -\mathrm{target}_2$ must
have a nonzero bias $b$, a nonzero activated bias $\tanh(b)$ in the kernel of $W$, and
$1 \le \mathrm{finrank}_{\mathbb{R}}(\ker W)$. -/
theorem depth1_interpolation_obstruction {d width : ℕ} (W : Matrix (Fin d) (Fin width) ℝ)
    (A : Matrix (Fin width) (Fin d) ℝ) (b : Fin width → ℝ)
    {z₂ target₂ target₃ : Fin d → ℝ}
    (h0 : neuralLayer Real.tanh W A b 0 = 0)
    (h₂ : neuralLayer Real.tanh W A b z₂ = target₂)
    (h₃ : neuralLayer Real.tanh W A b (-z₂) = target₃)
    (hne : target₃ ≠ -target₂) :
    b ≠ 0 ∧
      (fun k ↦ Real.tanh (b k)) ≠ 0 ∧
      W.mulVec (fun k ↦ Real.tanh (b k)) = 0 ∧
      LinearMap.ker W.mulVecLin ≠ ⊥ ∧
      1 ≤ Module.finrank ℝ (LinearMap.ker W.mulVecLin) :=
  ⟨depth1_bias_ne_zero W A b h₂ h₃ hne,
    depth1_tanh_bias_ne_zero W A b h₂ h₃ hne,
    depth1_mulVec_tanh_bias_eq_zero W A b h0,
    depth1_ker_mulVecLin_ne_bot W A b h0 h₂ h₃ hne,
    depth1_one_le_finrank_ker_mulVecLin W A b h0 h₂ h₃ hne⟩

/-! ### Section 2, Part 1: One-dimensional bump `g0` and derivative/decay estimates -/

/-- One-dimensional hyperbolic-tangent difference bump
$g_0(x, h) = \frac{\tanh(x + h) - \tanh(x - h)}{2 \tanh h}$. -/
noncomputable def g0 (x h : ℝ) : ℝ :=
  (Real.tanh (x + h) - Real.tanh (x - h)) / (2 * Real.tanh h)

/-- Definitional unfolding of `g0`. -/
theorem g0_def (x h : ℝ) :
    g0 x h = (Real.tanh (x + h) - Real.tanh (x - h)) / (2 * Real.tanh h) :=
  rfl

/-- Hyperbolic-cosine quotient representation of $g_0(x, h)$ for $h \neq 0$:
$g_0(x, h) = \frac{1 + \cosh(2h)}{\cosh(2x) + \cosh(2h)}$. -/
theorem g0_eq_one_add_cosh_div {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    g0 x h = (1 + Real.cosh (2 * h)) / (Real.cosh (2 * x) + Real.cosh (2 * h)) := by
  have hsinh : Real.sinh h ≠ 0 := Real.sinh_eq_zero.not.mpr hh
  have hc1 : Real.cosh (x + h) ≠ 0 := (Real.cosh_pos (x + h)).ne'
  have hc2 : Real.cosh (x - h) ≠ 0 := (Real.cosh_pos (x - h)).ne'
  have hch : Real.cosh h ≠ 0 := (Real.cosh_pos h).ne'
  have hden : Real.cosh (2 * x) + Real.cosh (2 * h) > 0 :=
    add_pos (Real.cosh_pos (2 * x)) (Real.cosh_pos (2 * h))
  have hsum : Real.cosh (2 * x) + Real.cosh (2 * h) =
      2 * Real.cosh (x + h) * Real.cosh (x - h) := by
    have ha := Real.cosh_add (x + h) (x - h)
    have hs := Real.cosh_sub (x + h) (x - h)
    rw [show (x + h) + (x - h) = 2 * x by ring] at ha
    rw [show (x + h) - (x - h) = 2 * h by ring] at hs
    linarith
  have hnum : 1 + Real.cosh (2 * h) = 2 * Real.cosh h ^ 2 := by
    rw [Real.cosh_two_mul, Real.cosh_sq_sub_sinh_sq h |> sub_eq_iff_eq_add.mp]
    ring
  have hdiff : Real.sinh (x + h) * Real.cosh (x - h) - Real.cosh (x + h) * Real.sinh (x - h) =
      2 * Real.sinh h * Real.cosh h := by
    have hsub := Real.sinh_sub (x + h) (x - h)
    have h2h : (x + h) - (x - h) = 2 * h := by ring
    rw [h2h, Real.sinh_two_mul] at hsub
    linarith
  have htan : Real.tanh (x + h) - Real.tanh (x - h) =
      (2 * Real.sinh h * Real.cosh h) / (Real.cosh (x + h) * Real.cosh (x - h)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, div_sub_div _ _ hc1 hc2, hdiff]
  rw [g0_def, htan, Real.tanh_eq_sinh_div_cosh, hsum, hnum]
  field_simp [hsinh, hc1, hc2, hch]

/-- Normalization at the origin: $g_0(0, h) = 1$ whenever $h \neq 0$. -/
@[simp]
theorem g0_zero_left {h : ℝ} (hh : h ≠ 0) : g0 0 h = 1 := by
  rw [g0_eq_one_add_cosh_div hh 0, mul_zero, Real.cosh_zero, div_self]
  exact (add_pos zero_lt_one (Real.cosh_pos (2 * h))).ne'

/-- Evenness of $x \mapsto g_0(x, h)$: $g_0(-x, h) = g_0(x, h)$. -/
@[simp]
theorem g0_neg_left (x h : ℝ) : g0 (-x) h = g0 x h := by
  rw [g0_def, g0_def]
  have h1 : -x + h = -(x - h) := by ring
  have h2 : -x - h = -(x + h) := by ring
  rw [h1, h2, Real.tanh_neg, Real.tanh_neg]
  ring

/-- For $h > 0$, $g_0(x, h)$ is strictly positive at every $x \in \mathbb{R}$. -/
theorem g0_pos {h : ℝ} (hh : 0 < h) (x : ℝ) : 0 < g0 x h := by
  rw [g0_eq_one_add_cosh_div hh.ne' x]
  exact div_pos (add_pos zero_lt_one (Real.cosh_pos (2 * h)))
    (add_pos (Real.cosh_pos (2 * x)) (Real.cosh_pos (2 * h)))

/-- For $h > 0$, $g_0(x, h)$ is nonnegative at every $x \in \mathbb{R}$. -/
theorem g0_nonneg {h : ℝ} (hh : 0 < h) (x : ℝ) : 0 ≤ g0 x h :=
  (g0_pos hh x).le

/-- For $h > 0$, $g_0(x, h) \le 1$ at every $x \in \mathbb{R}$. -/
theorem g0_le_one {h : ℝ} (hh : 0 < h) (x : ℝ) : g0 x h ≤ 1 := by
  rw [g0_eq_one_add_cosh_div hh.ne' x,
    div_le_one (add_pos (Real.cosh_pos (2 * x)) (Real.cosh_pos (2 * h)))]
  linarith [Real.one_le_cosh (2 * x)]

private lemma one_lt_cosh_of_ne_zero {u : ℝ} (hu : u ≠ 0) : 1 < Real.cosh u := by
  have hsq : 0 < Real.sinh u ^ 2 := sq_pos_of_ne_zero (Real.sinh_eq_zero.not.mpr hu)
  have hid := Real.cosh_sq_sub_sinh_sq u
  have hcpos := Real.cosh_pos u
  nlinarith

/-- For $h > 0$ and $x \neq 0$, $g_0(x, h) < 1$. -/
theorem g0_lt_one_of_ne_zero {h : ℝ} (hh : 0 < h) {x : ℝ} (hx : x ≠ 0) : g0 x h < 1 := by
  rw [g0_eq_one_add_cosh_div hh.ne' x,
    div_lt_one (add_pos (Real.cosh_pos (2 * x)) (Real.cosh_pos (2 * h)))]
  have hcx : 1 < Real.cosh (2 * x) := one_lt_cosh_of_ne_zero (mul_ne_zero two_ne_zero hx)
  linarith

private lemma cosh_mono_nonneg : MonotoneOn Real.cosh (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
    Real.differentiable_cosh.differentiableOn
  intro x hx
  rw [Real.deriv_cosh]
  exact Real.sinh_nonneg_iff.mpr (interior_subset hx)

private lemma cosh_le_cosh_of_abs_le {u v : ℝ} (huv : |u| ≤ |v|) :
    Real.cosh u ≤ Real.cosh v := by
  have hu : Real.cosh |u| = Real.cosh u := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cosh_neg]
  have hv : Real.cosh |v| = Real.cosh v := by
    rcases le_total 0 v with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cosh_neg]
  rw [← hu, ← hv]
  exact cosh_mono_nonneg (abs_nonneg u) (abs_nonneg v) huv

/-- For $h > 0$, $g_0(\cdot, h)$ is radially nonincreasing: $|x| \le |y| \implies g_0(y, h) \le
g_0(x, h)$. -/
theorem g0_anti_abs {h : ℝ} (hh : 0 < h) {x y : ℝ} (hxy : |x| ≤ |y|) :
    g0 y h ≤ g0 x h := by
  rw [g0_eq_one_add_cosh_div hh.ne' y, g0_eq_one_add_cosh_div hh.ne' x]
  apply div_le_div_of_nonneg_left (add_pos zero_lt_one (Real.cosh_pos (2 * h))).le
    (add_pos (Real.cosh_pos (2 * x)) (Real.cosh_pos (2 * h)))
  have h2 : |2 * x| ≤ |2 * y| := by
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
    exact mul_le_mul_of_nonneg_left hxy zero_le_two
  linarith [cosh_le_cosh_of_abs_le h2]

/-- Exponential tail bound: for $h > 0$ and $0 \le r \le |x|$,
$g_0(x, h) \le (2 + 2 \cosh(2h)) \exp(-2r)$. -/
theorem g0_le_two_add_two_cosh_mul_exp {h r x : ℝ} (hh : 0 < h) (hr : 0 ≤ r) (hrx : r ≤ |x|) :
    g0 x h ≤ (2 + 2 * Real.cosh (2 * h)) * Real.exp (-2 * r) := by
  have hanti : g0 x h ≤ g0 r h := by
    apply g0_anti_abs hh
    rwa [abs_of_nonneg hr]
  refine hanti.trans ?_
  rw [g0_eq_one_add_cosh_div hh.ne' r]
  have hcr : Real.exp (2 * r) / 2 ≤ Real.cosh (2 * r) + Real.cosh (2 * h) := by
    have hch := Real.cosh_pos (2 * h)
    have h1 := Real.cosh_eq (2 * r)
    have h2 := Real.exp_pos (-(2 * r))
    linarith
  have hexp_pos : 0 < Real.exp (2 * r) := Real.exp_pos (2 * r)
  calc
    (1 + Real.cosh (2 * h)) / (Real.cosh (2 * r) + Real.cosh (2 * h))
      ≤ (1 + Real.cosh (2 * h)) / (Real.exp (2 * r) / 2) :=
        div_le_div_of_nonneg_left (add_pos zero_lt_one (Real.cosh_pos (2 * h))).le
          (half_pos hexp_pos) hcr
    _ = (2 + 2 * Real.cosh (2 * h)) * Real.exp (-2 * r) := by
        rw [show -2 * r = -(2 * r) by ring, Real.exp_neg]
        field_simp [hexp_pos.ne']

/-- For $h \neq 0$, $x \mapsto g_0(x, h)$ is $C^n$ smooth on $\mathbb{R}$ for every $n$. -/
theorem contDiff_g0_left {h : ℝ} (hh : h ≠ 0) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x ↦ g0 x h) := by
  have heq : (fun x ↦ g0 x h) =
      fun x ↦ (1 + Real.cosh (2 * h)) / (Real.cosh (2 * x) + Real.cosh (2 * h)) :=
    funext (g0_eq_one_add_cosh_div hh)
  rw [heq]
  refine ContDiff.div contDiff_const ?_ fun x ↦
    (add_pos (Real.cosh_pos (2 * x)) (Real.cosh_pos (2 * h))).ne'
  exact (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).add contDiff_const

/-- For $h \neq 0$, $x \mapsto g_0(x, h)$ is continuous on $\mathbb{R}$. -/
theorem continuous_g0_left {h : ℝ} (hh : h ≠ 0) : Continuous (fun x ↦ g0 x h) :=
  (contDiff_g0_left hh (n := 0)).continuous

/-- Right-hand limit $\lim_{h \to 0^+} g_0(x, h) = \frac{2}{1 + \cosh(2x)}$ for every
$x \in \mathbb{R}$. -/
theorem tendsto_g0_nhdsWithin_zero_right (x : ℝ) :
    Filter.Tendsto (fun h ↦ g0 x h) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 / (1 + Real.cosh (2 * x)))) := by
  have hcont : ContinuousAt
      (fun h ↦ (1 + Real.cosh (2 * h)) / (Real.cosh (2 * x) + Real.cosh (2 * h))) 0 := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact continuousAt_const.add
        (Real.continuous_cosh.continuousAt.comp (continuousAt_const.mul continuousAt_id))
    · exact continuousAt_const.add
        (Real.continuous_cosh.continuousAt.comp (continuousAt_const.mul continuousAt_id))
    · simp only [mul_zero, Real.cosh_zero]
      exact (add_pos (Real.cosh_pos (2 * x)) zero_lt_one).ne'
  have hlim : (1 + Real.cosh (2 * (0 : ℝ))) / (Real.cosh (2 * x) + Real.cosh (2 * (0 : ℝ))) =
      2 / (1 + Real.cosh (2 * x)) := by
    simp only [mul_zero, Real.cosh_zero]
    ring
  have htend : Filter.Tendsto
      (fun h ↦ (1 + Real.cosh (2 * h)) / (Real.cosh (2 * x) + Real.cosh (2 * h)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / (1 + Real.cosh (2 * x)))) :=
    hlim ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (g0_eq_one_add_cosh_div (Set.mem_Ioi.mp hh).ne' x).symm

/-- For every $h > 0$, $g_0(h, h) \ge 1 / 2$. -/
theorem half_le_g0_self {h : ℝ} (hh : 0 < h) : (1 : ℝ) / 2 ≤ g0 h h := by
  rw [g0_eq_one_add_cosh_div hh.ne' h]
  have hch : 0 < Real.cosh (2 * h) := Real.cosh_pos (2 * h)
  rw [div_le_div_iff₀ zero_lt_two (add_pos hch hch)]
  linarith

private lemma seven_fifths_lt_cosh_one : (7 : ℝ) / 5 < Real.cosh 1 := by
  have h1 : (5 : ℝ) / 4 ≤ Real.exp (1 / 4) := by
    linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
  have hpow : ((5 : ℝ) / 4) ^ 4 ≤ Real.exp (1 / 4) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h1 4
  have hexp4 : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp4] at hpow
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_inv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  rw [Real.cosh_eq, he_inv]
  have hprod : 0 ≤ (Real.exp 1 - 625 / 256) * (625 * Real.exp 1 - 256) := by
    apply mul_nonneg <;> nlinarith
  have hdiv : 1750 < 625 * (Real.exp 1 + (Real.exp 1)⁻¹) := by
    field_simp [he1_pos.ne']
    nlinarith
  linarith

private lemma mul_cosh_one_lt_cosh_nat {d : ℕ} (hd : 2 ≤ d) :
    (d : ℝ) * Real.cosh 1 < Real.cosh d := by
  have hc1 : (7 : ℝ) / 5 < Real.cosh 1 := seven_fifths_lt_cosh_one
  have hs1_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
  have hs1_sq : Real.sinh 1 ^ 2 = Real.cosh 1 ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq 1]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction m with
  | zero =>
    push_cast
    rw [show (2 : ℝ) = 2 * 1 by ring, Real.cosh_two_mul, hs1_sq]
    nlinarith
  | succ m ih =>
    have hm2 : 2 ≤ 2 + m := Nat.le_add_right 2 m
    have hsm : Real.sinh 2 ≤ Real.sinh ((2 + m : ℕ) : ℝ) := by
      apply Real.sinh_strictMono.monotone
      exact_mod_cast hm2
    have hstep : Real.cosh ((2 + (m + 1) : ℕ) : ℝ) =
        Real.cosh ((2 + m : ℕ) : ℝ) * Real.cosh 1 +
          Real.sinh ((2 + m : ℕ) : ℝ) * Real.sinh 1 := by
      have hcast : ((2 + (m + 1) : ℕ) : ℝ) = ((2 + m : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast, Real.cosh_add]
    have hs2 : Real.cosh 1 < Real.sinh 2 * Real.sinh 1 := by
      rw [show (2 : ℝ) = 2 * 1 by ring, Real.sinh_two_mul]
      nlinarith [hs1_sq]
    have hprod_s : Real.cosh 1 < Real.sinh ((2 + m : ℕ) : ℝ) * Real.sinh 1 :=
      hs2.trans_le (mul_le_mul_of_nonneg_right hsm hs1_pos.le)
    have hprod_c : ((2 + m : ℕ) : ℝ) * Real.cosh 1 <
        Real.cosh ((2 + m : ℕ) : ℝ) * Real.cosh 1 := by
      nlinarith [ih, Real.cosh_pos ((2 + m : ℕ) : ℝ)]
    have hcast2 : ((2 + (m + 1) : ℕ) : ℝ) = ((2 + m : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hstep, hcast2]
    linarith

/-- Strict auxiliary hyperbolic-cosine inequality: for $d \ge 2$ and $x \ge d$,
$d \cosh(x / d) < \cosh x$. -/
theorem mul_cosh_div_lt_cosh {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : (d : ℝ) ≤ x) :
    (d : ℝ) * Real.cosh (x / d) < Real.cosh x := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_lt_of_lt hd)
  let H : ℝ → ℝ := fun z ↦ Real.cosh z - (d : ℝ) * Real.cosh (z / d)
  have hHd : 0 < H d := by
    simp only [H, div_self hd_pos.ne']
    linarith [mul_cosh_one_lt_cosh_nat hd]
  have hderiv : ∀ z, HasDerivAt H (Real.sinh z - Real.sinh (z / d)) z := by
    intro z
    have h1 := Real.hasDerivAt_cosh z
    have h2 : HasDerivAt (fun w ↦ w / (d : ℝ)) (1 / (d : ℝ)) z := by
      simpa using (hasDerivAt_id z).div_const (d : ℝ)
    have hsub := h1.sub (h2.cosh.const_mul (d : ℝ))
    convert hsub using 1
    field_simp [hd_pos.ne']
  have hmono : MonotoneOn H (Set.Ici (d : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (d : ℝ))
    · exact (continuous_iff_continuousAt.mpr fun z ↦ (hderiv z).continuousAt).continuousOn
    · exact fun z _ ↦ (hderiv z).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [(hderiv z).deriv]
      have hz_ge : (d : ℝ) ≤ z := interior_subset hz
      have hdiv_lt : z / d < z := by
        have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
        exact div_lt_self (hd_pos.trans_le hz_ge) hd1
      exact sub_nonneg.mpr (Real.sinh_strictMono hdiv_lt).le
  have hHx : H d ≤ H x := hmono (Set.mem_Ici.mpr (le_refl _)) (Set.mem_Ici.mpr hx) hx
  have hpos : 0 < H x := hHd.trans_le hHx
  dsimp only [H] at hpos
  linarith

/-- Auxiliary hyperbolic-cosine inequality: for $d \ge 2$ and $x \ge d$,
$\cosh(x / d) \le \frac{1}{d} \cosh x$. -/
theorem cosh_div_le_inv_mul_cosh {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : (d : ℝ) ≤ x) :
    Real.cosh (x / d) ≤ (1 / (d : ℝ)) * Real.cosh x := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_lt_of_lt hd)
  rw [one_div_mul_eq_div, le_div_iff₀' hd_pos]
  exact (mul_cosh_div_lt_cosh hd hx).le

/-- Non-strict extension of `cosh_div_le_inv_mul_cosh` to all $d \ge 1$ and $x \ge d$
(holding with equality at $d = 1$). -/
theorem cosh_div_le_inv_mul_cosh_of_one_le {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : (d : ℝ) ≤ x) :
    Real.cosh (x / d) ≤ (1 / (d : ℝ)) * Real.cosh x := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp
  · exact cosh_div_le_inv_mul_cosh hd2 hx

/-- For $d \ge 2$ and $h \ge d / 2$, $g_0(h / d, h) \ge \frac{d}{d + 1}$. -/
theorem div_add_one_le_g0_div {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh : (d : ℝ) / 2 ≤ h) :
    (d : ℝ) / ((d : ℝ) + 1) ≤ g0 (h / d) h := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_lt_of_lt hd)
  have hh_pos : 0 < h := by linarith
  rw [g0_eq_one_add_cosh_div hh_pos.ne' (h / d)]
  have h2h : (d : ℝ) ≤ 2 * h := by linarith
  have haux : Real.cosh (2 * (h / d)) ≤ (1 / (d : ℝ)) * Real.cosh (2 * h) := by
    rw [show 2 * (h / (d : ℝ)) = (2 * h) / (d : ℝ) by ring]
    exact cosh_div_le_inv_mul_cosh hd h2h
  have hch_pos : 0 < Real.cosh (2 * h) := Real.cosh_pos (2 * h)
  have hden_pos : 0 < Real.cosh (2 * (h / d)) + Real.cosh (2 * h) :=
    add_pos (Real.cosh_pos _) hch_pos
  rw [div_le_div_iff₀ (by positivity) hden_pos]
  have hmul : (d : ℝ) * Real.cosh (2 * (h / d)) ≤ Real.cosh (2 * h) := by
    have := mul_le_mul_of_nonneg_left haux hd_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hd_pos.ne', one_mul] at this
  nlinarith

/-- Exact derivative formula for $z \mapsto g_0(z, h)$ when $h \neq 0$:
$g_0'(x, h) = -2 \frac{1 + \cosh(2h)}{(\cosh(2x) + \cosh(2h))^2} \sinh(2x)$. -/
theorem hasDerivAt_g0 {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    HasDerivAt (fun z ↦ g0 z h)
      (-2 * (1 + Real.cosh (2 * h)) / (Real.cosh (2 * x) + Real.cosh (2 * h)) ^ 2 *
        Real.sinh (2 * x)) x := by
  have heq : (fun z ↦ g0 z h) =
      fun z ↦ (1 + Real.cosh (2 * h)) / (Real.cosh (2 * z) + Real.cosh (2 * h)) :=
    funext (g0_eq_one_add_cosh_div hh)
  rw [heq]
  have hlin : HasDerivAt (fun z ↦ 2 * z) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hden : HasDerivAt (fun z ↦ Real.cosh (2 * z) + Real.cosh (2 * h))
      (Real.sinh (2 * x) * 2) x := by
    simpa using ((Real.hasDerivAt_cosh (2 * x)).comp x hlin).add_const (Real.cosh (2 * h))
  have hne : Real.cosh (2 * x) + Real.cosh (2 * h) ≠ 0 :=
    (add_pos (Real.cosh_pos (2 * x)) (Real.cosh_pos (2 * h))).ne'
  convert (hasDerivAt_const x (1 + Real.cosh (2 * h))).div hden hne using 1
  ring

/-- Evaluation of `deriv (fun z ↦ g0 z h) x` for $h \neq 0$. -/
theorem deriv_g0 {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    deriv (fun z ↦ g0 z h) x =
      -2 * (1 + Real.cosh (2 * h)) / (Real.cosh (2 * x) + Real.cosh (2 * h)) ^ 2 *
        Real.sinh (2 * x) :=
  (hasDerivAt_g0 hh x).deriv

/-- Derivative bound $|g_0'(x, h)| \le 2 g_0(x, h) |\tanh(2x)|$ for every $h > 0$ and
$x \in \mathbb{R}$. -/
theorem abs_deriv_g0_le {h : ℝ} (hh : 0 < h) (x : ℝ) :
    |deriv (fun z ↦ g0 z h) x| ≤ 2 * g0 x h * |Real.tanh (2 * x)| := by
  rw [deriv_g0 hh.ne' x, g0_eq_one_add_cosh_div hh.ne' x, Real.tanh_eq_sinh_div_cosh]
  have hcx : 0 < Real.cosh (2 * x) := Real.cosh_pos (2 * x)
  have hch : 0 < Real.cosh (2 * h) := Real.cosh_pos (2 * h)
  have hden : 0 < Real.cosh (2 * x) + Real.cosh (2 * h) := add_pos hcx hch
  have hnum : 0 < 1 + Real.cosh (2 * h) := add_pos zero_lt_one hch
  have habs_lhs : |-2 * (1 + Real.cosh (2 * h)) / (Real.cosh (2 * x) + Real.cosh (2 * h)) ^ 2 *
      Real.sinh (2 * x)| =
      2 * ((1 + Real.cosh (2 * h)) / (Real.cosh (2 * x) + Real.cosh (2 * h))) *
        (|Real.sinh (2 * x)| / (Real.cosh (2 * x) + Real.cosh (2 * h))) := by
    rw [abs_mul, abs_div, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_pos hnum,
      abs_of_pos (sq_pos_of_pos hden)]
    field_simp [hden.ne']
  rw [habs_lhs, abs_div, abs_of_pos hcx]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_div_of_nonneg_left (abs_nonneg _) hcx (by linarith)

/-- Exponential derivative bound near $0$: for $h > 0$ and $x \in [-h/2, h/2]$,
$|g_0'(x, h)| \le 4 \exp(-h)$. -/
theorem abs_deriv_g0_le_four_mul_exp_neg {h : ℝ} (hh : 0 < h) {x : ℝ}
    (hx : x ∈ Set.Icc (-h / 2) (h / 2)) :
    |deriv (fun z ↦ g0 z h) x| ≤ 4 * Real.exp (-h) := by
  rw [deriv_g0 hh.ne' x]
  have hcx : 0 < Real.cosh (2 * x) := Real.cosh_pos (2 * x)
  have hch : 0 < Real.cosh (2 * h) := Real.cosh_pos (2 * h)
  have hden : 0 < Real.cosh (2 * x) + Real.cosh (2 * h) := add_pos hcx hch
  have hnum : 0 < 1 + Real.cosh (2 * h) := add_pos zero_lt_one hch
  have hg0_le : (1 + Real.cosh (2 * h)) / (Real.cosh (2 * x) + Real.cosh (2 * h)) ≤ 1 := by
    rw [← g0_eq_one_add_cosh_div hh.ne' x]
    exact g0_le_one hh x
  have habs_2x : |2 * x| ≤ h := by
    rw [abs_le]
    rcases hx with ⟨hx1, hx2⟩
    constructor <;> linarith
  have hsinh_le : |Real.sinh (2 * x)| ≤ Real.exp h / 2 := by
    have habs_s : |Real.sinh (2 * x)| = Real.sinh |2 * x| := by
      rcases le_total 0 (2 * x) with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h0)]
      · have hs0 : Real.sinh (2 * x) ≤ 0 := by
          simpa using Real.sinh_strictMono.monotone h0
        rw [abs_of_nonpos h0, Real.sinh_neg, abs_of_nonpos hs0]
    rw [habs_s]
    have hs1 : Real.sinh |2 * x| ≤ Real.sinh h := Real.sinh_strictMono.monotone habs_2x
    have hs2 : Real.sinh h ≤ Real.exp h / 2 := by
      rw [Real.sinh_eq]
      linarith [Real.exp_pos (-h)]
    exact hs1.trans hs2
  have hden_ge : Real.exp (2 * h) / 2 ≤ Real.cosh (2 * x) + Real.cosh (2 * h) := by
    rw [Real.cosh_eq (2 * h)]
    linarith [Real.exp_pos (-(2 * h))]
  have habs_lhs : |-2 * (1 + Real.cosh (2 * h)) / (Real.cosh (2 * x) + Real.cosh (2 * h)) ^ 2 *
      Real.sinh (2 * x)| =
      2 * ((1 + Real.cosh (2 * h)) / (Real.cosh (2 * x) + Real.cosh (2 * h))) *
        (|Real.sinh (2 * x)| / (Real.cosh (2 * x) + Real.cosh (2 * h))) := by
    rw [abs_mul, abs_div, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_pos hnum,
      abs_of_pos (sq_pos_of_pos hden)]
    field_simp [hden.ne']
  rw [habs_lhs]
  have hquot : |Real.sinh (2 * x)| / (Real.cosh (2 * x) + Real.cosh (2 * h)) ≤ Real.exp (-h) := by
    have hexp2 : 0 < Real.exp (2 * h) := Real.exp_pos (2 * h)
    calc
      |Real.sinh (2 * x)| / (Real.cosh (2 * x) + Real.cosh (2 * h))
        ≤ (Real.exp h / 2) / (Real.exp (2 * h) / 2) := by
          exact div_le_div₀ (by positivity) hsinh_le (half_pos hexp2) hden_ge
      _ = Real.exp (-h) := by
          rw [div_div_div_cancel_right₀ two_ne_zero, ← Real.exp_sub]
          ring_nf
  have h2 : 2 * ((1 + Real.cosh (2 * h)) / (Real.cosh (2 * x) + Real.cosh (2 * h))) ≤ 2 := by
    linarith
  have hexp_pos : 0 < Real.exp (-h) := Real.exp_pos (-h)
  nlinarith [div_nonneg (abs_nonneg (Real.sinh (2 * x))) hden.le]

/-- Lower bound near $0$: for $h > 0$ and $x \in [-h/2, h/2]$,
$g_0(x, h) \ge 1 - 2 h \exp(-h)$. -/
theorem one_sub_two_mul_exp_neg_le_g0 {h : ℝ} (hh : 0 < h) {x : ℝ}
    (hx : x ∈ Set.Icc (-h / 2) (h / 2)) :
    1 - 2 * h * Real.exp (-h) ≤ g0 x h := by
  have habs_x : |x| ≤ h / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [g0_zero_left hh.ne']
    have : 0 ≤ 2 * h * Real.exp (-h) := by positivity
    linarith
  · have hu_pos : 0 < |x| := abs_pos.mpr hx0
    have hcont : ContinuousOn (fun z ↦ g0 z h) (Set.Icc 0 |x|) :=
      (continuous_g0_left hh.ne').continuousOn
    have hderiv_on : ∀ z ∈ Set.Ioo 0 |x|,
        HasDerivAt (fun w ↦ g0 w h) (deriv (fun w ↦ g0 w h) z) z :=
      fun z _ ↦ (hasDerivAt_g0 hh.ne' z).deriv ▸ hasDerivAt_g0 hh.ne' z
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun z ↦ g0 z h)
      (fun z ↦ deriv (fun w ↦ g0 w h) z) hu_pos hcont hderiv_on
    have hc_Icc : c ∈ Set.Icc (-h / 2) (h / 2) :=
      ⟨by linarith [hc_mem.1], hc_mem.2.le.trans habs_x⟩
    have hc_bound : |deriv (fun w ↦ g0 w h) c| ≤ 4 * Real.exp (-h) :=
      abs_deriv_g0_le_four_mul_exp_neg hh hc_Icc
    have hg0_abs : g0 |x| h = g0 x h := by
      rcases le_total 0 x with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, g0_neg_left]
    rw [hc_eq, hg0_abs, g0_zero_left hh.ne', sub_zero, abs_div, abs_of_pos hu_pos,
      div_le_iff₀ hu_pos] at hc_bound
    have hsub : 1 - g0 x h ≤ |g0 x h - 1| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have hprod : 4 * Real.exp (-h) * |x| ≤ 2 * h * Real.exp (-h) := by
      have hexp : 0 < Real.exp (-h) := Real.exp_pos (-h)
      nlinarith
    linarith

/-- Uniform positive lower bound near $0$: for $h > 0$ and $x \in [-h/2, h/2]$,
$g_0(x, h) \ge 1 - 2 \exp(-1)$. -/
theorem one_sub_two_exp_neg_one_le_g0 {h : ℝ} (hh : 0 < h) {x : ℝ}
    (hx : x ∈ Set.Icc (-h / 2) (h / 2)) :
    1 - 2 * Real.exp (-1) ≤ g0 x h := by
  have hbase := one_sub_two_mul_exp_neg_le_g0 hh hx
  have hexp1 : h ≤ Real.exp (h - 1) := by
    linarith [Real.add_one_le_exp (h - 1)]
  have hmul : h * Real.exp (-h) ≤ Real.exp (-1) := by
    calc
      h * Real.exp (-h) ≤ Real.exp (h - 1) * Real.exp (-h) :=
        mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos (-h)).le
      _ = Real.exp (-1) := by
        rw [← Real.exp_add]
        ring_nf
  linarith

/-! ### Section 2, Part 2: Localized depth-2 kernel `kernelG0`, parameters, and bounds -/

/-- Coordinatewise inner sum $F^{(1)}(y) = \sum_{j=1}^d g_0(\gamma_1 (y_j - y^{\mathrm{desi}}_j),
h_1)$. -/
noncomputable def innerSum {d : ℕ} (γ₁ h₁ : ℝ) (y yDesi : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, g0 (γ₁ * (y j - yDesi j)) h₁

/-- Definitional unfolding of `innerSum`. -/
theorem innerSum_def {d : ℕ} (γ₁ h₁ : ℝ) (y yDesi : Fin d → ℝ) :
    innerSum γ₁ h₁ y yDesi = ∑ j : Fin d, g0 (γ₁ * (y j - yDesi j)) h₁ :=
  rfl

/-- At $y = y^{\mathrm{desi}}$ with $h_1 \neq 0$, `innerSum` evaluates to $d$. -/
@[simp]
theorem innerSum_self {d : ℕ} {γ₁ h₁ : ℝ} (hh₁ : h₁ ≠ 0) (yDesi : Fin d → ℝ) :
    innerSum γ₁ h₁ yDesi yDesi = (d : ℝ) := by
  simp [innerSum_def, g0_zero_left hh₁]

/-- Localized two-layer kernel $G_0(y, y^{\mathrm{desi}}) = g_0(\gamma_2 (\mathrm{innerSum}(y,
y^{\mathrm{desi}}) - d), h_2)$. -/
noncomputable def kernelG0 {d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ) (y yDesi : Fin d → ℝ) : ℝ :=
  g0 (γ₂ * (innerSum γ₁ h₁ y yDesi - (d : ℝ))) h₂

/-- Definitional unfolding of `kernelG0`. -/
theorem kernelG0_def {d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ) (y yDesi : Fin d → ℝ) :
    kernelG0 γ₁ h₁ γ₂ h₂ y yDesi = g0 (γ₂ * (innerSum γ₁ h₁ y yDesi - (d : ℝ))) h₂ :=
  rfl

/-- Explicit depth-$2$ neural network architecture (`NeuralArch 2 d 1`) of inner width $2d$,
intermediate dimension $1$, and outer width $2$ whose $\tanh$-evaluation realizes
`kernelG0 γ₁ h₁ γ₂ h₂ · yDesi` (smooth and nondegenerate whenever $h_1 \neq 0$ and
$h_2 \neq 0$). -/
noncomputable def depth2KernelArch {d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ) (yDesi : Fin d → ℝ) :
    NeuralArch 2 d 1 :=
  let W₁ : Matrix (Fin 1) (Fin (2 * d)) ℝ :=
    Matrix.of fun _ k ↦
      if (finProdFinEquiv.symm k).1 = 0 then 1 / (2 * Real.tanh h₁)
      else -1 / (2 * Real.tanh h₁)
  let A₁ : Matrix (Fin (2 * d)) (Fin d) ℝ :=
    Matrix.of fun k l ↦ if l = (finProdFinEquiv.symm k).2 then γ₁ else 0
  let b₁ : Fin (2 * d) → ℝ := fun k ↦
    let p := finProdFinEquiv.symm k
    if p.1 = 0 then -γ₁ * yDesi p.2 + h₁ else -γ₁ * yDesi p.2 - h₁
  let W₂ : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun _ s ↦
      if s = 0 then 1 / (2 * Real.tanh h₂) else -1 / (2 * Real.tanh h₂)
  let A₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ γ₂
  let b₂ : Fin 2 → ℝ := fun s ↦
    if s = 0 then -γ₂ * (d : ℝ) + h₂ else -γ₂ * (d : ℝ) - h₂
  NeuralArch.cons W₁ A₁ b₁ (NeuralArch.single W₂ A₂ b₂)

/-- Evaluating `depth2KernelArch` with `Real.tanh` reproduces `kernelG0` at coordinate $0$
(in particular for all $h_1 \neq 0$ and $h_2 \neq 0$). -/
@[simp, grind =]
theorem depth2KernelArch_eval {d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ) (yDesi y : Fin d → ℝ) :
    (depth2KernelArch γ₁ h₁ γ₂ h₂ yDesi).eval Real.tanh y 0 =
      kernelG0 γ₁ h₁ γ₂ h₂ y yDesi := by
  simp only [depth2KernelArch, NeuralArch.eval_cons, NeuralArch.eval_single,
    neuralLayer_apply, Matrix.of_apply]
  have hinner :
      (∑ k : Fin (2 * d),
        (if (finProdFinEquiv.symm k).1 = 0 then 1 / (2 * Real.tanh h₁)
          else -1 / (2 * Real.tanh h₁)) *
        Real.tanh (∑ l : Fin d, (if l = (finProdFinEquiv.symm k).2 then γ₁ else 0) * y l +
          (if (finProdFinEquiv.symm k).1 = 0 then -γ₁ * yDesi (finProdFinEquiv.symm k).2 + h₁
            else -γ₁ * yDesi (finProdFinEquiv.symm k).2 - h₁))) =
      innerSum γ₁ h₁ y yDesi := by
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
      one_ne_zero, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    rw [← Finset.sum_add_distrib, innerSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [g0_def]
    ring_nf
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
    one_ne_zero, ↓reduceIte, hinner, kernelG0_def, g0_def]
  ring_nf

/-- Explicit choice of outer shift parameter
$h_2 = \frac{d}{d + 1}\left(1 - \frac{d}{\cosh(2 \lambda \Delta \gamma_1)}\right)\gamma_2$. -/
noncomputable def h2Param (d : ℕ) (lam Δ γ₁ γ₂ : ℝ) : ℝ :=
  ((d : ℝ) / ((d : ℝ) + 1)) * (1 - (d : ℝ) / Real.cosh (2 * lam * Δ * γ₁)) * γ₂

/-- Definitional unfolding of `h2Param`. -/
theorem h2Param_def (d : ℕ) (lam Δ γ₁ γ₂ : ℝ) :
    h2Param d lam Δ γ₁ γ₂ =
      ((d : ℝ) / ((d : ℝ) + 1)) * (1 - (d : ℝ) / Real.cosh (2 * lam * Δ * γ₁)) * γ₂ :=
  rfl

/-- Exponential decay rate parameter
$\kappa(\gamma_1) = \frac{d + 1}{d}\frac{1}{1 - d / \cosh(2 \lambda \Delta \gamma_1)}
(1 - 4 \exp(-2 (\mu - 1) \lambda \Delta \gamma_1)) - 1$. -/
noncomputable def kappaParam (d : ℕ) (μ lam Δ γ₁ : ℝ) : ℝ :=
  (((d : ℝ) + 1) / (d : ℝ)) * (1 / (1 - (d : ℝ) / Real.cosh (2 * lam * Δ * γ₁))) *
    (1 - 4 * Real.exp (-2 * (μ - 1) * lam * Δ * γ₁)) - 1

/-- Definitional unfolding of `kappaParam`. -/
theorem kappaParam_def (d : ℕ) (μ lam Δ γ₁ : ℝ) :
    kappaParam d μ lam Δ γ₁ =
      (((d : ℝ) + 1) / (d : ℝ)) * (1 / (1 - (d : ℝ) / Real.cosh (2 * lam * Δ * γ₁))) *
        (1 - 4 * Real.exp (-2 * (μ - 1) * lam * Δ * γ₁)) - 1 :=
  rfl

/-- For $d \ge 1$ and $x \ge d / 2$, $d < \cosh(2x)$. -/
theorem lt_cosh_two_mul_of_half_le {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : (d : ℝ) / 2 ≤ x) :
    (d : ℝ) < Real.cosh (2 * x) := by
  have h2x : (d : ℝ) ≤ 2 * x := by linarith
  rcases eq_or_lt_of_le hd with rfl | hd2
  · push_cast at h2x ⊢
    exact one_lt_cosh_of_ne_zero (by linarith)
  · have hlt := mul_cosh_div_lt_cosh hd2 h2x
    have hc1 : 1 ≤ Real.cosh ((2 * x) / d) := Real.one_le_cosh _
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_lt_of_lt hd2)
    nlinarith

/-- For $d \ge 1$ and $x \ge d / 2$, $0 < 1 - d / \cosh(2x)$. -/
theorem one_sub_div_cosh_pos {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : (d : ℝ) / 2 ≤ x) :
    0 < 1 - (d : ℝ) / Real.cosh (2 * x) := by
  rw [sub_pos, div_lt_one (Real.cosh_pos (2 * x))]
  exact lt_cosh_two_mul_of_half_le hd hx

/-- Positivity of `h2Param d lam Δ γ₁ γ₂` when $d \ge 1$, $\lambda \Delta \gamma_1 \ge d / 2$,
and $\gamma_2 > 0$. -/
theorem h2Param_pos {d : ℕ} (hd : 1 ≤ d) {lam Δ γ₁ γ₂ : ℝ}
    (hh₁ : (d : ℝ) / 2 ≤ lam * Δ * γ₁) (hγ₂ : 0 < γ₂) :
    0 < h2Param d lam Δ γ₁ γ₂ := by
  rw [h2Param_def]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hc_pos : 0 < 1 - (d : ℝ) / Real.cosh (2 * lam * Δ * γ₁) := by
    rw [show 2 * lam * Δ * γ₁ = 2 * (lam * Δ * γ₁) by ring]
    exact one_sub_div_cosh_pos hd hh₁
  positivity

/-- For $h_2 > 0$, `kernelG0` is strictly positive everywhere. -/
theorem kernelG0_pos {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ} (hh₂ : 0 < h₂) (y yDesi : Fin d → ℝ) :
    0 < kernelG0 γ₁ h₁ γ₂ h₂ y yDesi :=
  g0_pos hh₂ _

/-- For $h_2 > 0$, `kernelG0` is nonnegative everywhere. -/
theorem kernelG0_nonneg {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ} (hh₂ : 0 < h₂) (y yDesi : Fin d → ℝ) :
    0 ≤ kernelG0 γ₁ h₁ γ₂ h₂ y yDesi :=
  (kernelG0_pos hh₂ y yDesi).le

/-- Peak normalization on the diagonal: $G_0(y^{\mathrm{desi}}, y^{\mathrm{desi}}) = 1$ whenever
$h_1 \neq 0$ and $h_2 \neq 0$. -/
@[simp]
theorem kernelG0_self {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (yDesi : Fin d → ℝ) :
    kernelG0 γ₁ h₁ γ₂ h₂ yDesi yDesi = 1 := by
  rw [kernelG0_def, innerSum_self hh₁ yDesi, sub_self, mul_zero, g0_zero_left hh₂]

/-- Symmetry of the localized kernel: $G_0(x, y) = G_0(y, x)$. -/
theorem kernelG0_comm {d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ) (x y : Fin d → ℝ) :
    kernelG0 γ₁ h₁ γ₂ h₂ x y = kernelG0 γ₁ h₁ γ₂ h₂ y x := by
  have hsum : innerSum γ₁ h₁ x y = innerSum γ₁ h₁ y x := by
    simp only [innerSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show γ₁ * (x j - y j) = -(γ₁ * (y j - x j)) by ring, g0_neg_left]
  rw [kernelG0_def, kernelG0_def, hsum]

/-- For $h_2 > 0$, $G_0(x, y) \le 1$ for all $x, y \in \mathrm{Fin}\, d \to \mathbb{R}$. -/
theorem kernelG0_le_one {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ} (hh₂ : 0 < h₂) (x y : Fin d → ℝ) :
    kernelG0 γ₁ h₁ γ₂ h₂ x y ≤ 1 :=
  g0_le_one hh₂ _

/-- Strict peak property: for positive parameters $\gamma_1, h_1, \gamma_2, h_2 > 0$ and $x \neq y$,
$G_0(x, y) < 1$. -/
theorem kernelG0_lt_one_of_ne {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂)
    {x y : Fin d → ℝ} (hxy : x ≠ y) :
    kernelG0 γ₁ h₁ γ₂ h₂ x y < 1 := by
  rw [kernelG0_def]
  apply g0_lt_one_of_ne_zero hh₂
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
  have hlt : g0 (γ₁ * (x j₀ - y j₀)) h₁ < 1 :=
    g0_lt_one_of_ne_zero hh₁ (mul_ne_zero hγ₁.ne' (sub_ne_zero.mpr hj₀))
  have hsum_lt : innerSum γ₁ h₁ x y < (d : ℝ) := by
    have hd_eq : (d : ℝ) = ∑ _ : Fin d, (1 : ℝ) := by simp
    rw [innerSum_def, hd_eq]
    exact Finset.sum_lt_sum (fun j _ ↦ g0_le_one hh₁ _) ⟨j₀, Finset.mem_univ j₀, hlt⟩
  exact mul_ne_zero hγ₂.ne' (sub_ne_zero.mpr hsum_lt.ne)

/-- Joint $C^n$ smoothness of $(x, y) \mapsto G_0(x, y)$ whenever $h_1 \neq 0$ and $h_2 \neq 0$. -/
theorem contDiff_kernelG0 {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ kernelG0 γ₁ h₁ γ₂ h₂ p.1 p.2) := by
  have hinner : ContDiff ℝ n
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ innerSum γ₁ h₁ p.1 p.2) := by
    simp only [innerSum_def]
    refine ContDiff.sum fun j _ ↦ (contDiff_g0_left hh₁).comp ?_
    exact contDiff_const.mul
      (((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).comp contDiff_fst).sub
        ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).comp contDiff_snd))
  exact (contDiff_g0_left hh₂).comp (contDiff_const.mul (hinner.sub contDiff_const))

/-- Joint continuity of $(x, y) \mapsto G_0(x, y)$ whenever $h_1 \neq 0$ and $h_2 \neq 0$. -/
theorem continuous_kernelG0 {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ kernelG0 γ₁ h₁ γ₂ h₂ p.1 p.2) :=
  (contDiff_kernelG0 hh₁ hh₂ (n := 0)).continuous

private lemma tendsto_cosh_atTop : Filter.Tendsto Real.cosh Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun x ↦ ?_)
    (Real.tendsto_exp_atTop.atTop_div_const zero_lt_two)
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-x)]

/-- Asymptotic limit $\lim_{\gamma_1 \to \infty} \kappa(\gamma_1) = 1 / d$ for $d \ge 1$,
$\mu > 1$, $\lambda > 0$, and $\Delta > 0$. -/
theorem tendsto_kappaParam_atTop {d : ℕ} (hd : 1 ≤ d) {μ lam Δ : ℝ}
    (hμ : 1 < μ) (hlam : 0 < lam) (hΔ : 0 < Δ) :
    Filter.Tendsto (fun γ₁ ↦ kappaParam d μ lam Δ γ₁) Filter.atTop (nhds (1 / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hpos1 : 0 < 2 * lam * Δ := by positivity
  have hpos2 : 0 < 2 * (μ - 1) * lam * Δ := by
    have : 0 < μ - 1 := sub_pos.mpr hμ
    positivity
  have hcosh : Filter.Tendsto (fun γ₁ ↦ Real.cosh (2 * lam * Δ * γ₁))
      Filter.atTop Filter.atTop :=
    tendsto_cosh_atTop.comp (Filter.tendsto_id.const_mul_atTop hpos1)
  have hdiv0 : Filter.Tendsto (fun γ₁ ↦ (d : ℝ) / Real.cosh (2 * lam * Δ * γ₁))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hcosh
  have hfac1 : Filter.Tendsto
      (fun γ₁ ↦ 1 / (1 - (d : ℝ) / Real.cosh (2 * lam * Δ * γ₁)))
      Filter.atTop (nhds 1) := by
    have hsub : Filter.Tendsto
        (fun γ₁ ↦ (1 : ℝ) - (d : ℝ) / Real.cosh (2 * lam * Δ * γ₁))
        Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hdiv0
    simpa only [one_div, sub_zero, inv_one] using hsub.inv₀ (by norm_num)
  have hexp0 : Filter.Tendsto (fun γ₁ ↦ Real.exp (-2 * (μ - 1) * lam * Δ * γ₁))
      Filter.atTop (nhds 0) := by
    have hneg : Filter.Tendsto (fun γ₁ ↦ -2 * (μ - 1) * lam * Δ * γ₁)
        Filter.atTop Filter.atBot := by
      have heq : (fun γ₁ ↦ -2 * (μ - 1) * lam * Δ * γ₁) =
          fun γ₁ ↦ -(2 * (μ - 1) * lam * Δ * γ₁) := by ext; ring
      rw [heq]
      exact Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.const_mul_atTop hpos2)
    exact Real.tendsto_exp_atBot.comp hneg
  have hfac2 : Filter.Tendsto
      (fun γ₁ ↦ 1 - 4 * Real.exp (-2 * (μ - 1) * lam * Δ * γ₁))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (hexp0.const_mul 4)
  have hlim_eq : (((d : ℝ) + 1) / (d : ℝ)) * 1 * 1 - 1 = 1 / (d : ℝ) := by
    field_simp [hd_pos.ne']
    ring
  rw [← hlim_eq]
  exact (((tendsto_const_nhds.mul hfac1).mul hfac2).sub tendsto_const_nhds)

/-- Existence of a scaling factor $\gamma_1 > 0$ satisfying both $\lambda \Delta \gamma_1 \ge
d / 2$ and $\kappa(\gamma_1) > 0$ whenever $d \ge 1$, $\mu > 1$, $\lambda > 0$, and
$\Delta > 0$. -/
theorem exists_gamma1_kappaParam_pos {d : ℕ} (hd : 1 ≤ d) {μ lam Δ : ℝ}
    (hμ : 1 < μ) (hlam : 0 < lam) (hΔ : 0 < Δ) :
    ∃ γ₁ > 0, (d : ℝ) / 2 ≤ lam * Δ * γ₁ ∧ 0 < kappaParam d μ lam Δ γ₁ := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hlim := tendsto_kappaParam_atTop hd hμ hlam hΔ
  have hev1 : ∀ᶠ γ₁ in Filter.atTop, 0 < kappaParam d μ lam Δ γ₁ :=
    hlim.eventually (Ioi_mem_nhds (one_div_pos.mpr hd_pos))
  have hev2 : ∀ᶠ γ₁ : ℝ in Filter.atTop, (0 : ℝ) < γ₁ := Filter.eventually_gt_atTop 0
  have hev3 : ∀ᶠ γ₁ : ℝ in Filter.atTop, (d : ℝ) / 2 ≤ lam * Δ * γ₁ := by
    have hld : 0 < lam * Δ := mul_pos hlam hΔ
    filter_upwards [Filter.eventually_ge_atTop (((d : ℝ) / 2) / (lam * Δ))] with γ₁ hγ₁
    have := mul_le_mul_of_nonneg_left hγ₁ hld.le
    rwa [mul_div_cancel₀ _ hld.ne'] at this
  obtain ⟨γ₁, h1, h2, h3⟩ := (hev2.and (hev3.and hev1)).exists
  exact ⟨γ₁, h1, h2, h3⟩

/-- Intermediate hyperbolic-cosine ratio upper bound on $G_0(y, y^{\mathrm{desi}})$ when
$\|y - y^{\mathrm{desi}}\|_\infty \ge \mu \lambda \Delta$ and $h_1 = \lambda \Delta \gamma_1$. -/
theorem kernelG0_le_cosh_ratio_of_norm_ge {d : ℕ} (hd : 1 ≤ d)
    {μ lam Δ γ₁ γ₂ h₂ : ℝ} (hμ : 1 < μ) (hlam : 0 < lam) (hΔ : 0 < Δ)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂)
    (hexp : 0 ≤ 1 - 4 * Real.exp (-2 * (μ - 1) * lam * Δ * γ₁))
    {y yDesi : Fin d → ℝ} (hdist : μ * lam * Δ ≤ ‖y - yDesi‖) :
    kernelG0 γ₁ (lam * Δ * γ₁) γ₂ h₂ y yDesi ≤
      (1 + Real.cosh (2 * h₂)) /
        (Real.cosh (2 * γ₂ * (1 - 4 * Real.exp (-2 * (μ - 1) * lam * Δ * γ₁))) +
          Real.cosh (2 * h₂)) := by
  have hne_univ : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, Nat.zero_lt_of_lt hd⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀_sup⟩ := Finset.exists_mem_eq_sup Finset.univ hne_univ fun j ↦ ‖(y - yDesi) j‖₊
  have hj₀_norm : ‖y - yDesi‖ = |y j₀ - yDesi j₀| := by
    rw [Pi.norm_def, hj₀_sup]
    simp [Real.norm_eq_abs]
  have hj₀_ge : μ * lam * Δ ≤ |y j₀ - yDesi j₀| := hj₀_norm ▸ hdist
  set h₁ := lam * Δ * γ₁
  have hh₁_pos : 0 < h₁ := mul_pos (mul_pos hlam hΔ) hγ₁
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  have hr_nonneg : 0 ≤ μ * h₁ := mul_nonneg hμ_pos.le hh₁_pos.le
  have hrx : μ * h₁ ≤ |γ₁ * (y j₀ - yDesi j₀)| := by
    rw [abs_mul, abs_of_pos hγ₁]
    calc
      μ * h₁ = γ₁ * (μ * lam * Δ) := by ring
      _ ≤ γ₁ * |y j₀ - yDesi j₀| := mul_le_mul_of_nonneg_left hj₀_ge hγ₁.le
  have hg0_j₀ : g0 (γ₁ * (y j₀ - yDesi j₀)) h₁ ≤
      4 * Real.exp (-2 * (μ - 1) * lam * Δ * γ₁) := by
    have h1 := g0_le_two_add_two_cosh_mul_exp hh₁_pos hr_nonneg hrx
    have h2 : 2 + 2 * Real.cosh (2 * h₁) ≤ 4 * Real.exp (2 * h₁) := by
      rw [Real.cosh_eq (2 * h₁)]
      have hexp_ge : 1 ≤ Real.exp (2 * h₁) := Real.one_le_exp (by positivity)
      have hexp_le : Real.exp (-(2 * h₁)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    refine h1.trans ?_
    calc
      (2 + 2 * Real.cosh (2 * h₁)) * Real.exp (-2 * (μ * h₁))
        ≤ (4 * Real.exp (2 * h₁)) * Real.exp (-2 * (μ * h₁)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = 4 * Real.exp (-2 * (μ - 1) * lam * Δ * γ₁) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hsum_le : innerSum γ₁ h₁ y yDesi ≤
      4 * Real.exp (-2 * (μ - 1) * lam * Δ * γ₁) + ((d : ℝ) - 1) := by
    rw [innerSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have herase : ∑ j ∈ Finset.univ.erase j₀, g0 (γ₁ * (y j - yDesi j)) h₁ ≤ (d : ℝ) - 1 := by
      have hle : ∑ j ∈ Finset.univ.erase j₀, g0 (γ₁ * (y j - yDesi j)) h₁ ≤
          ∑ _ ∈ Finset.univ.erase j₀, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ g0_le_one hh₁_pos _
      refine hle.trans_eq ?_
      simp [Finset.card_erase_of_mem (Finset.mem_univ j₀), hd]
    linarith
  have hdiff_ge : 1 - 4 * Real.exp (-2 * (μ - 1) * lam * Δ * γ₁) ≤
      (d : ℝ) - innerSum γ₁ h₁ y yDesi := by linarith
  have habs_arg : |γ₂ * (1 - 4 * Real.exp (-2 * (μ - 1) * lam * Δ * γ₁))| ≤
      |γ₂ * (innerSum γ₁ h₁ y yDesi - (d : ℝ))| := by
    rw [abs_of_nonneg (mul_nonneg hγ₂.le hexp),
      show γ₂ * (innerSum γ₁ h₁ y yDesi - (d : ℝ)) = -(γ₂ * ((d : ℝ) - innerSum γ₁ h₁ y yDesi))
        by ring, abs_neg, abs_of_nonneg (mul_nonneg hγ₂.le (hexp.trans hdiff_ge))]
    exact mul_le_mul_of_nonneg_left hdiff_ge hγ₂.le
  rw [kernelG0_def]
  refine (g0_anti_abs hh₂ habs_arg).trans_eq ?_
  rw [g0_eq_one_add_cosh_div hh₂.ne', ← mul_assoc]

/-- Off-diagonal exponential decay of $G_0(y, y^{\mathrm{desi}})$: when $d \ge 1$, $\mu > 1$,
$\lambda, \Delta, \gamma_1, \gamma_2 > 0$, $\lambda \Delta \gamma_1 \ge d / 2$,
$\kappa(\gamma_1) > 0$, and $\|y - y^{\mathrm{desi}}\|_\infty \ge \mu \lambda \Delta$, we have
$G_0(y, y^{\mathrm{desi}}) \le 4 \exp(-2 \kappa(\gamma_1) h_2)$. -/
theorem kernelG0_le_four_mul_exp_of_norm_ge {d : ℕ} (hd : 1 ≤ d)
    {μ lam Δ γ₁ γ₂ : ℝ} (hμ : 1 < μ) (hlam : 0 < lam) (hΔ : 0 < Δ)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hh₁ : (d : ℝ) / 2 ≤ lam * Δ * γ₁)
    (hκ : 0 < kappaParam d μ lam Δ γ₁)
    {y yDesi : Fin d → ℝ} (hdist : μ * lam * Δ ≤ ‖y - yDesi‖) :
    kernelG0 γ₁ (lam * Δ * γ₁) γ₂ (h2Param d lam Δ γ₁ γ₂) y yDesi ≤
      4 * Real.exp (-2 * kappaParam d μ lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hc_pos : 0 < 1 - (d : ℝ) / Real.cosh (2 * lam * Δ * γ₁) := by
    rw [show 2 * lam * Δ * γ₁ = 2 * (lam * Δ * γ₁) by ring]
    exact one_sub_div_cosh_pos hd hh₁
  have hh₂_pos : 0 < h2Param d lam Δ γ₁ γ₂ := h2Param_pos hd hh₁ hγ₂
  set E := 1 - 4 * Real.exp (-2 * (μ - 1) * lam * Δ * γ₁)
  have hexp : 0 ≤ E := by
    have hκ1 : 1 < (((d : ℝ) + 1) / (d : ℝ)) *
        (1 / (1 - (d : ℝ) / Real.cosh (2 * lam * Δ * γ₁))) * E := by
      rw [kappaParam_def] at hκ
      linarith
    have hfac_pos : 0 < (((d : ℝ) + 1) / (d : ℝ)) *
        (1 / (1 - (d : ℝ) / Real.cosh (2 * lam * Δ * γ₁))) := by positivity
    nlinarith
  have hratio := kernelG0_le_cosh_ratio_of_norm_ge hd hμ hlam hΔ hγ₁ hγ₂ hh₂_pos hexp hdist
  set h₂ := h2Param d lam Δ γ₁ γ₂
  set κ := kappaParam d μ lam Δ γ₁
  have hprod_eq : 2 * γ₂ * E = 2 * (κ + 1) * h₂ := by
    have hκ_eq : κ + 1 = (((d : ℝ) + 1) / (d : ℝ)) *
        (1 / (1 - (d : ℝ) / Real.cosh (2 * lam * Δ * γ₁))) * E := by
      simp only [κ, kappaParam_def]
      ring
    rw [hκ_eq]
    simp only [h₂, h2Param_def]
    generalize 1 - (d : ℝ) / Real.cosh (2 * lam * Δ * γ₁) = c₀ at hc_pos ⊢
    field_simp [hd_pos.ne', hc_pos.ne']
  refine hratio.trans ?_
  rw [hprod_eq]
  have hnum_le : 1 + Real.cosh (2 * h₂) ≤ 2 * Real.exp (2 * h₂) := by
    rw [Real.cosh_eq (2 * h₂)]
    have h1 : 1 ≤ Real.exp (2 * h₂) := Real.one_le_exp (by positivity)
    have h2 : Real.exp (-(2 * h₂)) ≤ Real.exp (2 * h₂) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hden_ge : Real.exp (2 * (κ + 1) * h₂) / 2 ≤
      Real.cosh (2 * (κ + 1) * h₂) + Real.cosh (2 * h₂) := by
    rw [Real.cosh_eq (2 * (κ + 1) * h₂)]
    linarith [Real.exp_pos (-(2 * (κ + 1) * h₂)), Real.cosh_pos (2 * h₂)]
  have hexp_pos : 0 < Real.exp (2 * (κ + 1) * h₂) := Real.exp_pos _
  calc
    (1 + Real.cosh (2 * h₂)) / (Real.cosh (2 * (κ + 1) * h₂) + Real.cosh (2 * h₂))
      ≤ (2 * Real.exp (2 * h₂)) / (Real.exp (2 * (κ + 1) * h₂) / 2) :=
        div_le_div₀ (by positivity) hnum_le (half_pos hexp_pos) hden_ge
    _ = 4 * Real.exp (-2 * κ * h₂) := by
        rw [div_div_eq_mul_div, mul_comm _ 2, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num,
          mul_div_assoc, ← Real.exp_sub]
        congr 2
        ring

/-- Near-center lower bound on $G_0(y, y^{\mathrm{desi}})$: when $d \ge 1$,
$\lambda, \Delta, \gamma_1, \gamma_2 > 0$, $\lambda \Delta \gamma_1 \ge d / 2$, and
$\|y - y^{\mathrm{desi}}\|_\infty \le \lambda \Delta / d$, we have
$G_0(y, y^{\mathrm{desi}}) \ge 1 / 2$. -/
theorem half_le_kernelG0_of_norm_le {d : ℕ} (hd : 1 ≤ d)
    {lam Δ γ₁ γ₂ : ℝ} (hlam : 0 < lam) (hΔ : 0 < Δ)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hh₁ : (d : ℝ) / 2 ≤ lam * Δ * γ₁)
    {y yDesi : Fin d → ℝ} (hdist : ‖y - yDesi‖ ≤ lam * Δ / (d : ℝ)) :
    (1 : ℝ) / 2 ≤ kernelG0 γ₁ (lam * Δ * γ₁) γ₂ (h2Param d lam Δ γ₁ γ₂) y yDesi := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  set h₁ := lam * Δ * γ₁
  have hh₁_pos : 0 < h₁ := mul_pos (mul_pos hlam hΔ) hγ₁
  have hh₂_pos : 0 < h2Param d lam Δ γ₁ γ₂ := h2Param_pos hd hh₁ hγ₂
  have hcoord : ∀ j : Fin d,
      ((d : ℝ) / ((d : ℝ) + 1)) * (1 + 1 / Real.cosh (2 * h₁)) ≤
        g0 (γ₁ * (y j - yDesi j)) h₁ := by
    intro j
    have hj_le : |y j - yDesi j| ≤ lam * Δ / (d : ℝ) := by
      have hpi : ‖(y - yDesi) j‖ ≤ ‖y - yDesi‖ := norm_le_pi_norm (y - yDesi) j
      rw [Pi.sub_apply, Real.norm_eq_abs] at hpi
      exact hpi.trans hdist
    have harg_le : |γ₁ * (y j - yDesi j)| ≤ |h₁ / (d : ℝ)| := by
      rw [abs_mul, abs_of_pos hγ₁, abs_of_pos (div_pos hh₁_pos hd_pos)]
      calc
        γ₁ * |y j - yDesi j| ≤ γ₁ * (lam * Δ / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hj_le hγ₁.le
        _ = h₁ / (d : ℝ) := by ring
    refine le_trans ?_ (g0_anti_abs hh₁_pos harg_le)
    rw [g0_eq_one_add_cosh_div hh₁_pos.ne' (h₁ / d)]
    have h2h₁ : (d : ℝ) ≤ 2 * h₁ := by linarith
    have hcosh_le : Real.cosh (2 * (h₁ / d)) ≤ (1 / (d : ℝ)) * Real.cosh (2 * h₁) := by
      rw [show 2 * (h₁ / (d : ℝ)) = (2 * h₁) / (d : ℝ) by ring]
      exact cosh_div_le_inv_mul_cosh_of_one_le hd h2h₁
    have hch_pos : 0 < Real.cosh (2 * h₁) := Real.cosh_pos (2 * h₁)
    have hden_pos : 0 < Real.cosh (2 * (h₁ / d)) + Real.cosh (2 * h₁) :=
      add_pos (Real.cosh_pos _) hch_pos
    calc
      ((d : ℝ) / ((d : ℝ) + 1)) * (1 + 1 / Real.cosh (2 * h₁))
        = (1 + Real.cosh (2 * h₁)) / ((1 / (d : ℝ)) * Real.cosh (2 * h₁) + Real.cosh (2 * h₁)) := by
          field_simp [hd_pos.ne', hch_pos.ne']
          ring
      _ ≤ (1 + Real.cosh (2 * h₁)) / (Real.cosh (2 * (h₁ / d)) + Real.cosh (2 * h₁)) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
  have hsum_ge :
      (d : ℝ) * (((d : ℝ) / ((d : ℝ) + 1)) * (1 + 1 / Real.cosh (2 * h₁))) ≤
        innerSum γ₁ h₁ y yDesi := by
    rw [innerSum_def]
    have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcoord j
    simpa using hle
  have hsum_le : innerSum γ₁ h₁ y yDesi ≤ (d : ℝ) := by
    rw [innerSum_def]
    have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      g0_le_one hh₁_pos (γ₁ * (y j - yDesi j))
    simpa using hle
  have hdiff_le : (d : ℝ) - innerSum γ₁ h₁ y yDesi ≤
      ((d : ℝ) / ((d : ℝ) + 1)) * (1 - (d : ℝ) / Real.cosh (2 * h₁)) := by
    have hid : (d : ℝ) - (d : ℝ) * (((d : ℝ) / ((d : ℝ) + 1)) * (1 + 1 / Real.cosh (2 * h₁))) =
        ((d : ℝ) / ((d : ℝ) + 1)) * (1 - (d : ℝ) / Real.cosh (2 * h₁)) := by
      have hch_ne : Real.cosh (2 * h₁) ≠ 0 := (Real.cosh_pos (2 * h₁)).ne'
      field_simp [hch_ne]
      ring
    linarith
  set h₂ := h2Param d lam Δ γ₁ γ₂
  have habs_le : |γ₂ * (innerSum γ₁ h₁ y yDesi - (d : ℝ))| ≤ |h₂| := by
    rw [show γ₂ * (innerSum γ₁ h₁ y yDesi - (d : ℝ)) =
      -(γ₂ * ((d : ℝ) - innerSum γ₁ h₁ y yDesi)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hγ₂.le (sub_nonneg.mpr hsum_le)), abs_of_pos hh₂_pos]
    calc
      γ₂ * ((d : ℝ) - innerSum γ₁ h₁ y yDesi)
        ≤ γ₂ * (((d : ℝ) / ((d : ℝ) + 1)) * (1 - (d : ℝ) / Real.cosh (2 * h₁))) :=
          mul_le_mul_of_nonneg_left hdiff_le hγ₂.le
      _ = h₂ := by
          simp only [h₂, h2Param_def]
          rw [show 2 * h₁ = 2 * lam * Δ * γ₁ by dsimp [h₁]; ring]
          ring
  rw [kernelG0_def]
  exact (half_le_g0_self hh₂_pos).trans (g0_anti_abs hh₂_pos habs_le)

/-- Near-center defect bound: when $d \ge 1$, $\lambda, \Delta, \gamma_1, \gamma_2 > 0$,
$\lambda \Delta \gamma_1 \ge d / 2$, and $\|y - y^{\mathrm{desi}}\|_\infty \le \lambda \Delta / d$,
we have $1 - G_0(y, y^{\mathrm{desi}}) \le 1 / 2$. -/
theorem one_sub_kernelG0_le_half_of_norm_le {d : ℕ} (hd : 1 ≤ d)
    {lam Δ γ₁ γ₂ : ℝ} (hlam : 0 < lam) (hΔ : 0 < Δ)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hh₁ : (d : ℝ) / 2 ≤ lam * Δ * γ₁)
    {y yDesi : Fin d → ℝ} (hdist : ‖y - yDesi‖ ≤ lam * Δ / (d : ℝ)) :
    1 - kernelG0 γ₁ (lam * Δ * γ₁) γ₂ (h2Param d lam Δ γ₁ γ₂) y yDesi ≤ (1 : ℝ) / 2 := by
  linarith [half_le_kernelG0_of_norm_le hd hlam hΔ hγ₁ hγ₂ hh₁ hdist]

end Papers.arxiv_2607_21112
