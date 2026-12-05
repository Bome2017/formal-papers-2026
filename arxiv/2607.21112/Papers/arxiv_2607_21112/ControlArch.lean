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

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2607_21112.Trajectories
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Depth-$2$ and Depth-$\ge 2$ Control Architectures & Uniform A Priori Bounds (`arXiv:2607.21112`)

Control-architecture and regularity foundations for Section 4 (`\label{thm3}` and
`\label{aprioristeuerbar}`) of Martin Gugat, *"Exact ensemble controllability for neural
differential equations via neural interpolation"* (`arXiv:2607.21112`).

We construct the explicit depth-$2$ $\tanh$ neural network realizing the kernel-sum feedback
vector field $F(t, y) = \sum_{j=1}^N G_0(y, y^{\mathrm{desi}, j}(t)) w^j(t)$ with time-independent
$(W^{(1)}, A^{(1)}, A^{(2)}, b^{(2)})$, $2 N$-column time-varying outer matrix $W^{(2)}(t)$, and
time-varying inner bias $b^{(1)}(t)$; introduce time-independent identity-weight $\tanh$ prefix
layers (`prependTanhLayers` / `iterTanh`) extending the architecture to arbitrary depth
$d_e \ge 2$; prove $C^m$ regularity of $W^{(2)}(t)$ and $b^{(1)}(t)$; and establish the uniform
`Seminorm` a priori bound (`exists_uniform_controllability_apriori_bound`) whose constant $C_N$
depends only on $(d, N, L, \Delta, \varepsilon, p)$ and holds uniformly across all
$2\Delta$-separated trajectories.

## Main declarations

- `Papers.arxiv_2607_21112.innerWeightMatrix2Nd`,
  `Papers.arxiv_2607_21112.innerInputMatrix2Nd`,
  `Papers.arxiv_2607_21112.innerBiasVec2Nd`,
  `Papers.arxiv_2607_21112.outerInputMatrix2N`,
  `Papers.arxiv_2607_21112.outerBiasVec2N`,
  `Papers.arxiv_2607_21112.depth2ControlArch`, and
  `Papers.arxiv_2607_21112.depth2ControlArch_eval`: explicit depth-$2$ control architecture
  exposing all six layer parameters and proving pointwise agreement with `neuralInterpolant`.
- `Papers.arxiv_2607_21112.iterTanh`, `Papers.arxiv_2607_21112.prependTanhLayers`,
  `Papers.arxiv_2607_21112.injective_iterTanh`,
  `Papers.arxiv_2607_21112.lipschitzWith_iterTanh`, and
  `Papers.arxiv_2607_21112.contDiff_iterTanh`: injective $1$-Lipschitz smooth prefix layers
  for arbitrary network depth $d_e \ge 2$.
- `Papers.arxiv_2607_21112.timeVaryingForcing`,
  `Papers.arxiv_2607_21112.timeVaryingWeights`, and
  `Papers.arxiv_2607_21112.timeVaryingField`: time-varying ODE forcing, collocation controls
  $w^j(t)$, and neural feedback vector field $F(t, y)$.
- `Papers.arxiv_2607_21112.contDiffOn_timeVaryingWeights_apply`,
  `Papers.arxiv_2607_21112.contDiffOn_outerWeightMatrix2N_timeVaryingWeights`,
  `Papers.arxiv_2607_21112.contDiffOn_innerBiasVec2Nd`,
  `Papers.arxiv_2607_21112.norm_timeVaryingWeights_le`,
  `Papers.arxiv_2607_21112.exists_seminorm_outerWeightMatrix2N_bound`, and
  `Papers.arxiv_2607_21112.exists_uniform_controllability_apriori_bound`: $C^m$ regularity of
  controls, uniform sup-norm weight estimate, and uniform `Seminorm` a priori bound independent of
  the trajectory realization.

## Source correspondence

- `\label{sec:exact}`, `\label{aprioristeuerbar}`:
  `Papers.arxiv_2607_21112.depth2ControlArch`,
  `Papers.arxiv_2607_21112.prependTanhLayers`,
  `Papers.arxiv_2607_21112.timeVaryingWeights`,
  `Papers.arxiv_2607_21112.timeVaryingField`,
  `Papers.arxiv_2607_21112.contDiffOn_outerWeightMatrix2N_timeVaryingWeights`,
  `Papers.arxiv_2607_21112.exists_uniform_controllability_apriori_bound`.

## Formalization Notes

- Realizing the kernel-sum vector field $F(t, y) = \sum_{j=1}^N G_0(y, y^{\mathrm{desi}, j}(t))
  w^j(t)$ as a single depth-$2$ network uses $2 N d$ columns in $W^{(1)}$ ($2 d$ columns per
  bump $G_0$) and a time-varying inner bias $b^{(1)}(t)$ encoding the moving centers
  $y^{\mathrm{desi}, j}(t)$, while $(W^{(1)}, A^{(1)}, A^{(2)}, b^{(2)})$ are time-independent
  (see `not_time_independent_layer1_for_kernel_sum` in `Controllability.lean` and
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2607_21112

open scoped Matrix Matrix.Norms.Elementwise

/-! ### Part 1: Explicit depth-2 and depth-$\ge 2$ control architectures -/

/-- Time-independent $N \times (2 N d)$ inner weight matrix $W^{(1)}$ of the depth-$2$ neural
interpolant, depending only on $h_1$. -/
noncomputable def innerWeightMatrix2Nd {N d : ℕ} (h₁ : ℝ) :
    Matrix (Fin N) (Fin (2 * N * d)) ℝ :=
  let e₁ : (Fin 2 × Fin N) × Fin d ≃ Fin (2 * N * d) :=
    (finProdFinEquiv.prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv
  Matrix.of fun j k ↦
    if (e₁.symm k).1.2 = j then
      if (e₁.symm k).1.1 = 0 then 1 / (2 * Real.tanh h₁) else -1 / (2 * Real.tanh h₁)
    else 0

/-- Definitional unfolding of `innerWeightMatrix2Nd`. -/
theorem innerWeightMatrix2Nd_def {N d : ℕ} (h₁ : ℝ) :
    innerWeightMatrix2Nd (N := N) (d := d) h₁ =
      let e₁ : (Fin 2 × Fin N) × Fin d ≃ Fin (2 * N * d) :=
        (finProdFinEquiv.prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv
      Matrix.of fun j k ↦
        if (e₁.symm k).1.2 = j then
          if (e₁.symm k).1.1 = 0 then 1 / (2 * Real.tanh h₁) else -1 / (2 * Real.tanh h₁)
        else 0 := by
  rfl

/-- Time-independent $(2 N d) \times d$ inner input matrix $A^{(1)}$, depending only on
$\gamma_1$. -/
def innerInputMatrix2Nd {N d : ℕ} (γ₁ : ℝ) : Matrix (Fin (2 * N * d)) (Fin d) ℝ :=
  let e₁ : (Fin 2 × Fin N) × Fin d ≃ Fin (2 * N * d) :=
    (finProdFinEquiv.prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv
  Matrix.of fun k l ↦ if l = (e₁.symm k).2 then γ₁ else 0

/-- Definitional unfolding of `innerInputMatrix2Nd`. -/
theorem innerInputMatrix2Nd_def {N d : ℕ} (γ₁ : ℝ) :
    innerInputMatrix2Nd (N := N) (d := d) γ₁ =
      let e₁ : (Fin 2 × Fin N) × Fin d ≃ Fin (2 * N * d) :=
        (finProdFinEquiv.prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv
      Matrix.of fun k l ↦ if l = (e₁.symm k).2 then γ₁ else 0 := by
  rfl

/-- Inner bias vector $b^{(1)} \in \mathbb{R}^{2 N d}$ encoding the $N$ centers $z^1, \ldots, z^N$
with shift $\pm h_1$. -/
def innerBiasVec2Nd {N d : ℕ} (γ₁ h₁ : ℝ) (z : Fin N → Fin d → ℝ) : Fin (2 * N * d) → ℝ :=
  let e₁ : (Fin 2 × Fin N) × Fin d ≃ Fin (2 * N * d) :=
    (finProdFinEquiv.prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv
  fun k ↦
    let q := e₁.symm k
    if q.1.1 = 0 then -γ₁ * z q.1.2 q.2 + h₁ else -γ₁ * z q.1.2 q.2 - h₁

/-- Definitional unfolding of `innerBiasVec2Nd`. -/
theorem innerBiasVec2Nd_def {N d : ℕ} (γ₁ h₁ : ℝ) (z : Fin N → Fin d → ℝ) :
    innerBiasVec2Nd γ₁ h₁ z =
      let e₁ : (Fin 2 × Fin N) × Fin d ≃ Fin (2 * N * d) :=
        (finProdFinEquiv.prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv
      fun k ↦
        let q := e₁.symm k
        if q.1.1 = 0 then -γ₁ * z q.1.2 q.2 + h₁ else -γ₁ * z q.1.2 q.2 - h₁ := by
  rfl

/-- Time-independent $(2 N) \times N$ outer input matrix $A^{(2)}$, depending only on $\gamma_2$. -/
def outerInputMatrix2N {N : ℕ} (γ₂ : ℝ) : Matrix (Fin (2 * N)) (Fin N) ℝ :=
  Matrix.of fun s m ↦ if m = (finProdFinEquiv.symm s).2 then γ₂ else 0

/-- Definitional unfolding of `outerInputMatrix2N`. -/
theorem outerInputMatrix2N_def {N : ℕ} (γ₂ : ℝ) :
    outerInputMatrix2N (N := N) γ₂ =
      Matrix.of fun s m ↦ if m = (finProdFinEquiv.symm s).2 then γ₂ else 0 := by
  rfl

/-- Time-independent outer bias vector $b^{(2)} \in \mathbb{R}^{2 N}$, depending only on
$d, \gamma_2, h_2$. -/
def outerBiasVec2N {N : ℕ} (d : ℕ) (γ₂ h₂ : ℝ) : Fin (2 * N) → ℝ :=
  fun s ↦ if (finProdFinEquiv.symm s).1 = 0 then -γ₂ * (d : ℝ) + h₂ else -γ₂ * (d : ℝ) - h₂

/-- Definitional unfolding of `outerBiasVec2N`. -/
theorem outerBiasVec2N_def {N : ℕ} (d : ℕ) (γ₂ h₂ : ℝ) :
    outerBiasVec2N (N := N) d γ₂ h₂ =
      fun s ↦
        if (finProdFinEquiv.symm s).1 = 0 then -γ₂ * (d : ℝ) + h₂ else -γ₂ * (d : ℝ) - h₂ := by
  rfl

/-- Depth-$2$ neural control architecture built explicitly from the six layer parameters
`(innerWeightMatrix2Nd h₁, innerInputMatrix2Nd γ₁, innerBiasVec2Nd γ₁ h₁ z)` and
`(outerWeightMatrix2N h₂ w, outerInputMatrix2N γ₂, outerBiasVec2N d γ₂ h₂)`. -/
noncomputable def depth2ControlArch {N d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ)
    (z w : Fin N → Fin d → ℝ) : NeuralArch 2 d d :=
  NeuralArch.cons (innerWeightMatrix2Nd h₁) (innerInputMatrix2Nd γ₁) (innerBiasVec2Nd γ₁ h₁ z)
    (NeuralArch.single (outerWeightMatrix2N h₂ w) (outerInputMatrix2N γ₂)
      (outerBiasVec2N d γ₂ h₂))

/-- Definitional unfolding of `depth2ControlArch`. -/
theorem depth2ControlArch_def {N d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ) (z w : Fin N → Fin d → ℝ) :
    depth2ControlArch γ₁ h₁ γ₂ h₂ z w =
      NeuralArch.cons (innerWeightMatrix2Nd h₁) (innerInputMatrix2Nd γ₁) (innerBiasVec2Nd γ₁ h₁ z)
        (NeuralArch.single (outerWeightMatrix2N h₂ w) (outerInputMatrix2N γ₂)
          (outerBiasVec2N d γ₂ h₂)) := by
  rfl

/-- Evaluating `depth2ControlArch γ₁ h₁ γ₂ h₂ z w` with `Real.tanh` coincides pointwise with
`neuralInterpolant γ₁ h₁ γ₂ h₂ z w`. -/
@[simp]
theorem depth2ControlArch_eval {N d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ)
    (z w : Fin N → Fin d → ℝ) (y : Fin d → ℝ) :
    (depth2ControlArch γ₁ h₁ γ₂ h₂ z w).eval Real.tanh y =
      neuralInterpolant γ₁ h₁ γ₂ h₂ z w y := by
  ext i
  rw [depth2ControlArch_def, NeuralArch.eval_cons, NeuralArch.eval_single,
    neuralLayer_apply, neuralInterpolant_apply]
  have hlayer1 : ∀ m : Fin N,
      neuralLayer Real.tanh (innerWeightMatrix2Nd h₁) (innerInputMatrix2Nd γ₁)
        (innerBiasVec2Nd γ₁ h₁ z) y m = innerSum γ₁ h₁ y (z m) := by
    intro m
    rw [neuralLayer_apply, innerWeightMatrix2Nd_def, innerInputMatrix2Nd_def, innerBiasVec2Nd_def]
    simp only [Matrix.of_apply]
    rw [← ((finProdFinEquiv.prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv).sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
      one_ne_zero, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    have hite1 : ∀ (j : Fin N),
        (∑ l : Fin d, if j = m then
          (1 / (2 * Real.tanh h₁)) * Real.tanh (γ₁ * y l + (-γ₁ * z j l + h₁)) else 0) =
        if j = m then
          ∑ l : Fin d, (1 / (2 * Real.tanh h₁)) * Real.tanh (γ₁ * y l + (-γ₁ * z j l + h₁))
        else 0 := fun j ↦ by split_ifs <;> simp
    have hite2 : ∀ (j : Fin N),
        (∑ l : Fin d, if j = m then
          (-1 / (2 * Real.tanh h₁)) * Real.tanh (γ₁ * y l + (-γ₁ * z j l - h₁)) else 0) =
        if j = m then
          ∑ l : Fin d, (-1 / (2 * Real.tanh h₁)) * Real.tanh (γ₁ * y l + (-γ₁ * z j l - h₁))
        else 0 := fun j ↦ by split_ifs <;> simp
    simp only [hite1, hite2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_add_distrib, innerSum_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [g0_def]
    ring_nf
  simp only [hlayer1, outerInputMatrix2N_def, outerBiasVec2N_def, outerWeightMatrix2N_apply,
    Matrix.of_apply]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
    one_ne_zero, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [kernelG0_def, g0_def]
  ring_nf

/-- Coordinatewise $k$-fold iteration of $\tanh$ on $\mathrm{Fin}\, d \to \mathbb{R}$, used as
time-independent injective prefix layers to realize arbitrary depth $d_e = k + 2 \ge 2$. -/
noncomputable def iterTanh {d : ℕ} : ℕ → (Fin d → ℝ) → (Fin d → ℝ)
  | 0, y => y
  | k + 1, y => iterTanh k (fun i ↦ Real.tanh (y i))

/-- Evaluation of `iterTanh 0`. -/
@[simp]
theorem iterTanh_zero {d : ℕ} (y : Fin d → ℝ) : iterTanh 0 y = y := by
  rfl

/-- Step identity of `iterTanh (k + 1)`. -/
@[simp]
theorem iterTanh_succ {d : ℕ} (k : ℕ) (y : Fin d → ℝ) :
    iterTanh (k + 1) y = iterTanh k (fun i ↦ Real.tanh (y i)) := by
  rfl

/-- Prepending $k$ time-independent identity-weight $\tanh$ layers `(W = I, A = I, b = 0)` to a
depth-$2$ architecture yields a `NeuralArch (k + 2) d d`. -/
def prependTanhLayers {d : ℕ} : (k : ℕ) → NeuralArch 2 d d → NeuralArch (k + 2) d d
  | 0, arch => arch
  | k + 1, arch =>
    NeuralArch.cons (1 : Matrix (Fin d) (Fin d) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) 0
      (prependTanhLayers k arch)

/-- Evaluating `prependTanhLayers k arch` with `Real.tanh` applies `arch.eval Real.tanh` after
`iterTanh k`. -/
@[simp]
theorem prependTanhLayers_eval {d : ℕ} (k : ℕ) (arch : NeuralArch 2 d d) (y : Fin d → ℝ) :
    (prependTanhLayers k arch).eval Real.tanh y = arch.eval Real.tanh (iterTanh k y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    change (prependTanhLayers k arch).eval Real.tanh
        (neuralLayer Real.tanh 1 1 0 y) = _
    have hstep : neuralLayer Real.tanh (1 : Matrix (Fin d) (Fin d) ℝ) 1 0 y =
        fun i ↦ Real.tanh (y i) := by
      ext i
      rw [neuralLayer_apply]
      simp [Matrix.one_apply]
    rw [hstep, ih, iterTanh_succ]

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := by
  have heq : Real.tanh = fun z ↦ Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc using 1
  have hid := Real.cosh_sq_sub_sinh_sq x
  field_simp [hc]
  linarith

private lemma strictMono_tanh : StrictMono Real.tanh :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_tanh x).deriv]
    exact inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos x))

private lemma lipschitzWith_tanh : LipschitzWith 1 Real.tanh := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_tanh x).differentiableAt) fun x ↦ ?_
  rw [(hasDerivAt_tanh x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    NNReal.coe_one, abs_of_pos (inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos x)))]
  exact inv_le_one_of_one_le₀ (by nlinarith [Real.one_le_cosh x])

private lemma contDiff_tanh {m : WithTop ℕ∞} : ContDiff ℝ m Real.tanh := by
  have heq : Real.tanh = fun z ↦ Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

/-- `iterTanh k` is injective on $\mathrm{Fin}\, d \to \mathbb{R}$. -/
theorem injective_iterTanh {d : ℕ} (k : ℕ) : Function.Injective (iterTanh (d := d) k) := by
  induction k with
  | zero => exact Function.injective_id
  | succ k ih =>
    intro x y hxy
    have hstep := ih hxy
    ext i
    exact strictMono_tanh.injective (congr_fun hstep i)

/-- `iterTanh k` is globally $1$-Lipschitz on $\mathrm{Fin}\, d \to \mathbb{R}$. -/
theorem lipschitzWith_iterTanh {d : ℕ} (k : ℕ) : LipschitzWith 1 (iterTanh (d := d) k) := by
  induction k with
  | zero => exact LipschitzWith.id
  | succ k ih =>
    have hstep : LipschitzWith 1 (fun y : Fin d → ℝ ↦ fun i ↦ Real.tanh (y i)) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
      have ht := (lipschitzWith_iff_dist_le_mul.mp lipschitzWith_tanh) (x i) (y i)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at ht
      have hcoord : |x i - y i| ≤ ‖x - y‖ := by
        simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
      simpa [Pi.sub_apply, Real.norm_eq_abs] using ht.trans hcoord
    have hcomp := ih.comp hstep
    rw [mul_one] at hcomp
    exact hcomp

/-- `iterTanh k` is $C^\infty$ smooth on $\mathrm{Fin}\, d \to \mathbb{R}$. -/
theorem contDiff_iterTanh {d : ℕ} (k : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (iterTanh (d := d) k) := by
  induction k with
  | zero => exact contDiff_id
  | succ k ih =>
    have hstep : ContDiff ℝ m (fun y : Fin d → ℝ ↦ fun i ↦ Real.tanh (y i)) :=
      contDiff_pi.mpr fun i ↦ contDiff_tanh.comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)
    exact ih.comp hstep

/-! ### Part 2: Time-varying forcing, controls, regularity, and uniform a priori bounds -/

/-- Time-varying ODE interpolation forcing $r^j(t) = (y^{\mathrm{desi}, j})'(t) -
L(y^{\mathrm{desi}, j}(t))$. -/
noncomputable def timeVaryingForcing {N d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (yDesi : Fin N → ℝ → Fin d → ℝ) (t : ℝ) (j : Fin N) : Fin d → ℝ :=
  deriv (yDesi j) t - L (yDesi j t)

/-- Definitional unfolding of `timeVaryingForcing`. -/
theorem timeVaryingForcing_def {N d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (yDesi : Fin N → ℝ → Fin d → ℝ) (t : ℝ) (j : Fin N) :
    timeVaryingForcing L yDesi t j = deriv (yDesi j) t - L (yDesi j t) := by
  rfl

/-- Time-varying interpolating weights $w^j(t)$ solving the collocation linear system
$\sum_{j=1}^N G_0(y^{\mathrm{desi}, k}(t), y^{\mathrm{desi}, j}(t)) w^j(t) =
(y^{\mathrm{desi}, k})'(t) - L(y^{\mathrm{desi}, k}(t))$. -/
noncomputable def timeVaryingWeights {N d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (γ₁ h₁ γ₂ h₂ : ℝ) (yDesi : Fin N → ℝ → Fin d → ℝ) (t : ℝ) : Fin N → Fin d → ℝ :=
  interpolationWeights γ₁ h₁ γ₂ h₂ (fun j ↦ yDesi j t) (timeVaryingForcing L yDesi t)

/-- Definitional unfolding of `timeVaryingWeights`. -/
theorem timeVaryingWeights_def {N d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (γ₁ h₁ γ₂ h₂ : ℝ) (yDesi : Fin N → ℝ → Fin d → ℝ) (t : ℝ) :
    timeVaryingWeights L γ₁ h₁ γ₂ h₂ yDesi t =
      interpolationWeights γ₁ h₁ γ₂ h₂ (fun j ↦ yDesi j t) (timeVaryingForcing L yDesi t) := by
  rfl

/-- Time-varying neural feedback vector field
$F(t, y) = \sum_{j=1}^N G_0(y, y^{\mathrm{desi}, j}(t)) w^j(t)$. -/
noncomputable def timeVaryingField {N d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (γ₁ h₁ γ₂ h₂ : ℝ) (yDesi : Fin N → ℝ → Fin d → ℝ) (t : ℝ) (y : Fin d → ℝ) : Fin d → ℝ :=
  neuralInterpolant γ₁ h₁ γ₂ h₂ (fun j ↦ yDesi j t)
    (timeVaryingWeights L γ₁ h₁ γ₂ h₂ yDesi t) y

/-- Definitional unfolding of `timeVaryingField`. -/
theorem timeVaryingField_def {N d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (γ₁ h₁ γ₂ h₂ : ℝ) (yDesi : Fin N → ℝ → Fin d → ℝ) (t : ℝ) (y : Fin d → ℝ) :
    timeVaryingField L γ₁ h₁ γ₂ h₂ yDesi t y =
      neuralInterpolant γ₁ h₁ γ₂ h₂ (fun j ↦ yDesi j t)
        (timeVaryingWeights L γ₁ h₁ γ₂ h₂ yDesi t) y := by
  rfl

/-- $C^m$ regularity of the time-varying weights $t \mapsto w^j_i(t)$ on $s \subseteq \mathbb{R}$
when each trajectory $y^{\mathrm{desi}, j}$ and its derivative are $C^m$ on $s$ and
$\det P(t) \neq 0$ on $s$. -/
theorem contDiffOn_timeVaryingWeights_apply {N d : ℕ} {L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)}
    {γ₁ h₁ γ₂ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    {s : Set ℝ} {m : WithTop ℕ∞} {yDesi : Fin N → ℝ → Fin d → ℝ}
    (hy : ∀ j, ContDiffOn ℝ m (yDesi j) s)
    (hy' : ∀ j, ContDiffOn ℝ m (deriv (yDesi j)) s)
    (hdet : ∀ t ∈ s, (interpolationMatrix γ₁ h₁ γ₂ h₂ (fun k ↦ yDesi k t)).det ≠ 0)
    (j : Fin N) (i : Fin d) :
    ContDiffOn ℝ m (fun t ↦ timeVaryingWeights L γ₁ h₁ γ₂ h₂ yDesi t j i) s := by
  have hker : ContDiff ℝ m
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ kernelG0 γ₁ h₁ γ₂ h₂ p.1 p.2) :=
    contDiff_kernelG0 (γ₁ := γ₁) (γ₂ := γ₂) hh₁ hh₂
  have hP : ∀ r c : Fin N, ContDiffOn ℝ m
      (fun t ↦ interpolationMatrix γ₁ h₁ γ₂ h₂ (fun k ↦ yDesi k t) r c) s := by
    intro r c
    have heq : (fun t ↦ interpolationMatrix γ₁ h₁ γ₂ h₂ (fun k ↦ yDesi k t) r c) =
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ kernelG0 γ₁ h₁ γ₂ h₂ p.1 p.2) ∘
          (fun t ↦ (yDesi r t, yDesi c t)) := by
      ext t
      rfl
    rw [heq]
    exact hker.comp_contDiffOn ((hy r).prodMk (hy c))
  have hPinv := fun r c ↦ contDiffOn_matrix_inv_apply hP hdet r c
  have hrhs : ∀ k : Fin N, ContDiffOn ℝ m (fun t ↦ timeVaryingForcing L yDesi t k i) s := by
    intro k
    have heq : (fun t ↦ timeVaryingForcing L yDesi t k i) =
        fun t ↦ deriv (yDesi k) t i - (LinearMap.toContinuousLinearMap L (yDesi k t)) i := by
      ext t
      simp [timeVaryingForcing_def, LinearMap.coe_toContinuousLinearMap']
    rw [heq]
    have h1 : ContDiffOn ℝ m (fun t ↦ deriv (yDesi k) t i) s :=
      (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp_contDiffOn (hy' k)
    have h2 : ContDiffOn ℝ m
        (fun t ↦ (LinearMap.toContinuousLinearMap L (yDesi k t)) i) s :=
      (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp_contDiffOn
        ((LinearMap.toContinuousLinearMap L).contDiff.comp_contDiffOn (hy k))
    exact h1.sub h2
  have hw_eq : (fun t ↦ timeVaryingWeights L γ₁ h₁ γ₂ h₂ yDesi t j i) =
      fun t ↦ ∑ k : Fin N,
        (interpolationMatrix γ₁ h₁ γ₂ h₂ (fun l ↦ yDesi l t))⁻¹ j k *
          timeVaryingForcing L yDesi t k i := by
    ext t
    simp [timeVaryingWeights_def, interpolationWeights_apply, Matrix.mulVec, dotProduct]
  rw [hw_eq]
  exact ContDiffOn.sum fun k _ ↦ (hPinv j k).mul (hrhs k)

/-- $C^m$ regularity of the time-varying outer matrix
$t \mapsto W^{(2)}(t) = \mathrm{outerWeightMatrix2N}\, h_2\, (w(t))$ on $s \subseteq \mathbb{R}$. -/
theorem contDiffOn_outerWeightMatrix2N_timeVaryingWeights {N d : ℕ}
    {L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)} {γ₁ h₁ γ₂ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    {s : Set ℝ} {m : WithTop ℕ∞} {yDesi : Fin N → ℝ → Fin d → ℝ}
    (hy : ∀ j, ContDiffOn ℝ m (yDesi j) s)
    (hy' : ∀ j, ContDiffOn ℝ m (deriv (yDesi j)) s)
    (hdet : ∀ t ∈ s, (interpolationMatrix γ₁ h₁ γ₂ h₂ (fun k ↦ yDesi k t)).det ≠ 0) :
    ContDiffOn ℝ m
      (fun t ↦ outerWeightMatrix2N h₂ (timeVaryingWeights L γ₁ h₁ γ₂ h₂ yDesi t)) s := by
  refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun col ↦ ?_
  have hw := contDiffOn_timeVaryingWeights_apply (L := L) hh₁ hh₂ hy hy' hdet
    (finProdFinEquiv.symm col).2 i
  by_cases h0 : (finProdFinEquiv.symm col).1 = 0
  · have heq : (fun t ↦ outerWeightMatrix2N h₂
        (timeVaryingWeights L γ₁ h₁ γ₂ h₂ yDesi t) i col) =
        fun t ↦ timeVaryingWeights L γ₁ h₁ γ₂ h₂ yDesi t (finProdFinEquiv.symm col).2 i /
          (2 * Real.tanh h₂) := by
      ext t
      simp only [outerWeightMatrix2N_apply, h0, ↓reduceIte]
    rw [heq]
    exact hw.div_const _
  · have heq : (fun t ↦ outerWeightMatrix2N h₂
        (timeVaryingWeights L γ₁ h₁ γ₂ h₂ yDesi t) i col) =
        fun t ↦ -(timeVaryingWeights L γ₁ h₁ γ₂ h₂ yDesi t (finProdFinEquiv.symm col).2 i) /
          (2 * Real.tanh h₂) := by
      ext t
      simp only [outerWeightMatrix2N_apply, h0, ↓reduceIte]
    rw [heq]
    exact hw.neg.div_const _

/-- $C^m$ regularity of the time-varying inner bias vector
$t \mapsto b^{(1)}(t) = \mathrm{innerBiasVec2Nd}\, \gamma_1\, h_1\, (y^{\mathrm{desi}}(t))$ on
$s \subseteq \mathbb{R}$. -/
theorem contDiffOn_innerBiasVec2Nd {N d : ℕ} (γ₁ h₁ : ℝ)
    {s : Set ℝ} {m : WithTop ℕ∞} {yDesi : Fin N → ℝ → Fin d → ℝ}
    (hy : ∀ j, ContDiffOn ℝ m (yDesi j) s) :
    ContDiffOn ℝ m (fun t ↦ innerBiasVec2Nd γ₁ h₁ (fun j ↦ yDesi j t)) s := by
  refine contDiffOn_pi.mpr fun k ↦ ?_
  let e₁ : (Fin 2 × Fin N) × Fin d ≃ Fin (2 * N * d) :=
    (finProdFinEquiv.prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv
  have hcoord : ContDiffOn ℝ m (fun t ↦ yDesi (e₁.symm k).1.2 t (e₁.symm k).2) s :=
    (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) (e₁.symm k).2).comp_contDiffOn (hy (e₁.symm k).1.2)
  by_cases h0 : (e₁.symm k).1.1 = 0
  · have heq : (fun t ↦ innerBiasVec2Nd γ₁ h₁ (fun j ↦ yDesi j t) k) =
        fun t ↦ -γ₁ * yDesi (e₁.symm k).1.2 t (e₁.symm k).2 + h₁ := by
      ext t
      rw [innerBiasVec2Nd_def]
      change (if (e₁.symm k).1.1 = 0 then _ else _) = _
      simp only [h0, ↓reduceIte]
      rfl
    rw [heq]
    exact (contDiffOn_const.mul hcoord).add contDiffOn_const
  · have heq : (fun t ↦ innerBiasVec2Nd γ₁ h₁ (fun j ↦ yDesi j t) k) =
        fun t ↦ -γ₁ * yDesi (e₁.symm k).1.2 t (e₁.symm k).2 - h₁ := by
      ext t
      rw [innerBiasVec2Nd_def]
      change (if (e₁.symm k).1.1 = 0 then _ else _) = _
      simp only [h0, ↓reduceIte]
      rfl
    rw [heq]
    exact (contDiffOn_const.mul hcoord).sub contDiffOn_const

/-- Uniform $\ell_\infty$ bound on the time-varying weights $w(t)$ for $t \in [0, T]$ under the
Gershgorin decay condition with separation $\Delta_{\mathrm{sep}} > 0$. -/
theorem norm_timeVaryingWeights_le {N d : ℕ} (hd : 1 ≤ d)
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    {Δ_sep lam ε γ₁ γ₂ T : ℝ} (hΔ : 0 < Δ_sep) (hlam : lam ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hh₁ : (d : ℝ) / 2 ≤ lam * Δ_sep * γ₁)
    (hκ : 0 < kappaParam d (1 / lam) lam Δ_sep γ₁)
    (hgersh : 4 * ((N : ℝ) - 1) *
      Real.exp (-2 * kappaParam d (1 / lam) lam Δ_sep γ₁ * h2Param d lam Δ_sep γ₁ γ₂) < 1 - ε)
    (hT : 0 ≤ T) {yDesi : Fin N → ℝ → Fin d → ℝ}
    (hy : ∀ j, ContinuousOn (yDesi j) (Set.Icc 0 T))
    (hy' : ∀ j, ContinuousOn (deriv (yDesi j)) (Set.Icc 0 T))
    (hsep : ∀ t ∈ Set.Icc 0 T, ∀ j k : Fin N, j ≠ k → Δ_sep ≤ ‖yDesi j t - yDesi k t‖)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖timeVaryingWeights L γ₁ (lam * Δ_sep * γ₁) γ₂ (h2Param d lam Δ_sep γ₁ γ₂) yDesi t‖ ≤
      ε⁻¹ * (1 + ‖LinearMap.toContinuousLinearMap L‖) * ensembleC1Norm T yDesi := by
  have hw := norm_interpolationWeights_le hd hΔ hlam hε hγ₁ hγ₂ hh₁ hκ hgersh (hsep t ht)
    (timeVaryingForcing L yDesi t)
  have hforc : ‖timeVaryingForcing L yDesi t‖ ≤
      (1 + ‖LinearMap.toContinuousLinearMap L‖) * ensembleC1Norm T yDesi := by
    have hrhs : 0 ≤ (1 + ‖LinearMap.toContinuousLinearMap L‖) * ensembleC1Norm T yDesi :=
      mul_nonneg (by linarith [norm_nonneg (LinearMap.toContinuousLinearMap L)])
        (ensembleC1Norm_nonneg T yDesi)
    refine (pi_norm_le_iff_of_nonneg hrhs).mpr fun j ↦ ?_
    rw [timeVaryingForcing_def]
    calc
      ‖deriv (yDesi j) t - L (yDesi j t)‖
        ≤ (1 + ‖LinearMap.toContinuousLinearMap L‖) * c1NormOn T (yDesi j) :=
          norm_deriv_sub_linearMap_le L hT (hy j) (hy' j) ht
      _ ≤ (1 + ‖LinearMap.toContinuousLinearMap L‖) * ensembleC1Norm T yDesi :=
          mul_le_mul_of_nonneg_left (c1NormOn_le_ensembleC1Norm yDesi j)
            (by linarith [norm_nonneg (LinearMap.toContinuousLinearMap L)])
  rw [timeVaryingWeights_def]
  calc
    ‖interpolationWeights γ₁ (lam * Δ_sep * γ₁) γ₂ (h2Param d lam Δ_sep γ₁ γ₂)
        (fun j ↦ yDesi j t) (timeVaryingForcing L yDesi t)‖
      ≤ ε⁻¹ * ‖timeVaryingForcing L yDesi t‖ := hw
    _ ≤ ε⁻¹ * ((1 + ‖LinearMap.toContinuousLinearMap L‖) * ensembleC1Norm T yDesi) :=
        mul_le_mul_of_nonneg_left hforc (inv_nonneg.mpr hε.le)
    _ = ε⁻¹ * (1 + ‖LinearMap.toContinuousLinearMap L‖) * ensembleC1Norm T yDesi :=
        (mul_assoc _ _ _).symm

private lemma seminorm_finset_sum_le' {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : Seminorm ℝ E) (s : Finset ι) (f : ι → E) :
    q (∑ x ∈ s, f x) ≤ ∑ x ∈ s, q (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [map_add_le_add q (f a) (∑ x ∈ s, f x)]

/-- For every real seminorm $q$ on $d \times (2 N)$ matrices and fixed $h_2 \in \mathbb{R}$, there
exists $c > 0$ independent of $w$ such that $q(\mathrm{outerWeightMatrix2N}\, h_2\, w) \le
c \|w\|_\infty$. -/
theorem exists_seminorm_outerWeightMatrix2N_bound {N d : ℕ} (h₂ : ℝ)
    (q : Seminorm ℝ (Matrix (Fin d) (Fin (2 * N)) ℝ)) :
    ∃ c > 0, ∀ w : Fin N → Fin d → ℝ, q (outerWeightMatrix2N h₂ w) ≤ c * ‖w‖ := by
  let e : Fin N → Fin d → Fin N → Fin d → ℝ :=
    fun j i j' i' ↦ if j' = j then (if i' = i then 1 else 0) else 0
  let B : Fin N → Fin d → Matrix (Fin d) (Fin (2 * N)) ℝ :=
    fun j i ↦ outerWeightMatrix2N h₂ (e j i)
  have hexpand : ∀ w : Fin N → Fin d → ℝ,
      outerWeightMatrix2N h₂ w = ∑ j : Fin N, ∑ i : Fin d, w j i • B j i := by
    intro w
    ext r s
    set m : Fin N := (finProdFinEquiv.symm s).2
    simp only [outerWeightMatrix2N_apply, B, e, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with h0
    · trans (∑ j : Fin N, ∑ i : Fin d,
          if j = m then
            if i = r then w j i * (1 / (2 * Real.tanh h₂)) else 0
          else 0)
      · simp [Finset.sum_ite_eq', Finset.mem_univ, div_eq_mul_inv, m]
      · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hj : m = j
        · subst hj
          by_cases hi : r = i
          · subst hi
            simp [m]
          · simp only [hi, Ne.symm hi, ↓reduceIte, ite_self, zero_div, mul_zero]
        · change (if j = m then _ else 0) =
            w j i * ((if m = j then if r = i then 1 else 0 else 0) / (2 * Real.tanh h₂))
          simp only [hj, Ne.symm hj, ↓reduceIte, zero_div, mul_zero]
    · trans (∑ j : Fin N, ∑ i : Fin d,
          if j = m then
            if i = r then w j i * (-1 / (2 * Real.tanh h₂)) else 0
          else 0)
      · simp [Finset.sum_ite_eq', Finset.mem_univ, div_eq_mul_inv, m]
      · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hj : m = j
        · subst hj
          by_cases hi : r = i
          · subst hi
            simp [m]
          · simp only [hi, Ne.symm hi, ↓reduceIte, ite_self, neg_zero, zero_div, mul_zero]
        · change (if j = m then _ else 0) =
            w j i * ((-(if m = j then if r = i then 1 else 0 else 0)) / (2 * Real.tanh h₂))
          simp only [hj, Ne.symm hj, ↓reduceIte, neg_zero, zero_div, mul_zero]
  let c : ℝ := 1 + ∑ j : Fin N, ∑ i : Fin d, q (B j i)
  have hsum_nn : 0 ≤ ∑ j : Fin N, ∑ i : Fin d, q (B j i) :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ apply_nonneg q _
  refine ⟨c, by linarith, fun w ↦ ?_⟩
  calc
    q (outerWeightMatrix2N h₂ w)
      = q (∑ j : Fin N, ∑ i : Fin d, w j i • B j i) := by rw [hexpand w]
    _ ≤ ∑ j : Fin N, q (∑ i : Fin d, w j i • B j i) := seminorm_finset_sum_le' q _ _
    _ ≤ ∑ j : Fin N, ∑ i : Fin d, q (w j i • B j i) :=
        Finset.sum_le_sum fun j _ ↦ seminorm_finset_sum_le' q _ _
    _ = ∑ j : Fin N, ∑ i : Fin d, ‖w j i‖ * q (B j i) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul_eq_mul]
    _ ≤ ∑ j : Fin N, ∑ i : Fin d, ‖w‖ * q (B j i) := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          ((norm_le_pi_norm (w j) i).trans (norm_le_pi_norm w j)) (apply_nonneg q _)
    _ = (∑ j : Fin N, ∑ i : Fin d, q (B j i)) * ‖w‖ := by
        simp_rw [← Finset.mul_sum]
        rw [mul_comm]
    _ ≤ c * ‖w‖ := by
        have hw_nn : 0 ≤ ‖w‖ := norm_nonneg w
        dsimp only [c]
        nlinarith

/-- Uniform trajectory-tracking controllability and `Seminorm` a priori bound for fixed separation
$2 \Delta > 0$ ($\lambda = 1 / 2$, $\mu = 2$, $\varepsilon \in (0, 1)$): the constant $C_N > 0$
and scaling parameters $\gamma_1, \gamma_2 > 0$ depend only on $(d, N, L, \Delta, \varepsilon, p)$
and work uniformly for every $T \ge 0$ and every $2 \Delta$-separated $C^1$ trajectory family
$y^{\mathrm{desi}}$ on $[0, T]$. -/
theorem exists_uniform_controllability_apriori_bound {d : ℕ} (hd : 1 ≤ d) (N : ℕ)
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : ε ∈ Set.Ioo 0 1)
    (p : Seminorm ℝ
      ((Matrix (Fin N) (Fin (2 * N * d)) ℝ × Matrix (Fin d) (Fin (2 * N)) ℝ) ×
        ℝ × ℝ × ℝ × ℝ)) :
    ∃ C_N > 0, ∃ γ₁ > 0, ∃ γ₂ > 0,
      let h₁ := Δ * γ₁
      let h₂ := h2Param d (1 / 2) (2 * Δ) γ₁ γ₂
      0 < h₁ ∧ 0 < h₂ ∧
      ∀ {T : ℝ}, 0 ≤ T → ∀ (yDesi : Fin N → ℝ → Fin d → ℝ),
        (∀ j, Differentiable ℝ (yDesi j)) →
        (∀ j, ContinuousOn (deriv (yDesi j)) (Set.Icc 0 T)) →
        (∀ t ∈ Set.Icc 0 T, ∀ j k : Fin N, j ≠ k → 2 * Δ ≤ ‖yDesi j t - yDesi k t‖) →
        let w := timeVaryingWeights L γ₁ h₁ γ₂ h₂ yDesi
        let F := timeVaryingField L γ₁ h₁ γ₂ h₂ yDesi
        (∀ t ∈ Set.Icc 0 T, ∀ k : Fin N,
          ε ≤ (interpolationMatrix_isHermitian γ₁ h₁ γ₂ h₂ (fun j ↦ yDesi j t)).eigenvalues k) ∧
        (∀ t y, F t y = (depth2ControlArch γ₁ h₁ γ₂ h₂ (fun j ↦ yDesi j t) (w t)).eval
          Real.tanh y) ∧
        (∀ j : Fin N, IsNeuralODESolution L F T (yDesi j)) ∧
        (∀ j : Fin N, ∀ y : ℝ → Fin d → ℝ,
          IsNeuralODESolution L F T y → y 0 = yDesi j 0 → Set.EqOn y (yDesi j) (Set.Icc 0 T)) ∧
        (∀ t ∈ Set.Icc 0 T,
          p ((innerWeightMatrix2Nd h₁, outerWeightMatrix2N h₂ (w t)), h₁, h₂, γ₁, γ₂) ≤
            C_N * (1 + ensembleC1Norm T yDesi)) := by
  have h2Δ : 0 < 2 * Δ := by linarith
  have hlam : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hh₁, hκ, hgersh⟩ :=
    exists_interpolation_params hd N h2Δ hlam hε
  have hh₁_eq : (1 / 2 : ℝ) * (2 * Δ) * γ₁ = Δ * γ₁ := by ring
  set h₁ : ℝ := Δ * γ₁
  set h₂ : ℝ := h2Param d (1 / 2) (2 * Δ) γ₁ γ₂
  have hh₁_pos : 0 < h₁ := by positivity
  have hh₂_pos : 0 < h₂ := h2Param_pos hd hh₁ hγ₂
  let ι₂ : Matrix (Fin d) (Fin (2 * N)) ℝ →ₗ[ℝ]
      ((Matrix (Fin N) (Fin (2 * N * d)) ℝ × Matrix (Fin d) (Fin (2 * N)) ℝ) ×
        ℝ × ℝ × ℝ × ℝ) :=
    (LinearMap.inl ℝ _ _).comp (LinearMap.inr ℝ _ _)
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := exists_seminorm_outerWeightMatrix2N_bound h₂ (p.comp ι₂)
  let K₀ : ℝ := p ((innerWeightMatrix2Nd h₁, 0), h₁, h₂, γ₁, γ₂)
  let C_N : ℝ := K₀ + c₂ * ε⁻¹ * (1 + ‖LinearMap.toContinuousLinearMap L‖) + 1
  have hK₀_nn : 0 ≤ K₀ := apply_nonneg p _
  have hL_nn : 0 ≤ ‖LinearMap.toContinuousLinearMap L‖ := norm_nonneg _
  have hCN_pos : 0 < C_N := by
    have : 0 ≤ c₂ * ε⁻¹ * (1 + ‖LinearMap.toContinuousLinearMap L‖) := by
      have : 0 < ε⁻¹ := inv_pos.mpr hε.1
      positivity
    dsimp only [C_N]
    linarith
  refine ⟨C_N, hCN_pos, γ₁, hγ₁, γ₂, hγ₂, hh₁_pos, hh₂_pos,
    fun {T} hT yDesi hdiff hy' hsep ↦ ?_⟩
  have hy_cont : ∀ j, ContinuousOn (yDesi j) (Set.Icc 0 T) :=
    fun j ↦ (hdiff j).continuous.continuousOn
  set w := timeVaryingWeights L γ₁ h₁ γ₂ h₂ yDesi
  set F := timeVaryingField L γ₁ h₁ γ₂ h₂ yDesi
  have heig : ∀ t ∈ Set.Icc 0 T, ∀ k : Fin N,
      ε ≤ (interpolationMatrix_isHermitian γ₁ h₁ γ₂ h₂ (fun j ↦ yDesi j t)).eigenvalues k := by
    intro t ht k
    have h := le_eigenvalues_interpolationMatrix hd h2Δ hlam hγ₁ hγ₂ hh₁ hκ hgersh (hsep t ht) k
    simpa only [hh₁_eq] using h
  have harch : ∀ t y,
      F t y = (depth2ControlArch γ₁ h₁ γ₂ h₂ (fun j ↦ yDesi j t) (w t)).eval Real.tanh y := by
    intro t y
    dsimp only [F, w]
    rw [depth2ControlArch_eval, timeVaryingField_def]
  have hsol : ∀ j : Fin N, IsNeuralODESolution L F T (yDesi j) := by
    intro j
    rw [isNeuralODESolution_iff]
    intro t ht
    have hinterp := neuralInterpolant_interpolationWeights_eq hd h2Δ hlam hε.1 hγ₁ hγ₂ hh₁ hκ
      hgersh (hsep t ht) (timeVaryingForcing L yDesi t) j
    rw [hh₁_eq] at hinterp
    have hF_eq : F t (yDesi j t) = deriv (yDesi j) t - L (yDesi j t) := by
      dsimp only [F]
      rw [timeVaryingField_def, timeVaryingWeights_def, hinterp, timeVaryingForcing_def]
    rw [hF_eq, add_sub_cancel]
    exact (hdiff j t).hasDerivAt.hasDerivWithinAt
  have hw_bound : ∀ t ∈ Set.Icc 0 T,
      ‖w t‖ ≤ ε⁻¹ * (1 + ‖LinearMap.toContinuousLinearMap L‖) * ensembleC1Norm T yDesi := by
    intro t ht
    have hb := norm_timeVaryingWeights_le hd L h2Δ hlam hε.1 hγ₁ hγ₂ hh₁ hκ hgersh hT
      hy_cont hy' hsep ht
    simpa only [hh₁_eq] using hb
  have huniq : ∀ j : Fin N, ∀ y : ℝ → Fin d → ℝ,
      IsNeuralODESolution L F T y → y 0 = yDesi j 0 → Set.EqOn y (yDesi j) (Set.Icc 0 T) := by
    intro j y hy_sol hy0
    exact eqOn_of_isNeuralODESolution_neuralInterpolant hh₁_pos hh₂_pos
      (fun t ht ↦ hw_bound t ⟨ht.1, ht.2.le⟩) hy_sol (hsol j) hy0
  have hapriori : ∀ t ∈ Set.Icc 0 T,
      p ((innerWeightMatrix2Nd h₁, outerWeightMatrix2N h₂ (w t)), h₁, h₂, γ₁, γ₂) ≤
        C_N * (1 + ensembleC1Norm T yDesi) := by
    intro t ht
    have hsplit : ((innerWeightMatrix2Nd h₁, outerWeightMatrix2N h₂ (w t)), h₁, h₂, γ₁, γ₂) =
        ι₂ (outerWeightMatrix2N h₂ (w t)) + ((innerWeightMatrix2Nd h₁, 0), h₁, h₂, γ₁, γ₂) := by
      simp [ι₂]
    have hp_add : p ((innerWeightMatrix2Nd h₁, outerWeightMatrix2N h₂ (w t)), h₁, h₂, γ₁, γ₂) ≤
        (p.comp ι₂) (outerWeightMatrix2N h₂ (w t)) + K₀ := by
      rw [hsplit]
      exact map_add_le_add p _ _
    have hp_w : (p.comp ι₂) (outerWeightMatrix2N h₂ (w t)) ≤
        c₂ * (ε⁻¹ * (1 + ‖LinearMap.toContinuousLinearMap L‖) * ensembleC1Norm T yDesi) :=
      (hc₂ (w t)).trans (mul_le_mul_of_nonneg_left (hw_bound t ht) hc₂_pos.le)
    have hnorm_nn : 0 ≤ ensembleC1Norm T yDesi := ensembleC1Norm_nonneg T yDesi
    have hc2_nn : 0 ≤ c₂ * ε⁻¹ * (1 + ‖LinearMap.toContinuousLinearMap L‖) := by
      have : 0 < ε⁻¹ := inv_pos.mpr hε.1
      positivity
    dsimp only [C_N]
    nlinarith
  exact ⟨heig, harch, hsol, huniq, hapriori⟩

end Papers.arxiv_2607_21112
