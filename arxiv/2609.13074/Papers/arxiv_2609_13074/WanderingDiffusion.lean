module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmed, Heather Cihak, Gregory Handy,
   "Stability and Wandering of Bumps in Neural Fields with Interneuron Subtypes",
   arXiv:2609.13074, https://arxiv.org/abs/2609.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13074.LinearStability
public import Papers.arxiv_2609_13074.SpatialWiener

/-!
# Stochastic Bump Wandering, Adjoint Nullspace, and Effective Diffusion Theory

This module formalizes the weak-noise perturbation analysis, exact $L^2$ adjoint operator and
localized six-interface nullspace, Fredholm solvability reduction, and effective diffusion
coefficient for wandering bump attractors in the three-population (`exc`, `pv`, `sst`) neural
field model, proved under standard Lean axioms.

1. **$L^2$ spatial pairing and exact adjoint $\mathcal{L}^*$ (`fieldPair`, `adjointConvTerm`,
   `linearPerturbAdjOp`, `fieldPair_linearPerturbOp_eq`)**: three-population $L^2(\mathbb{R})$
   inner product, transpose synaptic convolution terms (`+` on excitatory, `-` on PV/SST), and
   distributional $L^2$ adjointness in the Heaviside interface limit.
2. **Six-interface adjoint null vector $\boldsymbol{\varphi}$, relative amplitudes $\beta_p,
   \beta_s$, and $\ker(\mathcal{L}^*)$ (`adjointInterfacePairing`, `adjointNullResidual`,
   `adjointBetaDenom`, `adjointBetaSst`, `adjointBetaPv`, `adjointNullCoeffs`,
   `adjointNullCoeffs_mem_nullspace`, `adjointNullCoeffs_unique`)**: pairing of
   $\varphi_n(x) = \beta_n [\delta(x + a_n) - \delta(x - a_n)]$, factorization of
   $\langle \boldsymbol{\varphi}, \mathcal{L}\boldsymbol{\psi} \rangle$, left-nullvector
   equivalence for `shiftMatrix P a 0`, closed-form solution `(1, \beta_p, \beta_s)` across all
   three populations, baseline-motif denominator positivity, and one-dimensional uniqueness.
3. **Fredholm solvability and effective diffusion coefficient $\mathscr{D}$
   (`adjointSolDenominator`, `fredholm_displacement_of_solvability`, `diffusionNoiseComponent`,
   `effectiveDiffusionCoeff`, `wanderingDisplacement`, `wanderingDisplacement_mean_zero`,
   `wanderingDisplacement_variance_eq_diffusion`, `correlatedDiffusionCoeff`)**: Fredholm
   projection onto $\boldsymbol{\varphi}$, unique displacement $d\Delta(t)$, zero mean, linear
   variance growth $\langle \Delta(t)^2 \rangle = \epsilon \mathscr{D} t$, two-time covariance,
   stationary increment variance, strict positivity, and correlated cross-population noise.

## Main declarations

* `Papers.arxiv_2609_13074.fieldPair`, `Papers.arxiv_2609_13074.adjointConvTerm`,
  `Papers.arxiv_2609_13074.linearPerturbAdjOp`,
  `Papers.arxiv_2609_13074.fieldPair_linearPerturbOp_eq`
* `Papers.arxiv_2609_13074.adjointInterfacePairing`,
  `Papers.arxiv_2609_13074.adjointNullResidual`,
  `Papers.arxiv_2609_13074.adjointBetaDenom`, `Papers.arxiv_2609_13074.adjointBetaSst`,
  `Papers.arxiv_2609_13074.adjointBetaPv`, `Papers.arxiv_2609_13074.adjointNullCoeffs`,
  `Papers.arxiv_2609_13074.adjointInterfacePairing_linearPerturbOp_eq_zero_iff`,
  `Papers.arxiv_2609_13074.adjointNullCoeffs_mem_nullspace`,
  `Papers.arxiv_2609_13074.adjointNullCoeffs_unique`
* `Papers.arxiv_2609_13074.adjointSolDenominator`,
  `Papers.arxiv_2609_13074.fredholm_displacement_of_solvability`,
  `Papers.arxiv_2609_13074.diffusionNoiseComponent`,
  `Papers.arxiv_2609_13074.effectiveDiffusionCoeff`,
  `Papers.arxiv_2609_13074.wanderingDisplacement`,
  `Papers.arxiv_2609_13074.wanderingDisplacement_mean_zero`,
  `Papers.arxiv_2609_13074.wanderingDisplacement_variance_eq_diffusion`,
  `Papers.arxiv_2609_13074.correlatedDiffusionCoeff`

## Source correspondence

* Section 6, lines 398–431, Eqs. (6.1)–(6.3):
  `fieldPair`, `adjointConvTerm`, `linearPerturbAdjOp`, `fieldPair_linearPerturbOp_eq`.
* Section 6, lines 432–447, Eq. (6.4): `adjointInterfacePairing`,
  `adjointNullResidual`, `adjointBetaDenom`, `adjointBetaSst`, `adjointBetaPv`,
  `adjointNullCoeffs`, `adjointInterfacePairing_linearPerturbOp_eq_zero_iff`,
  `IsBaselineMotif.adjointBetaDenom_pos`, `adjointNullCoeffs_mem_nullspace`,
  `adjointNullCoeffs_unique`.
* Section 6, lines 448–453, Eq. (6.5) and correlated-noise remark (lines 118, 452):
  `adjointSolDenominator`, `fredholm_inhomogeneous_pairing_eq`,
  `fredholm_displacement_of_solvability`, `diffusionNoiseComponent`, `effectiveDiffusionCoeff`,
  `effectiveDiffusionCoeff_eq_three_terms`, `wanderingDisplacement`,
  `wanderingDisplacement_mean_zero`, `wanderingDisplacement_sq_integral_eq_diffusion`,
  `wanderingDisplacement_variance_eq_diffusion`, `correlatedDiffusionCoeff`,
  `wanderingDisplacement_variance_eq_correlatedDiffusion`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2609_13074

/-! ### 1. $L^2$ spatial pairing and exact adjoint operator $\mathcal{L}^*$ -/

/-- Three-population spatial $L^2(\mathbb{R})$ bilinear pairing
`\sum_m \int_{\mathbb{R}} \varphi_m(x) \psi_m(x) \, dx`. -/
def fieldPair (φ ψ : SubtypePop → ℝ → ℝ) : ℝ :=
  ∑ m : SubtypePop, ∫ x : ℝ, φ m x * ψ m x

/-- Unfolds `fieldPair`. -/
theorem fieldPair_def (φ ψ : SubtypePop → ℝ → ℝ) :
    fieldPair φ ψ = ∑ m : SubtypePop, ∫ x : ℝ, φ m x * ψ m x := by rfl

/-- Explicit three-population expansion of `fieldPair`. -/
theorem fieldPair_eq_three_terms (φ ψ : SubtypePop → ℝ → ℝ) :
    fieldPair φ ψ = (∫ x : ℝ, φ .exc x * ψ .exc x) + (∫ x : ℝ, φ .pv x * ψ .pv x) +
      (∫ x : ℝ, φ .sst x * ψ .sst x) := by rw [fieldPair_def, sum_subtypePop]

/-- Symmetry of the real $L^2(\mathbb{R})^3$ pairing `fieldPair`. -/
theorem fieldPair_comm (φ ψ : SubtypePop → ℝ → ℝ) : fieldPair φ ψ = fieldPair ψ φ := by
  rw [fieldPair_def, fieldPair_def]
  exact Finset.sum_congr rfl fun _ _ ↦
    integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- Adjoint synaptic convolution combination `\mathrm{popSign}(n) \sum_m (w_{mn} * \varphi_m)(y)`,
reversing presynaptic and postsynaptic population indices with row polarity `\mathrm{popSign}(n)`.
-/
def adjointConvTerm (P : NeuralFieldParams) (φ : SubtypePop → ℝ → ℝ)
    (n : SubtypePop) (y : ℝ) : ℝ :=
  popSign n * ∑ m : SubtypePop, lineConv (expWeightKernel P m n) (φ m) y

/-- Unfolds `adjointConvTerm`. -/
theorem adjointConvTerm_def (P : NeuralFieldParams) (φ : SubtypePop → ℝ → ℝ)
    (n : SubtypePop) (y : ℝ) :
    adjointConvTerm P φ n y =
      popSign n * ∑ m : SubtypePop, lineConv (expWeightKernel P m n) (φ m) y := by rfl

/-- Integral representation of `adjointConvTerm` on `\mathbb{R}`. -/
theorem adjointConvTerm_eq_integral_sum (P : NeuralFieldParams) (φ : SubtypePop → ℝ → ℝ)
    (n : SubtypePop) (y : ℝ) :
    adjointConvTerm P φ n y =
      popSign n * ∑ m : SubtypePop, ∫ x : ℝ, expWeightKernel P m n (y - x) * φ m x := by
  simp_rw [adjointConvTerm_def, lineConv_def]

/-- Excitatory component of `adjointConvTerm`:
`+(w_{ee} * \varphi_e + w_{pe} * \varphi_p + w_{se} * \varphi_s)`. -/
@[simp, grind =]
theorem adjointConvTerm_exc (P : NeuralFieldParams) (φ : SubtypePop → ℝ → ℝ) (y : ℝ) :
    adjointConvTerm P φ .exc y = lineConv (expWeightKernel P .exc .exc) (φ .exc) y +
      lineConv (expWeightKernel P .pv .exc) (φ .pv) y +
      lineConv (expWeightKernel P .sst .exc) (φ .sst) y := by
  rw [adjointConvTerm_def, popSign_exc, one_mul, sum_subtypePop]

/-- PV inhibitory component of `adjointConvTerm`:
`-(w_{ep} * \varphi_e + w_{pp} * \varphi_p + w_{sp} * \varphi_s)`. -/
@[simp, grind =]
theorem adjointConvTerm_pv (P : NeuralFieldParams) (φ : SubtypePop → ℝ → ℝ) (y : ℝ) :
    adjointConvTerm P φ .pv y = -(lineConv (expWeightKernel P .exc .pv) (φ .exc) y +
      lineConv (expWeightKernel P .pv .pv) (φ .pv) y +
      lineConv (expWeightKernel P .sst .pv) (φ .sst) y) := by
  rw [adjointConvTerm_def, popSign_pv, sum_subtypePop]; ring

/-- SST inhibitory component of `adjointConvTerm`:
`-(w_{es} * \varphi_e + w_{ps} * \varphi_p + w_{ss} * \varphi_s)`. -/
@[simp, grind =]
theorem adjointConvTerm_sst (P : NeuralFieldParams) (φ : SubtypePop → ℝ → ℝ) (y : ℝ) :
    adjointConvTerm P φ .sst y = -(lineConv (expWeightKernel P .exc .sst) (φ .exc) y +
      lineConv (expWeightKernel P .pv .sst) (φ .pv) y +
      lineConv (expWeightKernel P .sst .sst) (φ .sst) y) := by
  rw [adjointConvTerm_def, popSign_sst, sum_subtypePop]; ring

/-- Distributional $L^2$ adjoint operator `\mathcal{L}^*` in the high-gain Heaviside firing-rate
limit, where `f_n'(U_n)` acts as `|U_n'(a_n)|^{-1} (\delta(y - a_n) + \delta(y + a_n))` against test
perturbations `\psi : SubtypePop → ℝ → ℝ`. -/
def linearPerturbAdjOp (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (φ ψ : SubtypePop → ℝ → ℝ) : ℝ :=
  ∑ n : SubtypePop, (-(∫ y : ℝ, φ n y * ψ n y) +
    (adjointConvTerm P φ n (a n) * ψ n (a n) +
      adjointConvTerm P φ n (-a n) * ψ n (-a n)) / interfaceSlopeAbs P a n)

/-- Unfolds `linearPerturbAdjOp`. -/
theorem linearPerturbAdjOp_def (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (φ ψ : SubtypePop → ℝ → ℝ) :
    linearPerturbAdjOp P a φ ψ = ∑ n : SubtypePop, (-(∫ y : ℝ, φ n y * ψ n y) +
      (adjointConvTerm P φ n (a n) * ψ n (a n) +
        adjointConvTerm P φ n (-a n) * ψ n (-a n)) / interfaceSlopeAbs P a n) := by rfl

private lemma integrable_expWeightKernel_shift_mul {P : NeuralFieldParams} {m n : SubtypePop}
    (hσ : 0 < P.scale m n) {g : ℝ → ℝ} (hg : Integrable g) (x₀ : ℝ) :
    Integrable (fun x : ℝ ↦ expWeightKernel P m n (x₀ - x) * g x) := by
  refine hg.bdd_mul (c := |P.amp m n|)
    ((continuous_expWeightKernel P m n).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [expWeightKernel_def, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) hσ.le))

/-- Exact $L^2$ adjoint pairing theorem for the Heaviside linearized operator `linearPerturbOp`:
for integrable `\varphi_m` and integrable products `\varphi_m \psi_m`,
`\langle \varphi, \mathcal{L}\psi \rangle = \mathrm{linearPerturbAdjOp}(P, a, \varphi, \psi)`. -/
theorem fieldPair_linearPerturbOp_eq {P : NeuralFieldParams}
    (hσ : ∀ m n, 0 < P.scale m n) (a : SubtypePop → ℝ) {φ ψ : SubtypePop → ℝ → ℝ}
    (hφ : ∀ m, Integrable (φ m)) (hφψ : ∀ m, Integrable (fun x ↦ φ m x * ψ m x)) :
    fieldPair φ (linearPerturbOp P a ψ) = linearPerturbAdjOp P a φ ψ := by
  have hint_pos (m n : SubtypePop) := integrable_expWeightKernel_shift_mul (hσ m n) (hφ m) (a n)
  have hint_neg (m n : SubtypePop) := integrable_expWeightKernel_shift_mul (hσ m n) (hφ m) (-a n)
  have hterm_eq (m n : SubtypePop) (x : ℝ) :
      φ m x * interfaceDistEval P a m n x (ψ n (a n)) (ψ n (-a n)) =
        (popSign n * ψ n (a n) / interfaceSlopeAbs P a n) *
          (expWeightKernel P m n (a n - x) * φ m x) +
        (popSign n * ψ n (-a n) / interfaceSlopeAbs P a n) *
          (expWeightKernel P m n (-a n - x) * φ m x) := by
    rw [interfaceDistEval_eq_expWeightKernel,
      show x - a n = -(a n - x) by ring, show x + a n = -(-a n - x) by ring,
      expWeightKernel_neg, expWeightKernel_neg]; ring
  have hterm_int (m n : SubtypePop) :
      Integrable (fun x : ℝ ↦ φ m x * interfaceDistEval P a m n x (ψ n (a n)) (ψ n (-a n))) := by
    simp_rw [hterm_eq m n]; exact ((hint_pos m n).const_mul _).add ((hint_neg m n).const_mul _)
  have hterm_integral (m n : SubtypePop) :
      (∫ x : ℝ, φ m x * interfaceDistEval P a m n x (ψ n (a n)) (ψ n (-a n))) =
        (popSign n * lineConv (expWeightKernel P m n) (φ m) (a n) * ψ n (a n) +
          popSign n * lineConv (expWeightKernel P m n) (φ m) (-a n) * ψ n (-a n)) /
          interfaceSlopeAbs P a n := by
    simp_rw [hterm_eq m n]
    rw [integral_add ((hint_pos m n).const_mul _) ((hint_neg m n).const_mul _),
      integral_const_mul, integral_const_mul, ← lineConv_def, ← lineConv_def]; ring
  rw [fieldPair_def, linearPerturbAdjOp_def]
  have hlhs : (∑ m : SubtypePop, ∫ x : ℝ, φ m x * linearPerturbOp P a ψ m x) =
      (∑ m : SubtypePop, -(∫ x : ℝ, φ m x * ψ m x)) + ∑ m : SubtypePop, ∑ n : SubtypePop,
        ∫ x : ℝ, φ m x * interfaceDistEval P a m n x (ψ n (a n)) (ψ n (-a n)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp : (fun x : ℝ ↦ φ m x * linearPerturbOp P a ψ m x) =
        fun x : ℝ ↦ -(φ m x * ψ m x) + ∑ n ∈ Finset.univ,
          φ m x * interfaceDistEval P a m n x (ψ n (a n)) (ψ n (-a n)) := by
      ext x; rw [linearPerturbOp_def, mul_add, Finset.mul_sum]; ring
    have hneg_int : Integrable (fun x : ℝ ↦ -(φ m x * ψ m x)) := (hφψ m).neg
    rw [hexp, integral_add hneg_int (integrable_finsetSum _ fun n _ ↦ hterm_int m n),
      integral_neg, integral_finsetSum _ fun n _ ↦ hterm_int m n]
  rw [hlhs, Finset.sum_comm (f := fun m n ↦
    ∫ x : ℝ, φ m x * interfaceDistEval P a m n x (ψ n (a n)) (ψ n (-a n))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp_rw [hterm_integral _ n, ← Finset.sum_div, Finset.sum_add_distrib, adjointConvTerm_def]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]

/-! ### 2. Six-interface adjoint null vector, $\beta_p, \beta_s$, and $\ker(\mathcal{L}^*)$ -/

/-- Distributional pairing `\langle \boldsymbol{\varphi}, \mathbf{g} \rangle` of the six-interface
adjoint vector `\varphi_n(x) = \beta_n [\delta(x + a_n) - \delta(x - a_n)]` against any spatial
profile `g : SubtypePop → ℝ → ℝ`: `\sum_n \beta_n (g_n(-a_n) - g_n(a_n))`. -/
def adjointInterfacePairing (β a : SubtypePop → ℝ) (g : SubtypePop → ℝ → ℝ) : ℝ :=
  ∑ n : SubtypePop, β n * (g n (-a n) - g n (a n))

/-- Unfolds `adjointInterfacePairing`. -/
theorem adjointInterfacePairing_def (β a : SubtypePop → ℝ) (g : SubtypePop → ℝ → ℝ) :
    adjointInterfacePairing β a g = ∑ n : SubtypePop, β n * (g n (-a n) - g n (a n)) := by rfl

/-- Explicit three-population expansion of `adjointInterfacePairing`. -/
theorem adjointInterfacePairing_eq_three_terms (β a : SubtypePop → ℝ)
    (g : SubtypePop → ℝ → ℝ) :
    adjointInterfacePairing β a g = β .exc * (g .exc (-a .exc) - g .exc (a .exc)) +
      β .pv * (g .pv (-a .pv) - g .pv (a .pv)) +
      β .sst * (g .sst (-a .sst) - g .sst (a .sst)) := by
  rw [adjointInterfacePairing_def, sum_subtypePop]

/-- `adjointInterfacePairing` is additive in the spatial field `g`. -/
theorem adjointInterfacePairing_add (β a : SubtypePop → ℝ) (g₁ g₂ : SubtypePop → ℝ → ℝ) :
    adjointInterfacePairing β a (fun n x ↦ g₁ n x + g₂ n x) =
      adjointInterfacePairing β a g₁ + adjointInterfacePairing β a g₂ := by
  rw [adjointInterfacePairing_def, adjointInterfacePairing_def, adjointInterfacePairing_def,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `adjointInterfacePairing` is homogeneous in the spatial field `g`. -/
theorem adjointInterfacePairing_const_mul (β a : SubtypePop → ℝ) (c : ℝ)
    (g : SubtypePop → ℝ → ℝ) :
    adjointInterfacePairing β a (fun n x ↦ c * g n x) = c * adjointInterfacePairing β a g := by
  rw [adjointInterfacePairing_def, adjointInterfacePairing_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `adjointInterfacePairing` vanishes on any spatially even profile `g_n(-x) = g_n(x)`. -/
theorem adjointInterfacePairing_of_even (β a : SubtypePop → ℝ) {g : SubtypePop → ℝ → ℝ}
    (heven : ∀ n x, g n (-x) = g n x) : adjointInterfacePairing β a g = 0 := by
  rw [adjointInterfacePairing_def]
  exact Finset.sum_eq_zero fun n _ ↦ by rw [heven n (a n), sub_self, mul_zero]

/-- Evaluating `adjointInterfacePairing` on a space-time Wiener realization coincides identically
with `interfaceProjectedNoise`. -/
theorem adjointInterfacePairing_wiener {Ω : Type*} (W : SubtypePop → ℝ → ℝ≥0 → Ω → ℝ)
    (β a : SubtypePop → ℝ) (t : ℝ≥0) (ω : Ω) :
    adjointInterfacePairing β a (fun n x ↦ W n x t ω) = interfaceProjectedNoise W β a t ω := by
  rw [adjointInterfacePairing_def, interfaceProjectedNoise_def]

/-- Residual of the three-component adjoint interface nullspace equation at population `n`:
`-\beta_n |U_n'(a_n)| + \mathrm{popSign}(n) \sum_m \beta_m (W_{mn}^- - W_{mn}^+)`. -/
def adjointNullResidual (P : NeuralFieldParams) (a β : SubtypePop → ℝ) (n : SubtypePop) : ℝ :=
  -β n * interfaceSlopeAbs P a n +
    popSign n * ∑ m : SubtypePop, β m * interfaceKernelDiff P a m n

/-- Unfolds `adjointNullResidual`. -/
theorem adjointNullResidual_def (P : NeuralFieldParams) (a β : SubtypePop → ℝ)
    (n : SubtypePop) :
    adjointNullResidual P a β n = -β n * interfaceSlopeAbs P a n +
      popSign n * ∑ m : SubtypePop, β m * interfaceKernelDiff P a m n := by rfl

/-- `adjointNullResidual` is homogeneous of degree `1` in `\beta`. -/
theorem adjointNullResidual_const_mul (P : NeuralFieldParams) (a β : SubtypePop → ℝ)
    (c : ℝ) (n : SubtypePop) :
    adjointNullResidual P a (fun m ↦ c * β m) n = c * adjointNullResidual P a β n := by
  rw [adjointNullResidual_def, adjointNullResidual_def]
  have hsum : (∑ m : SubtypePop, c * β m * interfaceKernelDiff P a m n) =
      c * ∑ m : SubtypePop, β m * interfaceKernelDiff P a m n := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

/-- Excitatory component (`n = .exc`) of `adjointNullResidual`. -/
theorem adjointNullResidual_exc (P : NeuralFieldParams) (a β : SubtypePop → ℝ) :
    adjointNullResidual P a β .exc = -β .exc * interfaceSlopeAbs P a .exc +
      (β .exc * interfaceKernelDiff P a .exc .exc + β .pv * interfaceKernelDiff P a .pv .exc +
        β .sst * interfaceKernelDiff P a .sst .exc) := by
  rw [adjointNullResidual_def, popSign_exc, one_mul, sum_subtypePop]

/-- PV component (`n = .pv`) of `adjointNullResidual`. -/
theorem adjointNullResidual_pv (P : NeuralFieldParams) (a β : SubtypePop → ℝ) :
    adjointNullResidual P a β .pv = -β .pv * interfaceSlopeAbs P a .pv -
      (β .exc * interfaceKernelDiff P a .exc .pv + β .pv * interfaceKernelDiff P a .pv .pv +
        β .sst * interfaceKernelDiff P a .sst .pv) := by
  rw [adjointNullResidual_def, popSign_pv, sum_subtypePop]; ring

/-- SST component (`n = .sst`) of `adjointNullResidual`. -/
theorem adjointNullResidual_sst (P : NeuralFieldParams) (a β : SubtypePop → ℝ) :
    adjointNullResidual P a β .sst = -β .sst * interfaceSlopeAbs P a .sst -
      (β .exc * interfaceKernelDiff P a .exc .sst + β .pv * interfaceKernelDiff P a .pv .sst +
        β .sst * interfaceKernelDiff P a .sst .sst) := by
  rw [adjointNullResidual_def, popSign_sst, sum_subtypePop]; ring

/-- Exact factorization of `\langle \boldsymbol{\varphi}, \mathcal{L}\boldsymbol{\psi} \rangle` for
an **arbitrary** (not necessarily odd) spatial perturbation `\psi : SubtypePop → ℝ → ℝ`. -/
theorem adjointInterfacePairing_linearPerturbOp {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (hs : ∀ n, interfaceSlopeAbs P a n ≠ 0) (β : SubtypePop → ℝ) (ψ : SubtypePop → ℝ → ℝ) :
    adjointInterfacePairing β a (linearPerturbOp P a ψ) = ∑ n : SubtypePop,
      (adjointNullResidual P a β n / interfaceSlopeAbs P a n) * (ψ n (-a n) - ψ n (a n)) := by
  rw [adjointInterfacePairing_def]
  have hdiff (m : SubtypePop) :
      linearPerturbOp P a ψ m (-a m) - linearPerturbOp P a ψ m (a m) =
        -(ψ m (-a m) - ψ m (a m)) + ∑ n : SubtypePop,
          (popSign n * (interfaceKernelDiff P a m n / interfaceSlopeAbs P a n)) *
            (ψ n (-a n) - ψ n (a n)) := by
    rw [linearPerturbOp_def, linearPerturbOp_def]
    simp only [interfaceDistEval_at_neg, interfaceDistEval_at_pos]
    have hsum : (∑ n : SubtypePop,
          (interfaceCoeffMinus P a m n * ψ n (-a n) + interfaceCoeffPlus P a m n * ψ n (a n))) -
        (∑ n : SubtypePop,
          (interfaceCoeffMinus P a m n * ψ n (a n) + interfaceCoeffPlus P a m n * ψ n (-a n))) =
        ∑ n : SubtypePop, (popSign n * (interfaceKernelDiff P a m n / interfaceSlopeAbs P a n)) *
          (ψ n (-a n) - ψ n (a n)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [interfaceCoeffMinus_def, interfaceCoeffPlus_def, interfaceKernelDiff_def]; ring
    linarith [hsum]
  simp_rw [hdiff]
  have hsplit : (∑ m : SubtypePop, β m * (-(ψ m (-a m) - ψ m (a m)) + ∑ n : SubtypePop,
      (popSign n * (interfaceKernelDiff P a m n / interfaceSlopeAbs P a n)) *
        (ψ n (-a n) - ψ n (a n)))) =
      (∑ n : SubtypePop, -β n * (ψ n (-a n) - ψ n (a n))) + ∑ m : SubtypePop, ∑ n : SubtypePop,
        β m * ((popSign n * (interfaceKernelDiff P a m n / interfaceSlopeAbs P a n)) *
          (ψ n (-a n) - ψ n (a n))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_add, Finset.mul_sum]; ring
  rw [hsplit, Finset.sum_comm (f := fun m n ↦ β m * ((popSign n *
    (interfaceKernelDiff P a m n / interfaceSlopeAbs P a n)) * (ψ n (-a n) - ψ n (a n)))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hinner : (∑ m : SubtypePop, β m * ((popSign n *
      (interfaceKernelDiff P a m n / interfaceSlopeAbs P a n)) * (ψ n (-a n) - ψ n (a n)))) =
      ((popSign n * ∑ m : SubtypePop, β m * interfaceKernelDiff P a m n) /
        interfaceSlopeAbs P a n) * (ψ n (-a n) - ψ n (a n)) := by
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hinner, adjointNullResidual_def]
  have hsn := hs n; field_simp

/-- Exact characterization of `\ker(\mathcal{L}^*)` on six-interface distributions: when `0 < a_n`
and `|U_n'(a_n)| \ne 0` for all `n`, `\langle \boldsymbol{\varphi}, \mathcal{L}\boldsymbol{\psi}
\rangle = 0` for every `\psi` if and only if `∀ n, adjointNullResidual P a β n = 0`. -/
theorem adjointInterfacePairing_linearPerturbOp_eq_zero_iff {P : NeuralFieldParams}
    {a : SubtypePop → ℝ} (ha : ∀ n, 0 < a n) (hs : ∀ n, interfaceSlopeAbs P a n ≠ 0)
    (β : SubtypePop → ℝ) :
    (∀ ψ : SubtypePop → ℝ → ℝ, adjointInterfacePairing β a (linearPerturbOp P a ψ) = 0) ↔
      ∀ n : SubtypePop, adjointNullResidual P a β n = 0 := by
  constructor
  · intro h n₀
    let ψ₀ : SubtypePop → ℝ → ℝ := fun n x ↦ if n = n₀ then -x / (2 * a n₀) else 0
    have h0 := h ψ₀
    rw [adjointInterfacePairing_linearPerturbOp hs β ψ₀, Finset.sum_eq_single n₀] at h0
    · have ha_ne : a n₀ ≠ 0 := (ha n₀).ne'
      have hdiff : ψ₀ n₀ (-a n₀) - ψ₀ n₀ (a n₀) = 1 := by
        simp only [ψ₀, ↓reduceIte]; field_simp; ring
      rw [hdiff, mul_one, div_eq_zero_iff] at h0
      exact h0.resolve_right (hs n₀)
    · intro n _ hne; simp [ψ₀, hne]
    · intro hn₀; exact (hn₀ (Finset.mem_univ n₀)).elim
  · intro h ψ
    rw [adjointInterfacePairing_linearPerturbOp hs β ψ]
    exact Finset.sum_eq_zero fun n _ ↦ by rw [h n, zero_div, zero_mul]

/-- Transpose matrix characterization: `adjointNullResidual P a β = 0` if and only if `\beta` is a
left nullvector of `shiftMatrix P a 0`. -/
theorem shiftMatrix_zero_transpose_mulVec_eq_zero_iff {P : NeuralFieldParams}
    {a : SubtypePop → ℝ} (hs : ∀ n, interfaceSlopeAbs P a n ≠ 0) (β : SubtypePop → ℝ) :
    (shiftMatrix P a 0).transpose *ᵥ (fun m ↦ (β m : ℂ)) = 0 ↔
      ∀ n : SubtypePop, adjointNullResidual P a β n = 0 := by
  have hrow (n : SubtypePop) :
      ((shiftMatrix P a 0).transpose *ᵥ (fun m ↦ (β m : ℂ))) n =
        ((adjointNullResidual P a β n / interfaceSlopeAbs P a n : ℝ) : ℂ) := by
    simp only [mulVec, dotProduct, transpose_apply, shiftMatrix_apply, mul_zero, add_zero,
      sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hreal : (∑ m : SubtypePop,
        (interfaceCoeffMinus P a m n - interfaceCoeffPlus P a m n) * β m) - β n =
        adjointNullResidual P a β n / interfaceSlopeAbs P a n := by
      have hsum : (∑ m : SubtypePop,
          (interfaceCoeffMinus P a m n - interfaceCoeffPlus P a m n) * β m) =
          (popSign n * ∑ m : SubtypePop, β m * interfaceKernelDiff P a m n) /
            interfaceSlopeAbs P a n := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [interfaceCoeffMinus_def, interfaceCoeffPlus_def, interfaceKernelDiff_def]; ring
      rw [hsum, adjointNullResidual_def]
      have hsn := hs n; field_simp; ring
    exact_mod_cast hreal
  rw [funext_iff]
  simp only [Pi.zero_apply, hrow, Complex.ofReal_eq_zero, div_eq_zero_iff]
  exact ⟨fun h n ↦ (h n).resolve_right (hs n), fun h n ↦ Or.inl (h n)⟩

/-- Stationary-slope conservation identity: whenever `U_m'(a_m) \le 0` for all `m`, the sum of the
three components of `adjointNullResidual P a β` vanishes identically for **every** `\beta`. -/
theorem sum_adjointNullResidual_eq_zero {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (hderiv : ∀ m, deriv (stationaryBumpProfile P a m) (a m) ≤ 0) (β : SubtypePop → ℝ) :
    ∑ n : SubtypePop, adjointNullResidual P a β n = 0 := by
  simp_rw [adjointNullResidual_def]; rw [Finset.sum_add_distrib]
  have hswap : (∑ n : SubtypePop, popSign n * ∑ m : SubtypePop, β m * interfaceKernelDiff P a m n) =
      ∑ m : SubtypePop, β m * ∑ n : SubtypePop, popSign n * interfaceKernelDiff P a m n := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [← interfaceSlopeAbs_eq_sum_of_deriv_nonpos (hderiv m)]; ring

/-- Denominator `[|U_p'(a_p)| + W_{pp}^- - W_{pp}^+][W_{se}^- - W_{se}^+] -
[W_{pe}^- - W_{pe}^+][W_{sp}^- - W_{sp}^+]` of the closed-form SST adjoint null amplitude `\beta_s`.
-/
def adjointBetaDenom (P : NeuralFieldParams) (a : SubtypePop → ℝ) : ℝ :=
  (interfaceSlopeAbs P a .pv + interfaceKernelDiff P a .pv .pv) *
      interfaceKernelDiff P a .sst .exc -
    interfaceKernelDiff P a .pv .exc * interfaceKernelDiff P a .sst .pv

/-- Unfolds `adjointBetaDenom`. -/
theorem adjointBetaDenom_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    adjointBetaDenom P a = (interfaceSlopeAbs P a .pv + interfaceKernelDiff P a .pv .pv) *
      interfaceKernelDiff P a .sst .exc -
      interfaceKernelDiff P a .pv .exc * interfaceKernelDiff P a .sst .pv := by rfl

/-- Closed-form SST relative amplitude `\beta_s` of the normalized six-interface adjoint null
vector (`\beta_e = 1`). -/
def adjointBetaSst (P : NeuralFieldParams) (a : SubtypePop → ℝ) : ℝ :=
  ((interfaceSlopeAbs P a .pv + interfaceKernelDiff P a .pv .pv) *
      (interfaceSlopeAbs P a .exc - interfaceKernelDiff P a .exc .exc) +
    interfaceKernelDiff P a .pv .exc * interfaceKernelDiff P a .exc .pv) /
    adjointBetaDenom P a

/-- Unfolds `adjointBetaSst`. -/
theorem adjointBetaSst_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    adjointBetaSst P a = ((interfaceSlopeAbs P a .pv + interfaceKernelDiff P a .pv .pv) *
      (interfaceSlopeAbs P a .exc - interfaceKernelDiff P a .exc .exc) +
      interfaceKernelDiff P a .pv .exc * interfaceKernelDiff P a .exc .pv) /
      adjointBetaDenom P a := by rfl

/-- Closed-form PV relative amplitude `\beta_p` of the normalized six-interface adjoint null
vector (`\beta_e = 1`). -/
def adjointBetaPv (P : NeuralFieldParams) (a : SubtypePop → ℝ) : ℝ :=
  -(interfaceKernelDiff P a .exc .pv + adjointBetaSst P a * interfaceKernelDiff P a .sst .pv) /
    (interfaceSlopeAbs P a .pv + interfaceKernelDiff P a .pv .pv)

/-- Unfolds `adjointBetaPv`. -/
theorem adjointBetaPv_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    adjointBetaPv P a =
      -(interfaceKernelDiff P a .exc .pv + adjointBetaSst P a * interfaceKernelDiff P a .sst .pv) /
        (interfaceSlopeAbs P a .pv + interfaceKernelDiff P a .pv .pv) := by rfl

/-- Normalized three-population adjoint null-vector coefficient map `(1, \beta_p, \beta_s)`. -/
def adjointNullCoeffs (P : NeuralFieldParams) (a : SubtypePop → ℝ) : SubtypePop → ℝ
  | .exc => 1
  | .pv => adjointBetaPv P a
  | .sst => adjointBetaSst P a

/-- Unfolds `adjointNullCoeffs` by cases on `SubtypePop`. -/
theorem adjointNullCoeffs_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) (n : SubtypePop) :
    adjointNullCoeffs P a n =
      match n with | .exc => 1 | .pv => adjointBetaPv P a | .sst => adjointBetaSst P a := by rfl

/-- Excitatory normalization `\beta_e = 1` of `adjointNullCoeffs`. -/
@[simp, grind =]
theorem adjointNullCoeffs_exc (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    adjointNullCoeffs P a .exc = 1 := by rfl

/-- PV component `\beta_p` of `adjointNullCoeffs`. -/
@[simp, grind =]
theorem adjointNullCoeffs_pv (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    adjointNullCoeffs P a .pv = adjointBetaPv P a := by rfl

/-- SST component `\beta_s` of `adjointNullCoeffs`. -/
@[simp, grind =]
theorem adjointNullCoeffs_sst (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    adjointNullCoeffs P a .sst = adjointBetaSst P a := by rfl

/-- `adjointNullCoeffs` is independent of membrane time constants `P.tau`. -/
theorem adjointNullCoeffs_congr_tau {P₁ P₂ : NeuralFieldParams} (hamp : P₁.amp = P₂.amp)
    (hscale : P₁.scale = P₂.scale) (a : SubtypePop → ℝ) (n : SubtypePop) :
    adjointNullCoeffs P₁ a n = adjointNullCoeffs P₂ a n := by
  have hd : adjointBetaDenom P₁ a = adjointBetaDenom P₂ a := by
    simp only [adjointBetaDenom_def, interfaceSlopeAbs_congr_tau hamp hscale,
      interfaceKernelDiff_congr_tau hamp hscale]
  have hs : adjointBetaSst P₁ a = adjointBetaSst P₂ a := by
    simp only [adjointBetaSst_def, hd, interfaceSlopeAbs_congr_tau hamp hscale,
      interfaceKernelDiff_congr_tau hamp hscale]
  have hp : adjointBetaPv P₁ a = adjointBetaPv P₂ a := by
    simp only [adjointBetaPv_def, hs, interfaceSlopeAbs_congr_tau hamp hscale,
      interfaceKernelDiff_congr_tau hamp hscale]
  cases n <;> simp [hs, hp]

/-- Strict positivity of `|U_p'(a_p)| + W_{pp}^- - W_{pp}^+` whenever `0 \le A_{pp}`,
`0 < \sigma_{pp}`, `0 \le a_p`, and `|U_p'(a_p)| \ne 0`. -/
theorem pvSlopePlusSelfDiff_pos {P : NeuralFieldParams} (hA : 0 ≤ P.amp .pv .pv)
    (hσ : 0 < P.scale .pv .pv) {a : SubtypePop → ℝ} (ha : 0 ≤ a .pv)
    (hs : interfaceSlopeAbs P a .pv ≠ 0) :
    0 < interfaceSlopeAbs P a .pv + interfaceKernelDiff P a .pv .pv := by
  linarith [lt_of_le_of_ne (interfaceSlopeAbs_nonneg P a .pv) hs.symm,
    interfaceKernelDiff_nonneg hA hσ ⟨ha, ha⟩]

/-- In the baseline disinhibitory motif (`A_{sp} = A_{ss} = 0`), `W_{sp}^- - W_{sp}^+ = 0` and
`adjointBetaDenom P a` factors as `(|U_p'(a_p)| + W_{pp}^- - W_{pp}^+)(W_{se}^- - W_{se}^+)`. -/
theorem IsBaselineMotif.adjointBetaDenom_eq {P : NeuralFieldParams} (hP : IsBaselineMotif P)
    (a : SubtypePop → ℝ) :
    adjointBetaDenom P a =
      (interfaceSlopeAbs P a .pv + interfaceKernelDiff P a .pv .pv) *
        interfaceKernelDiff P a .sst .exc := by
  have hsp : interfaceKernelDiff P a .sst .pv = 0 := by
    simp [interfaceKernelDiff_def, interfaceKernelMinus_def, interfaceKernelPlus_def,
      expWeightKernel_def, hP.amp_sst_pv]
  rw [adjointBetaDenom_def, hsp, mul_zero, sub_zero]

/-- Automatic strict positivity `0 < adjointBetaDenom P a` in the baseline disinhibitory motif. -/
theorem IsBaselineMotif.adjointBetaDenom_pos {P : NeuralFieldParams} (hP : IsBaselineMotif P)
    (hA_se : 0 < P.amp .sst .exc) (hA_pp : 0 ≤ P.amp .pv .pv)
    (hσ_se : 0 < P.scale .sst .exc) (hσ_pp : 0 < P.scale .pv .pv)
    {a : SubtypePop → ℝ} (ha_e : 0 < a .exc) (ha_p : 0 ≤ a .pv) (ha_s : 0 < a .sst)
    (hs_pv : interfaceSlopeAbs P a .pv ≠ 0) : 0 < adjointBetaDenom P a := by
  rw [hP.adjointBetaDenom_eq]
  exact mul_pos (pvSlopePlusSelfDiff_pos hA_pp hσ_pp ha_p hs_pv)
    (interfaceKernelDiff_pos hA_se hσ_se ⟨ha_s, ha_e⟩)

/-- **Three-Component Adjoint Nullspace Theorem**: whenever every population crosses its right
interface with nonpositive slope (`U_m'(a_m) \le 0`), `|U_p'(a_p)| + W_{pp}^- - W_{pp}^+ \ne 0`,
and `adjointBetaDenom P a ≠ 0`, `adjointNullCoeffs P a` satisfies `adjointNullResidual = 0` across
all three populations (`exc`, `pv`, and `sst`). -/
theorem adjointNullCoeffs_mem_nullspace {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (hderiv : ∀ m, deriv (stationaryBumpProfile P a m) (a m) ≤ 0)
    (hpv : interfaceSlopeAbs P a .pv + interfaceKernelDiff P a .pv .pv ≠ 0)
    (hden : adjointBetaDenom P a ≠ 0) (n : SubtypePop) :
    adjointNullResidual P a (adjointNullCoeffs P a) n = 0 := by
  have hexc : adjointNullResidual P a (adjointNullCoeffs P a) .exc = 0 := by
    rw [adjointNullResidual_exc, adjointNullCoeffs_exc, adjointNullCoeffs_pv, adjointNullCoeffs_sst,
      adjointBetaPv_def, adjointBetaSst_def]
    field_simp [hpv, hden]; rw [adjointBetaDenom_def]; ring
  have hpv_eq : adjointNullResidual P a (adjointNullCoeffs P a) .pv = 0 := by
    rw [adjointNullResidual_pv, adjointNullCoeffs_exc, adjointNullCoeffs_pv, adjointNullCoeffs_sst,
      adjointBetaPv_def]
    field_simp [hpv]; ring
  cases n
  · exact hexc
  · exact hpv_eq
  · have hsum := sum_adjointNullResidual_eq_zero hderiv (adjointNullCoeffs P a)
    rw [sum_subtypePop, hexc, hpv_eq] at hsum; linarith

/-- Specialization of `adjointNullCoeffs_mem_nullspace` to any symmetric line bump. -/
theorem IsSymmetricLineBump.adjointNullCoeffs_mem_nullspace {P : NeuralFieldParams}
    {θ a : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricLineBump P θ a U)
    (hA : ∀ m n, 0 ≤ P.amp m n) (hσ : ∀ m n, 0 < P.scale m n)
    (hs : ∀ m, interfaceSlopeAbs P a m ≠ 0) (hden : adjointBetaDenom P a ≠ 0) (n : SubtypePop) :
    adjointNullResidual P a (adjointNullCoeffs P a) n = 0 := by
  have hderiv : ∀ m, deriv (stationaryBumpProfile P a m) (a m) ≤ 0 := fun m ↦ by
    rw [← funext (hU.eq_stationaryBumpProfile m)]; exact hU.deriv_at_halfwidth_nonpos m
  exact Papers.arxiv_2609_13074.adjointNullCoeffs_mem_nullspace hderiv
    (pvSlopePlusSelfDiff_pos (hA .pv .pv) (hσ .pv .pv) (hU.halfwidth_nonneg .pv) (hs .pv)).ne'
    hden n

/-- **Exact Fredholm Orthogonality Theorem (`\boldsymbol{\varphi} \in \ker(\mathcal{L}^*)`)**:
under downward transverse threshold crossings, `adjointInterfacePairing (adjointNullCoeffs P a) a
(linearPerturbOp P a ψ) = 0` for **every** spatial perturbation `\psi : SubtypePop → ℝ → ℝ`. -/
theorem adjointNullCoeffs_linearPerturbOp_eq_zero {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (hderiv : ∀ m, deriv (stationaryBumpProfile P a m) (a m) ≤ 0)
    (hs : ∀ n, interfaceSlopeAbs P a n ≠ 0)
    (hpv : interfaceSlopeAbs P a .pv + interfaceKernelDiff P a .pv .pv ≠ 0)
    (hden : adjointBetaDenom P a ≠ 0) (ψ : SubtypePop → ℝ → ℝ) :
    adjointInterfacePairing (adjointNullCoeffs P a) a (linearPerturbOp P a ψ) = 0 := by
  rw [adjointInterfacePairing_linearPerturbOp hs]
  exact Finset.sum_eq_zero fun n _ ↦ by
    rw [adjointNullCoeffs_mem_nullspace hderiv hpv hden n, zero_div, zero_mul]

/-- **One-Dimensional Uniqueness of the Adjoint Null Vector**: any interface weight vector `\beta`
satisfying `adjointNullResidual P a β = 0` is a scalar multiple `\beta = \beta_e \cdot
\mathrm{adjointNullCoeffs}(P, a)`. -/
theorem adjointNullCoeffs_unique {P : NeuralFieldParams} {a β : SubtypePop → ℝ}
    (hβ : ∀ n, adjointNullResidual P a β n = 0)
    (hpv : interfaceSlopeAbs P a .pv + interfaceKernelDiff P a .pv .pv ≠ 0)
    (hden : adjointBetaDenom P a ≠ 0) (n : SubtypePop) :
    β n = β .exc * adjointNullCoeffs P a n := by
  have hexc := hβ .exc; rw [adjointNullResidual_exc] at hexc
  have hpv_eq := hβ .pv; rw [adjointNullResidual_pv] at hpv_eq
  set M_p := interfaceSlopeAbs P a .pv + interfaceKernelDiff P a .pv .pv
  have hpv_rel : M_p * β .pv = -(β .exc * interfaceKernelDiff P a .exc .pv +
      β .sst * interfaceKernelDiff P a .sst .pv) := by dsimp [M_p]; linarith
  have hsst_rel : β .sst * adjointBetaDenom P a =
      β .exc * (M_p * (interfaceSlopeAbs P a .exc - interfaceKernelDiff P a .exc .exc) +
        interfaceKernelDiff P a .pv .exc * interfaceKernelDiff P a .exc .pv) := by
    rw [adjointBetaDenom_def]
    change β .sst * (M_p * interfaceKernelDiff P a .sst .exc -
      interfaceKernelDiff P a .pv .exc * interfaceKernelDiff P a .sst .pv) = _
    linear_combination M_p * hexc - interfaceKernelDiff P a .pv .exc * hpv_rel
  have hsst_sol : β .sst = β .exc * adjointBetaSst P a := by
    rw [adjointBetaSst_def, ← mul_div_assoc]; exact (eq_div_iff hden).mpr hsst_rel
  have hpv_sol : β .pv = β .exc * adjointBetaPv P a := by
    rw [adjointBetaPv_def, ← mul_div_assoc]
    refine (eq_div_iff hpv).mpr ?_
    change β .pv * M_p = _; rw [mul_comm (β .pv) M_p, hpv_rel, hsst_sol]; ring
  cases n
  · simp
  · simpa using hpv_sol
  · simpa using hsst_sol

/-! ### 3. Fredholm solvability and effective diffusion coefficient $\mathscr{D}$ -/

/-- Fredholm solvability denominator `\sum_n \tau_n \beta_n |U_n'(a_n)|`, equal to
`|U_e'(a_e)| + \tau_p \beta_p |U_p'(a_p)| + \tau_s \beta_s |U_s'(a_s)|` when `\tau_e = 1` and
`\beta_e = 1`. -/
def adjointSolDenominator (P : NeuralFieldParams) (a β : SubtypePop → ℝ) : ℝ :=
  ∑ n : SubtypePop, P.tau n * β n * interfaceSlopeAbs P a n

/-- Unfolds `adjointSolDenominator`. -/
theorem adjointSolDenominator_def (P : NeuralFieldParams) (a β : SubtypePop → ℝ) :
    adjointSolDenominator P a β = ∑ n : SubtypePop, P.tau n * β n * interfaceSlopeAbs P a n := by
  rfl

/-- Explicit three-population expansion of `adjointSolDenominator`. -/
theorem adjointSolDenominator_eq_three_terms (P : NeuralFieldParams) (a β : SubtypePop → ℝ) :
    adjointSolDenominator P a β = P.tau .exc * β .exc * interfaceSlopeAbs P a .exc +
      P.tau .pv * β .pv * interfaceSlopeAbs P a .pv +
      P.tau .sst * β .sst * interfaceSlopeAbs P a .sst := by
  rw [adjointSolDenominator_def, sum_subtypePop]

/-- Normalized expansion `[|U_e'(a_e)| + \tau_p \beta_p |U_p'(a_p)| + \tau_s \beta_s |U_s'(a_s)|]`
when `\tau_e = 1` and `\beta_e = 1`. -/
theorem adjointSolDenominator_of_unit_exc {P : NeuralFieldParams} (hτe : P.tau .exc = 1)
    {a β : SubtypePop → ℝ} (hβe : β .exc = 1) :
    adjointSolDenominator P a β = interfaceSlopeAbs P a .exc +
      P.tau .pv * β .pv * interfaceSlopeAbs P a .pv +
      P.tau .sst * β .sst * interfaceSlopeAbs P a .sst := by
  rw [adjointSolDenominator_eq_three_terms, hτe, hβe, one_mul, one_mul]

/-- Pairing `\boldsymbol{\varphi}` against the translational drift `(\tau_n U_n'(x))_{n}` yields
`2 * adjointSolDenominator P a β` whenever `U_n'(a_n) \le 0` for all `n`. -/
theorem adjointInterfacePairing_tau_mul_deriv {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (hderiv : ∀ n, deriv (stationaryBumpProfile P a n) (a n) ≤ 0) (β : SubtypePop → ℝ) :
    adjointInterfacePairing β a (fun n x ↦ P.tau n * deriv (stationaryBumpProfile P a n) x) =
      2 * adjointSolDenominator P a β := by
  rw [adjointInterfacePairing_def, adjointSolDenominator_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hs : deriv (stationaryBumpProfile P a n) (a n) = -interfaceSlopeAbs P a n := by
    linarith [interfaceSlopeAbs_eq_neg_deriv_of_nonpos (hderiv n)]
  rw [deriv_stationaryBumpProfile_neg, hs]; ring

/-- Projection of the leading-order stochastic perturbation right-hand side onto `\beta \in
\ker(\mathcal{L}^*)`: `\mathcal{L}\boldsymbol{\Psi}\,dt` cancels identically. -/
theorem fredholm_inhomogeneous_pairing_eq {Ω : Type*} {P : NeuralFieldParams}
    {a β : SubtypePop → ℝ} (hβ : ∀ n, adjointNullResidual P a β n = 0)
    (hs : ∀ n, interfaceSlopeAbs P a n ≠ 0)
    (hderiv : ∀ n, deriv (stationaryBumpProfile P a n) (a n) ≤ 0)
    (Ψ : SubtypePop → ℝ → ℝ) (W : SubtypePop → ℝ → ℝ≥0 → Ω → ℝ)
    (ε dt dΔ : ℝ) (t : ℝ≥0) (ω : Ω) :
    adjointInterfacePairing β a
        (fun n x ↦ linearPerturbOp P a Ψ n x * dt +
          ε ^ (-(1 / 2 : ℝ)) * dΔ * (P.tau n * deriv (stationaryBumpProfile P a n) x) +
          W n x t ω) =
      dΔ * (ε ^ (-(1 / 2 : ℝ)) * (2 * adjointSolDenominator P a β)) +
        interfaceProjectedNoise W β a t ω := by
  have hL : adjointInterfacePairing β a (fun n x ↦ dt * linearPerturbOp P a Ψ n x) = 0 := by
    rw [adjointInterfacePairing_const_mul, adjointInterfacePairing_linearPerturbOp hs]
    have hz : (∑ n : SubtypePop,
        (adjointNullResidual P a β n / interfaceSlopeAbs P a n) * (Ψ n (-a n) - Ψ n (a n))) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by rw [hβ n, zero_div, zero_mul]
    rw [hz, mul_zero]
  have hrew : (fun n x ↦ linearPerturbOp P a Ψ n x * dt +
        ε ^ (-(1 / 2 : ℝ)) * dΔ * (P.tau n * deriv (stationaryBumpProfile P a n) x) + W n x t ω) =
      fun n x ↦ (dt * linearPerturbOp P a Ψ n x +
        (ε ^ (-(1 / 2 : ℝ)) * dΔ) * (P.tau n * deriv (stationaryBumpProfile P a n) x)) +
        W n x t ω := by ext n x; ring
  rw [hrew, adjointInterfacePairing_add, adjointInterfacePairing_add, hL, zero_add,
    adjointInterfacePairing_const_mul, adjointInterfacePairing_tau_mul_deriv hderiv,
    adjointInterfacePairing_wiener]; ring

/-- **Fredholm Solvability Reduction**: when `0 < ε`, `adjointSolDenominator P a β ≠ 0`, and
`U_n'(a_n) \le 0`, the unique bump displacement `dΔ` rendering the inhomogeneous forcing orthogonal
to `\boldsymbol{\varphi}` is
`scaledInterfaceDisplacement W (-Real.sqrt ε / (2 * adjointSolDenominator P a β)) β a t ω`. -/
theorem fredholm_displacement_of_solvability {Ω : Type*} {P : NeuralFieldParams}
    {a β : SubtypePop → ℝ} {ε : ℝ} (hε : 0 < ε) (hden : adjointSolDenominator P a β ≠ 0)
    (hderiv : ∀ n, deriv (stationaryBumpProfile P a n) (a n) ≤ 0)
    (W : SubtypePop → ℝ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) (dΔ : ℝ) :
    dΔ * (ε ^ (-(1 / 2 : ℝ)) * adjointInterfacePairing β a
        (fun n x ↦ P.tau n * deriv (stationaryBumpProfile P a n) x)) +
        interfaceProjectedNoise W β a t ω = 0 ↔
      dΔ = scaledInterfaceDisplacement W
        (-Real.sqrt ε / (2 * adjointSolDenominator P a β)) β a t ω := by
  rw [adjointInterfacePairing_tau_mul_deriv hderiv, scaledInterfaceDisplacement_def]
  have hpow_ne : ε ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have hmul_sqrt : ε ^ (-(1 / 2 : ℝ)) * Real.sqrt ε = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hε]; norm_num
  have h2den : 2 * adjointSolDenominator P a β ≠ 0 := mul_ne_zero two_ne_zero hden
  have hcoeff_ne : ε ^ (-(1 / 2 : ℝ)) * (2 * adjointSolDenominator P a β) ≠ 0 :=
    mul_ne_zero hpow_ne h2den
  constructor
  · intro h
    have hinv : 1 / ε ^ (-(1 / 2 : ℝ)) = Real.sqrt ε :=
      (div_eq_iff hpow_ne).mpr (by linarith [hmul_sqrt])
    calc dΔ = -interfaceProjectedNoise W β a t ω /
            (ε ^ (-(1 / 2 : ℝ)) * (2 * adjointSolDenominator P a β)) :=
          (eq_div_iff hcoeff_ne).mpr (by linarith)
      _ = -(1 / ε ^ (-(1 / 2 : ℝ))) / (2 * adjointSolDenominator P a β) *
            interfaceProjectedNoise W β a t ω := by ring
      _ = -Real.sqrt ε / (2 * adjointSolDenominator P a β) *
            interfaceProjectedNoise W β a t ω := by rw [hinv]
  · intro hdΔ; rw [hdΔ]
    calc -Real.sqrt ε / (2 * adjointSolDenominator P a β) * interfaceProjectedNoise W β a t ω *
          (ε ^ (-(1 / 2 : ℝ)) * (2 * adjointSolDenominator P a β)) +
          interfaceProjectedNoise W β a t ω
        = (-(ε ^ (-(1 / 2 : ℝ)) * Real.sqrt ε) *
            ((2 * adjointSolDenominator P a β) / (2 * adjointSolDenominator P a β)) + 1) *
            interfaceProjectedNoise W β a t ω := by ring
      _ = 0 := by rw [hmul_sqrt, div_self h2den]; ring

/-- Per-population spatial noise numerator `\mathscr{N}_n = \beta_n^2 [C_{nn}(0) - C_{nn}(2 a_n)]`.
-/
def diffusionNoiseComponent (κ : ℝ) (β a : SubtypePop → ℝ) (n : SubtypePop) : ℝ :=
  (β n) ^ 2 * (spatialNoiseCovShift κ 0 - spatialNoiseCovShift κ (2 * a n))

/-- Unfolds `diffusionNoiseComponent`. -/
theorem diffusionNoiseComponent_def (κ : ℝ) (β a : SubtypePop → ℝ) (n : SubtypePop) :
    diffusionNoiseComponent κ β a n =
      (β n) ^ 2 * (spatialNoiseCovShift κ 0 - spatialNoiseCovShift κ (2 * a n)) := by rfl

/-- When `\beta_e = 1`, the excitatory noise numerator equals `C_{ee}(0) - C_{ee}(2 a_e)`. -/
theorem diffusionNoiseComponent_exc_of_unit (κ : ℝ) {β : SubtypePop → ℝ} (hβe : β .exc = 1)
    (a : SubtypePop → ℝ) :
    diffusionNoiseComponent κ β a .exc =
      spatialNoiseCovShift κ 0 - spatialNoiseCovShift κ (2 * a .exc) := by
  rw [diffusionNoiseComponent_def, hβe, one_pow, one_mul]

/-- Every `diffusionNoiseComponent` is nonnegative. -/
theorem diffusionNoiseComponent_nonneg (κ : ℝ) (β a : SubtypePop → ℝ) (n : SubtypePop) :
    0 ≤ diffusionNoiseComponent κ β a n :=
  mul_nonneg (sq_nonneg _) (spatialNoiseCovShift_sub_nonneg κ (2 * a n))

/-- Strict positivity of `diffusionNoiseComponent` when `\kappa \ne 0`, `a_n \in (0, 180)`, and
`\beta_n \ne 0`. -/
theorem diffusionNoiseComponent_pos {κ : ℝ} (hκ : κ ≠ 0) {β a : SubtypePop → ℝ}
    {n : SubtypePop} (hβ : β n ≠ 0) (ha : a n ∈ Ioo (0 : ℝ) 180) :
    0 < diffusionNoiseComponent κ β a n :=
  mul_pos (sq_pos_of_ne_zero hβ) (spatialNoiseCovShift_sub_pos hκ ha)

/-- Effective theoretical wandering diffusion coefficient
`\mathscr{D} = (\mathscr{N}_e + \mathscr{N}_p + \mathscr{N}_s) /
(2 [\sum_n \tau_n \beta_n |U_n'(a_n)|]^2)`. -/
def effectiveDiffusionCoeff (P : NeuralFieldParams) (κ : ℝ) (a β : SubtypePop → ℝ) : ℝ :=
  (∑ n : SubtypePop, diffusionNoiseComponent κ β a n) / (2 * (adjointSolDenominator P a β) ^ 2)

/-- Unfolds `effectiveDiffusionCoeff`. -/
theorem effectiveDiffusionCoeff_def (P : NeuralFieldParams) (κ : ℝ) (a β : SubtypePop → ℝ) :
    effectiveDiffusionCoeff P κ a β =
      (∑ n : SubtypePop, diffusionNoiseComponent κ β a n) /
        (2 * (adjointSolDenominator P a β) ^ 2) := by rfl

/-- Explicit three-population formula for `effectiveDiffusionCoeff` when `\tau_e = 1` and
`\beta_e = 1`. -/
theorem effectiveDiffusionCoeff_eq_three_terms {P : NeuralFieldParams} (hτe : P.tau .exc = 1)
    (κ : ℝ) (a : SubtypePop → ℝ) {β : SubtypePop → ℝ} (hβe : β .exc = 1) :
    effectiveDiffusionCoeff P κ a β =
      (diffusionNoiseComponent κ β a .exc + diffusionNoiseComponent κ β a .pv +
        diffusionNoiseComponent κ β a .sst) /
        (2 * (interfaceSlopeAbs P a .exc + P.tau .pv * β .pv * interfaceSlopeAbs P a .pv +
          P.tau .sst * β .sst * interfaceSlopeAbs P a .sst) ^ 2) := by
  rw [effectiveDiffusionCoeff_def, sum_subtypePop, adjointSolDenominator_of_unit_exc hτe hβe]

/-- `effectiveDiffusionCoeff` is always nonnegative. -/
theorem effectiveDiffusionCoeff_nonneg (P : NeuralFieldParams) (κ : ℝ) (a β : SubtypePop → ℝ) :
    0 ≤ effectiveDiffusionCoeff P κ a β :=
  div_nonneg (Finset.sum_nonneg fun n _ ↦ diffusionNoiseComponent_nonneg κ β a n)
    (mul_nonneg zero_le_two (sq_nonneg _))

/-- Strict positivity `0 < effectiveDiffusionCoeff P κ a β` whenever `\kappa \ne 0`, `a_n \in
(0, 180)`, `\beta_e \ne 0`, and `adjointSolDenominator P a β ≠ 0`. -/
theorem effectiveDiffusionCoeff_pos {P : NeuralFieldParams} {κ : ℝ} (hκ : κ ≠ 0)
    {a β : SubtypePop → ℝ} (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 180) (hβe : β .exc ≠ 0)
    (hden : adjointSolDenominator P a β ≠ 0) : 0 < effectiveDiffusionCoeff P κ a β := by
  rw [effectiveDiffusionCoeff_def]
  refine div_pos ?_ (mul_pos zero_lt_two (sq_pos_of_ne_zero hden))
  exact Finset.sum_pos' (fun n _ ↦ diffusionNoiseComponent_nonneg κ β a n)
    ⟨SubtypePop.exc, Finset.mem_univ _, diffusionNoiseComponent_pos hκ hβe (ha .exc)⟩

/-- Leading-order stochastic bump center displacement process `\Delta(t)`, obtained by integrating
the Fredholm-projected interface noise with scaling `-\sqrt{\epsilon} / (2 \cdot \mathrm{denom})`.
-/
def wanderingDisplacement {Ω : Type*} (P : NeuralFieldParams) (ε : ℝ)
    (W : SubtypePop → ℝ → ℝ≥0 → Ω → ℝ) (a β : SubtypePop → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  scaledInterfaceDisplacement W (-Real.sqrt ε / (2 * adjointSolDenominator P a β)) β a t ω

/-- Unfolds `wanderingDisplacement`. -/
theorem wanderingDisplacement_def {Ω : Type*} (P : NeuralFieldParams) (ε : ℝ)
    (W : SubtypePop → ℝ → ℝ≥0 → Ω → ℝ) (a β : SubtypePop → ℝ) (t : ℝ≥0) (ω : Ω) :
    wanderingDisplacement P ε W a β t ω =
      scaledInterfaceDisplacement W (-Real.sqrt ε / (2 * adjointSolDenominator P a β)) β a t ω := by
  rfl

private lemma filterRingCov_vonMisesFilter_eq_spatialNoiseCov (κ x y : ℝ) :
    filterRingCov (vonMisesFilter κ) x y = spatialNoiseCov κ x y := by
  rw [filterRingCov_def, spatialNoiseCov_def]

private lemma filterRingCov_vonMisesFilter_zero_right (κ d : ℝ) :
    filterRingCov (vonMisesFilter κ) d 0 = spatialNoiseCovShift κ d := by
  rw [filterRingCov_vonMisesFilter_eq_spatialNoiseCov, spatialNoiseCov_eq_shift, sub_zero]

private lemma two_mul_wandering_scale_sq {ε : ℝ} (hε : 0 ≤ ε) (D_sol N T : ℝ) :
    2 * (-Real.sqrt ε / (2 * D_sol)) ^ 2 * N * T = ε * (N / (2 * D_sol ^ 2)) * T := by
  have hsq : (-Real.sqrt ε / (2 * D_sol)) ^ 2 = ε / (4 * D_sol ^ 2) := by
    rw [show (-Real.sqrt ε / (2 * D_sol)) ^ 2 = (Real.sqrt ε) ^ 2 / (4 * D_sol ^ 2) by ring,
      Real.sq_sqrt hε]
  rw [hsq, div_eq_mul_inv, div_eq_mul_inv, mul_inv (4 : ℝ) (D_sol ^ 2),
    mul_inv (2 : ℝ) (D_sol ^ 2)]; ring

/-- At initial time `t = 0`, `wanderingDisplacement` vanishes almost surely (`\Delta(0) = 0` a.s.).
-/
theorem wanderingDisplacement_zero_ae {Ω : Type*} [MeasurableSpace Ω] {P_prob : Measure Ω}
    {F : SubtypePop → ℝ → ℝ} {W : SubtypePop → ℝ → ℝ≥0 → Ω → ℝ}
    (hW : IsSpatiallyFilteredWienerField F W P_prob)
    (P : NeuralFieldParams) (ε : ℝ) (a β : SubtypePop → ℝ) :
    wanderingDisplacement P ε W a β 0 =ᵐ[P_prob] 0 :=
  hW.scaledInterfaceDisplacement_zero_ae _ β a

/-- **Mean-Zero Wandering Displacement (`\langle \Delta(t) \rangle = 0`)**: for any spatially
filtered Wiener field `W`, the reduced bump displacement has expectation zero at every time `t`. -/
theorem wanderingDisplacement_mean_zero {Ω : Type*} [MeasurableSpace Ω] {P_prob : Measure Ω}
    {F : SubtypePop → ℝ → ℝ} {W : SubtypePop → ℝ → ℝ≥0 → Ω → ℝ}
    (hW : IsSpatiallyFilteredWienerField F W P_prob)
    (P : NeuralFieldParams) (ε : ℝ) (a β : SubtypePop → ℝ) (t : ℝ≥0) :
    ∫ ω, wanderingDisplacement P ε W a β t ω ∂P_prob = 0 :=
  hW.integral_scaledInterfaceDisplacement _ β a t

/-- **Exact Linear-in-Time Second Moment (`\langle \Delta(t)^2 \rangle = \epsilon \mathscr{D} t`)**:
under independent von Mises spatially filtered Wiener noise across the three populations and
`0 ≤ ε`, the second moment of `wanderingDisplacement` equals `\epsilon \mathscr{D} t`. -/
theorem wanderingDisplacement_sq_integral_eq_diffusion {Ω : Type*} [MeasurableSpace Ω]
    {P_prob : Measure Ω} {κ : ℝ} {W : SubtypePop → ℝ → ℝ≥0 → Ω → ℝ}
    (hW : IsSpatiallyFilteredWienerField (fun _ ↦ vonMisesFilter κ) W P_prob)
    (P : NeuralFieldParams) {ε : ℝ} (hε : 0 ≤ ε) (a β : SubtypePop → ℝ) (t : ℝ≥0) :
    ∫ ω, (wanderingDisplacement P ε W a β t ω) ^ 2 ∂P_prob =
      ε * effectiveDiffusionCoeff P κ a β * (t : ℝ) := by
  simp_rw [wanderingDisplacement_def]
  rw [hW.integral_sq_scaledInterfaceDisplacement (fun _ ↦ periodic_vonMisesFilter κ)]
  simp_rw [filterRingCov_vonMisesFilter_zero_right, ← diffusionNoiseComponent_def]
  rw [effectiveDiffusionCoeff_def, two_mul_wandering_scale_sq hε]

/-- **Exact Linear-in-Time Variance (`\mathrm{Var}[\Delta(t)] = \epsilon \mathscr{D} t`)**:
under independent von Mises spatially filtered Wiener noise across the three populations and
`0 ≤ ε`, the variance of `wanderingDisplacement` equals `\epsilon \mathscr{D} t`. -/
theorem wanderingDisplacement_variance_eq_diffusion {Ω : Type*} [MeasurableSpace Ω]
    {P_prob : Measure Ω} {κ : ℝ} {W : SubtypePop → ℝ → ℝ≥0 → Ω → ℝ}
    (hW : IsSpatiallyFilteredWienerField (fun _ ↦ vonMisesFilter κ) W P_prob)
    (P : NeuralFieldParams) {ε : ℝ} (hε : 0 ≤ ε) (a β : SubtypePop → ℝ) (t : ℝ≥0) :
    ProbabilityTheory.variance (wanderingDisplacement P ε W a β t) P_prob =
      ε * effectiveDiffusionCoeff P κ a β * (t : ℝ) := by
  have := hW.isProbabilityMeasure
  have hm : MemLp (wanderingDisplacement P ε W a β t) 2 P_prob :=
    hW.memLp_two_scaledInterfaceDisplacement _ β a t
  rw [variance_of_integral_eq_zero hm.aemeasurable (wanderingDisplacement_mean_zero hW P ε a β t),
    wanderingDisplacement_sq_integral_eq_diffusion hW P hε a β t]

/-- Two-time Brownian covariance `\mathrm{Cov}[\Delta(t), \Delta(s)] = \epsilon \mathscr{D} \min(t,
s)` of `wanderingDisplacement`. -/
theorem wanderingDisplacement_covariance_eq_diffusion {Ω : Type*} [MeasurableSpace Ω]
    {P_prob : Measure Ω} {κ : ℝ} {W : SubtypePop → ℝ → ℝ≥0 → Ω → ℝ}
    (hW : IsSpatiallyFilteredWienerField (fun _ ↦ vonMisesFilter κ) W P_prob)
    (P : NeuralFieldParams) {ε : ℝ} (hε : 0 ≤ ε) (a β : SubtypePop → ℝ) (t s : ℝ≥0) :
    ProbabilityTheory.covariance
        (wanderingDisplacement P ε W a β t) (wanderingDisplacement P ε W a β s) P_prob =
      ε * effectiveDiffusionCoeff P κ a β * (min t s : ℝ≥0) := by
  change ProbabilityTheory.covariance
    (scaledInterfaceDisplacement W (-Real.sqrt ε / (2 * adjointSolDenominator P a β)) β a t)
    (scaledInterfaceDisplacement W (-Real.sqrt ε / (2 * adjointSolDenominator P a β)) β a s)
    P_prob = _
  rw [hW.covariance_scaledInterfaceDisplacement (fun _ ↦ periodic_vonMisesFilter κ)]
  simp_rw [filterRingCov_vonMisesFilter_zero_right, ← diffusionNoiseComponent_def]
  rw [effectiveDiffusionCoeff_def, two_mul_wandering_scale_sq hε]

/-- Stationary increment variance `\mathrm{Var}[\Delta(t) - \Delta(s)] = \epsilon \mathscr{D} (t -
s)` for `s ≤ t`. -/
theorem wanderingDisplacement_increment_variance_eq_diffusion {Ω : Type*} [MeasurableSpace Ω]
    {P_prob : Measure Ω} {κ : ℝ} {W : SubtypePop → ℝ → ℝ≥0 → Ω → ℝ}
    (hW : IsSpatiallyFilteredWienerField (fun _ ↦ vonMisesFilter κ) W P_prob)
    (P : NeuralFieldParams) {ε : ℝ} (hε : 0 ≤ ε) (a β : SubtypePop → ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ProbabilityTheory.variance
        (fun ω ↦ wanderingDisplacement P ε W a β t ω -
          wanderingDisplacement P ε W a β s ω) P_prob =
      ε * effectiveDiffusionCoeff P κ a β * ((t : ℝ) - (s : ℝ)) := by
  simp_rw [wanderingDisplacement_def]
  rw [hW.variance_sub_scaledInterfaceDisplacement (fun _ ↦ periodic_vonMisesFilter κ) _ β a hst]
  simp_rw [filterRingCov_vonMisesFilter_zero_right, ← diffusionNoiseComponent_def]
  rw [effectiveDiffusionCoeff_def, two_mul_wandering_scale_sq hε]

/-- Strict positivity of `\mathrm{Var}[\Delta(t)] > 0` for `0 < ε`, `0 < t`, `\kappa \ne 0`,
`a_n \in (0, 180)`, `\beta_e \ne 0`, and `adjointSolDenominator P a β ≠ 0`. -/
theorem wanderingDisplacement_variance_pos {Ω : Type*} [MeasurableSpace Ω]
    {P_prob : Measure Ω} {κ : ℝ} (hκ : κ ≠ 0) {W : SubtypePop → ℝ → ℝ≥0 → Ω → ℝ}
    (hW : IsSpatiallyFilteredWienerField (fun _ ↦ vonMisesFilter κ) W P_prob)
    {P : NeuralFieldParams} {ε : ℝ} (hε : 0 < ε) {a β : SubtypePop → ℝ}
    (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 180) (hβe : β .exc ≠ 0)
    (hden : adjointSolDenominator P a β ≠ 0) {t : ℝ≥0} (ht : 0 < t) :
    0 < ProbabilityTheory.variance (wanderingDisplacement P ε W a β t) P_prob := by
  rw [wanderingDisplacement_variance_eq_diffusion hW P hε.le a β t]
  exact mul_pos (mul_pos hε (effectiveDiffusionCoeff_pos hκ ha hβe hden)) (NNReal.coe_pos.mpr ht)

/-- Effective diffusion coefficient under general cross-population spatial noise covariance
`crossCov`, retaining all off-diagonal cross-covariance terms `m \ne n`. -/
def correlatedDiffusionCoeff (P : NeuralFieldParams)
    (crossCov : SubtypePop → SubtypePop → ℝ → ℝ → ℝ) (a β : SubtypePop → ℝ) : ℝ :=
  (∑ m : SubtypePop, ∑ n : SubtypePop, β m * β n *
    (crossCov m n (-a m) (-a n) - crossCov m n (-a m) (a n) -
      crossCov m n (a m) (-a n) + crossCov m n (a m) (a n))) /
    (4 * (adjointSolDenominator P a β) ^ 2)

/-- Unfolds `correlatedDiffusionCoeff`. -/
theorem correlatedDiffusionCoeff_def (P : NeuralFieldParams)
    (crossCov : SubtypePop → SubtypePop → ℝ → ℝ → ℝ) (a β : SubtypePop → ℝ) :
    correlatedDiffusionCoeff P crossCov a β =
      (∑ m : SubtypePop, ∑ n : SubtypePop, β m * β n *
        (crossCov m n (-a m) (-a n) - crossCov m n (-a m) (a n) -
          crossCov m n (a m) (-a n) + crossCov m n (a m) (a n))) /
        (4 * (adjointSolDenominator P a β) ^ 2) := by rfl

/-- Filter-kernel simplification of `correlatedDiffusionCoeff` for `360`-periodic even filters. -/
theorem correlatedDiffusionCoeff_eq_crossFilter (P : NeuralFieldParams)
    {F : SubtypePop → ℝ → ℝ} (hper : ∀ m, Function.Periodic (F m) 360)
    (heven : ∀ m, Function.Even (F m)) (a β : SubtypePop → ℝ) :
    correlatedDiffusionCoeff P (fun m n ↦ filterRingCrossCov (F m) (F n)) a β =
      (∑ m : SubtypePop, ∑ n : SubtypePop, β m * β n *
        (filterRingCrossCov (F m) (F n) (a m - a n) 0 -
          filterRingCrossCov (F m) (F n) (a m + a n) 0)) /
        (2 * (adjointSolDenominator P a β) ^ 2) := by
  rw [correlatedDiffusionCoeff_def]
  have hnum : (∑ m : SubtypePop, ∑ n : SubtypePop, β m * β n *
      (filterRingCrossCov (F m) (F n) (-a m) (-a n) -
        filterRingCrossCov (F m) (F n) (-a m) (a n) -
        filterRingCrossCov (F m) (F n) (a m) (-a n) +
        filterRingCrossCov (F m) (F n) (a m) (a n))) =
      2 * ∑ m : SubtypePop, ∑ n : SubtypePop, β m * β n *
        (filterRingCrossCov (F m) (F n) (a m - a n) 0 -
          filterRingCrossCov (F m) (F n) (a m + a n) 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [filterRingCrossCov_interface_quad_eq (hper m) (hper n) (heven m) (heven n)]; ring
  rw [hnum, div_eq_mul_inv, div_eq_mul_inv, mul_inv (4 : ℝ) ((adjointSolDenominator P a β) ^ 2),
    mul_inv (2 : ℝ) ((adjointSolDenominator P a β) ^ 2)]; ring

/-- Diagonal von Mises specialization reducing `correlatedDiffusionCoeff` to
`effectiveDiffusionCoeff`. -/
theorem correlatedDiffusionCoeff_diagonal_eq_effectiveDiffusionCoeff (P : NeuralFieldParams)
    (κ : ℝ) (a β : SubtypePop → ℝ) :
    correlatedDiffusionCoeff P
        (fun m n x y ↦ if m = n then spatialNoiseCov κ x y else 0) a β =
      effectiveDiffusionCoeff P κ a β := by
  rw [correlatedDiffusionCoeff_def, effectiveDiffusionCoeff_def]
  have hnum : (∑ m : SubtypePop, ∑ n : SubtypePop, β m * β n *
      ((if m = n then spatialNoiseCov κ (-a m) (-a n) else 0) -
        (if m = n then spatialNoiseCov κ (-a m) (a n) else 0) -
        (if m = n then spatialNoiseCov κ (a m) (-a n) else 0) +
        (if m = n then spatialNoiseCov κ (a m) (a n) else 0))) =
      2 * ∑ m : SubtypePop, diffusionNoiseComponent κ β a m := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte, ← filterRingCov_vonMisesFilter_eq_spatialNoiseCov]
      rw [filterRingCov_symm (vonMisesFilter κ) (a m) (-a m)]
      have hquad := filterRingCov_interface_quad_eq (periodic_vonMisesFilter κ) (a m)
      rw [filterRingCov_vonMisesFilter_zero_right, filterRingCov_vonMisesFilter_zero_right]
        at hquad
      rw [diffusionNoiseComponent_def]; linear_combination (β m ^ 2) * hquad
    · intro n _ hnm; simp [hnm.symm]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  rw [hnum, div_eq_mul_inv, div_eq_mul_inv, mul_inv (4 : ℝ) ((adjointSolDenominator P a β) ^ 2),
    mul_inv (2 : ℝ) ((adjointSolDenominator P a β) ^ 2)]; ring

/-- **Correlated Cross-Population Wandering Variance Theorem**: mean zero, second moment, and
variance of `wanderingDisplacement` under `IsCorrelatedSpatialWienerField crossCov W P_prob`. -/
theorem wanderingDisplacement_variance_eq_correlatedDiffusion {Ω : Type*} [MeasurableSpace Ω]
    {P_prob : Measure Ω} {crossCov : SubtypePop → SubtypePop → ℝ → ℝ → ℝ}
    {W : SubtypePop → ℝ → ℝ≥0 → Ω → ℝ}
    (hW : IsCorrelatedSpatialWienerField crossCov W P_prob)
    (P : NeuralFieldParams) {ε : ℝ} (hε : 0 ≤ ε) (a β : SubtypePop → ℝ) (t : ℝ≥0) :
    (∫ ω, wanderingDisplacement P ε W a β t ω ∂P_prob = 0) ∧
      (∫ ω, (wanderingDisplacement P ε W a β t ω) ^ 2 ∂P_prob =
        ε * correlatedDiffusionCoeff P crossCov a β * (t : ℝ)) ∧
      ProbabilityTheory.variance (wanderingDisplacement P ε W a β t) P_prob =
        ε * correlatedDiffusionCoeff P crossCov a β * (t : ℝ) := by
  have hmean : ∫ ω, wanderingDisplacement P ε W a β t ω ∂P_prob = 0 :=
    hW.integral_scaledInterfaceDisplacement _ β a t
  have hvar : ProbabilityTheory.variance (wanderingDisplacement P ε W a β t) P_prob =
      ε * correlatedDiffusionCoeff P crossCov a β * (t : ℝ) := by
    change ProbabilityTheory.variance
      (scaledInterfaceDisplacement W (-Real.sqrt ε / (2 * adjointSolDenominator P a β)) β a t)
      P_prob = _
    rw [hW.variance_scaledInterfaceDisplacement_of_correlated, correlatedDiffusionCoeff_def]
    set D_sol := adjointSolDenominator P a β
    have hsq : (-Real.sqrt ε / (2 * D_sol)) ^ 2 = ε / (4 * D_sol ^ 2) := by
      rw [show (-Real.sqrt ε / (2 * D_sol)) ^ 2 = (Real.sqrt ε) ^ 2 / (4 * D_sol ^ 2) by ring,
        Real.sq_sqrt hε]
    rw [hsq, div_eq_mul_inv, div_eq_mul_inv]; ring
  have hsq_int : ∫ ω, (wanderingDisplacement P ε W a β t ω) ^ 2 ∂P_prob =
      ε * correlatedDiffusionCoeff P crossCov a β * (t : ℝ) := by
    have := hW.isProbabilityMeasure
    have hm : MemLp (wanderingDisplacement P ε W a β t) 2 P_prob :=
      hW.memLp_two_scaledInterfaceDisplacement _ β a t
    rw [← variance_of_integral_eq_zero hm.aemeasurable hmean, hvar]
  exact ⟨hmean, hsq_int, hvar⟩

end Papers.arxiv_2609_13074
