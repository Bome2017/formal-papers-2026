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

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2607_21112.Auxiliary

/-!
# Static Neural Interpolation and Collocation Matrices (`arXiv:2607.21112`)

Formalization of Section 3 (together with the static depth-$2$ neural interpolation problem of
Section 1) of Martin Gugat, *"Exact ensemble controllability for neural differential equations via
neural interpolation"* (`arXiv:2607.21112`).

Given $N$ pairwise distinct interpolation nodes $z^1, \ldots, z^N \in \mathbb{R}^d$ and $N$ target
values $z^{\mathrm{desi}, 1}, \ldots, z^{\mathrm{desi}, N} \in \mathbb{R}^d$, we construct the
neural interpolant
$$F(y) = \sum_{j=1}^N G_0(y, z^j) w^j$$
together with its explicit realization as a depth-$2$ $\tanh$ neural network `NeuralArch 2 d d` of
inner width $2 N d$, intermediate dimension $N$, and outer width $2 N$ whose outer weight matrix
depends linearly on $w$. Reducing the exact interpolation equations $F(z^k) = z^{\mathrm{desi}, k}$
to linear systems with the symmetric $N \times N$ collocation matrix
$P = (G_0(z^k, z^j))_{k, j = 1}^N$, we establish strict row diagonal dominance with margin
$> \varepsilon$, invertibility, positive definiteness, Rayleigh and eigenvalue lower bounds
$\ge \varepsilon$, Varah's $\ell_\infty$ inverse bound
$\|P^{-1} v\|_\infty \le \varepsilon^{-1} \|v\|_\infty$, existence and uniqueness of the
interpolating weights $w^1, \ldots, w^N$, uniform `Seminorm` a priori parameter bounds, asymptotic
convergence $P(\gamma_2) \to I$ and $w^k(\gamma_2) \to z^{\mathrm{desi}, k}$ as
$\gamma_2 \to \infty$ (both for fixed $h_2 > 0$ and for coupled $h_2(\gamma_2)$), and a concrete
three-node non-collinear witness in $\mathbb{R}^3$.

## Main declarations

- `Papers.arxiv_2607_21112.minPairwiseDist`,
  `Papers.arxiv_2607_21112.minPairwiseDist_pos_iff`,
  `Papers.arxiv_2607_21112.minPairwiseDist_le_norm_sub`: minimum off-diagonal $\ell_\infty$
  node separation $\Delta = \min_{j \neq k} \|z^j - z^k\|_\infty$ for $N \ge 2$ and its positivity
  characterization via injectivity.
- `Papers.arxiv_2607_21112.interpolationMatrix`,
  `Papers.arxiv_2607_21112.neuralInterpolant`,
  `Papers.arxiv_2607_21112.weightMatrixOfCols`,
  `Papers.arxiv_2607_21112.interpolationWeights`: collocation matrix $P$, kernel-sum neural
  interpolant $F$, column-assembled $d \times N$ weight matrix $W$, and explicit inverse-matrix
  interpolating weights.
- `Papers.arxiv_2607_21112.outerWeightMatrix2N`,
  `Papers.arxiv_2607_21112.depth2InterpolantArch`,
  `Papers.arxiv_2607_21112.depth2InterpolantArch_eval`: explicit depth-$2$ $\tanh$ neural
  network architecture realizing `neuralInterpolant` with outer matrix linear in $w$.
- `Papers.arxiv_2607_21112.rowDomMargin_interpolationMatrix_gt`,
  `Papers.arxiv_2607_21112.interpolationMatrix_isStrictlyRowDiagDominant`,
  `Papers.arxiv_2607_21112.interpolationMatrix_posDef`,
  `Papers.arxiv_2607_21112.mul_sum_sq_le_dotProduct_interpolationMatrix`,
  `Papers.arxiv_2607_21112.le_eigenvalues_interpolationMatrix`,
  `Papers.arxiv_2607_21112.norm_interpolationMatrix_inv_mulVec_le`: Gershgorin margin,
  positive definiteness, quadratic-form and eigenvalue lower bounds $\ge \varepsilon$, and Varah
  $\ell_\infty$ inverse estimate for $P$.
- `Papers.arxiv_2607_21112.neuralInterpolant_interpolationWeights_eq`,
  `Papers.arxiv_2607_21112.eq_interpolationWeights_of_neuralInterpolant_eq`,
  `Papers.arxiv_2607_21112.norm_interpolationWeights_le`: exact Lagrange-type neural
  interpolation, uniqueness of weights, and uniform $\ell_\infty$ weight bound.
- `Papers.arxiv_2607_21112.exists_interpolation_params`,
  `Papers.arxiv_2607_21112.exists_neuralInterpolant_and_apriori_bound`,
  `Papers.arxiv_2607_21112.exists_neuralInterpolant_of_injective`: existence of admissible
  scaling parameters $(\gamma_1, \gamma_2)$ and uniform `Seminorm` a priori bounds on
  $(W, h_1, h_2, \gamma_1, \gamma_2)$.
- `Papers.arxiv_2607_21112.tendsto_interpolationMatrix_one_of_fixed_h2`,
  `Papers.arxiv_2607_21112.tendsto_interpolationWeights_of_fixed_h2`,
  `Papers.arxiv_2607_21112.tendsto_interpolationMatrix_h2Param_one`,
  `Papers.arxiv_2607_21112.tendsto_interpolationWeights_h2Param`: asymptotic convergence
  $P(\gamma_2) \to I$ and $w^k(\gamma_2) \to z^{\mathrm{desi}, k}$ as $\gamma_2 \to \infty$ in both
  the fixed-$h_2$ and coupled-$h_2(\gamma_2)$ regimes.
- `Papers.arxiv_2607_21112.exists_threeNoncollinearNodes_interpolation_witness`: concrete
  $N = 3, d = 3$ non-collinear intended-domain witness.

## Source correspondence

- `\label{interpolproblem}`, `\label{fdefinition}`:
  `Papers.arxiv_2607_21112.neuralInterpolant`,
  `Papers.arxiv_2607_21112.outerWeightMatrix2N`,
  `Papers.arxiv_2607_21112.depth2InterpolantArch`,
  `Papers.arxiv_2607_21112.depth2InterpolantArch_eval`.
- `\label{thm2}`, `\label{apriori}`:
  `Papers.arxiv_2607_21112.minPairwiseDist`,
  `Papers.arxiv_2607_21112.interpolationMatrix`,
  `Papers.arxiv_2607_21112.weightMatrixOfCols`,
  `Papers.arxiv_2607_21112.interpolationWeights`,
  `Papers.arxiv_2607_21112.rowDomMargin_interpolationMatrix_gt`,
  `Papers.arxiv_2607_21112.interpolationMatrix_isStrictlyRowDiagDominant`,
  `Papers.arxiv_2607_21112.interpolationMatrix_posDef`,
  `Papers.arxiv_2607_21112.mul_sum_sq_le_dotProduct_interpolationMatrix`,
  `Papers.arxiv_2607_21112.le_eigenvalues_interpolationMatrix`,
  `Papers.arxiv_2607_21112.norm_interpolationMatrix_inv_mulVec_le`,
  `Papers.arxiv_2607_21112.neuralInterpolant_interpolationWeights_eq`,
  `Papers.arxiv_2607_21112.eq_interpolationWeights_of_neuralInterpolant_eq`,
  `Papers.arxiv_2607_21112.norm_interpolationWeights_le`,
  `Papers.arxiv_2607_21112.exists_interpolation_params`,
  `Papers.arxiv_2607_21112.exists_apriori_bound_of_gershgorin`,
  `Papers.arxiv_2607_21112.exists_neuralInterpolant_and_apriori_bound`,
  `Papers.arxiv_2607_21112.exists_neuralInterpolant_of_injective`.
- `\label{remark2}`:
  `Papers.arxiv_2607_21112.tendsto_interpolationMatrix_one_of_fixed_h2`,
  `Papers.arxiv_2607_21112.tendsto_interpolationWeights_of_fixed_h2`,
  `Papers.arxiv_2607_21112.tendsto_interpolationMatrix_one_of_fixed_h2_inv_lam`,
  `Papers.arxiv_2607_21112.tendsto_interpolationWeights_of_fixed_h2_inv_lam`,
  `Papers.arxiv_2607_21112.tendsto_interpolationMatrix_h2Param_one`,
  `Papers.arxiv_2607_21112.tendsto_interpolationWeights_h2Param`.

## Formalization Notes

- In `\label{remark2}`, the displayed hyperbolic-cosine ratio bound treats $h_2 > 0$ as fixed while
  $\gamma_2 \to \infty$ under $1 - 4 \exp(-2 (\mu - 1) \lambda \Delta \gamma_1) > 0$, whereas under
  the coupled parameter choice `\label{h2defi2004}` the shift $h_2(\gamma_2)$ grows linearly with
  $\gamma_2$ and off-diagonal decay uses $\kappa(\gamma_1) > 0$ from `\label{ungleichun202501}`.
  Both regimes imply $P(\gamma_2) \to I$ and $w^k(\gamma_2) \to z^{\mathrm{desi}, k}$ as
  $\gamma_2 \to \infty$, and both are formalized below.
-/

@[expose] public section

namespace Papers.arxiv_2607_21112

open scoped Matrix

/-! ### Section 3, Part 1: Separation, collocation matrix, interpolant, and depth-2 network -/

/-- Minimum off-diagonal pairwise $\ell_\infty$ separation
$\Delta = \min_{j \neq k} \|z^j - z^k\|_\infty$ of an $N$-tuple of points in
$\mathrm{Fin}\, d \to \mathbb{R}$ for $N \ge 2$. -/
noncomputable def minPairwiseDist {N d : ℕ} (hN : 2 ≤ N) (z : Fin N → Fin d → ℝ) : ℝ :=
  ((Finset.univ : Finset (Fin N)).offDiag.image (fun p ↦ ‖z p.1 - z p.2‖)).min'
    (by
      refine ⟨‖z ⟨0, by omega⟩ - z ⟨1, by omega⟩‖, Finset.mem_image.mpr ?_⟩
      exact ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
          Fin.ne_of_val_ne (by norm_num)⟩, rfl⟩)

/-- Definitional unfolding of `minPairwiseDist` as `Finset.min'` over off-diagonal distances. -/
theorem minPairwiseDist_def {N d : ℕ} (hN : 2 ≤ N) (z : Fin N → Fin d → ℝ) :
    minPairwiseDist hN z =
      ((Finset.univ : Finset (Fin N)).offDiag.image (fun p ↦ ‖z p.1 - z p.2‖)).min'
        (by
          refine ⟨‖z ⟨0, by omega⟩ - z ⟨1, by omega⟩‖, Finset.mem_image.mpr ?_⟩
          exact ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
            Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
              Fin.ne_of_val_ne (by norm_num)⟩, rfl⟩) :=
  rfl

/-- Every distinct pair of nodes $z^j, z^k$ ($j \neq k$) is separated by at least
`minPairwiseDist hN z` in the $\ell_\infty$ norm. -/
theorem minPairwiseDist_le_norm_sub {N d : ℕ} (hN : 2 ≤ N) (z : Fin N → Fin d → ℝ)
    {j k : Fin N} (hjk : j ≠ k) :
    minPairwiseDist hN z ≤ ‖z j - z k‖ := by
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨(j, k),
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ k, hjk⟩, rfl⟩

/-- Universal lower-bound characterization of `minPairwiseDist hN z`. -/
@[simp, grind =]
theorem le_minPairwiseDist_iff {N d : ℕ} (hN : 2 ≤ N) {z : Fin N → Fin d → ℝ} {c : ℝ} :
    c ≤ minPairwiseDist hN z ↔ ∀ j k : Fin N, j ≠ k → c ≤ ‖z j - z k‖ := by
  rw [minPairwiseDist_def, Finset.le_min'_iff]
  constructor
  · intro h j k hjk
    exact h _ (Finset.mem_image.mpr ⟨(j, k),
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ k, hjk⟩, rfl⟩)
  · intro h x hx
    rcases Finset.mem_image.mp hx with ⟨⟨j, k⟩, hmem, rfl⟩
    exact h j k (Finset.mem_offDiag.mp hmem).2.2

/-- `minPairwiseDist hN z` is attained at some distinct pair of indices $j \neq k$. -/
theorem exists_ne_norm_sub_eq_minPairwiseDist {N d : ℕ} (hN : 2 ≤ N) (z : Fin N → Fin d → ℝ) :
    ∃ j k : Fin N, j ≠ k ∧ ‖z j - z k‖ = minPairwiseDist hN z := by
  have hne : ((Finset.univ : Finset (Fin N)).offDiag.image (fun p ↦ ‖z p.1 - z p.2‖)).Nonempty :=
    ⟨‖z ⟨0, by omega⟩ - z ⟨1, by omega⟩‖, Finset.mem_image.mpr
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
          Fin.ne_of_val_ne (by norm_num)⟩, rfl⟩⟩
  rcases Finset.mem_image.mp (Finset.min'_mem _ hne) with ⟨⟨j, k⟩, hjk, heq⟩
  exact ⟨j, k, (Finset.mem_offDiag.mp hjk).2.2, heq⟩

/-- `minPairwiseDist hN z` is always nonnegative. -/
theorem minPairwiseDist_nonneg {N d : ℕ} (hN : 2 ≤ N) (z : Fin N → Fin d → ℝ) :
    0 ≤ minPairwiseDist hN z :=
  (le_minPairwiseDist_iff hN).mpr fun _ _ _ ↦ norm_nonneg _

/-- For $N \ge 2$, the minimum pairwise distance `minPairwiseDist hN z` is strictly positive if and
only if the node tuple $z : \mathrm{Fin}\, N \to \mathrm{Fin}\, d \to \mathbb{R}$ is injective. -/
theorem minPairwiseDist_pos_iff {N d : ℕ} (hN : 2 ≤ N) {z : Fin N → Fin d → ℝ} :
    0 < minPairwiseDist hN z ↔ Function.Injective z := by
  rw [minPairwiseDist_def, Finset.lt_min'_iff]
  constructor
  · intro h j k hzk
    by_contra hne
    have hpos := h ‖z j - z k‖ (Finset.mem_image.mpr ⟨(j, k),
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ k, hne⟩, rfl⟩)
    rw [hzk, sub_self, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hinj x hx
    rcases Finset.mem_image.mp hx with ⟨⟨j, k⟩, hjk, rfl⟩
    exact norm_sub_pos_iff.mpr (hinj.ne (Finset.mem_offDiag.mp hjk).2.2)

/-- The $N \times N$ collocation matrix $P = (G_0(z^k, z^j))_{k, j = 1}^N$ associated with nodes
$z : \mathrm{Fin}\, N \to \mathrm{Fin}\, d \to \mathbb{R}$ and kernel parameters
$(\gamma_1, h_1, \gamma_2, h_2)$. -/
noncomputable def interpolationMatrix {N d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ)
    (z : Fin N → Fin d → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k j ↦ kernelG0 γ₁ h₁ γ₂ h₂ (z k) (z j)

/-- Definitional unfolding of `interpolationMatrix`. -/
theorem interpolationMatrix_def {N d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ) (z : Fin N → Fin d → ℝ) :
    interpolationMatrix γ₁ h₁ γ₂ h₂ z =
      Matrix.of fun k j ↦ kernelG0 γ₁ h₁ γ₂ h₂ (z k) (z j) :=
  rfl

@[simp, grind =]
theorem interpolationMatrix_apply {N d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ)
    (z : Fin N → Fin d → ℝ) (k j : Fin N) :
    interpolationMatrix γ₁ h₁ γ₂ h₂ z k j = kernelG0 γ₁ h₁ γ₂ h₂ (z k) (z j) :=
  rfl

/-- Kernel-sum neural interpolant $F(y) = \sum_{j=1}^N G_0(y, z^j) w^j$ mapping
$\mathrm{Fin}\, d \to \mathbb{R}$ to $\mathrm{Fin}\, d \to \mathbb{R}$. -/
noncomputable def neuralInterpolant {N d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ)
    (z w : Fin N → Fin d → ℝ) (y : Fin d → ℝ) : Fin d → ℝ :=
  ∑ j : Fin N, kernelG0 γ₁ h₁ γ₂ h₂ y (z j) • w j

/-- Definitional unfolding of `neuralInterpolant`. -/
theorem neuralInterpolant_def {N d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ)
    (z w : Fin N → Fin d → ℝ) (y : Fin d → ℝ) :
    neuralInterpolant γ₁ h₁ γ₂ h₂ z w y =
      ∑ j : Fin N, kernelG0 γ₁ h₁ γ₂ h₂ y (z j) • w j :=
  rfl

@[simp, grind =]
theorem neuralInterpolant_apply {N d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ)
    (z w : Fin N → Fin d → ℝ) (y : Fin d → ℝ) (i : Fin d) :
    neuralInterpolant γ₁ h₁ γ₂ h₂ z w y i =
      ∑ j : Fin N, kernelG0 γ₁ h₁ γ₂ h₂ y (z j) * w j i := by
  simp [neuralInterpolant_def]

/-- Evaluating `neuralInterpolant` at the $k$-th node $z^k$ applies `interpolationMatrix` to each
coordinate column $j \mapsto w^j_i$. -/
theorem neuralInterpolant_node_apply {N d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ)
    (z w : Fin N → Fin d → ℝ) (k : Fin N) (i : Fin d) :
    neuralInterpolant γ₁ h₁ γ₂ h₂ z w (z k) i =
      ((interpolationMatrix γ₁ h₁ γ₂ h₂ z) *ᵥ (fun j ↦ w j i)) k := by
  simp [Matrix.mulVec, dotProduct]

/-- For $h_1 \neq 0$ and $h_2 \neq 0$, `neuralInterpolant γ₁ h₁ γ₂ h₂ z w` is $C^n$ smooth on
$\mathrm{Fin}\, d \to \mathbb{R}$ for every $n$. -/
theorem contDiff_neuralInterpolant {N d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (z w : Fin N → Fin d → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (neuralInterpolant γ₁ h₁ γ₂ h₂ z w) := by
  have heq : neuralInterpolant γ₁ h₁ γ₂ h₂ z w =
      fun y ↦ ∑ j : Fin N, kernelG0 γ₁ h₁ γ₂ h₂ y (z j) • w j :=
    funext (neuralInterpolant_def γ₁ h₁ γ₂ h₂ z w)
  rw [heq]
  refine ContDiff.sum fun j _ ↦ ?_
  exact ((contDiff_kernelG0 hh₁ hh₂).comp (contDiff_id.prodMk contDiff_const)).smul contDiff_const

/-- For $h_1 \neq 0$ and $h_2 \neq 0$, `neuralInterpolant γ₁ h₁ γ₂ h₂ z w` is continuous. -/
theorem continuous_neuralInterpolant {N d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (z w : Fin N → Fin d → ℝ) :
    Continuous (neuralInterpolant γ₁ h₁ γ₂ h₂ z w) :=
  (contDiff_neuralInterpolant hh₁ hh₂ z w (n := 0)).continuous

/-- The $d \times N$ matrix $W$ whose columns are $w^1, \ldots, w^N \in \mathrm{Fin}\, d \to
\mathbb{R}$. -/
def weightMatrixOfCols {N d : ℕ} (w : Fin N → Fin d → ℝ) : Matrix (Fin d) (Fin N) ℝ :=
  Matrix.of fun i j ↦ w j i

/-- Definitional unfolding of `weightMatrixOfCols`. -/
theorem weightMatrixOfCols_def {N d : ℕ} (w : Fin N → Fin d → ℝ) :
    weightMatrixOfCols w = Matrix.of fun i j ↦ w j i :=
  rfl

@[simp, grind =]
theorem weightMatrixOfCols_apply {N d : ℕ} (w : Fin N → Fin d → ℝ) (i : Fin d) (j : Fin N) :
    weightMatrixOfCols w i j = w j i :=
  rfl

@[simp]
theorem weightMatrixOfCols_zero {N d : ℕ} :
    weightMatrixOfCols (0 : Fin N → Fin d → ℝ) = 0 := by
  ext i j
  simp

theorem weightMatrixOfCols_add {N d : ℕ} (w₁ w₂ : Fin N → Fin d → ℝ) :
    weightMatrixOfCols (w₁ + w₂) = weightMatrixOfCols w₁ + weightMatrixOfCols w₂ := by
  ext i j
  simp

theorem weightMatrixOfCols_smul {N d : ℕ} (c : ℝ) (w : Fin N → Fin d → ℝ) :
    weightMatrixOfCols (c • w) = c • weightMatrixOfCols w := by
  ext i j
  simp

/-- Explicit linear-system weight vectors $w^1, \ldots, w^N \in \mathrm{Fin}\, d \to \mathbb{R}$
defined coordinatewise by $w^j_i = (P^{-1} (z^{\mathrm{desi}, k}_i)_k)_j$ where $P$ is
`interpolationMatrix γ₁ h₁ γ₂ h₂ z`. -/
noncomputable def interpolationWeights {N d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ)
    (z zDesi : Fin N → Fin d → ℝ) : Fin N → Fin d → ℝ :=
  fun j i ↦ ((interpolationMatrix γ₁ h₁ γ₂ h₂ z)⁻¹ *ᵥ (fun k ↦ zDesi k i)) j

/-- Definitional unfolding of `interpolationWeights`. -/
theorem interpolationWeights_def {N d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ)
    (z zDesi : Fin N → Fin d → ℝ) :
    interpolationWeights γ₁ h₁ γ₂ h₂ z zDesi =
      fun j i ↦ ((interpolationMatrix γ₁ h₁ γ₂ h₂ z)⁻¹ *ᵥ (fun k ↦ zDesi k i)) j :=
  rfl

@[simp, grind =]
theorem interpolationWeights_apply {N d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ)
    (z zDesi : Fin N → Fin d → ℝ) (j : Fin N) (i : Fin d) :
    interpolationWeights γ₁ h₁ γ₂ h₂ z zDesi j i =
      ((interpolationMatrix γ₁ h₁ γ₂ h₂ z)⁻¹ *ᵥ (fun k ↦ zDesi k i)) j :=
  rfl

/-- Outer $d \times (2 N)$ weight matrix $W^{(2)}$ of the depth-$2$ $\tanh$ realization of
`neuralInterpolant`, depending linearly on the weight family $w$. -/
noncomputable def outerWeightMatrix2N {N d : ℕ} (h₂ : ℝ) (w : Fin N → Fin d → ℝ) :
    Matrix (Fin d) (Fin (2 * N)) ℝ :=
  Matrix.of fun i s ↦
    if (finProdFinEquiv.symm s).1 = 0 then w (finProdFinEquiv.symm s).2 i / (2 * Real.tanh h₂)
    else -w (finProdFinEquiv.symm s).2 i / (2 * Real.tanh h₂)

/-- Definitional unfolding of `outerWeightMatrix2N`. -/
theorem outerWeightMatrix2N_def {N d : ℕ} (h₂ : ℝ) (w : Fin N → Fin d → ℝ) :
    outerWeightMatrix2N h₂ w =
      Matrix.of fun i s ↦
        if (finProdFinEquiv.symm s).1 = 0 then w (finProdFinEquiv.symm s).2 i / (2 * Real.tanh h₂)
        else -w (finProdFinEquiv.symm s).2 i / (2 * Real.tanh h₂) :=
  rfl

@[simp, grind =]
theorem outerWeightMatrix2N_apply {N d : ℕ} (h₂ : ℝ) (w : Fin N → Fin d → ℝ)
    (i : Fin d) (s : Fin (2 * N)) :
    outerWeightMatrix2N h₂ w i s =
      if (finProdFinEquiv.symm s).1 = 0 then w (finProdFinEquiv.symm s).2 i / (2 * Real.tanh h₂)
      else -w (finProdFinEquiv.symm s).2 i / (2 * Real.tanh h₂) :=
  rfl

@[simp]
theorem outerWeightMatrix2N_zero {N d : ℕ} (h₂ : ℝ) :
    outerWeightMatrix2N h₂ (0 : Fin N → Fin d → ℝ) = 0 := by
  ext i s
  simp

/-- Linearity (additivity) of `outerWeightMatrix2N h₂` in the weight family $w$. -/
theorem outerWeightMatrix2N_add {N d : ℕ} (h₂ : ℝ) (w₁ w₂ : Fin N → Fin d → ℝ) :
    outerWeightMatrix2N h₂ (w₁ + w₂) = outerWeightMatrix2N h₂ w₁ + outerWeightMatrix2N h₂ w₂ := by
  ext i s
  simp only [outerWeightMatrix2N_apply, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> ring

/-- Linearity (scalar homogeneity) of `outerWeightMatrix2N h₂` in the weight family $w$. -/
theorem outerWeightMatrix2N_smul {N d : ℕ} (h₂ c : ℝ) (w : Fin N → Fin d → ℝ) :
    outerWeightMatrix2N h₂ (c • w) = c • outerWeightMatrix2N h₂ w := by
  ext i s
  simp only [outerWeightMatrix2N_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Explicit depth-$2$ neural network architecture (`NeuralArch 2 d d`) of inner width $2 N d$,
intermediate dimension $N$, and outer width $2 N$ whose $\tanh$-evaluation realizes
`neuralInterpolant γ₁ h₁ γ₂ h₂ z w`, with outer matrix `outerWeightMatrix2N h₂ w` linear in $w$. -/
noncomputable def depth2InterpolantArch {N d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ)
    (z w : Fin N → Fin d → ℝ) : NeuralArch 2 d d :=
  let e₁ : (Fin 2 × Fin N) × Fin d ≃ Fin (2 * N * d) :=
    (finProdFinEquiv.prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv
  let W₁ : Matrix (Fin N) (Fin (2 * N * d)) ℝ :=
    Matrix.of fun j k ↦
      if (e₁.symm k).1.2 = j then
        if (e₁.symm k).1.1 = 0 then 1 / (2 * Real.tanh h₁) else -1 / (2 * Real.tanh h₁)
      else 0
  let A₁ : Matrix (Fin (2 * N * d)) (Fin d) ℝ :=
    Matrix.of fun k l ↦ if l = (e₁.symm k).2 then γ₁ else 0
  let b₁ : Fin (2 * N * d) → ℝ := fun k ↦
    let q := e₁.symm k
    if q.1.1 = 0 then -γ₁ * z q.1.2 q.2 + h₁ else -γ₁ * z q.1.2 q.2 - h₁
  let A₂ : Matrix (Fin (2 * N)) (Fin N) ℝ :=
    Matrix.of fun s m ↦ if m = (finProdFinEquiv.symm s).2 then γ₂ else 0
  let b₂ : Fin (2 * N) → ℝ := fun s ↦
    if (finProdFinEquiv.symm s).1 = 0 then -γ₂ * (d : ℝ) + h₂ else -γ₂ * (d : ℝ) - h₂
  NeuralArch.cons W₁ A₁ b₁ (NeuralArch.single (outerWeightMatrix2N h₂ w) A₂ b₂)

/-- Evaluating `depth2InterpolantArch γ₁ h₁ γ₂ h₂ z w` with activation `Real.tanh` coincides
pointwise with `neuralInterpolant γ₁ h₁ γ₂ h₂ z w`. -/
@[simp, grind =]
theorem depth2InterpolantArch_eval {N d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ)
    (z w : Fin N → Fin d → ℝ) (y : Fin d → ℝ) :
    (depth2InterpolantArch γ₁ h₁ γ₂ h₂ z w).eval Real.tanh y =
      neuralInterpolant γ₁ h₁ γ₂ h₂ z w y := by
  let e₁ : (Fin 2 × Fin N) × Fin d ≃ Fin (2 * N * d) :=
    (finProdFinEquiv.prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv
  ext i
  simp only [depth2InterpolantArch, NeuralArch.eval_cons, NeuralArch.eval_single,
    neuralLayer_apply, outerWeightMatrix2N_apply, Matrix.of_apply, neuralInterpolant_apply]
  have hlayer1 : ∀ m : Fin N,
      (∑ k : Fin (2 * N * d),
        (if (e₁.symm k).1.2 = m then
          if (e₁.symm k).1.1 = 0 then 1 / (2 * Real.tanh h₁)
          else -1 / (2 * Real.tanh h₁)
        else 0) *
        Real.tanh (∑ l : Fin d,
          (if l = (e₁.symm k).2 then γ₁ else 0) * y l +
          (if (e₁.symm k).1.1 = 0 then
            -γ₁ * z (e₁.symm k).1.2 (e₁.symm k).2 + h₁
          else
            -γ₁ * z (e₁.symm k).1.2 (e₁.symm k).2 - h₁))) =
      innerSum γ₁ h₁ y (z m) := by
    intro m
    refine (Equiv.sum_comp e₁ _).symm.trans ?_
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
      one_ne_zero, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_add_distrib,
      innerSum_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [g0_def]
    ring_nf
  change ∑ s : Fin (2 * N),
      (if (finProdFinEquiv.symm s).1 = 0 then
        w (finProdFinEquiv.symm s).2 i / (2 * Real.tanh h₂)
      else -w (finProdFinEquiv.symm s).2 i / (2 * Real.tanh h₂)) *
      Real.tanh (∑ m : Fin N,
        (if m = (finProdFinEquiv.symm s).2 then γ₂ else 0) *
          (∑ k : Fin (2 * N * d),
            (if (e₁.symm k).1.2 = m then
              if (e₁.symm k).1.1 = 0 then 1 / (2 * Real.tanh h₁)
              else -1 / (2 * Real.tanh h₁)
            else 0) *
            Real.tanh (∑ l : Fin d,
              (if l = (e₁.symm k).2 then γ₁ else 0) * y l +
              (if (e₁.symm k).1.1 = 0 then
                -γ₁ * z (e₁.symm k).1.2 (e₁.symm k).2 + h₁
              else
                -γ₁ * z (e₁.symm k).1.2 (e₁.symm k).2 - h₁))) +
        (if (finProdFinEquiv.symm s).1 = 0 then -γ₂ * (d : ℝ) + h₂
        else -γ₂ * (d : ℝ) - h₂)) = _
  simp only [hlayer1]
  refine (Equiv.sum_comp finProdFinEquiv _).symm.trans ?_
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
    one_ne_zero, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [kernelG0_def, g0_def]
  ring_nf

/-! ### Section 3, Part 2: Structural, spectral, and inverse bounds for `interpolationMatrix` -/

/-- Symmetry of the collocation matrix `interpolationMatrix`: $P^\top = P$. -/
theorem interpolationMatrix_isSymm {N d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ) (z : Fin N → Fin d → ℝ) :
    (interpolationMatrix γ₁ h₁ γ₂ h₂ z).IsSymm := by
  ext k j
  simp [kernelG0_comm]

/-- Hermitian symmetry of the real collocation matrix `interpolationMatrix`. -/
theorem interpolationMatrix_isHermitian {N d : ℕ} (γ₁ h₁ γ₂ h₂ : ℝ) (z : Fin N → Fin d → ℝ) :
    (interpolationMatrix γ₁ h₁ γ₂ h₂ z).IsHermitian := by
  ext k j
  simp [kernelG0_comm]

/-- Every diagonal entry of `interpolationMatrix` equals $1$ whenever $h_1 \neq 0$ and
$h_2 \neq 0$. -/
theorem interpolationMatrix_diag {N d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (z : Fin N → Fin d → ℝ) (k : Fin N) :
    interpolationMatrix γ₁ h₁ γ₂ h₂ z k k = 1 := by
  simp [kernelG0_self hh₁ hh₂]

/-- Every entry of `interpolationMatrix` is strictly positive when $h_2 > 0$. -/
theorem interpolationMatrix_pos {N d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ} (hh₂ : 0 < h₂)
    (z : Fin N → Fin d → ℝ) (k j : Fin N) :
    0 < interpolationMatrix γ₁ h₁ γ₂ h₂ z k j :=
  kernelG0_pos hh₂ (z k) (z j)

/-- Every entry of `interpolationMatrix` is nonnegative when $h_2 > 0$. -/
theorem interpolationMatrix_nonneg {N d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ} (hh₂ : 0 < h₂)
    (z : Fin N → Fin d → ℝ) (k j : Fin N) :
    0 ≤ interpolationMatrix γ₁ h₁ γ₂ h₂ z k j :=
  kernelG0_nonneg hh₂ (z k) (z j)

/-- Every entry of `interpolationMatrix` is at most $1$ when $h_2 > 0$. -/
theorem interpolationMatrix_le_one {N d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ} (hh₂ : 0 < h₂)
    (z : Fin N → Fin d → ℝ) (k j : Fin N) :
    interpolationMatrix γ₁ h₁ γ₂ h₂ z k j ≤ 1 :=
  kernelG0_le_one hh₂ (z k) (z j)

/-- Whenever `interpolationMatrix γ₁ h₁ γ₂ h₂ z` is invertible, `interpolationWeights` solves the
exact interpolation equations at all nodes $z^1, \ldots, z^N$. -/
theorem neuralInterpolant_interpolationWeights_of_isUnit {N d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    {z : Fin N → Fin d → ℝ} (hunit : IsUnit (interpolationMatrix γ₁ h₁ γ₂ h₂ z))
    (zDesi : Fin N → Fin d → ℝ) (k : Fin N) :
    neuralInterpolant γ₁ h₁ γ₂ h₂ z (interpolationWeights γ₁ h₁ γ₂ h₂ z zDesi) (z k) =
      zDesi k := by
  have hdet : IsUnit (interpolationMatrix γ₁ h₁ γ₂ h₂ z).det :=
    (interpolationMatrix γ₁ h₁ γ₂ h₂ z).isUnit_iff_isUnit_det.mp hunit
  ext i
  rw [neuralInterpolant_node_apply]
  have hcol : (fun j ↦ interpolationWeights γ₁ h₁ γ₂ h₂ z zDesi j i) =
      (interpolationMatrix γ₁ h₁ γ₂ h₂ z)⁻¹ *ᵥ (fun m ↦ zDesi m i) := rfl
  rw [hcol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Whenever `interpolationMatrix γ₁ h₁ γ₂ h₂ z` is invertible, `interpolationWeights` is the
unique weight family solving `neuralInterpolant γ₁ h₁ γ₂ h₂ z w (z k) = zDesi k` for all $k$. -/
theorem eq_interpolationWeights_of_isUnit {N d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ}
    {z w zDesi : Fin N → Fin d → ℝ} (hunit : IsUnit (interpolationMatrix γ₁ h₁ γ₂ h₂ z))
    (hw : ∀ k : Fin N, neuralInterpolant γ₁ h₁ γ₂ h₂ z w (z k) = zDesi k) :
    w = interpolationWeights γ₁ h₁ γ₂ h₂ z zDesi := by
  have hdet : IsUnit (interpolationMatrix γ₁ h₁ γ₂ h₂ z).det :=
    (interpolationMatrix γ₁ h₁ γ₂ h₂ z).isUnit_iff_isUnit_det.mp hunit
  ext j i
  have hsys : (interpolationMatrix γ₁ h₁ γ₂ h₂ z) *ᵥ (fun m ↦ w m i) = fun k ↦ zDesi k i := by
    ext k
    rw [← neuralInterpolant_node_apply, hw k]
  rw [interpolationWeights_apply, ← hsys, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Off-diagonal exponential upper bound on `interpolationMatrix` for $\Delta$-separated nodes:
for $k \neq j$, $P_{k j} \le 4 \exp(-2 \kappa(\gamma_1) h_2)$. -/
theorem interpolationMatrix_offDiag_le {N d : ℕ} (hd : 1 ≤ d)
    {Δ lam γ₁ γ₂ : ℝ} (hΔ : 0 < Δ) (hlam : lam ∈ Set.Ioo 0 1)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hh₁ : (d : ℝ) / 2 ≤ lam * Δ * γ₁)
    (hκ : 0 < kappaParam d (1 / lam) lam Δ γ₁)
    {z : Fin N → Fin d → ℝ} (hsep : ∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖)
    {k j : Fin N} (hkj : k ≠ j) :
    interpolationMatrix γ₁ (lam * Δ * γ₁) γ₂ (h2Param d lam Δ γ₁ γ₂) z k j ≤
      4 * Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) := by
  rw [interpolationMatrix_apply]
  have hμ : 1 < 1 / lam := one_lt_one_div hlam.1 hlam.2
  have hdist : (1 / lam) * lam * Δ ≤ ‖z k - z j‖ := by
    rw [one_div_mul_cancel hlam.1.ne', one_mul]
    exact hsep k j hkj
  exact kernelG0_le_four_mul_exp_of_norm_ge hd hμ hlam.1 hΔ hγ₁ hγ₂ hh₁ hκ hdist

/-- Off-diagonal row-sum bound on `interpolationMatrix` for $\Delta$-separated nodes:
$\sum_{j \neq k} |P_{k j}| \le 4 (N - 1) \exp(-2 \kappa(\gamma_1) h_2)$ for every
$k : \mathrm{Fin}\, N$. -/
theorem offDiagRowSum_interpolationMatrix_le {N d : ℕ} (hd : 1 ≤ d)
    {Δ lam γ₁ γ₂ : ℝ} (hΔ : 0 < Δ) (hlam : lam ∈ Set.Ioo 0 1)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hh₁ : (d : ℝ) / 2 ≤ lam * Δ * γ₁)
    (hκ : 0 < kappaParam d (1 / lam) lam Δ γ₁)
    {z : Fin N → Fin d → ℝ} (hsep : ∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖)
    (k : Fin N) :
    (interpolationMatrix γ₁ (lam * Δ * γ₁) γ₂ (h2Param d lam Δ γ₁ γ₂) z).offDiagRowSum k ≤
      4 * ((N : ℝ) - 1) *
        Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) := by
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt k.pos
  have hh₂_pos : 0 < h2Param d lam Δ γ₁ γ₂ := h2Param_pos hd hh₁ hγ₂
  rw [Matrix.offDiagRowSum_def]
  calc
    (∑ j ∈ Finset.univ.erase k,
        ‖interpolationMatrix γ₁ (lam * Δ * γ₁) γ₂ (h2Param d lam Δ γ₁ γ₂) z k j‖)
      ≤ ∑ _ ∈ Finset.univ.erase k,
          (4 * Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Real.norm_of_nonneg (interpolationMatrix_nonneg hh₂_pos z k j)]
        exact interpolationMatrix_offDiag_le hd hΔ hlam hγ₁ hγ₂ hh₁ hκ hsep
          (Finset.ne_of_mem_erase hj).symm
    _ = ((Finset.univ.erase k).card : ℝ) *
          (4 * Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂)) := by
        simp
    _ = 4 * ((N : ℝ) - 1) *
          Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub hN1, Nat.cast_one]
        ring

/-- Row diagonal-dominance margin bound: under the Gershgorin decay condition
$4 (N - 1) \exp(-2 \kappa(\gamma_1) h_2) < 1 - \varepsilon$, every row dominance margin of
`interpolationMatrix` strictly exceeds $\varepsilon$. -/
theorem rowDomMargin_interpolationMatrix_gt {N d : ℕ} (hd : 1 ≤ d)
    {Δ lam ε γ₁ γ₂ : ℝ} (hΔ : 0 < Δ) (hlam : lam ∈ Set.Ioo 0 1)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hh₁ : (d : ℝ) / 2 ≤ lam * Δ * γ₁)
    (hκ : 0 < kappaParam d (1 / lam) lam Δ γ₁)
    (hgersh : 4 * ((N : ℝ) - 1) *
      Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) < 1 - ε)
    {z : Fin N → Fin d → ℝ} (hsep : ∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖)
    (k : Fin N) :
    ε < (interpolationMatrix γ₁ (lam * Δ * γ₁) γ₂ (h2Param d lam Δ γ₁ γ₂) z).rowDomMargin k := by
  have hh₁_pos : 0 < lam * Δ * γ₁ := mul_pos (mul_pos hlam.1 hΔ) hγ₁
  have hh₂_pos : 0 < h2Param d lam Δ γ₁ γ₂ := h2Param_pos hd hh₁ hγ₂
  rw [Matrix.rowDomMargin_def, interpolationMatrix_diag hh₁_pos.ne' hh₂_pos.ne' z k, norm_one]
  have hoff := offDiagRowSum_interpolationMatrix_le hd hΔ hlam hγ₁ hγ₂ hh₁ hκ hsep k
  linarith

/-- Strict row diagonal dominance of `interpolationMatrix` under the Gershgorin decay condition
with $\varepsilon > 0$. -/
theorem interpolationMatrix_isStrictlyRowDiagDominant {N d : ℕ} (hd : 1 ≤ d)
    {Δ lam ε γ₁ γ₂ : ℝ} (hΔ : 0 < Δ) (hlam : lam ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hh₁ : (d : ℝ) / 2 ≤ lam * Δ * γ₁)
    (hκ : 0 < kappaParam d (1 / lam) lam Δ γ₁)
    (hgersh : 4 * ((N : ℝ) - 1) *
      Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) < 1 - ε)
    {z : Fin N → Fin d → ℝ} (hsep : ∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖) :
    (interpolationMatrix γ₁ (lam * Δ * γ₁) γ₂
      (h2Param d lam Δ γ₁ γ₂) z).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin hε fun k ↦
    (rowDomMargin_interpolationMatrix_gt hd hΔ hlam hγ₁ hγ₂ hh₁ hκ hgersh hsep k).le

/-- Invertibility (`IsUnit`) of `interpolationMatrix` under the Gershgorin decay condition with
$\varepsilon > 0$. -/
theorem isUnit_interpolationMatrix {N d : ℕ} (hd : 1 ≤ d)
    {Δ lam ε γ₁ γ₂ : ℝ} (hΔ : 0 < Δ) (hlam : lam ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hh₁ : (d : ℝ) / 2 ≤ lam * Δ * γ₁)
    (hκ : 0 < kappaParam d (1 / lam) lam Δ γ₁)
    (hgersh : 4 * ((N : ℝ) - 1) *
      Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) < 1 - ε)
    {z : Fin N → Fin d → ℝ} (hsep : ∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖) :
    IsUnit (interpolationMatrix γ₁ (lam * Δ * γ₁) γ₂ (h2Param d lam Δ γ₁ γ₂) z) :=
  (interpolationMatrix_isStrictlyRowDiagDominant hd hΔ hlam hε hγ₁ hγ₂ hh₁ hκ hgersh hsep).isUnit

/-- Determinant nonvanishing of `interpolationMatrix` under the Gershgorin decay condition with
$\varepsilon > 0$. -/
theorem det_interpolationMatrix_ne_zero {N d : ℕ} (hd : 1 ≤ d)
    {Δ lam ε γ₁ γ₂ : ℝ} (hΔ : 0 < Δ) (hlam : lam ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hh₁ : (d : ℝ) / 2 ≤ lam * Δ * γ₁)
    (hκ : 0 < kappaParam d (1 / lam) lam Δ γ₁)
    (hgersh : 4 * ((N : ℝ) - 1) *
      Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) < 1 - ε)
    {z : Fin N → Fin d → ℝ} (hsep : ∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖) :
    (interpolationMatrix γ₁ (lam * Δ * γ₁) γ₂ (h2Param d lam Δ γ₁ γ₂) z).det ≠ 0 :=
  (interpolationMatrix_isStrictlyRowDiagDominant hd hΔ hlam hε hγ₁ hγ₂ hh₁ hκ hgersh
    hsep).det_ne_zero

/-- Positive definiteness of `interpolationMatrix` under the Gershgorin decay condition with
$\varepsilon > 0$. -/
theorem interpolationMatrix_posDef {N d : ℕ} (hd : 1 ≤ d)
    {Δ lam ε γ₁ γ₂ : ℝ} (hΔ : 0 < Δ) (hlam : lam ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hh₁ : (d : ℝ) / 2 ≤ lam * Δ * γ₁)
    (hκ : 0 < kappaParam d (1 / lam) lam Δ γ₁)
    (hgersh : 4 * ((N : ℝ) - 1) *
      Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) < 1 - ε)
    {z : Fin N → Fin d → ℝ} (hsep : ∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖) :
    (interpolationMatrix γ₁ (lam * Δ * γ₁) γ₂ (h2Param d lam Δ γ₁ γ₂) z).PosDef := by
  have hh₁_pos : 0 < lam * Δ * γ₁ := mul_pos (mul_pos hlam.1 hΔ) hγ₁
  have hh₂_pos : 0 < h2Param d lam Δ γ₁ γ₂ := h2Param_pos hd hh₁ hγ₂
  refine (interpolationMatrix_isHermitian _ _ _ _ z).posDef_of_isStrictlyRowDiagDominant
    (fun k ↦ ?_)
    (interpolationMatrix_isStrictlyRowDiagDominant hd hΔ hlam hε hγ₁ hγ₂ hh₁ hκ hgersh hsep)
  rw [interpolationMatrix_diag hh₁_pos.ne' hh₂_pos.ne' z k]
  exact zero_le_one

/-- Rayleigh quadratic-form lower bound: under the Gershgorin decay condition,
$\varepsilon \sum_{k=1}^N x_k^2 \le x^\top P x$ for all $x \in \mathrm{Fin}\, N \to \mathbb{R}$. -/
theorem mul_sum_sq_le_dotProduct_interpolationMatrix {N d : ℕ} (hd : 1 ≤ d)
    {Δ lam ε γ₁ γ₂ : ℝ} (hΔ : 0 < Δ) (hlam : lam ∈ Set.Ioo 0 1)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hh₁ : (d : ℝ) / 2 ≤ lam * Δ * γ₁)
    (hκ : 0 < kappaParam d (1 / lam) lam Δ γ₁)
    (hgersh : 4 * ((N : ℝ) - 1) *
      Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) < 1 - ε)
    {z : Fin N → Fin d → ℝ} (hsep : ∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖)
    (x : Fin N → ℝ) :
    ε * (∑ k : Fin N, (x k) ^ 2) ≤
      dotProduct x
        ((interpolationMatrix γ₁ (lam * Δ * γ₁) γ₂ (h2Param d lam Δ γ₁ γ₂) z) *ᵥ x) := by
  have hh₁_pos : 0 < lam * Δ * γ₁ := mul_pos (mul_pos hlam.1 hΔ) hγ₁
  have hh₂_pos : 0 < h2Param d lam Δ γ₁ γ₂ := h2Param_pos hd hh₁ hγ₂
  have hray := (interpolationMatrix_isHermitian γ₁ (lam * Δ * γ₁) γ₂
    (h2Param d lam Δ γ₁ γ₂) z).sum_re_sub_offDiagRowSum_mul_sq_le_re_dotProduct x
  simp only [RCLike.re_to_real, star_trivial, Real.norm_eq_abs, sq_abs] at hray
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hray
  have hmargin := (rowDomMargin_interpolationMatrix_gt hd hΔ hlam hγ₁ hγ₂ hh₁ hκ hgersh hsep k).le
  rw [Matrix.rowDomMargin_def, interpolationMatrix_diag hh₁_pos.ne' hh₂_pos.ne' z k,
    norm_one] at hmargin
  rw [interpolationMatrix_diag hh₁_pos.ne' hh₂_pos.ne' z k]
  exact mul_le_mul_of_nonneg_right hmargin (sq_nonneg (x k))

/-- Eigenvalue lower bound: under the Gershgorin decay condition, every eigenvalue of
`interpolationMatrix` is at least $\varepsilon$. -/
theorem le_eigenvalues_interpolationMatrix {N d : ℕ} (hd : 1 ≤ d)
    {Δ lam ε γ₁ γ₂ : ℝ} (hΔ : 0 < Δ) (hlam : lam ∈ Set.Ioo 0 1)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hh₁ : (d : ℝ) / 2 ≤ lam * Δ * γ₁)
    (hκ : 0 < kappaParam d (1 / lam) lam Δ γ₁)
    (hgersh : 4 * ((N : ℝ) - 1) *
      Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) < 1 - ε)
    {z : Fin N → Fin d → ℝ} (hsep : ∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖)
    (k : Fin N) :
    ε ≤ (interpolationMatrix_isHermitian γ₁ (lam * Δ * γ₁) γ₂
      (h2Param d lam Δ γ₁ γ₂) z).eigenvalues k := by
  let hP := interpolationMatrix_isHermitian γ₁ (lam * Δ * γ₁) γ₂ (h2Param d lam Δ γ₁ γ₂) z
  let u : EuclideanSpace ℝ (Fin N) := hP.eigenvectorBasis k
  have hquad := mul_sum_sq_le_dotProduct_interpolationMatrix hd hΔ hlam hγ₁ hγ₂ hh₁ hκ hgersh
    hsep ⇑u
  have hsum_one : (∑ j : Fin N, (u j) ^ 2) = 1 := by
    have hnorm : ‖u‖ = 1 := hP.eigenvectorBasis.orthonormal.1 k
    have hinner : @inner ℝ _ _ u u = 1 := by
      rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hinner
    simpa [pow_two] using hinner
  have heig : dotProduct (⇑u)
      ((interpolationMatrix γ₁ (lam * Δ * γ₁) γ₂ (h2Param d lam Δ γ₁ γ₂) z) *ᵥ ⇑u) =
      hP.eigenvalues k := by
    simpa [star_trivial] using (hP.eigenvalues_eq k).symm
  rw [hsum_one, mul_one, heig] at hquad
  exact hquad

/-- Varah $\ell_\infty$ inverse bound for `interpolationMatrix`: under the Gershgorin decay
condition with $\varepsilon > 0$, $\|P^{-1} v\|_\infty \le \varepsilon^{-1} \|v\|_\infty$ for every
$v \in \mathrm{Fin}\, N \to \mathbb{R}$. -/
theorem norm_interpolationMatrix_inv_mulVec_le {N d : ℕ} (hd : 1 ≤ d)
    {Δ lam ε γ₁ γ₂ : ℝ} (hΔ : 0 < Δ) (hlam : lam ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hh₁ : (d : ℝ) / 2 ≤ lam * Δ * γ₁)
    (hκ : 0 < kappaParam d (1 / lam) lam Δ γ₁)
    (hgersh : 4 * ((N : ℝ) - 1) *
      Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) < 1 - ε)
    {z : Fin N → Fin d → ℝ} (hsep : ∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖)
    (v : Fin N → ℝ) :
    ‖(interpolationMatrix γ₁ (lam * Δ * γ₁) γ₂ (h2Param d lam Δ γ₁ γ₂) z)⁻¹ *ᵥ v‖ ≤
      ε⁻¹ * ‖v‖ :=
  Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin hε
    (fun k ↦ (rowDomMargin_interpolationMatrix_gt hd hΔ hlam hγ₁ hγ₂ hh₁ hκ hgersh hsep k).le) v

/-- Exact Lagrange-type neural interpolation under the Gershgorin decay condition:
`interpolationWeights` satisfies $F(z^k) = z^{\mathrm{desi}, k}$ for every
$k : \mathrm{Fin}\, N$. -/
theorem neuralInterpolant_interpolationWeights_eq {N d : ℕ} (hd : 1 ≤ d)
    {Δ lam ε γ₁ γ₂ : ℝ} (hΔ : 0 < Δ) (hlam : lam ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hh₁ : (d : ℝ) / 2 ≤ lam * Δ * γ₁)
    (hκ : 0 < kappaParam d (1 / lam) lam Δ γ₁)
    (hgersh : 4 * ((N : ℝ) - 1) *
      Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) < 1 - ε)
    {z : Fin N → Fin d → ℝ} (hsep : ∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖)
    (zDesi : Fin N → Fin d → ℝ) (k : Fin N) :
    neuralInterpolant γ₁ (lam * Δ * γ₁) γ₂ (h2Param d lam Δ γ₁ γ₂) z
      (interpolationWeights γ₁ (lam * Δ * γ₁) γ₂ (h2Param d lam Δ γ₁ γ₂) z zDesi) (z k) =
      zDesi k :=
  neuralInterpolant_interpolationWeights_of_isUnit
    (isUnit_interpolationMatrix hd hΔ hlam hε hγ₁ hγ₂ hh₁ hκ hgersh hsep) zDesi k

/-- Uniqueness of the interpolating weights under the Gershgorin decay condition: any weight
family $w$ solving $F(z^k) = z^{\mathrm{desi}, k}$ for all $k$ equals `interpolationWeights`. -/
theorem eq_interpolationWeights_of_neuralInterpolant_eq {N d : ℕ} (hd : 1 ≤ d)
    {Δ lam ε γ₁ γ₂ : ℝ} (hΔ : 0 < Δ) (hlam : lam ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hh₁ : (d : ℝ) / 2 ≤ lam * Δ * γ₁)
    (hκ : 0 < kappaParam d (1 / lam) lam Δ γ₁)
    (hgersh : 4 * ((N : ℝ) - 1) *
      Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) < 1 - ε)
    {z w zDesi : Fin N → Fin d → ℝ} (hsep : ∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖)
    (hw : ∀ k : Fin N, neuralInterpolant γ₁ (lam * Δ * γ₁) γ₂
      (h2Param d lam Δ γ₁ γ₂) z w (z k) = zDesi k) :
    w = interpolationWeights γ₁ (lam * Δ * γ₁) γ₂ (h2Param d lam Δ γ₁ γ₂) z zDesi :=
  eq_interpolationWeights_of_isUnit
    (isUnit_interpolationMatrix hd hΔ hlam hε hγ₁ hγ₂ hh₁ hκ hgersh hsep) hw

/-- Uniform sup-norm bound on `interpolationWeights`: under the Gershgorin decay condition with
$\varepsilon > 0$,
$\max_j \|w^j\|_\infty \le \varepsilon^{-1} \max_k \|z^{\mathrm{desi}, k}\|_\infty$. -/
theorem norm_interpolationWeights_le {N d : ℕ} (hd : 1 ≤ d)
    {Δ lam ε γ₁ γ₂ : ℝ} (hΔ : 0 < Δ) (hlam : lam ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hh₁ : (d : ℝ) / 2 ≤ lam * Δ * γ₁)
    (hκ : 0 < kappaParam d (1 / lam) lam Δ γ₁)
    (hgersh : 4 * ((N : ℝ) - 1) *
      Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) < 1 - ε)
    {z : Fin N → Fin d → ℝ} (hsep : ∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖)
    (zDesi : Fin N → Fin d → ℝ) :
    ‖interpolationWeights γ₁ (lam * Δ * γ₁) γ₂ (h2Param d lam Δ γ₁ γ₂) z zDesi‖ ≤
      ε⁻¹ * ‖zDesi‖ := by
  have hrhs : 0 ≤ ε⁻¹ * ‖zDesi‖ := mul_nonneg (inv_nonneg.mpr hε.le) (norm_nonneg zDesi)
  refine (pi_norm_le_iff_of_nonneg hrhs).mpr fun j ↦ ?_
  refine (pi_norm_le_iff_of_nonneg hrhs).mpr fun i ↦ ?_
  rw [interpolationWeights_apply]
  have h1 := norm_le_pi_norm
    ((interpolationMatrix γ₁ (lam * Δ * γ₁) γ₂ (h2Param d lam Δ γ₁ γ₂) z)⁻¹ *ᵥ
      fun k ↦ zDesi k i) j
  have h2 := norm_interpolationMatrix_inv_mulVec_le hd hΔ hlam hε hγ₁ hγ₂ hh₁ hκ hgersh hsep
    (fun k ↦ zDesi k i)
  have h3 : ‖fun k : Fin N ↦ zDesi k i‖ ≤ ‖zDesi‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg zDesi)).mpr fun k ↦
      (norm_le_pi_norm (zDesi k) i).trans (norm_le_pi_norm zDesi k)
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hε.le)))

/-! ### Section 3, Part 3: Parameter existence and uniform `Seminorm` a priori bounds -/

/-- Existence of positive scaling parameters $\gamma_1, \gamma_2 > 0$ satisfying
$\lambda \Delta \gamma_1 \ge d / 2$, $\kappa(\gamma_1) > 0$, and the Gershgorin decay bound
$4 (N - 1) \exp(-2 \kappa(\gamma_1) h_2) < 1 - \varepsilon$ for any $d \ge 1$, $N \in \mathbb{N}$,
$\Delta > 0$, $\lambda \in (0, 1)$, and $\varepsilon \in (0, 1)$. -/
theorem exists_interpolation_params {d : ℕ} (hd : 1 ≤ d) (N : ℕ) {Δ lam ε : ℝ}
    (hΔ : 0 < Δ) (hlam : lam ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) :
    ∃ γ₁ > 0, ∃ γ₂ > 0,
      (d : ℝ) / 2 ≤ lam * Δ * γ₁ ∧
      0 < kappaParam d (1 / lam) lam Δ γ₁ ∧
      4 * ((N : ℝ) - 1) *
        Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) < 1 - ε := by
  have hμ : 1 < 1 / lam := one_lt_one_div hlam.1 hlam.2
  obtain ⟨γ₁, hγ₁, hh₁, hκ⟩ := exists_gamma1_kappaParam_pos hd hμ hlam.1 hΔ
  have hc_pos : 0 < h2Param d lam Δ γ₁ 1 := h2Param_pos hd hh₁ zero_lt_one
  have hrate_pos : 0 < 2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ 1 := by
    positivity
  have hneg : Filter.Tendsto
      (fun γ₂ : ℝ ↦ -2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂)
      Filter.atTop Filter.atBot := by
    have heq : (fun γ₂ : ℝ ↦ -2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) =
        fun γ₂ : ℝ ↦ -(2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ 1 * γ₂) := by
      ext γ₂
      simp only [h2Param_def]
      ring
    rw [heq]
    exact Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.const_mul_atTop hrate_pos)
  have hexp0 : Filter.Tendsto
      (fun γ₂ : ℝ ↦ 4 * ((N : ℝ) - 1) *
        Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂))
      Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (4 * ((N : ℝ) - 1))
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have hev_lt : ∀ᶠ γ₂ : ℝ in Filter.atTop,
      4 * ((N : ℝ) - 1) *
        Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) < 1 - ε :=
    hexp0.eventually (Iio_mem_nhds h1ε)
  obtain ⟨γ₂, hγ₂, hgersh⟩ := ((Filter.eventually_gt_atTop (0 : ℝ)).and hev_lt).exists
  exact ⟨γ₁, hγ₁, γ₂, hγ₂, hh₁, hκ, hgersh⟩

private def matrixElemBasis {d N : ℕ} (i : Fin d) (j : Fin N) : Matrix (Fin d) (Fin N) ℝ :=
  Matrix.of fun r c ↦ if r = i then (if c = j then 1 else 0) else 0

private lemma matrix_eq_sum_matrixElemBasis {d N : ℕ} (W : Matrix (Fin d) (Fin N) ℝ) :
    W = ∑ i : Fin d, ∑ j : Fin N, W i j • matrixElemBasis i j := by
  ext r c
  simp [matrixElemBasis, Matrix.sum_apply]

private lemma seminorm_finset_sum_le {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : Seminorm ℝ E) (s : Finset ι) (f : ι → E) :
    q (∑ x ∈ s, f x) ≤ ∑ x ∈ s, q (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [map_add_le_add q (f a) (∑ x ∈ s, f x)]

/-- For every real seminorm $q$ on $d \times N$ matrices, there exists a constant $\tilde{p} > 0$
independent of $w$ such that $q(W) \le \tilde{p} \|w\|_\infty$ where
$W = \mathrm{weightMatrixOfCols}(w)$. -/
theorem exists_seminorm_weightMatrixOfCols_bound {N d : ℕ}
    (q : Seminorm ℝ (Matrix (Fin d) (Fin N) ℝ)) :
    ∃ c > 0, ∀ w : Fin N → Fin d → ℝ, q (weightMatrixOfCols w) ≤ c * ‖w‖ := by
  let c : ℝ := 1 + ∑ i : Fin d, ∑ j : Fin N, q (matrixElemBasis i j)
  have hsum_nonneg : 0 ≤ ∑ i : Fin d, ∑ j : Fin N, q (matrixElemBasis i j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ apply_nonneg q _
  refine ⟨c, by linarith, fun w ↦ ?_⟩
  calc
    q (weightMatrixOfCols w)
      = q (∑ i : Fin d, ∑ j : Fin N, (weightMatrixOfCols w i j) • matrixElemBasis i j) := by
        rw [← matrix_eq_sum_matrixElemBasis (weightMatrixOfCols w)]
    _ ≤ ∑ i : Fin d, q (∑ j : Fin N, (weightMatrixOfCols w i j) • matrixElemBasis i j) :=
        seminorm_finset_sum_le q _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin N, q ((weightMatrixOfCols w i j) • matrixElemBasis i j) :=
        Finset.sum_le_sum fun i _ ↦ seminorm_finset_sum_le q _ _
    _ = ∑ i : Fin d, ∑ j : Fin N, ‖w j i‖ * q (matrixElemBasis i j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [weightMatrixOfCols_apply, map_smul_eq_mul]
    _ ≤ ∑ i : Fin d, ∑ j : Fin N, ‖w‖ * q (matrixElemBasis i j) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          ((norm_le_pi_norm (w j) i).trans (norm_le_pi_norm w j)) (apply_nonneg q _)
    _ = (∑ i : Fin d, ∑ j : Fin N, q (matrixElemBasis i j)) * ‖w‖ := by
        simp_rw [← Finset.mul_sum]
        rw [mul_comm]
    _ ≤ c * ‖w‖ := by
        have hw_nonneg : 0 ≤ ‖w‖ := norm_nonneg w
        dsimp only [c]
        nlinarith

/-- Fixed-parameter uniform a priori bound: for any admissible parameters $(\gamma_1, \gamma_2)$
satisfying the Gershgorin decay condition with $\varepsilon > 0$ and any seminorm $p$ on the
parameter space $(W, h_1, h_2, \gamma_1, \gamma_2)$, there exists $C_N > 0$ independent of the
$\Delta$-separated nodes $z$ and targets $z^{\mathrm{desi}}$ such that `interpolationWeights`
solves the neural interpolation problem and satisfies
$p(W, h_1, h_2, \gamma_1, \gamma_2) \le C_N (1 + \|z^{\mathrm{desi}}\|_\infty)$. -/
theorem exists_apriori_bound_of_gershgorin {N d : ℕ} (hd : 1 ≤ d)
    {Δ lam ε γ₁ γ₂ : ℝ} (hΔ : 0 < Δ) (hlam : lam ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hh₁ : (d : ℝ) / 2 ≤ lam * Δ * γ₁)
    (hκ : 0 < kappaParam d (1 / lam) lam Δ γ₁)
    (hgersh : 4 * ((N : ℝ) - 1) *
      Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) < 1 - ε)
    (p : Seminorm ℝ (Matrix (Fin d) (Fin N) ℝ × ℝ × ℝ × ℝ × ℝ)) :
    ∃ C_N > 0, ∀ (z zDesi : Fin N → Fin d → ℝ),
      (∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖) →
      let h₁ := lam * Δ * γ₁
      let h₂ := h2Param d lam Δ γ₁ γ₂
      let w := interpolationWeights γ₁ h₁ γ₂ h₂ z zDesi
      (∀ k : Fin N, neuralInterpolant γ₁ h₁ γ₂ h₂ z w (z k) = zDesi k) ∧
      (∀ k : Fin N, (depth2InterpolantArch γ₁ h₁ γ₂ h₂ z w).eval Real.tanh (z k) = zDesi k) ∧
      p (weightMatrixOfCols w, h₁, h₂, γ₁, γ₂) ≤ C_N * (1 + ‖zDesi‖) := by
  let ι : Matrix (Fin d) (Fin N) ℝ →ₗ[ℝ] (Matrix (Fin d) (Fin N) ℝ × ℝ × ℝ × ℝ × ℝ) :=
    LinearMap.inl ℝ _ _
  obtain ⟨cW, hcW_pos, hcW⟩ := exists_seminorm_weightMatrixOfCols_bound (p.comp ι)
  let h₁ := lam * Δ * γ₁
  let h₂ := h2Param d lam Δ γ₁ γ₂
  let K₀ : ℝ := p (0, h₁, h₂, γ₁, γ₂)
  let C_N : ℝ := K₀ + cW * ε⁻¹ + 1
  have hK₀_nonneg : 0 ≤ K₀ := apply_nonneg p _
  have hcWε_pos : 0 < cW * ε⁻¹ := mul_pos hcW_pos (inv_pos.mpr hε)
  refine ⟨C_N, by linarith, fun z zDesi hsep ↦ ?_⟩
  dsimp only
  set w := interpolationWeights γ₁ h₁ γ₂ h₂ z zDesi
  have hinterp : ∀ k : Fin N, neuralInterpolant γ₁ h₁ γ₂ h₂ z w (z k) = zDesi k :=
    neuralInterpolant_interpolationWeights_eq hd hΔ hlam hε hγ₁ hγ₂ hh₁ hκ hgersh hsep zDesi
  refine ⟨hinterp, fun k ↦ by rw [depth2InterpolantArch_eval, hinterp k], ?_⟩
  have hsplit : (weightMatrixOfCols w, h₁, h₂, γ₁, γ₂) =
      ι (weightMatrixOfCols w) + (0, h₁, h₂, γ₁, γ₂) := by
    simp [ι]
  have hp_add : p (weightMatrixOfCols w, h₁, h₂, γ₁, γ₂) ≤
      (p.comp ι) (weightMatrixOfCols w) + K₀ := by
    rw [hsplit]
    exact map_add_le_add p _ _
  have hw_norm : ‖w‖ ≤ ε⁻¹ * ‖zDesi‖ :=
    norm_interpolationWeights_le hd hΔ hlam hε hγ₁ hγ₂ hh₁ hκ hgersh hsep zDesi
  have hp_W : (p.comp ι) (weightMatrixOfCols w) ≤ cW * ε⁻¹ * ‖zDesi‖ := by
    calc
      (p.comp ι) (weightMatrixOfCols w) ≤ cW * ‖w‖ := hcW w
      _ ≤ cW * (ε⁻¹ * ‖zDesi‖) := mul_le_mul_of_nonneg_left hw_norm hcW_pos.le
      _ = cW * ε⁻¹ * ‖zDesi‖ := (mul_assoc _ _ _).symm
  have hz_nonneg : 0 ≤ ‖zDesi‖ := norm_nonneg zDesi
  dsimp only [C_N]
  nlinarith

/-- Uniform static neural interpolation and `Seminorm` a priori bound: for any $d \ge 1$,
$N \in \mathbb{N}$, $\Delta > 0$, $\lambda \in (0, 1)$, $\varepsilon \in (0, 1)$, and seminorm $p$
on $(W, h_1, h_2, \gamma_1, \gamma_2)$, there exist $C_N > 0$ and $\gamma_1, \gamma_2 > 0$
(depending only on $d, N, \Delta, \lambda, \varepsilon, p$) such that for every $\Delta$-separated
node tuple $z$ and every target tuple $z^{\mathrm{desi}}$, `interpolationWeights` solves
$F(z^k) = z^{\mathrm{desi}, k}$ and satisfies
$p(W, h_1, h_2, \gamma_1, \gamma_2) \le C_N (1 + \|z^{\mathrm{desi}}\|_\infty)$. -/
theorem exists_neuralInterpolant_and_apriori_bound {d : ℕ} (hd : 1 ≤ d) (N : ℕ)
    {Δ lam ε : ℝ} (hΔ : 0 < Δ) (hlam : lam ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1)
    (p : Seminorm ℝ (Matrix (Fin d) (Fin N) ℝ × ℝ × ℝ × ℝ × ℝ)) :
    ∃ C_N > 0, ∃ γ₁ > 0, ∃ γ₂ > 0,
      (d : ℝ) / 2 ≤ lam * Δ * γ₁ ∧
      0 < kappaParam d (1 / lam) lam Δ γ₁ ∧
      4 * ((N : ℝ) - 1) *
        Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) < 1 - ε ∧
      ∀ (z zDesi : Fin N → Fin d → ℝ),
        (∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖) →
        let h₁ := lam * Δ * γ₁
        let h₂ := h2Param d lam Δ γ₁ γ₂
        let w := interpolationWeights γ₁ h₁ γ₂ h₂ z zDesi
        (∀ k : Fin N, neuralInterpolant γ₁ h₁ γ₂ h₂ z w (z k) = zDesi k) ∧
        p (weightMatrixOfCols w, h₁, h₂, γ₁, γ₂) ≤ C_N * (1 + ‖zDesi‖) := by
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hh₁, hκ, hgersh⟩ :=
    exists_interpolation_params hd N hΔ hlam hε
  obtain ⟨C_N, hC_N, hbound⟩ :=
    exists_apriori_bound_of_gershgorin hd hΔ hlam hε.1 hγ₁ hγ₂ hh₁ hκ hgersh p
  refine ⟨C_N, hC_N, γ₁, hγ₁, γ₂, hγ₂, hh₁, hκ, hgersh, fun z zDesi hsep ↦ ?_⟩
  rcases hbound z zDesi hsep with ⟨hinterp, -, hapriori⟩
  exact ⟨hinterp, hapriori⟩

/-- Specialization of neural interpolation and the uniform `Seminorm` a priori bound to $N \ge 2$
distinct nodes $z$ via $\Delta = \mathrm{minPairwiseDist}\, h_N\, z > 0$. -/
theorem exists_neuralInterpolant_of_injective {N d : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N)
    {z : Fin N → Fin d → ℝ} (hz : Function.Injective z)
    {lam ε : ℝ} (hlam : lam ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1)
    (p : Seminorm ℝ (Matrix (Fin d) (Fin N) ℝ × ℝ × ℝ × ℝ × ℝ)) :
    let Δ := minPairwiseDist hN z
    ∃ C_N > 0, ∃ γ₁ > 0, ∃ γ₂ > 0,
      (d : ℝ) / 2 ≤ lam * Δ * γ₁ ∧
      0 < kappaParam d (1 / lam) lam Δ γ₁ ∧
      4 * ((N : ℝ) - 1) *
        Real.exp (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) < 1 - ε ∧
      ∀ zDesi : Fin N → Fin d → ℝ,
        let h₁ := lam * Δ * γ₁
        let h₂ := h2Param d lam Δ γ₁ γ₂
        let w := interpolationWeights γ₁ h₁ γ₂ h₂ z zDesi
        (∀ k : Fin N, neuralInterpolant γ₁ h₁ γ₂ h₂ z w (z k) = zDesi k) ∧
        (∀ k : Fin N, (depth2InterpolantArch γ₁ h₁ γ₂ h₂ z w).eval Real.tanh (z k) = zDesi k) ∧
        p (weightMatrixOfCols w, h₁, h₂, γ₁, γ₂) ≤ C_N * (1 + ‖zDesi‖) := by
  intro Δ
  have hΔ : 0 < Δ := (minPairwiseDist_pos_iff hN).mpr hz
  have hsep : ∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖ :=
    fun _ _ hjk ↦ minPairwiseDist_le_norm_sub hN z hjk
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hh₁, hκ, hgersh⟩ :=
    exists_interpolation_params hd N hΔ hlam hε
  obtain ⟨C_N, hC_N, hbound⟩ :=
    exists_apriori_bound_of_gershgorin hd hΔ hlam hε.1 hγ₁ hγ₂ hh₁ hκ hgersh p
  exact ⟨C_N, hC_N, γ₁, hγ₁, γ₂, hγ₂, hh₁, hκ, hgersh, fun zDesi ↦ hbound z zDesi hsep⟩

/-! ### Section 3, Part 4: Asymptotic convergence `P(γ₂) → 1` and `w^k(γ₂) → z^{desi, k}` -/

private lemma tendsto_matrix_iff {α m n R : Type*} [TopologicalSpace R]
    {f : α → Matrix m n R} {l : Filter α} {M : Matrix m n R} :
    Filter.Tendsto f l (nhds M) ↔
      ∀ i j, Filter.Tendsto (fun a ↦ f a i j) l (nhds (M i j)) := by
  constructor
  · intro hf i j
    exact (continuous_id.matrix_elem i j).continuousAt.tendsto.comp hf
  · intro h
    have hpi : Filter.Tendsto (fun a i j ↦ f a i j) l (nhds fun i j ↦ M i j) :=
      tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j
    exact (continuous_matrixOf.mpr continuous_id).continuousAt.tendsto.comp hpi

private lemma tendsto_inv_mulVec_of_tendsto_one {N : ℕ}
    {P : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hP : Filter.Tendsto P Filter.atTop (nhds (1 : Matrix (Fin N) (Fin N) ℝ)))
    (v : Fin N → ℝ) :
    Filter.Tendsto (fun γ₂ ↦ (P γ₂)⁻¹ *ᵥ v) Filter.atTop (nhds v) := by
  have hentry : ∀ i j : Fin N,
      Filter.Tendsto (fun γ₂ ↦ P γ₂ i j) Filter.atTop
        (nhds ((1 : Matrix (Fin N) (Fin N) ℝ) i j)) :=
    tendsto_matrix_iff.mp hP
  have hmargin_tendsto : ∀ i : Fin N,
      Filter.Tendsto (fun γ₂ ↦ (P γ₂).rowDomMargin i) Filter.atTop (nhds 1) := by
    intro i
    have hdiag : Filter.Tendsto (fun γ₂ ↦ ‖P γ₂ i i‖) Filter.atTop (nhds 1) := by
      simpa using (hentry i i).norm
    have hoff : Filter.Tendsto (fun γ₂ ↦ (P γ₂).offDiagRowSum i) Filter.atTop (nhds 0) := by
      have hsum := tendsto_finsetSum (Finset.univ.erase i) fun j hj ↦
        (by
          have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          simpa [Matrix.one_apply_ne hne] using (hentry i j).norm :
          Filter.Tendsto (fun γ₂ ↦ ‖P γ₂ i j‖) Filter.atTop (nhds 0))
      simpa [Matrix.offDiagRowSum_def] using hsum
    simpa [Matrix.rowDomMargin_def] using hdiag.sub hoff
  have hev_margin : ∀ᶠ γ₂ : ℝ in Filter.atTop,
      ∀ i : Fin N, (1 : ℝ) / 2 ≤ (P γ₂).rowDomMargin i :=
    Filter.eventually_all.mpr fun i ↦
      (hmargin_tendsto i).eventually (Ici_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))
  have hres_zero : Filter.Tendsto (fun γ₂ ↦ (1 - P γ₂) *ᵥ v) Filter.atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro i
    have hcoord : (fun γ₂ ↦ ((1 - P γ₂) *ᵥ v) i) =
        fun γ₂ ↦ ∑ j : Fin N, ((1 : Matrix (Fin N) (Fin N) ℝ) i j - P γ₂ i j) * v j := by
      ext γ₂
      simp [Matrix.mulVec, dotProduct]
    rw [hcoord]
    have hsum := tendsto_finsetSum Finset.univ fun j _ ↦
      (by
        have hc : Filter.Tendsto
            (fun γ₂ ↦ (1 : Matrix (Fin N) (Fin N) ℝ) i j - P γ₂ i j)
            Filter.atTop (nhds 0) := by
          simpa using
            (tendsto_const_nhds (x := (1 : Matrix (Fin N) (Fin N) ℝ) i j)).sub (hentry i j)
        simpa using hc.mul_const (v j) :
        Filter.Tendsto (fun γ₂ ↦ ((1 : Matrix (Fin N) (Fin N) ℝ) i j - P γ₂ i j) * v j)
          Filter.atTop (nhds 0))
    simpa using hsum
  have hnorm_diff : Filter.Tendsto (fun γ₂ ↦ ‖(P γ₂)⁻¹ *ᵥ v - v‖) Filter.atTop (nhds 0) := by
    have hub : Filter.Tendsto (fun γ₂ ↦ (1 / 2 : ℝ)⁻¹ * ‖(1 - P γ₂) *ᵥ v‖)
        Filter.atTop (nhds 0) := by
      simpa using hres_zero.norm.const_mul ((1 / 2 : ℝ)⁻¹)
    refine squeeze_zero_norm' ?_ hub
    filter_upwards [hev_margin] with γ₂ hdom
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hunit : IsUnit (P γ₂) := Matrix.isUnit_of_pos_le_rowDomMargin (by positivity) hdom
    have hdet : IsUnit (P γ₂).det := (P γ₂).isUnit_iff_isUnit_det.mp hunit
    have hident : (P γ₂)⁻¹ *ᵥ v - v = (P γ₂)⁻¹ *ᵥ ((1 - P γ₂) *ᵥ v) := by
      calc
        (P γ₂)⁻¹ *ᵥ v - v = (P γ₂)⁻¹ *ᵥ v - ((P γ₂)⁻¹ * P γ₂) *ᵥ v := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        _ = (P γ₂)⁻¹ *ᵥ (v - P γ₂ *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
        _ = (P γ₂)⁻¹ *ᵥ ((1 - P γ₂) *ᵥ v) := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [hident]
    exact Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin (by positivity) hdom
      ((1 - P γ₂) *ᵥ v)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_diff

private lemma tendsto_cosh_atTop_local : Filter.Tendsto Real.cosh Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun x ↦ ?_)
    (Real.tendsto_exp_atTop.atTop_div_const zero_lt_two)
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-x)]

/-- Fixed-$h_2$ asymptotic limit of `interpolationMatrix`: if $d \ge 1$, $\Delta > 0$, $\mu > 1$,
$\lambda > 0$, $\mu \lambda \le 1$, $\gamma_1 > 0$, $h_2 > 0$, and
$1 - 4 \exp(-2 (\mu - 1) \lambda \Delta \gamma_1) > 0$, then for any $\Delta$-separated nodes $z$,
$P(\gamma_2) \to 1$ as $\gamma_2 \to \infty$ with $h_1 = \lambda \Delta \gamma_1$ and fixed
$h_2$. -/
theorem tendsto_interpolationMatrix_one_of_fixed_h2 {N d : ℕ} (hd : 1 ≤ d)
    {Δ μ lam γ₁ h₂ : ℝ} (hΔ : 0 < Δ) (hμ : 1 < μ) (hlam : 0 < lam) (hμlam : μ * lam ≤ 1)
    (hγ₁ : 0 < γ₁) (hh₂ : 0 < h₂)
    (hexp : 0 < 1 - 4 * Real.exp (-2 * (μ - 1) * lam * Δ * γ₁))
    {z : Fin N → Fin d → ℝ} (hsep : ∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖) :
    Filter.Tendsto
      (fun γ₂ ↦ interpolationMatrix γ₁ (lam * Δ * γ₁) γ₂ h₂ z)
      Filter.atTop (nhds (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  have hh₁_pos : 0 < lam * Δ * γ₁ := mul_pos (mul_pos hlam hΔ) hγ₁
  rw [tendsto_matrix_iff]
  intro k j
  rcases eq_or_ne k j with rfl | hkj
  · simp only [interpolationMatrix_apply, kernelG0_self hh₁_pos.ne' hh₂.ne', Matrix.one_apply_eq]
    exact tendsto_const_nhds
  · rw [Matrix.one_apply_ne hkj]
    set E := 1 - 4 * Real.exp (-2 * (μ - 1) * lam * Δ * γ₁)
    have h2E_pos : 0 < 2 * E := by positivity
    have hden_top : Filter.Tendsto
        (fun γ₂ : ℝ ↦ Real.cosh (2 * γ₂ * E) + Real.cosh (2 * h₂))
        Filter.atTop Filter.atTop := by
      simp_rw [show ∀ γ₂ : ℝ, 2 * γ₂ * E = (2 * E) * γ₂ by intro; ring]
      exact (tendsto_cosh_atTop_local.comp
        (Filter.tendsto_id.const_mul_atTop h2E_pos)).atTop_add tendsto_const_nhds
    have hupper0 : Filter.Tendsto
        (fun γ₂ : ℝ ↦ (1 + Real.cosh (2 * h₂)) /
          (Real.cosh (2 * γ₂ * E) + Real.cosh (2 * h₂)))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hden_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper0 ?_ ?_
    · exact Filter.Eventually.of_forall fun γ₂ ↦ interpolationMatrix_nonneg hh₂ z k j
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ₂ hγ₂
      rw [interpolationMatrix_apply]
      have hdist : μ * lam * Δ ≤ ‖z k - z j‖ :=
        (mul_le_of_le_one_left hΔ.le hμlam).trans (hsep k j hkj)
      exact kernelG0_le_cosh_ratio_of_norm_ge hd hμ hlam hΔ hγ₁ hγ₂ hh₂ hexp.le hdist

/-- Fixed-$h_2$ asymptotic convergence of the interpolating weights: under the hypotheses of
`tendsto_interpolationMatrix_one_of_fixed_h2`, $w^k(\gamma_2) \to z^{\mathrm{desi}, k}$ as
$\gamma_2 \to \infty$ for every $k : \mathrm{Fin}\, N$. -/
theorem tendsto_interpolationWeights_of_fixed_h2 {N d : ℕ} (hd : 1 ≤ d)
    {Δ μ lam γ₁ h₂ : ℝ} (hΔ : 0 < Δ) (hμ : 1 < μ) (hlam : 0 < lam) (hμlam : μ * lam ≤ 1)
    (hγ₁ : 0 < γ₁) (hh₂ : 0 < h₂)
    (hexp : 0 < 1 - 4 * Real.exp (-2 * (μ - 1) * lam * Δ * γ₁))
    {z : Fin N → Fin d → ℝ} (hsep : ∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖)
    (zDesi : Fin N → Fin d → ℝ) (k : Fin N) :
    Filter.Tendsto
      (fun γ₂ ↦ interpolationWeights γ₁ (lam * Δ * γ₁) γ₂ h₂ z zDesi k)
      Filter.atTop (nhds (zDesi k)) := by
  have hP := tendsto_interpolationMatrix_one_of_fixed_h2 hd hΔ hμ hlam hμlam hγ₁ hh₂ hexp hsep
  rw [tendsto_pi_nhds]
  intro i
  exact tendsto_pi_nhds.mp (tendsto_inv_mulVec_of_tendsto_one hP (fun m ↦ zDesi m i)) k

/-- Specialization of `tendsto_interpolationMatrix_one_of_fixed_h2` to $\lambda \in (0, 1)$ and
$\mu = 1 / \lambda$. -/
theorem tendsto_interpolationMatrix_one_of_fixed_h2_inv_lam {N d : ℕ} (hd : 1 ≤ d)
    {Δ lam γ₁ h₂ : ℝ} (hΔ : 0 < Δ) (hlam : lam ∈ Set.Ioo 0 1)
    (hγ₁ : 0 < γ₁) (hh₂ : 0 < h₂)
    (hexp : 0 < 1 - 4 * Real.exp (-2 * (1 / lam - 1) * lam * Δ * γ₁))
    {z : Fin N → Fin d → ℝ} (hsep : ∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖) :
    Filter.Tendsto
      (fun γ₂ ↦ interpolationMatrix γ₁ (lam * Δ * γ₁) γ₂ h₂ z)
      Filter.atTop (nhds (1 : Matrix (Fin N) (Fin N) ℝ)) :=
  tendsto_interpolationMatrix_one_of_fixed_h2 hd hΔ (one_lt_one_div hlam.1 hlam.2) hlam.1
    (one_div_mul_cancel hlam.1.ne').le hγ₁ hh₂ hexp hsep

/-- Specialization of `tendsto_interpolationWeights_of_fixed_h2` to $\lambda \in (0, 1)$ and
$\mu = 1 / \lambda$. -/
theorem tendsto_interpolationWeights_of_fixed_h2_inv_lam {N d : ℕ} (hd : 1 ≤ d)
    {Δ lam γ₁ h₂ : ℝ} (hΔ : 0 < Δ) (hlam : lam ∈ Set.Ioo 0 1)
    (hγ₁ : 0 < γ₁) (hh₂ : 0 < h₂)
    (hexp : 0 < 1 - 4 * Real.exp (-2 * (1 / lam - 1) * lam * Δ * γ₁))
    {z : Fin N → Fin d → ℝ} (hsep : ∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖)
    (zDesi : Fin N → Fin d → ℝ) (k : Fin N) :
    Filter.Tendsto
      (fun γ₂ ↦ interpolationWeights γ₁ (lam * Δ * γ₁) γ₂ h₂ z zDesi k)
      Filter.atTop (nhds (zDesi k)) :=
  tendsto_interpolationWeights_of_fixed_h2 hd hΔ (one_lt_one_div hlam.1 hlam.2) hlam.1
    (one_div_mul_cancel hlam.1.ne').le hγ₁ hh₂ hexp hsep zDesi k

/-- Coupled-$h_2(\gamma_2)$ asymptotic limit of `interpolationMatrix`: if $d \ge 1$, $\Delta > 0$,
$\lambda \in (0, 1)$, $\gamma_1 > 0$, $\lambda \Delta \gamma_1 \ge d / 2$, and
$\kappa(\gamma_1) > 0$, then for any $\Delta$-separated nodes $z$,
$P(\gamma_2) \to 1$ as $\gamma_2 \to \infty$ with $h_1 = \lambda \Delta \gamma_1$ and
$h_2(\gamma_2) = \mathrm{h2Param}\, d\, \lambda\, \Delta\, \gamma_1\, \gamma_2$. -/
theorem tendsto_interpolationMatrix_h2Param_one {N d : ℕ} (hd : 1 ≤ d)
    {Δ lam γ₁ : ℝ} (hΔ : 0 < Δ) (hlam : lam ∈ Set.Ioo 0 1) (hγ₁ : 0 < γ₁)
    (hh₁ : (d : ℝ) / 2 ≤ lam * Δ * γ₁) (hκ : 0 < kappaParam d (1 / lam) lam Δ γ₁)
    {z : Fin N → Fin d → ℝ} (hsep : ∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖) :
    Filter.Tendsto
      (fun γ₂ ↦ interpolationMatrix γ₁ (lam * Δ * γ₁) γ₂ (h2Param d lam Δ γ₁ γ₂) z)
      Filter.atTop (nhds (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  have hh₁_pos : 0 < lam * Δ * γ₁ := mul_pos (mul_pos hlam.1 hΔ) hγ₁
  have hc_pos : 0 < h2Param d lam Δ γ₁ 1 := h2Param_pos hd hh₁ zero_lt_one
  have hrate_pos : 0 < 2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ 1 := by
    positivity
  rw [tendsto_matrix_iff]
  intro k j
  rcases eq_or_ne k j with rfl | hkj
  · rw [Matrix.one_apply_eq]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ₂ hγ₂
    exact (interpolationMatrix_diag hh₁_pos.ne' (h2Param_pos hd hh₁ hγ₂).ne' z k).symm
  · rw [Matrix.one_apply_ne hkj]
    have hneg : Filter.Tendsto
        (fun γ₂ : ℝ ↦ -2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂)
        Filter.atTop Filter.atBot := by
      have heq : (fun γ₂ : ℝ ↦ -2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂) =
          fun γ₂ : ℝ ↦ -(2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ 1 * γ₂) := by
        ext γ₂
        simp only [h2Param_def]
        ring
      rw [heq]
      exact Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.const_mul_atTop hrate_pos)
    have hupper0 : Filter.Tendsto
        (fun γ₂ : ℝ ↦ 4 * Real.exp
          (-2 * kappaParam d (1 / lam) lam Δ γ₁ * h2Param d lam Δ γ₁ γ₂))
        Filter.atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul 4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper0 ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ₂ hγ₂
      exact interpolationMatrix_nonneg (h2Param_pos hd hh₁ hγ₂) z k j
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ₂ hγ₂
      exact interpolationMatrix_offDiag_le hd hΔ hlam hγ₁ hγ₂ hh₁ hκ hsep hkj

/-- Coupled-$h_2(\gamma_2)$ asymptotic convergence of the interpolating weights: under the
hypotheses of `tendsto_interpolationMatrix_h2Param_one`,
$w^k(\gamma_2) \to z^{\mathrm{desi}, k}$ as $\gamma_2 \to \infty$ for all $k : \mathrm{Fin}\, N$. -/
theorem tendsto_interpolationWeights_h2Param {N d : ℕ} (hd : 1 ≤ d)
    {Δ lam γ₁ : ℝ} (hΔ : 0 < Δ) (hlam : lam ∈ Set.Ioo 0 1) (hγ₁ : 0 < γ₁)
    (hh₁ : (d : ℝ) / 2 ≤ lam * Δ * γ₁) (hκ : 0 < kappaParam d (1 / lam) lam Δ γ₁)
    {z : Fin N → Fin d → ℝ} (hsep : ∀ j k : Fin N, j ≠ k → Δ ≤ ‖z j - z k‖)
    (zDesi : Fin N → Fin d → ℝ) (k : Fin N) :
    Filter.Tendsto
      (fun γ₂ ↦ interpolationWeights γ₁ (lam * Δ * γ₁) γ₂ (h2Param d lam Δ γ₁ γ₂) z zDesi k)
      Filter.atTop (nhds (zDesi k)) := by
  have hP := tendsto_interpolationMatrix_h2Param_one hd hΔ hlam hγ₁ hh₁ hκ hsep
  rw [tendsto_pi_nhds]
  intro i
  exact tendsto_pi_nhds.mp (tendsto_inv_mulVec_of_tendsto_one hP (fun m ↦ zDesi m i)) k

/-! ### Section 3, Part 5: Concrete `N = 3, d = 3` non-collinear intended-domain witness -/

/-- Three distinct non-collinear interpolation nodes in $\mathrm{Fin}\, 3 \to \mathbb{R}$ given by
the standard basis vectors $e_0, e_1, e_2$. -/
def threeNoncollinearNodes : Fin 3 → Fin 3 → ℝ :=
  fun k i ↦ if i = k then 1 else 0

/-- Concrete asymmetric three-node target vectors in $\mathrm{Fin}\, 3 \to \mathbb{R}$. -/
def threeNoncollinearTargets : Fin 3 → Fin 3 → ℝ
  | 0 => ![2, -1, 0]
  | 1 => ![0, 3, 1]
  | 2 => ![-1, 1, 4]

/-- Genuine $\ell_1$ vector-space norm (packaged as a `Seminorm ℝ`) on the finite-dimensional
parameter space $(W, h_1, h_2, \gamma_1, \gamma_2)$. -/
noncomputable def l1ParamSeminorm (N d : ℕ) :
    Seminorm ℝ (Matrix (Fin d) (Fin N) ℝ × ℝ × ℝ × ℝ × ℝ) :=
  Seminorm.of
    (fun q ↦ (∑ i : Fin d, ∑ j : Fin N, |q.1 i j|) +
      |q.2.1| + |q.2.2.1| + |q.2.2.2.1| + |q.2.2.2.2|)
    (fun x y ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Matrix.add_apply]
      have hW : (∑ i : Fin d, ∑ j : Fin N, |x.1 i j + y.1 i j|) ≤
          (∑ i : Fin d, ∑ j : Fin N, |x.1 i j|) +
            (∑ i : Fin d, ∑ j : Fin N, |y.1 i j|) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ abs_add_le (x.1 i j) (y.1 i j)
      have h1 := abs_add_le x.2.1 y.2.1
      have h2 := abs_add_le x.2.2.1 y.2.2.1
      have h3 := abs_add_le x.2.2.2.1 y.2.2.2.1
      have h4 := abs_add_le x.2.2.2.2 y.2.2.2.2
      linarith)
    (fun a x ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, smul_eq_mul, abs_mul,
        Real.norm_eq_abs, ← Finset.mul_sum]
      ring)

/-- `threeNoncollinearNodes` consists of three injective, non-collinear points in
$\mathrm{Fin}\, 3 \to \mathbb{R}$ with exact minimum pairwise $\ell_\infty$ distance $1$. -/
theorem threeNoncollinearNodes_injective_and_noncollinear :
    Function.Injective threeNoncollinearNodes ∧
    (∀ c : ℝ, threeNoncollinearNodes 2 - threeNoncollinearNodes 0 ≠
      c • (threeNoncollinearNodes 1 - threeNoncollinearNodes 0)) ∧
    minPairwiseDist (by decide : 2 ≤ 3) threeNoncollinearNodes = 1 := by
  have hdist : ∀ j k : Fin 3, j ≠ k →
      ‖threeNoncollinearNodes j - threeNoncollinearNodes k‖ = 1 := by
    intro j k hjk
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      simp only [threeNoncollinearNodes, Pi.sub_apply, Real.norm_eq_abs]
      split_ifs <;> norm_num
    · have hle := norm_le_pi_norm (threeNoncollinearNodes j - threeNoncollinearNodes k) j
      simpa [threeNoncollinearNodes, hjk] using hle
  have hinj : Function.Injective threeNoncollinearNodes := by
    intro j k hjk
    by_contra hne
    have h1 := hdist j k hne
    rw [hjk, sub_self, norm_zero] at h1
    exact zero_ne_one h1
  have hnoncol : ∀ c : ℝ, threeNoncollinearNodes 2 - threeNoncollinearNodes 0 ≠
      c • (threeNoncollinearNodes 1 - threeNoncollinearNodes 0) := by
    intro c hc
    have hc2 := congr_fun hc 2
    simp [threeNoncollinearNodes] at hc2
  have hmin : minPairwiseDist (by decide : 2 ≤ 3) threeNoncollinearNodes = 1 := by
    apply le_antisymm
    · have h01 : (0 : Fin 3) ≠ 1 := by decide
      exact (minPairwiseDist_le_norm_sub (by decide) threeNoncollinearNodes h01).trans_eq
        (hdist 0 1 h01)
    · exact (le_minPairwiseDist_iff (by decide)).mpr fun j k hjk ↦ (hdist j k hjk).ge
  exact ⟨hinj, hnoncol, hmin⟩

/-- Intended-domain non-vacuity witness for $N = 3, d = 3$ on `threeNoncollinearNodes` and
`threeNoncollinearTargets` with $\lambda = 1 / 2$ and $\varepsilon = 1 / 2$: there exist parameters
$\gamma_1, \gamma_2 > 0$ and a constant $C_3 > 0$ jointly satisfying all decay conditions, positive
definiteness and eigenvalue lower bound $\ge 1 / 2$ of `interpolationMatrix`, exact depth-$2$
$\tanh$ interpolation at all three nodes, Varah weight bound $\le 2 \|z^{\mathrm{desi}}\|_\infty$,
and the $\ell_1$ parameter-norm a priori bound. -/
theorem exists_threeNoncollinearNodes_interpolation_witness :
    ∃ C₃ > 0, ∃ γ₁ > 0, ∃ γ₂ > 0,
      let h₁ := (1 / 2 : ℝ) * 1 * γ₁
      let h₂ := h2Param 3 (1 / 2) 1 γ₁ γ₂
      let P := interpolationMatrix γ₁ h₁ γ₂ h₂ threeNoncollinearNodes
      let w := interpolationWeights γ₁ h₁ γ₂ h₂ threeNoncollinearNodes threeNoncollinearTargets
      (3 : ℝ) / 2 ≤ h₁ ∧
      0 < kappaParam 3 (1 / (1 / 2 : ℝ)) (1 / 2) 1 γ₁ ∧
      4 * ((3 : ℝ) - 1) *
        Real.exp (-2 * kappaParam 3 (1 / (1 / 2 : ℝ)) (1 / 2) 1 γ₁ * h₂) < 1 - (1 / 2 : ℝ) ∧
      P.PosDef ∧
      (∀ k : Fin 3, (1 / 2 : ℝ) ≤
        (interpolationMatrix_isHermitian γ₁ h₁ γ₂ h₂ threeNoncollinearNodes).eigenvalues k) ∧
      (∀ k : Fin 3,
        (depth2InterpolantArch γ₁ h₁ γ₂ h₂ threeNoncollinearNodes w).eval Real.tanh
          (threeNoncollinearNodes k) = threeNoncollinearTargets k) ∧
      ‖w‖ ≤ 2 * ‖threeNoncollinearTargets‖ ∧
      l1ParamSeminorm 3 3 (weightMatrixOfCols w, h₁, h₂, γ₁, γ₂) ≤
        C₃ * (1 + ‖threeNoncollinearTargets‖) := by
  rcases threeNoncollinearNodes_injective_and_noncollinear with ⟨_, _, hmin⟩
  have hd : 1 ≤ 3 := by decide
  have hlam : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hε : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hsep : ∀ j k : Fin 3, j ≠ k → (1 : ℝ) ≤
      ‖threeNoncollinearNodes j - threeNoncollinearNodes k‖ := by
    intro j k hjk
    rw [← hmin]
    exact minPairwiseDist_le_norm_sub (by decide) threeNoncollinearNodes hjk
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hh₁, hκ, hgersh⟩ :=
    exists_interpolation_params hd 3 zero_lt_one hlam hε
  obtain ⟨C₃, hC₃, hbound⟩ :=
    exists_apriori_bound_of_gershgorin hd zero_lt_one hlam hε.1 hγ₁ hγ₂ hh₁ hκ hgersh
      (l1ParamSeminorm 3 3)
  rcases hbound threeNoncollinearNodes threeNoncollinearTargets hsep with ⟨-, harch, hapriori⟩
  refine ⟨C₃, hC₃, γ₁, hγ₁, γ₂, hγ₂, hh₁, hκ, hgersh,
    interpolationMatrix_posDef hd zero_lt_one hlam hε.1 hγ₁ hγ₂ hh₁ hκ hgersh hsep,
    le_eigenvalues_interpolationMatrix hd zero_lt_one hlam hγ₁ hγ₂ hh₁ hκ hgersh hsep,
    harch, ?_, hapriori⟩
  have hw := norm_interpolationWeights_le hd zero_lt_one hlam hε.1 hγ₁ hγ₂ hh₁ hκ hgersh hsep
    threeNoncollinearTargets
  rw [show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hw
  exact hw

end Papers.arxiv_2607_21112
