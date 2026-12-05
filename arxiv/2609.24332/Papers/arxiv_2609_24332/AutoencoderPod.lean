module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Della Pia, Lucia Russo, Ioannis
   Kevrekidis, Constantinos Siettos, "Autoencoders vs. Numerical Analysis--Informed Manifold
   Learning for Navier--Stokes Flows", arXiv:2609.24332, https://arxiv.org/abs/2609.24332v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.ModelReduction.Snapshots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Autoencoders, Pre-Image Regularization, and Mean-Centered POD

This module formalizes the Embed–Learn–Lift reduced-order modelling (ROM) pre-image
regularization objective and percentage relative error, the convolutional neural network-based
autoencoder calculus, and mean-centered Proper Orthogonal Decomposition (POD) with Sirovich
snapshot optimality from arXiv:2609.24332v1 under standard Lean axioms.

## Main declarations

- **Embed–Learn–Lift ROM & percentage relative error**:
  `Papers.arxiv_2609_24332.regularizedPreimageObj`,
  `Papers.arxiv_2609_24332.regularizedPreimageObj_nonneg`,
  `Papers.arxiv_2609_24332.regularizedPreimageObj_eq_zero_iff`,
  `Papers.arxiv_2609_24332.percentReconError`,
  `Papers.arxiv_2609_24332.percentReconError_eq_mul_relativeL2Error`,
  `Papers.arxiv_2609_24332.percentReconError_nonneg`,
  `Papers.arxiv_2609_24332.percentReconError_smul`,
  `Papers.arxiv_2609_24332.percentReconError_eq_zero_iff`.
- **Convolutional neural network-based autoencoder calculus**:
  `Papers.arxiv_2609_24332.zeroPad2d`,
  `Papers.arxiv_2609_24332.conv2dSamePreAct`,
  `Papers.arxiv_2609_24332.conv2dSameLayer`,
  `Papers.arxiv_2609_24332.contDiff_conv2dSameLayer`,
  `Papers.arxiv_2609_24332.contDiff_conv2dSameLayer_tanh`,
  `Papers.arxiv_2609_24332.maxPool2x2`,
  `Papers.arxiv_2609_24332.upSample2x2`,
  `Papers.arxiv_2609_24332.maxPool2x2_upSample2x2`,
  `Papers.arxiv_2609_24332.flattenTensor3d`,
  `Papers.arxiv_2609_24332.denseLayer`,
  `Papers.arxiv_2609_24332.denseLayer_eq_multidimAct_affineLayer`,
  `Papers.arxiv_2609_24332.autoencoderRecon`,
  `Papers.arxiv_2609_24332.autoencoderMseLoss`,
  `Papers.arxiv_2609_24332.autoencoderMseLoss_nonneg`,
  `Papers.arxiv_2609_24332.autoencoderMseLoss_eq_zero_iff`.
- **Mean-centered Proper Orthogonal Decomposition (POD)**:
  `Papers.arxiv_2609_24332.snapshotMean`,
  `Papers.arxiv_2609_24332.snapshotFluctuation`,
  `Papers.arxiv_2609_24332.sum_snapshotFluctuation`,
  `Papers.arxiv_2609_24332.podRestrict`,
  `Papers.arxiv_2609_24332.podLift`,
  `Papers.arxiv_2609_24332.podLift_podRestrict_eq_add_podProject`,
  `Papers.arxiv_2609_24332.sub_podLift_podRestrict_eq`,
  `Papers.arxiv_2609_24332.podRestrict_podLift`,
  `Papers.arxiv_2609_24332.podLift_podRestrict_idem`,
  `Papers.arxiv_2609_24332.norm_sub_podLift_podRestrict_sq`,
  `Papers.arxiv_2609_24332.fluctuationGramMatrix`,
  `Papers.arxiv_2609_24332.fluctuationGramMatrix_eq_mul_snapshotCorrelationMatrix`,
  `Papers.arxiv_2609_24332.exists_fluctuationCorrelationEigenSystem`,
  `Papers.arxiv_2609_24332.sum_norm_sub_podLift_snapshotPodBasis_sq`,
  `Papers.arxiv_2609_24332.sum_norm_sub_podLift_snapshotPodBasis_sq_le`.

## Source correspondence

`paper.tex` (`arXiv:2609.24332v1`):

- `\label{subsec:decoder}`, `\label{eq:psi}`: regularized pre-image functional
  (`regularizedPreimageObj`, `regularizedPreimageObj_nonneg`,
  `regularizedPreimageObj_eq_zero_iff`).
- `\label{eq:reconstruction_error}`: percentage relative reconstruction error
  (`percentReconError`, `percentReconError_eq_mul_relativeL2Error`,
  `percentReconError_nonneg`, `percentReconError_smul`, `percentReconError_eq_zero_iff`).
- `\label{subsec:AE}`: convolutional autoencoder operators (`zeroPad2d`, `conv2dSamePreAct`,
  `conv2dSameLayer`, `contDiff_conv2dSameLayer`, `contDiff_conv2dSameLayer_tanh`,
  `maxPool2x2`, `upSample2x2`, `maxPool2x2_upSample2x2`, `flattenTensor3d`, `denseLayer`,
  `denseLayer_eq_multidimAct_affineLayer`, `autoencoderRecon`, `autoencoderMseLoss`,
  `autoencoderMseLoss_nonneg`, `autoencoderMseLoss_eq_zero_iff`).
- `\label{subsec:POD}`, `\label{eq:eigprobQQt}`: mean-centered POD and
  Sirovich snapshot optimality (`snapshotMean`, `snapshotFluctuation`, `sum_snapshotFluctuation`,
  `podRestrict`, `podLift`, `podLift_podRestrict_eq_add_podProject`,
  `sub_podLift_podRestrict_eq`, `podRestrict_podLift`, `podLift_podRestrict_idem`,
  `norm_sub_podLift_podRestrict_sq`, `fluctuationGramMatrix`,
  `fluctuationGramMatrix_eq_mul_snapshotCorrelationMatrix`,
  `exists_fluctuationCorrelationEigenSystem`,
  `sum_norm_sub_podLift_snapshotPodBasis_sq`, `sum_norm_sub_podLift_snapshotPodBasis_sq_le`).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace BigOperators Matrix ContDiff

namespace Papers.arxiv_2609_24332

open PaperLib
open NumericalAnalysis

/-! ### 1. Embed–Learn–Lift ROM & Percentage Relative Reconstruction Error -/

section PreimageAndError

/-- Generic regularized pre-image objective
$\|\Phi(\mathbf{x}) - \mathbf{y}\|_2^2 + \lambda R(\mathbf{x})$ on $\mathbb{R}^N$ for an encoder
$\Phi : \mathbb{R}^N \to \mathbb{R}^d$, regularizer $R : \mathbb{R}^N \to \mathbb{R}$, weight
$\lambda \in \mathbb{R}$, and target latent coordinate $\mathbf{y} \in \mathbb{R}^d$. -/
noncomputable def regularizedPreimageObj {N d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (R : EuclideanSpace ℝ (Fin N) → ℝ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖Φ x - y‖ ^ 2 + lam * R x

/-- Definitional expansion of `regularizedPreimageObj`. -/
theorem regularizedPreimageObj_def {N d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (R : EuclideanSpace ℝ (Fin N) → ℝ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin N)) :
    regularizedPreimageObj Φ R lam y x = ‖Φ x - y‖ ^ 2 + lam * R x := by rfl

@[simp, grind =]
theorem regularizedPreimageObj_zero_reg {N d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (R : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin N)) :
    regularizedPreimageObj Φ R 0 y x = ‖Φ x - y‖ ^ 2 := by
  simp [regularizedPreimageObj_def]

/-- Nonnegativity of `regularizedPreimageObj` when $\lambda \ge 0$ and $R(\mathbf{x}) \ge 0$. -/
theorem regularizedPreimageObj_nonneg {N d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    {R : EuclideanSpace ℝ (Fin N) → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin N)} (hR : 0 ≤ R x) :
    0 ≤ regularizedPreimageObj Φ R lam y x :=
  add_nonneg (sq_nonneg _) (mul_nonneg hlam hR)

/-- Exact zero-loss characterization of `regularizedPreimageObj` when $\lambda \ge 0$ and
$R(\mathbf{x}) \ge 0$: the objective vanishes iff $\Phi(\mathbf{x}) = \mathbf{y}$ and
$\lambda R(\mathbf{x}) = 0$. -/
theorem regularizedPreimageObj_eq_zero_iff {N d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    {R : EuclideanSpace ℝ (Fin N) → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin N)} (hR : 0 ≤ R x) :
    regularizedPreimageObj Φ R lam y x = 0 ↔ Φ x = y ∧ lam * R x = 0 := by
  rw [regularizedPreimageObj_def]
  have h1 : 0 ≤ ‖Φ x - y‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ lam * R x := mul_nonneg hlam hR
  refine ⟨fun h0 ↦ ?_, fun ⟨hΦ, hlamR⟩ ↦ by simp [hΦ, hlamR]⟩
  have hnorm0 : ‖Φ x - y‖ ^ 2 = 0 := by linarith
  have hreg0 : lam * R x = 0 := by linarith
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)), hreg0⟩

/-- Percentage relative Euclidean reconstruction error
$\varepsilon = \frac{\|\mathbf{x} - \hat{\mathbf{x}}\|_2}{\|\mathbf{x}\|_2} \times 100$ on
`EuclideanSpace ℝ (Fin N)`. When $\mathbf{x} = 0$, real division totalizes to $0$. -/
noncomputable def percentReconError {N : ℕ}
    (x xHat : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (‖x - xHat‖ / ‖x‖) * 100

/-- Definitional expansion of `percentReconError`. -/
theorem percentReconError_def {N : ℕ} (x xHat : EuclideanSpace ℝ (Fin N)) :
    percentReconError x xHat = (‖x - xHat‖ / ‖x‖) * 100 := by rfl

@[simp, grind =]
theorem percentReconError_self {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    percentReconError x x = 0 := by
  simp [percentReconError_def]

@[simp, grind =]
theorem percentReconError_zero_left {N : ℕ} (xHat : EuclideanSpace ℝ (Fin N)) :
    percentReconError (0 : EuclideanSpace ℝ (Fin N)) xHat = 0 := by
  simp [percentReconError_def]

/-- Exact bridge equating `percentReconError` on `EuclideanSpace ℝ (Fin N)` to
`100 * NumericalAnalysis.relativeL2Error x.ofLp xHat.ofLp`. -/
theorem percentReconError_eq_mul_relativeL2Error {N : ℕ}
    (x xHat : EuclideanSpace ℝ (Fin N)) :
    percentReconError x xHat = 100 * relativeL2Error x.ofLp xHat.ofLp := by
  rw [percentReconError_def, relativeL2Error_def,
    l2GridNorm_eq_norm_euclideanSpace, l2GridNorm_eq_norm_euclideanSpace]
  have hsub : (WithLp.toLp 2 (x.ofLp - xHat.ofLp) : EuclideanSpace ℝ (Fin N)) = x - xHat := rfl
  have hx : (WithLp.toLp 2 x.ofLp : EuclideanSpace ℝ (Fin N)) = x := rfl
  rw [hsub, hx, mul_comm]

/-- Nonnegativity of `percentReconError`. -/
theorem percentReconError_nonneg {N : ℕ} (x xHat : EuclideanSpace ℝ (Fin N)) :
    0 ≤ percentReconError x xHat := by
  rw [percentReconError_eq_mul_relativeL2Error]
  exact mul_nonneg (by norm_num) (relativeL2Error_nonneg _ _)

/-- Scale invariance of `percentReconError` under nonzero scalar multiplication `c ≠ 0`. -/
theorem percentReconError_smul {N : ℕ} {c : ℝ} (hc : c ≠ 0)
    (x xHat : EuclideanSpace ℝ (Fin N)) :
    percentReconError (c • x) (c • xHat) = percentReconError x xHat := by
  rw [percentReconError_eq_mul_relativeL2Error, percentReconError_eq_mul_relativeL2Error]
  have hcx : (c • x).ofLp = c • x.ofLp := rfl
  have hcxHat : (c • xHat).ofLp = c • xHat.ofLp := rfl
  rw [hcx, hcxHat, relativeL2Error_smul hc]

/-- On a nonzero reference state `x ≠ 0`, `percentReconError x xHat` vanishes if and only if
`xHat = x`. -/
theorem percentReconError_eq_zero_iff {N : ℕ} {x xHat : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ 0) :
    percentReconError x xHat = 0 ↔ xHat = x := by
  have hx' : x.ofLp ≠ 0 := fun h0 ↦ hx (by ext i; exact congrFun h0 i)
  rw [percentReconError_eq_mul_relativeL2Error, mul_eq_zero,
    or_iff_right (by norm_num : (100 : ℝ) ≠ 0), relativeL2Error_eq_zero_iff hx']
  exact ⟨fun h ↦ by ext i; exact congrFun h i, fun h ↦ by rw [h]⟩

end PreimageAndError

/-! ### 2. Convolutional Neural Network-Based Autoencoder Calculus -/

section ConvolutionalAutoencoder

/-- Zero-padded spatial lookup for a 3D feature tensor `z : Fin nx → Fin ny → Fin nc → ℝ` at
integer spatial indices `(i, j) : ℤ × ℤ` and channel `k : Fin nc`, evaluating to `0` outside
`[0, nx) × [0, ny)` (standard `same` zero-padding). -/
def zeroPad2d {nx ny nc : ℕ} (z : Fin nx → Fin ny → Fin nc → ℝ)
    (i j : ℤ) (k : Fin nc) : ℝ :=
  if hi : 0 ≤ i ∧ i < (nx : ℤ) then
    if hj : 0 ≤ j ∧ j < (ny : ℤ) then
      z ⟨i.toNat, by omega⟩ ⟨j.toNat, by omega⟩ k
    else 0
  else 0

/-- Definitional expansion of `zeroPad2d`. -/
theorem zeroPad2d_def {nx ny nc : ℕ} (z : Fin nx → Fin ny → Fin nc → ℝ)
    (i j : ℤ) (k : Fin nc) :
    zeroPad2d z i j k =
      if hi : 0 ≤ i ∧ i < (nx : ℤ) then
        if hj : 0 ≤ j ∧ j < (ny : ℤ) then
          z ⟨i.toNat, by omega⟩ ⟨j.toNat, by omega⟩ k
        else 0
      else 0 := by rfl

@[simp, grind =]
theorem zeroPad2d_coe {nx ny nc : ℕ} (z : Fin nx → Fin ny → Fin nc → ℝ)
    (i : Fin nx) (j : Fin ny) (k : Fin nc) :
    zeroPad2d z (i.val : ℤ) (j.val : ℤ) k = z i j k := by
  have hi : 0 ≤ (i.val : ℤ) ∧ (i.val : ℤ) < (nx : ℤ) :=
    ⟨Int.natCast_nonneg i.val, Int.ofNat_lt.mpr i.isLt⟩
  have hj : 0 ≤ (j.val : ℤ) ∧ (j.val : ℤ) < (ny : ℤ) :=
    ⟨Int.natCast_nonneg j.val, Int.ofNat_lt.mpr j.isLt⟩
  simp [zeroPad2d_def, hi, hj]

private lemma contDiff_zeroPad2d {nx ny nc : ℕ} (i j : ℤ) (k : Fin nc) :
    ContDiff ℝ ∞ (fun z : Fin nx → Fin ny → Fin nc → ℝ ↦ zeroPad2d z i j k) := by
  by_cases hi : 0 ≤ i ∧ i < (nx : ℤ)
  · by_cases hj : 0 ≤ j ∧ j < (ny : ℤ)
    · have heq : (fun z : Fin nx → Fin ny → Fin nc → ℝ ↦ zeroPad2d z i j k) =
          fun z ↦ z ⟨i.toNat, by omega⟩ ⟨j.toNat, by omega⟩ k := by
        ext z
        simp [zeroPad2d_def, hi, hj]
      rw [heq]
      fun_prop
    · have heq : (fun z : Fin nx → Fin ny → Fin nc → ℝ ↦ zeroPad2d z i j k) = fun _ ↦ 0 := by
        ext z
        simp [zeroPad2d_def, hi, hj]
      rw [heq]
      exact contDiff_const
  · have heq : (fun z : Fin nx → Fin ny → Fin nc → ℝ ↦ zeroPad2d z i j k) = fun _ ↦ 0 := by
      ext z
      simp [zeroPad2d_def, hi]
    rw [heq]
    exact contDiff_const

/-- Same-padded 2D convolutional pre-activation tensor
$c_{ijr} = \sum_{k=0}^{n_c^{\mathrm{in}}-1} \sum_{p=0}^{H-1} \sum_{q=0}^{H-1}
w_{pqkr}\, z^{\mathrm{pad}}_{i+p-G,\, j+q-G,\, k} + b_r$
with half-width $G = \lfloor H / 2 \rfloor$, preserving spatial dimensions `(nx, ny)`. -/
def conv2dSamePreAct {nx ny ncIn ncOut H : ℕ}
    (w : Fin H → Fin H → Fin ncIn → Fin ncOut → ℝ)
    (b : Fin ncOut → ℝ)
    (z : Fin nx → Fin ny → Fin ncIn → ℝ) :
    Fin nx → Fin ny → Fin ncOut → ℝ :=
  fun i j r ↦
    (∑ k : Fin ncIn, ∑ p : Fin H, ∑ q : Fin H,
      w p q k r *
        zeroPad2d z ((i.val : ℤ) + (p.val : ℤ) - ((H / 2 : ℕ) : ℤ))
          ((j.val : ℤ) + (q.val : ℤ) - ((H / 2 : ℕ) : ℤ)) k) + b r

/-- Definitional expansion of `conv2dSamePreAct`. -/
theorem conv2dSamePreAct_def {nx ny ncIn ncOut H : ℕ}
    (w : Fin H → Fin H → Fin ncIn → Fin ncOut → ℝ)
    (b : Fin ncOut → ℝ)
    (z : Fin nx → Fin ny → Fin ncIn → ℝ) :
    conv2dSamePreAct w b z =
      fun i j r ↦
        (∑ k : Fin ncIn, ∑ p : Fin H, ∑ q : Fin H,
          w p q k r *
            zeroPad2d z ((i.val : ℤ) + (p.val : ℤ) - ((H / 2 : ℕ) : ℤ))
              ((j.val : ℤ) + (q.val : ℤ) - ((H / 2 : ℕ) : ℤ)) k) + b r := by rfl

@[simp, grind =]
theorem conv2dSamePreAct_apply {nx ny ncIn ncOut H : ℕ}
    (w : Fin H → Fin H → Fin ncIn → Fin ncOut → ℝ)
    (b : Fin ncOut → ℝ)
    (z : Fin nx → Fin ny → Fin ncIn → ℝ)
    (i : Fin nx) (j : Fin ny) (r : Fin ncOut) :
    conv2dSamePreAct w b z i j r =
      (∑ k : Fin ncIn, ∑ p : Fin H, ∑ q : Fin H,
        w p q k r *
          zeroPad2d z ((i.val : ℤ) + (p.val : ℤ) - ((H / 2 : ℕ) : ℤ))
            ((j.val : ℤ) + (q.val : ℤ) - ((H / 2 : ℕ) : ℤ)) k) + b r := by rfl

/-- Same-padded 2D convolutional layer $z^{(l)}_{ijr} = \phi_{\mathrm{act}}(c^{(l)}_{ijr})$,
preserving the spatial resolution `(nx, ny)` across channels `Fin ncIn → Fin ncOut`. -/
def conv2dSameLayer {nx ny ncIn ncOut H : ℕ}
    (φAct : ℝ → ℝ)
    (w : Fin H → Fin H → Fin ncIn → Fin ncOut → ℝ)
    (b : Fin ncOut → ℝ)
    (z : Fin nx → Fin ny → Fin ncIn → ℝ) :
    Fin nx → Fin ny → Fin ncOut → ℝ :=
  fun i j r ↦ φAct (conv2dSamePreAct w b z i j r)

/-- Definitional expansion of `conv2dSameLayer`. -/
theorem conv2dSameLayer_def {nx ny ncIn ncOut H : ℕ}
    (φAct : ℝ → ℝ)
    (w : Fin H → Fin H → Fin ncIn → Fin ncOut → ℝ)
    (b : Fin ncOut → ℝ)
    (z : Fin nx → Fin ny → Fin ncIn → ℝ) :
    conv2dSameLayer φAct w b z =
      fun i j r ↦ φAct (conv2dSamePreAct w b z i j r) := by rfl

@[simp, grind =]
theorem conv2dSameLayer_apply {nx ny ncIn ncOut H : ℕ}
    (φAct : ℝ → ℝ)
    (w : Fin H → Fin H → Fin ncIn → Fin ncOut → ℝ)
    (b : Fin ncOut → ℝ)
    (z : Fin nx → Fin ny → Fin ncIn → ℝ)
    (i : Fin nx) (j : Fin ny) (r : Fin ncOut) :
    conv2dSameLayer φAct w b z i j r = φAct (conv2dSamePreAct w b z i j r) := by rfl

private lemma contDiff_real_tanh : ContDiff ℝ ∞ Real.tanh := by
  have heq : Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x := by
    ext x
    exact Real.tanh_eq_sinh_div_cosh x
  rw [heq]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

/-- Smoothness (`C^∞`) of the same-padded 2D convolutional layer for any `C^∞` scalar activation
`φAct`. -/
theorem contDiff_conv2dSameLayer {nx ny ncIn ncOut H : ℕ}
    {φAct : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φAct)
    (w : Fin H → Fin H → Fin ncIn → Fin ncOut → ℝ)
    (b : Fin ncOut → ℝ) :
    ContDiff ℝ ∞ (conv2dSameLayer (nx := nx) (ny := ny) φAct w b) := by
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_pi.mpr fun r ↦ ?_
  simp only [conv2dSameLayer_apply, conv2dSamePreAct_apply]
  refine hφ.comp ?_
  refine ContDiff.add ?_ contDiff_const
  refine ContDiff.sum fun k _ ↦ ContDiff.sum fun p _ ↦ ContDiff.sum fun q _ ↦ ?_
  exact contDiff_const.mul (contDiff_zeroPad2d _ _ _)

/-- Smoothness (`ContDiff ℝ ∞`) of the same-padded 2D convolutional layer with hyperbolic tangent
activation `Real.tanh`. -/
theorem contDiff_conv2dSameLayer_tanh {nx ny ncIn ncOut H : ℕ}
    (w : Fin H → Fin H → Fin ncIn → Fin ncOut → ℝ)
    (b : Fin ncOut → ℝ) :
    ContDiff ℝ ∞ (conv2dSameLayer (nx := nx) (ny := ny) Real.tanh w b) :=
  contDiff_conv2dSameLayer contDiff_real_tanh w b

/-- Non-trainable $2 \times 2$ max-pooling operator halving spatial resolution from
`(2 * nx, 2 * ny)` to `(nx, ny)` on each channel. -/
def maxPool2x2 {nx ny nc : ℕ}
    (z : Fin (2 * nx) → Fin (2 * ny) → Fin nc → ℝ) :
    Fin nx → Fin ny → Fin nc → ℝ :=
  fun i j k ↦
    max
      (max (z ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ k)
           (z ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ k))
      (max (z ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ k)
           (z ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩ k))

/-- Definitional expansion of `maxPool2x2`. -/
theorem maxPool2x2_def {nx ny nc : ℕ}
    (z : Fin (2 * nx) → Fin (2 * ny) → Fin nc → ℝ) :
    maxPool2x2 z =
      fun i j k ↦
        max
          (max (z ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ k)
               (z ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ k))
          (max (z ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ k)
               (z ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩ k)) := by rfl

@[simp, grind =]
theorem maxPool2x2_apply {nx ny nc : ℕ}
    (z : Fin (2 * nx) → Fin (2 * ny) → Fin nc → ℝ)
    (i : Fin nx) (j : Fin ny) (k : Fin nc) :
    maxPool2x2 z i j k =
      max
        (max (z ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ k)
             (z ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ k))
        (max (z ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ k)
             (z ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩ k)) := by rfl

/-- Non-trainable $2 \times 2$ nearest-neighbor upsampling operator doubling spatial resolution
from `(nx, ny)` to `(2 * nx, 2 * ny)` on each channel. -/
def upSample2x2 {nx ny nc : ℕ}
    (z : Fin nx → Fin ny → Fin nc → ℝ) :
    Fin (2 * nx) → Fin (2 * ny) → Fin nc → ℝ :=
  fun i j k ↦ z ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ k

/-- Definitional expansion of `upSample2x2`. -/
theorem upSample2x2_def {nx ny nc : ℕ}
    (z : Fin nx → Fin ny → Fin nc → ℝ) :
    upSample2x2 z =
      fun i j k ↦ z ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ k := by rfl

@[simp, grind =]
theorem upSample2x2_apply {nx ny nc : ℕ}
    (z : Fin nx → Fin ny → Fin nc → ℝ)
    (i : Fin (2 * nx)) (j : Fin (2 * ny)) (k : Fin nc) :
    upSample2x2 z i j k = z ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ k := by rfl

/-- Exact left-inverse identity: $2 \times 2$ max-pooling recovers any feature map upsampled by
`upSample2x2`. -/
@[simp, grind =]
theorem maxPool2x2_upSample2x2 {nx ny nc : ℕ}
    (z : Fin nx → Fin ny → Fin nc → ℝ) :
    maxPool2x2 (upSample2x2 z) = z := by
  ext i j k
  have hi0 : (2 * i.val) / 2 = i.val := by omega
  have hi1 : (2 * i.val + 1) / 2 = i.val := by omega
  have hj0 : (2 * j.val) / 2 = j.val := by omega
  have hj1 : (2 * j.val + 1) / 2 = j.val := by omega
  simp [maxPool2x2_apply, upSample2x2_apply, hi0, hi1, hj0, hj1]

/-- Canonical flattening of a 3D feature tensor `Fin nx → Fin ny → Fin nc → ℝ` into a 1D vector
`Fin (nx * ny * nc) → ℝ` at the convolutional bottleneck. -/
def flattenTensor3d {nx ny nc : ℕ}
    (z : Fin nx → Fin ny → Fin nc → ℝ) : Fin (nx * ny * nc) → ℝ :=
  fun idx ↦
    let pq := finProdFinEquiv.symm idx
    let ij := finProdFinEquiv.symm pq.1
    z ij.1 ij.2 pq.2

/-- Definitional expansion of `flattenTensor3d`. -/
theorem flattenTensor3d_def {nx ny nc : ℕ}
    (z : Fin nx → Fin ny → Fin nc → ℝ) :
    flattenTensor3d z =
      fun idx ↦
        let pq := finProdFinEquiv.symm idx
        let ij := finProdFinEquiv.symm pq.1
        z ij.1 ij.2 pq.2 := by rfl

@[simp, grind =]
theorem flattenTensor3d_finProdFinEquiv {nx ny nc : ℕ}
    (z : Fin nx → Fin ny → Fin nc → ℝ)
    (i : Fin nx) (j : Fin ny) (k : Fin nc) :
    flattenTensor3d z (finProdFinEquiv (finProdFinEquiv (i, j), k)) = z i j k := by
  simp [flattenTensor3d_def]

/-- Fully connected (dense) bottleneck layer
$z^{(l)}_i = \phi_{\mathrm{act}}(\sum_{j=0}^{n_{\mathrm{in}}-1} w_{ij} z^{(l-1)}_j + b_i)$
mapping `Fin nIn → ℝ` to `Fin nOut → ℝ`. -/
def denseLayer {nIn nOut : ℕ} (φAct : ℝ → ℝ)
    (w : Matrix (Fin nOut) (Fin nIn) ℝ) (b : Fin nOut → ℝ)
    (z : Fin nIn → ℝ) : Fin nOut → ℝ :=
  fun i ↦ φAct ((∑ j : Fin nIn, w i j * z j) + b i)

/-- Definitional expansion of `denseLayer`. -/
theorem denseLayer_def {nIn nOut : ℕ} (φAct : ℝ → ℝ)
    (w : Matrix (Fin nOut) (Fin nIn) ℝ) (b : Fin nOut → ℝ)
    (z : Fin nIn → ℝ) :
    denseLayer φAct w b z = fun i ↦ φAct ((∑ j : Fin nIn, w i j * z j) + b i) := by rfl

@[simp, grind =]
theorem denseLayer_apply {nIn nOut : ℕ} (φAct : ℝ → ℝ)
    (w : Matrix (Fin nOut) (Fin nIn) ℝ) (b : Fin nOut → ℝ)
    (z : Fin nIn → ℝ) (i : Fin nOut) :
    denseLayer φAct w b z i = φAct ((∑ j : Fin nIn, w i j * z j) + b i) := by rfl

/-- Exact bridge identifying `denseLayer` with `NeuralNetwork.multidimAct` composed with
`NeuralNetwork.AffineLayer.eval`. -/
theorem denseLayer_eq_multidimAct_affineLayer {nIn nOut : ℕ} (φAct : ℝ → ℝ)
    (w : Matrix (Fin nOut) (Fin nIn) ℝ) (b : Fin nOut → ℝ)
    (z : Fin nIn → ℝ) :
    denseLayer φAct w b z =
      NeuralNetwork.multidimAct φAct ((NeuralNetwork.AffineLayer.mk w b).eval z) := by
  ext i
  rw [denseLayer_apply, NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply]
  rfl

/-- Overall autoencoder reconstruction $\hat{\mathbf{x}} = (\Gamma_M \circ \Phi_M)(\mathbf{x})$
associated to an encoder $\Phi_M : \mathbb{R}^N \to \mathbb{R}^d$ and decoder
$\Gamma_M : \mathbb{R}^d \to \mathbb{R}^N$. -/
def autoencoderRecon {N d : ℕ}
    (ΦM : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (ΓM : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  ΓM (ΦM x)

/-- Definitional expansion of `autoencoderRecon`. -/
theorem autoencoderRecon_def {N d : ℕ}
    (ΦM : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (ΓM : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    autoencoderRecon ΦM ΓM x = ΓM (ΦM x) := by rfl

@[simp, grind =]
theorem autoencoderRecon_apply {N d : ℕ}
    (ΦM : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (ΓM : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    autoencoderRecon ΦM ΓM x = ΓM (ΦM x) := by rfl

/-- Empirical mean squared error (MSE) reconstruction loss
$\mathcal{L} = \frac{1}{M} \sum_{m=0}^{M-1}
\|\mathbf{x}_m - (\Gamma_M \circ \Phi_M)(\mathbf{x}_m)\|_2^2$
over $M$ training snapshots `X : Fin M → EuclideanSpace ℝ (Fin N)` (vanishing at $M = 0$). -/
noncomputable def autoencoderMseLoss {M N d : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin N))
    (ΦM : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (ΓM : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, ‖X m - autoencoderRecon ΦM ΓM (X m)‖ ^ 2

/-- Definitional expansion of `autoencoderMseLoss`. -/
theorem autoencoderMseLoss_def {M N d : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin N))
    (ΦM : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (ΓM : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) :
    autoencoderMseLoss X ΦM ΓM =
      (M : ℝ)⁻¹ * ∑ m : Fin M, ‖X m - autoencoderRecon ΦM ΓM (X m)‖ ^ 2 := by rfl

/-- Nonnegativity of the autoencoder empirical MSE reconstruction loss. -/
theorem autoencoderMseLoss_nonneg {M N d : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin N))
    (ΦM : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (ΓM : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) :
    0 ≤ autoencoderMseLoss X ΦM ΓM := by
  rw [autoencoderMseLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For a nonempty snapshot ensemble (`[NeZero M]`), `autoencoderMseLoss` vanishes if and only if
every training snapshot is reconstructed without error (`ΓM (ΦM (X m)) = X m`). -/
theorem autoencoderMseLoss_eq_zero_iff {M N d : ℕ} [NeZero M]
    (X : Fin M → EuclideanSpace ℝ (Fin N))
    (ΦM : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (ΓM : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) :
    autoencoderMseLoss X ΦM ΓM = 0 ↔ ∀ m : Fin M, ΓM (ΦM (X m)) = X m := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [autoencoderMseLoss_def, mul_eq_zero, or_iff_right (inv_ne_zero hM_ne),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h m ↦ ?_, fun h m _ ↦ ?_⟩
  · have hm := sq_eq_zero_iff.mp (h m (Finset.mem_univ m))
    have hrec := (sub_eq_zero.mp (norm_eq_zero.mp hm)).symm
    rwa [autoencoderRecon_apply] at hrec
  · simp [autoencoderRecon_apply, h m]

end ConvolutionalAutoencoder

/-! ### 3. Mean-Centered Proper Orthogonal Decomposition (POD) -/

section MeanCenteredPod

/-- Empirical temporal mean $\overline{\mathbf{x}} = \frac{1}{M} \sum_{m=0}^{M-1} \mathbf{x}_m$
of $M$ snapshots `X : Fin M → EuclideanSpace ℝ (Fin N)` (vanishing at $M = 0$). -/
noncomputable def snapshotMean {M N : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (M : ℝ)⁻¹ • ∑ m : Fin M, X m

/-- Definitional expansion of `snapshotMean`. -/
theorem snapshotMean_def {M N : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin N)) :
    snapshotMean X = (M : ℝ)⁻¹ • ∑ m : Fin M, X m := by rfl

@[simp, grind =]
theorem snapshotMean_zero_samples {N : ℕ} (X : Fin 0 → EuclideanSpace ℝ (Fin N)) :
    snapshotMean X = 0 := by
  simp [snapshotMean_def]

/-- Fluctuation snapshot $\mathbf{x}'_m = \mathbf{x}_m - \overline{\mathbf{x}}$ with respect to
the empirical temporal mean `snapshotMean X`. -/
noncomputable def snapshotFluctuation {M N : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin N)) (m : Fin M) : EuclideanSpace ℝ (Fin N) :=
  X m - snapshotMean X

/-- Definitional expansion of `snapshotFluctuation`. -/
theorem snapshotFluctuation_def {M N : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin N)) (m : Fin M) :
    snapshotFluctuation X m = X m - snapshotMean X := by rfl

@[simp, grind =]
theorem snapshotFluctuation_apply {M N : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin N)) (m : Fin M) :
    snapshotFluctuation X m = X m - snapshotMean X := by rfl

/-- Zero-sum centering identity: for `[NeZero M]`, the fluctuation snapshots sum to `0`. -/
@[grind =]
theorem sum_snapshotFluctuation {M N : ℕ} [NeZero M]
    (X : Fin M → EuclideanSpace ℝ (Fin N)) :
    ∑ m : Fin M, snapshotFluctuation X m = 0 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  simp only [snapshotFluctuation_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, snapshotMean_def]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hM_ne, one_smul, sub_self]

/-- POD restriction (encoder) operator
$\mathbf{y} = \mathbf{W}^\top (\mathbf{x} - \overline{\mathbf{x}})$ mapping
`x : EuclideanSpace ℝ (Fin N)` to latent coordinates `y : EuclideanSpace ℝ (Fin d)` via
`y_i = ⟪φ i, x - xBar⟫_ℝ`. -/
noncomputable def podRestrict {N d : ℕ}
    (xBar : EuclideanSpace ℝ (Fin N))
    (φ : Fin d → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ⟪φ i, x - xBar⟫_ℝ

/-- Definitional expansion of `podRestrict`. -/
theorem podRestrict_def {N d : ℕ}
    (xBar : EuclideanSpace ℝ (Fin N))
    (φ : Fin d → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    podRestrict xBar φ x = WithLp.toLp 2 (fun i ↦ ⟪φ i, x - xBar⟫_ℝ) := by rfl

@[simp, grind =]
theorem podRestrict_apply {N d : ℕ}
    (xBar : EuclideanSpace ℝ (Fin N))
    (φ : Fin d → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin d) :
    podRestrict xBar φ x i = ⟪φ i, x - xBar⟫_ℝ := by rfl

@[simp, grind =]
theorem podRestrict_self {N d : ℕ}
    (xBar : EuclideanSpace ℝ (Fin N))
    (φ : Fin d → EuclideanSpace ℝ (Fin N)) :
    podRestrict xBar φ xBar = 0 := by
  ext i
  simp [podRestrict_apply]

/-- POD closed-form pre-image lifting (decoder) operator
$\Gamma_M(\mathbf{y}) = \overline{\mathbf{x}} + \mathbf{W}\mathbf{y} =
\overline{\mathbf{x}} + \sum_{i=0}^{d-1} y_i \boldsymbol{\varphi}_i$. -/
def podLift {N d : ℕ}
    (xBar : EuclideanSpace ℝ (Fin N))
    (φ : Fin d → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin N) :=
  xBar + ∑ i : Fin d, y i • φ i

/-- Definitional expansion of `podLift`. -/
theorem podLift_def {N d : ℕ}
    (xBar : EuclideanSpace ℝ (Fin N))
    (φ : Fin d → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin d)) :
    podLift xBar φ y = xBar + ∑ i : Fin d, y i • φ i := by rfl

@[simp, grind =]
theorem podLift_zero {N d : ℕ}
    (xBar : EuclideanSpace ℝ (Fin N))
    (φ : Fin d → EuclideanSpace ℝ (Fin N)) :
    podLift xBar φ 0 = xBar := by
  simp [podLift_def]

/-- Exact bridge connecting `podLift` composed with `podRestrict` to `ReducedOrder.podProject`:
$\Gamma_M(\Phi_M(\mathbf{x})) = \overline{\mathbf{x}} +
\Pi^d(\boldsymbol{\varphi})(\mathbf{x} - \overline{\mathbf{x}})$. -/
theorem podLift_podRestrict_eq_add_podProject {N d : ℕ}
    (xBar : EuclideanSpace ℝ (Fin N))
    (φ : Fin d → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    podLift xBar φ (podRestrict xBar φ x) = xBar + ReducedOrder.podProject φ (x - xBar) := by
  rw [podLift_def, ReducedOrder.podProject_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [podRestrict_apply, real_inner_comm]

/-- Residual identity equating `x - podLift xBar φ (podRestrict xBar φ x)` to the fluctuation
projection residual `(x - xBar) - ReducedOrder.podProject φ (x - xBar)`. -/
theorem sub_podLift_podRestrict_eq {N d : ℕ}
    (xBar : EuclideanSpace ℝ (Fin N))
    (φ : Fin d → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    x - podLift xBar φ (podRestrict xBar φ x) =
      (x - xBar) - ReducedOrder.podProject φ (x - xBar) := by
  rw [podLift_podRestrict_eq_add_podProject]
  abel

/-- Exact latent left-inverse identity: when the POD modes `φ` are orthonormal, restricting any
lifted latent coordinate `y` recovers `y` (`podRestrict xBar φ (podLift xBar φ y) = y`). -/
@[simp, grind =]
theorem podRestrict_podLift {N d : ℕ}
    (xBar : EuclideanSpace ℝ (Fin N))
    {φ : Fin d → EuclideanSpace ℝ (Fin N)} (hφ : Orthonormal ℝ φ)
    (y : EuclideanSpace ℝ (Fin d)) :
    podRestrict xBar φ (podLift xBar φ y) = y := by
  ext i
  rw [podRestrict_apply, podLift_def, add_sub_cancel_left, inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hφ.1 i, one_pow, mul_one]
  · intro j _ hji
    rw [real_inner_smul_right, hφ.2 hji.symm, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Affine subspace projection idempotence of `podLift xBar φ ∘ podRestrict xBar φ` when `φ` is
orthonormal. -/
theorem podLift_podRestrict_idem {N d : ℕ}
    (xBar : EuclideanSpace ℝ (Fin N))
    {φ : Fin d → EuclideanSpace ℝ (Fin N)} (hφ : Orthonormal ℝ φ)
    (x : EuclideanSpace ℝ (Fin N)) :
    podLift xBar φ (podRestrict xBar φ (podLift xBar φ (podRestrict xBar φ x))) =
      podLift xBar φ (podRestrict xBar φ x) := by
  rw [podRestrict_podLift xBar hφ]

/-- Pythagorean reconstruction error identity for mean-centered POD with orthonormal modes `φ`:
$\|\mathbf{x} - \Gamma_M(\Phi_M(\mathbf{x}))\|_2^2 =
\|\mathbf{x} - \overline{\mathbf{x}}\|_2^2 - \|\Phi_M(\mathbf{x})\|_2^2$. -/
theorem norm_sub_podLift_podRestrict_sq {N d : ℕ}
    (xBar : EuclideanSpace ℝ (Fin N))
    {φ : Fin d → EuclideanSpace ℝ (Fin N)} (hφ : Orthonormal ℝ φ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖x - podLift xBar φ (podRestrict xBar φ x)‖ ^ 2 =
      ‖x - xBar‖ ^ 2 - ‖podRestrict xBar φ x‖ ^ 2 := by
  rw [sub_podLift_podRestrict_eq, ReducedOrder.norm_sub_podProject_sq hφ]
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, podRestrict_apply, real_inner_comm]

/-- Fluctuation Gram matrix $\mathbf{S}'^\top \mathbf{S}' \in \mathbb{R}^{M \times M}$ of the
centered snapshot fluctuations, with $(m, k)$-entry
$\langle \mathbf{x}'_m, \mathbf{x}'_k \rangle$. -/
noncomputable def fluctuationGramMatrix {M N : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun m k ↦ ⟪snapshotFluctuation X m, snapshotFluctuation X k⟫_ℝ

/-- Definitional expansion of `fluctuationGramMatrix`. -/
theorem fluctuationGramMatrix_def {M N : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin N)) :
    fluctuationGramMatrix X =
      Matrix.of fun m k ↦ ⟪snapshotFluctuation X m, snapshotFluctuation X k⟫_ℝ := by rfl

@[simp, grind =]
theorem fluctuationGramMatrix_apply {M N : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin N)) (m k : Fin M) :
    fluctuationGramMatrix X m k =
      ⟪snapshotFluctuation X m, snapshotFluctuation X k⟫_ℝ := by rfl

/-- Exact Sirovich Gram-to-correlation scaling bridge: for `[NeZero M]`,
$\mathbf{S}'^\top \mathbf{S}' = M \cdot \mathrm{snapshotCorrelationMatrix}(\mathbf{x}')$. -/
theorem fluctuationGramMatrix_eq_mul_snapshotCorrelationMatrix {M N : ℕ} [NeZero M]
    (X : Fin M → EuclideanSpace ℝ (Fin N)) (m k : Fin M) :
    fluctuationGramMatrix X m k =
      (M : ℝ) * ReducedOrder.snapshotCorrelationMatrix (snapshotFluctuation X) m k := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [fluctuationGramMatrix_apply, ReducedOrder.snapshotCorrelationMatrix_apply,
    ← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul]

/-- Unconditional existence of a sorted orthonormal Sirovich eigensystem for the fluctuation
snapshots `snapshotFluctuation X`, satisfying the unscaled Gram eigenvalue equation
`fluctuationGramMatrix X *ᵥ a j = ((M : ℝ) * σ j) • a j` when `[NeZero M]`. -/
theorem exists_fluctuationCorrelationEigenSystem {M N : ℕ} [NeZero M]
    (X : Fin M → EuclideanSpace ℝ (Fin N)) :
    ∃ (σ : Fin M → ℝ) (a : Fin M → Fin M → ℝ),
      ReducedOrder.IsCorrelationEigenSystem (snapshotFluctuation X) σ a ∧
      ∀ j : Fin M, fluctuationGramMatrix X *ᵥ a j = ((M : ℝ) * σ j) • a j := by
  obtain ⟨σ, a, heig⟩ := ReducedOrder.exists_isCorrelationEigenSystem (snapshotFluctuation X)
  refine ⟨σ, a, heig, fun j ↦ ?_⟩
  have heig' := (ReducedOrder.isCorrelationEigenSystem_def _ _ _).mp heig
  have hj := congrArg ((M : ℝ) • ·) (heig'.2.2.2 j)
  ext m
  have hm := congrFun hj m
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at hm ⊢
  rw [← mul_assoc] at hm
  rw [← hm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fluctuationGramMatrix_eq_mul_snapshotCorrelationMatrix X m k, mul_assoc]

/-- Exact tail-eigenvalue reconstruction residual over all $M$ snapshots for mean-centered POD
built from `ReducedOrder.snapshotPodBasis (snapshotFluctuation X) σ a d hd`:
$\sum_{m=0}^{M-1} \|\mathbf{x}_m - \Gamma_M(\Phi_M(\mathbf{x}_m))\|_2^2 =
M \sum_{j \ge d} \sigma_j$. -/
theorem sum_norm_sub_podLift_snapshotPodBasis_sq {M N d : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin N))
    {σ : Fin M → ℝ} {a : Fin M → Fin M → ℝ}
    (heig : ReducedOrder.IsCorrelationEigenSystem (snapshotFluctuation X) σ a)
    (hd : d ≤ M) :
    ∑ m : Fin M,
      ‖X m - podLift (snapshotMean X)
        (ReducedOrder.snapshotPodBasis (snapshotFluctuation X) σ a d hd)
        (podRestrict (snapshotMean X)
          (ReducedOrder.snapshotPodBasis (snapshotFluctuation X) σ a d hd) (X m))‖ ^ 2 =
      (M : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ d ≤ j.val), σ j := by
  simp_rw [sub_podLift_podRestrict_eq, ← snapshotFluctuation_def]
  exact ReducedOrder.sum_norm_sub_podProject_snapshotPodBasis_sq heig hd

/-- **Eckart–Young / Ky Fan best-$d$-dimensional affine reconstruction optimality of mean-centered
snapshot POD**: among all $d$-orthonormal frames `ψ : Fin d → EuclideanSpace ℝ (Fin N)` centered
at `snapshotMean X` (and arbitrary latent coordinates `Y : Fin M → EuclideanSpace ℝ (Fin d)`),
`ReducedOrder.snapshotPodBasis (snapshotFluctuation X) σ a d hd` with `podRestrict` achieves the
minimum total squared reconstruction error across the $M$ snapshots. -/
theorem sum_norm_sub_podLift_snapshotPodBasis_sq_le {M N d : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin N))
    {σ : Fin M → ℝ} {a : Fin M → Fin M → ℝ}
    (heig : ReducedOrder.IsCorrelationEigenSystem (snapshotFluctuation X) σ a)
    (hd : d ≤ M)
    {ψ : Fin d → EuclideanSpace ℝ (Fin N)} (hψ : Orthonormal ℝ ψ)
    (Y : Fin M → EuclideanSpace ℝ (Fin d)) :
    ∑ m : Fin M,
      ‖X m - podLift (snapshotMean X)
        (ReducedOrder.snapshotPodBasis (snapshotFluctuation X) σ a d hd)
        (podRestrict (snapshotMean X)
          (ReducedOrder.snapshotPodBasis (snapshotFluctuation X) σ a d hd) (X m))‖ ^ 2 ≤
      ∑ m : Fin M, ‖X m - podLift (snapshotMean X) ψ (Y m)‖ ^ 2 := by
  simp_rw [sub_podLift_podRestrict_eq, ← snapshotFluctuation_def]
  refine (ReducedOrder.sum_norm_sub_podProject_snapshotPodBasis_sq_le heig hd hψ).trans ?_
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hsub : X m - podLift (snapshotMean X) ψ (Y m) =
      snapshotFluctuation X m - ∑ i : Fin d, (Y m i) • ψ i := by
    rw [podLift_def, snapshotFluctuation_def]
    abel
  rw [hsub]
  exact ReducedOrder.norm_sub_podProject_sq_le hψ (snapshotFluctuation X m) (fun i ↦ Y m i)

end MeanCenteredPod

end Papers.arxiv_2609_24332
