module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Zhang, Reza Parvaz, Rui Yang,
   "Framelet-Based Blind Image Restoration with Minimax Concave Regularization",
   arXiv:2604.19314 (v1), https://arxiv.org/abs/2604.19314. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Statistics.HighDimensional.SoftThresholding
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions, Scaled Moreau Envelope, and MCP Penalty

This module formalizes the variational preliminaries and model definitions of
`arXiv:2604.19314v1` (Sections 2 and 3) on `EuclideanSpace ℝ ι`:

- Infimal convolution (`infimalConvReal`), Moreau envelope (`moreauEnvelopeReal`), and
  proximal optimality (`IsProximalPoint`) on `EuclideanSpace ℝ ι`, bridged to
  `TauCeti.infimalConv`, `TauCeti.moreauEnvelope`, and `TauCeti.proximalMap`.
- The $\ell_1$-norm (`l1Norm`), its scaled Moreau envelope $S_\alpha$ (`scaledL1Moreau`),
  and its proximal mapping (`proximalL1`), bridged directly to `EuclideanSpace.softThreshold`.
- All four parts of Proposition 2.6: closed-form proximal representation for
  $\alpha > 0$ and vanishing at $\alpha = 0$, two-sided bounds $0 \le S_\alpha(\mathbf{x}) \le
  \|\mathbf{x}\|_1$, convexity and $C^1$ continuous differentiability of $S_\alpha$ for
  $\alpha > 0$, and the exact gradient formula $\nabla S_\alpha(\mathbf{x}) = \alpha(\mathbf{x} -
  \mathrm{prox}_{\alpha^{-1}\|\cdot\|_1}(\mathbf{x}))$.
- The scalar minimax concave penalty $\phi_{\lambda,\alpha}(t) = \int_0^{|t|} (\lambda -
  |z|/\alpha)_+\,dz$ (`scalarMcp`), the vector MCP penalty $\|\mathbf{x}\|_{\mathrm{MCP}} =
  \|\mathbf{x}\|_1 - S_\alpha(\mathbf{x})$ (`mcpPenalty`), and their equivalence for
  $(\lambda, \alpha^{-1})$.
- Tight-frame matrices (`IsTightFrameMatrix`, $W^\top W = I$, bridged to
  `Matrix.IsTightFrameMatrix`), the B-spline framelet filters $h_0, h_1, h_2$, their unitary
  extension principle identity, the 3-band periodic B-spline framelet analysis matrix
  (`bsplineFrameletMatrix`), the hybrid MCP-TV prior $P(\mathbf{x})$ (`hybridPrior`), the
  latent-image objective $\Phi_\alpha(\mathbf{x})$ (`hybridDeblurObj`), and the joint blind
  deblurring objective `(3.1)` (`blindDeblurObj`).

## Main declarations

- `Papers.arxiv_2604_19314.l1Norm`
- `Papers.arxiv_2604_19314.scaledL1Moreau`
- `Papers.arxiv_2604_19314.proximalL1`
- `Papers.arxiv_2604_19314.scaledL1Moreau_pos_eq_tauCeti_moreauEnvelope`
- `Papers.arxiv_2604_19314.scaledL1Moreau_zero`
- `Papers.arxiv_2604_19314.scaledL1Moreau_pos_eq_prox`
- `Papers.arxiv_2604_19314.scaledL1Moreau_nonneg`
- `Papers.arxiv_2604_19314.scaledL1Moreau_le_l1Norm`
- `Papers.arxiv_2604_19314.convexOn_scaledL1Moreau`
- `Papers.arxiv_2604_19314.contDiff_scaledL1Moreau`
- `Papers.arxiv_2604_19314.hasGradientAt_scaledL1Moreau`
- `Papers.arxiv_2604_19314.gradient_scaledL1Moreau`
- `Papers.arxiv_2604_19314.scalarMcp`
- `Papers.arxiv_2604_19314.mcpPenalty`
- `Papers.arxiv_2604_19314.sum_scalarMcp_one_inv_eq_mcpPenalty`
- `Papers.arxiv_2604_19314.IsTightFrameMatrix`
- `Papers.arxiv_2604_19314.bsplineFrameletMatrix`
- `Papers.arxiv_2604_19314.isTightFrameMatrix_bsplineFrameletMatrix`
- `Papers.arxiv_2604_19314.hybridPrior`
- `Papers.arxiv_2604_19314.hybridDeblurObj`
- `Papers.arxiv_2604_19314.blindDeblurObj`

## Source correspondence

- Definitions 2.1–2.4 and Remark 2.5 (`rezatext.tex:229–282`)
- Proposition 2.6 (`rezatext.tex:286–327`)
- Section 2.2 (`rezatext.tex:328–351`)
- Section 3 (`rezatext.tex:352–383`)
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2604_19314

section L1AndVariational

variable {ι : Type*} [Fintype ι]

/-- Infimal convolution $(f \Box g)(\mathbf{x}) = \inf_{\mathbf{v}} \{f(\mathbf{v}) +
g(\mathbf{x} - \mathbf{v})\}$ for real-valued functions on `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def infimalConvReal (f g : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  sInf (Set.range fun v : EuclideanSpace ℝ ι ↦ f v + g (x - v))

omit [Fintype ι] in
/-- Definitional unfolding lemma for `infimalConvReal`. -/
lemma infimalConvReal_def (f g : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    infimalConvReal f g x = sInf (Set.range fun v ↦ f v + g (x - v)) := rfl

/-- The Moreau envelope $f^M = f \Box \tfrac{1}{2}\|\cdot\|_2^2$ on `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def moreauEnvelopeReal (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  infimalConvReal f (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x

/-- Definitional unfolding lemma for `moreauEnvelopeReal`. -/
lemma moreauEnvelopeReal_def (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    moreauEnvelopeReal f x = infimalConvReal f (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x := rfl

/-- Proximal optimality predicate $\mathbf{v} \in \mathrm{prox}_f(\mathbf{x}) =
\arg\min_{\mathbf{w}} \{f(\mathbf{w}) + \tfrac{1}{2}\|\mathbf{w} - \mathbf{x}\|_2^2\}$. -/
def IsProximalPoint (f : EuclideanSpace ℝ ι → ℝ)
    (x v : EuclideanSpace ℝ ι) : Prop :=
  IsMinOn (fun w ↦ f w + (1 / 2 : ℝ) * ‖w - x‖ ^ 2) Set.univ v

/-- Definitional characterization of `IsProximalPoint`. -/
lemma isProximalPoint_iff (f : EuclideanSpace ℝ ι → ℝ) (x v : EuclideanSpace ℝ ι) :
    IsProximalPoint f x v ↔
      ∀ w : EuclideanSpace ℝ ι, f v + (1 / 2 : ℝ) * ‖v - x‖ ^ 2 ≤
        f w + (1 / 2 : ℝ) * ‖w - x‖ ^ 2 := by
  simp [IsProximalPoint, IsMinOn, IsMinFilter]

/-- The $\ell_1$-norm $\|\mathbf{x}\|_1 = \sum_{i \in \iota} |x_i|$ on
`EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def l1Norm (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι, |x i|

/-- Definitional unfolding lemma for `l1Norm`. -/
lemma l1Norm_def (x : EuclideanSpace ℝ ι) :
    l1Norm x = ∑ i : ι, |x i| := rfl

/-- The $\ell_1$-norm of `0` is `0`. -/
@[simp, grind =]
lemma l1Norm_zero : l1Norm (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [l1Norm_def]

/-- The $\ell_1$-norm is invariant under negation. -/
@[simp, grind =]
lemma l1Norm_neg (x : EuclideanSpace ℝ ι) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm_def]

/-- The $\ell_1$-norm is everywhere nonnegative. -/
lemma l1Norm_nonneg (x : EuclideanSpace ℝ ι) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The $\ell_1$-norm vanishes if and only if the vector is `0`. -/
@[simp, grind =]
lemma l1Norm_eq_zero_iff (x : EuclideanSpace ℝ ι) : l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  constructor
  · intro h
    ext i
    exact abs_eq_zero.mp (h i (Finset.mem_univ i))
  · intro hx i _
    simp [hx]

/-- Absolute homogeneity of `l1Norm` under scalar multiplication. -/
lemma l1Norm_smul (c : ℝ) (x : EuclideanSpace ℝ ι) :
    l1Norm (c • x) = |c| * l1Norm x := by
  simp only [l1Norm_def, PiLp.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

/-- Triangle inequality for `l1Norm`. -/
lemma l1Norm_add_le (x y : EuclideanSpace ℝ ι) :
    l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  simp only [l1Norm_def, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)

/-- The $\ell_1$-norm is convex on `EuclideanSpace ℝ ι`. -/
theorem convexOn_l1Norm : ConvexOn ℝ Set.univ (l1Norm (ι := ι)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  calc
    l1Norm (a • x + b • y) ≤ l1Norm (a • x) + l1Norm (b • y) := l1Norm_add_le _ _
    _ = a * l1Norm x + b * l1Norm y := by
        rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]

/-! ### Scaled Moreau envelope $S_\alpha$ of the $\ell_1$-norm (Proposition 2.6) -/

/-- The proximal mapping $\mathrm{prox}_{\alpha^{-1}\|\cdot\|_1}(\mathbf{x})$ for
$\alpha > 0$, given explicitly by componentwise soft thresholding
`EuclideanSpace.softThreshold α⁻¹ x`. -/
@[expose] noncomputable def proximalL1 (α : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  EuclideanSpace.softThreshold α⁻¹ x

omit [Fintype ι] in
/-- Definitional unfolding lemma for `proximalL1`. -/
lemma proximalL1_def (α : ℝ) (x : EuclideanSpace ℝ ι) :
    proximalL1 α x = EuclideanSpace.softThreshold α⁻¹ x := rfl

/-- The scaled Moreau envelope $S_\alpha(\mathbf{x}) = \min_{\mathbf{v}} \big\{\|\mathbf{v}\|_1
+ \tfrac{\alpha}{2}\|\mathbf{x} - \mathbf{v}\|_2^2\big\}$ for $\alpha \ge 0$ (`0` for
$\alpha \le 0$, and attained at `proximalL1 α x` for $\alpha > 0$). -/
noncomputable def scaledL1Moreau (α : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  if 0 < α then
    l1Norm (proximalL1 α x) + (α / 2) * ‖x - proximalL1 α x‖ ^ 2
  else
    0

/-- Vanishing of the scaled $\ell_1$ Moreau envelope at $\alpha = 0$: $S_0(\mathbf{x}) = 0$ for all
$\mathbf{x}$. -/
@[simp, grind =]
theorem scaledL1Moreau_zero (x : EuclideanSpace ℝ ι) :
    scaledL1Moreau 0 x = 0 := by
  simp [scaledL1Moreau]

/-- Closed-form proximal representation of $S_\alpha(\mathbf{x})$ for $\alpha > 0$:
$$S_\alpha(\mathbf{x}) = \|\mathrm{prox}_{\alpha^{-1}\|\cdot\|_1}(\mathbf{x})\|_1
+ \frac{\alpha}{2}\|\mathbf{x} -
\mathrm{prox}_{\alpha^{-1}\|\cdot\|_1}(\mathbf{x})\|_2^2.$$ -/
theorem scaledL1Moreau_pos_eq_prox {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ ι) :
    scaledL1Moreau α x =
      l1Norm (proximalL1 α x) + (α / 2) * ‖x - proximalL1 α x‖ ^ 2 := by
  simp [scaledL1Moreau, hα]

/-- Strong proximal gap inequality for `proximalL1 α x` ($\alpha > 0$):
$$S_\alpha(\mathbf{x}) + \frac{\alpha}{2}\|\mathbf{v} -
\mathrm{prox}_{\alpha^{-1}\|\cdot\|_1}(\mathbf{x})\|_2^2 \le
\|\mathbf{v}\|_1 + \frac{\alpha}{2}\|\mathbf{x} - \mathbf{v}\|_2^2.$$ -/
theorem scaledL1Moreau_add_prox_dist_sq_le {α : ℝ} (hα : 0 < α)
    (x v : EuclideanSpace ℝ ι) :
    scaledL1Moreau α x + (α / 2) * ‖v - proximalL1 α x‖ ^ 2 ≤
      l1Norm v + (α / 2) * ‖x - v‖ ^ 2 := by
  have hinv : 0 ≤ α⁻¹ := inv_nonneg.mpr hα.le
  have hgap := EuclideanSpace.proximal_gap_softThreshold hinv x v
  rw [scaledL1Moreau_pos_eq_prox hα, proximalL1_def, l1Norm_def, l1Norm_def]
  have hscaled := mul_le_mul_of_nonneg_left hgap hα.le
  have hne : α ≠ 0 := hα.ne'
  calc
    (∑ i : ι, |(EuclideanSpace.softThreshold α⁻¹ x) i|) +
        α / 2 * ‖x - EuclideanSpace.softThreshold α⁻¹ x‖ ^ 2 +
        α / 2 * ‖v - EuclideanSpace.softThreshold α⁻¹ x‖ ^ 2
      = α * ((1 / 2) * ‖x - EuclideanSpace.softThreshold α⁻¹ x‖ ^ 2 +
          α⁻¹ * (∑ j : ι, |(EuclideanSpace.softThreshold α⁻¹ x) j|) +
          (1 / 2) * ‖v - EuclideanSpace.softThreshold α⁻¹ x‖ ^ 2) := by
          field_simp [hne]; ring
    _ ≤ α * ((1 / 2) * ‖x - v‖ ^ 2 + α⁻¹ * (∑ j : ι, |v j|)) := hscaled
    _ = (∑ i : ι, |v i|) + α / 2 * ‖x - v‖ ^ 2 := by
          field_simp [hne]; ring

/-- For $\alpha > 0$, `proximalL1 α x` minimizes $\mathbf{v} \mapsto \|\mathbf{v}\|_1 +
\tfrac{\alpha}{2}\|\mathbf{v} - \mathbf{x}\|_2^2$ globally. -/
theorem isMinOn_proximalL1 {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ ι) :
    IsMinOn (fun v : EuclideanSpace ℝ ι ↦ l1Norm v + (α / 2) * ‖v - x‖ ^ 2)
      Set.univ (proximalL1 α x) := by
  intro v _
  change l1Norm (proximalL1 α x) + (α / 2) * ‖proximalL1 α x - x‖ ^ 2 ≤
    l1Norm v + (α / 2) * ‖v - x‖ ^ 2
  rw [norm_sub_rev (proximalL1 α x) x, norm_sub_rev v x, ← scaledL1Moreau_pos_eq_prox hα]
  have hgap := scaledL1Moreau_add_prox_dist_sq_le hα x v
  nlinarith [sq_nonneg ‖v - proximalL1 α x‖]

/-- Upper-bound characterization of $S_\alpha(\mathbf{x})$ for $\alpha \ge 0$:
$S_\alpha(\mathbf{x}) \le \|\mathbf{v}\|_1 + \frac{\alpha}{2}\|\mathbf{x} - \mathbf{v}\|_2^2$
for all $\mathbf{v} \in \mathbb{R}^\iota$. -/
theorem scaledL1Moreau_le {α : ℝ} (hα : 0 ≤ α) (x v : EuclideanSpace ℝ ι) :
    scaledL1Moreau α x ≤ l1Norm v + (α / 2) * ‖x - v‖ ^ 2 := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · rw [scaledL1Moreau_zero]
    nlinarith [l1Norm_nonneg v, sq_nonneg ‖x - v‖]
  · have hgap := scaledL1Moreau_add_prox_dist_sq_le hpos x v
    nlinarith [sq_nonneg ‖v - proximalL1 α x‖]

/-- Infimum characterization of $S_\alpha(\mathbf{x})$ for $\alpha \ge 0$:
$c \le S_\alpha(\mathbf{x})$ if and only if $c \le \|\mathbf{v}\|_1 +
\frac{\alpha}{2}\|\mathbf{x} - \mathbf{v}\|_2^2$ for every $\mathbf{v}$. -/
theorem le_scaledL1Moreau_iff {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ ι) (c : ℝ) :
    c ≤ scaledL1Moreau α x ↔
      ∀ v : EuclideanSpace ℝ ι, c ≤ l1Norm v + (α / 2) * ‖x - v‖ ^ 2 := by
  refine ⟨fun hc v ↦ hc.trans (scaledL1Moreau_le hα x v), fun h ↦ ?_⟩
  rcases eq_or_lt_of_le hα with rfl | hpos
  · rw [scaledL1Moreau_zero]
    simpa using h 0
  · rw [scaledL1Moreau_pos_eq_prox hpos]
    exact h (proximalL1 α x)

/-- Equivalence between `scaledL1Moreau α x` and the infimal convolution
$(\|\cdot\|_1 \Box \tfrac{\alpha}{2}\|\cdot\|_2^2)(\mathbf{x})$ (`infimalConvReal`) for
$\alpha \ge 0$. -/
theorem scaledL1Moreau_eq_infimalConvReal {α : ℝ} (hα : 0 ≤ α)
    (x : EuclideanSpace ℝ ι) :
    scaledL1Moreau α x =
      infimalConvReal (l1Norm (ι := ι)) (fun z ↦ (α / 2) * ‖z‖ ^ 2) x := by
  rw [infimalConvReal_def]
  apply le_antisymm
  · refine le_csInf ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨v, hv⟩ ↦ ?_
    rw [← hv]
    exact scaledL1Moreau_le hα x v
  · rcases eq_or_lt_of_le hα with rfl | hpos
    · rw [scaledL1Moreau_zero]
      have h0 : (0 : ℝ) ∈ Set.range (fun v : EuclideanSpace ℝ ι ↦
          l1Norm v + (0 / 2) * ‖x - v‖ ^ 2) := ⟨0, by simp⟩
      exact csInf_le ⟨0, by rintro _ ⟨v, rfl⟩; nlinarith [l1Norm_nonneg v]⟩ h0
    · rw [scaledL1Moreau_pos_eq_prox hpos]
      apply csInf_le ⟨0, by rintro _ ⟨v, rfl⟩; nlinarith [l1Norm_nonneg v, sq_nonneg ‖x - v‖]⟩
      exact ⟨proximalL1 α x, rfl⟩

/-- Nonnegativity of $S_\alpha(\mathbf{x})$: $0 \le S_\alpha(\mathbf{x})$ for all
$\alpha \ge 0$. -/
theorem scaledL1Moreau_nonneg {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ ι) :
    0 ≤ scaledL1Moreau α x := by
  rw [le_scaledL1Moreau_iff hα]
  intro v
  nlinarith [l1Norm_nonneg v, sq_nonneg ‖x - v‖]

/-- Upper bound $S_\alpha(\mathbf{x}) \le \|\mathbf{x}\|_1$ for all $\alpha \ge 0$. -/
theorem scaledL1Moreau_le_l1Norm {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ ι) :
    scaledL1Moreau α x ≤ l1Norm x := by
  simpa using scaledL1Moreau_le hα x x

/-- Two-sided quadratic sandwich for $S_\alpha(\mathbf{y}) - S_\alpha(\mathbf{x})$ when
$\alpha > 0$:
$$0 \le S_\alpha(\mathbf{y}) - S_\alpha(\mathbf{x}) -
\langle \alpha(\mathbf{x} - \mathrm{prox}_{\alpha^{-1}\|\cdot\|_1}(\mathbf{x})),
\mathbf{y} - \mathbf{x}\rangle \le \frac{\alpha}{2}\|\mathbf{y} - \mathbf{x}\|_2^2.$$ -/
theorem scaledL1Moreau_sub_sandwich {α : ℝ} (hα : 0 < α)
    (x y : EuclideanSpace ℝ ι) :
    0 ≤ scaledL1Moreau α y - scaledL1Moreau α x -
        ⟪α • (x - proximalL1 α x), y - x⟫ ∧
      scaledL1Moreau α y - scaledL1Moreau α x -
        ⟪α • (x - proximalL1 α x), y - x⟫ ≤ (α / 2) * ‖y - x‖ ^ 2 := by
  set px := proximalL1 α x
  set py := proximalL1 α y
  have h1 := scaledL1Moreau_add_prox_dist_sq_le hα y px
  have h2 := scaledL1Moreau_add_prox_dist_sq_le hα x py
  rw [scaledL1Moreau_pos_eq_prox hα y] at h1
  rw [scaledL1Moreau_pos_eq_prox hα x] at h2
  have hid1 : ‖y - px‖ ^ 2 =
      ‖x - px‖ ^ 2 + 2 * ⟪x - px, y - x⟫ + ‖y - x‖ ^ 2 := by
    have heq : y - px = (x - px) + (y - x) := by abel
    rw [heq, norm_add_sq_real]
  have hid2 : ‖x - py‖ ^ 2 =
      ‖y - py‖ ^ 2 - 2 * ⟪y - py, y - x⟫ + ‖y - x‖ ^ 2 := by
    have heq : x - py = (y - py) - (y - x) := by abel
    rw [heq, norm_sub_sq_real]
  have hupper :
      scaledL1Moreau α y - scaledL1Moreau α x - ⟪α • (x - px), y - x⟫ ≤
        (α / 2) * ‖y - x‖ ^ 2 := by
    rw [scaledL1Moreau_pos_eq_prox hα y, scaledL1Moreau_pos_eq_prox hα x, real_inner_smul_left]
    have hpxpy : 0 ≤ (α / 2) * ‖px - py‖ ^ 2 := by positivity
    nlinarith [h1, hid1, hpxpy]
  have hid3 :
      ⟪y - py, y - x⟫ = ⟪x - px, y - x⟫ + ‖y - x‖ ^ 2 - ⟪py - px, y - x⟫ := by
    have heq : y - py = (x - px) + (y - x) - (py - px) := by abel
    rw [heq, inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq]
  have hid4 : 0 ≤ ‖(py - px) - (y - x)‖ ^ 2 := sq_nonneg _
  have hid5 : ‖(py - px) - (y - x)‖ ^ 2 =
      ‖py - px‖ ^ 2 - 2 * ⟪py - px, y - x⟫ + ‖y - x‖ ^ 2 := norm_sub_sq_real _ _
  have hlower :
      0 ≤ scaledL1Moreau α y - scaledL1Moreau α x - ⟪α • (x - px), y - x⟫ := by
    rw [scaledL1Moreau_pos_eq_prox hα y, scaledL1Moreau_pos_eq_prox hα x, real_inner_smul_left]
    nlinarith [h2, hid2, hid3, hid4, hid5]
  exact ⟨hlower, hupper⟩

/-- Global convexity of $S_\alpha$ on `EuclideanSpace ℝ ι` for $\alpha > 0$. -/
theorem convexOn_scaledL1Moreau {α : ℝ} (hα : 0 < α) :
    ConvexOn ℝ Set.univ (scaledL1Moreau (ι := ι) α) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have hx := (scaledL1Moreau_sub_sandwich hα z x).1
  have hy := (scaledL1Moreau_sub_sandwich hα z y).1
  set g := α • (z - proximalL1 α z)
  have hcomb :
      a * ⟪g, x - z⟫ + b * ⟪g, y - z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have hvec : a • (x - z) + b • (y - z) = 0 := by
      calc
        a • (x - z) + b • (y - z)
          = (a • x + b • y) - (a + b) • z := by module
        _ = z - (1 : ℝ) • z := by rw [hab]
        _ = 0 := by simp
    rw [hvec, inner_zero_right]
  have ha' : 0 ≤ a * scaledL1Moreau α x - a * scaledL1Moreau α z - a * ⟪g, x - z⟫ := by
    nlinarith [mul_nonneg ha hx]
  have hb' : 0 ≤ b * scaledL1Moreau α y - b * scaledL1Moreau α z - b * ⟪g, y - z⟫ := by
    nlinarith [mul_nonneg hb hy]
  rw [smul_eq_mul, smul_eq_mul]
  calc
    scaledL1Moreau α z = (a + b) * scaledL1Moreau α z := by rw [hab, one_mul]
    _ ≤ a * scaledL1Moreau α x + b * scaledL1Moreau α y := by linarith

/-- Exact `HasGradientAt` characterization of $S_\alpha$ for $\alpha > 0$:
$\nabla S_\alpha(\mathbf{x}) = \alpha(\mathbf{x} -
\mathrm{prox}_{\alpha^{-1}\|\cdot\|_1}(\mathbf{x}))$. -/
theorem hasGradientAt_scaledL1Moreau {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (scaledL1Moreau α) (α • (x - proximalL1 α x)) x := by
  rw [hasGradientAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  have hδ : 0 < c / (α / 2) := div_pos hc (half_pos hα)
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  obtain ⟨hlow, hup⟩ := scaledL1Moreau_sub_sandwich hα x y
  rw [Real.norm_eq_abs, abs_of_nonneg hlow]
  calc
    scaledL1Moreau α y - scaledL1Moreau α x - ⟪α • (x - proximalL1 α x), y - x⟫
      ≤ (α / 2) * ‖y - x‖ ^ 2 := hup
    _ = ((α / 2) * ‖y - x‖) * ‖y - x‖ := by ring
    _ ≤ c * ‖y - x‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hlt : (α / 2) * ‖y - x‖ < c := by
          have := (lt_div_iff₀' (half_pos hα)).mp hy
          linarith
        exact hlt.le

/-- Explicit `gradient` formula for $S_\alpha$ when $\alpha > 0$:
$\nabla S_\alpha(\mathbf{x}) = \alpha(\mathbf{x} -
\mathrm{prox}_{\alpha^{-1}\|\cdot\|_1}(\mathbf{x}))$. -/
theorem gradient_scaledL1Moreau {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ ι) :
    gradient (scaledL1Moreau α) x = α • (x - proximalL1 α x) :=
  (hasGradientAt_scaledL1Moreau hα x).gradient

/-- Continuous differentiability (`ContDiff ℝ 1`) of $S_\alpha$ on `EuclideanSpace ℝ ι` for
$\alpha > 0$. -/
theorem contDiff_scaledL1Moreau {α : ℝ} (hα : 0 < α) :
    ContDiff ℝ 1 (scaledL1Moreau (ι := ι) α) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasGradientAt_scaledL1Moreau hα x).differentiableAt, ?_⟩
  have hfderiv :
      fderiv ℝ (scaledL1Moreau (ι := ι) α) =
        fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)) (α • (x - proximalL1 α x)) := by
    ext x v
    rw [(hasGradientAt_scaledL1Moreau hα x).hasFDerivAt.fderiv]
  rw [hfderiv]
  have hprox_cont : Continuous (proximalL1 (ι := ι) α) :=
    EuclideanSpace.continuous_softThreshold α⁻¹
  have hvec_cont : Continuous (fun x : EuclideanSpace ℝ ι ↦ α • (x - proximalL1 α x)) :=
    (continuous_const (y := α)).smul (continuous_id.sub hprox_cont)
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).continuous.comp hvec_cont

/-! ### Minimax Concave Penalty (MCP) (Section 2.2) -/

/-- The scalar minimax concave penalty $\phi_{\lambda,\alpha}(t) = \int_0^{|t|}
\max(\lambda - |z|/\alpha, 0)\,dz$ for $\lambda > 0$ and $\alpha > 0$. -/
noncomputable def scalarMcp (lam α t : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..|t|, max (lam - |z| / α) 0

/-- Closed-form piecewise quadratic evaluation of `scalarMcp` for $\lambda > 0$ and $\alpha > 0$. -/
theorem scalarMcp_eq_of_pos {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) (t : ℝ) :
    scalarMcp lam α t =
      if |t| ≤ lam * α then lam * |t| - |t| ^ 2 / (2 * α) else lam ^ 2 * α / 2 := by
  have habs : 0 ≤ |t| := abs_nonneg t
  have h_nonneg_int :
      ∀ {b : ℝ}, 0 ≤ b → b ≤ lam * α →
        (∫ z in (0 : ℝ)..b, max (lam - |z| / α) 0) = lam * b - b ^ 2 / (2 * α) := by
    intro b hb0 hb1
    have hcongr : Set.EqOn (fun z : ℝ ↦ max (lam - |z| / α) 0)
        (fun z : ℝ ↦ lam - z / α) (Set.uIcc 0 b) := by
      intro z hz
      rw [Set.uIcc_of_le hb0] at hz
      have hz0 : 0 ≤ z := hz.1
      have hz1 : z ≤ lam * α := hz.2.trans hb1
      have hdiv : z / α ≤ lam := (div_le_iff₀ hα).mpr hz1
      dsimp only
      rw [abs_of_nonneg hz0, max_eq_left (sub_nonneg.mpr hdiv)]
    have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) b,
        HasDerivAt (fun u : ℝ ↦ lam * u - u ^ 2 / (2 * α)) (lam - z / α) z := by
      intro z _
      have hd1 : HasDerivAt (fun u : ℝ ↦ lam * u) (lam * 1) z := (hasDerivAt_id z).const_mul lam
      have hd2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / (2 * α)) ((2 * z) / (2 * α)) z := by
        simpa using ((hasDerivAt_pow 2 z).div_const (2 * α))
      have hd := hd1.sub hd2
      convert hd using 1
      field_simp [hα.ne']
    have hint : IntervalIntegrable (fun z : ℝ ↦ lam - z / α) MeasureTheory.volume 0 b :=
      (Continuous.sub continuous_const (continuous_id.div_const α)).intervalIntegrable 0 b
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_self, sub_zero]
  split_ifs with hle
  · exact h_nonneg_int habs hle
  · push Not at hle
    have hint1 : IntervalIntegrable (fun z : ℝ ↦ max (lam - |z| / α) 0)
        MeasureTheory.volume 0 (lam * α) :=
      ((continuous_const.sub (continuous_abs.div_const α)).max continuous_const).intervalIntegrable
        0 (lam * α)
    have hint2 : IntervalIntegrable (fun z : ℝ ↦ max (lam - |z| / α) 0)
        MeasureTheory.volume (lam * α) |t| :=
      ((continuous_const.sub (continuous_abs.div_const α)).max continuous_const).intervalIntegrable
        (lam * α) |t|
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hzero : (∫ z in (lam * α)..|t|, max (lam - |z| / α) 0) = 0 := by
      have hcongr : Set.EqOn (fun z : ℝ ↦ max (lam - |z| / α) 0) (fun _ ↦ (0 : ℝ))
          (Set.uIcc (lam * α) |t|) := by
        intro z hz
        rw [Set.uIcc_of_le hle.le] at hz
        have hz0 : 0 ≤ z := (mul_nonneg hlam.le hα.le).trans hz.1
        have hdiv : lam ≤ z / α := (le_div_iff₀ hα).mpr hz.1
        dsimp only
        rw [abs_of_nonneg hz0, max_eq_right (sub_nonpos.mpr hdiv)]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    rw [scalarMcp, ← hsplit, h_nonneg_int (mul_nonneg hlam.le hα.le) le_rfl, hzero, add_zero]
    field_simp [hα.ne']
    ring

/-- The vector minimax concave penalty $\|\mathbf{x}\|_{\mathrm{MCP}} = \|\mathbf{x}\|_1 -
S_\alpha(\mathbf{x})$ for $\alpha \ge 0$. -/
@[expose] noncomputable def mcpPenalty (α : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  l1Norm x - scaledL1Moreau α x

/-- Definitional unfolding lemma for `mcpPenalty`. -/
lemma mcpPenalty_def (α : ℝ) (x : EuclideanSpace ℝ ι) :
    mcpPenalty α x = l1Norm x - scaledL1Moreau α x := rfl

/-- The vector MCP penalty is everywhere nonnegative for $\alpha \ge 0$. -/
theorem mcpPenalty_nonneg {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ ι) :
    0 ≤ mcpPenalty α x :=
  sub_nonneg.mpr (scaledL1Moreau_le_l1Norm hα x)

/-- Equivalence between the separable integral MCP penalty with parameters `(1, α⁻¹)` and the
Moreau-envelope difference $\|\mathbf{x}\|_1 - S_\alpha(\mathbf{x})$ for $\alpha > 0$. -/
theorem sum_scalarMcp_one_inv_eq_mcpPenalty {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ ι) :
    (∑ i : ι, scalarMcp 1 α⁻¹ (x i)) = mcpPenalty α x := by
  have hinv : 0 < α⁻¹ := inv_pos.mpr hα
  rw [mcpPenalty_def, scaledL1Moreau_pos_eq_prox hα, l1Norm_def, l1Norm_def,
    norm_sq_eq_re_inner (𝕜 := ℝ)]
  have hinner :
      RCLike.re (inner ℝ (x - proximalL1 α x) (x - proximalL1 α x)) =
        ∑ i : ι, (x i - (proximalL1 α x) i) ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [RCLike.re_to_real, star_trivial, dotProduct, PiLp.sub_apply, sq]
  rw [hinner, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scalarMcp_eq_of_pos zero_lt_one hinv (x i), proximalL1_def,
    EuclideanSpace.softThreshold_apply, one_mul]
  rcases le_or_gt |x i| α⁻¹ with habs | habs
  · simp only [habs, ↓reduceIte]
    rw [Real.softThreshold_of_abs_le habs, abs_zero, sub_zero, zero_add, sq_abs]
    field_simp [hα.ne']
  · simp only [not_le.mpr habs, ↓reduceIte]
    rcases lt_abs.mp habs with hpos | hneg
    · have hge : α⁻¹ ≤ x i := hpos.le
      rw [Real.softThreshold_of_ge hinv.le hge, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      field_simp [hα.ne']
      ring
    · have hle : x i ≤ -α⁻¹ := by linarith
      rw [Real.softThreshold_of_le_neg hinv.le hle, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      field_simp [hα.ne']
      ring

end L1AndVariational

/-! ### Tight Frames, B-Spline Framelet Filters, and Hybrid MCP-TV Objective (Section 3) -/

section HybridModel

/-- The three-tap B-spline framelet filter $h_0 = \frac{1}{4}[1, 2, 1]$. -/
noncomputable def bsplineFilter0 : Fin 3 → ℝ :=
  ![1 / 4, 2 / 4, 1 / 4]

/-- The three-tap B-spline framelet filter $h_1 = \frac{\sqrt{2}}{4}[1, 0, -1]$. -/
noncomputable def bsplineFilter1 : Fin 3 → ℝ :=
  ![Real.sqrt 2 / 4, 0, -Real.sqrt 2 / 4]

/-- The three-tap B-spline framelet filter $h_2 = \frac{1}{4}[-1, 2, -1]$. -/
noncomputable def bsplineFilter2 : Fin 3 → ℝ :=
  ![-1 / 4, 2 / 4, -1 / 4]

/-- Tight-frame $\ell_2$ energy conservation of the B-spline framelet filters
$h_0, h_1, h_2$: $\sum_{j=0}^2 \|h_j\|_2^2 = 1$. -/
theorem bspline_framelet_sum_sq :
    (∑ j : Fin 3, bsplineFilter0 j ^ 2) +
      (∑ j : Fin 3, bsplineFilter1 j ^ 2) +
      (∑ j : Fin 3, bsplineFilter2 j ^ 2) = 1 := by
  simp only [Fin.sum_univ_three, bsplineFilter0, bsplineFilter1, bsplineFilter2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    (1 / 4 : ℝ) ^ 2 + (2 / 4) ^ 2 + (1 / 4) ^ 2 +
        ((Real.sqrt 2 / 4) ^ 2 + 0 ^ 2 + (-Real.sqrt 2 / 4) ^ 2) +
        ((-1 / 4) ^ 2 + (2 / 4) ^ 2 + (-1 / 4) ^ 2)
      = 12 / 16 + 2 * (Real.sqrt 2 ^ 2 / 16) := by ring
    _ = 1 := by rw [hsq]; norm_num

/-- Unitary Extension Principle (UEP) frequency identity for the B-spline framelet filters:
for all $\theta \in \mathbb{R}$,
$\cos^4(\theta/2) + 2\sin^2(\theta/2)\cos^2(\theta/2) + \sin^4(\theta/2) = 1$. -/
theorem bspline_framelet_uep_trig (θ : ℝ) :
    Real.cos (θ / 2) ^ 4 +
      2 * Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) ^ 2 +
      Real.sin (θ / 2) ^ 4 = 1 := by
  have h1 : Real.cos (θ / 2) ^ 4 +
      2 * Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) ^ 2 +
      Real.sin (θ / 2) ^ 4 =
      (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) ^ 2 := by ring
  rw [h1, Real.sin_sq_add_cos_sq, one_pow]

/-- A real matrix $W \in \mathbb{R}^{m \times n}$ represents a tight frame if
$W^\top W = I_n$ (`rezatext.tex:220`). -/
def IsTightFrameMatrix {m n : Type*} [Fintype m] [DecidableEq n]
    (W : Matrix m n ℝ) : Prop :=
  Wᵀ * W = 1

/-- Definitional unfolding lemma for `IsTightFrameMatrix`. -/
lemma isTightFrameMatrix_iff {m n : Type*} [Fintype m] [DecidableEq n]
    (W : Matrix m n ℝ) :
    IsTightFrameMatrix W ↔ Wᵀ * W = 1 := Iff.rfl

/-- A tight frame preserves the squared Euclidean norm:
$\|W \mathbf{x}\|_2^2 = \|\mathbf{x}\|_2^2$. -/
theorem IsTightFrameMatrix.norm_mulVec_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {W : Matrix m n ℝ} (hW : IsTightFrameMatrix W) (x : EuclideanSpace ℝ n) :
    ‖WithLp.toLp 2 (W *ᵥ x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), norm_sq_eq_re_inner (𝕜 := ℝ),
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [RCLike.re_to_real, star_trivial]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hW,
    Matrix.one_mulVec]

/-- Bridge between `scaledL1Moreau α x` ($\alpha > 0$) and the canonical extended-real Moreau–Yosida
envelope `TauCeti.moreauEnvelope` with step $\tau = \alpha^{-1}$ on `EuclideanSpace ℝ ι`. -/
theorem scaledL1Moreau_pos_eq_tauCeti_moreauEnvelope {ι : Type*} [Fintype ι] {α : ℝ}
    (hα : 0 < α) (x : EuclideanSpace ℝ ι) :
    scaledL1Moreau α x =
      TauCeti.moreauEnvelope (fun v : EuclideanSpace ℝ ι ↦ (l1Norm v : EReal))
        ⟨α⁻¹, inv_nonneg.mpr hα.le⟩ x := by
  let φ : EuclideanSpace ℝ ι → EReal := fun v ↦ (l1Norm v : EReal)
  let τ : NNReal := ⟨α⁻¹, inv_nonneg.mpr hα.le⟩
  have hτ : 0 < τ := Subtype.mk_lt_mk.mpr (inv_pos.mpr hα)
  have hφ_prop : TauCeti.IsProper φ := TauCeti.isProper_coe l1Norm
  have hφ_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2} := by
    have heq : {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2} =
        {p : EuclideanSpace ℝ ι × ℝ | p.1 ∈ (Set.univ : Set (EuclideanSpace ℝ ι)) ∧
          l1Norm p.1 ≤ p.2} := by
      ext p
      simp [φ]
    rw [heq]
    exact (convexOn_l1Norm (ι := ι)).convex_epigraph
  have hφ_lsc : LowerSemicontinuous φ := by
    have hcont : Continuous (l1Norm (ι := ι)) := by
      unfold l1Norm
      fun_prop
    exact (EReal.continuous_coe_iff.mpr hcont).lowerSemicontinuous
  have hτ_val : (τ : ℝ) = α⁻¹ := rfl
  have hprox_mem : proximalL1 α x ∈ TauCeti.moreauYosidaResolvent φ τ x := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isExactInfimalConvAt φ hτ x (proximalL1 α x),
      TauCeti.isExactInfimalConvAt_iff_forall_le]
    intro y
    have hmin : l1Norm (proximalL1 α x) + (α / 2) * ‖proximalL1 α x - x‖ ^ 2 ≤
        l1Norm y + (α / 2) * ‖y - x‖ ^ 2 :=
      isMinOn_proximalL1 hα x (Set.mem_univ y)
    have hne : α ≠ 0 := hα.ne'
    have hcoe :
        l1Norm (proximalL1 α x) + ‖x - proximalL1 α x‖ ^ 2 / (2 * (τ : ℝ)) ≤
          l1Norm y + ‖x - y‖ ^ 2 / (2 * (τ : ℝ)) := by
      have h1 : l1Norm (proximalL1 α x) + ‖x - proximalL1 α x‖ ^ 2 / (2 * (τ : ℝ)) =
          l1Norm (proximalL1 α x) + (α / 2) * ‖proximalL1 α x - x‖ ^ 2 := by
        rw [norm_sub_rev x (proximalL1 α x), hτ_val]
        field_simp [hne]
      have h2 : l1Norm y + ‖x - y‖ ^ 2 / (2 * (τ : ℝ)) =
          l1Norm y + (α / 2) * ‖y - x‖ ^ 2 := by
        rw [norm_sub_rev x y, hτ_val]
        field_simp [hne]
      linarith
    dsimp only [φ]
    exact EReal.coe_le_coe_iff.mpr hcoe
  have hprox_eq : TauCeti.proximalMap φ τ x = proximalL1 α x :=
    ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ_prop hφ_conv hφ_lsc hτ).mpr
      hprox_mem).symm
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div hφ_prop hφ_conv hφ_lsc hτ x, hprox_eq,
    scaledL1Moreau_pos_eq_prox hα, hτ_val]
  dsimp only [φ]
  rw [EReal.toReal_coe]
  have hne : α ≠ 0 := hα.ne'
  field_simp [hne]

/-- Tight-frame matrices (`IsTightFrameMatrix`, $W^\top W = I$) coincide with `1`-tight frame
matrices of `Wᵀ` in `PaperLib.Analysis.EquiangularTightFrame.Basic`. -/
theorem isTightFrameMatrix_iff_paperLib {m n : Type*} [Fintype m] [DecidableEq n]
    (W : Matrix m n ℝ) :
    IsTightFrameMatrix W ↔ Matrix.IsTightFrameMatrix Wᵀ 1 := by
  simp [isTightFrameMatrix_iff, Matrix.isTightFrameMatrix_iff,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Indexed family $(h_0, h_1, h_2)$ of the three-tap B-spline framelet filters. -/
noncomputable def bsplineFilter : Fin 3 → Fin 3 → ℝ
  | 0 => bsplineFilter0
  | 1 => bsplineFilter1
  | 2 => bsplineFilter2

private lemma bsplineFilter_orth (a c : Fin 3) :
    (∑ b : Fin 3, bsplineFilter b a * bsplineFilter b c) =
      if a = c then
        match a with
        | 0 => 1 / 4
        | 1 => 1 / 2
        | 2 => 1 / 4
      else 0 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases a <;> fin_cases c <;>
    simp [Fin.sum_univ_three, bsplineFilter, bsplineFilter0, bsplineFilter1, bsplineFilter2] <;>
    ring_nf <;> linarith

/-- The 3-band periodic B-spline tight-frame analysis matrix $W \in \mathbb{R}^{(3N) \times N}$
built from the three-tap filters $h_0, h_1, h_2$ on `ZMod N`. -/
noncomputable def bsplineFrameletMatrix (N : ℕ) : Matrix (Fin 3 × ZMod N) (ZMod N) ℝ :=
  Matrix.of fun p j ↦
    ∑ a : Fin 3, if p.2 - j = (a.1 : ZMod N) then bsplineFilter p.1 a else 0

/-- The 3-band periodic B-spline framelet matrix satisfies $W^\top W = I_N$ for every $N \ge 1$. -/
theorem isTightFrameMatrix_bsplineFrameletMatrix (N : ℕ) [NeZero N] :
    IsTightFrameMatrix (bsplineFrameletMatrix N) := by
  rw [isTightFrameMatrix_iff]
  ext j l
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, bsplineFrameletMatrix, Matrix.of_apply]
  have hshift : ∀ b : Fin 3,
      (∑ i : ZMod N,
          (∑ a : Fin 3, if i - j = (a.1 : ZMod N) then bsplineFilter b a else 0) *
          (∑ c : Fin 3, if i - l = (c.1 : ZMod N) then bsplineFilter b c else 0)) =
        ∑ a : Fin 3, bsplineFilter b a *
          (∑ c : Fin 3,
            if j + (a.1 : ZMod N) - l = (c.1 : ZMod N) then bsplineFilter b c else 0) := by
    intro b
    have hreidx := (Fintype.sum_equiv (Equiv.addLeft j)
      (fun s : ZMod N ↦
        (∑ a : Fin 3, if s = (a.1 : ZMod N) then bsplineFilter b a else 0) *
        (∑ c : Fin 3, if j + s - l = (c.1 : ZMod N) then bsplineFilter b c else 0))
      (fun i : ZMod N ↦
        (∑ a : Fin 3, if i - j = (a.1 : ZMod N) then bsplineFilter b a else 0) *
        (∑ c : Fin 3, if i - l = (c.1 : ZMod N) then bsplineFilter b c else 0))
      (fun s ↦ by simp only [Equiv.coe_addLeft, add_sub_cancel_left, add_sub_assoc])).symm
    rw [hreidx]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (a.1 : ZMod N)]
    simp
  simp_rw [hshift]
  rw [Finset.sum_comm]
  have h_orth_sum : ∀ a : Fin 3,
      (∑ b : Fin 3, bsplineFilter b a *
        (∑ c : Fin 3, if j + (a.1 : ZMod N) - l = (c.1 : ZMod N) then bsplineFilter b c else 0)) =
      if j = l then
        match a with
        | 0 => 1 / 4
        | 1 => 1 / 2
        | 2 => 1 / 4
      else 0 := by
    intro a
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    by_cases hjl : j = l
    · subst hjl
      simp only [add_sub_cancel_left, ↓reduceIte]
      have hite : ∀ c : Fin 3,
          (∑ b : Fin 3, if (a.1 : ZMod N) = (c.1 : ZMod N) then
            bsplineFilter b a * bsplineFilter b c else 0) =
            if (a.1 : ZMod N) = (c.1 : ZMod N) then
              ∑ b : Fin 3, bsplineFilter b a * bsplineFilter b c
            else 0 := fun c ↦ by by_cases h : (a.1 : ZMod N) = (c.1 : ZMod N) <;> simp [h]
      simp_rw [hite, bsplineFilter_orth]
      fin_cases a <;> simp [Fin.sum_univ_three]
    · simp only [hjl, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases h : j + (a.1 : ZMod N) - l = (c.1 : ZMod N)
      · have hac : a ≠ c := by
          rintro rfl
          apply hjl
          linear_combination h
        simp only [h, ↓reduceIte]
        simpa [hac] using bsplineFilter_orth a c
      · simp [h]
  simp_rw [h_orth_sum, Matrix.one_apply, Fin.sum_univ_three]
  split_ifs <;> norm_num

/-- The hybrid MCP-TV image prior
$$P(\mathbf{x}) := \sigma \|W\mathbf{x}\|_{\mathrm{MCP}} + \sum_i \omega_i |(\nabla \mathbf{x})_i|$$
(`rezatext.tex:355–357`), where $D$ represents the discrete gradient operator $\nabla$. -/
@[expose] noncomputable def hybridPrior {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (α σ : ℝ) (W : Matrix m n ℝ) (D : Matrix k n ℝ) (ω : k → ℝ)
    (x : EuclideanSpace ℝ n) : ℝ :=
  σ * mcpPenalty α (WithLp.toLp 2 (W *ᵥ x.ofLp)) +
    ∑ i : k, ω i * |(D *ᵥ x.ofLp) i|

/-- Definitional unfolding lemma for `hybridPrior`. -/
lemma hybridPrior_def {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (α σ : ℝ) (W : Matrix m n ℝ) (D : Matrix k n ℝ) (ω : k → ℝ)
    (x : EuclideanSpace ℝ n) :
    hybridPrior α σ W D ω x =
      σ * mcpPenalty α (WithLp.toLp 2 (W *ᵥ x.ofLp)) +
        ∑ i : k, ω i * |(D *ᵥ x.ofLp) i| := rfl

/-- The latent-image blind deblurring objective
$$\Phi_\alpha(\mathbf{x}) := \|K\mathbf{x} - \mathbf{y}\|_2^2 + \gamma\|\mathbf{x}\|_2^2 +
\lambda P(\mathbf{x})$$
(`rezatext.tex:378–383`). -/
@[expose] noncomputable def hybridDeblurObj {r m n k : Type*}
    [Fintype r] [Fintype m] [Fintype n] [Fintype k]
    (α γ lam σ : ℝ) (K : Matrix r n ℝ) (y : EuclideanSpace ℝ r)
    (W : Matrix m n ℝ) (D : Matrix k n ℝ) (ω : k → ℝ)
    (x : EuclideanSpace ℝ n) : ℝ :=
  ‖WithLp.toLp 2 (K *ᵥ x.ofLp) - y‖ ^ 2 +
    γ * ‖x‖ ^ 2 +
    lam * hybridPrior α σ W D ω x

/-- Definitional unfolding lemma for `hybridDeblurObj`. -/
lemma hybridDeblurObj_def {r m n k : Type*}
    [Fintype r] [Fintype m] [Fintype n] [Fintype k]
    (α γ lam σ : ℝ) (K : Matrix r n ℝ) (y : EuclideanSpace ℝ r)
    (W : Matrix m n ℝ) (D : Matrix k n ℝ) (ω : k → ℝ)
    (x : EuclideanSpace ℝ n) :
    hybridDeblurObj α γ lam σ K y W D ω x =
      ‖WithLp.toLp 2 (K *ᵥ x.ofLp) - y‖ ^ 2 +
        γ * ‖x‖ ^ 2 +
        lam * hybridPrior α σ W D ω x := rfl

/-- Joint blind image and blur-kernel deblurring objective:
$$\|K(\mathbf{k})\mathbf{x} - \mathbf{y}\|_2^2 + \gamma\|\mathbf{x}\|_2^2 +
\lambda P(\mathbf{x}) + \nu\|\mathbf{k}\|_2^2 + \eta\sum_j \varpi_j |(D_k \mathbf{k})_j|.$$ -/
@[expose] noncomputable def blindDeblurObj {r m n k p q : Type*}
    [Fintype r] [Fintype m] [Fintype n] [Fintype k] [Fintype p] [Fintype q]
    (α γ lam σ ν η : ℝ) (blurOp : EuclideanSpace ℝ p → Matrix r n ℝ)
    (y : EuclideanSpace ℝ r) (W : Matrix m n ℝ) (D : Matrix k n ℝ) (ω : k → ℝ)
    (Dk : Matrix q p ℝ) (varpi : q → ℝ)
    (x : EuclideanSpace ℝ n) (k : EuclideanSpace ℝ p) : ℝ :=
  hybridDeblurObj α γ lam σ (blurOp k) y W D ω x +
    ν * ‖k‖ ^ 2 +
    η * ∑ j : q, varpi j * |(Dk *ᵥ k.ofLp) j|

/-- Fixing the blur kernel $\mathbf{k}$ reduces `blindDeblurObj` to `hybridDeblurObj` up to a
constant independent of $\mathbf{x}$. -/
theorem blindDeblurObj_eq_hybridDeblurObj_add_kernel {r m n k p q : Type*}
    [Fintype r] [Fintype m] [Fintype n] [Fintype k] [Fintype p] [Fintype q]
    (α γ lam σ ν η : ℝ) (blurOp : EuclideanSpace ℝ p → Matrix r n ℝ)
    (y : EuclideanSpace ℝ r) (W : Matrix m n ℝ) (D : Matrix k n ℝ) (ω : k → ℝ)
    (Dk : Matrix q p ℝ) (varpi : q → ℝ)
    (x : EuclideanSpace ℝ n) (k : EuclideanSpace ℝ p) :
    blindDeblurObj α γ lam σ ν η blurOp y W D ω Dk varpi x k =
      hybridDeblurObj α γ lam σ (blurOp k) y W D ω x +
        (ν * ‖k‖ ^ 2 + η * ∑ j : q, varpi j * |(Dk *ᵥ k.ofLp) j|) := by
  unfold blindDeblurObj
  ring

end HybridModel

end Papers.arxiv_2604_19314
