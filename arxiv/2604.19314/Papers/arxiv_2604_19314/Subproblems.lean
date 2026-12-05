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

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import Papers.arxiv_2604_19314.Basic
public import Papers.arxiv_2604_19314.Convexity
public import Papers.arxiv_2604_19314.ForwardBackward

/-!
# Alternating Subproblems, Spectral Diagonalization, and Algorithm Invariants

This module formalizes the remaining subproblem characterizations, periodic Fourier-domain
diagonalization, reweighted $\ell_1$ updates, and parameter invariants of Algorithms 1–3 in
`arXiv:2604.19314v1` (Section 3, `rezatext.tex:445–863`):

- Coordinatewise weighted soft-thresholding (`weightedSoftThreshold`), its explicit
  $\mathrm{sign}(\cdot)\max(|\cdot| - \tau_i, 0)$ formula
  (`weightedSoftThreshold_apply_eq_sign_max`), and exact global optimality for both the image
  gradient subproblem `(3.4)` (`\label{tt2}`, `isMinOn_gradSubproblemObj_iff`) and the blur
  kernel gradient subproblem `(3.19)` (`\label{tt4}`, `isMinOn_kernelGradSubproblemObj_iff`).
- Exact normal-equation optimality characterization for the latent-image quadratic subproblem
  `(3.3)` (`\label{tt3}`, `isMinOn_imageQuadSubproblemObj_iff_normalEq`) and the blur-kernel
  quadratic subproblem `(3.18)` (`\label{tt5}`, `isMinOn_kernelQuadSubproblemObj_iff_normalEq`).
- Frequency-domain diagonalization of the periodic cyclic-convolution normal equations via
  `ZMod.dft` (`cyclicConv_normalEq_dft`, explaining the FFT closed-form formulas `(3.3)` and
  `(3.18)`).
- Reweighted $\ell_1$ weight updates `(3.14)` and `(3.20)`
  (`reweightedL1Weight`) and parameter feasibility invariants for Algorithms 1–3
  (`\label{alg1}`–`\label{alg3}`).

## Main declarations

- `Papers.arxiv_2604_19314.weightedSoftThreshold`
- `Papers.arxiv_2604_19314.weightedSoftThreshold_apply_eq_sign_max`
- `Papers.arxiv_2604_19314.isMinOn_gradSubproblemObj_iff`
- `Papers.arxiv_2604_19314.isMinOn_kernelGradSubproblemObj_iff`
- `Papers.arxiv_2604_19314.isMinOn_imageQuadSubproblemObj_iff_normalEq`
- `Papers.arxiv_2604_19314.isMinOn_kernelQuadSubproblemObj_iff_normalEq`
- `Papers.arxiv_2604_19314.cyclicConv_normalEq_dft`
- `Papers.arxiv_2604_19314.reweightedL1Weight`
- `Papers.arxiv_2604_19314.alg1InitAlpha_bounds`
- `Papers.arxiv_2604_19314.alg1StepSize_bounds`
- `Papers.arxiv_2604_19314.coarseToFineRegUpdate_bounds`

## Source correspondence

- Eqs. (3.2)–(3.4) (`\label{tt3}`, `rezatext.tex:465–503`)
- Eq. (3.14) and Algorithm 1 (`\label{wx}`, `rezatext.tex:696–737`)
- Eqs. (3.17)–(3.20) and Algorithm 2 (`\label{tt5}`,
  `rezatext.tex:758–834`)
- Algorithm 3 (`\label{alg3}`, `rezatext.tex:848–862`)

## Formalization Notes

- Eqs. (3.16)–(3.18) (`rezatext.tex:751, 759, 768`) write $\nu\|\boldsymbol{k}\|_2$
  without the square $^2$, whereas the FFT normal-equation denominator in `rezatext.tex:780` has
  $+\nu$ (corresponding to $\nu\|\boldsymbol{k}\|_2^2$); formalized here with
  $\nu\|\boldsymbol{k}\|_2^2$ (`kernelQuadSubproblemObj`).
- Eq. (3.19) (`rezatext.tex:790`) writes $\xi\|\boldsymbol{q} - \boldsymbol{k}\|_2^2$ omitting
  $\nabla$ on $\boldsymbol{k}$, whereas the unnumbered soft-thresholding display at
  `rezatext.tex:794–802` uses $(\nabla \boldsymbol{k})_i$; formalized here with `dk`
  representing $\nabla \boldsymbol{k}$ (`kernelGradSubproblemObj`).
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2604_19314

section WeightedSoftThresholding

variable {ι : Type*}

/-- Coordinatewise weighted soft thresholding with per-coordinate thresholds $\tau_i \in
\mathbb{R}$ (`rezatext.tex:494–502, 794–802`). -/
@[expose] noncomputable def weightedSoftThreshold (thresh : ι → ℝ)
    (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ Real.softThreshold (thresh i) (v i))

/-- Coordinate evaluation of `weightedSoftThreshold`. -/
@[simp] lemma weightedSoftThreshold_apply (thresh : ι → ℝ)
    (v : EuclideanSpace ℝ ι) (i : ι) :
    (weightedSoftThreshold thresh v) i = Real.softThreshold (thresh i) (v i) := rfl

/-- Explicit sign-and-magnitude formula
$(S_{\tau}(v))_i = \mathrm{sgn}(v_i)\max(|v_i| - \tau_i, 0)$ for $\tau_i \ge 0$
(`rezatext.tex:494–502, 794–802`). -/
theorem weightedSoftThreshold_apply_eq_sign_max {thresh : ι → ℝ}
    (hthresh : ∀ i, 0 ≤ thresh i) (v : EuclideanSpace ℝ ι) (i : ι) :
    (weightedSoftThreshold thresh v) i =
      (if 0 < v i then (1 : ℝ) else if v i < 0 then -1 else 0) * max (|v i| - thresh i) 0 := by
  rw [weightedSoftThreshold_apply]
  rcases le_or_gt |v i| (thresh i) with habs | habs
  · rw [Real.softThreshold_of_abs_le habs, max_eq_right (by linarith), mul_zero]
  · rcases lt_abs.mp habs with hpos | hneg
    · have hv_pos : 0 < v i := (hthresh i).trans_lt hpos
      rw [Real.softThreshold_of_ge (hthresh i) hpos.le,
        abs_of_pos hv_pos, max_eq_left (by linarith)]
      simp only [hv_pos, ↓reduceIte, one_mul]
    · have hv_neg : v i < 0 := by linarith [hthresh i]
      have habs_v : |v i| = -(v i) := abs_of_neg hv_neg
      rw [Real.softThreshold_of_le_neg (hthresh i) (by linarith),
        habs_v, max_eq_left (by linarith)]
      simp only [not_lt.mpr hv_neg.le, hv_neg, ↓reduceIte]
      ring

variable [Fintype ι]

/-- Objective of the image-gradient subproblem:
$\mu \|\nabla \mathbf{x} - \mathbf{g}\|_2^2 + \lambda \sum_i \omega_i |g_i|$. -/
@[expose] noncomputable def gradSubproblemObj (μ lam : ℝ) (ω : ι → ℝ)
    (dx g : EuclideanSpace ℝ ι) : ℝ :=
  μ * ‖dx - g‖ ^ 2 + lam * ∑ i : ι, ω i * |g i|

/-- Definitional unfolding lemma for `gradSubproblemObj`. -/
lemma gradSubproblemObj_def (μ lam : ℝ) (ω : ι → ℝ) (dx g : EuclideanSpace ℝ ι) :
    gradSubproblemObj μ lam ω dx g =
      μ * ‖dx - g‖ ^ 2 + lam * ∑ i : ι, ω i * |g i| := rfl

/-- Unique global optimality of weighted soft thresholding for the image-gradient subproblem:
for $\mu > 0$, $\lambda \ge 0$, and $\omega_i \ge 0$, $\mathbf{g}$ minimizes
`gradSubproblemObj μ lam ω dx` over $\mathbb{R}^\iota$ iff
$g_i = \mathrm{softThreshold}(\frac{\lambda\omega_i}{2\mu}, (\nabla\mathbf{x})_i)$. -/
theorem isMinOn_gradSubproblemObj_iff {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    {ω : ι → ℝ} (hω : ∀ i, 0 ≤ ω i) (dx g : EuclideanSpace ℝ ι) :
    IsMinOn (gradSubproblemObj μ lam ω dx) Set.univ g ↔
      g = weightedSoftThreshold (fun i ↦ lam * ω i / (2 * μ)) dx := by
  let thresh : ι → ℝ := fun i ↦ lam * ω i / (2 * μ)
  have hthresh : ∀ i, 0 ≤ thresh i := fun i ↦ by
    dsimp only [thresh]
    have := hω i
    positivity
  have hdecomp : ∀ u : EuclideanSpace ℝ ι,
      gradSubproblemObj μ lam ω dx u =
        (2 * μ) * ∑ i : ι, ((1 / 2) * (dx i - u i) ^ 2 + thresh i * |u i|) := by
    intro u
    rw [gradSubproblemObj_def, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, thresh]
    field_simp [hμ.ne']
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    ext i₀
    rw [weightedSoftThreshold_apply]
    classical
    let s₀ : ℝ := Real.softThreshold (thresh i₀) (dx i₀)
    let u' : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ if i = i₀ then s₀ else g i)
    have hle := hmin u'
    rw [hdecomp g, hdecomp u'] at hle
    have hsum_le :
        (∑ i : ι, ((1 / 2) * (dx i - g i) ^ 2 + thresh i * |g i|)) ≤
          ∑ i : ι, ((1 / 2) * (dx i - u' i) ^ 2 + thresh i * |u' i|) :=
      le_of_mul_le_mul_left hle (by positivity)
    have hsplit_g := Finset.add_sum_erase Finset.univ
      (fun i : ι ↦ (1 / 2) * (dx i - g i) ^ 2 + thresh i * |g i|) (Finset.mem_univ i₀)
    have hsplit_u := Finset.add_sum_erase Finset.univ
      (fun i : ι ↦ (1 / 2) * (dx i - u' i) ^ 2 + thresh i * |u' i|) (Finset.mem_univ i₀)
    have herase_eq :
        (∑ i ∈ Finset.univ.erase i₀, ((1 / 2) * (dx i - g i) ^ 2 + thresh i * |g i|)) =
          ∑ i ∈ Finset.univ.erase i₀, ((1 / 2) * (dx i - u' i) ^ 2 + thresh i * |u' i|) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp only [u', hne, ↓reduceIte]
    have hu'_i₀ : u' i₀ = s₀ := by simp [u']
    rw [← hsplit_g, ← hsplit_u, herase_eq, hu'_i₀] at hsum_le
    have hcoord_le :
        (1 / 2) * (dx i₀ - g i₀) ^ 2 + thresh i₀ * |g i₀| ≤
          (1 / 2) * (dx i₀ - s₀) ^ 2 + thresh i₀ * |s₀| := by linarith
    exact (Real.proximal_le_iff_eq_softThreshold (hthresh i₀) (dx i₀) (g i₀)).mp hcoord_le
  · rintro rfl u
    rw [hdecomp, hdecomp]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    rw [weightedSoftThreshold_apply]
    exact (Real.proximal_le_forall_iff_eq_softThreshold (hthresh i) (dx i)
      (Real.softThreshold (thresh i) (dx i))).mpr rfl (u i)

/-- Objective of the blur-kernel gradient subproblem:
$\eta \sum_i \varpi_i |q_i| + \xi \|\nabla \mathbf{k} - \mathbf{q}\|_2^2$. -/
@[expose] noncomputable def kernelGradSubproblemObj (η ξ : ℝ) (ϖ : ι → ℝ)
    (dk q : EuclideanSpace ℝ ι) : ℝ :=
  η * ∑ i : ι, ϖ i * |q i| + ξ * ‖dk - q‖ ^ 2

/-- Unique global optimality of weighted soft thresholding for the blur-kernel gradient
subproblem: for $\eta \ge 0$, $\xi > 0$, and $\varpi_i \ge 0$, $\mathbf{q}$ minimizes
`kernelGradSubproblemObj η ξ ϖ dk` over $\mathbb{R}^\iota$ if and only if
$q_i = \mathrm{softThreshold}(\frac{\eta\varpi_i}{2\xi}, (\nabla\mathbf{k})_i)$. -/
theorem isMinOn_kernelGradSubproblemObj_iff {η ξ : ℝ} (hη : 0 ≤ η) (hξ : 0 < ξ)
    {ϖ : ι → ℝ} (hϖ : ∀ i, 0 ≤ ϖ i) (dk q : EuclideanSpace ℝ ι) :
    IsMinOn (kernelGradSubproblemObj η ξ ϖ dk) Set.univ q ↔
      q = weightedSoftThreshold (fun i ↦ η * ϖ i / (2 * ξ)) dk := by
  have heq : kernelGradSubproblemObj η ξ ϖ dk = gradSubproblemObj ξ η ϖ dk := by
    ext u
    dsimp only [kernelGradSubproblemObj, gradSubproblemObj]
    ring
  rw [heq]
  exact isMinOn_gradSubproblemObj_iff hξ hη hϖ dk q

end WeightedSoftThresholding

section QuadraticNormalEquations

variable {r d m n : Type*} [Fintype r] [Fintype d] [Fintype m] [Fintype n]

private lemma inner_mulVec_comm {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p q ℝ) (u : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ q) :
    ⟪WithLp.toLp 2 (A *ᵥ x.ofLp), u⟫ = ⟪WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp), x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma quad_form_diff {A : Matrix n n ℝ} (hAsymm : Aᵀ = A) (b : n → ℝ)
    (x h : EuclideanSpace ℝ n) :
    ((1 / 2 : ℝ) * ⟪x + h, WithLp.toLp 2 (A *ᵥ (x + h).ofLp)⟫ -
        ⟪WithLp.toLp 2 b, x + h⟫) -
      ((1 / 2 : ℝ) * ⟪x, WithLp.toLp 2 (A *ᵥ x.ofLp)⟫ - ⟪WithLp.toLp 2 b, x⟫) =
      ⟪WithLp.toLp 2 (A *ᵥ x.ofLp - b), h⟫ +
        (1 / 2 : ℝ) * ⟪h, WithLp.toLp 2 (A *ᵥ h.ofLp)⟫ := by
  have hmul : WithLp.toLp 2 (A *ᵥ (x + h).ofLp) =
      WithLp.toLp 2 (A *ᵥ x.ofLp) + WithLp.toLp 2 (A *ᵥ h.ofLp) := by
    ext i
    simp [Matrix.mulVec_add]
  have hcross : ⟪x, WithLp.toLp 2 (A *ᵥ h.ofLp)⟫ = ⟪WithLp.toLp 2 (A *ᵥ x.ofLp), h⟫ := by
    rw [real_inner_comm, inner_mulVec_comm A x h, hAsymm]
  have hsub : ⟪WithLp.toLp 2 (A *ᵥ x.ofLp - b), h⟫ =
      ⟪WithLp.toLp 2 (A *ᵥ x.ofLp), h⟫ - ⟪WithLp.toLp 2 b, h⟫ := by
    have heq : WithLp.toLp 2 (A *ᵥ x.ofLp - b) =
        WithLp.toLp 2 (A *ᵥ x.ofLp) - WithLp.toLp 2 b := rfl
    rw [heq, inner_sub_left]
  rw [hmul, inner_add_left, inner_add_right, inner_add_right, inner_add_right, hcross, hsub,
    real_inner_comm h (WithLp.toLp 2 (A *ᵥ x.ofLp))]
  ring

private lemma isMinOn_quad_form_iff {A : Matrix n n ℝ} (hAsymm : Aᵀ = A)
    (hApsd : ∀ h : EuclideanSpace ℝ n, 0 ≤ ⟪h, WithLp.toLp 2 (A *ᵥ h.ofLp)⟫)
    (b : n → ℝ) (xStar : EuclideanSpace ℝ n) :
    IsMinOn (fun x : EuclideanSpace ℝ n ↦
        (1 / 2 : ℝ) * ⟪x, WithLp.toLp 2 (A *ᵥ x.ofLp)⟫ - ⟪WithLp.toLp 2 b, x⟫)
      Set.univ xStar ↔ A *ᵥ xStar.ofLp = b := by
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    by_contra hne
    let res : EuclideanSpace ℝ n := WithLp.toLp 2 (A *ᵥ xStar.ofLp - b)
    have hres_ne : res ≠ 0 := by
      intro h0
      apply hne
      ext i
      have hi : res i = 0 := by rw [h0]; rfl
      exact sub_eq_zero.mp hi
    have hres_sq_pos : 0 < ‖res‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hres_ne)
    let q : ℝ := ⟪res, WithLp.toLp 2 (A *ᵥ res.ofLp)⟫
    have hq_nonneg : 0 ≤ q := hApsd res
    let t : ℝ := ‖res‖ ^ 2 / (q + 1)
    have ht_pos : 0 < t := by dsimp only [t]; positivity
    have hle := hmin (xStar + (-t) • res)
    have hdiff := quad_form_diff hAsymm b xStar ((-t) • res)
    have hlin : ⟪res, (-t) • res⟫ = -t * ‖res‖ ^ 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have hquad : ⟪(-t) • res, WithLp.toLp 2 (A *ᵥ ((-t) • res).ofLp)⟫ = t ^ 2 * q := by
      have hmul_s : WithLp.toLp 2 (A *ᵥ ((-t) • res).ofLp) =
          (-t) • WithLp.toLp 2 (A *ᵥ res.ofLp) := by
        ext i
        rw [WithLp.ofLp_smul, Matrix.mulVec_smul]
        rfl
      rw [hmul_s, inner_smul_left, inner_smul_right]
      dsimp only [q]
      simp only [conj_trivial]
      ring
    rw [hlin, hquad] at hdiff
    have ht_lt : (1 / 2 : ℝ) * (t ^ 2 * q) < t * ‖res‖ ^ 2 := by
      have hmul_q : t * (q + 1) = ‖res‖ ^ 2 := div_mul_cancel₀ _ (by positivity)
      nlinarith [sq_pos_of_pos ht_pos]
    linarith
  · intro heq x
    have hx : x = xStar + (x - xStar) := by module
    rw [hx]
    have hdiff := quad_form_diff hAsymm b xStar (x - xStar)
    have hr0 : WithLp.toLp 2 (A *ᵥ xStar.ofLp - b) = 0 := by
      ext i
      simp [heq]
    rw [hr0, inner_zero_left, zero_add] at hdiff
    have hpsd := hApsd (x - xStar)
    linarith

/-- Objective of the latent-image quadratic subproblem:
$\|K\mathbf{x} - \mathbf{y}\|_2^2 + \gamma\|\mathbf{x}\|_2^2 +
\mu\|\nabla\mathbf{x} - \mathbf{g}\|_2^2 + \beta\|W\mathbf{x} - \mathbf{u}\|_2^2$. -/
@[expose] noncomputable def imageQuadSubproblemObj (γ μ β : ℝ)
    (K : Matrix r n ℝ) (y : EuclideanSpace ℝ r)
    (D : Matrix d n ℝ) (g : EuclideanSpace ℝ d)
    (W : Matrix m n ℝ) (u : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : ℝ :=
  ‖WithLp.toLp 2 (K *ᵥ x.ofLp) - y‖ ^ 2 + γ * ‖x‖ ^ 2 +
    μ * ‖WithLp.toLp 2 (D *ᵥ x.ofLp) - g‖ ^ 2 +
    β * ‖WithLp.toLp 2 (W *ᵥ x.ofLp) - u‖ ^ 2

/-- Normal-equation coefficient matrix
$K^\top K + \mu D^\top D + \beta W^\top W + \gamma I$ for the latent-image quadratic
subproblem. -/
@[expose] def imageQuadNormalMatrix [DecidableEq n] (γ μ β : ℝ)
    (K : Matrix r n ℝ) (D : Matrix d n ℝ) (W : Matrix m n ℝ) : Matrix n n ℝ :=
  Kᵀ * K + μ • (Dᵀ * D) + β • (Wᵀ * W) + γ • (1 : Matrix n n ℝ)

/-- Normal-equation right-hand side
$K^\top \mathbf{y} + \mu D^\top \mathbf{g} + \beta W^\top \mathbf{u}$ for the latent-image
quadratic subproblem. -/
@[expose] def imageQuadNormalRhs (μ β : ℝ)
    (K : Matrix r n ℝ) (y : EuclideanSpace ℝ r)
    (D : Matrix d n ℝ) (g : EuclideanSpace ℝ d)
    (W : Matrix m n ℝ) (u : EuclideanSpace ℝ m) : n → ℝ :=
  Kᵀ *ᵥ y.ofLp + μ • (Dᵀ *ᵥ g.ofLp) + β • (Wᵀ *ᵥ u.ofLp)

private lemma norm_mulVec_sub_sq_expand {p : Type*} [Fintype p]
    (A : Matrix p n ℝ) (z : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ n) :
    ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - z‖ ^ 2 =
      ⟪x, WithLp.toLp 2 ((Aᵀ * A) *ᵥ x.ofLp)⟫ -
        2 * ⟪WithLp.toLp 2 (Aᵀ *ᵥ z.ofLp), x⟫ + ‖z‖ ^ 2 := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, inner_mulVec_comm A z x]
  have hself : ⟪WithLp.toLp 2 (A *ᵥ x.ofLp), WithLp.toLp 2 (A *ᵥ x.ofLp)⟫ =
      ⟪x, WithLp.toLp 2 ((Aᵀ * A) *ᵥ x.ofLp)⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      dotProduct_comm]
  rw [hself]

private lemma norm_mulVec_sq_eq {p : Type*} [Fintype p]
    (A : Matrix p n ℝ) (x : EuclideanSpace ℝ n) :
    ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 = ⟪x, WithLp.toLp 2 ((Aᵀ * A) *ᵥ x.ofLp)⟫ := by
  have h := norm_mulVec_sub_sq_expand A 0 x
  simp only [sub_zero, norm_zero, sq, mul_zero, WithLp.ofLp_zero, Matrix.mulVec_zero,
    WithLp.toLp_zero, inner_zero_left, add_zero] at h
  simpa only [sq] using h

/-- Global optimality characterization for the latent-image quadratic subproblem: for
$\gamma \ge 0$, $\mu \ge 0$, and $\beta \ge 0$, $\mathbf{x}^*$ minimizes
`imageQuadSubproblemObj` over $\mathbb{R}^n$ if and only if it satisfies the linear normal
equation
$(K^\top K + \mu D^\top D + \beta W^\top W + \gamma I)\mathbf{x}^* =
K^\top \mathbf{y} + \mu D^\top \mathbf{g} + \beta W^\top \mathbf{u}$. -/
theorem isMinOn_imageQuadSubproblemObj_iff_normalEq [DecidableEq n] {γ μ β : ℝ}
    (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hβ : 0 ≤ β)
    (K : Matrix r n ℝ) (y : EuclideanSpace ℝ r)
    (D : Matrix d n ℝ) (g : EuclideanSpace ℝ d)
    (W : Matrix m n ℝ) (u : EuclideanSpace ℝ m)
    (xStar : EuclideanSpace ℝ n) :
    IsMinOn (imageQuadSubproblemObj γ μ β K y D g W u) Set.univ xStar ↔
      imageQuadNormalMatrix γ μ β K D W *ᵥ xStar.ofLp =
        imageQuadNormalRhs μ β K y D g W u := by
  let A : Matrix n n ℝ := imageQuadNormalMatrix γ μ β K D W
  let b : n → ℝ := imageQuadNormalRhs μ β K y D g W u
  have hAsymm : Aᵀ = A := by
    dsimp only [A, imageQuadNormalMatrix]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul, Matrix.transpose_one]
  have hAquad : ∀ h : EuclideanSpace ℝ n,
      ⟪h, WithLp.toLp 2 (A *ᵥ h.ofLp)⟫ =
        ‖WithLp.toLp 2 (K *ᵥ h.ofLp)‖ ^ 2 + μ * ‖WithLp.toLp 2 (D *ᵥ h.ofLp)‖ ^ 2 +
          β * ‖WithLp.toLp 2 (W *ᵥ h.ofLp)‖ ^ 2 + γ * ‖h‖ ^ 2 := by
    intro h
    dsimp only [A, imageQuadNormalMatrix]
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hsplit :
        WithLp.toLp 2 ((Kᵀ * K) *ᵥ h.ofLp + μ • ((Dᵀ * D) *ᵥ h.ofLp) +
            β • ((Wᵀ * W) *ᵥ h.ofLp) + γ • h.ofLp) =
          WithLp.toLp 2 ((Kᵀ * K) *ᵥ h.ofLp) +
            μ • WithLp.toLp 2 ((Dᵀ * D) *ᵥ h.ofLp) +
            β • WithLp.toLp 2 ((Wᵀ * W) *ᵥ h.ofLp) + γ • h := rfl
    rw [hsplit, inner_add_right, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_mulVec_sq_eq K h, norm_mulVec_sq_eq D h, norm_mulVec_sq_eq W h]
  have hApsd : ∀ h : EuclideanSpace ℝ n, 0 ≤ ⟪h, WithLp.toLp 2 (A *ᵥ h.ofLp)⟫ := by
    intro h
    rw [hAquad]
    positivity
  have hobj_eq : ∀ x : EuclideanSpace ℝ n,
      imageQuadSubproblemObj γ μ β K y D g W u x =
        2 * ((1 / 2 : ℝ) * ⟪x, WithLp.toLp 2 (A *ᵥ x.ofLp)⟫ - ⟪WithLp.toLp 2 b, x⟫) +
          (‖y‖ ^ 2 + μ * ‖g‖ ^ 2 + β * ‖u‖ ^ 2) := by
    intro x
    rw [imageQuadSubproblemObj, norm_mulVec_sub_sq_expand K y x,
      norm_mulVec_sub_sq_expand D g x, norm_mulVec_sub_sq_expand W u x, hAquad x,
      norm_mulVec_sq_eq K x, norm_mulVec_sq_eq D x, norm_mulVec_sq_eq W x]
    have hb_inner : ⟪WithLp.toLp 2 b, x⟫ =
        ⟪WithLp.toLp 2 (Kᵀ *ᵥ y.ofLp), x⟫ +
          μ * ⟪WithLp.toLp 2 (Dᵀ *ᵥ g.ofLp), x⟫ +
          β * ⟪WithLp.toLp 2 (Wᵀ *ᵥ u.ofLp), x⟫ := by
      have hbsplit :
          WithLp.toLp 2 b =
            WithLp.toLp 2 (Kᵀ *ᵥ y.ofLp) +
              μ • WithLp.toLp 2 (Dᵀ *ᵥ g.ofLp) +
              β • WithLp.toLp 2 (Wᵀ *ᵥ u.ofLp) := rfl
      rw [hbsplit, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
        conj_trivial, conj_trivial]
    rw [hb_inner]
    ring
  have hmin_iff :
      IsMinOn (imageQuadSubproblemObj γ μ β K y D g W u) Set.univ xStar ↔
        IsMinOn (fun x : EuclideanSpace ℝ n ↦
          (1 / 2 : ℝ) * ⟪x, WithLp.toLp 2 (A *ᵥ x.ofLp)⟫ - ⟪WithLp.toLp 2 b, x⟫)
          Set.univ xStar := by
    rw [isMinOn_univ_iff, isMinOn_univ_iff]
    refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
    · have hle := h x
      rw [hobj_eq xStar, hobj_eq x] at hle
      linarith
    · have hle := h x
      rw [hobj_eq xStar, hobj_eq x]
      linarith
  rw [hmin_iff]
  exact isMinOn_quad_form_iff hAsymm hApsd b xStar

/-- Unsplit blur-kernel deblurring objective:
$\|X \mathbf{k} - \mathbf{y}\|_2^2 + \nu \|\mathbf{k}\|_2^2 +
\eta \sum_i \varpi_i |(D_k \mathbf{k})_i|$. -/
@[expose] noncomputable def kernelBlindDeblurObj (ν η : ℝ)
    (X : Matrix r n ℝ) (y : EuclideanSpace ℝ r)
    (Dk : Matrix d n ℝ) (varpi : d → ℝ)
    (k : EuclideanSpace ℝ n) : ℝ :=
  ‖WithLp.toLp 2 (X *ᵥ k.ofLp) - y‖ ^ 2 + ν * ‖k‖ ^ 2 +
    η * ∑ i : d, varpi i * |(Dk *ᵥ k.ofLp) i|

/-- Gradient-domain blur-kernel objective:
$\|\nabla \mathbf{x} \ast \mathbf{k} - \nabla \mathbf{y}\|_2^2 + \nu \|\mathbf{k}\|_2^2 +
\eta \sum_i \varpi_i |(D_k \mathbf{k})_i|$. -/
@[expose] noncomputable def kernelGradBlindDeblurObj (ν η : ℝ)
    (Xgrad : Matrix r n ℝ) (yGrad : EuclideanSpace ℝ r)
    (Dk : Matrix d n ℝ) (varpi : d → ℝ)
    (k : EuclideanSpace ℝ n) : ℝ :=
  ‖WithLp.toLp 2 (Xgrad *ᵥ k.ofLp) - yGrad‖ ^ 2 + ν * ‖k‖ ^ 2 +
    η * ∑ i : d, varpi i * |(Dk *ᵥ k.ofLp) i|

/-- Objective of the blur-kernel quadratic subproblem:
$\|\nabla \mathbf{x} \ast \mathbf{k} - \nabla \mathbf{y}\|_2^2 + \nu \|\mathbf{k}\|_2^2 +
\xi \|\nabla \mathbf{k} - \mathbf{q}\|_2^2$. -/
@[expose] noncomputable def kernelQuadSubproblemObj (ν ξ : ℝ)
    (X : Matrix r n ℝ) (yGrad : EuclideanSpace ℝ r)
    (Dk : Matrix d n ℝ) (q : EuclideanSpace ℝ d)
    (k : EuclideanSpace ℝ n) : ℝ :=
  ‖WithLp.toLp 2 (X *ᵥ k.ofLp) - yGrad‖ ^ 2 + ν * ‖k‖ ^ 2 +
    ξ * ‖WithLp.toLp 2 (Dk *ᵥ k.ofLp) - q‖ ^ 2

/-- Global optimality characterization for the blur-kernel quadratic subproblem: for $\nu \ge 0$
and $\xi \ge 0$, $\mathbf{k}^*$ minimizes `kernelQuadSubproblemObj` over $\mathbb{R}^n$ if and
only if
$(X^\top X + \xi D_k^\top D_k + \nu I)\mathbf{k}^* = X^\top \nabla\mathbf{y} + \xi D_k^\top
\mathbf{q}$. -/
theorem isMinOn_kernelQuadSubproblemObj_iff_normalEq [DecidableEq n] {ν ξ : ℝ}
    (hν : 0 ≤ ν) (hξ : 0 ≤ ξ)
    (X : Matrix r n ℝ) (yGrad : EuclideanSpace ℝ r)
    (Dk : Matrix d n ℝ) (q : EuclideanSpace ℝ d)
    (kStar : EuclideanSpace ℝ n) :
    IsMinOn (kernelQuadSubproblemObj ν ξ X yGrad Dk q) Set.univ kStar ↔
      (Xᵀ * X + ξ • (Dkᵀ * Dk) + ν • (1 : Matrix n n ℝ)) *ᵥ kStar.ofLp =
        Xᵀ *ᵥ yGrad.ofLp + ξ • (Dkᵀ *ᵥ q.ofLp) := by
  have heq : kernelQuadSubproblemObj ν ξ X yGrad Dk q =
      imageQuadSubproblemObj ν ξ 0 X yGrad Dk q (0 : Matrix (Fin 1) n ℝ) 0 := by
    ext k
    simp [kernelQuadSubproblemObj, imageQuadSubproblemObj]
  rw [heq, isMinOn_imageQuadSubproblemObj_iff_normalEq hν hξ le_rfl]
  simp [imageQuadNormalMatrix, imageQuadNormalRhs]

/-- Fourier-domain diagonalization of the periodic cyclic-convolution latent-image normal
equation: under periodic boundary conditions on `ZMod N`, applying `ZMod.dft` turns the
cyclic-convolution normal equation into pointwise frequency-domain multiplication. -/
theorem cyclicConv_normalEq_dft {N : ℕ} [NeZero N] (γ μ β : ℝ)
    (cK cD cW y x g u : ZMod N → ℂ)
    (hnormal :
      ZMod.cyclicConv (star cK) (ZMod.cyclicConv cK x) +
        (μ : ℂ) • ZMod.cyclicConv (star cD) (ZMod.cyclicConv cD x) +
        (β : ℂ) • ZMod.cyclicConv (star cW) (ZMod.cyclicConv cW x) +
        (γ : ℂ) • x =
      ZMod.cyclicConv (star cK) y +
        (μ : ℂ) • ZMod.cyclicConv (star cD) g +
        (β : ℂ) • ZMod.cyclicConv (star cW) u)
    (ω : ZMod N) :
    (ZMod.dft (star cK) ω * ZMod.dft cK ω +
        (μ : ℂ) * (ZMod.dft (star cD) ω * ZMod.dft cD ω) +
        (β : ℂ) * (ZMod.dft (star cW) ω * ZMod.dft cW ω) + (γ : ℂ)) *
      ZMod.dft x ω =
      ZMod.dft (star cK) ω * ZMod.dft y ω +
        (μ : ℂ) * (ZMod.dft (star cD) ω * ZMod.dft g ω) +
        (β : ℂ) * (ZMod.dft (star cW) ω * ZMod.dft u ω) := by
  have hdft := congrArg (fun f ↦ ZMod.dft f ω) hnormal
  simp only [map_add, map_smul, ZMod.dft_cyclicConv_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hdft
  linear_combination hdft

/-- Unnormalized 2-D discrete Fourier transform
$\mathbf{F}(x)(\xi) = \sqrt{n_r n_c} \, (F_{n_r, n_c} x)(\xi)$ on `Fin nr × Fin nc → ℂ`,
turning 2-D circular convolution into pointwise multiplication. -/
noncomputable def dft2D (nr nc : ℕ) (x : Fin nr × Fin nc → ℂ) : Fin nr × Fin nc → ℂ :=
  fun ξ ↦ (Real.sqrt ((nr * nc : ℕ) : ℝ) : ℂ) * (Matrix.unitaryDFT2D nr nc *ᵥ x) ξ

private lemma dft2D_circConv2D {nr nc : ℕ} [NeZero nr] [NeZero nc]
    (x y : Fin nr × Fin nc → ℂ) (ξ : Fin nr × Fin nc) :
    dft2D nr nc (Matrix.circConv2D x y) ξ = dft2D nr nc x ξ * dft2D nr nc y ξ := by
  have hconv := congrFun (Matrix.unitaryDFT2D_mulVec_circConv2D x y) ξ
  dsimp only [dft2D]
  rw [hconv, Complex.real_smul]
  ring

private def reflect2DReal {nr nc : ℕ} (a : Fin nr × Fin nc → ℝ) : Fin nr × Fin nc → ℝ :=
  fun p ↦ a (-p.1, -p.2)

private lemma dft2D_reflect2D_real {nr nc : ℕ} [NeZero nr] [NeZero nc]
    (a : Fin nr × Fin nc → ℝ) (ξ : Fin nr × Fin nc) :
    dft2D nr nc (fun p ↦ (reflect2DReal a p : ℂ)) ξ =
      star (dft2D nr nc (fun p ↦ (a p : ℂ)) ξ) := by
  have hstar := Matrix.unitaryDFT2D_mulVec_star_reflect2D (fun p ↦ (a p : ℂ)) ξ
  have hfun : (fun p ↦ star (Matrix.reflect2D (fun q ↦ (a q : ℂ)) p)) =
      fun p ↦ (reflect2DReal a p : ℂ) := by
    ext p
    simp [Matrix.reflect2D_apply, reflect2DReal]
  dsimp only [dft2D]
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, ← hstar, hfun, mul_comm]

private lemma bccb2D_transpose_real {nr nc : ℕ} [NeZero nr] [NeZero nc] (a : Fin nr × Fin nc → ℝ) :
    (Matrix.bccb2D a)ᵀ = Matrix.bccb2D (reflect2DReal a) := by
  ext p q
  simp only [Matrix.transpose_apply, Matrix.bccb2D_apply, reflect2DReal]
  rw [neg_sub, neg_sub]

/-- Two-dimensional periodic BCCB Fourier-domain diagonalization of the latent-image normal
equation: for real 2-D periodic kernels $a_K, a_D, a_W$ generating BCCB operators $K, \nabla, W$,
applying the 2-D DFT $\mathbf{F}$ yields
$$\big(\overline{\mathbf{F}(a_K)}\mathbf{F}(a_K) + \mu\overline{\mathbf{F}(a_D)}\mathbf{F}(a_D) +
\beta\overline{\mathbf{F}(a_W)}\mathbf{F}(a_W) + \gamma\big)\mathbf{F}(\mathbf{x}) =
\overline{\mathbf{F}(a_K)}\mathbf{F}(\mathbf{y}) +
\mu\overline{\mathbf{F}(a_D)}\mathbf{F}(\mathbf{g}) +
\beta\overline{\mathbf{F}(a_W)}\mathbf{F}(\mathbf{u}).$$ -/
theorem bccb2D_imageNormalEq_dft2D {nr nc : ℕ} [NeZero nr] [NeZero nc]
    (γ μ β : ℝ) (aK aD aW y x g u : Fin nr × Fin nc → ℝ)
    (hnormal :
      imageQuadNormalMatrix γ μ β
        (Matrix.bccb2D aK) (Matrix.bccb2D aD) (Matrix.bccb2D aW) *ᵥ x =
      imageQuadNormalRhs μ β
        (Matrix.bccb2D aK) (WithLp.toLp 2 y)
        (Matrix.bccb2D aD) (WithLp.toLp 2 g)
        (Matrix.bccb2D aW) (WithLp.toLp 2 u))
    (ξ : Fin nr × Fin nc) :
    (star (dft2D nr nc (fun p ↦ (aK p : ℂ)) ξ) * dft2D nr nc (fun p ↦ (aK p : ℂ)) ξ +
        (μ : ℂ) * (star (dft2D nr nc (fun p ↦ (aD p : ℂ)) ξ) *
          dft2D nr nc (fun p ↦ (aD p : ℂ)) ξ) +
        (β : ℂ) * (star (dft2D nr nc (fun p ↦ (aW p : ℂ)) ξ) *
          dft2D nr nc (fun p ↦ (aW p : ℂ)) ξ) + (γ : ℂ)) *
      dft2D nr nc (fun p ↦ (x p : ℂ)) ξ =
      star (dft2D nr nc (fun p ↦ (aK p : ℂ)) ξ) * dft2D nr nc (fun p ↦ (y p : ℂ)) ξ +
        (μ : ℂ) * (star (dft2D nr nc (fun p ↦ (aD p : ℂ)) ξ) *
          dft2D nr nc (fun p ↦ (g p : ℂ)) ξ) +
        (β : ℂ) * (star (dft2D nr nc (fun p ↦ (aW p : ℂ)) ξ) *
          dft2D nr nc (fun p ↦ (u p : ℂ)) ξ) := by
  have hmul_eq : ∀ (a v : Fin nr × Fin nc → ℝ),
      ((Matrix.bccb2D a)ᵀ *ᵥ (Matrix.bccb2D a *ᵥ v)) =
        Matrix.circConv2D (reflect2DReal a) (Matrix.circConv2D a v) := by
    intro a v
    rw [bccb2D_transpose_real, Matrix.bccb2D_mulVec, Matrix.bccb2D_mulVec]
  have hmul1_eq : ∀ (a v : Fin nr × Fin nc → ℝ),
      ((Matrix.bccb2D a)ᵀ *ᵥ v) = Matrix.circConv2D (reflect2DReal a) v := by
    intro a v
    rw [bccb2D_transpose_real, Matrix.bccb2D_mulVec]
  have hreal_pt := congrFun hnormal
  have hconv_id : ∀ (b c v : Fin nr × Fin nc → ℝ) (p : Fin nr × Fin nc),
      ((Matrix.circConv2D b (Matrix.circConv2D c v) p : ℝ) : ℂ) =
        Matrix.circConv2D (fun q ↦ (b q : ℂ))
          (Matrix.circConv2D (fun q ↦ (c q : ℂ)) (fun q ↦ (v q : ℂ))) p := by
    intro b c v p
    simp [Matrix.circConv2D_apply]
  have hconv1_id : ∀ (b v : Fin nr × Fin nc → ℝ) (p : Fin nr × Fin nc),
      ((Matrix.circConv2D b v p : ℝ) : ℂ) =
        Matrix.circConv2D (fun q ↦ (b q : ℂ)) (fun q ↦ (v q : ℂ)) p := by
    intro b v p
    simp [Matrix.circConv2D_apply]
  have hcomplex :
      Matrix.circConv2D (fun q ↦ (reflect2DReal aK q : ℂ))
          (Matrix.circConv2D (fun q ↦ (aK q : ℂ)) (fun q ↦ (x q : ℂ))) +
        (μ : ℂ) • Matrix.circConv2D (fun q ↦ (reflect2DReal aD q : ℂ))
          (Matrix.circConv2D (fun q ↦ (aD q : ℂ)) (fun q ↦ (x q : ℂ))) +
        (β : ℂ) • Matrix.circConv2D (fun q ↦ (reflect2DReal aW q : ℂ))
          (Matrix.circConv2D (fun q ↦ (aW q : ℂ)) (fun q ↦ (x q : ℂ))) +
        (γ : ℂ) • (fun q ↦ (x q : ℂ)) =
      Matrix.circConv2D (fun q ↦ (reflect2DReal aK q : ℂ)) (fun q ↦ (y q : ℂ)) +
        (μ : ℂ) • Matrix.circConv2D (fun q ↦ (reflect2DReal aD q : ℂ)) (fun q ↦ (g q : ℂ)) +
        (β : ℂ) • Matrix.circConv2D (fun q ↦ (reflect2DReal aW q : ℂ)) (fun q ↦ (u q : ℂ)) := by
    ext p
    have hp := congrArg Complex.ofReal (hreal_pt p)
    dsimp only [imageQuadNormalMatrix, imageQuadNormalRhs] at hp
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      hmul_eq, hmul1_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, hconv_id, hconv1_id] at hp ⊢
    exact hp
  have hdft := congrFun (congrArg (dft2D nr nc) hcomplex) ξ
  have hlin : ∀ (c : ℂ) (f₁ f₂ : Fin nr × Fin nc → ℂ),
      dft2D nr nc (f₁ + c • f₂) ξ = dft2D nr nc f₁ ξ + c * dft2D nr nc f₂ ξ := by
    intro c f₁ f₂
    dsimp only [dft2D]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlin, hlin, hlin, hlin, hlin,
    dft2D_circConv2D, dft2D_circConv2D, dft2D_circConv2D, dft2D_circConv2D,
    dft2D_circConv2D, dft2D_circConv2D, dft2D_circConv2D, dft2D_circConv2D,
    dft2D_circConv2D,
    dft2D_reflect2D_real, dft2D_reflect2D_real, dft2D_reflect2D_real] at hdft
  linear_combination hdft

/-- Two-dimensional periodic BCCB Fourier-domain diagonalization of the blur-kernel normal
equation: for real 2-D periodic kernels $a_X$ ($\nabla \mathbf{x}$) and $d_h, d_v$
($\nabla_h, \nabla_v$), applying the 2-D DFT $\mathbf{F}$ yields
$$\big(\overline{\mathbf{F}(a_X)}\mathbf{F}(a_X) +
\xi_{\mathrm{reg}}(\overline{\mathbf{F}(d_h)}\mathbf{F}(d_h) +
\overline{\mathbf{F}(d_v)}\mathbf{F}(d_v)) + \nu\big)\mathbf{F}(\mathbf{k}) =
\overline{\mathbf{F}(a_X)}\mathbf{F}(\mathbf{y}_\nabla) +
\xi_{\mathrm{reg}}\big(\overline{\mathbf{F}(d_h)}\mathbf{F}(\mathbf{q}_h) +
\overline{\mathbf{F}(d_v)}\mathbf{F}(\mathbf{q}_v)\big).$$ -/
theorem bccb2D_kernelNormalEq_dft2D {nr nc : ℕ} [NeZero nr] [NeZero nc]
    (ν ξreg : ℝ) (aX dh dv yGrad k qh qv : Fin nr × Fin nc → ℝ)
    (hnormal :
      ((Matrix.bccb2D aX)ᵀ * Matrix.bccb2D aX +
          ξreg • ((Matrix.bccb2D dh)ᵀ * Matrix.bccb2D dh +
            (Matrix.bccb2D dv)ᵀ * Matrix.bccb2D dv) +
          ν • (1 : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) ℝ)) *ᵥ k =
        (Matrix.bccb2D aX)ᵀ *ᵥ yGrad +
          ξreg • ((Matrix.bccb2D dh)ᵀ *ᵥ qh + (Matrix.bccb2D dv)ᵀ *ᵥ qv))
    (ξ : Fin nr × Fin nc) :
    (star (dft2D nr nc (fun p ↦ (aX p : ℂ)) ξ) * dft2D nr nc (fun p ↦ (aX p : ℂ)) ξ +
        (ξreg : ℂ) *
          (star (dft2D nr nc (fun p ↦ (dh p : ℂ)) ξ) * dft2D nr nc (fun p ↦ (dh p : ℂ)) ξ +
            star (dft2D nr nc (fun p ↦ (dv p : ℂ)) ξ) * dft2D nr nc (fun p ↦ (dv p : ℂ)) ξ) +
        (ν : ℂ)) *
      dft2D nr nc (fun p ↦ (k p : ℂ)) ξ =
      star (dft2D nr nc (fun p ↦ (aX p : ℂ)) ξ) * dft2D nr nc (fun p ↦ (yGrad p : ℂ)) ξ +
        (ξreg : ℂ) *
          (star (dft2D nr nc (fun p ↦ (dh p : ℂ)) ξ) * dft2D nr nc (fun p ↦ (qh p : ℂ)) ξ +
            star (dft2D nr nc (fun p ↦ (dv p : ℂ)) ξ) * dft2D nr nc (fun p ↦ (qv p : ℂ)) ξ) := by
  have hmul_eq : ∀ (a v : Fin nr × Fin nc → ℝ),
      ((Matrix.bccb2D a)ᵀ *ᵥ (Matrix.bccb2D a *ᵥ v)) =
        Matrix.circConv2D (reflect2DReal a) (Matrix.circConv2D a v) := by
    intro a v
    rw [bccb2D_transpose_real, Matrix.bccb2D_mulVec, Matrix.bccb2D_mulVec]
  have hmul1_eq : ∀ (a v : Fin nr × Fin nc → ℝ),
      ((Matrix.bccb2D a)ᵀ *ᵥ v) = Matrix.circConv2D (reflect2DReal a) v := by
    intro a v
    rw [bccb2D_transpose_real, Matrix.bccb2D_mulVec]
  have hreal_pt := congrFun hnormal
  have hconv_id : ∀ (b c v : Fin nr × Fin nc → ℝ) (p : Fin nr × Fin nc),
      ((Matrix.circConv2D b (Matrix.circConv2D c v) p : ℝ) : ℂ) =
        Matrix.circConv2D (fun q ↦ (b q : ℂ))
          (Matrix.circConv2D (fun q ↦ (c q : ℂ)) (fun q ↦ (v q : ℂ))) p := by
    intro b c v p
    simp [Matrix.circConv2D_apply]
  have hconv1_id : ∀ (b v : Fin nr × Fin nc → ℝ) (p : Fin nr × Fin nc),
      ((Matrix.circConv2D b v p : ℝ) : ℂ) =
        Matrix.circConv2D (fun q ↦ (b q : ℂ)) (fun q ↦ (v q : ℂ)) p := by
    intro b v p
    simp [Matrix.circConv2D_apply]
  have hcomplex :
      Matrix.circConv2D (fun q ↦ (reflect2DReal aX q : ℂ))
          (Matrix.circConv2D (fun q ↦ (aX q : ℂ)) (fun q ↦ (k q : ℂ))) +
        (ξreg : ℂ) •
          (Matrix.circConv2D (fun q ↦ (reflect2DReal dh q : ℂ))
              (Matrix.circConv2D (fun q ↦ (dh q : ℂ)) (fun q ↦ (k q : ℂ))) +
            Matrix.circConv2D (fun q ↦ (reflect2DReal dv q : ℂ))
              (Matrix.circConv2D (fun q ↦ (dv q : ℂ)) (fun q ↦ (k q : ℂ)))) +
        (ν : ℂ) • (fun q ↦ (k q : ℂ)) =
      Matrix.circConv2D (fun q ↦ (reflect2DReal aX q : ℂ)) (fun q ↦ (yGrad q : ℂ)) +
        (ξreg : ℂ) •
          (Matrix.circConv2D (fun q ↦ (reflect2DReal dh q : ℂ)) (fun q ↦ (qh q : ℂ)) +
            Matrix.circConv2D (fun q ↦ (reflect2DReal dv q : ℂ)) (fun q ↦ (qv q : ℂ))) := by
    ext p
    have hp := congrArg Complex.ofReal (hreal_pt p)
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      hmul_eq, hmul1_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, hconv_id, hconv1_id] at hp ⊢
    exact hp
  have hdft := congrFun (congrArg (dft2D nr nc) hcomplex) ξ
  have hlin : ∀ (c : ℂ) (f₁ f₂ : Fin nr × Fin nc → ℂ),
      dft2D nr nc (f₁ + c • f₂) ξ = dft2D nr nc f₁ ξ + c * dft2D nr nc f₂ ξ := by
    intro c f₁ f₂
    dsimp only [dft2D]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hlin0 : ∀ (f₁ f₂ : Fin nr × Fin nc → ℂ),
      dft2D nr nc (f₁ + f₂) ξ = dft2D nr nc f₁ ξ + dft2D nr nc f₂ ξ := by
    intro f₁ f₂
    simpa using hlin 1 f₁ f₂
  rw [hlin, hlin, hlin0, hlin, hlin0,
    dft2D_circConv2D, dft2D_circConv2D, dft2D_circConv2D, dft2D_circConv2D,
    dft2D_circConv2D, dft2D_circConv2D, dft2D_circConv2D, dft2D_circConv2D,
    dft2D_circConv2D,
    dft2D_reflect2D_real, dft2D_reflect2D_real, dft2D_reflect2D_real] at hdft
  linear_combination hdft

end QuadraticNormalEquations

section ReweightedAndAlgorithms

variable {ι : Type*}

/-- Reweighted $\ell_1$ weight update $\omega_i = \frac{1}{|g_i| + \epsilon}$. -/
@[expose] noncomputable def reweightedL1Weight (eps : ℝ)
    (g : EuclideanSpace ℝ ι) (i : ι) : ℝ :=
  1 / (|g i| + eps)

/-- Positivity and uniform upper bound $0 < \omega_i \le \epsilon^{-1}$ of `reweightedL1Weight`
when $\epsilon > 0$. -/
theorem reweightedL1Weight_bounds {eps : ℝ} (heps : 0 < eps)
    (g : EuclideanSpace ℝ ι) (i : ι) :
    0 < reweightedL1Weight eps g i ∧ reweightedL1Weight eps g i ≤ eps⁻¹ := by
  have hden : 0 < |g i| + eps := by linarith [abs_nonneg (g i)]
  refine ⟨one_div_pos.mpr hden, ?_⟩
  rw [reweightedL1Weight, one_div]
  exact inv_anti₀ heps (le_add_of_nonneg_left (abs_nonneg (g i)))

/-- Monotonicity of `reweightedL1Weight` in gradient magnitude: larger gradients receive smaller
weights. -/
theorem reweightedL1Weight_anti_abs {eps : ℝ} (heps : 0 < eps)
    (g₁ g₂ : EuclideanSpace ℝ ι) (i : ι) (hle : |g₁ i| ≤ |g₂ i|) :
    reweightedL1Weight eps g₂ i ≤ reweightedL1Weight eps g₁ i := by
  have hden1 : 0 < |g₁ i| + eps := by linarith [abs_nonneg (g₁ i)]
  rw [reweightedL1Weight, reweightedL1Weight, one_div, one_div]
  exact inv_anti₀ hden1 (add_le_add_left hle eps)

/-- Initialized MCP concavity parameter $\alpha = \frac{2\gamma}{\lambda\sigma} - \epsilon$. -/
@[expose] noncomputable def alg1InitAlpha (γ lam σ eps : ℝ) : ℝ :=
  2 * γ / (lam * σ) - eps

/-- Inner-loop Forward–Backward Splitting step size $\tau = \frac{1}{\rho} - \epsilon$ where
$\rho = \frac{2\beta}{\lambda\sigma} + \alpha$. -/
@[expose] noncomputable def alg1StepSize (β lam σ α eps : ℝ) : ℝ :=
  1 / (2 * β / (lam * σ) + α) - eps

/-- Parameter invariant for `alg1InitAlpha`: when $0 < \epsilon < \frac{2\gamma}{\lambda\sigma}$,
the initialized $\alpha = \frac{2\gamma}{\lambda\sigma} - \epsilon$ satisfies
$0 < \alpha < \frac{2\gamma}{\lambda\sigma}$, ensuring strict strong convexity of the
latent-image objective $\Phi_\alpha$. -/
theorem alg1InitAlpha_bounds {γ lam σ eps : ℝ}
    (heps_pos : 0 < eps) (heps_lt : eps < 2 * γ / (lam * σ)) :
    0 < alg1InitAlpha γ lam σ eps ∧ alg1InitAlpha γ lam σ eps < 2 * γ / (lam * σ) := by
  dsimp only [alg1InitAlpha]
  exact ⟨sub_pos.mpr heps_lt, sub_lt_self _ heps_pos⟩

/-- Inner-loop step-size invariant for `alg1StepSize`: when $\beta > 0$, $\lambda > 0$,
$\sigma > 0$, $\alpha > 0$, and $0 < \epsilon < \frac{1}{\rho}$ with
$\rho = \frac{2\beta}{\lambda\sigma} + \alpha$, the step size $\tau = \frac{1}{\rho} - \epsilon$
satisfies $0 < \tau < \frac{1}{\rho} < \frac{2}{\rho}$. -/
theorem alg1StepSize_bounds {β lam σ α eps : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hσ : 0 < σ) (hα : 0 < α) (heps_pos : 0 < eps)
    (heps_lt : eps < 1 / (2 * β / (lam * σ) + α)) :
    let ρ : ℝ := 2 * β / (lam * σ) + α
    0 < alg1StepSize β lam σ α eps ∧
      alg1StepSize β lam σ α eps < 1 / ρ ∧
      alg1StepSize β lam σ α eps < 2 / ρ := by
  intro ρ
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  dsimp only [alg1StepSize]
  refine ⟨sub_pos.mpr heps_lt, sub_lt_self _ heps_pos, ?_⟩
  have h12 : 1 / ρ < 2 / ρ := div_lt_div_of_pos_right one_lt_two hρ
  linarith

/-- Coarse-to-fine regularization parameter update $r \mapsto \max\{r / 1.1, 10^{-4}\}$. -/
@[expose] noncomputable def coarseToFineRegUpdate (r : ℝ) : ℝ :=
  max (r / (11 / 10)) (1 / 10000)

/-- Positivity and monotone decay bounds for `coarseToFineRegUpdate`. -/
theorem coarseToFineRegUpdate_bounds (r : ℝ) :
    (1 / 10000 : ℝ) ≤ coarseToFineRegUpdate r ∧
      (1 / 10000 ≤ r → coarseToFineRegUpdate r ≤ r) := by
  dsimp only [coarseToFineRegUpdate]
  refine ⟨le_max_right _ _, fun hr ↦ ?_⟩
  exact max_le (by linarith) hr

end ReweightedAndAlgorithms

end Papers.arxiv_2604_19314
