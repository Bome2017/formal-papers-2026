module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Cheng, Yinghao Zheng, Marco
   Molinaro, Amitabh Basu, "Sample Complexity of Stochastic Optimization with Integer
   Variables", arXiv:2605.07239 (v1), https://arxiv.org/abs/2605.07239v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Preliminaries and Sample Complexity Definitions for Stochastic Optimization

Core definitions, geometric domains, sample-complexity functionals, strong-convexity / smoothness /
sub-Gaussian increment classes, and foundational domination relations for stochastic optimization
over continuous and integer-constrained domains in $\mathbb{R}^d$.

## Main declarations

- `Papers.arxiv_2605_07239.linftyBall`, `Papers.arxiv_2605_07239.l2Ball`,
  `Papers.arxiv_2605_07239.intLattice`, `Papers.arxiv_2605_07239.linftyIntSet`,
  `Papers.arxiv_2605_07239.l2IntBall`, `Papers.arxiv_2605_07239.l2IntEntropy`,
  `Papers.arxiv_2605_07239.eBoxBall`, `Papers.arxiv_2605_07239.linftyIntBall`,
  `Papers.arxiv_2605_07239.effectiveKappa`: continuous and integer-constrained $\ell_\infty$ and
  $\ell_2$ balls, the sparse integer entropy quantity $H_2(d, R)$, and the truncated condition
  parameter $\min\{\kappa, \lfloor R \rfloor^2\}$ for $R \in [1, \infty]$.
- `Papers.arxiv_2605_07239.populationLoss`, `Papers.arxiv_2605_07239.empiricalLoss`,
  `Papers.arxiv_2605_07239.anchoredLoss`: population objective $F_D$, empirical objective $F_S$,
  and origin-anchored loss $\bar{f}(\mathbf{x}; z) = f(\mathbf{x}; z) - f(\mathbf{0}; z)$.
- `Papers.arxiv_2605_07239.ucSampleComplexity`,
  `Papers.arxiv_2605_07239.anchoredUCSampleComplexity`,
  `Papers.arxiv_2605_07239.ermSampleComplexity`,
  `Papers.arxiv_2605_07239.optSampleComplexity`: sample complexities
  $m_X^{\mathrm{UC}}$, $m_X^{\mathrm{a-UC}}$, $m_X^{\mathrm{ERM}}$, and $m_X^\star$ in `ℕ∞`.
- `Papers.arxiv_2605_07239.obs_sampleComplexity`,
  `Papers.arxiv_2605_07239.ucSampleComplexity_eq_top_of_const_shifts`: domination chain
  $m_X^\star(\varepsilon, \delta; \mathfrak{D}) \le m_X^{\mathrm{ERM}}(\varepsilon, \delta;
  \mathfrak{D}) \le m_X^{\mathrm{a-UC}}(\varepsilon / 2, \delta; \mathfrak{D})$ and divergence of
  unanchored uniform convergence under constant-offset distributions.
- `Papers.arxiv_2605_07239.IsStronglyConvexSmooth`,
  `Papers.arxiv_2605_07239.HasSubgaussianIncrement`,
  `Papers.arxiv_2605_07239.scDistributionClass`: $\mu$-strongly convex and $L$-smooth objectives
  and $\sigma$-sub-Gaussian increment distribution classes
  $\mathfrak{D}_{\mu, L, \sigma}^{\mathrm{sc}}$.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2605.07239v1`):
- Section 2:
  `populationLoss`, `empiricalLoss`, `anchoredLoss`, `ucSampleComplexity`,
  `anchoredUCSampleComplexity`, `ermSampleComplexity`, `optSampleComplexity`,
  `ucSampleComplexity_eq_top_of_const_shifts`.
- Observation 2.1:
  `optSampleComplexity_le_ermSampleComplexity`,
  `ermSampleComplexity_le_anchoredUCSampleComplexity`, `obs_sampleComplexity`.
- Section 4: `l2Ball`, `l2IntBall`, `l2IntEntropy`.
- Section 5:
  `eBoxBall`, `linftyIntBall`, `effectiveKappa`, `IsStronglyConvexSmooth`,
  `HasSubgaussianIncrement`, `scDistributionClass`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_07239

/-! ### 1. Ambient Domains and Geometric Scale Quantities -/

/-- The $\ell_\infty$ closed ball $B_R^{(\infty)} = \{\mathbf{x} \in \mathbb{R}^d :
\|\mathbf{x}\|_\infty \le R\}$, represented on `Fin d → ℝ` with its canonical sup norm. -/
def linftyBall (d : ℕ) (R : ℝ) : Set (Fin d → ℝ) := Metric.closedBall 0 R

lemma linftyBall_def (d : ℕ) (R : ℝ) :
    linftyBall d R = Metric.closedBall (0 : Fin d → ℝ) R := by rfl

@[simp]
lemma mem_linftyBall_iff {d : ℕ} {R : ℝ} {x : Fin d → ℝ} :
    x ∈ linftyBall d R ↔ ‖x‖ ≤ R := by simp [linftyBall]

lemma mem_linftyBall_iff_forall_abs_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {x : Fin d → ℝ} :
    x ∈ linftyBall d R ↔ ∀ i : Fin d, |x i| ≤ R := by
  rw [mem_linftyBall_iff, pi_norm_le_iff_of_nonneg hR]; simp [Real.norm_eq_abs]

lemma zero_mem_linftyBall {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (0 : Fin d → ℝ) ∈ linftyBall d R := by simp [hR]

/-- Integer-coordinate points inside $B_R^{(\infty)} \subseteq \mathbb{R}^d$ on `Fin d → ℝ`. -/
def linftyIntSet (d : ℕ) (R : ℝ) : Set (Fin d → ℝ) :=
  linftyBall d R ∩ {x | ∀ i : Fin d, ∃ z : ℤ, x i = z}

lemma linftyIntSet_def (d : ℕ) (R : ℝ) :
    linftyIntSet d R = linftyBall d R ∩ {x | ∀ i : Fin d, ∃ z : ℤ, x i = z} := by rfl

@[simp]
lemma mem_linftyIntSet_iff {d : ℕ} {R : ℝ} {x : Fin d → ℝ} :
    x ∈ linftyIntSet d R ↔ ‖x‖ ≤ R ∧ ∀ i : Fin d, ∃ z : ℤ, x i = z := by simp [linftyIntSet]

/-- The Euclidean closed ball $B_R^{(2)} = \{\mathbf{x} \in \mathbb{R}^d : \|\mathbf{x}\|_2 \le R\}$
on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def l2Ball (d : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R

lemma l2Ball_def (d : ℕ) (R : ℝ) :
    l2Ball d R = Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by rfl

@[simp]
lemma mem_l2Ball_iff {d : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ l2Ball d R ↔ ‖x‖ ≤ R := by simp [l2Ball]

lemma zero_mem_l2Ball {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ l2Ball d R := by simp [hR]

/-- The integer lattice $\mathbb{Z}^d \subseteq \mathbb{R}^d$ inside `EuclideanSpace ℝ (Fin d)`. -/
def intLattice (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, ∃ z : ℤ, x i = z}

lemma intLattice_def (d : ℕ) :
    intLattice d = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, ∃ z : ℤ, x i = z} := by rfl

@[simp]
lemma mem_intLattice_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ intLattice d ↔ ∀ i : Fin d, ∃ z : ℤ, x i = z := by rfl

lemma zero_mem_intLattice (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ intLattice d :=
  fun _ ↦ ⟨0, by simp⟩

/-- The Euclidean integer ball $X_R^{(2)} = B_R^{(2)} \cap \mathbb{Z}^d$. -/
noncomputable def l2IntBall (d : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  l2Ball d R ∩ intLattice d

lemma l2IntBall_def (d : ℕ) (R : ℝ) :
    l2IntBall d R = l2Ball d R ∩ intLattice d := by rfl

@[simp]
lemma mem_l2IntBall_iff {d : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ l2IntBall d R ↔ ‖x‖ ≤ R ∧ ∀ i : Fin d, ∃ z : ℤ, x i = z := by
  simp [l2IntBall]

lemma l2IntBall_subset_l2Ball (d : ℕ) (R : ℝ) : l2IntBall d R ⊆ l2Ball d R :=
  inter_subset_left

lemma zero_mem_l2IntBall {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ l2IntBall d R :=
  ⟨zero_mem_l2Ball hR, zero_mem_intLattice d⟩

/-- The combinatorial entropy parameter $H_2(d, R)$ governing optimization over $X_R^{(2)}$:
$H_2(d, R) = 0$ for $R < 1$, and
$H_2(d, R) = \min\{d, \lfloor R^2 \rfloor\} \log(e d / \min\{d, \lfloor R^2 \rfloor\})$ for
$R \ge 1$. -/
noncomputable def l2IntEntropy (d : ℕ) (R : ℝ) : ℝ :=
  if R < 1 then 0
  else ((min d ⌊R ^ 2⌋₊ : ℕ) : ℝ) *
    Real.log (Real.exp 1 * (d : ℝ) / ((min d ⌊R ^ 2⌋₊ : ℕ) : ℝ))

lemma l2IntEntropy_def (d : ℕ) (R : ℝ) :
    l2IntEntropy d R =
      if R < 1 then 0
      else ((min d ⌊R ^ 2⌋₊ : ℕ) : ℝ) *
        Real.log (Real.exp 1 * (d : ℝ) / ((min d ⌊R ^ 2⌋₊ : ℕ) : ℝ)) := by rfl

@[simp]
lemma l2IntEntropy_of_lt_one {d : ℕ} {R : ℝ} (hR : R < 1) :
    l2IntEntropy d R = 0 := by
  simp [l2IntEntropy, hR]

lemma l2IntEntropy_of_one_le {d : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    l2IntEntropy d R =
      ((min d ⌊R ^ 2⌋₊ : ℕ) : ℝ) *
        Real.log (Real.exp 1 * (d : ℝ) / ((min d ⌊R ^ 2⌋₊ : ℕ) : ℝ)) := by
  simp [l2IntEntropy, not_lt.mpr hR]

lemma l2IntEntropy_eq_d_of_le_floor_sq {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 1 ≤ R)
    (hge : d ≤ ⌊R ^ 2⌋₊) : l2IntEntropy d R = d := by
  rw [l2IntEntropy_of_one_le hR, Nat.min_eq_left hge]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [mul_div_cancel_right₀ _ hd_pos.ne', Real.log_exp, mul_one]

lemma l2IntEntropy_nonneg (d : ℕ) (R : ℝ) : 0 ≤ l2IntEntropy d R := by
  by_cases hR : R < 1
  · simp [hR]
  · push Not at hR
    rw [l2IntEntropy_of_one_le hR]
    set k : ℕ := min d ⌊R ^ 2⌋₊
    by_cases hd : d = 0
    · simp [k, hd]
    · have hk_pos : 0 < k := by
        have hR2 : ((1 : ℕ) : ℝ) ≤ R ^ 2 := by push_cast; nlinarith
        have hf : 1 ≤ ⌊R ^ 2⌋₊ := Nat.le_floor hR2
        dsimp [k]; omega
      have hk_le : (k : ℝ) ≤ d := Nat.cast_le.mpr (Nat.min_le_left d ⌊R ^ 2⌋₊)
      have hdiv : 1 ≤ Real.exp 1 * (d : ℝ) / (k : ℝ) := by
        rw [one_le_div (Nat.cast_pos.mpr hk_pos)]
        have hexp : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        nlinarith
      exact mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg hdiv)

/-- The extended $\ell_\infty$ box $B_R^{(\infty)} \subseteq \mathbb{R}^d$ for $R \in [0, \infty]$
(`R : ℝ≥0∞`), with $B_\infty^{(\infty)} = \mathbb{R}^d$ when `R = ⊤`. -/
def eBoxBall (d : ℕ) (R : ℝ≥0∞) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, ENNReal.ofReal |x i| ≤ R}

lemma eBoxBall_def (d : ℕ) (R : ℝ≥0∞) :
    eBoxBall d R = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, ENNReal.ofReal |x i| ≤ R} := by rfl

@[simp]
lemma mem_eBoxBall_iff {d : ℕ} {R : ℝ≥0∞} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ eBoxBall d R ↔ ∀ i : Fin d, ENNReal.ofReal |x i| ≤ R := by rfl

@[simp]
lemma eBoxBall_top (d : ℕ) : eBoxBall d ⊤ = Set.univ := by
  ext x; simp

lemma mem_eBoxBall_ofReal_iff {d : ℕ} {r : ℝ} (hr : 0 ≤ r) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ eBoxBall d (ENNReal.ofReal r) ↔ ∀ i : Fin d, |x i| ≤ r := by
  simp [ENNReal.ofReal_le_ofReal_iff hr]

lemma zero_mem_eBoxBall (d : ℕ) (R : ℝ≥0∞) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ eBoxBall d R := by simp

/-- The integer box $X_R^{(\infty)} = B_R^{(\infty)} \cap \mathbb{Z}^d$ for $R \in [0, \infty]$,
equal to $\mathbb{Z}^d$ when `R = ⊤`. -/
def linftyIntBall (d : ℕ) (R : ℝ≥0∞) : Set (EuclideanSpace ℝ (Fin d)) :=
  eBoxBall d R ∩ intLattice d

lemma linftyIntBall_def (d : ℕ) (R : ℝ≥0∞) :
    linftyIntBall d R = eBoxBall d R ∩ intLattice d := by rfl

@[simp]
lemma mem_linftyIntBall_iff {d : ℕ} {R : ℝ≥0∞} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ linftyIntBall d R ↔
      (∀ i : Fin d, ENNReal.ofReal |x i| ≤ R) ∧ (∀ i : Fin d, ∃ z : ℤ, x i = z) := by
  simp [linftyIntBall]

@[simp]
lemma linftyIntBall_top (d : ℕ) : linftyIntBall d ⊤ = intLattice d := by simp [linftyIntBall]

lemma zero_mem_linftyIntBall (d : ℕ) (R : ℝ≥0∞) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ linftyIntBall d R :=
  ⟨zero_mem_eBoxBall d R, zero_mem_intLattice d⟩

/-- The truncated condition number $\bar{\kappa} = \min\{\kappa, \lfloor R \rfloor^2\}$ for
$R \in [1, \infty]$, equal to $\kappa$ when `R = ⊤`. -/
noncomputable def effectiveKappa (κ : ℝ) (R : ℝ≥0∞) : ℝ :=
  if R = ⊤ then κ else min κ ((⌊R.toReal⌋₊ : ℝ) ^ 2)

lemma effectiveKappa_def (κ : ℝ) (R : ℝ≥0∞) :
    effectiveKappa κ R = if R = ⊤ then κ else min κ ((⌊R.toReal⌋₊ : ℝ) ^ 2) := by rfl

@[simp]
lemma effectiveKappa_top (κ : ℝ) : effectiveKappa κ ⊤ = κ := by
  simp [effectiveKappa]

@[simp]
lemma effectiveKappa_ofReal {r : ℝ} (hr : 0 ≤ r) (κ : ℝ) :
    effectiveKappa κ (ENNReal.ofReal r) = min κ ((⌊r⌋₊ : ℝ) ^ 2) := by
  simp [effectiveKappa, ENNReal.toReal_ofReal hr]

lemma effectiveKappa_le_left (κ : ℝ) (R : ℝ≥0∞) : effectiveKappa κ R ≤ κ := by
  by_cases hR : R = ⊤ <;> simp [effectiveKappa, hR]

lemma one_le_effectiveKappa {κ : ℝ} (hκ : 1 ≤ κ) {R : ℝ≥0∞} (hR : 1 ≤ R) :
    1 ≤ effectiveKappa κ R := by
  by_cases htop : R = ⊤
  · simpa [htop] using hκ
  · simp only [effectiveKappa, htop, ↓reduceIte, le_min_iff, hκ, true_and]
    have h1 : ((1 : ℕ) : ℝ) ≤ R.toReal := by
      have := ENNReal.toReal_mono htop hR
      simpa using this
    have hf : 1 ≤ ⌊R.toReal⌋₊ := Nat.le_floor h1
    have hfr : (1 : ℝ) ≤ (⌊R.toReal⌋₊ : ℝ) := by exact_mod_cast hf
    nlinarith

/-! ### 2. Population Loss, Empirical Loss, and Sample Complexities -/

section EmpiricalAndAnchored

variable {E Z : Type*}

/-- Empirical objective $F_S(\mathbf{x}) = \frac{1}{m}\sum_{i=1}^m f(\mathbf{x}; z_i)$ on an
$m$-sample $S : \mathrm{Fin}\,m \to \mathcal{Z}$. -/
noncomputable def empiricalLoss {m : ℕ} (f : E → Z → ℝ) (S : Fin m → Z) (x : E) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, f x (S i)

lemma empiricalLoss_def {m : ℕ} (f : E → Z → ℝ) (S : Fin m → Z) (x : E) :
    empiricalLoss f S x = (m : ℝ)⁻¹ * ∑ i : Fin m, f x (S i) := by rfl

@[simp]
lemma empiricalLoss_apply {m : ℕ} (f : E → Z → ℝ) (S : Fin m → Z) (x : E) :
    empiricalLoss f S x = (m : ℝ)⁻¹ * ∑ i : Fin m, f x (S i) := by rfl

/-- Origin-anchored loss $\bar{f}(\mathbf{x}; z) = f(\mathbf{x}; z) - f(\mathbf{0}; z)$. -/
def anchoredLoss [Zero E] (f : E → Z → ℝ) (x : E) (z : Z) : ℝ :=
  f x z - f 0 z

lemma anchoredLoss_def [Zero E] (f : E → Z → ℝ) (x : E) (z : Z) :
    anchoredLoss f x z = f x z - f 0 z := by rfl

@[simp]
lemma anchoredLoss_apply [Zero E] (f : E → Z → ℝ) (x : E) (z : Z) :
    anchoredLoss f x z = f x z - f 0 z := by rfl

lemma anchoredLoss_zero_left [Zero E] (f : E → Z → ℝ) (z : Z) :
    anchoredLoss f 0 z = 0 := by simp

lemma empiricalLoss_anchoredLoss_zero [Zero E] {m : ℕ} (f : E → Z → ℝ) (S : Fin m → Z) :
    empiricalLoss (anchoredLoss f) S 0 = 0 := by simp

lemma empiricalLoss_anchoredLoss_eq [Zero E] {m : ℕ} (f : E → Z → ℝ) (S : Fin m → Z) (x : E) :
    empiricalLoss (anchoredLoss f) S x = empiricalLoss f S x - empiricalLoss f S 0 := by
  simp [Finset.sum_sub_distrib, mul_sub]

end EmpiricalAndAnchored

section SampleComplexity

variable {E Z : Type*} [MeasurableSpace Z]

/-- Population objective $F_D(\mathbf{x}) = \mathbb{E}_{z \sim D}[f(\mathbf{x}; z)]$. -/
noncomputable def populationLoss (f : E → Z → ℝ) (D : Measure Z) (x : E) : ℝ :=
  ∫ z, f x z ∂D

lemma populationLoss_def (f : E → Z → ℝ) (D : Measure Z) (x : E) :
    populationLoss f D x = ∫ z, f x z ∂D := by rfl

@[simp]
lemma populationLoss_apply (f : E → Z → ℝ) (D : Measure Z) (x : E) :
    populationLoss f D x = ∫ z, f x z ∂D := by rfl

lemma populationLoss_anchoredLoss_zero [Zero E] (f : E → Z → ℝ) (D : Measure Z) :
    populationLoss (anchoredLoss f) D 0 = 0 := by simp

lemma populationLoss_anchoredLoss_eq [Zero E] {f : E → Z → ℝ} {D : Measure Z} {x : E}
    (hx : Integrable (f x) D) (h0 : Integrable (f 0) D) :
    populationLoss (anchoredLoss f) D x = populationLoss f D x - populationLoss f D 0 :=
  integral_sub hx h0

/-- Excess population loss against every point in $X$ reduces to excess loss against any population
minimizer $\mathbf{x}_D^\star \in \arg\min_{\mathbf{x} \in X} F_D(\mathbf{x})$. -/
lemma excessLoss_le_iff_of_isMinOn {X : Set E} {f : E → Z → ℝ} {D : Measure Z} {xStar : E}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (populationLoss f D) X xStar) (a : E) (ε : ℝ) :
    (∀ x ∈ X, populationLoss f D a - populationLoss f D x ≤ ε) ↔
      populationLoss f D a - populationLoss f D xStar ≤ ε :=
  ⟨fun h ↦ h xStar hxStar, fun h _ hx ↦ (sub_le_sub_left (hmin hx) _).trans h⟩

/-- Sample size `m ≥ 1` achieves uniform convergence at accuracy `ε` and confidence `1 - δ` over
`X` and distribution family `𝔇`. -/
def IsUCSampleSize (X : Set E) (f : E → Z → ℝ) (ε δ : ℝ) (𝔇 : Set (Measure Z)) (m : ℕ) : Prop :=
  0 < m ∧ ∀ D ∈ 𝔇, 1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real
    {S : Fin m → Z | ∀ x ∈ X, |populationLoss f D x - empiricalLoss f S x| ≤ ε}

@[simp]
lemma isUCSampleSize_iff {X : Set E} {f : E → Z → ℝ} {ε δ : ℝ} {𝔇 : Set (Measure Z)} {m : ℕ} :
    IsUCSampleSize X f ε δ 𝔇 m ↔
      0 < m ∧ ∀ D ∈ 𝔇, 1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real
        {S : Fin m → Z | ∀ x ∈ X, |populationLoss f D x - empiricalLoss f S x| ≤ ε} := by rfl

/-- Uniform convergence sample complexity $m_X^{\mathrm{UC}}(\varepsilon, \delta; \mathfrak{D})$,
valued in `ℕ∞` with `⊤` when no finite sample size suffices. -/
noncomputable def ucSampleComplexity (X : Set E) (f : E → Z → ℝ) (ε δ : ℝ)
    (𝔇 : Set (Measure Z)) : ℕ∞ :=
  ⨅ (m : ℕ) (_ : IsUCSampleSize X f ε δ 𝔇 m), (m : ℕ∞)

lemma ucSampleComplexity_def (X : Set E) (f : E → Z → ℝ) (ε δ : ℝ) (𝔇 : Set (Measure Z)) :
    ucSampleComplexity X f ε δ 𝔇 = ⨅ (m : ℕ) (_ : IsUCSampleSize X f ε δ 𝔇 m), (m : ℕ∞) := by rfl

/-- Anchored uniform convergence sample complexity
$m_X^{\mathrm{a-UC}}(\varepsilon, \delta; \mathfrak{D})$, defined as uniform convergence of the
origin-anchored loss $\bar{f}(\mathbf{x}; z) = f(\mathbf{x}; z) - f(\mathbf{0}; z)$. -/
noncomputable def anchoredUCSampleComplexity [Zero E] (X : Set E) (f : E → Z → ℝ) (ε δ : ℝ)
    (𝔇 : Set (Measure Z)) : ℕ∞ :=
  ucSampleComplexity X (anchoredLoss f) ε δ 𝔇

lemma anchoredUCSampleComplexity_def [Zero E] (X : Set E) (f : E → Z → ℝ) (ε δ : ℝ)
    (𝔇 : Set (Measure Z)) :
    anchoredUCSampleComplexity X f ε δ 𝔇 = ucSampleComplexity X (anchoredLoss f) ε δ 𝔇 := by rfl

/-- A measurable proper learning rule $A_m : \mathcal{Z}^m \to X$. -/
def IsProperRule [MeasurableSpace E] (X : Set E) (m : ℕ) (A : (Fin m → Z) → E) : Prop :=
  Measurable A ∧ ∀ S, A S ∈ X

@[simp]
lemma isProperRule_iff [MeasurableSpace E] {X : Set E} {m : ℕ} {A : (Fin m → Z) → E} :
    IsProperRule X m A ↔ Measurable A ∧ ∀ S, A S ∈ X := by rfl

/-- A measurable empirical risk minimization (ERM) selector
$\hat{\mathbf{x}}_S \in \arg\min_{\mathbf{x} \in X} F_S(\mathbf{x})$. -/
def IsERMSelector [MeasurableSpace E] (X : Set E) (f : E → Z → ℝ) (m : ℕ)
    (hatX : (Fin m → Z) → E) : Prop :=
  IsProperRule X m hatX ∧ ∀ S, IsMinOn (empiricalLoss f S) X (hatX S)

@[simp]
lemma isERMSelector_iff [MeasurableSpace E] {X : Set E} {f : E → Z → ℝ} {m : ℕ}
    {hatX : (Fin m → Z) → E} :
    IsERMSelector X f m hatX ↔
      IsProperRule X m hatX ∧ ∀ S, IsMinOn (empiricalLoss f S) X (hatX S) := by rfl

/-- Sample size `m ≥ 1` achieves ERM excess loss at most `ε` with probability at least `1 - δ`
across all `D ∈ 𝔇` and every measurable ERM selector. -/
def IsERMSampleSize [MeasurableSpace E] (X : Set E) (f : E → Z → ℝ) (ε δ : ℝ)
    (𝔇 : Set (Measure Z)) (m : ℕ) : Prop :=
  0 < m ∧ (∃ hatX, IsERMSelector X f m hatX) ∧
    ∀ hatX, IsERMSelector X f m hatX → ∀ D ∈ 𝔇,
      1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real
        {S : Fin m → Z | ∀ x ∈ X, populationLoss f D (hatX S) - populationLoss f D x ≤ ε}

@[simp]
lemma isERMSampleSize_iff [MeasurableSpace E] {X : Set E} {f : E → Z → ℝ} {ε δ : ℝ}
    {𝔇 : Set (Measure Z)} {m : ℕ} :
    IsERMSampleSize X f ε δ 𝔇 m ↔
      0 < m ∧ (∃ hatX, IsERMSelector X f m hatX) ∧
        ∀ hatX, IsERMSelector X f m hatX → ∀ D ∈ 𝔇,
          1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real
            {S : Fin m → Z | ∀ x ∈ X, populationLoss f D (hatX S) - populationLoss f D x ≤ ε} := by
  rfl

/-- Empirical risk minimization sample complexity
$m_X^{\mathrm{ERM}}(\varepsilon, \delta; \mathfrak{D})$. -/
noncomputable def ermSampleComplexity [MeasurableSpace E] (X : Set E) (f : E → Z → ℝ) (ε δ : ℝ)
    (𝔇 : Set (Measure Z)) : ℕ∞ :=
  ⨅ (m : ℕ) (_ : IsERMSampleSize X f ε δ 𝔇 m), (m : ℕ∞)

lemma ermSampleComplexity_def [MeasurableSpace E] (X : Set E) (f : E → Z → ℝ) (ε δ : ℝ)
    (𝔇 : Set (Measure Z)) :
    ermSampleComplexity X f ε δ 𝔇 = ⨅ (m : ℕ) (_ : IsERMSampleSize X f ε δ 𝔇 m), (m : ℕ∞) := by rfl

/-- Sample size `m ≥ 1` admits a measurable proper learning rule achieving excess population loss
at most `ε` with probability at least `1 - δ` across all `D ∈ 𝔇`. -/
def IsOptSampleSize [MeasurableSpace E] (X : Set E) (f : E → Z → ℝ) (ε δ : ℝ)
    (𝔇 : Set (Measure Z)) (m : ℕ) : Prop :=
  0 < m ∧ ∃ A, IsProperRule X m A ∧ ∀ D ∈ 𝔇,
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real
      {S : Fin m → Z | ∀ x ∈ X, populationLoss f D (A S) - populationLoss f D x ≤ ε}

@[simp]
lemma isOptSampleSize_iff [MeasurableSpace E] {X : Set E} {f : E → Z → ℝ} {ε δ : ℝ}
    {𝔇 : Set (Measure Z)} {m : ℕ} :
    IsOptSampleSize X f ε δ 𝔇 m ↔
      0 < m ∧ ∃ A, IsProperRule X m A ∧ ∀ D ∈ 𝔇,
        1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real
          {S : Fin m → Z | ∀ x ∈ X, populationLoss f D (A S) - populationLoss f D x ≤ ε} := by rfl

/-- Optimal proper-algorithm sample complexity $m_X^\star(\varepsilon, \delta; \mathfrak{D})$. -/
noncomputable def optSampleComplexity [MeasurableSpace E] (X : Set E) (f : E → Z → ℝ) (ε δ : ℝ)
    (𝔇 : Set (Measure Z)) : ℕ∞ :=
  ⨅ (m : ℕ) (_ : IsOptSampleSize X f ε δ 𝔇 m), (m : ℕ∞)

lemma optSampleComplexity_def [MeasurableSpace E] (X : Set E) (f : E → Z → ℝ) (ε δ : ℝ)
    (𝔇 : Set (Measure Z)) :
    optSampleComplexity X f ε δ 𝔇 = ⨅ (m : ℕ) (_ : IsOptSampleSize X f ε δ 𝔇 m), (m : ℕ∞) := by rfl

/-! ### 3. Upper/Lower Bound Helpers and Monotonicity -/

lemma ucSampleComplexity_le_of_isUCSampleSize {X : Set E} {f : E → Z → ℝ} {ε δ : ℝ}
    {𝔇 : Set (Measure Z)} {m : ℕ} (hm : IsUCSampleSize X f ε δ 𝔇 m) :
    ucSampleComplexity X f ε δ 𝔇 ≤ m :=
  iInf₂_le m hm

lemma anchoredUCSampleComplexity_le_of_isUCSampleSize [Zero E] {X : Set E} {f : E → Z → ℝ}
    {ε δ : ℝ} {𝔇 : Set (Measure Z)} {m : ℕ} (hm : IsUCSampleSize X (anchoredLoss f) ε δ 𝔇 m) :
    anchoredUCSampleComplexity X f ε δ 𝔇 ≤ m :=
  iInf₂_le m hm

lemma ermSampleComplexity_le_of_isERMSampleSize [MeasurableSpace E] {X : Set E} {f : E → Z → ℝ}
    {ε δ : ℝ} {𝔇 : Set (Measure Z)} {m : ℕ} (hm : IsERMSampleSize X f ε δ 𝔇 m) :
    ermSampleComplexity X f ε δ 𝔇 ≤ m :=
  iInf₂_le m hm

lemma optSampleComplexity_le_of_isOptSampleSize [MeasurableSpace E] {X : Set E} {f : E → Z → ℝ}
    {ε δ : ℝ} {𝔇 : Set (Measure Z)} {m : ℕ} (hm : IsOptSampleSize X f ε δ 𝔇 m) :
    optSampleComplexity X f ε δ 𝔇 ≤ m :=
  iInf₂_le m hm

lemma ofReal_le_ucSampleComplexity_iff {X : Set E} {f : E → Z → ℝ} {ε δ : ℝ}
    {𝔇 : Set (Measure Z)} {B : ℝ} :
    ENNReal.ofReal B ≤ (ucSampleComplexity X f ε δ 𝔇 : ℝ≥0∞) ↔
      ∀ m : ℕ, IsUCSampleSize X f ε δ 𝔇 m → B ≤ m := by
  constructor
  · intro h m hm
    have hle : (ucSampleComplexity X f ε δ 𝔇 : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by
      exact_mod_cast ucSampleComplexity_le_of_isUCSampleSize hm
    have : ENNReal.ofReal B ≤ ENNReal.ofReal (m : ℝ) := by
      simpa using h.trans hle
    exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg m)).mp this
  · intro h
    rcases eq_top_or_lt_top (ucSampleComplexity X f ε δ 𝔇) with htop | hlt
    · simp [htop]
    · lift ucSampleComplexity X f ε δ 𝔇 to ℕ using hlt.ne with k hk
      have hk_mem : ∃ m : ℕ, IsUCSampleSize X f ε δ 𝔇 m ∧ m ≤ k := by
        by_contra! hnot
        have hge : ((k + 1 : ℕ) : ℕ∞) ≤ ucSampleComplexity X f ε δ 𝔇 :=
          le_iInf₂ fun m hm ↦ by exact_mod_cast Nat.succ_le_of_lt (hnot m hm)
        rw [← hk] at hge
        exact absurd (Nat.cast_le.mp hge) (by omega)
      obtain ⟨m, hm, hmk⟩ := hk_mem
      have hBm : B ≤ (k : ℝ) := (h m hm).trans (by exact_mod_cast hmk)
      simpa using ENNReal.ofReal_le_ofReal hBm

lemma ofReal_le_anchoredUCSampleComplexity_iff [Zero E] {X : Set E} {f : E → Z → ℝ} {ε δ : ℝ}
    {𝔇 : Set (Measure Z)} {B : ℝ} :
    ENNReal.ofReal B ≤ (anchoredUCSampleComplexity X f ε δ 𝔇 : ℝ≥0∞) ↔
      ∀ m : ℕ, IsUCSampleSize X (anchoredLoss f) ε δ 𝔇 m → B ≤ m :=
  ofReal_le_ucSampleComplexity_iff

lemma ofReal_le_optSampleComplexity_iff [MeasurableSpace E] {X : Set E} {f : E → Z → ℝ} {ε δ : ℝ}
    {𝔇 : Set (Measure Z)} {B : ℝ} :
    ENNReal.ofReal B ≤ (optSampleComplexity X f ε δ 𝔇 : ℝ≥0∞) ↔
      ∀ m : ℕ, IsOptSampleSize X f ε δ 𝔇 m → B ≤ m := by
  constructor
  · intro h m hm
    have hle : (optSampleComplexity X f ε δ 𝔇 : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by
      exact_mod_cast optSampleComplexity_le_of_isOptSampleSize hm
    have : ENNReal.ofReal B ≤ ENNReal.ofReal (m : ℝ) := by
      simpa using h.trans hle
    exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg m)).mp this
  · intro h
    rcases eq_top_or_lt_top (optSampleComplexity X f ε δ 𝔇) with htop | hlt
    · simp [htop]
    · lift optSampleComplexity X f ε δ 𝔇 to ℕ using hlt.ne with k hk
      have hk_mem : ∃ m : ℕ, IsOptSampleSize X f ε δ 𝔇 m ∧ m ≤ k := by
        by_contra! hnot
        have hge : ((k + 1 : ℕ) : ℕ∞) ≤ optSampleComplexity X f ε δ 𝔇 :=
          le_iInf₂ fun m hm ↦ by exact_mod_cast Nat.succ_le_of_lt (hnot m hm)
        rw [← hk] at hge
        exact absurd (Nat.cast_le.mp hge) (by omega)
      obtain ⟨m, hm, hmk⟩ := hk_mem
      have hBm : B ≤ (k : ℝ) := (h m hm).trans (by exact_mod_cast hmk)
      simpa using ENNReal.ofReal_le_ofReal hBm

lemma ucSampleComplexity_mono_family {X : Set E} {f : E → Z → ℝ} {ε δ : ℝ}
    {𝔇₁ 𝔇₂ : Set (Measure Z)} (hsub : 𝔇₁ ⊆ 𝔇₂) :
    ucSampleComplexity X f ε δ 𝔇₁ ≤ ucSampleComplexity X f ε δ 𝔇₂ :=
  le_iInf₂ fun m hm ↦ iInf₂_le m ⟨hm.1, fun D hD ↦ hm.2 D (hsub hD)⟩

lemma anchoredUCSampleComplexity_anti_set [Zero E] {X₁ X₂ : Set E} (hX : X₁ ⊆ X₂)
    (f : E → Z → ℝ) (ε δ : ℝ) (𝔇 : Set (Measure Z))
    (hprob : ∀ D ∈ 𝔇, IsProbabilityMeasure D) :
    anchoredUCSampleComplexity X₁ f ε δ 𝔇 ≤ anchoredUCSampleComplexity X₂ f ε δ 𝔇 := by
  refine le_iInf₂ fun m hm ↦ iInf₂_le m ⟨hm.1, fun D hD ↦ ?_⟩
  have _ : IsProbabilityMeasure D := hprob D hD
  exact (hm.2 D hD).trans (measureReal_mono fun S hS x hx ↦ hS x (hX hx))

lemma optSampleComplexity_mono_family [MeasurableSpace E] {X : Set E} {f : E → Z → ℝ} {ε δ : ℝ}
    {𝔇₁ 𝔇₂ : Set (Measure Z)} (hsub : 𝔇₁ ⊆ 𝔇₂) :
    optSampleComplexity X f ε δ 𝔇₁ ≤ optSampleComplexity X f ε δ 𝔇₂ :=
  le_iInf₂ fun m ⟨hm, A, hA, hD⟩ ↦ iInf₂_le m ⟨hm, A, hA, fun D h ↦ hD D (hsub h)⟩

lemma optSampleComplexity_anti_delta [MeasurableSpace E] {X : Set E} {f : E → Z → ℝ} {ε δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) (𝔇 : Set (Measure Z)) :
    optSampleComplexity X f ε δ₂ 𝔇 ≤ optSampleComplexity X f ε δ₁ 𝔇 :=
  le_iInf₂ fun m ⟨hm, A, hA, hD⟩ ↦
    iInf₂_le m ⟨hm, A, hA, fun D h ↦ (by linarith : 1 - δ₂ ≤ 1 - δ₁).trans (hD D h)⟩

/-! ### 4. Observation 2.1: Domination Chain and Shift-Variance of Unanchored UC -/

/-- Every valid ERM sample size is automatically a valid proper-algorithm sample size, yielding
$m_X^\star(\varepsilon, \delta; \mathfrak{D}) \le m_X^{\mathrm{ERM}}(\varepsilon, \delta;
\mathfrak{D})$ (`\label{obs:sampleComplexity}`, first inequality). -/
theorem optSampleComplexity_le_ermSampleComplexity [MeasurableSpace E] (X : Set E) (f : E → Z → ℝ)
    (ε δ : ℝ) (𝔇 : Set (Measure Z)) :
    optSampleComplexity X f ε δ 𝔇 ≤ ermSampleComplexity X f ε δ 𝔇 :=
  le_iInf₂ fun m ⟨hm, ⟨hatX, hhat⟩, hall⟩ ↦
    iInf₂_le m ⟨hm, hatX, hhat.1, hall hatX hhat⟩

/-- Anchored uniform convergence at accuracy $\varepsilon / 2$ implies ERM excess risk at most
$\varepsilon$ whenever population objectives are finite and measurable empirical minimizers exist
(`\label{obs:sampleComplexity}`, second inequality). -/
theorem ermSampleComplexity_le_anchoredUCSampleComplexity [Zero E] [MeasurableSpace E] (X : Set E)
    (f : E → Z → ℝ) (ε δ : ℝ) (𝔇 : Set (Measure Z))
    (hprob : ∀ D ∈ 𝔇, IsProbabilityMeasure D)
    (hint : ∀ D ∈ 𝔇, (∀ x ∈ X, Integrable (f x) D) ∧ Integrable (f 0) D)
    (herm : ∀ m : ℕ, 0 < m → ∃ hatX, IsERMSelector X f m hatX) :
    ermSampleComplexity X f ε δ 𝔇 ≤ anchoredUCSampleComplexity X f (ε / 2) δ 𝔇 := by
  refine le_iInf₂ fun m ⟨hm, huc⟩ ↦ iInf₂_le m ⟨hm, herm m hm, fun hatX hhat D hD ↦ ?_⟩
  have _ : IsProbabilityMeasure D := hprob D hD
  obtain ⟨hintX, hint0⟩ := hint D hD
  refine (huc D hD).trans (measureReal_mono fun S hS x hx ↦ ?_)
  have hhat_mem : hatX S ∈ X := hhat.1.2 S
  have hhat_min : empiricalLoss f S (hatX S) ≤ empiricalLoss f S x := hhat.2 S hx
  have h1 := hS (hatX S) hhat_mem
  have h2 := hS x hx
  rw [populationLoss_anchoredLoss_eq (hintX (hatX S) hhat_mem) hint0,
    empiricalLoss_anchoredLoss_eq] at h1
  rw [populationLoss_anchoredLoss_eq (hintX x hx) hint0,
    empiricalLoss_anchoredLoss_eq] at h2
  linarith [abs_le.mp h1, abs_le.mp h2]

/-- **Observation 2.1**: For every $\varepsilon > 0$,
$\delta \in (0, 1)$, and distribution family $\mathfrak{D}$ satisfying the standing integrability
and empirical-minimizer conditions,
$m_X^\star(\varepsilon, \delta; \mathfrak{D}) \le m_X^{\mathrm{ERM}}(\varepsilon, \delta;
\mathfrak{D}) \le m_X^{\mathrm{a-UC}}(\varepsilon / 2, \delta; \mathfrak{D})$. -/
theorem obs_sampleComplexity [Zero E] [MeasurableSpace E] (X : Set E) (f : E → Z → ℝ)
    {ε δ : ℝ} (𝔇 : Set (Measure Z))
    (hprob : ∀ D ∈ 𝔇, IsProbabilityMeasure D)
    (hint : ∀ D ∈ 𝔇, (∀ x ∈ X, Integrable (f x) D) ∧ Integrable (f 0) D)
    (herm : ∀ m : ℕ, 0 < m → ∃ hatX, IsERMSelector X f m hatX) :
    0 < ε → 0 < δ → δ < 1 →
      optSampleComplexity X f ε δ 𝔇 ≤ ermSampleComplexity X f ε δ 𝔇 ∧
        ermSampleComplexity X f ε δ 𝔇 ≤ anchoredUCSampleComplexity X f (ε / 2) δ 𝔇 :=
  fun _ _ _ ↦
    ⟨optSampleComplexity_le_ermSampleComplexity X f ε δ 𝔇,
      ermSampleComplexity_le_anchoredUCSampleComplexity X f ε δ 𝔇 hprob hint herm⟩

/-- Unanchored uniform convergence diverges ($m_X^{\mathrm{UC}}(\varepsilon, \delta; \mathfrak{D}) =
\top$) on any nonempty set $X$ when $\mathcal{Z} = \mathbb{R}$, $f(\mathbf{x}; z) = z$, and
$\mathfrak{D}$ contains the Bernoulli constant-offset laws $(1 - p)\delta_0 + p\delta_M$ for all
$p \in (0, 1)$ and $M \ge 0$ (Section 2, constant-shift remark). -/
theorem ucSampleComplexity_eq_top_of_const_shifts {X : Set E} (hX : X.Nonempty)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {𝔇 : Set (Measure ℝ)}
    (h𝔇 : ∀ p : ℝ, 0 < p → p < 1 → ∀ M : ℝ, 0 ≤ M →
      ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal p • Measure.dirac M ∈ 𝔇) :
    ucSampleComplexity X (fun (_ : E) (z : ℝ) ↦ z) ε δ 𝔇 = ⊤ := by
  rw [ucSampleComplexity_def, iInf_eq_top]
  intro m
  rw [iInf_eq_top]
  rintro ⟨hm_pos, huc⟩
  obtain ⟨x₀, hx₀⟩ := hX
  let fconst : E → ℝ → ℝ := fun _ z ↦ z
  have hmid_pos : 0 < (1 + δ) / 2 := by linarith
  have hmid_lt : (1 + δ) / 2 < 1 := by linarith
  let q : ℝ := ((1 + δ) / 2) ^ (1 / (m : ℝ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hmid_pos _
  have hq_lt1 : q < 1 := Real.rpow_lt_one hmid_pos.le hmid_lt (by positivity)
  let p : ℝ := 1 - q
  have hp0 : 0 < p := sub_pos.mpr hq_lt1
  have hp1 : p < 1 := sub_lt_self 1 hq_pos
  let M : ℝ := 2 * ε / p
  have hM0 : 0 ≤ M := by positivity
  let D : Measure ℝ :=
    ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac M
  have hD_mem : D ∈ 𝔇 := h𝔇 p hp0 hp1 M hM0
  have h1mp : 1 - p = q := by ring
  have hD_prob : IsProbabilityMeasure D := by
    constructor
    simp only [D, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, h1mp]
    rw [← ENNReal.ofReal_add hq_pos.le hp0.le]
    have hsum : q + p = 1 := by dsimp [p]; ring
    simp [hsum]
  have hpop : populationLoss fconst D x₀ = 2 * ε := by
    simp only [populationLoss, fconst, D]
    have hi0 : Integrable (fun z : ℝ ↦ z) (ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ)) :=
      (integrable_dirac (a := (0 : ℝ)) (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    have hiM : Integrable (fun z : ℝ ↦ z) (ENNReal.ofReal p • Measure.dirac M) :=
      (integrable_dirac (a := M) (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hi0 hiM, integral_smul_measure, integral_smul_measure,
      integral_dirac _ 0, integral_dirac _ M]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal hp0.le, mul_zero, zero_add]
    dsimp [M]
    field_simp [hp0.ne']
  let S₀ : Fin m → ℝ := fun _ ↦ 0
  have hS₀_not : S₀ ∉ {S : Fin m → ℝ |
      ∀ x ∈ X, |populationLoss fconst D x - empiricalLoss fconst S x| ≤ ε} := by
    intro hS₀
    have := hS₀ x₀ hx₀
    rw [hpop] at this
    simp only [empiricalLoss, fconst, S₀, Finset.sum_const_zero, mul_zero, sub_zero,
      abs_of_pos (by linarith : 0 < 2 * ε)] at this
    linarith
  have hgood_sub : {S : Fin m → ℝ |
      ∀ x ∈ X, |populationLoss fconst D x - empiricalLoss fconst S x| ≤ ε} ⊆
        ({S₀} : Set (Fin m → ℝ))ᶜ :=
    fun _ hS hEq ↦ hS₀_not (hEq ▸ hS)
  have hsing_meas : MeasurableSet ({S₀} : Set (Fin m → ℝ)) := by
    have : ({S₀} : Set (Fin m → ℝ)) = Set.pi Set.univ (fun _ ↦ ({0} : Set ℝ)) := by
      ext S; simp [S₀, funext_iff]
    rw [this]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 0
  have hD0_ge : ENNReal.ofReal q ≤ D {0} := by
    have hd0 : Measure.dirac (0 : ℝ) {0} = 1 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton 0)]; simp
    simp only [D, add_apply, smul_apply, hd0, smul_eq_mul, mul_one, h1mp]
    exact le_self_add
  have hpi_sing : ((1 + δ) / 2 : ℝ) ≤ (Measure.pi fun _ : Fin m ↦ D).real {S₀} := by
    have hpi_eq : (Measure.pi fun _ : Fin m ↦ D) {S₀} = ∏ _ : Fin m, D {0} := by
      have : ({S₀} : Set (Fin m → ℝ)) = Set.pi Set.univ (fun _ ↦ ({0} : Set ℝ)) := by
        ext S; simp [S₀, funext_iff]
      rw [this, Measure.pi_pi]
    have hqm : q ^ m = (1 + δ) / 2 := by
      dsimp [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hmid_pos.le,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hm_pos.ne'), Real.rpow_one]
    have hprod_ge : ENNReal.ofReal ((1 + δ) / 2) ≤ (Measure.pi fun _ : Fin m ↦ D) {S₀} := by
      rw [hpi_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hqm,
        ENNReal.ofReal_pow hq_pos.le]
      exact pow_le_pow_left' hD0_ge m
    have := ENNReal.toReal_mono (measure_ne_top _ _) hprod_ge
    rwa [ENNReal.toReal_ofReal hmid_pos.le, ← Measure.real_def] at this
  have hcompl_le : (Measure.pi fun _ : Fin m ↦ D).real ({S₀}ᶜ) ≤ 1 - (1 + δ) / 2 := by
    rw [probReal_compl_eq_one_sub hsing_meas]
    linarith
  have hgood_le : (Measure.pi fun _ : Fin m ↦ D).real {S : Fin m → ℝ |
      ∀ x ∈ X, |populationLoss fconst D x - empiricalLoss fconst S x| ≤ ε} ≤
        1 - (1 + δ) / 2 :=
    (measureReal_mono hgood_sub).trans hcompl_le
  have hucD : 1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real {S : Fin m → ℝ |
      ∀ x ∈ X, |populationLoss fconst D x - empiricalLoss fconst S x| ≤ ε} := huc D hD_mem
  linarith

end SampleComplexity

/-! ### 5. Smooth Strongly Convex Objectives and Sub-Gaussian Increment Classes -/

section SmoothStronglyConvex

/-- A function $h : \mathbb{R}^d \to \mathbb{R}$ is $\mu$-strongly convex and $L$-smooth if
$h - \frac{\mu}{2}\|\cdot\|_2^2$ (`StrongConvexOn Set.univ μ h`) and
$\frac{L}{2}\|\cdot\|_2^2 - h$ are convex on $\mathbb{R}^d$ (Section 5). -/
def IsStronglyConvexSmooth {d : ℕ} (μ L : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  StrongConvexOn Set.univ μ h ∧ ConvexOn ℝ Set.univ (fun x ↦ L / 2 * ‖x‖ ^ 2 - h x)

lemma isStronglyConvexSmooth_def {d : ℕ} (μ L : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStronglyConvexSmooth μ L h =
      (StrongConvexOn Set.univ μ h ∧ ConvexOn ℝ Set.univ (fun x ↦ L / 2 * ‖x‖ ^ 2 - h x)) := by
  rfl

@[simp]
lemma isStronglyConvexSmooth_iff {d : ℕ} {μ L : ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStronglyConvexSmooth μ L h ↔
      StrongConvexOn Set.univ μ h ∧ ConvexOn ℝ Set.univ (fun x ↦ L / 2 * ‖x‖ ^ 2 - h x) := by
  rfl

/-- A probability distribution $D$ on $\mathcal{Z}$ satisfies the $\sigma$-sub-Gaussian increment
condition over $X \subseteq \mathbb{R}^d$ if for all $\mathbf{x},
\mathbf{y} \in X$, the centered difference
$f(\mathbf{x}; z) - f(\mathbf{y}; z) - F_D(\mathbf{x}) + F_D(\mathbf{y})$ has sub-Gaussian MGF with
variance proxy $\sigma^2 \|\mathbf{x} - \mathbf{y}\|_2^2$. -/
def HasSubgaussianIncrement {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (X : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (σ : ℝ) (D : Measure Z) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, HasSubgaussianMGF
    (fun z ↦ f x z - f y z - populationLoss f D x + populationLoss f D y)
    (Real.toNNReal (σ ^ 2 * ‖x - y‖ ^ 2)) D

lemma hasSubgaussianIncrement_def {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (X : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (σ : ℝ) (D : Measure Z) :
    HasSubgaussianIncrement X f σ D =
      (∀ x ∈ X, ∀ y ∈ X, HasSubgaussianMGF
        (fun z ↦ f x z - f y z - populationLoss f D x + populationLoss f D y)
        (Real.toNNReal (σ ^ 2 * ‖x - y‖ ^ 2)) D) := by rfl

@[simp]
lemma hasSubgaussianIncrement_iff {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {σ : ℝ} {D : Measure Z} :
    HasSubgaussianIncrement X f σ D ↔
      ∀ x ∈ X, ∀ y ∈ X, HasSubgaussianMGF
        (fun z ↦ f x z - f y z - populationLoss f D x + populationLoss f D y)
        (Real.toNNReal (σ ^ 2 * ‖x - y‖ ^ 2)) D := by rfl

lemma hasSubgaussianIncrement_iff_mgf {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {σ : ℝ} {D : Measure Z} :
    HasSubgaussianIncrement X f σ D ↔
      ∀ x ∈ X, ∀ y ∈ X, ∀ lam : ℝ,
        Integrable (fun z ↦ Real.exp
          (lam * (f x z - f y z - populationLoss f D x + populationLoss f D y))) D ∧
        ∫ z, Real.exp
          (lam * (f x z - f y z - populationLoss f D x + populationLoss f D y)) ∂D ≤
            Real.exp (lam ^ 2 * σ ^ 2 * ‖x - y‖ ^ 2 / 2) := by
  rw [hasSubgaussianIncrement_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  have hexp : ∀ lam : ℝ, ((Real.toNNReal (σ ^ 2 * ‖x - y‖ ^ 2) : ℝ≥0) : ℝ) * lam ^ 2 / 2 =
      lam ^ 2 * σ ^ 2 * ‖x - y‖ ^ 2 / 2 := fun lam ↦ by
    rw [Real.coe_toNNReal _ (by positivity)]; ring
  exact ⟨fun h l ↦ ⟨h.integrable_exp_mul l, (h.mgf_le l).trans_eq (congrArg Real.exp (hexp l))⟩,
    fun h ↦ ⟨fun l ↦ (h l).1, fun l ↦ ((h l).2).trans_eq (congrArg Real.exp (hexp l).symm)⟩⟩

/-- The admissible distribution class $\mathfrak{D}_{\mu, L, \sigma}^{\mathrm{sc}}$ over a domain
$X \subseteq \mathbb{R}^d$, consisting of all probability distributions on $\mathcal{Z}$ with
finite population objective satisfying the $\sigma$-sub-Gaussian increment condition over $X$. -/
def scDistributionClass {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (X : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (σ : ℝ) : Set (Measure Z) :=
  {D | IsProbabilityMeasure D ∧ (∀ x, Integrable (f x) D) ∧ HasSubgaussianIncrement X f σ D}

lemma scDistributionClass_def {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (X : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (σ : ℝ) :
    scDistributionClass X f σ =
      {D | IsProbabilityMeasure D ∧ (∀ x, Integrable (f x) D) ∧
        HasSubgaussianIncrement X f σ D} := by rfl

@[simp]
lemma mem_scDistributionClass_iff {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {σ : ℝ} {D : Measure Z} :
    D ∈ scDistributionClass X f σ ↔
      IsProbabilityMeasure D ∧ (∀ x, Integrable (f x) D) ∧ HasSubgaussianIncrement X f σ D := by
  rfl

end SmoothStronglyConvex

end Papers.arxiv_2605_07239
