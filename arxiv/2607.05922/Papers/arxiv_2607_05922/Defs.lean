module

public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Reversed Stein–Weiss Integral System: Foundational Definitions

Foundational definitions and auxiliary transformations for positive solutions of the doubly
weighted Euler–Lagrange integral system associated with the reversed Stein–Weiss inequality on
$\mathbb{R}^n$.

## Main declarations

* `Papers.arxiv_2607_05922.MemLocLinfty`: local essential boundedness
  $u \in L^\infty_{\mathrm{loc}}(\mathbb{R}^n)$ with respect to Lebesgue measure on balls.
* `Papers.arxiv_2607_05922.reversedSteinWeissPot`: the reversed Stein–Weiss integral potential
  $x \mapsto \int_{\mathbb{R}^n} \|x - y\|^\Lambda f(y)^{-q} \|y\|^\gamma \, dy$.
* `Papers.arxiv_2607_05922.IsAEPositiveSteinWeissSolution` and
  `Papers.arxiv_2607_05922.IsPositiveSteinWeissSolution`: almost-everywhere and pointwise positive
  $L^\infty_{\mathrm{loc}}(\mathbb{R}^n)$ solution pairs $(u, v)$ of the reversed Stein–Weiss
  Euler–Lagrange system with explicit `Integrable` guards.
* `Papers.arxiv_2607_05922.steinWeissAuxT`, `Papers.arxiv_2607_05922.steinWeissAuxS`,
  `Papers.arxiv_2607_05922.steinWeissAuxW`: deweighted auxiliary functions $t(x)$, $s(x)$, and
  $w(x)$ avoiding $0^{-\alpha}$ totalization at the origin.

## Source correspondence

* `arXiv:2607.05922`, Section 1 (`\label{j3}`, `\label{Rth3}`, `\label{j44}`, `\label{j4}`,
  `\label{vb6}`): `MemLocLinfty`, `reversedSteinWeissPot`, `IsAEPositiveSteinWeissSolution`,
  `IsPositiveSteinWeissSolution`, `steinWeissAuxT`, `steinWeissAuxS`, `steinWeissAuxW`.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_05922

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

/-! ### Local essential boundedness -/

section MemLocLinfty

/-- A real-valued function on $\mathbb{R}^n$ belongs to $L^\infty_{\mathrm{loc}}(\mathbb{R}^n)$ if
it is a.e. strongly measurable and essentially bounded on every open ball centered at the origin. -/
def MemLocLinfty {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  AEStronglyMeasurable u volume ∧
    ∀ R : ℝ, 0 < R → MemLp u ⊤ (volume.restrict (Metric.ball 0 R))

theorem memLocLinfty_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemLocLinfty u =
      (AEStronglyMeasurable u volume ∧
        ∀ R : ℝ, 0 < R → MemLp u ⊤ (volume.restrict (Metric.ball 0 R))) := by
  rfl

@[simp, grind =]
theorem memLocLinfty_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemLocLinfty u ↔
      AEStronglyMeasurable u volume ∧
        ∀ R : ℝ, 0 < R → MemLp u ⊤ (volume.restrict (Metric.ball 0 R)) :=
  Iff.rfl

/-- An $L^\infty_{\mathrm{loc}}(\mathbb{R}^n)$ function is a.e. strongly measurable on
$\mathbb{R}^n$. -/
theorem MemLocLinfty.aestronglyMeasurable {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLocLinfty u) : AEStronglyMeasurable u volume :=
  hu.1

/-- An $L^\infty_{\mathrm{loc}}(\mathbb{R}^n)$ function belongs to $L^\infty(B_R(0))$ for every
$R > 0$. -/
theorem MemLocLinfty.memLp_ball {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLocLinfty u) {R : ℝ} (hR : 0 < R) :
    MemLp u ⊤ (volume.restrict (Metric.ball 0 R)) :=
  hu.2 R hR

/-- Every continuous real-valued function on $\mathbb{R}^n$ belongs to
$L^\infty_{\mathrm{loc}}(\mathbb{R}^n)$. -/
theorem MemLocLinfty.of_continuous {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Continuous u) : MemLocLinfty u := by
  refine ⟨hu.aestronglyMeasurable, fun R _hR ↦ ?_⟩
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_bound_of_continuousOn
      hu.continuousOn
  refine memLp_top_of_bound hu.aestronglyMeasurable.restrict C ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact hC x (ball_subset_closedBall hx)

/-- Every $L^\infty_{\mathrm{loc}}(\mathbb{R}^n)$ function admits a positive a.e. uniform bound on
each open ball $B_R(0)$ with $R > 0$. -/
theorem MemLocLinfty.exists_ae_le_on_ball {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLocLinfty u) {R : ℝ} (hR : 0 < R) :
    ∃ M > 0, ∀ᵐ x ∂(volume.restrict (Metric.ball 0 R)), |u x| ≤ M := by
  have hLp := hu.memLp_ball hR
  have hlt : eLpNormEssSup u (volume.restrict (Metric.ball 0 R)) < ⊤ := by
    simpa only [eLpNorm_exponent_top hLp.aestronglyMeasurable] using hLp.eLpNorm_lt_top
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hlt
  refine ⟨(C : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [hC] with x (hx : ‖u x‖₊ ≤ C)
  have hx' : ‖u x‖ ≤ (C : ℝ) := by exact_mod_cast hx
  rw [Real.norm_eq_abs] at hx'
  linarith

end MemLocLinfty

/-! ### Reversed Stein–Weiss integral potential and positive solutions -/

section SteinWeissSystem

/-- The reversed Stein–Weiss integral potential
$x \mapsto \int_{\mathbb{R}^n} \|x - y\|^\Lambda f(y)^{-q} \|y\|^\gamma \, dy$. -/
def reversedSteinWeissPot {n : ℕ} (Λ γ q : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, ‖x - y‖ ^ Λ * (f y) ^ (-q) * ‖y‖ ^ γ

theorem reversedSteinWeissPot_def {n : ℕ} (Λ γ q : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    reversedSteinWeissPot Λ γ q f x = ∫ y, ‖x - y‖ ^ Λ * (f y) ^ (-q) * ‖y‖ ^ γ := by
  rfl

@[simp, grind =]
theorem reversedSteinWeissPot_zero {n : ℕ} (Λ γ q : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    reversedSteinWeissPot Λ γ q f 0 = ∫ y, ‖y‖ ^ Λ * (f y) ^ (-q) * ‖y‖ ^ γ := by
  simp [reversedSteinWeissPot]

/-- An almost-everywhere positive solution pair $(u, v)$ in
$L^\infty_{\mathrm{loc}}(\mathbb{R}^n) \times L^\infty_{\mathrm{loc}}(\mathbb{R}^n)$ of the
reversed Stein–Weiss Euler–Lagrange integral system, with explicit Lebesgue integrability of both
weighted kernels almost everywhere. -/
def IsAEPositiveSteinWeissSolution {n : ℕ} (α β p₁ p₂ Λ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (MemLocLinfty u ∧ MemLocLinfty v) ∧
  ((∀ x, 0 ≤ u x) ∧ (∀ x, 0 ≤ v x)) ∧
  (∀ x, x ≠ 0 → 0 < u x ∧ 0 < v x) ∧
  (∀ᵐ x ∂volume,
    Integrable (fun y ↦ ‖x‖ ^ α * ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β) volume ∧
    u x = ∫ y, ‖x‖ ^ α * ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β) ∧
  (∀ᵐ x ∂volume,
    Integrable (fun y ↦ ‖x‖ ^ β * ‖x - y‖ ^ Λ * (u y) ^ (-p₁) * ‖y‖ ^ α) volume ∧
    v x = ∫ y, ‖x‖ ^ β * ‖x - y‖ ^ Λ * (u y) ^ (-p₁) * ‖y‖ ^ α)

theorem isAEPositiveSteinWeissSolution_def {n : ℕ} (α β p₁ p₂ Λ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v =
      ((MemLocLinfty u ∧ MemLocLinfty v) ∧
      ((∀ x, 0 ≤ u x) ∧ (∀ x, 0 ≤ v x)) ∧
      (∀ x, x ≠ 0 → 0 < u x ∧ 0 < v x) ∧
      (∀ᵐ x ∂volume,
        Integrable (fun y ↦ ‖x‖ ^ α * ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β) volume ∧
        u x = ∫ y, ‖x‖ ^ α * ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β) ∧
      (∀ᵐ x ∂volume,
        Integrable (fun y ↦ ‖x‖ ^ β * ‖x - y‖ ^ Λ * (u y) ^ (-p₁) * ‖y‖ ^ α) volume ∧
        v x = ∫ y, ‖x‖ ^ β * ‖x - y‖ ^ Λ * (u y) ^ (-p₁) * ‖y‖ ^ α)) := by
  rfl

@[simp, grind =]
theorem isAEPositiveSteinWeissSolution_iff {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v ↔
      (MemLocLinfty u ∧ MemLocLinfty v) ∧
      ((∀ x, 0 ≤ u x) ∧ (∀ x, 0 ≤ v x)) ∧
      (∀ x, x ≠ 0 → 0 < u x ∧ 0 < v x) ∧
      (∀ᵐ x ∂volume,
        Integrable (fun y ↦ ‖x‖ ^ α * ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β) volume ∧
        u x = ∫ y, ‖x‖ ^ α * ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β) ∧
      (∀ᵐ x ∂volume,
        Integrable (fun y ↦ ‖x‖ ^ β * ‖x - y‖ ^ Λ * (u y) ^ (-p₁) * ‖y‖ ^ α) volume ∧
        v x = ∫ y, ‖x‖ ^ β * ‖x - y‖ ^ Λ * (u y) ^ (-p₁) * ‖y‖ ^ α) :=
  Iff.rfl

theorem IsAEPositiveSteinWeissSolution.memLocLinfty_left {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) : MemLocLinfty u := h.1.1

theorem IsAEPositiveSteinWeissSolution.memLocLinfty_right {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) : MemLocLinfty v := h.1.2

theorem IsAEPositiveSteinWeissSolution.nonneg_left {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ u x := h.2.1.1 x

theorem IsAEPositiveSteinWeissSolution.nonneg_right {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ v x := h.2.1.2 x

theorem IsAEPositiveSteinWeissSolution.pos_left {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) : 0 < u x := (h.2.2.1 x hx).1

theorem IsAEPositiveSteinWeissSolution.pos_right {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) : 0 < v x := (h.2.2.1 x hx).2

theorem IsAEPositiveSteinWeissSolution.ae_eq_left {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) :
    ∀ᵐ x ∂volume,
      Integrable (fun y ↦ ‖x‖ ^ α * ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β) volume ∧
      u x = ∫ y, ‖x‖ ^ α * ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β := h.2.2.2.1

theorem IsAEPositiveSteinWeissSolution.ae_eq_right {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) :
    ∀ᵐ x ∂volume,
      Integrable (fun y ↦ ‖x‖ ^ β * ‖x - y‖ ^ Λ * (u y) ^ (-p₁) * ‖y‖ ^ α) volume ∧
      v x = ∫ y, ‖x‖ ^ β * ‖x - y‖ ^ Λ * (u y) ^ (-p₁) * ‖y‖ ^ α := h.2.2.2.2

/-- Swapping $(u, v)$ together with $(\alpha, \beta)$ and $(p_1, p_2)$ preserves almost-everywhere
positive solutions of the reversed Stein–Weiss integral system. -/
theorem IsAEPositiveSteinWeissSolution.symm {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) :
    IsAEPositiveSteinWeissSolution β α p₂ p₁ Λ v u :=
  ⟨h.1.symm, h.2.1.symm, fun x hx ↦ (h.2.2.1 x hx).symm, h.2.2.2.2, h.2.2.2.1⟩

/-- A pointwise positive solution pair $(u, v)$ in
$L^\infty_{\mathrm{loc}}(\mathbb{R}^n) \times L^\infty_{\mathrm{loc}}(\mathbb{R}^n)$ of the
reversed Stein–Weiss Euler–Lagrange integral system, with everywhere Lebesgue-integrable unweighted
potential kernels. -/
def IsPositiveSteinWeissSolution {n : ℕ} (α β p₁ p₂ Λ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (MemLocLinfty u ∧ MemLocLinfty v) ∧
  ((∀ x, 0 ≤ u x) ∧ (∀ x, 0 ≤ v x)) ∧
  (∀ x, x ≠ 0 → 0 < u x ∧ 0 < v x) ∧
  (∀ x, Integrable (fun y ↦ ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β) volume ∧
    u x = ‖x‖ ^ α * reversedSteinWeissPot Λ β p₂ v x) ∧
  (∀ x, Integrable (fun y ↦ ‖x - y‖ ^ Λ * (u y) ^ (-p₁) * ‖y‖ ^ α) volume ∧
    v x = ‖x‖ ^ β * reversedSteinWeissPot Λ α p₁ u x)

theorem isPositiveSteinWeissSolution_def {n : ℕ} (α β p₁ p₂ Λ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v =
      ((MemLocLinfty u ∧ MemLocLinfty v) ∧
      ((∀ x, 0 ≤ u x) ∧ (∀ x, 0 ≤ v x)) ∧
      (∀ x, x ≠ 0 → 0 < u x ∧ 0 < v x) ∧
      (∀ x, Integrable (fun y ↦ ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β) volume ∧
        u x = ‖x‖ ^ α * reversedSteinWeissPot Λ β p₂ v x) ∧
      (∀ x, Integrable (fun y ↦ ‖x - y‖ ^ Λ * (u y) ^ (-p₁) * ‖y‖ ^ α) volume ∧
        v x = ‖x‖ ^ β * reversedSteinWeissPot Λ α p₁ u x)) := by
  rfl

@[simp, grind =]
theorem isPositiveSteinWeissSolution_iff {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v ↔
      (MemLocLinfty u ∧ MemLocLinfty v) ∧
      ((∀ x, 0 ≤ u x) ∧ (∀ x, 0 ≤ v x)) ∧
      (∀ x, x ≠ 0 → 0 < u x ∧ 0 < v x) ∧
      (∀ x, Integrable (fun y ↦ ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β) volume ∧
        u x = ‖x‖ ^ α * reversedSteinWeissPot Λ β p₂ v x) ∧
      (∀ x, Integrable (fun y ↦ ‖x - y‖ ^ Λ * (u y) ^ (-p₁) * ‖y‖ ^ α) volume ∧
        v x = ‖x‖ ^ β * reversedSteinWeissPot Λ α p₁ u x) :=
  Iff.rfl

theorem IsPositiveSteinWeissSolution.memLocLinfty_left {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) : MemLocLinfty u := h.1.1

theorem IsPositiveSteinWeissSolution.memLocLinfty_right {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) : MemLocLinfty v := h.1.2

theorem IsPositiveSteinWeissSolution.nonneg_left {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ u x := h.2.1.1 x

theorem IsPositiveSteinWeissSolution.nonneg_right {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ v x := h.2.1.2 x

theorem IsPositiveSteinWeissSolution.pos_left {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) : 0 < u x := (h.2.2.1 x hx).1

theorem IsPositiveSteinWeissSolution.pos_right {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) : 0 < v x := (h.2.2.1 x hx).2

theorem IsPositiveSteinWeissSolution.integrable_left {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β) volume := (h.2.2.2.1 x).1

theorem IsPositiveSteinWeissSolution.eq_left {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (x : EuclideanSpace ℝ (Fin n)) :
    u x = ‖x‖ ^ α * reversedSteinWeissPot Λ β p₂ v x := (h.2.2.2.1 x).2

theorem IsPositiveSteinWeissSolution.integrable_right {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ ‖x - y‖ ^ Λ * (u y) ^ (-p₁) * ‖y‖ ^ α) volume := (h.2.2.2.2 x).1

theorem IsPositiveSteinWeissSolution.eq_right {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (x : EuclideanSpace ℝ (Fin n)) :
    v x = ‖x‖ ^ β * reversedSteinWeissPot Λ α p₁ u x := (h.2.2.2.2 x).2

/-- Swapping $(u, v)$ together with $(\alpha, \beta)$ and $(p_1, p_2)$ preserves pointwise positive
solutions of the reversed Stein–Weiss integral system. -/
theorem IsPositiveSteinWeissSolution.symm {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) :
    IsPositiveSteinWeissSolution β α p₂ p₁ Λ v u :=
  ⟨h.1.symm, h.2.1.symm, fun x hx ↦ (h.2.2.1 x hx).symm, h.2.2.2.2, h.2.2.2.1⟩

private lemma integrable_and_eq_of_pot {n : ℕ} {γ δ q Λ val : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hint : Integrable (fun y ↦ ‖x - y‖ ^ Λ * (f y) ^ (-q) * ‖y‖ ^ δ) volume)
    (hval : val = ‖x‖ ^ γ * reversedSteinWeissPot Λ δ q f x) :
    Integrable (fun y ↦ ‖x‖ ^ γ * ‖x - y‖ ^ Λ * (f y) ^ (-q) * ‖y‖ ^ δ) volume ∧
      val = ∫ y, ‖x‖ ^ γ * ‖x - y‖ ^ Λ * (f y) ^ (-q) * ‖y‖ ^ δ := by
  have hfun :
      (fun y ↦ ‖x‖ ^ γ * ‖x - y‖ ^ Λ * (f y) ^ (-q) * ‖y‖ ^ δ) =
        fun y ↦ ‖x‖ ^ γ * (‖x - y‖ ^ Λ * (f y) ^ (-q) * ‖y‖ ^ δ) := by
    ext y; ring
  rw [hfun]
  exact ⟨hint.const_mul (‖x‖ ^ γ), by rw [hval, reversedSteinWeissPot_def, integral_const_mul]⟩

/-- Every pointwise positive solution of the reversed Stein–Weiss integral system is an
almost-everywhere positive solution. -/
theorem IsPositiveSteinWeissSolution.isAEPositiveSteinWeissSolution {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) :
    IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v :=
  ⟨h.1, h.2.1, h.2.2.1,
    Eventually.of_forall fun x ↦ integrable_and_eq_of_pot (h.integrable_left x) (h.eq_left x),
    Eventually.of_forall fun x ↦ integrable_and_eq_of_pot (h.integrable_right x) (h.eq_right x)⟩

end SteinWeissSystem

/-! ### Auxiliary functions `t`, `s`, and `w` -/

section AuxFunctions

/-- The deweighted auxiliary function $t(x)$, equal to $\|x\|^{-\alpha} u(x)$ for $x \neq 0$ and to
$\int_{\mathbb{R}^n} \|y\|^\Lambda v(y)^{-p_2} \|y\|^\beta \, dy$ at the origin. -/
def steinWeissAuxT {n : ℕ} (α β p₂ Λ : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if x = 0 then ∫ y, ‖y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β else ‖x‖ ^ (-α) * u x

theorem steinWeissAuxT_def {n : ℕ} (α β p₂ Λ : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    steinWeissAuxT α β p₂ Λ u v x =
      if x = 0 then ∫ y, ‖y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β else ‖x‖ ^ (-α) * u x := by
  rfl

@[simp, grind =]
theorem steinWeissAuxT_zero {n : ℕ} (α β p₂ Λ : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    steinWeissAuxT α β p₂ Λ u v 0 = ∫ y, ‖y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β := by
  simp [steinWeissAuxT]

@[simp, grind =]
theorem steinWeissAuxT_of_ne_zero {n : ℕ} (α β p₂ Λ : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    steinWeissAuxT α β p₂ Λ u v x = ‖x‖ ^ (-α) * u x := by
  simp [steinWeissAuxT, hx]

/-- The deweighted auxiliary function $s(x)$, equal to $\|x\|^{-\beta} v(x)$ for $x \neq 0$ and to
$\int_{\mathbb{R}^n} \|y\|^\Lambda u(y)^{-p_1} \|y\|^\alpha \, dy$ at the origin. -/
def steinWeissAuxS {n : ℕ} (α β p₁ Λ : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if x = 0 then ∫ y, ‖y‖ ^ Λ * (u y) ^ (-p₁) * ‖y‖ ^ α else ‖x‖ ^ (-β) * v x

theorem steinWeissAuxS_def {n : ℕ} (α β p₁ Λ : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    steinWeissAuxS α β p₁ Λ u v x =
      if x = 0 then ∫ y, ‖y‖ ^ Λ * (u y) ^ (-p₁) * ‖y‖ ^ α else ‖x‖ ^ (-β) * v x := by
  rfl

@[simp, grind =]
theorem steinWeissAuxS_zero {n : ℕ} (α β p₁ Λ : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    steinWeissAuxS α β p₁ Λ u v 0 = ∫ y, ‖y‖ ^ Λ * (u y) ^ (-p₁) * ‖y‖ ^ α := by
  simp [steinWeissAuxS]

@[simp, grind =]
theorem steinWeissAuxS_of_ne_zero {n : ℕ} (α β p₁ Λ : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    steinWeissAuxS α β p₁ Λ u v x = ‖x‖ ^ (-β) * v x := by
  simp [steinWeissAuxS, hx]

/-- Swapping $(u, v)$ and $(\alpha, \beta)$ identifies `steinWeissAuxS` with `steinWeissAuxT`. -/
theorem steinWeissAuxS_eq_steinWeissAuxT {n : ℕ} (α β p₁ Λ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    steinWeissAuxS α β p₁ Λ u v = steinWeissAuxT β α p₁ Λ v u := by
  rfl

/-- The partially weighted auxiliary function $w(x) = \|x\|^{-\alpha / p_1} u(x)$. -/
def steinWeissAuxW {n : ℕ} (α p₁ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ (-α / p₁) * u x

theorem steinWeissAuxW_def {n : ℕ} (α p₁ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    steinWeissAuxW α p₁ u x = ‖x‖ ^ (-α / p₁) * u x := by
  rfl

@[simp, grind =]
theorem steinWeissAuxW_zero_left {n : ℕ} (p₁ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    steinWeissAuxW 0 p₁ u x = u x := by
  simp [steinWeissAuxW]

/-- When $\alpha > 0$ and $p_1 > 0$, the auxiliary function $w$ vanishes at the origin. -/
theorem steinWeissAuxW_zero_of_pos {n : ℕ} {α p₁ : ℝ} (hα : 0 < α) (hp₁ : 0 < p₁)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    steinWeissAuxW α p₁ u 0 = 0 := by
  have hexp : -α / p₁ ≠ 0 := (div_neg_of_neg_of_pos (neg_lt_zero.mpr hα) hp₁).ne
  simp [steinWeissAuxW, Real.zero_rpow hexp]

/-- Away from the origin, $t(x) = \|x\|^{(1 / p_1 - 1) \alpha} w(x)$. -/
theorem steinWeissAuxT_eq_rpow_mul_steinWeissAuxW {n : ℕ} (α β p₁ p₂ Λ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    steinWeissAuxT α β p₂ Λ u v x =
      ‖x‖ ^ ((1 / p₁ - 1) * α) * steinWeissAuxW α p₁ u x := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [steinWeissAuxT_of_ne_zero α β p₂ Λ u v hx, steinWeissAuxW_def, ← mul_assoc,
    ← Real.rpow_add hxpos]
  congr 2
  ring

/-- Away from the origin, $w(x) = \|x\|^{(1 - 1 / p_1) \alpha} t(x)$. -/
theorem steinWeissAuxW_eq_rpow_mul_steinWeissAuxT {n : ℕ} (α β p₁ p₂ Λ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    steinWeissAuxW α p₁ u x =
      ‖x‖ ^ ((1 - 1 / p₁) * α) * steinWeissAuxT α β p₂ Λ u v x := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [steinWeissAuxT_of_ne_zero α β p₂ Λ u v hx, steinWeissAuxW_def, ← mul_assoc,
    ← Real.rpow_add hxpos]
  congr 2
  ring

/-- For a pointwise positive Stein–Weiss solution pair, $t(x)$ coincides everywhere (including at
$x = 0$) with the reversed Stein–Weiss potential of $v$. -/
theorem IsPositiveSteinWeissSolution.steinWeissAuxT_eq {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (x : EuclideanSpace ℝ (Fin n)) :
    steinWeissAuxT α β p₂ Λ u v x = reversedSteinWeissPot Λ β p₂ v x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [steinWeissAuxT_of_ne_zero α β p₂ Λ u v hx, h.eq_left x, ← mul_assoc,
      ← Real.rpow_add hxpos, neg_add_cancel, Real.rpow_zero, one_mul]

/-- For a pointwise positive Stein–Weiss solution pair, $s(x)$ coincides everywhere (including at
$x = 0$) with the reversed Stein–Weiss potential of $u$. -/
theorem IsPositiveSteinWeissSolution.steinWeissAuxS_eq {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (x : EuclideanSpace ℝ (Fin n)) :
    steinWeissAuxS α β p₁ Λ u v x = reversedSteinWeissPot Λ α p₁ u x :=
  h.symm.steinWeissAuxT_eq x

/-- For a pointwise positive Stein–Weiss solution pair and $p_1 > 0$,
$w(x)^{-p_1} = u(x)^{-p_1} \|x\|^\alpha$ holds for all $x \in \mathbb{R}^n$. -/
theorem IsPositiveSteinWeissSolution.rpow_steinWeissAuxW {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hp₁ : 0 < p₁)
    (x : EuclideanSpace ℝ (Fin n)) :
    (steinWeissAuxW α p₁ u x) ^ (-p₁) = (u x) ^ (-p₁) * ‖x‖ ^ α := by
  rw [steinWeissAuxW_def,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg x) _) (h.nonneg_left x),
    ← Real.rpow_mul (norm_nonneg x)]
  have hexp : -α / p₁ * -p₁ = α := by field_simp [hp₁.ne']
  rw [hexp, mul_comm]

/-- For a pointwise positive Stein–Weiss solution pair and $x \neq 0$,
$s(x)^{-p_2} \|x\|^{(1 - p_2) \beta} = v(x)^{-p_2} \|x\|^\beta$. -/
theorem IsPositiveSteinWeissSolution.rpow_steinWeissAuxS_mul_of_ne_zero {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) :
    (steinWeissAuxS α β p₁ Λ u v x) ^ (-p₂) * ‖x‖ ^ ((1 - p₂) * β) =
      (v x) ^ (-p₂) * ‖x‖ ^ β := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [steinWeissAuxS_of_ne_zero α β p₁ Λ u v hx,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg x) _) (h.nonneg_right x),
    ← Real.rpow_mul (norm_nonneg x), mul_right_comm, ← Real.rpow_add hxpos]
  have hexp : -β * -p₂ + (1 - p₂) * β = β := by ring
  rw [hexp, mul_comm]

/-- For a pointwise positive Stein–Weiss solution pair with $\beta \ge 0$ and $p_2 > 1$,
$s(x)^{-p_2} \|x\|^{(1 - p_2) \beta} = v(x)^{-p_2} \|x\|^\beta$ holds for all
$x \in \mathbb{R}^n$. -/
theorem IsPositiveSteinWeissSolution.rpow_steinWeissAuxS_mul {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hβ : 0 ≤ β) (hp₂ : 1 < p₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    (steinWeissAuxS α β p₁ Λ u v x) ^ (-p₂) * ‖x‖ ^ ((1 - p₂) * β) =
      (v x) ^ (-p₂) * ‖x‖ ^ β := by
  by_cases hx : x = 0
  · subst hx
    rcases hβ.eq_or_lt with rfl | hβpos
    · simp [h.eq_right 0, h.steinWeissAuxS_eq 0]
    · have h1 : (1 - p₂) * β ≠ 0 := mul_ne_zero (by linarith) hβpos.ne'
      simp [Real.zero_rpow h1, Real.zero_rpow hβpos.ne']
  · exact h.rpow_steinWeissAuxS_mul_of_ne_zero hx

/-- When $\alpha > 0$, any pointwise positive Stein–Weiss solution satisfies $u(0) = 0$. -/
theorem IsPositiveSteinWeissSolution.left_zero {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hα : 0 < α) :
    u 0 = 0 := by
  rw [h.eq_left 0, norm_zero, Real.zero_rpow hα.ne', zero_mul]

/-- When $\beta > 0$, any pointwise positive Stein–Weiss solution satisfies $v(0) = 0$. -/
theorem IsPositiveSteinWeissSolution.right_zero {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hβ : 0 < β) :
    v 0 = 0 :=
  h.symm.left_zero hβ

/-- When $\alpha > 0$, the auxiliary function $w$ of any pointwise positive Stein–Weiss solution
vanishes at the origin. -/
theorem IsPositiveSteinWeissSolution.steinWeissAuxW_zero {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hα : 0 < α) :
    steinWeissAuxW α p₁ u 0 = 0 := by
  rw [steinWeissAuxW_def, h.left_zero hα, mul_zero]

/-- For a pointwise positive Stein–Weiss solution pair, $t(x) > 0$ for all $x \neq 0$. -/
theorem IsPositiveSteinWeissSolution.steinWeissAuxT_pos_of_ne_zero {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) : 0 < steinWeissAuxT α β p₂ Λ u v x := by
  rw [steinWeissAuxT_of_ne_zero α β p₂ Λ u v hx]
  exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _) (h.pos_left hx)

/-- For a pointwise positive Stein–Weiss solution pair, $s(x) > 0$ for all $x \neq 0$. -/
theorem IsPositiveSteinWeissSolution.steinWeissAuxS_pos_of_ne_zero {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) : 0 < steinWeissAuxS α β p₁ Λ u v x :=
  h.symm.steinWeissAuxT_pos_of_ne_zero hx

/-- For a pointwise positive Stein–Weiss solution pair, $w(x) > 0$ for all $x \neq 0$. -/
theorem IsPositiveSteinWeissSolution.steinWeissAuxW_pos_of_ne_zero {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) : 0 < steinWeissAuxW α p₁ u x :=
  mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _) (h.pos_left hx)

end AuxFunctions

end Papers.arxiv_2607_05922
