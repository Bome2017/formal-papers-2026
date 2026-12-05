module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Trí Minh Lê,
"Power-law asymptotics of fractional L^p polar projection bodies",
arXiv:2601.05153 (v1), https://arxiv.org/abs/2601.05153.
Original paper copyright (c) 2026 Trí Minh Lê, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2601_05153/README.md.
-/

public import Papers.arxiv_2601_05153.GaugeConvergence
public import PaperLib.Analysis.Sobolev.AnisotropicPolyaSzego.PolyaSzego

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Asymmetric Polar Projection Definitions, Dualities, and Endpoint Regularity

This module defines the positive and negative asymmetric $s$-fractional and classical $L^p$ and
$L\infty$ polar projection gauges and bodies on a finite-dimensional real inner product space $E$,
establishes sign-reversal and central-reflection dualities together with comparisons to the
symmetric gauges, and proves star-body regularity, convexity, and compactness for the endpoint and
classical asymmetric bodies $\Pi^*_{\infty,\pm} u$ and $\Pi^*_{p,\pm} u$ under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2601_05153.lpPolarPosGauge`, `Papers.arxiv_2601_05153.lpPolarNegGauge`,
  `Papers.arxiv_2601_05153.lpPolarPosBody`, `Papers.arxiv_2601_05153.lpPolarNegBody`:
  classical asymmetric $L^p$ polar projection gauges and bodies $\Pi^*_{p,\pm} u$.
* `Papers.arxiv_2601_05153.linftyPolarPosGauge`, `Papers.arxiv_2601_05153.linftyPolarNegGauge`,
  `Papers.arxiv_2601_05153.linftyPolarPosBody`, `Papers.arxiv_2601_05153.linftyPolarNegBody`:
  endpoint asymmetric $L^\infty$ polar projection gauges and bodies $\Pi^*_{\infty,\pm} u$.
* `Papers.arxiv_2601_05153.fracLpPolarPosGauge`, `Papers.arxiv_2601_05153.fracLpPolarNegGauge`,
  `Papers.arxiv_2601_05153.fracLpPolarPosBody`, `Papers.arxiv_2601_05153.fracLpPolarNegBody`:
  asymmetric $s$-fractional $L^p$ polar projection gauges and bodies $\Pi^{*,s}_{p,\pm} f$.
* `Papers.arxiv_2601_05153.fracLinftyPolarPosGauge`,
  `Papers.arxiv_2601_05153.fracLinftyPolarNegGauge`,
  `Papers.arxiv_2601_05153.fracLinftyPolarPosBody`,
  `Papers.arxiv_2601_05153.fracLinftyPolarNegBody`:
  asymmetric $s$-fractional $L\infty$ polar projection gauges and bodies
  $\Pi^{*,s}_{\infty,\pm} f$.
* `Papers.arxiv_2601_05153.isBoundedStarBody_linftyPolarPosBody`,
  `Papers.arxiv_2601_05153.isBoundedStarBody_linftyPolarNegBody`,
  `Papers.arxiv_2601_05153.isBoundedStarBody_lpPolarPosBody`,
  `Papers.arxiv_2601_05153.isBoundedStarBody_lpPolarNegBody`:
  star-body regularity, convexity, and compactness for $\Pi^*_{\infty,\pm} u$ and
  $\Pi^*_{p,\pm} u$.

## Source correspondence

* `arXiv:2601.05153v1`, `\label{sec:asymmetric}`:
  * Asymmetric polar projection body definitions: `lpPolarPosGauge`, `lpPolarNegGauge`,
    `lpPolarPosBody`, `lpPolarNegBody`, `linftyPolarPosGauge`, `linftyPolarNegGauge`,
    `linftyPolarPosBody`, `linftyPolarNegBody`, `fracLpPolarPosGauge`, `fracLpPolarNegGauge`,
    `fracLpPolarPosBody`, `fracLpPolarNegBody`, `fracLinftyPolarPosGauge`,
    `fracLinftyPolarNegGauge`, `fracLinftyPolarPosBody`, `fracLinftyPolarNegBody`.
  * `\label{lem.exist.pm}` (part (iii)): `isBoundedStarBody_linftyPolarPosBody`,
    `isBoundedStarBody_linftyPolarNegBody`, `zero_mem_interior_linftyPolarPosBody`,
    `zero_mem_interior_linftyPolarNegBody`, `isBoundedStarBody_lpPolarPosBody`,
    `isBoundedStarBody_lpPolarNegBody`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2601_05153

open AnisotropicSobolev
/-! ### 1. Asymmetric polar projection gauges, bodies, and sign/reflection dualities -/

section FracLinftyAsymBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive asymmetric $s$-fractional $L\infty$ polar projection gauge
$\|\xi\|_{\Pi^{*,s}_{\infty,+} f} =
  (\sup_{(x, t) \in E \times (0, \infty)} (f(x + t\xi) - f(x))_+ / t^s)^{1/s}$. -/
def fracLinftyPolarPosGauge (s : ℝ) (f : E → ℝ) (ξ : E) : ℝ :=
  (sSup ((fun q : E × {t : ℝ // 0 < t} ↦ max (f (q.1 + q.2.1 • ξ) - f q.1) 0 / q.2.1 ^ s) ''
    Set.univ)) ^ (1 / s)

/-- Negative asymmetric $s$-fractional $L\infty$ polar projection gauge
$\|\xi\|_{\Pi^{*,s}_{\infty,-} f} =
  (\sup_{(x, t) \in E \times (0, \infty)} (f(x + t\xi) - f(x))_- / t^s)^{1/s}$. -/
def fracLinftyPolarNegGauge (s : ℝ) (f : E → ℝ) (ξ : E) : ℝ :=
  (sSup ((fun q : E × {t : ℝ // 0 < t} ↦
    max (-(f (q.1 + q.2.1 • ξ) - f q.1)) 0 / q.2.1 ^ s) '' Set.univ)) ^ (1 / s)

/-- Positive asymmetric $s$-fractional $L\infty$ polar projection body
$\Pi^{*,s}_{\infty,+} f = \{\xi \mid \|\xi\|_{\Pi^{*,s}_{\infty,+} f} \le 1\}$. -/
def fracLinftyPolarPosBody (s : ℝ) (f : E → ℝ) : Set E :=
  {ξ : E | fracLinftyPolarPosGauge s f ξ ≤ 1}

/-- Negative asymmetric $s$-fractional $L\infty$ polar projection body
$\Pi^{*,s}_{\infty,-} f = \{\xi \mid \|\xi\|_{\Pi^{*,s}_{\infty,-} f} \le 1\}$. -/
def fracLinftyPolarNegBody (s : ℝ) (f : E → ℝ) : Set E :=
  {ξ : E | fracLinftyPolarNegGauge s f ξ ≤ 1}

theorem fracLinftyPolarPosGauge_def (s : ℝ) (f : E → ℝ) (ξ : E) :
    fracLinftyPolarPosGauge s f ξ =
      (sSup ((fun q : E × {t : ℝ // 0 < t} ↦ max (f (q.1 + q.2.1 • ξ) - f q.1) 0 / q.2.1 ^ s) ''
        Set.univ)) ^ (1 / s) := rfl

theorem fracLinftyPolarNegGauge_def (s : ℝ) (f : E → ℝ) (ξ : E) :
    fracLinftyPolarNegGauge s f ξ =
      (sSup ((fun q : E × {t : ℝ // 0 < t} ↦
        max (-(f (q.1 + q.2.1 • ξ) - f q.1)) 0 / q.2.1 ^ s) '' Set.univ)) ^ (1 / s) := rfl

theorem fracLinftyPolarPosBody_def (s : ℝ) (f : E → ℝ) :
    fracLinftyPolarPosBody s f = {ξ : E | fracLinftyPolarPosGauge s f ξ ≤ 1} := rfl

theorem fracLinftyPolarNegBody_def (s : ℝ) (f : E → ℝ) :
    fracLinftyPolarNegBody s f = {ξ : E | fracLinftyPolarNegGauge s f ξ ≤ 1} := rfl

@[simp, grind =]
theorem mem_fracLinftyPolarPosBody_iff {s : ℝ} {f : E → ℝ} {ξ : E} :
    ξ ∈ fracLinftyPolarPosBody s f ↔ fracLinftyPolarPosGauge s f ξ ≤ 1 := Iff.rfl

@[simp, grind =]
theorem mem_fracLinftyPolarNegBody_iff {s : ℝ} {f : E → ℝ} {ξ : E} :
    ξ ∈ fracLinftyPolarNegBody s f ↔ fracLinftyPolarNegGauge s f ξ ≤ 1 := Iff.rfl

/-- Sign-reversal duality: negating `f` swaps `fracLinftyPolarNegGauge` and
`fracLinftyPolarPosGauge`. -/
theorem fracLinftyPolarNegGauge_eq_pos_neg (s : ℝ) (f : E → ℝ) (ξ : E) :
    fracLinftyPolarNegGauge s f ξ = fracLinftyPolarPosGauge s (-f) ξ := by
  rw [fracLinftyPolarNegGauge_def, fracLinftyPolarPosGauge_def]
  congr 2; ext y; simp [sub_eq_add_neg, add_comm]

theorem fracLinftyPolarNegBody_eq_pos_neg (s : ℝ) (f : E → ℝ) :
    fracLinftyPolarNegBody s f = fracLinftyPolarPosBody s (-f) := by
  ext ξ; simp [fracLinftyPolarNegGauge_eq_pos_neg]

@[simp, grind =]
theorem fracLinftyPolarPosGauge_neg (s : ℝ) (f : E → ℝ) (ξ : E) :
    fracLinftyPolarPosGauge s f (-ξ) = fracLinftyPolarNegGauge s f ξ := by
  rw [fracLinftyPolarPosGauge_def, fracLinftyPolarNegGauge_def]
  congr 2; ext y; simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨⟨x, t⟩, hy⟩ ↦ ⟨⟨x - t.1 • ξ, t⟩, by
      simpa only [sub_add_cancel, smul_neg, ← sub_eq_add_neg, neg_sub] using hy⟩,
    fun ⟨⟨x, t⟩, hy⟩ ↦ ⟨⟨x + t.1 • ξ, t⟩, by
      simpa only [smul_neg, add_neg_cancel_right, neg_sub] using hy⟩⟩

@[simp, grind =]
theorem fracLinftyPolarNegGauge_neg (s : ℝ) (f : E → ℝ) (ξ : E) :
    fracLinftyPolarNegGauge s f (-ξ) = fracLinftyPolarPosGauge s f ξ := by
  rw [← fracLinftyPolarPosGauge_neg, neg_neg]

@[simp, grind =]
theorem neg_fracLinftyPolarPosBody (s : ℝ) (f : E → ℝ) :
    -fracLinftyPolarPosBody s f = fracLinftyPolarNegBody s f := by
  ext ξ; simp [Set.mem_neg]

@[simp, grind =]
theorem neg_fracLinftyPolarNegBody (s : ℝ) (f : E → ℝ) :
    -fracLinftyPolarNegBody s f = fracLinftyPolarPosBody s f := by
  ext ξ; simp [Set.mem_neg]

private theorem sSup_fracLinftyPosQuotient_nonneg (s : ℝ) (f : E → ℝ) (ξ : E) :
    0 ≤ sSup ((fun q : E × {t : ℝ // 0 < t} ↦
      max (f (q.1 + q.2.1 • ξ) - f q.1) 0 / q.2.1 ^ s) '' Set.univ) :=
  Real.sSup_nonneg <| by
    rintro _ ⟨q, -, rfl⟩
    exact div_nonneg (le_max_right _ _) (Real.rpow_nonneg q.2.2.le s)

theorem fracLinftyPolarPosGauge_nonneg (s : ℝ) (f : E → ℝ) (ξ : E) :
    0 ≤ fracLinftyPolarPosGauge s f ξ :=
  Real.rpow_nonneg (sSup_fracLinftyPosQuotient_nonneg s f ξ) (1 / s)

theorem fracLinftyPolarNegGauge_nonneg (s : ℝ) (f : E → ℝ) (ξ : E) :
    0 ≤ fracLinftyPolarNegGauge s f ξ := by
  rw [← fracLinftyPolarPosGauge_neg]; exact fracLinftyPolarPosGauge_nonneg s f (-ξ)

@[simp, grind =]
theorem fracLinftyPolarPosGauge_zero {s : ℝ} (hs : s ≠ 0) (f : E → ℝ) :
    fracLinftyPolarPosGauge s f 0 = 0 := by
  have himg : ((fun q : E × {t : ℝ // 0 < t} ↦
      max (f (q.1 + q.2.1 • (0 : E)) - f q.1) 0 / q.2.1 ^ s) '' Set.univ) = {(0 : ℝ)} := by
    ext y
    simp only [mem_image, mem_univ, true_and, smul_zero, add_zero, sub_self, max_self, zero_div,
      mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun hy ↦ ⟨((0 : E), ⟨1, zero_lt_one⟩), hy.symm⟩⟩
  rw [fracLinftyPolarPosGauge_def, himg, csSup_singleton, Real.zero_rpow (one_div_ne_zero hs)]

@[simp, grind =]
theorem fracLinftyPolarNegGauge_zero {s : ℝ} (hs : s ≠ 0) (f : E → ℝ) :
    fracLinftyPolarNegGauge s f 0 = 0 := by
  rw [← fracLinftyPolarPosGauge_neg, neg_zero, fracLinftyPolarPosGauge_zero hs]

/-- Positive $1$-homogeneity of `fracLinftyPolarPosGauge` for $s > 0$. -/
theorem fracLinftyPolarPosGauge_smul_pos {s : ℝ} (hs : 0 < s) (f : E → ℝ) {c : ℝ} (hc : 0 < c)
    (ξ : E) :
    fracLinftyPolarPosGauge s f (c • ξ) = c * fracLinftyPolarPosGauge s f ξ := by
  set S : E → Set ℝ := fun η ↦
    (fun q : E × {t : ℝ // 0 < t} ↦ max (f (q.1 + q.2.1 • η) - f q.1) 0 / q.2.1 ^ s) '' Set.univ
  have hcs : c ^ s ≠ 0 := (Real.rpow_pos_of_pos hc s).ne'
  have hset : S (c • ξ) = (c ^ s) • S ξ := by
    ext y; simp only [S, mem_image, mem_univ, true_and, mem_smul_set, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, t⟩, rfl⟩
      refine ⟨max (f (x + (c * t.1) • ξ) - f x) 0 / (c * t.1) ^ s,
        ⟨⟨x, ⟨c * t.1, mul_pos hc t.2⟩⟩, rfl⟩, ?_⟩
      rw [Real.mul_rpow hc.le t.2.le, ← smul_smul, smul_comm c t.1 ξ]; field_simp [hcs]
    · rintro ⟨_, ⟨⟨x, r⟩, rfl⟩, rfl⟩
      refine ⟨⟨x, ⟨c⁻¹ * r.1, mul_pos (inv_pos.2 hc) r.2⟩⟩, ?_⟩
      have hcr : (c⁻¹ * r.1) • (c • ξ) = r.1 • ξ := by
        rw [smul_smul, mul_comm c⁻¹ r.1, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
      rw [hcr, Real.mul_rpow (inv_nonneg.2 hc.le) r.2.le, Real.inv_rpow hc.le]; field_simp [hcs]
  change (sSup (S (c • ξ))) ^ (1 / s) = c * (sSup (S ξ)) ^ (1 / s)
  rw [hset, Real.sSup_smul_of_nonneg (Real.rpow_nonneg hc.le s), smul_eq_mul,
    Real.mul_rpow (Real.rpow_nonneg hc.le s) (sSup_fracLinftyPosQuotient_nonneg s f ξ),
    ← Real.rpow_mul hc.le, mul_one_div_cancel hs.ne', Real.rpow_one]

theorem fracLinftyPolarNegGauge_smul_pos {s : ℝ} (hs : 0 < s) (f : E → ℝ) {c : ℝ} (hc : 0 < c)
    (ξ : E) :
    fracLinftyPolarNegGauge s f (c • ξ) = c * fracLinftyPolarNegGauge s f ξ := by
  rw [← fracLinftyPolarPosGauge_neg, ← smul_neg, fracLinftyPolarPosGauge_smul_pos hs f hc,
    fracLinftyPolarPosGauge_neg]

theorem fracLinftyPolarPosGauge_rpow {s : ℝ} (hs : s ≠ 0) (f : E → ℝ) (ξ : E) :
    fracLinftyPolarPosGauge s f ξ ^ s =
      sSup ((fun q : E × {t : ℝ // 0 < t} ↦
        max (f (q.1 + q.2.1 • ξ) - f q.1) 0 / q.2.1 ^ s) '' Set.univ) := by
  rw [fracLinftyPolarPosGauge_def, ← Real.rpow_mul (sSup_fracLinftyPosQuotient_nonneg s f ξ),
    one_div_mul_cancel hs, Real.rpow_one]

theorem fracLinftyPolarNegGauge_rpow {s : ℝ} (hs : s ≠ 0) (f : E → ℝ) (ξ : E) :
    fracLinftyPolarNegGauge s f ξ ^ s =
      sSup ((fun q : E × {t : ℝ // 0 < t} ↦
        max (-(f (q.1 + q.2.1 • ξ) - f q.1)) 0 / q.2.1 ^ s) '' Set.univ) := by
  have hnn : 0 ≤ sSup ((fun q : E × {t : ℝ // 0 < t} ↦
      max (-(f (q.1 + q.2.1 • ξ) - f q.1)) 0 / q.2.1 ^ s) '' Set.univ) :=
    Real.sSup_nonneg <| by
      rintro _ ⟨q, -, rfl⟩
      exact div_nonneg (le_max_right _ _) (Real.rpow_nonneg q.2.2.le s)
  rw [fracLinftyPolarNegGauge_def, ← Real.rpow_mul hnn, one_div_mul_cancel hs, Real.rpow_one]

@[simp, grind =]
theorem toReal_erayGauge_fracLinftyPolarPosBody {s : ℝ} (hs : 0 < s) (f : E → ℝ) (ξ : E) :
    (Convex.erayGauge (fracLinftyPolarPosBody s f) ξ).toReal = fracLinftyPolarPosGauge s f ξ :=
  Convex.toReal_erayGauge_setOf_le_one (fracLinftyPolarPosGauge_nonneg s f)
    (fun _ hc y ↦ fracLinftyPolarPosGauge_smul_pos hs f hc y) ξ

@[simp, grind =]
theorem toReal_erayGauge_fracLinftyPolarNegBody {s : ℝ} (hs : 0 < s) (f : E → ℝ) (ξ : E) :
    (Convex.erayGauge (fracLinftyPolarNegBody s f) ξ).toReal = fracLinftyPolarNegGauge s f ξ :=
  Convex.toReal_erayGauge_setOf_le_one (fracLinftyPolarNegGauge_nonneg s f)
    (fun _ hc y ↦ fracLinftyPolarNegGauge_smul_pos hs f hc y) ξ

end FracLinftyAsymBasic

section LpPolarAsymBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- Positive classical $L^p$ polar projection gauge
$\|\xi\|_{\Pi^*_{p,+} u} = (\int_E \langle \nabla u(x), \xi \rangle_+^p \, dx)^{1/p}$. -/
def lpPolarPosGauge (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) (ξ : E) : ℝ :=
  (∫ x : E, max ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ 0 ^ p ∂(volume : Measure E)) ^ (1 / p)

/-- Negative classical $L^p$ polar projection gauge
$\|\xi\|_{\Pi^*_{p,-} u} = (\int_E \langle \nabla u(x), \xi \rangle_-^p \, dx)^{1/p}$. -/
def lpPolarNegGauge (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) (ξ : E) : ℝ :=
  (∫ x : E, max (-⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) 0 ^ p ∂(volume : Measure E)) ^ (1 / p)

/-- Positive classical $L^p$ polar projection body
$\Pi^*_{p,+} u = \{\xi \mid \|\xi\|_{\Pi^*_{p,+} u} \le 1\}$. -/
def lpPolarPosBody (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) : Set E :=
  {ξ : E | lpPolarPosGauge p u ξ ≤ 1}

/-- Negative classical $L^p$ polar projection body
$\Pi^*_{p,-} u = \{\xi \mid \|\xi\|_{\Pi^*_{p,-} u} \le 1\}$. -/
def lpPolarNegBody (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) : Set E :=
  {ξ : E | lpPolarNegGauge p u ξ ≤ 1}

theorem lpPolarPosGauge_def (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) (ξ : E) :
    lpPolarPosGauge p u ξ =
      (∫ x : E, max ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ 0 ^ p ∂(volume : Measure E)) ^ (1 / p) := rfl

theorem lpPolarNegGauge_def (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) (ξ : E) :
    lpPolarNegGauge p u ξ =
      (∫ x : E, max (-⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) 0 ^ p ∂(volume : Measure E)) ^ (1 / p) :=
  rfl

theorem lpPolarPosBody_def (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) :
    lpPolarPosBody p u = {ξ : E | lpPolarPosGauge p u ξ ≤ 1} := rfl

theorem lpPolarNegBody_def (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) :
    lpPolarNegBody p u = {ξ : E | lpPolarNegGauge p u ξ ≤ 1} := rfl

@[simp, grind =]
theorem mem_lpPolarPosBody_iff {p : ℝ} {u : TauCeti.W1p (volume : Measure E) ⊤ q} {ξ : E} :
    ξ ∈ lpPolarPosBody p u ↔ lpPolarPosGauge p u ξ ≤ 1 := Iff.rfl

@[simp, grind =]
theorem mem_lpPolarNegBody_iff {p : ℝ} {u : TauCeti.W1p (volume : Measure E) ⊤ q} {ξ : E} :
    ξ ∈ lpPolarNegBody p u ↔ lpPolarNegGauge p u ξ ≤ 1 := Iff.rfl

private theorem gradient_neg_ae_volume (u : TauCeti.W1p (volume : Measure E) ⊤ q) :
    (TauCeti.W1p.gradient (-u) : E → E) =ᵐ[volume] -(TauCeti.W1p.gradient u : E → E) := by
  rw [TauCeti.W1p.gradient_neg]
  exact (Lp.coeFn_neg (TauCeti.W1p.gradient u)).filter_mono (ae_mono (by simp))

/-- Sign-reversal duality: negating `u` swaps `lpPolarNegGauge` and `lpPolarPosGauge`. -/
theorem lpPolarNegGauge_eq_pos_neg (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) (ξ : E) :
    lpPolarNegGauge p u ξ = lpPolarPosGauge p (-u) ξ := by
  rw [lpPolarNegGauge_def, lpPolarPosGauge_def]; congr 1
  refine integral_congr_ae ?_
  filter_upwards [gradient_neg_ae_volume u] with x hx
  simp [hx]

theorem lpPolarNegBody_eq_pos_neg (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) :
    lpPolarNegBody p u = lpPolarPosBody p (-u) := by
  ext ξ; simp [lpPolarNegGauge_eq_pos_neg]

@[simp, grind =]
theorem lpPolarPosGauge_neg (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) (ξ : E) :
    lpPolarPosGauge p u (-ξ) = lpPolarNegGauge p u ξ := by
  simp [lpPolarPosGauge_def, lpPolarNegGauge_def, inner_neg_right]

@[simp, grind =]
theorem lpPolarNegGauge_neg (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) (ξ : E) :
    lpPolarNegGauge p u (-ξ) = lpPolarPosGauge p u ξ := by
  rw [← lpPolarPosGauge_neg, neg_neg]

@[simp, grind =]
theorem neg_lpPolarPosBody (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) :
    -lpPolarPosBody p u = lpPolarNegBody p u := by
  ext ξ; simp [Set.mem_neg]

@[simp, grind =]
theorem neg_lpPolarNegBody (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) :
    -lpPolarNegBody p u = lpPolarPosBody p u := by
  ext ξ; simp [Set.mem_neg]

theorem lpPolarPosGauge_nonneg (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) (ξ : E) :
    0 ≤ lpPolarPosGauge p u ξ :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p) (1 / p)

theorem lpPolarNegGauge_nonneg (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) (ξ : E) :
    0 ≤ lpPolarNegGauge p u ξ := by
  rw [← lpPolarPosGauge_neg]; exact lpPolarPosGauge_nonneg p u (-ξ)

@[simp, grind =]
theorem lpPolarPosGauge_zero {p : ℝ} (hp : p ≠ 0) (u : TauCeti.W1p (volume : Measure E) ⊤ q) :
    lpPolarPosGauge p u 0 = 0 := by
  simp [lpPolarPosGauge_def, Real.zero_rpow hp, Real.zero_rpow (inv_ne_zero hp)]

@[simp, grind =]
theorem lpPolarNegGauge_zero {p : ℝ} (hp : p ≠ 0) (u : TauCeti.W1p (volume : Measure E) ⊤ q) :
    lpPolarNegGauge p u 0 = 0 := by
  rw [← lpPolarPosGauge_neg, neg_zero, lpPolarPosGauge_zero hp]

/-- Positive $1$-homogeneity of `lpPolarPosGauge` for $p > 0$. -/
theorem lpPolarPosGauge_smul_pos {p : ℝ} (hp : 0 < p) (u : TauCeti.W1p (volume : Measure E) ⊤ q)
    {c : ℝ} (hc : 0 < c) (ξ : E) :
    lpPolarPosGauge p u (c • ξ) = c * lpPolarPosGauge p u ξ := by
  have hfun : (fun x : E ↦ max ⟪TauCeti.W1p.gradient u x, c • ξ⟫_ℝ 0 ^ p) =
      fun x : E ↦ c ^ p * max ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ 0 ^ p := by
    ext x
    have hmax : max (c * ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) 0 =
        c * max ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ 0 := by
      simpa using (mul_max_of_nonneg ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ 0 hc.le).symm
    rw [inner_smul_right, hmax, Real.mul_rpow hc.le (le_max_right _ _)]
  rw [lpPolarPosGauge_def, lpPolarPosGauge_def, hfun, integral_const_mul,
    Real.mul_rpow (Real.rpow_nonneg hc.le p)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p),
    ← Real.rpow_mul hc.le, mul_one_div_cancel hp.ne', Real.rpow_one]

theorem lpPolarNegGauge_smul_pos {p : ℝ} (hp : 0 < p) (u : TauCeti.W1p (volume : Measure E) ⊤ q)
    {c : ℝ} (hc : 0 < c) (ξ : E) :
    lpPolarNegGauge p u (c • ξ) = c * lpPolarNegGauge p u ξ := by
  rw [← lpPolarPosGauge_neg, ← smul_neg, lpPolarPosGauge_smul_pos hp u hc, lpPolarPosGauge_neg]

theorem lpPolarPosGauge_rpow {p : ℝ} (hp : p ≠ 0) (u : TauCeti.W1p (volume : Measure E) ⊤ q)
    (ξ : E) :
    lpPolarPosGauge p u ξ ^ p =
      ∫ x : E, max ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ 0 ^ p ∂(volume : Measure E) := by
  rw [lpPolarPosGauge_def,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p),
    one_div_mul_cancel hp, Real.rpow_one]

theorem lpPolarNegGauge_rpow {p : ℝ} (hp : p ≠ 0) (u : TauCeti.W1p (volume : Measure E) ⊤ q)
    (ξ : E) :
    lpPolarNegGauge p u ξ ^ p =
      ∫ x : E, max (-⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) 0 ^ p ∂(volume : Measure E) := by
  rw [lpPolarNegGauge_def,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p),
    one_div_mul_cancel hp, Real.rpow_one]

@[simp, grind =]
theorem toReal_erayGauge_lpPolarPosBody {p : ℝ} (hp : 0 < p)
    (u : TauCeti.W1p (volume : Measure E) ⊤ q) (ξ : E) :
    (Convex.erayGauge (lpPolarPosBody p u) ξ).toReal = lpPolarPosGauge p u ξ :=
  Convex.toReal_erayGauge_setOf_le_one (lpPolarPosGauge_nonneg p u)
    (fun _ hc y ↦ lpPolarPosGauge_smul_pos hp u hc y) ξ

@[simp, grind =]
theorem toReal_erayGauge_lpPolarNegBody {p : ℝ} (hp : 0 < p)
    (u : TauCeti.W1p (volume : Measure E) ⊤ q) (ξ : E) :
    (Convex.erayGauge (lpPolarNegBody p u) ξ).toReal = lpPolarNegGauge p u ξ :=
  Convex.toReal_erayGauge_setOf_le_one (lpPolarNegGauge_nonneg p u)
    (fun _ hc y ↦ lpPolarNegGauge_smul_pos hp u hc y) ξ

end LpPolarAsymBasic

section MeasurePolarAsymBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Positive asymmetric $s$-fractional $L^p$ polar projection gauge
$\|\xi\|_{\Pi^{*,s}_{p,+} f} =
  (p(1-s) \int_0^\infty t^{-ps-1} \int_E (f(x + t\xi) - f(x))_+^p \, dx \, dt)^{1/(ps)}$. -/
def fracLpPolarPosGauge (s p : ℝ) (f : E → ℝ) (ξ : E) : ℝ :=
  (p * (1 - s) * ∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
    ∫ x : E, max (f (x + t • ξ) - f x) 0 ^ p ∂(volume : Measure E)) ^ (1 / (p * s))

/-- Negative asymmetric $s$-fractional $L^p$ polar projection gauge
$\|\xi\|_{\Pi^{*,s}_{p,-} f} =
  (p(1-s) \int_0^\infty t^{-ps-1} \int_E (f(x + t\xi) - f(x))_-^p \, dx \, dt)^{1/(ps)}$. -/
def fracLpPolarNegGauge (s p : ℝ) (f : E → ℝ) (ξ : E) : ℝ :=
  (p * (1 - s) * ∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
    ∫ x : E, max (-(f (x + t • ξ) - f x)) 0 ^ p ∂(volume : Measure E)) ^ (1 / (p * s))

/-- Positive asymmetric $s$-fractional $L^p$ polar projection body
$\Pi^{*,s}_{p,+} f = \{\xi \mid \|\xi\|_{\Pi^{*,s}_{p,+} f} \le 1\}$. -/
def fracLpPolarPosBody (s p : ℝ) (f : E → ℝ) : Set E :=
  {ξ : E | fracLpPolarPosGauge s p f ξ ≤ 1}

/-- Negative asymmetric $s$-fractional $L^p$ polar projection body
$\Pi^{*,s}_{p,-} f = \{\xi \mid \|\xi\|_{\Pi^{*,s}_{p,-} f} \le 1\}$. -/
def fracLpPolarNegBody (s p : ℝ) (f : E → ℝ) : Set E :=
  {ξ : E | fracLpPolarNegGauge s p f ξ ≤ 1}

/-- Positive endpoint $L\infty$ polar projection gauge
$\|\xi\|_{\Pi^*_{\infty,+} u} = \mathrm{ess\,sup}_{x \in E} \langle \nabla u(x), \xi \rangle_+$. -/
def linftyPolarPosGauge (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) : ℝ :=
  (eLpNorm (fun x : E ↦ max ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ 0) ⊤ (volume : Measure E)).toReal

/-- Negative endpoint $L\infty$ polar projection gauge
$\|\xi\|_{\Pi^*_{\infty,-} u} = \mathrm{ess\,sup}_{x \in E} \langle \nabla u(x), \xi \rangle_-$. -/
def linftyPolarNegGauge (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) : ℝ :=
  (eLpNorm (fun x : E ↦ max (-⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) 0) ⊤ (volume : Measure E)).toReal

/-- Positive endpoint $L\infty$ polar projection body
$\Pi^*_{\infty,+} u = \{\xi \mid \|\xi\|_{\Pi^*_{\infty,+} u} \le 1\}$. -/
def linftyPolarPosBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) : Set E :=
  {ξ : E | linftyPolarPosGauge u ξ ≤ 1}

/-- Negative endpoint $L\infty$ polar projection body
$\Pi^*_{\infty,-} u = \{\xi \mid \|\xi\|_{\Pi^*_{\infty,-} u} \le 1\}$. -/
def linftyPolarNegBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) : Set E :=
  {ξ : E | linftyPolarNegGauge u ξ ≤ 1}

theorem fracLpPolarPosGauge_def (s p : ℝ) (f : E → ℝ) (ξ : E) :
    fracLpPolarPosGauge s p f ξ =
      (p * (1 - s) * ∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
        ∫ x : E, max (f (x + t • ξ) - f x) 0 ^ p ∂(volume : Measure E)) ^ (1 / (p * s)) := rfl

theorem fracLpPolarNegGauge_def (s p : ℝ) (f : E → ℝ) (ξ : E) :
    fracLpPolarNegGauge s p f ξ =
      (p * (1 - s) * ∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
        ∫ x : E, max (-(f (x + t • ξ) - f x)) 0 ^ p ∂(volume : Measure E)) ^ (1 / (p * s)) := rfl

theorem fracLpPolarPosBody_def (s p : ℝ) (f : E → ℝ) :
    fracLpPolarPosBody s p f = {ξ : E | fracLpPolarPosGauge s p f ξ ≤ 1} := rfl

theorem fracLpPolarNegBody_def (s p : ℝ) (f : E → ℝ) :
    fracLpPolarNegBody s p f = {ξ : E | fracLpPolarNegGauge s p f ξ ≤ 1} := rfl

@[simp, grind =]
theorem mem_fracLpPolarPosBody_iff {s p : ℝ} {f : E → ℝ} {ξ : E} :
    ξ ∈ fracLpPolarPosBody s p f ↔ fracLpPolarPosGauge s p f ξ ≤ 1 := Iff.rfl

@[simp, grind =]
theorem mem_fracLpPolarNegBody_iff {s p : ℝ} {f : E → ℝ} {ξ : E} :
    ξ ∈ fracLpPolarNegBody s p f ↔ fracLpPolarNegGauge s p f ξ ≤ 1 := Iff.rfl

theorem linftyPolarPosGauge_def (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    linftyPolarPosGauge u ξ =
      (eLpNorm (fun x : E ↦ max ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ 0) ⊤
        (volume : Measure E)).toReal := rfl

theorem linftyPolarNegGauge_def (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    linftyPolarNegGauge u ξ =
      (eLpNorm (fun x : E ↦ max (-⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) 0) ⊤
        (volume : Measure E)).toReal := rfl

theorem linftyPolarPosBody_def (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    linftyPolarPosBody u = {ξ : E | linftyPolarPosGauge u ξ ≤ 1} := rfl

theorem linftyPolarNegBody_def (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    linftyPolarNegBody u = {ξ : E | linftyPolarNegGauge u ξ ≤ 1} := rfl

@[simp, grind =]
theorem mem_linftyPolarPosBody_iff {u : TauCeti.W1p (volume : Measure E) ⊤ ∞} {ξ : E} :
    ξ ∈ linftyPolarPosBody u ↔ linftyPolarPosGauge u ξ ≤ 1 := Iff.rfl

@[simp, grind =]
theorem mem_linftyPolarNegBody_iff {u : TauCeti.W1p (volume : Measure E) ⊤ ∞} {ξ : E} :
    ξ ∈ linftyPolarNegBody u ↔ linftyPolarNegGauge u ξ ≤ 1 := Iff.rfl

/-- Sign-reversal duality: negating `f` swaps `fracLpPolarNegGauge` and `fracLpPolarPosGauge`. -/
theorem fracLpPolarNegGauge_eq_pos_neg (s p : ℝ) (f : E → ℝ) (ξ : E) :
    fracLpPolarNegGauge s p f ξ = fracLpPolarPosGauge s p (-f) ξ := by
  rw [fracLpPolarNegGauge_def, fracLpPolarPosGauge_def]; congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  congr 1
  exact integral_congr_ae (.of_forall fun x ↦ by simp [sub_eq_add_neg, add_comm])

theorem fracLpPolarNegBody_eq_pos_neg (s p : ℝ) (f : E → ℝ) :
    fracLpPolarNegBody s p f = fracLpPolarPosBody s p (-f) := by
  ext ξ; simp [fracLpPolarNegGauge_eq_pos_neg]

@[simp, grind =]
theorem fracLpPolarPosGauge_neg (s p : ℝ) (f : E → ℝ) (ξ : E) :
    fracLpPolarPosGauge s p f (-ξ) = fracLpPolarNegGauge s p f ξ := by
  rw [fracLpPolarPosGauge_def, fracLpPolarNegGauge_def]; congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  congr 1; rw [← integral_add_right_eq_self _ (t • ξ)]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [smul_neg, neg_sub])

@[simp, grind =]
theorem fracLpPolarNegGauge_neg (s p : ℝ) (f : E → ℝ) (ξ : E) :
    fracLpPolarNegGauge s p f (-ξ) = fracLpPolarPosGauge s p f ξ := by
  rw [← fracLpPolarPosGauge_neg, neg_neg]

@[simp, grind =]
theorem neg_fracLpPolarPosBody (s p : ℝ) (f : E → ℝ) :
    -fracLpPolarPosBody s p f = fracLpPolarNegBody s p f := by
  ext ξ; simp [Set.mem_neg]

@[simp, grind =]
theorem neg_fracLpPolarNegBody (s p : ℝ) (f : E → ℝ) :
    -fracLpPolarNegBody s p f = fracLpPolarPosBody s p f := by
  ext ξ; simp [Set.mem_neg]

private theorem fracLpPosEnergy_nonneg {s p : ℝ} (hs : s ≤ 1) (hp : 0 ≤ p) (f : E → ℝ) (ξ : E) :
    0 ≤ p * (1 - s) * ∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
      ∫ x : E, max (f (x + t • ξ) - f x) 0 ^ p ∂(volume : Measure E) :=
  mul_nonneg (mul_nonneg hp (sub_nonneg.2 hs)) <| setIntegral_nonneg measurableSet_Ioi fun _ ht ↦
    mul_nonneg (Real.rpow_nonneg ht.out.le _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p)

theorem fracLpPolarPosGauge_nonneg {s p : ℝ} (hs : s ≤ 1) (hp : 0 ≤ p) (f : E → ℝ) (ξ : E) :
    0 ≤ fracLpPolarPosGauge s p f ξ :=
  Real.rpow_nonneg (fracLpPosEnergy_nonneg hs hp f ξ) (1 / (p * s))

theorem fracLpPolarNegGauge_nonneg {s p : ℝ} (hs : s ≤ 1) (hp : 0 ≤ p) (f : E → ℝ) (ξ : E) :
    0 ≤ fracLpPolarNegGauge s p f ξ := by
  rw [← fracLpPolarPosGauge_neg]; exact fracLpPolarPosGauge_nonneg hs hp f (-ξ)

@[simp, grind =]
theorem fracLpPolarPosGauge_zero {s p : ℝ} (hs : s ≠ 0) (hp : p ≠ 0) (f : E → ℝ) :
    fracLpPolarPosGauge s p f 0 = 0 := by
  simp [fracLpPolarPosGauge_def, Real.zero_rpow hp,
    Real.zero_rpow (mul_ne_zero (inv_ne_zero hs) (inv_ne_zero hp))]

@[simp, grind =]
theorem fracLpPolarNegGauge_zero {s p : ℝ} (hs : s ≠ 0) (hp : p ≠ 0) (f : E → ℝ) :
    fracLpPolarNegGauge s p f 0 = 0 := by
  rw [← fracLpPolarPosGauge_neg, neg_zero, fracLpPolarPosGauge_zero hs hp]

/-- Positive $1$-homogeneity of `fracLpPolarPosGauge` for $s \in (0, 1)$ and $p > 0$. -/
theorem fracLpPolarPosGauge_smul_pos {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p)
    (f : E → ℝ) {c : ℝ} (hc : 0 < c) (ξ : E) :
    fracLpPolarPosGauge s p f (c • ξ) = c * fracLpPolarPosGauge s p f ξ := by
  have hps : p * s ≠ 0 := mul_ne_zero hp.ne' hs.1.ne'
  set G : ℝ → ℝ := fun τ ↦ τ ^ (-(p * s) - 1) *
    ∫ x : E, max (f (x + τ • ξ) - f x) 0 ^ p ∂(volume : Measure E)
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
        (∫ x : E, max (f (x + t • (c • ξ)) - f x) 0 ^ p ∂(volume : Measure E)) =
      ∫ t in Set.Ioi (0 : ℝ), c ^ (p * s + 1) * G (c * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := ht
    have hsmul : t • (c • ξ) = (c * t) • ξ := by rw [smul_smul, mul_comm]
    have hrpow : (c * t) ^ (-(p * s) - 1) = c ^ (-(p * s) - 1) * t ^ (-(p * s) - 1) :=
      Real.mul_rpow hc.le ht_pos.le
    have hcancel : c ^ (p * s + 1) * c ^ (-(p * s) - 1) = 1 := by
      rw [← Real.rpow_add hc]; ring_nf; exact Real.rpow_zero c
    dsimp [G]; rw [hsmul, hrpow, ← mul_assoc, ← mul_assoc, hcancel, one_mul]
  have hscale : p * (1 - s) * (∫ t in Set.Ioi (0 : ℝ), c ^ (p * s + 1) * G (c * t)) =
      c ^ (p * s) * (p * (1 - s) * ∫ τ in Set.Ioi (0 : ℝ), G τ) := by
    rw [integral_const_mul, integral_comp_mul_left_Ioi G 0 hc, mul_zero, smul_eq_mul]
    have hpow : c ^ (p * s + 1) * c⁻¹ = c ^ (p * s) := by
      rw [← Real.rpow_neg_one c, ← Real.rpow_add hc]; congr 1; ring
    calc p * (1 - s) * (c ^ (p * s + 1) * (c⁻¹ * ∫ τ in Set.Ioi (0 : ℝ), G τ))
        = (c ^ (p * s + 1) * c⁻¹) * (p * (1 - s) * ∫ τ in Set.Ioi (0 : ℝ), G τ) := by ring
      _ = c ^ (p * s) * (p * (1 - s) * ∫ τ in Set.Ioi (0 : ℝ), G τ) := by rw [hpow]
  rw [fracLpPolarPosGauge_def, fracLpPolarPosGauge_def, hcongr, hscale,
    Real.mul_rpow (Real.rpow_nonneg hc.le _) (fracLpPosEnergy_nonneg hs.2.le hp.le f ξ),
    ← Real.rpow_mul hc.le, mul_one_div_cancel hps, Real.rpow_one]

theorem fracLpPolarNegGauge_smul_pos {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p)
    (f : E → ℝ) {c : ℝ} (hc : 0 < c) (ξ : E) :
    fracLpPolarNegGauge s p f (c • ξ) = c * fracLpPolarNegGauge s p f ξ := by
  rw [← fracLpPolarPosGauge_neg, ← smul_neg, fracLpPolarPosGauge_smul_pos hs hp f hc,
    fracLpPolarPosGauge_neg]

theorem fracLpPolarPosGauge_rpow {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p)
    (f : E → ℝ) (ξ : E) :
    fracLpPolarPosGauge s p f ξ ^ (p * s) =
      p * (1 - s) * ∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
        ∫ x : E, max (f (x + t • ξ) - f x) 0 ^ p ∂(volume : Measure E) := by
  rw [fracLpPolarPosGauge_def, ← Real.rpow_mul (fracLpPosEnergy_nonneg hs.2.le hp.le f ξ),
    one_div_mul_cancel (mul_ne_zero hp.ne' hs.1.ne'), Real.rpow_one]

theorem fracLpPolarNegGauge_rpow {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p)
    (f : E → ℝ) (ξ : E) :
    fracLpPolarNegGauge s p f ξ ^ (p * s) =
      p * (1 - s) * ∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
        ∫ x : E, max (-(f (x + t • ξ) - f x)) 0 ^ p ∂(volume : Measure E) := by
  have hnn : 0 ≤ p * (1 - s) * ∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
      ∫ x : E, max (-(f (x + t • ξ) - f x)) 0 ^ p ∂(volume : Measure E) :=
    mul_nonneg (mul_nonneg hp.le (sub_nonneg.2 hs.2.le)) <|
      setIntegral_nonneg measurableSet_Ioi fun _ ht ↦
        mul_nonneg (Real.rpow_nonneg ht.out.le _)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p)
  rw [fracLpPolarNegGauge_def, ← Real.rpow_mul hnn,
    one_div_mul_cancel (mul_ne_zero hp.ne' hs.1.ne'), Real.rpow_one]

@[simp, grind =]
theorem toReal_erayGauge_fracLpPolarPosBody {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p)
    (f : E → ℝ) (ξ : E) :
    (Convex.erayGauge (fracLpPolarPosBody s p f) ξ).toReal = fracLpPolarPosGauge s p f ξ :=
  Convex.toReal_erayGauge_setOf_le_one (fracLpPolarPosGauge_nonneg hs.2.le hp.le f)
    (fun _ hc y ↦ fracLpPolarPosGauge_smul_pos hs hp f hc y) ξ

@[simp, grind =]
theorem toReal_erayGauge_fracLpPolarNegBody {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p)
    (f : E → ℝ) (ξ : E) :
    (Convex.erayGauge (fracLpPolarNegBody s p f) ξ).toReal = fracLpPolarNegGauge s p f ξ :=
  Convex.toReal_erayGauge_setOf_le_one (fracLpPolarNegGauge_nonneg hs.2.le hp.le f)
    (fun _ hc y ↦ fracLpPolarNegGauge_smul_pos hs hp f hc y) ξ

theorem fracLpPolarPosGauge_congr_ae {s p : ℝ} {f₁ f₂ : E → ℝ}
    (h : f₁ =ᵐ[volume] f₂) (ξ : E) :
    fracLpPolarPosGauge s p f₁ ξ = fracLpPolarPosGauge s p f₂ ξ := by
  rw [fracLpPolarPosGauge_def, fracLpPolarPosGauge_def]; congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  congr 1
  have htr := (measurePreserving_add_right volume (t • ξ)).quasiMeasurePreserving.ae_eq_comp h
  refine integral_congr_ae ?_
  filter_upwards [htr, h] with x hx₁ hx₂
  dsimp only [Function.comp_apply] at hx₁; rw [hx₁, hx₂]

theorem fracLpPolarNegGauge_congr_ae {s p : ℝ} {f₁ f₂ : E → ℝ}
    (h : f₁ =ᵐ[volume] f₂) (ξ : E) :
    fracLpPolarNegGauge s p f₁ ξ = fracLpPolarNegGauge s p f₂ ξ := by
  rw [← fracLpPolarPosGauge_neg, fracLpPolarPosGauge_congr_ae h (-ξ), fracLpPolarPosGauge_neg]

@[simp, grind =]
theorem lpPolarPosGauge_toW1p (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (ξ : E) :
    lpPolarPosGauge p (toW1p u hv1 hg1 q) ξ = lpPolarPosGauge p u ξ := by
  rw [lpPolarPosGauge_def, lpPolarPosGauge_def]; congr 1
  exact integral_congr_ae ((gradient_toW1p_ae u hv1 hg1 q).mono fun _ hx ↦ by
    dsimp only; rw [hx])

@[simp, grind =]
theorem lpPolarNegGauge_toW1p (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (ξ : E) :
    lpPolarNegGauge p (toW1p u hv1 hg1 q) ξ = lpPolarNegGauge p u ξ := by
  rw [← lpPolarPosGauge_neg, lpPolarPosGauge_toW1p, lpPolarPosGauge_neg]

@[simp, grind =]
theorem lpPolarPosBody_toW1p (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    lpPolarPosBody p (toW1p u hv1 hg1 q) = lpPolarPosBody p u := by
  ext ξ; simp

@[simp, grind =]
theorem lpPolarNegBody_toW1p (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    lpPolarNegBody p (toW1p u hv1 hg1 q) = lpPolarNegBody p u := by
  ext ξ; simp

/-- Sign-reversal duality: negating `u` swaps `linftyPolarNegGauge` and `linftyPolarPosGauge`. -/
theorem linftyPolarNegGauge_eq_pos_neg (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    linftyPolarNegGauge u ξ = linftyPolarPosGauge (-u) ξ := by
  rw [linftyPolarNegGauge_def, linftyPolarPosGauge_def]; congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [gradient_neg_ae_volume u] with x hx
  simp [hx]

theorem linftyPolarNegBody_eq_pos_neg (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    linftyPolarNegBody u = linftyPolarPosBody (-u) := by
  ext ξ; simp [linftyPolarNegGauge_eq_pos_neg]

@[simp, grind =]
theorem linftyPolarPosGauge_neg (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    linftyPolarPosGauge u (-ξ) = linftyPolarNegGauge u ξ := by
  simp [linftyPolarPosGauge_def, linftyPolarNegGauge_def, inner_neg_right]

@[simp, grind =]
theorem linftyPolarNegGauge_neg (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    linftyPolarNegGauge u (-ξ) = linftyPolarPosGauge u ξ := by
  rw [← linftyPolarPosGauge_neg, neg_neg]

@[simp, grind =]
theorem neg_linftyPolarPosBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    -linftyPolarPosBody u = linftyPolarNegBody u := by
  ext ξ; simp [Set.mem_neg]

@[simp, grind =]
theorem neg_linftyPolarNegBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    -linftyPolarNegBody u = linftyPolarPosBody u := by
  ext ξ; simp [Set.mem_neg]

theorem linftyPolarPosGauge_nonneg (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    0 ≤ linftyPolarPosGauge u ξ := ENNReal.toReal_nonneg

theorem linftyPolarNegGauge_nonneg (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    0 ≤ linftyPolarNegGauge u ξ := ENNReal.toReal_nonneg

@[simp, grind =]
theorem linftyPolarPosGauge_zero (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    linftyPolarPosGauge u 0 = 0 := by simp [linftyPolarPosGauge_def]

@[simp, grind =]
theorem linftyPolarNegGauge_zero (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    linftyPolarNegGauge u 0 = 0 := by simp [linftyPolarNegGauge_def]

/-- Positive $1$-homogeneity of `linftyPolarPosGauge`. -/
theorem linftyPolarPosGauge_smul_pos (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    {c : ℝ} (hc : 0 < c) (ξ : E) :
    linftyPolarPosGauge u (c • ξ) = c * linftyPolarPosGauge u ξ := by
  have heq : (fun x : E ↦ max ⟪TauCeti.W1p.gradient u x, c • ξ⟫_ℝ 0) =
      c • (fun x : E ↦ max ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ 0) := by
    ext x
    have hmax : max (c * ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) 0 =
        c * max ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ 0 := by
      simpa using (mul_max_of_nonneg ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ 0 hc.le).symm
    rw [Pi.smul_apply, smul_eq_mul, inner_smul_right, hmax]
  rw [linftyPolarPosGauge_def, linftyPolarPosGauge_def, heq, eLpNorm_const_smul,
    ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg c),
    abs_of_pos hc]

theorem linftyPolarNegGauge_smul_pos (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    {c : ℝ} (hc : 0 < c) (ξ : E) :
    linftyPolarNegGauge u (c • ξ) = c * linftyPolarNegGauge u ξ := by
  rw [← linftyPolarPosGauge_neg, ← smul_neg, linftyPolarPosGauge_smul_pos u hc,
    linftyPolarPosGauge_neg]

@[simp, grind =]
theorem toReal_erayGauge_linftyPolarPosBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    (Convex.erayGauge (linftyPolarPosBody u) ξ).toReal = linftyPolarPosGauge u ξ :=
  Convex.toReal_erayGauge_setOf_le_one (linftyPolarPosGauge_nonneg u)
    (fun _ hc y ↦ linftyPolarPosGauge_smul_pos u hc y) ξ

@[simp, grind =]
theorem toReal_erayGauge_linftyPolarNegBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    (Convex.erayGauge (linftyPolarNegBody u) ξ).toReal = linftyPolarNegGauge u ξ :=
  Convex.toReal_erayGauge_setOf_le_one (linftyPolarNegGauge_nonneg u)
    (fun _ hc y ↦ linftyPolarNegGauge_smul_pos u hc y) ξ

end MeasurePolarAsymBasic

/-! ### 2. Endpoint $L\infty$ and classical $L^p$ asymmetric star-body regularity -/

section EndpointAndClassicalRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem memLp_top_posPart_inner_gradient (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    MemLp (fun x : E ↦ max ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ 0) ∞ volume :=
  (memLp_top_inner_gradient u ξ).pos_part

theorem linftyPolarPosGauge_le_linftyPolarGauge
    (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    linftyPolarPosGauge u ξ ≤ linftyPolarGauge u ξ := by
  refine ENNReal.toReal_mono (memLp_top_inner_gradient u ξ).eLpNorm_ne_top ?_
  refine eLpNorm_mono (memLp_top_posPart_inner_gradient u ξ).aestronglyMeasurable fun x ↦ ?_
  rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
  exact max_le (le_abs_self _) (abs_nonneg _)

theorem linftyPolarNegGauge_le_linftyPolarGauge
    (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    linftyPolarNegGauge u ξ ≤ linftyPolarGauge u ξ := by
  rw [← linftyPolarPosGauge_neg, ← linftyPolarGauge_neg]
  exact linftyPolarPosGauge_le_linftyPolarGauge u (-ξ)

/-- Decomposition of the symmetric $L\infty$ gauge into the maximum of its asymmetric gauges. -/
theorem linftyPolarGauge_eq_max (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    linftyPolarGauge u ξ = max (linftyPolarPosGauge u ξ) (linftyPolarNegGauge u ξ) := by
  refine le_antisymm ?_
    (max_le (linftyPolarPosGauge_le_linftyPolarGauge u ξ)
      (linftyPolarNegGauge_le_linftyPolarGauge u ξ))
  set c := max (linftyPolarPosGauge u ξ) (linftyPolarNegGauge u ξ)
  have hc_nn : 0 ≤ c := (linftyPolarPosGauge_nonneg u ξ).trans (le_max_left _ _)
  have hp_meas := (memLp_top_posPart_inner_gradient u ξ).aestronglyMeasurable
  have hn_meas := (memLp_top_posPart_inner_gradient u (-ξ)).aestronglyMeasurable
  have hp_ne := (memLp_top_posPart_inner_gradient u ξ).eLpNorm_ne_top
  have hn_ne := (memLp_top_posPart_inner_gradient u (-ξ)).eLpNorm_ne_top
  have hp_ae : ∀ᵐ x ∂(volume : Measure E), max ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ 0 ≤ c := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup (fun x : E ↦ max ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ 0)
      volume] with x hx
    rw [← eLpNorm_exponent_top hp_meas, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (le_max_right _ _)] at hx
    exact (ENNReal.ofReal_le_ofReal_iff hc_nn).1
      (hx.trans ((ENNReal.ofReal_toReal hp_ne).symm.trans_le
        (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
  have hn_ae : ∀ᵐ x ∂(volume : Measure E), max (-⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) 0 ≤ c := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup
      (fun x : E ↦ max ⟪TauCeti.W1p.gradient u x, -ξ⟫_ℝ 0) volume] with x hx
    rw [← eLpNorm_exponent_top hn_meas, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (le_max_right _ _)] at hx
    have h1 : eLpNorm (fun z : E ↦ max ⟪TauCeti.W1p.gradient u z, -ξ⟫_ℝ 0) ⊤ volume ≤
        ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_toReal hn_ne]
      exact ENNReal.ofReal_le_ofReal
        ((linftyPolarPosGauge_neg u ξ).trans_le (le_max_right _ _))
    simpa only [inner_neg_right] using (ENNReal.ofReal_le_ofReal_iff hc_nn).1 (hx.trans h1)
  have hbound : eLpNorm (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) ⊤ volume ≤
      ENNReal.ofReal c := by
    rw [eLpNorm_exponent_top (memLp_top_inner_gradient u ξ).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [hp_ae, hn_ae] with x hpx hnx
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_max_left (-⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) 0],
      (le_max_left _ _).trans hpx⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal hc_nn)

theorem linftyPolarBody_subset_linftyPolarPosBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    linftyPolarBody u ⊆ linftyPolarPosBody u :=
  fun _ hξ ↦ (linftyPolarPosGauge_le_linftyPolarGauge u _).trans hξ

theorem linftyPolarBody_subset_linftyPolarNegBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    linftyPolarBody u ⊆ linftyPolarNegBody u :=
  fun _ hξ ↦ (linftyPolarNegGauge_le_linftyPolarGauge u _).trans hξ

/-- Subadditivity of `linftyPolarPosGauge`. -/
theorem linftyPolarPosGauge_add_le (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ η : E) :
    linftyPolarPosGauge u (ξ + η) ≤ linftyPolarPosGauge u ξ + linftyPolarPosGauge u η := by
  have hξ := memLp_top_posPart_inner_gradient u ξ
  have hη := memLp_top_posPart_inner_gradient u η
  have hmono : eLpNorm (fun x : E ↦ max ⟪TauCeti.W1p.gradient u x, ξ + η⟫_ℝ 0) ⊤ volume ≤
      eLpNorm ((fun x : E ↦ max ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ 0) +
        fun x : E ↦ max ⟪TauCeti.W1p.gradient u x, η⟫_ℝ 0) ⊤ volume := by
    refine eLpNorm_mono (memLp_top_posPart_inner_gradient u (ξ + η)).aestronglyMeasurable fun x ↦ ?_
    rw [Pi.add_apply, Real.norm_of_nonneg (le_max_right _ _),
      Real.norm_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)), inner_add_right]
    exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hξ.eLpNorm_ne_top, hη.eLpNorm_ne_top⟩)
    (hmono.trans (eLpNorm_add_le le_top))).trans_eq
    (ENNReal.toReal_add hξ.eLpNorm_ne_top hη.eLpNorm_ne_top)

theorem linftyPolarNegGauge_add_le (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ η : E) :
    linftyPolarNegGauge u (ξ + η) ≤ linftyPolarNegGauge u ξ + linftyPolarNegGauge u η := by
  rw [← linftyPolarPosGauge_neg, neg_add, ← linftyPolarPosGauge_neg u ξ,
    ← linftyPolarPosGauge_neg u η]
  exact linftyPolarPosGauge_add_le u (-ξ) (-η)

theorem linftyPolarPosGauge_le_mul_norm (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    linftyPolarPosGauge u ξ ≤
      (eLpNorm (TauCeti.W1p.gradient u : E → E) ⊤ volume).toReal * ‖ξ‖ :=
  (linftyPolarPosGauge_le_linftyPolarGauge u ξ).trans (linftyPolarGauge_le_mul_norm u ξ)

theorem linftyPolarNegGauge_le_mul_norm (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    linftyPolarNegGauge u ξ ≤
      (eLpNorm (TauCeti.W1p.gradient u : E → E) ⊤ volume).toReal * ‖ξ‖ :=
  (linftyPolarNegGauge_le_linftyPolarGauge u ξ).trans (linftyPolarGauge_le_mul_norm u ξ)

/-- Continuity of `linftyPolarPosGauge u` on $E$. -/
theorem continuous_linftyPolarPosGauge (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    Continuous (linftyPolarPosGauge u) := by
  set K : ℝ := (eLpNorm (TauCeti.W1p.gradient u : E → E) ⊤ volume).toReal
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal K) fun ξ η ↦ ?_).continuous
  rw [Real.coe_toNNReal K ENNReal.toReal_nonneg, Real.dist_eq, dist_eq_norm, abs_le]
  have h1 := (sub_add_cancel ξ η ▸ linftyPolarPosGauge_add_le u (ξ - η) η).trans
    (add_le_add (linftyPolarPosGauge_le_mul_norm u (ξ - η)) le_rfl)
  have h2 := (sub_add_cancel η ξ ▸ linftyPolarPosGauge_add_le u (η - ξ) ξ).trans
    (add_le_add (norm_sub_rev ξ η ▸ linftyPolarPosGauge_le_mul_norm u (η - ξ)) le_rfl)
  exact ⟨by linarith, by linarith⟩

theorem continuous_linftyPolarNegGauge (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    Continuous (linftyPolarNegGauge u) := by
  have heq : linftyPolarNegGauge u = fun ξ ↦ linftyPolarPosGauge u (-ξ) :=
    funext fun ξ ↦ (linftyPolarPosGauge_neg u ξ).symm
  rw [heq]; exact (continuous_linftyPolarPosGauge u).comp continuous_neg

theorem isStarSetBody_linftyPolarPosBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    Convex.IsStarSetBody (linftyPolarPosBody u) :=
  Convex.IsStarSetBody.of_gauge (continuous_linftyPolarPosGauge u) (linftyPolarPosGauge_nonneg u)
    (fun _ hc y ↦ linftyPolarPosGauge_smul_pos u hc y)

theorem isStarSetBody_linftyPolarNegBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    Convex.IsStarSetBody (linftyPolarNegBody u) := by
  rw [← neg_linftyPolarPosBody]; exact (isStarSetBody_linftyPolarPosBody u).neg

theorem zero_mem_interior_linftyPolarPosBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    (0 : E) ∈ interior (linftyPolarPosBody u) :=
  (isStarSetBody_linftyPolarPosBody u).zero_mem_interior

theorem zero_mem_interior_linftyPolarNegBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    (0 : E) ∈ interior (linftyPolarNegBody u) :=
  (isStarSetBody_linftyPolarNegBody u).zero_mem_interior

theorem convex_linftyPolarPosBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    Convex ℝ (linftyPolarPosBody u) := by
  intro ξ hξ η hη a b ha hb hab
  rw [mem_linftyPolarPosBody_iff] at hξ hη ⊢
  have ha_term : linftyPolarPosGauge u (a • ξ) ≤ a := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp
    · rw [linftyPolarPosGauge_smul_pos u ha_pos]
      exact (mul_le_mul_of_nonneg_left hξ ha).trans_eq (mul_one a)
  have hb_term : linftyPolarPosGauge u (b • η) ≤ b := by
    rcases hb.eq_or_lt with rfl | hb_pos
    · simp
    · rw [linftyPolarPosGauge_smul_pos u hb_pos]
      exact (mul_le_mul_of_nonneg_left hη hb).trans_eq (mul_one b)
  linarith [linftyPolarPosGauge_add_le u (a • ξ) (b • η)]

theorem convex_linftyPolarNegBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    Convex ℝ (linftyPolarNegBody u) := by
  rw [← neg_linftyPolarPosBody]; exact (convex_linftyPolarPosBody u).neg

theorem isClosed_linftyPolarPosBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    IsClosed (linftyPolarPosBody u) :=
  isClosed_le (continuous_linftyPolarPosGauge u) continuous_const

theorem isClosed_linftyPolarNegBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    IsClosed (linftyPolarNegBody u) :=
  isClosed_le (continuous_linftyPolarNegGauge u) continuous_const

/-- Strict positivity of `linftyPolarPosGauge u` on the unit sphere for nonzero
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$. -/
theorem linftyPolarPosGauge_pos_of_mem_sphere {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    (ξ : sphere (0 : E) 1) :
    0 < linftyPolarPosGauge u ξ.1 := by
  refine lt_of_le_of_ne (linftyPolarPosGauge_nonneg u ξ.1) fun h0 ↦ ?_
  set M := (eLpNorm (TauCeti.W1p.value u : E → ℝ) ⊤ volume).toReal
  have hM : 0 < M := toReal_eLpNorm_value_pos_of_ne_zero hu
  obtain ⟨R, hR_pos, hR⟩ :=
    (isBounded_superlevelAbsSet (α := 1 / 4) hv1 hu ⟨by norm_num, by norm_num⟩).exists_pos_norm_le
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero
    (volume_superlevelAbsSet_pos hu (by norm_num : (3 / 4 : ℝ) < 1)).ne'
  rw [mem_superlevelAbsSet_iff] at hx₀
  set f := continuousRep u
  set T : ℝ := ‖x₀‖ + R + 1
  have hT : 0 ≤ T := by positivity
  have hT_norm : ‖T • ξ.1‖ = T := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 ξ.2, mul_one, Real.norm_of_nonneg hT]
  have hout_pos : |f (x₀ + T • ξ.1)| < (1 / 4 : ℝ) * M := by
    by_contra! hge
    have hle := hR _ (mem_superlevelAbsSet_iff.2 hge)
    have htri : ‖T • ξ.1‖ ≤ ‖x₀ + T • ξ.1‖ + ‖x₀‖ := by
      simpa only [add_sub_cancel_left] using norm_sub_le (x₀ + T • ξ.1) x₀
    linarith
  have hout_neg : |f (x₀ - T • ξ.1)| < (1 / 4 : ℝ) * M := by
    by_contra! hge
    have hle := hR _ (mem_superlevelAbsSet_iff.2 hge)
    have htri : ‖T • ξ.1‖ ≤ ‖x₀‖ + ‖x₀ - T • ξ.1‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le x₀ (x₀ - T • ξ.1)
    linarith
  rcases le_total 0 (f x₀) with hsign | hsign
  · have hfx₀ : (3 / 4 : ℝ) * M ≤ f x₀ := by rwa [abs_of_nonneg hsign] at hx₀
    have hfy : f (x₀ - T • ξ.1) < (1 / 4 : ℝ) * M := (le_abs_self _).trans_lt hout_neg
    have hinc := continuousRep_sub_le_essSup u (x₀ - T • ξ.1) ξ.1 hT
    rw [sub_add_cancel, ← linftyPolarPosGauge_def, ← h0, mul_zero] at hinc
    change f x₀ - f (x₀ - T • ξ.1) ≤ 0 at hinc
    linarith
  · have hfx₀ : f x₀ ≤ -((3 / 4 : ℝ) * M) := by
      rw [abs_of_nonpos hsign] at hx₀; linarith
    have hfy : -((1 / 4 : ℝ) * M) < f (x₀ + T • ξ.1) := by
      linarith [neg_abs_le (f (x₀ + T • ξ.1)), hout_pos]
    have hinc := continuousRep_sub_le_essSup u x₀ ξ.1 hT
    rw [← linftyPolarPosGauge_def, ← h0, mul_zero] at hinc
    change f (x₀ + T • ξ.1) - f x₀ ≤ 0 at hinc
    linarith

theorem linftyPolarNegGauge_pos_of_mem_sphere {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    (ξ : sphere (0 : E) 1) :
    0 < linftyPolarNegGauge u ξ.1 := by
  rw [← linftyPolarPosGauge_neg]
  exact linftyPolarPosGauge_pos_of_mem_sphere hv1 hu ⟨-ξ.1, by simp⟩

/-- For any nonzero $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$, `linftyPolarPosBody u` is a bounded
star body. -/
theorem isBoundedStarBody_linftyPolarPosBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    Convex.IsBoundedStarBody (linftyPolarPosBody u) :=
  Convex.IsBoundedStarBody.of_gauge_pos (continuous_linftyPolarPosGauge u)
    (linftyPolarPosGauge_nonneg u) (fun _ hc y ↦ linftyPolarPosGauge_smul_pos u hc y)
    (linftyPolarPosGauge_pos_of_mem_sphere hv1 hu)

/-- For any nonzero $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$, `linftyPolarNegBody u` is a bounded
star body. -/
theorem isBoundedStarBody_linftyPolarNegBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    Convex.IsBoundedStarBody (linftyPolarNegBody u) := by
  rw [← neg_linftyPolarPosBody]; exact (isBoundedStarBody_linftyPolarPosBody hv1 hu).neg

theorem isCompact_linftyPolarPosBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    IsCompact (linftyPolarPosBody u) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_linftyPolarPosBody u)
    (isBoundedStarBody_linftyPolarPosBody hv1 hu).isBounded

theorem isCompact_linftyPolarNegBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    IsCompact (linftyPolarNegBody u) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_linftyPolarNegBody u)
    (isBoundedStarBody_linftyPolarNegBody hv1 hu).isBounded

theorem abs_rpow_eq_posPart_add_negPart (y : ℝ) {p : ℝ} (hp : 0 < p) :
    |y| ^ p = max y 0 ^ p + max (-y) 0 ^ p := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, max_eq_left hy, max_eq_right (neg_nonpos.2 hy),
      Real.zero_rpow hp.ne', add_zero]
  · rw [abs_of_nonpos hy, max_eq_right hy, max_eq_left (neg_nonneg.2 hy),
      Real.zero_rpow hp.ne', zero_add]

theorem lpPolarPosGauge_eq_toReal_eLpNorm {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 ≤ p) (ξ : E) :
    lpPolarPosGauge p u ξ =
      (eLpNorm (fun x : E ↦ max ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ 0) (ENNReal.ofReal p)
        volume).toReal := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hg_p : MemLp (TauCeti.W1p.gradient u : E → E) (ENNReal.ofReal p) volume :=
    hg1.of_one_top ((Lp.memLp (TauCeti.W1p.gradient u)).mono_measure (by simp))
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
  have hpos_p : MemLp (fun x : E ↦ max ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ 0)
      (ENNReal.ofReal p) volume :=
    (by simpa only [real_inner_comm] using hg_p.const_inner ξ :
      MemLp (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) (ENNReal.ofReal p) volume).pos_part
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 hp0).ne'
    ENNReal.ofReal_ne_top hpos_p.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
    lpPolarPosGauge_def, one_div]
  congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [Real.norm_of_nonneg (le_max_right _ _)]

theorem lpPolarNegGauge_eq_toReal_eLpNorm {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 ≤ p) (ξ : E) :
    lpPolarNegGauge p u ξ =
      (eLpNorm (fun x : E ↦ max (-⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) 0) (ENNReal.ofReal p)
        volume).toReal := by
  rw [← lpPolarPosGauge_neg, lpPolarPosGauge_eq_toReal_eLpNorm hg1 hp (-ξ)]
  simp only [inner_neg_right]

/-- Decomposition `lpPolarGauge p u ξ ^ p = lpPolarPosGauge p u ξ ^ p + lpPolarNegGauge p u ξ ^ p`
for $1 \le p$. -/
theorem lpPolarGauge_rpow_eq_add {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 ≤ p) (ξ : E) :
    lpPolarGauge p u ξ ^ p = lpPolarPosGauge p u ξ ^ p + lpPolarNegGauge p u ξ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hg_p : MemLp (TauCeti.W1p.gradient u : E → E) (ENNReal.ofReal p) volume :=
    hg1.of_one_top ((Lp.memLp (TauCeti.W1p.gradient u)).mono_measure (by simp))
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
  have hint_pos : ∀ η : E,
      Integrable (fun x : E ↦ max ⟪TauCeti.W1p.gradient u x, η⟫_ℝ 0 ^ p) volume := fun η ↦ by
    have h1 : MemLp (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, η⟫_ℝ) (ENNReal.ofReal p) volume := by
      simpa only [real_inner_comm] using hg_p.const_inner η
    simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (le_max_right _ _)] using
      h1.pos_part.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hint_neg :
      Integrable (fun x : E ↦ max (-⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) 0 ^ p) volume := by
    simpa only [inner_neg_right] using hint_pos (-ξ)
  rw [lpPolarGauge_rpow hp0.ne', lpPolarPosGauge_rpow hp0.ne', lpPolarNegGauge_rpow hp0.ne',
    ← integral_add (hint_pos ξ) hint_neg]
  exact integral_congr_ae (.of_forall fun x ↦ abs_rpow_eq_posPart_add_negPart _ hp0)

theorem lpPolarPosGauge_le_lpPolarGauge {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 ≤ p) (ξ : E) :
    lpPolarPosGauge p u ξ ≤ lpPolarGauge p u ξ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hle : lpPolarPosGauge p u ξ ^ p ≤ lpPolarGauge p u ξ ^ p := by
    rw [lpPolarGauge_rpow_eq_add hg1 hp ξ]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (lpPolarNegGauge_nonneg p u ξ) p)
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (lpPolarPosGauge_nonneg p u ξ) p) hle
    (one_div_nonneg.2 hp0.le)
  rwa [← Real.rpow_mul (lpPolarPosGauge_nonneg p u ξ),
    ← Real.rpow_mul (lpPolarGauge_nonneg p u ξ), mul_one_div_cancel hp0.ne',
    Real.rpow_one, Real.rpow_one] at hroot

theorem lpPolarNegGauge_le_lpPolarGauge {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 ≤ p) (ξ : E) :
    lpPolarNegGauge p u ξ ≤ lpPolarGauge p u ξ := by
  rw [← lpPolarPosGauge_neg, ← lpPolarGauge_neg]
  exact lpPolarPosGauge_le_lpPolarGauge hg1 hp (-ξ)

theorem lpPolarBody_subset_lpPolarPosBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 ≤ p) :
    lpPolarBody p u ⊆ lpPolarPosBody p u :=
  fun _ hξ ↦ (lpPolarPosGauge_le_lpPolarGauge hg1 hp _).trans hξ

theorem lpPolarBody_subset_lpPolarNegBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 ≤ p) :
    lpPolarBody p u ⊆ lpPolarNegBody p u :=
  fun _ hξ ↦ (lpPolarNegGauge_le_lpPolarGauge hg1 hp _).trans hξ

theorem lpPolarPosGauge_add_le {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 ≤ p) (ξ η : E) :
    lpPolarPosGauge p u (ξ + η) ≤ lpPolarPosGauge p u ξ + lpPolarPosGauge p u η := by
  have hp_enn : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hg_p : MemLp (TauCeti.W1p.gradient u : E → E) (ENNReal.ofReal p) volume :=
    hg1.of_one_top ((Lp.memLp (TauCeti.W1p.gradient u)).mono_measure (by simp)) hp_enn
  have hmem : ∀ δ : E, MemLp (fun x : E ↦ max ⟪TauCeti.W1p.gradient u x, δ⟫_ℝ 0)
      (ENNReal.ofReal p) volume := fun δ ↦
    (by simpa only [real_inner_comm] using hg_p.const_inner δ :
      MemLp (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, δ⟫_ℝ) (ENNReal.ofReal p) volume).pos_part
  have hmono : eLpNorm (fun x : E ↦ max ⟪TauCeti.W1p.gradient u x, ξ + η⟫_ℝ 0)
        (ENNReal.ofReal p) volume ≤
      eLpNorm ((fun x : E ↦ max ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ 0) +
        fun x : E ↦ max ⟪TauCeti.W1p.gradient u x, η⟫_ℝ 0) (ENNReal.ofReal p) volume := by
    refine eLpNorm_mono (hmem (ξ + η)).aestronglyMeasurable fun x ↦ ?_
    rw [Pi.add_apply, Real.norm_of_nonneg (le_max_right _ _),
      Real.norm_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)), inner_add_right]
    exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  rw [lpPolarPosGauge_eq_toReal_eLpNorm hg1 hp (ξ + η),
    lpPolarPosGauge_eq_toReal_eLpNorm hg1 hp ξ, lpPolarPosGauge_eq_toReal_eLpNorm hg1 hp η]
  exact (ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨(hmem ξ).eLpNorm_ne_top, (hmem η).eLpNorm_ne_top⟩)
    (hmono.trans (eLpNorm_add_le hp_enn))).trans_eq
    (ENNReal.toReal_add (hmem ξ).eLpNorm_ne_top (hmem η).eLpNorm_ne_top)

theorem lpPolarNegGauge_add_le {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 ≤ p) (ξ η : E) :
    lpPolarNegGauge p u (ξ + η) ≤ lpPolarNegGauge p u ξ + lpPolarNegGauge p u η := by
  rw [← lpPolarPosGauge_neg, neg_add, ← lpPolarPosGauge_neg p u ξ, ← lpPolarPosGauge_neg p u η]
  exact lpPolarPosGauge_add_le hg1 hp (-ξ) (-η)

/-- Continuity of `lpPolarPosGauge p u` on $E$ for $1 \le p$. -/
theorem continuous_lpPolarPosGauge {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 ≤ p) :
    Continuous (lpPolarPosGauge p u) := by
  have hp_enn : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hg_p : MemLp (TauCeti.W1p.gradient u : E → E) (ENNReal.ofReal p) volume :=
    hg1.of_one_top ((Lp.memLp (TauCeti.W1p.gradient u)).mono_measure (by simp)) hp_enn
  set K : ℝ := (eLpNorm (TauCeti.W1p.gradient u : E → E) (ENNReal.ofReal p) volume).toReal
  have hbound : ∀ δ : E, lpPolarPosGauge p u δ ≤ K * ‖δ‖ := fun δ ↦ by
    refine (lpPolarPosGauge_le_lpPolarGauge hg1 hp δ).trans ?_
    rw [lpPolarGauge_eq_toReal_eLpNorm hg1 hp δ]
    have hδ : MemLp (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, δ⟫_ℝ) (ENNReal.ofReal p) volume := by
      simpa only [real_inner_comm] using hg_p.const_inner δ
    have hle : eLpNorm (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, δ⟫_ℝ) (ENNReal.ofReal p) volume ≤
        eLpNorm (‖δ‖ • (TauCeti.W1p.gradient u : E → E)) (ENNReal.ofReal p) volume := by
      refine eLpNorm_mono hδ.aestronglyMeasurable fun x ↦ ?_
      rw [Real.norm_eq_abs, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg δ),
        mul_comm ‖δ‖]
      exact abs_real_inner_le_norm _ _
    calc (eLpNorm (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, δ⟫_ℝ) (ENNReal.ofReal p) volume).toReal
        ≤ (eLpNorm (‖δ‖ • (TauCeti.W1p.gradient u : E → E)) (ENNReal.ofReal p) volume).toReal :=
          ENNReal.toReal_mono (hg_p.const_smul ‖δ‖).eLpNorm_ne_top hle
      _ = K * ‖δ‖ := by
          rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
            ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (norm_nonneg δ), mul_comm]
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal K) fun ξ η ↦ ?_).continuous
  rw [Real.coe_toNNReal K ENNReal.toReal_nonneg, Real.dist_eq, dist_eq_norm, abs_le]
  have h1 := (sub_add_cancel ξ η ▸ lpPolarPosGauge_add_le hg1 hp (ξ - η) η).trans
    (add_le_add (hbound (ξ - η)) le_rfl)
  have h2 := (sub_add_cancel η ξ ▸ lpPolarPosGauge_add_le hg1 hp (η - ξ) ξ).trans
    (add_le_add (norm_sub_rev ξ η ▸ hbound (η - ξ)) le_rfl)
  exact ⟨by linarith, by linarith⟩

theorem continuous_lpPolarNegGauge {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 ≤ p) :
    Continuous (lpPolarNegGauge p u) := by
  have heq : lpPolarNegGauge p u = fun ξ ↦ lpPolarPosGauge p u (-ξ) :=
    funext fun ξ ↦ (lpPolarPosGauge_neg p u ξ).symm
  rw [heq]; exact (continuous_lpPolarPosGauge hg1 hp).comp continuous_neg

theorem isStarSetBody_lpPolarPosBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 ≤ p) :
    Convex.IsStarSetBody (lpPolarPosBody p u) :=
  Convex.IsStarSetBody.of_gauge (continuous_lpPolarPosGauge hg1 hp) (lpPolarPosGauge_nonneg p u)
    (fun _ hc y ↦ lpPolarPosGauge_smul_pos (zero_lt_one.trans_le hp) u hc y)

theorem isStarSetBody_lpPolarNegBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 ≤ p) :
    Convex.IsStarSetBody (lpPolarNegBody p u) := by
  rw [← neg_lpPolarPosBody]; exact (isStarSetBody_lpPolarPosBody hg1 hp).neg

theorem zero_mem_interior_lpPolarPosBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 ≤ p) :
    (0 : E) ∈ interior (lpPolarPosBody p u) :=
  (isStarSetBody_lpPolarPosBody hg1 hp).zero_mem_interior

theorem zero_mem_interior_lpPolarNegBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 ≤ p) :
    (0 : E) ∈ interior (lpPolarNegBody p u) :=
  (isStarSetBody_lpPolarNegBody hg1 hp).zero_mem_interior

theorem convex_lpPolarPosBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 ≤ p) :
    Convex ℝ (lpPolarPosBody p u) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  intro ξ hξ η hη a b ha hb hab
  rw [mem_lpPolarPosBody_iff] at hξ hη ⊢
  have ha_term : lpPolarPosGauge p u (a • ξ) ≤ a := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp [lpPolarPosGauge_zero hp0.ne']
    · rw [lpPolarPosGauge_smul_pos hp0 u ha_pos]
      exact (mul_le_mul_of_nonneg_left hξ ha).trans_eq (mul_one a)
  have hb_term : lpPolarPosGauge p u (b • η) ≤ b := by
    rcases hb.eq_or_lt with rfl | hb_pos
    · simp [lpPolarPosGauge_zero hp0.ne']
    · rw [lpPolarPosGauge_smul_pos hp0 u hb_pos]
      exact (mul_le_mul_of_nonneg_left hη hb).trans_eq (mul_one b)
  linarith [lpPolarPosGauge_add_le hg1 hp (a • ξ) (b • η)]

theorem convex_lpPolarNegBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 ≤ p) :
    Convex ℝ (lpPolarNegBody p u) := by
  rw [← neg_lpPolarPosBody]; exact (convex_lpPolarPosBody hg1 hp).neg

/-- Strict positivity of `lpPolarPosGauge p u` on the unit sphere for $1 \le p$ and nonzero
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$. -/
theorem lpPolarPosGauge_pos_of_mem_sphere {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {p : ℝ} (hp : 1 ≤ p) (ξ : sphere (0 : E) 1) :
    0 < lpPolarPosGauge p u ξ.1 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine lt_of_le_of_ne (lpPolarPosGauge_nonneg p u ξ.1) fun h0 ↦ ?_
  have hg_p : MemLp (TauCeti.W1p.gradient u : E → E) (ENNReal.ofReal p) volume :=
    hg1.of_one_top ((Lp.memLp (TauCeti.W1p.gradient u)).mono_measure (by simp))
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
  have hpos_p : MemLp (fun x : E ↦ max ⟪TauCeti.W1p.gradient u x, ξ.1⟫_ℝ 0)
      (ENNReal.ofReal p) volume :=
    (by simpa only [real_inner_comm] using hg_p.const_inner ξ.1 :
      MemLp (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ.1⟫_ℝ) (ENNReal.ofReal p) volume).pos_part
  rw [lpPolarPosGauge_eq_toReal_eLpNorm hg1 hp ξ.1] at h0
  have he0 := ((ENNReal.toReal_eq_zero_iff _).1 h0.symm).resolve_right hpos_p.eLpNorm_ne_top
  have hae0 := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 hp0).ne').1 he0
  have hlinf0 : linftyPolarPosGauge u ξ.1 = 0 := by
    rw [linftyPolarPosGauge_def, eLpNorm_congr_ae hae0, eLpNorm_zero, ENNReal.toReal_zero]
  exact (linftyPolarPosGauge_pos_of_mem_sphere hv1 hu ξ).ne' hlinf0

theorem lpPolarNegGauge_pos_of_mem_sphere {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {p : ℝ} (hp : 1 ≤ p) (ξ : sphere (0 : E) 1) :
    0 < lpPolarNegGauge p u ξ.1 := by
  rw [← lpPolarPosGauge_neg]
  exact lpPolarPosGauge_pos_of_mem_sphere hv1 hg1 hu hp ⟨-ξ.1, by simp⟩

theorem isBoundedStarBody_lpPolarPosBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {p : ℝ} (hp : 1 ≤ p) :
    Convex.IsBoundedStarBody (lpPolarPosBody p u) :=
  Convex.IsBoundedStarBody.of_gauge_pos (continuous_lpPolarPosGauge hg1 hp)
    (lpPolarPosGauge_nonneg p u)
    (fun _ hc y ↦ lpPolarPosGauge_smul_pos (zero_lt_one.trans_le hp) u hc y)
    (lpPolarPosGauge_pos_of_mem_sphere hv1 hg1 hu hp)

theorem isBoundedStarBody_lpPolarNegBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {p : ℝ} (hp : 1 ≤ p) :
    Convex.IsBoundedStarBody (lpPolarNegBody p u) := by
  rw [← neg_lpPolarPosBody]; exact (isBoundedStarBody_lpPolarPosBody hv1 hg1 hu hp).neg

theorem isCompact_lpPolarPosBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {p : ℝ} (hp : 1 ≤ p) :
    IsCompact (lpPolarPosBody p u) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_lpPolarPosGauge hg1 hp) continuous_const)
    (isBoundedStarBody_lpPolarPosBody hv1 hg1 hu hp).isBounded

theorem isCompact_lpPolarNegBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {p : ℝ} (hp : 1 ≤ p) :
    IsCompact (lpPolarNegBody p u) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_lpPolarNegGauge hg1 hp) continuous_const)
    (isBoundedStarBody_lpPolarNegBody hv1 hg1 hu hp).isBounded

end EndpointAndClassicalRegularity

end Papers.arxiv_2601_05153
