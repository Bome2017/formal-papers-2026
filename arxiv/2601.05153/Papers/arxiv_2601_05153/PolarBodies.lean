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

public import PaperLib.Analysis.Sobolev.AnisotropicPolyaSzego.Basic
public import PaperLib.Geometry.Convex.StarDualMixed.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Fractional and Classical $L^p$ and $L^\infty$ Polar Projection Bodies

This module defines the symmetric $s$-fractional and classical $L^p$ and $L^\infty$ polar
projection gauges and bodies on a finite-dimensional real inner product space $E$, establishes
boundedness and positive finite measure of strict-fraction $L^\infty$ superlevel sets for nonzero
functions in $W^{1,1}(E) \cap W^{1,\infty}(E)$, and proves star-body regularity, origin-symmetry,
convexity, compactness, and uniform centered-ball containment for $\Pi^*_\infty u$, $\Pi^*_p u$,
and $\Pi^{*,s}_\infty f$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_05153.fracLpPolarGauge`,
  `Papers.arxiv_2601_05153.fracLpPolarBody`:
  $s$-fractional $L^p$ polar projection gauge and body $\Pi^{*,s}_p f$.
* `Papers.arxiv_2601_05153.lpPolarGauge`,
  `Papers.arxiv_2601_05153.lpPolarBody`:
  classical $L^p$ polar projection gauge and body $\Pi^*_p u$.
* `Papers.arxiv_2601_05153.fracLinftyPolarGauge`,
  `Papers.arxiv_2601_05153.fracLinftyPolarBody`:
  $s$-fractional $L^\infty$ polar projection gauge and body $\Pi^{*,s}_\infty f$.
* `Papers.arxiv_2601_05153.linftyPolarGauge`,
  `Papers.arxiv_2601_05153.linftyPolarBody`:
  endpoint $L^\infty$ polar projection gauge and body $\Pi^*_\infty u$.
* `Papers.arxiv_2601_05153.superlevelAbsSet`,
  `Papers.arxiv_2601_05153.superlevelPosSet`,
  `Papers.arxiv_2601_05153.superlevelNegSet`,
  `Papers.arxiv_2601_05153.isBounded_superlevelAbsSet`:
  boundedness and positive finite measure of strict-fraction $L^\infty$ superlevel sets.
* `Papers.arxiv_2601_05153.isBoundedStarBody_linftyPolarBody`,
  `Papers.arxiv_2601_05153.convex_linftyPolarBody`,
  `Papers.arxiv_2601_05153.isCompact_linftyPolarBody`,
  `Papers.arxiv_2601_05153.isBoundedStarBody_lpPolarBody`,
  `Papers.arxiv_2601_05153.isBoundedStarBody_fracLinftyPolarBody`,
  `Papers.arxiv_2601_05153.exists_fracLinftyPolarBody_subset_closedBall`:
  star-body regularity, convexity, compactness, and uniform ball containment.

## Source correspondence

* `arXiv:2601.05153v1`, `\label{sec:prelim}` and `\label{sec:linfty-bodies}`:
  * `\label{def.fracLp}`: `fracLpPolarGauge`, `fracLpPolarBody`, `lpPolarGauge`, `lpPolarBody`.
  * `\label{def.Linfty}`: `fracLinftyPolarGauge`, `fracLinftyPolarBody`, `linftyPolarGauge`,
    `linftyPolarBody`.
  * `\label{claim.W_alpha_bounded}`: `superlevelAbsSet`, `isBounded_superlevelAbsSet`,
    `volume_superlevelAbsSet_pos`, `volume_superlevelAbsSet_lt_top`,
    `isBounded_superlevelPosSet`, `isBounded_superlevelNegSet`.
  * `\label{prop.exist.infi.polar}` (parts (ii)--(iii)): `isBoundedStarBody_fracLinftyPolarBody`,
    `exists_fracLinftyPolarBody_subset_closedBall`, `isBoundedStarBody_linftyPolarBody`,
    `convex_linftyPolarBody`, `isCompact_linftyPolarBody`, `zero_mem_interior_linftyPolarBody`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2601_05153

open AnisotropicSobolev

/-! ### 1. Polar projection gauges and bodies -/

section FracLinftyBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $s$-fractional $L^\infty$ polar projection gauge
$\|\xi\|_{\Pi^{*,s}_\infty f} =
  (\sup_{(x, t) \in E \times (0, \infty)} |f(x + t\xi) - f(x)| / t^s)^{1/s}$. -/
def fracLinftyPolarGauge (s : ℝ) (f : E → ℝ) (ξ : E) : ℝ :=
  (sSup ((fun q : E × {t : ℝ // 0 < t} ↦ |f (q.1 + q.2.1 • ξ) - f q.1| / q.2.1 ^ s) ''
    Set.univ)) ^ (1 / s)

/-- The $s$-fractional $L^\infty$ polar projection body
$\Pi^{*,s}_\infty f = \{\xi \mid \|\xi\|_{\Pi^{*,s}_\infty f} \le 1\}$. -/
def fracLinftyPolarBody (s : ℝ) (f : E → ℝ) : Set E :=
  {ξ : E | fracLinftyPolarGauge s f ξ ≤ 1}

/-- Definitional formula for `fracLinftyPolarGauge`. -/
theorem fracLinftyPolarGauge_def (s : ℝ) (f : E → ℝ) (ξ : E) :
    fracLinftyPolarGauge s f ξ =
      (sSup ((fun q : E × {t : ℝ // 0 < t} ↦ |f (q.1 + q.2.1 • ξ) - f q.1| / q.2.1 ^ s) ''
        Set.univ)) ^ (1 / s) := rfl

/-- Definitional formula for `fracLinftyPolarBody`. -/
theorem fracLinftyPolarBody_def (s : ℝ) (f : E → ℝ) :
    fracLinftyPolarBody s f = {ξ : E | fracLinftyPolarGauge s f ξ ≤ 1} := rfl

@[simp, grind =]
theorem mem_fracLinftyPolarBody_iff {s : ℝ} {f : E → ℝ} {ξ : E} :
    ξ ∈ fracLinftyPolarBody s f ↔ fracLinftyPolarGauge s f ξ ≤ 1 := Iff.rfl

private theorem sSup_fracLinftyQuotient_nonneg (s : ℝ) (f : E → ℝ) (ξ : E) :
    0 ≤ sSup ((fun q : E × {t : ℝ // 0 < t} ↦ |f (q.1 + q.2.1 • ξ) - f q.1| / q.2.1 ^ s) ''
      Set.univ) :=
  Real.sSup_nonneg <| by
    rintro _ ⟨q, -, rfl⟩
    exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg q.2.2.le s)

/-- `fracLinftyPolarGauge` is nonnegative everywhere. -/
theorem fracLinftyPolarGauge_nonneg (s : ℝ) (f : E → ℝ) (ξ : E) :
    0 ≤ fracLinftyPolarGauge s f ξ :=
  Real.rpow_nonneg (sSup_fracLinftyQuotient_nonneg s f ξ) (1 / s)

@[simp, grind =]
theorem fracLinftyPolarGauge_zero {s : ℝ} (hs : s ≠ 0) (f : E → ℝ) :
    fracLinftyPolarGauge s f 0 = 0 := by
  have himg : ((fun q : E × {t : ℝ // 0 < t} ↦
      |f (q.1 + q.2.1 • (0 : E)) - f q.1| / q.2.1 ^ s) '' Set.univ) = {(0 : ℝ)} := by
    ext y
    simp only [mem_image, mem_univ, true_and, smul_zero, add_zero, sub_self, abs_zero, zero_div,
      mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun hy ↦ ⟨((0 : E), ⟨1, zero_lt_one⟩), hy.symm⟩⟩
  rw [fracLinftyPolarGauge_def, himg, csSup_singleton, Real.zero_rpow (one_div_ne_zero hs)]

@[simp, grind =]
theorem fracLinftyPolarGauge_neg (s : ℝ) (f : E → ℝ) (ξ : E) :
    fracLinftyPolarGauge s f (-ξ) = fracLinftyPolarGauge s f ξ := by
  rw [fracLinftyPolarGauge_def, fracLinftyPolarGauge_def]
  congr 2; ext y; simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨⟨x, t⟩, hy⟩ ↦ ⟨⟨x - t.1 • ξ, t⟩, by
      simpa only [sub_add_cancel, smul_neg, ← sub_eq_add_neg, abs_sub_comm] using hy⟩,
    fun ⟨⟨x, t⟩, hy⟩ ↦ ⟨⟨x + t.1 • ξ, t⟩, by
      simpa only [smul_neg, add_neg_cancel_right, abs_sub_comm] using hy⟩⟩

@[simp, grind =]
theorem neg_fracLinftyPolarBody (s : ℝ) (f : E → ℝ) :
    -fracLinftyPolarBody s f = fracLinftyPolarBody s f := by
  ext ξ; simp [Set.mem_neg]

/-- Positive $1$-homogeneity of `fracLinftyPolarGauge` for $s > 0$. -/
theorem fracLinftyPolarGauge_smul_pos {s : ℝ} (hs : 0 < s) (f : E → ℝ) {c : ℝ} (hc : 0 < c)
    (ξ : E) :
    fracLinftyPolarGauge s f (c • ξ) = c * fracLinftyPolarGauge s f ξ := by
  set S : E → Set ℝ := fun η ↦
    (fun q : E × {t : ℝ // 0 < t} ↦ |f (q.1 + q.2.1 • η) - f q.1| / q.2.1 ^ s) '' Set.univ
  have hcs : c ^ s ≠ 0 := (Real.rpow_pos_of_pos hc s).ne'
  have hset : S (c • ξ) = (c ^ s) • S ξ := by
    ext y; simp only [S, mem_image, mem_univ, true_and, mem_smul_set, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, t⟩, rfl⟩
      refine ⟨|f (x + (c * t.1) • ξ) - f x| / (c * t.1) ^ s,
        ⟨⟨x, ⟨c * t.1, mul_pos hc t.2⟩⟩, rfl⟩, ?_⟩
      rw [Real.mul_rpow hc.le t.2.le, ← smul_smul, smul_comm c t.1 ξ]; field_simp [hcs]
    · rintro ⟨_, ⟨⟨x, r⟩, rfl⟩, rfl⟩
      refine ⟨⟨x, ⟨c⁻¹ * r.1, mul_pos (inv_pos.2 hc) r.2⟩⟩, ?_⟩
      have hcr : (c⁻¹ * r.1) • (c • ξ) = r.1 • ξ := by
        rw [smul_smul, mul_comm c⁻¹ r.1, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
      rw [hcr, Real.mul_rpow (inv_nonneg.2 hc.le) r.2.le, Real.inv_rpow hc.le]; field_simp [hcs]
  change (sSup (S (c • ξ))) ^ (1 / s) = c * (sSup (S ξ)) ^ (1 / s)
  rw [hset, Real.sSup_smul_of_nonneg (Real.rpow_nonneg hc.le s), smul_eq_mul,
    Real.mul_rpow (Real.rpow_nonneg hc.le s) (sSup_fracLinftyQuotient_nonneg s f ξ),
    ← Real.rpow_mul hc.le, mul_one_div_cancel hs.ne', Real.rpow_one]

/-- Raising `fracLinftyPolarGauge s f ξ` to the power $s \ne 0$ recovers the difference-quotient
supremum. -/
theorem fracLinftyPolarGauge_rpow {s : ℝ} (hs : s ≠ 0) (f : E → ℝ) (ξ : E) :
    fracLinftyPolarGauge s f ξ ^ s =
      sSup ((fun q : E × {t : ℝ // 0 < t} ↦ |f (q.1 + q.2.1 • ξ) - f q.1| / q.2.1 ^ s) ''
        Set.univ) := by
  rw [fracLinftyPolarGauge_def, ← Real.rpow_mul (sSup_fracLinftyQuotient_nonneg s f ξ),
    one_div_mul_cancel hs, Real.rpow_one]

/-- Exact Minkowski ray-gauge recovery for `fracLinftyPolarBody` when $s > 0$. -/
@[simp, grind =]
theorem toReal_erayGauge_fracLinftyPolarBody {s : ℝ} (hs : 0 < s) (f : E → ℝ) (ξ : E) :
    (Convex.erayGauge (fracLinftyPolarBody s f) ξ).toReal = fracLinftyPolarGauge s f ξ :=
  Convex.toReal_erayGauge_setOf_le_one (fracLinftyPolarGauge_nonneg s f)
    (fun _ hc y ↦ fracLinftyPolarGauge_smul_pos hs f hc y) ξ

end FracLinftyBasic

section LpPolarBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- The classical $L^p$ polar projection gauge
$\|\xi\|_{\Pi^*_p u} = (\int_E |\langle \nabla u(x), \xi \rangle|^p \, dx)^{1/p}$. -/
def lpPolarGauge (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) (ξ : E) : ℝ :=
  (∫ x : E, |⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ| ^ p ∂(volume : Measure E)) ^ (1 / p)

/-- The classical $L^p$ polar projection body
$\Pi^*_p u = \{\xi \mid \|\xi\|_{\Pi^*_p u} \le 1\}$. -/
def lpPolarBody (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) : Set E :=
  {ξ : E | lpPolarGauge p u ξ ≤ 1}

/-- Definitional formula for `lpPolarGauge`. -/
theorem lpPolarGauge_def (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) (ξ : E) :
    lpPolarGauge p u ξ =
      (∫ x : E, |⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ| ^ p ∂(volume : Measure E)) ^ (1 / p) := rfl

/-- Definitional formula for `lpPolarBody`. -/
theorem lpPolarBody_def (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) :
    lpPolarBody p u = {ξ : E | lpPolarGauge p u ξ ≤ 1} := rfl

@[simp, grind =]
theorem mem_lpPolarBody_iff {p : ℝ} {u : TauCeti.W1p (volume : Measure E) ⊤ q} {ξ : E} :
    ξ ∈ lpPolarBody p u ↔ lpPolarGauge p u ξ ≤ 1 := Iff.rfl

/-- `lpPolarGauge` is nonnegative everywhere. -/
theorem lpPolarGauge_nonneg (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) (ξ : E) :
    0 ≤ lpPolarGauge p u ξ :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (1 / p)

@[simp, grind =]
theorem lpPolarGauge_zero {p : ℝ} (hp : p ≠ 0) (u : TauCeti.W1p (volume : Measure E) ⊤ q) :
    lpPolarGauge p u 0 = 0 := by
  simp [lpPolarGauge_def, Real.zero_rpow hp, Real.zero_rpow (inv_ne_zero hp)]

@[simp, grind =]
theorem lpPolarGauge_neg (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) (ξ : E) :
    lpPolarGauge p u (-ξ) = lpPolarGauge p u ξ := by
  simp [lpPolarGauge_def, inner_neg_right]

@[simp, grind =]
theorem neg_lpPolarBody (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ q) :
    -lpPolarBody p u = lpPolarBody p u := by
  ext ξ; simp [Set.mem_neg]

/-- Positive $1$-homogeneity of `lpPolarGauge` for $p > 0$. -/
theorem lpPolarGauge_smul_pos {p : ℝ} (hp : 0 < p) (u : TauCeti.W1p (volume : Measure E) ⊤ q)
    {c : ℝ} (hc : 0 < c) (ξ : E) :
    lpPolarGauge p u (c • ξ) = c * lpPolarGauge p u ξ := by
  have hfun : (fun x : E ↦ |⟪TauCeti.W1p.gradient u x, c • ξ⟫_ℝ| ^ p) =
      fun x : E ↦ c ^ p * |⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ| ^ p := by
    ext x; rw [inner_smul_right, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
  rw [lpPolarGauge_def, lpPolarGauge_def, hfun, integral_const_mul,
    Real.mul_rpow (Real.rpow_nonneg hc.le p)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    ← Real.rpow_mul hc.le, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Raising `lpPolarGauge p u ξ` to the power $p \ne 0$ recovers the directional gradient $L^p$
integral. -/
theorem lpPolarGauge_rpow {p : ℝ} (hp : p ≠ 0) (u : TauCeti.W1p (volume : Measure E) ⊤ q)
    (ξ : E) :
    lpPolarGauge p u ξ ^ p =
      ∫ x : E, |⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ| ^ p ∂(volume : Measure E) := by
  rw [lpPolarGauge_def,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    one_div_mul_cancel hp, Real.rpow_one]

/-- Exact Minkowski ray-gauge recovery for `lpPolarBody` when $p > 0$. -/
@[simp, grind =]
theorem toReal_erayGauge_lpPolarBody {p : ℝ} (hp : 0 < p)
    (u : TauCeti.W1p (volume : Measure E) ⊤ q) (ξ : E) :
    (Convex.erayGauge (lpPolarBody p u) ξ).toReal = lpPolarGauge p u ξ :=
  Convex.toReal_erayGauge_setOf_le_one (lpPolarGauge_nonneg p u)
    (fun _ hc y ↦ lpPolarGauge_smul_pos hp u hc y) ξ

end LpPolarBasic

section MeasurePolarBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The $s$-fractional $L^p$ polar projection gauge
$\|\xi\|_{\Pi^{*,s}_p f} =
  (p(1-s) \int_0^\infty t^{-ps-1} \int_E |f(x + t\xi) - f(x)|^p \, dx \, dt)^{1/(ps)}$. -/
def fracLpPolarGauge (s p : ℝ) (f : E → ℝ) (ξ : E) : ℝ :=
  (p * (1 - s) * ∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
    ∫ x : E, |f (x + t • ξ) - f x| ^ p ∂(volume : Measure E)) ^ (1 / (p * s))

/-- The $s$-fractional $L^p$ polar projection body
$\Pi^{*,s}_p f = \{\xi \mid \|\xi\|_{\Pi^{*,s}_p f} \le 1\}$. -/
def fracLpPolarBody (s p : ℝ) (f : E → ℝ) : Set E :=
  {ξ : E | fracLpPolarGauge s p f ξ ≤ 1}

/-- The endpoint $L^\infty$ polar projection gauge
$\|\xi\|_{\Pi^*_\infty u} = \mathrm{ess\,sup}_{x \in E} |\langle \nabla u(x), \xi \rangle|$. -/
def linftyPolarGauge (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) : ℝ :=
  (eLpNorm (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) ⊤ (volume : Measure E)).toReal

/-- The endpoint $L^\infty$ polar projection body
$\Pi^*_\infty u = \{\xi \mid \|\xi\|_{\Pi^*_\infty u} \le 1\}$. -/
def linftyPolarBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) : Set E :=
  {ξ : E | linftyPolarGauge u ξ ≤ 1}

/-- Definitional formula for `fracLpPolarGauge`. -/
theorem fracLpPolarGauge_def (s p : ℝ) (f : E → ℝ) (ξ : E) :
    fracLpPolarGauge s p f ξ =
      (p * (1 - s) * ∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
        ∫ x : E, |f (x + t • ξ) - f x| ^ p ∂(volume : Measure E)) ^ (1 / (p * s)) := rfl

/-- Definitional formula for `fracLpPolarBody`. -/
theorem fracLpPolarBody_def (s p : ℝ) (f : E → ℝ) :
    fracLpPolarBody s p f = {ξ : E | fracLpPolarGauge s p f ξ ≤ 1} := rfl

@[simp, grind =]
theorem mem_fracLpPolarBody_iff {s p : ℝ} {f : E → ℝ} {ξ : E} :
    ξ ∈ fracLpPolarBody s p f ↔ fracLpPolarGauge s p f ξ ≤ 1 := Iff.rfl

/-- Definitional formula for `linftyPolarGauge`. -/
theorem linftyPolarGauge_def (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    linftyPolarGauge u ξ =
      (eLpNorm (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) ⊤ (volume : Measure E)).toReal :=
  rfl

/-- Definitional formula for `linftyPolarBody`. -/
theorem linftyPolarBody_def (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    linftyPolarBody u = {ξ : E | linftyPolarGauge u ξ ≤ 1} := rfl

@[simp, grind =]
theorem mem_linftyPolarBody_iff {u : TauCeti.W1p (volume : Measure E) ⊤ ∞} {ξ : E} :
    ξ ∈ linftyPolarBody u ↔ linftyPolarGauge u ξ ≤ 1 := Iff.rfl

private theorem fracLpEnergy_nonneg {s p : ℝ} (hs : s ≤ 1) (hp : 0 ≤ p) (f : E → ℝ) (ξ : E) :
    0 ≤ p * (1 - s) * ∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
      ∫ x : E, |f (x + t • ξ) - f x| ^ p ∂(volume : Measure E) :=
  mul_nonneg (mul_nonneg hp (sub_nonneg.2 hs)) <| setIntegral_nonneg measurableSet_Ioi fun _ ht ↦
    mul_nonneg (Real.rpow_nonneg ht.out.le _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)

/-- `fracLpPolarGauge` is nonnegative when $s \le 1$ and $0 \le p$. -/
theorem fracLpPolarGauge_nonneg {s p : ℝ} (hs : s ≤ 1) (hp : 0 ≤ p) (f : E → ℝ) (ξ : E) :
    0 ≤ fracLpPolarGauge s p f ξ :=
  Real.rpow_nonneg (fracLpEnergy_nonneg hs hp f ξ) (1 / (p * s))

@[simp, grind =]
theorem fracLpPolarGauge_zero {s p : ℝ} (hs : s ≠ 0) (hp : p ≠ 0) (f : E → ℝ) :
    fracLpPolarGauge s p f 0 = 0 := by
  simp [fracLpPolarGauge_def, Real.zero_rpow hp,
    Real.zero_rpow (mul_ne_zero (inv_ne_zero hs) (inv_ne_zero hp))]

@[simp, grind =]
theorem fracLpPolarGauge_neg (s p : ℝ) (f : E → ℝ) (ξ : E) :
    fracLpPolarGauge s p f (-ξ) = fracLpPolarGauge s p f ξ := by
  rw [fracLpPolarGauge_def, fracLpPolarGauge_def]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  congr 1
  rw [← integral_add_right_eq_self _ (t • ξ)]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [smul_neg, abs_sub_comm])

@[simp, grind =]
theorem neg_fracLpPolarBody (s p : ℝ) (f : E → ℝ) :
    -fracLpPolarBody s p f = fracLpPolarBody s p f := by
  ext ξ; simp [Set.mem_neg]

/-- Positive $1$-homogeneity of `fracLpPolarGauge` for $s \in (0, 1)$ and $p > 0$. -/
theorem fracLpPolarGauge_smul_pos {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p)
    (f : E → ℝ) {c : ℝ} (hc : 0 < c) (ξ : E) :
    fracLpPolarGauge s p f (c • ξ) = c * fracLpPolarGauge s p f ξ := by
  have hps : p * s ≠ 0 := mul_ne_zero hp.ne' hs.1.ne'
  set G : ℝ → ℝ := fun τ ↦ τ ^ (-(p * s) - 1) *
    ∫ x : E, |f (x + τ • ξ) - f x| ^ p ∂(volume : Measure E)
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
        (∫ x : E, |f (x + t • (c • ξ)) - f x| ^ p ∂(volume : Measure E)) =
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
  rw [fracLpPolarGauge_def, fracLpPolarGauge_def, hcongr, hscale,
    Real.mul_rpow (Real.rpow_nonneg hc.le _) (fracLpEnergy_nonneg hs.2.le hp.le f ξ),
    ← Real.rpow_mul hc.le, mul_one_div_cancel hps, Real.rpow_one]

/-- Raising `fracLpPolarGauge s p f ξ` to the power $p s$ recovers the scaled directional
Gagliardo integral. -/
theorem fracLpPolarGauge_rpow {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p)
    (f : E → ℝ) (ξ : E) :
    fracLpPolarGauge s p f ξ ^ (p * s) =
      p * (1 - s) * ∫ t in Set.Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
        ∫ x : E, |f (x + t • ξ) - f x| ^ p ∂(volume : Measure E) := by
  rw [fracLpPolarGauge_def, ← Real.rpow_mul (fracLpEnergy_nonneg hs.2.le hp.le f ξ),
    one_div_mul_cancel (mul_ne_zero hp.ne' hs.1.ne'), Real.rpow_one]

/-- Exact Minkowski ray-gauge recovery for `fracLpPolarBody`. -/
@[simp, grind =]
theorem toReal_erayGauge_fracLpPolarBody {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p)
    (f : E → ℝ) (ξ : E) :
    (Convex.erayGauge (fracLpPolarBody s p f) ξ).toReal = fracLpPolarGauge s p f ξ :=
  Convex.toReal_erayGauge_setOf_le_one (fracLpPolarGauge_nonneg hs.2.le hp.le f)
    (fun _ hc y ↦ fracLpPolarGauge_smul_pos hs hp f hc y) ξ

/-- Almost-everywhere congruence of `fracLpPolarGauge` with respect to `volume`. -/
theorem fracLpPolarGauge_congr_ae {s p : ℝ} {f₁ f₂ : E → ℝ}
    (h : f₁ =ᵐ[volume] f₂) (ξ : E) :
    fracLpPolarGauge s p f₁ ξ = fracLpPolarGauge s p f₂ ξ := by
  rw [fracLpPolarGauge_def, fracLpPolarGauge_def]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  congr 1
  have htr := (measurePreserving_add_right volume (t • ξ)).quasiMeasurePreserving.ae_eq_comp h
  refine integral_congr_ae ?_
  filter_upwards [htr, h] with x hx₁ hx₂
  dsimp only [Function.comp_apply] at hx₁
  rw [hx₁, hx₂]

/-- Almost-everywhere congruence of `fracLpPolarBody` with respect to `volume`. -/
theorem fracLpPolarBody_congr_ae {s p : ℝ} {f₁ f₂ : E → ℝ} (h : f₁ =ᵐ[volume] f₂) :
    fracLpPolarBody s p f₁ = fracLpPolarBody s p f₂ := by
  ext ξ; simp [fracLpPolarGauge_congr_ae h ξ]

@[simp, grind =]
theorem lpPolarGauge_toW1p (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (ξ : E) :
    lpPolarGauge p (toW1p u hv1 hg1 q) ξ = lpPolarGauge p u ξ := by
  rw [lpPolarGauge_def, lpPolarGauge_def]; congr 1
  exact integral_congr_ae ((gradient_toW1p_ae u hv1 hg1 q).mono fun _ hx ↦ by
    dsimp only; rw [hx])

@[simp, grind =]
theorem lpPolarBody_toW1p (p : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    lpPolarBody p (toW1p u hv1 hg1 q) = lpPolarBody p u := by
  ext ξ; simp

/-- For any `u ∈ W^{1,∞}(E)` and direction `ξ : E`, `x ↦ ⟪∇u(x), ξ⟫` lies in `L^∞(E)`. -/
theorem memLp_top_inner_gradient (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    MemLp (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) ∞ volume := by
  have hg : MemLp (TauCeti.W1p.gradient u : E → E) ∞ volume :=
    (Lp.memLp (TauCeti.W1p.gradient u)).mono_measure (by simp)
  simpa only [real_inner_comm] using hg.const_inner ξ

/-- `linftyPolarGauge` is nonnegative everywhere. -/
theorem linftyPolarGauge_nonneg (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    0 ≤ linftyPolarGauge u ξ := ENNReal.toReal_nonneg

@[simp, grind =]
theorem linftyPolarGauge_zero (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    linftyPolarGauge u 0 = 0 := by simp [linftyPolarGauge_def]

@[simp, grind =]
theorem linftyPolarGauge_neg (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    linftyPolarGauge u (-ξ) = linftyPolarGauge u ξ := by
  have heq : (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, -ξ⟫_ℝ) =
      -(fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) := funext fun _ ↦ inner_neg_right _ _
  rw [linftyPolarGauge_def, linftyPolarGauge_def, heq, eLpNorm_neg]

@[simp, grind =]
theorem neg_linftyPolarBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    -linftyPolarBody u = linftyPolarBody u := by
  ext ξ; simp [Set.mem_neg]

/-- Positive $1$-homogeneity of `linftyPolarGauge`. -/
theorem linftyPolarGauge_smul_pos (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    {c : ℝ} (hc : 0 < c) (ξ : E) :
    linftyPolarGauge u (c • ξ) = c * linftyPolarGauge u ξ := by
  have heq : (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, c • ξ⟫_ℝ) =
      c • (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) := funext fun _ ↦ inner_smul_right _ _ _
  rw [linftyPolarGauge_def, linftyPolarGauge_def, heq, eLpNorm_const_smul, ENNReal.toReal_mul,
    Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg c), abs_of_pos hc]

/-- Subadditivity of `linftyPolarGauge`. -/
theorem linftyPolarGauge_add_le (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ η : E) :
    linftyPolarGauge u (ξ + η) ≤ linftyPolarGauge u ξ + linftyPolarGauge u η := by
  have hξ := memLp_top_inner_gradient u ξ
  have hη := memLp_top_inner_gradient u η
  have hsum : (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ + η⟫_ℝ) =
      (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) +
        (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, η⟫_ℝ) := funext fun _ ↦ inner_add_right _ _ _
  have hle : eLpNorm (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ + η⟫_ℝ) ⊤ volume ≤
      eLpNorm (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) ⊤ volume +
        eLpNorm (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, η⟫_ℝ) ⊤ volume := by
    rw [hsum]; exact eLpNorm_add_le le_top
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hξ.eLpNorm_ne_top, hη.eLpNorm_ne_top⟩)
    hle).trans_eq (ENNReal.toReal_add hξ.eLpNorm_ne_top hη.eLpNorm_ne_top)

/-- Cauchy–Schwarz upper bound for `linftyPolarGauge`. -/
theorem linftyPolarGauge_le_mul_norm (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    linftyPolarGauge u ξ ≤
      (eLpNorm (TauCeti.W1p.gradient u : E → E) ⊤ volume).toReal * ‖ξ‖ := by
  have hg : MemLp (TauCeti.W1p.gradient u : E → E) ∞ volume :=
    (Lp.memLp (TauCeti.W1p.gradient u)).mono_measure (by simp)
  have hle : eLpNorm (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) ⊤ volume ≤
      eLpNorm (‖ξ‖ • (TauCeti.W1p.gradient u : E → E)) ⊤ volume := by
    refine eLpNorm_mono_ae (memLp_top_inner_gradient u ξ).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg ξ),
      mul_comm ‖ξ‖]
    exact abs_real_inner_le_norm _ _
  calc linftyPolarGauge u ξ
      ≤ (eLpNorm (‖ξ‖ • (TauCeti.W1p.gradient u : E → E)) ⊤ volume).toReal :=
        ENNReal.toReal_mono (hg.const_smul ‖ξ‖).eLpNorm_ne_top hle
    _ = (eLpNorm (TauCeti.W1p.gradient u : E → E) ⊤ volume).toReal * ‖ξ‖ := by
        rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
          ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (norm_nonneg ξ), mul_comm]

/-- Continuity of `linftyPolarGauge u` on $E$. -/
theorem continuous_linftyPolarGauge (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    Continuous (linftyPolarGauge u) := by
  set K : ℝ := (eLpNorm (TauCeti.W1p.gradient u : E → E) ⊤ volume).toReal
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal K) fun ξ η ↦ ?_).continuous
  rw [Real.coe_toNNReal K ENNReal.toReal_nonneg, Real.dist_eq, dist_eq_norm, abs_le]
  have h1 := (sub_add_cancel ξ η ▸ linftyPolarGauge_add_le u (ξ - η) η).trans
    (add_le_add (linftyPolarGauge_le_mul_norm u (ξ - η)) le_rfl)
  have h2 := (sub_add_cancel η ξ ▸ linftyPolarGauge_add_le u (η - ξ) ξ).trans
    (add_le_add (norm_sub_rev ξ η ▸ linftyPolarGauge_le_mul_norm u (η - ξ)) le_rfl)
  exact ⟨by linarith, by linarith⟩

/-- Exact Minkowski ray-gauge recovery for `linftyPolarBody`. -/
@[simp, grind =]
theorem toReal_erayGauge_linftyPolarBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) (ξ : E) :
    (Convex.erayGauge (linftyPolarBody u) ξ).toReal = linftyPolarGauge u ξ :=
  Convex.toReal_erayGauge_setOf_le_one (linftyPolarGauge_nonneg u)
    (fun _ hc y ↦ linftyPolarGauge_smul_pos u hc y) ξ

end MeasurePolarBasic

/-! ### 2. Superlevel sets and boundedness in $W^{1,1} \cap W^{1,\infty}$ -/

section SuperlevelSets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Two-sided strict-fraction $L^\infty$ superlevel set
$\mathscr{S}_\alpha(u) = \{x \in E \mid \alpha \|u\|_{L^\infty(E)} \le |u^*(x)|\}$. -/
def superlevelAbsSet (α : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) : Set E :=
  {x : E | α * (eLpNorm (TauCeti.W1p.value u : E → ℝ) ⊤ volume).toReal ≤
    |continuousRep u x|}

/-- Positive-part strict-fraction $L^\infty$ superlevel set
$\mathscr{S}_\alpha^+(u) = \{x \in E \mid \alpha \|u\|_{L^\infty(E)} \le \max(u^*(x), 0)\}$. -/
def superlevelPosSet (α : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) : Set E :=
  {x : E | α * (eLpNorm (TauCeti.W1p.value u : E → ℝ) ⊤ volume).toReal ≤
    max (continuousRep u x) 0}

/-- Negative-part strict-fraction $L^\infty$ superlevel set
$\mathscr{S}_\alpha^-(u) = \{x \in E \mid \alpha \|u\|_{L^\infty(E)} \le \max(-u^*(x), 0)\}$. -/
def superlevelNegSet (α : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) : Set E :=
  {x : E | α * (eLpNorm (TauCeti.W1p.value u : E → ℝ) ⊤ volume).toReal ≤
    max (-continuousRep u x) 0}

/-- Definitional formula for `superlevelAbsSet`. -/
theorem superlevelAbsSet_def (α : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    superlevelAbsSet α u =
      {x : E | α * (eLpNorm (TauCeti.W1p.value u : E → ℝ) ⊤ volume).toReal ≤
        |continuousRep u x|} := rfl

/-- Definitional formula for `superlevelPosSet`. -/
theorem superlevelPosSet_def (α : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    superlevelPosSet α u =
      {x : E | α * (eLpNorm (TauCeti.W1p.value u : E → ℝ) ⊤ volume).toReal ≤
        max (continuousRep u x) 0} := rfl

/-- Definitional formula for `superlevelNegSet`. -/
theorem superlevelNegSet_def (α : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    superlevelNegSet α u =
      {x : E | α * (eLpNorm (TauCeti.W1p.value u : E → ℝ) ⊤ volume).toReal ≤
        max (-continuousRep u x) 0} := rfl

@[simp, grind =]
theorem mem_superlevelAbsSet_iff {α : ℝ} {u : TauCeti.W1p (volume : Measure E) ⊤ ∞} {x : E} :
    x ∈ superlevelAbsSet α u ↔
      α * (eLpNorm (TauCeti.W1p.value u : E → ℝ) ⊤ volume).toReal ≤
        |continuousRep u x| := Iff.rfl

@[simp, grind =]
theorem mem_superlevelPosSet_iff {α : ℝ} {u : TauCeti.W1p (volume : Measure E) ⊤ ∞} {x : E} :
    x ∈ superlevelPosSet α u ↔
      α * (eLpNorm (TauCeti.W1p.value u : E → ℝ) ⊤ volume).toReal ≤
        max (continuousRep u x) 0 := Iff.rfl

@[simp, grind =]
theorem mem_superlevelNegSet_iff {α : ℝ} {u : TauCeti.W1p (volume : Measure E) ⊤ ∞} {x : E} :
    x ∈ superlevelNegSet α u ↔
      α * (eLpNorm (TauCeti.W1p.value u : E → ℝ) ⊤ volume).toReal ≤
        max (-continuousRep u x) 0 := Iff.rfl

/-- Decomposition $\mathscr{S}_\alpha^+(u) \cup \mathscr{S}_\alpha^-(u) = \mathscr{S}_\alpha(u)$. -/
theorem superlevelPosSet_union_superlevelNegSet (α : ℝ)
    (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    superlevelPosSet α u ∪ superlevelNegSet α u = superlevelAbsSet α u := by
  ext x
  simp only [mem_union, mem_superlevelPosSet_iff, mem_superlevelNegSet_iff,
    mem_superlevelAbsSet_iff]
  set y := continuousRep u x
  have hmax : max (max y 0) (max (-y) 0) = |y| := by
    rcases le_total 0 y with hy | hy
    · rw [max_eq_left hy, max_eq_right (neg_nonpos.2 hy), max_eq_left hy, abs_of_nonneg hy]
    · rw [max_eq_right hy, max_eq_left (neg_nonneg.2 hy), max_eq_right (neg_nonneg.2 hy),
        abs_of_nonpos hy]
  rw [← le_max_iff, hmax]

theorem isClosed_superlevelAbsSet (α : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    IsClosed (superlevelAbsSet α u) :=
  isClosed_le continuous_const (continuous_continuousRep u).abs

theorem measurableSet_superlevelAbsSet (α : ℝ) (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    MeasurableSet (superlevelAbsSet α u) :=
  (isClosed_superlevelAbsSet α u).measurableSet

private theorem toReal_eLpNorm_value_eq_norm (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    (eLpNorm (TauCeti.W1p.value u : E → ℝ) ⊤ volume).toReal = ‖TauCeti.W1p.value u‖ := by
  rw [Lp.norm_def]
  simp

/-- Any nonzero `u ∈ W^{1,∞}(E)` has strictly positive `L^∞` norm of its value component. -/
theorem toReal_eLpNorm_value_pos_of_ne_zero {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hu : u ≠ 0) :
    0 < (eLpNorm (TauCeti.W1p.value u : E → ℝ) ⊤ volume).toReal := by
  rw [toReal_eLpNorm_value_eq_norm]
  refine lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ hu ?_
  have hv0 : TauCeti.W1p.value u = 0 := norm_eq_zero.1 h0.symm
  have hval_ae : (TauCeti.W1p.value u : E → ℝ) =ᵐ[volume] 0 := by
    rw [hv0]
    simpa using Lp.coeFn_zero ℝ ∞ ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))
  have hrep_zero : continuousRep u = 0 :=
    ((continuous_continuousRep u).ae_eq_iff_eq (volume : Measure E)
      continuous_zero).1 ((continuousRep_ae_eq u).trans hval_ae)
  have hgrad_ae : (TauCeti.W1p.gradient u : E → E) =ᵐ[volume] 0 := by
    filter_upwards [fderiv_continuousRep_ae_eq u] with x hfd
    rw [hrep_zero] at hfd
    have h0_fd : fderiv ℝ (0 : E → ℝ) x (TauCeti.W1p.gradient u x) = 0 := by simp
    have hinner : ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient u x⟫_ℝ = 0 := by
      rw [← innerSL_apply_apply ℝ, ← hfd, h0_fd]
    exact inner_self_eq_zero.1 hinner
  have hg0 : TauCeti.W1p.gradient u = 0 := by
    rw [← norm_eq_zero, Lp.norm_def]
    have he0 : eLpNorm (TauCeti.W1p.gradient u : E → E) ∞ volume = 0 :=
      (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).2 hgrad_ae
    simp [he0]
  have hv_zero : TauCeti.W1p.value (0 : TauCeti.W1p (volume : Measure E) ⊤ ∞) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  have hg_zero : TauCeti.W1p.gradient (0 : TauCeti.W1p (volume : Measure E) ⊤ ∞) = 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
  exact TauCeti.W1p.ext (hv0.trans hv_zero.symm) (hg0.trans hg_zero.symm)

private theorem exists_gt_mul_toReal_eLpNorm_value {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hu : u ≠ 0) {α : ℝ} (hα : α < 1) :
    ∃ x₀ : E,
      α * (eLpNorm (TauCeti.W1p.value u : E → ℝ) ⊤ volume).toReal <
        |continuousRep u x₀| := by
  set M := (eLpNorm (TauCeti.W1p.value u : E → ℝ) ⊤ volume).toReal
  have hM : 0 < M := toReal_eLpNorm_value_pos_of_ne_zero hu
  by_contra! hle
  rcases lt_or_ge α 0 with hα_neg | hα_nn
  · linarith [hle 0, mul_neg_of_neg_of_pos hα_neg hM,
      abs_nonneg (continuousRep u 0)]
  · have hbound : eLpNorm (continuousRep u) ⊤ volume ≤ ENNReal.ofReal (α * M) := by
      rw [eLpNorm_exponent_top (memLp_continuousRep u).aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs] using hle x)
    rw [eLpNorm_congr_ae (continuousRep_ae_eq u)] at hbound
    have hM_le : M ≤ α * M :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hα_nn hM.le))
    linarith [mul_lt_of_lt_one_left hM hα]

/-- For any nonzero $u \in W^{1,\infty}(E)$ and $\alpha < 1$, $\mathscr{S}_\alpha(u)$ has strictly
positive Lebesgue measure. -/
theorem volume_superlevelAbsSet_pos {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hu : u ≠ 0) {α : ℝ} (hα : α < 1) :
    0 < (volume : Measure E) (superlevelAbsSet α u) := by
  obtain ⟨x₀, hx₀⟩ := exists_gt_mul_toReal_eLpNorm_value hu hα
  set U : Set E :=
    {x : E | α * (eLpNorm (TauCeti.W1p.value u : E → ℝ) ⊤ volume).toReal <
      |continuousRep u x|}
  have hopen : IsOpen U :=
    isOpen_lt continuous_const (continuous_continuousRep u).abs
  have hsub : U ⊆ superlevelAbsSet α u := fun _ hx ↦ by
    rw [mem_superlevelAbsSet_iff]; exact le_of_lt hx
  exact (hopen.measure_pos (volume : Measure E) ⟨x₀, hx₀⟩).trans_le (measure_mono hsub)

/-- For any nonzero $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$ and $\alpha > 0$,
$\mathscr{S}_\alpha(u)$ has finite Lebesgue measure. -/
theorem volume_superlevelAbsSet_lt_top {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) {α : ℝ} (hα : 0 < α) :
    (volume : Measure E) (superlevelAbsSet α u) < ⊤ := by
  set M := (eLpNorm (TauCeti.W1p.value u : E → ℝ) ⊤ volume).toReal
  have hc : 0 < α * M := mul_pos hα (toReal_eLpNorm_value_pos_of_ne_zero hu)
  have hint : Integrable (continuousRep u) volume :=
    memLp_one_iff_integrable.1 (memLp_one_continuousRep u hv1)
  have hmarkov := mul_meas_ge_le_lintegral₀
    hint.norm.aestronglyMeasurable.aemeasurable.ennreal_ofReal (ENNReal.ofReal (α * M))
  have hlint_lt : ∫⁻ x : E, ENNReal.ofReal ‖continuousRep u x‖ ∂volume < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint.norm (.of_forall fun _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hset : superlevelAbsSet α u ⊆
      {x : E | ENNReal.ofReal (α * M) ≤ ENNReal.ofReal ‖continuousRep u x‖} :=
    fun _ hx ↦ by rw [mem_ofPred_eq, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal hx
  have hmul_lt : ENNReal.ofReal (α * M) * (volume : Measure E) (superlevelAbsSet α u) < ⊤ :=
    (mul_le_mul_right (measure_mono hset) _).trans_lt (hmarkov.trans_lt hlint_lt)
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at hmul_lt
  exact lt_irrefl ⊤ hmul_lt

/-- For any nonzero $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$ and $\alpha \in (0, 1)$, the
superlevel set $\mathscr{S}_\alpha(u)$ is metrically bounded. -/
theorem isBounded_superlevelAbsSet {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Bornology.IsBounded (superlevelAbsSet α u) := by
  set M := (eLpNorm (TauCeti.W1p.value u : E → ℝ) ⊤ volume).toReal
  have hM : 0 < M := toReal_eLpNorm_value_pos_of_ne_zero hu
  obtain ⟨K, hK⟩ := exists_lipschitzWith_continuousRep u
  set L : ℝ := (K : ℝ) + 1
  have hL : 0 < L := by positivity
  set r : ℝ := α * M / (2 * L)
  have hr : 0 < r := div_pos (mul_pos hα.1 hM) (mul_pos two_pos hL)
  have hball_sub : ∀ x ∈ superlevelAbsSet α u,
      Metric.ball x r ⊆ superlevelAbsSet (α / 2) u := by
    intro x hx y hy
    rw [mem_ball, dist_eq_norm] at hy
    rw [mem_superlevelAbsSet_iff] at hx ⊢
    have hlip := hK.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at hlip
    have hdiff := abs_sub_abs_le_abs_sub (continuousRep u x)
      (continuousRep u y)
    have hLr : (K : ℝ) * ‖x - y‖ ≤ α * M / 2 := by
      calc (K : ℝ) * ‖x - y‖ ≤ L * ‖y - x‖ := by
            rw [norm_sub_rev]
            exact mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _)
        _ ≤ L * r := mul_le_mul_of_nonneg_left hy.le hL.le
        _ = α * M / 2 := by dsimp [r]; field_simp [hL.ne']
    linarith
  have hfin : (volume : Measure E) (superlevelAbsSet (α / 2) u) ≠ ⊤ :=
    (volume_superlevelAbsSet_lt_top hv1 hu (half_pos hα.1)).ne
  set A : ℕ → Set E := fun k ↦ superlevelAbsSet (α / 2) u \ Metric.closedBall (0 : E) (k : ℝ)
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
    (measurableSet_superlevelAbsSet (α / 2) u).diff measurableSet_closedBall
  have hA_anti : Antitone A := fun _ _ hij ↦
    sdiff_le_sdiff_left (closedBall_subset_closedBall (Nat.cast_le.2 hij))
  have hA_fin : (volume : Measure E) (A 0) ≠ ⊤ :=
    ((measure_mono Set.sdiff_subset).trans_lt (lt_top_iff_ne_top.2 hfin)).ne
  have hA_inter : (⋂ k : ℕ, A k) = ∅ := by
    ext z
    simp only [A, mem_iInter, Set.mem_sdiff, mem_closedBall_zero_iff, not_le,
      mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨k, hk⟩ := exists_nat_ge ‖z‖
    exact ⟨k, fun h ↦ h.2.not_ge hk⟩
  have htend := tendsto_measure_iInter_atTop (fun k ↦ (hA_meas k).nullMeasurableSet) hA_anti
    ⟨0, hA_fin⟩
  rw [hA_inter, measure_empty] at htend
  have hv_pos : 0 < (volume : Measure E) (Metric.ball (0 : E) r) :=
    Metric.isOpen_ball.measure_pos (volume : Measure E) (Metric.nonempty_ball.2 hr)
  obtain ⟨N, hN⟩ := ((tendsto_order.1 htend).2 _ hv_pos).exists
  refine (isBounded_closedBall (x := (0 : E)) (r := (N : ℝ) + r)).subset fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff]
  by_contra! hgt
  have hsubA : Metric.ball x r ⊆ A N := fun y hy ↦ by
    refine ⟨hball_sub x hx hy, ?_⟩
    rw [mem_closedBall_zero_iff, not_le]
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy
    have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
      simpa only [add_sub_cancel] using norm_add_le y (x - y)
    linarith
  have hle : (volume : Measure E) (Metric.ball (0 : E) r) ≤ (volume : Measure E) (A N) := by
    rw [← (volume : Measure E).addHaar_ball_center x r]
    exact measure_mono hsubA
  exact (hle.trans_lt hN).false

/-- Positive-part superlevel sets $\mathscr{S}_\alpha^+(u)$ are bounded for nonzero
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$ and $\alpha \in (0, 1)$. -/
theorem isBounded_superlevelPosSet {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Bornology.IsBounded (superlevelPosSet α u) :=
  (isBounded_superlevelAbsSet hv1 hu hα).subset <| by
    rw [← superlevelPosSet_union_superlevelNegSet α u]; exact subset_union_left

/-- Negative-part superlevel sets $\mathscr{S}_\alpha^-(u)$ are bounded for nonzero
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$ and $\alpha \in (0, 1)$. -/
theorem isBounded_superlevelNegSet {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Bornology.IsBounded (superlevelNegSet α u) :=
  (isBounded_superlevelAbsSet hv1 hu hα).subset <| by
    rw [← superlevelPosSet_union_superlevelNegSet α u]; exact subset_union_right

end SuperlevelSets

/-! ### 3. Star-body regularity, convexity, and boundedness of polar projection bodies -/

section PolarBodyRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Strict positivity of `linftyPolarGauge u` on the unit sphere for nonzero
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$. -/
theorem linftyPolarGauge_pos_of_mem_sphere {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    (ξ : sphere (0 : E) 1) :
    0 < linftyPolarGauge u ξ.1 := by
  refine lt_of_le_of_ne (linftyPolarGauge_nonneg u ξ.1) fun h0 ↦ ?_
  obtain ⟨R, hR_pos, hR⟩ :=
    (isBounded_superlevelAbsSet (α := 1 / 2) hv1 hu ⟨by norm_num, by norm_num⟩).exists_pos_norm_le
  obtain ⟨x₀, hx₀⟩ := exists_gt_mul_toReal_eLpNorm_value hu (by norm_num : (1 / 2 : ℝ) < 1)
  set t : ℝ := ‖x₀‖ + R + 1
  have ht : 0 ≤ t := by positivity
  have hconst := abs_continuousRep_sub_le_essSup u x₀ ξ.1 ht
  rw [← linftyPolarGauge_def, ← h0, mul_zero] at hconst
  have heq : continuousRep u (x₀ + t • ξ.1) = continuousRep u x₀ :=
    sub_eq_zero.1 (abs_nonpos_iff.1 hconst)
  have hnorm_le : ‖x₀ + t • ξ.1‖ ≤ R := hR _ (by rw [mem_superlevelAbsSet_iff, heq]; exact hx₀.le)
  have hnorm_t : ‖t • ξ.1‖ = t := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 ξ.2, mul_one, Real.norm_of_nonneg ht]
  have htri : ‖t • ξ.1‖ ≤ ‖x₀ + t • ξ.1‖ + ‖x₀‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (x₀ + t • ξ.1) x₀
  linarith

/-- For any nonzero $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$, `linftyPolarBody u` is a bounded
star body. -/
theorem isBoundedStarBody_linftyPolarBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    Convex.IsBoundedStarBody (linftyPolarBody u) :=
  Convex.IsBoundedStarBody.of_gauge_pos (continuous_linftyPolarGauge u)
    (linftyPolarGauge_nonneg u) (fun _ hc y ↦ linftyPolarGauge_smul_pos u hc y)
    (linftyPolarGauge_pos_of_mem_sphere hv1 hu)

/-- `linftyPolarBody u` is convex for every $u \in W^{1,\infty}(E)$. -/
theorem convex_linftyPolarBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    Convex ℝ (linftyPolarBody u) := by
  intro ξ hξ η hη a b ha hb hab
  rw [mem_linftyPolarBody_iff] at hξ hη ⊢
  have ha_term : linftyPolarGauge u (a • ξ) ≤ a := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp
    · rw [linftyPolarGauge_smul_pos u ha_pos]
      exact (mul_le_mul_of_nonneg_left hξ ha).trans_eq (mul_one a)
  have hb_term : linftyPolarGauge u (b • η) ≤ b := by
    rcases hb.eq_or_lt with rfl | hb_pos
    · simp
    · rw [linftyPolarGauge_smul_pos u hb_pos]
      exact (mul_le_mul_of_nonneg_left hη hb).trans_eq (mul_one b)
  linarith [linftyPolarGauge_add_le u (a • ξ) (b • η)]

/-- `linftyPolarBody u` is closed for every $u \in W^{1,\infty}(E)$. -/
theorem isClosed_linftyPolarBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    IsClosed (linftyPolarBody u) :=
  isClosed_le (continuous_linftyPolarGauge u) continuous_const

/-- For any nonzero $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$, `linftyPolarBody u` is compact. -/
theorem isCompact_linftyPolarBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    IsCompact (linftyPolarBody u) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_linftyPolarBody u)
    (isBoundedStarBody_linftyPolarBody hv1 hu).isBounded

/-- The origin lies in the interior of `linftyPolarBody u` for every $u \in W^{1,\infty}(E)$. -/
theorem zero_mem_interior_linftyPolarBody (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    (0 : E) ∈ interior (linftyPolarBody u) :=
  (Convex.IsStarSetBody.of_gauge (continuous_linftyPolarGauge u) (linftyPolarGauge_nonneg u)
    (fun _ hc y ↦ linftyPolarGauge_smul_pos u hc y)).zero_mem_interior

/-- Identification of `lpPolarGauge p u ξ` with the $L^p$ norm of `fun x ↦ ⟪∇u x, ξ⟫_ℝ` for
$1 \le p$ and $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$. -/
theorem lpPolarGauge_eq_toReal_eLpNorm {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 ≤ p) (ξ : E) :
    lpPolarGauge p u ξ =
      (eLpNorm (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) (ENNReal.ofReal p)
        volume).toReal := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hg_p : MemLp (TauCeti.W1p.gradient u : E → E) (ENNReal.ofReal p) volume :=
    hg1.of_one_top ((Lp.memLp (TauCeti.W1p.gradient u)).mono_measure (by simp))
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
  have hinner_p :
      MemLp (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) (ENNReal.ofReal p) volume := by
    simpa only [real_inner_comm] using hg_p.const_inner ξ
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 hp0).ne'
    ENNReal.ofReal_ne_top hinner_p.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
    lpPolarGauge_def, one_div]
  simp only [Real.norm_eq_abs]

/-- Subadditivity of `lpPolarGauge p u` for $1 \le p$ and
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$. -/
theorem lpPolarGauge_add_le {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 ≤ p) (ξ η : E) :
    lpPolarGauge p u (ξ + η) ≤ lpPolarGauge p u ξ + lpPolarGauge p u η := by
  have hp_enn : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hg_p : MemLp (TauCeti.W1p.gradient u : E → E) (ENNReal.ofReal p) volume :=
    hg1.of_one_top ((Lp.memLp (TauCeti.W1p.gradient u)).mono_measure (by simp)) hp_enn
  have hξ : MemLp (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) (ENNReal.ofReal p) volume := by
    simpa only [real_inner_comm] using hg_p.const_inner ξ
  have hη : MemLp (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, η⟫_ℝ) (ENNReal.ofReal p) volume := by
    simpa only [real_inner_comm] using hg_p.const_inner η
  have hsum : (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ + η⟫_ℝ) =
      (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ⟫_ℝ) +
        (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, η⟫_ℝ) := funext fun _ ↦ inner_add_right _ _ _
  rw [lpPolarGauge_eq_toReal_eLpNorm hg1 hp (ξ + η), lpPolarGauge_eq_toReal_eLpNorm hg1 hp ξ,
    lpPolarGauge_eq_toReal_eLpNorm hg1 hp η, hsum]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hξ.eLpNorm_ne_top, hη.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hp_enn)).trans_eq (ENNReal.toReal_add hξ.eLpNorm_ne_top hη.eLpNorm_ne_top)

/-- Continuity of `lpPolarGauge p u` on $E$ for $1 \le p$. -/
theorem continuous_lpPolarGauge {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) {p : ℝ} (hp : 1 ≤ p) :
    Continuous (lpPolarGauge p u) := by
  have hp_enn : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hg_p : MemLp (TauCeti.W1p.gradient u : E → E) (ENNReal.ofReal p) volume :=
    hg1.of_one_top ((Lp.memLp (TauCeti.W1p.gradient u)).mono_measure (by simp)) hp_enn
  set K : ℝ := (eLpNorm (TauCeti.W1p.gradient u : E → E) (ENNReal.ofReal p) volume).toReal
  have hbound : ∀ δ : E, lpPolarGauge p u δ ≤ K * ‖δ‖ := fun δ ↦ by
    rw [lpPolarGauge_eq_toReal_eLpNorm hg1 hp δ]
    have hδ : MemLp (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, δ⟫_ℝ) (ENNReal.ofReal p) volume := by
      simpa only [real_inner_comm] using hg_p.const_inner δ
    have hle : eLpNorm (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, δ⟫_ℝ) (ENNReal.ofReal p) volume ≤
        eLpNorm (‖δ‖ • (TauCeti.W1p.gradient u : E → E)) (ENNReal.ofReal p) volume := by
      refine eLpNorm_mono_ae hδ.aestronglyMeasurable (.of_forall fun x ↦ ?_)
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
  have h1 := (sub_add_cancel ξ η ▸ lpPolarGauge_add_le hg1 hp (ξ - η) η).trans
    (add_le_add (hbound (ξ - η)) le_rfl)
  have h2 := (sub_add_cancel η ξ ▸ lpPolarGauge_add_le hg1 hp (η - ξ) ξ).trans
    (add_le_add (norm_sub_rev ξ η ▸ hbound (η - ξ)) le_rfl)
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity of `lpPolarGauge p u` on the unit sphere for $1 \le p$ and nonzero
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$. -/
theorem lpPolarGauge_pos_of_mem_sphere {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {p : ℝ} (hp : 1 ≤ p) (ξ : sphere (0 : E) 1) :
    0 < lpPolarGauge p u ξ.1 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine lt_of_le_of_ne (lpPolarGauge_nonneg p u ξ.1) fun h0 ↦ ?_
  have hg_p : MemLp (TauCeti.W1p.gradient u : E → E) (ENNReal.ofReal p) volume :=
    hg1.of_one_top ((Lp.memLp (TauCeti.W1p.gradient u)).mono_measure (by simp))
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
  have hinner_p : MemLp (fun x : E ↦ ⟪TauCeti.W1p.gradient u x, ξ.1⟫_ℝ) (ENNReal.ofReal p)
      volume := by simpa only [real_inner_comm] using hg_p.const_inner ξ.1
  rw [lpPolarGauge_eq_toReal_eLpNorm hg1 hp ξ.1] at h0
  have he0 := ((ENNReal.toReal_eq_zero_iff _).1 h0.symm).resolve_right hinner_p.eLpNorm_ne_top
  have hae0 := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 hp0).ne').1 he0
  have hlinf0 : linftyPolarGauge u ξ.1 = 0 := by
    rw [linftyPolarGauge_def, eLpNorm_congr_ae hae0, eLpNorm_zero, ENNReal.toReal_zero]
  exact (linftyPolarGauge_pos_of_mem_sphere hv1 hu ξ).ne' hlinf0

/-- For any nonzero $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$ and $1 \le p$, `lpPolarBody p u` is a
bounded star body. -/
theorem isBoundedStarBody_lpPolarBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume)
    (hg1 : MemLp (TauCeti.W1p.gradient u : E → E) 1 volume) (hu : u ≠ 0)
    {p : ℝ} (hp : 1 ≤ p) :
    Convex.IsBoundedStarBody (lpPolarBody p u) :=
  Convex.IsBoundedStarBody.of_gauge_pos (continuous_lpPolarGauge hg1 hp)
    (lpPolarGauge_nonneg p u) (fun _ hc y ↦ lpPolarGauge_smul_pos (zero_lt_one.trans_le hp) u hc y)
    (lpPolarGauge_pos_of_mem_sphere hv1 hg1 hu hp)

/-- Uniform Hölder continuity of `continuousRep u` across $s \in (0, 1)$. -/
theorem exists_holder_bound_continuousRep (u : TauCeti.W1p (volume : Measure E) ⊤ ∞) :
    ∃ M ≥ 1, ∀ x y : E, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      |continuousRep u x - continuousRep u y| ≤ M * ‖x - y‖ ^ s := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_continuousRep u
  set M : ℝ := max (K : ℝ) (max (2 * ‖TauCeti.W1p.value u‖) 1)
  have hM1 : 1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M, hM1, fun x y s hs ↦ ?_⟩
  by_cases hxy0 : x = y
  · subst hxy0; simp [Real.zero_rpow hs.1.ne']
  · have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy0)
    rcases le_or_gt ‖x - y‖ 1 with hle1 | hgt1
    · have hlip := hK.dist_le_mul x y
      rw [Real.dist_eq, dist_eq_norm] at hlip
      have hpow : ‖x - y‖ ≤ ‖x - y‖ ^ s := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hnorm_pos hle1 hs.2.le
      calc |continuousRep u x - continuousRep u y|
          ≤ (K : ℝ) * ‖x - y‖ := hlip
        _ ≤ M * ‖x - y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) hnorm_pos.le
        _ ≤ M * ‖x - y‖ ^ s := mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hM1)
    · have hbdd : |continuousRep u x - continuousRep u y| ≤ M := by
        calc |continuousRep u x - continuousRep u y|
            ≤ |continuousRep u x| + |continuousRep u y| := abs_sub _ _
          _ ≤ ‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.value u‖ :=
              add_le_add (abs_continuousRep_le u x)
                (abs_continuousRep_le u y)
          _ = 2 * ‖TauCeti.W1p.value u‖ := by ring
          _ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have hpow : 1 ≤ ‖x - y‖ ^ s := Real.one_le_rpow hgt1.le hs.1.le
      exact hbdd.trans ((mul_one M).symm.trans_le
        (mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hM1)))

/-- For `u ∈ W^{1,∞}(E)` and `s ∈ (0, 1)`, the directional `s`-Hölder difference quotients are
bounded above. -/
theorem bddAbove_fracLinftyQuotient (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ξ : E) :
    BddAbove ((fun q : E × {t : ℝ // 0 < t} ↦
      |continuousRep u (q.1 + q.2.1 • ξ) - continuousRep u q.1| /
        q.2.1 ^ s) '' Set.univ) := by
  obtain ⟨M, _, hM⟩ := exists_holder_bound_continuousRep u
  refine ⟨M * ‖ξ‖ ^ s, ?_⟩
  rintro _ ⟨⟨x, t⟩, -, rfl⟩
  have h1 := hM (x + t.1 • ξ) x s hs
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.le,
    Real.mul_rpow t.2.le (norm_nonneg ξ)] at h1
  rw [div_le_iff₀ (Real.rpow_pos_of_pos t.2 s)]
  linarith

/-- Pointwise difference-quotient bound by `fracLinftyPolarGauge s (continuousRep u) ξ ^ s`. -/
theorem div_rpow_le_fracLinftyPolarGauge_rpow (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (x ξ : E) {t : ℝ} (ht : 0 < t) :
    |continuousRep u (x + t • ξ) - continuousRep u x| / t ^ s ≤
      fracLinftyPolarGauge s (continuousRep u) ξ ^ s := by
  rw [fracLinftyPolarGauge_rpow hs.1.ne']
  exact le_csSup (bddAbove_fracLinftyQuotient u hs ξ) ⟨(x, ⟨t, ht⟩), mem_univ _, rfl⟩

/-- Subadditivity of `ξ ↦ fracLinftyPolarGauge s (continuousRep u) ξ ^ s` for $s \in (0, 1)$. -/
theorem fracLinftyPolarGauge_rpow_add_le (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ξ η : E) :
    fracLinftyPolarGauge s (continuousRep u) (ξ + η) ^ s ≤
      fracLinftyPolarGauge s (continuousRep u) ξ ^ s +
        fracLinftyPolarGauge s (continuousRep u) η ^ s := by
  rw [fracLinftyPolarGauge_rpow hs.1.ne']
  refine csSup_le (Set.univ_nonempty.image _) ?_
  rintro _ ⟨⟨x, t⟩, -, rfl⟩
  set f := continuousRep u
  have hsplit : x + t.1 • (ξ + η) = (x + t.1 • η) + t.1 • ξ := by
    rw [smul_add, ← add_assoc, add_right_comm]
  have htri : |f (x + t.1 • (ξ + η)) - f x| ≤
      |f ((x + t.1 • η) + t.1 • ξ) - f (x + t.1 • η)| + |f (x + t.1 • η) - f x| :=
    hsplit ▸ abs_sub_le _ _ _
  calc |f (x + t.1 • (ξ + η)) - f x| / t.1 ^ s
      ≤ |f ((x + t.1 • η) + t.1 • ξ) - f (x + t.1 • η)| / t.1 ^ s +
          |f (x + t.1 • η) - f x| / t.1 ^ s := by
        rw [← add_div]; exact div_le_div_of_nonneg_right htri (Real.rpow_nonneg t.2.le s)
    _ ≤ fracLinftyPolarGauge s f ξ ^ s + fracLinftyPolarGauge s f η ^ s :=
        add_le_add (div_rpow_le_fracLinftyPolarGauge_rpow u hs (x + t.1 • η) ξ t.2)
          (div_rpow_le_fracLinftyPolarGauge_rpow u hs x η t.2)

/-- Continuity of `fracLinftyPolarGauge s (continuousRep u)` on $E$ for $s \in (0, 1)$. -/
theorem continuous_fracLinftyPolarGauge (u : TauCeti.W1p (volume : Measure E) ⊤ ∞)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (fracLinftyPolarGauge s (continuousRep u)) := by
  set f := continuousRep u
  obtain ⟨M, hM1, hM⟩ := exists_holder_bound_continuousRep u
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hub : ∀ δ : E, fracLinftyPolarGauge s f δ ^ s ≤ M * ‖δ‖ ^ s := fun δ ↦ by
    rw [fracLinftyPolarGauge_rpow hs.1.ne']
    refine csSup_le (Set.univ_nonempty.image _) ?_
    rintro _ ⟨⟨x, t⟩, -, rfl⟩
    have h1 := hM (x + t.1 • δ) x s hs
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.le,
      Real.mul_rpow t.2.le (norm_nonneg δ)] at h1
    rw [div_le_iff₀ (Real.rpow_pos_of_pos t.2 s)]; linarith
  have hcont_rpow : Continuous (fun ξ : E ↦ fracLinftyPolarGauge s f ξ ^ s) := by
    rw [Metric.continuous_iff]
    intro ξ ε hε
    refine ⟨(ε / M) ^ (1 / s), Real.rpow_pos_of_pos (div_pos hε hM_pos) _, fun η hη ↦ ?_⟩
    rw [dist_eq_norm] at hη
    rw [Real.dist_eq, abs_lt]
    have h1 := sub_add_cancel η ξ ▸ fracLinftyPolarGauge_rpow_add_le u hs (η - ξ) ξ
    have h2 := sub_add_cancel ξ η ▸ fracLinftyPolarGauge_rpow_add_le u hs (ξ - η) η
    have hub2 := hub (ξ - η); rw [norm_sub_rev] at hub2
    have hpow : ‖η - ξ‖ ^ s < ((ε / M) ^ (1 / s)) ^ s :=
      Real.rpow_lt_rpow (norm_nonneg _) hη hs.1
    rw [← Real.rpow_mul (div_nonneg hε.le hM_pos.le), one_div_mul_cancel hs.1.ne',
      Real.rpow_one] at hpow
    have hlt : M * ‖η - ξ‖ ^ s < ε :=
      (mul_lt_mul_of_pos_left hpow hM_pos).trans_eq (mul_div_cancel₀ ε hM_pos.ne')
    exact ⟨by linarith [hub (η - ξ)], by linarith [hub (η - ξ)]⟩
  have heq : fracLinftyPolarGauge s f = fun ξ : E ↦ (fracLinftyPolarGauge s f ξ ^ s) ^ (1 / s) := by
    ext ξ
    rw [← Real.rpow_mul (fracLinftyPolarGauge_nonneg s f ξ), mul_one_div_cancel hs.1.ne',
      Real.rpow_one]
  have hs_inv_nn : 0 ≤ 1 / s := one_div_nonneg.2 hs.1.le
  rw [heq]; exact hcont_rpow.rpow_const fun _ ↦ Or.inr hs_inv_nn

/-- Explicit directional lower bound on `fracLinftyPolarGauge s (continuousRep u)` for nonzero
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$ and $s \in (0, 1)$. -/
theorem exists_lower_bound_fracLinftyPolarGauge {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    ∃ r₀ > 0, ∃ v > 0, ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ ξ : sphere (0 : E) 1,
      v ^ (1 / s) / r₀ ≤ fracLinftyPolarGauge s (continuousRep u) ξ.1 := by
  set M := (eLpNorm (TauCeti.W1p.value u : E → ℝ) ⊤ volume).toReal
  have hM : 0 < M := toReal_eLpNorm_value_pos_of_ne_zero hu
  obtain ⟨r, hr_pos, hr⟩ :=
    (isBounded_superlevelAbsSet (α := 1 / 4) hv1 hu ⟨by norm_num, by norm_num⟩).exists_pos_norm_le
  obtain ⟨y₀, hy₀⟩ := exists_gt_mul_toReal_eLpNorm_value hu (by norm_num : (3 / 4 : ℝ) < 1)
  set t₀ : ℝ := 2 * r + 1
  have ht₀ : 0 < t₀ := by positivity
  refine ⟨t₀, ht₀, M / 2, half_pos hM, fun s hs ξ ↦ ?_⟩
  set f := continuousRep u
  have hy₀_mem : y₀ ∈ superlevelAbsSet (1 / 4) u := by
    rw [mem_superlevelAbsSet_iff]
    change (1 / 4 : ℝ) * M ≤ |f y₀|
    have hy₀' : (3 / 4 : ℝ) * M < |f y₀| := hy₀
    linarith
  have hy₀_norm : ‖y₀‖ ≤ r := hr y₀ hy₀_mem
  have hx₀_not : y₀ - t₀ • ξ.1 ∉ superlevelAbsSet (1 / 4) u := fun hmem ↦ by
    have hnorm := hr _ hmem
    have htri : ‖t₀ • ξ.1‖ ≤ ‖y₀‖ + ‖y₀ - t₀ • ξ.1‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le y₀ (y₀ - t₀ • ξ.1)
    rw [norm_smul, mem_sphere_zero_iff_norm.1 ξ.2, mul_one, Real.norm_of_nonneg ht₀.le] at htri
    linarith
  rw [mem_superlevelAbsSet_iff, not_le] at hx₀_not
  have hdiff : M / 2 ≤ |f ((y₀ - t₀ • ξ.1) + t₀ • ξ.1) - f (y₀ - t₀ • ξ.1)| := by
    rw [sub_add_cancel]
    linarith [abs_sub_abs_le_abs_sub (f y₀) (f (y₀ - t₀ • ξ.1))]
  have hquot : (M / 2) / t₀ ^ s ≤ fracLinftyPolarGauge s f ξ.1 ^ s :=
    (div_le_div_of_nonneg_right hdiff (Real.rpow_nonneg ht₀.le s)).trans
      (div_rpow_le_fracLinftyPolarGauge_rpow u hs (y₀ - t₀ • ξ.1) ξ.1 ht₀)
  have hs_inv_nn : 0 ≤ 1 / s := one_div_nonneg.2 hs.1.le
  have hrpow := Real.rpow_le_rpow (div_nonneg (half_pos hM).le (Real.rpow_nonneg ht₀.le s))
    hquot hs_inv_nn
  rwa [Real.div_rpow (half_pos hM).le (Real.rpow_nonneg ht₀.le s),
    ← Real.rpow_mul ht₀.le, ← Real.rpow_mul (fracLinftyPolarGauge_nonneg s f ξ.1),
    mul_one_div_cancel hs.1.ne', Real.rpow_one, Real.rpow_one] at hrpow

/-- Strict positivity of `fracLinftyPolarGauge s (continuousRep u)` on the unit sphere for nonzero
$u \in W^{1,1}(E) \cap W^{1,\infty}(E)$ and $s \in (0, 1)$. -/
theorem fracLinftyPolarGauge_pos_of_mem_sphere {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ξ : sphere (0 : E) 1) :
    0 < fracLinftyPolarGauge s (continuousRep u) ξ.1 := by
  obtain ⟨r₀, hr₀, v, hv, hlow⟩ := exists_lower_bound_fracLinftyPolarGauge hv1 hu
  exact (div_pos (Real.rpow_pos_of_pos hv (1 / s)) hr₀).trans_le (hlow s hs ξ)

/-- For any nonzero $u \in W^{1,1}(E) \cap W^{1,\infty}(E)$ and $s \in (0, 1)$,
`fracLinftyPolarBody s (continuousRep u)` is a bounded star body. -/
theorem isBoundedStarBody_fracLinftyPolarBody {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Convex.IsBoundedStarBody (fracLinftyPolarBody s (continuousRep u)) :=
  Convex.IsBoundedStarBody.of_gauge_pos (continuous_fracLinftyPolarGauge u hs)
    (fracLinftyPolarGauge_nonneg s _) (fun _ hc y ↦ fracLinftyPolarGauge_smul_pos hs.1 _ hc y)
    (fracLinftyPolarGauge_pos_of_mem_sphere hv1 hu hs)

/-- Uniform lower bound on `fracLinftyPolarGauge s (continuousRep u)` on the unit sphere as
$s \to 1^-$. -/
theorem exists_uniform_lower_bound_fracLinftyPolarGauge
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    ∃ c₀ > 0, ∃ s₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Set.Ioo s₀ 1, ∀ ξ : sphere (0 : E) 1,
      c₀ ≤ fracLinftyPolarGauge s (continuousRep u) ξ.1 := by
  obtain ⟨r₀, hr₀, v, hv, hlow⟩ := exists_lower_bound_fracLinftyPolarGauge hv1 hu
  have htend : Tendsto (fun s : ℝ ↦ v ^ (1 / s) / r₀) (𝓝 1) (𝓝 (v / r₀)) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ v ^ (1 / s) / r₀) 1 :=
      (continuousAt_const.rpow (continuousAt_const.div continuousAt_id one_ne_zero)
        (Or.inl hv.ne')).div_const r₀
    simpa only [div_one, Real.rpow_one] using hcont.tendsto
  have hpos : 0 < v / (2 * r₀) := div_pos hv (mul_pos two_pos hr₀)
  have hlt : v / (2 * r₀) < v / r₀ := by
    rw [show v / (2 * r₀) = (v / r₀) / 2 by ring]; exact half_lt_self (div_pos hv hr₀)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.tendsto_nhds_nhds.1 htend ((v / r₀) - v / (2 * r₀)) (sub_pos.2 hlt)
  set s₀ : ℝ := max (1 / 2) (1 - δ / 2)
  have hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  refine ⟨v / (2 * r₀), hpos, s₀, hs₀, fun s hs ξ ↦ ?_⟩
  have hs_dist : dist s 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.2 hs.2)]
    linarith [(le_max_right (1 / 2) (1 - δ / 2)).trans_lt hs.1]
  have hclose := hδ hs_dist
  rw [Real.dist_eq, abs_lt] at hclose
  exact (by linarith : v / (2 * r₀) ≤ v ^ (1 / s) / r₀).trans
    (hlow s ⟨hs₀.1.trans hs.1, hs.2⟩ ξ)

/-- Uniform centered-ball containment of `fracLinftyPolarBody s (continuousRep u)` for all
$s \in (s₀, 1)$. -/
theorem exists_fracLinftyPolarBody_subset_closedBall
    {u : TauCeti.W1p (volume : Measure E) ⊤ ∞}
    (hv1 : MemLp (TauCeti.W1p.value u : E → ℝ) 1 volume) (hu : u ≠ 0) :
    ∃ c > 0, ∃ s₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Set.Ioo s₀ 1,
      fracLinftyPolarBody s (continuousRep u) ⊆ Metric.closedBall (0 : E) c := by
  obtain ⟨c₀, hc₀, s₀, hs₀, hlow⟩ := exists_uniform_lower_bound_fracLinftyPolarGauge hv1 hu
  refine ⟨c₀⁻¹, inv_pos.2 hc₀, s₀, hs₀, fun s hs x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  by_cases hx0 : x = 0
  · subst hx0; simpa using inv_nonneg.2 hc₀.le
  · have hnorm : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hu_sph : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm.ne']
    have hhom := fracLinftyPolarGauge_smul_pos (hs₀.1.trans hs.1)
      (continuousRep u) hnorm (‖x‖⁻¹ • x)
    rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul] at hhom
    have hle : ‖x‖ * c₀ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hlow s hs ⟨‖x‖⁻¹ • x, hu_sph⟩) hnorm.le).trans
        (hhom.symm.trans_le hx)
    exact (le_div_iff₀ hc₀).2 hle |>.trans_eq (one_div c₀)


end PolarBodyRegularity

end Papers.arxiv_2601_05153
