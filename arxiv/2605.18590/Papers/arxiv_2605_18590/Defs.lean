module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamoru Nunokawa, Janusz Sokół, "On
   starlikeness of $p$-valent analytic functions", arXiv:2605.18590,
   https://arxiv.org/abs/2605.18590. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.18590/README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.Nunokawa
public import TauCeti.Analysis.Complex.LocalNormalForm

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Definitions for $p$-Valent Analytic, Strongly Starlike, and Strongly Convex Functions

This module defines the differential operators $J_{CV}$ and $J_{ST}$, $p$-valency on planar
domains, the $p$-normalized analytic class $\mathcal{A}_p$, the $p$-valent strongly starlike
class $\mathcal{S}_p^*(\alpha)$, and the $p$-valent strongly convex class $\mathcal{C}_p(\alpha)$
on the open unit disc `Metric.ball (0 : ℂ) 1`, together with their Taylor-series and
removable-singularity characterizations and non-vacuity witnesses.

## Main declarations

- `Papers.«arxiv-2605.18590».jCV`, `Papers.«arxiv-2605.18590».jST`: the logarithmic derivative
  operators $J_{CV}(f; z) = 1 + z f''(z) / f'(z)$ and $J_{ST}(f; z) = z f'(z) / f(z)$.
- `Papers.«arxiv-2605.18590».IsAtMostPValentOn`, `Papers.«arxiv-2605.18590».IsPValentOn`,
  `Papers.«arxiv-2605.18590».IsAtMostPValent`, `Papers.«arxiv-2605.18590».IsPValent`:
  at-most-$p$-valent and $p$-valent analytic functions on a domain and on the unit disc, with
  local-normal-form fiber lower bounds (`exists_distinct_roots_of_analyticOrderAt_eq`).
- `Papers.«arxiv-2605.18590».IsPNormalizedAnalytic`: the class $\mathcal{A}_p$ of analytic
  functions $f(z) = z^p + \sum_{n=p+1}^{\infty} a_n z^n$ on `Metric.ball (0 : ℂ) 1`, with its
  Taylor-series equivalence (`isPNormalizedAnalytic_iff_hasSum`) and bridge to
  `Complex.IsNormalizedAnalytic` at `p = 1`.
- `Papers.«arxiv-2605.18590».normDerivQuot`: the removable-singularity normalization of
  $\frac{k!}{p!} \frac{f^{(p-k)}(z)}{z^k}$ taking the value `1` at `z = 0`.
- `Papers.«arxiv-2605.18590».IsPStronglyStarlikeOfOrder`,
  `Papers.«arxiv-2605.18590».IsPStronglyConvexOfOrder`: the classes $\mathcal{S}_p^*(\alpha)$
  and $\mathcal{C}_p(\alpha)$ for $0 < \alpha \leq 1$, with monomial witnesses `fun z : ℂ ↦ z ^ p`.

## Source correspondence

In `MN_JS96.tex` (`arXiv:2605.18590`, Section 1):

- Display `\label{J}`: `jCV`, `jST`.
- Section 1 $p$-valency definition (lines 75–79): `IsAtMostPValentOn`, `IsPValentOn`,
  `IsAtMostPValent`, `IsPValent`.
- Display `\label{fp}`: `IsPNormalizedAnalytic`, `isPNormalizedAnalytic_iff_hasSum`.
- Section 1 definitions of $\mathcal{S}_p^*(\alpha)$ and $\mathcal{C}_p(\alpha)$ (lines 88–100):
  `IsPStronglyStarlikeOfOrder`, `IsPStronglyConvexOfOrder`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Nat

namespace Papers.arxiv_2605_18590

/-! ### Differential operators $J_{CV}$ and $J_{ST}$ -/

section Operators

/-- The convexity differential operator $J_{CV}(f; z) := 1 + \frac{z f''(z)}{f'(z)}$. -/
noncomputable def jCV (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  1 + z * deriv (deriv f) z / deriv f z

/-- Definitional unfolding of `jCV`. -/
theorem jCV_def (f : ℂ → ℂ) (z : ℂ) :
    jCV f z = 1 + z * deriv (deriv f) z / deriv f z := rfl

/-- The starlikeness differential operator $J_{ST}(f; z) := \frac{z f'(z)}{f(z)}$. -/
noncomputable def jST (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * deriv f z / f z

/-- Definitional unfolding of `jST`. -/
theorem jST_def (f : ℂ → ℂ) (z : ℂ) :
    jST f z = z * deriv f z / f z := rfl

/-- At `z = 0`, `jST f 0 = 0`. -/
@[simp]
theorem jST_zero (f : ℂ → ℂ) : jST f 0 = 0 := by
  simp [jST_def]

/-- Scaling a function by a nonzero constant leaves `jST` unchanged. -/
theorem jST_const_mul {c : ℂ} (hc : c ≠ 0) (f : ℂ → ℂ) (z : ℂ) :
    jST (fun w ↦ c * f w) z = jST f z := by
  have hd : deriv (fun w ↦ c * f w) z = c * deriv f z := deriv_const_mul_field c
  simp only [jST_def, hd]
  calc z * (c * deriv f z) / (c * f z)
      = (c * (z * deriv f z)) / (c * f z) := by ring
    _ = z * deriv f z / f z := mul_div_mul_left _ _ hc

end Operators

/-! ### $p$-valent analytic functions -/

section PValent

/-- An analytic function `f` on a domain `D ⊆ ℂ` is **at most `p`-valent** on `D` if for every
target value `w : ℂ`, the set of solutions `{z ∈ D | f z = w}` has cardinality at most `p`. -/
def IsAtMostPValentOn (p : ℕ) (D : Set ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f D ∧ ∀ w : ℂ, (D ∩ f ⁻¹' {w}).encard ≤ p

/-- Definitional characterization of `IsAtMostPValentOn`. -/
@[simp, grind =]
theorem isAtMostPValentOn_iff {p : ℕ} {D : Set ℂ} {f : ℂ → ℂ} :
    IsAtMostPValentOn p D f ↔ DifferentiableOn ℂ f D ∧ ∀ w : ℂ, (D ∩ f ⁻¹' {w}).encard ≤ p :=
  Iff.rfl

/-- An analytic function `f` on a domain `D ⊆ ℂ` is **`p`-valent** on `D` if it is at most
`p`-valent on `D` and there exists `w₀ : ℂ` whose fiber `D ∩ f ⁻¹' {w₀}` has cardinality `p`. -/
def IsPValentOn (p : ℕ) (D : Set ℂ) (f : ℂ → ℂ) : Prop :=
  IsAtMostPValentOn p D f ∧ ∃ w₀ : ℂ, (D ∩ f ⁻¹' {w₀}).encard = p

/-- Definitional characterization of `IsPValentOn`. -/
@[simp, grind =]
theorem isPValentOn_iff {p : ℕ} {D : Set ℂ} {f : ℂ → ℂ} :
    IsPValentOn p D f ↔ IsAtMostPValentOn p D f ∧ ∃ w₀ : ℂ, (D ∩ f ⁻¹' {w₀}).encard = p :=
  Iff.rfl

/-- An analytic function `f` on the open unit disc `Metric.ball (0 : ℂ) 1` is **at most
`p`-valent** in $\mathbb{D}$ if `IsAtMostPValentOn p (Metric.ball 0 1) f`. -/
def IsAtMostPValent (p : ℕ) (f : ℂ → ℂ) : Prop :=
  IsAtMostPValentOn p (Metric.ball 0 1) f

/-- Definitional characterization of `IsAtMostPValent`. -/
@[simp, grind =]
theorem isAtMostPValent_iff {p : ℕ} {f : ℂ → ℂ} :
    IsAtMostPValent p f ↔ IsAtMostPValentOn p (Metric.ball 0 1) f :=
  Iff.rfl

/-- An analytic function `f` on the open unit disc `Metric.ball (0 : ℂ) 1` is **`p`-valent** in
$\mathbb{D}$ if `IsPValentOn p (Metric.ball 0 1) f`. -/
def IsPValent (p : ℕ) (f : ℂ → ℂ) : Prop :=
  IsPValentOn p (Metric.ball 0 1) f

/-- Definitional characterization of `IsPValent`. -/
@[simp, grind =]
theorem isPValent_iff {p : ℕ} {f : ℂ → ℂ} :
    IsPValent p f ↔ IsPValentOn p (Metric.ball 0 1) f :=
  Iff.rfl

/-- Every `p`-valent function on `D` is at most `p`-valent on `D`. -/
theorem IsPValentOn.isAtMostPValentOn {p : ℕ} {D : Set ℂ} {f : ℂ → ℂ}
    (hf : IsPValentOn p D f) : IsAtMostPValentOn p D f := hf.1

/-- Every `p`-valent function on the unit disc is at most `p`-valent on the unit disc. -/
theorem IsPValent.isAtMostPValent {p : ℕ} {f : ℂ → ℂ} (hf : IsPValent p f) :
    IsAtMostPValent p f := hf.1

/-- Congruence of `IsAtMostPValentOn` on `D`. -/
theorem IsAtMostPValentOn.congr {p : ℕ} {D : Set ℂ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsAtMostPValentOn p D f₁) (heq : Set.EqOn f₁ f₂ D) :
    IsAtMostPValentOn p D f₂ := by
  refine ⟨hf.1.congr heq.symm, fun w ↦ ?_⟩
  have hset : D ∩ f₂ ⁻¹' {w} = D ∩ f₁ ⁻¹' {w} := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨hzD, h2⟩ ↦ ⟨hzD, (heq hzD).trans h2⟩,
      fun ⟨hzD, h1⟩ ↦ ⟨hzD, (heq hzD).symm.trans h1⟩⟩
  rw [hset]
  exact hf.2 w

/-- Congruence of `IsPValentOn` on `D`. -/
theorem IsPValentOn.congr {p : ℕ} {D : Set ℂ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsPValentOn p D f₁) (heq : Set.EqOn f₁ f₂ D) :
    IsPValentOn p D f₂ := by
  refine ⟨hf.1.congr heq, ?_⟩
  obtain ⟨w₀, hw₀⟩ := hf.2
  refine ⟨w₀, ?_⟩
  have hset : D ∩ f₂ ⁻¹' {w₀} = D ∩ f₁ ⁻¹' {w₀} := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨hzD, h2⟩ ↦ ⟨hzD, (heq hzD).trans h2⟩,
      fun ⟨hzD, h1⟩ ↦ ⟨hzD, (heq hzD).symm.trans h1⟩⟩
  rw [hset]
  exact hw₀

/-- Local fiber lower bound from the holomorphic local normal form: if `f` is analytic at `z₀`
and `f - f z₀` vanishes at `z₀` to finite order `p ≥ 1`, then inside any neighborhood `W` of
`z₀`, for every `w` sufficiently close to `f z₀` with `w ≠ f z₀`, the equation `f z = w` has at
least `p` distinct roots in `W`. -/
theorem exists_distinct_roots_of_analyticOrderAt_eq {f : ℂ → ℂ} {z₀ : ℂ} {p : ℕ}
    (hf : AnalyticAt ℂ f z₀) (hp : 1 ≤ p)
    (horder : analyticOrderAt (fun z ↦ f z - f z₀) z₀ = p)
    {W : Set ℂ} (hW : W ∈ 𝓝 z₀) :
    ∃ η > 0, ∀ w ∈ Metric.ball (f z₀) η, w ≠ f z₀ →
      (p : ℕ∞) ≤ (W ∩ f ⁻¹' {w}).encard := by
  obtain ⟨e, hz₀, he0, hesub, _, _, hpow⟩ :=
    hf.exists_openPartialHomeomorph_sub_eq_pow hp horder hW
  have h0_mem : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source hz₀
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds h0_mem)
  refine ⟨(δ / 2) ^ p, pow_pos (half_pos hδ_pos) p, fun w hw hw_ne ↦ ?_⟩
  set ζ : ℂ := w - f z₀
  have hζ_ne : ζ ≠ 0 := sub_ne_zero.mpr hw_ne
  have hζ_norm : ‖ζ‖ < (δ / 2) ^ p := by simpa [ζ, dist_eq_norm] using hw
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  set r : ℝ := ‖ζ‖ ^ ((1 : ℝ) / p)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (norm_pos_iff.mpr hζ_ne) _
  have hr_lt : r < δ / 2 := by
    have h1 : (‖ζ‖ ^ ((1 : ℝ) / p)) ^ (p : ℝ) = ‖ζ‖ := by
      rw [one_div]
      exact Real.rpow_inv_rpow (norm_nonneg ζ) hp_pos.ne'
    have h2 : r ^ p < (δ / 2) ^ p := by
      simpa [r, Real.rpow_natCast] using h1.trans_lt hζ_norm
    exact lt_of_pow_lt_pow_left₀ p (half_pos hδ_pos).le h2
  let u : Fin p → ℂ := fun j ↦
    (r : ℂ) * Complex.exp (((Complex.arg ζ + 2 * Real.pi * (j : ℝ)) / (p : ℝ) : ℝ) * Complex.I)
  have hu_pow : ∀ j : Fin p, u j ^ p = ζ := by
    intro j
    dsimp [u]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hexp_eq :
        (p : ℂ) * (((Complex.arg ζ + 2 * Real.pi * (j : ℝ)) / (p : ℝ) : ℝ) * Complex.I) =
          (Complex.arg ζ : ℂ) * Complex.I + (j : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hpC]
    rw [hexp_eq, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
    have hrp : ((r : ℂ) ^ p) = (‖ζ‖ : ℂ) := by
      have h1 : r ^ p = ‖ζ‖ := by
        have h : (‖ζ‖ ^ ((1 : ℝ) / p)) ^ (p : ℝ) = ‖ζ‖ := by
          rw [one_div]
          exact Real.rpow_inv_rpow (norm_nonneg ζ) hp_pos.ne'
        simpa [r, Real.rpow_natCast] using h
      exact_mod_cast h1
    rw [hrp, Complex.norm_mul_exp_arg_mul_I]
  have hu_mem : ∀ j : Fin p, u j ∈ e.target := by
    intro j
    apply hball_sub
    rw [mem_ball_zero_iff]
    dsimp [u]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    exact hr_lt.trans (half_lt_self hδ_pos)
  have hu_inj : Function.Injective u := by
    intro j₁ j₂ heq
    have harg_eq : Complex.exp
        (((Complex.arg ζ + 2 * Real.pi * (j₁ : ℝ)) / (p : ℝ) : ℝ) * Complex.I) =
        Complex.exp
        (((Complex.arg ζ + 2 * Real.pi * (j₂ : ℝ)) / (p : ℝ) : ℝ) * Complex.I) := by
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      exact mul_left_cancel₀ hrC heq
    rw [Complex.exp_eq_exp_iff_exists_int] at harg_eq
    obtain ⟨n, hn⟩ := harg_eq
    have him := congrArg Complex.im hn
    have h2pi_re : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by simp
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, Complex.add_im, Complex.intCast_im, zero_mul,
      Complex.re_ofNat, Complex.intCast_re, h2pi_re] at him
    have hdiff_le : |(j₁ : ℝ) - (j₂ : ℝ)| < p := by
      rw [abs_lt]
      have hj1 : (0 : ℝ) ≤ j₁ := Nat.cast_nonneg _
      have hj2 : (0 : ℝ) ≤ j₂ := Nat.cast_nonneg _
      have hj1' : (j₁ : ℝ) < p := Nat.cast_lt.mpr j₁.2
      have hj2' : (j₂ : ℝ) < p := Nat.cast_lt.mpr j₂.2
      constructor <;> linarith
    have hn_eq : (j₁ : ℝ) - (j₂ : ℝ) = (n : ℝ) * (p : ℝ) := by
      have h2pi : (2 : ℝ) * Real.pi ≠ 0 := by positivity [Real.pi_pos]
      have hpR : (p : ℝ) ≠ 0 := hp_pos.ne'
      field_simp [h2pi, hpR] at him
      apply mul_left_cancel₀ h2pi
      linear_combination him
    have hn0 : n = 0 := by
      by_contra hne
      have habs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have hge : (p : ℝ) ≤ |(n : ℝ) * (p : ℝ)| := by
        rw [abs_mul, abs_of_pos hp_pos]
        nlinarith
      rw [← hn_eq] at hge
      linarith
    have hj_eq : (j₁ : ℕ) = (j₂ : ℕ) := by
      rw [hn0, Int.cast_zero, zero_mul, sub_eq_zero] at hn_eq
      exact Nat.cast_injective hn_eq
    exact Fin.ext hj_eq
  let roots : Finset ℂ := Finset.univ.image (fun j : Fin p ↦ e.symm (u j))
  have hroots_sub : (roots : Set ℂ) ⊆ W ∩ f ⁻¹' {w} := by
    intro z hz
    rcases Finset.mem_coe.mp hz with hz'
    rcases Finset.mem_image.mp hz' with ⟨j, _, rfl⟩
    have hsrc : e.symm (u j) ∈ e.source := e.map_target (hu_mem j)
    refine ⟨hesub hsrc, ?_⟩
    rw [mem_preimage, mem_singleton_iff]
    have h := hpow (e.symm (u j)) hsrc
    rw [e.right_inv (hu_mem j), hu_pow j] at h
    exact sub_eq_iff_eq_add.mp h |>.trans (sub_add_cancel w (f z₀))
  have hroots_card : roots.card = p := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ heq
      have h := congrArg e heq
      rw [e.right_inv (hu_mem j₁), e.right_inv (hu_mem j₂)] at h
      exact hu_inj h
  calc (p : ℕ∞) = (roots.card : ℕ∞) := by rw [hroots_card]
    _ = (roots : Set ℂ).encard := (Set.encard_coe_eq_coe_finsetCard roots).symm
    _ ≤ (W ∩ f ⁻¹' {w}).encard := Set.encard_mono hroots_sub

end PValent

/-! ### Normalized $p$-valent analytic class $\mathcal{A}_p$ -/

section ClassAp

/-- The $p$-normalized analytic class $\mathcal{A}_p$ ($p \geq 1$) on `Metric.ball (0 : ℂ) 1`:
functions `f` holomorphic on `Metric.ball (0 : ℂ) 1` with Taylor expansion
$f(z) = z^p + \sum_{n=p+1}^{\infty} a_n z^n$, characterized by `f^{(k)}(0) = 0` for `k < p` and
`f^{(p)}(0) = p!`. -/
def IsPNormalizedAnalytic (p : ℕ) (f : ℂ → ℂ) : Prop :=
  1 ≤ p ∧ DifferentiableOn ℂ f (Metric.ball 0 1) ∧
    (∀ k < p, iteratedDeriv k f 0 = 0) ∧ iteratedDeriv p f 0 = (p ! : ℂ)

/-- Definitional characterization of `IsPNormalizedAnalytic`. -/
@[simp, grind =]
theorem isPNormalizedAnalytic_iff {p : ℕ} {f : ℂ → ℂ} :
    IsPNormalizedAnalytic p f ↔
      1 ≤ p ∧ DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        (∀ k < p, iteratedDeriv k f 0 = 0) ∧ iteratedDeriv p f 0 = (p ! : ℂ) :=
  Iff.rfl

/-- For `p = 1`, `IsPNormalizedAnalytic 1` coincides with `Complex.IsNormalizedAnalytic`. -/
theorem isPNormalizedAnalytic_one_iff_isNormalizedAnalytic {f : ℂ → ℂ} :
    IsPNormalizedAnalytic 1 f ↔ Complex.IsNormalizedAnalytic f := by
  rw [isPNormalizedAnalytic_iff, Complex.isNormalizedAnalytic_iff]
  refine ⟨fun ⟨_, hdiff, h0, h1⟩ ↦ ⟨hdiff, ?_, ?_⟩, fun ⟨hdiff, h0, h1⟩ ↦ ⟨le_rfl, hdiff, ?_, ?_⟩⟩
  · simpa using h0 0 zero_lt_one
  · simpa using h1
  · intro k hk
    interval_cases k
    simpa using h0
  · simpa using h1

/-- Every `f ∈ IsPNormalizedAnalytic p` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsPNormalizedAnalytic.differentiableOn {p : ℕ} {f : ℂ → ℂ}
    (hf : IsPNormalizedAnalytic p f) : DifferentiableOn ℂ f (Metric.ball 0 1) := hf.2.1

/-- Every `f ∈ IsPNormalizedAnalytic p` has `1 ≤ p`. -/
theorem IsPNormalizedAnalytic.one_le {p : ℕ} {f : ℂ → ℂ}
    (hf : IsPNormalizedAnalytic p f) : 1 ≤ p := hf.1

/-- Every `f ∈ IsPNormalizedAnalytic p` satisfies `iteratedDeriv k f 0 = 0` for `k < p`. -/
theorem IsPNormalizedAnalytic.iteratedDeriv_eq_zero {p : ℕ} {f : ℂ → ℂ}
    (hf : IsPNormalizedAnalytic p f) {k : ℕ} (hk : k < p) :
    iteratedDeriv k f 0 = 0 := hf.2.2.1 k hk

/-- Every `f ∈ IsPNormalizedAnalytic p` satisfies `iteratedDeriv p f 0 = p!`. -/
theorem IsPNormalizedAnalytic.iteratedDeriv_top {p : ℕ} {f : ℂ → ℂ}
    (hf : IsPNormalizedAnalytic p f) :
    iteratedDeriv p f 0 = (p ! : ℂ) := hf.2.2.2

/-- Every `f ∈ IsPNormalizedAnalytic p` vanishes at `0`. -/
theorem IsPNormalizedAnalytic.map_zero {p : ℕ} {f : ℂ → ℂ}
    (hf : IsPNormalizedAnalytic p f) : f 0 = 0 := by
  simpa using hf.iteratedDeriv_eq_zero (Nat.pos_of_ne_zero (by have := hf.one_le; omega))

/-- Every `f ∈ IsPNormalizedAnalytic p` has `analyticOrderAt f 0 = p`. -/
theorem IsPNormalizedAnalytic.analyticOrderAt_zero {p : ℕ} {f : ℂ → ℂ}
    (hf : IsPNormalizedAnalytic p f) : analyticOrderAt f 0 = p := by
  have han : AnalyticAt ℂ f 0 :=
    hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  rw [han.analyticOrderAt_eq_natCast]
  have hle : (p : ℕ∞) ≤ analyticOrderAt f 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han).mpr hf.2.2.1
  obtain ⟨g, hg, hfg⟩ := (natCast_le_analyticOrderAt han).mp hle
  refine ⟨g, hg, ?_, ?_⟩
  · intro hg0
    have htop := hf.iteratedDeriv_top
    have h0 : iteratedDeriv p f 0 = 0 := by
      have hcongr : iteratedDeriv p f 0 = iteratedDeriv p (fun z ↦ (z - 0) ^ p • g z) 0 :=
        Filter.EventuallyEq.iteratedDeriv_eq p hfg
      rw [hcongr]
      have hprod : (fun z : ℂ ↦ (z - 0) ^ p • g z) = (id ^ p) * g := by
        ext z; simp [smul_eq_mul]
      rw [hprod]
      have hord : ((p + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt ((id ^ p) * g) 0 := by
        rw [analyticOrderAt_mul (analyticAt_id.pow p) hg, analyticOrderAt_pow analyticAt_id,
          analyticOrderAt_id, nsmul_eq_mul, mul_one]
        have h1 : (1 : ℕ∞) ≤ analyticOrderAt g 0 :=
          (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg).mpr fun k hk ↦ by
            interval_cases k; simpa using hg0
        rw [Nat.cast_add, Nat.cast_one]
        exact add_le_add_right h1 (p : ℕ∞)
      exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
        ((analyticAt_id.pow p).mul hg)).mp hord p (Nat.lt_succ_self p)
    rw [h0] at htop
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p) htop.symm
  · filter_upwards [hfg] with z hz
    simpa using hz

/-- Every at-most-`p`-valent function in $\mathcal{A}_p$ is automatically `p`-valent on the unit
disc. -/
theorem IsPNormalizedAnalytic.isPValent_of_isAtMostPValent {p : ℕ} {f : ℂ → ℂ}
    (hf : IsPNormalizedAnalytic p f) (hat : IsAtMostPValent p f) :
    IsPValent p f := by
  refine ⟨hat, ?_⟩
  have han : AnalyticAt ℂ f 0 :=
    hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hord : analyticOrderAt (fun z ↦ f z - f 0) 0 = p := by
    have hsub : (fun z ↦ f z - f 0) = f := by ext z; simp [hf.map_zero]
    rw [hsub]
    exact hf.analyticOrderAt_zero
  obtain ⟨η, hη, hge⟩ := exists_distinct_roots_of_analyticOrderAt_eq han hf.one_le hord
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  let w₀ : ℂ := ((min (η / 2) (1 / 2) : ℝ) : ℂ)
  have hw₀_pos : 0 < min (η / 2) (1 / 2) := lt_min (half_pos hη) (by norm_num)
  have hw₀_mem : w₀ ∈ Metric.ball (f 0) η := by
    rw [hf.map_zero, mem_ball_zero_iff]
    dsimp [w₀]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hη)
  have hw₀_ne : w₀ ≠ f 0 := by
    rw [hf.map_zero]
    exact Complex.ofReal_ne_zero.mpr hw₀_pos.ne'
  refine ⟨w₀, le_antisymm (hat.2 w₀) (hge w₀ hw₀_mem hw₀_ne)⟩

private lemma iteratedDeriv_pow_zero_apply :
    ∀ (k p : ℕ), iteratedDeriv k (fun z : ℂ ↦ z ^ p) 0 = if k = p then (p ! : ℂ) else 0
  | 0, 0 => by simp
  | 0, p + 1 => by simp
  | k + 1, 0 => by
    have hconst : (fun z : ℂ ↦ z ^ 0) = fun _ ↦ (1 : ℂ) := by ext z; simp
    rw [hconst, iteratedDeriv_succ', deriv_const']
    simp
  | k + 1, p + 1 => by
    have hderiv : deriv (fun z : ℂ ↦ z ^ (p + 1)) = fun z : ℂ ↦ ((p + 1 : ℕ) : ℂ) * z ^ p := by
      ext z
      simp
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field,
      iteratedDeriv_pow_zero_apply k p]
    by_cases hkp : k = p
    · subst hkp
      simp [Nat.factorial_succ]
    · simp [hkp]

private lemma analyticOrderAt_sub_pow_ge_succ_of_hasSum {f : ℂ → ℂ} {a : ℕ → ℂ} {p : ℕ}
    (hp : 1 ≤ p) (hdiff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ a (n + p + 1) * z ^ (n + p + 1)) (f z - z ^ p)) :
    ((p + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z ↦ f z - z ^ p) 0 := by
  have han : AnalyticAt ℂ (fun z ↦ f z - z ^ p) 0 :=
    (hdiff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).sub (analyticAt_id.pow p)
  have h0 : f 0 = 0 := by
    have hs := hsum 0 (mem_ball_self one_pos)
    have hs0 : HasSum (fun _ : ℕ ↦ (0 : ℂ)) (f 0 - (0 : ℂ) ^ p) :=
      hs.congr_fun fun n ↦ by simp [zero_pow (by omega : n + p + 1 ≠ 0)]
    have heq := hs0.unique hasSum_zero
    rw [zero_pow (by omega : p ≠ 0), sub_zero] at heq
    exact heq
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  have hsumm : Summable (fun n : ℕ ↦ ‖a (n + p + 1) * ((1 / 2 : ℝ) : ℂ) ^ (n + p + 1)‖) :=
    (hsum _ hhalf).summable.norm
  let M : ℝ := (2 : ℝ) ^ (p + 1) *
    ∑' n : ℕ, ‖a (n + p + 1) * ((1 / 2 : ℝ) : ℂ) ^ (n + p + 1)‖
  let q : ℂ → ℂ := fun z ↦ (f z - z ^ p) / z ^ (p + 1)
  have hq_diff : DifferentiableOn ℂ q (Metric.ball (0 : ℂ) (1 / 2) \ {0}) :=
    (((hdiff.mono (sdiff_subset.trans (ball_subset_ball (by norm_num)))).sub
      (differentiableOn_id.pow p)).div (differentiableOn_id.pow (p + 1)))
      fun z hz ↦ pow_ne_zero (p + 1) hz.2
  have hq_bdd : BddAbove ((norm ∘ q) '' (Metric.ball (0 : ℂ) (1 / 2) \ {0})) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz.1
    have hdiv : HasSum (fun n : ℕ ↦ a (n + p + 1) * z ^ n) (q z) := by
      refine ((hsum z hz1).div_const (z ^ (p + 1))).congr_fun fun n ↦ ?_
      have hzp : z ^ (n + p + 1) = z ^ n * z ^ (p + 1) := by
        rw [add_assoc, pow_add]
      rw [hzp, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero (p + 1) hz.2)]
    have hle : ∀ n : ℕ, ‖a (n + p + 1) * z ^ n‖ ≤
        (2 : ℝ) ^ (p + 1) * ‖a (n + p + 1) * ((1 / 2 : ℝ) : ℂ) ^ (n + p + 1)‖ := by
      intro n
      have hhalf_n : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by norm_num
      have hpow_h : (2 : ℝ) ^ (p + 1) * (1 / 2 : ℝ) ^ (n + p + 1) = (1 / 2 : ℝ) ^ n := by
        rw [show n + p + 1 = (p + 1) + n by omega, pow_add (1 / 2 : ℝ) (p + 1) n,
          ← mul_assoc, ← mul_pow]
        norm_num
      rw [norm_mul, norm_pow, norm_mul, norm_pow, hhalf_n, ← mul_assoc,
        mul_comm ((2 : ℝ) ^ (p + 1)), mul_assoc, hpow_h]
      gcongr
      exact (mem_ball_zero_iff.mp hz.1).le
    have hns : Summable (fun n : ℕ ↦ ‖a (n + p + 1) * z ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle (hsumm.mul_left _)
    calc ‖q z‖ = ‖∑' n : ℕ, a (n + p + 1) * z ^ n‖ := by rw [hdiv.tsum_eq]
      _ ≤ ∑' n : ℕ, ‖a (n + p + 1) * z ^ n‖ := norm_tsum_le_tsum_norm hns
      _ ≤ M := by
        simpa [M, tsum_mul_left] using hns.tsum_le_tsum hle (hsumm.mul_left _)
  have hbh : Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝 (0 : ℂ) :=
    isOpen_ball.mem_nhds (mem_ball_self (by norm_num))
  refine (natCast_le_analyticOrderAt han).mpr
    ⟨Function.update q 0 (limUnder (𝓝[≠] 0) q),
      (Complex.differentiableOn_update_limUnder_of_bddAbove hbh hq_diff hq_bdd).analyticAt hbh, ?_⟩
  filter_upwards [hbh] with z _
  by_cases hz0 : z = 0
  · subst hz0; simp [h0, zero_pow (by omega : p ≠ 0), zero_pow (by omega : p + 1 ≠ 0)]
  · simp only [smul_eq_mul, sub_zero, Function.update_of_ne hz0, q]
    rw [mul_div_cancel₀ _ (pow_ne_zero (p + 1) hz0)]

/-- Power-series characterization of $\mathcal{A}_p$: `IsPNormalizedAnalytic p f` holds if and
only if `1 ≤ p`, `f` is complex differentiable on `Metric.ball 0 1`, and there exists a
coefficient sequence `a : ℕ → ℂ` such that `f z = z ^ p + ∑' n, a (n + p + 1) * z ^ (n + p + 1)`
for all `z ∈ Metric.ball 0 1`. -/
theorem isPNormalizedAnalytic_iff_hasSum {p : ℕ} {f : ℂ → ℂ} :
    IsPNormalizedAnalytic p f ↔
      1 ≤ p ∧ DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        ∃ a : ℕ → ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
          HasSum (fun n : ℕ ↦ a (n + p + 1) * z ^ (n + p + 1)) (f z - z ^ p) := by
  constructor
  · rintro ⟨hp, hdiff, h0, htop⟩
    refine ⟨hp, hdiff, fun n ↦ iteratedDeriv n f 0 / (n ! : ℂ), fun z hz ↦ ?_⟩
    have hsum_init : ∑ i ∈ Finset.range (p + 1),
        ((i ! : ℂ)⁻¹ • iteratedDeriv i f 0) * z ^ i = z ^ p := by
      rw [Finset.sum_range_succ]
      have hprev : ∑ i ∈ Finset.range p,
          ((i ! : ℂ)⁻¹ • iteratedDeriv i f 0) * z ^ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [h0 i (Finset.mem_range.mp hi), smul_zero, zero_mul]
      rw [hprev, zero_add, htop, smul_eq_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)), one_mul]
    have htaylor : HasSum (fun n : ℕ ↦ ((n ! : ℂ)⁻¹ • iteratedDeriv n f 0) * z ^ n)
        ((f z - z ^ p) + ∑ i ∈ Finset.range (p + 1),
          ((i ! : ℂ)⁻¹ • iteratedDeriv i f 0) * z ^ i) := by
      rw [hsum_init, sub_add_cancel]
      exact (Complex.hasSum_taylorSeries_on_ball hdiff hz).congr_fun fun n ↦ by
        simp only [sub_zero, smul_eq_mul]
        ring
    have hsplit := (hasSum_nat_add_iff (p + 1)).mpr htaylor
    refine hsplit.congr_fun fun n ↦ ?_
    simp only [smul_eq_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, add_assoc]
  · rintro ⟨hp, hdiff, a, hsum⟩
    have han : AnalyticAt ℂ (fun z ↦ f z - z ^ p) 0 :=
      (hdiff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).sub (analyticAt_id.pow p)
    have hord := analyticOrderAt_sub_pow_ge_succ_of_hasSum hp hdiff hsum
    refine ⟨hp, hdiff, fun k hk ↦ ?_, ?_⟩
    · have hk_eq := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han).mp hord k (by omega)
      have hcd_f : ContDiffAt ℂ k f 0 :=
        (hdiff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).contDiffAt
      have hcd_p : ContDiffAt ℂ k (fun z : ℂ ↦ z ^ p) 0 := (analyticAt_id.pow p).contDiffAt
      rw [iteratedDeriv_fun_sub hcd_f hcd_p, iteratedDeriv_pow_zero_apply] at hk_eq
      split_ifs at hk_eq with hkp
      · exact absurd hkp hk.ne
      · simpa using hk_eq
    · have hp_eq := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han).mp hord p
        (Nat.lt_succ_self p)
      have hcd_f : ContDiffAt ℂ p f 0 :=
        (hdiff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).contDiffAt
      have hcd_p : ContDiffAt ℂ p (fun z : ℂ ↦ z ^ p) 0 := (analyticAt_id.pow p).contDiffAt
      rw [iteratedDeriv_fun_sub hcd_f hcd_p, iteratedDeriv_pow_zero_apply] at hp_eq
      split_ifs at hp_eq with hpp
      · exact sub_eq_zero.mp hp_eq
      · exact absurd rfl hpp

end ClassAp

/-! ### Normalized derivative quotients $f^{(p-k)}(z)/z^k$ -/

section NormDerivQuot

private lemma iteratedDeriv_comp_iteratedDeriv (j k : ℕ) (f : ℂ → ℂ) :
    iteratedDeriv j (iteratedDeriv k f) = iteratedDeriv (j + k) f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]

private lemma differentiableOn_iteratedDeriv_of_isOpen {f : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) : ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n f) s
  | 0 => hf
  | n + 1 => by
    rw [iteratedDeriv_succ]
    exact (differentiableOn_iteratedDeriv_of_isOpen hs hf n).deriv hs

/-- Iterated `dslope` at `0`: removes a zero of order `k` at the origin. -/
noncomputable def dslopeIter : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f => f
  | k + 1, f => dslope (dslopeIter k f) 0

/-- The normalized derivative quotient $\frac{k!}{p!} \frac{f^{(p-k)}(z)}{z^k}$, extended
holomorphically across the removable singularity at `z = 0` to the value `1`. -/
noncomputable def normDerivQuot (p k : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((k ! : ℂ) / (p ! : ℂ)) * dslopeIter k (iteratedDeriv (p - k) f) z

/-- Definitional unfolding of `normDerivQuot`. -/
theorem normDerivQuot_def (p k : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    normDerivQuot p k f z = ((k ! : ℂ) / (p ! : ℂ)) * dslopeIter k (iteratedDeriv (p - k) f) z :=
  rfl

/-- Iterated `dslope` preserves differentiability on `Metric.ball 0 R` and factors `g z = z ^ k *
dslopeIter k g z` whenever `iteratedDeriv j g 0 = 0` for all `j < k`. -/
theorem dslopeIter_spec {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) {m : ℕ}
    (hg_zero : ∀ j < m, iteratedDeriv j g 0 = 0) :
    ∀ k ≤ m, DifferentiableOn ℂ (dslopeIter k g) (Metric.ball 0 R) ∧
      (∀ z, g z = z ^ k * dslopeIter k g z) ∧
      ((m - k : ℕ) : ℕ∞) ≤ analyticOrderAt (dslopeIter k g) 0 := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := mem_ball_self hR
  have hg_an : AnalyticAt ℂ g 0 := hg.analyticAt (isOpen_ball.mem_nhds h0_mem)
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨hg, fun z ↦ by simp [dslopeIter], ?_⟩
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg_an).mpr hg_zero
  | succ k ih =>
    intro hkm
    obtain ⟨hq_diff, hq_eq, hq_ord⟩ := ih (Nat.le_of_succ_le hkm)
    have hmk_pos : 1 ≤ m - k := by omega
    have hq0_ord : analyticOrderAt (dslopeIter k g) 0 ≠ 0 := by
      have h1 : (1 : ℕ∞) ≤ ((m - k : ℕ) : ℕ∞) := by exact_mod_cast hmk_pos
      exact ne_of_gt (lt_of_lt_of_le (by simp) (h1.trans hq_ord))
    have hq0 : dslopeIter k g 0 = 0 := apply_eq_zero_of_analyticOrderAt_ne_zero hq0_ord
    have hq'_diff : DifferentiableOn ℂ (dslopeIter (k + 1) g) (Metric.ball 0 R) :=
      (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hq_diff
    have hq'_eq : ∀ z, g z = z ^ (k + 1) * dslopeIter (k + 1) g z := fun z ↦ by
      have hs := sub_smul_dslope (dslopeIter k g) 0 z
      rw [sub_zero, smul_eq_mul, hq0, sub_zero] at hs
      rw [hq_eq z, ← hs, dslopeIter, pow_succ, mul_assoc]
    refine ⟨hq'_diff, hq'_eq, ?_⟩
    have hprod : dslopeIter k g = id * dslopeIter (k + 1) g := funext fun z ↦ by
      have hs := sub_smul_dslope (dslopeIter k g) 0 z
      rw [sub_zero, smul_eq_mul, hq0, sub_zero] at hs
      exact hs.symm
    have hq'_an : AnalyticAt ℂ (dslopeIter (k + 1) g) 0 :=
      hq'_diff.analyticAt (isOpen_ball.mem_nhds h0_mem)
    have hord_mul : analyticOrderAt (dslopeIter k g) 0 =
        analyticOrderAt (dslopeIter (k + 1) g) 0 + 1 := by
      rw [hprod, analyticOrderAt_mul analyticAt_id hq'_an, analyticOrderAt_id, add_comm]
    have hsub_eq : ((m - k : ℕ) : ℕ∞) = ((m - (k + 1) : ℕ) : ℕ∞) + 1 := by
      exact_mod_cast (show m - k = (m - (k + 1)) + 1 by omega)
    rw [hsub_eq, hord_mul] at hq_ord
    exact (WithTop.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hq_ord

/-- For `f ∈ IsPNormalizedAnalytic p` and `k ≤ p`, `normDerivQuot p k f` is holomorphic on
`Metric.ball 0 1`, satisfies `normDerivQuot p k f 0 = 1`, and equals
`(k! / p!) * (iteratedDeriv (p - k) f z / z ^ k)` for `z ≠ 0`. -/
theorem IsPNormalizedAnalytic.normDerivQuot_spec {p k : ℕ} {f : ℂ → ℂ}
    (hf : IsPNormalizedAnalytic p f) (hk : k ≤ p) :
    DifferentiableOn ℂ (normDerivQuot p k f) (Metric.ball 0 1) ∧
      normDerivQuot p k f 0 = 1 ∧
      (∀ z : ℂ, iteratedDeriv (p - k) f z =
        ((p ! : ℂ) / (k ! : ℂ)) * z ^ k * normDerivQuot p k f z) ∧
      (∀ z : ℂ, z ≠ 0 → normDerivQuot p k f z =
        ((k ! : ℂ) / (p ! : ℂ)) * (iteratedDeriv (p - k) f z / z ^ k)) := by
  have hdiff_pk : DifferentiableOn ℂ (iteratedDeriv (p - k) f) (Metric.ball 0 1) :=
    differentiableOn_iteratedDeriv_of_isOpen isOpen_ball hf.differentiableOn (p - k)
  have hzero_pk : ∀ j < k, iteratedDeriv j (iteratedDeriv (p - k) f) 0 = 0 := by
    intro j hj
    rw [iteratedDeriv_comp_iteratedDeriv]
    exact hf.iteratedDeriv_eq_zero (by omega)
  obtain ⟨hd_iter, hfac_iter, _⟩ := dslopeIter_spec one_pos hdiff_pk hzero_pk k le_rfl
  have hp_fac : (p ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hk_fac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfac_eq : ∀ z : ℂ, iteratedDeriv (p - k) f z =
      ((p ! : ℂ) / (k ! : ℂ)) * z ^ k * normDerivQuot p k f z := fun z ↦ by
    rw [normDerivQuot_def]
    calc iteratedDeriv (p - k) f z
        = z ^ k * dslopeIter k (iteratedDeriv (p - k) f) z := hfac_iter z
      _ = ((p ! : ℂ) / (k ! : ℂ)) * z ^ k *
            (((k ! : ℂ) / (p ! : ℂ)) * dslopeIter k (iteratedDeriv (p - k) f) z) := by
          field_simp [hp_fac, hk_fac]
  have h0_eq : normDerivQuot p k f 0 = 1 := by
    have hd_k : iteratedDeriv k (iteratedDeriv (p - k) f) 0 = (p ! : ℂ) := by
      rw [iteratedDeriv_comp_iteratedDeriv, Nat.add_sub_of_le hk]
      exact hf.iteratedDeriv_top
    have hd_rhs : iteratedDeriv k (fun z : ℂ ↦
        ((p ! : ℂ) / (k ! : ℂ)) * z ^ k * normDerivQuot p k f z) 0 =
        ((p ! : ℂ) / (k ! : ℂ)) * (k ! : ℂ) * normDerivQuot p k f 0 := by
      have hfun : (fun z : ℂ ↦ ((p ! : ℂ) / (k ! : ℂ)) * z ^ k * normDerivQuot p k f z) =
          (fun z : ℂ ↦ ((p ! : ℂ) / (k ! : ℂ)) * (z ^ k * normDerivQuot p k f z)) := by
        ext z; ring
      rw [hfun, iteratedDeriv_const_mul_field]
      have hq_an : AnalyticAt ℂ (normDerivQuot p k f) 0 :=
        ((differentiableOn_const _).mul hd_iter).analyticAt
          (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      have hpow_mul : iteratedDeriv k (fun z : ℂ ↦ z ^ k * normDerivQuot p k f z) 0 =
          (k ! : ℂ) * normDerivQuot p k f 0 := by
        have hmul_fun : (fun z : ℂ ↦ z ^ k * normDerivQuot p k f z) =
            (id ^ k) * normDerivQuot p k f := rfl
        rw [hmul_fun, iteratedDeriv_mul (analyticAt_id.pow k).contDiffAt hq_an.contDiffAt]
        have hid_pow : (id ^ k : ℂ → ℂ) = fun z : ℂ ↦ z ^ k := rfl
        rw [hid_pow, Finset.sum_eq_single k]
        · simp [Nat.descFactorial_self]
        · intro i hi hne
          have hilt : i < k := Nat.lt_of_le_of_ne (Finset.mem_range_succ_iff.mp hi) hne
          rw [iteratedDeriv_pow_zero_apply]
          simp [hilt.ne]
        · intro hmem
          exact absurd (Finset.mem_range_succ_iff.mpr le_rfl) hmem
      rw [hpow_mul, mul_assoc]
    have hcongr : iteratedDeriv k (iteratedDeriv (p - k) f) 0 =
        iteratedDeriv k (fun z : ℂ ↦
          ((p ! : ℂ) / (k ! : ℂ)) * z ^ k * normDerivQuot p k f z) 0 :=
      congrFun (congrArg (iteratedDeriv k) (funext hfac_eq)) 0
    rw [hd_k, hd_rhs] at hcongr
    field_simp [hp_fac, hk_fac] at hcongr ⊢
    linear_combination -hcongr
  refine ⟨(differentiableOn_const _).mul hd_iter, h0_eq, hfac_eq, fun z hz ↦ ?_⟩
  have hz_pow : z ^ k ≠ 0 := pow_ne_zero k hz
  have h := hfac_eq z
  field_simp [hp_fac, hk_fac, hz_pow] at h ⊢
  linear_combination -h

/-- Differential identity linking `normDerivQuot p k f` and `normDerivQuot p (k - 1) f` for
`1 ≤ k ≤ p`: `k * q_k(z) + z * q_k'(z) = k * normDerivQuot p (k - 1) f z` for all `z ∈ ball 0 1`. -/
theorem IsPNormalizedAnalytic.normDerivQuot_succ_identity {p k : ℕ} {f : ℂ → ℂ}
    (hf : IsPNormalizedAnalytic p f) (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (k : ℂ) * normDerivQuot p k f z + z * deriv (normDerivQuot p k f) z =
        (k : ℂ) * normDerivQuot p (k - 1) f z := by
  obtain ⟨hd_k, _, hfac_k, _⟩ := hf.normDerivQuot_spec hkp
  obtain ⟨hd_km1, _, hfac_km1, _⟩ := hf.normDerivQuot_spec (by omega : k - 1 ≤ p)
  have h_eq_on : Set.EqOn
      (fun z ↦ (k : ℂ) * normDerivQuot p k f z + z * deriv (normDerivQuot p k f) z)
      (fun z ↦ (k : ℂ) * normDerivQuot p (k - 1) f z) (Metric.ball 0 1 \ {0}) := by
    intro z hz
    have hz0 : z ≠ 0 := hz.2
    have hq_at : DifferentiableAt ℂ (normDerivQuot p k f) z :=
      hd_k.differentiableAt (isOpen_ball.mem_nhds hz.1)
    have hpow_d : HasDerivAt (fun w : ℂ ↦ w ^ k) ((k : ℂ) * z ^ (k - 1)) z :=
      hasDerivAt_pow k z
    have hmul_d : HasDerivAt (fun w : ℂ ↦ ((p ! : ℂ) / (k ! : ℂ)) * w ^ k * normDerivQuot p k f w)
        (((p ! : ℂ) / (k ! : ℂ)) * ((k : ℂ) * z ^ (k - 1) * normDerivQuot p k f z +
          z ^ k * deriv (normDerivQuot p k f) z)) z := by
      have h1 := (hpow_d.mul hq_at.hasDerivAt).const_mul ((p ! : ℂ) / (k ! : ℂ))
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp [mul_assoc])
        |>.congr_deriv ?_
      ring
    have hlhs_d : HasDerivAt (iteratedDeriv (p - k) f)
        (iteratedDeriv (p - k + 1) f z) z := by
      have hcd : DifferentiableAt ℂ (iteratedDeriv (p - k) f) z :=
        (differentiableOn_iteratedDeriv_of_isOpen isOpen_ball hf.differentiableOn
          (p - k)).differentiableAt (isOpen_ball.mem_nhds hz.1)
      rw [iteratedDeriv_succ]
      exact hcd.hasDerivAt
    have hd_eq : iteratedDeriv (p - k + 1) f z =
        ((p ! : ℂ) / (k ! : ℂ)) * ((k : ℂ) * z ^ (k - 1) * normDerivQuot p k f z +
          z ^ k * deriv (normDerivQuot p k f) z) := by
      rw [← hlhs_d.deriv, ← hmul_d.deriv]
      exact Filter.EventuallyEq.deriv_eq (Eventually.of_forall hfac_k)
    have hkm1_sub : p - (k - 1) = p - k + 1 := by omega
    have hfac_km1' := hfac_km1 z
    rw [hkm1_sub] at hfac_km1'
    have hp_fac : (p ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hkm1_fac : ((k - 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
    have hk_rel : (k ! : ℂ) = (k : ℂ) * ((k - 1)! : ℂ) := by
      have hnat : k ! = k * (k - 1)! := (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
      exact_mod_cast hnat
    have hz_pow_rel : z ^ k = z ^ (k - 1) * z := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]
    have hz_pow_ne : z ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hz0
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hd_eq, hz_pow_rel, hk_rel] at hfac_km1'
    field_simp [hp_fac, hkm1_fac, hz_pow_ne, hkC] at hfac_km1' ⊢
    linear_combination hfac_km1'
  have hcont_lhs : ContinuousOn
      (fun z ↦ (k : ℂ) * normDerivQuot p k f z + z * deriv (normDerivQuot p k f) z)
      (Metric.ball 0 1) :=
    (continuousOn_const.mul hd_k.continuousOn).add
      (continuousOn_id.mul (hd_k.deriv isOpen_ball).continuousOn)
  have hcont_rhs : ContinuousOn
      (fun z ↦ (k : ℂ) * normDerivQuot p (k - 1) f z) (Metric.ball 0 1) :=
    continuousOn_const.mul hd_km1.continuousOn
  have hsub_cl : Metric.ball (0 : ℂ) 1 ⊆ closure (Metric.ball (0 : ℂ) 1 \ {0}) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      rw [mem_closure_iff_nhds_basis Metric.nhds_basis_ball]
      intro ε hε
      have hmin_pos : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
      refine ⟨((min (ε / 2) (1 / 2) : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff]
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmin_pos]
        exact (min_le_right _ _).trans_lt (by norm_num)
      · exact Complex.ofReal_ne_zero.mpr hmin_pos.ne'
      · rw [mem_ball_zero_iff]
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmin_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · exact subset_closure ⟨hz, hz0⟩
  exact h_eq_on.of_subset_closure hcont_lhs hcont_rhs (fun _ hx ↦ hx.1) hsub_cl

end NormDerivQuot

/-! ### Strongly starlike and strongly convex $p$-valent classes -/

section StarlikeAndConvex

/-- The class $\mathcal{S}_p^*(\alpha)$ ($p \geq 1$, $0 < \alpha \leq 1$) of $p$-valent
strongly starlike functions of order $\alpha$ on `Metric.ball (0 : ℂ) 1`: functions `f` in
`IsPNormalizedAnalytic p` that are `p`-valent on the unit disc, nonvanishing on the punctured
unit disc `Metric.ball 0 1 \ {0}`, and satisfy `jST f z ≠ 0` and
`|Complex.arg (jST f z)| < α * Real.pi / 2` for all `z ∈ Metric.ball 0 1 \ {0}`. -/
def IsPStronglyStarlikeOfOrder (p : ℕ) (α : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ IsPNormalizedAnalytic p f ∧ IsPValent p f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      f z ≠ 0 ∧ jST f z ≠ 0 ∧ |Complex.arg (jST f z)| < α * Real.pi / 2

/-- Definitional characterization of `IsPStronglyStarlikeOfOrder`. -/
@[simp, grind =]
theorem isPStronglyStarlikeOfOrder_iff {p : ℕ} {α : ℝ} {f : ℂ → ℂ} :
    IsPStronglyStarlikeOfOrder p α f ↔
      0 < α ∧ α ≤ 1 ∧ IsPNormalizedAnalytic p f ∧ IsPValent p f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
          f z ≠ 0 ∧ jST f z ≠ 0 ∧ |Complex.arg (jST f z)| < α * Real.pi / 2 :=
  Iff.rfl

/-- Every function in `IsPStronglyStarlikeOfOrder p α` has nonvanishing derivative on the
punctured unit disc `Metric.ball 0 1 \ {0}`. -/
theorem IsPStronglyStarlikeOfOrder.deriv_ne_zero {p : ℕ} {α : ℝ} {f : ℂ → ℂ}
    (hf : IsPStronglyStarlikeOfOrder p α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hz0 : z ≠ 0) : deriv f z ≠ 0 := by
  intro hd
  have hjst : jST f z = 0 := by simp [jST_def, hd]
  exact (hf.2.2.2.2 z hz hz0).2.1 hjst

/-- The class $\mathcal{C}_p(\alpha)$ ($p \geq 1$, $0 < \alpha \leq 1$) of $p$-valent strongly
convex functions of order $\alpha$ on `Metric.ball (0 : ℂ) 1`: functions `f` in
`IsPNormalizedAnalytic p` such that `z ↦ z * deriv f z / p` belongs to
`IsPStronglyStarlikeOfOrder p α`. -/
def IsPStronglyConvexOfOrder (p : ℕ) (α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsPNormalizedAnalytic p f ∧ IsPStronglyStarlikeOfOrder p α (fun z ↦ z * deriv f z / (p : ℂ))

/-- Definitional characterization of `IsPStronglyConvexOfOrder`. -/
@[simp, grind =]
theorem isPStronglyConvexOfOrder_iff {p : ℕ} {α : ℝ} {f : ℂ → ℂ} :
    IsPStronglyConvexOfOrder p α f ↔
      IsPNormalizedAnalytic p f ∧
        IsPStronglyStarlikeOfOrder p α (fun z ↦ z * deriv f z / (p : ℂ)) :=
  Iff.rfl

/-- For `p = 1` and `α = 1`, `IsPStronglyStarlikeOfOrder 1 1 f` implies
`Complex.IsStarlikeOfOrder 0 f`. -/
theorem IsPStronglyStarlikeOfOrder.isStarlikeOfOrder_zero {f : ℂ → ℂ}
    (hf : IsPStronglyStarlikeOfOrder 1 1 f) : Complex.IsStarlikeOfOrder 0 f := by
  obtain ⟨_, _, hfA, _, hstar⟩ := hf
  have hf1 : Complex.IsNormalizedAnalytic f :=
    isPNormalizedAnalytic_one_iff_isNormalizedAnalytic.mp hfA
  obtain ⟨hf_diff, hf_zero, hf_one⟩ := Complex.isNormalizedAnalytic_iff.mp hf1
  rw [Complex.isStarlikeOfOrder_iff, Complex.isNormalizedHolomorphicOn_ball_iff]
  refine ⟨hf1, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same, hf_one]; exact one_ne_zero
    · rw [hf1.dslope_eq_div hz0]
      exact div_ne_zero (hstar z hz hz0).1 hz0
  · by_cases hz0 : z = 0
    · subst hz0
      simp [Complex.logDerivNormalized_zero]
    · have hf_at : DifferentiableAt ℂ f z := hf_diff.differentiableAt (isOpen_ball.mem_nhds hz)
      have hlog : Complex.logDerivNormalized f z = jST f z := by
        rw [Complex.logDerivNormalized_eq_mul_deriv_div hf_at hf_zero hz0 (hstar z hz hz0).1,
          jST_def]
      rw [hlog]
      have hne : jST f z ≠ 0 := (hstar z hz hz0).2.1
      have harg := (hstar z hz hz0).2.2
      rw [one_mul] at harg
      rw [← Complex.norm_mul_cos_arg]
      exact mul_pos (norm_pos_iff.mpr hne) (Real.cos_pos_of_mem_Ioo (abs_lt.mp harg))

end StarlikeAndConvex

/-! ### Non-vacuity witnesses on the monomial $z^p$ -/

section Witnesses

/-- For every `p ≥ 1`, the monomial `fun z : ℂ ↦ z ^ p` belongs to `IsPNormalizedAnalytic p`. -/
theorem isPNormalizedAnalytic_pow {p : ℕ} (hp : 1 ≤ p) :
    IsPNormalizedAnalytic p (fun z : ℂ ↦ z ^ p) := by
  refine ⟨hp, differentiableOn_id.pow p, fun k hk ↦ ?_, ?_⟩
  · rw [iteratedDeriv_pow_zero_apply]; simp [hk.ne]
  · rw [iteratedDeriv_pow_zero_apply]; simp

/-- For every `p ≥ 1`, the monomial `fun z : ℂ ↦ z ^ p` is at most `p`-valent on `ℂ` (hence on
`Metric.ball 0 1`). -/
theorem isAtMostPValent_pow {p : ℕ} (hp : 1 ≤ p) :
    IsAtMostPValent p (fun z : ℂ ↦ z ^ p) := by
  refine ⟨differentiableOn_id.pow p, fun w ↦ ?_⟩
  have hne : (Polynomial.X ^ p - Polynomial.C w : Polynomial ℂ) ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    have hp0 : p ≠ 0 := by omega
    rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
    exact hp0 hdeg
  have hsub : Metric.ball (0 : ℂ) 1 ∩ (fun z : ℂ ↦ z ^ p) ⁻¹' {w} ⊆
      ((Polynomial.X ^ p - Polynomial.C w : Polynomial ℂ).roots.toFinset : Set ℂ) := by
    intro z hz
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
      Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    exact sub_eq_zero.mpr hz.2
  calc (Metric.ball (0 : ℂ) 1 ∩ (fun z : ℂ ↦ z ^ p) ⁻¹' {w}).encard
      ≤ ((Polynomial.X ^ p - Polynomial.C w : Polynomial ℂ).roots.toFinset : Set ℂ).encard :=
        Set.encard_mono hsub
    _ = ((Polynomial.X ^ p - Polynomial.C w : Polynomial ℂ).roots.toFinset.card : ℕ∞) :=
        Set.encard_coe_eq_coe_finsetCard _
    _ ≤ ((Polynomial.X ^ p - Polynomial.C w : Polynomial ℂ).roots.card : ℕ∞) := by
        exact_mod_cast Multiset.toFinset_card_le _
    _ ≤ ((Polynomial.X ^ p - Polynomial.C w : Polynomial ℂ).natDegree : ℕ∞) := by
        exact_mod_cast Polynomial.card_roots' _
    _ = (p : ℕ∞) := by
        rw [Polynomial.natDegree_X_pow_sub_C]

/-- For every `p ≥ 1`, the monomial `fun z : ℂ ↦ z ^ p` is `p`-valent on `Metric.ball 0 1`. -/
theorem isPValent_pow {p : ℕ} (hp : 1 ≤ p) :
    IsPValent p (fun z : ℂ ↦ z ^ p) :=
  (isPNormalizedAnalytic_pow hp).isPValent_of_isAtMostPValent (isAtMostPValent_pow hp)

/-- Intended-domain non-vacuity witness: for every `p ≥ 1` and `0 < α ≤ 1`, `fun z : ℂ ↦ z ^ p`
belongs to both `IsPStronglyStarlikeOfOrder p α` and `IsPStronglyConvexOfOrder p α`. -/
theorem isPStronglyStarlikeAndConvex_pow {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsPStronglyStarlikeOfOrder p α (fun z : ℂ ↦ z ^ p) ∧
      IsPStronglyConvexOfOrder p α (fun z : ℂ ↦ z ^ p) := by
  have hstar : IsPStronglyStarlikeOfOrder p α (fun z : ℂ ↦ z ^ p) := by
    refine ⟨hα0, hα1, isPNormalizedAnalytic_pow hp, isPValent_pow hp, fun z _ hz0 ↦ ?_⟩
    have hd : deriv (fun w : ℂ ↦ w ^ p) z = (p : ℂ) * z ^ (p - 1) := by
      simp
    have hjst : jST (fun w : ℂ ↦ w ^ p) z = (p : ℂ) := by
      rw [jST_def, hd]
      have hzp : z ^ p = z * z ^ (p - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hp]
      rw [hzp]
      field_simp [hz0, pow_ne_zero (p - 1) hz0]
    refine ⟨pow_ne_zero p hz0, ?_, ?_⟩
    · rw [hjst]; exact Nat.cast_ne_zero.mpr (by omega)
    · rw [hjst, ← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg p),
        abs_zero]
      positivity
  refine ⟨hstar, isPNormalizedAnalytic_pow hp, ?_⟩
  have heq : (fun z : ℂ ↦ z * deriv (fun w : ℂ ↦ w ^ p) z / (p : ℂ)) = (fun z : ℂ ↦ z ^ p) := by
    ext z
    have hd : deriv (fun w : ℂ ↦ w ^ p) z = (p : ℂ) * z ^ (p - 1) := by
      simp
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hzp : z * z ^ (p - 1) = z ^ p := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hp]
    rw [hd]
    calc z * ((p : ℂ) * z ^ (p - 1)) / (p : ℂ)
        = (p : ℂ) * (z * z ^ (p - 1)) / (p : ℂ) := by ring
      _ = z * z ^ (p - 1) := mul_div_cancel_left₀ _ hpC
      _ = z ^ p := hzp
  rw [heq]
  exact hstar

end Witnesses

end Papers.arxiv_2605_18590
