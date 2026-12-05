module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Cyril Aubin-Frankowski, Giacomo
   Enrico Sodini, Ulisse Stefanelli, "The Brezis-Ekeland-Nayroles principle in metric spaces:
   time-continuous setting", arXiv:2606.14432, https://arxiv.org/abs/2606.14432v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Convex.Conjugate

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.Order
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Dissipation Potentials, Fenchel Conjugates, and Weak `Lᵖ` Tools

This module formalizes the dissipation potential assumptions, Legendre–Fenchel duality, growth
bounds, strict convexity/monotonicity properties, extended `[0, ∞]` extensions, reference power
dissipation example, and reusable weak-`Lᵖ` sequential compactness, pairing, and integral lower
semicontinuity tools needed for the metric Brezis–Ekeland–Nayroles principle, proved in Lean with
standard axioms.

## Main declarations

* `Papers.«arxiv-2606.14432».fenchelConjReal` and `Papers.«arxiv-2606.14432».psiStar`:
  the extended-real and real Fenchel conjugates of a dissipation potential `ψ : ℝ → ℝ`.
* `Papers.«arxiv-2606.14432».IsDissipationPotential`:
  predicate capturing `C¹` convex dissipation potentials with `p`-coercivity.
* `Papers.«arxiv-2606.14432».psiUpperConst`, `psi_le_rpow`, `psiStar_le_rpow`, and
  `psi_add_psiStar_le`: dual growth bounds and exact paper constant `C_ψ`.
* `Papers.«arxiv-2606.14432».strictConvexOn_psiStar`, `strictMonoOn_psiStar_Ici`, and
  `monotoneOn_psi_Ici`: convexity, continuity, and strict monotonicity properties.
* `Papers.«arxiv-2606.14432».extPsi` and `Papers.«arxiv-2606.14432».extPsiStar`:
  extended `[0, ∞] → [0, ∞]` versions with unconditional Fenchel–Young inequality.
* `Papers.«arxiv-2606.14432».powerDissipation`:
  the reference potential `t ↦ |t| ^ p / p` and its conjugate `|s| ^ p' / p'`.
* `Papers.«arxiv-2606.14432».LpOpenInterval`, `exists_subseq_weak_Lp`,
  `nonneg_of_tendsto_weak_Lp`, `lintegral_ofReal_le_liminf_of_weak_Lp`,
  `tendsto_integral_mul_of_weak_of_strong_Lp`, `tendsto_setIntegral_of_weak_Lp`, and
  `tendsto_intervalIntegral_of_weak_Lp`: weak-`Lᵖ` tools for trajectories on `(0, T)`.

## Source correspondence

* `AFSS26.tex`, Section 2 (`\label{sec:setting}`, lines 441–477,
  equations `\eqref{eq:A4}` and `\eqref{eq:upperbound0}`): `IsDissipationPotential`,
  `fenchelConjReal`, `psiStar`, `psiUpperConst`, `psi_add_psiStar_le`, `monotoneOn_psi_Ici`,
  `strictConvexOn_psiStar`, `strictMonoOn_psiStar_Ici`, `powerDissipation`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_14432

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

/-! ### Legendre–Fenchel Conjugate and Dissipation Potentials -/

/-- Extended-real Legendre–Fenchel conjugate of `ψ : ℝ → ℝ` at `t_star : ℝ`, defined via
`TauCeti.fenchelConjugate` to avoid `ℝ` conditionally-complete supremum junk values. -/
def fenchelConjReal (ψ : ℝ → ℝ) (t_star : ℝ) : EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (ψ t : EReal)) t_star

/-- Definitional formula for `fenchelConjReal` as an extended-real supremum. -/
theorem fenchelConjReal_def (ψ : ℝ → ℝ) (t_star : ℝ) :
    fenchelConjReal ψ t_star = ⨆ t : ℝ, ((t_star * t - ψ t : ℝ) : EReal) := by
  simp only [fenchelConjReal, TauCeti.fenchelConjugate_apply, LinearMap.mul_apply', mul_comm,
    EReal.coe_sub]

/-- Real-valued Legendre–Fenchel conjugate `ψ*(t*)` extracted from `fenchelConjReal`. -/
def psiStar (ψ : ℝ → ℝ) (t_star : ℝ) : ℝ :=
  (fenchelConjReal ψ t_star).toReal

/-- Definitional characterization of `psiStar` via `fenchelConjReal`. -/
theorem psiStar_def (ψ : ℝ → ℝ) (t_star : ℝ) :
    psiStar ψ t_star = (fenchelConjReal ψ t_star).toReal := rfl

/-- Predicate expressing that `ψ : ℝ → ℝ` is a `C¹` convex dissipation potential with exponents
`(p, p')` and coercivity constant `c_ψ > 0`. -/
def IsDissipationPotential (p p' c_ψ : ℝ) (ψ : ℝ → ℝ) : Prop :=
  p.HolderConjugate p' ∧ 0 < c_ψ ∧ ContDiff ℝ 1 ψ ∧ ConvexOn ℝ Set.univ ψ ∧
    ψ 0 = 0 ∧ (∀ t : ℝ, 0 ≤ ψ t) ∧
    ∀ t t_star : ℝ,
      ((c_ψ * |t| ^ p + c_ψ * |t_star| ^ p' - c_ψ⁻¹ : ℝ) : EReal) ≤
        (ψ t : EReal) + fenchelConjReal ψ t_star

/-- Definitional characterization of `IsDissipationPotential`. -/
theorem isDissipationPotential_def (p p' c_ψ : ℝ) (ψ : ℝ → ℝ) :
    IsDissipationPotential p p' c_ψ ψ ↔
      p.HolderConjugate p' ∧ 0 < c_ψ ∧ ContDiff ℝ 1 ψ ∧ ConvexOn ℝ Set.univ ψ ∧
        ψ 0 = 0 ∧ (∀ t : ℝ, 0 ≤ ψ t) ∧
        ∀ t t_star : ℝ,
          ((c_ψ * |t| ^ p + c_ψ * |t_star| ^ p' - c_ψ⁻¹ : ℝ) : EReal) ≤
            (ψ t : EReal) + fenchelConjReal ψ t_star := Iff.rfl

/-- Simp characterization of `IsDissipationPotential`. -/
@[simp, grind =]
theorem isDissipationPotential_iff {p p' c_ψ : ℝ} {ψ : ℝ → ℝ} :
    IsDissipationPotential p p' c_ψ ψ ↔
      p.HolderConjugate p' ∧ 0 < c_ψ ∧ ContDiff ℝ 1 ψ ∧ ConvexOn ℝ Set.univ ψ ∧
        ψ 0 = 0 ∧ (∀ t : ℝ, 0 ≤ ψ t) ∧
        ∀ t t_star : ℝ,
          ((c_ψ * |t| ^ p + c_ψ * |t_star| ^ p' - c_ψ⁻¹ : ℝ) : EReal) ≤
            (ψ t : EReal) + fenchelConjReal ψ t_star := Iff.rfl

namespace IsDissipationPotential

variable {p p' c_ψ : ℝ} {ψ : ℝ → ℝ}

/-- Hölder conjugacy of `(p, p')`. -/
theorem holderConjugate (h : IsDissipationPotential p p' c_ψ ψ) : p.HolderConjugate p' := h.1

/-- Strict lower bound `1 < p`. -/
theorem one_lt_p (h : IsDissipationPotential p p' c_ψ ψ) : 1 < p := h.1.lt

/-- Strict lower bound `1 < p'`. -/
theorem one_lt_p' (h : IsDissipationPotential p p' c_ψ ψ) : 1 < p' := h.1.symm.lt

/-- Positivity of `c_ψ`. -/
theorem c_pos (h : IsDissipationPotential p p' c_ψ ψ) : 0 < c_ψ := h.2.1

/-- `C¹` regularity of `ψ`. -/
theorem contDiff (h : IsDissipationPotential p p' c_ψ ψ) : ContDiff ℝ 1 ψ := h.2.2.1

/-- Convexity of `ψ` on `ℝ`. -/
theorem convexOn (h : IsDissipationPotential p p' c_ψ ψ) : ConvexOn ℝ Set.univ ψ := h.2.2.2.1

/-- Normalization `ψ 0 = 0`. -/
theorem map_zero (h : IsDissipationPotential p p' c_ψ ψ) : ψ 0 = 0 := h.2.2.2.2.1

/-- Nonnegativity of `ψ`. -/
theorem nonneg (h : IsDissipationPotential p p' c_ψ ψ) : ∀ t : ℝ, 0 ≤ ψ t := h.2.2.2.2.2.1

/-- Coercive lower bound on `ψ t + ψ*(t*)`. -/
theorem coercive_ereal (h : IsDissipationPotential p p' c_ψ ψ) (t t_star : ℝ) :
    ((c_ψ * |t| ^ p + c_ψ * |t_star| ^ p' - c_ψ⁻¹ : ℝ) : EReal) ≤
      (ψ t : EReal) + fenchelConjReal ψ t_star := h.2.2.2.2.2.2 t t_star

end IsDissipationPotential

section Properties

variable {p p' c_ψ : ℝ} {ψ : ℝ → ℝ}

/-- Weighted Young inequality: for `x, y ≥ 0`, `c > 0`, and Hölder conjugates `(p, p')`,
`x * y ≤ c * x ^ p + (p' * (c * p) ^ (p' - 1))⁻¹ * y ^ p'`. -/
private lemma mul_le_rpow_add_weighted_rpow {p p' c x y : ℝ} (hpp' : p.HolderConjugate p')
    (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ≤ c * x ^ p + (p' * (c * p) ^ (p' - 1))⁻¹ * y ^ p' := by
  have hcp : 0 < c * p := mul_pos hc hpp'.pos
  set k : ℝ := (c * p) ^ (1 / p)
  have hk : 0 < k := Real.rpow_pos_of_pos hcp _
  have hkp : k ^ p = c * p := by
    rw [← Real.rpow_mul hcp.le, one_div_mul_cancel hpp'.ne_zero, Real.rpow_one]
  have hkp' : k ^ p' = (c * p) ^ (p' - 1) := by
    rw [← Real.rpow_mul hcp.le, one_div_mul_eq_div, hpp'.symm.div_conj_eq_sub_one]
  have hyoung := Real.young_inequality_of_nonneg (mul_nonneg hk.le hx) (div_nonneg hy hk.le) hpp'
  have hmul : (k * x) * (y / k) = x * y := by field_simp [hk.ne']
  have h1 : (k * x) ^ p / p = c * x ^ p := by
    rw [Real.mul_rpow hk.le hx, hkp]
    field_simp [hpp'.ne_zero]
  have h2 : (y / k) ^ p' / p' = (p' * (c * p) ^ (p' - 1))⁻¹ * y ^ p' := by
    rw [Real.div_rpow hy hk.le, hkp']
    field_simp [hpp'.symm.ne_zero, (Real.rpow_pos_of_pos hcp _).ne']
  linarith

/-- Evaluating `fenchelConjReal ψ` at `0` gives `0` when `ψ ≥ 0` and `ψ 0 = 0`. -/
theorem fenchelConjReal_zero (hψ : IsDissipationPotential p p' c_ψ ψ) :
    fenchelConjReal ψ 0 = 0 := by
  refine le_antisymm ?_ ?_
  · rw [fenchelConjReal_def]
    refine iSup_le fun t ↦ ?_
    rw [zero_mul, zero_sub]
    exact EReal.coe_le_coe_iff.mpr (neg_nonpos.mpr (hψ.nonneg t))
  · have h := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (ψ t : EReal)) 0 0
    simpa [fenchelConjReal, LinearMap.mul_apply', hψ.map_zero] using h

/-- Real Fenchel conjugate `ψ*(0) = 0`. -/
theorem psiStar_zero (hψ : IsDissipationPotential p p' c_ψ ψ) : psiStar ψ 0 = 0 := by
  rw [psiStar, fenchelConjReal_zero hψ, EReal.toReal_zero]

/-- Pointwise `p`-coercive lower bound on `ψ`: `c_ψ * |t| ^ p - c_ψ⁻¹ ≤ ψ t`. -/
theorem psi_ge_rpow (hψ : IsDissipationPotential p p' c_ψ ψ) :
    ∀ t : ℝ, c_ψ * |t| ^ p - c_ψ⁻¹ ≤ ψ t := fun t ↦ by
  have h := hψ.coercive_ereal t 0
  rw [fenchelConjReal_zero hψ, add_zero, abs_zero, Real.zero_rpow hψ.holderConjugate.symm.ne_zero,
    mul_zero, add_zero] at h
  exact EReal.coe_le_coe_iff.mp h

/-- Upper bound for `t_star * t - ψ t` independent of `t : ℝ`. -/
private lemma mul_sub_psi_le (hψ : IsDissipationPotential p p' c_ψ ψ) (t t_star : ℝ) :
    t_star * t - ψ t ≤ (p' * (c_ψ * p) ^ (p' - 1))⁻¹ * |t_star| ^ p' + c_ψ⁻¹ := by
  have h1 : t_star * t ≤ |t| * |t_star| := by
    rw [mul_comm |t| |t_star|, ← abs_mul]
    exact le_abs_self _
  have h2 := mul_le_rpow_add_weighted_rpow hψ.holderConjugate hψ.c_pos (abs_nonneg t)
    (abs_nonneg t_star)
  have h3 := psi_ge_rpow hψ t
  linarith

/-- The extended-real Fenchel conjugate of `ψ` never takes `+∞`. -/
theorem fenchelConjReal_ne_top (hψ : IsDissipationPotential p p' c_ψ ψ) (t_star : ℝ) :
    fenchelConjReal ψ t_star ≠ ⊤ := by
  have hle : fenchelConjReal ψ t_star ≤
      (((p' * (c_ψ * p) ^ (p' - 1))⁻¹ * |t_star| ^ p' + c_ψ⁻¹ : ℝ) : EReal) := by
    rw [fenchelConjReal_def]
    exact iSup_le fun t ↦ EReal.coe_le_coe_iff.mpr (mul_sub_psi_le hψ t t_star)
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

/-- The extended-real Fenchel conjugate of `ψ` never takes `-∞`. -/
theorem fenchelConjReal_ne_bot (ψ : ℝ → ℝ) (t_star : ℝ) :
    fenchelConjReal ψ t_star ≠ ⊥ :=
  TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ) (x := 0) (EReal.coe_ne_top (ψ 0)) t_star

/-- Coercion of `psiStar ψ t_star` to `EReal` equals `fenchelConjReal ψ t_star`. -/
theorem coe_psiStar (hψ : IsDissipationPotential p p' c_ψ ψ) :
    ∀ t_star : ℝ, (psiStar ψ t_star : EReal) = fenchelConjReal ψ t_star := fun t_star ↦
  EReal.coe_toReal (fenchelConjReal_ne_top hψ t_star) (fenchelConjReal_ne_bot ψ t_star)

/-- The range `{t_star * t - ψ t | t ∈ ℝ}` is bounded above for every `t_star : ℝ`. -/
theorem bddAbove_range_mul_sub_psi (hψ : IsDissipationPotential p p' c_ψ ψ) :
    ∀ t_star : ℝ, BddAbove (Set.range fun t : ℝ ↦ t_star * t - ψ t) := fun t_star ↦
  ⟨(p' * (c_ψ * p) ^ (p' - 1))⁻¹ * |t_star| ^ p' + c_ψ⁻¹, by
    rintro _ ⟨t, rfl⟩
    exact mul_sub_psi_le hψ t t_star⟩

/-- Real Fenchel conjugate `psiStar ψ t_star` expressed as a real supremum. -/
theorem psiStar_eq_ciSup (hψ : IsDissipationPotential p p' c_ψ ψ) :
    ∀ t_star : ℝ, psiStar ψ t_star = ⨆ t : ℝ, (t_star * t - ψ t) := fun t_star ↦ by
  refine le_antisymm ?_ (ciSup_le fun t ↦ ?_)
  · have hle : fenchelConjReal ψ t_star ≤ ((⨆ s : ℝ, (t_star * s - ψ s) : ℝ) : EReal) := by
      rw [fenchelConjReal_def]
      exact iSup_le fun t ↦
        EReal.coe_le_coe_iff.mpr (le_ciSup (bddAbove_range_mul_sub_psi hψ t_star) t)
    rwa [← coe_psiStar hψ t_star, EReal.coe_le_coe_iff] at hle
  · have hsub : ((t_star * t - ψ t : ℝ) : EReal) ≤ fenchelConjReal ψ t_star := by
      rw [fenchelConjReal_def]
      exact le_iSup (fun s : ℝ ↦ ((t_star * s - ψ s : ℝ) : EReal)) t
    rwa [← coe_psiStar hψ t_star, EReal.coe_le_coe_iff] at hsub

/-- If `t` attains `psiStar ψ s = s * t - ψ t`, then `deriv ψ t = s`. -/
private lemma deriv_eq_of_psiStar_eq (hψ : IsDissipationPotential p p' c_ψ ψ) {s t : ℝ}
    (hst : psiStar ψ s = s * t - ψ t) : deriv ψ t = s := by
  let g : ℝ → ℝ := fun u ↦ s * u - ψ u
  have hgmax : IsLocalMax g t := by
    refine Filter.Eventually.of_forall fun u ↦ ?_
    have hle : g u ≤ psiStar ψ s := by
      rw [psiStar_eq_ciSup hψ s]
      exact le_ciSup (bddAbove_range_mul_sub_psi hψ s) u
    exact hle.trans_eq hst
  have hdiff : DifferentiableAt ℝ ψ t := hψ.contDiff.differentiable one_ne_zero t
  have hderiv : HasDerivAt g (s - deriv ψ t) t := by
    have hs : HasDerivAt (fun u : ℝ ↦ s * u) s t := by
      simpa using (hasDerivAt_id t).const_mul s
    exact hs.sub hdiff.hasDerivAt
  have hz : deriv g t = 0 := hgmax.deriv_eq_zero
  rw [hderiv.deriv] at hz
  linarith

/-- For every `t_star : ℝ`, the supremum defining `psiStar ψ t_star` is attained at some `t : ℝ`
with `deriv ψ t = t_star`. -/
theorem exists_maximizer_psiStar (hψ : IsDissipationPotential p p' c_ψ ψ) :
    ∀ t_star : ℝ, ∃ t : ℝ, psiStar ψ t_star = t_star * t - ψ t ∧ deriv ψ t = t_star :=
  fun t_star ↦ by
    let g : ℝ → ℝ := fun t ↦ t_star * t - ψ t
    have hg0 : g 0 = 0 := by simp [g, hψ.map_zero]
    have hlim : Tendsto (fun r : ℝ ↦ c_ψ * r ^ (p - 1)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hψ.one_lt_p)).const_mul_atTop hψ.c_pos
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (|t_star| + 1))
    set R : ℝ := max 1 (max R₀ c_ψ⁻¹)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hRR₀ : R₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have hRc : c_ψ⁻¹ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    have hK_ne : (Set.Icc (-R) R).Nonempty := ⟨0, by linarith, by linarith⟩
    have hg_cont : Continuous g :=
      (continuous_const.mul continuous_id).sub hψ.contDiff.continuous
    obtain ⟨t, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn hK_ne hg_cont.continuousOn
    have hgt0 : g 0 ≤ g t := ht_max ⟨by linarith, by linarith⟩
    have hmax_univ : ∀ u : ℝ, g u ≤ g t := fun u ↦ by
      by_cases hu : u ∈ Set.Icc (-R) R
      · exact ht_max hu
      · have hRu : R < |u| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
          rcases hu with hu | hu
          · exact lt_of_lt_of_le (by linarith) (neg_le_abs u)
          · exact hu.trans_le (le_abs_self u)
        have h1u : 1 ≤ |u| := hR1.trans hRu.le
        have hR₀u : R₀ ≤ |u| := hRR₀.trans hRu.le
        have hcu : c_ψ⁻¹ ≤ |u| := hRc.trans hRu.le
        have hu_pos : 0 < |u| := zero_lt_one.trans_le h1u
        have hpow : c_ψ * |u| ^ p = |u| * (c_ψ * |u| ^ (p - 1)) := by
          have : |u| ^ p = |u| * |u| ^ (p - 1) := by
            conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hu_pos, Real.rpow_one]
          rw [this]
          ring
        have hprod : (|t_star| + 1) * |u| ≤ c_ψ * |u| ^ p := by
          rw [hpow, mul_comm |u| (c_ψ * |u| ^ (p - 1))]
          exact mul_le_mul_of_nonneg_right (hR₀ |u| hR₀u) hu_pos.le
        have hge_mul : t_star * u ≤ |t_star| * |u| := by
          rw [← abs_mul]
          exact le_abs_self _
        have hpsi : c_ψ * |u| ^ p - c_ψ⁻¹ ≤ ψ u := psi_ge_rpow hψ u
        have hgu_le : g u ≤ 0 := by
          dsimp [g]
          linarith
        exact hgu_le.trans (hg0 ▸ hgt0)
    have hval : psiStar ψ t_star = t_star * t - ψ t := by
      rw [psiStar_eq_ciSup hψ t_star]
      exact le_antisymm (ciSup_le hmax_univ) (le_ciSup (bddAbove_range_mul_sub_psi hψ t_star) t)
    exact ⟨t, hval, deriv_eq_of_psiStar_eq hψ hval⟩

/-- Nonnegativity of `psiStar ψ`. -/
theorem psiStar_nonneg (hψ : IsDissipationPotential p p' c_ψ ψ) :
    ∀ t_star : ℝ, 0 ≤ psiStar ψ t_star := fun t_star ↦ by
  have h := le_ciSup (bddAbove_range_mul_sub_psi hψ t_star) 0
  rw [← psiStar_eq_ciSup hψ t_star] at h
  simpa [hψ.map_zero] using h

/-- Pointwise `p'`-coercive lower bound on `psiStar ψ`:
`c_ψ * |t_star| ^ p' - c_ψ⁻¹ ≤ psiStar ψ t_star`. -/
theorem psiStar_ge_rpow (hψ : IsDissipationPotential p p' c_ψ ψ) :
    ∀ t_star : ℝ, c_ψ * |t_star| ^ p' - c_ψ⁻¹ ≤ psiStar ψ t_star := fun t_star ↦ by
  have h := hψ.coercive_ereal 0 t_star
  rw [hψ.map_zero, abs_zero, Real.zero_rpow hψ.holderConjugate.ne_zero, mul_zero, zero_add,
    ← coe_psiStar hψ t_star, EReal.coe_zero, zero_add] at h
  exact EReal.coe_le_coe_iff.mp h

/-- Fenchel–Young inequality for `ψ` and `psiStar ψ`. -/
theorem fenchel_young_psi (hψ : IsDissipationPotential p p' c_ψ ψ) :
    ∀ t t_star : ℝ, t * t_star ≤ ψ t + psiStar ψ t_star := fun t t_star ↦ by
  have h := le_ciSup (bddAbove_range_mul_sub_psi hψ t_star) t
  rw [← psiStar_eq_ciSup hψ t_star] at h
  linarith

/-- Real-valued coercive lower bound
`c_ψ * |t| ^ p + c_ψ * |t_star| ^ p' - c_ψ⁻¹ ≤ ψ t + ψ*(t*)`. -/
theorem psi_add_psiStar_ge (hψ : IsDissipationPotential p p' c_ψ ψ) :
    ∀ t t_star : ℝ,
      c_ψ * |t| ^ p + c_ψ * |t_star| ^ p' - c_ψ⁻¹ ≤ ψ t + psiStar ψ t_star :=
  fun t t_star ↦ by
    have h := hψ.coercive_ereal t t_star
    rw [← coe_psiStar hψ t_star, ← EReal.coe_add] at h
    exact EReal.coe_le_coe_iff.mp h

/-- Exact constant `C_ψ` in the upper bound for `ψ(t) + ψ*(t*)`. -/
def psiUpperConst (p p' c_ψ : ℝ) : ℝ :=
  max (2 * c_ψ⁻¹)
    (max ((p' * (c_ψ * p) ^ (p' - 1))⁻¹) ((p * (c_ψ * p') ^ (p - 1))⁻¹))

/-- Positivity of `psiUpperConst` when `0 < c_ψ`. -/
theorem psiUpperConst_pos {p p' c_ψ : ℝ} (hc : 0 < c_ψ) : 0 < psiUpperConst p p' c_ψ :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- Positivity of `psiUpperConst` under `IsDissipationPotential`. -/
theorem IsDissipationPotential.psiUpperConst_pos (hψ : IsDissipationPotential p p' c_ψ ψ) :
    0 < psiUpperConst p p' c_ψ :=
  Papers.arxiv_2606_14432.psiUpperConst_pos hψ.c_pos

/-- Upper `p'`-growth bound on `psiStar ψ`. -/
theorem psiStar_le_rpow (hψ : IsDissipationPotential p p' c_ψ ψ) :
    ∀ t_star : ℝ, psiStar ψ t_star ≤ (p' * (c_ψ * p) ^ (p' - 1))⁻¹ * |t_star| ^ p' + c_ψ⁻¹ :=
  fun t_star ↦ by
    rw [psiStar_eq_ciSup hψ t_star]
    exact ciSup_le fun t ↦ mul_sub_psi_le hψ t t_star

/-- Subtangent inequality for convex differentiable `ψ`: `ψ t + deriv ψ t * (s - t) ≤ ψ s`. -/
private lemma convexOn_subtangent (hψ : IsDissipationPotential p p' c_ψ ψ) (t s : ℝ) :
    ψ t + deriv ψ t * (s - t) ≤ ψ s := by
  have hdiff : DifferentiableAt ℝ ψ t := hψ.contDiff.differentiable one_ne_zero t
  rcases lt_trichotomy t s with hlt | rfl | hgt
  · have h := hψ.convexOn.deriv_le_slope (Set.mem_univ t) (Set.mem_univ s) hlt hdiff
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at h
    linarith
  · simp
  · have h := hψ.convexOn.slope_le_deriv (Set.mem_univ s) (Set.mem_univ t) hgt hdiff
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at h
    linarith

/-- Upper `p`-growth bound on `ψ`. -/
theorem psi_le_rpow (hψ : IsDissipationPotential p p' c_ψ ψ) :
    ∀ t : ℝ, ψ t ≤ (p * (c_ψ * p') ^ (p - 1))⁻¹ * |t| ^ p + c_ψ⁻¹ := fun t ↦ by
  set t_star : ℝ := deriv ψ t
  have hstar_le : psiStar ψ t_star ≤ t_star * t - ψ t := by
    rw [psiStar_eq_ciSup hψ t_star]
    refine ciSup_le fun s ↦ ?_
    have htan := convexOn_subtangent hψ t s
    dsimp only [t_star] at htan ⊢
    linarith
  have hstar_ge : c_ψ * |t_star| ^ p' - c_ψ⁻¹ ≤ psiStar ψ t_star :=
    psiStar_ge_rpow hψ t_star
  have hmul : t_star * t ≤ |t_star| * |t| := by
    rw [← abs_mul]
    exact le_abs_self _
  have hyoung := mul_le_rpow_add_weighted_rpow hψ.holderConjugate.symm hψ.c_pos
    (abs_nonneg t_star) (abs_nonneg t)
  linarith

/-- Combined upper growth bound `ψ(t) + ψ*(t*) ≤ C_ψ * (1 + |t| ^ p + |t*| ^ p')`. -/
theorem psi_add_psiStar_le (hψ : IsDissipationPotential p p' c_ψ ψ) :
    ∀ t t_star : ℝ,
      ψ t + psiStar ψ t_star ≤ psiUpperConst p p' c_ψ * (1 + |t| ^ p + |t_star| ^ p') :=
  fun t t_star ↦ by
    set C := psiUpperConst p p' c_ψ
    have hC1 : 2 * c_ψ⁻¹ ≤ C := le_max_left _ _
    have hC2 : (p' * (c_ψ * p) ^ (p' - 1))⁻¹ ≤ C :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hC3 : (p * (c_ψ * p') ^ (p - 1))⁻¹ ≤ C :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h1 := psi_le_rpow hψ t
    have h2 := psiStar_le_rpow hψ t_star
    have ht : 0 ≤ |t| ^ p := Real.rpow_nonneg (abs_nonneg t) p
    have ht_star : 0 ≤ |t_star| ^ p' := Real.rpow_nonneg (abs_nonneg t_star) p'
    calc
      ψ t + psiStar ψ t_star
          ≤ (p * (c_ψ * p') ^ (p - 1))⁻¹ * |t| ^ p + c_ψ⁻¹ +
              ((p' * (c_ψ * p) ^ (p' - 1))⁻¹ * |t_star| ^ p' + c_ψ⁻¹) := add_le_add h1 h2
      _ = 2 * c_ψ⁻¹ + (p * (c_ψ * p') ^ (p - 1))⁻¹ * |t| ^ p +
            (p' * (c_ψ * p) ^ (p' - 1))⁻¹ * |t_star| ^ p' := by ring
      _ ≤ C + C * |t| ^ p + C * |t_star| ^ p' :=
          add_le_add (add_le_add hC1 (mul_le_mul_of_nonneg_right hC3 ht))
            (mul_le_mul_of_nonneg_right hC2 ht_star)
      _ = C * (1 + |t| ^ p + |t_star| ^ p') := by ring

/-- Nondecreasing monotonicity of `ψ` on `[0, ∞)`. -/
theorem monotoneOn_psi_Ici (hψ : IsDissipationPotential p p' c_ψ ψ) :
    MonotoneOn ψ (Set.Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ b from hb) with rfl | hb_pos
  · have ha0 : a = 0 := le_antisymm hab ha
    simp [ha0]
  · set θ : ℝ := a / b
    have hθ0 : 0 ≤ θ := div_nonneg ha hb_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hb_pos).mpr hab
    have ha_eq : a = θ * b := by
      simp only [θ]
      field_simp [hb_pos.ne']
    have hconv := hψ.convexOn.2 (Set.mem_univ 0) (Set.mem_univ b) (sub_nonneg.mpr hθ1) hθ0
      (by ring)
    simp only [smul_eq_mul, hψ.map_zero, mul_zero, zero_add] at hconv
    rw [← ha_eq] at hconv
    exact hconv.trans (mul_le_of_le_one_left (hψ.nonneg b) hθ1)

/-- Convexity of `psiStar ψ` on `ℝ`. -/
theorem convexOn_psiStar (hψ : IsDissipationPotential p p' c_ψ ψ) :
    ConvexOn ℝ Set.univ (psiStar ψ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [psiStar_eq_ciSup hψ (a • x + b • y)]
  refine ciSup_le fun t ↦ ?_
  have hx : x * t - ψ t ≤ psiStar ψ x := by
    rw [psiStar_eq_ciSup hψ x]
    exact le_ciSup (bddAbove_range_mul_sub_psi hψ x) t
  have hy : y * t - ψ t ≤ psiStar ψ y := by
    rw [psiStar_eq_ciSup hψ y]
    exact le_ciSup (bddAbove_range_mul_sub_psi hψ y) t
  calc
    (a • x + b • y) * t - ψ t
        = (a * x + b * y) * t - (a + b) * ψ t := by
          simp only [smul_eq_mul]
          rw [hab, one_mul]
    _ = a * (x * t - ψ t) + b * (y * t - ψ t) := by ring
    _ ≤ a • psiStar ψ x + b • psiStar ψ y := by
          simp only [smul_eq_mul]
          gcongr

/-- Continuity of `psiStar ψ` on `ℝ`. -/
theorem continuous_psiStar (hψ : IsDissipationPotential p p' c_ψ ψ) :
    Continuous (psiStar ψ) :=
  continuousOn_univ.mp ((convexOn_psiStar hψ).continuousOn isOpen_univ)

/-- Strict convexity of `psiStar ψ` on `ℝ`. -/
theorem strictConvexOn_psiStar (hψ : IsDissipationPotential p p' c_ψ ψ) :
    StrictConvexOn ℝ Set.univ (psiStar ψ) := by
  refine ⟨convex_univ, fun a _ b _ hab θ₁ θ₂ hθ₁ hθ₂ hθ ↦ ?_⟩
  set s : ℝ := θ₁ • a + θ₂ • b
  have hle : psiStar ψ s ≤ θ₁ • psiStar ψ a + θ₂ • psiStar ψ b :=
    (convexOn_psiStar hψ).2 (Set.mem_univ a) (Set.mem_univ b) hθ₁.le hθ₂.le hθ
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨t, hst, _⟩ := exists_maximizer_psiStar hψ s
  have ha_le : a * t - ψ t ≤ psiStar ψ a := by
    rw [psiStar_eq_ciSup hψ a]
    exact le_ciSup (bddAbove_range_mul_sub_psi hψ a) t
  have hb_le : b * t - ψ t ≤ psiStar ψ b := by
    rw [psiStar_eq_ciSup hψ b]
    exact le_ciSup (bddAbove_range_mul_sub_psi hψ b) t
  have hcomb : θ₁ * (a * t - ψ t) + θ₂ * (b * t - ψ t) =
      θ₁ * psiStar ψ a + θ₂ * psiStar ψ b := by
    calc
      θ₁ * (a * t - ψ t) + θ₂ * (b * t - ψ t)
          = (θ₁ * a + θ₂ * b) * t - (θ₁ + θ₂) * ψ t := by ring
      _ = s * t - ψ t := by simp only [s, smul_eq_mul, hθ, one_mul]
      _ = psiStar ψ s := hst.symm
      _ = θ₁ * psiStar ψ a + θ₂ * psiStar ψ b := heq
  have ha_eq : psiStar ψ a = a * t - ψ t := by nlinarith
  have hb_eq : psiStar ψ b = b * t - ψ t := by nlinarith
  have hda : deriv ψ t = a := deriv_eq_of_psiStar_eq hψ ha_eq
  have hdb : deriv ψ t = b := deriv_eq_of_psiStar_eq hψ hb_eq
  exact hab (hda.symm.trans hdb)

/-- Strict positivity of `psiStar ψ s` for all `s ≠ 0`. -/
theorem psiStar_pos_of_ne_zero (hψ : IsDissipationPotential p p' c_ψ ψ) {s : ℝ} (hs : s ≠ 0) :
    0 < psiStar ψ s := by
  have hlt := (strictConvexOn_psiStar hψ).2 (Set.mem_univ 0) (Set.mem_univ s) hs.symm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hnonneg : 0 ≤ psiStar ψ ((1 / 2 : ℝ) • 0 + (1 / 2 : ℝ) • s) := psiStar_nonneg hψ _
  simp only [psiStar_zero hψ, smul_eq_mul, mul_zero, zero_add] at hlt hnonneg
  linarith

/-- Strict increasing monotonicity of `psiStar ψ` on `[0, ∞)`. -/
theorem strictMonoOn_psiStar_Ici (hψ : IsDissipationPotential p p' c_ψ ψ) :
    StrictMonoOn (psiStar ψ) (Set.Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ a from ha) with rfl | ha_pos
  · rw [psiStar_zero hψ]
    exact psiStar_pos_of_ne_zero hψ hab.ne'
  · have hb_pos : 0 < b := ha_pos.trans hab
    set θ : ℝ := a / b
    have hθ0 : 0 < θ := div_pos ha_pos hb_pos
    have hθ1 : θ < 1 := (div_lt_one hb_pos).mpr hab
    have ha_eq : a = (1 - θ) • (0 : ℝ) + θ • b := by
      simp only [θ, smul_eq_mul, mul_zero, zero_add]
      field_simp [hb_pos.ne']
    have hlt := (strictConvexOn_psiStar hψ).2 (Set.mem_univ 0) (Set.mem_univ b) hb_pos.ne
      (sub_pos.mpr hθ1) hθ0 (by ring)
    rw [← ha_eq, psiStar_zero hψ, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hlt
    exact hlt.trans_le (mul_le_of_le_one_left (psiStar_nonneg hψ b) hθ1.le)

end Properties

/-! ### Extended `[0, ∞]` Dissipation Maps -/

/-- Extended dissipation potential `extPsi ψ : [0, ∞] → [0, ∞]`. -/
def extPsi (ψ : ℝ → ℝ) (r : ℝ≥0∞) : ℝ≥0∞ :=
  if r = ∞ then ∞ else ENNReal.ofReal (ψ r.toReal)

/-- Extended conjugate dissipation potential `extPsiStar ψ : [0, ∞] → [0, ∞]`. -/
def extPsiStar (ψ : ℝ → ℝ) (r : ℝ≥0∞) : ℝ≥0∞ :=
  if r = ∞ then ∞ else ENNReal.ofReal (psiStar ψ r.toReal)

/-- Definitional formula for `extPsi`. -/
theorem extPsi_def (ψ : ℝ → ℝ) (r : ℝ≥0∞) :
    extPsi ψ r = if r = ∞ then ∞ else ENNReal.ofReal (ψ r.toReal) := rfl

/-- Definitional formula for `extPsiStar`. -/
theorem extPsiStar_def (ψ : ℝ → ℝ) (r : ℝ≥0∞) :
    extPsiStar ψ r = if r = ∞ then ∞ else ENNReal.ofReal (psiStar ψ r.toReal) := rfl

/-- Value of `extPsi` at `∞`. -/
@[simp, grind =]
theorem extPsi_top (ψ : ℝ → ℝ) : extPsi ψ ∞ = ∞ := by simp [extPsi]

/-- Value of `extPsi` at `ENNReal.ofReal x` for `0 ≤ x`. -/
@[simp, grind =]
theorem extPsi_ofReal {ψ : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    extPsi ψ (ENNReal.ofReal x) = ENNReal.ofReal (ψ x) := by
  simp [extPsi, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx]

/-- Value of `extPsi` at `0`. -/
theorem extPsi_zero {p p' c_ψ : ℝ} {ψ : ℝ → ℝ} (hψ : IsDissipationPotential p p' c_ψ ψ) :
    extPsi ψ 0 = 0 := by
  simp [extPsi, hψ.map_zero]

/-- Value of `extPsiStar` at `∞`. -/
@[simp, grind =]
theorem extPsiStar_top (ψ : ℝ → ℝ) : extPsiStar ψ ∞ = ∞ := by simp [extPsiStar]

/-- Value of `extPsiStar` at `ENNReal.ofReal x` for `0 ≤ x`. -/
@[simp, grind =]
theorem extPsiStar_ofReal {ψ : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    extPsiStar ψ (ENNReal.ofReal x) = ENNReal.ofReal (psiStar ψ x) := by
  simp [extPsiStar, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx]

/-- Value of `extPsiStar` at `0`. -/
theorem extPsiStar_zero {p p' c_ψ : ℝ} {ψ : ℝ → ℝ} (hψ : IsDissipationPotential p p' c_ψ ψ) :
    extPsiStar ψ 0 = 0 := by
  simp [extPsiStar, psiStar_zero hψ]

/-- Continuity of `if r = ∞ then ∞ else ENNReal.ofReal (g r.toReal)` when `g` is continuous and
coercive of order `r > 0`. -/
private lemma continuous_ext_of_rpow {g : ℝ → ℝ} {c q : ℝ} (hg : Continuous g) (hc : 0 < c)
    (hq : 0 < q) (hbound : ∀ t : ℝ, c * |t| ^ q - c⁻¹ ≤ g t) :
    Continuous (fun r : ℝ≥0∞ ↦ if r = ∞ then ∞ else ENNReal.ofReal (g r.toReal)) := by
  rw [continuous_iff_continuousAt]
  intro r
  rcases eq_or_ne r ∞ with rfl | hr
  · rw [ContinuousAt, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      ENNReal.tendsto_nhds_top_iff_nnreal]
    intro b
    have hlim : Tendsto (fun x : ℝ ↦ c * x ^ q - c⁻¹) atTop atTop :=
      ((tendsto_rpow_atTop hq).const_mul_atTop hc).atTop_add tendsto_const_nhds
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually_gt_atTop (b : ℝ))
    set M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hM' : (b : ℝ) < c * M' ^ q - c⁻¹ := hM M' (le_max_left M 1)
    filter_upwards [Ioi_mem_nhds (@ENNReal.ofReal_lt_top M')] with x hx
    rcases eq_or_ne x ∞ with rfl | hx_top
    · simp
    · simp only [hx_top, ↓reduceIte]
      have hx_gt : M' < x.toReal := by
        rw [Set.mem_Ioi, ← ENNReal.ofReal_toReal hx_top,
          ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (by
            rintro rfl
            simp at hx) hx_top)] at hx
        exact hx
      have hgx : (b : ℝ) < g x.toReal := by
        have hpow : M' ^ q ≤ |x.toReal| ^ q :=
          Real.rpow_le_rpow hM'_pos.le (hx_gt.le.trans (le_abs_self _)) hq.le
        have h1 : c * M' ^ q - c⁻¹ ≤ c * |x.toReal| ^ q - c⁻¹ := by gcongr
        exact hM'.trans_le (h1.trans (hbound x.toReal))
      simpa only [ENNReal.ofReal_coe_nnreal] using
        (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_nonneg b |>.trans_lt hgx)).mpr hgx
  · have hcont : ContinuousAt (fun s : ℝ≥0∞ ↦ ENNReal.ofReal (g s.toReal)) r :=
      (ENNReal.continuous_ofReal.comp hg).continuousAt.comp (ENNReal.continuousAt_toReal hr)
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs
    simp only [hs, ↓reduceIte]

/-- Monotonicity of `extPsi ψ` on `[0, ∞]`. -/
theorem monotone_extPsi {p p' c_ψ : ℝ} {ψ : ℝ → ℝ} (hψ : IsDissipationPotential p p' c_ψ ψ) :
    Monotone (extPsi ψ) := by
  intro a b hab
  rcases eq_or_ne b ∞ with rfl | hb
  · simp
  · have ha : a ≠ ∞ := (hab.trans_lt hb.lt_top).ne
    simp only [extPsi, ha, ↓reduceIte, hb]
    exact ENNReal.ofReal_le_ofReal
      (monotoneOn_psi_Ici hψ ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        (ENNReal.toReal_mono hb hab))

/-- Continuity of `extPsi ψ` on `[0, ∞]`. -/
theorem continuous_extPsi {p p' c_ψ : ℝ} {ψ : ℝ → ℝ} (hψ : IsDissipationPotential p p' c_ψ ψ) :
    Continuous (extPsi ψ) :=
  continuous_ext_of_rpow hψ.contDiff.continuous hψ.c_pos (zero_lt_one.trans hψ.one_lt_p)
    (psi_ge_rpow hψ)

/-- Strict monotonicity of `extPsiStar ψ` on `[0, ∞]`. -/
theorem strictMono_extPsiStar {p p' c_ψ : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsDissipationPotential p p' c_ψ ψ) :
    StrictMono (extPsiStar ψ) := by
  intro a b hab
  have ha : a ≠ ∞ := (hab.trans_le le_top).ne
  rcases eq_or_ne b ∞ with rfl | hb
  · simp only [extPsiStar, ha, ↓reduceIte]
    exact ENNReal.ofReal_lt_top
  · simp only [extPsiStar, ha, ↓reduceIte, hb]
    have hlt : psiStar ψ a.toReal < psiStar ψ b.toReal :=
      strictMonoOn_psiStar_Ici hψ ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        (ENNReal.toReal_strict_mono hb hab)
    exact (ENNReal.ofReal_lt_ofReal_iff ((psiStar_nonneg hψ a.toReal).trans_lt hlt)).mpr hlt

/-- Continuity of `extPsiStar ψ` on `[0, ∞]`. -/
theorem continuous_extPsiStar {p p' c_ψ : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsDissipationPotential p p' c_ψ ψ) :
    Continuous (extPsiStar ψ) :=
  continuous_ext_of_rpow (continuous_psiStar hψ) hψ.c_pos (zero_lt_one.trans hψ.one_lt_p')
    (psiStar_ge_rpow hψ)

/-- Unconditional Fenchel–Young inequality on `[0, ∞]`:
`a * b ≤ extPsi ψ a + extPsiStar ψ b`. -/
theorem mul_le_extPsi_add_extPsiStar {p p' c_ψ : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsDissipationPotential p p' c_ψ ψ) (a b : ℝ≥0∞) :
    a * b ≤ extPsi ψ a + extPsiStar ψ b := by
  rcases eq_or_ne a ∞ with rfl | ha
  · rw [extPsi_top, top_add]
    exact le_top
  rcases eq_or_ne b ∞ with rfl | hb
  · rw [extPsiStar_top, add_top]
    exact le_top
  have hfy : a.toReal * b.toReal ≤ ψ a.toReal + psiStar ψ b.toReal :=
    fenchel_young_psi hψ a.toReal b.toReal
  simp only [extPsi, ha, ↓reduceIte, extPsiStar, hb]
  calc
    a * b = ENNReal.ofReal a.toReal * ENNReal.ofReal b.toReal := by
        rw [ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb]
    _ = ENNReal.ofReal (a.toReal * b.toReal) :=
        (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
    _ ≤ ENNReal.ofReal (ψ a.toReal + psiStar ψ b.toReal) := ENNReal.ofReal_le_ofReal hfy
    _ = ENNReal.ofReal (ψ a.toReal) + ENNReal.ofReal (psiStar ψ b.toReal) :=
        ENNReal.ofReal_add (hψ.nonneg _) (psiStar_nonneg hψ _)

/-! ### Reference Power Dissipation Potential -/

/-- Reference `p`-power dissipation potential `ψ(t) = |t| ^ p / p`. -/
def powerDissipation (p : ℝ) (t : ℝ) : ℝ :=
  |t| ^ p / p

/-- Definitional formula for `powerDissipation`. -/
theorem powerDissipation_def (p t : ℝ) : powerDissipation p t = |t| ^ p / p := rfl

/-- `powerDissipation p` is continuously differentiable on `ℝ` for every `p > 1`. -/
theorem contDiff_powerDissipation {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (powerDissipation p) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let g : ℝ → ℝ := fun t ↦ if 0 ≤ t then t ^ (p - 1) else -((-t) ^ (p - 1))
  have hg_deriv : ∀ t : ℝ, HasDerivAt (powerDissipation p) (g t) t := fun t ↦ by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hge : g t = -((-t) ^ (p - 1)) := by simp [g, not_le.mpr hlt]
      rw [hge]
      have hloc : powerDissipation p =ᶠ[𝓝 t] fun u ↦ (-u) ^ p / p := by
        filter_upwards [Iio_mem_nhds hlt] with u hu
        rw [powerDissipation, abs_of_neg hu]
      have hd : HasDerivAt (fun u ↦ (-u) ^ p / p) (-((-t) ^ (p - 1))) t := by
        have hcomp := (Real.hasDerivAt_rpow_const (p := p)
          (Or.inl (neg_pos.mpr hlt).ne')).comp t (hasDerivAt_neg t)
        exact (hcomp.div_const p).congr_deriv (by field_simp [hp0])
      exact hd.congr_of_eventuallyEq hloc
    · have hg0 : g 0 = 0 := by simp [g, Real.zero_rpow hp1.ne']
      rw [hg0, hasDerivAt_iff_tendsto]
      have hlim : Tendsto (fun y : ℝ ↦ |y| ^ (p - 1) / p) (𝓝 0) (𝓝 0) := by
        have h0 : |(0 : ℝ)| ^ (p - 1) / p = 0 := by simp [Real.zero_rpow hp1.ne']
        have ht := ((continuous_abs.rpow_const fun _ ↦ Or.inr hp1.le).div_const p).tendsto 0
        rwa [h0] at ht
      refine squeeze_zero (fun _ ↦ by positivity) (fun y ↦ ?_) hlim
      simp only [sub_zero, smul_zero, Real.norm_eq_abs, powerDissipation, abs_zero,
        Real.zero_rpow (zero_lt_one.trans hp).ne', zero_div]
      rw [abs_div, abs_of_pos (zero_lt_one.trans hp),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) p)]
      by_cases hy : y = 0
      · simp only [hy, abs_zero, inv_zero, Real.zero_rpow (zero_lt_one.trans hp).ne', zero_div,
          mul_zero]
        positivity
      · have hy_pos : 0 < |y| := abs_pos.mpr hy
        have hadd : |y| ^ p = |y| * |y| ^ (p - 1) := by
          conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hy_pos, Real.rpow_one]
        calc
          |y|⁻¹ * (|y| ^ p / p) = |y|⁻¹ * (|y| * |y| ^ (p - 1) / p) := by rw [hadd]
          _ = |y| ^ (p - 1) / p := by field_simp [hy_pos.ne']
          _ ≤ |y| ^ (p - 1) / p := le_rfl
    · have hge : g t = t ^ (p - 1) := by simp [g, hgt.le]
      rw [hge]
      have hloc : powerDissipation p =ᶠ[𝓝 t] fun u ↦ u ^ p / p := by
        filter_upwards [Ioi_mem_nhds hgt] with u hu
        rw [powerDissipation, abs_of_pos hu]
      have hd : HasDerivAt (fun u ↦ u ^ p / p) (t ^ (p - 1)) t := by
        convert (Real.hasDerivAt_rpow_const (p := p) (Or.inl hgt.ne')).div_const p using 1
        field_simp [hp0]
      exact hd.congr_of_eventuallyEq hloc
  have hdiff : Differentiable ℝ (powerDissipation p) := fun t ↦ (hg_deriv t).differentiableAt
  have hderiv_eq : deriv (powerDissipation p) = g := funext fun t ↦ (hg_deriv t).deriv
  have hg_cont : Continuous g := by
    refine Continuous.if_le (continuous_id.rpow_const fun _ ↦ Or.inr hp1.le)
      ((continuous_neg.rpow_const fun _ ↦ Or.inr hp1.le).neg) continuous_const continuous_id
      fun x hx ↦ ?_
    have hx0 : x = 0 := hx.symm
    simp [hx0, Real.zero_rpow hp1.ne']
  exact contDiff_one_iff_deriv.mpr ⟨hdiff, hderiv_eq ▸ hg_cont⟩

/-- Explicit Legendre–Fenchel conjugate of `powerDissipation p`:
`(powerDissipation p)*(s) = |s| ^ p' / p'`. -/
theorem psiStar_powerDissipation {p p' : ℝ} (hp : p.HolderConjugate p') :
    ∀ s : ℝ, psiStar (powerDissipation p) s = |s| ^ p' / p' := fun s ↦ by
  have hfc : fenchelConjReal (powerDissipation p) s = ((|s| ^ p' / p' : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [fenchelConjReal_def]
      refine iSup_le fun t ↦ EReal.coe_le_coe_iff.mpr ?_
      have hy := Real.young_inequality t s hp
      simp only [powerDissipation]
      linarith
    · set t₀ : ℝ := if 0 ≤ s then |s| ^ (p' - 1) else -(|s| ^ (p' - 1))
      have ht₀_abs : |t₀| = |s| ^ (p' - 1) := by
        dsimp [t₀]
        split_ifs <;> simp [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _)]
      have hst₀ : s * t₀ = |s| ^ p' := by
        by_cases hs0 : s = 0
        · simp [hs0, Real.zero_rpow hp.symm.ne_zero]
        · have hs_pos : 0 < |s| := abs_pos.mpr hs0
          have hpow : |s| * |s| ^ (p' - 1) = |s| ^ p' := by
            conv_rhs => rw [show p' = 1 + (p' - 1) by ring, Real.rpow_add hs_pos, Real.rpow_one]
          dsimp [t₀]
          split_ifs with hsign
          · calc
              s * |s| ^ (p' - 1) = |s| * |s| ^ (p' - 1) := by rw [abs_of_nonneg hsign]
              _ = |s| ^ p' := hpow
          · have hneg : s < 0 := not_le.mp hsign
            calc
              s * -(|s| ^ (p' - 1)) = (-s) * |s| ^ (p' - 1) := by ring
              _ = |s| * |s| ^ (p' - 1) := by rw [abs_of_neg hneg]
              _ = |s| ^ p' := hpow
      have hpow_p : |t₀| ^ p = |s| ^ p' := by
        rw [ht₀_abs, ← Real.rpow_mul (abs_nonneg s), hp.symm.sub_one_mul_conj]
      have heval : s * t₀ - powerDissipation p t₀ = |s| ^ p' / p' := by
        rw [powerDissipation, hst₀, hpow_p]
        have hinv : 1 - p⁻¹ = p'⁻¹ := hp.one_sub_inv
        calc
          |s| ^ p' - |s| ^ p' / p = |s| ^ p' * (1 - p⁻¹) := by ring
          _ = |s| ^ p' / p' := by rw [hinv, div_eq_mul_inv]
      have hle := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ)
        (fun t ↦ (powerDissipation p t : EReal)) t₀ s
      simpa only [fenchelConjReal, LinearMap.mul_apply', mul_comm t₀ s, ← EReal.coe_sub,
        heval] using hle
  rw [psiStar, hfc, EReal.toReal_coe]

/-- The reference potential `t ↦ |t| ^ p / p` satisfies `IsDissipationPotential` with constant
`c_ψ = min p⁻¹ p'⁻¹`. -/
theorem isDissipationPotential_powerDissipation {p p' : ℝ} (hp : p.HolderConjugate p') :
    IsDissipationPotential p p' (min p⁻¹ p'⁻¹) (powerDissipation p) := by
  have hc_pos : 0 < min p⁻¹ p'⁻¹ := lt_min hp.inv_pos hp.symm.inv_pos
  have hconv : ConvexOn ℝ Set.univ (powerDissipation p) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hpow_conv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t| ^ p) :=
      ⟨convex_univ, fun u _ v _ c d hc hd hcd ↦
        (Real.rpow_le_rpow (abs_nonneg _)
          (convexOn_univ_norm.2 (Set.mem_univ u) (Set.mem_univ v) hc hd hcd)
          hp.nonneg).trans ((convexOn_rpow hp.lt.le).2 (abs_nonneg u) (abs_nonneg v) hc hd hcd)⟩
    have h := hpow_conv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [powerDissipation, smul_eq_mul] at h ⊢
    calc
      |a * x + b * y| ^ p / p ≤ (a * |x| ^ p + b * |y| ^ p) / p :=
        div_le_div_of_nonneg_right h hp.nonneg
      _ = a * (|x| ^ p / p) + b * (|y| ^ p / p) := by ring
  refine ⟨hp, hc_pos, contDiff_powerDissipation hp.lt, hconv, ?_, ?_, fun t t_star ↦ ?_⟩
  · simp [powerDissipation, Real.zero_rpow hp.ne_zero]
  · intro t
    exact div_nonneg (Real.rpow_nonneg (abs_nonneg t) p) hp.nonneg
  · have hfc :
        fenchelConjReal (powerDissipation p) t_star = ((|t_star| ^ p' / p' : ℝ) : EReal) := by
      have hstar := psiStar_powerDissipation hp t_star
      rw [psiStar] at hstar
      have hne_top : fenchelConjReal (powerDissipation p) t_star ≠ ⊤ := by
        have hle :
            fenchelConjReal (powerDissipation p) t_star ≤ ((|t_star| ^ p' / p' : ℝ) : EReal) := by
          rw [fenchelConjReal_def]
          exact iSup_le fun u ↦ EReal.coe_le_coe_iff.mpr (by
            have hy := Real.young_inequality u t_star hp
            simp only [powerDissipation]
            linarith)
        exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
      have hne_bot : fenchelConjReal (powerDissipation p) t_star ≠ ⊥ := by
        rw [fenchelConjReal]
        exact TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ)
          (f := fun t ↦ (powerDissipation p t : EReal)) (x := 0)
          (EReal.coe_ne_top _) t_star
      rw [← EReal.coe_toReal hne_top hne_bot, hstar]
    rw [hfc, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have h1 : min p⁻¹ p'⁻¹ * |t| ^ p ≤ |t| ^ p / p := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (abs_nonneg t) p)
    have h2 : min p⁻¹ p'⁻¹ * |t_star| ^ p' ≤ |t_star| ^ p' / p' := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Real.rpow_nonneg (abs_nonneg t_star) p')
    have hinv_pos : 0 ≤ (min p⁻¹ p'⁻¹)⁻¹ := (inv_pos.mpr hc_pos).le
    simp only [powerDissipation]
    linarith

/-! ### Weak-`Lᵖ` Compactness, Pairing, and Integral Lower Semicontinuity Helpers -/

/-- `Lʳ(0, T)` space over the open interval `(0, T)` with restricted Lebesgue measure. -/
abbrev LpOpenInterval (r T : ℝ) : Type :=
  MeasureTheory.Lp ℝ (ENNReal.ofReal r) (MeasureTheory.volume.restrict (Set.Ioo 0 T))

/-- Weak sequential compactness for sequences in `Lʳ(μ)` (`1 < r < ∞`) bounded by `C`, preserving
the norm bound `‖f₀‖ ≤ C`. -/
theorem exists_subseq_weak_Lp_norm_le {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {r : ℝ} (hr : 1 < r) [Fact (1 ≤ ENNReal.ofReal r)]
    {f : ℕ → MeasureTheory.Lp ℝ (ENNReal.ofReal r) μ}
    {C : ℝ} (hf : ∀ n, ‖f n‖ ≤ C) :
    ∃ f₀ : MeasureTheory.Lp ℝ (ENNReal.ofReal r) μ, ‖f₀‖ ≤ C ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Filter.Tendsto (fun k ↦ toWeakSpace ℝ _ (f (σ k))) Filter.atTop
        (𝓝 (toWeakSpace ℝ _ f₀)) := by
  have h1 : 1 < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hr)).mpr hr
  have hrefl := MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := ℝ) (μ := μ)
    h1 ENNReal.ofReal_ne_top
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 C)
  obtain ⟨-, ⟨f₀, hf₀, rfl⟩, σ, hσ, hlim⟩ :=
    hseq (fun n ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hf n)))
  exact ⟨f₀, mem_closedBall_zero_iff.mp hf₀, σ, hσ, hlim⟩

/-- Weak sequential compactness for norm-bounded sequences in `Lʳ(μ)` with `1 < r < ∞`. -/
theorem exists_subseq_weak_Lp {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {r : ℝ} (hr : 1 < r) [Fact (1 ≤ ENNReal.ofReal r)]
    {f : ℕ → MeasureTheory.Lp ℝ (ENNReal.ofReal r) μ}
    {C : ℝ} (hf : ∀ n, ‖f n‖ ≤ C) :
    ∃ f₀ : MeasureTheory.Lp ℝ (ENNReal.ofReal r) μ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Filter.Tendsto (fun k ↦ toWeakSpace ℝ _ (f (σ k))) Filter.atTop
        (𝓝 (toWeakSpace ℝ _ f₀)) := by
  obtain ⟨f₀, -, σ, hσ, hlim⟩ := exists_subseq_weak_Lp_norm_le hr hf
  exact ⟨f₀, σ, hσ, hlim⟩

/-- Weak sequential compactness for `Bornology.IsBounded` sequences in `Lʳ(μ)` (`1 < r < ∞`). -/
theorem exists_subseq_weak_Lp_of_isBounded {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {r : ℝ} (hr : 1 < r) [Fact (1 ≤ ENNReal.ofReal r)]
    {f : ℕ → MeasureTheory.Lp ℝ (ENNReal.ofReal r) μ}
    (hf : Bornology.IsBounded (Set.range f)) :
    ∃ f₀ : MeasureTheory.Lp ℝ (ENNReal.ofReal r) μ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Filter.Tendsto (fun k ↦ toWeakSpace ℝ _ (f (σ k))) Filter.atTop
        (𝓝 (toWeakSpace ℝ _ f₀)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hf
  exact exists_subseq_weak_Lp hr fun n ↦ hC _ (mem_range_self n)

/-- Weak sequential closure of nonnegativity in `L^q(μ)` (`1 ≤ q`). -/
theorem nonneg_of_tendsto_weak_Lp {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {f : ℕ → MeasureTheory.Lp ℝ q μ}
    {f₀ : MeasureTheory.Lp ℝ q μ} (hf : ∀ j, 0 ≤ f j)
    (hlim : Filter.Tendsto (fun j ↦ toWeakSpace ℝ _ (f j)) Filter.atTop
      (𝓝 (toWeakSpace ℝ _ f₀))) :
    0 ≤ f₀ := by
  have hclosed : IsClosed (Set.Ici (0 : MeasureTheory.Lp ℝ q μ)) := isClosed_Ici
  have hconv : Convex ℝ (Set.Ici (0 : MeasureTheory.Lp ℝ q μ)) := by
    intro u hu v hv a b ha hb _
    exact add_nonneg (smul_nonneg ha (Set.mem_Ici.mp hu)) (smul_nonneg hb (Set.mem_Ici.mp hv))
  exact (TauCeti.isWeakSeqClosed_iff.mp (hclosed.isWeakSeqClosed_of_convex hconv))
    (fun j ↦ hf j) hlim

/-- Weak lower semicontinuity of extended nonnegative integrals of continuous convex
integrands on `L^q(μ)` (`1 ≤ q`). -/
theorem lintegral_ofReal_le_liminf_of_weak_Lp {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {q : ℝ≥0∞} [Fact (1 ≤ q)] {Φ : ℝ → ℝ}
    (hΦ_cont : Continuous Φ) (hΦ_conv : ConvexOn ℝ Set.univ Φ)
    {f : ℕ → MeasureTheory.Lp ℝ q μ} {f₀ : MeasureTheory.Lp ℝ q μ}
    (hlim : Filter.Tendsto (fun j ↦ toWeakSpace ℝ _ (f j)) Filter.atTop
      (𝓝 (toWeakSpace ℝ _ f₀))) :
    ∫⁻ x, ENNReal.ofReal (Φ (f₀ x)) ∂μ ≤
      Filter.liminf (fun j ↦ ∫⁻ x, ENNReal.ofReal (Φ (f j x)) ∂μ) Filter.atTop := by
  have hlsc := TauCeti.lowerSemicontinuous_lintegral_ofReal_comp_toWeakSpace_symm (F := ℝ)
    (μ := μ) (ν := μ) (p := q) Measure.AbsolutelyContinuous.rfl hΦ_cont hΦ_conv
  let g : WeakSpace ℝ (MeasureTheory.Lp ℝ q μ) → ℝ≥0∞ :=
    fun w ↦ ∫⁻ x, ENNReal.ofReal (Φ ((toWeakSpace ℝ _).symm w x)) ∂μ
  have hcomp : Filter.liminf g (Filter.map (fun j ↦ toWeakSpace ℝ _ (f j)) Filter.atTop) =
      Filter.liminf (fun j ↦ ∫⁻ x, ENNReal.ofReal (Φ (f j x)) ∂μ) Filter.atTop := by
    simp [Filter.liminf, Filter.limsInf, Filter.map_map, Function.comp_def, g]
  simpa only [g, LinearEquiv.symm_apply_apply, hcomp] using
    (hlsc.le_liminf (toWeakSpace ℝ _ f₀)).trans (Filter.liminf_le_liminf_of_le hlim)

/-- Convergence of integral pairings `∫ α_j * g_j dμ → ∫ α₀ * g₀ dμ` when `α_j ⇀ α₀` weakly in
`L^{p'}(μ)` and `g_j → g₀` strongly in `L^p(μ)` for Hölder conjugate `(p, p')`. -/
theorem tendsto_integral_mul_of_weak_of_strong_Lp {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} [MeasureTheory.SigmaFinite μ]
    {p p' : ℝ} (hpp' : p.HolderConjugate p')
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal p')]
    {α_seq : ℕ → MeasureTheory.Lp ℝ (ENNReal.ofReal p') μ}
    {α₀ : MeasureTheory.Lp ℝ (ENNReal.ofReal p') μ}
    {g_seq : ℕ → MeasureTheory.Lp ℝ (ENNReal.ofReal p) μ}
    {g₀ : MeasureTheory.Lp ℝ (ENNReal.ofReal p) μ}
    (hα : Filter.Tendsto (fun j ↦ toWeakSpace ℝ _ (α_seq j)) Filter.atTop
      (𝓝 (toWeakSpace ℝ _ α₀)))
    (hg : Filter.Tendsto g_seq Filter.atTop (𝓝 g₀)) :
    Filter.Tendsto (fun j ↦ ∫ x, α_seq j x * g_seq j x ∂μ) Filter.atTop
      (𝓝 (∫ x, α₀ x * g₀ x ∂μ)) := by
  have hq : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p') := hpp'.ennrealOfReal
  have hq' : (ENNReal.ofReal p').HolderConjugate (ENNReal.ofReal p) := hq.symm
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hα.isBounded_range_of_toWeakSpace
  set C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  have hweak : Filter.Tendsto (fun j ↦ ∫ x, α_seq j x * g₀ x ∂μ) Filter.atTop
      (𝓝 (∫ x, α₀ x * g₀ x ∂μ)) := by
    let Λ : StrongDual ℝ (MeasureTheory.Lp ℝ (ENNReal.ofReal p') μ) :=
      MeasureTheory.Lp.toDual ℝ μ (ENNReal.ofReal p) (ENNReal.ofReal p') g₀
    have hΛ := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hα) Λ
    refine (hΛ.congr' ?_).trans_eq ?_
    · filter_upwards with j
      simp only [Λ, MeasureTheory.Lp.toDual_apply, mul_comm]
    · simp only [Λ, MeasureTheory.Lp.toDual_apply, mul_comm]
  have hdiff_zero : Filter.Tendsto (fun j ↦ ∫ x, α_seq j x * g_seq j x ∂μ -
      ∫ x, α_seq j x * g₀ x ∂μ) Filter.atTop (𝓝 0) := by
    have hnorm : Filter.Tendsto (fun j ↦ C₀ * ‖g_seq j - g₀‖) Filter.atTop (𝓝 (C₀ * 0)) :=
      tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hg)
    rw [mul_zero] at hnorm
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hnorm
    rw [sub_zero]
    have hdual : (MeasureTheory.Lp.toDual ℝ μ (ENNReal.ofReal p') (ENNReal.ofReal p)
        (α_seq j)) (g_seq j - g₀) =
        ∫ x, α_seq j x * g_seq j x ∂μ - ∫ x, α_seq j x * g₀ x ∂μ := by
      rw [map_sub, MeasureTheory.Lp.toDual_apply, MeasureTheory.Lp.toDual_apply]
    rw [← hdual]
    calc
      ‖(MeasureTheory.Lp.toDual ℝ μ (ENNReal.ofReal p') (ENNReal.ofReal p) (α_seq j))
          (g_seq j - g₀)‖
          ≤ ‖MeasureTheory.Lp.toDual ℝ μ (ENNReal.ofReal p') (ENNReal.ofReal p) (α_seq j)‖ *
              ‖g_seq j - g₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖α_seq j‖ * ‖g_seq j - g₀‖ := by rw [LinearIsometry.norm_map]
      _ ≤ C₀ * ‖g_seq j - g₀‖ :=
          mul_le_mul_of_nonneg_right ((hC _ (mem_range_self j)).trans (le_max_left C 0))
            (norm_nonneg _)
  simpa only [sub_add_cancel, zero_add] using hdiff_zero.add hweak

/-- Weak convergence in `L^q(μ)` (`1 ≤ q`) on a finite-measure space implies convergence of set
integrals `∫ x in S, f_j x dμ → ∫ x in S, f₀ x dμ` for every measurable set `S`. -/
theorem tendsto_setIntegral_of_weak_Lp {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {S : Set α} (hS : MeasurableSet S)
    {f : ℕ → MeasureTheory.Lp ℝ q μ} {f₀ : MeasureTheory.Lp ℝ q μ}
    (hlim : Filter.Tendsto (fun j ↦ toWeakSpace ℝ _ (f j)) Filter.atTop
      (𝓝 (toWeakSpace ℝ _ f₀))) :
    Filter.Tendsto (fun j ↦ ∫ x in S, f j x ∂μ) Filter.atTop (𝓝 (∫ x in S, f₀ x ∂μ)) := by
  let q' := q.conjExponent
  have hqq' : q.HolderConjugate q' := inferInstance
  have h1q' : Fact (1 ≤ q') := ⟨hqq'.symm.one_le⟩
  let ind : MeasureTheory.Lp ℝ q' μ :=
    MeasureTheory.indicatorConstLp q' hS (MeasureTheory.measure_ne_top μ S) (1 : ℝ)
  let Λ : StrongDual ℝ (MeasureTheory.Lp ℝ q μ) :=
    (ContinuousLinearMap.apply ℝ ℝ ind).comp
      (MeasureTheory.Lp.toDual ℝ μ q q').toContinuousLinearMap
  have hΛ := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) Λ
  refine (hΛ.congr' ?_).trans_eq ?_
  · filter_upwards with j
    simp only [Λ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      LinearIsometry.coe_toContinuousLinearMap, ind,
      MeasureTheory.Lp.toDual_indicatorConstLp, mul_one]
  · simp only [Λ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      LinearIsometry.coe_toContinuousLinearMap, ind,
      MeasureTheory.Lp.toDual_indicatorConstLp, mul_one]

/-- Interval-integral corollary of weak `Lʳ(0, T)` convergence for `0 ≤ s ≤ t ≤ T`. -/
theorem tendsto_intervalIntegral_of_weak_Lp {r T s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) [Fact (1 ≤ ENNReal.ofReal r)]
    {f : ℕ → LpOpenInterval r T} {f₀ : LpOpenInterval r T}
    (hlim : Filter.Tendsto (fun j ↦ toWeakSpace ℝ _ (f j)) Filter.atTop
      (𝓝 (toWeakSpace ℝ _ f₀))) :
    Filter.Tendsto (fun j ↦ ∫ x in s..t, f j x) Filter.atTop (𝓝 (∫ x in s..t, f₀ x)) := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioo 0 T)
  have heq : ∀ g : LpOpenInterval r T, (∫ x in s..t, g x) = ∫ x in Set.Ioo s t, g x ∂μ := fun g ↦ by
    rw [intervalIntegral.integral_of_le hst, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hsub : Set.Ioo s t ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo hs ht
    simp only [μ, MeasureTheory.Measure.restrict_restrict_of_subset hsub]
  simp_rw [heq]
  exact tendsto_setIntegral_of_weak_Lp measurableSet_Ioo hlim

end Papers.arxiv_2606_14432

end
