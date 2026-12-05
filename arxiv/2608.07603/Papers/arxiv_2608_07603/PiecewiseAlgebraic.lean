module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Yakovlev, "Mathematical
   Billiards", arXiv:2608.07603, https://arxiv.org/abs/2608.07603. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_07603/README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Analysis.Analytic.Inverse

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Analysis.MvPolynomial.Deriv

/-!
# Piecewise Algebraic Smooth Plane Curves

This module formalizes the local algebraic-analytic rigidity result (Lemma 3 of
Grigoriy Yakovlev, *Mathematical Billiards*, `arXiv:2608.07603`) showing that a smooth plane
curve defined piecewise by two irreducible bivariate real polynomials around a junction point
must be defined by scalar-proportional polynomials.

Both the paper's analytic Implicit Function Theorem proof (under non-vanishing gradient
assumptions) and an unconditional Bézout + Leibniz proof requiring no gradient or
non-singularity hypotheses at the junction point are formalized.

## Main declarations

* `Papers.arxiv_2608_07603.exists_bezout_of_irreducible_not_associated`: Bézout identity
  `A * F₁ + B * F₂ = D(X)` with nonzero `D ∈ ℝ[X]` for non-associated irreducible bivariate
  polynomials of positive `Y`-degree.
* `Papers.arxiv_2608_07603.eq_C_mul_of_irreducible_infinite_common_zeros`: two irreducible
  bivariate polynomials over `ℝ` that vanish along `(x, f x)` on an infinite set `S ⊆ ℝ`
  are nonzero scalar multiples of each other.
* `Papers.arxiv_2608_07603.analyticAt_eq_of_iteratedDeriv_eq`: two real-analytic functions
  with identical iterated derivatives at `x₀` agree on a neighborhood of `x₀`.
* `Papers.arxiv_2608_07603.iteratedDeriv_eq_of_eventuallyEq_Iic`,
  `Papers.arxiv_2608_07603.iteratedDeriv_eq_of_eventuallyEq_Ici`,
  `Papers.arxiv_2608_07603.iteratedDeriv_eval_mvPolynomial_zero_of_eventuallyEq_Iic`, and
  `Papers.arxiv_2608_07603.iteratedDeriv_eval_mvPolynomial_zero_of_eventuallyEq_Ici`: one-sided
  coincidence of iterated derivatives for smooth functions and polynomial evaluations.
* `Papers.arxiv_2608_07603.smooth_piecewise_irreducible_graph_eq_smul` and
  `Papers.arxiv_2608_07603.smooth_piecewise_irreducible_curve_eq_smul`: analytic-IFT forms of
  Lemma 3 under non-vanishing gradient assumptions.
* `Papers.arxiv_2608_07603.smooth_piecewise_irreducible_graph_eq_smul_unconditional`,
  `Papers.arxiv_2608_07603.smooth_piecewise_irreducible_param_eq_smul`, and
  `Papers.arxiv_2608_07603.smooth_piecewise_irreducible_curve_eq_smul_unconditional`:
  unconditional forms of Lemma 3 without gradient hypotheses at the junction point.
* `Papers.arxiv_2608_07603.nodal_cubic_singular_origin_counterexample`: the irreducible nodal
  cubic `y^2 - x^2 - x^3` with smooth branch `y = x √(1 + x)` through `(0, 0)` where `∇F(0, 0) = 0`.

## Source correspondence

* `main.tex`, lines 265–298 (Lemma 3).

## Formalization Notes

In the proof of Lemma 3 (`main.tex`, line 273), the opening
coordinate-rotation step assumes that a coordinate transformation makes `∂F₁/∂y` and `∂F₂/∂y`
nonzero at `(x₀, y₀)`. As `nodal_cubic_singular_origin_counterexample` shows, this step tacitly
requires `(x₀, y₀)` to be a non-singular point of `F₁ = 0` and `F₂ = 0`. The statement of Lemma 3
itself holds unconditionally without any non-singularity hypothesis, as proved in
`smooth_piecewise_irreducible_curve_eq_smul_unconditional`.
-/

public section

namespace Papers.arxiv_2608_07603

open Filter Set
open scoped Topology Polynomial

/-! ### Irreducible bivariate polynomials with infinitely many common zeros -/

private lemma evalEval_equivMvPolynomial_symm (F : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    ((Polynomial.Bivariate.equivMvPolynomial ℝ).symm F).evalEval x y =
      MvPolynomial.eval ![x, y] F := by
  let φ₁ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ :=
    (Polynomial.aevalAeval x y).comp (Polynomial.Bivariate.equivMvPolynomial ℝ).symm.toAlgHom
  let φ₂ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ := MvPolynomial.aeval ![x, y]
  have h : φ₁ = φ₂ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [φ₁, φ₂]
    · simp [φ₁, φ₂]
  have hF := congrArg (· F) h
  simpa [φ₁, φ₂, Polynomial.coe_aevalAeval_eq_evalEval] using hF

private lemma finite_roots_real {q : ℝ[X]} (hq : q ≠ 0) : {x : ℝ | q.eval x = 0}.Finite :=
  q.roots.toFinset.finite_toSet.subset fun _ hx ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr hx)

private lemma natDegree_bivariate_pos_of_infinite_zeros {F : MvPolynomial (Fin 2) ℝ}
    (hF : Irreducible F) {S : Set ℝ} (hS : S.Infinite) {f : ℝ → ℝ}
    (hz : ∀ x ∈ S, MvPolynomial.eval ![x, f x] F = 0) :
    0 < ((Polynomial.Bivariate.equivMvPolynomial ℝ).symm F).natDegree := by
  set p := (Polynomial.Bivariate.equivMvPolynomial ℝ).symm F
  refine Nat.pos_of_ne_zero fun hdeg ↦ ?_
  have hp0 : p ≠ 0 := by
    intro hp
    apply hF.ne_zero
    simpa [p] using congrArg (Polynomial.Bivariate.equivMvPolynomial ℝ) hp
  have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hq0 : p.coeff 0 ≠ 0 := by
    intro h0
    apply hp0
    rw [hpC, h0, Polynomial.C_0]
  have hsub : S ⊆ {x : ℝ | (p.coeff 0).eval x = 0} := by
    intro x hx
    have hfx := hz x hx
    rw [← evalEval_equivMvPolynomial_symm F x (f x)] at hfx
    change p.evalEval x (f x) = 0 at hfx
    rwa [hpC, Polynomial.evalEval_C] at hfx
  exact hS ((finite_roots_real hq0).subset hsub)

/-- Two non-associated irreducible bivariate polynomials over `ℝ` with positive `Y`-degree satisfy
a Bézout identity `A * F₁ + B * F₂ = D(X)` for a nonzero univariate polynomial `D ∈ ℝ[X]`. -/
theorem exists_bezout_of_irreducible_not_associated
    {F₁ F₂ : MvPolynomial (Fin 2) ℝ} (hF₁ : Irreducible F₁) (hF₂ : Irreducible F₂)
    (hdeg₁ : 0 < ((Polynomial.Bivariate.equivMvPolynomial ℝ).symm F₁).natDegree)
    (hdeg₂ : 0 < ((Polynomial.Bivariate.equivMvPolynomial ℝ).symm F₂).natDegree)
    (hnot : ¬ ∃ c : ℝ, c ≠ 0 ∧ F₁ = MvPolynomial.C c * F₂) :
    ∃ (A B : MvPolynomial (Fin 2) ℝ) (D : ℝ[X]), D ≠ 0 ∧
      A * F₁ + B * F₂ = Polynomial.Bivariate.equivMvPolynomial ℝ (Polynomial.C D) := by
  set e := (Polynomial.Bivariate.equivMvPolynomial ℝ).symm
  set p₁ : ℝ[X][X] := e F₁
  set p₂ : ℝ[X][X] := e F₂
  have hp₁ : Irreducible p₁ := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hF₁
  have hp₂ : Irreducible p₂ := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hF₂
  have hprim₁ : p₁.IsPrimitive := hp₁.isPrimitive hdeg₁.ne'
  have hprim₂ : p₂.IsPrimitive := hp₂.isPrimitive hdeg₂.ne'
  let φ : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
  set p₁' : (RatFunc ℝ)[X] := p₁.map φ
  set p₂' : (RatFunc ℝ)[X] := p₂.map φ
  have hp₁' : Irreducible p₁' :=
    hprim₁.irreducible_iff_irreducible_map_fraction_map.mp hp₁
  have hp₂' : Irreducible p₂' :=
    hprim₂.irreducible_iff_irreducible_map_fraction_map.mp hp₂
  rcases hp₁'.isCoprime_or_dvd p₂' with hcop | ⟨q, hq⟩
  · obtain ⟨A, B, hAB⟩ := hcop
    obtain ⟨d₁, hd₁, hA'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℝ[X]) A
    obtain ⟨d₂, hd₂, hB'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℝ[X]) B
    set A' := IsLocalization.integerNormalization (nonZeroDivisors ℝ[X]) A
    set B' := IsLocalization.integerNormalization (nonZeroDivisors ℝ[X]) B
    have smul_eq (d : ℝ[X]) (P : (RatFunc ℝ)[X]) :
        d • P = Polynomial.C (φ d) * P := by
      ext n
      simp [Algebra.smul_def, φ]
    change Polynomial.map φ A' = d₁ • A at hA'
    change Polynomial.map φ B' = d₂ • B at hB'
    rw [smul_eq] at hA' hB'
    have hclear : ((Polynomial.C d₂ * A') * p₁ + (Polynomial.C d₁ * B') * p₂).map φ =
        (Polynomial.C (d₁ * d₂)).map φ := by
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, hA', hB']
      change Polynomial.C (φ d₂) * (Polynomial.C (φ d₁) * A) * p₁' +
          Polynomial.C (φ d₁) * (Polynomial.C (φ d₂) * B) * p₂' =
        Polynomial.C (φ (d₁ * d₂))
      calc Polynomial.C (φ d₂) * (Polynomial.C (φ d₁) * A) * p₁' +
            Polynomial.C (φ d₁) * (Polynomial.C (φ d₂) * B) * p₂'
          = Polynomial.C (φ d₁) * Polynomial.C (φ d₂) * (A * p₁' + B * p₂') := by ring
        _ = Polynomial.C (φ d₁) * Polynomial.C (φ d₂) := by rw [hAB, mul_one]
        _ = Polynomial.C (φ (d₁ * d₂)) := by simp [Polynomial.C_mul]
    have hpoly : (Polynomial.C d₂ * A') * p₁ + (Polynomial.C d₁ * B') * p₂ =
        Polynomial.C (d₁ * d₂) :=
      Polynomial.map_injective φ (IsFractionRing.injective ℝ[X] (RatFunc ℝ)) hclear
    have hD0 : d₁ * d₂ ≠ 0 := nonZeroDivisors.ne_zero (Submonoid.mul_mem _ hd₁ hd₂)
    refine ⟨Polynomial.Bivariate.equivMvPolynomial ℝ (Polynomial.C d₂ * A'),
      Polynomial.Bivariate.equivMvPolynomial ℝ (Polynomial.C d₁ * B'), d₁ * d₂, hD0, ?_⟩
    have hF_eq := congrArg (Polynomial.Bivariate.equivMvPolynomial ℝ) hpoly
    simpa [p₁, p₂, e, map_add, map_mul] using hF_eq
  · exfalso
    have hq_unit : IsUnit q :=
      (hp₂'.isUnit_or_isUnit hq).resolve_left hp₁'.not_isUnit
    obtain ⟨uq, rfl⟩ := hq_unit
    have hdvd₁₂ : p₁' ∣ p₂' := ⟨(uq : (RatFunc ℝ)[X]), hq⟩
    have hdvd₂₁ : p₂' ∣ p₁' := ⟨((uq⁻¹ : (RatFunc ℝ)[X]ˣ) : (RatFunc ℝ)[X]), by
      rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩
    have hp₁₂ : p₁ ∣ p₂ :=
      (hprim₁.dvd_iff_fraction_map_dvd_fraction_map (RatFunc ℝ)).mpr hdvd₁₂
    have hp₂₁ : p₂ ∣ p₁ :=
      (hprim₂.dvd_iff_fraction_map_dvd_fraction_map (RatFunc ℝ)).mpr hdvd₂₁
    obtain ⟨u, hu⟩ := (associated_of_dvd_dvd hp₁₂ hp₂₁).symm
    obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.mp u.isUnit
    obtain ⟨c, hc, hcr⟩ := Polynomial.isUnit_iff.mp hr
    have hp_eq : p₁ = Polynomial.C (Polynomial.C c) * p₂ := by
      calc p₁ = p₂ * (u : ℝ[X][X]) := hu.symm
        _ = Polynomial.C (Polynomial.C c) * p₂ := by rw [← hru, ← hcr, mul_comm]
    have hF_eq := congrArg (Polynomial.Bivariate.equivMvPolynomial ℝ) hp_eq
    exact hnot ⟨c, hc.ne_zero, by simpa [p₁, p₂, e, map_mul] using hF_eq⟩

/-- Two irreducible bivariate polynomials over `ℝ` that share infinitely many zeros along the
graph of a function `f : ℝ → ℝ` are nonzero scalar multiples of each other. -/
theorem eq_C_mul_of_irreducible_infinite_common_zeros
    {F₁ F₂ : MvPolynomial (Fin 2) ℝ}
    (hF₁ : Irreducible F₁) (hF₂ : Irreducible F₂)
    {S : Set ℝ} (hS : S.Infinite) {f : ℝ → ℝ}
    (hz₁ : ∀ x ∈ S, MvPolynomial.eval ![x, f x] F₁ = 0)
    (hz₂ : ∀ x ∈ S, MvPolynomial.eval ![x, f x] F₂ = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ F₁ = MvPolynomial.C c * F₂ := by
  by_contra hnot
  obtain ⟨A, B, D, hD0, hbez⟩ := exists_bezout_of_irreducible_not_associated hF₁ hF₂
    (natDegree_bivariate_pos_of_infinite_zeros hF₁ hS hz₁)
    (natDegree_bivariate_pos_of_infinite_zeros hF₂ hS hz₂) hnot
  have hsub : S ⊆ {x : ℝ | D.eval x = 0} := by
    intro x hx
    have hcon := congrArg (MvPolynomial.eval ![x, f x]) hbez
    rw [map_add, map_mul, map_mul, hz₁ x hx, hz₂ x hx, mul_zero, mul_zero, add_zero,
      ← evalEval_equivMvPolynomial_symm, AlgEquiv.symm_apply_apply, Polynomial.evalEval_C] at hcon
    exact hcon.symm
  exact hS ((finite_roots_real hD0).subset hsub)

/-! ### Analytic Taylor-jet uniqueness and one-sided coincidence -/

private lemma continuousAt_iteratedDeriv_of_contDiffAt {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ ⊤ f x₀) (n : ℕ) : ContinuousAt (iteratedDeriv n f) x₀ := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n) ℝ).symm.continuous.continuousAt.comp
    (hf.continuousAt_iteratedFDeriv le_top)

private lemma iteratedDeriv_eq_of_nhdsWithin_Ioo {f g : ℝ → ℝ} {x₀ a b : ℝ} {l : Filter ℝ}
    [l.NeBot] (hl : l ≤ 𝓝 x₀) (hIoo : Set.Ioo a b ∈ l)
    (hf : ContDiffAt ℝ ⊤ f x₀) (hg : ContDiffAt ℝ ⊤ g x₀)
    (hfg : Set.EqOn f g (Set.Ioo a b)) (n : ℕ) :
    iteratedDeriv n f x₀ = iteratedDeriv n g x₀ :=
  tendsto_nhds_unique_of_eventuallyEq
    ((continuousAt_iteratedDeriv_of_contDiffAt hf n).tendsto.mono_left hl)
    ((continuousAt_iteratedDeriv_of_contDiffAt hg n).tendsto.mono_left hl)
    (Filter.eventuallyEq_of_mem hIoo (hfg.iteratedDeriv_of_isOpen isOpen_Ioo n))

/-- Two smooth functions agreeing on a left open neighborhood of `x₀` have equal iterated
derivatives at `x₀`. -/
theorem iteratedDeriv_eq_of_eventuallyEq_nhdsLT {f g : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ ⊤ f x₀) (hg : ContDiffAt ℝ ⊤ g x₀)
    (hfg : f =ᶠ[𝓝[<] x₀] g) (n : ℕ) :
    iteratedDeriv n f x₀ = iteratedDeriv n g x₀ := by
  obtain ⟨u, hu, hIoo⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hfg
  exact iteratedDeriv_eq_of_nhdsWithin_Ioo nhdsWithin_le_nhds (Ioo_mem_nhdsLT hu) hf hg hIoo n

/-- Two smooth functions agreeing on a right open neighborhood of `x₀` have equal iterated
derivatives at `x₀`. -/
theorem iteratedDeriv_eq_of_eventuallyEq_nhdsGT {f g : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ ⊤ f x₀) (hg : ContDiffAt ℝ ⊤ g x₀)
    (hfg : f =ᶠ[𝓝[>] x₀] g) (n : ℕ) :
    iteratedDeriv n f x₀ = iteratedDeriv n g x₀ := by
  obtain ⟨u, hu, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hfg
  exact iteratedDeriv_eq_of_nhdsWithin_Ioo nhdsWithin_le_nhds (Ioo_mem_nhdsGT hu) hf hg hIoo n

/-- Two smooth functions agreeing in `𝓝[≤] x₀` have equal iterated derivatives at `x₀`. -/
theorem iteratedDeriv_eq_of_eventuallyEq_Iic {f g : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ ⊤ f x₀) (hg : ContDiffAt ℝ ⊤ g x₀)
    (hfg : f =ᶠ[𝓝[≤] x₀] g) (n : ℕ) :
    iteratedDeriv n f x₀ = iteratedDeriv n g x₀ :=
  iteratedDeriv_eq_of_eventuallyEq_nhdsLT hf hg
    (hfg.filter_mono (nhdsWithin_mono _ Iio_subset_Iic_self)) n

/-- Two smooth functions agreeing in `𝓝[≥] x₀` have equal iterated derivatives at `x₀`. -/
theorem iteratedDeriv_eq_of_eventuallyEq_Ici {f g : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ ⊤ f x₀) (hg : ContDiffAt ℝ ⊤ g x₀)
    (hfg : f =ᶠ[𝓝[≥] x₀] g) (n : ℕ) :
    iteratedDeriv n f x₀ = iteratedDeriv n g x₀ :=
  iteratedDeriv_eq_of_eventuallyEq_nhdsGT hf hg
    (hfg.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)) n

/-- Two real-analytic functions whose iterated derivatives at `x₀` all coincide agree on a
neighborhood of `x₀`. -/
theorem analyticAt_eq_of_iteratedDeriv_eq {f₁ f₂ : ℝ → ℝ} {x₀ : ℝ}
    (hf₁ : AnalyticAt ℝ f₁ x₀) (hf₂ : AnalyticAt ℝ f₂ x₀)
    (hderiv : ∀ n : ℕ, iteratedDeriv n f₁ x₀ = iteratedDeriv n f₂ x₀) :
    f₁ =ᶠ[𝓝 x₀] f₂ := by
  obtain ⟨r₁, hr₁⟩ := hf₁.hasFPowerSeriesAt
  have hp₂ := hf₂.hasFPowerSeriesAt
  simp_rw [← hderiv] at hp₂
  obtain ⟨r₂, hr₂⟩ := hp₂
  have hr : 0 < min r₁ r₂ := lt_min hr₁.r_pos hr₂.r_pos
  exact Filter.eventuallyEq_of_mem (Metric.eball_mem_nhds x₀ hr)
    ((hr₁.mono hr inf_le_left).unique (hr₂.mono hr inf_le_right))

/-! ### Analyticity, derivatives, and piecewise algebraic curve rigidity -/

/-- Evaluation of a bivariate real polynomial is real-analytic on `ℝ × ℝ`. -/
theorem analyticAt_eval_mvPolynomial_fin_two (F : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    AnalyticAt ℝ (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] F) p := by
  refine AnalyticAt.aeval_mvPolynomial (fun i ↦ ?_) F
  fin_cases i
  · simpa using analyticAt_fst
  · simpa using analyticAt_snd

private lemma hasDerivAt_eval_mvPolynomial_fin_two_comp
    (F : MvPolynomial (Fin 2) ℝ) {u v : ℝ → ℝ} {u' v' t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ MvPolynomial.eval ![u s, v s] F)
      (u' * MvPolynomial.eval ![u t, v t] (MvPolynomial.pderiv 0 F) +
        v' * MvPolynomial.eval ![u t, v t] (MvPolynomial.pderiv 1 F)) t := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq =>
    have hadd := hp.fun_add hq
    simpa only [map_add, mul_add] using hadd.congr_deriv (by ring)
  | mul_X p i hp =>
    rcases i with ⟨_ | _ | n, hi⟩
    · have hi0 : (⟨0, hi⟩ : Fin 2) = 0 := rfl
      rw [hi0]
      have hprod : HasDerivAt (fun s ↦ MvPolynomial.eval ![u s, v s] (p * MvPolynomial.X 0))
          ((u' * MvPolynomial.eval ![u t, v t] (MvPolynomial.pderiv 0 p) +
            v' * MvPolynomial.eval ![u t, v t] (MvPolynomial.pderiv 1 p)) * u t +
            MvPolynomial.eval ![u t, v t] p * u') t := by
        simpa only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero] using hp.fun_mul hu
      refine hprod.congr_deriv ?_
      simp
      ring
    · have hi1 : (⟨1, hi⟩ : Fin 2) = 1 := rfl
      rw [hi1]
      have hprod : HasDerivAt (fun s ↦ MvPolynomial.eval ![u s, v s] (p * MvPolynomial.X 1))
          ((u' * MvPolynomial.eval ![u t, v t] (MvPolynomial.pderiv 0 p) +
            v' * MvPolynomial.eval ![u t, v t] (MvPolynomial.pderiv 1 p)) * v t +
            MvPolynomial.eval ![u t, v t] p * v') t := by
        simpa only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_one,
          Matrix.cons_val_zero] using hp.fun_mul hv
      refine hprod.congr_deriv ?_
      simp
      ring
    · omega

/-- The partial derivative with respect to the second variable of a bivariate real polynomial is
given by `MvPolynomial.pderiv 1`. -/
theorem deriv_eval_mvPolynomial_fin_two_snd (F : MvPolynomial (Fin 2) ℝ) (x₀ y₀ : ℝ) :
    deriv (fun y ↦ MvPolynomial.eval ![x₀, y] F) y₀ =
      MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 F) := by
  have hd := hasDerivAt_eval_mvPolynomial_fin_two_comp F
    (hasDerivAt_const y₀ x₀) (hasDerivAt_id y₀)
  simpa using hd.deriv

private lemma iteratedDeriv_pi_zero (n : ℕ) (x₀ : ℝ) : iteratedDeriv n (0 : ℝ → ℝ) x₀ = 0 := by
  change iteratedDeriv n (fun _ ↦ (0 : ℝ)) x₀ = 0
  cases n <;> simp

private lemma contDiffAt_eval_mvPolynomial_fin_two_comp (F : MvPolynomial (Fin 2) ℝ)
    {x y : ℝ → ℝ} {t₀ : ℝ} (hx : ContDiffAt ℝ ⊤ x t₀) (hy : ContDiffAt ℝ ⊤ y t₀) :
    ContDiffAt ℝ ⊤ (fun t ↦ MvPolynomial.eval ![x t, y t] F) t₀ := by
  change ContDiffAt ℝ ⊤
    ((fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] F) ∘ fun t ↦ (x t, y t)) t₀
  exact (analyticAt_eval_mvPolynomial_fin_two F (x t₀, y t₀)).contDiffAt.comp t₀ (hx.prodMk hy)

/-- If `g` is smooth at `x₀` and `F(x, g x) = 0` in a left neighborhood `𝓝[≤] x₀`, then all
iterated derivatives of `x ↦ F(x, g x)` vanish at `x₀`. -/
theorem iteratedDeriv_eval_mvPolynomial_zero_of_eventuallyEq_Iic
    {x₀ : ℝ} {g : ℝ → ℝ} (hg : ContDiffAt ℝ ⊤ g x₀) (F : MvPolynomial (Fin 2) ℝ)
    (hF : (fun x ↦ MvPolynomial.eval ![x, g x] F) =ᶠ[𝓝[≤] x₀] 0) (n : ℕ) :
    iteratedDeriv n (fun x ↦ MvPolynomial.eval ![x, g x] F) x₀ = 0 :=
  (iteratedDeriv_eq_of_eventuallyEq_Iic
    (contDiffAt_eval_mvPolynomial_fin_two_comp F contDiffAt_id hg) contDiffAt_const hF n).trans
    (iteratedDeriv_pi_zero n x₀)

/-- If `g` is smooth at `x₀` and `F(x, g x) = 0` in a right neighborhood `𝓝[≥] x₀`, then all
iterated derivatives of `x ↦ F(x, g x)` vanish at `x₀`. -/
theorem iteratedDeriv_eval_mvPolynomial_zero_of_eventuallyEq_Ici
    {x₀ : ℝ} {g : ℝ → ℝ} (hg : ContDiffAt ℝ ⊤ g x₀) (F : MvPolynomial (Fin 2) ℝ)
    (hF : (fun x ↦ MvPolynomial.eval ![x, g x] F) =ᶠ[𝓝[≥] x₀] 0) (n : ℕ) :
    iteratedDeriv n (fun x ↦ MvPolynomial.eval ![x, g x] F) x₀ = 0 :=
  (iteratedDeriv_eq_of_eventuallyEq_Ici
    (contDiffAt_eval_mvPolynomial_fin_two_comp F contDiffAt_id hg) contDiffAt_const hF n).trans
    (iteratedDeriv_pi_zero n x₀)

/-- **Piecewise algebraic rigidity (graph form)**: if a smooth graph `y = g x` satisfies
`F₁(x, g x) = 0` to the left of `x₀` and `F₂(x, g x) = 0` to the right of `x₀`, where `F₁, F₂`
are irreducible bivariate polynomials with non-vanishing `y`-partial derivatives at `(x₀, g x₀)`,
then `F₁` is a nonzero scalar multiple of `F₂`. -/
theorem smooth_piecewise_irreducible_graph_eq_smul
    {x₀ y₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ} (hg : ContDiffAt ℝ ⊤ g x₀) (hgy : g x₀ = y₀)
    {F₁ F₂ : MvPolynomial (Fin 2) ℝ} (hF₁ : Irreducible F₁) (hF₂ : Irreducible F₂)
    (hp₁ : MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 F₁) ≠ 0)
    (hp₂ : MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 F₂) ≠ 0)
    (hleft : ∀ x ∈ Set.Ioc (x₀ - δ) x₀, MvPolynomial.eval ![x, g x] F₁ = 0)
    (hright : ∀ x ∈ Set.Ico x₀ (x₀ + δ), MvPolynomial.eval ![x, g x] F₂ = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ F₁ = MvPolynomial.C c * F₂ := by
  let Φ₁ : ℝ × ℝ → ℝ := fun q ↦ MvPolynomial.eval ![q.1, q.2] F₁
  let Φ₂ : ℝ × ℝ → ℝ := fun q ↦ MvPolynomial.eval ![q.1, q.2] F₂
  have hΦ₁_0 : Φ₁ (x₀, y₀) = 0 := by
    simpa [Φ₁, hgy] using hleft x₀ ⟨sub_lt_self x₀ hδ, le_rfl⟩
  have hΦ₂_0 : Φ₂ (x₀, y₀) = 0 := by
    simpa [Φ₂, hgy] using hright x₀ ⟨le_rfl, lt_add_of_pos_right x₀ hδ⟩
  obtain ⟨f₁, hf₁_an, _, hf₁_zero, hf₁_iff⟩ :=
    (analyticAt_eval_mvPolynomial_fin_two F₁ (x₀, y₀)).exists_analyticAt_eventually_eq_zero_iff
      hΦ₁_0 (by simpa [Φ₁, deriv_eval_mvPolynomial_fin_two_snd] using hp₁)
  obtain ⟨f₂, hf₂_an, _, hf₂_zero, hf₂_iff⟩ :=
    (analyticAt_eval_mvPolynomial_fin_two F₂ (x₀, y₀)).exists_analyticAt_eventually_eq_zero_iff
      hΦ₂_0 (by simpa [Φ₂, deriv_eval_mvPolynomial_fin_two_snd] using hp₂)
  have htend : Tendsto (fun x ↦ (x, g x)) (𝓝 x₀) (𝓝 (x₀, y₀)) :=
    hgy ▸ (continuousAt_id.prodMk hg.continuousAt).tendsto
  have hfg₁ : f₁ =ᶠ[𝓝[<] x₀] g := by
    have h1 := (htend.eventually hf₁_iff).filter_mono (nhdsWithin_le_nhds (s := Iio x₀))
    have h2 : ∀ᶠ x in 𝓝[<] x₀, Φ₁ (x, g x) = 0 :=
      eventually_of_mem (Ioo_mem_nhdsLT (sub_lt_self x₀ hδ)) fun x hx ↦
        hleft x (Ioo_subset_Ioc_self hx)
    filter_upwards [h1, h2] with x hx1 hx2 using hx1.mp hx2
  have hfg₂ : f₂ =ᶠ[𝓝[>] x₀] g := by
    have h1 := (htend.eventually hf₂_iff).filter_mono (nhdsWithin_le_nhds (s := Ioi x₀))
    have h2 : ∀ᶠ x in 𝓝[>] x₀, Φ₂ (x, g x) = 0 :=
      eventually_of_mem (Ioo_mem_nhdsGT (lt_add_of_pos_right x₀ hδ)) fun x hx ↦
        hright x (Ioo_subset_Ico_self hx)
    filter_upwards [h1, h2] with x hx1 hx2 using hx1.mp hx2
  have hderiv : ∀ n : ℕ, iteratedDeriv n f₁ x₀ = iteratedDeriv n f₂ x₀ := fun n ↦
    (iteratedDeriv_eq_of_eventuallyEq_nhdsLT hf₁_an.contDiffAt hg hfg₁ n).trans
      (iteratedDeriv_eq_of_eventuallyEq_nhdsGT hf₂_an.contDiffAt hg hfg₂ n).symm
  have hf₁₂ : f₁ =ᶠ[𝓝 x₀] f₂ := analyticAt_eq_of_iteratedDeriv_eq hf₁_an hf₂_an hderiv
  have hboth : ∀ᶠ x in 𝓝 x₀, Φ₁ (x, f₁ x) = 0 ∧ Φ₂ (x, f₁ x) = 0 := by
    filter_upwards [hf₁_zero, hf₂_zero, hf₁₂] with x hx1 hx2 hx12
    exact ⟨hx1, hx12 ▸ hx2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hboth
  have hS : (Set.Ioo (x₀ - ε) (x₀ + ε)).Infinite := Set.Ioo_infinite (by linarith)
  refine eq_C_mul_of_irreducible_infinite_common_zeros hF₁ hF₂ hS (f := f₁) ?_ ?_
  · intro x hx
    exact (hball (by simpa [Real.ball_eq_Ioo] using hx)).1
  · intro x hx
    exact (hball (by simpa [Real.ball_eq_Ioo] using hx)).2

private lemma exists_Ioo_mem_nhds_of_pos_deriv {φ : ℝ → ℝ} {x₀ t₀ d δ : ℝ}
    (hδ : 0 < δ) (hφ_val : φ x₀ = t₀) (hφ_deriv : HasDerivAt φ d x₀) (hd : 0 < d) :
    ∃ ε > 0, (∀ u ∈ Set.Ioo (x₀ - ε) x₀, φ u ∈ Set.Ioo (t₀ - δ) t₀) ∧
      (∀ u ∈ Set.Ioo x₀ (x₀ + ε), φ u ∈ Set.Ioo t₀ (t₀ + δ)) := by
  have hcont : ∀ᶠ u in 𝓝 x₀, φ u ∈ Set.Ioo (t₀ - δ) (t₀ + δ) := by
    refine hφ_deriv.continuousAt.tendsto ?_
    rw [hφ_val]
    exact Ioo_mem_nhds (sub_lt_self t₀ hδ) (lt_add_of_pos_right t₀ hδ)
  have hslope : ∀ᶠ u in 𝓝[≠] x₀, 0 < slope φ x₀ u :=
    hφ_deriv.tendsto_slope (Ioi_mem_nhds hd)
  rw [eventually_nhdsWithin_iff] at hslope
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hcont.and hslope)
  refine ⟨ε, hε, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have hmem : u ∈ Metric.ball x₀ ε := by
      rw [Real.ball_eq_Ioo]
      exact ⟨hu.1, hu.2.trans (lt_add_of_pos_right x₀ hε)⟩
    obtain ⟨hIoo, hsl⟩ := hball hmem
    have hpos : 0 < (u - x₀)⁻¹ * (φ u - t₀) := by
      simpa [slope_def_field, hφ_val, div_eq_inv_mul] using hsl hu.2.ne
    have hlt : φ u < t₀ := by
      have hinv : (u - x₀)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hu.2)
      nlinarith
    exact ⟨hIoo.1, hlt⟩
  · have hmem : u ∈ Metric.ball x₀ ε := by
      rw [Real.ball_eq_Ioo]
      exact ⟨(sub_lt_self x₀ hε).trans hu.1, hu.2⟩
    obtain ⟨hIoo, hsl⟩ := hball hmem
    have hpos : 0 < (u - x₀)⁻¹ * (φ u - t₀) := by
      simpa [slope_def_field, hφ_val, div_eq_inv_mul] using hsl hu.1.ne'
    have hgt : t₀ < φ u := by
      have hinv : 0 < (u - x₀)⁻¹ := inv_pos.mpr (sub_pos.mpr hu.1)
      nlinarith
    exact ⟨hgt, hIoo.2⟩

private lemma exists_smooth_graph_of_pos_deriv_fst
    {t₀ x₀ δ : ℝ} (hδ : 0 < δ) {γ : ℝ → ℝ × ℝ} (hγ : ContDiffAt ℝ ⊤ γ t₀)
    (hx₀ : (γ t₀).1 = x₀) (hx_pos : 0 < deriv (fun t ↦ (γ t).1) t₀) :
    ∃ (ε : ℝ) (g : ℝ → ℝ), 0 < ε ∧ ContDiffAt ℝ ⊤ g x₀ ∧ g x₀ = (γ t₀).2 ∧
      (∀ u ∈ Set.Ioo (x₀ - ε) x₀, ∃ t ∈ Set.Ioo (t₀ - δ) t₀, γ t = (u, g u)) ∧
      (∀ u ∈ Set.Ioo x₀ (x₀ + ε), ∃ t ∈ Set.Ioo t₀ (t₀ + δ), γ t = (u, g u)) := by
  let x : ℝ → ℝ := fun t ↦ (γ t).1
  let y : ℝ → ℝ := fun t ↦ (γ t).2
  have hx_cd : ContDiffAt ℝ ⊤ x t₀ := contDiffAt_fst.comp t₀ hγ
  have hy_cd : ContDiffAt ℝ ⊤ y t₀ := contDiffAt_snd.comp t₀ hγ
  have hx_d : HasDerivAt x (deriv x t₀) t₀ := (hx_cd.differentiableAt (by simp)).hasDerivAt
  have hx_ne : deriv x t₀ ≠ 0 := hx_pos.ne'
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv x t₀) hx_ne)
  have hx_fd : HasFDerivAt x (L : ℝ →L[ℝ] ℝ) t₀ := hx_d.hasFDerivAt_equiv hx_ne
  let φ : ℝ → ℝ := hx_cd.localInverse hx_fd (by simp)
  have hφ_val : φ x₀ = t₀ := hx₀ ▸ hx_cd.localInverse_apply_image hx_fd (by simp)
  have hφ_cd : ContDiffAt ℝ ⊤ φ x₀ := hx₀ ▸ hx_cd.to_localInverse hx_fd (by simp)
  have hφ_right : ∀ᶠ u in 𝓝 x₀, x (φ u) = u :=
    hx₀ ▸ (hx_cd.hasStrictFDerivAt hx_fd (by simp)).eventually_right_inverse
  have hφ_sfd : HasStrictFDerivAt φ (L.symm : ℝ →L[ℝ] ℝ) x₀ :=
    hx₀ ▸ (hx_cd.hasStrictFDerivAt hx_fd (by simp)).to_localInverse
  have hφ_d : HasDerivAt φ (deriv x t₀)⁻¹ x₀ := by
    simpa [L, ContinuousLinearEquiv.unitsEquivAut_apply_symm] using hφ_sfd.hasFDerivAt.hasDerivAt
  obtain ⟨ε₁, hε₁, hφ_lt, hφ_gt⟩ :=
    exists_Ioo_mem_nhds_of_pos_deriv hδ hφ_val hφ_d (inv_pos.mpr hx_pos)
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.mem_nhds_iff.mp hφ_right
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  let g : ℝ → ℝ := fun u ↦ y (φ u)
  have hg_cd : ContDiffAt ℝ ⊤ g x₀ := by
    have hy_cd' := hy_cd
    rw [← hφ_val] at hy_cd'
    exact hy_cd'.comp x₀ hφ_cd
  have hxφ : ∀ u ∈ Set.Ioo (x₀ - min ε₁ ε₂) (x₀ + min ε₁ ε₂), x (φ u) = u := by
    intro u hu
    apply hball
    rw [Real.ball_eq_Ioo]
    exact ⟨(sub_le_sub_left (min_le_right ε₁ ε₂) x₀).trans_lt hu.1,
      hu.2.trans_le (add_le_add_right (min_le_right ε₁ ε₂) x₀)⟩
  refine ⟨min ε₁ ε₂, g, hε, hg_cd, by simp [g, y, hφ_val], fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have hu₁ : u ∈ Set.Ioo (x₀ - ε₁) x₀ :=
      ⟨(sub_le_sub_left (min_le_left ε₁ ε₂) x₀).trans_lt hu.1, hu.2⟩
    have hu_ball : u ∈ Set.Ioo (x₀ - min ε₁ ε₂) (x₀ + min ε₁ ε₂) :=
      ⟨hu.1, hu.2.trans (lt_add_of_pos_right x₀ hε)⟩
    exact ⟨φ u, hφ_lt u hu₁, Prod.ext (hxφ u hu_ball) rfl⟩
  · have hu₁ : u ∈ Set.Ioo x₀ (x₀ + ε₁) :=
      ⟨hu.1, hu.2.trans_le (add_le_add_right (min_le_left ε₁ ε₂) x₀)⟩
    have hu_ball : u ∈ Set.Ioo (x₀ - min ε₁ ε₂) (x₀ + min ε₁ ε₂) :=
      ⟨(sub_lt_self x₀ hε).trans hu.1, hu.2⟩
    exact ⟨φ u, hφ_gt u hu₁, Prod.ext (hxφ u hu_ball) rfl⟩

private lemma deriv_snd_ne_zero_of_deriv_fst_eq_zero {γ : ℝ → ℝ × ℝ} {t₀ : ℝ}
    (hγ : ContDiffAt ℝ ⊤ γ t₀) (hγ' : deriv γ t₀ ≠ 0) (hx' : deriv (fun t ↦ (γ t).1) t₀ = 0) :
    deriv (fun t ↦ (γ t).2) t₀ ≠ 0 := by
  have hx_d : HasDerivAt (fun t ↦ (γ t).1) (deriv (fun t ↦ (γ t).1) t₀) t₀ :=
    ((contDiffAt_fst.comp t₀ hγ).differentiableAt (by simp)).hasDerivAt
  have hy_d : HasDerivAt (fun t ↦ (γ t).2) (deriv (fun t ↦ (γ t).2) t₀) t₀ :=
    ((contDiffAt_snd.comp t₀ hγ).differentiableAt (by simp)).hasDerivAt
  have hγ_d : deriv γ t₀ = (deriv (fun t ↦ (γ t).1) t₀, deriv (fun t ↦ (γ t).2) t₀) := by
    simpa using (hx_d.hasFDerivAt.prodMk hy_d.hasFDerivAt).hasDerivAt.deriv
  intro hy0
  apply hγ'
  rw [hγ_d, hx', hy0]
  rfl

private lemma eval_rename_swap (F : MvPolynomial (Fin 2) ℝ) (a b : ℝ) :
    MvPolynomial.eval ![a, b] (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) F) =
      MvPolynomial.eval ![b, a] F := by
  rw [MvPolynomial.eval_rename]
  exact congrArg (fun v ↦ MvPolynomial.eval v F) (funext fun i ↦ by fin_cases i <;> simp)

private lemma eq_C_mul_of_renameEquiv_swap_eq {F₁ F₂ : MvPolynomial (Fin 2) ℝ} {c : ℝ}
    (h : MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1) F₁ =
      MvPolynomial.C c * MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1) F₂) :
    F₁ = MvPolynomial.C c * F₂ := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let e := MvPolynomial.renameEquiv ℝ σ
  have hback := congrArg e.symm h
  rw [map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hback
  have hC : e.symm (MvPolynomial.C c) = MvPolynomial.C c := by
    change MvPolynomial.rename σ.symm (MvPolynomial.C c) = MvPolynomial.C c
    exact MvPolynomial.rename_C σ.symm c
  rwa [hC] at hback

private lemma reverse_curve_contDiffAt_and_pos_deriv_fst {γ : ℝ → ℝ × ℝ} {t₀ : ℝ}
    (hγ : ContDiffAt ℝ ⊤ γ t₀) (hx_neg : deriv (fun t ↦ (γ t).1) t₀ < 0) :
    ContDiffAt ℝ ⊤ (fun t ↦ γ (2 * t₀ - t)) t₀ ∧
      0 < deriv (fun t ↦ (γ (2 * t₀ - t)).1) t₀ := by
  have ht₀ : 2 * t₀ - t₀ = t₀ := by ring
  have hγ'_cd : ContDiffAt ℝ ⊤ (fun t ↦ γ (2 * t₀ - t)) t₀ := by
    have hsub_cd : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ 2 * t₀ - t) t₀ := by fun_prop
    have hγ' := hγ
    rw [← ht₀] at hγ'
    exact hγ'.comp t₀ hsub_cd
  have hx_d : HasDerivAt (fun t ↦ (γ t).1) (deriv (fun t ↦ (γ t).1) t₀) t₀ :=
    ((contDiffAt_fst.comp t₀ hγ).differentiableAt (by simp)).hasDerivAt
  have hx'_d : HasDerivAt (fun t ↦ (γ (2 * t₀ - t)).1) (-deriv (fun t ↦ (γ t).1) t₀) t₀ := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 2 * t₀ - t) (-1) t₀ := by
      simpa using (hasDerivAt_const t₀ (2 * t₀)).fun_sub (hasDerivAt_id t₀)
    change HasDerivAt ((fun t ↦ (γ t).1) ∘ fun t ↦ 2 * t₀ - t)
      (-deriv (fun t ↦ (γ t).1) t₀) t₀
    rw [← ht₀] at hx_d
    simpa [ht₀] using hx_d.comp t₀ hsub
  exact ⟨hγ'_cd, by rw [hx'_d.deriv]; exact neg_pos.mpr hx_neg⟩

private lemma pderiv_one_ne_zero_of_deriv_zero {x y : ℝ → ℝ} {t₀ x₀ y₀ : ℝ}
    (hx_cd : ContDiffAt ℝ ⊤ x t₀) (hy_cd : ContDiffAt ℝ ⊤ y t₀)
    (hx₀ : x t₀ = x₀) (hy₀ : y t₀ = y₀) (hx' : deriv x t₀ ≠ 0)
    {F : MvPolynomial (Fin 2) ℝ}
    (hgrad : MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 0 F) ≠ 0 ∨
      MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 F) ≠ 0)
    (hd0 : deriv (fun t ↦ MvPolynomial.eval ![x t, y t] F) t₀ = 0) :
    MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 F) ≠ 0 := by
  have hx_d := (hx_cd.differentiableAt (by simp)).hasDerivAt
  have hy_d := (hy_cd.differentiableAt (by simp)).hasDerivAt
  have hη := hasDerivAt_eval_mvPolynomial_fin_two_comp F hx_d hy_d
  rw [hx₀, hy₀] at hη
  have heq : deriv x t₀ * MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 0 F) +
      deriv y t₀ * MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 F) = 0 := by
    rw [← hη.deriv, hd0]
  intro hp1
  rw [hp1, mul_zero, add_zero, mul_eq_zero] at heq
  exact (hgrad.resolve_right (not_not.mpr hp1)) (heq.resolve_left hx')

private lemma curve_eq_smul_of_pos_deriv_fst
    {t₀ x₀ y₀ δ : ℝ} (hδ : 0 < δ) {γ : ℝ → ℝ × ℝ} (hγ : ContDiffAt ℝ ⊤ γ t₀)
    (hγ₀ : γ t₀ = (x₀, y₀)) (hx_pos : 0 < deriv (fun t ↦ (γ t).1) t₀)
    {F₁ F₂ : MvPolynomial (Fin 2) ℝ} (hF₁ : Irreducible F₁) (hF₂ : Irreducible F₂)
    (hgrad₁ : MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 0 F₁) ≠ 0 ∨
      MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 F₁) ≠ 0)
    (hgrad₂ : MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 0 F₂) ≠ 0 ∨
      MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 F₂) ≠ 0)
    (hleft : ∀ t ∈ Set.Ioo (t₀ - δ) t₀, MvPolynomial.eval ![(γ t).1, (γ t).2] F₁ = 0)
    (hright : ∀ t ∈ Set.Ioo t₀ (t₀ + δ), MvPolynomial.eval ![(γ t).1, (γ t).2] F₂ = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ F₁ = MvPolynomial.C c * F₂ := by
  let x : ℝ → ℝ := fun t ↦ (γ t).1
  let y : ℝ → ℝ := fun t ↦ (γ t).2
  have hx₀ : x t₀ = x₀ := congrArg Prod.fst hγ₀
  have hy₀ : y t₀ = y₀ := congrArg Prod.snd hγ₀
  have hx_cd : ContDiffAt ℝ ⊤ x t₀ := contDiffAt_fst.comp t₀ hγ
  have hy_cd : ContDiffAt ℝ ⊤ y t₀ := contDiffAt_snd.comp t₀ hγ
  obtain ⟨ε, g, hε, hg_cd, hg₀', hlt, hgt⟩ :=
    exists_smooth_graph_of_pos_deriv_fst hδ hγ hx₀ hx_pos
  have hg₀ : g x₀ = y₀ := hg₀'.trans hy₀
  have hη₁_cd := contDiffAt_eval_mvPolynomial_fin_two_comp F₁ hx_cd hy_cd
  have hη₂_cd := contDiffAt_eval_mvPolynomial_fin_two_comp F₂ hx_cd hy_cd
  have hleft_nhds : (fun t ↦ MvPolynomial.eval ![x t, y t] F₁) =ᶠ[𝓝[<] t₀] 0 :=
    eventually_of_mem (Ioo_mem_nhdsLT (sub_lt_self t₀ hδ)) hleft
  have hright_nhds : (fun t ↦ MvPolynomial.eval ![x t, y t] F₂) =ᶠ[𝓝[>] t₀] 0 :=
    eventually_of_mem (Ioo_mem_nhdsGT (lt_add_of_pos_right t₀ hδ)) hright
  have hF₁_0 : MvPolynomial.eval ![x₀, y₀] F₁ = 0 := by
    rw [← hx₀, ← hy₀]
    exact tendsto_nhds_unique_of_eventuallyEq
      (hη₁_cd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hleft_nhds
  have hF₂_0 : MvPolynomial.eval ![x₀, y₀] F₂ = 0 := by
    rw [← hx₀, ← hy₀]
    exact tendsto_nhds_unique_of_eventuallyEq
      (hη₂_cd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hright_nhds
  have hd₁0 : deriv (fun t ↦ MvPolynomial.eval ![x t, y t] F₁) t₀ = 0 := by
    simpa [iteratedDeriv_one] using
      iteratedDeriv_eq_of_eventuallyEq_nhdsLT hη₁_cd contDiffAt_const hleft_nhds 1
  have hd₂0 : deriv (fun t ↦ MvPolynomial.eval ![x t, y t] F₂) t₀ = 0 := by
    simpa [iteratedDeriv_one] using
      iteratedDeriv_eq_of_eventuallyEq_nhdsGT hη₂_cd contDiffAt_const hright_nhds 1
  have hp₁ := pderiv_one_ne_zero_of_deriv_zero hx_cd hy_cd hx₀ hy₀ hx_pos.ne' hgrad₁ hd₁0
  have hp₂ := pderiv_one_ne_zero_of_deriv_zero hx_cd hy_cd hx₀ hy₀ hx_pos.ne' hgrad₂ hd₂0
  have hleft_g : ∀ u ∈ Set.Ioc (x₀ - ε) x₀, MvPolynomial.eval ![u, g u] F₁ = 0 := by
    intro u hu
    rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
    · simpa [hg₀] using hF₁_0
    · obtain ⟨t, ht, hγt⟩ := hlt u ⟨hu.1, hu_lt⟩
      simpa [hγt] using hleft t ht
  have hright_g : ∀ u ∈ Set.Ico x₀ (x₀ + ε), MvPolynomial.eval ![u, g u] F₂ = 0 := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu_gt
    · simpa [hg₀] using hF₂_0
    · obtain ⟨t, ht, hγt⟩ := hgt u ⟨hu_gt, hu.2⟩
      simpa [hγt] using hright t ht
  exact smooth_piecewise_irreducible_graph_eq_smul hε hg_cd hg₀ hF₁ hF₂ hp₁ hp₂
    hleft_g hright_g

private lemma curve_eq_smul_of_deriv_fst_ne_zero
    {t₀ x₀ y₀ δ : ℝ} (hδ : 0 < δ) {γ : ℝ → ℝ × ℝ} (hγ : ContDiffAt ℝ ⊤ γ t₀)
    (hγ₀ : γ t₀ = (x₀, y₀)) (hx' : deriv (fun t ↦ (γ t).1) t₀ ≠ 0)
    {F₁ F₂ : MvPolynomial (Fin 2) ℝ} (hF₁ : Irreducible F₁) (hF₂ : Irreducible F₂)
    (hgrad₁ : MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 0 F₁) ≠ 0 ∨
      MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 F₁) ≠ 0)
    (hgrad₂ : MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 0 F₂) ≠ 0 ∨
      MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 F₂) ≠ 0)
    (hleft : ∀ t ∈ Set.Ioo (t₀ - δ) t₀, MvPolynomial.eval ![(γ t).1, (γ t).2] F₁ = 0)
    (hright : ∀ t ∈ Set.Ioo t₀ (t₀ + δ), MvPolynomial.eval ![(γ t).1, (γ t).2] F₂ = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ F₁ = MvPolynomial.C c * F₂ := by
  rcases lt_or_gt_of_ne hx' with hx_neg | hx_pos
  · obtain ⟨hγ'_cd, hx'_pos⟩ := reverse_curve_contDiffAt_and_pos_deriv_fst hγ hx_neg
    have hγ'₀ : γ (2 * t₀ - t₀) = (x₀, y₀) := by rw [show 2 * t₀ - t₀ = t₀ by ring, hγ₀]
    obtain ⟨c, hc, hF₂₁⟩ := curve_eq_smul_of_pos_deriv_fst hδ hγ'_cd hγ'₀ hx'_pos hF₂ hF₁
      hgrad₂ hgrad₁
      (fun t ht ↦ hright (2 * t₀ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (fun t ht ↦ hleft (2 * t₀ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
    rw [hF₂₁, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  · exact curve_eq_smul_of_pos_deriv_fst hδ hγ hγ₀ hx_pos hF₁ hF₂ hgrad₁ hgrad₂ hleft hright

/-- **Piecewise algebraic rigidity (coordinate-rotated regular curve form)**: if a smooth regular
curve `γ : ℝ → ℝ × ℝ` crosses `x = x₀` at `t = t₀` and satisfies `F₁(γ t) = 0` for `x ≤ x₀` and
`F₂(γ t) = 0` for `x ≥ x₀`, where `F₁, F₂` are irreducible bivariate polynomials with non-vanishing
gradients at `γ t₀ = (x₀, y₀)`, then `F₁` is a nonzero scalar multiple of `F₂`. -/
theorem smooth_piecewise_irreducible_curve_eq_smul
    {t₀ x₀ y₀ δ : ℝ} (hδ : 0 < δ) {γ : ℝ → ℝ × ℝ} (hγ : ContDiffAt ℝ ⊤ γ t₀)
    (hγ' : deriv γ t₀ ≠ 0) (hγ₀ : γ t₀ = (x₀, y₀))
    (h_lt : ∀ t ∈ Set.Ioo (t₀ - δ) t₀, (γ t).1 < x₀)
    (h_gt : ∀ t ∈ Set.Ioo t₀ (t₀ + δ), x₀ < (γ t).1)
    {F₁ F₂ : MvPolynomial (Fin 2) ℝ} (hF₁ : Irreducible F₁) (hF₂ : Irreducible F₂)
    (hgrad₁ : MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 0 F₁) ≠ 0 ∨
      MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 F₁) ≠ 0)
    (hgrad₂ : MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 0 F₂) ≠ 0 ∨
      MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 F₂) ≠ 0)
    (hcurve : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      ((γ t).1 ≤ x₀ → MvPolynomial.eval ![(γ t).1, (γ t).2] F₁ = 0) ∧
      (x₀ ≤ (γ t).1 → MvPolynomial.eval ![(γ t).1, (γ t).2] F₂ = 0)) :
    ∃ c : ℝ, c ≠ 0 ∧ F₁ = MvPolynomial.C c * F₂ := by
  have hleft : ∀ t ∈ Set.Ioo (t₀ - δ) t₀, MvPolynomial.eval ![(γ t).1, (γ t).2] F₁ = 0 :=
    fun t ht ↦ (hcurve t ⟨ht.1, ht.2.trans (lt_add_of_pos_right t₀ hδ)⟩).1 (h_lt t ht).le
  have hright : ∀ t ∈ Set.Ioo t₀ (t₀ + δ), MvPolynomial.eval ![(γ t).1, (γ t).2] F₂ = 0 :=
    fun t ht ↦ (hcurve t ⟨(sub_lt_self t₀ hδ).trans ht.1, ht.2⟩).2 (h_gt t ht).le
  by_cases hx' : deriv (fun t ↦ (γ t).1) t₀ = 0
  · have hy' := deriv_snd_ne_zero_of_deriv_fst_eq_zero hγ hγ' hx'
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let e : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.renameEquiv ℝ σ
    let γ' : ℝ → ℝ × ℝ := Prod.swap ∘ γ
    have hγ'_cd : ContDiffAt ℝ ⊤ γ' t₀ :=
      (contDiffAt_snd.comp t₀ hγ).prodMk (contDiffAt_fst.comp t₀ hγ)
    have hγ'₀ : γ' t₀ = (y₀, x₀) := by simp [γ', hγ₀]
    have hF₁' : Irreducible (e F₁) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hF₁
    have hF₂' : Irreducible (e F₂) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hF₂
    have hpderiv_swap_0 (F : MvPolynomial (Fin 2) ℝ) :
        MvPolynomial.pderiv 0 (e F) = e (MvPolynomial.pderiv 1 F) := by
      simpa [e, σ] using MvPolynomial.pderiv_rename σ.injective 1 F
    have hpderiv_swap_1 (F : MvPolynomial (Fin 2) ℝ) :
        MvPolynomial.pderiv 1 (e F) = e (MvPolynomial.pderiv 0 F) := by
      simpa [e, σ] using MvPolynomial.pderiv_rename σ.injective 0 F
    have hgrad₁' : MvPolynomial.eval ![y₀, x₀] (MvPolynomial.pderiv 0 (e F₁)) ≠ 0 ∨
        MvPolynomial.eval ![y₀, x₀] (MvPolynomial.pderiv 1 (e F₁)) ≠ 0 := by
      rw [hpderiv_swap_0, hpderiv_swap_1]
      simpa [e, σ, eval_rename_swap] using hgrad₁.symm
    have hgrad₂' : MvPolynomial.eval ![y₀, x₀] (MvPolynomial.pderiv 0 (e F₂)) ≠ 0 ∨
        MvPolynomial.eval ![y₀, x₀] (MvPolynomial.pderiv 1 (e F₂)) ≠ 0 := by
      rw [hpderiv_swap_0, hpderiv_swap_1]
      simpa [e, σ, eval_rename_swap] using hgrad₂.symm
    obtain ⟨c, hc, hc_eq⟩ := curve_eq_smul_of_deriv_fst_ne_zero hδ hγ'_cd hγ'₀ hy'
      hF₁' hF₂' hgrad₁' hgrad₂'
      (fun t ht ↦ by simpa [γ', e, σ, eval_rename_swap] using hleft t ht)
      (fun t ht ↦ by simpa [γ', e, σ, eval_rename_swap] using hright t ht)
    exact ⟨c, hc, eq_C_mul_of_renameEquiv_swap_eq hc_eq⟩
  · exact curve_eq_smul_of_deriv_fst_ne_zero hδ hγ hγ₀ hx' hF₁ hF₂ hgrad₁ hgrad₂ hleft hright

/-! ### Unconditional Lemma 3 without gradient hypotheses (Bézout + Leibniz) -/

/-- **Unconditional piecewise algebraic rigidity (graph form)**: if a smooth graph `y = g x`
satisfies `F₁(x, g x) = 0` on `(x₀ - δ, x₀)` and `F₂(x, g x) = 0` on `(x₀, x₀ + δ)`, where
`F₁, F₂` are irreducible bivariate real polynomials, then `F₁` is a nonzero scalar multiple of
`F₂`. No gradient or non-singularity hypothesis is required at `(x₀, g x₀)`. -/
theorem smooth_piecewise_irreducible_graph_eq_smul_unconditional
    {x₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ} (hg : ContDiffAt ℝ ⊤ g x₀)
    {F₁ F₂ : MvPolynomial (Fin 2) ℝ} (hF₁ : Irreducible F₁) (hF₂ : Irreducible F₂)
    (hleft : ∀ x ∈ Set.Ioo (x₀ - δ) x₀, MvPolynomial.eval ![x, g x] F₁ = 0)
    (hright : ∀ x ∈ Set.Ioo x₀ (x₀ + δ), MvPolynomial.eval ![x, g x] F₂ = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ F₁ = MvPolynomial.C c * F₂ := by
  by_contra hnot
  obtain ⟨A, B, D, hD0, hbez⟩ := exists_bezout_of_irreducible_not_associated hF₁ hF₂
    (natDegree_bivariate_pos_of_infinite_zeros hF₁ (Set.Ioo_infinite (sub_lt_self x₀ hδ)) hleft)
    (natDegree_bivariate_pos_of_infinite_zeros hF₂
      (Set.Ioo_infinite (lt_add_of_pos_right x₀ hδ)) hright) hnot
  let ev (P : MvPolynomial (Fin 2) ℝ) : ℝ → ℝ := fun x ↦ MvPolynomial.eval ![x, g x] P
  have hcd (P : MvPolynomial (Fin 2) ℝ) : ContDiffAt ℝ ⊤ (ev P) x₀ :=
    contDiffAt_eval_mvPolynomial_fin_two_comp P contDiffAt_id hg
  have hf₁_zero (n : ℕ) : iteratedDeriv n (ev F₁) x₀ = 0 :=
    (iteratedDeriv_eq_of_eventuallyEq_nhdsLT (hcd F₁) contDiffAt_const
      (eventually_of_mem (Ioo_mem_nhdsLT (sub_lt_self x₀ hδ)) hleft) n).trans
      (iteratedDeriv_pi_zero n x₀)
  have hf₂_zero (n : ℕ) : iteratedDeriv n (ev F₂) x₀ = 0 :=
    (iteratedDeriv_eq_of_eventuallyEq_nhdsGT (hcd F₂) contDiffAt_const
      (eventually_of_mem (Ioo_mem_nhdsGT (lt_add_of_pos_right x₀ hδ)) hright) n).trans
      (iteratedDeriv_pi_zero n x₀)
  have hD_eq : (fun x ↦ D.eval x) = fun x ↦ ev A x * ev F₁ x + ev B x * ev F₂ x := by
    funext x
    have hcon := congrArg (MvPolynomial.eval ![x, g x]) hbez
    rw [map_add, map_mul, map_mul] at hcon
    have hrhs : MvPolynomial.eval ![x, g x]
        (Polynomial.Bivariate.equivMvPolynomial ℝ (Polynomial.C D)) = D.eval x := by
      rw [← evalEval_equivMvPolynomial_symm, AlgEquiv.symm_apply_apply, Polynomial.evalEval_C]
    exact (hrhs ▸ hcon).symm
  have hD_deriv (n : ℕ) : iteratedDeriv n (fun x ↦ D.eval x) x₀ = 0 := by
    rw [hD_eq, iteratedDeriv_fun_add (((hcd A).mul (hcd F₁)).of_le le_top)
      (((hcd B).mul (hcd F₂)).of_le le_top),
      iteratedDeriv_fun_mul ((hcd A).of_le le_top) ((hcd F₁).of_le le_top),
      iteratedDeriv_fun_mul ((hcd B).of_le le_top) ((hcd F₂).of_le le_top)]
    simp [hf₁_zero, hf₂_zero]
  have hD_ev : (fun x ↦ D.eval x) =ᶠ[𝓝 x₀] 0 :=
    analyticAt_eq_of_iteratedDeriv_eq (AnalyticOnNhd.eval_polynomial D x₀ (Set.mem_univ x₀))
      analyticAt_const fun n ↦ (hD_deriv n).trans (iteratedDeriv_pi_zero n x₀).symm
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hD_ev
  exact (Set.Ioo_infinite (by linarith : x₀ - ε < x₀ + ε))
    ((finite_roots_real hD0).subset fun x hx ↦ hball (by simpa [Real.ball_eq_Ioo] using hx))

private lemma param_eq_smul_of_deriv_fst_ne_zero
    {t₀ δ : ℝ} (hδ : 0 < δ) {γ : ℝ → ℝ × ℝ} (hγ : ContDiffAt ℝ ⊤ γ t₀)
    (hx' : deriv (fun t ↦ (γ t).1) t₀ ≠ 0)
    {F₁ F₂ : MvPolynomial (Fin 2) ℝ} (hF₁ : Irreducible F₁) (hF₂ : Irreducible F₂)
    (hleft : ∀ t ∈ Set.Ioo (t₀ - δ) t₀, MvPolynomial.eval ![(γ t).1, (γ t).2] F₁ = 0)
    (hright : ∀ t ∈ Set.Ioo t₀ (t₀ + δ), MvPolynomial.eval ![(γ t).1, (γ t).2] F₂ = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ F₁ = MvPolynomial.C c * F₂ := by
  have of_pos {γ : ℝ → ℝ × ℝ} (hγ : ContDiffAt ℝ ⊤ γ t₀) (hx_pos : 0 < deriv (fun t ↦ (γ t).1) t₀)
      {F₁ F₂ : MvPolynomial (Fin 2) ℝ} (hF₁ : Irreducible F₁) (hF₂ : Irreducible F₂)
      (hl : ∀ t ∈ Set.Ioo (t₀ - δ) t₀, MvPolynomial.eval ![(γ t).1, (γ t).2] F₁ = 0)
      (hr : ∀ t ∈ Set.Ioo t₀ (t₀ + δ), MvPolynomial.eval ![(γ t).1, (γ t).2] F₂ = 0) :
      ∃ c : ℝ, c ≠ 0 ∧ F₁ = MvPolynomial.C c * F₂ := by
    obtain ⟨ε, g, hε, hg_cd, -, hlt, hgt⟩ :=
      exists_smooth_graph_of_pos_deriv_fst hδ hγ rfl hx_pos
    exact smooth_piecewise_irreducible_graph_eq_smul_unconditional hε hg_cd hF₁ hF₂
      (fun u hu ↦ by obtain ⟨t, ht, hγt⟩ := hlt u hu; simpa [hγt] using hl t ht)
      (fun u hu ↦ by obtain ⟨t, ht, hγt⟩ := hgt u hu; simpa [hγt] using hr t ht)
  rcases lt_or_gt_of_ne hx' with hx_neg | hx_pos
  · obtain ⟨hγ'_cd, hx'_pos⟩ := reverse_curve_contDiffAt_and_pos_deriv_fst hγ hx_neg
    obtain ⟨c, hc, hF₂₁⟩ := of_pos hγ'_cd hx'_pos hF₂ hF₁
      (fun t ht ↦ hright (2 * t₀ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (fun t ht ↦ hleft (2 * t₀ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
    rw [hF₂₁, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  · exact of_pos hγ hx_pos hF₁ hF₂ hleft hright

/-- **Unconditional piecewise algebraic rigidity (parameter-interval form)**: if a smooth regular
curve `γ : ℝ → ℝ × ℝ` satisfies `F₁(γ t) = 0` for `t ∈ (t₀ - δ, t₀)` and `F₂(γ t) = 0` for
`t ∈ (t₀, t₀ + δ)`, where `F₁, F₂` are irreducible bivariate real polynomials, then `F₁` is a
nonzero scalar multiple of `F₂`. -/
theorem smooth_piecewise_irreducible_param_eq_smul
    {t₀ δ : ℝ} (hδ : 0 < δ) {γ : ℝ → ℝ × ℝ} (hγ : ContDiffAt ℝ ⊤ γ t₀)
    (hγ' : deriv γ t₀ ≠ 0)
    {F₁ F₂ : MvPolynomial (Fin 2) ℝ} (hF₁ : Irreducible F₁) (hF₂ : Irreducible F₂)
    (hleft : ∀ t ∈ Set.Ioo (t₀ - δ) t₀, MvPolynomial.eval ![(γ t).1, (γ t).2] F₁ = 0)
    (hright : ∀ t ∈ Set.Ioo t₀ (t₀ + δ), MvPolynomial.eval ![(γ t).1, (γ t).2] F₂ = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ F₁ = MvPolynomial.C c * F₂ := by
  by_cases hx' : deriv (fun t ↦ (γ t).1) t₀ = 0
  · have hy' := deriv_snd_ne_zero_of_deriv_fst_eq_zero hγ hγ' hx'
    let e := MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)
    have hγ'_cd : ContDiffAt ℝ ⊤ (Prod.swap ∘ γ) t₀ :=
      (contDiffAt_snd.comp t₀ hγ).prodMk (contDiffAt_fst.comp t₀ hγ)
    obtain ⟨c, hc, hc_eq⟩ := param_eq_smul_of_deriv_fst_ne_zero hδ hγ'_cd hy'
      ((MulEquiv.irreducible_iff e.toMulEquiv).mpr hF₁)
      ((MulEquiv.irreducible_iff e.toMulEquiv).mpr hF₂)
      (fun t ht ↦ by simpa [e, eval_rename_swap] using hleft t ht)
      (fun t ht ↦ by simpa [e, eval_rename_swap] using hright t ht)
    exact ⟨c, hc, eq_C_mul_of_renameEquiv_swap_eq hc_eq⟩
  · exact param_eq_smul_of_deriv_fst_ne_zero hδ hγ hx' hF₁ hF₂ hleft hright

/-- **Unconditional piecewise algebraic rigidity (regular curve form, Lemma 3)**: if a smooth
regular curve `γ : ℝ → ℝ × ℝ` crosses `x = x₀` at `t = t₀` and satisfies `F₁(γ t) = 0` for
`x ≤ x₀` and `F₂(γ t) = 0` for `x ≥ x₀`, where `F₁, F₂` are irreducible bivariate real
polynomials, then `F₁` is a nonzero scalar multiple of `F₂`. No gradient hypothesis is required
at the junction point. -/
theorem smooth_piecewise_irreducible_curve_eq_smul_unconditional
    {t₀ x₀ δ : ℝ} (hδ : 0 < δ) {γ : ℝ → ℝ × ℝ} (hγ : ContDiffAt ℝ ⊤ γ t₀)
    (hγ' : deriv γ t₀ ≠ 0)
    (h_lt : ∀ t ∈ Set.Ioo (t₀ - δ) t₀, (γ t).1 < x₀)
    (h_gt : ∀ t ∈ Set.Ioo t₀ (t₀ + δ), x₀ < (γ t).1)
    {F₁ F₂ : MvPolynomial (Fin 2) ℝ} (hF₁ : Irreducible F₁) (hF₂ : Irreducible F₂)
    (hcurve : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      ((γ t).1 ≤ x₀ → MvPolynomial.eval ![(γ t).1, (γ t).2] F₁ = 0) ∧
      (x₀ ≤ (γ t).1 → MvPolynomial.eval ![(γ t).1, (γ t).2] F₂ = 0)) :
    ∃ c : ℝ, c ≠ 0 ∧ F₁ = MvPolynomial.C c * F₂ :=
  smooth_piecewise_irreducible_param_eq_smul hδ hγ hγ' hF₁ hF₂
    (fun t ht ↦ (hcurve t ⟨ht.1, ht.2.trans (lt_add_of_pos_right t₀ hδ)⟩).1 (h_lt t ht).le)
    (fun t ht ↦ (hcurve t ⟨(sub_lt_self t₀ hδ).trans ht.1, ht.2⟩).2 (h_gt t ht).le)

/-! ### Singular-point counterexample for the analytic-IFT proof step -/

/-- The irreducible nodal cubic `F(x, y) = y^2 - x^2 - x^3` vanishes along the smooth branch
`y = x * √(1 + x)` through `(0, 0)`, yet both partial derivatives vanish at `(0, 0)` (and hence
every directional derivative of `F` vanishes at `(0, 0)` under any linear coordinate change).
This shows that the coordinate-rotation step in the proof of Lemma 3
(`main.tex`, line 273) implicitly requires non-singularity at the
junction point, whereas Lemma 3 itself holds unconditionally. -/
theorem nodal_cubic_singular_origin_counterexample :
    let F : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 ^ 3
    let g : ℝ → ℝ := fun x ↦ x * Real.sqrt (1 + x)
    Irreducible F ∧
    MvPolynomial.eval ![0, 0] F = 0 ∧
    MvPolynomial.eval ![0, 0] (MvPolynomial.pderiv 0 F) = 0 ∧
    MvPolynomial.eval ![0, 0] (MvPolynomial.pderiv 1 F) = 0 ∧
    (∀ u v : ℝ, deriv (fun t ↦ MvPolynomial.eval ![u * t, v * t] F) 0 = 0) ∧
    ContDiffAt ℝ ⊤ g 0 ∧
    ∀ x ∈ Set.Ioo (-1 : ℝ) 1, MvPolynomial.eval ![x, g x] F = 0 := by
  intro F g
  have hF_irr : Irreducible F := by
    let e := (Polynomial.Bivariate.equivMvPolynomial ℝ).symm
    let q : ℝ[X] := Polynomial.X ^ 2 + Polynomial.X ^ 3
    let p : ℝ[X][X] := Polynomial.X ^ 2 - Polynomial.C q
    have heF : e F = p := by
      simp [e, F, p, q, sub_sub, map_sub, map_pow, Polynomial.C_add]
    rw [← MulEquiv.irreducible_iff e.toMulEquiv]
    change Irreducible (e F)
    rw [heF]
    have hdeg_lt :
        (Polynomial.C q : ℝ[X][X]).natDegree < (Polynomial.X ^ 2 : ℝ[X][X]).natDegree := by simp
    have hp_deg : p.natDegree = 2 := by simp [p]
    have hp_monic : p.Monic :=
      (Polynomial.monic_X_pow 2).sub_of_left (Polynomial.degree_lt_degree hdeg_lt)
    have hq_deg : q.natDegree = 3 := by
      have hlt : (Polynomial.X ^ 2 : ℝ[X]).natDegree < (Polynomial.X ^ 3 : ℝ[X]).natDegree := by
        simp
      simpa [q] using Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt
    refine ⟨fun hu ↦ by linarith [Polynomial.natDegree_eq_zero_of_isUnit hu, hp_deg],
      fun a b hab ↦ ?_⟩
    have ha0 : a ≠ 0 := fun ha ↦ hp_monic.ne_zero (by simp [hab, ha])
    have hb0 : b ≠ 0 := fun hb ↦ hp_monic.ne_zero (by simp [hab, hb])
    have hdeg_ab : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hp_deg]
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hp_monic.leadingCoeff]
    by_cases ha_deg : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg, ← ha_deg, ← Polynomial.leadingCoeff]
      exact (isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlc⟩).map Polynomial.C
    · by_cases hb_deg : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg, ← hb_deg, ← Polynomial.leadingCoeff]
        exact (isUnit_iff_exists_inv'.mpr ⟨a.leadingCoeff, hlc⟩).map Polynomial.C
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        let r : ℝ[X] := -b.leadingCoeff * a.coeff 0
        have ha_eq : a = Polynomial.C a.leadingCoeff * Polynomial.X + Polynomial.C (a.coeff 0) := by
          have h1 := Polynomial.eq_X_add_C_of_degree_le_one
            (Polynomial.degree_le_of_natDegree_le ha1.le)
          rwa [Polynomial.leadingCoeff, ha1]
        have har : a.eval r = 0 := by
          rw [ha_eq]
          calc (Polynomial.C a.leadingCoeff * Polynomial.X + Polynomial.C (a.coeff 0)).eval r
              = -(a.leadingCoeff * b.leadingCoeff) * a.coeff 0 + a.coeff 0 := by
                  simp [r]; ring
            _ = 0 := by rw [hlc]; ring
        have hpr : p.eval r = 0 := by rw [hab, Polynomial.eval_mul, har, zero_mul]
        have hr2 : r ^ 2 = q := sub_eq_zero.mp (by simpa [p] using hpr)
        have hdeg_eq : (r ^ 2).natDegree = q.natDegree := congrArg Polynomial.natDegree hr2
        rw [Polynomial.natDegree_pow, hq_deg] at hdeg_eq
        omega
  have hp0 : MvPolynomial.eval ![0, 0] (MvPolynomial.pderiv 0 F) = 0 := by
    simp [F, pow_succ]
  have hp1 : MvPolynomial.eval ![0, 0] (MvPolynomial.pderiv 1 F) = 0 := by
    simp [F, pow_succ]
  refine ⟨hF_irr, by simp [F], hp0, hp1, fun u v ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · have hd := hasDerivAt_eval_mvPolynomial_fin_two_comp F
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul u)
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul v)
    simpa [hp0, hp1] using hd.deriv
  · have h1 : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ 1 + x) 0 := by fun_prop
    exact contDiffAt_id.mul (h1.sqrt (by norm_num))
  · have hnonneg : 0 ≤ 1 + x := by linarith [hx.1]
    have hsq : Real.sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt hnonneg
    simp only [F, g, map_sub, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_pow, hsq]
    ring

end Papers.arxiv_2608_07603
