module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Loureiro, Torbjørn Cunis,
   "Worst-Case Probability Bounds for Finite-Horizon Safety under Moment Uncertainty",
   arXiv:2608.20121, https://arxiv.org/abs/2608.20121. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20121.Setup
public import Papers.arxiv_2608_20121.PolyApproxC1

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Occupation Measures, Lie Derivative, and Weak Liouville Equation

This module formalizes (in Lean with standard axioms) the occupation-measure and Liouville
equation machinery of `sn-article.tex`:
- the Lie derivative `lieDeriv` of a scalar test function along a time-dependent vector field,
  its algebraic linearity, coordinate partial-derivative expansion, compatibility with polynomial
  Lie derivatives `polyLieDeriv`, continuity, and chain rule along ODE trajectories;
- conditional (`condOccupationMeasure`), stopping-time (`occupationMeasureStop`), partial-horizon
  (`occupationMeasureUpTo`), and full-horizon (`occupationMeasure`) occupation measures, together
  with stopping-time (`terminalMeasureStop`), fixed-time (`terminalMeasureAt`), and marginal
  state (`terminalStateMeasure`) terminal measures, their supports, Fubini-type integral formulas,
  and unsafe-set probability identities;
- weak (integral) Liouville equations (`liouville_weak_stop`, `liouville_weak_at`,
  `liouville_weak_fixed`, and global `ContDiff ℝ 1` corollaries).

## Main declarations

- `Papers.arxiv_2608_20121.lieDeriv`, `Papers.arxiv_2608_20121.lieDeriv_eq_add_sum`,
  `Papers.arxiv_2608_20121.lieDeriv_evalXT_eq`,
  `Papers.arxiv_2608_20121.hasDerivAt_comp_trajectory`: Lie derivative and trajectory chain
  rule.
- `Papers.arxiv_2608_20121.condOccupationMeasure`,
  `Papers.arxiv_2608_20121.occupationMeasureStop`,
  `Papers.arxiv_2608_20121.occupationMeasureUpTo`,
  `Papers.arxiv_2608_20121.occupationMeasure`: conditional and initial-measure-averaged
  occupation measures.
- `Papers.arxiv_2608_20121.terminalMeasureStop`,
  `Papers.arxiv_2608_20121.terminalMeasureAt`,
  `Papers.arxiv_2608_20121.terminalStateMeasure`: terminal space-time and state measures.
- `Papers.arxiv_2608_20121.liouville_weak_stop`, `Papers.arxiv_2608_20121.liouville_weak_at`,
  `Papers.arxiv_2608_20121.liouville_weak_fixed`: weak Liouville transport identities.

## Source correspondence

- `sn-article.tex`: `\label{sec:occu_measure}`, `\label{eq:liouville_short_free}`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2608_20121

noncomputable section

/-! ### 1. Lie Derivative and Chain Rule -/

/-- The Lie derivative of a scalar test function `v(t, x)` along a time-dependent vector field `f`
at `(t, x)`, defined as the Fréchet derivative of `v` at `(t, x)` evaluated on `(1, f t x)`. -/
def lieDeriv {n : ℕ} (f : ℝ → StateSpace n → StateSpace n) (v : ℝ × StateSpace n → ℝ)
    (t : ℝ) (x : StateSpace n) : ℝ :=
  fderiv ℝ v (t, x) (1, f t x)

/-- Defining equality for `lieDeriv`. -/
theorem lieDeriv_def {n : ℕ} (f : ℝ → StateSpace n → StateSpace n) (v : ℝ × StateSpace n → ℝ)
    (t : ℝ) (x : StateSpace n) :
    lieDeriv f v t x = fderiv ℝ v (t, x) (1, f t x) := rfl

/-- Additivity of `lieDeriv` in differentiable test functions. -/
theorem lieDeriv_add {n : ℕ} (f : ℝ → StateSpace n → StateSpace n)
    {v₁ v₂ : ℝ × StateSpace n → ℝ} {t : ℝ} {x : StateSpace n}
    (hv₁ : DifferentiableAt ℝ v₁ (t, x)) (hv₂ : DifferentiableAt ℝ v₂ (t, x)) :
    lieDeriv f (v₁ + v₂) t x = lieDeriv f v₁ t x + lieDeriv f v₂ t x := by
  simp [lieDeriv_def, fderiv_add hv₁ hv₂]

/-- Linearity of `lieDeriv` under subtraction of differentiable test functions. -/
theorem lieDeriv_sub {n : ℕ} (f : ℝ → StateSpace n → StateSpace n)
    {v₁ v₂ : ℝ × StateSpace n → ℝ} {t : ℝ} {x : StateSpace n}
    (hv₁ : DifferentiableAt ℝ v₁ (t, x)) (hv₂ : DifferentiableAt ℝ v₂ (t, x)) :
    lieDeriv f (v₁ - v₂) t x = lieDeriv f v₁ t x - lieDeriv f v₂ t x := by
  simp [lieDeriv_def, fderiv_sub hv₁ hv₂]

/-- Negation invariance of `lieDeriv`. -/
@[simp]
theorem lieDeriv_neg {n : ℕ} (f : ℝ → StateSpace n → StateSpace n)
    (v : ℝ × StateSpace n → ℝ) (t : ℝ) (x : StateSpace n) :
    lieDeriv f (-v) t x = -lieDeriv f v t x := by
  simp [lieDeriv_def, fderiv_neg]

/-- Scalar homogeneity of `lieDeriv` for real scalars. -/
@[simp]
theorem lieDeriv_smul {n : ℕ} (f : ℝ → StateSpace n → StateSpace n)
    (c : ℝ) (v : ℝ × StateSpace n → ℝ) (t : ℝ) (x : StateSpace n) :
    lieDeriv f (c • v) t x = c * lieDeriv f v t x := by
  by_cases hc : c = 0
  · subst hc
    simp [lieDeriv_def, zero_smul]
  · have : Invertible c := invertibleOfNonzero hc
    simp [lieDeriv_def, fderiv_const_smul_of_invertible]

/-- The Lie derivative of a constant test function vanishes. -/
@[simp]
theorem lieDeriv_const {n : ℕ} (f : ℝ → StateSpace n → StateSpace n)
    (c : ℝ) (t : ℝ) (x : StateSpace n) :
    lieDeriv f (fun _ ↦ c) t x = 0 := by
  simp [lieDeriv_def]

/-- `lieDeriv` depends on the vector field only through its value at `(t, x)`. -/
theorem lieDeriv_congr_field {n : ℕ} {f₁ f₂ : ℝ → StateSpace n → StateSpace n}
    (v : ℝ × StateSpace n → ℝ) {t : ℝ} {x : StateSpace n} (h : f₁ t x = f₂ t x) :
    lieDeriv f₁ v t x = lieDeriv f₂ v t x := by
  rw [lieDeriv_def, lieDeriv_def, h]

/-- `lieDeriv` depends on the test function only through its germ in a neighborhood of `(t, x)`. -/
theorem lieDeriv_congr_nhds {n : ℕ} (f : ℝ → StateSpace n → StateSpace n)
    {v₁ v₂ : ℝ × StateSpace n → ℝ} {t : ℝ} {x : StateSpace n}
    (h : v₁ =ᶠ[𝓝 (t, x)] v₂) :
    lieDeriv f v₁ t x = lieDeriv f v₂ t x := by
  rw [lieDeriv_def, lieDeriv_def, h.fderiv_eq]

/-- Coordinate expansion of `lieDeriv` as the time partial derivative plus the sum of spatial
directional derivatives weighted by the vector field components. -/
theorem lieDeriv_eq_add_sum {n : ℕ} (f : ℝ → StateSpace n → StateSpace n)
    {v : ℝ × StateSpace n → ℝ} {t : ℝ} {x : StateSpace n}
    (hv : DifferentiableAt ℝ v (t, x)) :
    lieDeriv f v t x =
      deriv (fun s ↦ v (s, x)) t +
        ∑ i : Fin n,
          fderiv ℝ (fun y ↦ v (t, y)) x (EuclideanSpace.single i 1) * f t x i := by
  have hu : f t x = ∑ i : Fin n, (f t x i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hvec : ((1 : ℝ), f t x) =
      ((1 : ℝ), (0 : StateSpace n)) +
        ∑ i : Fin n, ((0 : ℝ), (f t x i) • EuclideanSpace.single i (1 : ℝ)) := by
    ext i
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_add, Prod.snd_sum, zero_add]
      exact congrArg (fun z : StateSpace n ↦ z i) hu
  have hdt : deriv (fun s ↦ v (s, x)) t = fderiv ℝ v (t, x) (1, 0) :=
    (hv.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv
  have hdx : fderiv ℝ (fun y ↦ v (t, y)) x =
      (fderiv ℝ v (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (StateSpace n)) :=
    (hv.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
  rw [lieDeriv_def, hvec, map_add, map_sum, ← hdt]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ((0 : ℝ), (f t x i) • EuclideanSpace.single i (1 : ℝ)) =
      (f t x i) • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) := by
    ext <;> simp
  rw [hterm, map_smul, smul_eq_mul, hdx, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, mul_comm]

/-- Agreement of the analytical `lieDeriv` with the algebraic polynomial Lie derivative
`polyLieDeriv` when the vector field components are polynomial at `(t, x)`. -/
theorem lieDeriv_evalXT_eq {n : ℕ} {f : ℝ → StateSpace n → StateSpace n}
    (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ) (p : MvPolynomial (Fin (n + 1)) ℝ)
    {t : ℝ} {x : StateSpace n} (hf : ∀ i : Fin n, f t x i = evalXT (fPoly i) (t, x)) :
    lieDeriv f (evalXT p) t x = evalXT (polyLieDeriv fPoly p) (t, x) := by
  have hvec : f t x = WithLp.toLp 2 fun i ↦ evalXT (fPoly i) (t, x) := by
    ext i
    exact hf i
  rw [lieDeriv_def, hvec, ← evalXT_polyLieDeriv]

/-- Continuity of `lieDeriv f v` on a subset `S` of an open set `U` where `v` is `C^1` and `f` is
continuous on `S`. -/
theorem continuousOn_lieDeriv {n : ℕ} {f : ℝ → StateSpace n → StateSpace n}
    {v : ℝ × StateSpace n → ℝ} {U S : Set (ℝ × StateSpace n)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U) (hSU : S ⊆ U)
    (hf : ContinuousOn (Function.uncurry f) S) :
    ContinuousOn (Function.uncurry (lieDeriv f v)) S := by
  have hdf : ContinuousOn (fderiv ℝ v) S :=
    (hv.continuousOn_fderiv_of_isOpen hU le_rfl).mono hSU
  have harg : ContinuousOn (fun p : ℝ × StateSpace n ↦ ((1 : ℝ), Function.uncurry f p)) S :=
    continuousOn_const.prodMk hf
  exact hdf.clm_apply harg

/-- Global continuity of `lieDeriv f v` when `v` is `C^1` and `f` is jointly continuous. -/
theorem continuous_lieDeriv {n : ℕ} {f : ℝ → StateSpace n → StateSpace n}
    {v : ℝ × StateSpace n → ℝ} (hv : ContDiff ℝ 1 v)
    (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry (lieDeriv f v)) :=
  continuousOn_univ.mp
    (continuousOn_lieDeriv isOpen_univ hv.contDiffOn (subset_univ _) hf.continuousOn)

/-- Chain rule along an arbitrary differentiable trajectory `γ` satisfying `γ'(t) = f t (γ t)`. -/
theorem hasDerivAt_comp_trajectory {n : ℕ} {f : ℝ → StateSpace n → StateSpace n}
    {v : ℝ × StateSpace n → ℝ} {γ : ℝ → StateSpace n} {t : ℝ}
    (hγ : HasDerivAt γ (f t (γ t)) t) (hv : DifferentiableAt ℝ v (t, γ t)) :
    HasDerivAt (fun s ↦ v (s, γ s)) (lieDeriv f v t (γ t)) t :=
  hv.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hγ)

/-- Chain rule along the canonical ODE trajectory `trajectory T X f x₀` under forward
invariance. -/
theorem hasDerivAt_comp_trajectory_of_invariant {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    {x₀ : StateSpace n} (hx₀ : x₀ ∈ X₀) {t : ℝ} (ht : t ∈ Icc 0 T)
    {U : Set (ℝ × StateSpace n)} (hU : IsOpen U) (hUsub : Icc 0 T ×ˢ X ⊆ U)
    {v : ℝ × StateSpace n → ℝ} (hv : ContDiffOn ℝ 1 v U) :
    HasDerivAt (fun s ↦ v (s, trajectory T X f x₀ s))
      (lieDeriv f v t (trajectory T X f x₀ t)) t := by
  have hγ := hasDerivAt_trajectory_of_invariant hT hX hf hinv hx₀ ht
  have hmem : trajectory T X f x₀ t ∈ X := trajectory_mem_of_mem hT hX hf hinv hx₀ ht
  have hv_diff : DifferentiableAt ℝ v (t, trajectory T X f x₀ t) :=
    (hv.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hUsub ⟨ht, hmem⟩))
  exact hasDerivAt_comp_trajectory hγ hv_diff

/-! ### 2. Occupation Measures and Terminal Measures -/

/-- The conditional occupation measure on `[0, τ] × X` generated by the trajectory starting from
`x₀`. -/
def condOccupationMeasure {n : ℕ} (T τ : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) : Measure (ℝ × StateSpace n) :=
  (Measure.restrict volume (Icc 0 τ)).map (fun t : ℝ ↦ (t, trajectory T X f x₀ t))

/-- Defining equality for `condOccupationMeasure`. -/
theorem condOccupationMeasure_def {n : ℕ} (T τ : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (x₀ : StateSpace n) :
    condOccupationMeasure T τ X f x₀ =
      (Measure.restrict volume (Icc 0 τ)).map (fun t : ℝ ↦ (t, trajectory T X f x₀ t)) := rfl

/-- The occupation measure stopped at a state-dependent stopping time `τ : StateSpace n → ℝ`,
obtained by pushing forward `(volume.restrict (Icc 0 T)).prod μ₀` restricted to `{p | p.1 ≤ τ p.2}`
along `(t, x₀) ↦ (t, trajectory T X f x₀ t)`. -/
def occupationMeasureStop {n : ℕ} (T : ℝ) (τ : StateSpace n → ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (μ₀ : Measure (StateSpace n)) :
    Measure (ℝ × StateSpace n) :=
  ((Measure.restrict ((Measure.restrict volume (Icc 0 T)).prod μ₀)
    {p : ℝ × StateSpace n | p.1 ≤ τ p.2})).map
    (fun p : ℝ × StateSpace n ↦ (p.1, trajectory T X f p.2 p.1))

/-- Defining equality for `occupationMeasureStop`. -/
theorem occupationMeasureStop_def {n : ℕ} (T : ℝ) (τ : StateSpace n → ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (μ₀ : Measure (StateSpace n)) :
    occupationMeasureStop T τ X f μ₀ =
      ((Measure.restrict ((Measure.restrict volume (Icc 0 T)).prod μ₀)
        {p : ℝ × StateSpace n | p.1 ≤ τ p.2})).map
        (fun p : ℝ × StateSpace n ↦ (p.1, trajectory T X f p.2 p.1)) := rfl

/-- The occupation measure up to a constant time `τ`. -/
def occupationMeasureUpTo {n : ℕ} (T τ : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (μ₀ : Measure (StateSpace n)) :
    Measure (ℝ × StateSpace n) :=
  occupationMeasureStop T (fun _ ↦ τ) X f μ₀

/-- Defining equality for `occupationMeasureUpTo`. -/
theorem occupationMeasureUpTo_def {n : ℕ} (T τ : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (μ₀ : Measure (StateSpace n)) :
    occupationMeasureUpTo T τ X f μ₀ = occupationMeasureStop T (fun _ ↦ τ) X f μ₀ := rfl

/-- The full-horizon occupation measure on `[0, T] × X`. -/
def occupationMeasure {n : ℕ} (T : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (μ₀ : Measure (StateSpace n)) :
    Measure (ℝ × StateSpace n) :=
  occupationMeasureUpTo T T X f μ₀

/-- Defining equality for `occupationMeasure`. -/
theorem occupationMeasure_def {n : ℕ} (T : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (μ₀ : Measure (StateSpace n)) :
    occupationMeasure T X f μ₀ = occupationMeasureUpTo T T X f μ₀ := rfl

/-- The space-time terminal measure at a state-dependent stopping time `τ : StateSpace n → ℝ`. -/
def terminalMeasureStop {n : ℕ} (T : ℝ) (τ : StateSpace n → ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (μ₀ : Measure (StateSpace n)) :
    Measure (ℝ × StateSpace n) :=
  μ₀.map (fun x₀ ↦ (τ x₀, trajectory T X f x₀ (τ x₀)))

/-- Defining equality for `terminalMeasureStop`. -/
theorem terminalMeasureStop_def {n : ℕ} (T : ℝ) (τ : StateSpace n → ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (μ₀ : Measure (StateSpace n)) :
    terminalMeasureStop T τ X f μ₀ =
      μ₀.map (fun x₀ ↦ (τ x₀, trajectory T X f x₀ (τ x₀))) := rfl

/-- The space-time terminal measure at a constant time `τ`. -/
def terminalMeasureAt {n : ℕ} (T τ : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (μ₀ : Measure (StateSpace n)) :
    Measure (ℝ × StateSpace n) :=
  terminalMeasureStop T (fun _ ↦ τ) X f μ₀

/-- Defining equality for `terminalMeasureAt`. -/
theorem terminalMeasureAt_def {n : ℕ} (T τ : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (μ₀ : Measure (StateSpace n)) :
    terminalMeasureAt T τ X f μ₀ = terminalMeasureStop T (fun _ ↦ τ) X f μ₀ := rfl

/-- The spatial terminal state measure at a fixed time `τ`. -/
def terminalStateMeasure {n : ℕ} (T τ : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (μ₀ : Measure (StateSpace n)) :
    Measure (StateSpace n) :=
  μ₀.map (fun x₀ ↦ trajectory T X f x₀ τ)

/-- Defining equality for `terminalStateMeasure`. -/
theorem terminalStateMeasure_def {n : ℕ} (T τ : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (μ₀ : Measure (StateSpace n)) :
    terminalStateMeasure T τ X f μ₀ = μ₀.map (fun x₀ ↦ trajectory T X f x₀ τ) := rfl

/-- A function continuous on a compact set `S` is integrable with respect to any finite measure
supported on `S`. -/
theorem SupportedOn.integrable_of_continuousOn {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {S : Set E} {μ : Measure E} {g : E → ℝ}
    (hμ : SupportedOn S μ) (hS : IsCompact S) (hg : ContinuousOn g S) :
    Integrable g μ := by
  have : IsFiniteMeasure μ := hμ.1
  have hint : IntegrableOn g S μ := hg.integrableOn_compact hS
  have hrestrict : μ.restrict S = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ.2)
  rwa [IntegrableOn, hrestrict] at hint

private lemma supportedOn_volume_Icc (a b : ℝ) :
    SupportedOn (Icc a b) (Measure.restrict volume (Icc a b)) := by
  refine ⟨⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩, ?_⟩
  rw [Measure.restrict_apply' measurableSet_Icc, compl_inter_self, measure_empty]

private lemma measurable_indicator_of_continuousOn {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {S : Set E} {g : E → ℝ}
    (hS : MeasurableSet S) (hg : ContinuousOn g S) :
    Measurable (S.indicator g) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hopen : IsOpen ((S.domRestrict g) ⁻¹' U) :=
    hU.preimage (continuousOn_iff_continuous_domRestrict.mp hg)
  rw [isOpen_induced_iff] at hopen
  obtain ⟨V, hV_open, hV_eq⟩ := hopen
  have hpre : S.indicator g ⁻¹' U = (S ∩ V) ∪ (Sᶜ ∩ ((fun _ : E ↦ (0 : ℝ)) ⁻¹' U)) := by
    ext x
    by_cases hx : x ∈ S
    · have hxV : x ∈ V ↔ g x ∈ U := Set.ext_iff.mp hV_eq ⟨x, hx⟩
      simp [hx, hxV]
    · simp [hx]
  rw [hpre]
  exact (hS.inter hV_open.measurableSet).union (hS.compl.inter (measurable_const hU.measurableSet))

private lemma measurable_trajectory_at_mem {n : ℕ} {T τ : ℝ} (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (hτ : τ ∈ Icc 0 T) :
    Measurable (fun x₀ ↦ trajectory T X f x₀ τ) := by
  by_cases h : 0 ≤ T ∧ IsCompact X ∧ IsSmoothOn (Icc 0 T ×ˢ X) f
  · exact measurable_trajectory_at h.1 h.2.1 h.2.2 hτ
  · have hfun : (fun x₀ ↦ trajectory T X f x₀ τ) = id := by
      ext x₀
      simp [trajectory_def, dite_eq_right h]
    rw [hfun]
    exact measurable_id

private lemma aemeasurable_condOccupation_map {n : ℕ} {T τ : ℝ} (hT : 0 ≤ T) (hτT : τ ≤ T)
    {X : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (x₀ : StateSpace n) :
    AEMeasurable (fun t : ℝ ↦ (t, trajectory T X f x₀ t))
      (Measure.restrict volume (Icc 0 τ)) := by
  let φc : ℝ → ℝ × StateSpace n :=
    fun t ↦ (t, trajectory T X f x₀ (Set.projIcc 0 T hT t))
  have hφc_cont : Continuous φc :=
    continuous_id.prodMk ((continuous_trajectory_clamped hT hX hf).comp
      ((continuous_id : Continuous fun t : ℝ ↦ t).prodMk continuous_const))
  refine ⟨φc, hφc_cont.measurable, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hτT⟩
  simp [φc, Set.projIcc_of_mem hT htT]

private lemma aemeasurable_stop_traj_map {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) {μ : Measure (ℝ × StateSpace n)}
    (hμ : ∀ᵐ p ∂μ, p.1 ∈ Icc 0 T) :
    AEMeasurable (fun p : ℝ × StateSpace n ↦ (p.1, trajectory T X f p.2 p.1)) μ := by
  let ψc : ℝ × StateSpace n → ℝ × StateSpace n :=
    fun p ↦ (p.1, trajectory T X f p.2 (Set.projIcc 0 T hT p.1))
  have hψc_cont : Continuous ψc :=
    continuous_fst.prodMk (continuous_trajectory_clamped hT hX hf)
  refine ⟨ψc, hψc_cont.measurable, ?_⟩
  filter_upwards [hμ] with p hp
  simp [ψc, Set.projIcc_of_mem hT hp]

private lemma aemeasurable_terminalStop_map {n : ℕ} {T : ℝ} {X₀ : Set (StateSpace n)}
    (X : Set (StateSpace n)) (f : ℝ → StateSpace n → StateSpace n)
    {τ : StateSpace n → ℝ} {μ₀ : Measure (StateSpace n)}
    (hμ₀ : SupportedOn X₀ μ₀) (hτ_meas : Measurable τ)
    (hτ_mem : ∀ x₀ ∈ X₀, τ x₀ ∈ Icc 0 T) :
    AEMeasurable (fun x₀ ↦ (τ x₀, trajectory T X f x₀ (τ x₀))) μ₀ := by
  by_cases h : 0 ≤ T ∧ IsCompact X ∧ IsSmoothOn (Icc 0 T ×ˢ X) f
  · let φc : StateSpace n → ℝ × StateSpace n :=
      fun x₀ ↦ (τ x₀, trajectory T X f x₀ (Set.projIcc 0 T h.1 (τ x₀)))
    have hφc_meas : Measurable φc := by
      have h1 : Continuous (fun p : ℝ × StateSpace n ↦
          (p.1, trajectory T X f p.2 (Set.projIcc 0 T h.1 p.1))) :=
        continuous_fst.prodMk (continuous_trajectory_clamped h.1 h.2.1 h.2.2)
      exact h1.measurable.comp (hτ_meas.prodMk measurable_id)
    refine ⟨φc, hφc_meas, ?_⟩
    filter_upwards [ae_iff.mpr hμ₀.2] with x₀ hx₀
    simp [φc, Set.projIcc_of_mem h.1 (hτ_mem x₀ hx₀)]
  · have hfun : (fun x₀ ↦ (τ x₀, trajectory T X f x₀ (τ x₀))) = fun x₀ ↦ (τ x₀, x₀) := by
      ext x₀ <;> simp [trajectory_def, dite_eq_right h]
    rw [hfun]
    exact (hτ_meas.prodMk measurable_id).aemeasurable

/-- The conditional occupation measure starting from `x₀ ∈ X₀` is supported on `[0, τ] × X`. -/
theorem supportedOn_condOccupationMeasure {n : ℕ} {T τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    {x₀ : StateSpace n} (hx₀ : x₀ ∈ X₀) :
    SupportedOn (Icc 0 τ ×ˢ X) (condOccupationMeasure T τ X f x₀) := by
  have hT : 0 ≤ T := hτ0.trans hτT
  refine supportedOn_map (supportedOn_volume_Icc 0 τ)
    (aemeasurable_condOccupation_map hT hτT hX hf x₀)
    (measurableSet_Icc.prod hX.isClosed.measurableSet) ?_
  intro t ht
  exact ⟨ht, trajectory_mem_of_mem hT hX hf hinv hx₀ ⟨ht.1, ht.2.trans hτT⟩⟩

/-- Integrating a continuous function on `[0, τ] × X` against `condOccupationMeasure` reduces to the
time integral along the trajectory on `[0, τ]`. -/
theorem integral_condOccupationMeasure {n : ℕ} {T τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    {x₀ : StateSpace n} (hx₀ : x₀ ∈ X₀) {g : ℝ × StateSpace n → ℝ}
    (hg : ContinuousOn g (Icc 0 τ ×ˢ X)) :
    ∫ z, g z ∂(condOccupationMeasure T τ X f x₀) =
      ∫ t in (0 : ℝ)..τ, g (t, trajectory T X f x₀ t) := by
  have hT : 0 ≤ T := hτ0.trans hτT
  have hsupp := supportedOn_condOccupationMeasure hτ0 hτT hX hf hinv hx₀
  have hg_int : Integrable g (condOccupationMeasure T τ X f x₀) :=
    hsupp.integrable_of_continuousOn (isCompact_Icc.prod hX) hg
  rw [condOccupationMeasure_def,
    MeasureTheory.integral_map (aemeasurable_condOccupation_map hT hτT hX hf x₀)
      hg_int.aestronglyMeasurable,
    ← setIntegral_congr_set Ioc_ae_eq_Icc, intervalIntegral.integral_of_le hτ0]

/-- The stopping-time occupation measure is supported on `[0, T] × X`. -/
theorem supportedOn_occupationMeasureStop {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    {τ : StateSpace n → ℝ} {μ₀ : Measure (StateSpace n)} (hμ₀ : SupportedOn X₀ μ₀)
    (hτ_meas : Measurable τ) :
    SupportedOn (Icc 0 T ×ˢ X) (occupationMeasureStop T τ X f μ₀) := by
  let ν : Measure (ℝ × StateSpace n) := (Measure.restrict volume (Icc 0 T)).prod μ₀
  let Sstop : Set (ℝ × StateSpace n) := {p | p.1 ≤ τ p.2}
  have hν_supp : SupportedOn (Icc 0 T ×ˢ X₀) ν :=
    supportedOn_prod (supportedOn_volume_Icc 0 T) hμ₀
  have hν_stop : SupportedOn (Icc 0 T ×ˢ X₀) (ν.restrict Sstop) := by
    have : IsFiniteMeasure ν := hν_supp.1
    refine ⟨inferInstance, ?_⟩
    exact le_antisymm ((Measure.restrict_le_self _).trans_eq hν_supp.2) zero_le
  have hSstop : MeasurableSet Sstop := measurableSet_le measurable_fst (hτ_meas.comp measurable_snd)
  have h_ae : ∀ᵐ p ∂(ν.restrict Sstop), p.1 ∈ Icc 0 T := by
    filter_upwards [ae_iff.mpr hν_stop.2] with p hp
    exact hp.1
  have hae_map := aemeasurable_stop_traj_map hT hX hf h_ae
  refine supportedOn_map hν_stop hae_map (measurableSet_Icc.prod hX.isClosed.measurableSet) ?_
  rintro ⟨t, x₀⟩ ⟨ht, hx₀⟩
  exact ⟨ht, trajectory_mem_of_mem hT hX hf hinv hx₀ ht⟩

/-- The partial-horizon occupation measure is supported on `[0, T] × X`. -/
theorem supportedOn_occupationMeasureUpTo {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (τ : ℝ)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    {μ₀ : Measure (StateSpace n)} (hμ₀ : SupportedOn X₀ μ₀) :
    SupportedOn (Icc 0 T ×ˢ X) (occupationMeasureUpTo T τ X f μ₀) :=
  supportedOn_occupationMeasureStop hT hX hf hinv hμ₀ measurable_const

/-- The full-horizon occupation measure is supported on `[0, T] × X`. -/
theorem supportedOn_occupationMeasure {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    {μ₀ : Measure (StateSpace n)} (hμ₀ : SupportedOn X₀ μ₀) :
    SupportedOn (Icc 0 T ×ˢ X) (occupationMeasure T X f μ₀) :=
  supportedOn_occupationMeasureUpTo hT T hX hf hinv hμ₀

/-- The stopping-time terminal measure is supported on `[0, T] × X`. -/
theorem supportedOn_terminalMeasureStop {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    {τ : StateSpace n → ℝ} {μ₀ : Measure (StateSpace n)} (hμ₀ : SupportedOn X₀ μ₀)
    (hτ_meas : Measurable τ) (hτ_mem : ∀ x₀ ∈ X₀, τ x₀ ∈ Icc 0 T) :
    SupportedOn (Icc 0 T ×ˢ X) (terminalMeasureStop T τ X f μ₀) := by
  refine supportedOn_map hμ₀ (aemeasurable_terminalStop_map X f hμ₀ hτ_meas hτ_mem)
    (measurableSet_Icc.prod hX.isClosed.measurableSet) ?_
  intro x₀ hx₀
  have hτx := hτ_mem x₀ hx₀
  exact ⟨hτx, trajectory_mem_of_mem hT hX hf hinv hx₀ hτx⟩

/-- The fixed-time space-time terminal measure is supported on `[0, T] × X`. -/
theorem supportedOn_terminalMeasureAt {n : ℕ} {T τ : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    {μ₀ : Measure (StateSpace n)} (hμ₀ : SupportedOn X₀ μ₀) (hτ : τ ∈ Icc 0 T) :
    SupportedOn (Icc 0 T ×ˢ X) (terminalMeasureAt T τ X f μ₀) :=
  supportedOn_terminalMeasureStop hT hX hf hinv hμ₀ measurable_const fun _ _ ↦ hτ

/-- The spatial terminal state measure at time `τ ∈ [0, T]` is supported on `X`. -/
theorem supportedOn_terminalStateMeasure {n : ℕ} {T τ : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    {μ₀ : Measure (StateSpace n)} (hμ₀ : SupportedOn X₀ μ₀) (hτ : τ ∈ Icc 0 T) :
    SupportedOn X (terminalStateMeasure T τ X f μ₀) := by
  refine supportedOn_map hμ₀ (measurable_trajectory_at hT hX hf hτ).aemeasurable
    hX.isClosed.measurableSet ?_
  intro x₀ hx₀
  exact trajectory_mem_of_mem hT hX hf hinv hx₀ hτ

/-- At a constant time `τ`, the space-time terminal measure decomposes as
`Measure.dirac τ ⊗ terminalStateMeasure T τ X f μ₀`. -/
theorem terminalMeasureAt_eq_dirac_prod {n : ℕ} (T τ : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (μ₀ : Measure (StateSpace n))
    [IsFiniteMeasure μ₀] (hm : Measurable (fun x₀ ↦ trajectory T X f x₀ τ)) :
    terminalMeasureAt T τ X f μ₀ =
      (Measure.dirac τ).prod (terminalStateMeasure T τ X f μ₀) := by
  have : IsFiniteMeasure (terminalStateMeasure T τ X f μ₀) := by
    rw [terminalStateMeasure_def]
    infer_instance
  rw [terminalStateMeasure_def, Measure.dirac_prod, Measure.map_map measurable_prodMk_left hm]
  rfl

/-- Pushing forward `terminalMeasureAt` by `Prod.snd` yields `terminalStateMeasure` under
a.e.-measurability of the time-`τ` flow map. -/
theorem terminalMeasureAt_map_snd_of_aemeasurable {n : ℕ} (T τ : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (μ₀ : Measure (StateSpace n))
    (hm : AEMeasurable (fun x₀ ↦ trajectory T X f x₀ τ) μ₀) :
    (terminalMeasureAt T τ X f μ₀).map Prod.snd = terminalStateMeasure T τ X f μ₀ := by
  have hpair : AEMeasurable (fun x₀ ↦ (τ, trajectory T X f x₀ τ)) μ₀ :=
    aemeasurable_const.prodMk hm
  rw [terminalMeasureAt_def, terminalMeasureStop_def, terminalStateMeasure_def,
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair]
  rfl

/-- Pushing forward `terminalMeasureAt` by `Prod.snd` yields `terminalStateMeasure`. -/
theorem terminalMeasureAt_map_snd {n : ℕ} (T τ : ℝ) (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (μ₀ : Measure (StateSpace n))
    (hm : Measurable (fun x₀ ↦ trajectory T X f x₀ τ)) :
    (terminalMeasureAt T τ X f μ₀).map Prod.snd = terminalStateMeasure T τ X f μ₀ :=
  terminalMeasureAt_map_snd_of_aemeasurable T τ X f μ₀ hm.aemeasurable

/-- Pushing forward `terminalMeasureAt` by `Prod.snd` yields `terminalStateMeasure` whenever
`τ ∈ [0, T]`. -/
theorem terminalMeasureAt_map_snd_of_mem {n : ℕ} {T τ : ℝ} (X : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (μ₀ : Measure (StateSpace n))
    (hτ : τ ∈ Icc 0 T) :
    (terminalMeasureAt T τ X f μ₀).map Prod.snd = terminalStateMeasure T τ X f μ₀ :=
  terminalMeasureAt_map_snd T τ X f μ₀ (measurable_trajectory_at_mem X f hτ)

/-- Fubini-type integration formula for `occupationMeasureStop`: integrating a function continuous
on `[0, T] × X` equals the `μ₀`-integral of the trajectory time integral over `[0, τ x₀]`. -/
theorem integral_occupationMeasureStop {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    {τ : StateSpace n → ℝ} {μ₀ : Measure (StateSpace n)} (hμ₀ : SupportedOn X₀ μ₀)
    (hτ_meas : Measurable τ) (hτ_mem : ∀ x₀ ∈ X₀, τ x₀ ∈ Icc 0 T)
    {g : ℝ × StateSpace n → ℝ} (hg : ContinuousOn g (Icc 0 T ×ˢ X)) :
    ∫ z, g z ∂(occupationMeasureStop T τ X f μ₀) =
      ∫ x₀, (∫ t in (0 : ℝ)..τ x₀, g (t, trajectory T X f x₀ t)) ∂μ₀ := by
  let ν : Measure (ℝ × StateSpace n) := (Measure.restrict volume (Icc 0 T)).prod μ₀
  let Sstop : Set (ℝ × StateSpace n) := {p | p.1 ≤ τ p.2}
  let ψ : ℝ × StateSpace n → ℝ × StateSpace n :=
    fun p ↦ (p.1, trajectory T X f p.2 p.1)
  let ψc : ℝ × StateSpace n → ℝ × StateSpace n :=
    fun p ↦ (p.1, trajectory T X f p.2 (Set.projIcc 0 T hT p.1))
  have hSstop : MeasurableSet Sstop := measurableSet_le measurable_fst (hτ_meas.comp measurable_snd)
  have hν_supp : SupportedOn (Icc 0 T ×ˢ X₀) ν :=
    supportedOn_prod (supportedOn_volume_Icc 0 T) hμ₀
  have : IsFiniteMeasure (Measure.restrict volume (Icc 0 T)) :=
    (supportedOn_volume_Icc 0 T).1
  have : IsFiniteMeasure μ₀ := hμ₀.1
  have : IsFiniteMeasure ν := hν_supp.1
  have hν_stop : SupportedOn (Icc 0 T ×ˢ X₀) (ν.restrict Sstop) :=
    ⟨inferInstance, le_antisymm ((Measure.restrict_le_self _).trans_eq hν_supp.2) zero_le⟩
  have h_ae_stop : ∀ᵐ p ∂(ν.restrict Sstop), p.1 ∈ Icc 0 T := by
    filter_upwards [ae_iff.mpr hν_stop.2] with p hp
    exact hp.1
  have hsupp_occ : SupportedOn (Icc 0 T ×ˢ X) (occupationMeasureStop T τ X f μ₀) :=
    supportedOn_occupationMeasureStop hT hX hf hinv hμ₀ hτ_meas
  have hg_int : Integrable g (occupationMeasureStop T τ X f μ₀) :=
    hsupp_occ.integrable_of_continuousOn (isCompact_Icc.prod hX) hg
  have hmap : ∫ z, g z ∂(occupationMeasureStop T τ X f μ₀) =
      ∫ p, Sstop.indicator (fun q ↦ g (ψ q)) p ∂ν := by
    rw [occupationMeasureStop_def,
      MeasureTheory.integral_map (aemeasurable_stop_traj_map hT hX hf h_ae_stop)
        hg_int.aestronglyMeasurable,
      ← integral_indicator hSstop]
  have hψc_cont : Continuous ψc :=
    continuous_fst.prodMk (continuous_trajectory_clamped hT hX hf)
  have hK_meas : MeasurableSet (Icc 0 T ×ˢ X) :=
    measurableSet_Icc.prod hX.isClosed.measurableSet
  have hg_ind_meas : Measurable ((Icc 0 T ×ˢ X).indicator g) :=
    measurable_indicator_of_continuousOn hK_meas hg
  have h_ae_ν : ∀ᵐ p ∂ν, p ∈ Icc 0 T ×ˢ X₀ := ae_iff.mpr hν_supp.2
  have hind_aesm : AEStronglyMeasurable (Sstop.indicator fun q ↦ g (ψ q)) ν := by
    have hmeas : Measurable (Sstop.indicator (((Icc 0 T ×ˢ X).indicator g) ∘ ψc)) :=
      (hg_ind_meas.comp hψc_cont.measurable).indicator hSstop
    refine ⟨_, hmeas.stronglyMeasurable, ?_⟩
    filter_upwards [h_ae_ν] with p hp
    by_cases hpS : p ∈ Sstop
    · have hψ_mem : ψ p ∈ Icc 0 T ×ˢ X :=
        ⟨hp.1, trajectory_mem_of_mem hT hX hf hinv hp.2 hp.1⟩
      have hψ_eq : ψc p = ψ p := by
        simp [ψc, ψ, Set.projIcc_of_mem hT hp.1]
      simp [hpS, hψ_eq, hψ_mem]
    · simp [hpS]
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hX).exists_bound_of_continuousOn hg
  have hind_int : Integrable (Sstop.indicator fun q ↦ g (ψ q)) ν := by
    refine ⟨hind_aesm, HasFiniteIntegral.of_bounded (C := max C 0) ?_⟩
    filter_upwards [h_ae_ν] with p hp
    by_cases hpS : p ∈ Sstop
    · have hψ_mem : ψ p ∈ Icc 0 T ×ˢ X :=
        ⟨hp.1, trajectory_mem_of_mem hT hX hf hinv hp.2 hp.1⟩
      simpa [hpS] using (hC (ψ p) hψ_mem).trans (le_max_left C 0)
    · simp [hpS]
  rw [hmap, integral_prod_symm _ hind_int]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hμ₀.2] with x₀ hx₀
  have hτx := hτ_mem x₀ hx₀
  have hind_eq : (fun t : ℝ ↦ Sstop.indicator (fun q ↦ g (ψ q)) (t, x₀)) =
      (Iic (τ x₀)).indicator (fun t : ℝ ↦ g (t, trajectory T X f x₀ t)) := by
    ext t
    by_cases ht : t ≤ τ x₀
    · simp [Sstop, ht, ψ]
    · simp [Sstop, ht]
  have hinter : Iic (τ x₀) ∩ Icc 0 T = Icc 0 (τ x₀) := by
    ext t
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hτx.2⟩⟩
  rw [hind_eq, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    hinter, ← setIntegral_congr_set Ioc_ae_eq_Icc, intervalIntegral.integral_of_le hτx.1]

/-- Fubini-type integration formula for `occupationMeasureUpTo`. -/
theorem integral_occupationMeasureUpTo {n : ℕ} {T τ : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    {μ₀ : Measure (StateSpace n)} (hμ₀ : SupportedOn X₀ μ₀) (hτ : τ ∈ Icc 0 T)
    {g : ℝ × StateSpace n → ℝ} (hg : ContinuousOn g (Icc 0 T ×ˢ X)) :
    ∫ z, g z ∂(occupationMeasureUpTo T τ X f μ₀) =
      ∫ x₀, (∫ t in (0 : ℝ)..τ, g (t, trajectory T X f x₀ t)) ∂μ₀ :=
  integral_occupationMeasureStop hT hX hf hinv hμ₀ measurable_const (fun _ _ ↦ hτ) hg

/-- Fubini-type integration formula for the full-horizon `occupationMeasure`. -/
theorem integral_occupationMeasure {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    {μ₀ : Measure (StateSpace n)} (hμ₀ : SupportedOn X₀ μ₀)
    {g : ℝ × StateSpace n → ℝ} (hg : ContinuousOn g (Icc 0 T ×ˢ X)) :
    ∫ z, g z ∂(occupationMeasure T X f μ₀) =
      ∫ x₀, (∫ t in (0 : ℝ)..T, g (t, trajectory T X f x₀ t)) ∂μ₀ :=
  integral_occupationMeasureUpTo hT hX hf hinv hμ₀ ⟨hT, le_rfl⟩ hg

/-- Integration formula for `terminalMeasureStop` against any function continuous on
`[0, T] × X`. -/
theorem integral_terminalMeasureStop {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    {τ : StateSpace n → ℝ} {μ₀ : Measure (StateSpace n)} (hμ₀ : SupportedOn X₀ μ₀)
    (hτ_meas : Measurable τ) (hτ_mem : ∀ x₀ ∈ X₀, τ x₀ ∈ Icc 0 T)
    {g : ℝ × StateSpace n → ℝ} (hg : ContinuousOn g (Icc 0 T ×ˢ X)) :
    ∫ z, g z ∂(terminalMeasureStop T τ X f μ₀) =
      ∫ x₀, g (τ x₀, trajectory T X f x₀ (τ x₀)) ∂μ₀ := by
  have hsupp := supportedOn_terminalMeasureStop hT hX hf hinv hμ₀ hτ_meas hτ_mem
  have hg_int : Integrable g (terminalMeasureStop T τ X f μ₀) :=
    hsupp.integrable_of_continuousOn (isCompact_Icc.prod hX) hg
  exact MeasureTheory.integral_map (aemeasurable_terminalStop_map X f hμ₀ hτ_meas hτ_mem)
    hg_int.aestronglyMeasurable

/-- Integration formula for `terminalMeasureAt` against any function continuous on `[0, T] × X`. -/
theorem integral_terminalMeasureAt {n : ℕ} {T τ : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    {μ₀ : Measure (StateSpace n)} (hμ₀ : SupportedOn X₀ μ₀) (hτ : τ ∈ Icc 0 T)
    {g : ℝ × StateSpace n → ℝ} (hg : ContinuousOn g (Icc 0 T ×ˢ X)) :
    ∫ z, g z ∂(terminalMeasureAt T τ X f μ₀) =
      ∫ x₀, g (τ, trajectory T X f x₀ τ) ∂μ₀ :=
  integral_terminalMeasureStop hT hX hf hinv hμ₀ measurable_const (fun _ _ ↦ hτ) hg

/-- Integration formula for `terminalStateMeasure` against any function continuous on `X`. -/
theorem integral_terminalStateMeasure {n : ℕ} {T τ : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    {μ₀ : Measure (StateSpace n)} (hμ₀ : SupportedOn X₀ μ₀) (hτ : τ ∈ Icc 0 T)
    {g : StateSpace n → ℝ} (hg : ContinuousOn g X) :
    ∫ x, g x ∂(terminalStateMeasure T τ X f μ₀) =
      ∫ x₀, g (trajectory T X f x₀ τ) ∂μ₀ := by
  have hsupp := supportedOn_terminalStateMeasure hT hX hf hinv hμ₀ hτ
  have hg_int : Integrable g (terminalStateMeasure T τ X f μ₀) :=
    hsupp.integrable_of_continuousOn hX hg
  exact MeasureTheory.integral_map (measurable_trajectory_at hT hX hf hτ).aemeasurable
    hg_int.aestronglyMeasurable

/-- Real-valued mass assigned by `terminalMeasureAt` to `Set.univ ×ˢ K` equals the `μ₀`-measure
of initial states reaching `K` at time `τ`. -/
theorem terminalMeasureAt_univ_prod {n : ℕ} {T τ : ℝ} {X : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {μ₀ : Measure (StateSpace n)}
    {K : Set (StateSpace n)} (hK : MeasurableSet K) (hτ : τ ∈ Icc 0 T) :
    (terminalMeasureAt T τ X f μ₀).real (Set.univ ×ˢ K) =
      μ₀.real {x₀ | trajectory T X f x₀ τ ∈ K} := by
  have hm : Measurable (fun x₀ ↦ (τ, trajectory T X f x₀ τ)) :=
    measurable_const.prodMk (measurable_trajectory_at_mem X f hτ)
  rw [terminalMeasureAt_def, terminalMeasureStop_def,
    map_measureReal_apply hm (MeasurableSet.univ.prod hK)]
  simp [Set.preimage]

/-- Real-valued mass assigned by `terminalMeasureStop` to `Set.univ ×ˢ K` equals the
`μ₀`-measure of initial states whose trajectories lie in `K` at stopping time `τ x₀`. -/
theorem terminalMeasureStop_univ_prod {n : ℕ} {T : ℝ} {X X₀ : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {τ : StateSpace n → ℝ}
    {μ₀ : Measure (StateSpace n)} {K : Set (StateSpace n)}
    (hμ₀ : SupportedOn X₀ μ₀) (hτ_meas : Measurable τ)
    (hτ_mem : ∀ x₀ ∈ X₀, τ x₀ ∈ Icc 0 T) (hK : MeasurableSet K) :
    (terminalMeasureStop T τ X f μ₀).real (Set.univ ×ˢ K) =
      μ₀.real {x₀ | trajectory T X f x₀ (τ x₀) ∈ K} := by
  rw [terminalMeasureStop_def,
    map_measureReal_apply_of_aemeasurable
      (aemeasurable_terminalStop_map X f hμ₀ hτ_meas hτ_mem) (MeasurableSet.univ.prod hK)]
  simp [Set.preimage]

/-! ### 3. Weak Liouville Equations -/

/-- Stopping-time weak Liouville equation for `C^1` test functions on an open neighborhood `U` of
`[0, T] × X`. -/
theorem liouville_weak_stop {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X X₀ : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) {τ : StateSpace n → ℝ} {μ₀ : Measure (StateSpace n)}
    (hμ₀ : SupportedOn X₀ μ₀) (hτ_meas : Measurable τ) (hτ_mem : ∀ x₀ ∈ X₀, τ x₀ ∈ Icc 0 T)
    {U : Set (ℝ × StateSpace n)} (hU : IsOpen U) (hUsub : Icc 0 T ×ˢ X ⊆ U)
    {v : ℝ × StateSpace n → ℝ} (hv : ContDiffOn ℝ 1 v U) :
    ∫ z, v z ∂(terminalMeasureStop T τ X f μ₀) - ∫ x, v (0, x) ∂μ₀ =
      ∫ z, lieDeriv f v z.1 z.2 ∂(occupationMeasureStop T τ X f μ₀) := by
  have hv_cont : ContinuousOn v (Icc 0 T ×ˢ X) := hv.continuousOn.mono hUsub
  have hlie_cont : ContinuousOn (Function.uncurry (lieDeriv f v)) (Icc 0 T ×ˢ X) :=
    continuousOn_lieDeriv hU hv hUsub hf.continuousOn
  have hterm : ∫ z, v z ∂(terminalMeasureStop T τ X f μ₀) =
      ∫ x₀, v (τ x₀, trajectory T X f x₀ (τ x₀)) ∂μ₀ :=
    integral_terminalMeasureStop hT hX hf hinv hμ₀ hτ_meas hτ_mem hv_cont
  have hocc : ∫ z, lieDeriv f v z.1 z.2 ∂(occupationMeasureStop T τ X f μ₀) =
      ∫ x₀, (∫ t in (0 : ℝ)..τ x₀, lieDeriv f v t (trajectory T X f x₀ t)) ∂μ₀ :=
    integral_occupationMeasureStop hT hX hf hinv hμ₀ hτ_meas hτ_mem hlie_cont
  have hsupp_term := supportedOn_terminalMeasureStop hT hX hf hinv hμ₀ hτ_meas hτ_mem
  have hv_int_term : Integrable v (terminalMeasureStop T τ X f μ₀) :=
    hsupp_term.integrable_of_continuousOn (isCompact_Icc.prod hX) hv_cont
  have hv_int_end : Integrable (fun x₀ ↦ v (τ x₀, trajectory T X f x₀ (τ x₀))) μ₀ :=
    (integrable_map_measure hv_int_term.aestronglyMeasurable
      (aemeasurable_terminalStop_map X f hμ₀ hτ_meas hτ_mem)).mp hv_int_term
  have hX₀_sub : X₀ ⊆ X := fun x₀ hx₀ ↦ by
    simpa [trajectory_init] using trajectory_mem_of_mem hT hX hf hinv hx₀ ⟨le_rfl, hT⟩
  have hμ₀_X : SupportedOn X μ₀ := hμ₀.mono hX₀_sub
  have hv0_cont : ContinuousOn (fun x ↦ v (0, x)) X :=
    hv_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦
      ⟨⟨le_rfl, hT⟩, hx⟩
  have hv0_int : Integrable (fun x ↦ v (0, x)) μ₀ :=
    hμ₀_X.integrable_of_continuousOn hX hv0_cont
  rw [hterm, hocc, ← integral_sub hv_int_end hv0_int]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hμ₀.2] with x₀ hx₀
  have hτx := hτ_mem x₀ hx₀
  have hderiv : ∀ t ∈ uIcc 0 (τ x₀),
      HasDerivAt (fun s ↦ v (s, trajectory T X f x₀ s))
        (lieDeriv f v t (trajectory T X f x₀ t)) t := by
    intro t ht
    rw [uIcc_of_le hτx.1] at ht
    exact hasDerivAt_comp_trajectory_of_invariant hT hX hf hinv hx₀ ⟨ht.1, ht.2.trans hτx.2⟩
      hU hUsub hv
  have hint_t : IntervalIntegrable (fun t ↦ lieDeriv f v t (trajectory T X f x₀ t))
      volume 0 (τ x₀) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hτx.1 ?_
    have htraj_cont : ContinuousOn (fun t : ℝ ↦ (t, trajectory T X f x₀ t)) (Icc 0 (τ x₀)) :=
      (continuousOn_id.prodMk ((continuousOn_trajectory hT hX hf).comp
        (continuousOn_id.prodMk continuousOn_const) fun t ht ↦
        ⟨⟨ht.1, ht.2.trans hτx.2⟩, mem_univ x₀⟩))
    exact hlie_cont.comp htraj_cont fun t ht ↦
      ⟨⟨ht.1, ht.2.trans hτx.2⟩, trajectory_mem_of_mem hT hX hf hinv hx₀ ⟨ht.1, ht.2.trans hτx.2⟩⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_t, trajectory_init]

/-- Partial-horizon weak Liouville equation at constant time `τ ∈ [0, T]`. -/
theorem liouville_weak_at {n : ℕ} {T τ : ℝ} (hT : 0 ≤ T) {X X₀ : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) {μ₀ : Measure (StateSpace n)} (hμ₀ : SupportedOn X₀ μ₀)
    (hτ : τ ∈ Icc 0 T) {U : Set (ℝ × StateSpace n)} (hU : IsOpen U) (hUsub : Icc 0 T ×ˢ X ⊆ U)
    {v : ℝ × StateSpace n → ℝ} (hv : ContDiffOn ℝ 1 v U) :
    ∫ z, v z ∂(terminalMeasureAt T τ X f μ₀) - ∫ x, v (0, x) ∂μ₀ =
      ∫ z, lieDeriv f v z.1 z.2 ∂(occupationMeasureUpTo T τ X f μ₀) :=
  liouville_weak_stop hT hX hf hinv hμ₀ measurable_const (fun _ _ ↦ hτ) hU hUsub hv

/-- Full-horizon weak Liouville equation linking `terminalStateMeasure T T X f μ₀`, `μ₀`, and
`occupationMeasure T X f μ₀`. -/
theorem liouville_weak_fixed {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X X₀ : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) {μ₀ : Measure (StateSpace n)} (hμ₀ : SupportedOn X₀ μ₀)
    {U : Set (ℝ × StateSpace n)} (hU : IsOpen U) (hUsub : Icc 0 T ×ˢ X ⊆ U)
    {v : ℝ × StateSpace n → ℝ} (hv : ContDiffOn ℝ 1 v U) :
    ∫ x, v (T, x) ∂(terminalStateMeasure T T X f μ₀) - ∫ x, v (0, x) ∂μ₀ =
      ∫ z, lieDeriv f v z.1 z.2 ∂(occupationMeasure T X f μ₀) := by
  have hv_cont : ContinuousOn v (Icc 0 T ×ˢ X) := hv.continuousOn.mono hUsub
  have hvT_cont : ContinuousOn (fun x ↦ v (T, x)) X :=
    hv_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦
      ⟨⟨hT, le_rfl⟩, hx⟩
  have h1 : ∫ x, v (T, x) ∂(terminalStateMeasure T T X f μ₀) =
      ∫ z, v z ∂(terminalMeasureAt T T X f μ₀) := by
    rw [integral_terminalStateMeasure hT hX hf hinv hμ₀ ⟨hT, le_rfl⟩ hvT_cont,
      integral_terminalMeasureAt hT hX hf hinv hμ₀ ⟨hT, le_rfl⟩ hv_cont]
  rw [h1, occupationMeasure_def]
  exact liouville_weak_at hT hX hf hinv hμ₀ ⟨hT, le_rfl⟩ hU hUsub hv

/-- Stopping-time weak Liouville equation for globally `C^1` test functions. -/
theorem liouville_weak_stop_of_contDiff {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X X₀ : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) {τ : StateSpace n → ℝ} {μ₀ : Measure (StateSpace n)}
    (hμ₀ : SupportedOn X₀ μ₀) (hτ_meas : Measurable τ) (hτ_mem : ∀ x₀ ∈ X₀, τ x₀ ∈ Icc 0 T)
    {v : ℝ × StateSpace n → ℝ} (hv : ContDiff ℝ 1 v) :
    ∫ z, v z ∂(terminalMeasureStop T τ X f μ₀) - ∫ x, v (0, x) ∂μ₀ =
      ∫ z, lieDeriv f v z.1 z.2 ∂(occupationMeasureStop T τ X f μ₀) :=
  liouville_weak_stop hT hX hf hinv hμ₀ hτ_meas hτ_mem isOpen_univ (subset_univ _) hv.contDiffOn

/-- Partial-horizon weak Liouville equation for globally `C^1` test functions at constant time
`τ ∈ [0, T]`. -/
theorem liouville_weak_at_of_contDiff {n : ℕ} {T τ : ℝ} (hT : 0 ≤ T) {X X₀ : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) {μ₀ : Measure (StateSpace n)} (hμ₀ : SupportedOn X₀ μ₀)
    (hτ : τ ∈ Icc 0 T) {v : ℝ × StateSpace n → ℝ} (hv : ContDiff ℝ 1 v) :
    ∫ z, v z ∂(terminalMeasureAt T τ X f μ₀) - ∫ x, v (0, x) ∂μ₀ =
      ∫ z, lieDeriv f v z.1 z.2 ∂(occupationMeasureUpTo T τ X f μ₀) :=
  liouville_weak_at hT hX hf hinv hμ₀ hτ isOpen_univ (subset_univ _) hv.contDiffOn

/-- Full-horizon weak Liouville equation for globally `C^1` test functions. -/
theorem liouville_weak_fixed_of_contDiff {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    {μ₀ : Measure (StateSpace n)} (hμ₀ : SupportedOn X₀ μ₀)
    {v : ℝ × StateSpace n → ℝ} (hv : ContDiff ℝ 1 v) :
    ∫ x, v (T, x) ∂(terminalStateMeasure T T X f μ₀) - ∫ x, v (0, x) ∂μ₀ =
      ∫ z, lieDeriv f v z.1 z.2 ∂(occupationMeasure T X f μ₀) :=
  liouville_weak_fixed hT hX hf hinv hμ₀ isOpen_univ (subset_univ _) hv.contDiffOn

end

end Papers.arxiv_2608_20121
