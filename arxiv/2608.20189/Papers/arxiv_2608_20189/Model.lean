module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diego Guevara, Sabrina Roscani, Piotr Rybka, and Vaughan Voller, "On the closed solution of a
problem coupling fluid infiltration with a hydration reaction", arXiv:2608.20189,
https://arxiv.org/abs/2608.20189. Original paper copyright (c) 2026 Diego Guevara, Sabrina
Roscani, Piotr Rybka, and Vaughan Voller, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2608_20189/README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Infiltration–Hydration Model, Scaling Equivalence, and Arrival-Time Inverse

Formalization of the dimensional and dimensionless free-boundary problem for fluid infiltration
coupled with a first-order hydration reaction (Sections 1 and 2 of Guevara, Roscani, Rybka, and
Voller, `arXiv:2608.20189`), together with the general arrival-time inverse API for a strictly
increasing continuous infiltration front.

## Main declarations

- `Papers.arxiv_2608_20189.saturatedRegion`: the space-time saturated domain
  $Q = \{(x, t) \in \mathbb{R}^2 : t > 0,\, 0 \le x \le s(t)\}$.
- `Papers.arxiv_2608_20189.IsDimensionlessSol`: classical/quasi-steady solution
  predicate for the dimensionless problem (`\eqref{dim-prob}`), with extraction lemmas including
  positivity of the moving front, differentiability of the front, and $L^\infty(Q)$ membership of
  the hydration field $\overline{\Gamma}$.
- `Papers.arxiv_2608_20189.IsDimensionalInfiltrationSol`,
  `Papers.arxiv_2608_20189.lengthScale`,
  `Papers.arxiv_2608_20189.timeScale`,
  `Papers.arxiv_2608_20189.toDimensionlessFront`,
  `Papers.arxiv_2608_20189.toDimensionlessPressure`,
  `Papers.arxiv_2608_20189.toDimensionlessHydration`,
  `Papers.arxiv_2608_20189.toDimensionalFront`,
  `Papers.arxiv_2608_20189.toDimensionalPressure`,
  `Papers.arxiv_2608_20189.toDimensionalConcentration`,
  `Papers.arxiv_2608_20189.isDimensionalInfiltrationSol_iff_isDimensionlessSol`:
  dimensional formulation, characteristic scales, invertible rescalings, and full equivalence with
  the dimensionless problem for $Y = \nu C_0$.
- `Papers.arxiv_2608_20189.arrivalTime`: arrival-time inverse $h(x) = s^{-1}(x)$ for a
  continuous strictly increasing front $s : [0, \infty) \to [0, \infty)$ with $s(0) = 0$ and
  $s(t) \to \infty$ as $t \to \infty$, with order, continuity, and derivative lemmas.

## Source correspondence

Corresponds to Sections 1 and 2 of `main__1_.tex` (lines 135–237),
including the dimensional Darcy–Stefan–reaction formulation, characteristic scales $\ell_*$ and
$t_*$, and dimensionless problem `\eqref{dim-prob}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_20189

open Filter MeasureTheory Set
open scoped Pointwise Topology

/-! ### Space-time saturated region -/

/-- The saturated space-time region $Q = \{(x, t) : t > 0 \land 0 \le x \le s(t)\}$ behind a
moving infiltration front `s`. -/
def saturatedRegion (s : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.2 ∧ 0 ≤ q.1 ∧ q.1 ≤ s q.2}

/-- Definitional unfolding for `saturatedRegion`. -/
lemma saturatedRegion_def (s : ℝ → ℝ) :
    saturatedRegion s = {q | 0 < q.2 ∧ 0 ≤ q.1 ∧ q.1 ≤ s q.2} :=
  rfl

@[simp, grind =]
lemma mem_saturatedRegion_iff {s : ℝ → ℝ} {q : ℝ × ℝ} :
    q ∈ saturatedRegion s ↔ 0 < q.2 ∧ 0 ≤ q.1 ∧ q.1 ≤ s q.2 :=
  Iff.rfl

/-- If `s` is continuous on `[0, ∞)`, then `saturatedRegion s` is Borel measurable. -/
lemma measurableSet_saturatedRegion {s : ℝ → ℝ} (hs : ContinuousOn s (Set.Ici 0)) :
    MeasurableSet (saturatedRegion s) := by
  classical
  let sExt : ℝ → ℝ := fun t ↦ if t ∈ Set.Ici (0 : ℝ) then s t else 0
  have hsExt : Measurable sExt :=
    hs.measurable_piecewise continuous_zero.continuousOn measurableSet_Ici
  have hEq : saturatedRegion s =
      {q : ℝ × ℝ | 0 < q.2} ∩ {q : ℝ × ℝ | 0 ≤ q.1} ∩ {q : ℝ × ℝ | q.1 ≤ sExt q.2} := by
    ext ⟨x, t⟩
    simp only [mem_saturatedRegion_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, sExt]
    constructor
    · rintro ⟨ht, hx, hxs⟩
      have ht0 : t ∈ Set.Ici (0 : ℝ) := ht.le
      exact ⟨⟨ht, hx⟩, by simpa [ht0] using hxs⟩
    · rintro ⟨⟨ht, hx⟩, hxs⟩
      have ht0 : t ∈ Set.Ici (0 : ℝ) := ht.le
      exact ⟨ht, hx, by simpa [ht0] using hxs⟩
  rw [hEq]
  refine ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_const measurable_fst)).inter ?_
  exact measurableSet_le measurable_fst (hsExt.comp measurable_snd)

/-! ### Dimensionless infiltration-hydration problem -/

/-- Solution predicate for the dimensionless quasi-steady infiltration–hydration problem with
porosity `φ` and hydration capacity `Y`, consisting of front `s`, pressure `p`, and hydration
degree `Γ`. -/
def IsDimensionlessSol (φ Y : ℝ) (s : ℝ → ℝ) (p Γ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn s (Set.Ici 0) ∧
  ContDiffOn ℝ 1 s (Set.Ioi 0) ∧
  s 0 = 0 ∧
  (∀ t > 0, 0 ≤ s t) ∧
  ContinuousOn (Function.uncurry p) (saturatedRegion s) ∧
  (∀ t > 0, ContDiffOn ℝ 2 (fun x ↦ p x t) (Set.Ioo 0 (s t))) ∧
  ContinuousOn (Function.uncurry Γ) (saturatedRegion s) ∧
  (∃ M : ℝ, ∀ x t, (x, t) ∈ saturatedRegion s → |Γ x t| ≤ M) ∧
  (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t),
    iteratedDeriv 2 (fun y ↦ p y t) x = 2 * Y * (1 - Γ x t)) ∧
  (∀ t > 0, HasDerivWithinAt (fun y ↦ p y t) (-2 * φ * deriv s t) (Set.Icc 0 (s t)) (s t)) ∧
  (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ Γ x τ) (1 - Γ x t) t) ∧
  (∀ t > 0, p 0 t = 1 ∧ p (s t) t = 0) ∧
  (∀ t > 0, Γ (s t) t = 0)

/-- Definitional unfolding for `IsDimensionlessSol`. -/
lemma isDimensionlessSol_def (φ Y : ℝ) (s : ℝ → ℝ) (p Γ : ℝ → ℝ → ℝ) :
    IsDimensionlessSol φ Y s p Γ = (
      ContinuousOn s (Set.Ici 0) ∧
      ContDiffOn ℝ 1 s (Set.Ioi 0) ∧
      s 0 = 0 ∧
      (∀ t > 0, 0 ≤ s t) ∧
      ContinuousOn (Function.uncurry p) (saturatedRegion s) ∧
      (∀ t > 0, ContDiffOn ℝ 2 (fun x ↦ p x t) (Set.Ioo 0 (s t))) ∧
      ContinuousOn (Function.uncurry Γ) (saturatedRegion s) ∧
      (∃ M : ℝ, ∀ x t, (x, t) ∈ saturatedRegion s → |Γ x t| ≤ M) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t),
        iteratedDeriv 2 (fun y ↦ p y t) x = 2 * Y * (1 - Γ x t)) ∧
      (∀ t > 0, HasDerivWithinAt (fun y ↦ p y t) (-2 * φ * deriv s t) (Set.Icc 0 (s t)) (s t)) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ Γ x τ) (1 - Γ x t) t) ∧
      (∀ t > 0, p 0 t = 1 ∧ p (s t) t = 0) ∧
      (∀ t > 0, Γ (s t) t = 0)) :=
  rfl

@[simp, grind =]
lemma isDimensionlessSol_iff (φ Y : ℝ) (s : ℝ → ℝ) (p Γ : ℝ → ℝ → ℝ) :
    IsDimensionlessSol φ Y s p Γ ↔
      ContinuousOn s (Set.Ici 0) ∧
      ContDiffOn ℝ 1 s (Set.Ioi 0) ∧
      s 0 = 0 ∧
      (∀ t > 0, 0 ≤ s t) ∧
      ContinuousOn (Function.uncurry p) (saturatedRegion s) ∧
      (∀ t > 0, ContDiffOn ℝ 2 (fun x ↦ p x t) (Set.Ioo 0 (s t))) ∧
      ContinuousOn (Function.uncurry Γ) (saturatedRegion s) ∧
      (∃ M : ℝ, ∀ x t, (x, t) ∈ saturatedRegion s → |Γ x t| ≤ M) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t),
        iteratedDeriv 2 (fun y ↦ p y t) x = 2 * Y * (1 - Γ x t)) ∧
      (∀ t > 0, HasDerivWithinAt (fun y ↦ p y t) (-2 * φ * deriv s t) (Set.Icc 0 (s t)) (s t)) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ Γ x τ) (1 - Γ x t) t) ∧
      (∀ t > 0, p 0 t = 1 ∧ p (s t) t = 0) ∧
      (∀ t > 0, Γ (s t) t = 0) :=
  Iff.rfl

namespace IsDimensionlessSol

variable {φ Y : ℝ} {s : ℝ → ℝ} {p Γ : ℝ → ℝ → ℝ}

/-- Continuity of the moving front `s` on `[0, ∞)`. -/
lemma continuousOn_front (h : IsDimensionlessSol φ Y s p Γ) :
    ContinuousOn s (Set.Ici 0) :=
  h.1

/-- `C¹` regularity of the moving front `s` on `(0, ∞)`. -/
lemma contDiffOn_front (h : IsDimensionlessSol φ Y s p Γ) :
    ContDiffOn ℝ 1 s (Set.Ioi 0) :=
  h.2.1

/-- Initial front position `s 0 = 0`. -/
lemma front_zero (h : IsDimensionlessSol φ Y s p Γ) : s 0 = 0 :=
  h.2.2.1

/-- Nonnegativity of the moving front `s t` for `t > 0`. -/
lemma front_nonneg (h : IsDimensionlessSol φ Y s p Γ) {t : ℝ} (ht : 0 < t) : 0 ≤ s t :=
  h.2.2.2.1 t ht

/-- Joint continuity of the pressure field on the saturated region. -/
lemma continuousOn_pressure (h : IsDimensionlessSol φ Y s p Γ) :
    ContinuousOn (Function.uncurry p) (saturatedRegion s) :=
  h.2.2.2.2.1

/-- Spatial `C²` regularity of `p (·, t)` on `(0, s t)` for `t > 0`. -/
lemma contDiffOn_pressure (h : IsDimensionlessSol φ Y s p Γ) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ 2 (fun x ↦ p x t) (Set.Ioo 0 (s t)) :=
  h.2.2.2.2.2.1 t ht

/-- Joint continuity of the hydration field on the saturated region. -/
lemma continuousOn_hydration (h : IsDimensionlessSol φ Y s p Γ) :
    ContinuousOn (Function.uncurry Γ) (saturatedRegion s) :=
  h.2.2.2.2.2.2.1

/-- Uniform `L^∞` bound on the hydration field over the saturated region. -/
lemma exists_bound_hydration (h : IsDimensionlessSol φ Y s p Γ) :
    ∃ M : ℝ, ∀ x t, (x, t) ∈ saturatedRegion s → |Γ x t| ≤ M :=
  h.2.2.2.2.2.2.2.1

/-- Dimensionless Darcy–reaction elliptic equation `p_xx = 2 Y (1 - Γ)` on `(0, s t)`. -/
lemma pressure_second_deriv (h : IsDimensionlessSol φ Y s p Γ) {t : ℝ} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (s t)) :
    iteratedDeriv 2 (fun y ↦ p y t) x = 2 * Y * (1 - Γ x t) :=
  h.2.2.2.2.2.2.2.2.1 t ht x hx

/-- Dimensionless Stefan condition at the moving front `x = s t`. -/
lemma stefan_cond (h : IsDimensionlessSol φ Y s p Γ) {t : ℝ} (ht : 0 < t) :
    HasDerivWithinAt (fun y ↦ p y t) (-2 * φ * deriv s t) (Set.Icc 0 (s t)) (s t) :=
  h.2.2.2.2.2.2.2.2.2.1 t ht

/-- Dimensionless first-order hydration reaction ODE `Γ_t = 1 - Γ` on `(0, s t)`. -/
lemma hasDerivAt_hydration (h : IsDimensionlessSol φ Y s p Γ) {t : ℝ} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (s t)) :
    HasDerivAt (fun τ ↦ Γ x τ) (1 - Γ x t) t :=
  h.2.2.2.2.2.2.2.2.2.2.1 t ht x hx

/-- Boundary values `p 0 t = 1` and `p (s t) t = 0` for `t > 0`. -/
lemma pressure_bc (h : IsDimensionlessSol φ Y s p Γ) {t : ℝ} (ht : 0 < t) :
    p 0 t = 1 ∧ p (s t) t = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 t ht

/-- Inlet pressure `p 0 t = 1` for `t > 0`. -/
lemma pressure_zero_left (h : IsDimensionlessSol φ Y s p Γ) {t : ℝ} (ht : 0 < t) :
    p 0 t = 1 :=
  (h.pressure_bc ht).1

/-- Zero pressure `p (s t) t = 0` at the moving front for `t > 0`. -/
lemma pressure_at_front (h : IsDimensionlessSol φ Y s p Γ) {t : ℝ} (ht : 0 < t) :
    p (s t) t = 0 :=
  (h.pressure_bc ht).2

/-- Zero hydration degree `Γ (s t) t = 0` at the moving front for `t > 0`. -/
lemma hydration_at_front (h : IsDimensionlessSol φ Y s p Γ) {t : ℝ} (ht : 0 < t) :
    Γ (s t) t = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2 t ht

/-- Strict positivity `0 < s t` of the moving front for every `t > 0`, deduced from `0 ≤ s t`
and the incompatible boundary values `p 0 t = 1` and `p (s t) t = 0`. -/
theorem front_pos (h : IsDimensionlessSol φ Y s p Γ) {t : ℝ} (ht : 0 < t) : 0 < s t := by
  have h0 : 0 ≤ s t := h.front_nonneg ht
  have hne : s t ≠ 0 := by
    intro hs0
    have hbc := h.pressure_bc ht
    rw [hs0, hbc.1] at hbc
    exact one_ne_zero hbc.2
  exact lt_of_le_of_ne h0 hne.symm

/-- Differentiability of `s` at every `t > 0` with derivative `deriv s t`. -/
theorem hasDerivAt_front (h : IsDimensionlessSol φ Y s p Γ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt s (deriv s t) t :=
  ((h.contDiffOn_front.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt

/-- Spatial continuity of `p (·, t)` on `[0, s t]` for every `t > 0`. -/
lemma continuousOn_pressure_slice (h : IsDimensionlessSol φ Y s p Γ) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun x ↦ p x t) (Set.Icc 0 (s t)) := by
  have hmap : Set.MapsTo (fun x : ℝ ↦ (x, t)) (Set.Icc 0 (s t)) (saturatedRegion s) :=
    fun _ hx ↦ ⟨ht, hx.1, hx.2⟩
  exact h.continuousOn_pressure.comp (continuous_id.prodMk continuous_const).continuousOn hmap

/-- Spatial continuity of `Γ (·, t)` on `[0, s t]` for every `t > 0`. -/
lemma continuousOn_hydration_slice (h : IsDimensionlessSol φ Y s p Γ) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun x ↦ Γ x t) (Set.Icc 0 (s t)) := by
  have hmap : Set.MapsTo (fun x : ℝ ↦ (x, t)) (Set.Icc 0 (s t)) (saturatedRegion s) :=
    fun _ hx ↦ ⟨ht, hx.1, hx.2⟩
  exact h.continuousOn_hydration.comp (continuous_id.prodMk continuous_const).continuousOn hmap

/-- Measurability of the saturated region `saturatedRegion s`. -/
lemma measurableSet_saturatedRegion (h : IsDimensionlessSol φ Y s p Γ) :
    MeasurableSet (saturatedRegion s) :=
  Papers.arxiv_2608_20189.measurableSet_saturatedRegion h.continuousOn_front

/-- `L^∞` membership of `Function.uncurry Γ` on the restricted Lebesgue measure over
`saturatedRegion s`. -/
theorem memLp_top_hydration (h : IsDimensionlessSol φ Y s p Γ) :
    MemLp (Function.uncurry Γ) ⊤ (volume.restrict (saturatedRegion s)) := by
  obtain ⟨M, hM⟩ := h.exists_bound_hydration
  have hs_meas : MeasurableSet (saturatedRegion s) := h.measurableSet_saturatedRegion
  refine memLp_top_of_bound (h.continuousOn_hydration.aestronglyMeasurable hs_meas) M ?_
  refine ae_restrict_of_forall_mem hs_meas ?_
  rintro ⟨x, t⟩ hqt
  simpa [Real.norm_eq_abs, Function.uncurry] using hM x t hqt

end IsDimensionlessSol

/-! ### Dimensional infiltration-hydration problem and scaling equivalence -/

/-- Solution predicate for the dimensional infiltration–hydration problem with permeability `κ`,
viscosity `μ`, inlet pressure `p₀`, reaction rate `k`, initial reactant concentration `C₀`,
reactant molar volume `ν`, and porosity `φ`. -/
def IsDimensionalInfiltrationSol (κ μ p₀ k C₀ ν φ : ℝ) (s : ℝ → ℝ)
    (p C : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn s (Set.Ici 0) ∧
  ContDiffOn ℝ 1 s (Set.Ioi 0) ∧
  s 0 = 0 ∧
  (∀ t > 0, 0 ≤ s t) ∧
  ContinuousOn (Function.uncurry p) (saturatedRegion s) ∧
  (∀ t > 0, ContDiffOn ℝ 2 (fun x ↦ p x t) (Set.Ioo 0 (s t))) ∧
  ContinuousOn (Function.uncurry C) (saturatedRegion s) ∧
  (∃ M : ℝ, ∀ x t, (x, t) ∈ saturatedRegion s → |C x t| ≤ M) ∧
  (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t),
    (κ / μ) * iteratedDeriv 2 (fun y ↦ p y t) x = ν * k * C x t) ∧
  (∀ t > 0,
    HasDerivWithinAt (fun y ↦ p y t) (-(μ / κ) * φ * deriv s t) (Set.Icc 0 (s t)) (s t)) ∧
  (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ C x τ) (-k * C x t) t) ∧
  (∀ t > 0, p 0 t = p₀ ∧ p (s t) t = 0) ∧
  (∀ t > 0, C (s t) t = C₀)

/-- Definitional unfolding for `IsDimensionalInfiltrationSol`. -/
lemma isDimensionalInfiltrationSol_def (κ μ p₀ k C₀ ν φ : ℝ) (s : ℝ → ℝ)
    (p C : ℝ → ℝ → ℝ) :
    IsDimensionalInfiltrationSol κ μ p₀ k C₀ ν φ s p C = (
      ContinuousOn s (Set.Ici 0) ∧
      ContDiffOn ℝ 1 s (Set.Ioi 0) ∧
      s 0 = 0 ∧
      (∀ t > 0, 0 ≤ s t) ∧
      ContinuousOn (Function.uncurry p) (saturatedRegion s) ∧
      (∀ t > 0, ContDiffOn ℝ 2 (fun x ↦ p x t) (Set.Ioo 0 (s t))) ∧
      ContinuousOn (Function.uncurry C) (saturatedRegion s) ∧
      (∃ M : ℝ, ∀ x t, (x, t) ∈ saturatedRegion s → |C x t| ≤ M) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t),
        (κ / μ) * iteratedDeriv 2 (fun y ↦ p y t) x = ν * k * C x t) ∧
      (∀ t > 0,
        HasDerivWithinAt (fun y ↦ p y t) (-(μ / κ) * φ * deriv s t) (Set.Icc 0 (s t)) (s t)) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ C x τ) (-k * C x t) t) ∧
      (∀ t > 0, p 0 t = p₀ ∧ p (s t) t = 0) ∧
      (∀ t > 0, C (s t) t = C₀)) :=
  rfl

@[simp, grind =]
lemma isDimensionalInfiltrationSol_iff (κ μ p₀ k C₀ ν φ : ℝ) (s : ℝ → ℝ)
    (p C : ℝ → ℝ → ℝ) :
    IsDimensionalInfiltrationSol κ μ p₀ k C₀ ν φ s p C ↔
      ContinuousOn s (Set.Ici 0) ∧
      ContDiffOn ℝ 1 s (Set.Ioi 0) ∧
      s 0 = 0 ∧
      (∀ t > 0, 0 ≤ s t) ∧
      ContinuousOn (Function.uncurry p) (saturatedRegion s) ∧
      (∀ t > 0, ContDiffOn ℝ 2 (fun x ↦ p x t) (Set.Ioo 0 (s t))) ∧
      ContinuousOn (Function.uncurry C) (saturatedRegion s) ∧
      (∃ M : ℝ, ∀ x t, (x, t) ∈ saturatedRegion s → |C x t| ≤ M) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t),
        (κ / μ) * iteratedDeriv 2 (fun y ↦ p y t) x = ν * k * C x t) ∧
      (∀ t > 0,
        HasDerivWithinAt (fun y ↦ p y t) (-(μ / κ) * φ * deriv s t) (Set.Icc 0 (s t)) (s t)) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ C x τ) (-k * C x t) t) ∧
      (∀ t > 0, p 0 t = p₀ ∧ p (s t) t = 0) ∧
      (∀ t > 0, C (s t) t = C₀) :=
  Iff.rfl

namespace IsDimensionalInfiltrationSol

variable {κ μ p₀ k C₀ ν φ : ℝ} {s : ℝ → ℝ} {p C : ℝ → ℝ → ℝ}

/-- Strict positivity `0 < s t` of the moving front for `t > 0` when `p₀ ≠ 0`. -/
theorem front_pos (h : IsDimensionalInfiltrationSol κ μ p₀ k C₀ ν φ s p C)
    (hp₀ : p₀ ≠ 0) {t : ℝ} (ht : 0 < t) : 0 < s t := by
  have h0 : 0 ≤ s t := h.2.2.2.1 t ht
  have hne : s t ≠ 0 := by
    intro hs0
    have hbc := h.2.2.2.2.2.2.2.2.2.2.2.1 t ht
    rw [hs0, hbc.1] at hbc
    exact hp₀ hbc.2
  exact lt_of_le_of_ne h0 hne.symm

/-- Differentiability of the dimensional front `s` at every `t > 0`. -/
theorem hasDerivAt_front (h : IsDimensionalInfiltrationSol κ μ p₀ k C₀ ν φ s p C)
    {t : ℝ} (ht : 0 < t) : HasDerivAt s (deriv s t) t :=
  ((h.2.1.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt

/-- `L^∞` membership of `Function.uncurry C` on the restricted Lebesgue measure over
`saturatedRegion s`. -/
theorem memLp_top_concentration (h : IsDimensionalInfiltrationSol κ μ p₀ k C₀ ν φ s p C) :
    MemLp (Function.uncurry C) ⊤ (volume.restrict (saturatedRegion s)) := by
  obtain ⟨M, hM⟩ := h.2.2.2.2.2.2.2.1
  have hs_meas := measurableSet_saturatedRegion h.1
  refine memLp_top_of_bound (h.2.2.2.2.2.2.1.aestronglyMeasurable hs_meas) M ?_
  refine ae_restrict_of_forall_mem hs_meas ?_
  rintro ⟨x, t⟩ hqt
  simpa [Real.norm_eq_abs, Function.uncurry] using hM x t hqt

end IsDimensionalInfiltrationSol

/-- Characteristic length scale $\ell_* = \sqrt{2 (\kappa / \mu) (p_0 / k)}$. -/
def lengthScale (κ μ p₀ k : ℝ) : ℝ :=
  Real.sqrt (2 * (κ / μ) * (p₀ / k))

/-- Definitional unfolding for `lengthScale`. -/
lemma lengthScale_def (κ μ p₀ k : ℝ) :
    lengthScale κ μ p₀ k = Real.sqrt (2 * (κ / μ) * (p₀ / k)) :=
  rfl

/-- Positivity of the characteristic length scale when `κ, μ, p₀, k > 0`. -/
lemma lengthScale_pos {κ μ p₀ k : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hp₀ : 0 < p₀) (hk : 0 < k) :
    0 < lengthScale κ μ p₀ k :=
  Real.sqrt_pos.mpr (by positivity)

/-- Square of the characteristic length scale when `κ, μ, p₀, k > 0`. -/
lemma lengthScale_sq {κ μ p₀ k : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hp₀ : 0 < p₀) (hk : 0 < k) :
    lengthScale κ μ p₀ k ^ 2 = 2 * (κ / μ) * (p₀ / k) :=
  Real.sq_sqrt (by positivity)

/-- Characteristic reaction time scale $t_* = 1 / k$. -/
def timeScale (k : ℝ) : ℝ :=
  1 / k

/-- Definitional unfolding for `timeScale`. -/
lemma timeScale_def (k : ℝ) : timeScale k = 1 / k :=
  rfl

/-- Positivity of the characteristic time scale when `k > 0`. -/
lemma timeScale_pos {k : ℝ} (hk : 0 < k) : 0 < timeScale k :=
  one_div_pos.mpr hk

/-- Rescale a dimensional moving front `s` into the dimensionless front
$\overline{s}(\overline{t}) = s(t_* \overline{t}) / \ell_*$. -/
def toDimensionlessFront (κ μ p₀ k : ℝ) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  s (timeScale k * t) / lengthScale κ μ p₀ k

/-- Definitional unfolding for `toDimensionlessFront`. -/
lemma toDimensionlessFront_def (κ μ p₀ k : ℝ) (s : ℝ → ℝ) (t : ℝ) :
    toDimensionlessFront κ μ p₀ k s t = s (timeScale k * t) / lengthScale κ μ p₀ k :=
  rfl

/-- Rescale a dimensionless moving front `sbar` into the dimensional front
$s(t) = \ell_* \overline{s}(t / t_*)$. -/
def toDimensionalFront (κ μ p₀ k : ℝ) (sbar : ℝ → ℝ) (t : ℝ) : ℝ :=
  lengthScale κ μ p₀ k * sbar (t / timeScale k)

/-- Definitional unfolding for `toDimensionalFront`. -/
lemma toDimensionalFront_def (κ μ p₀ k : ℝ) (sbar : ℝ → ℝ) (t : ℝ) :
    toDimensionalFront κ μ p₀ k sbar t = lengthScale κ μ p₀ k * sbar (t / timeScale k) :=
  rfl

/-- Rescale a dimensional pressure field `p` into the dimensionless pressure
$\overline{p}(\overline{x}, \overline{t}) = p(\ell_* \overline{x}, t_* \overline{t}) / p_0$. -/
def toDimensionlessPressure (κ μ p₀ k : ℝ) (p : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  p (lengthScale κ μ p₀ k * x) (timeScale k * t) / p₀

/-- Definitional unfolding for `toDimensionlessPressure`. -/
lemma toDimensionlessPressure_def (κ μ p₀ k : ℝ) (p : ℝ → ℝ → ℝ) (x t : ℝ) :
    toDimensionlessPressure κ μ p₀ k p x t =
      p (lengthScale κ μ p₀ k * x) (timeScale k * t) / p₀ :=
  rfl

/-- Rescale a dimensionless pressure field `pbar` into the dimensional pressure
$p(x, t) = p_0 \overline{p}(x / \ell_*, t / t_*)$. -/
def toDimensionalPressure (κ μ p₀ k : ℝ) (pbar : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  p₀ * pbar (x / lengthScale κ μ p₀ k) (t / timeScale k)

/-- Definitional unfolding for `toDimensionalPressure`. -/
lemma toDimensionalPressure_def (κ μ p₀ k : ℝ) (pbar : ℝ → ℝ → ℝ) (x t : ℝ) :
    toDimensionalPressure κ μ p₀ k pbar x t =
      p₀ * pbar (x / lengthScale κ μ p₀ k) (t / timeScale k) :=
  rfl

/-- Transform a dimensional reactant concentration `C` into the dimensionless hydration degree
$\overline{\Gamma}(\overline{x}, \overline{t}) =
1 - C(\ell_* \overline{x}, t_* \overline{t}) / C_0$. -/
def toDimensionlessHydration (κ μ p₀ k C₀ : ℝ) (C : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  1 - C (lengthScale κ μ p₀ k * x) (timeScale k * t) / C₀

/-- Definitional unfolding for `toDimensionlessHydration`. -/
lemma toDimensionlessHydration_def (κ μ p₀ k C₀ : ℝ) (C : ℝ → ℝ → ℝ) (x t : ℝ) :
    toDimensionlessHydration κ μ p₀ k C₀ C x t =
      1 - C (lengthScale κ μ p₀ k * x) (timeScale k * t) / C₀ :=
  rfl

/-- Transform a dimensionless hydration degree `Γbar` into the dimensional reactant concentration
$C(x, t) = C_0 (1 - \overline{\Gamma}(x / \ell_*, t / t_*))$. -/
def toDimensionalConcentration (κ μ p₀ k C₀ : ℝ) (Γbar : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  C₀ * (1 - Γbar (x / lengthScale κ μ p₀ k) (t / timeScale k))

/-- Definitional unfolding for `toDimensionalConcentration`. -/
lemma toDimensionalConcentration_def (κ μ p₀ k C₀ : ℝ) (Γbar : ℝ → ℝ → ℝ) (x t : ℝ) :
    toDimensionalConcentration κ μ p₀ k C₀ Γbar x t =
      C₀ * (1 - Γbar (x / lengthScale κ μ p₀ k) (t / timeScale k)) :=
  rfl

@[simp]
lemma toDimensionalFront_toDimensionlessFront {κ μ p₀ k : ℝ} (hκ : 0 < κ) (hμ : 0 < μ)
    (hp₀ : 0 < p₀) (hk : 0 < k) (s : ℝ → ℝ) :
    toDimensionalFront κ μ p₀ k (toDimensionlessFront κ μ p₀ k s) = s := by
  have hℓ : lengthScale κ μ p₀ k ≠ 0 := (lengthScale_pos hκ hμ hp₀ hk).ne'
  have ht : timeScale k ≠ 0 := (timeScale_pos hk).ne'
  ext t
  simp [toDimensionalFront_def, toDimensionlessFront_def, mul_div_cancel₀ _ hℓ,
    mul_div_cancel₀ _ ht]

@[simp]
lemma toDimensionlessFront_toDimensionalFront {κ μ p₀ k : ℝ} (hκ : 0 < κ) (hμ : 0 < μ)
    (hp₀ : 0 < p₀) (hk : 0 < k) (sbar : ℝ → ℝ) :
    toDimensionlessFront κ μ p₀ k (toDimensionalFront κ μ p₀ k sbar) = sbar := by
  have hℓ : lengthScale κ μ p₀ k ≠ 0 := (lengthScale_pos hκ hμ hp₀ hk).ne'
  have ht : timeScale k ≠ 0 := (timeScale_pos hk).ne'
  ext t
  simp [toDimensionlessFront_def, toDimensionalFront_def, mul_div_cancel_left₀ _ hℓ,
    mul_div_cancel_left₀ _ ht]

@[simp]
lemma toDimensionalPressure_toDimensionlessPressure {κ μ p₀ k : ℝ} (hκ : 0 < κ) (hμ : 0 < μ)
    (hp₀ : 0 < p₀) (hk : 0 < k) (p : ℝ → ℝ → ℝ) :
    toDimensionalPressure κ μ p₀ k (toDimensionlessPressure κ μ p₀ k p) = p := by
  have hℓ : lengthScale κ μ p₀ k ≠ 0 := (lengthScale_pos hκ hμ hp₀ hk).ne'
  have ht : timeScale k ≠ 0 := (timeScale_pos hk).ne'
  ext x t
  simp [toDimensionalPressure_def, toDimensionlessPressure_def, mul_div_cancel₀ _ hℓ,
    mul_div_cancel₀ _ ht, mul_div_cancel₀ _ hp₀.ne']

@[simp]
lemma toDimensionlessPressure_toDimensionalPressure {κ μ p₀ k : ℝ} (hκ : 0 < κ) (hμ : 0 < μ)
    (hp₀ : 0 < p₀) (hk : 0 < k) (pbar : ℝ → ℝ → ℝ) :
    toDimensionlessPressure κ μ p₀ k (toDimensionalPressure κ μ p₀ k pbar) = pbar := by
  have hℓ : lengthScale κ μ p₀ k ≠ 0 := (lengthScale_pos hκ hμ hp₀ hk).ne'
  have ht : timeScale k ≠ 0 := (timeScale_pos hk).ne'
  ext x t
  simp [toDimensionlessPressure_def, toDimensionalPressure_def, mul_div_cancel_left₀ _ hℓ,
    mul_div_cancel_left₀ _ ht, mul_div_cancel_left₀ _ hp₀.ne']

@[simp]
lemma toDimensionalConcentration_toDimensionlessHydration {κ μ p₀ k C₀ : ℝ} (hκ : 0 < κ)
    (hμ : 0 < μ) (hp₀ : 0 < p₀) (hk : 0 < k) (hC₀ : 0 < C₀) (C : ℝ → ℝ → ℝ) :
    toDimensionalConcentration κ μ p₀ k C₀ (toDimensionlessHydration κ μ p₀ k C₀ C) = C := by
  have hℓ : lengthScale κ μ p₀ k ≠ 0 := (lengthScale_pos hκ hμ hp₀ hk).ne'
  have ht : timeScale k ≠ 0 := (timeScale_pos hk).ne'
  ext x t
  simp only [toDimensionalConcentration_def, toDimensionlessHydration_def,
    mul_div_cancel₀ _ hℓ, mul_div_cancel₀ _ ht]
  field_simp [hC₀.ne']
  ring

@[simp]
lemma toDimensionlessHydration_toDimensionalConcentration {κ μ p₀ k C₀ : ℝ} (hκ : 0 < κ)
    (hμ : 0 < μ) (hp₀ : 0 < p₀) (hk : 0 < k) (hC₀ : 0 < C₀) (Γbar : ℝ → ℝ → ℝ) :
    toDimensionlessHydration κ μ p₀ k C₀ (toDimensionalConcentration κ μ p₀ k C₀ Γbar) = Γbar := by
  have hℓ : lengthScale κ μ p₀ k ≠ 0 := (lengthScale_pos hκ hμ hp₀ hk).ne'
  have ht : timeScale k ≠ 0 := (timeScale_pos hk).ne'
  ext x t
  simp only [toDimensionlessHydration_def, toDimensionalConcentration_def,
    mul_div_cancel_left₀ _ hℓ, mul_div_cancel_left₀ _ ht]
  field_simp [hC₀.ne']
  ring

private lemma iteratedDeriv_comp_mul_left (n : ℕ) (f : ℝ → ℝ) (c x : ℝ) :
    iteratedDeriv n (fun y ↦ f (c * y)) x = c ^ n * iteratedDeriv n f (c * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun y ↦ f (c * y)) =
      (fun y ↦ c ^ n * iteratedDeriv n f (c * y)) from funext ih]
    rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, iteratedDeriv_succ, pow_succ]
    ring

private lemma mem_saturatedRegion_rescale_iff {s : ℝ → ℝ} {ℓ tStar : ℝ}
    (hℓ : 0 < ℓ) (ht : 0 < tStar) (q : ℝ × ℝ) :
    q ∈ saturatedRegion (fun τ ↦ s (tStar * τ) / ℓ) ↔
      (ℓ * q.1, tStar * q.2) ∈ saturatedRegion s := by
  simp only [mem_saturatedRegion_iff]
  constructor
  · rintro ⟨hq2, hq1, hqs⟩
    exact ⟨mul_pos ht hq2, mul_nonneg hℓ.le hq1, (le_div_iff₀' hℓ).mp hqs⟩
  · rintro ⟨htq, hxq, hxs⟩
    exact ⟨pos_of_mul_pos_right htq ht.le, nonneg_of_mul_nonneg_right hxq hℓ,
      (le_div_iff₀' hℓ).mpr hxs⟩

private lemma hasDerivAt_comp_mul_left_iff {g : ℝ → ℝ} {c t g' : ℝ} (hc : c ≠ 0) :
    HasDerivAt (fun τ ↦ g (c * τ)) (c * g') t ↔ HasDerivAt g g' (c * t) := by
  constructor
  · intro hg
    have hg' : HasDerivAt (fun τ ↦ g (c * τ)) (c * g') (c⁻¹ * (c * t)) := by
      simpa [inv_mul_cancel_left₀ hc] using hg
    have hcomp := hg'.comp (c * t) ((hasDerivAt_id (c * t)).const_mul c⁻¹)
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · simp [mul_inv_cancel_left₀ hc]
    · field_simp [hc]
  · intro hg
    exact (hg.comp t ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)

private lemma div_mem_Ioo_toDimensionlessFront {κ μ p₀ k : ℝ} (hκ : 0 < κ) (hμ : 0 < μ)
    (hp₀ : 0 < p₀) (hk : 0 < k) {s : ℝ → ℝ} {t x : ℝ} (hx : x ∈ Set.Ioo 0 (s t)) :
    x / lengthScale κ μ p₀ k ∈
      Set.Ioo 0 (toDimensionlessFront κ μ p₀ k s (t / timeScale k)) := by
  have hℓ : 0 < lengthScale κ μ p₀ k := lengthScale_pos hκ hμ hp₀ hk
  have ht : 0 < timeScale k := timeScale_pos hk
  refine ⟨div_pos hx.1 hℓ, ?_⟩
  rw [toDimensionlessFront_def, mul_div_cancel₀ _ ht.ne']
  exact div_lt_div_of_pos_right hx.2 hℓ

private lemma rescaled_front_regularity_iff {κ μ p₀ k : ℝ} (hκ : 0 < κ) (hμ : 0 < μ)
    (hp₀ : 0 < p₀) (hk : 0 < k) (s : ℝ → ℝ) :
    (ContinuousOn s (Set.Ici 0) ↔
      ContinuousOn (toDimensionlessFront κ μ p₀ k s) (Set.Ici 0)) ∧
    (ContDiffOn ℝ 1 s (Set.Ioi 0) ↔
      ContDiffOn ℝ 1 (toDimensionlessFront κ μ p₀ k s) (Set.Ioi 0)) ∧
    (s 0 = 0 ↔ toDimensionlessFront κ μ p₀ k s 0 = 0) ∧
    ((∀ t > 0, 0 ≤ s t) ↔ ∀ τ > 0, 0 ≤ toDimensionlessFront κ μ p₀ k s τ) := by
  let ℓ := lengthScale κ μ p₀ k
  let tStar := timeScale k
  have hℓ : 0 < ℓ := lengthScale_pos hκ hμ hp₀ hk
  have ht : 0 < tStar := timeScale_pos hk
  have hIci_f : Set.MapsTo (fun τ ↦ tStar * τ) (Set.Ici 0) (Set.Ici 0) :=
    fun _ hτ ↦ mul_nonneg ht.le hτ
  have hIci_b : Set.MapsTo (fun t ↦ t / tStar) (Set.Ici 0) (Set.Ici 0) :=
    fun _ ht0 ↦ div_nonneg ht0 ht.le
  have hIoi_f : Set.MapsTo (fun τ ↦ tStar * τ) (Set.Ioi 0) (Set.Ioi 0) :=
    fun _ hτ ↦ mul_pos ht hτ
  have hIoi_b : Set.MapsTo (fun t ↦ t / tStar) (Set.Ioi 0) (Set.Ioi 0) :=
    fun _ ht0 ↦ div_pos ht0 ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hs
      exact (hs.comp (continuous_const_mul tStar).continuousOn hIci_f).div_const ℓ
    · intro hsbar
      have hcomp := (hsbar.comp (continuous_id.div_const tStar).continuousOn hIci_b).const_mul ℓ
      refine hcomp.congr fun t _ ↦ ?_
      simp [toDimensionlessFront_def, ℓ, tStar, mul_div_cancel₀ _ ht.ne',
        mul_div_cancel₀ _ hℓ.ne']
  · constructor
    · intro hs
      exact (hs.comp (contDiff_const.mul contDiff_id).contDiffOn hIoi_f).div_const ℓ
    · intro hsbar
      have hcomp := (hsbar.comp (contDiff_id.div_const tStar).contDiffOn hIoi_b).const_smul ℓ
      refine hcomp.congr fun t _ ↦ ?_
      simp [toDimensionlessFront_def, ℓ, tStar, smul_eq_mul, mul_div_cancel₀ _ ht.ne',
        mul_div_cancel₀ _ hℓ.ne']
  · rw [toDimensionlessFront_def, mul_zero, div_eq_zero_iff]
    exact (or_iff_left (lengthScale_pos hκ hμ hp₀ hk).ne').symm
  · constructor
    · intro hs τ hτ
      exact div_nonneg (hs (tStar * τ) (mul_pos ht hτ)) hℓ.le
    · intro hsbar t ht0
      have h0 := hsbar (t / tStar) (div_pos ht0 ht)
      rw [toDimensionlessFront_def] at h0
      change 0 ≤ s (tStar * (t / tStar)) / ℓ at h0
      rw [mul_div_cancel₀ _ ht.ne', le_div_iff₀' hℓ] at h0
      linarith

private lemma rescaled_fields_regularity_iff {κ μ p₀ k C₀ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ)
    (hp₀ : 0 < p₀) (hk : 0 < k) (hC₀ : 0 < C₀) (s : ℝ → ℝ) (p C : ℝ → ℝ → ℝ) :
    (ContinuousOn (Function.uncurry p) (saturatedRegion s) ↔
      ContinuousOn (Function.uncurry (toDimensionlessPressure κ μ p₀ k p))
        (saturatedRegion (toDimensionlessFront κ μ p₀ k s))) ∧
    ((∀ t > 0, ContDiffOn ℝ 2 (fun x ↦ p x t) (Set.Ioo 0 (s t))) ↔
      ∀ τ > 0, ContDiffOn ℝ 2 (fun y ↦ toDimensionlessPressure κ μ p₀ k p y τ)
        (Set.Ioo 0 (toDimensionlessFront κ μ p₀ k s τ))) ∧
    (ContinuousOn (Function.uncurry C) (saturatedRegion s) ↔
      ContinuousOn (Function.uncurry (toDimensionlessHydration κ μ p₀ k C₀ C))
        (saturatedRegion (toDimensionlessFront κ μ p₀ k s))) ∧
    ((∃ M : ℝ, ∀ x t, (x, t) ∈ saturatedRegion s → |C x t| ≤ M) ↔
      ∃ M : ℝ, ∀ y τ, (y, τ) ∈ saturatedRegion (toDimensionlessFront κ μ p₀ k s) →
        |toDimensionlessHydration κ μ p₀ k C₀ C y τ| ≤ M) := by
  let ℓ := lengthScale κ μ p₀ k
  let tStar := timeScale k
  have hℓ : 0 < ℓ := lengthScale_pos hκ hμ hp₀ hk
  have ht : 0 < tStar := timeScale_pos hk
  have hmap_Q_fwd : Set.MapsTo (fun q : ℝ × ℝ ↦ (ℓ * q.1, tStar * q.2))
      (saturatedRegion (toDimensionlessFront κ μ p₀ k s)) (saturatedRegion s) := by
    intro q hq
    rw [show toDimensionlessFront κ μ p₀ k s = fun τ ↦ s (tStar * τ) / ℓ from rfl] at hq
    exact (mem_saturatedRegion_rescale_iff hℓ ht q).mp hq
  have hmap_Q_bwd : Set.MapsTo (fun q : ℝ × ℝ ↦ (q.1 / ℓ, q.2 / tStar))
      (saturatedRegion s) (saturatedRegion (toDimensionlessFront κ μ p₀ k s)) := by
    intro q hq
    rw [show toDimensionlessFront κ μ p₀ k s = fun τ ↦ s (tStar * τ) / ℓ from rfl,
      mem_saturatedRegion_rescale_iff hℓ ht]
    simpa [mul_div_cancel₀ _ hℓ.ne', mul_div_cancel₀ _ ht.ne'] using hq
  have hcont_mul : Continuous (fun q : ℝ × ℝ ↦ (ℓ * q.1, tStar * q.2)) :=
    (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
  have hcont_div : Continuous (fun q : ℝ × ℝ ↦ (q.1 / ℓ, q.2 / tStar)) :=
    (continuous_fst.div_const ℓ).prodMk (continuous_snd.div_const tStar)
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hp
      exact (hp.comp hcont_mul.continuousOn hmap_Q_fwd).div_const p₀
    · intro hpbar
      have hcomp := (hpbar.comp hcont_div.continuousOn hmap_Q_bwd).const_mul p₀
      refine hcomp.congr fun q _ ↦ ?_
      simp [toDimensionlessPressure_def, Function.uncurry, ℓ, tStar, mul_div_cancel₀ _ hℓ.ne',
        mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ hp₀.ne']
  · constructor
    · intro hp τ hτ
      have hmap : Set.MapsTo (fun y : ℝ ↦ ℓ * y)
          (Set.Ioo 0 (toDimensionlessFront κ μ p₀ k s τ)) (Set.Ioo 0 (s (tStar * τ))) :=
        fun y hy ↦ ⟨mul_pos hℓ hy.1, (lt_div_iff₀' hℓ).mp hy.2⟩
      exact ((hp _ (mul_pos ht hτ)).comp
        (contDiff_const.mul contDiff_id).contDiffOn hmap).div_const p₀
    · intro hpbar t ht0
      have hmap : Set.MapsTo (fun x : ℝ ↦ x / ℓ)
          (Set.Ioo 0 (s t)) (Set.Ioo 0 (toDimensionlessFront κ μ p₀ k s (t / tStar))) :=
        fun _ hx ↦ div_mem_Ioo_toDimensionlessFront hκ hμ hp₀ hk hx
      have hcomp := ((hpbar _ (div_pos ht0 ht)).comp
        (contDiff_id.div_const ℓ).contDiffOn hmap).const_smul p₀
      refine hcomp.congr fun x _ ↦ ?_
      simp [toDimensionlessPressure_def, ℓ, tStar, smul_eq_mul, mul_div_cancel₀ _ hℓ.ne',
        mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ hp₀.ne']
  · constructor
    · intro hC
      exact continuousOn_const.sub ((hC.comp hcont_mul.continuousOn hmap_Q_fwd).div_const C₀)
    · intro hΓ
      have hcomp :=
        ((continuousOn_const (c := (1 : ℝ))).sub
          (hΓ.comp hcont_div.continuousOn hmap_Q_bwd)).const_mul C₀
      refine hcomp.congr fun q _ ↦ ?_
      change C q.1 q.2 = C₀ * (1 - toDimensionlessHydration κ μ p₀ k C₀ C (q.1 / ℓ) (q.2 / tStar))
      rw [toDimensionlessHydration_def]
      dsimp [ℓ, tStar]
      rw [mul_div_cancel₀ _ (lengthScale_pos hκ hμ hp₀ hk).ne',
        mul_div_cancel₀ _ (timeScale_pos hk).ne']
      field_simp [hC₀.ne']
      ring
  · constructor
    · rintro ⟨M, hM⟩
      refine ⟨1 + M / C₀, fun y τ hq ↦ ?_⟩
      have hb := hM (ℓ * y) (tStar * τ) (hmap_Q_fwd hq)
      rw [toDimensionlessHydration_def]
      calc |1 - C (ℓ * y) (tStar * τ) / C₀|
        _ ≤ |1| + |C (ℓ * y) (tStar * τ) / C₀| := abs_sub 1 _
        _ = 1 + |C (ℓ * y) (tStar * τ)| / C₀ := by rw [abs_one, abs_div, abs_of_pos hC₀]
        _ ≤ 1 + M / C₀ := by gcongr
    · rintro ⟨M, hM⟩
      refine ⟨C₀ * (1 + M), fun x t hq ↦ ?_⟩
      have hb := hM (x / ℓ) (t / tStar) (hmap_Q_bwd hq)
      rw [toDimensionlessHydration_def] at hb
      change |1 - C (ℓ * (x / ℓ)) (tStar * (t / tStar)) / C₀| ≤ M at hb
      rw [mul_div_cancel₀ _ hℓ.ne', mul_div_cancel₀ _ ht.ne'] at hb
      have hEq : C x t = C₀ * (1 - (1 - C x t / C₀)) := by
        field_simp [hC₀.ne']
        ring
      rw [hEq, abs_mul, abs_of_pos hC₀]
      refine mul_le_mul_of_nonneg_left ?_ hC₀.le
      calc |1 - (1 - C x t / C₀)|
        _ ≤ |1| + |1 - C x t / C₀| := abs_sub 1 _
        _ ≤ 1 + M := by rw [abs_one]; linarith

private lemma rescaled_darcy_iff {κ μ p₀ k C₀ ν : ℝ} (hκ : 0 < κ) (hμ : 0 < μ)
    (hp₀ : 0 < p₀) (hk : 0 < k) (hC₀ : 0 < C₀) (s : ℝ → ℝ) (p C : ℝ → ℝ → ℝ) :
    (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t),
      (κ / μ) * iteratedDeriv 2 (fun y ↦ p y t) x = ν * k * C x t) ↔
    (∀ τ > 0, ∀ y ∈ Set.Ioo 0 (toDimensionlessFront κ μ p₀ k s τ),
      iteratedDeriv 2 (fun z ↦ toDimensionlessPressure κ μ p₀ k p z τ) y =
        2 * (ν * C₀) * (1 - toDimensionlessHydration κ μ p₀ k C₀ C y τ)) := by
  let ℓ := lengthScale κ μ p₀ k
  let tStar := timeScale k
  have hℓ : 0 < ℓ := lengthScale_pos hκ hμ hp₀ hk
  have ht : 0 < tStar := timeScale_pos hk
  have hℓ2 : ℓ ^ 2 = 2 * (κ / μ) * (p₀ / k) := lengthScale_sq hκ hμ hp₀ hk
  have hEq_at : ∀ τ y : ℝ,
      iteratedDeriv 2 (fun z ↦ toDimensionlessPressure κ μ p₀ k p z τ) y =
        (2 / k) * ((κ / μ) * iteratedDeriv 2 (fun z ↦ p z (tStar * τ)) (ℓ * y)) := by
    intro τ y
    simp only [toDimensionlessPressure_def, iteratedDeriv_div_const]
    rw [iteratedDeriv_comp_mul_left 2 (fun z ↦ p z (timeScale k * τ))]
    change ℓ ^ 2 * iteratedDeriv 2 (fun z ↦ p z (tStar * τ)) (ℓ * y) / p₀ =
      (2 / k) * ((κ / μ) * iteratedDeriv 2 (fun z ↦ p z (tStar * τ)) (ℓ * y))
    rw [hℓ2]
    field_simp [hμ.ne', hp₀.ne', hk.ne']
  have hRHS_at : ∀ τ y : ℝ,
      2 * (ν * C₀) * (1 - toDimensionlessHydration κ μ p₀ k C₀ C y τ) =
        (2 / k) * (ν * k * C (ℓ * y) (tStar * τ)) := by
    intro τ y
    rw [toDimensionlessHydration_def]
    dsimp [ℓ, tStar]
    field_simp [hk.ne', hC₀.ne']
    ring
  constructor
  · intro hDarcy τ hτ y hy
    rw [hEq_at τ y, hRHS_at τ y]
    have hy' : ℓ * y ∈ Set.Ioo 0 (s (tStar * τ)) :=
      ⟨mul_pos hℓ hy.1, (lt_div_iff₀' hℓ).mp hy.2⟩
    rw [hDarcy (tStar * τ) (mul_pos ht hτ) (ℓ * y) hy']
  · intro hDarcy t ht0 x hx
    have hτ : 0 < t / tStar := div_pos ht0 ht
    have hy := div_mem_Ioo_toDimensionlessFront (s := s) hκ hμ hp₀ hk hx
    have hD := hDarcy (t / tStar) hτ (x / ℓ) hy
    rw [hEq_at (t / tStar) (x / ℓ), hRHS_at (t / tStar) (x / ℓ),
      mul_div_cancel₀ _ hℓ.ne', mul_div_cancel₀ _ ht.ne'] at hD
    have h2k : (2 / k) ≠ 0 := div_ne_zero two_ne_zero hk.ne'
    exact mul_left_cancel₀ h2k hD

private lemma rescaled_stefan_iff {κ μ p₀ k φ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ)
    (hp₀ : 0 < p₀) (hk : 0 < k) (s : ℝ → ℝ) (p : ℝ → ℝ → ℝ) :
    (∀ t > 0,
      HasDerivWithinAt (fun y ↦ p y t) (-(μ / κ) * φ * deriv s t) (Set.Icc 0 (s t)) (s t)) ↔
    (∀ τ > 0,
      HasDerivWithinAt (fun y ↦ toDimensionlessPressure κ μ p₀ k p y τ)
        (-2 * φ * deriv (toDimensionlessFront κ μ p₀ k s) τ)
        (Set.Icc 0 (toDimensionlessFront κ μ p₀ k s τ))
        (toDimensionlessFront κ μ p₀ k s τ)) := by
  let ℓ := lengthScale κ μ p₀ k
  let tStar := timeScale k
  have hℓ : 0 < ℓ := lengthScale_pos hκ hμ hp₀ hk
  have ht : 0 < tStar := timeScale_pos hk
  have hℓ2 : ℓ ^ 2 = 2 * (κ / μ) * (p₀ / k) := lengthScale_sq hκ hμ hp₀ hk
  have hderiv_s : ∀ τ : ℝ,
      deriv (toDimensionlessFront κ μ p₀ k s) τ = (tStar / ℓ) * deriv s (tStar * τ) := by
    intro τ
    rw [show toDimensionlessFront κ μ p₀ k s = fun σ ↦ s (tStar * σ) / ℓ from rfl,
      deriv_div_const, deriv_comp_mul_left, smul_eq_mul]
    ring
  have hcoeff : ∀ τ : ℝ,
      ((-(μ / κ) * φ * deriv s (tStar * τ)) / p₀) * ℓ =
        -2 * φ * deriv (toDimensionlessFront κ μ p₀ k s) τ := by
    intro τ
    rw [hderiv_s τ]
    have hℓ_inv : 2 * tStar / ℓ = (μ / κ) / p₀ * ℓ := by
      have hsq : ℓ * ℓ = 2 * (κ / μ) * (p₀ / k) := by simpa [sq] using hℓ2
      have h1 : ℓ * ℓ * (μ * k) = 2 * κ * p₀ := by
        rw [hsq]
        field_simp [hμ.ne', hk.ne']
      dsimp [tStar, timeScale]
      field_simp [hℓ.ne', hk.ne', hκ.ne', hp₀.ne']
      linarith [h1]
    calc (-(μ / κ) * φ * deriv s (tStar * τ)) / p₀ * ℓ
      _ = -φ * ((μ / κ) / p₀ * ℓ) * deriv s (tStar * τ) := by ring
      _ = -φ * (2 * tStar / ℓ) * deriv s (tStar * τ) := by rw [← hℓ_inv]
      _ = -2 * φ * ((tStar / ℓ) * deriv s (tStar * τ)) := by ring
  have hiff_at : ∀ τ : ℝ,
      HasDerivWithinAt (fun y ↦ p y (tStar * τ))
          (-(μ / κ) * φ * deriv s (tStar * τ))
          (Set.Icc 0 (s (tStar * τ))) (s (tStar * τ)) ↔
        HasDerivWithinAt (fun y ↦ toDimensionlessPressure κ μ p₀ k p y τ)
          (-2 * φ * deriv (toDimensionlessFront κ μ p₀ k s) τ)
          (Set.Icc 0 (toDimensionlessFront κ μ p₀ k s τ))
          (toDimensionlessFront κ μ p₀ k s τ) := by
    intro τ
    have hsmul : ℓ • Set.Icc 0 (toDimensionlessFront κ μ p₀ k s τ) =
        Set.Icc 0 (s (tStar * τ)) := by
      rw [LinearOrderedField.smul_Icc hℓ, mul_zero, toDimensionlessFront_def]
      change Set.Icc 0 (ℓ * (s (tStar * τ) / ℓ)) = Set.Icc 0 (s (tStar * τ))
      rw [mul_div_cancel₀ _ hℓ.ne']
    have hpt : ℓ * toDimensionlessFront κ μ p₀ k s τ = s (tStar * τ) := by
      rw [toDimensionlessFront_def]
      change ℓ * (s (tStar * τ) / ℓ) = s (tStar * τ)
      rw [mul_div_cancel₀ _ hℓ.ne']
    have hdiv :
        HasDerivWithinAt (fun y ↦ p y (tStar * τ))
            (-(μ / κ) * φ * deriv s (tStar * τ))
            (Set.Icc 0 (s (tStar * τ))) (s (tStar * τ)) ↔
          HasDerivWithinAt (fun y ↦ p y (tStar * τ) / p₀)
            ((-(μ / κ) * φ * deriv s (tStar * τ)) / p₀)
            (Set.Icc 0 (s (tStar * τ))) (s (tStar * τ)) := by
      constructor
      · intro hp_d
        exact hp_d.div_const p₀
      · intro hp_d
        have := hp_d.const_mul p₀
        simpa [mul_div_cancel₀ _ hp₀.ne'] using this
    rw [hdiv, ← hsmul, ← hpt, ← hasDerivWithinAt_comp_mul_left_smul_iff, smul_eq_mul,
      mul_comm ℓ, hcoeff τ]
    rfl
  constructor
  · intro hS τ hτ
    exact (hiff_at τ).mp (hS (tStar * τ) (mul_pos ht hτ))
  · intro hS t ht0
    have hS' := (hiff_at (t / tStar)).mpr (hS (t / tStar) (div_pos ht0 ht))
    simpa [tStar, mul_div_cancel₀ _ ht.ne'] using hS'

private lemma rescaled_reaction_iff {κ μ p₀ k C₀ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ)
    (hp₀ : 0 < p₀) (hk : 0 < k) (hC₀ : 0 < C₀) (s : ℝ → ℝ) (C : ℝ → ℝ → ℝ) :
    (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ C x τ) (-k * C x t) t) ↔
    (∀ τ > 0, ∀ y ∈ Set.Ioo 0 (toDimensionlessFront κ μ p₀ k s τ),
      HasDerivAt (fun σ ↦ toDimensionlessHydration κ μ p₀ k C₀ C y σ)
        (1 - toDimensionlessHydration κ μ p₀ k C₀ C y τ) τ) := by
  let ℓ := lengthScale κ μ p₀ k
  let tStar := timeScale k
  have hℓ : 0 < ℓ := lengthScale_pos hκ hμ hp₀ hk
  have ht : 0 < tStar := timeScale_pos hk
  have hiff_pt : ∀ τ y : ℝ,
      HasDerivAt (fun t ↦ C (ℓ * y) t) (-k * C (ℓ * y) (tStar * τ)) (tStar * τ) ↔
        HasDerivAt (fun σ ↦ toDimensionlessHydration κ μ p₀ k C₀ C y σ)
          (1 - toDimensionlessHydration κ μ p₀ k C₀ C y τ) τ := by
    intro τ y
    rw [← hasDerivAt_comp_mul_left_iff ht.ne']
    have hval1 : tStar * (-k * C (ℓ * y) (tStar * τ)) = -C (ℓ * y) (tStar * τ) := by
      dsimp [tStar, timeScale]; field_simp [hk.ne']
    have hval2 : 1 - toDimensionlessHydration κ μ p₀ k C₀ C y τ =
        C (ℓ * y) (tStar * τ) / C₀ := by
      rw [toDimensionlessHydration_def]
      change 1 - (1 - C (ℓ * y) (tStar * τ) / C₀) = C (ℓ * y) (tStar * τ) / C₀
      ring
    rw [hval1, hval2]
    constructor
    · intro hC
      have hC' := (hC.div_const C₀).const_sub (1 : ℝ)
      simpa [toDimensionlessHydration_def, ℓ, tStar, neg_div] using hC'
    · intro hΓ
      have hΓ' := (hΓ.const_sub (1 : ℝ)).const_mul C₀
      refine (hΓ'.congr_of_eventuallyEq (Eventually.of_forall fun σ ↦ ?_)).congr_deriv ?_
      · simp only [toDimensionlessHydration_def]
        dsimp [ℓ, tStar]
        field_simp [hC₀.ne']
        ring
      · field_simp [hC₀.ne']
  constructor
  · intro hR τ hτ y hy
    have hy' : ℓ * y ∈ Set.Ioo 0 (s (tStar * τ)) :=
      ⟨mul_pos hℓ hy.1, (lt_div_iff₀' hℓ).mp hy.2⟩
    exact (hiff_pt τ y).mp (hR (tStar * τ) (mul_pos ht hτ) (ℓ * y) hy')
  · intro hR t ht0 x hx
    have hτ : 0 < t / tStar := div_pos ht0 ht
    have hy := div_mem_Ioo_toDimensionlessFront (s := s) hκ hμ hp₀ hk hx
    have hR' := (hiff_pt (t / tStar) (x / ℓ)).mpr (hR (t / tStar) hτ (x / ℓ) hy)
    simpa [ℓ, tStar, mul_div_cancel₀ _ hℓ.ne', mul_div_cancel₀ _ ht.ne'] using hR'

private lemma rescaled_bcs_iff {κ μ p₀ k C₀ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ)
    (hp₀ : 0 < p₀) (hk : 0 < k) (hC₀ : 0 < C₀) (s : ℝ → ℝ) (p C : ℝ → ℝ → ℝ) :
    ((∀ t > 0, p 0 t = p₀ ∧ p (s t) t = 0) ↔
      ∀ τ > 0, toDimensionlessPressure κ μ p₀ k p 0 τ = 1 ∧
        toDimensionlessPressure κ μ p₀ k p (toDimensionlessFront κ μ p₀ k s τ) τ = 0) ∧
    ((∀ t > 0, C (s t) t = C₀) ↔
      ∀ τ > 0, toDimensionlessHydration κ μ p₀ k C₀ C
        (toDimensionlessFront κ μ p₀ k s τ) τ = 0) := by
  let ℓ := lengthScale κ μ p₀ k
  let tStar := timeScale k
  have hℓ : 0 < ℓ := lengthScale_pos hκ hμ hp₀ hk
  have ht : 0 < tStar := timeScale_pos hk
  refine ⟨?_, ?_⟩
  · constructor
    · intro hbc τ hτ
      obtain ⟨h0, hs_bc⟩ := hbc (tStar * τ) (mul_pos ht hτ)
      simp only [toDimensionlessPressure_def, toDimensionlessFront_def]
      change p (ℓ * 0) (tStar * τ) / p₀ = 1 ∧ p (ℓ * (s (tStar * τ) / ℓ)) (tStar * τ) / p₀ = 0
      rw [mul_zero, mul_div_cancel₀ _ hℓ.ne', h0, hs_bc, div_self hp₀.ne', zero_div]
      exact ⟨rfl, rfl⟩
    · intro hbc t ht0
      obtain ⟨h0, hs_bc⟩ := hbc (t / tStar) (div_pos ht0 ht)
      simp only [toDimensionlessPressure_def, toDimensionlessFront_def] at h0 hs_bc
      change p (ℓ * 0) (tStar * (t / tStar)) / p₀ = 1 at h0
      change p (ℓ * (s (tStar * (t / tStar)) / ℓ)) (tStar * (t / tStar)) / p₀ = 0 at hs_bc
      rw [mul_zero, mul_div_cancel₀ _ ht.ne'] at h0
      rw [mul_div_cancel₀ _ hℓ.ne', mul_div_cancel₀ _ ht.ne'] at hs_bc
      exact ⟨(div_eq_one_iff_eq hp₀.ne').mp h0, (div_eq_zero_iff.mp hs_bc).resolve_right hp₀.ne'⟩
  · constructor
    · intro hbc τ hτ
      have hc := hbc (tStar * τ) (mul_pos ht hτ)
      simp only [toDimensionlessHydration_def, toDimensionlessFront_def]
      change 1 - C (ℓ * (s (tStar * τ) / ℓ)) (tStar * τ) / C₀ = 0
      rw [mul_div_cancel₀ _ hℓ.ne', hc, div_self hC₀.ne', sub_self]
    · intro hbc t ht0
      have hc := hbc (t / tStar) (div_pos ht0 ht)
      simp only [toDimensionlessHydration_def, toDimensionlessFront_def] at hc
      change 1 - C (ℓ * (s (tStar * (t / tStar)) / ℓ)) (tStar * (t / tStar)) / C₀ = 0 at hc
      rw [mul_div_cancel₀ _ hℓ.ne', mul_div_cancel₀ _ ht.ne', sub_eq_zero, eq_comm] at hc
      exact (div_eq_one_iff_eq hC₀.ne').mp hc

/-- Equivalence between a solution to the dimensional infiltration–hydration problem and a
solution to the dimensionless problem with $Y = \nu C_0$ under the characteristic scales $\ell_*$
and $t_*$ (valid for all real $\nu, \varphi$, and in particular under physical positivity
$\varphi > 0$). -/
theorem isDimensionalInfiltrationSol_iff_isDimensionlessSol
    {κ μ p₀ k C₀ ν φ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hp₀ : 0 < p₀) (hk : 0 < k)
    (hC₀ : 0 < C₀) {s : ℝ → ℝ} {p C : ℝ → ℝ → ℝ} :
    IsDimensionalInfiltrationSol κ μ p₀ k C₀ ν φ s p C ↔
      IsDimensionlessSol φ (ν * C₀)
        (toDimensionlessFront κ μ p₀ k s)
        (toDimensionlessPressure κ μ p₀ k p)
        (toDimensionlessHydration κ μ p₀ k C₀ C) := by
  obtain ⟨h1, h2, h3, h4⟩ := rescaled_front_regularity_iff hκ hμ hp₀ hk s
  obtain ⟨h5, h6, h7, h8⟩ := rescaled_fields_regularity_iff hκ hμ hp₀ hk hC₀ s p C
  have h9 := rescaled_darcy_iff (ν := ν) hκ hμ hp₀ hk hC₀ s p C
  have h10 := rescaled_stefan_iff (φ := φ) hκ hμ hp₀ hk s p
  have h11 := rescaled_reaction_iff hκ hμ hp₀ hk hC₀ s C
  obtain ⟨h12, h13⟩ := rescaled_bcs_iff hκ hμ hp₀ hk hC₀ s p C
  rw [isDimensionalInfiltrationSol_iff, isDimensionlessSol_iff]
  exact and_congr h1 (and_congr h2 (and_congr h3 (and_congr h4 (and_congr h5 (and_congr h6
    (and_congr h7 (and_congr h8 (and_congr h9 (and_congr h10
      (and_congr h11 (and_congr h12 h13)))))))))))

/-- Symmetric scaling equivalence starting from a dimensionless solution `(sbar, pbar, Γbar)`. -/
theorem isDimensionlessSol_iff_isDimensionalInfiltrationSol
    {κ μ p₀ k C₀ ν φ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hp₀ : 0 < p₀) (hk : 0 < k)
    (hC₀ : 0 < C₀) {sbar : ℝ → ℝ} {pbar Γbar : ℝ → ℝ → ℝ} :
    IsDimensionlessSol φ (ν * C₀) sbar pbar Γbar ↔
      IsDimensionalInfiltrationSol κ μ p₀ k C₀ ν φ
        (toDimensionalFront κ μ p₀ k sbar)
        (toDimensionalPressure κ μ p₀ k pbar)
        (toDimensionalConcentration κ μ p₀ k C₀ Γbar) := by
  rw [isDimensionalInfiltrationSol_iff_isDimensionlessSol hκ hμ hp₀ hk hC₀]
  simp [hκ, hμ, hp₀, hk, hC₀]

/-! ### Arrival-time inverse API -/

/-- Arrival time $h(x) = s^{-1}(x)$ of the moving front `s` at position `x`, extended by `0` for
`x ≤ 0`. -/
def arrivalTime (s : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else sSup {t : ℝ | 0 ≤ t ∧ s t ≤ x}

/-- Definitional unfolding for `arrivalTime`. -/
lemma arrivalTime_def (s : ℝ → ℝ) (x : ℝ) :
    arrivalTime s x = if x ≤ 0 then 0 else sSup {t : ℝ | 0 ≤ t ∧ s t ≤ x} :=
  rfl

@[simp, grind =]
lemma arrivalTime_of_nonpos (s : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) : arrivalTime s x = 0 := by
  simp [arrivalTime_def, hx]

/-- Arrival time at the origin `x = 0` is `0`. -/
lemma arrivalTime_zero (s : ℝ → ℝ) : arrivalTime s 0 = 0 :=
  arrivalTime_of_nonpos s le_rfl

/-- Arrival time is always nonnegative. -/
lemma arrivalTime_nonneg (s : ℝ → ℝ) (x : ℝ) : 0 ≤ arrivalTime s x := by
  rw [arrivalTime_def]
  split_ifs with hx
  · exact le_rfl
  · exact Real.sSup_nonneg fun _ ht ↦ ht.1

/-- Left inverse identity `arrivalTime s (s t) = t` for `t ≥ 0` when `s` is strictly increasing on
`[0, ∞)` with `s 0 = 0`. -/
theorem arrivalTime_apply_self {s : ℝ → ℝ} (hs_mono : StrictMonoOn s (Set.Ici 0))
    (hs0 : s 0 = 0) {t : ℝ} (ht : 0 ≤ t) : arrivalTime s (s t) = t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [hs0, arrivalTime_zero]
  · have hst_pos : 0 < s t := by
      rw [← hs0]
      exact hs_mono (Set.mem_Ici.mpr le_rfl) ht ht_pos
    have hset : {u : ℝ | 0 ≤ u ∧ s u ≤ s t} = Set.Icc 0 t := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_Icc]
      exact ⟨fun ⟨hu, hus⟩ ↦ ⟨hu, (hs_mono.le_iff_le hu ht).mp hus⟩,
        fun ⟨hu, hut⟩ ↦ ⟨hu, (hs_mono.le_iff_le hu ht).mpr hut⟩⟩
    simp [arrivalTime_def, not_le.mpr hst_pos, hset, csSup_Icc ht]

private lemma exists_nonneg_apply_eq {s : ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Ici 0)) (hs0 : s 0 = 0)
    (hs_top : Tendsto s atTop atTop) {x : ℝ} (hx : 0 ≤ x) :
    ∃ t ≥ 0, s t = x := by
  obtain ⟨T, hTx, hT0⟩ := (hs_top.eventually_ge_atTop x).and (eventually_ge_atTop (0 : ℝ)) |>.exists
  have hIcc : Set.Icc 0 T ⊆ Set.Ici 0 := fun _ hy ↦ hy.1
  have hx_mem : x ∈ Set.Icc (s 0) (s T) := ⟨hs0.symm ▸ hx, hTx⟩
  obtain ⟨t, ht, hst⟩ := intermediate_value_Icc hT0 (hs_cont.mono hIcc) hx_mem
  exact ⟨t, ht.1, hst⟩

/-- Right inverse identity `s (arrivalTime s x) = x` for `x ≥ 0`. -/
theorem apply_arrivalTime {s : ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Ici 0)) (hs_mono : StrictMonoOn s (Set.Ici 0))
    (hs0 : s 0 = 0) (hs_top : Tendsto s atTop atTop) {x : ℝ} (hx : 0 ≤ x) :
    s (arrivalTime s x) = x := by
  obtain ⟨t, ht0, rfl⟩ := exists_nonneg_apply_eq hs_cont hs0 hs_top hx
  rw [arrivalTime_apply_self hs_mono hs0 ht0]

/-- Positivity `0 < arrivalTime s x` for `x > 0`. -/
theorem arrivalTime_pos {s : ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Ici 0)) (hs_mono : StrictMonoOn s (Set.Ici 0))
    (hs0 : s 0 = 0) (hs_top : Tendsto s atTop atTop) {x : ℝ} (hx : 0 < x) :
    0 < arrivalTime s x := by
  have hne : arrivalTime s x ≠ 0 := by
    intro h0
    have hval := apply_arrivalTime hs_cont hs_mono hs0 hs_top hx.le
    rw [h0, hs0] at hval
    linarith
  exact lt_of_le_of_ne (arrivalTime_nonneg s x) hne.symm

/-- Order equivalence `arrivalTime s x ≤ t ↔ x ≤ s t` for `0 ≤ t`. -/
theorem arrivalTime_le_iff {s : ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Ici 0)) (hs_mono : StrictMonoOn s (Set.Ici 0))
    (hs0 : s 0 = 0) (hs_top : Tendsto s atTop atTop) {x t : ℝ} (ht : 0 ≤ t) :
    arrivalTime s x ≤ t ↔ x ≤ s t := by
  by_cases hx : x ≤ 0
  · rw [arrivalTime_of_nonpos s hx]
    have hst : 0 ≤ s t := by
      rcases ht.eq_or_lt with rfl | ht_pos
      · rw [hs0]
      · exact (hs_mono (Set.mem_Ici.mpr le_rfl) ht ht_pos).le.trans_eq' hs0
    exact ⟨fun _ ↦ hx.trans hst, fun _ ↦ ht⟩
  · push Not at hx
    have hval := apply_arrivalTime hs_cont hs_mono hs0 hs_top hx.le
    constructor
    · intro hle
      rw [← hval]
      exact hs_mono.monotoneOn (arrivalTime_nonneg s x) ht hle
    · intro hle
      rw [← hval] at hle
      exact (hs_mono.le_iff_le (arrivalTime_nonneg s x) ht).mp hle

/-- Strict order equivalence `t < arrivalTime s x ↔ s t < x` for `0 ≤ t`. -/
theorem lt_arrivalTime_iff {s : ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Ici 0)) (hs_mono : StrictMonoOn s (Set.Ici 0))
    (hs0 : s 0 = 0) (hs_top : Tendsto s atTop atTop) {x t : ℝ} (ht : 0 ≤ t) :
    t < arrivalTime s x ↔ s t < x := by
  rw [← not_le, ← not_le]
  exact not_congr (arrivalTime_le_iff hs_cont hs_mono hs0 hs_top ht)

/-- Positivity equivalence `0 < arrivalTime s x ↔ 0 < x`. -/
theorem arrivalTime_pos_iff {s : ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Ici 0)) (hs_mono : StrictMonoOn s (Set.Ici 0))
    (hs0 : s 0 = 0) (hs_top : Tendsto s atTop atTop) {x : ℝ} :
    0 < arrivalTime s x ↔ 0 < x := by
  simpa [hs0] using lt_arrivalTime_iff hs_cont hs_mono hs0 hs_top (x := x) le_rfl

/-- Strict order equivalence `arrivalTime s x < t ↔ x < s t` for `0 < t`. -/
theorem arrivalTime_lt_iff {s : ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Ici 0)) (hs_mono : StrictMonoOn s (Set.Ici 0))
    (hs0 : s 0 = 0) (hs_top : Tendsto s atTop atTop) {x t : ℝ} (ht : 0 < t) :
    arrivalTime s x < t ↔ x < s t := by
  by_cases hx : x ≤ 0
  · rw [arrivalTime_of_nonpos s hx]
    have hst : 0 < s t := by
      rw [← hs0]
      exact hs_mono (Set.mem_Ici.mpr le_rfl) ht.le ht
    exact ⟨fun _ ↦ hx.trans_lt hst, fun _ ↦ ht⟩
  · push Not at hx
    have hval := apply_arrivalTime hs_cont hs_mono hs0 hs_top hx.le
    constructor
    · intro hlt
      rw [← hval]
      exact hs_mono (arrivalTime_nonneg s x) ht.le hlt
    · intro hlt
      rw [← hval] at hlt
      exact (hs_mono.lt_iff_lt (arrivalTime_nonneg s x) ht.le).mp hlt

/-- Strict order equivalence `arrivalTime s x < t ↔ x < s t` for `0 ≤ x` and `0 ≤ t`. -/
theorem arrivalTime_lt_iff_of_nonneg {s : ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Ici 0)) (hs_mono : StrictMonoOn s (Set.Ici 0))
    (hs0 : s 0 = 0) (hs_top : Tendsto s atTop atTop) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    arrivalTime s x < t ↔ x < s t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · constructor
    · intro hlt
      exact absurd hlt (not_lt.mpr (arrivalTime_nonneg s x))
    · intro hlt
      rw [hs0] at hlt
      exact absurd hlt (not_lt.mpr hx)
  · exact arrivalTime_lt_iff hs_cont hs_mono hs0 hs_top ht_pos

/-- Order equivalence `t ≤ arrivalTime s x ↔ s t ≤ x` for `0 < t`. -/
theorem le_arrivalTime_iff {s : ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Ici 0)) (hs_mono : StrictMonoOn s (Set.Ici 0))
    (hs0 : s 0 = 0) (hs_top : Tendsto s atTop atTop) {x t : ℝ} (ht : 0 < t) :
    t ≤ arrivalTime s x ↔ s t ≤ x := by
  rw [← not_lt, ← not_lt]
  exact not_congr (arrivalTime_lt_iff hs_cont hs_mono hs0 hs_top ht)

/-- Strict monotonicity of `arrivalTime s` on `[0, ∞)`. -/
theorem strictMonoOn_arrivalTime {s : ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Ici 0)) (hs_mono : StrictMonoOn s (Set.Ici 0))
    (hs0 : s 0 = 0) (hs_top : Tendsto s atTop atTop) :
    StrictMonoOn (arrivalTime s) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [← apply_arrivalTime hs_cont hs_mono hs0 hs_top hx,
    ← apply_arrivalTime hs_cont hs_mono hs0 hs_top hy] at hxy
  exact (hs_mono.lt_iff_lt (arrivalTime_nonneg s x) (arrivalTime_nonneg s y)).mp hxy

/-- Global continuity of `arrivalTime s` on `ℝ`. -/
theorem continuous_arrivalTime {s : ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Ici 0)) (hs_mono : StrictMonoOn s (Set.Ici 0))
    (hs0 : s 0 = 0) (hs_top : Tendsto s atTop atTop) :
    Continuous (arrivalTime s) := by
  have hmono := strictMonoOn_arrivalTime hs_cont hs_mono hs0 hs_top
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : arrivalTime s =ᶠ[𝓝 x] fun _ ↦ 0 :=
      eventually_of_mem (isOpen_Iio.mem_nhds hx) fun _ hy ↦ arrivalTime_of_nonpos s hy.le
    exact continuousAt_const.congr hev.symm
  · have hleft : ContinuousWithinAt (arrivalTime s) (Set.Iic 0) 0 := by
      refine continuousWithinAt_const.congr ?_ (arrivalTime_zero s)
      exact fun _ hy ↦ arrivalTime_of_nonpos s hy
    have hright : ContinuousWithinAt (arrivalTime s) (Set.Ici 0) 0 := by
      refine hmono.continuousWithinAt_right_of_surjOn self_mem_nhdsWithin ?_
      intro t ht
      rw [arrivalTime_zero] at ht
      have hst : 0 ≤ s t := (hs_mono (Set.mem_Ici.mpr le_rfl) ht.le ht).le.trans_eq' hs0
      exact ⟨s t, hst, arrivalTime_apply_self hs_mono hs0 ht.le⟩
    exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
  · have himg : arrivalTime s '' Set.Ioi 0 ∈ 𝓝 (arrivalTime s x) := by
      have hsub : Set.Ioi (0 : ℝ) ⊆ arrivalTime s '' Set.Ioi 0 := by
        intro t ht
        have hst : 0 < s t := by
          rw [← hs0]
          exact hs_mono (Set.mem_Ici.mpr le_rfl) ht.le ht
        exact ⟨s t, hst, arrivalTime_apply_self hs_mono hs0 ht.le⟩
      exact Filter.mem_of_superset
        (isOpen_Ioi.mem_nhds (arrivalTime_pos hs_cont hs_mono hs0 hs_top hx)) hsub
    exact (hmono.mono Set.Ioi_subset_Ici_self).continuousAt_of_image_mem_nhds
      (isOpen_Ioi.mem_nhds hx) himg

/-- Inverse-function derivative rule for `arrivalTime s` at `x > 0` whenever `s` is
differentiable at `arrivalTime s x` with nonzero derivative `s'`. -/
theorem hasDerivAt_arrivalTime {s : ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Ici 0)) (hs_mono : StrictMonoOn s (Set.Ici 0))
    (hs0 : s 0 = 0) (hs_top : Tendsto s atTop atTop)
    {x s' : ℝ} (hx : 0 < x)
    (hs_deriv : HasDerivAt s s' (arrivalTime s x)) (hs' : s' ≠ 0) :
    HasDerivAt (arrivalTime s) s'⁻¹ x :=
  HasDerivAt.of_local_left_inverse
    (continuous_arrivalTime hs_cont hs_mono hs0 hs_top).continuousAt
    hs_deriv hs'
    (eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun _ hy ↦
      apply_arrivalTime hs_cont hs_mono hs0 hs_top hy.le)

end Papers.arxiv_2608_20189
