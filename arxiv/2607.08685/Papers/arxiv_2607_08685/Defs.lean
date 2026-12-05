module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunyi (Mark) Ma, "A Short Proof of Optimal
   Regularity for minimizers of the Alt-Phillips Problem", arXiv:2607.08685,
   https://arxiv.org/abs/2607.08685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FreeBoundary.CampanatoPerturbation
public import PaperLib.Analysis.FreeBoundary.PoissonGradientHolder
public import PaperLib.Analysis.FreeBoundary.Rescaling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
public import TauCeti.Analysis.Sobolev.W1p.Truncation
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Basic
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Diffeomorph

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Topology.MetricSpace.Holder

/-!
# Alt–Phillips Functional, Scaling Exponent, and Analytic Helpers

Defines the Alt–Phillips free boundary energy functional
$$\mathcal{J}^\gamma(u, \Omega) = \int_\Omega \left(\|\nabla u(x)\|^2 + u_+(x)^\gamma\right) dx$$
for $\gamma \in (0, 1)$, its local minimizers in $W^{1,2}(\Omega)$, and the optimal regularity
exponent $\beta = \frac{2}{2 - \gamma} \in (1, 2)$, together with rescaling invariance, Lebesgue
representative recovery, weak maximum principle bounds for harmonic replacements, and compact
and two-regime Hölder gluing lemmas under standard Lean axioms.

## Main declarations

All declarations are in `Papers.arxiv_2607_08685`:

* `altPhillipsExponent`, `altPhillipsExponent_def`, `one_lt_altPhillipsExponent`,
  `altPhillipsExponent_lt_two`, `altPhillipsExponent_pos`, `altPhillipsExponent_sub_one_pos`,
  `altPhillipsExponent_sub_one_lt_one`, `altPhillipsExponent_scaling_eq`,
  `altPhillipsExponent_pos_scaling_eq`: the optimal regularity exponent $\beta = 2 / (2 - \gamma)$
  and its scaling identities.
* `altPhillipsPotential`, `altPhillipsPotential_apply`, `measurable_altPhillipsPotential`,
  `altPhillipsPotential_nonneg`, `altPhillipsPotential_le_one_add_sq`,
  `altPhillipsPotential_rescaling_eq`: the one-phase power potential $z \mapsto \max(z, 0)^\gamma$.
* `altPhillipsEnergy`, `altPhillipsEnergy_def`, `altPhillipsEnergy_eq_integral`,
  `IsAltPhillipsMinimizer`, `isAltPhillipsMinimizer_def`, `isAltPhillipsMinimizer_iff`,
  `isAltPhillipsMinimizer_iff_add`: the Alt–Phillips energy functional and its $W^{1,2}$ local
  minimizers.
* `isPerturbedDirichletMinimizer_altPhillipsPotential_rescaled`,
  `isAltPhillipsMinimizer_rescaledUnitBallW1p`,
  `preciseRepresentative_rescaledUnitBallW1p_eq_of_continuousOn`: affine rescaling invariance and
  Lebesgue representative recovery under ball rescaling.
* `harmonicReplacement_nonneg_ae_of_nonneg_ae`,
  `harmonicReplacement_bounds_ae_of_bounds_ae`: weak maximum principle preservation of
  almost-everywhere nonnegativity and two-sided bounds for harmonic replacements on the unit ball.
* `holderOnWith_of_isCompact_of_locally_holderOnWith`,
  `holderOnWith_of_locally_holderOnWith_and_growth`: compact local-to-global and two-regime
  growth-adapted Hölder gluing lemmas.

## Source correspondence

Corresponds to `main.tex` Section 1 (setup of $\gamma$, $\beta$, and
$\mathcal{J}^\gamma$), together with the rescaling, harmonic comparison, and Hölder gluing steps
used in Sections 2 and 3.

-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti
  TauCeti.MeasureTheory TauCeti.PDE PDE
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_08685

/-! ### Alt–Phillips scaling exponent -/

section Exponent

/-- The optimal regularity scaling exponent `β = 2 / (2 - γ)` for the Alt–Phillips problem. -/
@[expose] def altPhillipsExponent (γ : ℝ) : ℝ := 2 / (2 - γ)

/-- Unfolding lemma for `altPhillipsExponent`. -/
theorem altPhillipsExponent_def (γ : ℝ) :
    altPhillipsExponent γ = 2 / (2 - γ) := rfl

/-- For `γ ∈ (0, 1)`, the Alt–Phillips scaling exponent satisfies `1 < altPhillipsExponent γ`. -/
theorem one_lt_altPhillipsExponent {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    1 < altPhillipsExponent γ := by
  rw [altPhillipsExponent_def, one_lt_div (by linarith)]
  linarith

/-- For `γ < 1`, the Alt–Phillips scaling exponent satisfies `altPhillipsExponent γ < 2`. -/
theorem altPhillipsExponent_lt_two {γ : ℝ} (hγ1 : γ < 1) :
    altPhillipsExponent γ < 2 := by
  rw [altPhillipsExponent_def, div_lt_iff₀ (by linarith)]
  linarith

/-- For `γ < 1`, the Alt–Phillips scaling exponent is positive. -/
theorem altPhillipsExponent_pos {γ : ℝ} (hγ1 : γ < 1) :
    0 < altPhillipsExponent γ := by
  rw [altPhillipsExponent_def]
  exact div_pos zero_lt_two (by linarith)

/-- For `γ ∈ (0, 1)`, the gradient Hölder exponent `altPhillipsExponent γ - 1` is positive. -/
theorem altPhillipsExponent_sub_one_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < altPhillipsExponent γ - 1 :=
  sub_pos.2 (one_lt_altPhillipsExponent hγ0 hγ1)

/-- For `γ < 1`, the gradient Hölder exponent `altPhillipsExponent γ - 1` is less than `1`. -/
theorem altPhillipsExponent_sub_one_lt_one {γ : ℝ} (hγ1 : γ < 1) :
    altPhillipsExponent γ - 1 < 1 :=
  sub_lt_iff_lt_add.2 ((altPhillipsExponent_lt_two hγ1).trans_eq (by norm_num))

/-- Fundamental homogeneity identity `2 - 2 β + β γ = 0` for `β = 2 / (2 - γ)` (`γ ≠ 2`). -/
theorem altPhillipsExponent_scaling_eq {γ : ℝ} (hγ : γ ≠ 2) :
    2 - 2 * altPhillipsExponent γ + altPhillipsExponent γ * γ = 0 := by
  have h2 : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  rw [altPhillipsExponent_def]
  field_simp [h2]
  ring

/-- Positivity-set scaling identity `2 - β + β (γ - 1) = 0` for `β = 2 / (2 - γ)` (`γ ≠ 2`). -/
theorem altPhillipsExponent_pos_scaling_eq {γ : ℝ} (hγ : γ ≠ 2) :
    2 - altPhillipsExponent γ + altPhillipsExponent γ * (γ - 1) = 0 := by
  have h := altPhillipsExponent_scaling_eq hγ
  linarith

end Exponent

/-! ### Alt–Phillips potential, energy, and minimizers -/

section Energy

/-- The one-phase power potential `z ↦ (max z 0) ^ γ` of the Alt–Phillips functional. -/
@[expose] def altPhillipsPotential {d : ℕ} (γ : ℝ) (_ : EuclideanSpace ℝ (Fin d))
    (z : ℝ) : ℝ :=
  (max z 0) ^ γ

/-- Pointwise evaluation of `altPhillipsPotential`. -/
@[simp] theorem altPhillipsPotential_apply {d : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (z : ℝ) :
    altPhillipsPotential γ x z = (max z 0) ^ γ := rfl

/-- Joint measurability of `altPhillipsPotential γ` on `ℝ^d × ℝ`. -/
theorem measurable_altPhillipsPotential {d : ℕ} (γ : ℝ) :
    Measurable (Function.uncurry (altPhillipsPotential (d := d) γ)) := by
  have hpow : Measurable fun z : ℝ => (max z 0) ^ γ := by
    by_cases hγ : γ = 0
    · subst hγ
      simp only [Real.rpow_zero]
      exact measurable_const
    · have hcont : ContinuousOn (fun z : ℝ => z ^ γ) (Set.Ioi 0) :=
        continuousOn_id.rpow_const fun z hz => Or.inl (ne_of_gt hz)
      have hpw : (fun z : ℝ => (max z 0) ^ γ) =
          Set.piecewise (Set.Ioi (0 : ℝ)) (fun z : ℝ => z ^ γ) (fun _ => 0) := by
        ext z
        by_cases hz : 0 < z
        · simp [Set.piecewise, hz, max_eq_left hz.le]
        · rw [Set.piecewise_eq_of_notMem _ _ _ hz, max_eq_right (le_of_not_gt hz),
            Real.zero_rpow hγ]
      rw [hpw]
      exact ContinuousOn.measurable_piecewise hcont continuousOn_const measurableSet_Ioi
  exact hpow.comp measurable_snd

/-- Nonnegativity of `altPhillipsPotential`. -/
theorem altPhillipsPotential_nonneg {d : ℕ} (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    0 ≤ altPhillipsPotential γ x z :=
  Real.rpow_nonneg (le_max_right z 0) γ

/-- Quadratic growth upper bound `altPhillipsPotential γ x z ≤ 1 + z ^ 2` for `γ ∈ (0, 1)`. -/
theorem altPhillipsPotential_le_one_add_sq {d : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    altPhillipsPotential γ x z ≤ 1 + z ^ 2 := by
  rw [altPhillipsPotential_apply]
  set t : ℝ := max z 0
  have ht0 : 0 ≤ t := le_max_right z 0
  have htsq : t ^ 2 ≤ z ^ 2 := by
    rcases le_total z 0 with hz | hz
    · simp [t, hz, sq_nonneg]
    · simp [t, hz]
  rcases le_total t 1 with ht1 | ht1
  · have h1 : t ^ γ ≤ 1 := by
      calc t ^ γ ≤ (1 : ℝ) ^ γ := Real.rpow_le_rpow ht0 ht1 hγ0.le
        _ = 1 := Real.one_rpow γ
    linarith [sq_nonneg z]
  · have h2 : t ^ γ ≤ t ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    rw [Real.rpow_two] at h2
    linarith

/-- Positive homogeneity of `altPhillipsPotential` under nonnegative scalar multiplication. -/
theorem altPhillipsPotential_rescaling_eq {d : ℕ} (γ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 ≤ c) (z : ℝ) :
    altPhillipsPotential γ x (c * z) = c ^ γ * altPhillipsPotential γ y z := by
  simp only [altPhillipsPotential_apply]
  have hmax : max (c * z) 0 = c * max z 0 := by
    simpa [mul_zero] using (mul_max_of_nonneg z 0 hc).symm
  rw [hmax, Real.mul_rpow hc (le_max_right z 0)]

/-- The Alt–Phillips energy functional
`∫ x in Ω, (‖∇ u x‖ ^ 2 + (max (u x) 0) ^ γ)` for `u ∈ W^{1,2}(Ω)`. -/
@[expose] def altPhillipsEnergy {d : ℕ} (γ : ℝ) (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (u : W1p volume Omega 2) : ℝ :=
  perturbedDirichletEnergy (altPhillipsPotential γ) 1 Omega u

/-- Unfolding lemma for `altPhillipsEnergy`. -/
theorem altPhillipsEnergy_def {d : ℕ} (γ : ℝ) (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (u : W1p volume Omega 2) :
    altPhillipsEnergy γ Omega u =
      perturbedDirichletEnergy (altPhillipsPotential γ) 1 Omega u := rfl

/-- Integral representation of `altPhillipsEnergy`. -/
theorem altPhillipsEnergy_eq_integral {d : ℕ} (γ : ℝ)
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p volume Omega 2) :
    altPhillipsEnergy γ Omega u =
      ∫ x in Omega, (‖W1p.gradient u x‖ ^ 2 + (max (W1p.value u x) 0) ^ γ) := by
  simp [altPhillipsEnergy, perturbedDirichletEnergy_def]

/-- A Sobolev function `u ∈ W^{1,2}(Ω)` is a local minimizer of the Alt–Phillips energy if
`altPhillipsEnergy γ Ω u ≤ altPhillipsEnergy γ Ω v` for every `v ∈ W^{1,2}(Ω)` with
`v - u ∈ W^{1,2}_0(Ω)`. -/
@[expose] def IsAltPhillipsMinimizer {d : ℕ} (γ : ℝ)
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p volume Omega 2) : Prop :=
  IsPerturbedDirichletMinimizer (altPhillipsPotential γ) 1 Omega u

/-- Unfolding lemma for `IsAltPhillipsMinimizer`. -/
theorem isAltPhillipsMinimizer_def {d : ℕ} (γ : ℝ)
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p volume Omega 2) :
    IsAltPhillipsMinimizer γ Omega u ↔
      IsPerturbedDirichletMinimizer (altPhillipsPotential γ) 1 Omega u := Iff.rfl

/-- Characterization of `IsAltPhillipsMinimizer` in terms of `altPhillipsEnergy` comparisons. -/
theorem isAltPhillipsMinimizer_iff {d : ℕ} (γ : ℝ)
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p volume Omega 2) :
    IsAltPhillipsMinimizer γ Omega u ↔
      ∀ v : W1p volume Omega 2, v - u ∈ w1p0Submodule volume Omega 2 →
        altPhillipsEnergy γ Omega u ≤ altPhillipsEnergy γ Omega v := Iff.rfl

/-- Additive perturbation characterization of `IsAltPhillipsMinimizer`. -/
theorem isAltPhillipsMinimizer_iff_add {d : ℕ} (γ : ℝ)
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p volume Omega 2) :
    IsAltPhillipsMinimizer γ Omega u ↔
      ∀ φ ∈ w1p0Submodule volume Omega 2,
        altPhillipsEnergy γ Omega u ≤ altPhillipsEnergy γ Omega (u + φ) :=
  isPerturbedDirichletMinimizer_iff (altPhillipsPotential γ) 1 Omega u

end Energy

/-! ### Rescaling invariance and Lebesgue representative recovery -/

section RescalingHelpers

/-- Minimizer invariance for `altPhillipsPotential γ` under affine rescaling
`y ↦ σ * u (x₀ + r • y)` on `unitBallOpens (EuclideanSpace ℝ (Fin d))`, transforming the coupling
parameter `lam` to `σ ^ (2 - γ) * r ^ 2 * lam`. -/
theorem isPerturbedDirichletMinimizer_altPhillipsPotential_rescaled {d : ℕ}
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {lam : ℝ}
    {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2}
    (hmin : IsPerturbedDirichletMinimizer (altPhillipsPotential γ) lam
      (unitBallOpens (EuclideanSpace ℝ (Fin d))) u)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r) (hball : dist x₀ 0 + r ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) :
    IsPerturbedDirichletMinimizer (altPhillipsPotential γ)
      (σ ^ (2 - γ) * r ^ 2 * lam) (unitBallOpens (EuclideanSpace ℝ (Fin d)))
      (rescaledUnitBallW1p u x₀ r hr hball σ 0) := by
  have hmeas := measurable_altPhillipsPotential (d := d) γ
  have hbd : ∀ (x : EuclideanSpace ℝ (Fin d)) (z : ℝ),
      0 ≤ altPhillipsPotential γ x z ∧
        altPhillipsPotential γ x z ≤ 1 * (1 + z ^ 2) := fun x z =>
    ⟨altPhillipsPotential_nonneg γ x z,
      (altPhillipsPotential_le_one_add_sq hγ0 hγ1 x z).trans_eq (one_mul _).symm⟩
  refine isPerturbedDirichletMinimizer_rescaledUnitBallW1p_of_bound
    hr hball hσ 0 hmeas hbd hmeas hbd (fun x z => ?_) hmin
  rw [add_zero, altPhillipsPotential_rescaling_eq γ (x₀ + r • x) x (inv_nonneg.2 hσ.le) z,
    Real.inv_rpow hσ.le, ← Real.rpow_neg hσ.le, ← Real.rpow_two σ]
  have hpow : σ ^ (2 : ℝ) * σ ^ (-γ) = σ ^ (2 - γ) := by
    rw [← Real.rpow_add hσ, sub_eq_add_neg]
  calc (σ ^ (2 - γ) * r ^ 2 * lam) * altPhillipsPotential γ x z
      = (σ ^ (2 : ℝ) * σ ^ (-γ)) * r ^ 2 * lam * altPhillipsPotential γ x z := by rw [hpow]
    _ = σ ^ (2 : ℝ) * r ^ 2 * lam * (σ ^ (-γ) * altPhillipsPotential γ x z) := by ring

/-- Scale invariance of `IsAltPhillipsMinimizer` under `y ↦ r ^ (-altPhillipsExponent γ) *
u (x₀ + r • y)`. -/
theorem isAltPhillipsMinimizer_rescaledUnitBallW1p {d : ℕ}
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2}
    (hmin : IsAltPhillipsMinimizer γ (unitBallOpens (EuclideanSpace ℝ (Fin d))) u)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r) (hball : dist x₀ 0 + r ≤ 1) :
    IsAltPhillipsMinimizer γ (unitBallOpens (EuclideanSpace ℝ (Fin d)))
      (rescaledUnitBallW1p u x₀ r hr hball (r ^ (-altPhillipsExponent γ)) 0) := by
  have hσ : 0 < r ^ (-altPhillipsExponent γ) := Real.rpow_pos_of_pos hr _
  have hres := isPerturbedDirichletMinimizer_altPhillipsPotential_rescaled
    hγ0 hγ1 hmin hr hball hσ
  have hexp : -altPhillipsExponent γ * (2 - γ) + 2 = 0 := by
    linarith [altPhillipsExponent_scaling_eq (by linarith : γ ≠ 2)]
  have hcouple : (r ^ (-altPhillipsExponent γ)) ^ (2 - γ) * r ^ 2 * 1 = 1 := by
    rw [← Real.rpow_mul hr.le, ← Real.rpow_two r, ← Real.rpow_add hr, hexp, Real.rpow_zero,
      mul_one]
  rwa [hcouple] at hres

/-- Scale invariance of `λ`-Alt–Phillips minimizers under
`y ↦ r ^ (-altPhillipsExponent γ) * u (x₀ + r • y)`. -/
theorem isPerturbedDirichletMinimizer_altPhillips_rescaledUnitBallW1p {d : ℕ}
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {lam : ℝ}
    {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2}
    (hmin : IsPerturbedDirichletMinimizer (altPhillipsPotential γ) lam
      (unitBallOpens (EuclideanSpace ℝ (Fin d))) u)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r) (hball : dist x₀ 0 + r ≤ 1) :
    IsPerturbedDirichletMinimizer (altPhillipsPotential γ) lam
      (unitBallOpens (EuclideanSpace ℝ (Fin d)))
      (rescaledUnitBallW1p u x₀ r hr hball (r ^ (-altPhillipsExponent γ)) 0) := by
  have hσ : 0 < r ^ (-altPhillipsExponent γ) := Real.rpow_pos_of_pos hr _
  have hres := isPerturbedDirichletMinimizer_altPhillipsPotential_rescaled
    hγ0 hγ1 hmin hr hball hσ
  have hexp : -altPhillipsExponent γ * (2 - γ) + 2 = 0 := by
    linarith [altPhillipsExponent_scaling_eq (by linarith : γ ≠ 2)]
  have hcouple : (r ^ (-altPhillipsExponent γ)) ^ (2 - γ) * r ^ 2 * lam = lam := by
    calc (r ^ (-altPhillipsExponent γ)) ^ (2 - γ) * r ^ 2 * lam
        = (r ^ (-altPhillipsExponent γ * (2 - γ)) * r ^ (2 : ℝ)) * lam := by
            rw [← Real.rpow_mul hr.le, Real.rpow_two]
      _ = r ^ (-altPhillipsExponent γ * (2 - γ) + 2) * lam := by rw [← Real.rpow_add hr]
      _ = lam := by rw [hexp, Real.rpow_zero, one_mul]
  rwa [hcouple] at hres

private lemma tendsto_setAverage_closedBall_of_continuousAt {X E : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g : X → E} {x : X} {V : Set X} (hV : V ∈ 𝓝 x)
    (hf : IntegrableAtFilter f (𝓝 x) μ) (h : f =ᵐ[μ.restrict V] g)
    (hg : ContinuousAt g x) :
    Tendsto (fun r => ⨍ y in Metric.closedBall x r, f y ∂μ) (𝓝[>] 0) (𝓝 (g x)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_ball.mem_iff.1
    (inter_mem hV (hg.preimage_mem_nhds (Metric.closedBall_mem_nhds (g x) (half_pos hε))))
  have hfg : ∀ᵐ y ∂μ.restrict (Metric.ball x δ), f y ∈ Metric.closedBall (g x) (ε / 2) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hy => (hsub hy).1) h,
      self_mem_ae_restrict measurableSet_ball] with y hy hyδ
    exact hy ▸ (hsub hyδ).2
  filter_upwards [eventually_setAverage_closedBall_mem (convex_closedBall _ _)
    Metric.isClosed_closedBall hδ hf hfg] with r hr
  exact (Metric.mem_closedBall.1 hr).trans_lt (half_lt_self hε)

/-- Pointwise convergence of shrinking closed-ball averages and exact precise representative
formula on `x₀ + r • ball 0 R` when the rescaled function `rescaledUnitBallW1p u x₀ r hr hball σ p`
has a continuous precise representative on `ball 0 R` (`R ≤ 1`, `σ ≠ 0`). -/
theorem preciseRepresentative_rescaledUnitBallW1p_eq_of_continuousOn {d : ℕ}
    {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} {hr : 0 < r} {hball : dist x₀ 0 + r ≤ 1}
    {σ p R : ℝ} (hσ : σ ≠ 0) (hR : R ≤ 1)
    (hcont : ContinuousOn
      (preciseRepresentative volume (W1p.value (rescaledUnitBallW1p u x₀ r hr hball σ p)))
      (Metric.ball 0 R))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Metric.ball 0 R) :
    Tendsto (fun s => ⨍ z in Metric.closedBall (x₀ + r • y) s, W1p.value u z ∂volume)
      (𝓝[>] 0)
      (𝓝 (σ⁻¹ *
        preciseRepresentative volume (W1p.value (rescaledUnitBallW1p u x₀ r hr hball σ p)) y +
        p)) ∧
    preciseRepresentative volume (W1p.value u) (x₀ + r • y) =
      σ⁻¹ *
        preciseRepresentative volume (W1p.value (rescaledUnitBallW1p u x₀ r hr hball σ p)) y +
        p := by
  set w := rescaledUnitBallW1p u x₀ r hr hball σ p
  set wStar := preciseRepresentative volume (W1p.value w)
  set x := x₀ + r • y
  have hy_norm : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
  have hx_unit :
      x ∈ (unitBallOpens (EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [coe_unitBallOpens, Metric.mem_ball, dist_zero_right]
    calc ‖x₀ + r • y‖ ≤ ‖x₀‖ + ‖r • y‖ := norm_add_le _ _
      _ = dist x₀ 0 + r * ‖y‖ := by rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
      _ < dist x₀ 0 + r * 1 := by gcongr; exact hy_norm.trans_le hR
      _ ≤ 1 := by linarith
  have hx_ball : x ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (hy_norm.trans_le hR)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z => σ⁻¹ * wStar (r⁻¹ • (z - x₀)) + p
  have hgy : g x = σ⁻¹ * wStar y + p := by
    simp only [g, x, add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  have hg_cont : ContinuousAt g x := by
    have hwStar_at : ContinuousAt wStar y := hcont.continuousAt (Metric.isOpen_ball.mem_nhds hy)
    have hxy_eq : r⁻¹ • (x - x₀) = y := by
      simp only [x, add_sub_cancel_left, inv_smul_smul₀ hr.ne']
    rw [← hxy_eq] at hwStar_at
    have haff : ContinuousAt (fun z : EuclideanSpace ℝ (Fin d) => r⁻¹ • (z - x₀)) x :=
      ((continuous_id.sub continuous_const).const_smul r⁻¹).continuousAt
    have hcomp : ContinuousAt (fun z : EuclideanSpace ℝ (Fin d) => wStar (r⁻¹ • (z - x₀))) x :=
      ContinuousAt.comp (g := wStar) (f := fun z : EuclideanSpace ℝ (Fin d) => r⁻¹ • (z - x₀))
        hwStar_at haff
    exact (continuousAt_const.mul hcomp).add continuousAt_const
  have hae_unit : (fun y' => W1p.value u (x₀ + r • y')) =ᵐ[volume.restrict (Metric.ball 0 1)]
      fun y' => σ⁻¹ * wStar y' + p := by
    have h1 : (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Metric.ball 0 1)]
        fun y' => σ * (W1p.value u (x₀ + r • y') - p) := by
      simpa only [coe_unitBallOpens] using value_rescaledUnitBallW1p_ae u x₀ hr hball σ p
    have h2 : (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Metric.ball 0 1)]
        wStar := by
      simpa only [coe_unitBallOpens] using W1p.ae_eq_preciseRepresentative w
    filter_upwards [h1, h2] with y' hy1 hy2
    have hinv : σ⁻¹ * (σ * (W1p.value u (x₀ + r • y') - p)) + p =
        W1p.value u (x₀ + r • y') := by
      field_simp [hσ]
      ring
    rw [← hy2, hy1, hinv]
  have hae_ball : (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Metric.ball x₀ r)] g := by
    have hae_unit' : (fun y' => W1p.value u (x₀ + r • y')) =ᵐ[
        volume.restrict (Metric.ball (-(r⁻¹ • x₀) + r⁻¹ • x₀) (r⁻¹ * r))]
        fun y' => σ⁻¹ * wStar y' + p := by
      simpa [inv_mul_cancel₀ hr.ne'] using hae_unit
    have hpull := ae_restrict_ball_add_smul (-(r⁻¹ • x₀)) x₀ (inv_pos.2 hr) r hae_unit'
    filter_upwards [hpull] with z hz
    have haff_eq : -(r⁻¹ • x₀) + r⁻¹ • z = r⁻¹ • (z - x₀) := by
      rw [smul_sub, sub_eq_neg_add]
    have hback : x₀ + r • (r⁻¹ • (z - x₀)) = z := by
      rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
    change W1p.value u (x₀ + r • (-(r⁻¹ • x₀) + r⁻¹ • z)) =
      σ⁻¹ * wStar (-(r⁻¹ • x₀) + r⁻¹ • z) + p at hz
    rw [haff_eq, hback] at hz
    exact hz
  have htend : Tendsto (fun s => ⨍ z in Metric.closedBall x s, W1p.value u z ∂volume)
      (𝓝[>] 0) (𝓝 (σ⁻¹ * wStar y + p)) := by
    rw [← hgy]
    exact tendsto_setAverage_closedBall_of_continuousAt (Metric.isOpen_ball.mem_nhds hx_ball)
      (W1p.integrableAtFilter_value_of_mem u hx_unit) hae_ball hg_cont
  exact ⟨htend, preciseRepresentative_eq_of_tendsto htend⟩

end RescalingHelpers

/-! ### Weak maximum principle for harmonic replacements on the unit ball -/

section HarmonicMaximumPrinciple

private lemma posPartAbove_mem_w1p0Submodule_of_sub_mem {n : ℕ} {k : ℝ} (hk : 0 ≤ k)
    {u g : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hug : u - g ∈ w1p0Submodule volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
    (hg : ∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))),
      W1p.value g x ≤ k) :
    W1p.posPartAbove (by norm_num) hk u ∈
      w1p0Submodule volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2 := by
  let B := unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))
  have hclosed : IsClosed {z : W1p volume B 2 |
      W1p.posPartAbove (by norm_num) hk (z + g) ∈ w1p0Submodule volume B 2} :=
    (w1p0Submodule volume B 2).isClosed.preimage
      ((W1p.continuous_posPartAbove (by norm_num) hk).comp (continuous_id.add continuous_const))
  have hmem := w1p0Submodule_subset_of_isClosed hclosed (fun phi => ?_) hug
  · simpa only [Set.mem_ofPred_eq, sub_add_cancel] using hmem
  · refine W1p.mem_w1p0Submodule_of_isCompact (by norm_num)
      phi.hasCompactSupport phi.tsupport_subset ?_
    filter_upwards [
      W1p.value_posPartAbove_ae (by norm_num) hk (W1p.ofTestFunctionₗ volume B 2 phi + g),
      W1p.value_add_ae (W1p.ofTestFunctionₗ volume B 2 phi) g,
      testFunctionLp_apply_ae (mu := volume) 2 phi, hg] with x hpos hadd hphi hgx hxK
    rw [hpos, hadd, Pi.add_apply, W1p.value_ofTestFunctionₗ, hphi,
      image_eq_zero_of_notMem_tsupport hxK, zero_add, max_eq_right (sub_nonpos.mpr hgx)]

private lemma energyFormH1_one_zero_zero_nonpos_of_gradient_ae_eq_neg {n : ℕ}
    {h u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hh : ∀ v : W1p0 volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      energyFormH1 (fun _ => 1) 0 0 h
        (v : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2) = 0)
    (hgrad : (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      =ᵐ[volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1))))]
      fun x => -W1p.gradient h x) :
    ∀ v : W1p0 volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      (∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))),
        0 ≤ W1p.value (v : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2) x) →
      energyFormH1 (fun _ => 1) 0 0 u
        (v : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2) ≤ 0 := by
  let B := unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))
  intro v _
  have hv := hh v
  rw [energyFormH1_zero_zero_eq_setIntegral] at hv ⊢
  simp only [matrixBilinearForm_one_apply] at hv ⊢
  have hint : ∫ x in B,
      (W1p.gradient (v : W1p volume B 2) x).ofLp ⬝ᵥ (W1p.gradient u x).ofLp =
      -∫ x in B,
        (W1p.gradient (v : W1p volume B 2) x).ofLp ⬝ᵥ (W1p.gradient h x).ofLp := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    have hneg : ∀ a b : EuclideanSpace ℝ (Fin (n + 1)),
        a.ofLp ⬝ᵥ (-b).ofLp = -(a.ofLp ⬝ᵥ b.ofLp) := fun a b => by simp [dotProduct]
    filter_upwards [hgrad] with x hx
    rw [hx, hneg]
  rw [hint, hv, neg_zero]

/-- If `w ∈ W^{1,2}(B_1)` is nonnegative almost everywhere and `h ∈ W^{1,2}(B_1)` is its harmonic
replacement (`w - h ∈ W^{1,2}_0(B_1)` and `∫ ⟨∇h, ∇v⟩ = 0` for all `v ∈ W^{1,2}_0(B_1)`), then
`h` is nonnegative almost everywhere on `B_1`. -/
theorem harmonicReplacement_nonneg_ae_of_nonneg_ae {n : ℕ}
    {w h : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hw : ∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))),
      0 ≤ W1p.value w x)
    (hwh : w - h ∈ w1p0Submodule volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
    (hh : ∀ v : W1p0 volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      energyFormH1 (fun _ => 1) 0 0 h
        (v : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2) = 0) :
    ∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))),
      0 ≤ W1p.value h x := by
  let B := unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))
  have h1 := uniformlyEllipticOn_const_one_one (n := Fin (n + 1))
    (B : Set (EuclideanSpace ℝ (Fin (n + 1))))
  have hsub : (-h) - (-w) ∈ w1p0Submodule volume B 2 := by
    simpa only [neg_sub_neg] using hwh
  have hnw : ∀ᵐ x ∂volume.restrict B, W1p.value (-w) x ≤ 0 := by
    filter_upwards [hw, W1p.value_neg_ae w] with x hwx hneg
    rw [hneg, Pi.neg_apply]
    exact neg_nonpos.mpr hwx
  have hbdry : W1p.posPart (by norm_num) (-h) ∈ w1p0Submodule volume B 2 := by
    rw [← W1p.posPartAbove_zero]
    exact posPartAbove_mem_w1p0Submodule_of_sub_mem le_rfl hsub hnw
  have hgrad : (W1p.gradient (-h) : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict B]
      fun x => -W1p.gradient h x := by
    rw [W1p.gradient_neg]
    exact Lp.coeFn_neg (W1p.gradient h)
  have hB_sub : (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball 0 1 :=
    (coe_unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))).subset
  have hle := UniformlyEllipticOn.value_nonpos_of_small_drift_of_subset_ball
    (b := 0) (c := 0) (beta := 0) (gamma := 0) h1
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => le_rfl)
    (z := 0) (R := 1) hB_sub (by norm_num) hbdry
    (energyFormH1_one_zero_zero_nonpos_of_gradient_ae_eq_neg hh hgrad)
  filter_upwards [hle, W1p.value_neg_ae h] with x hx hneg
  rw [hneg, Pi.neg_apply] at hx
  exact neg_nonpos.mp hx

/-- If `w ∈ W^{1,2}(B_1)` satisfies `c₁ ≤ w ≤ c₂` almost everywhere (`0 ≤ c₁`) and
`h ∈ W^{1,2}(B_1)` is its harmonic replacement (`w - h ∈ W^{1,2}_0(B_1)` and `∫ ⟨∇h, ∇v⟩ = 0` for
all `v ∈ W^{1,2}_0(B_1)`), then `c₁ ≤ h ≤ c₂` almost everywhere on `B_1`. -/
theorem harmonicReplacement_bounds_ae_of_bounds_ae {n : ℕ}
    {w h : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hw : ∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))),
      c₁ ≤ W1p.value w x ∧ W1p.value w x ≤ c₂)
    (hwh : w - h ∈ w1p0Submodule volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
    (hh : ∀ v : W1p0 volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      energyFormH1 (fun _ => 1) 0 0 h
        (v : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2) = 0) :
    ∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))),
      c₁ ≤ W1p.value h x ∧ W1p.value h x ≤ c₂ := by
  let B := unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))
  have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    rw [coe_unitBallOpens]
    exact isFiniteMeasure_restrict.2
      (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin (n + 1)))) (r := 1)).ne
  have h1 := uniformlyEllipticOn_const_one_one (n := Fin (n + 1))
    (B : Set (EuclideanSpace ℝ (Fin (n + 1))))
  have hc₂ : 0 ≤ c₂ := by
    have hpos : volume (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ 0 := by
      rw [coe_unitBallOpens]
      exact (measure_ball_pos volume 0 one_pos).ne'
    have : NeBot (ae (volume.restrict B)) :=
      ae_neBot.2 (by simpa using hpos)
    obtain ⟨x₀, hx₀⟩ := hw.exists
    exact hc₁.trans (hx₀.1.trans hx₀.2)
  let u₁ : W1p volume B 2 := -h + W1p.const c₁
  have hsub₁ : u₁ - (-w + W1p.const c₁) ∈ w1p0Submodule volume B 2 := by
    have heq : u₁ - (-w + W1p.const (Omega := B) c₁) = w - h := by
      dsimp only [u₁]
      abel
    rw [heq]
    exact hwh
  have hw₁ : ∀ᵐ x ∂volume.restrict B, W1p.value (-w + W1p.const (Omega := B) c₁) x ≤ 0 := by
    filter_upwards [hw, W1p.value_add_const_ae (-w) c₁, W1p.value_neg_ae w]
      with x hwx hadd hneg
    rw [hadd, hneg, Pi.neg_apply]
    linarith [hwx.1]
  have hbdry₁ : W1p.posPart (by norm_num) u₁ ∈ w1p0Submodule volume B 2 := by
    rw [← W1p.posPartAbove_zero]
    exact posPartAbove_mem_w1p0Submodule_of_sub_mem le_rfl hsub₁ hw₁
  have hgrad₁ : (W1p.gradient u₁ : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict B]
      fun x => -W1p.gradient h x := by
    dsimp only [u₁]
    rw [W1p.gradient_add_const, W1p.gradient_neg]
    exact Lp.coeFn_neg (W1p.gradient h)
  have hB_sub : (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball 0 1 :=
    (coe_unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))).subset
  have hlow := UniformlyEllipticOn.value_nonpos_of_small_drift_of_subset_ball
    (b := 0) (c := 0) (beta := 0) (gamma := 0) h1
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => le_rfl)
    (z := 0) (R := 1) hB_sub (by norm_num) hbdry₁
    (energyFormH1_one_zero_zero_nonpos_of_gradient_ae_eq_neg hh hgrad₁)
  have hsub₂ : h - w ∈ w1p0Submodule volume B 2 := by
    rw [← neg_sub]
    exact (w1p0Submodule volume B 2).neg_mem hwh
  have hbdry₂ : W1p.posPartAbove (by norm_num) hc₂ h ∈ w1p0Submodule volume B 2 :=
    posPartAbove_mem_w1p0Submodule_of_sub_mem hc₂ hsub₂ (hw.mono fun _ hx => hx.2)
  have hhigh := UniformlyEllipticOn.value_le_const_of_small_drift_of_subset_ball
    (b := 0) (c := 0) (beta := 0) (gamma := 0) h1
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => le_rfl)
    (z := 0) (R := 1) hB_sub (by norm_num) hc₂ hbdry₂
    (fun v _ => (hh v).le)
  filter_upwards [hlow, hhigh, W1p.value_add_const_ae (-h) c₁, W1p.value_neg_ae h]
    with x hx1 hx2 hadd hneg
  change W1p.value (-h + W1p.const c₁) x ≤ 0 at hx1
  rw [hadd, hneg, Pi.neg_apply] at hx1
  exact ⟨by linarith, hx2⟩

end HarmonicMaximumPrinciple

/-! ### Compact and two-regime Hölder gluing lemmas -/

section HolderGluing

/-- A function that is locally `α`-Hölder on a ball around every point of a compact set `K` is
globally `α`-Hölder on `K`. -/
theorem holderOnWith_of_isCompact_of_locally_holderOnWith
    {E F : Type*} [PseudoMetricSpace E] [SeminormedAddCommGroup F]
    {K : Set E} (hK : IsCompact K) {α : ℝ≥0} {f : E → F}
    (hf : ∀ x ∈ K, ∃ r > 0, ∃ C : ℝ≥0, HolderOnWith C α f (Metric.ball x r)) :
    ∃ C : ℝ≥0, HolderOnWith C α f K := by
  obtain ⟨δ, hδ, C, _, hC, _⟩ := hK.exists_holderOnWith_thickening_and_norm_le hf
  exact ⟨C, hC.mono (Metric.self_subset_thickening hδ K)⟩

/-- Two-regime Hölder gluing lemma: if `0 ≤ ρ x` on `S`, `‖g x‖ ≤ C_g * ρ x ^ α` on `S`
(`0 < α`), and `g` is `α`-Hölder with constant `C_loc` on `Metric.ball x (ρ x / 2)` whenever
`x ∈ S` and `0 < ρ x`, then `g` is `α`-Hölder on `S` with constant
`Real.toNNReal (max C_loc (2 ^ (1 + α) * C_g))`. -/
theorem holderOnWith_of_locally_holderOnWith_and_growth
    {E F : Type*} [PseudoMetricSpace E] [SeminormedAddCommGroup F]
    {S : Set E} {ρ : E → ℝ} {g : E → F} {C_g : ℝ} {C_loc α : ℝ≥0}
    (hα : 0 < α)
    (hρ : ∀ x ∈ S, 0 ≤ ρ x)
    (hg_growth : ∀ x ∈ S, ‖g x‖ ≤ C_g * ρ x ^ (α : ℝ))
    (hg_loc : ∀ x ∈ S, 0 < ρ x → HolderOnWith C_loc α g (Metric.ball x (ρ x / 2))) :
    HolderOnWith (Real.toNNReal (max (C_loc : ℝ) (2 ^ (1 + (α : ℝ)) * C_g))) α g S := by
  have hα_pos : (0 : ℝ) < α := NNReal.coe_pos.2 hα
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  set M : ℝ := max (C_loc : ℝ) (2 ^ (1 + (α : ℝ)) * C_g)
  rcases lt_or_ge (dist x y) (max (ρ x) (ρ y) / 2) with hlt | hge
  · suffices hmain : ∀ a ∈ S, ∀ b ∈ S, ρ b ≤ ρ a →
        dist a b < max (ρ a) (ρ b) / 2 →
        dist (g a) (g b) ≤ (Real.toNNReal M : ℝ) * dist a b ^ (α : ℝ) by
      rcases le_total (ρ y) (ρ x) with hyx | hxy
      · exact hmain x hx y hy hyx hlt
      · rw [dist_comm (g x) (g y), dist_comm x y]
        exact hmain y hy x hx hxy (by simpa only [dist_comm, max_comm] using hlt)
    intro a ha b hb hba hab
    rw [max_eq_left hba] at hab
    have hρa : 0 < ρ a := by linarith [dist_nonneg (x := a) (y := b)]
    have ha_ball : a ∈ Metric.ball a (ρ a / 2) := Metric.mem_ball_self (half_pos hρa)
    have hb_ball : b ∈ Metric.ball a (ρ a / 2) := by
      rw [Metric.mem_ball, dist_comm]
      exact hab
    have hloc := (hg_loc a ha hρa).dist_le ha_ball hb_ball
    have hCM : (C_loc : ℝ) ≤ Real.toNNReal M :=
      (le_max_left _ _).trans (Real.le_coe_toNNReal M)
    exact hloc.trans (mul_le_mul_of_nonneg_right hCM (Real.rpow_nonneg dist_nonneg _))
  · rcases lt_or_ge C_g 0 with hCg | hCg
    · have hzero : ∀ z ∈ S, ‖g z‖ ≤ 0 := by
        intro z hz
        rcases eq_or_lt_of_le (hρ z hz) with h0 | hpos
        · have hgz := hg_growth z hz
          rwa [← h0, Real.zero_rpow hα_pos.ne', mul_zero] at hgz
        · have hpow : 0 < ρ z ^ (α : ℝ) := Real.rpow_pos_of_pos hpos _
          linarith [norm_nonneg (g z), hg_growth z hz, mul_neg_of_neg_of_pos hCg hpow]
      have hdist0 : dist (g x) (g y) ≤ 0 := by
        linarith [dist_le_norm_add_norm (g x) (g y), hzero x hx, hzero y hy]
      exact hdist0.trans (by positivity)
    · have hrx : ρ x ≤ 2 * dist x y := by linarith [le_max_left (ρ x) (ρ y)]
      have hry : ρ y ≤ 2 * dist x y := by linarith [le_max_right (ρ x) (ρ y)]
      have hrx_pow : ρ x ^ (α : ℝ) ≤ 2 ^ (α : ℝ) * dist x y ^ (α : ℝ) := by
        calc ρ x ^ (α : ℝ) ≤ (2 * dist x y) ^ (α : ℝ) :=
              Real.rpow_le_rpow (hρ x hx) hrx hα_pos.le
          _ = 2 ^ (α : ℝ) * dist x y ^ (α : ℝ) :=
              Real.mul_rpow zero_le_two dist_nonneg
      have hry_pow : ρ y ^ (α : ℝ) ≤ 2 ^ (α : ℝ) * dist x y ^ (α : ℝ) := by
        calc ρ y ^ (α : ℝ) ≤ (2 * dist x y) ^ (α : ℝ) :=
              Real.rpow_le_rpow (hρ y hy) hry hα_pos.le
          _ = 2 ^ (α : ℝ) * dist x y ^ (α : ℝ) :=
              Real.mul_rpow zero_le_two dist_nonneg
      calc dist (g x) (g y) ≤ ‖g x‖ + ‖g y‖ := dist_le_norm_add_norm _ _
        _ ≤ C_g * ρ x ^ (α : ℝ) + C_g * ρ y ^ (α : ℝ) :=
            add_le_add (hg_growth x hx) (hg_growth y hy)
        _ ≤ C_g * (2 ^ (α : ℝ) * dist x y ^ (α : ℝ)) +
              C_g * (2 ^ (α : ℝ) * dist x y ^ (α : ℝ)) := by gcongr
        _ = (2 * 2 ^ (α : ℝ) * C_g) * dist x y ^ (α : ℝ) := by ring
        _ = (2 ^ (1 + (α : ℝ)) * C_g) * dist x y ^ (α : ℝ) := by
            rw [Real.rpow_add zero_lt_two, Real.rpow_one]
        _ ≤ (Real.toNNReal M : ℝ) * dist x y ^ (α : ℝ) := by
            gcongr
            exact (le_max_right _ _).trans (Real.le_coe_toNNReal M)

end HolderGluing

end Papers.arxiv_2607_08685
