module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Kishore Nori, "Adaptive
   anisotropic composite quadratures for residual minimisation in neural PDE approximations",
   arXiv:2605.00308, https://arxiv.org/abs/2605.00308. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00308.PoissonSettings
public import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

/-!
# Linear Transport Residual Formulation

Formalization of the Section 2 linear transport PDE residual setting (`analysis.tex:105–117`) of
`arXiv:2605.00308`:

* `inflowBoundary`, `inflowSurfaceMeasure`, `inflowSurfaceMeasure_le_smul`,
  `measurableSet_inflowBoundary_of_continuousOn`, `inflowSurfaceMeasure_restrict_eq`:
  the inflow boundary $\Gamma_- = \{x \in \partial\Omega : \boldsymbol{\beta} \cdot \mathbf{n}(x)
  < 0\}$ (`analysis.tex:111`) and the $|\boldsymbol{\beta} \cdot \mathbf{n}|$-weighted boundary
  measure supported on $\Gamma_-$.
* `IsSolenoidalOn`, `isSolenoidalOn_of_trace_fderiv_eq_zero`,
  `trace_fderiv_eq_zero_of_isSolenoidalOn`: weak distributional divergence-free condition
  $\nabla \cdot \boldsymbol{\beta} = 0$ on $\Omega$ and exact equivalence with
  $\mathrm{tr}(D\boldsymbol{\beta}) = 0$ for $C^1$ fields.
* `advectionGraphSubmodule`, `AdvectionGraphSpace`, `advectionDerivativeL`,
  `isClosed_advectionGraphSubmodule`, `completeSpace_advectionGraphSpace`, `betaDotGradL`,
  `advectionOfW1pL`, `advectionDerivativeL_advectionOfW1pL_ae`: the complete Banach graph space
  $L^2_{\boldsymbol{\beta}}(\Omega) = \{u \in L^2(\Omega) : \boldsymbol{\beta} \cdot \nabla u
  \in L^2(\Omega)\}$ (`analysis.tex:113`), its weak directional derivative projection, and the
  continuous linear embedding $W^{1,2}(\Omega) \to L^2_{\boldsymbol{\beta}}(\Omega)$.
* `inflowTraceOfW1pL`, `transportResidualH1Op`,
  `residualLoss_transportResidualH1Op_pow_two_div`,
  `transportResidualH1Op_unitInterval_example`: inflow trace operator, coupled transport residual
  operator on $W^{1,2}(\Omega)$ (where boundary traces are canonically well-defined on arbitrary
  bounded Lipschitz domains), exact integral loss formula matching equation (116), and a concrete
  1D constant-velocity witness on $(-1, 1)$.

## Source correspondence

* `analysis.tex`, Section 2 (`lines 105–117`, equation (116)):
  `inflowBoundary`, `inflowSurfaceMeasure`, `IsSolenoidalOn`, `AdvectionGraphSpace`,
  `advectionDerivativeL`, `advectionOfW1pL`, `inflowTraceOfW1pL`, `transportResidualH1Op`,
  `residualLoss_transportResidualH1Op_pow_two_div`, `transportResidualH1Op_unitInterval_example`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2605_00308
open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

private abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev E1 := EuclideanSpace ℝ (Fin 1)

/-- Almost-everywhere frontier membership under `euclideanSurfaceMeasure`. -/
theorem ae_mem_frontier_euclideanSurfaceMeasure {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [euclideanSurfaceMeasure_def]; exact ae_restrict_mem isClosed_frontier.measurableSet

/-- Restricting `euclideanSurfaceMeasure Ω` to `frontier Ω` is the identity. -/
theorem restrict_frontier_euclideanSurfaceMeasure {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    (euclideanSurfaceMeasure Ω).restrict (frontier Ω) = euclideanSurfaceMeasure Ω := by
  rw [euclideanSurfaceMeasure_def, Measure.restrict_restrict isClosed_frontier.measurableSet,
    inter_self]

section InflowDefs
variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
  (β n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- Inflow boundary `Γ_- = {x ∈ ∂Ω | ⟪β x, n x⟫_ℝ < 0}` (`analysis.tex:111`). -/
def inflowBoundary : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) | ⟪β x, n x⟫_ℝ < 0}

/-- Definitional unfolding of `inflowBoundary`. -/
theorem inflowBoundary_def : inflowBoundary Ω β n =
    {x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) | ⟪β x, n x⟫_ℝ < 0} := rfl

/-- Membership characterization for `inflowBoundary`. -/
@[simp, grind =] theorem mem_inflowBoundary_iff (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ inflowBoundary Ω β n ↔
      x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧ ⟪β x, n x⟫_ℝ < 0 := Iff.rfl

/-- Weighted inflow boundary measure `|β · n| 1_{Γ_-} σ_∂` (`analysis.tex:114, 116`). -/
def inflowSurfaceMeasure : Measure (EuclideanSpace ℝ (Fin d)) :=
  (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).withDensity fun x ↦
    ENNReal.ofReal (if ⟪β x, n x⟫_ℝ < 0 then |⟪β x, n x⟫_ℝ| else 0)

/-- Definitional unfolding of `inflowSurfaceMeasure`. -/
theorem inflowSurfaceMeasure_def :
    inflowSurfaceMeasure Ω β n =
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).withDensity fun x ↦
        ENNReal.ofReal (if ⟪β x, n x⟫_ℝ < 0 then |⟪β x, n x⟫_ℝ| else 0) := rfl

/-- Domination `inflowSurfaceMeasure Ω β n ≤ C • euclideanSurfaceMeasure Ω` on `frontier Ω`. -/
theorem inflowSurfaceMeasure_le_smul
    (hbn : ∃ C : ℝ, ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), |⟪β x, n x⟫_ℝ| ≤ C) :
    inflowSurfaceMeasure Ω β n ≤ ENNReal.ofReal (max hbn.choose 0) •
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [inflowSurfaceMeasure_def, withDensity_apply _ hs, smul_apply, smul_eq_mul,
    ← setLIntegral_const]; refine setLIntegral_mono_ae' hs ?_
  filter_upwards [ae_mem_frontier_euclideanSurfaceMeasure Ω] with x hx _
  apply ENNReal.ofReal_le_ofReal; split_ifs
  exacts [(hbn.choose_spec x hx).trans (le_max_left _ _), le_max_right _ _]
end InflowDefs

/-- Measurability of `inflowBoundary Ω β n` when `β` and `n` are continuous on `frontier Ω`. -/
theorem measurableSet_inflowBoundary_of_continuousOn {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {β n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hβ : ContinuousOn β (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hn : ContinuousOn n (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MeasurableSet (inflowBoundary Ω β n) := by
  let S := frontier (Ω : Set (Ed d))
  have hc : Continuous fun x : S ↦ ⟪β x, n x⟫_ℝ := (continuousOn_iff_continuous_domRestrict.mp
    hβ).inner (continuousOn_iff_continuous_domRestrict.mp hn)
  rw [show inflowBoundary Ω β n = Subtype.val '' {x : S | ⟪β x, n x⟫_ℝ < 0} by
    ext x; simp [S, inflowBoundary_def, and_comm]]
  exact isClosed_frontier.isClosedEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr
    (isOpen_lt hc continuous_const).measurableSet

/-- Restricting `inflowSurfaceMeasure Ω β n` to measurable `inflowBoundary Ω β n` is unchanged. -/
theorem inflowSurfaceMeasure_restrict_eq {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {β n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hmeas : MeasurableSet (inflowBoundary Ω β n)) :
    (inflowSurfaceMeasure Ω β n).restrict (inflowBoundary Ω β n) = inflowSurfaceMeasure Ω β n := by
  let w : Ed d → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (if ⟪β x, n x⟫_ℝ < 0 then |⟪β x, n x⟫_ℝ| else 0)
  have hae : w =ᵐ[euclideanSurfaceMeasure (Ω : Set (Ed d))] (inflowBoundary Ω β n).indicator w := by
    filter_upwards [ae_mem_frontier_euclideanSurfaceMeasure Ω] with x hx
    by_cases hlt : ⟪β x, n x⟫_ℝ < 0
    · rw [Set.indicator_of_mem ((mem_inflowBoundary_iff Ω β n x).mpr ⟨hx, hlt⟩)]
    · rw [Set.indicator_of_notMem fun h ↦ hlt ((mem_inflowBoundary_iff Ω β n x).mp h).2]
      simp [w, hlt]
  rw [inflowSurfaceMeasure_def, restrict_withDensity hmeas, ← withDensity_indicator hmeas]
  exact (withDensity_congr_ae hae).symm

section Solenoidal
variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
  (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- Weak solenoidal condition `div β = 0` on `Ω`: `∫ ⟪∇φ, β⟫ = 0` for all `φ ∈ 𝓓(Ω, ℝ)`. -/
def IsSolenoidalOn : Prop := ∀ φ : 𝓓(Ω, ℝ), ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, β x⟫_ℝ = 0

/-- Definitional unfolding of `IsSolenoidalOn`. -/
theorem isSolenoidalOn_def : IsSolenoidalOn Ω β =
    ∀ φ : 𝓓(Ω, ℝ), ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, β x⟫_ℝ = 0 := rfl

/-- Characterization of `IsSolenoidalOn`. -/
@[simp, grind =] theorem isSolenoidalOn_iff : IsSolenoidalOn Ω β ↔
    ∀ φ : 𝓓(Ω, ℝ), ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, β x⟫_ℝ = 0 := Iff.rfl
end Solenoidal

private lemma hasWeakFDerivOn_of_contDiffOn_one {d : ℕ} {Ω : Opens (Ed d)} {β : Ed d → Ed d}
    (hβ : ContDiffOn ℝ 1 β (Ω : Set (Ed d))) : HasWeakFDerivOn volume Ω β (fderiv ℝ β) :=
  hasWeakFDerivOn_of_differentiableOn ((hβ.continuousOn_fderiv_of_isOpen Ω.isOpen
    le_rfl).locallyIntegrableOn Ω.isOpen.measurableSet) fun x hx ↦ (hβ.differentiableOn one_ne_zero
    x hx).differentiableAt (Ω.isOpen.mem_nhds hx)

/-- Any `C¹` field on `Ω` with pointwise zero divergence `tr(Dβ) = 0` is weakly solenoidal. -/
theorem isSolenoidalOn_of_trace_fderiv_eq_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hβ : ContDiffOn ℝ 1 β (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hdiv : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ β x : _ →ₗ[ℝ] _) = 0) :
    IsSolenoidalOn Ω β := fun φ ↦ by
  rw [(hasWeakFDerivOn_of_contDiffOn_one hβ).integral_inner_gradient_eq_neg_integral_smul_trace φ]
  have h0 : (fun x ↦ (φ : Ed d → ℝ) x * LinearMap.trace ℝ (Ed d) (fderiv ℝ β x : _ →ₗ[ℝ] _)) =
      0 := by
    ext x; by_cases hx : x ∈ (Ω : Set (Ed d))
    · simp [hdiv x hx]
    · simp [φ.zero_on_compl hx]
  simp [h0]

/-- Conversely, any `C¹` weakly solenoidal field on `Ω` satisfies `tr(Dβ) = 0` pointwise on `Ω`. -/
theorem trace_fderiv_eq_zero_of_isSolenoidalOn {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hβ : ContDiffOn ℝ 1 β (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsol : IsSolenoidalOn Ω β) : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ β x : _ →ₗ[ℝ] _) = 0 := by
  let S := (Ω : Set (Ed d)); let tr : Ed d → ℝ := fun x ↦ LinearMap.trace ℝ (Ed d) (fderiv ℝ β x)
  have htr_cont : ContinuousOn tr S := by simpa [Function.comp_def, tr] using
    (traceCLM ℝ (Ed d)).continuous.comp_continuousOn (hβ.continuousOn_fderiv_of_isOpen Ω.isOpen
      le_rfl)
  have hae : tr =ᵐ[volume.restrict S] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    refine Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (htr_cont.locallyIntegrableOn
      Ω.isOpen.measurableSet) fun g hg hgc hgs ↦ ?_
    let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩; have h0 := (hasWeakFDerivOn_of_contDiffOn_one
      hβ).integral_inner_gradient_eq_neg_integral_smul_trace φ
    change ∫ x, ⟪∇ (φ : Ed d → ℝ) x, β x⟫_ℝ = -∫ x, g x • tr x at h0
    rw [hsol φ, eq_comm, neg_eq_zero] at h0; exact h0
  exact fun x hx ↦ Measure.eqOn_open_of_ae_eq hae Ω.isOpen htr_cont continuousOn_const hx

section AdvectionSpace
variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
  (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- Weak advection graph submodule of `(u, g) ∈ L²(Ω) × L²(Ω)` with `∫_Ω ⟪∇φ, β⟫ u = -∫_Ω φ g`. -/
def advectionGraphSubmodule : Submodule ℝ (WithLp 2 (Lp ℝ 2 (volume.restrict (Ω : Set
    (EuclideanSpace ℝ (Fin d)))) × Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    where
  carrier := {p | ∀ φ : 𝓓(Ω, ℝ),
    Integrable (fun x ↦ ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, β x⟫_ℝ * p.fst x) (volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, β x⟫_ℝ *
      p.fst x = -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (φ : EuclideanSpace ℝ (Fin d) → ℝ) x
      * p.snd x}
  zero_mem' φ := by
    let μ := volume.restrict (Ω : Set (Ed d))
    have h0 : ∀ f : Ed d → ℝ, (fun x ↦ f x * (0 : Lp ℝ 2 μ) x) =ᵐ[μ] fun _ ↦ 0 := fun _ ↦
      (Lp.coeFn_zero ℝ 2 μ).mono fun _ hx ↦ by dsimp only; rw [hx, Pi.zero_apply, mul_zero]
    refine ⟨(integrable_zero _ _ _).congr (h0 _).symm, ?_⟩
    change ∫ x, _ * (0 : Lp ℝ 2 μ) x ∂μ = -∫ x, _ * (0 : Lp ℝ 2 μ) x ∂μ
    rw [integral_congr_ae (h0 _), integral_congr_ae (h0 _), integral_zero, neg_zero]
  add_mem' {p q} hp hq φ := by
    let μ := volume.restrict (Ω : Set (Ed d)); have hφ : MemLp (φ : Ed d → ℝ) 2 μ :=
      (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict _
    have ha : ∀ (f : Ed d → ℝ) (u v : Lp ℝ 2 μ), (fun x ↦ f x * (u + v) x) =ᵐ[μ] fun x ↦
        f x * u x + f x * v x := fun _ u v ↦ (Lp.coeFn_add u v).mono fun _ hx ↦ by
      dsimp only; rw [hx, Pi.add_apply, mul_add]
    have hp2 : Integrable (fun x ↦ (φ : Ed d → ℝ) x * p.snd x) μ := hφ.integrable_mul (Lp.memLp _)
    have hq2 : Integrable (fun x ↦ (φ : Ed d → ℝ) x * q.snd x) μ := hφ.integrable_mul (Lp.memLp _)
    refine ⟨((hp φ).1.add (hq φ).1).congr (ha _ p.fst q.fst).symm, ?_⟩
    change ∫ x, _ * (p.fst + q.fst) x ∂μ = -∫ x, _ * (p.snd + q.snd) x ∂μ
    rw [integral_congr_ae (ha _ p.fst q.fst), integral_add (hp φ).1 (hq φ).1, (hp φ).2, (hq φ).2,
      integral_congr_ae (ha _ p.snd q.snd), integral_add hp2 hq2]; ring
  smul_mem' c {p} hp φ := by
    let μ := volume.restrict (Ω : Set (Ed d))
    have hs : ∀ (f : Ed d → ℝ) (u : Lp ℝ 2 μ), (fun x ↦ f x * (c • u) x) =ᵐ[μ] fun x ↦
        c * (f x * u x) := fun _ u ↦ (Lp.coeFn_smul c u).mono fun _ hx ↦ by
      dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul]; ring
    refine ⟨((hp φ).1.const_mul c).congr (hs _ p.fst).symm, ?_⟩
    change ∫ x, _ * (c • p.fst) x ∂μ = -∫ x, _ * (c • p.snd) x ∂μ
    rw [integral_congr_ae (hs _ p.fst), integral_const_mul, (hp φ).2, integral_congr_ae
      (hs _ p.snd), integral_const_mul]; ring

/-- Definitional unfolding of `advectionGraphSubmodule`. -/
theorem advectionGraphSubmodule_def : (advectionGraphSubmodule Ω β : Set (WithLp 2 (Lp ℝ 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) × Lp ℝ 2 (volume.restrict (Ω : Set
    (EuclideanSpace ℝ (Fin d))))))) = {p | ∀ φ : 𝓓(Ω, ℝ), Integrable (fun x ↦ ⟪∇ (φ : EuclideanSpace
    ℝ (Fin d) → ℝ) x, β x⟫_ℝ * p.fst x) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧ ∫ x
    in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, β x⟫_ℝ * p.fst
    x = -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * p.snd
    x} := rfl

/-- Membership characterization for `advectionGraphSubmodule`. -/
@[simp, grind =] theorem mem_advectionGraphSubmodule_iff (p : WithLp 2 (Lp ℝ 2 (volume.restrict (Ω :
    Set (EuclideanSpace ℝ (Fin d)))) × Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin
    d)))))) : p ∈ advectionGraphSubmodule Ω β ↔ ∀ φ : 𝓓(Ω, ℝ), Integrable (fun x ↦ ⟪∇ (φ :
    EuclideanSpace ℝ (Fin d) → ℝ) x, β x⟫_ℝ * p.fst x) (volume.restrict (Ω : Set (EuclideanSpace ℝ
    (Fin d)))) ∧ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    x, β x⟫_ℝ * p.fst x = -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (φ : EuclideanSpace ℝ (Fin
    d) → ℝ) x * p.snd x := Iff.rfl

/-- Weak advection graph space `L²_β(Ω)` (`analysis.tex:113`). -/
abbrev AdvectionGraphSpace := advectionGraphSubmodule Ω β

/-- Continuous linear value projection `L²_β(Ω) →L[ℝ] L²(Ω)`. -/
def advectionValueL : AdvectionGraphSpace Ω β →L[ℝ]
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (WithLp.fstL 2 ℝ _ _).comp (advectionGraphSubmodule Ω β).subtypeL

/-- Definitional unfolding of `advectionValueL`. -/
theorem advectionValueL_def :
    advectionValueL Ω β = (WithLp.fstL 2 ℝ _ _).comp (advectionGraphSubmodule Ω β).subtypeL :=
  rfl

/-- Pointwise evaluation of `advectionValueL`. -/
@[simp, grind =] theorem advectionValueL_apply (u : AdvectionGraphSpace Ω β) :
    advectionValueL Ω β u = (u.1 : WithLp 2 _).fst := rfl

/-- Continuous linear weak directional derivative projection `L²_β(Ω) →L[ℝ] L²(Ω)`. -/
def advectionDerivativeL : AdvectionGraphSpace Ω β →L[ℝ]
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (WithLp.sndL 2 ℝ _ _).comp (advectionGraphSubmodule Ω β).subtypeL

/-- Definitional unfolding of `advectionDerivativeL`. -/
theorem advectionDerivativeL_def :
    advectionDerivativeL Ω β = (WithLp.sndL 2 ℝ _ _).comp (advectionGraphSubmodule Ω β).subtypeL :=
  rfl

/-- Pointwise evaluation of `advectionDerivativeL`. -/
@[simp, grind =] theorem advectionDerivativeL_apply (u : AdvectionGraphSpace Ω β) :
    advectionDerivativeL Ω β u = (u.1 : WithLp 2 _).snd := rfl

/-- Squared Hilbert graph norm identity on `AdvectionGraphSpace Ω β`:
`‖u‖² = ‖advectionValueL Ω β u‖² + ‖advectionDerivativeL Ω β u‖²`. -/
theorem norm_advectionGraphSpace_sq (u : AdvectionGraphSpace Ω β) :
    ‖u‖ ^ 2 = ‖advectionValueL Ω β u‖ ^ 2 + ‖advectionDerivativeL Ω β u‖ ^ 2 := by
  change ‖(u.1 : WithLp 2 _)‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl
end AdvectionSpace

/-- Square-integrability of `⟪∇φ, β⟫` on `Ω` for continuous `β` and test function `φ`. -/
theorem memLp_inner_gradient_testFunction {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hβ : ContinuousOn β (Ω : Set (EuclideanSpace ℝ (Fin d)))) (φ : 𝓓(Ω, ℝ)) :
    MemLp (fun x ↦ ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, β x⟫_ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let ts := tsupport (φ : Ed d → ℝ); let ψ : Ed d → ℝ := fun x ↦ ⟪∇ (φ : Ed d → ℝ) x, β x⟫_ℝ
  have hcont_on : ContinuousOn ψ ts :=
    ((φ.contDiff.continuous_gradient (by simp)).continuousOn).inner (hβ.mono φ.tsupport_subset)
  have hC_ex := φ.hasCompactSupport.exists_bound_of_continuousOn hcont_on; rcases hC_ex with ⟨C, hC⟩
  have hzero : ∀ x ∉ ts, ψ x = 0 := fun x hx ↦ by
    have hf0 : fderiv ℝ (φ : Ed d → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h)
    change ⟪∇ (φ : Ed d → ℝ) x, β x⟫_ℝ = 0; rw [gradient_eq_zero_iff.mpr hf0, inner_zero_left]
  have hts_meas : MeasurableSet ts := (isClosed_tsupport (φ : Ed d → ℝ)).measurableSet
  have haes : AEStronglyMeasurable ψ (volume.restrict (Ω : Set (Ed d))) := by
    have hind : ts.indicator ψ = ψ :=
      Set.indicator_eq_self.mpr fun x hx ↦ by by_contra hnot; exact hx (hzero x hnot)
    exact (hind ▸ (aestronglyMeasurable_indicator_iff hts_meas).mpr (hcont_on.aestronglyMeasurable
      hts_meas)).restrict
  refine ((memLp_indicator_const 2 hts_meas.nullMeasurableSet C (Or.inr
    φ.hasCompactSupport.measure_lt_top.ne)).restrict _).mono' haes (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ ts; · exact (Set.indicator_of_mem hx (f := fun _ ↦ C)).symm ▸ hC x hx
  · rw [Set.indicator_of_notMem hx]; change ‖ψ x‖ ≤ 0; rw [hzero x hx, norm_zero]

/-- When `β` is continuous on `Ω`, `advectionGraphSubmodule Ω β` is norm-closed. -/
theorem isClosed_advectionGraphSubmodule {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hβ : ContinuousOn β (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsClosed (advectionGraphSubmodule Ω β : Set (WithLp 2 (Lp ℝ 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) × Lp ℝ 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))) := by
  let S := (Ω : Set (Ed d)); let L := Lp ℝ 2 (volume.restrict S)
  let hψ := fun φ ↦ memLp_inner_gradient_testFunction hβ φ; let hφ := fun φ : 𝓓(Ω, ℝ) ↦
    (φ.contDiff.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
      φ.hasCompactSupport).restrict S
  let Φ : 𝓓(Ω, ℝ) → WithLp 2 (L × L) →L[ℝ] ℝ := fun φ ↦ (innerSL ℝ ((hψ φ).toLp _)).comp
    (WithLp.fstL 2 ℝ L L) + (innerSL ℝ ((hφ φ).toLp _)).comp (WithLp.sndL 2 ℝ L L)
  have hset : (advectionGraphSubmodule Ω β : Set (WithLp 2 (L × L))) =
      ⋂ φ : 𝓓(Ω, ℝ), ((Φ φ).ker : Set _) := by
    ext p; simp only [SetLike.mem_coe, Set.mem_iInter, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe]; refine forall_congr' fun φ ↦ ?_
    have hΦ_eq : Φ φ p = (∫ x in S, ⟪∇ (φ : Ed d → ℝ) x, β x⟫_ℝ * p.fst x) +
        (∫ x in S, (φ : Ed d → ℝ) x * p.snd x) := by
      simp only [Φ, add_apply, ContinuousLinearMap.comp_apply, WithLp.fstL_apply, WithLp.sndL_apply,
        innerSL_apply_apply, L2.inner_def]
      congr 1 <;> refine integral_congr_ae ?_
      · filter_upwards [(hψ φ).coeFn_toLp] with _ hx
        rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
      · filter_upwards [(hφ φ).coeFn_toLp] with _ hx
        rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
    rw [hΦ_eq, add_eq_zero_iff_eq_neg]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hψ φ).integrable_mul (Lp.memLp p.fst), h⟩⟩
  rw [hset]; exact isClosed_iInter fun φ ↦ (Φ φ).isClosed_ker

/-- Complete-space theorem for `AdvectionGraphSpace Ω β` when `β` is continuous on `Ω`. -/
theorem completeSpace_advectionGraphSpace {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hβ : ContinuousOn β (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    CompleteSpace (AdvectionGraphSpace Ω β) :=
  (isClosed_advectionGraphSubmodule Ω hβ).completeSpace_coe

/-- Square-integrability of `x ↦ ⟪β x, g x⟫` on `Ω` for continuous bounded `β`. -/
theorem memLp_inner_beta_field {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hβ : ContinuousOn β (Ω : Set (EuclideanSpace ℝ (Fin d)))) {C : ℝ}
    (hC : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖β x‖ ≤ C)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (fun x ↦ ⟪β x, g x⟫_ℝ) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine ((Lp.memLp g).norm.const_mul (max C 0)).mono' ((hβ.aestronglyMeasurable
    Ω.isOpen.measurableSet).inner (Lp.aestronglyMeasurable g)) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm (β x) (g x)).trans
    (mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left _ _)) (norm_nonneg _))

/-- Continuous linear directional pairing `g ↦ ⟪β, g⟫` on `L²(Ω; ℝ^d) →L[ℝ] L²(Ω)`. -/
def betaDotGradL {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hβ : ContinuousOn β (Ω : Set (EuclideanSpace ℝ (Fin d)))) {C : ℝ}
    (hC : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖β x‖ ≤ C) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  let hm := memLp_inner_beta_field hβ hC
  LinearMap.mkContinuous
    { toFun := fun g ↦ (hm g).toLp (fun x ↦ ⟪β x, g x⟫_ℝ)
      map_add' := fun g₁ g₂ ↦ Lp.ext <| by
        filter_upwards [(hm (g₁ + g₂)).coeFn_toLp, Lp.coeFn_add ((hm g₁).toLp _) ((hm g₂).toLp _),
          (hm g₁).coeFn_toLp, (hm g₂).coeFn_toLp, Lp.coeFn_add g₁ g₂] with x hx0 hxa hx1 hx2 hxg
        rw [hx0, hxa, Pi.add_apply, hx1, hx2, hxg, Pi.add_apply, inner_add_right]
      map_smul' := fun r g ↦ Lp.ext <| by
        filter_upwards [(hm (r • g)).coeFn_toLp, Lp.coeFn_smul r ((hm g).toLp _),
          (hm g).coeFn_toLp, Lp.coeFn_smul r g] with x hx0 hxs hx1 hxg
        simp [hx0, hxs, hx1, hxg, real_inner_smul_right] }
    (max C 0) fun g ↦ by
      refine le_of_sq_le_sq ?_ (mul_nonneg (le_max_right _ _) (norm_nonneg g))
      change ‖(hm g).toLp (fun x ↦ ⟪β x, g x⟫_ℝ)‖ ^ 2 ≤ _
      rw [mul_pow, (hm g).norm_toLp_sq, ← Lp.integral_norm_sq_eq_norm_sq g, ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
        (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)).const_mul
        ((max C 0) ^ 2)) ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have hsq := pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm (β x) (g x)).trans
        (mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left C 0)) (norm_nonneg _))) 2
      simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using hsq

/-- Definitional unfolding of `betaDotGradL` on elements. -/
theorem betaDotGradL_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hβ : ContinuousOn β (Ω : Set (EuclideanSpace ℝ (Fin d)))) {C : ℝ}
    (hC : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖β x‖ ≤ C) :
    ⇑(betaDotGradL Ω β hβ hC) =
      fun g ↦ (memLp_inner_beta_field hβ hC g).toLp (fun x ↦ ⟪β x, g x⟫_ℝ) := rfl

/-- Pointwise evaluation of `betaDotGradL`. -/
@[simp, grind =] theorem betaDotGradL_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hβ : ContinuousOn β (Ω : Set (EuclideanSpace ℝ (Fin d)))) {C : ℝ}
    (hC : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖β x‖ ≤ C)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    betaDotGradL Ω β hβ hC g = (memLp_inner_beta_field hβ hC g).toLp (fun x ↦ ⟪β x, g x⟫_ℝ) := rfl

section AdvectionOfW1p
variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
  (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (hβ : ContDiffOn ℝ 1 β (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (hβ_bdd : ∃ C : ℝ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖β x‖ ≤ C)
  (hsol : IsSolenoidalOn Ω β)
include hβ hβ_bdd hsol

/-- Membership `(u, ⟪β, ∇u⟫) ∈ advectionGraphSubmodule Ω β` for `u ∈ W¹'²(Ω)` and solenoidal `β`. -/
theorem mem_advectionGraphSubmodule_of_w1p (u : W1p volume Ω 2) :
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp (W1p.valueL.prod
    ((betaDotGradL Ω β hβ.continuousOn hβ_bdd.choose_spec).comp W1p.gradientL))) u ∈
    advectionGraphSubmodule Ω β := by
  let S := (Ω : Set (Ed d)); rw [mem_advectionGraphSubmodule_iff]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply, WithLp.toLp_fst,
    WithLp.toLp_snd, W1p.valueL_apply, W1p.gradientL_apply]
  intro φ; have hdiv0 := trace_fderiv_eq_zero_of_isSolenoidalOn hβ hsol
  refine ⟨(memLp_inner_gradient_testFunction hβ.continuousOn φ).integrable_mul (Lp.memLp (W1p.value
    u)), ?_⟩
  let b := EuclideanSpace.basisFun (Fin d) ℝ; let φf : Ed d → ℝ := φ
  let ψ : Fin d → Ed d → ℝ := fun i x ↦ φf x * ⟪β x, b i⟫_ℝ
  have hψ_supp : ∀ i : Fin d, HasCompactSupport (ψ i) := fun _ ↦ φ.hasCompactSupport.mul_right
  have hψ_tsupp : ∀ i : Fin d, tsupport (ψ i) ⊆ S := fun _ _ hx ↦ φ.tsupport_subset
    (tsupport_mul_subset_left hx)
  have hψ_cd : ∀ i : Fin d, ContDiff ℝ 1 (ψ i) := fun i ↦ contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hx : x ∈ S
    · exact ((φ.contDiff.of_le (by simp)).contDiffAt).mul
        ((hβ.contDiffAt (Ω.isOpen.mem_nhds hx)).inner ℝ (contDiffAt_const (c := b i)))
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq <| by
        filter_upwards [(isClosed_tsupport φf).isOpen_compl.mem_nhds fun hm ↦
          hx (φ.tsupport_subset hm)] with y hy; simp [ψ, φf, image_eq_zero_of_notMem_tsupport hy]
  have hψ_lip : ∀ i, LipschitzWith _ (ψ i) := fun i ↦
    ((hψ_cd i).lipschitzWith_of_hasCompactSupport (hψ_supp i) one_ne_zero).choose_spec
  have hline_sum : ∀ x ∈ S, ∑ i : Fin d, lineDeriv ℝ (ψ i) x (b i) = ⟪∇ φf x, β x⟫_ℝ :=
    fun x hx ↦ by
      have hderiv_i : ∀ i : Fin d, lineDeriv ℝ (ψ i) x (b i) =
          fderiv ℝ φf x (b i) * ⟪β x, b i⟫_ℝ + φf x * ⟪fderiv ℝ β x (b i), b i⟫_ℝ := fun i ↦ by
        have hβb : HasFDerivAt (fun t ↦ ⟪β t, b i⟫_ℝ) ((innerSL ℝ (b i)).comp (fderiv ℝ β x)) x :=
          by simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm (b i)] using
            (innerSL ℝ (b i)).hasFDerivAt.comp x ((hβ.differentiableOn one_ne_zero x
          hx).differentiableAt (Ω.isOpen.mem_nhds hx)).hasFDerivAt
        have hmul := ((φ.contDiff.differentiable (by simp)) x).hasFDerivAt.mul hβb
        rw [((hψ_cd i).differentiable one_ne_zero x).lineDeriv_eq_fderiv, show ψ i = φf * (fun t ↦
          ⟪β t, b i⟫_ℝ) from rfl, hmul.fderiv]
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          smul_eq_mul, real_inner_comm (b i)]; ring
      simp_rw [hderiv_i, Finset.sum_add_distrib]
      have hgrad : ∑ i : Fin d, fderiv ℝ φf x (b i) * ⟪β x, b i⟫_ℝ = ⟪∇ φf x, β x⟫_ℝ := by
        simp_rw [show ∀ i : Fin d, fderiv ℝ φf x (b i) * ⟪β x, b i⟫_ℝ =
            ⟪β x, b i⟫_ℝ * ⟪b i, ∇ φf x⟫_ℝ from fun i ↦ by
          rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, mul_comm, real_inner_comm (∇
            _ x) (b i)]]
        exact (b.sum_inner_mul_inner (β x) (∇ φf x)).trans (real_inner_comm _ _)
      have htr : ∑ i : Fin d, φf x * ⟪fderiv ℝ β x (b i), b i⟫_ℝ = 0 := by
        rw [← Finset.mul_sum, show ∑ i : Fin d, ⟪fderiv ℝ β x (b i), b i⟫_ℝ = LinearMap.trace ℝ (Ed
          d) (fderiv ℝ β x : _ →ₗ[ℝ] _) from ((LinearMap.trace_eq_sum_inner _ b).trans
          (Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _)).symm, hdiv0 x hx, mul_zero]
      rw [hgrad, htr, add_zero]
  have hLHS : ∫ x in S, ⟪∇ φf x, β x⟫_ℝ * W1p.value u x =
      ∑ i : Fin d, ∫ x in S, lineDeriv ℝ (ψ i) x (b i) * W1p.value u x := by
    rw [← integral_finsetSum _ fun i _ ↦ W1p.integrable_lineDeriv_mul_value u (hψ_lip i) (hψ_supp i)
      (b i)]
    exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦
      (congrArg (· * W1p.value u x) (hline_sum x hx).symm).trans (Finset.sum_mul _ _ _)
  have hRHS : -∫ x in S, φf x * (betaDotGradL Ω β hβ.continuousOn hβ_bdd.choose_spec
      (W1p.gradient u)) x = ∑ i : Fin d, -∫ x in S, ψ i x * ⟪W1p.gradient u x, b i⟫_ℝ := by
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ W1p.integrable_mul_inner_gradient u
      (hψ_cd i).continuous (hψ_supp i) (b i)]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [(memLp_inner_beta_field hβ.continuousOn hβ_bdd.choose_spec
      (W1p.gradient u)).coeFn_toLp] with x hx
    rw [betaDotGradL_apply, hx]; simp only [ψ, mul_assoc]; rw [← Finset.mul_sum]
    simp_rw [show ∀ i : Fin d, ⟪β x, b i⟫_ℝ * ⟪W1p.gradient u x, b i⟫_ℝ = ⟪β x, b i⟫_ℝ * ⟪b i,
      W1p.gradient u x⟫_ℝ from fun i ↦ congrArg _ (real_inner_comm _ _)]
    rw [b.sum_inner_mul_inner (β x) (W1p.gradient u x)]
  rw [hLHS, hRHS]; exact Finset.sum_congr rfl fun i _ ↦ W1p.setIntegral_lineDeriv_mul_value_eq_neg
    ENNReal.ofNat_ne_top u (hψ_lip i) (hψ_supp i) (hψ_tsupp i) (b i)

/-- Continuous linear embedding `W¹'²(Ω) →L[ℝ] L²_β(Ω)` for bounded `C¹` solenoidal `β` on `Ω`. -/
def advectionOfW1pL : W1p volume Ω 2 →L[ℝ] AdvectionGraphSpace Ω β :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp (W1p.valueL.prod
    ((betaDotGradL Ω β hβ.continuousOn hβ_bdd.choose_spec).comp W1p.gradientL))).codRestrict
    (advectionGraphSubmodule Ω β) (mem_advectionGraphSubmodule_of_w1p Ω β hβ hβ_bdd hsol)

/-- Definitional unfolding of `advectionOfW1pL`. -/
theorem advectionOfW1pL_def : advectionOfW1pL Ω β hβ hβ_bdd hsol =
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp (W1p.valueL.prod
    ((betaDotGradL Ω β hβ.continuousOn hβ_bdd.choose_spec).comp W1p.gradientL))).codRestrict
    (advectionGraphSubmodule Ω β) (mem_advectionGraphSubmodule_of_w1p Ω β hβ hβ_bdd hsol) := rfl

/-- Pointwise evaluation of `advectionOfW1pL`. -/
@[simp, grind =] theorem advectionOfW1pL_apply (u : W1p volume Ω 2) : ((advectionOfW1pL Ω β hβ
    hβ_bdd hsol u : AdvectionGraphSpace Ω β) : WithLp 2 _) = WithLp.toLp 2 (W1p.value u,
    betaDotGradL Ω β hβ.continuousOn hβ_bdd.choose_spec (W1p.gradient u)) := by
  change WithLp.toLp 2 (W1p.valueL u, betaDotGradL Ω β hβ.continuousOn hβ_bdd.choose_spec
    (W1p.gradientL u)) = _; rw [W1p.valueL_apply, W1p.gradientL_apply]

/-- Identification of `advectionDerivativeL` applied to `advectionOfW1pL`. -/
@[grind =] theorem advectionDerivativeL_advectionOfW1pL (u : W1p volume Ω 2) :
    advectionDerivativeL Ω β (advectionOfW1pL Ω β hβ hβ_bdd hsol u) =
      betaDotGradL Ω β hβ.continuousOn hβ_bdd.choose_spec (W1p.gradient u) := by
  rw [advectionDerivativeL_apply, advectionOfW1pL_apply]; rfl

/-- Almost-everywhere identification of the advection derivative on `W^{1,2}(Ω)` as `⟪β, ∇u⟫`. -/
theorem advectionDerivativeL_advectionOfW1pL_ae (u : W1p volume Ω 2) :
    (advectionDerivativeL Ω β (advectionOfW1pL Ω β hβ hβ_bdd hsol u) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ⟪β x, W1p.gradient u x⟫_ℝ := by
  rw [advectionDerivativeL_advectionOfW1pL Ω β hβ hβ_bdd hsol u, betaDotGradL_apply]
  exact (memLp_inner_beta_field hβ.continuousOn hβ_bdd.choose_spec (W1p.gradient u)).coeFn_toLp
end AdvectionOfW1p

section InflowTrace
variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (β n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (hbn : ∃ C : ℝ, ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), |⟪β x, n x⟫_ℝ| ≤ C)

/-- Continuous linear inflow boundary trace `W¹'²(Ω) →L[ℝ] L²(Γ_-, |β · n| σ_∂)`. -/
def inflowTraceOfW1pL : W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (inflowSurfaceMeasure Ω β n) :=
  (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (inflowSurfaceMeasure_le_smul Ω β n hbn)).comp
    (frontierTraceEuclidL hd hΩ)

/-- Definitional unfolding of `inflowTraceOfW1pL`. -/
theorem inflowTraceOfW1pL_def : inflowTraceOfW1pL hd hΩ β n hbn =
    (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (inflowSurfaceMeasure_le_smul Ω β n hbn)).comp
      (frontierTraceEuclidL hd hΩ) := rfl

/-- Pointwise evaluation of `inflowTraceOfW1pL`. -/
@[simp, grind =] theorem inflowTraceOfW1pL_apply (u : W1p volume Ω 2) :
    inflowTraceOfW1pL hd hΩ β n hbn u =
      Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (inflowSurfaceMeasure_le_smul Ω β n hbn)
        (frontierTraceEuclidL hd hΩ u) := rfl

/-- Almost-everywhere agreement of `inflowTraceOfW1pL` with `frontierTraceEuclidL`. -/
theorem inflowTraceOfW1pL_ae (u : W1p volume Ω 2) :
    (inflowTraceOfW1pL hd hΩ β n hbn u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[inflowSurfaceMeasure Ω β n] frontierTraceEuclidL hd hΩ u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (inflowSurfaceMeasure_le_smul Ω β n hbn)
    (frontierTraceEuclidL hd hΩ u)
end InflowTrace

section TransportOp
variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (β n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (hβ : ContDiffOn ℝ 1 β (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (hβ_bdd : ∃ C : ℝ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖β x‖ ≤ C)
  (hsol : IsSolenoidalOn Ω β)
  (hbn : ∃ C : ℝ, ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), |⟪β x, n x⟫_ℝ| ≤ C)

/-- Coupled transport residual operator `v ↦ (β · ∇v, √γ • v|_{Γ_-})` on `W¹'²(Ω)`. -/
def transportResidualH1Op (γ : ℝ) : W1p volume Ω 2 →L[ℝ]
    WithLp 2 (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ×
      Lp ℝ 2 (inflowSurfaceMeasure Ω β n)) :=
  weightedProdResidualOp ((advectionDerivativeL Ω β).comp (advectionOfW1pL Ω β hβ hβ_bdd hsol))
    (inflowTraceOfW1pL hd hΩ β n hbn) γ

/-- Definitional unfolding of `transportResidualH1Op`. -/
theorem transportResidualH1Op_def (γ : ℝ) : transportResidualH1Op hd hΩ β n hβ hβ_bdd hsol hbn γ =
    weightedProdResidualOp ((advectionDerivativeL Ω β).comp (advectionOfW1pL Ω β hβ hβ_bdd hsol))
      (inflowTraceOfW1pL hd hΩ β n hbn) γ := rfl

/-- Pointwise evaluation of `transportResidualH1Op`. -/
@[simp, grind =] theorem transportResidualH1Op_apply (γ : ℝ) (v : W1p volume Ω 2) :
    transportResidualH1Op hd hΩ β n hβ hβ_bdd hsol hbn γ v =
      WithLp.toLp 2 (advectionDerivativeL Ω β (advectionOfW1pL Ω β hβ hβ_bdd hsol v),
        Real.sqrt γ • inflowTraceOfW1pL hd hΩ β n hbn v) := rfl

/-- Exact integral residual loss identity matching `analysis.tex` equation (116). -/
theorem residualLoss_transportResidualH1Op_pow_two_div
    (hβ_fr : ContinuousOn β (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hn_fr : ContinuousOn n (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {γ : ℝ} (hγ : 0 ≤ γ) (fΩ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 (inflowSurfaceMeasure Ω β n)) {p : ℝ} (hp : 0 < p) (v : W1p volume Ω 2) :
    residualLoss (transportResidualH1Op hd hΩ β n hβ hβ_bdd hsol hbn γ)
      (WithLp.toLp 2 (fΩ, Real.sqrt γ • g)) p v ^ (2 / p) =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (⟪β x, W1p.gradient v x⟫_ℝ - fΩ x) ^ 2) +
        γ * ∫ x in inflowBoundary Ω β n,
          (frontierTraceEuclidL hd hΩ v x - g x) ^ 2 * |⟪β x, n x⟫_ℝ|
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [transportResidualH1Op_def, residualLoss_weightedProdResidualOp_pow_two_div _ _ hγ fΩ g hp v]
  congr 1
  · simpa only [ContinuousLinearMap.comp_apply] using lp_sub_norm_sq_eq_integral
      (advectionDerivativeL Ω β (advectionOfW1pL Ω β hβ hβ_bdd hsol v)) fΩ
      (advectionDerivativeL_advectionOfW1pL_ae Ω β hβ hβ_bdd hsol v)
  · congr 1; let σ := euclideanSurfaceMeasure (Ω : Set (Ed d))
    let w : Ed d → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (if ⟪β x, n x⟫_ℝ < 0 then |⟪β x, n x⟫_ℝ| else 0)
    have hmeas_fr := measurableSet_inflowBoundary_of_continuousOn Ω hβ_fr hn_fr
    have hw_aem : AEMeasurable w σ := by
      have hc : ContinuousOn (fun x ↦ max (-⟪β x, n x⟫_ℝ) 0) (frontier (Ω : Set (Ed d))) :=
        continuous_max.comp_continuousOn ((hβ_fr.inner hn_fr).neg.prodMk continuousOn_const)
      have hsm : AEStronglyMeasurable (fun x ↦ max (-⟪β x, n x⟫_ℝ) 0) σ := by
        have h := hc.aestronglyMeasurable (μ := σ) isClosed_frontier.measurableSet
        rwa [restrict_frontier_euclideanSurfaceMeasure] at h
      refine hsm.aemeasurable.ennreal_ofReal.congr ?_
      filter_upwards [ae_mem_frontier_euclideanSurfaceMeasure Ω] with x _
      simp only [w]; split_ifs with hlt
      exacts [by rw [abs_of_neg hlt, max_eq_left (by linarith)], by rw [max_eq_right (by linarith)]]
    rw [lp_sub_norm_sq_eq_integral _ g (inflowTraceOfW1pL_ae hd hΩ β n hbn v)]
    change ∫ x, (frontierTraceEuclidL hd hΩ v x - g x) ^ 2 ∂(σ.withDensity w) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ hw_aem (ae_of_all _ fun _ ↦
      ENNReal.ofReal_lt_top), ← integral_indicator hmeas_fr]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_frontier_euclideanSurfaceMeasure Ω] with x hx
    by_cases hlt : ⟪β x, n x⟫_ℝ < 0
    · rw [Set.indicator_of_mem ((mem_inflowBoundary_iff Ω β n x).mpr ⟨hx, hlt⟩)]
      simp [w, hlt, ENNReal.toReal_ofReal (abs_nonneg _), mul_comm]
    · rw [Set.indicator_of_notMem fun h ↦ hlt ((mem_inflowBoundary_iff Ω β n x).mp h).2]
      simp [w, hlt]
end TransportOp

private lemma unitInterval_x0_eq_neg_one {x : E1} (hx : x ∈ frontier (unitIntervalOpens : Set E1))
    (h0 : x 0 < 0) : x 0 = -1 :=
  (abs_eq zero_le_one |>.mp (unitInterval_abs_zero_of_mem_frontier hx)).resolve_left (by linarith)

/-- Concrete 1D constant-velocity transport witness on `(-1, 1)` (`β = e₁`, `n(x) = x`). -/
theorem transportResidualH1Op_unitInterval_example :
    let β : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
    let n : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ x
    let hΩ : IsBoundedLipschitzDomain (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) :=
      MeasureTheory.isBoundedLipschitzDomain_ball one_pos 0 one_pos
    let hβ : ContDiffOn ℝ 1 β (unitIntervalOpens : Set _) := contDiffOn_const
    let hβ_bdd : ∃ C : ℝ, ∀ x ∈ (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))), ‖β x‖ ≤ C :=
      ⟨1, fun _ _ ↦ by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]; simp [β]⟩
    let hsol : IsSolenoidalOn unitIntervalOpens β :=
      isSolenoidalOn_of_trace_fderiv_eq_zero hβ (fun x _ ↦ by simp [β])
    let hbn : ∃ C : ℝ, ∀ x ∈ frontier (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))),
      |⟪β x, n x⟫_ℝ| ≤ C := ⟨1, fun x hx ↦ (abs_real_inner_le_norm (β x) (n x)).trans <| by
        have h1 : ‖β x‖ = 1 := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]; simp [β]
        have h2 : ‖n x‖ = 1 := (realToFin1LIE.symm.norm_map x).symm.trans
          ((Real.norm_eq_abs (x 0)).trans (unitInterval_abs_zero_of_mem_frontier hx))
        rw [h1, h2, mul_one]⟩
    IsBoundaryOutwardNormal (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) n ∧
      inflowBoundary unitIntervalOpens β n = {WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))} ∧
      (∃ u : W1p volume unitIntervalOpens 2, (advectionDerivativeL unitIntervalOpens β
        (advectionOfW1pL unitIntervalOpens β hβ hβ_bdd hsol u) : EuclideanSpace ℝ (Fin 1) → ℝ)
        =ᵐ[volume.restrict (unitIntervalOpens : Set _)] (fun _ ↦ (1 : ℝ)) ∧ inflowTraceOfW1pL
        one_pos hΩ β n hbn u = 0) ∧ (∃ v : W1p volume unitIntervalOpens 2, advectionDerivativeL
        unitIntervalOpens β (advectionOfW1pL unitIntervalOpens β hβ hβ_bdd hsol v) = 0 ∧
        (inflowTraceOfW1pL one_pos hΩ β n hbn v : EuclideanSpace ℝ (Fin 1) → ℝ)
        =ᵐ[inflowSurfaceMeasure unitIntervalOpens β n] fun _ ↦ (1 : ℝ)) := by
  intro β n hΩ hβ hβ_bdd hsol hbn; let μ := volume.restrict (unitIntervalOpens : Set E1)
  have hfin : volume (unitIntervalOpens : Set E1) < ⊤ := measure_ball_lt_top
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [n, unitIntervalOpens_def] using isBoundaryOutwardNormal_ball one_pos (0 : E1)
  · ext x; simp only [mem_inflowBoundary_iff, mem_singleton_iff]; refine ⟨fun ⟨hx, hlt⟩ ↦ by
      ext i; fin_cases i; exact unitInterval_x0_eq_neg_one hx (by simpa [β, n, PiLp.inner_apply]
        using hlt), ?_⟩; rintro rfl; refine ⟨?_, by simp [β, n, PiLp.inner_apply]⟩
    rw [unitIntervalOpens_def, frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm,
      PiLp.norm_eq_of_L2, Fin.sum_univ_one]; simp
  · let eCLM : E1 →L[ℝ] ℝ := realToFin1LIE.symm.toContinuousLinearMap
    rcases W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume)
      (Omega := unitIntervalOpens) (p := 2) isBounded_ball eCLM with ⟨u_lin, hu_val, hu_grad⟩
    let u : W1p volume unitIntervalOpens 2 := u_lin + constW1p hfin 1
    have hdual : (InnerProductSpace.toDual ℝ E1).symm eCLM = realToFin1LIE 1 :=
      (InnerProductSpace.toDual ℝ _).injective (by
        ext v; rw [(InnerProductSpace.toDual ℝ _).apply_symm_apply,
          InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_one,
          RCLike.inner_apply, conj_trivial]; change v 0 = v 0 * 1; rw [mul_one])
    have hu1 : (W1p.value u : E1 → ℝ) =ᵐ[μ] fun x ↦ x 0 + 1 := by
      filter_upwards [W1p.value_add_ae u_lin (constW1p hfin 1), hu_val, value_constW1p_ae hfin 1]
        with x ha h1 h2; rw [ha, Pi.add_apply, h1, h2]; rfl
    have hgrad_ae : (W1p.gradient u : E1 → E1) =ᵐ[μ] fun _ ↦ realToFin1LIE 1 := by
      rw [show W1p.gradient u = W1p.gradient u_lin + W1p.gradient (constW1p hfin 1) from
        W1p.gradient_add _ _, gradient_constW1p, add_zero]
      filter_upwards [hu_grad] with x hx; rw [hx, hdual]
    have hmeas_inflow := measurableSet_inflowBoundary_of_continuousOn unitIntervalOpens
      (continuousOn_const : ContinuousOn β _) continuousOn_id
    refine ⟨u, ?_, Lp.eq_zero_iff_ae_eq_zero.mpr ?_⟩
    · filter_upwards [advectionDerivativeL_advectionOfW1pL_ae unitIntervalOpens β hβ hβ_bdd hsol u,
        hgrad_ae] with x h1 h2
      rw [h1, h2, PiLp.inner_apply, Fin.sum_univ_one]; change (1 : ℝ) * 1 = 1; norm_num
    · filter_upwards [inflowTraceOfW1pL_ae one_pos hΩ β n hbn u,
        (withDensity_absolutelyContinuous _ _).ae_eq (frontierTraceEuclidL_ae_eq_of_continuousOn
          one_pos hΩ (eCLM.continuous.add continuous_const).continuousOn hu1),
        (inflowSurfaceMeasure_restrict_eq unitIntervalOpens hmeas_inflow).symm ▸
          ae_restrict_mem hmeas_inflow] with x h1 h2 hmem
      rw [h1, h2, Pi.add_apply]; change x 0 + 1 = 0
      rw [unitInterval_x0_eq_neg_one hmem.1 (by simpa [β, n, PiLp.inner_apply] using hmem.2)]; simp
  · refine ⟨constW1p hfin 1, Lp.ext ?_, (inflowTraceOfW1pL_ae one_pos hΩ β n hbn _).trans
      ((withDensity_absolutelyContinuous _ _).ae_eq (frontierTraceEuclidL_ae_eq_of_continuousOn
        one_pos hΩ continuousOn_const (value_constW1p_ae hfin 1)))⟩
    filter_upwards [advectionDerivativeL_advectionOfW1pL_ae unitIntervalOpens β hβ hβ_bdd hsol _,
      Lp.coeFn_zero ℝ 2 μ, Lp.coeFn_zero E1 2 μ] with x h1 h0 hg0
    rw [h1, h0, Pi.zero_apply, gradient_constW1p, hg0, Pi.zero_apply, inner_zero_right]

end Papers.arxiv_2605_00308
