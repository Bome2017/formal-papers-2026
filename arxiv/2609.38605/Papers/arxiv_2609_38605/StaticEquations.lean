module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Bellorin, "Quasi-Einstein metrics
   from Horava gravity", arXiv:2609.38605 (v1), https://arxiv.org/abs/2609.38605. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38605.Defs

/-!
# Static-Orthogonal Reduction and 3D Reduced System in Hořava Gravity

This module formalizes the static-orthogonal field-equation reduction and the equivalent
three-dimensional reduced system from Section 2 of Jorge Bellorín's preprint
*"Quasi-Einstein metrics from Hořava gravity"* (`arXiv:2609.38605v1`):

1. **Static-orthogonal reduction**: For a time-independent metric, lapse, and vanishing shift
   vector (`IsStaticConfig`, `IsOrthogonalConfig`), the ADM extrinsic curvature vanishes
   identically (`extrinsicCurvature_eq_zero_of_static_orthogonal`), the momentum constraint holds
   automatically (`isTimeDependentMomentumConstraint_of_static_orthogonal`), and the full
   time-dependent Hamiltonian constraint, metric field equation, and solution predicate reduce
   equivalently to their static-orthogonal counterparts (`StaticHamiltonianConstraint`,
   `StaticMetricEom`, `IsStaticOrthogonalHoravaSolution`).
2. **Trace and 3D equivalence**: In general spatial dimension $n$, the trace of the
   static-orthogonal metric equation (`trace_staticMetricEom_eq`) specializes at $n = 3$ to the
   trace equation (`staticMetricTraceEq_of_staticMetricEom`). Combining this with the static
   Hamiltonian constraint yields the lapse Helmholtz equation (`LapseHelmholtzEq`), the reduced
   Hamiltonian relation (`ReducedHamiltonianEq`), and the reduced metric equation
   (`ReducedMetricEq`), forming an equivalent system in three spatial dimensions whenever
   $2\beta - \alpha \neq 0$ (`staticOrthogonal_iff_reduced`).
3. **Necessity of three spatial dimensions**: Compatibility of the reduced metric equation, the
   lapse Helmholtz equation, and the reduced Hamiltonian relation in general dimension forces
   $(n - 3)(\beta - \alpha)\gamma = 0$ (`dim_three_necessary_of_reduced_and_hamiltonian`).

## Main declarations

- `Papers.«arxiv-2609.38605».extrinsicCurvature_eq_zero_of_static_orthogonal`
- `Papers.«arxiv-2609.38605».horavaLagrangianDensity_of_static_orthogonal`
- `Papers.«arxiv-2609.38605».isTimeDependentMomentumConstraint_of_static_orthogonal`
- `Papers.«arxiv-2609.38605».isTimeDependentHamiltonianConstraint_iff_static`
- `Papers.«arxiv-2609.38605».isTimeDependentMetricEom_iff_static`
- `Papers.«arxiv-2609.38605».isTimeDependentHoravaSolution_iff_staticOrthogonal`
- `Papers.«arxiv-2609.38605».trace_staticMetricEom_eq`
- `Papers.«arxiv-2609.38605».staticMetricTraceEq_of_staticMetricEom`
- `Papers.«arxiv-2609.38605».lapseHelmholtzEq_of_static_eqs`
- `Papers.«arxiv-2609.38605».reducedHamiltonianEq_of_static_eqs`
- `Papers.«arxiv-2609.38605».reducedMetricEq_of_static_eqs`
- `Papers.«arxiv-2609.38605».reducedHamiltonianEq_of_reduced_and_dim_three`
- `Papers.«arxiv-2609.38605».staticHamiltonianConstraint_of_reduced`
- `Papers.«arxiv-2609.38605».staticMetricEom_of_reduced`
- `Papers.«arxiv-2609.38605».staticOrthogonal_iff_reduced`
- `Papers.«arxiv-2609.38605».dim_three_necessary_of_reduced_and_hamiltonian`

## Source correspondence

- Section 2 (`quasiEinstein.tex:154-156`): `extrinsicCurvature_eq_zero_of_static_orthogonal`,
  `horavaLagrangianDensity_of_static_orthogonal`,
  `isTimeDependentMomentumConstraint_of_static_orthogonal`
- `\label{eisnteinstatic}` (`quasiEinstein.tex:159-165`): `isTimeDependentMetricEom_iff_static`
- `\label{hamiltoniancstatic}` (`quasiEinstein.tex:167-170`):
  `isTimeDependentHamiltonianConstraint_iff_static`
- Eqs. (2.4)–(2.8) equivalence (`quasiEinstein.tex:156-171`):
  `isTimeDependentHoravaSolution_iff_staticOrthogonal`
- Eq. (2.9) (`quasiEinstein.tex:172-176`): `trace_staticMetricEom_eq`,
  `staticMetricTraceEq_of_staticMetricEom`
- `\label{nablaN}` (`quasiEinstein.tex:177-186`): `lapseHelmholtzEq_of_static_eqs`
- `\label{hamiltonianfin}` (`quasiEinstein.tex:187-192`): `reducedHamiltonianEq_of_static_eqs`
- `\label{eomstaticlag}` (`quasiEinstein.tex:193-198`): `reducedMetricEq_of_static_eqs`
- 3D equivalence (`quasiEinstein.tex:199-200`): `reducedHamiltonianEq_of_reduced_and_dim_three`,
  `staticHamiltonianConstraint_of_reduced`, `staticMetricEom_of_reduced`,
  `staticOrthogonal_iff_reduced`, `dim_three_necessary_of_reduced_and_hamiltonian`

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative LinearMap.BilinForm TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2609_38605

/-! ### 1. Static-Orthogonal Reduction -/

section StaticOrthogonalReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- For a static and orthogonal ADM configuration, the extrinsic curvature tensor vanishes
identically in time and space. -/
theorem extrinsicCurvature_eq_zero_of_static_orthogonal
    {g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {N : ℝ → M → ℝ} {shift : ℝ → Π x : M, TangentSpace I x}
    (hg : IsStaticConfig I g N shift) (hshift : IsOrthogonalConfig I shift) :
    ∀ t, extrinsicCurvature I g N shift t = 0 := by
  intro t
  ext x u v
  have hgf : g = fun _ ↦ g 0 := funext ((isStaticConfig_iff I g N shift).mp hg).1
  have hsh : shift t = 0 := funext (((isOrthogonalConfig_iff I shift).mp hshift) t)
  rw [extrinsicCurvature_apply, hgf, hsh]
  simp [metricTimeDeriv_const, lieDerivMetric_zero]

/-- On a static-orthogonal configuration, the effective Hořava Lagrangian density loses its
extrinsic-curvature term and reduces to its static time-independent spatial expression. -/
theorem horavaLagrangianDensity_of_static_orthogonal [T2Space M]
    (α β lam Λ : ℝ)
    {g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {N : ℝ → M → ℝ} {shift : ℝ → Π x : M, TangentSpace I x}
    (hg : IsStaticConfig I g N shift) (hshift : IsOrthogonalConfig I shift)
    (t : ℝ) (x : M) :
    horavaLagrangianDensity I α β lam Λ g N shift t x =
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g 0).toRiemannianMetric⟩
      N 0 x * (β * ((g 0).scalarCurvature x - 2 * Λ) +
        α * (N 0 x ^ 2)⁻¹ * ‖mgradient I (N 0) x‖ ^ 2) := by
  have hK := extrinsicCurvature_eq_zero_of_static_orthogonal I hg hshift t
  rw [horavaLagrangianDensity_def, hK, Pi.zero_apply]
  simp only [supermetric_zero_left, zero_add]
  have hst := (isStaticConfig_iff I g N shift).mp hg
  have hgt : g t = g 0 := hst.1 t
  have hNt : N t = N 0 := hst.2.1 t
  let P : Bundle.ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y) →
      (M → ℝ) → ℝ := fun g₀ N₀ ↦
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
    N₀ x * (β * (g₀.scalarCurvature x - 2 * Λ) + α * (N₀ x ^ 2)⁻¹ * ‖mgradient I N₀ x‖ ^ 2)
  change P (g t) (N t) = P (g 0) (N 0)
  rw [hgt, hNt]

/-- Every static-orthogonal ADM configuration automatically satisfies the full time-dependent
momentum constraint. -/
theorem isTimeDependentMomentumConstraint_of_static_orthogonal (lam : ℝ)
    {g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {N : ℝ → M → ℝ} {shift : ℝ → Π x : M, TangentSpace I x}
    (hg : IsStaticConfig I g N shift) (hshift : IsOrthogonalConfig I shift) :
    IsTimeDependentMomentumConstraint I lam g N shift := by
  rw [isTimeDependentMomentumConstraint_def]
  intro t x v
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
  have hK := extrinsicCurvature_eq_zero_of_static_orthogonal I hg hshift t
  dsimp only
  rw [(isMetricCompatible_leviCivitaConnection I).derivBilinearTensor_eq_zero_of_eq_mul_inner 0
    (fun y w₁ w₂ ↦ by simp [hK]) x]
  simp

/-- On a static-orthogonal configuration, the full time-dependent Hamiltonian constraint holds if
and only if the static-orthogonal Hamiltonian constraint holds everywhere on the spatial manifold.
-/
theorem isTimeDependentHamiltonianConstraint_iff_static [T2Space M]
    (α β lam Λ : ℝ)
    {g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {N : ℝ → M → ℝ} {shift : ℝ → Π x : M, TangentSpace I x}
    (hg : IsStaticConfig I g N shift) (hshift : IsOrthogonalConfig I shift) :
    IsTimeDependentHamiltonianConstraint I α β lam Λ g N shift ↔
      ∀ x : M,
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g 0).toRiemannianMetric⟩
        StaticHamiltonianConstraint I α β Λ (N 0) x := by
  have hK := extrinsicCurvature_eq_zero_of_static_orthogonal I hg hshift
  rw [isTimeDependentHamiltonianConstraint_def]
  have hpt : ∀ t x,
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
       let cov := leviCivitaConnection I M
       let K := extrinsicCurvature I g N shift t x
       supermetric I lam x K K - β * (cov.scalarCurvature x - 2 * Λ) +
         2 * α * (N t x ^ 2)⁻¹ *
           (N t x * laplaceBeltrami I (N t) x - (1 / 2 : ℝ) * ‖mgradient I (N t) x‖ ^ 2) = 0) ↔
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g 0).toRiemannianMetric⟩
       StaticHamiltonianConstraint I α β Λ (N 0) x) := by
    intro t x
    have hst := (isStaticConfig_iff I g N shift).mp hg
    have hgt : g t = g 0 := hst.1 t
    have hNt : N t = N 0 := hst.2.1 t
    let P : Bundle.ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y) →
        (M → ℝ) → Prop := fun g₀ N₀ ↦
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
      let cov := leviCivitaConnection I M;
      -(β * (cov.scalarCurvature x - 2 * Λ)) +
        2 * α * (N₀ x ^ 2)⁻¹ *
          (N₀ x * laplaceBeltrami I N₀ x - (1 / 2 : ℝ) * ‖mgradient I N₀ x‖ ^ 2) = 0
    have h0 : (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨(g t).toRiemannianMetric⟩
        let cov := leviCivitaConnection I M
        let K := extrinsicCurvature I g N shift t x
        supermetric I lam x K K - β * (cov.scalarCurvature x - 2 * Λ) +
          2 * α * (N t x ^ 2)⁻¹ *
            (N t x * laplaceBeltrami I (N t) x - (1 / 2 : ℝ) * ‖mgradient I (N t) x‖ ^ 2) = 0) ↔
        P (g t) (N t) := by
      simp only [P, hK t, Pi.zero_apply, supermetric_zero_left, zero_sub, neg_mul_eq_mul_neg]
    rw [h0]
    have hP : P (g t) (N t) ↔ P (g 0) (N 0) := by rw [hgt, hNt]
    rw [hP]
    dsimp only [P]
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g 0).toRiemannianMetric⟩
    rw [staticHamiltonianConstraint_iff]
    rcases eq_or_ne (N 0 x) 0 with hN0 | hN0
    · simp only [hN0, inv_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_mul, add_zero, sub_zero]
      exact neg_eq_zero
    · have halg : -(β * ((leviCivitaConnection I M).scalarCurvature x - 2 * Λ)) +
          2 * α * (N 0 x ^ 2)⁻¹ *
            (N 0 x * laplaceBeltrami I (N 0) x - (1 / 2 : ℝ) * ‖mgradient I (N 0) x‖ ^ 2) =
          -(β * ((leviCivitaConnection I M).scalarCurvature x - 2 * Λ) -
            α * (2 * (N 0 x)⁻¹ * laplaceBeltrami I (N 0) x -
              (N 0 x ^ 2)⁻¹ * ‖mgradient I (N 0) x‖ ^ 2)) := by
        field_simp [hN0]
        ring
      rw [halg, neg_eq_zero]
  exact ⟨fun h x ↦ (hpt 0 x).mp (h 0 x), fun h t x ↦ (hpt t x).mpr (h x)⟩

/-- On a static-orthogonal configuration, the full time-dependent vacuum metric field equation holds
if and only if the static-orthogonal metric field equation holds pointwise everywhere on `M`. -/
theorem isTimeDependentMetricEom_iff_static [T2Space M]
    (α β lam Λ : ℝ)
    {g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {N : ℝ → M → ℝ} {shift : ℝ → Π x : M, TangentSpace I x}
    (hg : IsStaticConfig I g N shift) (hshift : IsOrthogonalConfig I shift) :
    IsTimeDependentMetricEom I α β lam Λ g N shift ↔
      ∀ (x : M) (u v : TangentSpace I x),
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g 0).toRiemannianMetric⟩
        StaticMetricEom I α β Λ (N 0) x u v := by
  have hK := extrinsicCurvature_eq_zero_of_static_orthogonal I hg hshift
  rw [isTimeDependentMetricEom_def]
  have hpt : ∀ t (x : M) (u v : TangentSpace I x),
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
       let cov := leviCivitaConnection I M
       let K := extrinsicCurvature I g N shift t x
       horavaTimeDensityDeriv I lam g N shift t x u v +
         quadraticExtrinsicTerm I lam g N shift t x u v -
         (1 / 2 : ℝ) * N t x * supermetric I lam x K K * inner ℝ u v +
         shiftDivergenceTerm I lam g N shift t x u v +
         β * N t x * (cov.ricciTensor x u v - (1 / 2 : ℝ) * cov.scalarCurvature x * inner ℝ u v +
           Λ * inner ℝ u v) -
         β * (hessian I (N t) x u v - laplaceBeltrami I (N t) x * inner ℝ u v) +
         α * (N t x)⁻¹ * (mvfderiv I (N t) x u * mvfderiv I (N t) x v -
           (1 / 2 : ℝ) * ‖mgradient I (N t) x‖ ^ 2 * inner ℝ u v) = 0) ↔
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g 0).toRiemannianMetric⟩
       StaticMetricEom I α β Λ (N 0) x u v) := by
    intro t x u v
    have hst := (isStaticConfig_iff I g N shift).mp hg
    have hgt : g t = g 0 := hst.1 t
    have hNt : N t = N 0 := hst.2.1 t
    have h1 := horavaTimeDensityDeriv_eq_zero_of_extrinsicCurvature_eq_zero I lam hK t x u v
    have h2 := quadratic_and_shift_terms_eq_zero I lam
      ((isOrthogonalConfig_iff I shift).mp hshift) hK t x u v
    let P : Bundle.ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y) →
        (M → ℝ) → Prop := fun g₀ N₀ ↦
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
      StaticMetricEom I α β Λ N₀ x u v
    have hred : (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨(g t).toRiemannianMetric⟩
        let cov := leviCivitaConnection I M
        let K := extrinsicCurvature I g N shift t x
        horavaTimeDensityDeriv I lam g N shift t x u v +
          quadraticExtrinsicTerm I lam g N shift t x u v -
          (1 / 2 : ℝ) * N t x * supermetric I lam x K K * inner ℝ u v +
          shiftDivergenceTerm I lam g N shift t x u v +
          β * N t x * (cov.ricciTensor x u v - (1 / 2 : ℝ) * cov.scalarCurvature x * inner ℝ u v +
            Λ * inner ℝ u v) -
          β * (hessian I (N t) x u v - laplaceBeltrami I (N t) x * inner ℝ u v) +
          α * (N t x)⁻¹ * (mvfderiv I (N t) x u * mvfderiv I (N t) x v -
            (1 / 2 : ℝ) * ‖mgradient I (N t) x‖ ^ 2 * inner ℝ u v) = 0) ↔
        P (g t) (N t) := by
      simp only [P, staticMetricEom_iff, h1, h2.1, h2.2, hK t, Pi.zero_apply,
        supermetric_zero_left, mul_zero, zero_mul, add_zero, sub_zero, zero_add]
    rw [hred]
    change P (g t) (N t) ↔ P (g 0) (N 0)
    rw [hgt, hNt]
  exact ⟨fun h x u v ↦ (hpt 0 x u v).mp (h 0 x u v), fun h t x u v ↦ (hpt t x u v).mpr (h x u v)⟩

/-- For a static-orthogonal configuration with smooth nonvanishing lapse `N 0`, the full
time-dependent vacuum Hořava field equations hold if and only if the static-orthogonal system holds
on `(M, g 0, N 0)`. -/
theorem isTimeDependentHoravaSolution_iff_staticOrthogonal [T2Space M]
    (α β lam Λ : ℝ)
    {g : ℝ → Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {N : ℝ → M → ℝ} {shift : ℝ → Π x : M, TangentSpace I x}
    (hg : IsStaticConfig I g N shift) (hshift : IsOrthogonalConfig I shift)
    (hN_diff : ContMDiff I 𝓘(ℝ) ∞ (N 0)) (hN_nz : ∀ x, N 0 x ≠ 0) :
    IsTimeDependentHoravaSolution I α β lam Λ g N shift ↔
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g 0).toRiemannianMetric⟩
      IsStaticOrthogonalHoravaSolution I α β Λ (N 0) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g 0).toRiemannianMetric⟩
  constructor
  · intro h
    refine ⟨hN_diff, hN_nz, ?_, ?_⟩
    · exact (isTimeDependentMetricEom_iff_static I α β lam Λ hg hshift).mp h.metric_eom
    · exact (isTimeDependentHamiltonianConstraint_iff_static I α β lam Λ hg hshift).mp
        h.hamiltonian_constraint
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · exact (isTimeDependentMetricEom_iff_static I α β lam Λ hg hshift).mpr h.metric_eom
    · exact (isTimeDependentHamiltonianConstraint_iff_static I α β lam Λ hg hshift).mpr
        h.hamiltonian_constraint
    · exact isTimeDependentMomentumConstraint_of_static_orthogonal I lam hg hshift

end StaticOrthogonalReduction

/-! ### 2. Trace and Equivalent Reduced 3D System -/

section ReducedThreeDimSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem sum_inner_stdOrthonormalBasis_self (x : M) :
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    ∑ i, inner ℝ (b i) (b i) = (Module.finrank ℝ E : ℝ) := by
  intro b
  simp only [b.inner_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem sum_mvfderiv_sq_eq_norm_sq_mgradient (N : M → ℝ) (x : M) :
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    ∑ i, mvfderiv I N x (b i) * mvfderiv I N x (b i) = ‖mgradient I N x‖ ^ 2 := by
  intro b
  have hsum : ∑ i, mvfderiv I N x (b i) * mvfderiv I N x (b i) =
      ∑ i, inner ℝ (mgradient I N x) (b i) * inner ℝ (b i) (mgradient I N x) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_mgradient, inner_mgradient_right]
  rw [hsum, b.sum_inner_mul_inner, real_inner_self_eq_norm_sq]

/-- Metric trace of the static-orthogonal metric field equation in general spatial dimension. -/
theorem trace_staticMetricEom_eq (α β Λ : ℝ) (N : M → ℝ) (x : M) :
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    ∑ i, (let cov := leviCivitaConnection I M;
      β * N x * (cov.ricciTensor x (b i) (b i) -
          (1 / 2 : ℝ) * cov.scalarCurvature x * inner ℝ (b i) (b i) +
          Λ * inner ℝ (b i) (b i)) -
        β * (hessian I N x (b i) (b i) - laplaceBeltrami I N x * inner ℝ (b i) (b i)) +
        α * (N x)⁻¹ * (mvfderiv I N x (b i) * mvfderiv I N x (b i) -
          (1 / 2 : ℝ) * ‖mgradient I N x‖ ^ 2 * inner ℝ (b i) (b i))) =
      β * N x * ((1 - (Module.finrank ℝ E : ℝ) / 2) *
          (leviCivitaConnection I M).scalarCurvature x + (Module.finrank ℝ E : ℝ) * Λ) +
        β * ((Module.finrank ℝ E : ℝ) - 1) * laplaceBeltrami I N x +
        α * (N x)⁻¹ * (1 - (Module.finrank ℝ E : ℝ) / 2) * ‖mgradient I N x‖ ^ 2 := by
  intro b
  have hR : ∑ i, (leviCivitaConnection I M).ricciTensor x (b i) (b i) =
      (leviCivitaConnection I M).scalarCurvature x :=
    ((leviCivitaConnection I M).scalarCurvature_eq_sum x b).symm
  have hH : ∑ i, hessian I N x (b i) (b i) = laplaceBeltrami I N x :=
    (laplaceBeltrami_eq_sum_hessian I N x b).symm
  have hG : ∑ i, mvfderiv I N x (b i) * mvfderiv I N x (b i) = ‖mgradient I N x‖ ^ 2 :=
    sum_mvfderiv_sq_eq_norm_sq_mgradient I N x
  have hI : ∑ i, inner ℝ (b i) (b i) = (Module.finrank ℝ E : ℝ) :=
    sum_inner_stdOrthonormalBasis_self I x
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hR, hH, hG, hI]
  ring

/-- In three spatial dimensions with nonvanishing lapse, the static-orthogonal metric field
equation implies the scalar trace equation. -/
theorem staticMetricTraceEq_of_staticMetricEom {α β Λ : ℝ} {N : M → ℝ} {x : M}
    (hdim : Module.finrank ℝ E = 3) (hN : N x ≠ 0)
    (hEom : ∀ u v : TangentSpace I x, StaticMetricEom I α β Λ N x u v) :
    StaticMetricTraceEq I α β Λ N x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum : ∑ i, (let cov := leviCivitaConnection I M;
      β * N x * (cov.ricciTensor x (b i) (b i) -
          (1 / 2 : ℝ) * cov.scalarCurvature x * inner ℝ (b i) (b i) +
          Λ * inner ℝ (b i) (b i)) -
        β * (hessian I N x (b i) (b i) - laplaceBeltrami I N x * inner ℝ (b i) (b i)) +
        α * (N x)⁻¹ * (mvfderiv I N x (b i) * mvfderiv I N x (b i) -
          (1 / 2 : ℝ) * ‖mgradient I N x‖ ^ 2 * inner ℝ (b i) (b i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact (staticMetricEom_iff I α β Λ N x (b i) (b i)).mp (hEom (b i) (b i))
  rw [trace_staticMetricEom_eq, hdim] at hsum
  norm_num at hsum
  rw [staticMetricTraceEq_iff]
  have hscaled := congrArg (fun z ↦ (-2 * (N x)⁻¹) * z) hsum
  rw [mul_zero] at hscaled
  rw [← hscaled]
  field_simp [hN]
  ring

/-- In three spatial dimensions with `2 * β - α ≠ 0` and nonvanishing lapse, the static-orthogonal
metric field equation and Hamiltonian constraint imply the lapse Helmholtz equation with effective
eigenvalue parameter `horavaGamma α β Λ`. -/
theorem lapseHelmholtzEq_of_static_eqs {α β Λ : ℝ} {N : M → ℝ} {x : M}
    (hdim : Module.finrank ℝ E = 3) (h2βα : 2 * β - α ≠ 0) (hN : N x ≠ 0)
    (hEom : ∀ u v : TangentSpace I x, StaticMetricEom I α β Λ N x u v)
    (hHam : StaticHamiltonianConstraint I α β Λ N x) :
    LapseHelmholtzEq I (horavaGamma α β Λ) N x := by
  have hTr := (staticMetricTraceEq_iff I α β Λ N x).mp
    (staticMetricTraceEq_of_staticMetricEom I hdim hN hEom)
  rw [staticHamiltonianConstraint_iff] at hHam
  have hlin : 4 * β * Λ + 2 * (2 * β - α) * (N x)⁻¹ * laplaceBeltrami I N x = 0 := by
    linear_combination hHam - hTr
  rw [lapseHelmholtzEq_iff, horavaGamma_def]
  field_simp [h2βα, hN]
  field_simp [hN] at hlin
  linear_combination (1 / 2 : ℝ) * hlin

/-- Under the hypotheses of `lapseHelmholtzEq_of_static_eqs`, the static Hamiltonian constraint and
lapse Helmholtz equation combine into the reduced Hamiltonian relation. -/
theorem reducedHamiltonianEq_of_static_eqs {α β Λ : ℝ} {N : M → ℝ} {x : M}
    (hdim : Module.finrank ℝ E = 3) (h2βα : 2 * β - α ≠ 0) (hN : N x ≠ 0)
    (hEom : ∀ u v : TangentSpace I x, StaticMetricEom I α β Λ N x u v)
    (hHam : StaticHamiltonianConstraint I α β Λ N x) :
    ReducedHamiltonianEq I α β (horavaGamma α β Λ) N x := by
  have hHelm := (lapseHelmholtzEq_iff I (horavaGamma α β Λ) N x).mp
    (lapseHelmholtzEq_of_static_eqs I hdim h2βα hN hEom hHam)
  rw [staticHamiltonianConstraint_iff] at hHam
  rw [reducedHamiltonianEq_iff]
  have hgamma : (2 * β - α) * horavaGamma α β Λ = 2 * β * Λ := by
    rw [horavaGamma_def]
    field_simp [h2βα]
  have hinvN : (N x)⁻¹ * laplaceBeltrami I N x = -horavaGamma α β Λ := by
    rw [hHelm]
    field_simp [hN]
  linear_combination hHam + 2 * α * hinvN - hgamma

/-- Under the hypotheses of `lapseHelmholtzEq_of_static_eqs`, the static-orthogonal metric field
equation simplifies to the reduced metric equation `ReducedMetricEq`. -/
theorem reducedMetricEq_of_static_eqs {α β Λ : ℝ} {N : M → ℝ} {x : M}
    (hdim : Module.finrank ℝ E = 3) (h2βα : 2 * β - α ≠ 0) (hN : N x ≠ 0)
    (hEom : ∀ u v : TangentSpace I x, StaticMetricEom I α β Λ N x u v)
    (hHam : StaticHamiltonianConstraint I α β Λ N x)
    (u v : TangentSpace I x) :
    ReducedMetricEq I α β (horavaGamma α β Λ) N x u v := by
  have hHelm := (lapseHelmholtzEq_iff I (horavaGamma α β Λ) N x).mp
    (lapseHelmholtzEq_of_static_eqs I hdim h2βα hN hEom hHam)
  have hRedHam := (reducedHamiltonianEq_iff I α β (horavaGamma α β Λ) N x).mp
    (reducedHamiltonianEq_of_static_eqs I hdim h2βα hN hEom hHam)
  have hEomuv := (staticMetricEom_iff I α β Λ N x u v).mp (hEom u v)
  rw [reducedMetricEq_iff]
  have hgamma : (2 * β - α) * horavaGamma α β Λ = 2 * β * Λ := by
    rw [horavaGamma_def]
    field_simp [h2βα]
  have hdiv : (N x)⁻¹ * (β * N x * ((leviCivitaConnection I M).ricciTensor x u v -
      (1 / 2 : ℝ) * (leviCivitaConnection I M).scalarCurvature x * inner ℝ u v +
      Λ * inner ℝ u v) -
    β * (hessian I N x u v - laplaceBeltrami I N x * inner ℝ u v) +
    α * (N x)⁻¹ * (mvfderiv I N x u * mvfderiv I N x v -
      (1 / 2 : ℝ) * ‖mgradient I N x‖ ^ 2 * inner ℝ u v)) = 0 := by
    rw [hEomuv, mul_zero]
  have hscaled : β * (leviCivitaConnection I M).ricciTensor x u v -
      β * (N x)⁻¹ * hessian I N x u v +
      α * (N x ^ 2)⁻¹ * (mvfderiv I N x u * mvfderiv I N x v) +
      (-(1 / 2 : ℝ) * (β * (leviCivitaConnection I M).scalarCurvature x +
        α * (N x ^ 2)⁻¹ * ‖mgradient I N x‖ ^ 2) +
        β * Λ + β * (N x)⁻¹ * laplaceBeltrami I N x) * inner ℝ u v = 0 := by
    rw [← hdiv]
    field_simp [hN]
    ring
  rw [hRedHam, hHelm] at hscaled
  have hcoeff : -(1 / 2 : ℝ) * (-(3 * α - 2 * β) * horavaGamma α β Λ) +
      β * Λ + β * (N x)⁻¹ * (-horavaGamma α β Λ * N x) =
      (α - β) * horavaGamma α β Λ := by
    field_simp [hN]
    linear_combination -hgamma
  rw [hcoeff] at hscaled
  linarith

private theorem trace_reducedMetricEq_eq {α β γ : ℝ} {N : M → ℝ} {x : M}
    (hRedEom : ∀ u v : TangentSpace I x, ReducedMetricEq I α β γ N x u v) :
    β * (leviCivitaConnection I M).scalarCurvature x -
        β * (N x)⁻¹ * laplaceBeltrami I N x +
        α * (N x ^ 2)⁻¹ * ‖mgradient I N x‖ ^ 2 =
      -(α - β) * γ * (Module.finrank ℝ E : ℝ) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum : ∑ i, (β * (leviCivitaConnection I M).ricciTensor x (b i) (b i) -
      β * (N x)⁻¹ * hessian I N x (b i) (b i) +
      α * (N x ^ 2)⁻¹ * (mvfderiv I N x (b i) * mvfderiv I N x (b i))) =
      ∑ i, -(α - β) * γ * inner ℝ (b i) (b i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (reducedMetricEq_iff I α β γ N x (b i) (b i)).mp (hRedEom (b i) (b i))
  have hR : ∑ i, (leviCivitaConnection I M).ricciTensor x (b i) (b i) =
      (leviCivitaConnection I M).scalarCurvature x :=
    ((leviCivitaConnection I M).scalarCurvature_eq_sum x b).symm
  have hH : ∑ i, hessian I N x (b i) (b i) = laplaceBeltrami I N x :=
    (laplaceBeltrami_eq_sum_hessian I N x b).symm
  have hG : ∑ i, mvfderiv I N x (b i) * mvfderiv I N x (b i) = ‖mgradient I N x‖ ^ 2 :=
    sum_mvfderiv_sq_eq_norm_sq_mgradient I N x
  have hI : ∑ i, inner ℝ (b i) (b i) = (Module.finrank ℝ E : ℝ) :=
    sum_inner_stdOrthonormalBasis_self I x
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hR, hH, hG, hI]
    at hsum
  exact hsum

/-- In three spatial dimensions with nonvanishing lapse, the lapse Helmholtz equation and reduced
metric equation imply the reduced Hamiltonian relation for any parameter `γ`. -/
theorem reducedHamiltonianEq_of_reduced_and_dim_three {α β γ : ℝ} {N : M → ℝ} {x : M}
    (hdim : Module.finrank ℝ E = 3) (hN : N x ≠ 0)
    (hHelm : LapseHelmholtzEq I γ N x)
    (hRedEom : ∀ u v : TangentSpace I x, ReducedMetricEq I α β γ N x u v) :
    ReducedHamiltonianEq I α β γ N x := by
  have htr := trace_reducedMetricEq_eq I hRedEom
  rw [hdim] at htr
  norm_num at htr
  rw [lapseHelmholtzEq_iff] at hHelm
  rw [reducedHamiltonianEq_iff]
  have hinv : (N x)⁻¹ * laplaceBeltrami I N x = -γ := by
    rw [hHelm]
    field_simp [hN]
  linear_combination htr + β * hinv

/-- Whenever `2 * β - α ≠ 0` and `N x ≠ 0`, the lapse Helmholtz equation and reduced Hamiltonian
relation with `γ = horavaGamma α β Λ` imply the static-orthogonal Hamiltonian constraint. -/
theorem staticHamiltonianConstraint_of_reduced (α β Λ : ℝ) {N : M → ℝ} {x : M}
    (h2βα : 2 * β - α ≠ 0) (hN : N x ≠ 0)
    (hHelm : LapseHelmholtzEq I (horavaGamma α β Λ) N x)
    (hRedHam : ReducedHamiltonianEq I α β (horavaGamma α β Λ) N x) :
    StaticHamiltonianConstraint I α β Λ N x := by
  rw [lapseHelmholtzEq_iff] at hHelm
  rw [reducedHamiltonianEq_iff] at hRedHam
  rw [staticHamiltonianConstraint_iff]
  have hgamma : (2 * β - α) * horavaGamma α β Λ = 2 * β * Λ := by
    rw [horavaGamma_def]
    field_simp [h2βα]
  have hinv : (N x)⁻¹ * laplaceBeltrami I N x = -horavaGamma α β Λ := by
    rw [hHelm]
    field_simp [hN]
  linear_combination hRedHam - 2 * α * hinv + hgamma

/-- Whenever `2 * β - α ≠ 0` and `N x ≠ 0`, the lapse Helmholtz equation, reduced Hamiltonian
relation, and reduced metric equation with `γ = horavaGamma α β Λ` imply the static-orthogonal
metric field equation. -/
theorem staticMetricEom_of_reduced (α β Λ : ℝ) {N : M → ℝ} {x : M} {u v : TangentSpace I x}
    (h2βα : 2 * β - α ≠ 0) (hN : N x ≠ 0)
    (hHelm : LapseHelmholtzEq I (horavaGamma α β Λ) N x)
    (hRedHam : ReducedHamiltonianEq I α β (horavaGamma α β Λ) N x)
    (hRedEom : ReducedMetricEq I α β (horavaGamma α β Λ) N x u v) :
    StaticMetricEom I α β Λ N x u v := by
  rw [lapseHelmholtzEq_iff] at hHelm
  rw [reducedHamiltonianEq_iff] at hRedHam
  rw [reducedMetricEq_iff] at hRedEom
  rw [staticMetricEom_iff]
  dsimp only
  have hgamma : (2 * β - α) * horavaGamma α β Λ = 2 * β * Λ := by
    rw [horavaGamma_def]
    field_simp [h2βα]
  suffices h : N x * (β * N x * ((leviCivitaConnection I M).ricciTensor x u v -
      (1 / 2 : ℝ) * (leviCivitaConnection I M).scalarCurvature x * inner ℝ u v +
      Λ * inner ℝ u v) -
    β * (hessian I N x u v - laplaceBeltrami I N x * inner ℝ u v) +
    α * (N x)⁻¹ * (mvfderiv I N x u * mvfderiv I N x v -
      (1 / 2 : ℝ) * ‖mgradient I N x‖ ^ 2 * inner ℝ u v)) = 0 from
    (mul_eq_zero.mp h).resolve_left hN
  field_simp [hN]
  field_simp [hN] at hRedEom hRedHam
  linear_combination 2 * hRedEom - inner ℝ u v * hRedHam -
    N x ^ 2 * inner ℝ u v * hgamma + 2 * β * N x * inner ℝ u v * hHelm

/-- In three spatial dimensions with `2 * β - α ≠ 0`, a smooth nonvanishing lapse `N` defines a
static-orthogonal solution of the large-distance Hořava effective action if and only if it
satisfies the lapse Helmholtz equation and the reduced metric equation with `γ = horavaGamma α β Λ`.
-/
theorem staticOrthogonal_iff_reduced (α β Λ : ℝ) {N : M → ℝ}
    (hdim : Module.finrank ℝ E = 3) (h2βα : 2 * β - α ≠ 0)
    (hN_diff : ContMDiff I 𝓘(ℝ) ∞ N) (hN_nz : ∀ x, N x ≠ 0) :
    IsStaticOrthogonalHoravaSolution I α β Λ N ↔
      (∀ x, LapseHelmholtzEq I (horavaGamma α β Λ) N x) ∧
        (∀ x (u v : TangentSpace I x), ReducedMetricEq I α β (horavaGamma α β Λ) N x u v) := by
  constructor
  · intro h
    refine ⟨fun x ↦ ?_, fun x u v ↦ ?_⟩
    · exact lapseHelmholtzEq_of_static_eqs I hdim h2βα (hN_nz x) (h.metric_eom x)
        (h.hamiltonian_constraint x)
    · exact reducedMetricEq_of_static_eqs I hdim h2βα (hN_nz x) (h.metric_eom x)
        (h.hamiltonian_constraint x) u v
  · rintro ⟨hHelm, hRedEom⟩
    have hRedHam : ∀ x, ReducedHamiltonianEq I α β (horavaGamma α β Λ) N x := fun x ↦
      reducedHamiltonianEq_of_reduced_and_dim_three I hdim (hN_nz x) (hHelm x) (hRedEom x)
    refine ⟨hN_diff, hN_nz, fun x u v ↦ ?_, fun x ↦ ?_⟩
    · exact staticMetricEom_of_reduced I α β Λ h2βα (hN_nz x) (hHelm x) (hRedHam x)
        (hRedEom x u v)
    · exact staticHamiltonianConstraint_of_reduced I α β Λ h2βα (hN_nz x) (hHelm x) (hRedHam x)

/-- Compatibility of the reduced metric equation, the lapse Helmholtz equation, and the reduced
Hamiltonian relation at a point with nonvanishing lapse forces the dimension-parameter constraint
`(dim M - 3) * (β - α) * γ = 0`. -/
theorem dim_three_necessary_of_reduced_and_hamiltonian {α β γ : ℝ} {N : M → ℝ} {x : M}
    (hN : N x ≠ 0) (hHelm : LapseHelmholtzEq I γ N x)
    (hRedEom : ∀ u v : TangentSpace I x, ReducedMetricEq I α β γ N x u v)
    (hRedHam : ReducedHamiltonianEq I α β γ N x) :
    ((Module.finrank ℝ E : ℝ) - 3) * (β - α) * γ = 0 := by
  have htr := trace_reducedMetricEq_eq I hRedEom
  rw [lapseHelmholtzEq_iff] at hHelm
  rw [reducedHamiltonianEq_iff] at hRedHam
  have hinv : (N x)⁻¹ * laplaceBeltrami I N x = -γ := by
    rw [hHelm]
    field_simp [hN]
  linear_combination -htr + hRedHam - β * hinv

end ReducedThreeDimSystem

end Papers.arxiv_2609_38605
