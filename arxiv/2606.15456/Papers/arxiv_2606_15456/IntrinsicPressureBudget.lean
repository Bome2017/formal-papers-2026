module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runlong Yu, "Finite-Window Computational
   Anti-Phantom Theorems for Scale-Critical Navier-Stokes Defects", arXiv:2606.15456 (v1),
   https://arxiv.org/abs/2606.15456. Original paper copyright (c) 2026 Runlong Yu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15456.ScaleWindowNorm
public import Papers.arxiv_2606_15456.NormalizedPressure

/-!
# Intrinsic Pressure-Source Component Budget and Enhanced Pressure-Tail Geometries

This module formalizes the intrinsic quotient analysis of the four pressure-source mismatch
components, the assembled common-gauge and resolved source-size budgets, the same-gauge
compatibility criterion, the covariance-resolved active source convention, and the
projection-tail, harmonic-tail, and combined pressure-tail enhanced intrinsic distances from
Runlong Yu, *Finite-Window Computational Anti-Phantom Theorems for Scale-Critical Navier-Stokes
Defects* (`arXiv:2606.15456v1`), proved under standard Lean axioms.

Working over an arbitrary real normed intrinsic package space `Iloc` equipped with an intrinsic
gauge submodule `Γint : Submodule ℝ Iloc` and linear coordinate maps extracting the localized
velocity `uLoc`, clean velocity `Ucl`, clean Reynolds/covariance tensor `Rcl`, and harmonic
pressure component `pharm`, we establish:

1. Quadratic control of the quotient cutoff-Riesz commutator by the squared annular velocity
   quotient distance `velAnnulusQuotientDist` and its finite-amplitude linear corollary.
2. Common-gauge control of the active source residual via `pkgActiveMismatch` and the annular
   velocity norm.
3. Quotient bounds for the clean pressure-projection residual tail `cleanProjQuotientDist` and the
   harmonic gauge residual `harmQuotientDist`.
4. The chain `intrinsicPressureErr ≤ commonGaugeComponentBudget ≤ resolvedSourceSizeBudget`
   (plus its Calderón-Zygmund variant `resolvedSourceSizeBudgetCZ`) and conditional control under
   `IsIntrinsicSourceSizeCompat` and `IsSameGaugeComponentCompat`.
5. Exact vanishing of the active covariance reconstruction residual under
   `IsCovarianceResolvedRep`.
6. Enhanced intrinsic quotient distances `projTailEnhancedDist`, `harmTailEnhancedDist`, and
   `combinedTailEnhancedDist` together with single-tail and simultaneous tail observability.

## Main declarations

- `Papers.«arxiv-2606.15456».velAnnulusQuotientDist`,
  `Papers.«arxiv-2606.15456».quadratic_cutoff_riesz_commutator_bound`,
  `Papers.«arxiv-2606.15456».finite_amplitude_linear_commutator_control`
- `Papers.«arxiv-2606.15456».pkgActiveMismatch`,
  `Papers.«arxiv-2606.15456».activeSourceQuotientDist`,
  `Papers.«arxiv-2606.15456».conditional_active_source_residual_control`,
  `Papers.«arxiv-2606.15456».common_gauge_active_source_residual_control`
- `Papers.«arxiv-2606.15456».cleanProjQuotientDist`,
  `Papers.«arxiv-2606.15456».quotient_projection_tail_bound`,
  `Papers.«arxiv-2606.15456».harmQuotientDist`,
  `Papers.«arxiv-2606.15456».quotient_harmonic_tail_bound`
- `Papers.«arxiv-2606.15456».intrinsicPressureErr`,
  `Papers.«arxiv-2606.15456».commonGaugeComponentBudget`,
  `Papers.«arxiv-2606.15456».resolvedSourceSizeBudget`,
  `Papers.«arxiv-2606.15456».resolvedSourceSizeBudgetCZ`,
  `Papers.«arxiv-2606.15456».intrinsic_pressure_source_component_budget`,
  `Papers.«arxiv-2606.15456».IsIntrinsicSourceSizeCompat`,
  `Papers.«arxiv-2606.15456».IsSameGaugeComponentCompat`,
  `Papers.«arxiv-2606.15456».same_gauge_sufficient_source_size_compat`
- `Papers.«arxiv-2606.15456».activeCovReconResidual`,
  `Papers.«arxiv-2606.15456».activeCovWeightedDist`,
  `Papers.«arxiv-2606.15456».IsCovarianceResolvedRep`,
  `Papers.«arxiv-2606.15456».active_covariance_compat_resolved_model`
- `Papers.«arxiv-2606.15456».projTailSize`, `Papers.«arxiv-2606.15456».projTailQuotientSize`,
  `Papers.«arxiv-2606.15456».projTailEnhancedDist`, `Papers.«arxiv-2606.15456».harmTailSize`,
  `Papers.«arxiv-2606.15456».harmTailQuotientSize`,
  `Papers.«arxiv-2606.15456».harmTailEnhancedDist`,
  `Papers.«arxiv-2606.15456».combinedTailEnhancedDist`,
  `Papers.«arxiv-2606.15456».simultaneous_pressure_tail_observability`

## Source correspondence

- `\label{def:annular-intrinsic-velocity-quotient}`: `velAnnulusQuotientDist`
- `\label{lem:quadratic-cutoff-riesz-commutator-bound}`:
  `quadratic_cutoff_riesz_commutator_bound`
- `\label{cor:finite-amplitude-linear-commutator-control}`:
  `finite_amplitude_linear_commutator_control`
- `\label{def:active-covariance-mismatch}`: `pkgActiveMismatch`, `activeSourceQuotientDist`
- `\label{lem:active-residual-source-decomposition}`: `pkg_activeSourceResidual_eq`,
  `norm_pkg_activeSourceResidual_le`
- `\label{prop:conditional-active-source-residual-control}`:
  `conditional_active_source_residual_control`, `common_gauge_active_source_residual_control`
- `\label{def:clean-projection-residual-tail}`: `cleanProjQuotientDist`
- `\label{prop:quotient-projection-tail-bound}`: `quotient_projection_tail_bound`,
  `quotient_projection_tail_bound_source`
- `\label{def:quotient-harmonic-gauge-residual}`: `harmQuotientDist`
- `\label{prop:quotient-harmonic-tail-bound}`: `quotient_harmonic_tail_bound`,
  `quotient_harmonic_tail_bound_source`
- `\label{def:intrinsic-quotient-pressure-source-residual}`: `intrinsicPressureErr`
- `\label{def:common-gauge-intrinsic-component-budget}`: `commonGaugeComponentBudget`
- `\label{def:resolved-intrinsic-source-size-budget}`: `resolvedSourceSizeBudget`,
  `resolvedSourceSizeBudgetCZ`
- `\label{prop:intrinsic-pressure-source-component-budget}`:
  `intrinsic_pressure_source_component_budget`, `intrinsic_pressure_source_component_budget_cz`
- `\label{ass:intrinsic-source-size-budget-compatibility}`: `IsIntrinsicSourceSizeCompat`
- `\label{cor:conditional-intrinsic-pressure-source-control}`:
  `conditional_intrinsic_pressure_source_control`
- `\label{ass:same-gauge-component-compatibility-datum}`: `IsSameGaugeComponentCompat`
- `\label{lem:finite-amplitude-same-gauge-commutator-compatibility}`:
  `finite_amplitude_same_gauge_commutator_compatibility`
- `\label{prop:same-gauge-sufficient-source-size-compatibility}`:
  `same_gauge_sufficient_source_size_compat`
- `\label{cor:same-gauge-conditional-pressure-source-control}`:
  `same_gauge_conditional_pressure_source_control`
- `\label{def:active-covariance-reconstruction-residual}`: `activeCovReconResidual`,
  `activeCovWeightedDist`
- `\label{conv:covariance-resolved-finite-window-package}`: `IsCovarianceResolvedRep`,
  `isCovarianceResolvedRep_iff_activeCovReconResidual_eq_zero`
- `\label{lem:active-covariance-compatibility-resolved-model}`:
  `active_covariance_compat_resolved_model`
- `\label{def:intrinsic-clean-projection-tail-size}`: `projTailSize`, `projTailQuotientSize`
- `\label{def:projection-tail-enhanced-intrinsic-distance}`: `projTailEnhancedDist`
- `\label{lem:projection-tail-observability-enhanced-geometry}`:
  `projection_tail_observability_enhanced_geometry`
- `\label{def:intrinsic-harmonic-tail-size}`: `harmTailSize`, `harmTailQuotientSize`
- `\label{def:harmonic-tail-enhanced-intrinsic-distance}`: `harmTailEnhancedDist`
- `\label{lem:harmonic-tail-observability-enhanced-geometry}`:
  `harmonic_tail_observability_enhanced_geometry`
- `\label{def:combined-pressure-tail-enhanced-intrinsic-distance}`: `combinedTailEnhancedDist`
- `\label{lem:simultaneous-pressure-tail-observability}`:
  `simultaneous_pressure_tail_observability`, `proj_tail_le_combined_enhanced_dist`,
  `harm_tail_le_combined_enhanced_dist`
-/

public section

noncomputable section

namespace Papers.arxiv_2606_15456

/-! ### Real Infimum Helpers over Gauge Subspaces -/

section InfimumHelpers

variable {Iloc : Type*} [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]

private lemma add4_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ a + b + c + d :=
  add_nonneg (add_nonneg (add_nonneg ha hb) hc) hd

private lemma bddBelow_range_of_nonneg {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    BddBelow (Set.range f) :=
  ⟨0, by rintro _ ⟨i, rfl⟩; exact hf i⟩

private lemma sInf_range_nonneg {Γ : Submodule ℝ Iloc} {f : ↥Γ → ℝ} (hf : ∀ ζ, 0 ≤ f ζ) :
    0 ≤ sInf (Set.range f) :=
  le_csInf ⟨f 0, 0, rfl⟩ (by rintro _ ⟨ζ, rfl⟩; exact hf ζ)

private lemma sInf_range_le {Γ : Submodule ℝ Iloc} {f : ↥Γ → ℝ} (hf : ∀ ζ, 0 ≤ f ζ) (ζ : ↥Γ) :
    sInf (Set.range f) ≤ f ζ :=
  csInf_le (bddBelow_range_of_nonneg hf) ⟨ζ, rfl⟩

private lemma sInf_range_mono {Γ : Submodule ℝ Iloc} {f g : ↥Γ → ℝ} (hf : ∀ ζ, 0 ≤ f ζ)
    (hfg : ∀ ζ, f ζ ≤ g ζ) :
    sInf (Set.range f) ≤ sInf (Set.range g) :=
  le_csInf ⟨g 0, 0, rfl⟩ (by rintro _ ⟨ζ, rfl⟩; exact (sInf_range_le hf ζ).trans (hfg ζ))

private lemma le_mul_sInf_range {Γ : Submodule ℝ Iloc} {L c : ℝ} {h : ↥Γ → ℝ} (hc : 0 ≤ c)
    (hle : ∀ ζ : ↥Γ, L ≤ c * h ζ) :
    L ≤ c * sInf (Set.range h) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simpa using hle 0
  · rw [← div_le_iff₀' hc_pos]
    refine le_csInf ⟨h 0, 0, rfl⟩ ?_
    rintro _ ⟨ζ, rfl⟩
    rw [div_le_iff₀' hc_pos]
    exact hle ζ

private lemma sInf_range_le_mul_sInf_range {Γ : Submodule ℝ Iloc} {f g : ↥Γ → ℝ} {c : ℝ}
    (hf : ∀ ζ, 0 ≤ f ζ) (hc : 0 ≤ c) (hfg : ∀ ζ, f ζ ≤ c * g ζ) :
    sInf (Set.range f) ≤ c * sInf (Set.range g) :=
  le_mul_sInf_range hc fun ζ ↦ (sInf_range_le hf ζ).trans (hfg ζ)

private lemma sInf_range_sq_le_sq_sInf_range {Γ : Submodule ℝ Iloc} {g : ↥Γ → ℝ}
    (hg : ∀ ζ, 0 ≤ g ζ) :
    sInf (Set.range fun ζ ↦ g ζ ^ 2) ≤ sInf (Set.range g) ^ 2 := by
  let a := sInf (Set.range fun ζ ↦ g ζ ^ 2)
  have ha : 0 ≤ a := sInf_range_nonneg fun ζ ↦ sq_nonneg (g ζ)
  have hsqrt_le : Real.sqrt a ≤ sInf (Set.range g) := by
    refine le_csInf ⟨g 0, 0, rfl⟩ ?_
    rintro _ ⟨ζ, rfl⟩
    exact (Real.sqrt_le_sqrt (sInf_range_le (fun ξ ↦ sq_nonneg (g ξ)) ζ)).trans_eq
      (Real.sqrt_sq (hg ζ))
  calc a = Real.sqrt a ^ 2 := (Real.sq_sqrt ha).symm
    _ ≤ sInf (Set.range g) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg a) hsqrt_le 2

private lemma sInf_range_le_mul_sInf_range_sq {Γ : Submodule ℝ Iloc} {f g : ↥Γ → ℝ} {c : ℝ}
    (hf : ∀ ζ, 0 ≤ f ζ) (hg : ∀ ζ, 0 ≤ g ζ) (hc : 0 ≤ c) (hfg : ∀ ζ, f ζ ≤ c * g ζ ^ 2) :
    sInf (Set.range f) ≤ c * sInf (Set.range g) ^ 2 :=
  (sInf_range_le_mul_sInf_range hf hc hfg).trans
    (mul_le_mul_of_nonneg_left (sInf_range_sq_le_sq_sInf_range hg) hc)

private lemma sq_le_mul_of_nonneg_of_le {d M C ρ : ℝ} (hd : 0 ≤ d) (hM : d ≤ M)
    (hdom : d ≤ C * ρ) : d ^ 2 ≤ M * C * ρ := by
  have hM0 : 0 ≤ M := hd.trans hM
  calc d ^ 2 = d * d := sq d
    _ ≤ M * d := mul_le_mul_of_nonneg_right hM hd
    _ ≤ M * (C * ρ) := mul_le_mul_of_nonneg_left hdom hM0
    _ = M * C * ρ := (mul_assoc M C ρ).symm

end InfimumHelpers

/-! ### 1. Cutoff Commutator as an Intrinsic Pressure-Source Component -/

section CutoffCommutatorComponent

variable {Iloc : Type*} [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]

/-- Annular intrinsic velocity quotient distance
$d_{U,\mathrm{ann}}(\mathcal{D}) = \inf_{\zeta \in \Gamma_\Lambda^{\mathrm{int}}}
\|u(\mathcal{D} - \zeta)\|_{L^3(I; L^3(A_{3/4,1}))}$. -/
def velAnnulusQuotientDist (Γint : Submodule ℝ Iloc) (uLoc : Iloc →ₗ[ℝ] VelSpaceB1)
    (D : Iloc) : ℝ :=
  sInf (Set.range fun ζ : ↥Γint ↦ ‖restrictVelAnnulus (uLoc (D - ζ.1))‖)

/-- Unfolding identity for `velAnnulusQuotientDist`. -/
theorem velAnnulusQuotientDist_def (Γint : Submodule ℝ Iloc) (uLoc : Iloc →ₗ[ℝ] VelSpaceB1)
    (D : Iloc) :
    velAnnulusQuotientDist Γint uLoc D =
      sInf (Set.range fun ζ : ↥Γint ↦ ‖restrictVelAnnulus (uLoc (D - ζ.1))‖) := by rfl

/-- Nonnegativity of `velAnnulusQuotientDist`. -/
theorem velAnnulusQuotientDist_nonneg (Γint : Submodule ℝ Iloc) (uLoc : Iloc →ₗ[ℝ] VelSpaceB1)
    (D : Iloc) : 0 ≤ velAnnulusQuotientDist Γint uLoc D := by
  rw [velAnnulusQuotientDist_def]; exact sInf_range_nonneg fun _ ↦ norm_nonneg _

/-- Subtype-indexed upper bound on `velAnnulusQuotientDist` at `ζ : ↥Γint`. -/
theorem velAnnulusQuotientDist_le (Γint : Submodule ℝ Iloc) (uLoc : Iloc →ₗ[ℝ] VelSpaceB1)
    (D : Iloc) (ζ : ↥Γint) :
    velAnnulusQuotientDist Γint uLoc D ≤ ‖restrictVelAnnulus (uLoc (D - ζ.1))‖ := by
  rw [velAnnulusQuotientDist_def]; exact sInf_range_le (fun _ ↦ norm_nonneg _) ζ

/-- Membership-indexed upper bound on `velAnnulusQuotientDist` for `ζ ∈ Γint`. -/
theorem velAnnulusQuotientDist_le_of_mem (Γint : Submodule ℝ Iloc) (uLoc : Iloc →ₗ[ℝ] VelSpaceB1)
    (D : Iloc) {ζ : Iloc} (hζ : ζ ∈ Γint) :
    velAnnulusQuotientDist Γint uLoc D ≤ ‖restrictVelAnnulus (uLoc (D - ζ))‖ :=
  velAnnulusQuotientDist_le Γint uLoc D ⟨ζ, hζ⟩

/-- Quadratic cutoff-Riesz commutator bound over the intrinsic gauge quotient: the infimum over
$\zeta \in \Gamma_\Lambda^{\mathrm{int}}$ of
$\|C_\eta(u_\zeta \otimes u_\zeta)\|_{Y_{\mathrm{prs}}}$ is controlled by
`quadraticCommutatorConst η * velAnnulusQuotientDist Γint uLoc D ^ 2`. -/
theorem quadratic_cutoff_riesz_commutator_bound (Γint : Submodule ℝ Iloc) (η : NormalizedCutoff)
    (uLoc : Iloc →ₗ[ℝ] VelSpaceB1) (D : Iloc) :
    sInf (Set.range fun ζ : ↥Γint ↦ ‖cutoffCommutator η (quadVelTensor (uLoc (D - ζ.1)))‖) ≤
      quadraticCommutatorConst η * velAnnulusQuotientDist Γint uLoc D ^ 2 := by
  rw [velAnnulusQuotientDist_def]
  exact sInf_range_le_mul_sInf_range_sq (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    (quadraticCommutatorConst_nonneg η)
    (fun ζ ↦ norm_cutoffCommutator_quadVelTensor_le η (uLoc (D - ζ.1)))

/-- Finite-amplitude linear commutator control: if `velAnnulusQuotientDist Γint uLoc D` is
controlled by `CUann * subspaceQuotientDist Γint D` and bounded by `M`, then the quotient
cutoff-Riesz commutator is controlled by
`quadraticCommutatorConst η * M * CUann * subspaceQuotientDist Γint D`. -/
theorem finite_amplitude_linear_commutator_control (Γint : Submodule ℝ Iloc)
    (η : NormalizedCutoff) (uLoc : Iloc →ₗ[ℝ] VelSpaceB1) (D : Iloc) {CUann M : ℝ}
    (hdom : velAnnulusQuotientDist Γint uLoc D ≤ CUann * subspaceQuotientDist Γint D)
    (hamp : velAnnulusQuotientDist Γint uLoc D ≤ M) :
    sInf (Set.range fun ζ : ↥Γint ↦ ‖cutoffCommutator η (quadVelTensor (uLoc (D - ζ.1)))‖) ≤
      quadraticCommutatorConst η * M * CUann * subspaceQuotientDist Γint D := by
  have hsq := sq_le_mul_of_nonneg_of_le (velAnnulusQuotientDist_nonneg Γint uLoc D) hamp hdom
  calc sInf (Set.range fun ζ : ↥Γint ↦ ‖cutoffCommutator η (quadVelTensor (uLoc (D - ζ.1)))‖)
      ≤ quadraticCommutatorConst η * velAnnulusQuotientDist Γint uLoc D ^ 2 :=
        quadratic_cutoff_riesz_commutator_bound Γint η uLoc D
    _ ≤ quadraticCommutatorConst η * (M * CUann * subspaceQuotientDist Γint D) :=
        mul_le_mul_of_nonneg_left hsq (quadraticCommutatorConst_nonneg η)
    _ = quadraticCommutatorConst η * M * CUann * subspaceQuotientDist Γint D := by ring

end CutoffCommutatorComponent

/-! ### 2. Active Source Residual and Covariance Mismatch -/

section ActiveSourceComponent

variable {Iloc : Type*} [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]

/-- Package-level active covariance mismatch
$M_{ij}^{\mathrm{act}}(X) = \eta \, u_i(X) u_j(X) - \bigl(U_i(X) U_j(X) + R_{ij}(X)\bigr)$
in `SourceTensorSpace`. -/
def pkgActiveMismatch (η : NormalizedCutoff) (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (X : Iloc) : SourceTensorSpace :=
  activeSourceMismatch η (quadVelTensor (uLoc X)) (cleanSourceTensor (Ucl X) (Rcl X))

/-- Unfolding identity for `pkgActiveMismatch`. -/
theorem pkgActiveMismatch_def (η : NormalizedCutoff) (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (X : Iloc) :
    pkgActiveMismatch η uLoc Ucl Rcl X =
      activeSourceMismatch η (quadVelTensor (uLoc X)) (cleanSourceTensor (Ucl X) (Rcl X)) := by
  rfl

/-- Explicit tensor-difference expansion of `pkgActiveMismatch`. -/
theorem pkgActiveMismatch_eq_sub (η : NormalizedCutoff) (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (X : Iloc) :
    pkgActiveMismatch η uLoc Ucl Rcl X =
      mulCutoffSource η (quadVelTensor (uLoc X)) - (quadVelTensor (Ucl X) + Rcl X) := by
  rw [pkgActiveMismatch_def, activeSourceMismatch_def, cleanSourceTensor_def]

@[simp, grind =]
theorem pkgActiveMismatch_zero (η : NormalizedCutoff) (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) :
    pkgActiveMismatch η uLoc Ucl Rcl 0 = 0 := by
  rw [pkgActiveMismatch_def, uLoc.map_zero, Ucl.map_zero, Rcl.map_zero, quadVelTensor_zero,
    cleanSourceTensor_zero, activeSourceMismatch_def, (mulCutoffSource η).map_zero, sub_zero]

/-- Quotient active source mismatch distance
$d_{\mathrm{act,src}}(\mathcal{D}) = \inf_{\zeta \in \Gamma_\Lambda^{\mathrm{int}}}
\|M^{\mathrm{act}}(\mathcal{D} - \zeta)\|_{X_{\mathrm{src}}}$. -/
def activeSourceQuotientDist (Γint : Submodule ℝ Iloc) (η : NormalizedCutoff)
    (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1) (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (D : Iloc) : ℝ :=
  sInf (Set.range fun ζ : ↥Γint ↦ ‖pkgActiveMismatch η uLoc Ucl Rcl (D - ζ.1)‖)

/-- Unfolding identity for `activeSourceQuotientDist`. -/
theorem activeSourceQuotientDist_def (Γint : Submodule ℝ Iloc) (η : NormalizedCutoff)
    (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1) (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (D : Iloc) :
    activeSourceQuotientDist Γint η uLoc Ucl Rcl D =
      sInf (Set.range fun ζ : ↥Γint ↦ ‖pkgActiveMismatch η uLoc Ucl Rcl (D - ζ.1)‖) := by rfl

/-- Nonnegativity of `activeSourceQuotientDist`. -/
theorem activeSourceQuotientDist_nonneg (Γint : Submodule ℝ Iloc) (η : NormalizedCutoff)
    (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1) (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (D : Iloc) :
    0 ≤ activeSourceQuotientDist Γint η uLoc Ucl Rcl D := by
  rw [activeSourceQuotientDist_def]; exact sInf_range_nonneg fun _ ↦ norm_nonneg _

/-- Membership-indexed upper bound on `activeSourceQuotientDist` for `ζ ∈ Γint`. -/
theorem activeSourceQuotientDist_le_of_mem (Γint : Submodule ℝ Iloc) (η : NormalizedCutoff)
    (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1) (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (D : Iloc)
    {ζ : Iloc} (hζ : ζ ∈ Γint) :
    activeSourceQuotientDist Γint η uLoc Ucl Rcl D ≤
      ‖pkgActiveMismatch η uLoc Ucl Rcl (D - ζ)‖ := by
  rw [activeSourceQuotientDist_def]; exact sInf_range_le (fun _ ↦ norm_nonneg _) ⟨ζ, hζ⟩

/-- Package-level decomposition of the active source residual into the Riesz pressure of
`pkgActiveMismatch` minus the cutoff-Riesz commutator. -/
theorem pkg_activeSourceResidual_eq (η : NormalizedCutoff) (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (X : Iloc) :
    activeSourceResidual η (quadVelTensor (uLoc X)) (cleanSourceTensor (Ucl X) (Rcl X)) =
      rieszPressureCLM (pkgActiveMismatch η uLoc Ucl Rcl X) -
        cutoffCommutator η (quadVelTensor (uLoc X)) := by
  rw [pkgActiveMismatch_def]
  exact activeSourceResidual_eq η (quadVelTensor (uLoc X)) (cleanSourceTensor (Ucl X) (Rcl X))

/-- Package-level norm estimate for the active source residual. -/
theorem norm_pkg_activeSourceResidual_le (η : NormalizedCutoff)
    (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1) (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (X : Iloc) :
    ‖activeSourceResidual η (quadVelTensor (uLoc X)) (cleanSourceTensor (Ucl X) (Rcl X))‖ ≤
      rieszBoundConst * ‖pkgActiveMismatch η uLoc Ucl Rcl X‖ +
        ‖cutoffCommutator η (quadVelTensor (uLoc X))‖ := by
  rw [pkgActiveMismatch_def]
  exact norm_activeSourceResidual_le η (quadVelTensor (uLoc X))
    (cleanSourceTensor (Ucl X) (Rcl X))

/-- Common-gauge infimum bound on the quotient active source residual in terms of the active
covariance mismatch and squared annular velocity norm on the same representative `D - ζ`. -/
theorem conditional_active_source_residual_control (Γint : Submodule ℝ Iloc)
    (η : NormalizedCutoff) (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (D : Iloc) :
    sInf (Set.range fun ζ : ↥Γint ↦
      ‖activeSourceResidual η (quadVelTensor (uLoc (D - ζ.1)))
        (cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1)))‖) ≤
    sInf (Set.range fun ζ : ↥Γint ↦
      rieszBoundConst * ‖pkgActiveMismatch η uLoc Ucl Rcl (D - ζ.1)‖ +
        quadraticCommutatorConst η * ‖restrictVelAnnulus (uLoc (D - ζ.1))‖ ^ 2) := by
  refine sInf_range_mono (fun _ ↦ norm_nonneg _) fun ζ ↦ ?_
  exact (norm_pkg_activeSourceResidual_le η uLoc Ucl Rcl (D - ζ.1)).trans
    (add_le_add_right (norm_cutoffCommutator_quadVelTensor_le η (uLoc (D - ζ.1))) _)

/-- Common-gauge active-source residual control at a single representative `ζ₀ ∈ Γint` satisfying
finite-amplitude annular velocity bounds and an affine active-covariance mismatch bound. -/
theorem common_gauge_active_source_residual_control (Γint : Submodule ℝ Iloc)
    (η : NormalizedCutoff) (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (D : Iloc) {ζ₀ : Iloc} (hζ₀ : ζ₀ ∈ Γint)
    {MU CU etaAct DeltaAct : ℝ}
    (hu_amp : ‖restrictVelAnnulus (uLoc (D - ζ₀))‖ ≤ MU)
    (hu_dom : ‖restrictVelAnnulus (uLoc (D - ζ₀))‖ ≤ CU * subspaceQuotientDist Γint D)
    (hact : rieszBoundConst * ‖pkgActiveMismatch η uLoc Ucl Rcl (D - ζ₀)‖ ≤
      etaAct * subspaceQuotientDist Γint D + DeltaAct) :
    sInf (Set.range fun ζ : ↥Γint ↦
      ‖activeSourceResidual η (quadVelTensor (uLoc (D - ζ.1)))
        (cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1)))‖) ≤
      (etaAct + quadraticCommutatorConst η * MU * CU) *
        subspaceQuotientDist Γint D + DeltaAct := by
  have hnonneg : ∀ ζ : ↥Γint,
      0 ≤ rieszBoundConst * ‖pkgActiveMismatch η uLoc Ucl Rcl (D - ζ.1)‖ +
        quadraticCommutatorConst η * ‖restrictVelAnnulus (uLoc (D - ζ.1))‖ ^ 2 := fun _ ↦
    add_nonneg (mul_nonneg rieszBoundConst_nonneg (norm_nonneg _))
      (mul_nonneg (quadraticCommutatorConst_nonneg η) (sq_nonneg _))
  have hu_sq : quadraticCommutatorConst η * ‖restrictVelAnnulus (uLoc (D - ζ₀))‖ ^ 2 ≤
      quadraticCommutatorConst η * MU * CU * subspaceQuotientDist Γint D := by
    have h1 := sq_le_mul_of_nonneg_of_le (norm_nonneg _) hu_amp hu_dom
    calc quadraticCommutatorConst η * ‖restrictVelAnnulus (uLoc (D - ζ₀))‖ ^ 2
        ≤ quadraticCommutatorConst η * (MU * CU * subspaceQuotientDist Γint D) :=
          mul_le_mul_of_nonneg_left h1 (quadraticCommutatorConst_nonneg η)
      _ = quadraticCommutatorConst η * MU * CU * subspaceQuotientDist Γint D := by ring
  have hrep := (conditional_active_source_residual_control Γint η uLoc Ucl Rcl D).trans
    (sInf_range_le hnonneg ⟨ζ₀, hζ₀⟩)
  change _ ≤ rieszBoundConst * ‖pkgActiveMismatch η uLoc Ucl Rcl (D - ζ₀)‖ +
    quadraticCommutatorConst η * ‖restrictVelAnnulus (uLoc (D - ζ₀))‖ ^ 2 at hrep
  linarith

end ActiveSourceComponent

/-! ### 3. Clean Projection Residual as a Pressure-Source Tail -/

section CleanProjectionComponent

variable {Iloc : Type*} [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]
variable (Γint : Submodule ℝ Iloc) (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
  (Ucl : Iloc →ₗ[ℝ] VelSpaceB1) (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace)

/-- Quotient clean pressure-projection residual
$d_{\mathrm{proj},q}(D) = \inf_{\zeta \in \Gamma_\Lambda^{\mathrm{int}}}
\|E_{\mathrm{proj},N}^{\mathrm{cl}}(D - \zeta)\|_{Y_{\mathrm{prs}}}$. -/
def cleanProjQuotientDist (D : Iloc) : ℝ :=
  sInf (Set.range fun ζ : ↥Γint ↦
    ‖cleanProjResidual Pcl (cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1)))‖)

/-- Unfolding identity for `cleanProjQuotientDist`. -/
theorem cleanProjQuotientDist_def (D : Iloc) :
    cleanProjQuotientDist Γint Pcl Ucl Rcl D =
      sInf (Set.range fun ζ : ↥Γint ↦
        ‖cleanProjResidual Pcl (cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1)))‖) := by rfl

/-- Nonnegativity of `cleanProjQuotientDist`. -/
theorem cleanProjQuotientDist_nonneg (D : Iloc) :
    0 ≤ cleanProjQuotientDist Γint Pcl Ucl Rcl D := by
  rw [cleanProjQuotientDist_def]; exact sInf_range_nonneg fun _ ↦ norm_nonneg _

/-- Membership-indexed upper bound on `cleanProjQuotientDist` for `ζ ∈ Γint`. -/
theorem cleanProjQuotientDist_le_of_mem (D : Iloc) {ζ : Iloc} (hζ : ζ ∈ Γint) :
    cleanProjQuotientDist Γint Pcl Ucl Rcl D ≤
      ‖cleanProjResidual Pcl (cleanSourceTensor (Ucl (D - ζ)) (Rcl (D - ζ)))‖ := by
  rw [cleanProjQuotientDist_def]; exact sInf_range_le (fun _ ↦ norm_nonneg _) ⟨ζ, hζ⟩

/-- Quotient clean projection-tail bound in terms of the quotient clean Riesz pressure norm. -/
theorem quotient_projection_tail_bound (D : Iloc) :
    cleanProjQuotientDist Γint Pcl Ucl Rcl D ≤
      (1 + ‖Pcl‖) * sInf (Set.range fun ζ : ↥Γint ↦
        ‖rieszPressureCLM (cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1)))‖) := by
  rw [cleanProjQuotientDist_def]
  exact sInf_range_le_mul_sInf_range (fun _ ↦ norm_nonneg _)
    (add_nonneg zero_le_one (norm_nonneg Pcl))
    (fun ζ ↦ norm_cleanProjResidual_le Pcl (cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1))))

/-- Calderón-Zygmund quotient clean projection-tail bound in terms of the quotient $L^{3/2}$ norm
of the clean source tensor. -/
theorem quotient_projection_tail_bound_source (D : Iloc) :
    cleanProjQuotientDist Γint Pcl Ucl Rcl D ≤
      (1 + ‖Pcl‖) * rieszBoundConst * sInf (Set.range fun ζ : ↥Γint ↦
        ‖cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1))‖) := by
  rw [cleanProjQuotientDist_def]
  exact sInf_range_le_mul_sInf_range (fun _ ↦ norm_nonneg _)
    (mul_nonneg (add_nonneg zero_le_one (norm_nonneg Pcl)) rieszBoundConst_nonneg)
    (fun ζ ↦ norm_cleanProjResidual_le_source Pcl
      (cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1))))

end CleanProjectionComponent

/-! ### 4. Harmonic Gauge Residual as a Pressure-Source Component -/

section HarmonicResidualComponent

variable {Iloc : Type*} [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]
variable {Yharm : Type*} [NormedAddCommGroup Yharm] [NormedSpace ℝ Yharm]
variable (Γint : Submodule ℝ Iloc) (Jharm : Yharm →L[ℝ] PressureObsSpace)
  (Piharm : Yharm →L[ℝ] Yharm) (pharm : Iloc →ₗ[ℝ] Yharm)

/-- Quotient harmonic gauge residual
$d_{\mathrm{harm},q}(D) = \inf_{\zeta \in \Gamma_\Lambda^{\mathrm{int}}}
\|E_{\mathrm{harm}}(D - \zeta)\|_{Y_{\mathrm{prs}}}$. -/
def harmQuotientDist (D : Iloc) : ℝ :=
  sInf (Set.range fun ζ : ↥Γint ↦ ‖harmResidualObs Jharm Piharm (pharm (D - ζ.1))‖)

/-- Unfolding identity for `harmQuotientDist`. -/
theorem harmQuotientDist_def (D : Iloc) :
    harmQuotientDist Γint Jharm Piharm pharm D =
      sInf (Set.range fun ζ : ↥Γint ↦ ‖harmResidualObs Jharm Piharm (pharm (D - ζ.1))‖) := by rfl

/-- Nonnegativity of `harmQuotientDist`. -/
theorem harmQuotientDist_nonneg (D : Iloc) :
    0 ≤ harmQuotientDist Γint Jharm Piharm pharm D := by
  rw [harmQuotientDist_def]; exact sInf_range_nonneg fun _ ↦ norm_nonneg _

/-- Membership-indexed upper bound on `harmQuotientDist` for `ζ ∈ Γint`. -/
theorem harmQuotientDist_le_of_mem (D : Iloc) {ζ : Iloc} (hζ : ζ ∈ Γint) :
    harmQuotientDist Γint Jharm Piharm pharm D ≤
      ‖harmResidualObs Jharm Piharm (pharm (D - ζ))‖ := by
  rw [harmQuotientDist_def]; exact sInf_range_le (fun _ ↦ norm_nonneg _) ⟨ζ, hζ⟩

/-- Quotient harmonic-tail bound in terms of `retainedHarmonicTail Piharm (pharm (D - ζ))`. -/
theorem quotient_harmonic_tail_bound (D : Iloc) :
    harmQuotientDist Γint Jharm Piharm pharm D ≤
      ‖Jharm‖ * sInf (Set.range fun ζ : ↥Γint ↦
        ‖retainedHarmonicTail Piharm (pharm (D - ζ.1))‖) := by
  rw [harmQuotientDist_def]
  refine sInf_range_le_mul_sInf_range (fun _ ↦ norm_nonneg _) (norm_nonneg Jharm) fun ζ ↦ ?_
  rw [retainedHarmonicTail_def]
  exact norm_harmResidualObs_le Jharm Piharm (pharm (D - ζ.1))

/-- Quotient harmonic-tail bound in terms of the unprojected harmonic pressure `pharm (D - ζ)`. -/
theorem quotient_harmonic_tail_bound_source (D : Iloc) :
    harmQuotientDist Γint Jharm Piharm pharm D ≤
      ‖Jharm‖ * (1 + ‖Piharm‖) * sInf (Set.range fun ζ : ↥Γint ↦ ‖pharm (D - ζ.1)‖) := by
  rw [harmQuotientDist_def]
  exact sInf_range_le_mul_sInf_range (fun _ ↦ norm_nonneg _)
    (mul_nonneg (norm_nonneg Jharm) (add_nonneg zero_le_one (norm_nonneg Piharm)))
    (fun ζ ↦ norm_harmResidualObs_le_source Jharm Piharm (pharm (D - ζ.1)))

end HarmonicResidualComponent

/-! ### 5. Assembled Intrinsic Pressure-Source Component Budget -/

section AssembledBudget

variable {Iloc : Type*} [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]
variable {Yharm : Type*} [NormedAddCommGroup Yharm] [NormedSpace ℝ Yharm]
variable (Γint : Submodule ℝ Iloc) (η : NormalizedCutoff)
  (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace) (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
  (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (Jharm : Yharm →L[ℝ] PressureObsSpace)
  (Piharm : Yharm →L[ℝ] Yharm) (pharm : Iloc →ₗ[ℝ] Yharm)

/-- Intrinsic quotient pressure-source residual
$\mathsf{Err}_{\mathrm{src,int}}^{\mathrm{prs}}(\mathcal{D}) =
\inf_{\zeta \in \Gamma_\Lambda^{\mathrm{int}}}
\|\mathfrak{P}_{\mathrm{src}}(\mathcal{D} - \zeta)\|_{Y_{\mathrm{prs}}}$. -/
def intrinsicPressureErr (D : Iloc) : ℝ :=
  sInf (Set.range fun ζ : ↥Γint ↦
    concretePressureErr η Pcl (quadVelTensor (uLoc (D - ζ.1)))
      (cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1)))
      (Jharm (retainedHarmonicTail Piharm (pharm (D - ζ.1)))))

/-- Unfolding identity for `intrinsicPressureErr`. -/
theorem intrinsicPressureErr_def (D : Iloc) :
    intrinsicPressureErr Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D =
      sInf (Set.range fun ζ : ↥Γint ↦
        concretePressureErr η Pcl (quadVelTensor (uLoc (D - ζ.1)))
          (cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1)))
          (Jharm (retainedHarmonicTail Piharm (pharm (D - ζ.1))))) := by rfl

/-- Nonnegativity of `intrinsicPressureErr`. -/
theorem intrinsicPressureErr_nonneg (D : Iloc) :
    0 ≤ intrinsicPressureErr Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D := by
  rw [intrinsicPressureErr_def]
  exact sInf_range_nonneg fun _ ↦ concretePressureErr_nonneg _ _ _ _ _

/-- Membership-indexed upper bound on `intrinsicPressureErr` for `ζ ∈ Γint`. -/
theorem intrinsicPressureErr_le_of_mem (D : Iloc) {ζ : Iloc} (hζ : ζ ∈ Γint) :
    intrinsicPressureErr Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D ≤
      concretePressureErr η Pcl (quadVelTensor (uLoc (D - ζ)))
        (cleanSourceTensor (Ucl (D - ζ)) (Rcl (D - ζ)))
        (Jharm (retainedHarmonicTail Piharm (pharm (D - ζ)))) := by
  rw [intrinsicPressureErr_def]
  exact sInf_range_le (fun _ ↦ concretePressureErr_nonneg _ _ _ _ _) ⟨ζ, hζ⟩

/-- Common-gauge intrinsic component budget
$\mathfrak{B}_{\mathrm{src,int}}^{\mathrm{prs}}(\mathcal{D})$, defined as the common-gauge
infimum over $\zeta \in \Gamma_\Lambda^{\mathrm{int}}$ of the sum of the four pressure-source
component norms on $\mathcal{D} - \zeta$. -/
def commonGaugeComponentBudget (D : Iloc) : ℝ :=
  sInf (Set.range fun ζ : ↥Γint ↦
    ‖cutoffCommutator η (quadVelTensor (uLoc (D - ζ.1)))‖ +
    ‖activeSourceResidual η (quadVelTensor (uLoc (D - ζ.1)))
      (cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1)))‖ +
    ‖cleanProjResidual Pcl (cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1)))‖ +
    ‖harmResidualObs Jharm Piharm (pharm (D - ζ.1))‖)

/-- Unfolding identity for `commonGaugeComponentBudget`. -/
theorem commonGaugeComponentBudget_def (D : Iloc) :
    commonGaugeComponentBudget Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D =
      sInf (Set.range fun ζ : ↥Γint ↦
        ‖cutoffCommutator η (quadVelTensor (uLoc (D - ζ.1)))‖ +
        ‖activeSourceResidual η (quadVelTensor (uLoc (D - ζ.1)))
          (cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1)))‖ +
        ‖cleanProjResidual Pcl (cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1)))‖ +
        ‖harmResidualObs Jharm Piharm (pharm (D - ζ.1))‖) := by rfl

/-- Nonnegativity of `commonGaugeComponentBudget`. -/
theorem commonGaugeComponentBudget_nonneg (D : Iloc) :
    0 ≤ commonGaugeComponentBudget Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D := by
  rw [commonGaugeComponentBudget_def]
  exact sInf_range_nonneg fun _ ↦
    add4_nonneg (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)

/-- Membership-indexed upper bound on `commonGaugeComponentBudget` for `ζ ∈ Γint`. -/
theorem commonGaugeComponentBudget_le_of_mem (D : Iloc) {ζ : Iloc} (hζ : ζ ∈ Γint) :
    commonGaugeComponentBudget Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D ≤
      ‖cutoffCommutator η (quadVelTensor (uLoc (D - ζ)))‖ +
      ‖activeSourceResidual η (quadVelTensor (uLoc (D - ζ)))
        (cleanSourceTensor (Ucl (D - ζ)) (Rcl (D - ζ)))‖ +
      ‖cleanProjResidual Pcl (cleanSourceTensor (Ucl (D - ζ)) (Rcl (D - ζ)))‖ +
      ‖harmResidualObs Jharm Piharm (pharm (D - ζ))‖ := by
  rw [commonGaugeComponentBudget_def]
  exact sInf_range_le
    (fun _ ↦ add4_nonneg (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _))
    ⟨ζ, hζ⟩

/-- Resolved intrinsic source-size budget $\mathfrak{S}_{\mathrm{src,int}}^{\mathrm{prs}}(D)$
measuring the clean source through `‖rieszPressureCLM (cleanSourceTensor ...)‖`. -/
def resolvedSourceSizeBudget (D : Iloc) : ℝ :=
  sInf (Set.range fun ζ : ↥Γint ↦
    2 * quadraticCommutatorConst η * ‖restrictVelAnnulus (uLoc (D - ζ.1))‖ ^ 2 +
    rieszBoundConst * ‖pkgActiveMismatch η uLoc Ucl Rcl (D - ζ.1)‖ +
    (1 + ‖Pcl‖) * ‖rieszPressureCLM (cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1)))‖ +
    ‖Jharm‖ * ‖retainedHarmonicTail Piharm (pharm (D - ζ.1))‖)

/-- Unfolding identity for `resolvedSourceSizeBudget`. -/
theorem resolvedSourceSizeBudget_def (D : Iloc) :
    resolvedSourceSizeBudget Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D =
      sInf (Set.range fun ζ : ↥Γint ↦
        2 * quadraticCommutatorConst η * ‖restrictVelAnnulus (uLoc (D - ζ.1))‖ ^ 2 +
        rieszBoundConst * ‖pkgActiveMismatch η uLoc Ucl Rcl (D - ζ.1)‖ +
        (1 + ‖Pcl‖) * ‖rieszPressureCLM (cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1)))‖ +
        ‖Jharm‖ * ‖retainedHarmonicTail Piharm (pharm (D - ζ.1))‖) := by rfl

private lemma resolvedSourceSizeIntegrand_nonneg (X : Iloc) :
    0 ≤ 2 * quadraticCommutatorConst η * ‖restrictVelAnnulus (uLoc X)‖ ^ 2 +
      rieszBoundConst * ‖pkgActiveMismatch η uLoc Ucl Rcl X‖ +
      (1 + ‖Pcl‖) * ‖rieszPressureCLM (cleanSourceTensor (Ucl X) (Rcl X))‖ +
      ‖Jharm‖ * ‖retainedHarmonicTail Piharm (pharm X)‖ :=
  add4_nonneg
    (mul_nonneg (mul_nonneg zero_le_two (quadraticCommutatorConst_nonneg η)) (sq_nonneg _))
    (mul_nonneg rieszBoundConst_nonneg (norm_nonneg _))
    (mul_nonneg (add_nonneg zero_le_one (norm_nonneg Pcl)) (norm_nonneg _))
    (mul_nonneg (norm_nonneg Jharm) (norm_nonneg _))

/-- Nonnegativity of `resolvedSourceSizeBudget`. -/
theorem resolvedSourceSizeBudget_nonneg (D : Iloc) :
    0 ≤ resolvedSourceSizeBudget Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D := by
  rw [resolvedSourceSizeBudget_def]
  exact sInf_range_nonneg fun ζ ↦
    resolvedSourceSizeIntegrand_nonneg η Pcl uLoc Ucl Rcl Jharm Piharm pharm (D - ζ.1)

/-- Membership-indexed upper bound on `resolvedSourceSizeBudget` for `ζ ∈ Γint`. -/
theorem resolvedSourceSizeBudget_le_of_mem (D : Iloc) {ζ : Iloc} (hζ : ζ ∈ Γint) :
    resolvedSourceSizeBudget Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D ≤
      2 * quadraticCommutatorConst η * ‖restrictVelAnnulus (uLoc (D - ζ))‖ ^ 2 +
      rieszBoundConst * ‖pkgActiveMismatch η uLoc Ucl Rcl (D - ζ)‖ +
      (1 + ‖Pcl‖) * ‖rieszPressureCLM (cleanSourceTensor (Ucl (D - ζ)) (Rcl (D - ζ)))‖ +
      ‖Jharm‖ * ‖retainedHarmonicTail Piharm (pharm (D - ζ))‖ := by
  rw [resolvedSourceSizeBudget_def]
  exact sInf_range_le
    (fun ξ ↦ resolvedSourceSizeIntegrand_nonneg η Pcl uLoc Ucl Rcl Jharm Piharm pharm (D - ξ.1))
    ⟨ζ, hζ⟩

/-- Calderón-Zygmund resolved intrinsic source-size budget measuring the clean source directly in
`SourceTensorSpace` with factor `(1 + ‖Pcl‖) * rieszBoundConst`. -/
def resolvedSourceSizeBudgetCZ (D : Iloc) : ℝ :=
  sInf (Set.range fun ζ : ↥Γint ↦
    2 * quadraticCommutatorConst η * ‖restrictVelAnnulus (uLoc (D - ζ.1))‖ ^ 2 +
    rieszBoundConst * ‖pkgActiveMismatch η uLoc Ucl Rcl (D - ζ.1)‖ +
    (1 + ‖Pcl‖) * rieszBoundConst * ‖cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1))‖ +
    ‖Jharm‖ * ‖retainedHarmonicTail Piharm (pharm (D - ζ.1))‖)

/-- Unfolding identity for `resolvedSourceSizeBudgetCZ`. -/
theorem resolvedSourceSizeBudgetCZ_def (D : Iloc) :
    resolvedSourceSizeBudgetCZ Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D =
      sInf (Set.range fun ζ : ↥Γint ↦
        2 * quadraticCommutatorConst η * ‖restrictVelAnnulus (uLoc (D - ζ.1))‖ ^ 2 +
        rieszBoundConst * ‖pkgActiveMismatch η uLoc Ucl Rcl (D - ζ.1)‖ +
        (1 + ‖Pcl‖) * rieszBoundConst * ‖cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1))‖ +
        ‖Jharm‖ * ‖retainedHarmonicTail Piharm (pharm (D - ζ.1))‖) := by rfl

private lemma resolvedSourceSizeCZIntegrand_nonneg (X : Iloc) :
    0 ≤ 2 * quadraticCommutatorConst η * ‖restrictVelAnnulus (uLoc X)‖ ^ 2 +
      rieszBoundConst * ‖pkgActiveMismatch η uLoc Ucl Rcl X‖ +
      (1 + ‖Pcl‖) * rieszBoundConst * ‖cleanSourceTensor (Ucl X) (Rcl X)‖ +
      ‖Jharm‖ * ‖retainedHarmonicTail Piharm (pharm X)‖ :=
  add4_nonneg
    (mul_nonneg (mul_nonneg zero_le_two (quadraticCommutatorConst_nonneg η)) (sq_nonneg _))
    (mul_nonneg rieszBoundConst_nonneg (norm_nonneg _))
    (mul_nonneg (mul_nonneg (add_nonneg zero_le_one (norm_nonneg Pcl)) rieszBoundConst_nonneg)
      (norm_nonneg _))
    (mul_nonneg (norm_nonneg Jharm) (norm_nonneg _))

/-- Nonnegativity of `resolvedSourceSizeBudgetCZ`. -/
theorem resolvedSourceSizeBudgetCZ_nonneg (D : Iloc) :
    0 ≤ resolvedSourceSizeBudgetCZ Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D := by
  rw [resolvedSourceSizeBudgetCZ_def]
  exact sInf_range_nonneg fun ζ ↦
    resolvedSourceSizeCZIntegrand_nonneg η Pcl uLoc Ucl Rcl Jharm Piharm pharm (D - ζ.1)

/-- Membership-indexed upper bound on `resolvedSourceSizeBudgetCZ` for `ζ ∈ Γint`. -/
theorem resolvedSourceSizeBudgetCZ_le_of_mem (D : Iloc) {ζ : Iloc} (hζ : ζ ∈ Γint) :
    resolvedSourceSizeBudgetCZ Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D ≤
      2 * quadraticCommutatorConst η * ‖restrictVelAnnulus (uLoc (D - ζ))‖ ^ 2 +
      rieszBoundConst * ‖pkgActiveMismatch η uLoc Ucl Rcl (D - ζ)‖ +
      (1 + ‖Pcl‖) * rieszBoundConst * ‖cleanSourceTensor (Ucl (D - ζ)) (Rcl (D - ζ))‖ +
      ‖Jharm‖ * ‖retainedHarmonicTail Piharm (pharm (D - ζ))‖ := by
  rw [resolvedSourceSizeBudgetCZ_def]
  exact sInf_range_le
    (fun ξ ↦ resolvedSourceSizeCZIntegrand_nonneg η Pcl uLoc Ucl Rcl Jharm Piharm pharm (D - ξ.1))
    ⟨ζ, hζ⟩

/-- Dominance `resolvedSourceSizeBudget ≤ resolvedSourceSizeBudgetCZ` via the $L^{3/2}$
Calderón-Zygmund operator bound on `rieszPressureCLM`. -/
theorem resolvedSourceSizeBudget_le_cz (D : Iloc) :
    resolvedSourceSizeBudget Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D ≤
      resolvedSourceSizeBudgetCZ Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D := by
  refine (resolvedSourceSizeBudget_def Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D).trans_le <|
    (sInf_range_mono
      (fun ζ ↦ resolvedSourceSizeIntegrand_nonneg η Pcl uLoc Ucl Rcl Jharm Piharm pharm (D - ζ.1))
      fun ζ ↦ ?_).trans_eq
      (resolvedSourceSizeBudgetCZ_def Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D).symm
  have hcz := mul_le_mul_of_nonneg_left
    (norm_rieszPressureCLM_apply_le (cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1))))
    (add_nonneg zero_le_one (norm_nonneg Pcl))
  linarith

/-- Intrinsic pressure-source component budget: `intrinsicPressureErr` is bounded by
`commonGaugeComponentBudget`, which is in turn bounded by `resolvedSourceSizeBudget`. -/
theorem intrinsic_pressure_source_component_budget (D : Iloc) :
    intrinsicPressureErr Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D ≤
      commonGaugeComponentBudget Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D ∧
    commonGaugeComponentBudget Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D ≤
      resolvedSourceSizeBudget Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D := by
  constructor
  · refine (intrinsicPressureErr_def Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D).trans_le <|
      (sInf_range_mono (fun _ ↦ concretePressureErr_nonneg _ _ _ _ _) fun ζ ↦ ?_).trans_eq
        (commonGaugeComponentBudget_def Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D).symm
    have hsum := concretePressureErr_le_sum η Pcl (quadVelTensor (uLoc (D - ζ.1)))
      (cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1)))
      (Jharm (retainedHarmonicTail Piharm (pharm (D - ζ.1))))
    have hharm : harmResidualDirect (Jharm (retainedHarmonicTail Piharm (pharm (D - ζ.1)))) =
        harmResidualObs Jharm Piharm (pharm (D - ζ.1)) := by
      rw [harmResidualDirect_def, harmResidualObs_def]
    rwa [hharm] at hsum
  · refine (commonGaugeComponentBudget_def Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm
        D).trans_le <|
      (sInf_range_mono
        (fun _ ↦ add4_nonneg (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _))
        fun ζ ↦ ?_).trans_eq
        (resolvedSourceSizeBudget_def Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D).symm
    have hcomm := norm_cutoffCommutator_quadVelTensor_le η (uLoc (D - ζ.1))
    have hact := norm_pkg_activeSourceResidual_le η uLoc Ucl Rcl (D - ζ.1)
    have hproj := norm_cleanProjResidual_le Pcl
      (cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1)))
    have hharm : ‖harmResidualObs Jharm Piharm (pharm (D - ζ.1))‖ ≤
        ‖Jharm‖ * ‖retainedHarmonicTail Piharm (pharm (D - ζ.1))‖ := by
      rw [retainedHarmonicTail_def]; exact norm_harmResidualObs_le Jharm Piharm (pharm (D - ζ.1))
    linarith

/-- Calderón-Zygmund source-norm version of the intrinsic pressure-source component budget. -/
theorem intrinsic_pressure_source_component_budget_cz (D : Iloc) :
    commonGaugeComponentBudget Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D ≤
      resolvedSourceSizeBudgetCZ Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D :=
  (intrinsic_pressure_source_component_budget Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm
    D).2.trans (resolvedSourceSizeBudget_le_cz Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D)

/-- Direct bound `intrinsicPressureErr ≤ resolvedSourceSizeBudget`. -/
theorem intrinsicPressureErr_le_resolvedSourceSizeBudget (D : Iloc) :
    intrinsicPressureErr Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D ≤
      resolvedSourceSizeBudget Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D := by
  have h := intrinsic_pressure_source_component_budget Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm
    D
  exact h.1.trans h.2

/-- Direct bound `intrinsicPressureErr ≤ resolvedSourceSizeBudgetCZ`. -/
theorem intrinsicPressureErr_le_resolvedSourceSizeBudgetCZ (D : Iloc) :
    intrinsicPressureErr Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D ≤
      resolvedSourceSizeBudgetCZ Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D :=
  (intrinsicPressureErr_le_resolvedSourceSizeBudget Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm
    D).trans (resolvedSourceSizeBudget_le_cz Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D)

/-- Intrinsic source-size budget compatibility: affine control of `resolvedSourceSizeBudget` by
`subspaceQuotientDist Γint D` with nonnegative constants `etaSrc` and `DeltaSrc`. -/
structure IsIntrinsicSourceSizeCompat (etaSrc DeltaSrc : ℝ) : Prop where
  /-- Nonnegativity of the linear slope `etaSrc`. -/
  etaSrc_nonneg : 0 ≤ etaSrc
  /-- Nonnegativity of the additive slack `DeltaSrc`. -/
  DeltaSrc_nonneg : 0 ≤ DeltaSrc
  /-- Uniform affine bound on `resolvedSourceSizeBudget` across `Iloc`. -/
  budget_le : ∀ D : Iloc,
    resolvedSourceSizeBudget Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D ≤
      etaSrc * subspaceQuotientDist Γint D + DeltaSrc

end AssembledBudget

section ConditionalControl

variable {Iloc : Type*} [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]
variable {Yharm : Type*} [NormedAddCommGroup Yharm] [NormedSpace ℝ Yharm]

/-- Conditional intrinsic pressure-source control: under `IsIntrinsicSourceSizeCompat`, the
intrinsic quotient pressure-source residual is controlled by
`etaSrc * subspaceQuotientDist Γint D + DeltaSrc`. -/
theorem conditional_intrinsic_pressure_source_control
    {Γint : Submodule ℝ Iloc} {η : NormalizedCutoff}
    {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm} {etaSrc DeltaSrc : ℝ}
    (hcompat : IsIntrinsicSourceSizeCompat Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm
      etaSrc DeltaSrc)
    (D : Iloc) :
    intrinsicPressureErr Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D ≤
      etaSrc * subspaceQuotientDist Γint D + DeltaSrc :=
  (intrinsicPressureErr_le_resolvedSourceSizeBudget Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm
    D).trans (hcompat.budget_le D)

end ConditionalControl

/-! ### 6. Same-Gauge Compatibility Criterion -/

section SameGaugeCriterion

variable {Iloc : Type*} [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]
variable {Yharm : Type*} [NormedAddCommGroup Yharm] [NormedSpace ℝ Yharm]

/-- Same-gauge component compatibility criterion requiring, for every `D : Iloc`, a single common
gauge representative `ζ ∈ Γint` on which the annular velocity satisfies finite-amplitude and
quotient-distance bounds while the active covariance, clean projection, and harmonic tail entries
satisfy affine bounds in `subspaceQuotientDist Γint D`. -/
structure IsSameGaugeComponentCompat (Γint : Submodule ℝ Iloc) (η : NormalizedCutoff)
    (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace) (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (Jharm : Yharm →L[ℝ] PressureObsSpace)
    (Piharm : Yharm →L[ℝ] Yharm) (pharm : Iloc →ₗ[ℝ] Yharm)
    (MU CU etaAct etaProj etaHarm DeltaAct DeltaProj DeltaHarm : ℝ) : Prop where
  /-- Nonnegativity of the annular velocity domination constant `CU`. -/
  CU_nonneg : 0 ≤ CU
  /-- Nonnegativity of the active-covariance slope `etaAct`. -/
  etaAct_nonneg : 0 ≤ etaAct
  /-- Nonnegativity of the clean-projection slope `etaProj`. -/
  etaProj_nonneg : 0 ≤ etaProj
  /-- Nonnegativity of the harmonic-tail slope `etaHarm`. -/
  etaHarm_nonneg : 0 ≤ etaHarm
  /-- Nonnegativity of the active-covariance slack `DeltaAct`. -/
  DeltaAct_nonneg : 0 ≤ DeltaAct
  /-- Nonnegativity of the clean-projection slack `DeltaProj`. -/
  DeltaProj_nonneg : 0 ≤ DeltaProj
  /-- Nonnegativity of the harmonic-tail slack `DeltaHarm`. -/
  DeltaHarm_nonneg : 0 ≤ DeltaHarm
  /-- Existence of a common gauge representative `ζ : ↥Γint` satisfying all five component bounds
  on `D - ζ.1`. -/
  exists_rep : ∀ D : Iloc, ∃ ζ : ↥Γint,
    ‖restrictVelAnnulus (uLoc (D - ζ.1))‖ ≤ MU ∧
    ‖restrictVelAnnulus (uLoc (D - ζ.1))‖ ≤ CU * subspaceQuotientDist Γint D ∧
    rieszBoundConst * ‖pkgActiveMismatch η uLoc Ucl Rcl (D - ζ.1)‖ ≤
      etaAct * subspaceQuotientDist Γint D + DeltaAct ∧
    (1 + ‖Pcl‖) * ‖rieszPressureCLM (cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1)))‖ ≤
      etaProj * subspaceQuotientDist Γint D + DeltaProj ∧
    ‖Jharm‖ * ‖retainedHarmonicTail Piharm (pharm (D - ζ.1))‖ ≤
      etaHarm * subspaceQuotientDist Γint D + DeltaHarm

/-- Nonnegativity `0 ≤ MU` deduced automatically from `IsSameGaugeComponentCompat` at `D = 0`. -/
theorem IsSameGaugeComponentCompat.MU_nonneg
    {Γint : Submodule ℝ Iloc} {η : NormalizedCutoff}
    {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm}
    {MU CU etaAct etaProj etaHarm DeltaAct DeltaProj DeltaHarm : ℝ}
    (h : IsSameGaugeComponentCompat Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm
      MU CU etaAct etaProj etaHarm DeltaAct DeltaProj DeltaHarm) :
    0 ≤ MU := by
  obtain ⟨ζ, hMU, _⟩ := h.exists_rep 0
  exact (norm_nonneg _).trans hMU

/-- Whenever `subspaceQuotientDist Γint D₀ > 0` for at least one `D₀ : Iloc`, `0 ≤ CU` follows
automatically from the annular velocity quotient bound in `exists_rep`. -/
theorem IsSameGaugeComponentCompat.of_exists_pos_dist
    {Γint : Submodule ℝ Iloc} {η : NormalizedCutoff}
    {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm}
    {MU CU etaAct etaProj etaHarm DeltaAct DeltaProj DeltaHarm : ℝ}
    (hpos_dist : ∃ D₀ : Iloc, 0 < subspaceQuotientDist Γint D₀)
    (hetaAct : 0 ≤ etaAct) (hetaProj : 0 ≤ etaProj) (hetaHarm : 0 ≤ etaHarm)
    (hDeltaAct : 0 ≤ DeltaAct) (hDeltaProj : 0 ≤ DeltaProj) (hDeltaHarm : 0 ≤ DeltaHarm)
    (hrep : ∀ D : Iloc, ∃ ζ : ↥Γint,
      ‖restrictVelAnnulus (uLoc (D - ζ.1))‖ ≤ MU ∧
      ‖restrictVelAnnulus (uLoc (D - ζ.1))‖ ≤ CU * subspaceQuotientDist Γint D ∧
      rieszBoundConst * ‖pkgActiveMismatch η uLoc Ucl Rcl (D - ζ.1)‖ ≤
        etaAct * subspaceQuotientDist Γint D + DeltaAct ∧
      (1 + ‖Pcl‖) * ‖rieszPressureCLM (cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1)))‖ ≤
        etaProj * subspaceQuotientDist Γint D + DeltaProj ∧
      ‖Jharm‖ * ‖retainedHarmonicTail Piharm (pharm (D - ζ.1))‖ ≤
        etaHarm * subspaceQuotientDist Γint D + DeltaHarm) :
    IsSameGaugeComponentCompat Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm
      MU CU etaAct etaProj etaHarm DeltaAct DeltaProj DeltaHarm := by
  obtain ⟨D₀, hpos⟩ := hpos_dist
  obtain ⟨ζ, _, hdom, _⟩ := hrep D₀
  exact ⟨nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hdom) hpos,
    hetaAct, hetaProj, hetaHarm, hDeltaAct, hDeltaProj, hDeltaHarm, hrep⟩

/-- Finite-amplitude same-gauge commutator compatibility: on any representative `D - ζ` satisfying
the two annular velocity bounds with constants `MU` and `CU`, the doubled commutator source-size
term is linearly bounded by `2 * quadraticCommutatorConst η * MU * CU * subspaceQuotientDist`. -/
theorem finite_amplitude_same_gauge_commutator_compatibility (Γint : Submodule ℝ Iloc)
    (η : NormalizedCutoff) (uLoc : Iloc →ₗ[ℝ] VelSpaceB1) (D ζ : Iloc) {MU CU : ℝ}
    (hu_amp : ‖restrictVelAnnulus (uLoc (D - ζ))‖ ≤ MU)
    (hu_dom : ‖restrictVelAnnulus (uLoc (D - ζ))‖ ≤ CU * subspaceQuotientDist Γint D) :
    2 * quadraticCommutatorConst η * ‖restrictVelAnnulus (uLoc (D - ζ))‖ ^ 2 ≤
      2 * quadraticCommutatorConst η * MU * CU * subspaceQuotientDist Γint D := by
  have hsq := sq_le_mul_of_nonneg_of_le (norm_nonneg _) hu_amp hu_dom
  have hc : 0 ≤ 2 * quadraticCommutatorConst η :=
    mul_nonneg zero_le_two (quadraticCommutatorConst_nonneg η)
  calc 2 * quadraticCommutatorConst η * ‖restrictVelAnnulus (uLoc (D - ζ))‖ ^ 2
      ≤ 2 * quadraticCommutatorConst η * (MU * CU * subspaceQuotientDist Γint D) :=
        mul_le_mul_of_nonneg_left hsq hc
    _ = 2 * quadraticCommutatorConst η * MU * CU * subspaceQuotientDist Γint D := by ring

/-- Same-gauge sufficient condition for `IsIntrinsicSourceSizeCompat` with explicit combined slope
`2 * quadraticCommutatorConst η * MU * CU + etaAct + etaProj + etaHarm` and combined slack
`DeltaAct + DeltaProj + DeltaHarm`. -/
theorem same_gauge_sufficient_source_size_compat
    {Γint : Submodule ℝ Iloc} {η : NormalizedCutoff}
    {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm}
    {MU CU etaAct etaProj etaHarm DeltaAct DeltaProj DeltaHarm : ℝ}
    (h : IsSameGaugeComponentCompat Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm
      MU CU etaAct etaProj etaHarm DeltaAct DeltaProj DeltaHarm) :
    IsIntrinsicSourceSizeCompat Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm
      (2 * quadraticCommutatorConst η * MU * CU + etaAct + etaProj + etaHarm)
      (DeltaAct + DeltaProj + DeltaHarm) where
  etaSrc_nonneg := add4_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (quadraticCommutatorConst_nonneg η))
      h.MU_nonneg) h.CU_nonneg)
    h.etaAct_nonneg h.etaProj_nonneg h.etaHarm_nonneg
  DeltaSrc_nonneg :=
    add_nonneg (add_nonneg h.DeltaAct_nonneg h.DeltaProj_nonneg) h.DeltaHarm_nonneg
  budget_le D := by
    obtain ⟨ζ, hu_amp, hu_dom, hact, hproj, hharm⟩ := h.exists_rep D
    have hcomm := finite_amplitude_same_gauge_commutator_compatibility Γint η uLoc D ζ.1
      hu_amp hu_dom
    have hle := resolvedSourceSizeBudget_le_of_mem Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm
      D ζ.2
    linarith

/-- Same-gauge conditional pressure-source control: under `IsSameGaugeComponentCompat`, the
intrinsic quotient pressure-source residual satisfies the assembled affine bound in
`subspaceQuotientDist Γint D`. -/
theorem same_gauge_conditional_pressure_source_control
    {Γint : Submodule ℝ Iloc} {η : NormalizedCutoff}
    {Pcl : PressureObsSpace →L[ℝ] PressureObsSpace}
    {uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1} {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace}
    {Jharm : Yharm →L[ℝ] PressureObsSpace} {Piharm : Yharm →L[ℝ] Yharm}
    {pharm : Iloc →ₗ[ℝ] Yharm}
    {MU CU etaAct etaProj etaHarm DeltaAct DeltaProj DeltaHarm : ℝ}
    (h : IsSameGaugeComponentCompat Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm
      MU CU etaAct etaProj etaHarm DeltaAct DeltaProj DeltaHarm)
    (D : Iloc) :
    intrinsicPressureErr Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D ≤
      (2 * quadraticCommutatorConst η * MU * CU + etaAct + etaProj + etaHarm) *
        subspaceQuotientDist Γint D + DeltaAct + DeltaProj + DeltaHarm := by
  have hcompat := conditional_intrinsic_pressure_source_control
    (same_gauge_sufficient_source_size_compat h) D
  linarith

end SameGaugeCriterion

/-! ### 7. Active Covariance Coordinate Convention -/

section ActiveCovarianceConvention

variable {Iloc : Type*} [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]

/-- Active covariance reconstruction residual
$\mathcal{R}_{\mathrm{cov}}^{\mathrm{act}}(D) = \eta \, u_i u_j - (U_i U_j + R_{ij})$
in `SourceTensorSpace`. -/
abbrev activeCovReconResidual (η : NormalizedCutoff) (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (D : Iloc) : SourceTensorSpace :=
  pkgActiveMismatch η uLoc Ucl Rcl D

/-- Riesz-weighted active covariance residual size
$d_{\mathrm{cov}}^{\mathrm{act}}(D; \zeta) = C_{\mathrm{Riesz}} \,
\|\mathcal{R}_{\mathrm{cov}}^{\mathrm{act}}(D - \zeta)\|_{X_{\mathrm{src}}}$
on representative `D - ζ`. -/
def activeCovWeightedDist (η : NormalizedCutoff) (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (D ζ : Iloc) : ℝ :=
  rieszBoundConst * ‖activeCovReconResidual η uLoc Ucl Rcl (D - ζ)‖

/-- Unfolding identity for `activeCovWeightedDist`. -/
theorem activeCovWeightedDist_def (η : NormalizedCutoff) (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (D ζ : Iloc) :
    activeCovWeightedDist η uLoc Ucl Rcl D ζ =
      rieszBoundConst * ‖activeCovReconResidual η uLoc Ucl Rcl (D - ζ)‖ := by rfl

/-- Nonnegativity of `activeCovWeightedDist`. -/
theorem activeCovWeightedDist_nonneg (η : NormalizedCutoff) (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (D ζ : Iloc) :
    0 ≤ activeCovWeightedDist η uLoc Ucl Rcl D ζ := by
  rw [activeCovWeightedDist_def]; exact mul_nonneg rieszBoundConst_nonneg (norm_nonneg _)

/-- Covariance-resolved coordinate convention on a gauge-shifted representative `D - ζ`:
$R_{ij}(D - \zeta) = \eta \, u_i(D - \zeta) u_j(D - \zeta) - U_i(D - \zeta) U_j(D - \zeta)$. -/
def IsCovarianceResolvedRep (η : NormalizedCutoff) (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (D ζ : Iloc) : Prop :=
  Rcl (D - ζ) = mulCutoffSource η (quadVelTensor (uLoc (D - ζ))) - quadVelTensor (Ucl (D - ζ))

/-- Defining equivalence for `IsCovarianceResolvedRep`. -/
@[simp, grind =]
theorem isCovarianceResolvedRep_iff (η : NormalizedCutoff) (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
    (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (D ζ : Iloc) :
    IsCovarianceResolvedRep η uLoc Ucl Rcl D ζ ↔
      Rcl (D - ζ) =
        mulCutoffSource η (quadVelTensor (uLoc (D - ζ))) - quadVelTensor (Ucl (D - ζ)) := by rfl

/-- Equivalence between `IsCovarianceResolvedRep` and exact vanishing of the active covariance
reconstruction residual on `D - ζ`. -/
theorem isCovarianceResolvedRep_iff_activeCovReconResidual_eq_zero (η : NormalizedCutoff)
    (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1) (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (D ζ : Iloc) :
    IsCovarianceResolvedRep η uLoc Ucl Rcl D ζ ↔
      activeCovReconResidual η uLoc Ucl Rcl (D - ζ) = 0 := by
  rw [isCovarianceResolvedRep_iff, activeCovReconResidual, pkgActiveMismatch_eq_sub]
  constructor
  · intro hR; rw [hR]; abel
  · intro h0; rw [sub_eq_zero.mp h0]; abel

/-- Vanishing of `activeCovWeightedDist` under `IsCovarianceResolvedRep`. -/
theorem activeCovWeightedDist_eq_zero_of_isCovarianceResolvedRep
    {η : NormalizedCutoff} {uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1}
    {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace} {D ζ : Iloc}
    (hres : IsCovarianceResolvedRep η uLoc Ucl Rcl D ζ) :
    activeCovWeightedDist η uLoc Ucl Rcl D ζ = 0 := by
  rw [activeCovWeightedDist_def,
    (isCovarianceResolvedRep_iff_activeCovReconResidual_eq_zero η uLoc Ucl Rcl D ζ).mp hres,
    norm_zero, mul_zero]

/-- Active covariance compatibility in the covariance-resolved finite-window model: under
`IsCovarianceResolvedRep`, the weighted active covariance mismatch vanishes and satisfies the
same-gauge active covariance bound with slope `0` and slack `0`. -/
theorem active_covariance_compat_resolved_model (Γint : Submodule ℝ Iloc)
    {η : NormalizedCutoff} {uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1}
    {Rcl : Iloc →ₗ[ℝ] SourceTensorSpace} {D ζ : Iloc}
    (hres : IsCovarianceResolvedRep η uLoc Ucl Rcl D ζ) :
    activeCovWeightedDist η uLoc Ucl Rcl D ζ = 0 ∧
      activeCovWeightedDist η uLoc Ucl Rcl D ζ ≤ 0 * subspaceQuotientDist Γint D + 0 := by
  have h0 := activeCovWeightedDist_eq_zero_of_isCovarianceResolvedRep hres
  exact ⟨h0, by simp [h0]⟩

end ActiveCovarianceConvention

/-! ### 8. Projection-Tail, Harmonic-Tail, and Combined Pressure-Tail Enhanced Geometries -/

section ProjTailGeometry

variable {Iloc : Type*} [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]
variable (Γint : Submodule ℝ Iloc) (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace)
  (Ucl : Iloc →ₗ[ℝ] VelSpaceB1) (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace)

/-- Intrinsic clean projection-tail size
$\mathcal{T}_{\mathrm{proj}}(\mathcal{D}; \zeta) =
(1 + \|P_{\mathrm{prs},N}^{\mathrm{cl}}\|) \,
\|R_i R_j(F_{\zeta,ij}^{\mathrm{cl}})\|_{Y_{\mathrm{prs}}}$ on representative `D - ζ`. -/
def projTailSize (D ζ : Iloc) : ℝ :=
  (1 + ‖Pcl‖) * ‖rieszPressureCLM (cleanSourceTensor (Ucl (D - ζ)) (Rcl (D - ζ)))‖

/-- Unfolding identity for `projTailSize`. -/
theorem projTailSize_def (D ζ : Iloc) :
    projTailSize Pcl Ucl Rcl D ζ =
      (1 + ‖Pcl‖) * ‖rieszPressureCLM (cleanSourceTensor (Ucl (D - ζ)) (Rcl (D - ζ)))‖ := by rfl

/-- Nonnegativity of `projTailSize`. -/
theorem projTailSize_nonneg (D ζ : Iloc) : 0 ≤ projTailSize Pcl Ucl Rcl D ζ := by
  rw [projTailSize_def Pcl]
  exact mul_nonneg (add_nonneg zero_le_one (norm_nonneg Pcl)) (norm_nonneg _)

@[simp, grind =]
theorem projTailSize_self (D : Iloc) : projTailSize Pcl Ucl Rcl D D = 0 := by
  rw [projTailSize_def Pcl, sub_self, Ucl.map_zero, Rcl.map_zero, cleanSourceTensor_zero,
    rieszPressureCLM.map_zero, norm_zero, mul_zero]

/-- Quotient clean projection-tail size
$\mathcal{T}_{\mathrm{proj},q}(\mathcal{D}) = \inf_{\zeta \in \Gamma_\Lambda^{\mathrm{int}}}
\mathcal{T}_{\mathrm{proj}}(\mathcal{D}; \zeta)$. -/
def projTailQuotientSize (D : Iloc) : ℝ :=
  sInf (Set.range fun ζ : ↥Γint ↦ projTailSize Pcl Ucl Rcl D ζ.1)

/-- Unfolding identity for `projTailQuotientSize`. -/
theorem projTailQuotientSize_def (D : Iloc) :
    projTailQuotientSize Γint Pcl Ucl Rcl D =
      sInf (Set.range fun ζ : ↥Γint ↦ projTailSize Pcl Ucl Rcl D ζ.1) := by rfl

/-- Nonnegativity of `projTailQuotientSize`. -/
theorem projTailQuotientSize_nonneg (D : Iloc) : 0 ≤ projTailQuotientSize Γint Pcl Ucl Rcl D := by
  rw [projTailQuotientSize_def Γint]
  exact sInf_range_nonneg fun ζ ↦ projTailSize_nonneg Pcl Ucl Rcl D ζ.1

/-- Membership-indexed upper bound on `projTailQuotientSize` for `ζ ∈ Γint`. -/
theorem projTailQuotientSize_le_of_mem (D : Iloc) {ζ : Iloc} (hζ : ζ ∈ Γint) :
    projTailQuotientSize Γint Pcl Ucl Rcl D ≤ projTailSize Pcl Ucl Rcl D ζ := by
  rw [projTailQuotientSize_def Γint]
  exact sInf_range_le (fun ξ ↦ projTailSize_nonneg Pcl Ucl Rcl D ξ.1) ⟨ζ, hζ⟩

/-- Dominance `cleanProjQuotientDist ≤ projTailQuotientSize`. -/
theorem cleanProjQuotientDist_le_projTailQuotientSize (D : Iloc) :
    cleanProjQuotientDist Γint Pcl Ucl Rcl D ≤ projTailQuotientSize Γint Pcl Ucl Rcl D := by
  refine (cleanProjQuotientDist_def Γint Pcl Ucl Rcl D).trans_le <|
    (sInf_range_mono (fun _ ↦ norm_nonneg _) fun ζ ↦ ?_).trans_eq
      (projTailQuotientSize_def Γint Pcl Ucl Rcl D).symm
  exact (norm_cleanProjResidual_le Pcl
    (cleanSourceTensor (Ucl (D - ζ.1)) (Rcl (D - ζ.1)))).trans_eq
    (projTailSize_def Pcl Ucl Rcl D ζ.1).symm

/-- Projection-tail enhanced intrinsic quotient distance
$\mathrm{dist}_{\mathrm{loc,int}}^{\sharp,\mathrm{proj}}(\mathcal{D},
\Gamma_\Lambda^{\mathrm{int}})$. -/
def projTailEnhancedDist (αproj : ℝ) (D : Iloc) : ℝ :=
  sInf (Set.range fun ζ : ↥Γint ↦ ‖D - ζ.1‖ + αproj * projTailSize Pcl Ucl Rcl D ζ.1)

/-- Unfolding identity for `projTailEnhancedDist`. -/
theorem projTailEnhancedDist_def (αproj : ℝ) (D : Iloc) :
    projTailEnhancedDist Γint Pcl Ucl Rcl αproj D =
      sInf (Set.range fun ζ : ↥Γint ↦ ‖D - ζ.1‖ + αproj * projTailSize Pcl Ucl Rcl D ζ.1) := by
  rfl

/-- Nonnegativity of `projTailEnhancedDist` for `0 ≤ αproj`. -/
theorem projTailEnhancedDist_nonneg {αproj : ℝ} (hα : 0 ≤ αproj) (D : Iloc) :
    0 ≤ projTailEnhancedDist Γint Pcl Ucl Rcl αproj D := by
  rw [projTailEnhancedDist_def Γint Pcl Ucl Rcl αproj D]
  exact sInf_range_nonneg fun ζ ↦
    add_nonneg (norm_nonneg _) (mul_nonneg hα (projTailSize_nonneg Pcl Ucl Rcl D ζ.1))

/-- Membership-indexed upper bound on `projTailEnhancedDist` for `0 ≤ αproj` and `ζ ∈ Γint`. -/
theorem projTailEnhancedDist_le_of_mem {αproj : ℝ} (hα : 0 ≤ αproj) (D : Iloc)
    {ζ : Iloc} (hζ : ζ ∈ Γint) :
    projTailEnhancedDist Γint Pcl Ucl Rcl αproj D ≤
      ‖D - ζ‖ + αproj * projTailSize Pcl Ucl Rcl D ζ := by
  rw [projTailEnhancedDist_def Γint Pcl Ucl Rcl αproj D]
  exact sInf_range_le
    (fun ξ ↦ add_nonneg (norm_nonneg _) (mul_nonneg hα (projTailSize_nonneg Pcl Ucl Rcl D ξ.1)))
    ⟨ζ, hζ⟩

/-- Projection-tail observability in the projection-enhanced intrinsic quotient geometry. -/
theorem projection_tail_observability_enhanced_geometry {αproj : ℝ} (hα : 0 < αproj) (D : Iloc) :
    projTailQuotientSize Γint Pcl Ucl Rcl D ≤
      αproj⁻¹ * projTailEnhancedDist Γint Pcl Ucl Rcl αproj D := by
  rw [projTailEnhancedDist_def Γint Pcl Ucl Rcl αproj D]
  refine le_mul_sInf_range (inv_nonneg.mpr hα.le) fun ζ ↦ ?_
  calc projTailQuotientSize Γint Pcl Ucl Rcl D
      ≤ projTailSize Pcl Ucl Rcl D ζ.1 := projTailQuotientSize_le_of_mem Γint Pcl Ucl Rcl D ζ.2
    _ = αproj⁻¹ * (αproj * projTailSize Pcl Ucl Rcl D ζ.1) := (inv_mul_cancel_left₀ hα.ne' _).symm
    _ ≤ αproj⁻¹ * (‖D - ζ.1‖ + αproj * projTailSize Pcl Ucl Rcl D ζ.1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (inv_nonneg.mpr hα.le)

end ProjTailGeometry

section HarmTailGeometry

variable {Iloc : Type*} [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]
variable {Yharm : Type*} [NormedAddCommGroup Yharm] [NormedSpace ℝ Yharm]
variable (Γint : Submodule ℝ Iloc) (Jharm : Yharm →L[ℝ] PressureObsSpace)
  (Piharm : Yharm →L[ℝ] Yharm) (pharm : Iloc →ₗ[ℝ] Yharm)

/-- Intrinsic harmonic-tail size
$\mathcal{T}_{\mathrm{harm}}(\mathcal{D}; \zeta) = \|J_{\mathrm{harm}}\| \,
\|(I - \Pi_{\mathrm{harm},M}) p_{\mathrm{harm}}(\mathcal{D} - \zeta)\|_{Y_{\mathrm{harm}}}$
on representative `D - ζ`. -/
def harmTailSize (D ζ : Iloc) : ℝ :=
  ‖Jharm‖ * ‖retainedHarmonicTail Piharm (pharm (D - ζ))‖

/-- Unfolding identity for `harmTailSize`. -/
theorem harmTailSize_def (D ζ : Iloc) :
    harmTailSize Jharm Piharm pharm D ζ =
      ‖Jharm‖ * ‖retainedHarmonicTail Piharm (pharm (D - ζ))‖ := by rfl

/-- Nonnegativity of `harmTailSize`. -/
theorem harmTailSize_nonneg (D ζ : Iloc) : 0 ≤ harmTailSize Jharm Piharm pharm D ζ := by
  rw [harmTailSize_def Jharm Piharm pharm D ζ]
  exact mul_nonneg (norm_nonneg Jharm) (norm_nonneg _)

@[simp, grind =]
theorem harmTailSize_self (D : Iloc) : harmTailSize Jharm Piharm pharm D D = 0 := by
  rw [harmTailSize_def Jharm Piharm pharm D D, sub_self, pharm.map_zero, retainedHarmonicTail_def,
    (ContinuousLinearMap.id ℝ Yharm - Piharm).map_zero, norm_zero, mul_zero]

/-- Quotient harmonic-tail size
$\mathcal{T}_{\mathrm{harm},q}(\mathcal{D}) = \inf_{\zeta \in \Gamma_\Lambda^{\mathrm{int}}}
\mathcal{T}_{\mathrm{harm}}(\mathcal{D}; \zeta)$. -/
def harmTailQuotientSize (D : Iloc) : ℝ :=
  sInf (Set.range fun ζ : ↥Γint ↦ harmTailSize Jharm Piharm pharm D ζ.1)

/-- Unfolding identity for `harmTailQuotientSize`. -/
theorem harmTailQuotientSize_def (D : Iloc) :
    harmTailQuotientSize Γint Jharm Piharm pharm D =
      sInf (Set.range fun ζ : ↥Γint ↦ harmTailSize Jharm Piharm pharm D ζ.1) := by rfl

/-- Nonnegativity of `harmTailQuotientSize`. -/
theorem harmTailQuotientSize_nonneg (D : Iloc) :
    0 ≤ harmTailQuotientSize Γint Jharm Piharm pharm D := by
  rw [harmTailQuotientSize_def Γint Jharm Piharm pharm D]
  exact sInf_range_nonneg fun ζ ↦ harmTailSize_nonneg Jharm Piharm pharm D ζ.1

/-- Membership-indexed upper bound on `harmTailQuotientSize` for `ζ ∈ Γint`. -/
theorem harmTailQuotientSize_le_of_mem (D : Iloc) {ζ : Iloc} (hζ : ζ ∈ Γint) :
    harmTailQuotientSize Γint Jharm Piharm pharm D ≤ harmTailSize Jharm Piharm pharm D ζ := by
  rw [harmTailQuotientSize_def Γint Jharm Piharm pharm D]
  exact sInf_range_le (fun ξ ↦ harmTailSize_nonneg Jharm Piharm pharm D ξ.1) ⟨ζ, hζ⟩

/-- Dominance `harmQuotientDist ≤ harmTailQuotientSize`. -/
theorem harmQuotientDist_le_harmTailQuotientSize (D : Iloc) :
    harmQuotientDist Γint Jharm Piharm pharm D ≤
      harmTailQuotientSize Γint Jharm Piharm pharm D := by
  refine (harmQuotientDist_def Γint Jharm Piharm pharm D).trans_le <|
    (sInf_range_mono (fun _ ↦ norm_nonneg _) fun ζ ↦ ?_).trans_eq
      (harmTailQuotientSize_def Γint Jharm Piharm pharm D).symm
  rw [harmTailSize_def Jharm Piharm pharm D ζ.1, retainedHarmonicTail_def]
  exact norm_harmResidualObs_le Jharm Piharm (pharm (D - ζ.1))

/-- Harmonic-tail enhanced intrinsic quotient distance
$\mathrm{dist}_{\mathrm{loc,int}}^{\sharp,\mathrm{harm}}(\mathcal{D},
\Gamma_\Lambda^{\mathrm{int}})$. -/
def harmTailEnhancedDist (αharm : ℝ) (D : Iloc) : ℝ :=
  sInf (Set.range fun ζ : ↥Γint ↦ ‖D - ζ.1‖ + αharm * harmTailSize Jharm Piharm pharm D ζ.1)

/-- Unfolding identity for `harmTailEnhancedDist`. -/
theorem harmTailEnhancedDist_def (αharm : ℝ) (D : Iloc) :
    harmTailEnhancedDist Γint Jharm Piharm pharm αharm D =
      sInf (Set.range fun ζ : ↥Γint ↦
        ‖D - ζ.1‖ + αharm * harmTailSize Jharm Piharm pharm D ζ.1) := by rfl

/-- Nonnegativity of `harmTailEnhancedDist` for `0 ≤ αharm`. -/
theorem harmTailEnhancedDist_nonneg {αharm : ℝ} (hα : 0 ≤ αharm) (D : Iloc) :
    0 ≤ harmTailEnhancedDist Γint Jharm Piharm pharm αharm D := by
  rw [harmTailEnhancedDist_def Γint Jharm Piharm pharm αharm D]
  exact sInf_range_nonneg fun ζ ↦
    add_nonneg (norm_nonneg _) (mul_nonneg hα (harmTailSize_nonneg Jharm Piharm pharm D ζ.1))

/-- Membership-indexed upper bound on `harmTailEnhancedDist` for `0 ≤ αharm` and `ζ ∈ Γint`. -/
theorem harmTailEnhancedDist_le_of_mem {αharm : ℝ} (hα : 0 ≤ αharm) (D : Iloc)
    {ζ : Iloc} (hζ : ζ ∈ Γint) :
    harmTailEnhancedDist Γint Jharm Piharm pharm αharm D ≤
      ‖D - ζ‖ + αharm * harmTailSize Jharm Piharm pharm D ζ := by
  rw [harmTailEnhancedDist_def Γint Jharm Piharm pharm αharm D]
  exact sInf_range_le
    (fun ξ ↦ add_nonneg (norm_nonneg _)
      (mul_nonneg hα (harmTailSize_nonneg Jharm Piharm pharm D ξ.1))) ⟨ζ, hζ⟩

/-- Harmonic-tail observability in the harmonic-enhanced intrinsic quotient geometry. -/
theorem harmonic_tail_observability_enhanced_geometry {αharm : ℝ} (hα : 0 < αharm) (D : Iloc) :
    harmTailQuotientSize Γint Jharm Piharm pharm D ≤
      αharm⁻¹ * harmTailEnhancedDist Γint Jharm Piharm pharm αharm D := by
  rw [harmTailEnhancedDist_def Γint Jharm Piharm pharm αharm D]
  refine le_mul_sInf_range (inv_nonneg.mpr hα.le) fun ζ ↦ ?_
  calc harmTailQuotientSize Γint Jharm Piharm pharm D
      ≤ harmTailSize Jharm Piharm pharm D ζ.1 :=
        harmTailQuotientSize_le_of_mem Γint Jharm Piharm pharm D ζ.2
    _ = αharm⁻¹ * (αharm * harmTailSize Jharm Piharm pharm D ζ.1) :=
        (inv_mul_cancel_left₀ hα.ne' _).symm
    _ ≤ αharm⁻¹ * (‖D - ζ.1‖ + αharm * harmTailSize Jharm Piharm pharm D ζ.1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (inv_nonneg.mpr hα.le)

end HarmTailGeometry

section HarmAndCombinedTailGeometries

variable {Iloc : Type*} [NormedAddCommGroup Iloc] [NormedSpace ℝ Iloc]
variable {Yharm : Type*} [NormedAddCommGroup Yharm] [NormedSpace ℝ Yharm]
variable (Γint : Submodule ℝ Iloc) (η : NormalizedCutoff)
  (Pcl : PressureObsSpace →L[ℝ] PressureObsSpace) (uLoc Ucl : Iloc →ₗ[ℝ] VelSpaceB1)
  (Rcl : Iloc →ₗ[ℝ] SourceTensorSpace) (Jharm : Yharm →L[ℝ] PressureObsSpace)
  (Piharm : Yharm →L[ℝ] Yharm) (pharm : Iloc →ₗ[ℝ] Yharm)

/-- Combined pressure-tail enhanced intrinsic quotient distance
$\mathrm{dist}_{\mathrm{loc,int}}^{\sharp,\mathrm{tail}}(\mathcal{D},
\Gamma_\Lambda^{\mathrm{int}})$. -/
def combinedTailEnhancedDist (αproj αharm : ℝ) (D : Iloc) : ℝ :=
  sInf (Set.range fun ζ : ↥Γint ↦
    ‖D - ζ.1‖ + αproj * projTailSize Pcl Ucl Rcl D ζ.1 +
      αharm * harmTailSize Jharm Piharm pharm D ζ.1)

/-- Unfolding identity for `combinedTailEnhancedDist`. -/
theorem combinedTailEnhancedDist_def (αproj αharm : ℝ) (D : Iloc) :
    combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D =
      sInf (Set.range fun ζ : ↥Γint ↦
        ‖D - ζ.1‖ + αproj * projTailSize Pcl Ucl Rcl D ζ.1 +
          αharm * harmTailSize Jharm Piharm pharm D ζ.1) := by rfl

private lemma combinedTailIntegrand_nonneg {αproj αharm : ℝ} (hαp : 0 ≤ αproj) (hαh : 0 ≤ αharm)
    (D ζ : Iloc) :
    0 ≤ ‖D - ζ‖ + αproj * projTailSize Pcl Ucl Rcl D ζ +
      αharm * harmTailSize Jharm Piharm pharm D ζ :=
  add_nonneg
    (add_nonneg (norm_nonneg _) (mul_nonneg hαp (projTailSize_nonneg Pcl Ucl Rcl D ζ)))
    (mul_nonneg hαh (harmTailSize_nonneg Jharm Piharm pharm D ζ))

/-- Nonnegativity of `combinedTailEnhancedDist` when `0 ≤ αproj` and `0 ≤ αharm`. -/
theorem combinedTailEnhancedDist_nonneg {αproj αharm : ℝ} (hαp : 0 ≤ αproj) (hαh : 0 ≤ αharm)
    (D : Iloc) :
    0 ≤ combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D := by
  rw [combinedTailEnhancedDist_def Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D]
  exact sInf_range_nonneg fun ζ ↦
    combinedTailIntegrand_nonneg Pcl Ucl Rcl Jharm Piharm pharm hαp hαh D ζ.1

/-- Membership-indexed upper bound on `combinedTailEnhancedDist` for `ζ ∈ Γint`. -/
theorem combinedTailEnhancedDist_le_of_mem {αproj αharm : ℝ} (hαp : 0 ≤ αproj) (hαh : 0 ≤ αharm)
    (D : Iloc) {ζ : Iloc} (hζ : ζ ∈ Γint) :
    combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D ≤
      ‖D - ζ‖ + αproj * projTailSize Pcl Ucl Rcl D ζ +
        αharm * harmTailSize Jharm Piharm pharm D ζ := by
  rw [combinedTailEnhancedDist_def Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D]
  exact sInf_range_le
    (fun ξ ↦ combinedTailIntegrand_nonneg Pcl Ucl Rcl Jharm Piharm pharm hαp hαh D ξ.1) ⟨ζ, hζ⟩

/-- Vanishing of `combinedTailEnhancedDist` on intrinsic gauge elements `D ∈ Γint`. -/
theorem combinedTailEnhancedDist_eq_zero_of_mem {αproj αharm : ℝ} (hαp : 0 ≤ αproj)
    (hαh : 0 ≤ αharm) {D : Iloc} (hD : D ∈ Γint) :
    combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D = 0 := by
  refine le_antisymm ?_
    (combinedTailEnhancedDist_nonneg Γint Pcl Ucl Rcl Jharm Piharm pharm hαp hαh D)
  have hle := combinedTailEnhancedDist_le_of_mem Γint Pcl Ucl Rcl Jharm Piharm pharm hαp hαh D hD
  simpa using hle

/-- One-sided dominance `subspaceQuotientDist Γint D ≤ combinedTailEnhancedDist ... D` for
nonnegative tail weights `0 ≤ αproj` and `0 ≤ αharm`. -/
theorem subspaceQuotientDist_le_combinedTailEnhancedDist {αproj αharm : ℝ} (hαp : 0 ≤ αproj)
    (hαh : 0 ≤ αharm) (D : Iloc) :
    subspaceQuotientDist Γint D ≤
      combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D := by
  refine (subspaceQuotientDist_def Γint D).trans_le <|
    (sInf_range_mono (fun _ ↦ norm_nonneg _) fun ζ ↦ ?_).trans_eq
      (combinedTailEnhancedDist_def Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D).symm
  have hp := mul_nonneg hαp (projTailSize_nonneg Pcl Ucl Rcl D ζ.1)
  have hh := mul_nonneg hαh (harmTailSize_nonneg Jharm Piharm pharm D ζ.1)
  linarith

/-- Simultaneous pressure-tail observability in the combined enhanced-tail quotient geometry:
for `0 < αproj` and `0 < αharm`, the sum of the quotient projection-tail and harmonic-tail sizes
is bounded by `max αproj⁻¹ αharm⁻¹ * combinedTailEnhancedDist ... D`. -/
theorem simultaneous_pressure_tail_observability {αproj αharm : ℝ} (hαp : 0 < αproj)
    (hαh : 0 < αharm) (D : Iloc) :
    projTailQuotientSize Γint Pcl Ucl Rcl D + harmTailQuotientSize Γint Jharm Piharm pharm D ≤
      max αproj⁻¹ αharm⁻¹ *
        combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D := by
  rw [combinedTailEnhancedDist_def Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D]
  let c := max αproj⁻¹ αharm⁻¹
  have hc : 0 ≤ c := (inv_nonneg.mpr hαp.le).trans (le_max_left _ _)
  refine le_mul_sInf_range hc fun ζ ↦ ?_
  have hTp_le := projTailQuotientSize_le_of_mem Γint Pcl Ucl Rcl D ζ.2
  have hTh_le := harmTailQuotientSize_le_of_mem Γint Jharm Piharm pharm D ζ.2
  have hTp_nonneg := mul_nonneg hαp.le (projTailSize_nonneg Pcl Ucl Rcl D ζ.1)
  have hTh_nonneg := mul_nonneg hαh.le (harmTailSize_nonneg Jharm Piharm pharm D ζ.1)
  have h1 : projTailSize Pcl Ucl Rcl D ζ.1 ≤ c * (αproj * projTailSize Pcl Ucl Rcl D ζ.1) :=
    (inv_mul_cancel_left₀ hαp.ne' _).symm.trans_le
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hTp_nonneg)
  have h2 : harmTailSize Jharm Piharm pharm D ζ.1 ≤
      c * (αharm * harmTailSize Jharm Piharm pharm D ζ.1) :=
    (inv_mul_cancel_left₀ hαh.ne' _).symm.trans_le
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hTh_nonneg)
  have h3 : 0 ≤ c * ‖D - ζ.1‖ := mul_nonneg hc (norm_nonneg _)
  linarith

/-- Individual projection-tail observability bound in the combined enhanced-tail geometry. -/
theorem proj_tail_le_combined_enhanced_dist {αproj αharm : ℝ} (hαp : 0 < αproj)
    (hαh : 0 < αharm) (D : Iloc) :
    projTailQuotientSize Γint Pcl Ucl Rcl D ≤
      max αproj⁻¹ αharm⁻¹ *
        combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D := by
  have hsum := simultaneous_pressure_tail_observability Γint Pcl Ucl Rcl Jharm Piharm pharm
    hαp hαh D
  have hnonneg := harmTailQuotientSize_nonneg Γint Jharm Piharm pharm D
  linarith

/-- Individual harmonic-tail observability bound in the combined enhanced-tail geometry. -/
theorem harm_tail_le_combined_enhanced_dist {αproj αharm : ℝ} (hαp : 0 < αproj)
    (hαh : 0 < αharm) (D : Iloc) :
    harmTailQuotientSize Γint Jharm Piharm pharm D ≤
      max αproj⁻¹ αharm⁻¹ *
        combinedTailEnhancedDist Γint Pcl Ucl Rcl Jharm Piharm pharm αproj αharm D := by
  have hsum := simultaneous_pressure_tail_observability Γint Pcl Ucl Rcl Jharm Piharm pharm
    hαp hαh D
  have hnonneg := projTailQuotientSize_nonneg Γint Pcl Ucl Rcl D
  linarith

/-- Single-representative bound on `intrinsicPressureErr` expressed directly in terms of
`projTailSize` and `harmTailSize` for any `ζ ∈ Γint`. -/
theorem intrinsicPressureErr_le_sourceSize_of_mem (D : Iloc) {ζ : Iloc} (hζ : ζ ∈ Γint) :
    intrinsicPressureErr Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D ≤
      2 * quadraticCommutatorConst η * ‖restrictVelAnnulus (uLoc (D - ζ))‖ ^ 2 +
      rieszBoundConst * ‖pkgActiveMismatch η uLoc Ucl Rcl (D - ζ)‖ +
      projTailSize Pcl Ucl Rcl D ζ +
      harmTailSize Jharm Piharm pharm D ζ := by
  have h := (intrinsicPressureErr_le_resolvedSourceSizeBudget Γint η Pcl uLoc Ucl Rcl Jharm Piharm
    pharm D).trans
    (resolvedSourceSizeBudget_le_of_mem Γint η Pcl uLoc Ucl Rcl Jharm Piharm pharm D hζ)
  refine h.trans_eq <| congrArg₂ (fun p q ↦
      2 * quadraticCommutatorConst η * ‖restrictVelAnnulus (uLoc (D - ζ))‖ ^ 2 +
        rieszBoundConst * ‖pkgActiveMismatch η uLoc Ucl Rcl (D - ζ)‖ + p + q)
    (projTailSize_def Pcl Ucl Rcl D ζ).symm (harmTailSize_def Jharm Piharm pharm D ζ).symm

end HarmAndCombinedTailGeometries

end Papers.arxiv_2606_15456

end
