module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongseok Namkoong, "Local Sensitivity Under
   Transport Restrictions", arXiv:2606.04276, https://arxiv.org/abs/2606.04276. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2606_04276.TransportDerivative

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Local Sensitivity Functional, Cone Projections, and Inductive-Bias Gaps

This module formalizes Definition 1 (`def:sensitivity`), Proposition 2 (`prop:inductive-bias`), and
the five structural restriction classes of Section 2 (`sensitivity.tex`) of `arXiv:2606.04276` in
standard Lean axioms:

1. **Local sensitivity and unrestricted $L^2$ gradient energy**: `localSensitivityBudget`,
   `localSensitivity`, unrestricted attainment (`localSensitivity_univ`,
   `localSensitivity_univ_attained`), and monotonicity (`localSensitivity_mono`).
2. **Inductive bias over closed convex cones**: Moreau orthogonal decomposition formula
   `localSensitivity_properCone_eq_norm_proj`, upper bound `localSensitivity_properCone_le`,
   energy gap `inductiveBiasGap_properCone`, and strict drop characterization
   `localSensitivity_properCone_lt_iff`.
3. **Subspace restrictions, product structures, and weighted metric ellipsoids**:
   `submoduleProperCone`, `localSensitivity_closedSubmodule_eq_norm_starProjection`,
   `inductiveBiasGap_closedSubmodule`, orthogonal-sum sensitivity additivity
   `localSensitivity_sup_sq_of_isOrtho`, and dual-weighted ellipsoid sensitivity and attainment
   (`localSensitivityBudget_ellipsoid`, `localSensitivityBudget_ellipsoid_attained`,
   `localSensitivityBudget_pointwiseWeight`, `localSensitivityBudget_anisotropicCoordWeight`).

## Main declarations

- `Papers.arxiv_2606_04276.localSensitivityBudget`,
  `Papers.arxiv_2606_04276.localSensitivity`,
  `Papers.arxiv_2606_04276.localSensitivity_univ`,
  `Papers.arxiv_2606_04276.localSensitivity_univ_attained`.
- `Papers.arxiv_2606_04276.localSensitivity_properCone_eq_norm_proj`,
  `Papers.arxiv_2606_04276.localSensitivity_properCone_le`,
  `Papers.arxiv_2606_04276.inductiveBiasGap_properCone`,
  `Papers.arxiv_2606_04276.localSensitivity_properCone_lt_iff`.
- `Papers.arxiv_2606_04276.submoduleProperCone`,
  `Papers.arxiv_2606_04276.localSensitivity_closedSubmodule_eq_norm_starProjection`,
  `Papers.arxiv_2606_04276.inductiveBiasGap_closedSubmodule`,
  `Papers.arxiv_2606_04276.localSensitivity_sup_sq_of_isOrtho`,
  `Papers.arxiv_2606_04276.localSensitivityBudget_ellipsoid`,
  `Papers.arxiv_2606_04276.localSensitivityBudget_ellipsoid_attained`,
  `Papers.arxiv_2606_04276.localSensitivityBudget_pointwiseWeight`,
  `Papers.arxiv_2606_04276.localSensitivityBudget_anisotropicCoordWeight`.

## Source correspondence

Source: `sensitivity.tex`.

- `\label{def:sensitivity}`, `\label{eq:sensitivity}`: `localSensitivityBudget`,
  `localSensitivity`, `localSensitivity_univ`, `localSensitivity_univ_attained`.
- `\label{prop:inductive-bias}`, `\label{eq:restriction-drop}`:
  `localSensitivity_properCone_eq_norm_proj`, `localSensitivity_properCone_le`,
  `inductiveBiasGap_properCone`, `localSensitivity_properCone_lt_iff`,
  `submoduleProperCone`, `localSensitivity_closedSubmodule_eq_norm_starProjection`,
  `inductiveBiasGap_closedSubmodule`.
- Five structural restriction classes:
  magnitude ball (`localSensitivity_univ`), subspace
  (`localSensitivity_closedSubmodule_eq_norm_starProjection`), cone
  (`localSensitivity_properCone_eq_norm_proj`), product (`localSensitivity_sup_sq_of_isOrtho`),
  and weighted ellipsoid (`localSensitivityBudget_ellipsoid`,
  `localSensitivityBudget_ellipsoid_attained`, `localSensitivityBudget_pointwiseWeight`,
  `localSensitivityBudget_anisotropicCoordWeight`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2606_04276

section LocalSensitivityDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Local sensitivity
$\sup_{v \in \mathcal{T},\, \|v\|_{\mathcal{T}} \le 1} \langle \gamma, v \rangle$
of an influence-gradient element $\gamma \in H$ over a permissible set $\mathcal{T}$
equipped with an arbitrary budget functional $\mathrm{budget} : H \to \mathbb{R}$. -/
def localSensitivityBudget (T : Set H) (budget : H → ℝ) (γ : H) : ℝ :=
  sSup ((fun v ↦ inner ℝ γ v) '' (T ∩ {v | budget v ≤ 1}))

/-- Definitional unfolding of `localSensitivityBudget`. -/
lemma localSensitivityBudget_def (T : Set H) (budget : H → ℝ) (γ : H) :
    localSensitivityBudget T budget γ =
      sSup ((fun v ↦ inner ℝ γ v) '' (T ∩ {v | budget v ≤ 1})) := rfl

/-- Native-norm local sensitivity $\mathsf{S}(\theta; \mathcal{T})$ over a velocity class
$\mathcal{T} \subseteq H$ with unit Hilbert-norm budget $\|v\|_H \le 1$. -/
def localSensitivity (T : Set H) (γ : H) : ℝ :=
  localSensitivityBudget T (fun v ↦ ‖v‖) γ

/-- Definitional unfolding of `localSensitivity`. -/
lemma localSensitivity_def (T : Set H) (γ : H) :
    localSensitivity T γ = sSup ((fun v ↦ inner ℝ γ v) '' (T ∩ {v | ‖v‖ ≤ 1})) := rfl

/-- Every vector $v \in T$ with $\|v\| \le 1$ gives a lower bound on `localSensitivity T γ`. -/
theorem inner_le_localSensitivity {T : Set H} {γ v : H}
    (hvT : v ∈ T) (hvnorm : ‖v‖ ≤ 1) :
    inner ℝ γ v ≤ localSensitivity T γ := by
  have hmem : inner ℝ γ v ∈ (fun w ↦ inner ℝ γ w) '' (T ∩ {w | ‖w‖ ≤ 1}) :=
    ⟨v, ⟨hvT, hvnorm⟩, rfl⟩
  have hbdd : BddAbove ((fun w ↦ inner ℝ γ w) '' (T ∩ {w | ‖w‖ ≤ 1})) := by
    refine ⟨‖γ‖, ?_⟩
    rintro _ ⟨w, ⟨_, hwn⟩, rfl⟩
    exact (real_inner_le_norm γ w).trans (mul_le_of_le_one_right (norm_nonneg γ) hwn)
  exact le_csSup hbdd hmem

/-- `localSensitivity T γ` is always nonnegative whenever `0 ∈ T`. -/
theorem localSensitivity_nonneg {T : Set H} (h0 : (0 : H) ∈ T) (γ : H) :
    0 ≤ localSensitivity T γ := by
  have h := inner_le_localSensitivity (γ := γ) h0 (by simp)
  simpa using h

/-- `localSensitivity T γ` is at most `‖γ‖` whenever `0 ∈ T`. -/
theorem localSensitivity_le_norm {T : Set H} (h0 : (0 : H) ∈ T) (γ : H) :
    localSensitivity T γ ≤ ‖γ‖ := by
  rw [localSensitivity_def]
  refine csSup_le ⟨0, ⟨0, ⟨h0, by simp⟩, by simp⟩⟩ ?_
  rintro _ ⟨v, ⟨_, hvn⟩, rfl⟩
  exact (real_inner_le_norm γ v).trans (mul_le_of_le_one_right (norm_nonneg γ) hvn)

/-- Monotonicity of `localSensitivity` in the permissible velocity class $\mathcal{T}$. -/
theorem localSensitivity_mono {T₁ T₂ : Set H} (h0 : (0 : H) ∈ T₁) (hsub : T₁ ⊆ T₂) (γ : H) :
    localSensitivity T₁ γ ≤ localSensitivity T₂ γ := by
  rw [localSensitivity_def, localSensitivity_def]
  refine csSup_le_csSup ?_ ⟨0, ⟨0, ⟨h0, by simp⟩, by simp⟩⟩ ?_
  · refine ⟨‖γ‖, ?_⟩
    rintro _ ⟨v, ⟨_, hvn⟩, rfl⟩
    exact (real_inner_le_norm γ v).trans (mul_le_of_le_one_right (norm_nonneg γ) hvn)
  · rintro _ ⟨v, ⟨hv1, hvnorm⟩, rfl⟩
    exact ⟨v, ⟨hsub hv1, hvnorm⟩, rfl⟩

/-- Unrestricted local sensitivity over the entire Hilbert space equals `‖γ‖`. -/
@[simp]
theorem localSensitivity_univ (γ : H) : localSensitivity (Set.univ : Set H) γ = ‖γ‖ := by
  refine le_antisymm (localSensitivity_le_norm (mem_univ 0) γ) ?_
  by_cases hγ : γ = 0
  · subst hγ
    simpa using localSensitivity_nonneg (mem_univ (0 : H)) 0
  · have hpos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
    let v : H := ‖γ‖⁻¹ • γ
    have hvn : ‖v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hle := inner_le_localSensitivity (γ := γ) (mem_univ v) hvn
    have hval : inner ℝ γ v = ‖γ‖ := by
      dsimp [v]
      rw [inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
        mul_div_cancel_left₀ _ hpos.ne']
    rwa [hval] at hle

/-- The unrestricted local sensitivity supremum is attained at `‖γ‖⁻¹ • γ` when `γ ≠ 0`. -/
theorem localSensitivity_univ_attained {γ : H} (hγ : γ ≠ 0) :
    ‖‖γ‖⁻¹ • γ‖ = 1 ∧ inner ℝ γ (‖γ‖⁻¹ • γ) = localSensitivity (Set.univ : Set H) γ := by
  have hpos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  · rw [localSensitivity_univ, inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
      mul_div_cancel_left₀ _ hpos.ne']

end LocalSensitivityDef

section MoreauConeProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Proposition 2 (Inductive bias over a closed convex cone)**: for any proper cone
$K \subseteq H$, `localSensitivity (K : Set H) γ = ‖K.proj γ‖`. -/
theorem localSensitivity_properCone_eq_norm_proj (K : ProperCone ℝ H) (γ : H) :
    localSensitivity (K : Set H) γ = ‖K.proj γ‖ := by
  refine le_antisymm ?_ ?_
  · rw [localSensitivity_def]
    refine csSup_le ⟨0, ⟨0, ⟨K.zero_mem, by simp⟩, by simp⟩⟩ ?_
    rintro _ ⟨v, ⟨hvK, hvn⟩, rfl⟩
    have hmoreau := K.add_polar_proj_eq_self γ
    have hsplit : inner ℝ γ v = inner ℝ (K.proj γ) v + inner ℝ (K.polar.proj γ) v := by
      conv_lhs => rw [← hmoreau]
      exact inner_add_left _ _ _
    have hpol : inner ℝ (K.polar.proj γ) v ≤ 0 := by
      rw [real_inner_comm]
      exact ProperCone.mem_polar_iff.mp (K.polar.proj_mem γ) v hvK
    have hcs : inner ℝ (K.proj γ) v ≤ ‖K.proj γ‖ :=
      (real_inner_le_norm (K.proj γ) v).trans (mul_le_of_le_one_right (norm_nonneg _) hvn)
    linarith
  · by_cases hp : K.proj γ = 0
    · rw [hp, norm_zero]
      exact localSensitivity_nonneg K.zero_mem γ
    · have hpos : 0 < ‖K.proj γ‖ := norm_pos_iff.mpr hp
      let v : H := ‖K.proj γ‖⁻¹ • K.proj γ
      have hvK : v ∈ K := K.smul_mem (K.proj_mem γ) (inv_nonneg.mpr hpos.le)
      have hvn : ‖v‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have hle := inner_le_localSensitivity (γ := γ) hvK hvn
      have hmoreau := K.add_polar_proj_eq_self γ
      have horth : inner ℝ (K.polar.proj γ) (K.proj γ) = 0 := by
        rw [real_inner_comm, K.inner_proj_polar_proj]
      have hval : inner ℝ γ v = ‖K.proj γ‖ := by
        dsimp [v]
        rw [inner_smul_right, show inner ℝ γ (K.proj γ) =
          inner ℝ (K.proj γ + K.polar.proj γ) (K.proj γ) by rw [hmoreau],
          inner_add_left, horth, add_zero, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
          mul_div_cancel_left₀ _ hpos.ne']
      rwa [hval] at hle

omit [CompleteSpace H] in
/-- Closed convex cone restriction cannot exceed the unrestricted gradient energy `‖γ‖`. -/
theorem localSensitivity_properCone_le (K : ProperCone ℝ H) (γ : H) :
    localSensitivity (K : Set H) γ ≤ ‖γ‖ := by
  rw [← localSensitivity_univ γ]
  exact localSensitivity_mono K.zero_mem (subset_univ _) γ

/-- **Inductive-bias gap formula**: `‖γ‖^2 - localSensitivity K γ ^ 2 = ‖K.polar.proj γ‖^2`. -/
theorem inductiveBiasGap_properCone (K : ProperCone ℝ H) (γ : H) :
    ‖γ‖ ^ 2 - (localSensitivity (K : Set H) γ) ^ 2 = ‖K.polar.proj γ‖ ^ 2 := by
  rw [localSensitivity_properCone_eq_norm_proj]
  have hpyth := K.norm_sq_eq_norm_proj_sq_add_norm_polar_proj_sq γ
  linarith

/-- **Strictness criterion for the inductive-bias drop**:
`localSensitivity (K : Set H) γ < ‖γ‖ ↔ γ ∉ K`. -/
theorem localSensitivity_properCone_lt_iff (K : ProperCone ℝ H) (γ : H) :
    localSensitivity (K : Set H) γ < ‖γ‖ ↔ γ ∉ K := by
  have hnonneg : 0 ≤ localSensitivity (K : Set H) γ := localSensitivity_nonneg K.zero_mem γ
  have hle : localSensitivity (K : Set H) γ ≤ ‖γ‖ := localSensitivity_properCone_le K γ
  have hgap := inductiveBiasGap_properCone K γ
  constructor
  · intro hlt hmem
    have hproj : K.proj γ = γ := K.proj_of_mem hmem
    rw [localSensitivity_properCone_eq_norm_proj, hproj] at hlt
    exact lt_irrefl _ hlt
  · intro hnot
    have hpol_ne : K.polar.proj γ ≠ 0 := by
      intro h0
      have hproj : K.proj γ = γ := by
        have h := K.add_polar_proj_eq_self γ
        rwa [h0, add_zero] at h
      exact hnot (hproj ▸ K.proj_mem γ)
    have hpol_pos : 0 < ‖K.polar.proj γ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hpol_ne)
    have hsq_lt : (localSensitivity (K : Set H) γ) ^ 2 < ‖γ‖ ^ 2 := by linarith
    exact lt_of_not_ge fun hge ↦
      not_lt_of_ge (sq_le_sq.mpr (by rwa [abs_of_nonneg hnonneg, abs_of_nonneg (norm_nonneg _)]))
        hsq_lt

/-- Measure-theoretic formulation of the strict drop criterion on $L^2(P_0)$: if a closed convex
cone $\mathcal{T}$ consists of functions satisfying a pointwise cone constraint $v(o) \in K_o$
a.e., then `localSensitivity < ‖γ‖` whenever $\gamma$ leaves $K_o$ on a set of positive measure. -/
theorem localSensitivity_properCone_lt_of_ae_not_mem {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : ProperCone ℝ (Lp E 2 μ)) {C : α → Set E}
    (hK : ∀ g : Lp E 2 μ, g ∈ K ↔ ∀ᵐ o ∂μ, (g : α → E) o ∈ C o)
    {γ : Lp E 2 μ} (hpos : 0 < μ {o | (γ : α → E) o ∉ C o}) :
    localSensitivity (K : Set (Lp E 2 μ)) γ < ‖γ‖ := by
  rw [localSensitivity_properCone_lt_iff, hK]
  intro hae
  have h0 : μ {o | (γ : α → E) o ∉ C o} = 0 := ae_iff.mp hae
  exact hpos.ne' h0

end MoreauConeProjection

section ClosedSubspaceAndProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Any closed linear subspace $V \subseteq H$ as a `ProperCone ℝ H`. -/
def submoduleProperCone (V : Submodule ℝ H) (hV : IsClosed (V : Set H)) : ProperCone ℝ H where
  carrier := (V : Set H)
  add_mem' ha hb := V.add_mem ha hb
  zero_mem' := V.zero_mem
  smul_mem' c _ ha := V.smul_mem c.1 ha
  isClosed' := hV

omit [CompleteSpace H] in
/-- Definitional carrier equality for `submoduleProperCone`. -/
lemma submoduleProperCone_def (V : Submodule ℝ H) (hV : IsClosed (V : Set H)) :
    (submoduleProperCone V hV : Set H) = (V : Set H) := rfl

omit [CompleteSpace H] in
@[simp, grind =]
theorem mem_submoduleProperCone_iff {V : Submodule ℝ H} (hV : IsClosed (V : Set H)) {x : H} :
    x ∈ submoduleProperCone V hV ↔ x ∈ V := Iff.rfl

/-- Projection onto `submoduleProperCone V hV` coincides with orthogonal Hilbert projection
`V.starProjection`. -/
theorem submoduleProperCone_proj_eq_starProjection (V : Submodule ℝ H) (hV : IsClosed (V : Set H))
    (γ : H) :
    have : CompleteSpace V := hV.completeSpace_coe
    (submoduleProperCone V hV).proj γ = V.starProjection γ := by
  have : CompleteSpace V := hV.completeSpace_coe
  refine Eq.symm ?_
  rw [ProperCone.eq_proj_iff]
  refine ⟨V.starProjection_apply_mem γ, ?_, ?_⟩
  · have horth := V.sub_starProjection_mem_orthogonal γ
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal V _).mp horth (V.starProjection γ)
      (V.starProjection_apply_mem γ)
  · rw [ProperCone.mem_polar_iff]
    intro x hx
    have horth := V.sub_starProjection_mem_orthogonal γ
    rw [(Submodule.mem_orthogonal V _).mp horth x hx]

/-- **Closed-subspace specialization**: for any closed subspace $V \subseteq H$,
`localSensitivity (V : Set H) γ = ‖V.starProjection γ‖`. -/
theorem localSensitivity_closedSubmodule_eq_norm_starProjection (V : Submodule ℝ H)
    (hV : IsClosed (V : Set H)) (γ : H) :
    have : CompleteSpace V := hV.completeSpace_coe
    localSensitivity (V : Set H) γ = ‖V.starProjection γ‖ := by
  have : CompleteSpace V := hV.completeSpace_coe
  change localSensitivity ((submoduleProperCone V hV : ProperCone ℝ H) : Set H) γ = _
  rw [localSensitivity_properCone_eq_norm_proj, submoduleProperCone_proj_eq_starProjection]

/-- **Closed-subspace inductive-bias gap**:
`‖γ‖^2 - localSensitivity (V : Set H) γ ^ 2 = ‖Vᗮ.starProjection γ‖^2`. -/
theorem inductiveBiasGap_closedSubmodule (V : Submodule ℝ H) (hV : IsClosed (V : Set H))
    (γ : H) :
    have : CompleteSpace V := hV.completeSpace_coe
    ‖γ‖ ^ 2 - (localSensitivity (V : Set H) γ) ^ 2 = ‖Vᗮ.starProjection γ‖ ^ 2 := by
  have : CompleteSpace V := hV.completeSpace_coe
  rw [localSensitivity_closedSubmodule_eq_norm_starProjection V hV]
  have hsum := V.starProjection_add_starProjection_orthogonal γ
  have horth : inner ℝ (V.starProjection γ) (Vᗮ.starProjection γ) = 0 :=
    (Submodule.mem_orthogonal V _).mp (Vᗮ.starProjection_apply_mem γ) _
      (V.starProjection_apply_mem γ)
  have hpyth : ‖γ‖ ^ 2 = ‖V.starProjection γ‖ ^ 2 + ‖Vᗮ.starProjection γ‖ ^ 2 := by
    conv_lhs => rw [← hsum]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  linarith

/-- **Product-structure additivity**: for an orthogonal finite family of closed subspaces
$V_i \subseteq H$, the squared sensitivity over the supremum $\bigsqcup_i V_i$ decomposes
additively as $\sum_i \mathsf{S}(\theta; V_i)^2$. -/
theorem localSensitivity_sup_sq_of_isOrtho {ι : Type*} [Fintype ι]
    (V : ι → Submodule ℝ H) (hV : ∀ i, IsClosed (V i : Set H))
    (hV_sup : IsClosed ((⨆ i, V i : Submodule ℝ H) : Set H))
    (horth : Pairwise fun i j ↦ ∀ x ∈ V i, ∀ y ∈ V j, inner ℝ x y = 0) (γ : H) :
    have : ∀ i, CompleteSpace (V i) := fun i ↦ (hV i).completeSpace_coe
    have : CompleteSpace (⨆ i, V i : Submodule ℝ H) := hV_sup.completeSpace_coe
    (localSensitivity ((⨆ i, V i : Submodule ℝ H) : Set H) γ) ^ 2 =
      ∑ i : ι, (localSensitivity (V i : Set H) γ) ^ 2 := by
  classical
  have : ∀ i, CompleteSpace (V i) := fun i ↦ (hV i).completeSpace_coe
  have : CompleteSpace (⨆ i, V i : Submodule ℝ H) := hV_sup.completeSpace_coe
  rw [localSensitivity_closedSubmodule_eq_norm_starProjection _ hV_sup]
  simp_rw [localSensitivity_closedSubmodule_eq_norm_starProjection _ (hV _)]
  let psum : H := ∑ i : ι, (V i).starProjection γ
  have hmem_sup : psum ∈ ⨆ i, V i :=
    Submodule.sum_mem _ fun i _ ↦ (le_iSup V i : V i ≤ ⨆ j, V j) ((V i).starProjection_apply_mem γ)
  have hsub_orth : γ - psum ∈ (⨆ i, V i)ᗮ := by
    rw [Submodule.mem_orthogonal, Submodule.iSup_eq_span]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases Set.mem_iUnion.mp hy with ⟨i, hyi⟩
      have hsub_i : γ - (V i).starProjection γ ∈ (V i)ᗮ :=
        (V i).sub_starProjection_mem_orthogonal γ
      have h0 : inner ℝ y (γ - (V i).starProjection γ) = 0 := hsub_i y hyi
      have hrest : inner ℝ y (∑ j ∈ Finset.univ.erase i, (V j).starProjection γ) = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        exact horth hij y hyi ((V j).starProjection γ) ((V j).starProjection_apply_mem γ)
      have hsplit : γ - psum =
          (γ - (V i).starProjection γ) - ∑ j ∈ Finset.univ.erase i, (V j).starProjection γ := by
        dsimp [psum]
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (V j).starProjection γ)
          (Finset.mem_univ i)]
        abel
      rw [hsplit, inner_sub_right, h0, hrest, sub_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hproj_eq : (⨆ i, V i).starProjection γ = psum := by
    have h1 := (⨆ i, V i).eq_starProjection_of_mem_orthogonal' hmem_sup
      (by simpa using hsub_orth) (add_sub_cancel psum γ).symm
    exact h1
  rw [hproj_eq]
  change ‖∑ i : ι, (V i).starProjection γ‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  have hcross : ∀ i : ι,
      inner ℝ ((V i).starProjection γ) (∑ j : ι, (V j).starProjection γ) =
        ‖(V i).starProjection γ‖ ^ 2 := fun i ↦ by
    rw [inner_sum, Finset.sum_eq_single i]
    · exact real_inner_self_eq_norm_sq _
    · intro j _ hji
      exact horth hji.symm _ ((V i).starProjection_apply_mem γ) _
        ((V j).starProjection_apply_mem γ)
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  simp_rw [hcross]

end ClosedSubspaceAndProduct

section WeightedEllipsoid

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- **Weighted metric ellipsoid sensitivity**: for any continuous linear self-adjoint operator
$B : H \toL[\mathbb{R}] H$ representing the inverse square root $W^{-1/2}$ of a metric $W \succ 0$
(so the budget is $\langle W v, v \rangle = \|B^{-1} v\|^2$ with $v = B u$), maximizing
$\langle \gamma, B u \rangle$ over $\|u\| \le 1$ yields the dual-weighted gradient energy
$\|B \gamma\| = \sqrt{\langle \gamma, W^{-1} \gamma \rangle}$. -/
theorem localSensitivityBudget_ellipsoid (B : H ≃L[ℝ] H)
    (hB_symm : ∀ x y : H, inner ℝ (B x) y = inner ℝ x (B y)) (γ : H) :
    localSensitivityBudget Set.univ (fun v ↦ ‖B.symm v‖ ^ 2) γ = ‖B γ‖ := by
  have heq : (fun v ↦ inner ℝ γ v) '' (Set.univ ∩ {v | ‖B.symm v‖ ^ 2 ≤ 1}) =
      (fun u ↦ inner ℝ (B γ) u) '' (Set.univ ∩ {u | ‖u‖ ≤ 1}) := by
    ext r
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_univ, Set.mem_ofPred_eq, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨B.symm v, ?_, ?_⟩
      · have h1 : ‖B.symm v‖ ^ 2 ≤ 1 ^ 2 := by simpa using hv
        exact (sq_le_sq.mp h1).trans_eq (by simp) |>.trans_eq' (abs_of_nonneg (norm_nonneg _))
      · rw [hB_symm, B.apply_symm_apply]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨B u, ?_, ?_⟩
      · simp only [ContinuousLinearEquiv.symm_apply_apply]
        have h1 : ‖u‖ ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by
          rwa [abs_of_nonneg (norm_nonneg u), abs_of_nonneg zero_le_one])
        simpa using h1
      · rw [hB_symm]
  rw [localSensitivityBudget_def, heq, ← localSensitivity_def, localSensitivity_univ]

omit [CompleteSpace H] in
/-- **Attainment of weighted metric ellipsoid sensitivity**: when $\gamma \ne 0$ and the continuous
linear equivalence `B : H ≃L[ℝ] H` is self-adjoint (representing $W^{-1/2}$, so $B^2 = W^{-1}$),
the weighted ellipsoid sensitivity is attained at the normalized dual-metric direction
$v^\star = \|B \gamma\|^{-1} B(B \gamma) \propto W^{-1} \gamma$, which satisfies unit ellipsoid
budget $\|B^{-1} v^\star\|^2 = 1$ and $\langle \gamma, v^\star \rangle = \|B \gamma\|$. -/
theorem localSensitivityBudget_ellipsoid_attained (B : H ≃L[ℝ] H)
    (hB_symm : ∀ x y : H, inner ℝ (B x) y = inner ℝ x (B y)) {γ : H} (hγ : γ ≠ 0) :
    let vStar : H := ‖B γ‖⁻¹ • B (B γ)
    ‖B.symm vStar‖ ^ 2 = 1 ∧
      inner ℝ γ vStar = localSensitivityBudget Set.univ (fun v ↦ ‖B.symm v‖ ^ 2) γ ∧
      inner ℝ γ vStar = ‖B γ‖ := by
  intro vStar
  have hBγ : B γ ≠ 0 := fun h0 ↦ hγ (B.injective (by simpa using h0))
  have hpos : 0 < ‖B γ‖ := norm_pos_iff.mpr hBγ
  have hsymm : B.symm vStar = ‖B γ‖⁻¹ • B γ := by
    dsimp [vStar]
    rw [map_smul, B.symm_apply_apply]
  have hinner : inner ℝ γ vStar = ‖B γ‖ := by
    dsimp [vStar]
    rw [inner_smul_right, ← hB_symm, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
      mul_div_cancel_left₀ _ hpos.ne']
  refine ⟨?_, ?_, hinner⟩
  · rw [hsymm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne', one_pow]
  · rw [hinner, localSensitivityBudget_ellipsoid B hB_symm γ]

/-- Pointwise isotropic scalar-weighted metric sensitivity on $L^2(P_0; E)$ with scalar weight
$W(o) = w(o) I \succ 0$ bounded away from $0$ and $\infty$:
$\sup_{\int w(o)\|v(o)\|^2\,dP_0 \le 1} \langle \gamma, v \rangle =
\sqrt{\int w(o)^{-1} \|\gamma(o)\|^2 \, dP_0(o)}$. -/
theorem localSensitivityBudget_pointwiseWeight {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : α → ℝ) (hw_meas : Measurable w) (c₁ c₂ : ℝ) (hc₁ : 0 < c₁)
    (hw_bnd : ∀ o, c₁ ≤ w o ∧ w o ≤ c₂) (γ : Lp E 2 μ) :
    let b : α → ℝ := fun o ↦ (√(w o))⁻¹
    ∃ (B : Lp E 2 μ ≃L[ℝ] Lp E 2 μ),
      (∀ f : Lp E 2 μ, (B f : α → E) =ᵐ[μ] fun o ↦ b o • (f : α → E) o) ∧
      (∀ f : Lp E 2 μ, ‖B.symm f‖ ^ 2 = ∫ o, w o * ‖(f : α → E) o‖ ^ 2 ∂μ) ∧
      localSensitivityBudget Set.univ
        (fun v : Lp E 2 μ ↦ ∫ o, w o * ‖(v : α → E) o‖ ^ 2 ∂μ) γ =
        √(∫ o, (w o)⁻¹ * ‖(γ : α → E) o‖ ^ 2 ∂μ) := by
  intro b
  have hb_meas : Measurable b := (Real.continuous_sqrt.measurable.comp hw_meas).inv
  have hbinv_meas : Measurable (fun o ↦ √(w o)) := Real.continuous_sqrt.measurable.comp hw_meas
  have hsc₁ : 0 < √c₁ := Real.sqrt_pos.mpr hc₁
  have hb_bnd (o : α) : |b o| ≤ (√c₁)⁻¹ := by
    have hwo : c₁ ≤ w o := (hw_bnd o).1
    have hsw : √c₁ ≤ √(w o) := Real.sqrt_le_sqrt hwo
    have hbinv_pos : 0 < b o := inv_pos.mpr (Real.sqrt_pos.mpr (hc₁.trans_le hwo))
    rw [abs_of_pos hbinv_pos]
    exact inv_anti₀ hsc₁ hsw
  have hbinv_bnd (o : α) : |√(w o)| ≤ √(max c₂ c₁) := by
    have hwo : w o ≤ max c₂ c₁ := (hw_bnd o).2.trans (le_max_left _ _)
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hwo
  have hsmul_memLp {s : α → ℝ} {C : ℝ} (hs : Measurable s) (hC : ∀ o, |s o| ≤ C)
      (f : Lp E 2 μ) : MemLp (fun o ↦ s o • (f : α → E) o) 2 μ := by
    refine (Lp.memLp f).of_le_mul (c := C)
      (hs.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
      (Eventually.of_forall fun o ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC o) (norm_nonneg _)
  let B_fun (f : Lp E 2 μ) : Lp E 2 μ := (hsmul_memLp hb_meas hb_bnd f).toLp _
  let Binv_fun (f : Lp E 2 μ) : Lp E 2 μ := (hsmul_memLp hbinv_meas hbinv_bnd f).toLp _
  have hB_ae (f : Lp E 2 μ) : (B_fun f : α → E) =ᵐ[μ] fun o ↦ b o • (f : α → E) o :=
    (hsmul_memLp hb_meas hb_bnd f).coeFn_toLp
  have hBinv_ae (f : Lp E 2 μ) :
      (Binv_fun f : α → E) =ᵐ[μ] fun o ↦ √(w o) • (f : α → E) o :=
    (hsmul_memLp hbinv_meas hbinv_bnd f).coeFn_toLp
  let B_lin : Lp E 2 μ →ₗ[ℝ] Lp E 2 μ :=
    { toFun := B_fun
      map_add' := fun f g ↦ by
        rw [Lp.ext_iff]
        filter_upwards [hB_ae (f + g), hB_ae f, hB_ae g, Lp.coeFn_add f g,
          Lp.coeFn_add (B_fun f) (B_fun g)] with o hfg hf hg hadd1 hadd2
        simp only [hfg, hf, hg, hadd1, hadd2, Pi.add_apply, smul_add]
      map_smul' := fun c f ↦ by
        rw [Lp.ext_iff]
        filter_upwards [hB_ae (c • f), hB_ae f, Lp.coeFn_smul c f,
          Lp.coeFn_smul c (B_fun f)] with o hcf hf hsm1 hsm2
        simp only [RingHom.id_apply]
        rw [hcf, hsm1, Pi.smul_apply, hsm2, Pi.smul_apply, hf, smul_comm] }
  have hB_bdd : ∀ f : Lp E 2 μ, ‖B_lin f‖ ≤ (√c₁)⁻¹ * ‖f‖ := fun f ↦ by
    have hnorm : eLpNorm (B_fun f) 2 μ ≤ ENNReal.ofReal (√c₁)⁻¹ * eLpNorm f 2 μ := by
      have hm1 : AEStronglyMeasurable (fun o ↦ b o • (f : α → E) o) μ :=
        hb_meas.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)
      calc eLpNorm (B_fun f) 2 μ
          = eLpNorm (fun o ↦ b o • (f : α → E) o) 2 μ := eLpNorm_congr_ae (hB_ae f)
        _ ≤ eLpNorm ((√c₁)⁻¹ • (f : α → E)) 2 μ := by
            refine eLpNorm_mono_ae hm1 (Eventually.of_forall fun o ↦ ?_)
            change ‖b o • (f : α → E) o‖ ≤ ‖(√c₁)⁻¹ • (f : α → E) o‖
            rw [norm_smul, norm_smul, Real.norm_eq_abs,
              Real.norm_of_nonneg (inv_nonneg.mpr hsc₁.le)]
            exact mul_le_mul_of_nonneg_right (hb_bnd o) (norm_nonneg _)
        _ ≤ ‖(√c₁)⁻¹‖ₑ * eLpNorm f 2 μ :=
            eLpNorm_const_smul_le (c := (√c₁)⁻¹) (f := (f : α → E))
        _ = ENNReal.ofReal (√c₁)⁻¹ * eLpNorm f 2 μ := by
            rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr hsc₁.le)]
    rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal (inv_nonneg.mpr hsc₁.le),
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
      hnorm
  let B_clm : Lp E 2 μ →L[ℝ] Lp E 2 μ := LinearMap.mkContinuous B_lin (√c₁)⁻¹ hB_bdd
  let Binv_lin : Lp E 2 μ →ₗ[ℝ] Lp E 2 μ :=
    { toFun := Binv_fun
      map_add' := fun f g ↦ by
        rw [Lp.ext_iff]
        filter_upwards [hBinv_ae (f + g), hBinv_ae f, hBinv_ae g, Lp.coeFn_add f g,
          Lp.coeFn_add (Binv_fun f) (Binv_fun g)] with o hfg hf hg hadd1 hadd2
        simp only [hfg, hf, hg, hadd1, hadd2, Pi.add_apply, smul_add]
      map_smul' := fun c f ↦ by
        rw [Lp.ext_iff]
        filter_upwards [hBinv_ae (c • f), hBinv_ae f, Lp.coeFn_smul c f,
          Lp.coeFn_smul c (Binv_fun f)] with o hcf hf hsm1 hsm2
        simp only [RingHom.id_apply]
        rw [hcf, hsm1, Pi.smul_apply, hsm2, Pi.smul_apply, hf, smul_comm] }
  let Binv_clm : Lp E 2 μ →L[ℝ] Lp E 2 μ :=
    LinearMap.mkContinuous Binv_lin (√(max c₂ c₁)) (fun f ↦ by
      have hnorm : eLpNorm (Binv_fun f) 2 μ ≤ ENNReal.ofReal (√(max c₂ c₁)) * eLpNorm f 2 μ := by
        have hm1 : AEStronglyMeasurable (fun o ↦ √(w o) • (f : α → E) o) μ :=
          hbinv_meas.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)
        calc eLpNorm (Binv_fun f) 2 μ
            = eLpNorm (fun o ↦ √(w o) • (f : α → E) o) 2 μ := eLpNorm_congr_ae (hBinv_ae f)
          _ ≤ eLpNorm (√(max c₂ c₁) • (f : α → E)) 2 μ := by
              refine eLpNorm_mono_ae hm1 (Eventually.of_forall fun o ↦ ?_)
              change ‖√(w o) • (f : α → E) o‖ ≤ ‖√(max c₂ c₁) • (f : α → E) o‖
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
                Real.norm_of_nonneg (Real.sqrt_nonneg _)]
              exact mul_le_mul_of_nonneg_right
                (Real.sqrt_le_sqrt ((hw_bnd o).2.trans (le_max_left _ _))) (norm_nonneg _)
          _ ≤ ‖√(max c₂ c₁)‖ₑ * eLpNorm f 2 μ :=
              eLpNorm_const_smul_le (c := √(max c₂ c₁)) (f := (f : α → E))
          _ = ENNReal.ofReal (√(max c₂ c₁)) * eLpNorm f 2 μ := by
              rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)]
      rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
        ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
        hnorm)
  have hleft : ∀ f : Lp E 2 μ, Binv_clm (B_clm f) = f := fun f ↦ by
    rw [Lp.ext_iff]
    filter_upwards [hBinv_ae (B_fun f), hB_ae f] with o h1 h2
    have hpos : √(w o) ≠ 0 := (Real.sqrt_pos.mpr (hc₁.trans_le (hw_bnd o).1)).ne'
    rw [show (Binv_clm (B_clm f) : α → E) o = (Binv_fun (B_fun f) : α → E) o from rfl, h1, h2,
      smul_smul, mul_inv_cancel₀ hpos, one_smul]
  have hright : ∀ f : Lp E 2 μ, B_clm (Binv_clm f) = f := fun f ↦ by
    rw [Lp.ext_iff]
    filter_upwards [hB_ae (Binv_fun f), hBinv_ae f] with o h1 h2
    have hpos : √(w o) ≠ 0 := (Real.sqrt_pos.mpr (hc₁.trans_le (hw_bnd o).1)).ne'
    rw [show (B_clm (Binv_clm f) : α → E) o = (B_fun (Binv_fun f) : α → E) o from rfl, h1, h2,
      smul_smul, inv_mul_cancel₀ hpos, one_smul]
  let B : Lp E 2 μ ≃L[ℝ] Lp E 2 μ :=
    ContinuousLinearEquiv.equivOfInverse B_clm Binv_clm hleft hright
  have hB_symm_eq : ∀ x y : Lp E 2 μ, inner ℝ (B x) y = inner ℝ x (B y) := fun x y ↦ by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hB_ae x, hB_ae y] with o hx hy
    change inner ℝ ((B_fun x : α → E) o) ((y : α → E) o) =
      inner ℝ ((x : α → E) o) ((B_fun y : α → E) o)
    rw [hx, hy, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have hBinv_norm_sq : ∀ f : Lp E 2 μ, ‖B.symm f‖ ^ 2 = ∫ o, w o * ‖(f : α → E) o‖ ^ 2 ∂μ := by
    intro f
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hBinv_ae f] with o ho
    change inner ℝ ((Binv_fun f : α → E) o) ((Binv_fun f : α → E) o) =
      w o * ‖(f : α → E) o‖ ^ 2
    rw [real_inner_self_eq_norm_sq, ho, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hc₁.le.trans (hw_bnd o).1)]
  have hBγ_norm : ‖B γ‖ = √(∫ o, (w o)⁻¹ * ‖(γ : α → E) o‖ ^ 2 ∂μ) := by
    have heq : ‖B γ‖ ^ 2 = ∫ o, (w o)⁻¹ * ‖(γ : α → E) o‖ ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hB_ae γ] with o ho
      change inner ℝ ((B_fun γ : α → E) o) ((B_fun γ : α → E) o) =
        (w o)⁻¹ * ‖(γ : α → E) o‖ ^ 2
      rw [real_inner_self_eq_norm_sq, ho, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (hc₁.le.trans (hw_bnd o).1)]
    rw [← Real.sqrt_sq (norm_nonneg (B γ)), heq]
  refine ⟨B, hB_ae, hBinv_norm_sq, ?_⟩
  have hbud : (fun v : Lp E 2 μ ↦ ∫ o, w o * ‖(v : α → E) o‖ ^ 2 ∂μ) =
      fun v : Lp E 2 μ ↦ ‖B.symm v‖ ^ 2 := by
    ext v
    exact (hBinv_norm_sq v).symm
  rw [hbud, localSensitivityBudget_ellipsoid B hB_symm_eq γ, hBγ_norm]

/-- **Anisotropic coordinate-weighted metric sensitivity**: for a coordinate-dependent diagonal
metric $W(o) = \mathrm{diag}_{i \in \iota}(w_i(o))$ on $L^2(P_0; \bigoplus_{i \in \iota} E_i)$
with directional weights $0 < c_1 \le w_i(o) \le c_2$, displacement is priced differently across
coordinates $i \in \iota$, yielding sensitivity
$\sqrt{\int \sum_i w_i(o)^{-1} \|\gamma_i(o)\|^2 \, dP_0(o)}$ attained when $\gamma \ne 0$ at the
dual-weighted field $v^\star_i(o) = \|B \gamma\|^{-1} w_i(o)^{-1} \gamma_i(o)$. -/
theorem localSensitivityBudget_anisotropicCoordWeight {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] (w : ι → α → ℝ) (hw_meas : ∀ i, Measurable (w i))
    (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hw_bnd : ∀ i o, c₁ ≤ w i o ∧ w i o ≤ c₂)
    (γ : Lp (PiLp 2 E) 2 μ) :
    ∃ (B : Lp (PiLp 2 E) 2 μ ≃L[ℝ] Lp (PiLp 2 E) 2 μ),
      (∀ x y, inner ℝ (B x) y = inner ℝ x (B y)) ∧
      (∀ f : Lp (PiLp 2 E) 2 μ,
        (B f : α → PiLp 2 E) =ᵐ[μ] fun o ↦
          WithLp.toLp 2 (fun i ↦ (√(w i o))⁻¹ • (WithLp.ofLp ((f : α → PiLp 2 E) o)) i)) ∧
      (∀ f : Lp (PiLp 2 E) 2 μ,
        ‖B.symm f‖ ^ 2 =
          ∫ o, (∑ i : ι, w i o * ‖(WithLp.ofLp ((f : α → PiLp 2 E) o)) i‖ ^ 2) ∂μ) ∧
      localSensitivityBudget Set.univ
        (fun v : Lp (PiLp 2 E) 2 μ ↦
          ∫ o, (∑ i : ι, w i o * ‖(WithLp.ofLp ((v : α → PiLp 2 E) o)) i‖ ^ 2) ∂μ) γ =
        √(∫ o, (∑ i : ι, (w i o)⁻¹ * ‖(WithLp.ofLp ((γ : α → PiLp 2 E) o)) i‖ ^ 2) ∂μ) ∧
      (γ ≠ 0 →
        let vStar := ‖B γ‖⁻¹ • B (B γ)
        ‖B.symm vStar‖ ^ 2 = 1 ∧
          inner ℝ γ vStar =
            √(∫ o, (∑ i : ι, (w i o)⁻¹ * ‖(WithLp.ofLp ((γ : α → PiLp 2 E) o)) i‖ ^ 2) ∂μ) ∧
          (vStar : α → PiLp 2 E) =ᵐ[μ] fun o ↦
            WithLp.toLp 2
              (fun i ↦ (‖B γ‖⁻¹ * (w i o)⁻¹) • (WithLp.ofLp ((γ : α → PiLp 2 E) o)) i)) := by
  classical
  have hsingle_cont (i : ι) : Continuous (PiLp.single 2 i : E i → PiLp 2 E) := by
    refine (PiLp.continuous_toLp 2 E).comp (continuous_pi fun j ↦ ?_)
    by_cases hij : j = i
    · subst hij
      simpa only [Pi.single_eq_same] using continuous_id'
    · simpa only [Pi.single_eq_of_ne hij] using continuous_const
  have hptwise_norm {s : ι → α → ℝ} {C : ℝ} (hC : 0 ≤ C) (hbnd : ∀ i o, |s i o| ≤ C)
      (f : Lp (PiLp 2 E) 2 μ) (o : α) :
      ‖WithLp.toLp 2 (fun i ↦ s i o • (WithLp.ofLp ((f : α → PiLp 2 E) o)) i)‖ ≤
        C * ‖(f : α → PiLp 2 E) o‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)), PiLp.norm_sq_eq_of_L2]
    calc ∑ i : ι, ‖(WithLp.toLp 2 (fun i ↦ s i o • (WithLp.ofLp ((f : α → PiLp 2 E) o)) i)) i‖ ^ 2
        = ∑ i : ι, |s i o| ^ 2 * ‖(WithLp.ofLp ((f : α → PiLp 2 E) o)) i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change ‖s i o • (WithLp.ofLp ((f : α → PiLp 2 E) o)) i‖ ^ 2 = _
          rw [norm_smul, Real.norm_eq_abs, mul_pow]
      _ ≤ ∑ i : ι, C ^ 2 * ‖(WithLp.ofLp ((f : α → PiLp 2 E) o)) i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            ((sq_le_sq₀ (abs_nonneg _) hC).mpr (hbnd i o)) (sq_nonneg _)
      _ = C ^ 2 * ∑ i : ι, ‖(WithLp.ofLp ((f : α → PiLp 2 E) o)) i‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = (C * ‖(f : α → PiLp 2 E) o‖) ^ 2 := by
          rw [← PiLp.norm_sq_eq_of_L2 E ((f : α → PiLp 2 E) o), mul_pow]
  have hdiag_memLp {s : ι → α → ℝ} {C : ℝ} (hs : ∀ i, Measurable (s i)) (hC : 0 ≤ C)
      (hbnd : ∀ i o, |s i o| ≤ C) (f : Lp (PiLp 2 E) 2 μ) :
      MemLp (fun o ↦ WithLp.toLp 2 (fun i ↦ s i o • (WithLp.ofLp ((f : α → PiLp 2 E) o)) i))
        2 μ := by
    have hmeas_sum : AEStronglyMeasurable
        (fun o ↦ ∑ i : ι, PiLp.single 2 i (s i o • (WithLp.ofLp ((f : α → PiLp 2 E) o)) i)) μ := by
      refine Finset.univ.aestronglyMeasurable_fun_sum fun i _ ↦ ?_
      have hcoord : AEStronglyMeasurable (fun o ↦ (WithLp.ofLp ((f : α → PiLp 2 E) o)) i) μ :=
        (PiLp.continuous_apply 2 E i).comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)
      exact (hsingle_cont i).comp_aestronglyMeasurable ((hs i).aestronglyMeasurable.smul hcoord)
    have hsum_eq : (fun o ↦ ∑ i : ι,
          PiLp.single 2 i (s i o • (WithLp.ofLp ((f : α → PiLp 2 E) o)) i)) =
        fun o ↦ WithLp.toLp 2 (fun i ↦ s i o • (WithLp.ofLp ((f : α → PiLp 2 E) o)) i) := by
      ext o j
      have hproj := map_sum (PiLp.projₗ 2 E (𝕜 := ℝ) j)
        (fun i ↦ PiLp.single 2 i (s i o • (WithLp.ofLp ((f : α → PiLp 2 E) o)) i)) Finset.univ
      change (PiLp.projₗ 2 E (𝕜 := ℝ) j
        (∑ i : ι, PiLp.single 2 i (s i o • (WithLp.ofLp ((f : α → PiLp 2 E) o)) i))) = _
      rw [hproj, Finset.sum_eq_single j]
      · exact PiLp.single_eq_same 2 j _
      · intro i _ hij
        exact PiLp.single_eq_of_ne' 2 hij _
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    exact (Lp.memLp f).of_le_mul (c := C) (hsum_eq ▸ hmeas_sum)
      (Eventually.of_forall (hptwise_norm hC hbnd f))
  let mkDiagCLM (s : ι → α → ℝ) (hs : ∀ i, Measurable (s i)) (C : ℝ) (hC : 0 ≤ C)
      (hbnd : ∀ i o, |s i o| ≤ C) : Lp (PiLp 2 E) 2 μ →L[ℝ] Lp (PiLp 2 E) 2 μ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ (hdiag_memLp hs hC hbnd f).toLp _
        map_add' := fun f g ↦ by
          rw [Lp.ext_iff]
          filter_upwards [(hdiag_memLp hs hC hbnd (f + g)).coeFn_toLp,
            (hdiag_memLp hs hC hbnd f).coeFn_toLp, (hdiag_memLp hs hC hbnd g).coeFn_toLp,
            Lp.coeFn_add f g,
            Lp.coeFn_add ((hdiag_memLp hs hC hbnd f).toLp _)
              ((hdiag_memLp hs hC hbnd g).toLp _)] with o hfg hf hg hadd1 hadd2
          rw [hfg, hadd2, Pi.add_apply, hf, hg, hadd1]
          ext i
          simp only [Pi.add_apply, PiLp.add_apply, smul_add]
        map_smul' := fun c f ↦ by
          rw [Lp.ext_iff]
          filter_upwards [(hdiag_memLp hs hC hbnd (c • f)).coeFn_toLp,
            (hdiag_memLp hs hC hbnd f).coeFn_toLp, Lp.coeFn_smul c f,
            Lp.coeFn_smul c ((hdiag_memLp hs hC hbnd f).toLp _)] with o hcf hf hsm1 hsm2
          simp only [RingHom.id_apply]
          rw [hcf, hsm1, Pi.smul_apply, hsm2, Pi.smul_apply, hf]
          ext i
          exact smul_comm (s i o) c ((WithLp.ofLp ((f : α → PiLp 2 E) o)) i) }
      C
      (fun f ↦ by
        have hnorm : eLpNorm ((hdiag_memLp hs hC hbnd f).toLp _) 2 μ ≤
            ENNReal.ofReal C * eLpNorm f 2 μ := by
          calc eLpNorm ((hdiag_memLp hs hC hbnd f).toLp _) 2 μ
              = eLpNorm (fun o ↦ WithLp.toLp 2
                  (fun i ↦ s i o • (WithLp.ofLp ((f : α → PiLp 2 E) o)) i)) 2 μ :=
                eLpNorm_congr_ae (hdiag_memLp hs hC hbnd f).coeFn_toLp
            _ ≤ eLpNorm (C • (f : α → PiLp 2 E)) 2 μ := by
                refine eLpNorm_mono_ae (hdiag_memLp hs hC hbnd f).aestronglyMeasurable
                  (Eventually.of_forall fun o ↦ ?_)
                change ‖WithLp.toLp 2 (fun i ↦ s i o • (WithLp.ofLp ((f : α → PiLp 2 E) o)) i)‖ ≤
                  ‖C • (f : α → PiLp 2 E) o‖
                rw [norm_smul, Real.norm_of_nonneg hC]
                exact hptwise_norm hC hbnd f o
            _ ≤ ‖C‖ₑ * eLpNorm f 2 μ := eLpNorm_const_smul_le
            _ = ENNReal.ofReal C * eLpNorm f 2 μ := by rw [Real.eNorm_eq_ofReal hC]
        calc ‖(hdiag_memLp hs hC hbnd f).toLp _‖
            = (eLpNorm ((hdiag_memLp hs hC hbnd f).toLp _) 2 μ).toReal := Lp.norm_def _
          _ ≤ (ENNReal.ofReal C * eLpNorm f 2 μ).toReal :=
              ENNReal.toReal_mono
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hnorm
          _ = C * ‖f‖ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, Lp.norm_def])
  let b : ι → α → ℝ := fun i o ↦ (√(w i o))⁻¹
  let binv : ι → α → ℝ := fun i o ↦ √(w i o)
  have hb_meas : ∀ i, Measurable (b i) :=
    fun i ↦ (Real.continuous_sqrt.measurable.comp (hw_meas i)).inv
  have hbinv_meas : ∀ i, Measurable (binv i) :=
    fun i ↦ Real.continuous_sqrt.measurable.comp (hw_meas i)
  have hsc₁ : 0 < √c₁ := Real.sqrt_pos.mpr hc₁
  have hb_bnd : ∀ i o, |b i o| ≤ (√c₁)⁻¹ := fun i o ↦ by
    have hwo : c₁ ≤ w i o := (hw_bnd i o).1
    have hpos : 0 < b i o := inv_pos.mpr (Real.sqrt_pos.mpr (hc₁.trans_le hwo))
    rw [abs_of_pos hpos]
    exact inv_anti₀ hsc₁ (Real.sqrt_le_sqrt hwo)
  have hbinv_bnd : ∀ i o, |binv i o| ≤ √(max c₂ c₁) := fun i o ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((hw_bnd i o).2.trans (le_max_left _ _))
  let B_clm := mkDiagCLM b hb_meas (√c₁)⁻¹ (inv_nonneg.mpr hsc₁.le) hb_bnd
  let Binv_clm := mkDiagCLM binv hbinv_meas (√(max c₂ c₁)) (Real.sqrt_nonneg _) hbinv_bnd
  have hB_ae (f : Lp (PiLp 2 E) 2 μ) :
      (B_clm f : α → PiLp 2 E) =ᵐ[μ] fun o ↦
        WithLp.toLp 2 (fun i ↦ (√(w i o))⁻¹ • (WithLp.ofLp ((f : α → PiLp 2 E) o)) i) :=
    (hdiag_memLp hb_meas (inv_nonneg.mpr hsc₁.le) hb_bnd f).coeFn_toLp
  have hBinv_ae (f : Lp (PiLp 2 E) 2 μ) :
      (Binv_clm f : α → PiLp 2 E) =ᵐ[μ] fun o ↦
        WithLp.toLp 2 (fun i ↦ √(w i o) • (WithLp.ofLp ((f : α → PiLp 2 E) o)) i) :=
    (hdiag_memLp hbinv_meas (Real.sqrt_nonneg _) hbinv_bnd f).coeFn_toLp
  have hleft : ∀ f : Lp (PiLp 2 E) 2 μ, Binv_clm (B_clm f) = f := fun f ↦ by
    rw [Lp.ext_iff]
    filter_upwards [hBinv_ae (B_clm f), hB_ae f] with o h1 h2
    rw [h1, h2]
    ext i
    have hpos : √(w i o) ≠ 0 := (Real.sqrt_pos.mpr (hc₁.trans_le (hw_bnd i o).1)).ne'
    change √(w i o) • ((√(w i o))⁻¹ • (WithLp.ofLp ((f : α → PiLp 2 E) o)) i) = _
    rw [smul_smul, mul_inv_cancel₀ hpos, one_smul]
  have hright : ∀ f : Lp (PiLp 2 E) 2 μ, B_clm (Binv_clm f) = f := fun f ↦ by
    rw [Lp.ext_iff]
    filter_upwards [hB_ae (Binv_clm f), hBinv_ae f] with o h1 h2
    rw [h1, h2]
    ext i
    have hpos : √(w i o) ≠ 0 := (Real.sqrt_pos.mpr (hc₁.trans_le (hw_bnd i o).1)).ne'
    change (√(w i o))⁻¹ • (√(w i o) • (WithLp.ofLp ((f : α → PiLp 2 E) o)) i) = _
    rw [smul_smul, inv_mul_cancel₀ hpos, one_smul]
  let B : Lp (PiLp 2 E) 2 μ ≃L[ℝ] Lp (PiLp 2 E) 2 μ :=
    ContinuousLinearEquiv.equivOfInverse B_clm Binv_clm hleft hright
  have hB_symm_eq : ∀ x y : Lp (PiLp 2 E) 2 μ, inner ℝ (B x) y = inner ℝ x (B y) := fun x y ↦ by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hB_ae x, hB_ae y] with o hx hy
    change inner ℝ ((B_clm x : α → PiLp 2 E) o) ((y : α → PiLp 2 E) o) =
      inner ℝ ((x : α → PiLp 2 E) o) ((B_clm y : α → PiLp 2 E) o)
    rw [hx, hy, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change inner ℝ ((√(w i o))⁻¹ • (WithLp.ofLp ((x : α → PiLp 2 E) o)) i)
        ((WithLp.ofLp ((y : α → PiLp 2 E) o)) i) =
      inner ℝ ((WithLp.ofLp ((x : α → PiLp 2 E) o)) i)
        ((√(w i o))⁻¹ • (WithLp.ofLp ((y : α → PiLp 2 E) o)) i)
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have hBinv_norm_sq : ∀ f : Lp (PiLp 2 E) 2 μ,
      ‖B.symm f‖ ^ 2 =
        ∫ o, (∑ i : ι, w i o * ‖(WithLp.ofLp ((f : α → PiLp 2 E) o)) i‖ ^ 2) ∂μ := by
    intro f
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hBinv_ae f] with o ho
    change inner ℝ ((Binv_clm f : α → PiLp 2 E) o) ((Binv_clm f : α → PiLp 2 E) o) =
      ∑ i : ι, w i o * ‖(WithLp.ofLp ((f : α → PiLp 2 E) o)) i‖ ^ 2
    rw [real_inner_self_eq_norm_sq, ho, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖√(w i o) • (WithLp.ofLp ((f : α → PiLp 2 E) o)) i‖ ^ 2 =
      w i o * ‖(WithLp.ofLp ((f : α → PiLp 2 E) o)) i‖ ^ 2
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hc₁.le.trans (hw_bnd i o).1)]
  have hBγ_norm :
      ‖B γ‖ = √(∫ o, (∑ i : ι, (w i o)⁻¹ * ‖(WithLp.ofLp ((γ : α → PiLp 2 E) o)) i‖ ^ 2) ∂μ) := by
    have heq : ‖B γ‖ ^ 2 =
        ∫ o, (∑ i : ι, (w i o)⁻¹ * ‖(WithLp.ofLp ((γ : α → PiLp 2 E) o)) i‖ ^ 2) ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hB_ae γ] with o ho
      change inner ℝ ((B_clm γ : α → PiLp 2 E) o) ((B_clm γ : α → PiLp 2 E) o) =
        ∑ i : ι, (w i o)⁻¹ * ‖(WithLp.ofLp ((γ : α → PiLp 2 E) o)) i‖ ^ 2
      rw [real_inner_self_eq_norm_sq, ho, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖(√(w i o))⁻¹ • (WithLp.ofLp ((γ : α → PiLp 2 E) o)) i‖ ^ 2 =
        (w i o)⁻¹ * ‖(WithLp.ofLp ((γ : α → PiLp 2 E) o)) i‖ ^ 2
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (hc₁.le.trans (hw_bnd i o).1)]
    rw [← Real.sqrt_sq (norm_nonneg (B γ)), heq]
  have hsens : localSensitivityBudget Set.univ
      (fun v : Lp (PiLp 2 E) 2 μ ↦
        ∫ o, (∑ i : ι, w i o * ‖(WithLp.ofLp ((v : α → PiLp 2 E) o)) i‖ ^ 2) ∂μ) γ =
      √(∫ o, (∑ i : ι, (w i o)⁻¹ * ‖(WithLp.ofLp ((γ : α → PiLp 2 E) o)) i‖ ^ 2) ∂μ) := by
    have hbud : (fun v : Lp (PiLp 2 E) 2 μ ↦
          ∫ o, (∑ i : ι, w i o * ‖(WithLp.ofLp ((v : α → PiLp 2 E) o)) i‖ ^ 2) ∂μ) =
        fun v : Lp (PiLp 2 E) 2 μ ↦ ‖B.symm v‖ ^ 2 := by
      ext v
      exact (hBinv_norm_sq v).symm
    rw [hbud, localSensitivityBudget_ellipsoid B hB_symm_eq γ, hBγ_norm]
  refine ⟨B, hB_symm_eq, hB_ae, hBinv_norm_sq, hsens, fun hγ ↦ ?_⟩
  intro vStar
  obtain ⟨hv1, _, hv3⟩ := localSensitivityBudget_ellipsoid_attained B hB_symm_eq hγ
  refine ⟨hv1, hv3.trans hBγ_norm, ?_⟩
  filter_upwards [Lp.coeFn_smul (‖B γ‖⁻¹) (B (B γ)), hB_ae (B γ), hB_ae γ] with o hsm hBB hB1
  rw [show (vStar : α → PiLp 2 E) o = ((‖B γ‖⁻¹ • B (B γ) : Lp (PiLp 2 E) 2 μ) : α → PiLp 2 E) o
    from rfl, hsm, Pi.smul_apply, show (B (B γ) : α → PiLp 2 E) o = (B_clm (B γ) : α → PiLp 2 E) o
    from rfl, hBB, show (B γ : α → PiLp 2 E) o = (B_clm γ : α → PiLp 2 E) o from rfl, hB1]
  ext i
  simp only [PiLp.smul_apply]
  change ‖B γ‖⁻¹ • ((√(w i o))⁻¹ • ((√(w i o))⁻¹ • (WithLp.ofLp ((γ : α → PiLp 2 E) o)) i)) =
    (‖B γ‖⁻¹ * (w i o)⁻¹) • (WithLp.ofLp ((γ : α → PiLp 2 E) o)) i
  rw [smul_smul, smul_smul, mul_assoc, ← mul_inv, Real.mul_self_sqrt (hc₁.le.trans (hw_bnd i o).1)]

end WeightedEllipsoid

end Papers.arxiv_2606_04276
