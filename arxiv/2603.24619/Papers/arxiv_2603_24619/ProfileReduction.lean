module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Lela, "The Born Rule as the Unique
   Refinement-Stable Induced Weight on Robust Record Sectors", arXiv:2603.24619 (v1),
   https://arxiv.org/abs/2603.24619. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2603_24619.Framework

/-!
# Profile Reduction and Structural Conditions

This module formalizes Sections 3 and 4 of Marko Lela, *"The Born Rule as the Unique
Refinement-Stable Induced Weight on Robust Record Sectors"* (`arXiv:2603.24619v1`).

## Main declarations

- `RecordLayer.binaryRefinementSet`: Admissible binary refinement profile space `D(Π_R Ψ)` of
  realized projected-norm pairs `(‖Π_{R₁} Ψ‖, ‖Π_{R₂} Ψ‖)` together with the trivial self-profile
  `(‖Π_R Ψ‖, 0)`.
- `RecordLayer.BinaryRefinementEquiv`: Binary-profile equivalence `(Ψ, R) ~ (Ψ', R')` defined by
  equality of admissible binary refinement profile spaces.
- `RecordLayer.HasInternalEquivalence`: The internal equivalence principle requiring
  binary-profile-equivalent pairs to carry equal induced weights.
- `RecordLayer.IsBinarySaturated`: Admissible binary saturation requiring every norm-compatible
  binary split `r₁^2 + r₂^2 = ‖Π_R Ψ‖^2` to be realized by an admissible orthogonal refinement.
- `RecordLayer.binaryRefinementEquiv_iff_norm_eq`: Norm classification of admissible binary
  refinement profiles under admissible binary saturation.
- `RecordLayer.realizedNormSet` and `RecordLayer.realizedNormSet_eq_Ici`: Realized projected norm
  domain and its identification with `[0, ∞)` on any non-degenerate record layer.
- `RecordLayer.normReducedWeight`, `RecordLayer.inducedWeight_eq_normReducedWeight`, and
  `RecordLayer.normReducedWeight_pythagorean`: Reduction of induced weight to a one-variable
  non-negative function `g : ℝ → ℝ` satisfying `g(√(r₁^2 + r₂^2)) = g(r₁) + g(r₂)`.

## Source correspondence

- Admissible binary refinement profile space: `RecordLayer.binaryRefinementSet`
- Binary profile equivalence: `RecordLayer.BinaryRefinementEquiv`
- `\label{prop:norm-determines-profile}`: `RecordLayer.binaryRefinementEquiv_iff_norm_eq`
- `\label{cor:norm-reduced-weight}`: `RecordLayer.exists_normReducedWeight`
- `\label{cond:internal-equivalence}`: `RecordLayer.HasInternalEquivalence`
- `\label{cond:binary-saturation}`: `RecordLayer.IsBinarySaturated`
- `\label{eq:quadratic-functional-equation}`: `RecordLayer.normReducedWeight_pythagorean`
-/

public section

namespace Papers.arxiv_2603_24619

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

section ProfileSpace

/-- Admissible binary refinement profile space of `projectedComponent R Ψ`, consisting of all
pairs `(‖projectedComponent R₁ Ψ‖, ‖projectedComponent R₂ Ψ‖)` realized by admissible orthogonal
refinements `R = R₁ ⊕ R₂` relative to `Ψ`, together with the trivial self-profile
`(‖projectedComponent R Ψ‖, 0)`. -/
def RecordLayer.binaryRefinementSet (L : RecordLayer 𝕜 H Ω) (Ψ : H)
    (R : ClosedSubmodule 𝕜 H) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ |
    (∃ R₁ R₂ : ClosedSubmodule 𝕜 H, L.IsAdmissibleRefinement Ψ R R₁ R₂ ∧
      ‖projectedComponent R₁ Ψ‖ = p.1 ∧ ‖projectedComponent R₂ Ψ‖ = p.2) ∨
    (p.1 = ‖projectedComponent R Ψ‖ ∧ p.2 = 0) }

/-- Membership characterization for `RecordLayer.binaryRefinementSet`. -/
@[simp]
theorem RecordLayer.mem_binaryRefinementSet_iff (L : RecordLayer 𝕜 H Ω) (Ψ : H)
    (R : ClosedSubmodule 𝕜 H) (p : ℝ × ℝ) :
    p ∈ L.binaryRefinementSet Ψ R ↔
      (∃ R₁ R₂ : ClosedSubmodule 𝕜 H, L.IsAdmissibleRefinement Ψ R R₁ R₂ ∧
        ‖projectedComponent R₁ Ψ‖ = p.1 ∧ ‖projectedComponent R₂ Ψ‖ = p.2) ∨
      (p.1 = ‖projectedComponent R Ψ‖ ∧ p.2 = 0) := by
  rfl

/-- The trivial self-profile `(‖projectedComponent R Ψ‖, 0)` always belongs to
`L.binaryRefinementSet Ψ R`. -/
theorem RecordLayer.self_zero_mem_binaryRefinementSet (L : RecordLayer 𝕜 H Ω) (Ψ : H)
    (R : ClosedSubmodule 𝕜 H) :
    (‖projectedComponent R Ψ‖, (0 : ℝ)) ∈ L.binaryRefinementSet Ψ R := by
  exact Or.inr ⟨rfl, rfl⟩

/-- Every pair in `L.binaryRefinementSet Ψ R` has non-negative coordinates. -/
theorem RecordLayer.nonneg_of_mem_binaryRefinementSet (L : RecordLayer 𝕜 H Ω) {Ψ : H}
    {R : ClosedSubmodule 𝕜 H} {p : ℝ × ℝ} (hp : p ∈ L.binaryRefinementSet Ψ R) :
    0 ≤ p.1 ∧ 0 ≤ p.2 := by
  rcases hp with ⟨_, _, _, h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨h₁ ▸ norm_nonneg _, h₂ ▸ norm_nonneg _⟩
  · exact ⟨h₁ ▸ norm_nonneg _, h₂ ▸ le_rfl⟩

/-- Every pair `(r₁, r₂)` in `L.binaryRefinementSet Ψ R` satisfies the Pythagorean relation
`r₁ ^ 2 + r₂ ^ 2 = ‖projectedComponent R Ψ‖ ^ 2`. -/
theorem RecordLayer.sq_add_sq_eq_of_mem_binaryRefinementSet (L : RecordLayer 𝕜 H Ω) {Ψ : H}
    {R : ClosedSubmodule 𝕜 H} {p : ℝ × ℝ} (hp : p ∈ L.binaryRefinementSet Ψ R) :
    p.1 ^ 2 + p.2 ^ 2 = ‖projectedComponent R Ψ‖ ^ 2 := by
  rcases hp with ⟨R₁, R₂, hRef, h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [← h₁, ← h₂, norm_sq_projectedComponent_of_isAdmissibleRefinement L hRef]
  · simp [h₁, h₂]

/-- Binary-profile equivalence between pairs `(Ψ, R)` and `(Ψ', R')`, defined as equality of
their admissible binary refinement profile spaces. -/
def RecordLayer.BinaryRefinementEquiv (L : RecordLayer 𝕜 H Ω) (Ψ : H)
    (R : ClosedSubmodule 𝕜 H) (Ψ' : H) (R' : ClosedSubmodule 𝕜 H) : Prop :=
  L.binaryRefinementSet Ψ R = L.binaryRefinementSet Ψ' R'

/-- Characterization of `RecordLayer.BinaryRefinementEquiv`. -/
theorem RecordLayer.binaryRefinementEquiv_iff (L : RecordLayer 𝕜 H Ω) (Ψ : H)
    (R : ClosedSubmodule 𝕜 H) (Ψ' : H) (R' : ClosedSubmodule 𝕜 H) :
    L.BinaryRefinementEquiv Ψ R Ψ' R' ↔
      L.binaryRefinementSet Ψ R = L.binaryRefinementSet Ψ' R' := by
  rfl

/-- Reflexivity of `RecordLayer.BinaryRefinementEquiv`. -/
theorem RecordLayer.binaryRefinementEquiv_refl (L : RecordLayer 𝕜 H Ω) (Ψ : H)
    (R : ClosedSubmodule 𝕜 H) :
    L.BinaryRefinementEquiv Ψ R Ψ R := by
  rfl

/-- Symmetry of `RecordLayer.BinaryRefinementEquiv`. -/
theorem RecordLayer.binaryRefinementEquiv_symm (L : RecordLayer 𝕜 H Ω) {Ψ Ψ' : H}
    {R R' : ClosedSubmodule 𝕜 H} (h : L.BinaryRefinementEquiv Ψ R Ψ' R') :
    L.BinaryRefinementEquiv Ψ' R' Ψ R := by
  exact Eq.symm h

/-- Transitivity of `RecordLayer.BinaryRefinementEquiv`. -/
theorem RecordLayer.binaryRefinementEquiv_trans (L : RecordLayer 𝕜 H Ω) {Ψ₁ Ψ₂ Ψ₃ : H}
    {R₁ R₂ R₃ : ClosedSubmodule 𝕜 H} (h₁₂ : L.BinaryRefinementEquiv Ψ₁ R₁ Ψ₂ R₂)
    (h₂₃ : L.BinaryRefinementEquiv Ψ₂ R₂ Ψ₃ R₃) :
    L.BinaryRefinementEquiv Ψ₁ R₁ Ψ₃ R₃ := by
  exact Eq.trans h₁₂ h₂₃

end ProfileSpace

section StructuralConditions

/-- Internal equivalence principle: binary-profile-equivalent pairs `(Ψ, R)` and `(Ψ', R')`
of states in `L.states` and robust record sectors carry the same induced weight. -/
def RecordLayer.HasInternalEquivalence (L : RecordLayer 𝕜 H Ω) : Prop :=
  ∀ ⦃Ψ Ψ' : H⦄, Ψ ∈ L.states → Ψ' ∈ L.states → ∀ ⦃R R' : ClosedSubmodule 𝕜 H⦄,
    L.IsRobustSector R → L.IsRobustSector R' → L.BinaryRefinementEquiv Ψ R Ψ' R' →
    L.inducedWeight Ψ R = L.inducedWeight Ψ' R'

/-- Characterization of `RecordLayer.HasInternalEquivalence`. -/
theorem RecordLayer.hasInternalEquivalence_iff (L : RecordLayer 𝕜 H Ω) :
    L.HasInternalEquivalence ↔
      ∀ ⦃Ψ Ψ' : H⦄, Ψ ∈ L.states → Ψ' ∈ L.states → ∀ ⦃R R' : ClosedSubmodule 𝕜 H⦄,
        L.IsRobustSector R → L.IsRobustSector R' → L.BinaryRefinementEquiv Ψ R Ψ' R' →
        L.inducedWeight Ψ R = L.inducedWeight Ψ' R' := by
  rfl

/-- Admissible binary saturation: for every state `Ψ ∈ L.states`, every robust record sector
`R`, and every pair `r₁, r₂ ≥ 0` with `r₁ ^ 2 + r₂ ^ 2 = ‖projectedComponent R Ψ‖ ^ 2`, there
exists an admissible orthogonal refinement `R = R₁ ⊕ R₂` realizing `(r₁, r₂)`. -/
def RecordLayer.IsBinarySaturated (L : RecordLayer 𝕜 H Ω) : Prop :=
  ∀ ⦃Ψ : H⦄, Ψ ∈ L.states → ∀ ⦃R : ClosedSubmodule 𝕜 H⦄, L.IsRobustSector R →
    ∀ ⦃r₁ r₂ : ℝ⦄, 0 ≤ r₁ → 0 ≤ r₂ → r₁ ^ 2 + r₂ ^ 2 = ‖projectedComponent R Ψ‖ ^ 2 →
    ∃ R₁ R₂ : ClosedSubmodule 𝕜 H, L.IsAdmissibleRefinement Ψ R R₁ R₂ ∧
      ‖projectedComponent R₁ Ψ‖ = r₁ ∧ ‖projectedComponent R₂ Ψ‖ = r₂

/-- Characterization of `RecordLayer.IsBinarySaturated`. -/
theorem RecordLayer.isBinarySaturated_iff (L : RecordLayer 𝕜 H Ω) :
    L.IsBinarySaturated ↔
      ∀ ⦃Ψ : H⦄, Ψ ∈ L.states → ∀ ⦃R : ClosedSubmodule 𝕜 H⦄, L.IsRobustSector R →
        ∀ ⦃r₁ r₂ : ℝ⦄, 0 ≤ r₁ → 0 ≤ r₂ → r₁ ^ 2 + r₂ ^ 2 = ‖projectedComponent R Ψ‖ ^ 2 →
        ∃ R₁ R₂ : ClosedSubmodule 𝕜 H, L.IsAdmissibleRefinement Ψ R R₁ R₂ ∧
          ‖projectedComponent R₁ Ψ‖ = r₁ ∧ ‖projectedComponent R₂ Ψ‖ = r₂ := by
  rfl

end StructuralConditions

section NormReduction

/-- Under admissible binary saturation, `L.binaryRefinementSet Ψ R` consists precisely of all
non-negative pairs `(r₁, r₂)` satisfying `r₁ ^ 2 + r₂ ^ 2 = ‖projectedComponent R Ψ‖ ^ 2`. -/
theorem RecordLayer.mem_binaryRefinementSet_iff_of_isBinarySaturated (L : RecordLayer 𝕜 H Ω)
    (hSat : L.IsBinarySaturated) {Ψ : H} (hΨ : Ψ ∈ L.states) {R : ClosedSubmodule 𝕜 H}
    (hR : L.IsRobustSector R) (r₁ r₂ : ℝ) :
    (r₁, r₂) ∈ L.binaryRefinementSet Ψ R ↔
      0 ≤ r₁ ∧ 0 ≤ r₂ ∧ r₁ ^ 2 + r₂ ^ 2 = ‖projectedComponent R Ψ‖ ^ 2 := by
  constructor
  · intro hp
    exact ⟨(L.nonneg_of_mem_binaryRefinementSet hp).1,
      (L.nonneg_of_mem_binaryRefinementSet hp).2,
      L.sq_add_sq_eq_of_mem_binaryRefinementSet hp⟩
  · rintro ⟨hr₁, hr₂, hSq⟩
    exact Or.inl (hSat hΨ hR hr₁ hr₂ hSq)

/-- Under admissible binary saturation, two pairs `(Ψ, R)` and `(Ψ', R')` are
binary-profile-equivalent if and only if their projected components have equal norms. -/
theorem RecordLayer.binaryRefinementEquiv_iff_norm_eq (L : RecordLayer 𝕜 H Ω)
    (hSat : L.IsBinarySaturated) {Ψ Ψ' : H} (hΨ : Ψ ∈ L.states) (hΨ' : Ψ' ∈ L.states)
    {R R' : ClosedSubmodule 𝕜 H} (hR : L.IsRobustSector R) (hR' : L.IsRobustSector R') :
    L.BinaryRefinementEquiv Ψ R Ψ' R' ↔
      ‖projectedComponent R Ψ‖ = ‖projectedComponent R' Ψ'‖ := by
  rw [RecordLayer.binaryRefinementEquiv_iff]
  constructor
  · intro hEq
    have hMem : (‖projectedComponent R Ψ‖, (0 : ℝ)) ∈ L.binaryRefinementSet Ψ' R' :=
      hEq ▸ L.self_zero_mem_binaryRefinementSet Ψ R
    have hSq : ‖projectedComponent R Ψ‖ ^ 2 + (0 : ℝ) ^ 2 = ‖projectedComponent R' Ψ'‖ ^ 2 :=
      L.sq_add_sq_eq_of_mem_binaryRefinementSet hMem
    simpa [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] using hSq
  · intro hNorm
    ext ⟨r₁, r₂⟩
    rw [L.mem_binaryRefinementSet_iff_of_isBinarySaturated hSat hΨ hR,
      L.mem_binaryRefinementSet_iff_of_isBinarySaturated hSat hΨ' hR', hNorm]

/-- Set of realized projected norms `‖projectedComponent R Ψ‖` as `Ψ` ranges over `L.states` and
`R` ranges over robust record sectors. -/
def RecordLayer.realizedNormSet (L : RecordLayer 𝕜 H Ω) : Set ℝ :=
  { r : ℝ | ∃ Ψ ∈ L.states, ∃ R : ClosedSubmodule 𝕜 H,
    L.IsRobustSector R ∧ ‖projectedComponent R Ψ‖ = r }

/-- Membership characterization for `RecordLayer.realizedNormSet`. -/
@[simp]
theorem RecordLayer.mem_realizedNormSet_iff (L : RecordLayer 𝕜 H Ω) (r : ℝ) :
    r ∈ L.realizedNormSet ↔ ∃ Ψ ∈ L.states, ∃ R : ClosedSubmodule 𝕜 H,
      L.IsRobustSector R ∧ ‖projectedComponent R Ψ‖ = r := by
  rfl

/-- On any non-degenerate admissible Hilbert record layer (having at least one state `Ψ₀ ∈ L.states`
and robust record sector `R₀` with `projectedComponent R₀ Ψ₀ ≠ 0`), positive scaling closure
implies that `L.realizedNormSet` equals `[0, ∞)`. -/
theorem RecordLayer.realizedNormSet_eq_Ici (L : RecordLayer 𝕜 H Ω)
    (hNondeg : ∃ Ψ₀ ∈ L.states, ∃ R₀ : ClosedSubmodule 𝕜 H,
      L.IsRobustSector R₀ ∧ projectedComponent R₀ Ψ₀ ≠ 0) :
    L.realizedNormSet = Set.Ici 0 := by
  ext r
  rw [RecordLayer.mem_realizedNormSet_iff, Set.mem_Ici]
  constructor
  · rintro ⟨_, _, _, _, rfl⟩
    exact norm_nonneg _
  · intro hr
    obtain ⟨Ψ₀, hΨ₀, R₀, hR₀, hφ₀⟩ := hNondeg
    have hNormPos : 0 < ‖projectedComponent R₀ Ψ₀‖ := norm_pos_iff.mpr hφ₀
    have hc : 0 ≤ r / ‖projectedComponent R₀ Ψ₀‖ := div_nonneg hr hNormPos.le
    refine ⟨((r / ‖projectedComponent R₀ Ψ₀‖ : ℝ) : 𝕜) • Ψ₀, L.smul_mem_states hΨ₀ hc,
      R₀, hR₀, ?_⟩
    rw [projectedComponent_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc,
      div_mul_cancel₀ r hNormPos.ne']

/-- One-variable norm-reduced weight function `g : ℝ → ℝ` sending a realized norm `r` to the
induced weight `L.inducedWeight Ψ R` of a representative pair `(Ψ, R)` with
`‖projectedComponent R Ψ‖ = r`, and `0` outside the realized norm domain. -/
noncomputable def RecordLayer.normReducedWeight (L : RecordLayer 𝕜 H Ω) (r : ℝ) : ℝ := by
  classical
  exact if h : ∃ Ψ : H, ∃ R : ClosedSubmodule 𝕜 H,
      Ψ ∈ L.states ∧ L.IsRobustSector R ∧ ‖projectedComponent R Ψ‖ = r then
    L.inducedWeight h.choose h.choose_spec.choose
  else 0

/-- The norm-reduced weight function takes non-negative values everywhere. -/
theorem RecordLayer.normReducedWeight_nonneg (L : RecordLayer 𝕜 H Ω) (r : ℝ) :
    0 ≤ L.normReducedWeight r := by
  classical
  rw [RecordLayer.normReducedWeight]
  by_cases h : ∃ Ψ : H, ∃ R : ClosedSubmodule 𝕜 H,
      Ψ ∈ L.states ∧ L.IsRobustSector R ∧ ‖projectedComponent R Ψ‖ = r
  · simp only [h, ↓reduceDIte]
    exact L.inducedWeight_nonneg h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1
  · simp only [h, ↓reduceDIte, le_rfl]

/-- Under internal equivalence and admissible binary saturation, the induced weight of every
pair `(Ψ, R)` depends only on `‖projectedComponent R Ψ‖` via `L.normReducedWeight`. -/
theorem RecordLayer.inducedWeight_eq_normReducedWeight (L : RecordLayer 𝕜 H Ω)
    (hEq : L.HasInternalEquivalence) (hSat : L.IsBinarySaturated)
    {Ψ : H} (hΨ : Ψ ∈ L.states) {R : ClosedSubmodule 𝕜 H} (hR : L.IsRobustSector R) :
    L.inducedWeight Ψ R = L.normReducedWeight ‖projectedComponent R Ψ‖ := by
  classical
  have h : ∃ Ψ' : H, ∃ R' : ClosedSubmodule 𝕜 H,
      Ψ' ∈ L.states ∧ L.IsRobustSector R' ∧
        ‖projectedComponent R' Ψ'‖ = ‖projectedComponent R Ψ‖ :=
    ⟨Ψ, R, hΨ, hR, rfl⟩
  rw [RecordLayer.normReducedWeight]
  simp only [h, ↓reduceDIte]
  have hΨ' := h.choose_spec.choose_spec.1
  have hR' := h.choose_spec.choose_spec.2.1
  have hNorm := h.choose_spec.choose_spec.2.2
  exact hEq hΨ hΨ' hR hR'
    ((L.binaryRefinementEquiv_iff_norm_eq hSat hΨ hΨ' hR hR').2 hNorm.symm)

/-- Existence of a non-negative one-variable norm-reduced weight function `g : ℝ → ℝ`
representing `L.inducedWeight` on all states in `L.states` and robust record sectors. -/
theorem RecordLayer.exists_normReducedWeight (L : RecordLayer 𝕜 H Ω)
    (hEq : L.HasInternalEquivalence) (hSat : L.IsBinarySaturated) :
    ∃ g : ℝ → ℝ, (∀ r : ℝ, 0 ≤ r → 0 ≤ g r) ∧
      ∀ ⦃Ψ : H⦄, Ψ ∈ L.states → ∀ ⦃R : ClosedSubmodule 𝕜 H⦄, L.IsRobustSector R →
        L.inducedWeight Ψ R = g ‖projectedComponent R Ψ‖ :=
  ⟨L.normReducedWeight, fun r _ ↦ L.normReducedWeight_nonneg r,
    fun _ hΨ _ hR ↦ L.inducedWeight_eq_normReducedWeight hEq hSat hΨ hR⟩

/-- Quadratic Pythagorean functional equation satisfied by `L.normReducedWeight` on `[0, ∞)`
under internal equivalence and admissible binary saturation. -/
theorem RecordLayer.normReducedWeight_pythagorean (L : RecordLayer 𝕜 H Ω)
    (hEq : L.HasInternalEquivalence) (hSat : L.IsBinarySaturated) :
    ∀ ⦃r₁ r₂ : ℝ⦄, 0 ≤ r₁ → 0 ≤ r₂ →
      L.normReducedWeight √(r₁ ^ 2 + r₂ ^ 2) =
        L.normReducedWeight r₁ + L.normReducedWeight r₂ := by
  intro r₁ r₂ hr₁ hr₂
  by_cases hNondeg : ∃ Ψ₀ ∈ L.states, ∃ R₀ : ClosedSubmodule 𝕜 H,
      L.IsRobustSector R₀ ∧ projectedComponent R₀ Ψ₀ ≠ 0
  · have hMem : √(r₁ ^ 2 + r₂ ^ 2) ∈ L.realizedNormSet := by
      rw [L.realizedNormSet_eq_Ici hNondeg, Set.mem_Ici]
      exact Real.sqrt_nonneg _
    obtain ⟨Ψ, hΨ, R, hR, hNorm⟩ := (L.mem_realizedNormSet_iff _).1 hMem
    have hSq : r₁ ^ 2 + r₂ ^ 2 = ‖projectedComponent R Ψ‖ ^ 2 := by
      rw [hNorm, Real.sq_sqrt (by positivity)]
    obtain ⟨R₁, R₂, hRef, h₁, h₂⟩ := hSat hΨ hR hr₁ hr₂ hSq
    rw [← hNorm, ← L.inducedWeight_eq_normReducedWeight hEq hSat hΨ hR,
      L.inducedWeight_add_of_isAdmissibleRefinement hΨ hR hRef,
      L.inducedWeight_eq_normReducedWeight hEq hSat hΨ hRef.isRobustSector_left,
      L.inducedWeight_eq_normReducedWeight hEq hSat hΨ hRef.isRobustSector_right, h₁, h₂]
  · push Not at hNondeg
    have hZero : ∀ x : ℝ, L.normReducedWeight x = 0 := by
      intro x
      classical
      rw [RecordLayer.normReducedWeight]
      by_cases h : ∃ Ψ : H, ∃ R : ClosedSubmodule 𝕜 H,
          Ψ ∈ L.states ∧ L.IsRobustSector R ∧ ‖projectedComponent R Ψ‖ = x
      · simp only [h, ↓reduceDIte]
        set Ψ := h.choose
        set R := h.choose_spec.choose
        have hΨ : Ψ ∈ L.states := h.choose_spec.choose_spec.1
        have hR : L.IsRobustSector R := h.choose_spec.choose_spec.2.1
        have hProj : projectedComponent R Ψ = 0 := hNondeg Ψ hΨ R hR
        have hSq : (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = ‖projectedComponent R Ψ‖ ^ 2 := by
          simp [hProj]
        obtain ⟨R₁, R₂, hRef, h₁, h₂⟩ := hSat hΨ hR le_rfl le_rfl hSq
        have hW : L.inducedWeight Ψ R = L.normReducedWeight 0 := by
          simpa [hProj] using L.inducedWeight_eq_normReducedWeight hEq hSat hΨ hR
        have hW₁ : L.inducedWeight Ψ R₁ = L.normReducedWeight 0 := by
          simpa [h₁] using L.inducedWeight_eq_normReducedWeight hEq hSat hΨ hRef.isRobustSector_left
        have hW₂ : L.inducedWeight Ψ R₂ = L.normReducedWeight 0 := by
          simpa [h₂] using
            L.inducedWeight_eq_normReducedWeight hEq hSat hΨ hRef.isRobustSector_right
        have hAdd := L.inducedWeight_add_of_isAdmissibleRefinement hΨ hR hRef
        rw [hW, hW₁, hW₂] at hAdd
        have hZero0 : L.normReducedWeight 0 = 0 := by linarith
        exact hW.trans hZero0
      · simp only [h, ↓reduceDIte]
    rw [hZero _, hZero r₁, hZero r₂, add_zero]

end NormReduction

end Papers.arxiv_2603_24619
