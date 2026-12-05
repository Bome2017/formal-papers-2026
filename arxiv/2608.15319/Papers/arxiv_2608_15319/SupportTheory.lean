module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Fulton, Christopher Fulton, Arvind
   Sharma, Aleksandar Tomic, "CORAL: Constrained Oblique Rotation with Anchored Loadings for
   Fidelity-Constrained Decorrelation", arXiv:2608.15319, https://arxiv.org/abs/2608.15319.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lawrence V. Fulton, Christopher P. Fulton,
Arvind Sharma, and Aleksandar Tomić, "CORAL: Constrained Oblique Rotation with Anchored Loadings
for Fidelity-Constrained Decorrelation", arXiv:2608.15319 (v1), https://arxiv.org/abs/2608.15319.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2608.15319/README.md.
-/

public import Papers.arxiv_2608_15319.Formulation
public import Papers.arxiv_2608_15319.Optimization

/-!
# Support-Restricted Exact Decorrelation and Residual Floors

Formalization under standard Lean axioms of Section 3.5 (support-restricted exact decorrelation,
residual floors, and Proposition 4) of Lawrence V. Fulton, Christopher P. Fulton, Arvind Sharma,
and Aleksandar Tomić, *CORAL: Constrained Oblique Rotation with Anchored Loadings for
Fidelity-Constrained Decorrelation* (`arXiv:2608.15319v1`, https://arxiv.org/abs/2608.15319).

## Main declarations

- **Support constraints and feasible set**: `RespectsSupport`, `respectsSupport_def`,
  `respectsSupport_iff`, `respectsSupport_univ`, `RespectsSupport.mono`, `HasAllowedEntryPerCol`,
  `hasAllowedEntryPerCol_def`, `hasAllowedEntryPerCol_iff`, `HasDiagSupport`, `hasDiagSupport_def`,
  `hasDiagSupport_iff`, `HasDiagSupport.hasAllowedEntryPerCol`, `hasDiagSupport_univ`,
  `hasAllowedEntryPerCol_univ`, `hasDiagSupport_diag`, `hasAllowedEntryPerCol_diag`,
  `supportFeasibleSet`, `supportFeasibleSet_def`, `mem_supportFeasibleSet_iff`,
  `supportFeasibleSet_mono`, `one_mem_supportFeasibleSet_of_isStandardized_of_hasDiagSupport`.
- **Worst-pair residual, norm bounds, and residual floors**: `coralMaxOffDiag`,
  `coralMaxOffDiag_def`, `coralMaxOffDiag_nonneg`, `abs_col_dotProduct_le_coralMaxOffDiag`,
  `coralMaxOffDiag_le_iff`, `coralMaxOffDiag_eq_zero_iff`,
  `coralMaxOffDiag_eq_zero_iff_coralSquaredDecorrelation_eq_zero`,
  `coralMaxOffDiag_eq_zero_iff_mul_eq_one`, `strictUpperPairs_nonempty`, `coralMaxOffDiag_eq_sup'`,
  `exists_lt_abs_col_dotProduct_eq_coralMaxOffDiag`, `continuous_coralMaxOffDiag`,
  `coralMaxOffDiag_sq_le_coralSquaredDecorrelation`,
  `coralSquaredDecorrelation_le_card_mul_coralMaxOffDiag_sq`, `supportDelta2`, `supportDelta2_def`,
  `supportDelta2_eq_sInf_half_frobenius_sq_sub`, `supportDeltaInf`, `supportDeltaInf_def`.
- **Proposition 4 (existence, norm bounds, and zero-residual characterization)**:
  `supportFeasibleSet_nonempty`, `supportFeasibleSet_nonempty_iff`,
  `supportFeasibleSet_eq_empty_iff`, `isClosed_supportFeasibleSet`, `isCompact_supportFeasibleSet`,
  `isLeast_image_supportFeasibleSet_supportDelta2`,
  `exists_mem_supportFeasibleSet_eq_supportDelta2`, `supportDelta2_le_of_mem_supportFeasibleSet`,
  `supportDelta2_nonneg`, `isLeast_image_supportFeasibleSet_supportDeltaInf`,
  `exists_mem_supportFeasibleSet_eq_supportDeltaInf`,
  `supportDeltaInf_le_of_mem_supportFeasibleSet`, `supportDeltaInf_nonneg`,
  `supportDeltaInf_sq_le_supportDelta2`, `supportDelta2_le_card_mul_supportDeltaInf_sq`,
  `supportDelta2_eq_zero_iff_exists_orthogonal_respectsSupport`,
  `supportDeltaInf_eq_zero_iff_exists_orthogonal_respectsSupport`,
  `supportDelta2_eq_zero_iff_supportDeltaInf_eq_zero`,
  `supportDelta2_pos_and_supportDeltaInf_pos_of_not_exists_orthogonal`, `supportDelta2_antitone`,
  `supportDeltaInf_antitone`, `supportDelta2_univ`, `supportDeltaInf_univ`.

## Source correspondence

From `sn-article.tex`:

- Section 3.5 (`\label{sec:support-theory}`, lines 805–873): `\eqref{eq:support-set}`,
  `\eqref{eq:delta2}`, `\eqref{eq:deltainf}`, and `\label{prop:support-floor}`.

-/

public section

namespace Papers.arxiv_2608_15319

open Matrix
open scoped Matrix

/-! ### Section 3.5: Support constraints and the support-constrained feasible set -/

section SupportFeasibleSet

/-- Predicate asserting that a transformation matrix `T` respects the allowed support set `Ω`,
i.e., `T i j = 0` for every index pair `(i, j) ∉ Ω`. -/
def RespectsSupport {p : ℕ} (Ω : Set (Fin p × Fin p)) (T : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∀ i j : Fin p, (i, j) ∉ Ω → T i j = 0

/-- Definitional equivalence for `RespectsSupport`. -/
theorem respectsSupport_def {p : ℕ} (Ω : Set (Fin p × Fin p)) (T : Matrix (Fin p) (Fin p) ℝ) :
    RespectsSupport Ω T ↔ ∀ i j : Fin p, (i, j) ∉ Ω → T i j = 0 := by rw [RespectsSupport]

@[simp, grind =]
theorem respectsSupport_iff {p : ℕ} {Ω : Set (Fin p × Fin p)} {T : Matrix (Fin p) (Fin p) ℝ} :
    RespectsSupport Ω T ↔ ∀ i j : Fin p, (i, j) ∉ Ω → T i j = 0 := respectsSupport_def Ω T

/-- Every matrix respects the full support `Set.univ`. -/
theorem respectsSupport_univ {p : ℕ} (T : Matrix (Fin p) (Fin p) ℝ) :
    RespectsSupport Set.univ T :=
  respectsSupport_iff.mpr fun _ _ h ↦ False.elim (h (Set.mem_univ _))

/-- Monotonicity of `RespectsSupport` with respect to enlarging the allowed support `Ω`. -/
theorem RespectsSupport.mono {p : ℕ} {Ω₁ Ω₂ : Set (Fin p × Fin p)}
    {T : Matrix (Fin p) (Fin p) ℝ} (hsub : Ω₁ ⊆ Ω₂) (hT : RespectsSupport Ω₁ T) :
    RespectsSupport Ω₂ T :=
  respectsSupport_iff.mpr fun i j hij ↦ (respectsSupport_iff.mp hT) i j fun hmem ↦ hij (hsub hmem)

/-- Predicate asserting that every transformation column `j` has at least one allowed entry in
`Ω`. -/
def HasAllowedEntryPerCol {p : ℕ} (Ω : Set (Fin p × Fin p)) : Prop :=
  ∀ j : Fin p, ∃ i : Fin p, (i, j) ∈ Ω

/-- Definitional equivalence for `HasAllowedEntryPerCol`. -/
theorem hasAllowedEntryPerCol_def {p : ℕ} (Ω : Set (Fin p × Fin p)) :
    HasAllowedEntryPerCol Ω ↔ ∀ j : Fin p, ∃ i : Fin p, (i, j) ∈ Ω := by rw [HasAllowedEntryPerCol]

@[simp, grind =]
theorem hasAllowedEntryPerCol_iff {p : ℕ} {Ω : Set (Fin p × Fin p)} :
    HasAllowedEntryPerCol Ω ↔ ∀ j : Fin p, ∃ i : Fin p, (i, j) ∈ Ω := hasAllowedEntryPerCol_def Ω

/-- Predicate asserting that the support set `Ω` retains all diagonal entries `(j, j)`. -/
def HasDiagSupport {p : ℕ} (Ω : Set (Fin p × Fin p)) : Prop :=
  ∀ j : Fin p, (j, j) ∈ Ω

/-- Definitional equivalence for `HasDiagSupport`. -/
theorem hasDiagSupport_def {p : ℕ} (Ω : Set (Fin p × Fin p)) :
    HasDiagSupport Ω ↔ ∀ j : Fin p, (j, j) ∈ Ω := by rw [HasDiagSupport]

@[simp, grind =]
theorem hasDiagSupport_iff {p : ℕ} {Ω : Set (Fin p × Fin p)} :
    HasDiagSupport Ω ↔ ∀ j : Fin p, (j, j) ∈ Ω := hasDiagSupport_def Ω

/-- Any support set containing the full diagonal automatically has at least one allowed entry in
every column. -/
theorem HasDiagSupport.hasAllowedEntryPerCol {p : ℕ} {Ω : Set (Fin p × Fin p)}
    (h : HasDiagSupport Ω) : HasAllowedEntryPerCol Ω :=
  hasAllowedEntryPerCol_iff.mpr fun j ↦ ⟨j, hasDiagSupport_iff.mp h j⟩

/-- The full support `Set.univ` retains all diagonal entries. -/
theorem hasDiagSupport_univ (p : ℕ) : HasDiagSupport (Set.univ : Set (Fin p × Fin p)) :=
  hasDiagSupport_iff.mpr fun _ ↦ Set.mem_univ _

/-- The full support `Set.univ` has at least one allowed entry per column. -/
theorem hasAllowedEntryPerCol_univ (p : ℕ) :
    HasAllowedEntryPerCol (Set.univ : Set (Fin p × Fin p)) :=
  (hasDiagSupport_univ p).hasAllowedEntryPerCol

/-- The diagonal support `{ij | ij.1 = ij.2}` satisfies `HasDiagSupport`. -/
theorem hasDiagSupport_diag (p : ℕ) : HasDiagSupport {ij : Fin p × Fin p | ij.1 = ij.2} :=
  hasDiagSupport_iff.mpr fun _ ↦ rfl

/-- The diagonal support `{ij | ij.1 = ij.2}` has at least one allowed entry per column. -/
theorem hasAllowedEntryPerCol_diag (p : ℕ) :
    HasAllowedEntryPerCol {ij : Fin p × Fin p | ij.1 = ij.2} :=
  (hasDiagSupport_diag p).hasAllowedEntryPerCol

/-- The support-constrained unit-variance feasible set
`\mathcal{C}_\Omega(R) = {T | HasUnitTransformedVar R T ∧ RespectsSupport Ω T}`. -/
def supportFeasibleSet {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (Ω : Set (Fin p × Fin p)) :
    Set (Matrix (Fin p) (Fin p) ℝ) :=
  {T | HasUnitTransformedVar R T ∧ RespectsSupport Ω T}

/-- Definitional equation for `supportFeasibleSet`. -/
theorem supportFeasibleSet_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (Ω : Set (Fin p × Fin p)) :
    supportFeasibleSet R Ω = {T | HasUnitTransformedVar R T ∧ RespectsSupport Ω T} := by
  rw [supportFeasibleSet]

@[simp, grind =]
theorem mem_supportFeasibleSet_iff {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ}
    {Ω : Set (Fin p × Fin p)} :
    T ∈ supportFeasibleSet R Ω ↔ HasUnitTransformedVar R T ∧ RespectsSupport Ω T := by
  rw [supportFeasibleSet_def]; rfl

/-- Monotonicity of `supportFeasibleSet` with respect to enlarging the support `Ω`. -/
theorem supportFeasibleSet_mono {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    {Ω₁ Ω₂ : Set (Fin p × Fin p)} (hsub : Ω₁ ⊆ Ω₂) :
    supportFeasibleSet R Ω₁ ⊆ supportFeasibleSet R Ω₂ := fun _ hT ↦
  mem_supportFeasibleSet_iff.mpr
    ⟨(mem_supportFeasibleSet_iff.mp hT).1, (mem_supportFeasibleSet_iff.mp hT).2.mono hsub⟩

/-- When `R` has unit diagonal (`R.IsStandardized`) and `Ω` retains all diagonal entries
(`HasDiagSupport Ω`), the identity transformation `1` belongs to `supportFeasibleSet R Ω`. -/
theorem one_mem_supportFeasibleSet_of_isStandardized_of_hasDiagSupport {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hstd : R.IsStandardized) {Ω : Set (Fin p × Fin p)}
    (hΩ : HasDiagSupport Ω) :
    (1 : Matrix (Fin p) (Fin p) ℝ) ∈ supportFeasibleSet R Ω := by
  refine mem_supportFeasibleSet_iff.mpr
    ⟨hasUnitTransformedVar_iff_diag_eq_one.mpr fun j ↦ ?_,
     respectsSupport_iff.mpr fun i j hij ↦ ?_⟩
  · simp [hstd j]
  · exact one_apply_ne fun h ↦ hij (h ▸ hasDiagSupport_iff.mp hΩ i)

end SupportFeasibleSet

/-! ### Section 3.5: Worst-pair residual and support-constrained residual criteria -/

section ResidualCriteria

/-- The worst-pair off-diagonal transformed correlation residual `\max_{i < j} |t_i^\top R t_j|`
(evaluating to `0` when `p ≤ 1` and there are no strict upper-triangular pairs). -/
noncomputable def coralMaxOffDiag {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (((Finset.univ : Finset {x : Fin p × Fin p // x.1 < x.2}).sup
    (fun ij ↦ Real.toNNReal |T.col ij.1.1 ⬝ᵥ R *ᵥ T.col ij.1.2|) : NNReal) : ℝ)

/-- Definitional equation for `coralMaxOffDiag`. -/
theorem coralMaxOffDiag_def {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) :
    coralMaxOffDiag R T =
      (((Finset.univ : Finset {x : Fin p × Fin p // x.1 < x.2}).sup
        (fun ij ↦ Real.toNNReal |T.col ij.1.1 ⬝ᵥ R *ᵥ T.col ij.1.2|) : NNReal) : ℝ) := by
  rw [coralMaxOffDiag]

/-- The worst-pair off-diagonal residual `coralMaxOffDiag R T` is everywhere nonnegative. -/
theorem coralMaxOffDiag_nonneg {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ) :
    0 ≤ coralMaxOffDiag R T := by
  rw [coralMaxOffDiag_def]
  exact NNReal.coe_nonneg _

/-- Every strict upper-triangular absolute transformed covariance `|t_iᵀ R t_j|` (`i < j`) is
bounded above by `coralMaxOffDiag R T`. -/
theorem abs_col_dotProduct_le_coralMaxOffDiag {p : ℕ} (R T : Matrix (Fin p) (Fin p) ℝ)
    {i j : Fin p} (hij : i < j) :
    |T.col i ⬝ᵥ R *ᵥ T.col j| ≤ coralMaxOffDiag R T := by
  let ij : {x : Fin p × Fin p // x.1 < x.2} := ⟨(i, j), hij⟩
  have hle : Real.toNNReal |T.col ij.1.1 ⬝ᵥ R *ᵥ T.col ij.1.2| ≤
      (Finset.univ : Finset {x : Fin p × Fin p // x.1 < x.2}).sup
        (fun x ↦ Real.toNNReal |T.col x.1.1 ⬝ᵥ R *ᵥ T.col x.1.2|) :=
    Finset.le_sup (f := fun x : {x : Fin p × Fin p // x.1 < x.2} ↦
      Real.toNNReal |T.col x.1.1 ⬝ᵥ R *ᵥ T.col x.1.2|) (Finset.mem_univ ij)
  have hcoe : (Real.toNNReal |T.col i ⬝ᵥ R *ᵥ T.col j| : ℝ) ≤ coralMaxOffDiag R T := by
    rw [coralMaxOffDiag_def]
    exact NNReal.coe_le_coe.mpr hle
  rwa [Real.coe_toNNReal _ (abs_nonneg _)] at hcoe

/-- Upper-bound characterization of `coralMaxOffDiag`. -/
theorem coralMaxOffDiag_le_iff {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ} {c : ℝ} :
    coralMaxOffDiag R T ≤ c ↔
      0 ≤ c ∧ ∀ i j : Fin p, i < j → |T.col i ⬝ᵥ R *ᵥ T.col j| ≤ c := by
  constructor
  · intro hle
    refine ⟨le_trans (coralMaxOffDiag_nonneg R T) hle, fun i j hij ↦ ?_⟩
    exact le_trans (abs_col_dotProduct_le_coralMaxOffDiag R T hij) hle
  · rintro ⟨hc, hall⟩
    have hsup : (Finset.univ : Finset {x : Fin p × Fin p // x.1 < x.2}).sup
        (fun ij ↦ Real.toNNReal |T.col ij.1.1 ⬝ᵥ R *ᵥ T.col ij.1.2|) ≤ Real.toNNReal c := by
      refine Finset.sup_le fun ij _ ↦ ?_
      exact Real.toNNReal_le_toNNReal (hall ij.1.1 ij.1.2 ij.2)
    have hcoe : coralMaxOffDiag R T ≤ (Real.toNNReal c : ℝ) := by
      rw [coralMaxOffDiag_def]
      exact NNReal.coe_le_coe.mpr hsup
    rwa [Real.coe_toNNReal c hc] at hcoe

/-- The worst-pair residual `coralMaxOffDiag R T` vanishes if and only if all strict
upper-triangular transformed covariances vanish. -/
theorem coralMaxOffDiag_eq_zero_iff {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ} :
    coralMaxOffDiag R T = 0 ↔ ∀ i j : Fin p, i < j → T.col i ⬝ᵥ R *ᵥ T.col j = 0 := by
  have hle_zero : coralMaxOffDiag R T = 0 ↔ coralMaxOffDiag R T ≤ 0 :=
    ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (coralMaxOffDiag_nonneg R T)⟩
  rw [hle_zero, coralMaxOffDiag_le_iff]
  simp only [le_refl, true_and, abs_nonpos_iff]

/-- The worst-pair and squared decorrelation criteria share the exact same zero-residual
solutions. -/
theorem coralMaxOffDiag_eq_zero_iff_coralSquaredDecorrelation_eq_zero {p : ℕ}
    {R T : Matrix (Fin p) (Fin p) ℝ} :
    coralMaxOffDiag R T = 0 ↔ coralSquaredDecorrelation R T = 0 :=
  coralMaxOffDiag_eq_zero_iff.trans coralSquaredDecorrelation_eq_zero_iff_offDiag_zero.symm

/-- For symmetric `R` and unit-variance `T`, the worst-pair residual vanishes if and only if
`Tᵀ * R * T = 1`. -/
theorem coralMaxOffDiag_eq_zero_iff_mul_eq_one {p : ℕ} {R T : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.IsSymm) (hT : HasUnitTransformedVar R T) :
    coralMaxOffDiag R T = 0 ↔ Tᵀ * R * T = 1 :=
  coralMaxOffDiag_eq_zero_iff_coralSquaredDecorrelation_eq_zero.trans
    (coralSquaredDecorrelation_eq_zero_iff_mul_eq_one hR hT)

/-- When `1 < p`, the index set of strict upper-triangular pairs `{x : Fin p × Fin p // x.1 < x.2}`
is nonempty. -/
theorem strictUpperPairs_nonempty {p : ℕ} (hp : 1 < p) :
    (Finset.univ : Finset {x : Fin p × Fin p // x.1 < x.2}).Nonempty :=
  ⟨⟨(⟨0, by omega⟩, ⟨1, hp⟩), by simp [Fin.lt_def]⟩, Finset.mem_univ _⟩

/-- When `1 < p`, `coralMaxOffDiag R T` coincides with `Finset.sup'` over all strict
upper-triangular pairs. -/
theorem coralMaxOffDiag_eq_sup' {p : ℕ} (hp : 1 < p) (R T : Matrix (Fin p) (Fin p) ℝ) :
    coralMaxOffDiag R T =
      (Finset.univ : Finset {x : Fin p × Fin p // x.1 < x.2}).sup'
        (strictUpperPairs_nonempty hp)
        (fun ij ↦ |T.col ij.1.1 ⬝ᵥ R *ᵥ T.col ij.1.2|) := by
  refine le_antisymm ?_ ?_
  · rw [coralMaxOffDiag_le_iff]
    refine ⟨?_, fun i j hij ↦ ?_⟩
    · obtain ⟨ij, hij⟩ := strictUpperPairs_nonempty hp
      exact le_trans (abs_nonneg _)
        (Finset.le_sup' (fun x : {x : Fin p × Fin p // x.1 < x.2} ↦
          |T.col x.1.1 ⬝ᵥ R *ᵥ T.col x.1.2|) hij)
    · exact Finset.le_sup'
        (fun x : {x : Fin p × Fin p // x.1 < x.2} ↦ |T.col x.1.1 ⬝ᵥ R *ᵥ T.col x.1.2|)
        (Finset.mem_univ ⟨(i, j), hij⟩)
  · refine Finset.sup'_le _ _ fun ij _ ↦ ?_
    exact abs_col_dotProduct_le_coralMaxOffDiag R T ij.2

/-- When `1 < p`, the worst-pair residual `coralMaxOffDiag R T` is attained by some strict
upper-triangular pair `i < j`. -/
theorem exists_lt_abs_col_dotProduct_eq_coralMaxOffDiag {p : ℕ} (hp : 1 < p)
    (R T : Matrix (Fin p) (Fin p) ℝ) :
    ∃ i j : Fin p, i < j ∧ |T.col i ⬝ᵥ R *ᵥ T.col j| = coralMaxOffDiag R T := by
  rw [coralMaxOffDiag_eq_sup' hp R T]
  obtain ⟨ij, _, hij⟩ := Finset.exists_mem_eq_sup' (strictUpperPairs_nonempty hp)
    (fun x : {x : Fin p × Fin p // x.1 < x.2} ↦ |T.col x.1.1 ⬝ᵥ R *ᵥ T.col x.1.2|)
  exact ⟨ij.1.1, ij.1.2, ij.2, hij.symm⟩

private theorem continuous_col_dotProduct_mulVec_supp {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin p) :
    Continuous (fun T : Matrix (Fin p) (Fin p) ℝ ↦ T.col i ⬝ᵥ R *ᵥ T.col j) := by
  have heq : (fun T : Matrix (Fin p) (Fin p) ℝ ↦ T.col i ⬝ᵥ R *ᵥ T.col j) =
      (fun T : Matrix (Fin p) (Fin p) ℝ ↦ (Tᵀ * R * T) i j) := by
    ext T
    rw [← coralTransformedCov_def, coralTransformedCov_apply]
  rw [heq]
  exact ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
    continuous_id).matrix_elem i j

/-- The worst-pair residual objective `T ↦ coralMaxOffDiag R T` is continuous. -/
theorem continuous_coralMaxOffDiag {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) :
    Continuous (fun T : Matrix (Fin p) (Fin p) ℝ ↦ coralMaxOffDiag R T) := by
  simp only [coralMaxOffDiag_def]
  suffices ∀ s : Finset {x : Fin p × Fin p // x.1 < x.2},
      Continuous (fun T : Matrix (Fin p) (Fin p) ℝ ↦
        ((s.sup (fun ij ↦ Real.toNNReal |T.col ij.1.1 ⬝ᵥ R *ᵥ T.col ij.1.2|) : NNReal) : ℝ)) from
    this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty =>
    simpa using continuous_const
  | cons a s ha ih =>
    have hfa : Continuous (fun T : Matrix (Fin p) (Fin p) ℝ ↦
        (Real.toNNReal |T.col a.1.1 ⬝ᵥ R *ᵥ T.col a.1.2| : ℝ)) := by
      have heq : (fun T : Matrix (Fin p) (Fin p) ℝ ↦
          (Real.toNNReal |T.col a.1.1 ⬝ᵥ R *ᵥ T.col a.1.2| : ℝ)) =
          (fun T : Matrix (Fin p) (Fin p) ℝ ↦ |T.col a.1.1 ⬝ᵥ R *ᵥ T.col a.1.2|) := by
        ext T
        exact Real.coe_toNNReal _ (abs_nonneg _)
      rw [heq]
      exact (continuous_col_dotProduct_mulVec_supp R a.1.1 a.1.2).abs
    simpa [Finset.sup_cons, NNReal.coe_max] using hfa.max ih

private lemma card_strictUpperPairs (p : ℕ) :
    Fintype.card {x : Fin p × Fin p // x.1 < x.2} = p * (p - 1) / 2 := by
  let U : Finset (Fin p × Fin p) := Finset.univ.filter fun x ↦ x.1 < x.2
  let L : Finset (Fin p × Fin p) := Finset.univ.filter fun x ↦ x.2 < x.1
  have hpart : (Finset.univ : Finset (Fin p)).offDiag = U ∪ L := by
    ext ⟨i, j⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter, U, L]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint U L := Finset.disjoint_left.mpr fun x hU hL ↦ by
    simp only [Finset.mem_filter, U, L] at hU hL
    exact (lt_asymm hU.2 hL.2).elim
  have hcardL : L.card = U.card := by
    have hL : L = U.image Prod.swap := by ext ⟨i, j⟩; simp [L, U]
    rw [hL, Finset.card_image_of_injective _ Prod.swap_injective]
  have hsum : 2 * U.card = p * (p - 1) := by
    have hcard := congrArg Finset.card hpart
    rw [Finset.offDiag_card, Finset.card_fin, Finset.card_union_of_disjoint hdisj, hcardL,
      ← two_mul] at hcard
    rw [← hcard, Nat.mul_sub_one]
  rw [Fintype.card_subtype]
  rcases p with _ | p
  · simp
  · rw [← Nat.mul_div_cancel_left U.card (by decide : 0 < 2), hsum, Nat.add_sub_cancel]

/-- The squared worst-pair residual is bounded above by the aggregate squared-decorrelation
residual: `(coralMaxOffDiag R T) ^ 2 ≤ coralSquaredDecorrelation R T`. -/
theorem coralMaxOffDiag_sq_le_coralSquaredDecorrelation {p : ℕ}
    (R T : Matrix (Fin p) (Fin p) ℝ) :
    (coralMaxOffDiag R T) ^ 2 ≤ coralSquaredDecorrelation R T := by
  rcases le_or_gt p 1 with hp | hp
  · have hzero : coralMaxOffDiag R T = 0 :=
      coralMaxOffDiag_eq_zero_iff.mpr fun i j hij ↦ by
        have hij' : (i : ℕ) < (j : ℕ) := hij
        have hj : (j : ℕ) < p := j.isLt
        omega
    rw [hzero, sq, mul_zero]
    exact coralSquaredDecorrelation_nonneg R T
  · obtain ⟨i, j, hij, hmax⟩ := exists_lt_abs_col_dotProduct_eq_coralMaxOffDiag hp R T
    rw [← hmax, sq_abs, coralSquaredDecorrelation_def]
    exact Finset.single_le_sum
      (fun ij _ ↦ sq_nonneg (T.col ij.1.1 ⬝ᵥ R *ᵥ T.col ij.1.2))
      (Finset.mem_univ (⟨(i, j), hij⟩ : {x : Fin p × Fin p // x.1 < x.2}))

/-- The aggregate squared-decorrelation residual is bounded above by `p(p - 1) / 2` times the
squared worst-pair residual. -/
theorem coralSquaredDecorrelation_le_card_mul_coralMaxOffDiag_sq {p : ℕ}
    (R T : Matrix (Fin p) (Fin p) ℝ) :
    coralSquaredDecorrelation R T ≤
      ((p * (p - 1) / 2 : ℕ) : ℝ) * (coralMaxOffDiag R T) ^ 2 := by
  rw [coralSquaredDecorrelation_def]
  have hle : ∑ ij : {x : Fin p × Fin p // x.1 < x.2}, (T.col ij.1.1 ⬝ᵥ R *ᵥ T.col ij.1.2) ^ 2 ≤
      ∑ _ij : {x : Fin p × Fin p // x.1 < x.2}, (coralMaxOffDiag R T) ^ 2 := by
    refine Finset.sum_le_sum fun ij _ ↦ ?_
    rw [← sq_abs (T.col ij.1.1 ⬝ᵥ R *ᵥ T.col ij.1.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_col_dotProduct_le_coralMaxOffDiag R T ij.2) 2
  refine hle.trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_strictUpperPairs]

/-- The support-constrained squared-decorrelation residual floor
`\delta_{2,\Omega}(R) = \inf_{T \in \mathcal{C}_\Omega(R)} D_2(T)`. -/
noncomputable def supportDelta2 {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (Ω : Set (Fin p × Fin p)) : ℝ :=
  sInf (coralSquaredDecorrelation R '' supportFeasibleSet R Ω)

/-- Definitional equation for `supportDelta2`. -/
theorem supportDelta2_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (Ω : Set (Fin p × Fin p)) :
    supportDelta2 R Ω = sInf (coralSquaredDecorrelation R '' supportFeasibleSet R Ω) := by
  rw [supportDelta2]

/-- The support-constrained worst-pair residual floor
`\delta_{\infty,\Omega}(R) = \inf_{T \in \mathcal{C}_\Omega(R)} \max_{i < j} |t_i^\top R t_j|`. -/
noncomputable def supportDeltaInf {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (Ω : Set (Fin p × Fin p)) : ℝ :=
  sInf (coralMaxOffDiag R '' supportFeasibleSet R Ω)

/-- Definitional equation for `supportDeltaInf`. -/
theorem supportDeltaInf_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (Ω : Set (Fin p × Fin p)) :
    supportDeltaInf R Ω = sInf (coralMaxOffDiag R '' supportFeasibleSet R Ω) := by
  rw [supportDeltaInf]

section FrobeniusDelta2

open scoped Matrix.Norms.Frobenius

/-- For symmetric `R`, `supportDelta2 R Ω` coincides with the Frobenius-norm formulation
`\inf_{T \in \mathcal{C}_\Omega(R)} \frac{1}{2}(\|T^\top R T\|_F^2 - p)`. -/
theorem supportDelta2_eq_sInf_half_frobenius_sq_sub {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.IsSymm) (Ω : Set (Fin p × Fin p)) :
    supportDelta2 R Ω =
      sInf ((fun T : Matrix (Fin p) (Fin p) ℝ ↦ (‖Tᵀ * R * T‖ ^ 2 - (p : ℝ)) / 2) ''
        supportFeasibleSet R Ω) := by
  rw [supportDelta2_def]
  refine congrArg sInf (Set.image_congr fun T hT ↦ ?_)
  rw [mem_supportFeasibleSet_iff] at hT
  exact coralSquaredDecorrelation_eq_half_frobenius_sq_sub hR hT.1

end FrobeniusDelta2

end ResidualCriteria

/-! ### Section 3.5: Proposition 4 — Existence and zero-residual characterization of
support-constrained minima -/

section SupportFloorProposition

/-- For positive-definite `R` and any support `Ω` with at least one allowed entry in every column,
the support-constrained feasible set `\mathcal{C}_\Omega(R)` is nonempty. -/
theorem supportFeasibleSet_nonempty {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) {Ω : Set (Fin p × Fin p)} (hΩ : HasAllowedEntryPerCol Ω) :
    (supportFeasibleSet R Ω).Nonempty := by
  choose row hrow using (hasAllowedEntryPerCol_def Ω).mp hΩ
  let T : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of fun i j ↦ if i = row j then (Real.sqrt (R (row j) (row j)))⁻¹ else 0
  refine ⟨T, mem_supportFeasibleSet_iff.mpr
    ⟨hasUnitTransformedVar_iff_diag_eq_one.mpr fun j ↦ ?_,
     respectsSupport_iff.mpr fun i j hij ↦ ?_⟩⟩
  · have hpos : 0 < R (row j) (row j) := hR.diag_pos
    have hne : Real.sqrt (R (row j) (row j)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [Matrix.mul_apply, transpose_apply, T, of_apply, ite_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    calc (Real.sqrt (R (row j) (row j)))⁻¹ * R (row j) (row j) *
          (Real.sqrt (R (row j) (row j)))⁻¹
      _ = (Real.sqrt (R (row j) (row j)))⁻¹ *
            (Real.sqrt (R (row j) (row j)) * Real.sqrt (R (row j) (row j))) *
            (Real.sqrt (R (row j) (row j)))⁻¹ := by
        rw [Real.mul_self_sqrt hpos.le]
      _ = 1 := by field_simp [hne]
  · have hne : i ≠ row j := by
      rintro rfl
      exact hij (hrow j)
    simp [T, hne]

/-- The support-constrained feasible set `supportFeasibleSet R Ω` is closed in
`Matrix (Fin p) (Fin p) ℝ`. -/
theorem isClosed_supportFeasibleSet {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (Ω : Set (Fin p × Fin p)) :
    IsClosed (supportFeasibleSet R Ω) := by
  have hunit : IsClosed {T : Matrix (Fin p) (Fin p) ℝ | HasUnitTransformedVar R T} := by
    have heq : {T : Matrix (Fin p) (Fin p) ℝ | HasUnitTransformedVar R T} =
        ⋂ j : Fin p, {T : Matrix (Fin p) (Fin p) ℝ | (Tᵀ * R * T) j j = 1} := by
      ext T; simp only [Set.mem_ofPred_eq, Set.mem_iInter, hasUnitTransformedVar_iff_diag_eq_one]
    rw [heq]
    exact isClosed_iInter fun j ↦ isClosed_singleton.preimage
      (((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
        continuous_id).matrix_elem j j)
  have hsupp : IsClosed {T : Matrix (Fin p) (Fin p) ℝ | RespectsSupport Ω T} := by
    have heq : {T : Matrix (Fin p) (Fin p) ℝ | RespectsSupport Ω T} =
        ⋂ i : Fin p, ⋂ j : Fin p, ⋂ (_ : (i, j) ∉ Ω),
          {T : Matrix (Fin p) (Fin p) ℝ | T i j = 0} := by
      ext T; simp only [Set.mem_ofPred_eq, Set.mem_iInter, respectsSupport_iff]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (continuous_id.matrix_elem i j)
  have hmem : supportFeasibleSet R Ω =
      {T : Matrix (Fin p) (Fin p) ℝ | HasUnitTransformedVar R T} ∩
        {T : Matrix (Fin p) (Fin p) ℝ | RespectsSupport Ω T} := by
    ext T; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_supportFeasibleSet_iff]
  rw [hmem]
  exact hunit.inter hsupp

/-- For positive-definite `R`, the support-constrained feasible set `\mathcal{C}_\Omega(R)` is
compact. -/
theorem isCompact_supportFeasibleSet {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) (Ω : Set (Fin p × Fin p)) :
    IsCompact (supportFeasibleSet R Ω) := by
  have hcont : Continuous (fun W : Matrix (Fin p) (Fin p) ℝ ↦ ofOblique R W) := by
    rw [show (fun W : Matrix (Fin p) (Fin p) ℝ ↦ ofOblique R W) =
        fun W ↦ posDefInvSqrt R * W from funext (ofOblique_def R)]
    exact continuous_const.matrix_mul continuous_id
  have hcomp : IsCompact (ofOblique R '' obliqueManifold p) :=
    (isCompact_obliqueManifold p).image hcont
  have hsub : supportFeasibleSet R Ω ⊆ ofOblique R '' obliqueManifold p := by
    intro T hT
    rw [mem_supportFeasibleSet_iff] at hT
    exact ⟨toOblique R T, (toOblique_mem_obliqueManifold_iff hR).mpr hT.1,
      ofOblique_toOblique hR T⟩
  exact hcomp.of_isClosed_subset (isClosed_supportFeasibleSet R Ω) hsub

/-- `supportDelta2 R Ω` is the least element of
`coralSquaredDecorrelation R '' supportFeasibleSet R Ω`. -/
theorem isLeast_image_supportFeasibleSet_supportDelta2 {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) {Ω : Set (Fin p × Fin p)}
    (hΩ : HasAllowedEntryPerCol Ω) :
    IsLeast (coralSquaredDecorrelation R '' supportFeasibleSet R Ω) (supportDelta2 R Ω) :=
  ((isCompact_supportFeasibleSet hR Ω).image (continuous_coralSquaredDecorrelation R)).isLeast_sInf
    ((supportFeasibleSet_nonempty hR hΩ).image _)

/-- There exists a feasible matrix `T ∈ supportFeasibleSet R Ω` attaining
`coralSquaredDecorrelation R T = supportDelta2 R Ω`. -/
theorem exists_mem_supportFeasibleSet_eq_supportDelta2 {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) {Ω : Set (Fin p × Fin p)}
    (hΩ : HasAllowedEntryPerCol Ω) :
    ∃ T ∈ supportFeasibleSet R Ω, coralSquaredDecorrelation R T = supportDelta2 R Ω :=
  (isLeast_image_supportFeasibleSet_supportDelta2 hR hΩ).1

private lemma hasAllowedEntryPerCol_of_mem_supportFeasibleSet {p : ℕ}
    {R T : Matrix (Fin p) (Fin p) ℝ} {Ω : Set (Fin p × Fin p)}
    (hT : T ∈ supportFeasibleSet R Ω) : HasAllowedEntryPerCol Ω :=
  (hasAllowedEntryPerCol_def Ω).mpr fun j ↦ by
    by_contra hno
    push Not at hno
    have hT' := mem_supportFeasibleSet_iff.mp hT
    have hcol0 : T.col j = 0 := by
      ext i
      exact (respectsSupport_def Ω T).mp hT'.2 i j (hno i)
    have hvar := (hasUnitTransformedVar_def R T).mp hT'.1 j
    rw [hcol0, zero_dotProduct] at hvar
    exact zero_ne_one hvar

/-- For positive-definite `R`, the support-constrained feasible set `supportFeasibleSet R Ω` is
nonempty if and only if every column has at least one allowed entry (`HasAllowedEntryPerCol Ω`). -/
theorem supportFeasibleSet_nonempty_iff {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef)
    (Ω : Set (Fin p × Fin p)) :
    (supportFeasibleSet R Ω).Nonempty ↔ HasAllowedEntryPerCol Ω :=
  ⟨fun ⟨_, hT⟩ ↦ hasAllowedEntryPerCol_of_mem_supportFeasibleSet hT,
    fun hΩ ↦ supportFeasibleSet_nonempty hR hΩ⟩

/-- Emptiness characterization for `supportFeasibleSet R Ω` (guarding totalized `sInf ∅ = 0` in
`supportDelta2` and `supportDeltaInf`): for positive-definite `R`, `supportFeasibleSet R Ω = ∅` if
and only if `¬ HasAllowedEntryPerCol Ω`. -/
theorem supportFeasibleSet_eq_empty_iff {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef)
    (Ω : Set (Fin p × Fin p)) :
    supportFeasibleSet R Ω = ∅ ↔ ¬ HasAllowedEntryPerCol Ω := by
  rw [← Set.not_nonempty_iff_eq_empty, supportFeasibleSet_nonempty_iff hR]

/-- For positive-definite `R`, every `T ∈ supportFeasibleSet R Ω` satisfies
`supportDelta2 R Ω ≤ coralSquaredDecorrelation R T`. -/
theorem supportDelta2_le_of_mem_supportFeasibleSet {p : ℕ}
    {R T : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) {Ω : Set (Fin p × Fin p)}
    (hT : T ∈ supportFeasibleSet R Ω) :
    supportDelta2 R Ω ≤ coralSquaredDecorrelation R T :=
  (isLeast_image_supportFeasibleSet_supportDelta2 hR
    (hasAllowedEntryPerCol_of_mem_supportFeasibleSet hT)).2 ⟨T, hT, rfl⟩

/-- The support-constrained squared-decorrelation minimum `\delta_{2,\Omega}(R)` is nonnegative. -/
theorem supportDelta2_nonneg {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef)
    {Ω : Set (Fin p × Fin p)} (hΩ : HasAllowedEntryPerCol Ω) :
    0 ≤ supportDelta2 R Ω :=
  let ⟨T, _, hTeq⟩ := exists_mem_supportFeasibleSet_eq_supportDelta2 hR hΩ
  hTeq ▸ coralSquaredDecorrelation_nonneg R T

/-- `supportDeltaInf R Ω` is the least element of
`coralMaxOffDiag R '' supportFeasibleSet R Ω`. -/
theorem isLeast_image_supportFeasibleSet_supportDeltaInf {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) {Ω : Set (Fin p × Fin p)}
    (hΩ : HasAllowedEntryPerCol Ω) :
    IsLeast (coralMaxOffDiag R '' supportFeasibleSet R Ω) (supportDeltaInf R Ω) :=
  ((isCompact_supportFeasibleSet hR Ω).image (continuous_coralMaxOffDiag R)).isLeast_sInf
    ((supportFeasibleSet_nonempty hR hΩ).image _)

/-- There exists a feasible matrix `T ∈ supportFeasibleSet R Ω` attaining
`coralMaxOffDiag R T = supportDeltaInf R Ω`. -/
theorem exists_mem_supportFeasibleSet_eq_supportDeltaInf {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) {Ω : Set (Fin p × Fin p)}
    (hΩ : HasAllowedEntryPerCol Ω) :
    ∃ T ∈ supportFeasibleSet R Ω, coralMaxOffDiag R T = supportDeltaInf R Ω :=
  (isLeast_image_supportFeasibleSet_supportDeltaInf hR hΩ).1

/-- For positive-definite `R`, every `T ∈ supportFeasibleSet R Ω` satisfies
`supportDeltaInf R Ω ≤ coralMaxOffDiag R T`. -/
theorem supportDeltaInf_le_of_mem_supportFeasibleSet {p : ℕ}
    {R T : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) {Ω : Set (Fin p × Fin p)}
    (hT : T ∈ supportFeasibleSet R Ω) :
    supportDeltaInf R Ω ≤ coralMaxOffDiag R T :=
  (isLeast_image_supportFeasibleSet_supportDeltaInf hR
    (hasAllowedEntryPerCol_of_mem_supportFeasibleSet hT)).2 ⟨T, hT, rfl⟩

/-- The support-constrained worst-pair residual minimum `\delta_{\infty,\Omega}(R)` is
nonnegative. -/
theorem supportDeltaInf_nonneg {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef)
    {Ω : Set (Fin p × Fin p)} (hΩ : HasAllowedEntryPerCol Ω) :
    0 ≤ supportDeltaInf R Ω :=
  let ⟨T, _, hTeq⟩ := exists_mem_supportFeasibleSet_eq_supportDeltaInf hR hΩ
  hTeq ▸ coralMaxOffDiag_nonneg R T

/-- For positive-definite `R` and column-nonempty support `Ω`, the squared worst-pair residual
floor is bounded above by the squared-decorrelation floor:
`(supportDeltaInf R Ω) ^ 2 ≤ supportDelta2 R Ω`. -/
theorem supportDeltaInf_sq_le_supportDelta2 {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) {Ω : Set (Fin p × Fin p)} (hΩ : HasAllowedEntryPerCol Ω) :
    (supportDeltaInf R Ω) ^ 2 ≤ supportDelta2 R Ω := by
  obtain ⟨T, hT, hTeq⟩ := exists_mem_supportFeasibleSet_eq_supportDelta2 hR hΩ
  have hsq := pow_le_pow_left₀ (supportDeltaInf_nonneg hR hΩ)
    (supportDeltaInf_le_of_mem_supportFeasibleSet hR hT) 2
  exact hsq.trans ((coralMaxOffDiag_sq_le_coralSquaredDecorrelation R T).trans hTeq.le)

/-- For positive-definite `R` and column-nonempty support `Ω`, the squared-decorrelation floor
is bounded above by `p(p - 1) / 2` times `(supportDeltaInf R Ω) ^ 2`. -/
theorem supportDelta2_le_card_mul_supportDeltaInf_sq {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) {Ω : Set (Fin p × Fin p)} (hΩ : HasAllowedEntryPerCol Ω) :
    supportDelta2 R Ω ≤ ((p * (p - 1) / 2 : ℕ) : ℝ) * (supportDeltaInf R Ω) ^ 2 := by
  obtain ⟨T, hT, hTeq⟩ := exists_mem_supportFeasibleSet_eq_supportDeltaInf hR hΩ
  have hbound := coralSquaredDecorrelation_le_card_mul_coralMaxOffDiag_sq R T
  rw [hTeq] at hbound
  exact (supportDelta2_le_of_mem_supportFeasibleSet hR hT).trans hbound

/-- For positive-definite `R` and column-nonempty support `Ω`, `supportDelta2 R Ω = 0` if and only
if there exists an orthogonal matrix `Q ∈ O(p)` such that `R^{-1/2} Q` respects `Ω`. -/
theorem supportDelta2_eq_zero_iff_exists_orthogonal_respectsSupport {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) {Ω : Set (Fin p × Fin p)}
    (hΩ : HasAllowedEntryPerCol Ω) :
    supportDelta2 R Ω = 0 ↔
      ∃ Q ∈ Matrix.orthogonalGroup (Fin p) ℝ, RespectsSupport Ω (posDefInvSqrt R * Q) := by
  constructor
  · intro hzero
    obtain ⟨T, hT, hTeq⟩ := exists_mem_supportFeasibleSet_eq_supportDelta2 hR hΩ
    rw [mem_supportFeasibleSet_iff] at hT
    have hexact : T ∈ exactDecorrelatorSet R := mem_exactDecorrelatorSet_iff.mpr
      ((coralSquaredDecorrelation_eq_zero_iff_mul_eq_one hR.isHermitian.isSymm hT.1).mp
        (hzero ▸ hTeq))
    obtain ⟨Q, hQ, rfl⟩ := (mem_exactDecorrelatorSet_iff_exists_orthogonal hR).mp hexact
    exact ⟨Q, hQ, hT.2⟩
  · rintro ⟨Q, hQ, hsupp⟩
    have hexact : posDefInvSqrt R * Q ∈ exactDecorrelatorSet R := by
      rw [← ofOblique_def R Q]
      exact ofOblique_mem_exactDecorrelatorSet_of_mem_orthogonalGroup hR hQ
    have hT : posDefInvSqrt R * Q ∈ supportFeasibleSet R Ω := mem_supportFeasibleSet_iff.mpr
      ⟨hasUnitTransformedVar_of_mem_exactDecorrelatorSet hexact, hsupp⟩
    have hle := supportDelta2_le_of_mem_supportFeasibleSet hR hT
    rw [coralSquaredDecorrelation_eq_zero_of_mem_exactDecorrelatorSet hexact] at hle
    exact le_antisymm hle (supportDelta2_nonneg hR hΩ)

/-- For positive-definite `R` and column-nonempty support `Ω`, `supportDeltaInf R Ω = 0` if and
only if there exists an orthogonal matrix `Q ∈ O(p)` such that `R^{-1/2} Q` respects `Ω`. -/
theorem supportDeltaInf_eq_zero_iff_exists_orthogonal_respectsSupport {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) {Ω : Set (Fin p × Fin p)}
    (hΩ : HasAllowedEntryPerCol Ω) :
    supportDeltaInf R Ω = 0 ↔
      ∃ Q ∈ Matrix.orthogonalGroup (Fin p) ℝ, RespectsSupport Ω (posDefInvSqrt R * Q) := by
  constructor
  · intro hzero
    obtain ⟨T, hT, hTeq⟩ := exists_mem_supportFeasibleSet_eq_supportDeltaInf hR hΩ
    rw [mem_supportFeasibleSet_iff] at hT
    have hexact : T ∈ exactDecorrelatorSet R := mem_exactDecorrelatorSet_iff.mpr
      ((coralMaxOffDiag_eq_zero_iff_mul_eq_one hR.isHermitian.isSymm hT.1).mp (hzero ▸ hTeq))
    obtain ⟨Q, hQ, rfl⟩ := (mem_exactDecorrelatorSet_iff_exists_orthogonal hR).mp hexact
    exact ⟨Q, hQ, hT.2⟩
  · rintro ⟨Q, hQ, hsupp⟩
    have hexact : posDefInvSqrt R * Q ∈ exactDecorrelatorSet R := by
      rw [← ofOblique_def R Q]
      exact ofOblique_mem_exactDecorrelatorSet_of_mem_orthogonalGroup hR hQ
    have hT : posDefInvSqrt R * Q ∈ supportFeasibleSet R Ω := mem_supportFeasibleSet_iff.mpr
      ⟨hasUnitTransformedVar_of_mem_exactDecorrelatorSet hexact, hsupp⟩
    have hle := supportDeltaInf_le_of_mem_supportFeasibleSet hR hT
    have hz : coralMaxOffDiag R (posDefInvSqrt R * Q) = 0 :=
      coralMaxOffDiag_eq_zero_iff_coralSquaredDecorrelation_eq_zero.mpr
        (coralSquaredDecorrelation_eq_zero_of_mem_exactDecorrelatorSet hexact)
    rw [hz] at hle
    exact le_antisymm hle (supportDeltaInf_nonneg hR hΩ)

/-- For positive-definite `R` and column-nonempty support `Ω`, `\delta_{2,\Omega}(R) = 0` if and
only if `\delta_{\infty,\Omega}(R) = 0`. -/
theorem supportDelta2_eq_zero_iff_supportDeltaInf_eq_zero {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) {Ω : Set (Fin p × Fin p)}
    (hΩ : HasAllowedEntryPerCol Ω) :
    supportDelta2 R Ω = 0 ↔ supportDeltaInf R Ω = 0 :=
  (supportDelta2_eq_zero_iff_exists_orthogonal_respectsSupport hR hΩ).trans
    (supportDeltaInf_eq_zero_iff_exists_orthogonal_respectsSupport hR hΩ).symm

/-- If no orthogonal matrix `Q ∈ O(p)` produces an exact decorrelator `R^{-1/2} Q` respecting `Ω`,
then both `supportDelta2 R Ω` and `supportDeltaInf R Ω` are strictly positive. -/
theorem supportDelta2_pos_and_supportDeltaInf_pos_of_not_exists_orthogonal {p : ℕ}
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) {Ω : Set (Fin p × Fin p)}
    (hΩ : HasAllowedEntryPerCol Ω)
    (hno : ¬ ∃ Q ∈ Matrix.orthogonalGroup (Fin p) ℝ, RespectsSupport Ω (posDefInvSqrt R * Q)) :
    0 < supportDelta2 R Ω ∧ 0 < supportDeltaInf R Ω :=
  ⟨lt_of_le_of_ne (supportDelta2_nonneg hR hΩ)
      (Ne.symm fun h ↦ hno
        ((supportDelta2_eq_zero_iff_exists_orthogonal_respectsSupport hR hΩ).mp h)),
    lt_of_le_of_ne (supportDeltaInf_nonneg hR hΩ)
      (Ne.symm fun h ↦ hno
        ((supportDeltaInf_eq_zero_iff_exists_orthogonal_respectsSupport hR hΩ).mp h))⟩

/-- Enlarging the allowed support `Ω₁ ⊆ Ω₂` does not increase the squared-decorrelation support
floor `\delta_{2,\Omega}(R)`. -/
theorem supportDelta2_antitone {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef)
    {Ω₁ Ω₂ : Set (Fin p × Fin p)} (hΩ₁ : HasAllowedEntryPerCol Ω₁) (hsub : Ω₁ ⊆ Ω₂) :
    supportDelta2 R Ω₂ ≤ supportDelta2 R Ω₁ :=
  let ⟨_, hT, hTeq⟩ := exists_mem_supportFeasibleSet_eq_supportDelta2 hR hΩ₁
  hTeq ▸ supportDelta2_le_of_mem_supportFeasibleSet hR (supportFeasibleSet_mono R hsub hT)

/-- Enlarging the allowed support `Ω₁ ⊆ Ω₂` does not increase the worst-pair support floor
`\delta_{\infty,\Omega}(R)`. -/
theorem supportDeltaInf_antitone {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef)
    {Ω₁ Ω₂ : Set (Fin p × Fin p)} (hΩ₁ : HasAllowedEntryPerCol Ω₁) (hsub : Ω₁ ⊆ Ω₂) :
    supportDeltaInf R Ω₂ ≤ supportDeltaInf R Ω₁ :=
  let ⟨_, hT, hTeq⟩ := exists_mem_supportFeasibleSet_eq_supportDeltaInf hR hΩ₁
  hTeq ▸ supportDeltaInf_le_of_mem_supportFeasibleSet hR (supportFeasibleSet_mono R hsub hT)

/-- Under the full support `Set.univ`, the squared-decorrelation support floor of any
positive-definite matrix `R` is `0`. -/
theorem supportDelta2_univ {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) :
    supportDelta2 R Set.univ = 0 :=
  (supportDelta2_eq_zero_iff_exists_orthogonal_respectsSupport hR
    (hasAllowedEntryPerCol_univ p)).mpr
    ⟨1, (Matrix.orthogonalGroup (Fin p) ℝ).one_mem, respectsSupport_univ _⟩

/-- Under the full support `Set.univ`, the worst-pair support floor of any positive-definite
matrix `R` is `0`. -/
theorem supportDeltaInf_univ {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) :
    supportDeltaInf R Set.univ = 0 :=
  (supportDeltaInf_eq_zero_iff_exists_orthogonal_respectsSupport hR
    (hasAllowedEntryPerCol_univ p)).mpr
    ⟨1, (Matrix.orthogonalGroup (Fin p) ℝ).one_mem, respectsSupport_univ _⟩

end SupportFloorProposition

end Papers.arxiv_2608_15319
