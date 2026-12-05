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

public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Papers.arxiv_2608_15319.Formulation
public import Papers.arxiv_2608_15319.Optimization
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Exact-Decorrelation Fidelity Threshold $\rho_\star(R)$ and Nuclear-Norm Bounds

Formalization under standard Lean axioms of Sections 3.2 and 3.3 of Lawrence V. Fulton,
Christopher P. Fulton, Arvind Sharma, and Aleksandar Tomić, *CORAL: Constrained Oblique Rotation
with Anchored Loadings for Fidelity-Constrained Decorrelation* (`arXiv:2608.15319v1`,
https://arxiv.org/abs/2608.15319).

## Main declarations

- **Section 3.2 — Maximum fidelity compatible with exact decorrelation (Definition 1 &
  Proposition 2)**:
  - `orthMinFidelity` ($\min_{1 \le j \le p} e_j^\top R^{1/2} q_j$), with
    `orthMinFidelity_def`, `orthMinFidelity_le`, `le_orthMinFidelity_iff`,
    `orthMinFidelity_eq_inf'_mul_apply`, `continuous_orthMinFidelity`, and
    `satisfiesFidelityFloor_posDefInvSqrt_mul_iff`.
  - `rhoStar` ($\rho_\star(R) = \sup_{Q \in O(p)} \min_{1 \le j \le p} e_j^\top R^{1/2} q_j$,
    Definition 1, `\eqref{eq:rho-star}`), with `rhoStar_def`.
  - Compactness and attainment on $O(p)$:
    `exists_mem_orthogonalGroup_orthMinFidelity_eq_rhoStar`,
    `orthMinFidelity_le_rhoStar`, `rhoStar_le_iff`, and
    `isGreatest_image_orthogonalGroup_rhoStar`.
  - Exact-decorrelation feasibility, primal residual threshold, and zero-budget dual threshold
    (Proposition 2, `\label{prop:rho-star-threshold}`):
    `exists_exactDecorrelator_satisfiesFidelityFloor_iff_le_rhoStar`,
    `exists_mem_coralPrimalFeasibleSet_coralSquaredDecorrelation_eq_zero_iff`,
    `coralSquaredDecorrelation_pos_of_mem_coralPrimalFeasibleSet_of_rhoStar_lt`,
    `coralPrimalMinResidual_nonneg`, `coralPrimalMinResidual_eq_zero_iff_le_rhoStar`,
    `coralPrimalMinResidual_eq_zero_iff_le_rhoStar_of_isStandardized`,
    `coralPrimalMinResidual_pos_of_rhoStar_lt`,
    `coralPrimalMinResidual_pos_of_rhoStar_lt_of_isStandardized`,
    `exists_mem_coralDualFeasibleSet_zero_iff_le_rhoStar`, and
    `coralDualMaxFidelity_zero_eq_rhoStar`.
- **Section 3.3 — Rigorous bounds for $\rho_\star(R)$ (Proposition 3)**:
  - ZCA lower bound (`\eqref{eq:rho-basic-bounds}` left inequality):
    `zcaMinFidelity` ($\min_j (R^{1/2})_{jj}$), `zcaMinFidelity_def`,
    `orthMinFidelity_one`, `zcaMinFidelity_le_rhoStar`,
    `zcaMinFidelity_pos`, and `rhoStar_pos`.
  - Subset nuclear-norm upper bound (`\eqref{eq:rho-subset-bound}`,
    `\eqref{eq:rho-best-subset-bound}`):
    `covSqrtColSubmatrix` ($(R^{1/2})_{[:,S]}$), `subsetNuclearBound`
    ($\lVert (R^{1/2})_{[:,S]} \rVert_\ast / |S|$), `bestSubsetNuclearBound`,
    `sum_single_dotProduct_covSqrt_col_eq_trace_submatrix`,
    `sum_single_dotProduct_covSqrt_col_le_traceNorm_covSqrtColSubmatrix`,
    `orthMinFidelity_le_subsetNuclearBound`, `rhoStar_le_subsetNuclearBound`,
    `bestSubsetNuclearBound_le_subsetNuclearBound`,
    `exists_nonempty_finset_subsetNuclearBound_eq_bestSubsetNuclearBound`, and
    `rhoStar_le_bestSubsetNuclearBound`.
  - Full-matrix trace upper bound (`\eqref{eq:rho-basic-bounds}` middle and right inequalities):
    `covSqrtColSubmatrix_univ_traceNorm`,
    `sum_univ_single_dotProduct_covSqrt_col_eq_trace_mul`,
    `trace_covSqrt_mul_orthogonal_le_trace_covSqrt`, `subsetNuclearBound_univ`,
    `bestSubsetNuclearBound_le_trace_covSqrt_div`, `rhoStar_le_trace_covSqrt_div`,
    `covSqrt_diag_le_one_of_isStandardized`,
    `trace_covSqrt_div_le_one`, and
    `zcaMinFidelity_le_rhoStar_and_rhoStar_le_trace_div_le_one`.
- **Intended-domain closed-form witnesses**:
  `zcaMinFidelity_coralWitnessCorr`, `trace_covSqrt_coralWitnessCorr_div`,
  `rhoStar_coralWitnessCorr`, `bestSubsetNuclearBound_coralWitnessCorr`,
  `rhoStar_coralWitnessCorr_lt_one`, `coralWitnessCorr_regime_separation_witness`,
  `coralDualMaxFidelity_coralWitnessCorr_zero`,
  `coralDualMaxFidelity_coralWitnessCorr_zero_lt_nine_div_twentyFive`, and
  `bestSubsetNuclearBound_lt_trace_covSqrt_div_witness`.

## Source correspondence

From `sn-article.tex`:

- Section 3.2 (`\label{sec:rho-star}`, lines 622–670):
  `\label{def:rho-star}`, `\eqref{eq:rho-star}`, `\label{prop:rho-star-threshold}`.
- Section 3.3 (`\label{sec:rho-bounds}`, lines 671–772):
  `\label{prop:rho-bounds}`, `\eqref{eq:rho-basic-bounds}`, `\eqref{eq:rho-subset-bound}`,
  `\eqref{eq:rho-best-subset-bound}`.

-/

public section

namespace Papers.arxiv_2608_15319

open Matrix
open scoped Matrix

/-! ### Section 3.2: Maximum fidelity compatible with exact decorrelation -/

section RhoStar

/-- Entrywise identity `e_jᵀ R^{1/2} q_j = (R^{1/2} Q)_{jj}` for the `j`-th source fidelity of an
orthogonal factor `Q`. -/
theorem single_one_dotProduct_covSqrt_mulVec_col {p : ℕ}
    (R Q : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ Q.col j = (covSqrt R * Q) j j := by
  rw [single_one_dotProduct, ← col_mul_eq_mulVec_col, col_apply]

/-- Minimum source fidelity $\min_{1 \le j \le p} e_j^\top R^{1/2} q_j$ achieved across all `p`
coordinates by the exact-decorrelator factor `Q`. -/
noncomputable def orthMinFidelity {p : ℕ} [NeZero p] (R Q : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : Fin p ↦ Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ Q.col j)

/-- Definitional equation for `orthMinFidelity`. -/
theorem orthMinFidelity_def {p : ℕ} [NeZero p] (R Q : Matrix (Fin p) (Fin p) ℝ) :
    orthMinFidelity R Q =
      Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin p ↦ Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ Q.col j) := by
  rw [orthMinFidelity]

/-- Every coordinate's source fidelity `e_jᵀ R^{1/2} q_j` is at least `orthMinFidelity R Q`. -/
theorem orthMinFidelity_le {p : ℕ} [NeZero p] (R Q : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    orthMinFidelity R Q ≤ Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ Q.col j :=
  Finset.inf'_le (fun k : Fin p ↦ Pi.single k 1 ⬝ᵥ covSqrt R *ᵥ Q.col k) (Finset.mem_univ j)

/-- A common floor `c` is bounded above by `orthMinFidelity R Q` if and only if `c` is bounded
above by `e_jᵀ R^{1/2} q_j` for every coordinate `j`. -/
@[simp, grind =]
theorem le_orthMinFidelity_iff {p : ℕ} [NeZero p] {R Q : Matrix (Fin p) (Fin p) ℝ} {c : ℝ} :
    c ≤ orthMinFidelity R Q ↔ ∀ j : Fin p, c ≤ Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ Q.col j := by
  simp [orthMinFidelity_def]

/-- Diagonal-entry formulation `orthMinFidelity R Q = min_j (R^{1/2} Q)_{jj}`. -/
theorem orthMinFidelity_eq_inf'_mul_apply {p : ℕ} [NeZero p] (R Q : Matrix (Fin p) (Fin p) ℝ) :
    orthMinFidelity R Q =
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin p ↦ (covSqrt R * Q) j j) := by
  simp only [orthMinFidelity_def, single_one_dotProduct_covSqrt_mulVec_col]

/-- The minimum fidelity functional `Q ↦ orthMinFidelity R Q` is continuous on
`Matrix (Fin p) (Fin p) ℝ`. -/
theorem continuous_orthMinFidelity {p : ℕ} [NeZero p] (R : Matrix (Fin p) (Fin p) ℝ) :
    Continuous (fun Q : Matrix (Fin p) (Fin p) ℝ ↦ orthMinFidelity R Q) := by
  have hcoord (j : Fin p) :
      Continuous (fun Q : Matrix (Fin p) (Fin p) ℝ ↦ (covSqrt R * Q) j j) :=
    ((continuous_const (y := covSqrt R)).matrix_mul continuous_id).matrix_elem j j
  have hind (s : Finset (Fin p)) (hs : s.Nonempty) :
      Continuous (fun Q : Matrix (Fin p) (Fin p) ℝ ↦ s.inf' hs (fun j ↦ (covSqrt R * Q) j j)) := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton j =>
      simpa only [Finset.inf'_singleton] using hcoord j
    | cons j s hjs hs ih =>
      simpa only [Finset.inf'_cons hs] using (hcoord j).inf ih
  simp_rw [orthMinFidelity_eq_inf'_mul_apply]
  exact hind Finset.univ Finset.univ_nonempty

/-- For positive-definite `R`, the exact decorrelator `T = R^{-1/2} Q` satisfies the source-fidelity
floor `ρ_min` if and only if `ρ_min ≤ orthMinFidelity R Q`. -/
theorem satisfiesFidelityFloor_posDefInvSqrt_mul_iff {p : ℕ} [NeZero p]
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (Q : Matrix (Fin p) (Fin p) ℝ) (ρ_min : ℝ) :
    SatisfiesFidelityFloor R (posDefInvSqrt R * Q) ρ_min ↔ ρ_min ≤ orthMinFidelity R Q := by
  rw [satisfiesFidelityFloor_def, le_orthMinFidelity_iff]
  exact forall_congr' fun j ↦ by rw [sourceFidelity_posDefInvSqrt_mul hR]

/-- Definition 1 (`\label{def:rho-star}`, `\eqref{eq:rho-star}`): the exact-decorrelation fidelity
threshold
$$\rho_\star(R) = \sup_{Q \in O(p)} \min_{1 \le j \le p} e_j^\top R^{1/2} q_j.$$ -/
noncomputable def rhoStar {p : ℕ} [NeZero p] (R : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  sSup (orthMinFidelity R '' (Matrix.orthogonalGroup (Fin p) ℝ : Set (Matrix (Fin p) (Fin p) ℝ)))

/-- Definitional equation for `rhoStar`. -/
theorem rhoStar_def {p : ℕ} [NeZero p] (R : Matrix (Fin p) (Fin p) ℝ) :
    rhoStar R =
      sSup (orthMinFidelity R ''
        (Matrix.orthogonalGroup (Fin p) ℝ : Set (Matrix (Fin p) (Fin p) ℝ))) := by
  rw [rhoStar]

private theorem isCompact_image_orthMinFidelity {p : ℕ} [NeZero p]
    (R : Matrix (Fin p) (Fin p) ℝ) :
    IsCompact (orthMinFidelity R ''
      (Matrix.orthogonalGroup (Fin p) ℝ : Set (Matrix (Fin p) (Fin p) ℝ))) :=
  (TauCeti.Matrix.isCompact_unitaryGroup (n := Fin p) (𝕜 := ℝ)).image
    (continuous_orthMinFidelity R)

private theorem nonempty_image_orthMinFidelity {p : ℕ} [NeZero p]
    (R : Matrix (Fin p) (Fin p) ℝ) :
    (orthMinFidelity R ''
      (Matrix.orthogonalGroup (Fin p) ℝ : Set (Matrix (Fin p) (Fin p) ℝ))).Nonempty :=
  ⟨orthMinFidelity R 1, 1, (Matrix.orthogonalGroup (Fin p) ℝ).one_mem, rfl⟩

/-- Attainment in Definition 1 / Proposition 2 (`\label{prop:rho-star-threshold}`): there exists an
orthogonal matrix `Q ∈ O(p)` achieving `orthMinFidelity R Q = rhoStar R`. -/
theorem exists_mem_orthogonalGroup_orthMinFidelity_eq_rhoStar {p : ℕ} [NeZero p]
    (R : Matrix (Fin p) (Fin p) ℝ) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin p) ℝ, orthMinFidelity R Q = rhoStar R :=
  (isCompact_image_orthMinFidelity R).sSup_mem (nonempty_image_orthMinFidelity R)

/-- For every orthogonal matrix `Q ∈ O(p)`, `orthMinFidelity R Q ≤ rhoStar R`. -/
theorem orthMinFidelity_le_rhoStar {p : ℕ} [NeZero p] (R : Matrix (Fin p) (Fin p) ℝ)
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    orthMinFidelity R Q ≤ rhoStar R :=
  le_csSup (isCompact_image_orthMinFidelity R).bddAbove ⟨Q, hQ, rfl⟩

/-- `rhoStar R` is the greatest element of the image of `O(p)` under `orthMinFidelity R`. -/
theorem isGreatest_image_orthogonalGroup_rhoStar {p : ℕ} [NeZero p]
    (R : Matrix (Fin p) (Fin p) ℝ) :
    IsGreatest
      (orthMinFidelity R '' (Matrix.orthogonalGroup (Fin p) ℝ : Set (Matrix (Fin p) (Fin p) ℝ)))
      (rhoStar R) := by
  refine ⟨(isCompact_image_orthMinFidelity R).sSup_mem (nonempty_image_orthMinFidelity R), ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact orthMinFidelity_le_rhoStar R hQ

/-- Upper-bound characterization of `rhoStar R`: `rhoStar R ≤ c` holds if and only if
`orthMinFidelity R Q ≤ c` for all `Q ∈ O(p)`. -/
@[simp, grind =]
theorem rhoStar_le_iff {p : ℕ} [NeZero p] {R : Matrix (Fin p) (Fin p) ℝ} {c : ℝ} :
    rhoStar R ≤ c ↔ ∀ Q ∈ Matrix.orthogonalGroup (Fin p) ℝ, orthMinFidelity R Q ≤ c := by
  constructor
  · intro h Q hQ
    exact (orthMinFidelity_le_rhoStar R hQ).trans h
  · intro h
    refine csSup_le (nonempty_image_orthMinFidelity R) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact h Q hQ

/-- Proposition 2 (`\label{prop:rho-star-threshold}`): for positive-definite `R`, an exact
decorrelator `T ∈ exactDecorrelatorSet R` satisfying the source-fidelity floor `ρ_min` exists if and
only if `ρ_min ≤ rhoStar R`. -/
theorem exists_exactDecorrelator_satisfiesFidelityFloor_iff_le_rhoStar {p : ℕ} [NeZero p]
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (ρ_min : ℝ) :
    (∃ T ∈ exactDecorrelatorSet R, SatisfiesFidelityFloor R T ρ_min) ↔ ρ_min ≤ rhoStar R := by
  constructor
  · rintro ⟨T, hT, hfid⟩
    obtain ⟨Q, hQ, rfl⟩ := (mem_exactDecorrelatorSet_iff_exists_orthogonal hR).mp hT
    have hle : ρ_min ≤ orthMinFidelity R Q :=
      (satisfiesFidelityFloor_posDefInvSqrt_mul_iff hR Q ρ_min).mp hfid
    exact hle.trans (orthMinFidelity_le_rhoStar R hQ)
  · intro hle
    obtain ⟨Q, hQ, hQeq⟩ := exists_mem_orthogonalGroup_orthMinFidelity_eq_rhoStar R
    refine ⟨posDefInvSqrt R * Q, ?_, ?_⟩
    · rw [← ofOblique_def R Q]
      exact ofOblique_mem_exactDecorrelatorSet_of_mem_orthogonalGroup hR hQ
    · rw [satisfiesFidelityFloor_posDefInvSqrt_mul_iff hR, hQeq]
      exact hle

/-- For positive-definite `R`, a transformation `T` is primal-feasible at floor `ρ_min` with zero
squared decorrelation residual if and only if `T` is an exact decorrelator satisfying the floor
`ρ_min`. -/
theorem mem_coralPrimalFeasibleSet_and_coralSquaredDecorrelation_eq_zero_iff {p : ℕ}
    {R T : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) {ρ_min : ℝ} :
    (T ∈ coralPrimalFeasibleSet R ρ_min ∧ coralSquaredDecorrelation R T = 0) ↔
      (T ∈ exactDecorrelatorSet R ∧ SatisfiesFidelityFloor R T ρ_min) := by
  rw [mem_coralPrimalFeasibleSet_iff]
  constructor
  · rintro ⟨⟨hunit, hfid⟩, hzero⟩
    rw [mem_exactDecorrelatorSet_iff]
    exact ⟨(coralSquaredDecorrelation_eq_zero_iff_mul_eq_one hR.isHermitian.isSymm hunit).mp hzero,
      hfid⟩
  · rintro ⟨hexact, hfid⟩
    have hunit : HasUnitTransformedVar R T :=
      hasUnitTransformedVar_of_mem_exactDecorrelatorSet hexact
    exact ⟨⟨hunit, hfid⟩, coralSquaredDecorrelation_eq_zero_of_mem_exactDecorrelatorSet hexact⟩

/-- Primal regime separation (`sn-article.tex:669-670`): a primal-feasible CORAL transformation with
zero squared residual correlation exists at fidelity floor `ρ_min` if and only if
`ρ_min ≤ rhoStar R`. -/
theorem exists_mem_coralPrimalFeasibleSet_coralSquaredDecorrelation_eq_zero_iff
    {p : ℕ} [NeZero p] {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (ρ_min : ℝ) :
    (∃ T ∈ coralPrimalFeasibleSet R ρ_min, coralSquaredDecorrelation R T = 0) ↔
      ρ_min ≤ rhoStar R := by
  simp_rw [mem_coralPrimalFeasibleSet_and_coralSquaredDecorrelation_eq_zero_iff hR]
  exact exists_exactDecorrelator_satisfiesFidelityFloor_iff_le_rhoStar hR ρ_min

/-- Above the threshold `rhoStar R < ρ_min`, every primal-feasible CORAL solution must retain
strictly positive squared residual correlation (`sn-article.tex:669-670`). -/
theorem coralSquaredDecorrelation_pos_of_mem_coralPrimalFeasibleSet_of_rhoStar_lt
    {p : ℕ} [NeZero p] {R T : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) {ρ_min : ℝ}
    (hlt : rhoStar R < ρ_min) (hT : T ∈ coralPrimalFeasibleSet R ρ_min) :
    0 < coralSquaredDecorrelation R T := by
  refine lt_of_le_of_ne (coralSquaredDecorrelation_nonneg R T) fun h0 ↦ ?_
  have hle : ρ_min ≤ rhoStar R :=
    (exists_mem_coralPrimalFeasibleSet_coralSquaredDecorrelation_eq_zero_iff hR ρ_min).mp
      ⟨T, hT, h0.symm⟩
  exact hlt.not_ge hle

/-- Dual zero-budget threshold characterization: a zero-budget dual-feasible transformation at
fidelity floor `ρ_min` exists if and only if `ρ_min ≤ rhoStar R`. -/
theorem exists_mem_coralDualFeasibleSet_zero_iff_le_rhoStar {p : ℕ} [NeZero p]
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (ρ_min : ℝ) :
    (∃ T : Matrix (Fin p) (Fin p) ℝ, (T, ρ_min) ∈ coralDualFeasibleSet R 0) ↔
      ρ_min ≤ rhoStar R := by
  have hiff : (∃ T : Matrix (Fin p) (Fin p) ℝ, (T, ρ_min) ∈ coralDualFeasibleSet R 0) ↔
      ∃ T ∈ exactDecorrelatorSet R, SatisfiesFidelityFloor R T ρ_min := by
    refine exists_congr fun T ↦ ?_
    rw [mem_coralDualFeasibleSet_zero_iff hR.isHermitian.isSymm, mem_exactDecorrelatorSet_iff]
  exact hiff.trans (exists_exactDecorrelator_satisfiesFidelityFloor_iff_le_rhoStar hR ρ_min)

/-- Dual-threshold bridge linking Section 2.3 and Section 3.2: at zero residual-correlation
budget $\varepsilon = 0$, the optimal dual source fidelity `coralDualMaxFidelity R 0` equals the
exact-decorrelation fidelity threshold `rhoStar R`. -/
theorem coralDualMaxFidelity_zero_eq_rhoStar {p : ℕ} [NeZero p]
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) :
    coralDualMaxFidelity R 0 = rhoStar R := by
  refine le_antisymm ?_ ?_
  · exact (exists_mem_coralDualFeasibleSet_zero_iff_le_rhoStar hR
      (coralDualMaxFidelity R 0)).mp (isGreatest_dualFidelityValues hR le_rfl).1
  · exact (isGreatest_dualFidelityValues hR le_rfl).2
      ((exists_mem_coralDualFeasibleSet_zero_iff_le_rhoStar hR (rhoStar R)).mpr le_rfl)

/-- The optimal primal CORAL residual `coralPrimalMinResidual R ρ_min` is everywhere nonnegative
(including `sInf ∅ = 0` when the feasible set is empty). -/
theorem coralPrimalMinResidual_nonneg {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (ρ_min : ℝ) :
    0 ≤ coralPrimalMinResidual R ρ_min := by
  rw [coralPrimalMinResidual_def]
  exact Real.sInf_nonneg fun _ ⟨T, _, hy⟩ ↦ hy ▸ coralSquaredDecorrelation_nonneg R T

/-- Whenever the primal CORAL feasible set is nonempty (`∀ j, ρ_min ≤ √(R j j)`, guarding
totalized `sInf ∅ = 0`), the optimal primal residual `coralPrimalMinResidual R ρ_min` vanishes if
and only if `ρ_min ≤ rhoStar R` (`sn-article.tex:669-670`). -/
theorem coralPrimalMinResidual_eq_zero_iff_le_rhoStar {p : ℕ} [NeZero p]
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) {ρ_min : ℝ}
    (hne : ∀ j : Fin p, ρ_min ≤ Real.sqrt (R j j)) :
    coralPrimalMinResidual R ρ_min = 0 ↔ ρ_min ≤ rhoStar R := by
  have hne_set : (coralPrimalFeasibleSet R ρ_min).Nonempty :=
    (nonempty_coralPrimalFeasibleSet_iff hR ρ_min).mpr hne
  have hcomp : IsCompact (coralSquaredDecorrelation R '' coralPrimalFeasibleSet R ρ_min) :=
    (isCompact_coralPrimalFeasibleSet hR ρ_min).image (continuous_coralSquaredDecorrelation R)
  have hleast : IsLeast (coralSquaredDecorrelation R '' coralPrimalFeasibleSet R ρ_min)
      (coralPrimalMinResidual R ρ_min) := by
    rw [coralPrimalMinResidual_def]
    exact hcomp.isLeast_sInf (hne_set.image _)
  constructor
  · intro h0
    obtain ⟨T, hT, hTeq⟩ := hleast.1
    rw [h0] at hTeq
    exact (exists_mem_coralPrimalFeasibleSet_coralSquaredDecorrelation_eq_zero_iff hR ρ_min).mp
      ⟨T, hT, hTeq⟩
  · intro hle
    obtain ⟨T, hT, hT0⟩ :=
      (exists_mem_coralPrimalFeasibleSet_coralSquaredDecorrelation_eq_zero_iff hR ρ_min).mpr hle
    exact le_antisymm (hT0 ▸ hleast.2 ⟨T, hT, rfl⟩) (coralPrimalMinResidual_nonneg R ρ_min)

/-- Standardized-correlation version of `coralPrimalMinResidual_eq_zero_iff_le_rhoStar`: for
positive-definite `R` with `R.IsStandardized` and `ρ_min ≤ 1`, `coralPrimalMinResidual R ρ_min = 0`
if and only if `ρ_min ≤ rhoStar R`. -/
theorem coralPrimalMinResidual_eq_zero_iff_le_rhoStar_of_isStandardized {p : ℕ} [NeZero p]
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (hstd : R.IsStandardized) {ρ_min : ℝ}
    (hρ : ρ_min ≤ 1) :
    coralPrimalMinResidual R ρ_min = 0 ↔ ρ_min ≤ rhoStar R :=
  coralPrimalMinResidual_eq_zero_iff_le_rhoStar hR (fun j ↦ by simp [hstd j, hρ])

/-- Whenever `rhoStar R < ρ_min` and `coralPrimalFeasibleSet R ρ_min` is nonempty
(`∀ j, ρ_min ≤ √(R j j)`), the optimal primal residual `coralPrimalMinResidual R ρ_min` is
strictly positive (`sn-article.tex:669-670`). -/
theorem coralPrimalMinResidual_pos_of_rhoStar_lt {p : ℕ} [NeZero p]
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) {ρ_min : ℝ}
    (hne : ∀ j : Fin p, ρ_min ≤ Real.sqrt (R j j)) (hlt : rhoStar R < ρ_min) :
    0 < coralPrimalMinResidual R ρ_min :=
  lt_of_le_of_ne (coralPrimalMinResidual_nonneg R ρ_min) fun h0 ↦
    hlt.not_ge ((coralPrimalMinResidual_eq_zero_iff_le_rhoStar hR hne).mp h0.symm)

/-- Standardized-correlation version of `coralPrimalMinResidual_pos_of_rhoStar_lt`: for
positive-definite `R` with `R.IsStandardized` and `rhoStar R < ρ_min ≤ 1`,
`0 < coralPrimalMinResidual R ρ_min`. -/
theorem coralPrimalMinResidual_pos_of_rhoStar_lt_of_isStandardized {p : ℕ} [NeZero p]
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (hstd : R.IsStandardized) {ρ_min : ℝ}
    (hρ : ρ_min ≤ 1) (hlt : rhoStar R < ρ_min) :
    0 < coralPrimalMinResidual R ρ_min :=
  coralPrimalMinResidual_pos_of_rhoStar_lt hR (fun j ↦ by simp [hstd j, hρ]) hlt

end RhoStar

/-! ### Section 3.3: Rigorous bounds for $\rho_\star(R)$ (Proposition 3) -/

section RhoBounds

/-- The common source fidelity $\min_j (R^{1/2})_{jj}$ achieved by the ZCA whitening choice
$Q = I$ in `\eqref{eq:rho-basic-bounds}`. -/
noncomputable def zcaMinFidelity {p : ℕ} [NeZero p] (R : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : Fin p ↦ covSqrt R j j)

/-- Definitional equation for `zcaMinFidelity`. -/
theorem zcaMinFidelity_def {p : ℕ} [NeZero p] (R : Matrix (Fin p) (Fin p) ℝ) :
    zcaMinFidelity R = Finset.univ.inf' Finset.univ_nonempty (fun j : Fin p ↦ covSqrt R j j) := by
  rw [zcaMinFidelity]

/-- Every diagonal entry of `covSqrt R` is at least `zcaMinFidelity R`. -/
theorem zcaMinFidelity_le {p : ℕ} [NeZero p] (R : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    zcaMinFidelity R ≤ covSqrt R j j :=
  Finset.inf'_le (fun k : Fin p ↦ covSqrt R k k) (Finset.mem_univ j)

/-- Lower-bound characterization of `zcaMinFidelity R`. -/
@[simp, grind =]
theorem le_zcaMinFidelity_iff {p : ℕ} [NeZero p] {R : Matrix (Fin p) (Fin p) ℝ} {c : ℝ} :
    c ≤ zcaMinFidelity R ↔ ∀ j : Fin p, c ≤ covSqrt R j j := by
  simp [zcaMinFidelity_def]

/-- At the identity orthogonal factor `Q = 1`, `orthMinFidelity R 1` equals `zcaMinFidelity R`. -/
@[simp, grind =]
theorem orthMinFidelity_one {p : ℕ} [NeZero p] (R : Matrix (Fin p) (Fin p) ℝ) :
    orthMinFidelity R 1 = zcaMinFidelity R := by
  rw [orthMinFidelity_eq_inf'_mul_apply, Matrix.mul_one, zcaMinFidelity_def]

/-- Proposition 3 lower bound (`\eqref{eq:rho-basic-bounds}` left inequality):
$\min_j (R^{1/2})_{jj} \le \rho_\star(R)$. -/
theorem zcaMinFidelity_le_rhoStar {p : ℕ} [NeZero p] (R : Matrix (Fin p) (Fin p) ℝ) :
    zcaMinFidelity R ≤ rhoStar R := by
  rw [← orthMinFidelity_one R]
  exact orthMinFidelity_le_rhoStar R (Matrix.orthogonalGroup (Fin p) ℝ).one_mem

/-- For positive-definite `R`, the ZCA minimum source fidelity `zcaMinFidelity R` is strictly
positive. -/
theorem zcaMinFidelity_pos {p : ℕ} [NeZero p] {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosDef) : 0 < zcaMinFidelity R := by
  rw [zcaMinFidelity_def, Finset.lt_inf'_iff]
  intro j _
  exact hR.posDef_covSqrt.diag_pos

/-- For positive-definite `R`, the exact-decorrelation fidelity threshold `rhoStar R` is strictly
positive. -/
theorem rhoStar_pos {p : ℕ} [NeZero p] {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) :
    0 < rhoStar R :=
  (zcaMinFidelity_pos hR).trans_le (zcaMinFidelity_le_rhoStar R)

/-- The $p \times |S|$ column submatrix $(R^{1/2})_{[:,S]}$ consisting of the columns of $R^{1/2}$
indexed by a subset $S \subseteq \{1, \ldots, p\}$. -/
noncomputable def covSqrtColSubmatrix {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (S : Finset (Fin p)) : Matrix (Fin p) S ℝ :=
  (covSqrt R).submatrix id ((↑) : S → Fin p)

/-- Definitional equation for `covSqrtColSubmatrix`. -/
theorem covSqrtColSubmatrix_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (S : Finset (Fin p)) :
    covSqrtColSubmatrix R S = (covSqrt R).submatrix id ((↑) : S → Fin p) := by
  rw [covSqrtColSubmatrix]

@[simp, grind =]
theorem covSqrtColSubmatrix_apply {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (S : Finset (Fin p))
    (i : Fin p) (s : S) :
    covSqrtColSubmatrix R S i s = covSqrt R i s.1 := by
  rw [covSqrtColSubmatrix_def, submatrix_apply, id_eq]

/-- The normalized subset nuclear-norm bound
$$\frac{\left\lVert (R^{1/2})_{[:,S]} \right\rVert_\ast}{|S|}$$
from Proposition 3 (`\eqref{eq:rho-subset-bound}`). -/
noncomputable def subsetNuclearBound {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (S : Finset (Fin p)) : ℝ :=
  (covSqrtColSubmatrix R S).traceNorm / (S.card : ℝ)

/-- Definitional equation for `subsetNuclearBound`. -/
theorem subsetNuclearBound_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (S : Finset (Fin p)) :
    subsetNuclearBound R S = (covSqrtColSubmatrix R S).traceNorm / (S.card : ℝ) := by
  rw [subsetNuclearBound]

/-- Trace-submatrix identity from the proof of Proposition 3 (`sn-article.tex:754-759`):
$$\sum_{j \in S} e_j^\top R^{1/2} q_j =
  \mathrm{tr}\!\left[\bigl(R^{1/2}\bigr)_{[:,S]}^\top Q_{[:,S]}\right].$$ -/
theorem sum_single_dotProduct_covSqrt_col_eq_trace_submatrix {p : ℕ}
    (R Q : Matrix (Fin p) (Fin p) ℝ) (S : Finset (Fin p)) :
    ∑ j ∈ S, (Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ Q.col j) =
      ((covSqrtColSubmatrix R S)ᵀ * Q.submatrix id ((↑) : S → Fin p)).trace := by
  rw [← Finset.sum_coe_sort S (fun j ↦ Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ Q.col j)]
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [single_one_dotProduct_covSqrt_mulVec_col, Matrix.mul_apply, diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [transpose_apply, covSqrtColSubmatrix_apply, submatrix_apply, id_eq,
    (isSymm_covSqrt R).apply s.1 i]

/-- Core Ky Fan / nuclear-norm trace-pairing inequality from Proposition 3
(`sn-article.tex:754-769`): for any orthogonal matrix $Q \in O(p)$ and subset
$S \subseteq \{1, \ldots, p\}$,
$$\sum_{j \in S} e_j^\top R^{1/2} q_j \le \left\lVert (R^{1/2})_{[:,S]} \right\rVert_\ast.$$ -/
theorem sum_single_dotProduct_covSqrt_col_le_traceNorm_covSqrtColSubmatrix {p : ℕ}
    (R : Matrix (Fin p) (Fin p) ℝ) {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin p) ℝ) (S : Finset (Fin p)) :
    ∑ j ∈ S, (Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ Q.col j) ≤
      (covSqrtColSubmatrix R S).traceNorm := by
  let A : Matrix (Fin p) S ℝ := covSqrtColSubmatrix R S
  let v : S → EuclideanSpace ℝ S := fun s ↦ (EuclideanSpace.basisFun S ℝ) s
  let u : S → EuclideanSpace ℝ (Fin p) := fun s ↦ WithLp.toLp 2 (Q.col s.1)
  have hv : Orthonormal ℝ v := (EuclideanSpace.basisFun S ℝ).orthonormal
  have hQtQ : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' (Fin p) ℝ).mp hQ
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro s t
    have hcol : inner ℝ (u s) (u t) = (Qᵀ * Q) t.1 s.1 := by
      simp [u, PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, mul_comm]
    rw [hcol, hQtQ, Matrix.one_apply]
    by_cases hst : s = t
    · subst hst; simp
    · have hne : t.1 ≠ s.1 := fun h ↦ hst (Subtype.ext h.symm)
      simp [hst, hne]
  have hterm (s : S) :
      RCLike.re (inner ℝ (u s) ((toEuclideanLin A) (v s))) =
        Pi.single s.1 1 ⬝ᵥ covSqrt R *ᵥ Q.col s.1 := by
    rw [single_one_dotProduct_covSqrt_mulVec_col]
    have hAv : (toEuclideanLin A) (v s) = WithLp.toLp 2 (fun i : Fin p ↦ covSqrt R i s.1) := by
      ext i
      simp [A, v, toLpLin_apply, EuclideanSpace.basisFun_apply, mulVec_single]
    rw [hAv]
    simp only [u, RCLike.re_to_real, PiLp.inner_apply, RCLike.inner_apply, col_apply,
      conj_trivial, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(isSymm_covSqrt R).apply i s.1]
  have hsum : ∑ j ∈ S, (Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ Q.col j) =
      ∑ s : S, RCLike.re (inner ℝ (u s) ((toEuclideanLin A) (v s))) := by
    rw [← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun s _ ↦ (hterm s).symm
  rw [hsum, traceNorm_def]
  exact LinearMap.sum_re_inner_apply_le_kyFanSum (toEuclideanLin A) u v hu hv

/-- For every orthogonal matrix $Q \in O(p)$ and nonempty subset $S \subseteq \{1, \ldots, p\}$,
`orthMinFidelity R Q ≤ subsetNuclearBound R S`. -/
theorem orthMinFidelity_le_subsetNuclearBound {p : ℕ} [NeZero p]
    (R : Matrix (Fin p) (Fin p) ℝ) {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin p) ℝ) {S : Finset (Fin p)} (hS : S.Nonempty) :
    orthMinFidelity R Q ≤ subsetNuclearBound R S := by
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  rw [subsetNuclearBound_def, le_div_iff₀ hcard_pos]
  calc orthMinFidelity R Q * (S.card : ℝ)
    _ = ∑ _j ∈ S, orthMinFidelity R Q := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ S, (Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ Q.col j) :=
      Finset.sum_le_sum fun j _ ↦ orthMinFidelity_le R Q j
    _ ≤ (covSqrtColSubmatrix R S).traceNorm :=
      sum_single_dotProduct_covSqrt_col_le_traceNorm_covSqrtColSubmatrix R hQ S

/-- Proposition 3 subset nuclear-norm bound (`\eqref{eq:rho-subset-bound}`): for any nonempty subset
$S \subseteq \{1, \ldots, p\}$,
$$\rho_\star(R) \le \frac{\left\lVert (R^{1/2})_{[:,S]} \right\rVert_\ast}{|S|}.$$ -/
theorem rhoStar_le_subsetNuclearBound {p : ℕ} [NeZero p] (R : Matrix (Fin p) (Fin p) ℝ)
    {S : Finset (Fin p)} (hS : S.Nonempty) :
    rhoStar R ≤ subsetNuclearBound R S :=
  rhoStar_le_iff.mpr fun _ hQ ↦ orthMinFidelity_le_subsetNuclearBound R hQ hS

/-- The family of nonempty subsets of `Fin p` is nonempty whenever `NeZero p`. -/
theorem filter_nonempty_finset_nonempty {p : ℕ} [NeZero p] :
    (Finset.univ.filter (fun S : Finset (Fin p) ↦ S.Nonempty)).Nonempty :=
  ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩⟩

/-- The sharpest subset nuclear-norm bound
$$\min_{\varnothing \ne S \subseteq \{1, \ldots, p\}}
  \frac{\left\lVert (R^{1/2})_{[:,S]} \right\rVert_\ast}{|S|}$$
from Proposition 3 (`\eqref{eq:rho-best-subset-bound}`). -/
noncomputable def bestSubsetNuclearBound {p : ℕ} [NeZero p] (R : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (Finset.univ.filter (fun S : Finset (Fin p) ↦ S.Nonempty)).inf'
    filter_nonempty_finset_nonempty (subsetNuclearBound R)

/-- Definitional equation for `bestSubsetNuclearBound`. -/
theorem bestSubsetNuclearBound_def {p : ℕ} [NeZero p] (R : Matrix (Fin p) (Fin p) ℝ) :
    bestSubsetNuclearBound R =
      (Finset.univ.filter (fun S : Finset (Fin p) ↦ S.Nonempty)).inf'
        filter_nonempty_finset_nonempty (subsetNuclearBound R) := by
  rw [bestSubsetNuclearBound]

/-- For every nonempty subset $S \subseteq \{1, \ldots, p\}$,
`bestSubsetNuclearBound R ≤ subsetNuclearBound R S`. -/
theorem bestSubsetNuclearBound_le_subsetNuclearBound {p : ℕ} [NeZero p]
    (R : Matrix (Fin p) (Fin p) ℝ) {S : Finset (Fin p)} (hS : S.Nonempty) :
    bestSubsetNuclearBound R ≤ subsetNuclearBound R S :=
  Finset.inf'_le (subsetNuclearBound R) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- Lower-bound characterization of `bestSubsetNuclearBound R`. -/
@[simp, grind =]
theorem le_bestSubsetNuclearBound_iff {p : ℕ} [NeZero p] {R : Matrix (Fin p) (Fin p) ℝ} {c : ℝ} :
    c ≤ bestSubsetNuclearBound R ↔
      ∀ S : Finset (Fin p), S.Nonempty → c ≤ subsetNuclearBound R S := by
  rw [bestSubsetNuclearBound_def, Finset.le_inf'_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The minimum over nonempty subsets $S \subseteq \{1, \ldots, p\}$ defining
`bestSubsetNuclearBound R` is attained by some nonempty subset `S`. -/
theorem exists_nonempty_finset_subsetNuclearBound_eq_bestSubsetNuclearBound {p : ℕ} [NeZero p]
    (R : Matrix (Fin p) (Fin p) ℝ) :
    ∃ S : Finset (Fin p), S.Nonempty ∧ subsetNuclearBound R S = bestSubsetNuclearBound R := by
  obtain ⟨S, hS, hSeq⟩ :=
    Finset.exists_mem_eq_inf' filter_nonempty_finset_nonempty (subsetNuclearBound R)
  exact ⟨S, (Finset.mem_filter.mp hS).2, hSeq.symm⟩

/-- Proposition 3 best-subset nuclear-norm bound (`\eqref{eq:rho-best-subset-bound}`):
$$\rho_\star(R) \le
  \min_{\varnothing \ne S \subseteq \{1, \ldots, p\}}
    \frac{\left\lVert (R^{1/2})_{[:,S]} \right\rVert_\ast}{|S|}.$$ -/
theorem rhoStar_le_bestSubsetNuclearBound {p : ℕ} [NeZero p] (R : Matrix (Fin p) (Fin p) ℝ) :
    rhoStar R ≤ bestSubsetNuclearBound R :=
  le_bestSubsetNuclearBound_iff.mpr fun _ hS ↦ rhoStar_le_subsetNuclearBound R hS

/-- For `S = Finset.univ`, the nuclear norm of the full column submatrix
`(covSqrtColSubmatrix R Finset.univ)` equals `(covSqrt R).trace`. -/
@[simp, grind =]
theorem covSqrtColSubmatrix_univ_traceNorm {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) :
    (covSqrtColSubmatrix R Finset.univ).traceNorm = (covSqrt R).trace := by
  have heq : (covSqrtColSubmatrix R Finset.univ).traceNorm = (covSqrt R).traceNorm :=
    traceNorm_submatrix_equiv (Equiv.refl (Fin p))
      (Equiv.subtypeUnivEquiv Finset.mem_univ) (covSqrt R)
  rw [heq, (posSemidef_covSqrt R).traceNorm_eq_trace_real]

/-- Full-matrix trace identity (`sn-article.tex:728-731`):
$$\sum_{j=1}^p e_j^\top R^{1/2} q_j = \mathrm{tr}(R^{1/2} Q).$$ -/
theorem sum_univ_single_dotProduct_covSqrt_col_eq_trace_mul {p : ℕ}
    (R Q : Matrix (Fin p) (Fin p) ℝ) :
    ∑ j : Fin p, (Pi.single j 1 ⬝ᵥ covSqrt R *ᵥ Q.col j) = (covSqrt R * Q).trace := by
  simp only [single_one_dotProduct_covSqrt_mulVec_col, Matrix.trace, diag_apply]

/-- Full-matrix orthogonal trace bound (`sn-article.tex:732-734`): for any orthogonal
$Q \in O(p)$, $\mathrm{tr}(R^{1/2} Q) \le \lVert R^{1/2} \rVert_\ast = \mathrm{tr}(R^{1/2})$. -/
theorem trace_covSqrt_mul_orthogonal_le_trace_covSqrt {p : ℕ}
    (R : Matrix (Fin p) (Fin p) ℝ) {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    (covSqrt R * Q).trace ≤ (covSqrt R).trace := by
  rw [← sum_univ_single_dotProduct_covSqrt_col_eq_trace_mul,
    ← covSqrtColSubmatrix_univ_traceNorm]
  exact sum_single_dotProduct_covSqrt_col_le_traceNorm_covSqrtColSubmatrix R hQ Finset.univ

/-- Evaluating `subsetNuclearBound R` on `S = Finset.univ` recovers the full-matrix trace bound
`\mathrm{tr}(R^{1/2}) / p`. -/
@[simp, grind =]
theorem subsetNuclearBound_univ {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) :
    subsetNuclearBound R Finset.univ = (covSqrt R).trace / (p : ℝ) := by
  simp [subsetNuclearBound_def]

/-- The best-subset nuclear-norm bound is at most the full-matrix trace bound
`\mathrm{tr}(R^{1/2}) / p`. -/
theorem bestSubsetNuclearBound_le_trace_covSqrt_div {p : ℕ} [NeZero p]
    (R : Matrix (Fin p) (Fin p) ℝ) :
    bestSubsetNuclearBound R ≤ (covSqrt R).trace / (p : ℝ) := by
  rw [← subsetNuclearBound_univ R]
  exact bestSubsetNuclearBound_le_subsetNuclearBound R Finset.univ_nonempty

/-- Proposition 3 full-matrix trace upper bound (`\eqref{eq:rho-basic-bounds}` middle inequality):
$$\rho_\star(R) \le \frac{\mathrm{tr}(R^{1/2})}{p}.$$ -/
theorem rhoStar_le_trace_covSqrt_div {p : ℕ} [NeZero p] (R : Matrix (Fin p) (Fin p) ℝ) :
    rhoStar R ≤ (covSqrt R).trace / (p : ℝ) :=
  (rhoStar_le_bestSubsetNuclearBound R).trans (bestSubsetNuclearBound_le_trace_covSqrt_div R)

/-- For positive-semidefinite `R`, every diagonal entry `(covSqrt R) j j` satisfies
`(covSqrt R j j) ^ 2 ≤ R j j`. -/
theorem sq_covSqrt_diag_le {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosSemidef) (j : Fin p) :
    (covSqrt R j j) ^ 2 ≤ R j j := by
  have hjj : ∑ k : Fin p, (covSqrt R j k) ^ 2 = R j j := by
    calc ∑ k : Fin p, (covSqrt R j k) ^ 2
      _ = ∑ k : Fin p, covSqrt R j k * covSqrt R k j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [(isSymm_covSqrt R).apply j k, sq]
      _ = (covSqrt R * covSqrt R) j j := (Matrix.mul_apply ..).symm
      _ = R j j := by rw [hR.covSqrt_mul_self]
  rw [← hjj]
  exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (covSqrt R j k)) (Finset.mem_univ j)

/-- For a positive-semidefinite standardized correlation matrix `R`, every diagonal entry of
`covSqrt R` is at most `1`. -/
theorem covSqrt_diag_le_one_of_isStandardized {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosSemidef) (hstd : R.IsStandardized) (j : Fin p) :
    covSqrt R j j ≤ 1 := by
  have hsq : (covSqrt R j j) ^ 2 ≤ 1 := by
    simpa only [hstd j] using sq_covSqrt_diag_le hR j
  nlinarith [sq_nonneg (covSqrt R j j - 1)]

/-- Proposition 3 normalized trace bound (`\eqref{eq:rho-basic-bounds}` right inequality): for any
positive-semidefinite standardized correlation matrix `R`,
$$\frac{\mathrm{tr}(R^{1/2})}{p} \le 1.$$ -/
theorem trace_covSqrt_div_le_one {p : ℕ} [NeZero p] {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosSemidef) (hstd : R.IsStandardized) :
    (covSqrt R).trace / (p : ℝ) ≤ 1 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  rw [div_le_one hp, Matrix.trace]
  calc ∑ j : Fin p, covSqrt R j j
    _ ≤ ∑ _j : Fin p, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ covSqrt_diag_le_one_of_isStandardized hR hstd j
    _ = p := by simp

/-- Combined chain of bounds for Proposition 3 (`\label{prop:rho-bounds}`,
`\eqref{eq:rho-basic-bounds}` and `\eqref{eq:rho-best-subset-bound}`): for any positive-definite
standardized correlation matrix `R`,
$$\min_j (R^{1/2})_{jj} \le \rho_\star(R) \le
  \min_{\varnothing \ne S \subseteq \{1, \ldots, p\}}
    \frac{\left\lVert (R^{1/2})_{[:,S]} \right\rVert_\ast}{|S|}
  \le \frac{\mathrm{tr}(R^{1/2})}{p} \le 1.$$ -/
theorem zcaMinFidelity_le_rhoStar_and_rhoStar_le_trace_div_le_one {p : ℕ} [NeZero p]
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (hstd : R.IsStandardized) :
    zcaMinFidelity R ≤ rhoStar R ∧
      rhoStar R ≤ bestSubsetNuclearBound R ∧
      bestSubsetNuclearBound R ≤ (covSqrt R).trace / (p : ℝ) ∧
      (covSqrt R).trace / (p : ℝ) ≤ 1 :=
  ⟨zcaMinFidelity_le_rhoStar R,
    rhoStar_le_bestSubsetNuclearBound R,
    bestSubsetNuclearBound_le_trace_covSqrt_div R,
    trace_covSqrt_div_le_one hR.posSemidef hstd⟩

end RhoBounds

/-! ### Exact evaluation and regime separation on `coralWitnessCorr` (`Fin 2`) -/

section WitnessEvaluation

/-- Exact evaluation of `zcaMinFidelity` on the non-degenerate correlation matrix
`coralWitnessCorr`: $\min_j (R^{1/2})_{jj} = 3 / \sqrt{10}$. -/
theorem zcaMinFidelity_coralWitnessCorr :
    zcaMinFidelity coralWitnessCorr = 3 / Real.sqrt 10 := by
  have hdiag : ∀ j : Fin 2, covSqrt coralWitnessCorr j j = 3 / Real.sqrt 10 := fun j ↦ by
    simp [covSqrt_coralWitnessCorr]
  simp [zcaMinFidelity_def, hdiag]

/-- Exact evaluation of the full-matrix trace bound $\mathrm{tr}(R^{1/2}) / 2$ on
`coralWitnessCorr`. -/
theorem trace_covSqrt_coralWitnessCorr_div :
    (covSqrt coralWitnessCorr).trace / (2 : ℝ) = 3 / Real.sqrt 10 := by
  rw [Matrix.trace, Fin.sum_univ_two, covSqrt_coralWitnessCorr]
  simp only [diag_apply, of_apply, ↓reduceIte]
  ring

/-- On `coralWitnessCorr`, the lower and upper bounds in Proposition 3 coincide, certifying the
exact closed-form threshold $\rho_\star(R) = 3 / \sqrt{10}$. -/
theorem rhoStar_coralWitnessCorr :
    rhoStar coralWitnessCorr = 3 / Real.sqrt 10 := by
  refine le_antisymm ?_ ?_
  · calc rhoStar coralWitnessCorr
      _ ≤ (covSqrt coralWitnessCorr).trace / (2 : ℝ) :=
        rhoStar_le_trace_covSqrt_div coralWitnessCorr
      _ = 3 / Real.sqrt 10 := trace_covSqrt_coralWitnessCorr_div
  · calc (3 : ℝ) / Real.sqrt 10
      _ = zcaMinFidelity coralWitnessCorr := zcaMinFidelity_coralWitnessCorr.symm
      _ ≤ rhoStar coralWitnessCorr := zcaMinFidelity_le_rhoStar coralWitnessCorr

/-- On `coralWitnessCorr`, the best-subset nuclear-norm bound also coincides with
$\rho_\star(R) = 3 / \sqrt{10}$. -/
theorem bestSubsetNuclearBound_coralWitnessCorr :
    bestSubsetNuclearBound coralWitnessCorr = 3 / Real.sqrt 10 := by
  refine le_antisymm ?_ ?_
  · calc bestSubsetNuclearBound coralWitnessCorr
      _ ≤ (covSqrt coralWitnessCorr).trace / (2 : ℝ) :=
        bestSubsetNuclearBound_le_trace_covSqrt_div coralWitnessCorr
      _ = 3 / Real.sqrt 10 := trace_covSqrt_coralWitnessCorr_div
  · calc (3 : ℝ) / Real.sqrt 10
      _ = rhoStar coralWitnessCorr := rhoStar_coralWitnessCorr.symm
      _ ≤ bestSubsetNuclearBound coralWitnessCorr :=
        rhoStar_le_bestSubsetNuclearBound coralWitnessCorr

/-- The exact-decorrelation fidelity threshold of `coralWitnessCorr` satisfies
$0 < \rho_\star(R) < 1$ strictly, separating the exact-decorrelation regime
($\rho_{\min} \le 3 / \sqrt{10}$) from the unavoidable positive-residual regime
($3 / \sqrt{10} < \rho_{\min} \le 1$). -/
theorem rhoStar_coralWitnessCorr_lt_one :
    0 < rhoStar coralWitnessCorr ∧ rhoStar coralWitnessCorr < 1 := by
  refine ⟨rhoStar_pos coralWitnessCorr_posDef, ?_⟩
  rw [rhoStar_coralWitnessCorr]
  have hlt : (3 : ℝ) < Real.sqrt 10 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact (div_lt_one (by positivity)).mpr hlt

/-- Explicit regime-separation witness on `coralWitnessCorr`:
- at the threshold floor $\rho_{\min} = 3 / \sqrt{10} = \rho_\star(R)$, ZCA whitening
  `posDefInvSqrt coralWitnessCorr` lies in `coralPrimalFeasibleSet coralWitnessCorr (3 / √10)`
  with zero squared decorrelation residual;
- at the strictly above-threshold floor $\rho_{\min} = 1 > \rho_\star(R)$, the identity matrix `1`
  lies in `coralPrimalFeasibleSet coralWitnessCorr 1`, and every primal-feasible matrix at floor `1`
  has strictly positive squared decorrelation residual. -/
theorem coralWitnessCorr_regime_separation_witness :
    posDefInvSqrt coralWitnessCorr ∈
      coralPrimalFeasibleSet coralWitnessCorr (3 / Real.sqrt 10) ∧
    coralSquaredDecorrelation coralWitnessCorr (posDefInvSqrt coralWitnessCorr) = 0 ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ coralPrimalFeasibleSet coralWitnessCorr 1 ∧
    ∀ T ∈ coralPrimalFeasibleSet coralWitnessCorr 1,
      0 < coralSquaredDecorrelation coralWitnessCorr T := by
  have hzca_exact : posDefInvSqrt coralWitnessCorr ∈ exactDecorrelatorSet coralWitnessCorr :=
    posDefInvSqrt_mem_exactDecorrelatorSet coralWitnessCorr_posDef
  have hzca_fid :
      SatisfiesFidelityFloor coralWitnessCorr (posDefInvSqrt coralWitnessCorr)
        (3 / Real.sqrt 10) := by
    rw [satisfiesFidelityFloor_def]
    intro j
    rw [sourceFidelity_posDefInvSqrt coralWitnessCorr_posDef, covSqrt_coralWitnessCorr]
    simp
  have hzca_primal :
      posDefInvSqrt coralWitnessCorr ∈
        coralPrimalFeasibleSet coralWitnessCorr (3 / Real.sqrt 10) ∧
      coralSquaredDecorrelation coralWitnessCorr (posDefInvSqrt coralWitnessCorr) = 0 :=
    (mem_coralPrimalFeasibleSet_and_coralSquaredDecorrelation_eq_zero_iff
      coralWitnessCorr_posDef).mpr ⟨hzca_exact, hzca_fid⟩
  have hone_primal :
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ coralPrimalFeasibleSet coralWitnessCorr 1 :=
    mem_coralPrimalFeasibleSet_iff.mpr
      ⟨hasUnitTransformedVar_iff_diag_eq_one.mpr fun j ↦ by simp,
        satisfiesFidelityFloor_iff.mpr fun j ↦ by simp⟩
  refine ⟨hzca_primal.1, hzca_primal.2, hone_primal, fun T hT ↦ ?_⟩
  exact coralSquaredDecorrelation_pos_of_mem_coralPrimalFeasibleSet_of_rhoStar_lt
    coralWitnessCorr_posDef rhoStar_coralWitnessCorr_lt_one.2 hT

/-- Closed-form evaluation of the zero-budget dual value `coralDualMaxFidelity coralWitnessCorr 0`,
matching the exact-decorrelation threshold `3 / √10`. -/
theorem coralDualMaxFidelity_coralWitnessCorr_zero :
    coralDualMaxFidelity coralWitnessCorr 0 = 3 / Real.sqrt 10 := by
  rw [coralDualMaxFidelity_zero_eq_rhoStar coralWitnessCorr_posDef, rhoStar_coralWitnessCorr]

/-- Strict separation between the zero-budget dual value (`3 / √10`) and the positive-budget
dual value at `ε = 9 / 25` (`1`) on `coralWitnessCorr`. -/
theorem coralDualMaxFidelity_coralWitnessCorr_zero_lt_nine_div_twentyFive :
    coralDualMaxFidelity coralWitnessCorr 0 <
      coralDualMaxFidelity coralWitnessCorr (9 / 25) := by
  rw [coralDualMaxFidelity_zero_eq_rhoStar coralWitnessCorr_posDef,
    coralOptimization_witnesses.2.2.2.1]
  exact rhoStar_coralWitnessCorr_lt_one.2

/-- Block-diagonal extension `Matrix.blockDiagOne m M` preserves positive definiteness. -/
theorem posDef_blockDiagOne {d m : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    (Matrix.blockDiagOne m M).PosDef := by
  have hfb : (Matrix.fromBlocks M (0 : Matrix (Fin d) (Fin m) ℝ)
      (0 : Matrix (Fin m) (Fin d) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [isHermitian_iff_isSymm]
      exact (isHermitian_iff_isSymm.mp hM.isHermitian).fromBlocks transpose_zero isSymm_one
    · rw [fromBlocks_mulVec, dotProduct_block]
      simp only [star_trivial, zero_mulVec, add_zero, zero_add, one_mulVec,
        Sum.elim_comp_inl, Sum.elim_comp_inr]
      by_cases hxL : x ∘ Sum.inl = 0
      · have hxR : x ∘ Sum.inr ≠ 0 := by
          intro hR
          apply hx
          ext s
          rcases s with i | j
          · exact congrFun hxL i
          · exact congrFun hR j
        have h1 : 0 ≤ (x ∘ Sum.inl) ⬝ᵥ M *ᵥ (x ∘ Sum.inl) := by
          rw [hxL, zero_dotProduct]
        have h2 : 0 < (x ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr) := by
          simpa [star_trivial, one_mulVec] using PosDef.one.dotProduct_mulVec_pos hxR
        exact add_pos_of_nonneg_of_pos h1 h2
      · have h1 : 0 < (x ∘ Sum.inl) ⬝ᵥ M *ᵥ (x ∘ Sum.inl) := by
          simpa [star_trivial] using hM.dotProduct_mulVec_pos hxL
        have h2 : 0 ≤ (x ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr) := by
          simpa [star_trivial, one_mulVec] using
            PosSemidef.one.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
        exact add_pos_of_pos_of_nonneg h1 h2
  rw [Matrix.blockDiagOne_def, reindex_apply]
  exact hfb.submatrix finSumFinEquiv.symm.injective

private theorem blockDiagOne_mul_blockDiagOne {d m : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.blockDiagOne m A * Matrix.blockDiagOne m B = Matrix.blockDiagOne m (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_add]
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp [Matrix.blockDiagOne_apply_castAdd_castAdd, Matrix.blockDiagOne_apply_castAdd_natAdd,
        Matrix.blockDiagOne_apply_natAdd_castAdd, Matrix.mul_apply]
    | right j =>
      simp [Matrix.blockDiagOne_apply_castAdd_castAdd, Matrix.blockDiagOne_apply_castAdd_natAdd,
        Matrix.blockDiagOne_apply_natAdd_natAdd]
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      simp [Matrix.blockDiagOne_apply_natAdd_castAdd, Matrix.blockDiagOne_apply_natAdd_natAdd,
        Matrix.blockDiagOne_apply_castAdd_castAdd]
    | right j =>
      simp [Matrix.blockDiagOne_apply_natAdd_castAdd, Matrix.blockDiagOne_apply_natAdd_natAdd,
        Matrix.blockDiagOne_apply_castAdd_natAdd, ← Matrix.mul_apply]

/-- Principal square root distributes over `Matrix.blockDiagOne` for positive-semidefinite
matrices: `covSqrt (blockDiagOne m M) = blockDiagOne m (covSqrt M)`. -/
theorem covSqrt_blockDiagOne {d m : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) :
    covSqrt (Matrix.blockDiagOne m M) = Matrix.blockDiagOne m (covSqrt M) :=
  (((Matrix.blockDiagOne_posSemidef hM).eq_covSqrt_iff
    (Matrix.blockDiagOne_posSemidef (posSemidef_covSqrt M))).mpr
    (by rw [blockDiagOne_mul_blockDiagOne, hM.covSqrt_mul_self])).symm

/-- Inverse square root distributes over `Matrix.blockDiagOne` for positive-definite matrices:
`posDefInvSqrt (blockDiagOne m M) = blockDiagOne m (posDefInvSqrt M)`. -/
theorem posDefInvSqrt_blockDiagOne {d m : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    posDefInvSqrt (Matrix.blockDiagOne m M) = Matrix.blockDiagOne m (posDefInvSqrt M) := by
  rw [posDefInvSqrt_def]
  refine inv_eq_right_inv ?_
  rw [covSqrt_blockDiagOne hM.posSemidef, blockDiagOne_mul_blockDiagOne,
    hM.covSqrt_mul_posDefInvSqrt]
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simp [Matrix.blockDiagOne_apply_castAdd_castAdd, Matrix.one_apply, Fin.ext_iff]
    | right j =>
      have hne : Fin.castAdd m i ≠ Fin.natAdd d j := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      simp [Matrix.blockDiagOne_apply_castAdd_natAdd, Matrix.one_apply_ne hne]
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      have hne : Fin.natAdd d i ≠ Fin.castAdd m j := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      simp [Matrix.blockDiagOne_apply_natAdd_castAdd, Matrix.one_apply_ne hne]
    | right j => simp [Matrix.blockDiagOne_apply_natAdd_natAdd, Matrix.one_apply, Fin.ext_iff]

/-- Strict sharpening witness for Proposition 3 (`sn-article.tex:68, 685–708`): on the `3 × 3`
positive-definite correlation matrix `R = blockDiagOne 1 coralWitnessCorr`, the subset `{0, 1}`
nuclear-norm bound equals `3 / √10 = rhoStar R = zcaMinFidelity R`, strictly sharper than the
full-matrix trace bound `(covSqrt R).trace / 3 = (6 / √10 + 1) / 3`. -/
theorem bestSubsetNuclearBound_lt_trace_covSqrt_div_witness :
    let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.blockDiagOne 1 coralWitnessCorr
    R.PosDef ∧ R.IsStandardized ∧
      zcaMinFidelity R = 3 / Real.sqrt 10 ∧
      rhoStar R = 3 / Real.sqrt 10 ∧
      bestSubsetNuclearBound R = 3 / Real.sqrt 10 ∧
      bestSubsetNuclearBound R < (covSqrt R).trace / (3 : ℝ) := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.blockDiagOne 1 coralWitnessCorr
  have hR_pd : R.PosDef := posDef_blockDiagOne coralWitnessCorr_posDef
  have hR_std : R.IsStandardized :=
    Matrix.blockDiagOne_isStandardized coralWitnessCorr_isStandardized
  have hcovSqrt : covSqrt R = Matrix.blockDiagOne 1 (covSqrt coralWitnessCorr) :=
    covSqrt_blockDiagOne coralWitnessCorr_posDef.posSemidef
  have hc00 : covSqrt R 0 0 = 3 / Real.sqrt 10 := by
    change covSqrt R (Fin.castAdd 1 (0 : Fin 2)) (Fin.castAdd 1 (0 : Fin 2)) = 3 / Real.sqrt 10
    rw [hcovSqrt, Matrix.blockDiagOne_apply_castAdd_castAdd, covSqrt_coralWitnessCorr]
    simp
  have hc11 : covSqrt R 1 1 = 3 / Real.sqrt 10 := by
    change covSqrt R (Fin.castAdd 1 (1 : Fin 2)) (Fin.castAdd 1 (1 : Fin 2)) = 3 / Real.sqrt 10
    rw [hcovSqrt, Matrix.blockDiagOne_apply_castAdd_castAdd, covSqrt_coralWitnessCorr]
    simp
  have hc22 : covSqrt R 2 2 = 1 := by
    change covSqrt R (Fin.natAdd 2 (0 : Fin 1)) (Fin.natAdd 2 (0 : Fin 1)) = 1
    rw [hcovSqrt, Matrix.blockDiagOne_apply_natAdd_natAdd, Matrix.one_apply_eq]
  have h3_lt_1 : (3 : ℝ) / Real.sqrt 10 < 1 := by
    have hlt : (3 : ℝ) < Real.sqrt 10 := by
      rw [show (3 : ℝ) = Real.sqrt 9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact (div_lt_one (by positivity)).mpr hlt
  have hzca : zcaMinFidelity R = 3 / Real.sqrt 10 := by
    refine le_antisymm ?_ ?_
    · simpa [hc00] using zcaMinFidelity_le R 0
    · rw [le_zcaMinFidelity_iff]
      intro j
      fin_cases j <;> dsimp
      · rw [hc00]
      · rw [hc11]
      · rw [hc22]; exact h3_lt_1.le
  let S : Finset (Fin 3) := {0, 1}
  have hS : S.Nonempty := ⟨0, by simp [S]⟩
  have hS_card : (S.card : ℝ) = 2 := by
    have hc : S.card = 2 := by simp [S]
    simp [hc]
  let e : Fin 2 ≃ S :=
    { toFun := fun j ↦ match j with | 0 => ⟨0, by simp [S]⟩ | 1 => ⟨1, by simp [S]⟩
      invFun := fun s ↦ if s.1 = 0 then 0 else 1
      left_inv := fun j ↦ by fin_cases j <;> rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> rfl }
  let A' : Matrix (Fin 3) (Fin 2) ℝ := (covSqrtColSubmatrix R S).submatrix id e
  let pad23 : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toLinearMap :=
        { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin 3 ↦
            match i with | 0 => v 0 | 1 => v 1 | 2 => 0
          map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
          map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
      norm_map' := fun v ↦ by
        have hsq : ‖(WithLp.toLp 2 fun i : Fin 3 ↦
            match i with | 0 => v 0 | 1 => v 1 | 2 => 0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
            ‖v‖ ^ 2 := by
          simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hcomp : toEuclideanLin A' =
      pad23.toLinearMap ∘ₗ toEuclideanLin (covSqrt coralWitnessCorr) := by
    ext x i
    have he0 : (e 0 : Fin 3) = Fin.castAdd 1 (0 : Fin 2) := rfl
    have he1 : (e 1 : Fin 3) = Fin.castAdd 1 (1 : Fin 2) := rfl
    simp only [toLpLin_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearIsometry.coe_toLinearMap, A', submatrix_apply, id_eq,
      covSqrtColSubmatrix_apply, mulVec, dotProduct, Fin.sum_univ_two, he0, he1]
    fin_cases i
    · change covSqrt R (Fin.castAdd 1 (0 : Fin 2)) (Fin.castAdd 1 (0 : Fin 2)) * x 0 +
          covSqrt R (Fin.castAdd 1 (0 : Fin 2)) (Fin.castAdd 1 (1 : Fin 2)) * x 1 =
        (covSqrt coralWitnessCorr *ᵥ x.ofLp) 0
      rw [hcovSqrt, Matrix.blockDiagOne_apply_castAdd_castAdd,
        Matrix.blockDiagOne_apply_castAdd_castAdd]
      simp [mulVec, dotProduct, Fin.sum_univ_two]
    · change covSqrt R (Fin.castAdd 1 (1 : Fin 2)) (Fin.castAdd 1 (0 : Fin 2)) * x 0 +
          covSqrt R (Fin.castAdd 1 (1 : Fin 2)) (Fin.castAdd 1 (1 : Fin 2)) * x 1 =
        (covSqrt coralWitnessCorr *ᵥ x.ofLp) 1
      rw [hcovSqrt, Matrix.blockDiagOne_apply_castAdd_castAdd,
        Matrix.blockDiagOne_apply_castAdd_castAdd]
      simp [mulVec, dotProduct, Fin.sum_univ_two]
    · change covSqrt R (Fin.natAdd 2 (0 : Fin 1)) (Fin.castAdd 1 (0 : Fin 2)) * x 0 +
          covSqrt R (Fin.natAdd 2 (0 : Fin 1)) (Fin.castAdd 1 (1 : Fin 2)) * x 1 = 0
      rw [hcovSqrt, Matrix.blockDiagOne_apply_natAdd_castAdd,
        Matrix.blockDiagOne_apply_natAdd_castAdd, zero_mul, zero_mul, add_zero]
  have htn : (covSqrtColSubmatrix R S).traceNorm = 6 / Real.sqrt 10 := by
    calc (covSqrtColSubmatrix R S).traceNorm
      _ = A'.traceNorm := (traceNorm_submatrix_equiv (Equiv.refl (Fin 3)) e _).symm
      _ = ∑ k : Fin (Fintype.card (Fin 2)), (toEuclideanLin A').singularValues k :=
        traceNorm_eq_sum_singularValues A'
      _ = ∑ k : Fin (Fintype.card (Fin 2)),
            (toEuclideanLin (covSqrt coralWitnessCorr)).singularValues k := by
        rw [hcomp, LinearMap.singularValues_linearIsometry_comp]
      _ = (covSqrt coralWitnessCorr).traceNorm :=
        (traceNorm_eq_sum_singularValues (covSqrt coralWitnessCorr)).symm
      _ = (covSqrt coralWitnessCorr).trace := (posSemidef_covSqrt _).traceNorm_eq_trace_real
      _ = 6 / Real.sqrt 10 := by
        rw [Matrix.trace, Fin.sum_univ_two, covSqrt_coralWitnessCorr]
        simp only [diag_apply, of_apply, ↓reduceIte]
        ring
  have hsub_bound : subsetNuclearBound R S = 3 / Real.sqrt 10 := by
    rw [subsetNuclearBound_def, htn, hS_card]
    ring
  have hbest_eq : bestSubsetNuclearBound R = 3 / Real.sqrt 10 := by
    refine le_antisymm ?_ ?_
    · exact (bestSubsetNuclearBound_le_subsetNuclearBound R hS).trans hsub_bound.le
    · exact hzca.symm.le.trans
        ((zcaMinFidelity_le_rhoStar R).trans (rhoStar_le_bestSubsetNuclearBound R))
  have hrho_eq : rhoStar R = 3 / Real.sqrt 10 := by
    refine le_antisymm ?_ ?_
    · exact (rhoStar_le_bestSubsetNuclearBound R).trans hbest_eq.le
    · exact hzca.symm.le.trans (zcaMinFidelity_le_rhoStar R)
  have htrace_eq : (covSqrt R).trace / (3 : ℝ) = (6 / Real.sqrt 10 + 1) / 3 := by
    rw [Matrix.trace, Fin.sum_univ_three, diag_apply, diag_apply, diag_apply, hc00, hc11, hc22]
    ring
  refine ⟨hR_pd, hR_std, hzca, hrho_eq, hbest_eq, ?_⟩
  rw [hbest_eq, htrace_eq]
  have h9 : 3 * (3 / Real.sqrt 10) = 6 / Real.sqrt 10 + 3 / Real.sqrt 10 := by ring
  linarith

end WitnessEvaluation

end Papers.arxiv_2608_15319
