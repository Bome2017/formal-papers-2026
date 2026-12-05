module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhia-Elhaq Ouerfelli, Sylvain Arlot, Kevin
   Bleakley, Patrick Pamphile, "Post Hoc Inference for Component Attribution in Multivariate
   Change-Point Detection", arXiv:2607.14814 (v1), https://arxiv.org/abs/2607.14814. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14814.Background

/-!
# Grid-Based Two-Sample Test (GTST) for Post Hoc Change-Point Attribution

This module formalizes Section 3.1 and Appendix A.2 of Dhia-Elhaq Ouerfelli, Sylvain Arlot,
Kevin Bleakley, and
Patrick Pamphile, *"Post Hoc Inference for Component Attribution in Multivariate Change-Point
Detection"* (`arXiv:2607.14814v1`).

## Main declarations

- `Papers.arxiv_2607_14814.gridCount`: grid parameter `m := \lceil 2\delta_n / \eta \rceil`.
- `Papers.arxiv_2607_14814.gridA`, `Papers.arxiv_2607_14814.gridB`,
  `Papers.arxiv_2607_14814.gridC`: discretized segment endpoints `a_\beta(\eta)`,
  `b_\gamma(\eta)`, and `c_\zeta(\eta)`.
- `Papers.arxiv_2607_14814.gridCandidatePair`, `Papers.arxiv_2607_14814.gridCandidateSet`:
  discretized candidate segment pairs `(\widetilde S^-_{i_0, \eta}, \widetilde S^+_{i_0, \eta})`
  and full grid collection `\widetilde{\mathcal E}_{i_0, \eta}`.
- `Papers.arxiv_2607_14814.projOracleLeftSegment`,
  `Papers.arxiv_2607_14814.projOracleRightSegment`: projected oracle segments
  `S^{\star -}_{i_0, \eta}` and `S^{\star +}_{i_0, \eta}`.
- `Papers.arxiv_2607_14814.gridMinLen`, `Papers.arxiv_2607_14814.gridMinLenFirst`,
  `Papers.arxiv_2607_14814.gridMinLenLowerBound`,
  `Papers.arxiv_2607_14814.restrictedGridCandidateSet`,
  `Papers.arxiv_2607_14814.computableGridCandidateSet`: minimal projected segment length bounds
  `\ell_\eta`, `\ell_\eta^-`, `\widetilde\ell_\eta`, and the restricted candidate grid families.
- `Papers.arxiv_2607_14814.projOracleLeftSegment_subset_oracleLeftSegment`,
  `Papers.arxiv_2607_14814.projOracleRightSegment_subset_oracleRightSegment`,
  `Papers.arxiv_2607_14814.gridMinLen_le_card_projOracleLeftSegment`,
  `Papers.arxiv_2607_14814.gridMinLenFirst_le_card_projOracleLeftSegment_one`,
  `Papers.arxiv_2607_14814.gridMinLen_le_card_projOracleRightSegment`,
  `Papers.arxiv_2607_14814.projOraclePair_mem_restrictedGridCandidateSet`,
  `Papers.arxiv_2607_14814.gtst_grid_lemma_on_event`: projected oracle containment, minimal
  length, and restricted grid membership.
- `Papers.arxiv_2607_14814.card_restrictedGridCandidateSet_le_cube`,
  `Papers.arxiv_2607_14814.card_restrictedGridCandidateSet_le_eight`,
  `Papers.arxiv_2607_14814.card_restrictedGridCandidateSet_le_fine`: evaluation complexity bounds
  `(m + 1)^3`, `8` (at `\eta = 2\delta_n`), and `(2\delta_n + 1)^3` (at `\eta = 1`).
- `Papers.arxiv_2607_14814.gtstStat`, `Papers.arxiv_2607_14814.gtstAlgoStat`,
  `Papers.arxiv_2607_14814.gtst_event_inter_reject_le`,
  `Papers.arxiv_2607_14814.gtst_typeI_error_le`,
  `Papers.arxiv_2607_14814.gtst_computable_event_inter_reject_le`,
  `Papers.arxiv_2607_14814.gtst_computable_typeI_error_le`,
  `Papers.arxiv_2607_14814.gtstAlgo_typeI_error_le`: GTST global test statistic, plug-in guarded
  algorithm, and Type I error control at level `\alpha_0 + \alpha_1`.

## Source correspondence

- `03_methodes_noproof.tex`:
  , , , ,
  .
- `06_proof.tex`: .

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace Papers.arxiv_2607_14814

/-! ### 1. Discretized Grid Boundaries and Projected Oracle Segments -/

section GridDefinitions

variable {n : ℤ} {κ : ℕ}

/-- Number of grid steps `m := \lceil 2\delta_n / \eta \rceil` parametrizing the GTST candidate
boundaries. -/
noncomputable def gridCount (δ_n η : ℤ) : ℤ :=
  ⌈(2 * (δ_n : ℝ)) / (η : ℝ)⌉

theorem gridCount_def (δ_n η : ℤ) :
    gridCount δ_n η = ⌈(2 * (δ_n : ℝ)) / (η : ℝ)⌉ :=
  rfl

/-- For `\delta_n \ge 0` and `\eta > 0`, `0 \le m`. -/
theorem gridCount_nonneg {δ_n η : ℤ} (hδ : 0 ≤ δ_n) (hη : 0 < η) :
    0 ≤ gridCount δ_n η := by
  rw [gridCount]
  exact Int.ceil_nonneg (by positivity)

/-- Coarsest grid step `\eta = 2\delta_n` (for `\delta_n > 0`) gives `m = 1`. -/
theorem gridCount_two_mul_self {δ_n : ℤ} (hδ : 0 < δ_n) :
    gridCount δ_n (2 * δ_n) = 1 := by
  have hne : (2 * (δ_n : ℝ)) ≠ 0 := by positivity
  simp [gridCount, Int.cast_mul, hne]

/-- Finest grid step `\eta = 1` gives `m = 2\delta_n`. -/
@[simp, grind =]
theorem gridCount_one (δ_n : ℤ) :
    gridCount δ_n 1 = 2 * δ_n := by
  have h : (2 * (δ_n : ℝ)) / (1 : ℝ) = ((2 * δ_n : ℤ) : ℝ) := by push_cast; ring
  rw [gridCount, Int.cast_one, h, Int.ceil_intCast]

/-- Left candidate boundary `a_\beta(\eta)` of the GTST procedure. -/
noncomputable def gridA (τ_hat : Segmentation n κ) (δ_n η : ℤ) (i₀ : ℕ) (β : ℤ) : ℤ :=
  let ind : ℤ := if i₀ - 1 ≠ 0 then 1 else 0
  let indEq : ℤ := if i₀ - 1 = 0 then 1 else 0
  (⌊(τ_hat.pts (i₀ - 1) : ℝ) / (η : ℝ) - ((δ_n : ℝ) / (η : ℝ)) * (ind : ℝ)⌋ +
    (1 + β) * ind) * η + indEq

/-- Middle candidate boundary `b_\gamma(\eta)` of the GTST procedure. -/
noncomputable def gridB (τ_hat : Segmentation n κ) (δ_n η : ℤ) (i₀ : ℕ) (γ : ℤ) : ℤ :=
  (⌊(τ_hat.pts i₀ : ℝ) / (η : ℝ) - (δ_n : ℝ) / (η : ℝ)⌋ + γ) * η

/-- Right candidate boundary `c_\zeta(\eta)` of the GTST procedure. -/
noncomputable def gridC (τ_hat : Segmentation n κ) (δ_n η : ℤ) (i₀ : ℕ) (ζ : ℤ) : ℤ :=
  let ind : ℤ := if i₀ + 1 ≠ κ then 1 else 0
  let indEq : ℤ := if i₀ + 1 = κ then 1 else 0
  max (min ((⌊(τ_hat.pts (i₀ + 1) : ℝ) / (η : ℝ) - ((δ_n : ℝ) / (η : ℝ)) * (ind : ℝ)⌋ +
    ζ * ind) * η) n) (n * indEq)

/-- Discretized candidate segment pair
`(\widetilde S^-_{i_0, \eta}, \widetilde S^+_{i_0, \eta}) =
(⟦a_\beta(\eta), b_\gamma(\eta)⟧, ⟦b_\gamma(\eta) + \eta, c_\zeta(\eta)⟧)`. -/
noncomputable def gridCandidatePair (τ_hat : Segmentation n κ) (δ_n η : ℤ) (i₀ : ℕ)
    (β γ ζ : ℤ) : Finset ℤ × Finset ℤ :=
  (Finset.Icc (gridA τ_hat δ_n η i₀ β) (gridB τ_hat δ_n η i₀ γ),
   Finset.Icc (gridB τ_hat δ_n η i₀ γ + η) (gridC τ_hat δ_n η i₀ ζ))

/-- Parameter cube `⟦0, m⟧^3` indexing GTST candidate segment pairs. -/
noncomputable def gridIndexBox (δ_n η : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  let I := Finset.Icc 0 (gridCount δ_n η)
  I ×ˢ (I ×ˢ I)

@[simp, grind =]
theorem mem_gridIndexBox_iff (δ_n η : ℤ) (p : ℤ × ℤ × ℤ) :
    p ∈ gridIndexBox δ_n η ↔
      (0 ≤ p.1 ∧ p.1 ≤ gridCount δ_n η) ∧
        (0 ≤ p.2.1 ∧ p.2.1 ≤ gridCount δ_n η) ∧
        (0 ≤ p.2.2 ∧ p.2.2 ≤ gridCount δ_n η) := by
  simp [gridIndexBox]

/-- Full discretized candidate family `\widetilde{\mathcal E}_{i_0, \eta}`. -/
noncomputable def gridCandidateSet (τ_hat : Segmentation n κ) (δ_n η : ℤ) (i₀ : ℕ) :
    Finset (Finset ℤ × Finset ℤ) :=
  (gridIndexBox δ_n η).image (fun p ↦ gridCandidatePair τ_hat δ_n η i₀ p.1 p.2.1 p.2.2)

/-- Projected left oracle segment `S^{\star -}_{i_0, \eta}` on the grid `\eta`. -/
noncomputable def projOracleLeftSegment (τ : Segmentation n κ) (η : ℤ) (i₀ : ℕ) : Finset ℤ :=
  let ind : ℤ := if i₀ - 1 ≠ 0 then 1 else 0
  let indEq : ℤ := if i₀ - 1 = 0 then 1 else 0
  Finset.Icc ((⌊(τ.pts (i₀ - 1) : ℝ) / (η : ℝ)⌋ + ind) * η + indEq)
    (⌊(τ.pts i₀ : ℝ) / (η : ℝ)⌋ * η)

/-- Projected right oracle segment `S^{\star +}_{i_0, \eta}` on the grid `\eta`. -/
noncomputable def projOracleRightSegment (τ : Segmentation n κ) (η : ℤ) (i₀ : ℕ) : Finset ℤ :=
  let indEq : ℤ := if i₀ + 1 = κ then 1 else 0
  Finset.Icc ((⌊(τ.pts i₀ : ℝ) / (η : ℝ)⌋ + 1) * η)
    (max (⌊(τ.pts (i₀ + 1) : ℝ) / (η : ℝ)⌋ * η) (n * indEq))

/-- Guaranteed minimal length parameter
`\ell_\eta := (\lfloor n\underline{\Lambda}_{\tau^\star} / \eta \rfloor - 1)\eta + 1`. -/
noncomputable def gridMinLen (τ : Segmentation n κ) (η : ℤ) : ℤ :=
  (⌊(τ.minSegLen : ℝ) / (η : ℝ)⌋ - 1) * η + 1

/-- Guaranteed minimal length parameter
`\ell_\eta^- := \lfloor n\underline{\Lambda}_{\tau^\star} / \eta \rfloor \eta` for `i_0 = 1`. -/
noncomputable def gridMinLenFirst (τ : Segmentation n κ) (η : ℤ) : ℤ :=
  ⌊(τ.minSegLen : ℝ) / (η : ℝ)⌋ * η

/-- Expression of `\ell_\eta` in terms of `n * \underline{\Lambda}_{\tau^\star}` when `n \ne 0`. -/
theorem gridMinLen_eq_of_relMinSegLen (τ : Segmentation n κ) (hn : n ≠ 0) (η : ℤ) :
    gridMinLen τ η = (⌊((n : ℝ) * τ.relMinSegLen) / (η : ℝ)⌋ - 1) * η + 1 := by
  rw [τ.mul_relMinSegLen hn, gridMinLen]

/-- Expression of `\ell_\eta^-` in terms of `n * \underline{\Lambda}_{\tau^\star}` when `n \ne 0`.
-/
theorem gridMinLenFirst_eq_of_relMinSegLen (τ : Segmentation n κ) (hn : n ≠ 0) (η : ℤ) :
    gridMinLenFirst τ η = ⌊((n : ℝ) * τ.relMinSegLen) / (η : ℝ)⌋ * η := by
  rw [τ.mul_relMinSegLen hn, gridMinLenFirst]

/-- Observable lower bound `\widetilde\ell_\eta := (\lfloor \delta_n' / \eta \rfloor - 1)\eta + 1`
for `\ell_\eta`. -/
noncomputable def gridMinLenLowerBound (κ : ℕ) (δ_n η : ℤ) : ℤ :=
  (⌊(separabilityMargin κ δ_n : ℝ) / (η : ℝ)⌋ - 1) * η + 1

/-- Observable lower bound `\widetilde\ell_\eta^- := \lfloor \delta_n' / \eta \rfloor \eta` for
`\ell_\eta^-` when `i_0 = 1`. -/
noncomputable def gridMinLenFirstLowerBound (κ : ℕ) (δ_n η : ℤ) : ℤ :=
  ⌊(separabilityMargin κ δ_n : ℝ) / (η : ℝ)⌋ * η

/-- Computable left-segment minimal length threshold using `\widetilde\ell_\eta` and
`\widetilde\ell_\eta^-`. -/
noncomputable def gridMinLenLeftLowerBound (κ : ℕ) (δ_n η : ℤ) (i₀ : ℕ) : ℤ :=
  max (gridMinLenFirstLowerBound κ δ_n η * if i₀ - 1 = 0 then 1 else 0)
    (gridMinLenLowerBound κ δ_n η * if i₀ - 1 ≠ 0 then 1 else 0)

/-- Left-segment minimal length threshold
`\max(\ell_\eta^- \cdot \mathbf{1}_{\{i_0 - 1 = 0\}},
\ell_\eta \cdot \mathbf{1}_{\{i_0 - 1 \ne 0\}})` appearing in
`\widetilde{\underline{\mathcal E}}_{i_0, \eta}`. -/
noncomputable def gridMinLenLeft (τ : Segmentation n κ) (η : ℤ) (i₀ : ℕ) : ℤ :=
  max (gridMinLenFirst τ η * if i₀ - 1 = 0 then 1 else 0)
    (gridMinLen τ η * if i₀ - 1 ≠ 0 then 1 else 0)

/-- Restricted grid candidate family `\widetilde{\underline{\mathcal E}}_{i_0, \eta}`. -/
noncomputable def restrictedGridCandidateSet (τ τ_hat : Segmentation n κ) (δ_n η : ℤ) (i₀ : ℕ) :
    Finset (Finset ℤ × Finset ℤ) :=
  (gridCandidateSet τ_hat δ_n η i₀).filter fun S ↦
    gridMinLenLeft τ η i₀ ≤ (S.1.card : ℤ) ∧ gridMinLen τ η ≤ (S.2.card : ℤ)

/-- Computable restricted grid candidate family filtering `\widetilde{\mathcal E}_{i_0, \eta}` by
the observable lower bounds `\widetilde\ell_\eta^-` and `\widetilde\ell_\eta` without depending on
the unknown true segmentation `\tau^\star`. -/
noncomputable def computableGridCandidateSet (τ_hat : Segmentation n κ) (δ_n η : ℤ) (i₀ : ℕ) :
    Finset (Finset ℤ × Finset ℤ) :=
  (gridCandidateSet τ_hat δ_n η i₀).filter fun S ↦
    gridMinLenLeftLowerBound κ δ_n η i₀ ≤ (S.1.card : ℤ) ∧
      gridMinLenLowerBound κ δ_n η ≤ (S.2.card : ℤ)

@[simp, grind =]
theorem mem_restrictedGridCandidateSet_iff (τ τ_hat : Segmentation n κ) (δ_n η : ℤ) (i₀ : ℕ)
    (S : Finset ℤ × Finset ℤ) :
    S ∈ restrictedGridCandidateSet τ τ_hat δ_n η i₀ ↔
      S ∈ gridCandidateSet τ_hat δ_n η i₀ ∧
        gridMinLenLeft τ η i₀ ≤ (S.1.card : ℤ) ∧ gridMinLen τ η ≤ (S.2.card : ℤ) :=
  Finset.mem_filter

@[simp, grind =]
theorem mem_computableGridCandidateSet_iff (τ_hat : Segmentation n κ) (δ_n η : ℤ) (i₀ : ℕ)
    (S : Finset ℤ × Finset ℤ) :
    S ∈ computableGridCandidateSet τ_hat δ_n η i₀ ↔
      S ∈ gridCandidateSet τ_hat δ_n η i₀ ∧
        gridMinLenLeftLowerBound κ δ_n η i₀ ≤ (S.1.card : ℤ) ∧
          gridMinLenLowerBound κ δ_n η ≤ (S.2.card : ℤ) :=
  Finset.mem_filter

end GridDefinitions

/-! ### 2. Projected Oracle Segment Properties and Complexity Bounds -/

section GridProperties

variable {n : ℤ} {κ : ℕ}

/-- For any integer `a : ℤ` and positive grid step `η > 0`,
`⌊(a : ℝ) / (η : ℝ)⌋ * η ≤ a` and `a < (⌊(a : ℝ) / (η : ℝ)⌋ + 1) * η`. -/
private lemma floor_div_mul_le_and_lt_add_one_mul (a : ℤ) {η : ℤ} (hη : 0 < η) :
    ⌊(a : ℝ) / (η : ℝ)⌋ * η ≤ a ∧ a < (⌊(a : ℝ) / (η : ℝ)⌋ + 1) * η := by
  have hη_real : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
  have hle : (⌊(a : ℝ) / (η : ℝ)⌋ : ℝ) * (η : ℝ) ≤ (a : ℝ) := by
    exact (le_div_iff₀ hη_real).mp (Int.floor_le ((a : ℝ) / (η : ℝ)))
  have hlt : (a : ℝ) < ((⌊(a : ℝ) / (η : ℝ)⌋ : ℝ) + 1) * (η : ℝ) := by
    exact (div_lt_iff₀ hη_real).mp (Int.lt_floor_add_one ((a : ℝ) / (η : ℝ)))
  refine ⟨?_, ?_⟩
  · exact_mod_cast hle
  · exact_mod_cast hlt

/-- For any `\eta \ge 1` and `i_0 \in \mathbb{N}`, the projected left oracle segment lies inside
the true left oracle segment: `S^{\star -}_{i_0, \eta} \subseteq S^{\star -}_{i_0}`. -/
theorem projOracleLeftSegment_subset_oracleLeftSegment (τ : Segmentation n κ) {η : ℤ} (hη : 1 ≤ η)
    (i₀ : ℕ) :
    projOracleLeftSegment τ η i₀ ⊆ τ.oracleLeftSegment i₀ := by
  have hη_pos : 0 < η := by omega
  intro t ht
  rw [projOracleLeftSegment, Finset.mem_Icc] at ht
  rw [Segmentation.mem_oracleLeftSegment_iff]
  have h_right := (floor_div_mul_le_and_lt_add_one_mul (τ.pts i₀) hη_pos).1
  by_cases h0 : i₀ - 1 = 0
  · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, τ.pts_zero, Int.cast_zero, zero_div,
      Int.floor_zero, add_zero, zero_mul] at ht ⊢
    omega
  · have h_left := (floor_div_mul_le_and_lt_add_one_mul (τ.pts (i₀ - 1)) hη_pos).2
    simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte, add_zero] at ht
    omega

/-- For any `\eta \ge 1` and `i_0 < \kappa^\star`, the projected right oracle segment lies inside
the true right oracle segment: `S^{\star +}_{i_0, \eta} \subseteq S^{\star +}_{i_0}`. -/
theorem projOracleRightSegment_subset_oracleRightSegment (τ : Segmentation n κ) {η : ℤ}
    (hη : 1 ≤ η) {i₀ : ℕ} (hi₀ : i₀ < κ) :
    projOracleRightSegment τ η i₀ ⊆ τ.oracleRightSegment i₀ := by
  have hη_pos : 0 < η := by omega
  intro t ht
  rw [projOracleRightSegment, Finset.mem_Icc] at ht
  rw [Segmentation.mem_oracleRightSegment_iff]
  have h_left := (floor_div_mul_le_and_lt_add_one_mul (τ.pts i₀) hη_pos).2
  have h_right := (floor_div_mul_le_and_lt_add_one_mul (τ.pts (i₀ + 1)) hη_pos).1
  by_cases hlast : i₀ + 1 = κ
  · simp only [hlast, ↓reduceIte, mul_one, τ.pts_last] at h_right ht ⊢
    rw [max_eq_right h_right] at ht
    omega
  · simp only [hlast, ↓reduceIte, mul_zero] at ht
    have h_nonneg : 0 ≤ ⌊(τ.pts (i₀ + 1) : ℝ) / (η : ℝ)⌋ * η := by
      have hpts_nonneg : 0 ≤ τ.pts (i₀ + 1) := (τ.pts_bounds (Nat.succ_le_of_lt hi₀)).1
      have hfl_nonneg : 0 ≤ ⌊(τ.pts (i₀ + 1) : ℝ) / (η : ℝ)⌋ :=
        Int.floor_nonneg.mpr (by positivity)
      exact mul_nonneg hfl_nonneg (by omega)
    rw [max_eq_left h_nonneg] at ht
    omega

/-- The projected oracle segments `S^{\star -}_{i_0, \eta}` and `S^{\star +}_{i_0, \eta}` are
disjoint. -/
theorem disjoint_projOracleLeft_projOracleRight (τ : Segmentation n κ) {η : ℤ} (hη : 1 ≤ η)
    {i₀ : ℕ} (hi₀ : i₀ < κ) :
    Disjoint (projOracleLeftSegment τ η i₀) (projOracleRightSegment τ η i₀) :=
  (τ.disjoint_oracleLeft_oracleRight i₀).mono
    (projOracleLeftSegment_subset_oracleLeftSegment τ hη i₀)
    (projOracleRightSegment_subset_oracleRightSegment τ hη hi₀)

/-- Floor difference lower bound across any true segment: for every `1 \le i \le \kappa^\star` and
`\eta > 0`, `\lfloor \tau^\star_i / \eta \rfloor - \lfloor \tau^\star_{i-1} / \eta \rfloor \ge
\lfloor n \underline{\Lambda}_{\tau^\star} / \eta \rfloor`. -/
theorem floor_div_sub_floor_div_ge_floor_minSegLen (τ : Segmentation n κ) {η : ℤ} (hη : 0 < η)
    {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ κ) :
    ⌊(τ.minSegLen : ℝ) / (η : ℝ)⌋ ≤
      ⌊(τ.pts i : ℝ) / (η : ℝ)⌋ - ⌊(τ.pts (i - 1) : ℝ) / (η : ℝ)⌋ := by
  have hη_real : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
  have hseg : (τ.minSegLen : ℝ) ≤ (τ.pts i : ℝ) - (τ.pts (i - 1) : ℝ) := by
    exact_mod_cast τ.minSegLen_le_sub hi₁ hi₂
  have hdiv : (τ.minSegLen : ℝ) / (η : ℝ) ≤
      (τ.pts i : ℝ) / (η : ℝ) - (τ.pts (i - 1) : ℝ) / (η : ℝ) := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hseg hη_real.le
  exact (Int.floor_mono hdiv).trans
    (floor_sub_le_floor_sub_floor ((τ.pts i : ℝ) / (η : ℝ)) ((τ.pts (i - 1) : ℝ) / (η : ℝ)))

/-- For any integer interval `⟦L, R⟧`, its cardinality in `ℤ` is at least `R + 1 - L`. -/
private lemma sub_add_one_le_card_Icc (L R : ℤ) :
    R + 1 - L ≤ ((Finset.Icc L R).card : ℤ) := by
  rw [Int.card_Icc]
  omega

/-- Minimal length bound for the projected left oracle segment when `i_0 > 1`:
`|S^{\star -}_{i_0, \eta}| \ge \ell_\eta`. -/
theorem gridMinLen_le_card_projOracleLeftSegment (τ : Segmentation n κ) {η : ℤ} (hη : 1 ≤ η)
    {i₀ : ℕ} (hi₀₁ : 1 < i₀) (hi₀₂ : i₀ ≤ κ - 1) :
    gridMinLen τ η ≤ ((projOracleLeftSegment τ η i₀).card : ℤ) := by
  have hη_pos : 0 < η := by omega
  have h0 : i₀ - 1 ≠ 0 := by omega
  rw [projOracleLeftSegment]
  simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte, add_zero]
  refine le_trans ?_
    (sub_add_one_le_card_Icc ((⌊(τ.pts (i₀ - 1) : ℝ) / (η : ℝ)⌋ + 1) * η)
      (⌊(τ.pts i₀ : ℝ) / (η : ℝ)⌋ * η))
  have hfl := floor_div_sub_floor_div_ge_floor_minSegLen τ hη_pos (i := i₀) (by omega) (by omega)
  rw [gridMinLen]
  nlinarith

/-- Minimal length bound for the projected left oracle segment at the first change-point `i_0 = 1`:
`|S^{\star -}_{1, \eta}| \ge \ell_\eta^-`. -/
theorem gridMinLenFirst_le_card_projOracleLeftSegment_one (τ : Segmentation n κ) (hκ : 2 ≤ κ)
    {η : ℤ} (hη : 1 ≤ η) :
    gridMinLenFirst τ η ≤ ((projOracleLeftSegment τ η 1).card : ℤ) := by
  have hη_pos : 0 < η := by omega
  rw [projOracleLeftSegment]
  simp only [Nat.sub_self, ne_eq, not_true_eq_false, ↓reduceIte, τ.pts_zero, Int.cast_zero,
    zero_div, Int.floor_zero, add_zero, zero_mul]
  refine le_trans ?_ (sub_add_one_le_card_Icc 1 (⌊(τ.pts 1 : ℝ) / (η : ℝ)⌋ * η))
  have hfl := floor_div_sub_floor_div_ge_floor_minSegLen τ hη_pos (i := 1) le_rfl (by omega)
  simp only [Nat.sub_self, τ.pts_zero, Int.cast_zero, zero_div, Int.floor_zero, sub_zero] at hfl
  rw [gridMinLenFirst]
  nlinarith

/-- Minimal length bound for the projected right oracle segment: for all
`1 \le i_0 \le \kappa^\star - 1`, `|S^{\star +}_{i_0, \eta}| \ge \ell_\eta`. -/
theorem gridMinLen_le_card_projOracleRightSegment (τ : Segmentation n κ) {η : ℤ} (hη : 1 ≤ η)
    {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1) :
    gridMinLen τ η ≤ ((projOracleRightSegment τ η i₀).card : ℤ) := by
  have hη_pos : 0 < η := by omega
  rw [projOracleRightSegment]
  refine le_trans ?_
    (sub_add_one_le_card_Icc ((⌊(τ.pts i₀ : ℝ) / (η : ℝ)⌋ + 1) * η)
      (max (⌊(τ.pts (i₀ + 1) : ℝ) / (η : ℝ)⌋ * η) (n * if i₀ + 1 = κ then 1 else 0)))
  have hmax : ⌊(τ.pts (i₀ + 1) : ℝ) / (η : ℝ)⌋ * η ≤
      max (⌊(τ.pts (i₀ + 1) : ℝ) / (η : ℝ)⌋ * η) (n * if i₀ + 1 = κ then 1 else 0) :=
    le_max_left _ _
  have hfl := floor_div_sub_floor_div_ge_floor_minSegLen τ hη_pos (i := i₀ + 1)
    (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hfl
  rw [gridMinLen]
  nlinarith

/-- Combined minimal length guarantee for `(S^{\star -}_{i_0, \eta}, S^{\star +}_{i_0, \eta})`
matching the filtering condition of `\widetilde{\underline{\mathcal E}}_{i_0, \eta}`. -/
theorem gridMinLenLeft_and_right_le_card_projOracle (τ : Segmentation n κ) (hκ : 2 ≤ κ) {η : ℤ}
    (hη : 1 ≤ η) {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1) :
    gridMinLenLeft τ η i₀ ≤ ((projOracleLeftSegment τ η i₀).card : ℤ) ∧
      gridMinLen τ η ≤ ((projOracleRightSegment τ η i₀).card : ℤ) := by
  refine ⟨?_, gridMinLen_le_card_projOracleRightSegment τ hη hi₀₁ hi₀₂⟩
  rcases eq_or_lt_of_le hi₀₁ with rfl | hgt
  · have h1 := gridMinLenFirst_le_card_projOracleLeftSegment_one τ hκ hη
    have hnonneg : 0 ≤ ((projOracleLeftSegment τ η 1).card : ℤ) := Nat.cast_nonneg _
    simp only [gridMinLenLeft, Nat.sub_self, ↓reduceIte, mul_one, ne_eq, not_true_eq_false,
      mul_zero, max_le_iff]
    exact ⟨h1, hnonneg⟩
  · have h1 := gridMinLen_le_card_projOracleLeftSegment τ hη hgt hi₀₂
    have hnonneg : 0 ≤ ((projOracleLeftSegment τ η i₀).card : ℤ) := Nat.cast_nonneg _
    have h0_eq : ¬ (i₀ - 1 = 0) := by omega
    simp only [gridMinLenLeft, h0_eq, ↓reduceIte, mul_zero, ne_eq, not_false_eq_true,
      mul_one, max_le_iff]
    exact ⟨hnonneg, h1⟩

/-- Under `HasMinimalSpacing \tau^\star \delta_n` and `\eta \ge 1`, the observable lower bound
`\widetilde\ell_\eta := (\lfloor \delta_n' / \eta \rfloor - 1)\eta + 1` satisfies
`\widetilde\ell_\eta \le \ell_\eta`. -/
theorem gridMinLenLowerBound_le_gridMinLen (τ : Segmentation n κ) {δ_n η : ℤ}
    (hspace : HasMinimalSpacing τ δ_n) (hη : 1 ≤ η) :
    gridMinLenLowerBound κ δ_n η ≤ gridMinLen τ η := by
  have hη_real : (0 : ℝ) < (η : ℝ) := by exact_mod_cast (show 0 < η by omega)
  have hle : (separabilityMargin κ δ_n : ℝ) / (η : ℝ) ≤ (τ.minSegLen : ℝ) / (η : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hη_real.le
    exact_mod_cast ((hasMinimalSpacing_iff τ δ_n).mp hspace).le
  have hfl : ⌊(separabilityMargin κ δ_n : ℝ) / (η : ℝ)⌋ ≤ ⌊(τ.minSegLen : ℝ) / (η : ℝ)⌋ :=
    Int.floor_mono hle
  rw [gridMinLenLowerBound, gridMinLen]
  nlinarith

/-- Under `HasMinimalSpacing \tau^\star \delta_n` and `\eta \ge 1`, the observable lower bound
`\widetilde\ell_\eta^- := \lfloor \delta_n' / \eta \rfloor \eta` satisfies
`\widetilde\ell_\eta^- \le \ell_\eta^-`. -/
theorem gridMinLenFirstLowerBound_le_gridMinLenFirst (τ : Segmentation n κ) {δ_n η : ℤ}
    (hspace : HasMinimalSpacing τ δ_n) (hη : 1 ≤ η) :
    gridMinLenFirstLowerBound κ δ_n η ≤ gridMinLenFirst τ η := by
  have hη_real : (0 : ℝ) < (η : ℝ) := by exact_mod_cast (show 0 < η by omega)
  have hle : (separabilityMargin κ δ_n : ℝ) / (η : ℝ) ≤ (τ.minSegLen : ℝ) / (η : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hη_real.le
    exact_mod_cast ((hasMinimalSpacing_iff τ δ_n).mp hspace).le
  have hfl : ⌊(separabilityMargin κ δ_n : ℝ) / (η : ℝ)⌋ ≤ ⌊(τ.minSegLen : ℝ) / (η : ℝ)⌋ :=
    Int.floor_mono hle
  rw [gridMinLenFirstLowerBound, gridMinLenFirst]
  nlinarith

/-- Under `HasMinimalSpacing \tau^\star \delta_n` and `\eta \ge 1`, the computable left-segment
minimal length threshold does not exceed `gridMinLenLeft \tau^\star \eta i_0`. -/
theorem gridMinLenLeftLowerBound_le_gridMinLenLeft (τ : Segmentation n κ) {δ_n η : ℤ}
    (hspace : HasMinimalSpacing τ δ_n) (hη : 1 ≤ η) (i₀ : ℕ) :
    gridMinLenLeftLowerBound κ δ_n η i₀ ≤ gridMinLenLeft τ η i₀ := by
  rw [gridMinLenLeftLowerBound, gridMinLenLeft]
  have h1 := gridMinLenFirstLowerBound_le_gridMinLenFirst τ hspace hη
  have h2 := gridMinLenLowerBound_le_gridMinLen τ hspace hη
  by_cases h0 : i₀ - 1 = 0
  · simp only [h0, ↓reduceIte, mul_one, ne_eq, not_true_eq_false, mul_zero]
    exact max_le_max h1 le_rfl
  · simp only [h0, ↓reduceIte, mul_zero, ne_eq, not_false_eq_true, mul_one]
    exact max_le_max le_rfl h2

/-- Under `HasMinimalSpacing \tau^\star \delta_n` and `\eta \ge 1`, every candidate pair passing
the oracle minimal length filter also passes the computable lower-bound filter. -/
theorem restrictedGridCandidateSet_subset_computableGridCandidateSet (τ τ_hat : Segmentation n κ)
    {δ_n η : ℤ} (hspace : HasMinimalSpacing τ δ_n) (hη : 1 ≤ η) (i₀ : ℕ) :
    restrictedGridCandidateSet τ τ_hat δ_n η i₀ ⊆ computableGridCandidateSet τ_hat δ_n η i₀ := by
  intro S hS
  rw [mem_restrictedGridCandidateSet_iff] at hS
  rw [mem_computableGridCandidateSet_iff]
  exact ⟨hS.1,
    (gridMinLenLeftLowerBound_le_gridMinLenLeft τ hspace hη i₀).trans hS.2.1,
    (gridMinLenLowerBound_le_gridMinLen τ hspace hη).trans hS.2.2⟩

/-- Key floor offset bound: if `|\tau_i - \hat\tau_i| \le \delta_n \cdot \mathrm{ind}` with
`\mathrm{ind} \in \{0, 1\}`, `\delta_n \ge 0`, and `\eta > 0`, then
`\gamma_i := \lfloor \tau_i / \eta \rfloor - \lfloor \hat\tau_i / \eta - (\delta_n / \eta) \cdot
\mathrm{ind} \rfloor` satisfies `0 \le \gamma_i \le m = \lceil 2\delta_n / \eta \rceil`. -/
private lemma floor_offset_mem_Icc_gridCount {t that δ_n η ind : ℤ} (hδ : 0 ≤ δ_n) (hη : 0 < η)
    (hind : ind = 0 ∨ ind = 1) (hmatch : |t - that| ≤ δ_n * ind) :
    0 ≤ ⌊(t : ℝ) / (η : ℝ)⌋ - ⌊(that : ℝ) / (η : ℝ) - ((δ_n : ℝ) / (η : ℝ)) * (ind : ℝ)⌋ ∧
      ⌊(t : ℝ) / (η : ℝ)⌋ - ⌊(that : ℝ) / (η : ℝ) - ((δ_n : ℝ) / (η : ℝ)) * (ind : ℝ)⌋ ≤
        gridCount δ_n η := by
  have hη_real : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
  have h_abs := abs_le.mp hmatch
  have h_lower :
      (that : ℝ) / (η : ℝ) - ((δ_n : ℝ) / (η : ℝ)) * (ind : ℝ) ≤ (t : ℝ) / (η : ℝ) := by
    have h1 : (that - δ_n * ind : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (by omega : that - δ_n * ind ≤ t)
    have h2 : (that : ℝ) / (η : ℝ) - ((δ_n : ℝ) / (η : ℝ)) * (ind : ℝ) =
        (that - δ_n * ind : ℝ) / (η : ℝ) := by ring
    rw [h2]
    exact div_le_div_of_nonneg_right h1 hη_real.le
  have h_diff :
      (t : ℝ) / (η : ℝ) - ((that : ℝ) / (η : ℝ) - ((δ_n : ℝ) / (η : ℝ)) * (ind : ℝ)) ≤
        (2 * (δ_n : ℝ)) / (η : ℝ) := by
    have h1_int : t - (that - δ_n * ind) ≤ 2 * δ_n := by
      rcases hind with rfl | rfl <;> omega
    have h1 : (t - (that - δ_n * ind) : ℝ) ≤ 2 * (δ_n : ℝ) := by exact_mod_cast h1_int
    have h3 : (t : ℝ) / (η : ℝ) -
        ((that : ℝ) / (η : ℝ) - ((δ_n : ℝ) / (η : ℝ)) * (ind : ℝ)) =
        (t - (that - δ_n * ind) : ℝ) / (η : ℝ) := by ring
    rw [h3]
    exact div_le_div_of_nonneg_right h1 hη_real.le
  refine ⟨?_, ?_⟩
  · have hfl := Int.floor_mono h_lower
    omega
  · refine (floor_sub_floor_le_ceil_sub _ _).trans ?_
    exact Int.ceil_mono h_diff

/-- Under `d_\infty^{(1)}(\tau^\star, \hat\tau) \le \delta_n` and `HasMinimalSpacing \tau^\star
\delta_n`, the projected oracle pair `(S^{\star -}_{i_0, \eta}, S^{\star +}_{i_0, \eta})` belongs
to the full discretized candidate set `\widetilde{\mathcal E}_{i_0, \eta}`. -/
theorem projOraclePair_mem_gridCandidateSet (τ τ_hat : Segmentation n κ) (hκ : 2 ≤ κ)
    {δ_n η : ℤ} (hδ : 0 ≤ δ_n) (hη : 1 ≤ η) (hdist : oneSidedSegDist τ τ_hat ≤ δ_n)
    (hspace : HasMinimalSpacing τ δ_n) {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1) :
    (projOracleLeftSegment τ η i₀, projOracleRightSegment τ η i₀) ∈
      gridCandidateSet τ_hat δ_n η i₀ := by
  have hη_pos : 0 < η := by omega
  let indA : ℤ := if i₀ - 1 ≠ 0 then 1 else 0
  let indC : ℤ := if i₀ + 1 ≠ κ then 1 else 0
  let β : ℤ := ⌊(τ.pts (i₀ - 1) : ℝ) / (η : ℝ)⌋ -
    ⌊(τ_hat.pts (i₀ - 1) : ℝ) / (η : ℝ) - ((δ_n : ℝ) / (η : ℝ)) * (indA : ℝ)⌋
  let γ : ℤ := ⌊(τ.pts i₀ : ℝ) / (η : ℝ)⌋ -
    ⌊(τ_hat.pts i₀ : ℝ) / (η : ℝ) - (δ_n : ℝ) / (η : ℝ)⌋
  let ζ : ℤ := ⌊(τ.pts (i₀ + 1) : ℝ) / (η : ℝ)⌋ -
    ⌊(τ_hat.pts (i₀ + 1) : ℝ) / (η : ℝ) - ((δ_n : ℝ) / (η : ℝ)) * (indC : ℝ)⌋
  have hβ_bounds : 0 ≤ β ∧ β ≤ gridCount δ_n η := by
    refine floor_offset_mem_Icc_gridCount hδ hη_pos (by dsimp [indA]; split_ifs <;> simp) ?_
    by_cases h0 : i₀ - 1 = 0
    · simp [indA, h0]
    · have hmatch := abs_true_sub_est_le_of_minimalSpacing τ τ_hat hκ hdist hspace
        (i := i₀ - 1) (by omega) (by omega)
      simpa [indA, h0] using hmatch
  have hγ_bounds : 0 ≤ γ ∧ γ ≤ gridCount δ_n η := by
    have h := floor_offset_mem_Icc_gridCount (ind := 1) hδ hη_pos (Or.inr rfl)
      (by simpa using abs_true_sub_est_le_of_minimalSpacing τ τ_hat hκ hdist hspace hi₀₁ hi₀₂)
    simpa [γ] using h
  have hζ_bounds : 0 ≤ ζ ∧ ζ ≤ gridCount δ_n η := by
    refine floor_offset_mem_Icc_gridCount hδ hη_pos (by dsimp [indC]; split_ifs <;> simp) ?_
    by_cases hlast : i₀ + 1 = κ
    · simp [indC, hlast]
    · have hmatch := abs_true_sub_est_le_of_minimalSpacing τ τ_hat hκ hdist hspace
        (i := i₀ + 1) (by omega) (by omega)
      simpa [indC, hlast] using hmatch
  rw [gridCandidateSet, Finset.mem_image]
  refine ⟨(β, γ, ζ), ?_, ?_⟩
  · rw [mem_gridIndexBox_iff]
    exact ⟨hβ_bounds, hγ_bounds, hζ_bounds⟩
  · have hA_eq : gridA τ_hat δ_n η i₀ β =
        (⌊(τ.pts (i₀ - 1) : ℝ) / (η : ℝ)⌋ + (if i₀ - 1 ≠ 0 then 1 else 0)) * η +
          (if i₀ - 1 = 0 then 1 else 0) := by
      dsimp [gridA, β, indA]
      by_cases h0 : i₀ - 1 = 0
      · simp [h0]
      · simp only [h0, not_false_eq_true, ↓reduceIte]
        ring
    have hB_eq : gridB τ_hat δ_n η i₀ γ = ⌊(τ.pts i₀ : ℝ) / (η : ℝ)⌋ * η := by
      dsimp [gridB, γ]
      ring
    have hC_eq : gridC τ_hat δ_n η i₀ ζ =
        max (⌊(τ.pts (i₀ + 1) : ℝ) / (η : ℝ)⌋ * η) (n * if i₀ + 1 = κ then 1 else 0) := by
      dsimp [gridC, ζ, indC]
      by_cases hlast : i₀ + 1 = κ
      · have h_right := (floor_div_mul_le_and_lt_add_one_mul (τ.pts (i₀ + 1)) hη_pos).1
        rw [hlast, τ.pts_last] at h_right
        simp only [hlast, not_true_eq_false, ↓reduceIte, Int.cast_zero, mul_zero, sub_zero,
          add_zero, mul_one]
        have h1 : max (min (⌊(τ_hat.pts κ : ℝ) / (η : ℝ)⌋ * η) n) n = n :=
          max_eq_right (min_le_right _ _)
        have h2 : max (⌊(τ.pts κ : ℝ) / (η : ℝ)⌋ * η) n = n := by
          rw [τ.pts_last]
          exact max_eq_right h_right
        rw [h1, h2]
      · simp only [hlast, not_false_eq_true, ↓reduceIte, Int.cast_one, mul_one, mul_zero]
        have h_inner :
            (⌊(τ_hat.pts (i₀ + 1) : ℝ) / (η : ℝ) - (δ_n : ℝ) / (η : ℝ)⌋ +
              (⌊(τ.pts (i₀ + 1) : ℝ) / (η : ℝ)⌋ -
                ⌊(τ_hat.pts (i₀ + 1) : ℝ) / (η : ℝ) - (δ_n : ℝ) / (η : ℝ)⌋)) * η =
            ⌊(τ.pts (i₀ + 1) : ℝ) / (η : ℝ)⌋ * η := by ring
        rw [h_inner]
        have h_le_n : ⌊(τ.pts (i₀ + 1) : ℝ) / (η : ℝ)⌋ * η ≤ n :=
          (floor_div_mul_le_and_lt_add_one_mul (τ.pts (i₀ + 1)) hη_pos).1.trans
            (τ.pts_bounds (by omega)).2
        rw [min_eq_left h_le_n]
    ext1
    · dsimp [gridCandidatePair, projOracleLeftSegment]
      rw [hA_eq, hB_eq]
    · dsimp [gridCandidatePair, projOracleRightSegment]
      rw [hB_eq, hC_eq]
      ring_nf

/-- Under `d_\infty^{(1)}(\tau^\star, \hat\tau) \le \delta_n` and `HasMinimalSpacing \tau^\star
\delta_n`, the projected oracle pair `(S^{\star -}_{i_0, \eta}, S^{\star +}_{i_0, \eta})` belongs
to the restricted grid candidate set `\widetilde{\underline{\mathcal E}}_{i_0, \eta}`. -/
theorem projOraclePair_mem_restrictedGridCandidateSet (τ τ_hat : Segmentation n κ) (hκ : 2 ≤ κ)
    {δ_n η : ℤ} (hδ : 0 ≤ δ_n) (hη : 1 ≤ η) (hdist : oneSidedSegDist τ τ_hat ≤ δ_n)
    (hspace : HasMinimalSpacing τ δ_n) {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1) :
    (projOracleLeftSegment τ η i₀, projOracleRightSegment τ η i₀) ∈
      restrictedGridCandidateSet τ τ_hat δ_n η i₀ := by
  rw [mem_restrictedGridCandidateSet_iff]
  exact ⟨projOraclePair_mem_gridCandidateSet τ τ_hat hκ hδ hη hdist hspace hi₀₁ hi₀₂,
    gridMinLenLeft_and_right_le_card_projOracle τ hκ hη hi₀₁ hi₀₂⟩

/-- Under `d_\infty^{(1)}(\tau^\star, \hat\tau) \le \delta_n` and `HasMinimalSpacing \tau^\star
\delta_n`, the projected oracle pair `(S^{\star -}_{i_0, \eta}, S^{\star +}_{i_0, \eta})` also
belongs to the computable restricted grid candidate set `computableGridCandidateSet`. -/
theorem projOraclePair_mem_computableGridCandidateSet (τ τ_hat : Segmentation n κ) (hκ : 2 ≤ κ)
    {δ_n η : ℤ} (hδ : 0 ≤ δ_n) (hη : 1 ≤ η) (hdist : oneSidedSegDist τ τ_hat ≤ δ_n)
    (hspace : HasMinimalSpacing τ δ_n) {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1) :
    (projOracleLeftSegment τ η i₀, projOracleRightSegment τ η i₀) ∈
      computableGridCandidateSet τ_hat δ_n η i₀ :=
  restrictedGridCandidateSet_subset_computableGridCandidateSet τ τ_hat hspace hη i₀
    (projOraclePair_mem_restrictedGridCandidateSet τ τ_hat hκ hδ hη hdist hspace hi₀₁ hi₀₂)

/-- For `\delta_n \ge 0` and `\eta \ge 1`, the restricted GTST candidate set contains at most
`(m + 1)^3` pairs, where `m = \lceil 2\delta_n / \eta \rceil`. -/
theorem card_restrictedGridCandidateSet_le_cube (τ τ_hat : Segmentation n κ) {δ_n η : ℤ}
    (hδ : 0 ≤ δ_n) (hη : 1 ≤ η) (i₀ : ℕ) :
    ((restrictedGridCandidateSet τ τ_hat δ_n η i₀).card : ℤ) ≤ (gridCount δ_n η + 1) ^ 3 := by
  have h1 : (restrictedGridCandidateSet τ τ_hat δ_n η i₀).card ≤
      (gridCandidateSet τ_hat δ_n η i₀).card :=
    Finset.card_filter_le _ _
  have h2 : (gridCandidateSet τ_hat δ_n η i₀).card ≤ (gridIndexBox δ_n η).card :=
    Finset.card_image_le
  have hle : ((restrictedGridCandidateSet τ τ_hat δ_n η i₀).card : ℤ) ≤
      ((gridIndexBox δ_n η).card : ℤ) := by exact_mod_cast h1.trans h2
  refine hle.trans_eq ?_
  have hm : 0 ≤ gridCount δ_n η := gridCount_nonneg hδ (by omega)
  have hI : ((Finset.Icc 0 (gridCount δ_n η)).card : ℤ) = gridCount δ_n η + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [gridIndexBox, Finset.card_product, Nat.cast_mul, hI]
  ring

/-- At the coarsest grid step `\eta = 2\delta_n` (with `\delta_n > 0`), the GTST procedure
evaluates at most `8` local two-sample tests. -/
theorem card_restrictedGridCandidateSet_le_eight (τ τ_hat : Segmentation n κ) {δ_n : ℤ}
    (hδ : 0 < δ_n) (i₀ : ℕ) :
    ((restrictedGridCandidateSet τ τ_hat δ_n (2 * δ_n) i₀).card : ℤ) ≤ 8 := by
  have h := card_restrictedGridCandidateSet_le_cube τ τ_hat (δ_n := δ_n) (η := 2 * δ_n)
    (by omega) (by omega) i₀
  rw [gridCount_two_mul_self hδ] at h
  linarith

/-- At the finest grid step `\eta = 1` (with `\delta_n \ge 0`), the GTST procedure evaluates at
most `(2\delta_n + 1)^3` local two-sample tests. -/
theorem card_restrictedGridCandidateSet_le_fine (τ τ_hat : Segmentation n κ) {δ_n : ℤ}
    (hδ : 0 ≤ δ_n) (i₀ : ℕ) :
    ((restrictedGridCandidateSet τ τ_hat δ_n 1 i₀).card : ℤ) ≤ (2 * δ_n + 1) ^ 3 := by
  have h := card_restrictedGridCandidateSet_le_cube τ τ_hat hδ le_rfl i₀
  simpa [gridCount_one] using h

/-- Combined projected oracle segment guarantees on the detection localization event
`\Omega_{\alpha_0}`: containment inside the true oracle segments, minimal projected lengths, and
membership in `\widetilde{\underline{\mathcal E}}_{i_0, \eta}`. -/
theorem gtst_grid_lemma_on_event {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ_star : Segmentation n κ} (hκ : 2 ≤ κ) {α₀ : ℝ} {δ_n η : ℤ} (hη : 1 ≤ η)
    (det : DetectionEvent μ τ_star α₀ δ_n) (hspace : HasMinimalSpacing τ_star δ_n)
    {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1) {ω : Ω} (hω : ω ∈ det.event) :
    (projOracleLeftSegment τ_star η i₀ ⊆ τ_star.oracleLeftSegment i₀ ∧
      projOracleRightSegment τ_star η i₀ ⊆ τ_star.oracleRightSegment i₀) ∧
      (gridMinLenLeft τ_star η i₀ ≤ ((projOracleLeftSegment τ_star η i₀).card : ℤ) ∧
        gridMinLen τ_star η ≤ ((projOracleRightSegment τ_star η i₀).card : ℤ)) ∧
      (projOracleLeftSegment τ_star η i₀, projOracleRightSegment τ_star η i₀) ∈
        restrictedGridCandidateSet τ_star (det.estSeg ω) δ_n η i₀ :=
  ⟨⟨projOracleLeftSegment_subset_oracleLeftSegment τ_star hη i₀,
    projOracleRightSegment_subset_oracleRightSegment τ_star hη (by omega)⟩,
   gridMinLenLeft_and_right_le_card_projOracle τ_star hκ hη hi₀₁ hi₀₂,
   projOraclePair_mem_restrictedGridCandidateSet τ_star (det.estSeg ω) hκ det.δ_nonneg hη
     (det.dist_le_on ω hω) hspace hi₀₁ hi₀₂⟩

end GridProperties

/-! ### 3. GTST Global Test Statistic and Type I Error Control -/

section GTSTStatistic

variable {ZSpace : Type*} {n : ℤ} {κ : ℕ}

/-- Global GTST test statistic
`T_{\alpha_1}^{\mathcal Z, \mathrm{GTST}}(E, z) := \prod_{(S^-, S^+) \in E}
T_{\alpha_1}^{\mathcal Z}(S^-, S^+, z)`. -/
def gtstStat (T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ)
    (E : Finset (Finset ℤ × Finset ℤ)) (z : ℤ → ZSpace) : ℕ :=
  ∏ S ∈ E, T S.1 S.2 z

theorem gtstStat_def (T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ)
    (E : Finset (Finset ℤ × Finset ℤ)) (z : ℤ → ZSpace) :
    gtstStat T E z = ∏ S ∈ E, T S.1 S.2 z :=
  rfl

/-- Guarded GTST test statistic incorporating the plug-in separability check
`n \underline{\Lambda}_{\hat\tau} > \delta_n'`: returns `0` (retains `H_0`) if
`\hat\tau.\mathrm{minSegLen} \le \delta_n'`, and otherwise returns `gtstStat`. -/
def gtstAlgoStat (T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ)
    (τ_hat : Segmentation n κ) (δ_n : ℤ) (E : Finset (Finset ℤ × Finset ℤ))
    (z : ℤ → ZSpace) : ℕ :=
  if separabilityMargin κ δ_n < τ_hat.minSegLen then gtstStat T E z else 0

/-- If `S \in E` and `gtstStat T E z = 1` for a nonnegative integer-valued test `T`, then
`T S.1 S.2 z = 1`. -/
theorem eq_one_of_gtstStat_eq_one_of_mem {T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ}
    {E : Finset (Finset ℤ × Finset ℤ)} {S : Finset ℤ × Finset ℤ} {z : ℤ → ZSpace}
    (hS : S ∈ E) (hprod : gtstStat T E z = 1) :
    T S.1 S.2 z = 1 := by
  classical
  have hdvd : T S.1 S.2 z ∣ ∏ P ∈ E, T P.1 P.2 z := Finset.dvd_prod_of_mem _ hS
  rw [← gtstStat_def, hprod] at hdvd
  exact Nat.eq_one_of_dvd_one hdvd

end GTSTStatistic

section GTSTTheorem

variable {Ω XSpace ZSpace : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [MeasurableSpace XSpace] [MeasurableSpace ZSpace] {n : ℤ} {κ : ℕ}

/-- Mutual independence of `(Z_t)_{t \in S}` for any subset `S \subseteq ⟦1, n⟧` in a
`SegmentedTimeSeries`. -/
theorem SegmentedTimeSeries.iIndepFun_projObs_of_subset
    (M : SegmentedTimeSeries Ω μ XSpace n κ) {ϕ : XSpace → ZSpace} (hϕ : Measurable ϕ)
    {S : Finset ℤ} (hS : S ⊆ Finset.Icc 1 n) :
    iIndepFun (fun t : ↥S ↦ M.projObs ϕ t.1) μ := by
  have hind_X : iIndepFun (fun t : ↥(Finset.Icc 1 n) ↦ ϕ ∘ M.obs t.1) μ :=
    M.indep_obs.comp (fun _ ↦ ϕ) (fun _ ↦ hϕ)
  let emb : ↥S → ↥(Finset.Icc 1 n) := fun t ↦ ⟨t.1, hS t.2⟩
  have hemb_inj : Function.Injective emb := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    cases hab
    rfl
  exact hind_X.precomp hemb_inj

/-- Under the local null hypothesis `H_0^\phi : P_{(i_0)}^\phi = P_{(i_0 + 1)}^\phi`, any level-
`\alpha_1` two-sample test applied to deterministic disjoint subsets
`S_1, S_2 \subseteq ⟦\tau^\star_{i_0 - 1} + 1, \tau^\star_{i_0 + 1}⟧` rejects with probability at
most `\alpha_1`. -/
theorem SegmentedTimeSeries.prob_twoSampleTest_le_of_localNull
    [IsProbabilityMeasure μ] (M : SegmentedTimeSeries Ω μ XSpace n κ)
    {ϕ : XSpace → ZSpace} (hϕ : Measurable ϕ) {T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ}
    {α₁ : ℝ} (hT : IsLevelTwoSampleTest Ω ZSpace T α₁)
    {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1) (hnull : M.LocalNull ϕ i₀)
    {S₁ S₂ : Finset ℤ} (hdisj : Disjoint S₁ S₂)
    (hS₁ : S₁ ⊆ Finset.Icc (M.trueSeg.pts (i₀ - 1) + 1) (M.trueSeg.pts (i₀ + 1)))
    (hS₂ : S₂ ⊆ Finset.Icc (M.trueSeg.pts (i₀ - 1) + 1) (M.trueSeg.pts (i₀ + 1))) :
    μ.real {ω | T S₁ S₂ (fun t ↦ M.projObs ϕ t ω) = 1} ≤ α₁ := by
  have : IsProbabilityMeasure (M.projLaw ϕ i₀) := M.isProbabilityMeasure_projLaw hϕ i₀
  have h_window_sub : Finset.Icc (M.trueSeg.pts (i₀ - 1) + 1) (M.trueSeg.pts (i₀ + 1)) ⊆
      Finset.Icc 1 n := by
    intro t ht
    rw [Finset.mem_Icc] at ht ⊢
    have h0 := (M.trueSeg.pts_bounds (i := i₀ - 1) (by omega)).1
    have hn := (M.trueSeg.pts_bounds (i := i₀ + 1) (by omega)).2
    omega
  have h_union_win : S₁ ∪ S₂ ⊆
      Finset.Icc (M.trueSeg.pts (i₀ - 1) + 1) (M.trueSeg.pts (i₀ + 1)) :=
    Finset.union_subset hS₁ hS₂
  have h_union_Icc : S₁ ∪ S₂ ⊆ Finset.Icc 1 n := h_union_win.trans h_window_sub
  exact hT.level_bound μ (M.projObs ϕ) (M.projLaw ϕ i₀) S₁ S₂ hdisj
    (fun i _ ↦ hϕ.comp (M.measurable_obs i))
    (M.iIndepFun_projObs_of_subset hϕ h_union_Icc)
    (fun i hi ↦ M.map_projObs_eq_of_localNull hϕ hi₀₁ hi₀₂ hnull (h_union_win hi))

/-- On the high-probability localization event `\Omega_{\alpha_0}`, the probability of false
rejection by GTST under `H_0^\phi` is at most `\alpha_1`. -/
theorem gtst_event_inter_reject_le [IsProbabilityMeasure μ]
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    {α₀ : ℝ} {δ_n η : ℤ} (hη : 1 ≤ η)
    (det : DetectionEvent μ M.trueSeg α₀ δ_n)
    (hspace : HasMinimalSpacing M.trueSeg δ_n)
    {ϕ : XSpace → ZSpace} (hϕ : Measurable ϕ)
    {T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ} {α₁ : ℝ}
    (hT : IsLevelTwoSampleTest Ω ZSpace T α₁)
    {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1)
    (hnull : M.LocalNull ϕ i₀) :
    μ.real (det.event ∩
      {ω | gtstStat T (restrictedGridCandidateSet M.trueSeg (det.estSeg ω) δ_n η i₀)
        (fun i ↦ M.projObs ϕ i ω) = 1}) ≤ α₁ := by
  have hi₀_lt : i₀ < κ := by omega
  have h_window := M.trueSeg.oracleLeft_union_oracleRight hi₀₁ hi₀_lt
  have hS₁ : projOracleLeftSegment M.trueSeg η i₀ ⊆
      Finset.Icc (M.trueSeg.pts (i₀ - 1) + 1) (M.trueSeg.pts (i₀ + 1)) := by
    rw [← h_window]
    exact (projOracleLeftSegment_subset_oracleLeftSegment M.trueSeg hη i₀).trans
      Finset.subset_union_left
  have hS₂ : projOracleRightSegment M.trueSeg η i₀ ⊆
      Finset.Icc (M.trueSeg.pts (i₀ - 1) + 1) (M.trueSeg.pts (i₀ + 1)) := by
    rw [← h_window]
    exact (projOracleRightSegment_subset_oracleRightSegment M.trueSeg hη hi₀_lt).trans
      Finset.subset_union_right
  refine (measureReal_mono ?_).trans
    (M.prob_twoSampleTest_le_of_localNull hϕ hT hi₀₁ hi₀₂ hnull
      (disjoint_projOracleLeft_projOracleRight M.trueSeg hη hi₀_lt) hS₁ hS₂)
  intro ω ⟨hωE, hωR⟩
  exact eq_one_of_gtstStat_eq_one_of_mem
    (gtst_grid_lemma_on_event M.two_le_κ hη det hspace hi₀₁ hi₀₂ hωE).2.2 hωR

/-- On `\Omega_{\alpha_0}`, the computable GTST procedure using `\widetilde\ell_\eta` rejects under
`H_0^\phi` with probability at most `\alpha_1`. -/
theorem gtst_computable_event_inter_reject_le [IsProbabilityMeasure μ]
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    {α₀ : ℝ} {δ_n η : ℤ} (hη : 1 ≤ η)
    (det : DetectionEvent μ M.trueSeg α₀ δ_n)
    (hspace : HasMinimalSpacing M.trueSeg δ_n)
    {ϕ : XSpace → ZSpace} (hϕ : Measurable ϕ)
    {T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ} {α₁ : ℝ}
    (hT : IsLevelTwoSampleTest Ω ZSpace T α₁)
    {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1)
    (hnull : M.LocalNull ϕ i₀) :
    μ.real (det.event ∩
      {ω | gtstStat T (computableGridCandidateSet (det.estSeg ω) δ_n η i₀)
        (fun i ↦ M.projObs ϕ i ω) = 1}) ≤ α₁ := by
  have hi₀_lt : i₀ < κ := by omega
  have h_window := M.trueSeg.oracleLeft_union_oracleRight hi₀₁ hi₀_lt
  have hS₁ : projOracleLeftSegment M.trueSeg η i₀ ⊆
      Finset.Icc (M.trueSeg.pts (i₀ - 1) + 1) (M.trueSeg.pts (i₀ + 1)) := by
    rw [← h_window]
    exact (projOracleLeftSegment_subset_oracleLeftSegment M.trueSeg hη i₀).trans
      Finset.subset_union_left
  have hS₂ : projOracleRightSegment M.trueSeg η i₀ ⊆
      Finset.Icc (M.trueSeg.pts (i₀ - 1) + 1) (M.trueSeg.pts (i₀ + 1)) := by
    rw [← h_window]
    exact (projOracleRightSegment_subset_oracleRightSegment M.trueSeg hη hi₀_lt).trans
      Finset.subset_union_right
  refine (measureReal_mono ?_).trans
    (M.prob_twoSampleTest_le_of_localNull hϕ hT hi₀₁ hi₀₂ hnull
      (disjoint_projOracleLeft_projOracleRight M.trueSeg hη hi₀_lt) hS₁ hS₂)
  intro ω ⟨hωE, hωR⟩
  have hmem := projOraclePair_mem_computableGridCandidateSet M.trueSeg (det.estSeg ω) M.two_le_κ
    det.δ_nonneg hη (det.dist_le_on ω hωE) hspace hi₀₁ hi₀₂
  exact eq_one_of_gtstStat_eq_one_of_mem hmem hωR

/-- Type I error control for the GTST procedure: under localization on `\Omega_{\alpha_0}` and
minimal spacing, under `H_0^\phi : P_{(i_0)}^\phi = P_{(i_0 + 1)}^\phi`,
`\mathbb{P}_{H_0^\phi}(T_{\alpha_1}^{\mathcal Z, \mathrm{GTST}}(
\widetilde{\underline{\mathcal E}}_{i_0, \eta}) = 1) \le \alpha_0 + \alpha_1`. -/
theorem gtst_typeI_error_le [IsProbabilityMeasure μ]
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    {ϕ : XSpace → ZSpace} (hϕ : Measurable ϕ)
    {T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ} {α₀ α₁ : ℝ}
    (hT : IsLevelTwoSampleTest Ω ZSpace T α₁)
    {δ_n η : ℤ} (hη : 1 ≤ η)
    (det : DetectionEvent μ M.trueSeg α₀ δ_n)
    (hspace : HasMinimalSpacing M.trueSeg δ_n)
    {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1)
    (hnull : M.LocalNull ϕ i₀) :
    μ.real {ω | gtstStat T
      (restrictedGridCandidateSet M.trueSeg (det.estSeg ω) δ_n η i₀)
      (fun t ↦ M.projObs ϕ t ω) = 1} ≤ α₀ + α₁ := by
  let A : Set Ω := {ω | gtstStat T
    (restrictedGridCandidateSet M.trueSeg (det.estSeg ω) δ_n η i₀)
    (fun t ↦ M.projObs ϕ t ω) = 1}
  have hcover : A ⊆ det.eventᶜ ∪ (det.event ∩ A) := by
    intro ω hω
    by_cases hE : ω ∈ det.event
    · exact Or.inr ⟨hE, hω⟩
    · exact Or.inl hE
  calc
    μ.real A ≤ μ.real (det.eventᶜ ∪ (det.event ∩ A)) := measureReal_mono hcover
    _ ≤ μ.real det.eventᶜ + μ.real (det.event ∩ A) := measureReal_union_le _ _
    _ ≤ α₀ + α₁ := add_le_add det.prob_compl_le
      (gtst_event_inter_reject_le M hη det hspace hϕ hT hi₀₁ hi₀₂ hnull)

/-- Type I error control for the computable GTST procedure using the observable threshold
`\widetilde\ell_\eta` without knowing `\underline{\Lambda}_{\tau^\star}`:
rejects under `H_0^\phi` with probability at most `\alpha_0 + \alpha_1`. -/
theorem gtst_computable_typeI_error_le [IsProbabilityMeasure μ]
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    {ϕ : XSpace → ZSpace} (hϕ : Measurable ϕ)
    {T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ} {α₀ α₁ : ℝ}
    (hT : IsLevelTwoSampleTest Ω ZSpace T α₁)
    {δ_n η : ℤ} (hη : 1 ≤ η)
    (det : DetectionEvent μ M.trueSeg α₀ δ_n)
    (hspace : HasMinimalSpacing M.trueSeg δ_n)
    {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1)
    (hnull : M.LocalNull ϕ i₀) :
    μ.real {ω | gtstStat T
      (computableGridCandidateSet (det.estSeg ω) δ_n η i₀)
      (fun t ↦ M.projObs ϕ t ω) = 1} ≤ α₀ + α₁ := by
  let A : Set Ω := {ω | gtstStat T
    (computableGridCandidateSet (det.estSeg ω) δ_n η i₀)
    (fun t ↦ M.projObs ϕ t ω) = 1}
  have hcover : A ⊆ det.eventᶜ ∪ (det.event ∩ A) := by
    intro ω hω
    by_cases hE : ω ∈ det.event
    · exact Or.inr ⟨hE, hω⟩
    · exact Or.inl hE
  calc
    μ.real A ≤ μ.real (det.eventᶜ ∪ (det.event ∩ A)) := measureReal_mono hcover
    _ ≤ μ.real det.eventᶜ + μ.real (det.event ∩ A) := measureReal_union_le _ _
    _ ≤ α₀ + α₁ := add_le_add det.prob_compl_le
      (gtst_computable_event_inter_reject_le M hη det hspace hϕ hT hi₀₁ hi₀₂ hnull)

/-- Type I error control for the plug-in guarded GTST procedure (`n \underline{\Lambda}_{\hat\tau} >
\delta_n'`): controls the Type I error at level `\alpha_0 + \alpha_1` under `H_0^\phi`. -/
theorem gtstAlgo_typeI_error_le [IsProbabilityMeasure μ]
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    {ϕ : XSpace → ZSpace} (hϕ : Measurable ϕ)
    {T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ} {α₀ α₁ : ℝ}
    (hT : IsLevelTwoSampleTest Ω ZSpace T α₁)
    {δ_n η : ℤ} (hη : 1 ≤ η)
    (det : DetectionEvent μ M.trueSeg α₀ δ_n)
    (hspace : HasMinimalSpacing M.trueSeg δ_n)
    {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1)
    (hnull : M.LocalNull ϕ i₀) :
    μ.real {ω | gtstAlgoStat T (det.estSeg ω) δ_n
      (restrictedGridCandidateSet M.trueSeg (det.estSeg ω) δ_n η i₀)
      (fun t ↦ M.projObs ϕ t ω) = 1} ≤ α₀ + α₁ := by
  refine (measureReal_mono ?_).trans
    (gtst_typeI_error_le M hϕ hT hη det hspace hi₀₁ hi₀₂ hnull)
  intro ω hω
  dsimp [gtstAlgoStat] at hω
  split_ifs at hω with hcond
  exact hω

end GTSTTheorem

end Papers.arxiv_2607_14814
