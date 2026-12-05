/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Landi, A. Scaravelli, M. C. Tesi, C.
   Testa, "Spreading of pathological proteins through brain networks: a case study for
   Alzheimers disease", arXiv:2603.18755 (v1), https://arxiv.org/abs/2603.18755v1, DOI:
   https://doi.org/10.3934/mbe.2026024. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.InformationTheory.Hamming

/-!
# Clinical Evaluation, ADNI Tau Data, and Deterioration Pattern Benchmarks

Formalization of Section 4 (ADNI clinical tau concentrations, Table 1) and Subsections 5.2–5.3 and
Section 6 (clinical deterioration patterns, Hamming distances, comparative operator benchmarks in
Tables 3–6, complementarity, and non-cumulative failure) of Germana Landi, Arianna Scaravelli,
Maria Carla Tesi, and Claudia Testa, *Spreading of pathological proteins through brain networks:
a case study for Alzheimer's disease* (`arXiv:2603.18755v1`,
`main_arxiv_2.tex`).

## Main declarations

- `Papers.arxiv_2603_18755.BrainNetwork`, `Papers.arxiv_2603_18755.BrainNetwork.code`,
  `Papers.arxiv_2603_18755.BrainNetwork.code_injective`: functional brain network taxonomy
  (`T`, `F`, `O`, `L`, `S`) and injectivity of single-letter codes.
- `Papers.arxiv_2603_18755.roiCount`, `Papers.arxiv_2603_18755.affectedROICount`,
  `Papers.arxiv_2603_18755.topSixROICount`, `Papers.arxiv_2603_18755.topTenROICount`,
  `Papers.arxiv_2603_18755.adniTotalSubjects`, `Papers.arxiv_2603_18755.adniCNSubjects`,
  `Papers.arxiv_2603_18755.adniADSubjects`, `Papers.arxiv_2603_18755.adni_subject_partition`,
  `Papers.arxiv_2603_18755.roiCount_hierarchy`,
  `Papers.arxiv_2603_18755.sensorimotorROICount`,
  `Papers.arxiv_2603_18755.sensorimotorROINames`,
  `Papers.arxiv_2603_18755.sensorimotorROINames_length`: FreeSurfer 6.0 ROI parcellation,
  ADNI3 participant counts, and unaffected sensorimotor baseline ROIs.
- `Papers.arxiv_2603_18755.ROIRecord`, `Papers.arxiv_2603_18755.ROIRecord.pValue`,
  `Papers.arxiv_2603_18755.tenSignificantROIs`, `Papers.arxiv_2603_18755.sixSignificantROIs`,
  `Papers.arxiv_2603_18755.tenSignificantROIs_ad_gt_cn_pos_std`,
  `Papers.arxiv_2603_18755.tenSignificantROIs_pValue_pairwise`,
  `Papers.arxiv_2603_18755.tenSignificantROIs_pValue_threshold_split`: Table 1 clinical records,
  positivity, strict `p`-value monotonicity, and `10 ^ (-5)` threshold separation.
- `Papers.arxiv_2603_18755.networkROIs`, `Papers.arxiv_2603_18755.networkMeanTau`,
  `Papers.arxiv_2603_18755.tenROIs_sensorimotor_mean`,
  `Papers.arxiv_2603_18755.tenROIs_ordering_exact`,
  `Papers.arxiv_2603_18755.tenROIs_strict_F_gt_O_false`,
  `Papers.arxiv_2603_18755.erratum_sixROIs_ordering_refutes_TLOS`,
  `Papers.arxiv_2603_18755.exists_sixROIs_unrounded_witness_TLOS`,
  `Papers.arxiv_2603_18755.exists_tenROIs_unrounded_witness_TFOLS`: exact Table 1 network means,
  refutation of the claimed six-ROI ordering on printed values, and 1-decimal rounding consistency
  witnesses.
- `Papers.arxiv_2603_18755.IsDescendingPattern`,
  `Papers.arxiv_2603_18755.isDescendingPattern_iff_succ`,
  `Papers.arxiv_2603_18755.eq_of_isDescendingPattern_of_range_eq`,
  `Papers.arxiv_2603_18755.isDescendingPattern_affine_iff`,
  `Papers.arxiv_2603_18755.hammingDist_ne_one_of_range_eq`: adjacent characterization, uniqueness,
  positive-affine invariance, and permutation Hamming obstruction.
- `Papers.arxiv_2603_18755.refPatternTLOS`, `Papers.arxiv_2603_18755.refPatternTLOS_codes`,
  `Papers.arxiv_2603_18755.refPatternTFOLS`, `Papers.arxiv_2603_18755.refPatternTFOLS_codes`,
  `Papers.arxiv_2603_18755.tenSignificantROIs_not_isDescendingPattern_TFOLS`,
  `Papers.arxiv_2603_18755.sixROIs_isDescendingPattern_TOLS`,
  `Papers.arxiv_2603_18755.unrounded_witnesses_isDescendingPattern`: reference patterns, string
  encodings, and non-vacuity on ADNI means.
- `Papers.arxiv_2603_18755.OperatorKind`, `Papers.arxiv_2603_18755.ConnectomeChoice`,
  `Papers.arxiv_2603_18755.OperatorTrial`, `Papers.arxiv_2603_18755.table3SixROITrials`,
  `Papers.arxiv_2603_18755.table4TenROITrials`,
  `Papers.arxiv_2603_18755.table5SixROINonCumTrials`,
  `Papers.arxiv_2603_18755.table6TenROINonCumTrials`,
  `Papers.arxiv_2603_18755.tables3To6_hammingDist_exact`,
  `Papers.arxiv_2603_18755.tables3To6_hammingDist_ne_one`,
  `Papers.arxiv_2603_18755.tables3To6_pos_params`,
  `Papers.arxiv_2603_18755.table3_exact_matches`,
  `Papers.arxiv_2603_18755.table4_unique_exact_match`,
  `Papers.arxiv_2603_18755.tables5And6_all_fail`,
  `Papers.arxiv_2603_18755.testedOperators_complementarity`: exact verification of Tables 3–6,
  non-cumulative failure, and operator–connectome complementarity.

## Source correspondence

Complete formalization of Section 4, Subsections 5.2–5.3, and Section 6 of
`main_arxiv_2.tex` (`arXiv:2603.18755v1`):
- Section 4 (`L347–378`): `roiCount`, `affectedROICount`,
  `adniTotalSubjects`, `adniCNSubjects`, `adniADSubjects`, `ROIRecord`, `tenSignificantROIs`,
  `tenSignificantROIs_ad_gt_cn_pos_std`, `tenSignificantROIs_pValue_pairwise`.
- Subsection 5.2 (`L450–484`): `topSixROICount`, `topTenROICount`, `sensorimotorROICount`,
  `sensorimotorROINames`, `sixSignificantROIs`, `tenSignificantROIs_pValue_threshold_split`,
  `networkROIs`, `networkMeanTau`, `IsDescendingPattern`, `refPatternTLOS`, `refPatternTFOLS`.
- Subsection 5.3 & Section 6 (`L485–607`): `OperatorKind`, `ConnectomeChoice`, `OperatorTrial`,
  `table3SixROITrials`, `table4TenROITrials`, `table5SixROINonCumTrials`,
  `table6TenROINonCumTrials`, `tables3To6_hammingDist_exact`, `tables3To6_pos_params`,
  `table3_exact_matches`, `table4_unique_exact_match`, `tables5And6_all_fail`, and
  `testedOperators_complementarity`.

## Formalization Notes

- **Erratum 4 (`main_arxiv_2.tex`, line 477 vs. Table 1 `\label{tab:signif}`)**: Line 477 states
  that the top six ROIs yield the clinical deterioration pattern `TLOS` because
  `w*_T > w*_L > w*_O > w*_S`. However, computing the exact network averages directly from the
  1-decimal rounded AD `τ` concentrations printed in the first six rows of Table 1 gives
  `w*_T = (1.7 + 1.6) / 2 = 33 / 20 = 1.65`, `w*_O = (1.6 + 1.4) / 2 = 3 / 2 = 1.50`, and
  `w*_L = (1.5 + 1.4) / 2 = 29 / 20 = 1.45`, so `w*_T > w*_O > w*_L` (`TOLS`), refuting
  `w*_L > w*_O` (`erratum_sixROIs_ordering_refutes_TLOS`). Similarly, across all ten printed rows
  of Table 1, `w*_T = 47 / 30`, `w*_F = 3 / 2 = w*_O`, and `w*_L = 43 / 30`, leaving `F` and `O`
  tied (`tenROIs_strict_F_gt_O_false`). Both `T > L > O` (six ROIs) and `T > F > O > L` (ten ROIs)
  are consistent with Table 1 once 1-decimal rounding (`< 1 / 20` per ROI) is taken into account
  (`exists_sixROIs_unrounded_witness_TLOS`, `exists_tenROIs_unrounded_witness_TFOLS`).
-/

@[expose] public section

namespace Papers.arxiv_2603_18755

/-! ### Functional brain networks and ADNI parcellation metadata -/

/-- Functional brain network classification used for AD clinical deterioration patterns
(`T`, `F`, `O`, `L`, `S`). -/
inductive BrainNetwork
  /-- Temporal lobe network (`T`). -/
  | temporal
  /-- Frontal lobe network (`F`). -/
  | frontal
  /-- Occipital lobe network (`O`). -/
  | occipital
  /-- Limbic system network (`L`). -/
  | limbic
  /-- Sensorimotor network (`S`), typically preserved in AD pathology. -/
  | sensorimotor
  deriving DecidableEq, Repr

/-- Canonical finite enumeration of the five functional brain networks. -/
instance instFintypeBrainNetwork : Fintype BrainNetwork where
  elems := {.temporal, .frontal, .occipital, .limbic, .sensorimotor}
  complete x := by cases x <;> simp

/-- Single-letter character code (`T`, `F`, `O`, `L`, `S`) representing a `BrainNetwork`. -/
def BrainNetwork.code : BrainNetwork → Char
  | .temporal => 'T'
  | .frontal => 'F'
  | .occipital => 'O'
  | .limbic => 'L'
  | .sensorimotor => 'S'

/-- Definitional equation for `BrainNetwork.code`. -/
theorem BrainNetwork.code_def (net : BrainNetwork) :
    net.code = match net with
      | .temporal => 'T'
      | .frontal => 'F'
      | .occipital => 'O'
      | .limbic => 'L'
      | .sensorimotor => 'S' := by
  cases net <;> rfl

@[simp, grind =]
theorem BrainNetwork.code_temporal : BrainNetwork.temporal.code = 'T' := rfl

@[simp, grind =]
theorem BrainNetwork.code_frontal : BrainNetwork.frontal.code = 'F' := rfl

@[simp, grind =]
theorem BrainNetwork.code_occipital : BrainNetwork.occipital.code = 'O' := rfl

@[simp, grind =]
theorem BrainNetwork.code_limbic : BrainNetwork.limbic.code = 'L' := rfl

@[simp, grind =]
theorem BrainNetwork.code_sensorimotor : BrainNetwork.sensorimotor.code = 'S' := rfl

/-- Single-letter clinical pattern codes distinguish all five functional brain networks. -/
theorem BrainNetwork.code_injective : Function.Injective BrainNetwork.code := by
  intro a b hab
  cases a <;> cases b <;> simp at hab ⊢

/-- Total number of anatomical FreeSurfer 6.0 cortical and sub-cortical ROIs. -/
def roiCount : ℕ := 83

/-- Definitional equation for `roiCount`. -/
theorem roiCount_def : roiCount = 83 := rfl

/-- Number of ROIs exhibiting statistically significant `τ` differences between AD and CN. -/
def affectedROICount : ℕ := 29

/-- Definitional equation for `affectedROICount`. -/
theorem affectedROICount_def : affectedROICount = 29 := rfl

/-- Number of top-ranked significant ROIs used in the six-ROI (`TLOS`) evaluation. -/
def topSixROICount : ℕ := 6

/-- Definitional equation for `topSixROICount`. -/
theorem topSixROICount_def : topSixROICount = 6 := rfl

/-- Number of top-ranked significant ROIs selected for the ten-ROI (`TFOLS`) study. -/
def topTenROICount : ℕ := 10

/-- Definitional equation for `topTenROICount`. -/
theorem topTenROICount_def : topTenROICount = 10 := rfl

/-- Total number of ADNI3 study participants with matched PET and 3T MRI scans. -/
def adniTotalSubjects : ℕ := 261

/-- Definitional equation for `adniTotalSubjects`. -/
theorem adniTotalSubjects_def : adniTotalSubjects = 261 := rfl

/-- Number of cognitively normal (CN) participants in the ADNI3 cohort. -/
def adniCNSubjects : ℕ := 238

/-- Definitional equation for `adniCNSubjects`. -/
theorem adniCNSubjects_def : adniCNSubjects = 238 := rfl

/-- Number of Alzheimer's disease (AD) participants in the ADNI3 cohort. -/
def adniADSubjects : ℕ := 23

/-- Definitional equation for `adniADSubjects`. -/
theorem adniADSubjects_def : adniADSubjects = 23 := rfl

/-- The CN and AD subgroups partition the 261-subject ADNI3 cohort. -/
theorem adni_subject_partition : adniCNSubjects + adniADSubjects = adniTotalSubjects := by
  simp only [adniCNSubjects_def, adniADSubjects_def, adniTotalSubjects_def]

/-- Inclusion chain among the selected top-ROI counts, significant ROIs, and total ROIs. -/
theorem roiCount_hierarchy :
    topSixROICount < topTenROICount ∧
      topTenROICount ≤ affectedROICount ∧
      affectedROICount ≤ roiCount := by
  simp only [topSixROICount_def, topTenROICount_def, affectedROICount_def, roiCount_def]
  decide

/-- Number of unaffected sensorimotor cortical ROIs evaluated as a preserved baseline. -/
def sensorimotorROICount : ℕ := 4

/-- Definitional equation for `sensorimotorROICount`. -/
theorem sensorimotorROICount_def : sensorimotorROICount = 4 := rfl

/-- Anatomical labels of the four unaffected sensorimotor cortical ROIs evaluated as a preserved
baseline in Alzheimer's disease. -/
def sensorimotorROINames : List String :=
  ["Paracentral", "Postcentral", "Precentral", "Superior frontal"]

/-- Definitional equation for `sensorimotorROINames`. -/
theorem sensorimotorROINames_def :
    sensorimotorROINames =
      ["Paracentral", "Postcentral", "Precentral", "Superior frontal"] := rfl

/-- The sensorimotor baseline list contains `sensorimotorROICount = 4` anatomical ROIs. -/
theorem sensorimotorROINames_length :
    sensorimotorROINames.length = sensorimotorROICount := by
  decide

/-! ### Clinical tau summary records -/

/-- Clinical `[18F]-AV1451` tau summary record for an anatomical ROI in the ADNI3 clinical
cohort. -/
@[ext]
structure ROIRecord where
  /-- Anatomical ROI label. -/
  name : String
  /-- Functional brain network assigned to the ROI. -/
  network : BrainNetwork
  /-- Scientific-notation mantissa of the AD vs. CN `p`-value. -/
  pMantissa : ℚ
  /-- Base-10 exponent of the AD vs. CN `p`-value. -/
  pExponent : ℤ
  /-- Mean `[18F]-AV1451` tau concentration in AD subjects. -/
  adMeanTau : ℚ
  /-- Standard deviation of `[18F]-AV1451` tau concentration in AD subjects. -/
  adStdTau : ℚ
  /-- Mean `[18F]-AV1451` tau concentration in CN subjects. -/
  cnMeanTau : ℚ
  /-- Standard deviation of `[18F]-AV1451` tau concentration in CN subjects. -/
  cnStdTau : ℚ
  deriving DecidableEq, Repr

/-- Exact rational `p`-value `pMantissa * 10 ^ pExponent` associated with an `ROIRecord`. -/
def ROIRecord.pValue (r : ROIRecord) : ℚ :=
  r.pMantissa * (10 : ℚ) ^ r.pExponent

/-- Definitional equation for `ROIRecord.pValue`. -/
theorem ROIRecord.pValue_def (r : ROIRecord) :
    r.pValue = r.pMantissa * (10 : ℚ) ^ r.pExponent := rfl

@[simp, grind =]
theorem ROIRecord.pValue_mk (nm : String) (net : BrainNetwork) (pm : ℚ) (pe : ℤ)
    (am as cm cs : ℚ) :
    (ROIRecord.mk nm net pm pe am as cm cs).pValue = pm * (10 : ℚ) ^ pe := rfl

/-- Exact 10 rows of ADNI3 significant ROI tau records, ordered by significance (`p`-value). -/
def tenSignificantROIs : List ROIRecord :=
  [ ⟨"Fusiform", .occipital, 83 / 10, -9, 16 / 10, 3 / 10, 12 / 10, 1 / 10⟩,
    ⟨"Inferior temporal", .temporal, 16 / 10, -8, 17 / 10, 5 / 10, 12 / 10, 2 / 10⟩,
    ⟨"Middle temporal", .temporal, 29 / 10, -6, 16 / 10, 5 / 10, 12 / 10, 2 / 10⟩,
    ⟨"Lingual", .occipital, 31 / 10, -6, 14 / 10, 3 / 10, 11 / 10, 1 / 10⟩,
    ⟨"Lateral orbitofrontal", .limbic, 54 / 10, -6, 15 / 10, 4 / 10, 12 / 10, 2 / 10⟩,
    ⟨"Amygdala", .limbic, 65 / 10, -6, 14 / 10, 4 / 10, 12 / 10, 1 / 10⟩,
    ⟨"Temporalpole", .temporal, 13 / 10, -5, 14 / 10, 3 / 10, 11 / 10, 2 / 10⟩,
    ⟨"Enthorinal", .limbic, 21 / 10, -5, 14 / 10, 4 / 10, 11 / 10, 2 / 10⟩,
    ⟨"Parsorbitalis", .frontal, 26 / 10, -5, 15 / 10, 5 / 10, 12 / 10, 3 / 10⟩,
    ⟨"Lateraloccipital", .occipital, 27 / 10, -5, 15 / 10, 6 / 10, 12 / 10, 2 / 10⟩ ]

/-- Definitional equation for `tenSignificantROIs`. -/
theorem tenSignificantROIs_def :
    tenSignificantROIs =
      [ ⟨"Fusiform", .occipital, 83 / 10, -9, 16 / 10, 3 / 10, 12 / 10, 1 / 10⟩,
        ⟨"Inferior temporal", .temporal, 16 / 10, -8, 17 / 10, 5 / 10, 12 / 10, 2 / 10⟩,
        ⟨"Middle temporal", .temporal, 29 / 10, -6, 16 / 10, 5 / 10, 12 / 10, 2 / 10⟩,
        ⟨"Lingual", .occipital, 31 / 10, -6, 14 / 10, 3 / 10, 11 / 10, 1 / 10⟩,
        ⟨"Lateral orbitofrontal", .limbic, 54 / 10, -6, 15 / 10, 4 / 10, 12 / 10, 2 / 10⟩,
        ⟨"Amygdala", .limbic, 65 / 10, -6, 14 / 10, 4 / 10, 12 / 10, 1 / 10⟩,
        ⟨"Temporalpole", .temporal, 13 / 10, -5, 14 / 10, 3 / 10, 11 / 10, 2 / 10⟩,
        ⟨"Enthorinal", .limbic, 21 / 10, -5, 14 / 10, 4 / 10, 11 / 10, 2 / 10⟩,
        ⟨"Parsorbitalis", .frontal, 26 / 10, -5, 15 / 10, 5 / 10, 12 / 10, 3 / 10⟩,
        ⟨"Lateraloccipital", .occipital, 27 / 10, -5, 15 / 10, 6 / 10, 12 / 10, 2 / 10⟩ ] := rfl

/-- First six rows of `tenSignificantROIs` (`p < 10 ^ (-5)`), forming the six-ROI benchmark
subset. -/
def sixSignificantROIs : List ROIRecord :=
  tenSignificantROIs.take 6

/-- Definitional equation for `sixSignificantROIs`. -/
theorem sixSignificantROIs_def : sixSignificantROIs = tenSignificantROIs.take 6 := rfl

/-- The significant ROI list contains exactly `topTenROICount = 10` records. -/
theorem tenSignificantROIs_length : tenSignificantROIs.length = topTenROICount := by
  simp only [tenSignificantROIs_def, topTenROICount_def]
  decide

/-- The six-ROI prefix contains exactly `topSixROICount = 6` ROI records. -/
theorem sixSignificantROIs_length : sixSignificantROIs.length = topSixROICount := by
  simp only [sixSignificantROIs_def, tenSignificantROIs_def, topSixROICount_def]
  decide

/-- Every ROI in `tenSignificantROIs` exhibits higher AD mean `τ` than CN mean `τ`, positive
standard deviations, and lies outside the sensorimotor network. -/
theorem tenSignificantROIs_ad_gt_cn_pos_std :
    ∀ r ∈ tenSignificantROIs,
      r.cnMeanTau < r.adMeanTau ∧ 0 < r.adStdTau ∧ 0 < r.cnStdTau ∧
        r.network ≠ .sensorimotor := by
  rw [tenSignificantROIs_def]
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The `p`-values in `tenSignificantROIs` increase strictly from top to bottom across all 10
rows. -/
theorem tenSignificantROIs_pValue_pairwise :
    tenSignificantROIs.Pairwise (fun a b ↦ a.pValue < b.pValue) := by
  rw [tenSignificantROIs_def]
  repeat' constructor <;> norm_num [ROIRecord.pValue_def]

/-- The first six rows of `tenSignificantROIs` satisfy `0 < p < 10 ^ (-5)`, whereas the last four
rows lie in `[10 ^ (-5), 3 * 10 ^ (-5)]`. -/
theorem tenSignificantROIs_pValue_threshold_split :
    (∀ r ∈ sixSignificantROIs, 0 < r.pValue ∧ r.pValue < (10 : ℚ) ^ (-5 : ℤ)) ∧
      (∀ r ∈ tenSignificantROIs.drop 6,
        (10 : ℚ) ^ (-5 : ℤ) ≤ r.pValue ∧ r.pValue ≤ 3 * (10 : ℚ) ^ (-5 : ℤ)) := by
  simp only [sixSignificantROIs_def, tenSignificantROIs_def, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false]
  constructor <;> intro r hr
  · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rcases hr with rfl | rfl | rfl | rfl <;> norm_num

/-! ### Network-mean AD tau concentrations and clinical ordering discrepancies -/

/-- Filter `rows` to those ROI records belonging to functional network `net`. -/
def networkROIs (rows : List ROIRecord) (net : BrainNetwork) : List ROIRecord :=
  rows.filter (fun r ↦ decide (r.network = net))

/-- Definitional equation for `networkROIs`. -/
theorem networkROIs_def (rows : List ROIRecord) (net : BrainNetwork) :
    networkROIs rows net = rows.filter (fun r ↦ decide (r.network = net)) := rfl

@[simp, grind =]
theorem mem_networkROIs {rows : List ROIRecord} {net : BrainNetwork} {r : ROIRecord} :
    r ∈ networkROIs rows net ↔ r ∈ rows ∧ r.network = net := by
  simp only [networkROIs_def, List.mem_filter, decide_eq_true_eq]

@[simp]
theorem networkROIs_nil (net : BrainNetwork) : networkROIs [] net = [] := rfl

/-- Mean AD `τ` concentration across all ROI records in `rows` assigned to `net`, guarded to
return `0` when `networkROIs rows net` is empty. -/
def networkMeanTau (rows : List ROIRecord) (net : BrainNetwork) : ℚ :=
  let sub := networkROIs rows net
  if sub.length = 0 then 0 else (sub.map ROIRecord.adMeanTau).sum / (sub.length : ℚ)

/-- Definitional equation for `networkMeanTau`. -/
theorem networkMeanTau_def (rows : List ROIRecord) (net : BrainNetwork) :
    networkMeanTau rows net =
      let sub := networkROIs rows net
      if sub.length = 0 then 0 else (sub.map ROIRecord.adMeanTau).sum / (sub.length : ℚ) := rfl

@[simp]
theorem networkMeanTau_eq_zero_of_empty {rows : List ROIRecord} {net : BrainNetwork}
    (he : networkROIs rows net = []) :
    networkMeanTau rows net = 0 := by
  simp only [networkMeanTau_def, he, List.length_nil, ↓reduceIte]

/-- Explicit sum-over-count formula for `networkMeanTau` when `net` has at least one ROI in
`rows`. -/
theorem networkMeanTau_of_nonempty {rows : List ROIRecord} {net : BrainNetwork}
    (hne : networkROIs rows net ≠ []) :
    networkMeanTau rows net =
      ((networkROIs rows net).map ROIRecord.adMeanTau).sum /
        ((networkROIs rows net).length : ℚ) := by
  have hlen : (networkROIs rows net).length ≠ 0 := List.length_pos_iff.mpr hne |>.ne'
  simp only [networkMeanTau_def, hlen, ↓reduceIte]

/-- Exact ten-ROI clinical AD `τ` mean for the temporal network: `47 / 30`. -/
theorem tenROIs_temporal_mean :
    networkMeanTau tenSignificantROIs .temporal = 47 / 30 := by
  simp only [networkMeanTau_def, networkROIs_def, tenSignificantROIs_def]
  norm_num

/-- Exact ten-ROI clinical AD `τ` mean for the frontal network: `3 / 2`. -/
theorem tenROIs_frontal_mean :
    networkMeanTau tenSignificantROIs .frontal = 3 / 2 := by
  simp only [networkMeanTau_def, networkROIs_def, tenSignificantROIs_def]
  norm_num

/-- Exact ten-ROI clinical AD `τ` mean for the occipital network: `3 / 2`. -/
theorem tenROIs_occipital_mean :
    networkMeanTau tenSignificantROIs .occipital = 3 / 2 := by
  simp only [networkMeanTau_def, networkROIs_def, tenSignificantROIs_def]
  norm_num

/-- Exact ten-ROI clinical AD `τ` mean for the limbic network: `43 / 30`. -/
theorem tenROIs_limbic_mean :
    networkMeanTau tenSignificantROIs .limbic = 43 / 30 := by
  simp only [networkMeanTau_def, networkROIs_def, tenSignificantROIs_def]
  norm_num

/-- `tenSignificantROIs` contains no sensorimotor ROIs, so its guarded `networkMeanTau` value is
`0`. -/
theorem tenROIs_sensorimotor_mean :
    networkROIs tenSignificantROIs .sensorimotor = [] ∧
      networkMeanTau tenSignificantROIs .sensorimotor = 0 := by
  have hempty : networkROIs tenSignificantROIs .sensorimotor = [] := by
    simp only [networkROIs_def, tenSignificantROIs_def]
    decide
  exact ⟨hempty, networkMeanTau_eq_zero_of_empty hempty⟩

/-- Exact ordering of the four affected network means computed from the 10 printed clinical ROI
entries: `w*_T > w*_F = w*_O > w*_L`. -/
theorem tenROIs_ordering_exact :
    networkMeanTau tenSignificantROIs .temporal > networkMeanTau tenSignificantROIs .frontal ∧
      networkMeanTau tenSignificantROIs .frontal =
        networkMeanTau tenSignificantROIs .occipital ∧
      networkMeanTau tenSignificantROIs .occipital > networkMeanTau tenSignificantROIs .limbic := by
  rw [tenROIs_temporal_mean, tenROIs_frontal_mean, tenROIs_occipital_mean, tenROIs_limbic_mean]
  norm_num

/-- Because frontal and occipital means tie at `3 / 2` on the printed clinical ROI entries, strict
`w*_F > w*_O` fails on the rounded ten-ROI values. -/
theorem tenROIs_strict_F_gt_O_false :
    ¬ (networkMeanTau tenSignificantROIs .frontal >
        networkMeanTau tenSignificantROIs .occipital) := by
  rw [tenROIs_frontal_mean, tenROIs_occipital_mean]
  norm_num

/-- Exact top-6 ROI AD `τ` mean for the temporal network: `33 / 20 = 1.65`. -/
theorem sixROIs_temporal_mean :
    networkMeanTau sixSignificantROIs .temporal = 33 / 20 := by
  simp only [networkMeanTau_def, networkROIs_def, sixSignificantROIs_def, tenSignificantROIs_def]
  norm_num

/-- Exact top-6 ROI AD `τ` mean for the occipital network: `3 / 2 = 1.50`. -/
theorem sixROIs_occipital_mean :
    networkMeanTau sixSignificantROIs .occipital = 3 / 2 := by
  simp only [networkMeanTau_def, networkROIs_def, sixSignificantROIs_def, tenSignificantROIs_def]
  norm_num

/-- Exact top-6 ROI AD `τ` mean for the limbic network: `29 / 20 = 1.45`. -/
theorem sixROIs_limbic_mean :
    networkMeanTau sixSignificantROIs .limbic = 29 / 20 := by
  simp only [networkMeanTau_def, networkROIs_def, sixSignificantROIs_def, tenSignificantROIs_def]
  norm_num

/-- On the printed 1-decimal values of `sixSignificantROIs`, `w*_T > w*_O > w*_L`, directly
refuting the strict `TLOS` ordering claim `w*_T > w*_L > w*_O`. -/
theorem erratum_sixROIs_ordering_refutes_TLOS :
    networkMeanTau sixSignificantROIs .temporal > networkMeanTau sixSignificantROIs .occipital ∧
      networkMeanTau sixSignificantROIs .occipital > networkMeanTau sixSignificantROIs .limbic ∧
      ¬ (networkMeanTau sixSignificantROIs .limbic >
          networkMeanTau sixSignificantROIs .occipital) := by
  rw [sixROIs_temporal_mean, sixROIs_occipital_mean, sixROIs_limbic_mean]
  norm_num

/-- Within `< 1 / 20` (`0.05`) 1-decimal rounding tolerance of the printed six-ROI means, there
exist true unrounded ROI means realizing strict `w*_T > w*_L > w*_O`. -/
theorem exists_sixROIs_unrounded_witness_TLOS :
    ∃ rows' : List ROIRecord,
      List.Forall₂ (fun r r' ↦ r'.name = r.name ∧ r'.network = r.network ∧
        |r'.adMeanTau - r.adMeanTau| < 1 / 20) sixSignificantROIs rows' ∧
      networkMeanTau rows' .temporal > networkMeanTau rows' .limbic ∧
      networkMeanTau rows' .limbic > networkMeanTau rows' .occipital := by
  refine ⟨[ ⟨"Fusiform", .occipital, 83 / 10, -9, 157 / 100, 3 / 10, 12 / 10, 1 / 10⟩,
            ⟨"Inferior temporal", .temporal, 16 / 10, -8, 17 / 10, 5 / 10, 12 / 10, 2 / 10⟩,
            ⟨"Middle temporal", .temporal, 29 / 10, -6, 16 / 10, 5 / 10, 12 / 10, 2 / 10⟩,
            ⟨"Lingual", .occipital, 31 / 10, -6, 137 / 100, 3 / 10, 11 / 10, 1 / 10⟩,
            ⟨"Lateral orbitofrontal", .limbic, 54 / 10, -6, 153 / 100, 4 / 10, 12 / 10, 2 / 10⟩,
            ⟨"Amygdala", .limbic, 65 / 10, -6, 143 / 100, 4 / 10, 12 / 10, 1 / 10⟩ ],
    ?_, ?_, ?_⟩
  · rw [sixSignificantROIs_def, tenSignificantROIs_def]
    repeat' constructor <;> norm_num
  · simp only [networkMeanTau_def, networkROIs_def]
    norm_num
  · simp only [networkMeanTau_def, networkROIs_def]
    norm_num

/-- Within `< 1 / 20` (`0.05`) 1-decimal rounding tolerance of the printed ten-ROI means, there
exist true unrounded ROI means realizing strict `w*_T > w*_F > w*_O > w*_L`. -/
theorem exists_tenROIs_unrounded_witness_TFOLS :
    ∃ rows' : List ROIRecord,
      List.Forall₂ (fun r r' ↦ r'.name = r.name ∧ r'.network = r.network ∧
        |r'.adMeanTau - r.adMeanTau| < 1 / 20) tenSignificantROIs rows' ∧
      networkMeanTau rows' .temporal > networkMeanTau rows' .frontal ∧
      networkMeanTau rows' .frontal > networkMeanTau rows' .occipital ∧
      networkMeanTau rows' .occipital > networkMeanTau rows' .limbic := by
  refine ⟨[ ⟨"Fusiform", .occipital, 83 / 10, -9, 16 / 10, 3 / 10, 12 / 10, 1 / 10⟩,
            ⟨"Inferior temporal", .temporal, 16 / 10, -8, 17 / 10, 5 / 10, 12 / 10, 2 / 10⟩,
            ⟨"Middle temporal", .temporal, 29 / 10, -6, 16 / 10, 5 / 10, 12 / 10, 2 / 10⟩,
            ⟨"Lingual", .occipital, 31 / 10, -6, 14 / 10, 3 / 10, 11 / 10, 1 / 10⟩,
            ⟨"Lateral orbitofrontal", .limbic, 54 / 10, -6, 15 / 10, 4 / 10, 12 / 10, 2 / 10⟩,
            ⟨"Amygdala", .limbic, 65 / 10, -6, 14 / 10, 4 / 10, 12 / 10, 1 / 10⟩,
            ⟨"Temporalpole", .temporal, 13 / 10, -5, 14 / 10, 3 / 10, 11 / 10, 2 / 10⟩,
            ⟨"Enthorinal", .limbic, 21 / 10, -5, 14 / 10, 4 / 10, 11 / 10, 2 / 10⟩,
            ⟨"Parsorbitalis", .frontal, 26 / 10, -5, 154 / 100, 5 / 10, 12 / 10, 3 / 10⟩,
            ⟨"Lateraloccipital", .occipital, 27 / 10, -5, 15 / 10, 6 / 10, 12 / 10, 2 / 10⟩ ],
    ?_, ?_, ?_, ?_⟩
  · rw [tenSignificantROIs_def]
    repeat' constructor <;> norm_num
  · simp only [networkMeanTau_def, networkROIs_def]
    norm_num
  · simp only [networkMeanTau_def, networkROIs_def]
    norm_num
  · simp only [networkMeanTau_def, networkROIs_def]
    norm_num

/-! ### Deterioration patterns, Hamming distance, and comparative benchmarks -/

/-- A length-`k` clinical deterioration pattern `p` orders `k` distinct functional brain networks
strictly from highest to lowest `τ` concentration `w`. -/
def IsDescendingPattern {k : ℕ} (p : Fin k → BrainNetwork) (w : BrainNetwork → ℝ) : Prop :=
  Function.Injective p ∧ ∀ i j : Fin k, i < j → w (p j) < w (p i)

/-- Definitional equation for `IsDescendingPattern`. -/
theorem isDescendingPattern_def {k : ℕ} (p : Fin k → BrainNetwork) (w : BrainNetwork → ℝ) :
    IsDescendingPattern p w =
      (Function.Injective p ∧ ∀ i j : Fin k, i < j → w (p j) < w (p i)) := rfl

@[simp, grind =]
theorem isDescendingPattern_iff {k : ℕ} (p : Fin k → BrainNetwork) (w : BrainNetwork → ℝ) :
    IsDescendingPattern p w ↔
      Function.Injective p ∧ ∀ i j : Fin k, i < j → w (p j) < w (p i) := Iff.rfl

/-- Adjacent strict descent characterizes `IsDescendingPattern` on `Fin k`. -/
theorem isDescendingPattern_iff_succ {k : ℕ} (p : Fin k → BrainNetwork) (w : BrainNetwork → ℝ) :
    IsDescendingPattern p w ↔
      Function.Injective p ∧
        ∀ (i : ℕ) (hi : i + 1 < k), w (p ⟨i + 1, hi⟩) < w (p ⟨i, Nat.lt_of_succ_lt hi⟩) := by
  constructor
  · rintro ⟨hinj, hlt⟩
    exact ⟨hinj, fun i hi ↦ hlt ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ (Nat.lt_succ_self i)⟩
  · rintro ⟨hinj, hadj⟩
    refine ⟨hinj, fun i j hij ↦ ?_⟩
    have hstep : ∀ n : ℕ, ∀ hn : n < k, i.val < n → w (p ⟨n, hn⟩) < w (p i) := by
      intro n hn hlt
      induction n with
      | zero => exact absurd hlt (Nat.not_lt_zero _)
      | succ m ih =>
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hm
        · exact hadj i.val hn
        · exact lt_trans (hadj m hn) (ih (Nat.lt_of_succ_lt hn) hm)
    exact hstep j.val j.isLt hij

/-- Uniqueness of descending patterns: two injective descending patterns over the same set of
networks for the same concentration profile `w` must coincide. -/
theorem eq_of_isDescendingPattern_of_range_eq {k : ℕ} {p q : Fin k → BrainNetwork}
    {w : BrainNetwork → ℝ} (hp : IsDescendingPattern p w) (hq : IsDescendingPattern q w)
    (hr : Set.range p = Set.range q) : p = q := by
  by_contra hne
  have hex : ∃ n : ℕ, ∃ h : n < k, p ⟨n, h⟩ ≠ q ⟨n, h⟩ := by
    rcases Function.ne_iff.mp hne with ⟨i, hi⟩
    exact ⟨i.val, i.isLt, hi⟩
  let n₀ := Nat.find hex
  have hspec := Nat.find_spec hex
  let hlt : n₀ < k := hspec.1
  let hne₀ : p ⟨n₀, hlt⟩ ≠ q ⟨n₀, hlt⟩ := hspec.2
  have hmin : ∀ m : ℕ, m < n₀ → ∀ hm : m < k, p ⟨m, hm⟩ = q ⟨m, hm⟩ := by
    intro m hm hmk
    by_contra hneq
    exact Nat.find_min hex hm ⟨hmk, hneq⟩
  have hmem_q : p ⟨n₀, hlt⟩ ∈ Set.range q := hr ▸ Set.mem_range_self (⟨n₀, hlt⟩ : Fin k)
  rcases hmem_q with ⟨j₁, hj₁⟩
  have hgt₁ : (⟨n₀, hlt⟩ : Fin k) < j₁ := by
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hlt₁ | heq₁
    · have hprev : p j₁ = q j₁ := hmin j₁.val hlt₁ j₁.isLt
      have hinj : j₁ = ⟨n₀, hlt⟩ := hp.1 (hprev.trans hj₁)
      exact absurd hinj (Fin.ne_of_lt hlt₁)
    · rw [heq₁] at hj₁
      exact hne₀ hj₁.symm
  have hmem_p : q ⟨n₀, hlt⟩ ∈ Set.range p := hr.symm ▸ Set.mem_range_self (⟨n₀, hlt⟩ : Fin k)
  rcases hmem_p with ⟨j₂, hj₂⟩
  have hgt₂ : (⟨n₀, hlt⟩ : Fin k) < j₂ := by
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hlt₂ | heq₂
    · have hprev : p j₂ = q j₂ := hmin j₂.val hlt₂ j₂.isLt
      have hinj : j₂ = ⟨n₀, hlt⟩ := hq.1 (hprev.symm.trans hj₂)
      exact absurd hinj (Fin.ne_of_lt hlt₂)
    · rw [heq₂] at hj₂
      exact hne₀ hj₂
  have hw₁ : w (p ⟨n₀, hlt⟩) < w (q ⟨n₀, hlt⟩) := by
    rw [← hj₁]
    exact hq.2 ⟨n₀, hlt⟩ j₁ hgt₁
  have hw₂ : w (q ⟨n₀, hlt⟩) < w (p ⟨n₀, hlt⟩) := by
    rw [← hj₂]
    exact hp.2 ⟨n₀, hlt⟩ j₂ hgt₂
  exact (lt_asymm hw₁ hw₂).elim

/-- Positive affine rescalings preserve descending deterioration patterns (`0 < a`). -/
theorem isDescendingPattern_affine_iff {k : ℕ} (p : Fin k → BrainNetwork)
    (w : BrainNetwork → ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsDescendingPattern p (fun net ↦ a * w net + b) ↔ IsDescendingPattern p w := by
  simp only [isDescendingPattern_iff, add_lt_add_iff_right, mul_lt_mul_iff_right₀ ha]

/-- No injective map `p : Fin k → BrainNetwork` and map `q : Fin k → BrainNetwork` with the same
range can have Hamming distance `1` (in particular, no two permutations of the same `k` networks
have Hamming distance `1`). -/
theorem hammingDist_ne_one_of_range_eq {k : ℕ} {p q : Fin k → BrainNetwork}
    (hp : Function.Injective p) (hr : Set.range p = Set.range q) :
    hammingDist p q ≠ 1 := by
  intro hhd
  rw [hammingDist, Finset.card_eq_one] at hhd
  rcases hhd with ⟨i₀, hi₀⟩
  have hmem_i₀ : i₀ ∈ Finset.univ.filter (fun i ↦ p i ≠ q i) := by
    rw [hi₀]
    exact Finset.mem_singleton_self i₀
  have hne_i₀ : p i₀ ≠ q i₀ := (Finset.mem_filter.mp hmem_i₀).2
  have hmem_q : p i₀ ∈ Set.range q := hr ▸ Set.mem_range_self i₀
  rcases hmem_q with ⟨j, hj⟩
  have hjne : j ≠ i₀ := by
    intro hjeq
    rw [hjeq] at hj
    exact hne_i₀ hj.symm
  have hnot_filt : j ∉ Finset.univ.filter (fun i ↦ p i ≠ q i) := by
    rw [hi₀, Finset.mem_singleton]
    exact hjne
  have hpqj : p j = q j := by
    by_contra hdiff
    exact hnot_filt (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdiff⟩)
  exact hjne (hp (hpqj.trans hj))

/-- Clinical six-ROI reference pattern `TLOS`. -/
def refPatternTLOS : Fin 4 → BrainNetwork :=
  ![.temporal, .limbic, .occipital, .sensorimotor]

/-- Definitional equation for `refPatternTLOS`. -/
theorem refPatternTLOS_def :
    refPatternTLOS = ![.temporal, .limbic, .occipital, .sensorimotor] := rfl

@[simp]
theorem refPatternTLOS_apply (i : Fin 4) :
    refPatternTLOS i = ![.temporal, .limbic, .occipital, .sensorimotor] i := rfl

/-- All four networks in `refPatternTLOS` are pairwise distinct. -/
theorem refPatternTLOS_injective : Function.Injective refPatternTLOS := by
  decide

/-- Single-letter string encoding of `refPatternTLOS` is `"TLOS"`. -/
theorem refPatternTLOS_codes :
    List.ofFn (fun i ↦ (refPatternTLOS i).code) = ['T', 'L', 'O', 'S'] := by
  decide

/-- Clinical ten-ROI reference pattern `TFOLS`. -/
def refPatternTFOLS : Fin 5 → BrainNetwork :=
  ![.temporal, .frontal, .occipital, .limbic, .sensorimotor]

/-- Definitional equation for `refPatternTFOLS`. -/
theorem refPatternTFOLS_def :
    refPatternTFOLS = ![.temporal, .frontal, .occipital, .limbic, .sensorimotor] := rfl

@[simp]
theorem refPatternTFOLS_apply (i : Fin 5) :
    refPatternTFOLS i = ![.temporal, .frontal, .occipital, .limbic, .sensorimotor] i := rfl

/-- All five networks in `refPatternTFOLS` are pairwise distinct. -/
theorem refPatternTFOLS_injective : Function.Injective refPatternTFOLS := by
  decide

/-- Single-letter string encoding of `refPatternTFOLS` is `"TFOLS"`. -/
theorem refPatternTFOLS_codes :
    List.ofFn (fun i ↦ (refPatternTFOLS i).code) = ['T', 'F', 'O', 'L', 'S'] := by
  decide

/-- On the rounded clinical ROI values, `refPatternTFOLS` fails to be a descending pattern because
the frontal and occipital means tie at `3 / 2`. -/
theorem tenSignificantROIs_not_isDescendingPattern_TFOLS (wS : ℝ) :
    ¬ IsDescendingPattern refPatternTFOLS
        (Function.update (fun n ↦ (networkMeanTau tenSignificantROIs n : ℝ))
          .sensorimotor wS) := by
  intro hdesc
  have hlt := hdesc.2 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hf : (networkMeanTau tenSignificantROIs .frontal : ℝ) = 3 / 2 := by
    rw [tenROIs_frontal_mean]
    norm_num
  have ho : (networkMeanTau tenSignificantROIs .occipital : ℝ) = 3 / 2 := by
    rw [tenROIs_occipital_mean]
    norm_num
  have h1 : refPatternTFOLS ⟨1, by decide⟩ = .frontal := rfl
  have h2 : refPatternTFOLS ⟨2, by decide⟩ = .occipital := rfl
  rw [h1, h2] at hlt
  simp only [Function.update_apply] at hlt
  norm_num [hf, ho] at hlt

/-- On the printed 1-decimal values of `sixSignificantROIs` (with any sensorimotor concentration
`wS < 29 / 20`), `refPatternTLOS` (`TLOS`) fails to be descending while
`![.temporal, .occipital, .limbic, .sensorimotor]` (`TOLS`) is a strictly descending pattern. -/
theorem sixROIs_isDescendingPattern_TOLS {wS : ℝ} (hwS : wS < 29 / 20) :
    let w := Function.update (fun n ↦ (networkMeanTau sixSignificantROIs n : ℝ))
      .sensorimotor wS
    ¬ IsDescendingPattern refPatternTLOS w ∧
      IsDescendingPattern ![.temporal, .occipital, .limbic, .sensorimotor] w := by
  intro w
  have ht : w .temporal = 33 / 20 := by
    simp only [w, Function.update_apply]
    rw [sixROIs_temporal_mean]
    norm_num
  have ho : w .occipital = 3 / 2 := by
    simp only [w, Function.update_apply]
    rw [sixROIs_occipital_mean]
    norm_num
  have hl : w .limbic = 29 / 20 := by
    simp only [w, Function.update_apply]
    rw [sixROIs_limbic_mean]
    norm_num
  have hs : w .sensorimotor = wS := by simp [w]
  constructor
  · intro hdesc
    have hlt := hdesc.2 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
    have h1 : refPatternTLOS ⟨1, by decide⟩ = .limbic := rfl
    have h2 : refPatternTLOS ⟨2, by decide⟩ = .occipital := rfl
    rw [h1, h2, hl, ho] at hlt
    linarith
  · refine (isDescendingPattern_iff_succ _ w).mpr ⟨by decide, fun i hi ↦ ?_⟩
    rcases i with _ | _ | _ | _
    · simpa [ht, ho] using show w .occipital < w .temporal by linarith
    · simpa [ho, hl] using show w .limbic < w .occipital by linarith
    · simpa [hl, hs] using show w .sensorimotor < w .limbic by linarith
    · exfalso; omega

/-- Both reference patterns `refPatternTLOS` and `refPatternTFOLS` are realized as genuine
strictly descending clinical deterioration patterns on 1-decimal-consistent unrounded ADNI
network means (with any lower sensorimotor baseline `wS < networkMeanTau rows' .occipital` and
`wS < networkMeanTau rows' .limbic`, respectively). -/
theorem unrounded_witnesses_isDescendingPattern :
    (∃ rows' : List ROIRecord,
      List.Forall₂ (fun r r' ↦ r'.name = r.name ∧ r'.network = r.network ∧
        |r'.adMeanTau - r.adMeanTau| < 1 / 20) sixSignificantROIs rows' ∧
      ∀ wS : ℝ, wS < (networkMeanTau rows' .occipital : ℝ) →
        IsDescendingPattern refPatternTLOS
          (Function.update (fun n ↦ (networkMeanTau rows' n : ℝ)) .sensorimotor wS)) ∧
    (∃ rows' : List ROIRecord,
      List.Forall₂ (fun r r' ↦ r'.name = r.name ∧ r'.network = r.network ∧
        |r'.adMeanTau - r.adMeanTau| < 1 / 20) tenSignificantROIs rows' ∧
      ∀ wS : ℝ, wS < (networkMeanTau rows' .limbic : ℝ) →
        IsDescendingPattern refPatternTFOLS
          (Function.update (fun n ↦ (networkMeanTau rows' n : ℝ)) .sensorimotor wS)) := by
  constructor
  · obtain ⟨rows', hrel, htl, hlo⟩ := exists_sixROIs_unrounded_witness_TLOS
    refine ⟨rows', hrel, fun wS hwS ↦ (isDescendingPattern_iff_succ _ _).mpr
      ⟨refPatternTLOS_injective, fun i hi ↦ ?_⟩⟩
    have htl_r : (networkMeanTau rows' .limbic : ℝ) < (networkMeanTau rows' .temporal : ℝ) := by
      exact_mod_cast htl
    have hlo_r : (networkMeanTau rows' .occipital : ℝ) < (networkMeanTau rows' .limbic : ℝ) := by
      exact_mod_cast hlo
    rcases i with _ | _ | _ | _
    · simpa [refPatternTLOS_apply, Function.update_apply] using htl_r
    · simpa [refPatternTLOS_apply, Function.update_apply] using hlo_r
    · simpa [refPatternTLOS_apply, Function.update_apply] using hwS
    · exfalso; omega
  · obtain ⟨rows', hrel, htf, hfo, hol⟩ := exists_tenROIs_unrounded_witness_TFOLS
    refine ⟨rows', hrel, fun wS hwS ↦ (isDescendingPattern_iff_succ _ _).mpr
      ⟨refPatternTFOLS_injective, fun i hi ↦ ?_⟩⟩
    have htf_r : (networkMeanTau rows' .frontal : ℝ) < (networkMeanTau rows' .temporal : ℝ) := by
      exact_mod_cast htf
    have hfo_r : (networkMeanTau rows' .occipital : ℝ) < (networkMeanTau rows' .frontal : ℝ) := by
      exact_mod_cast hfo
    have hol_r : (networkMeanTau rows' .limbic : ℝ) < (networkMeanTau rows' .occipital : ℝ) := by
      exact_mod_cast hol
    rcases i with _ | _ | _ | _ | _
    · simpa [refPatternTFOLS_apply, Function.update_apply] using htf_r
    · simpa [refPatternTFOLS_apply, Function.update_apply] using hfo_r
    · simpa [refPatternTFOLS_apply, Function.update_apply] using hol_r
    · simpa [refPatternTFOLS_apply, Function.update_apply] using hwS
    · exfalso; omega

/-- Spreading operator choice `K` used in the $\tau$-propagation numerical benchmarks. -/
inductive OperatorKind
  /-- Graph Laplacian diffusion operator `L_τ`. -/
  | diffusion
  /-- Graph Fourier convolution with cumulative-path kernel `k_τ`. -/
  | cumulativeConvolution
  /-- Graph Fourier convolution with non-cumulative shortest-path kernel `k_τ^{sp}`. -/
  | shortestPathConvolution
  deriving DecidableEq, Repr

/-- Canonical finite enumeration of the three spreading operator kinds. -/
instance instFintypeOperatorKind : Fintype OperatorKind where
  elems := {.diffusion, .cumulativeConvolution, .shortestPathConvolution}
  complete x := by cases x <;> simp

/-- Weighted brain connectome choice used in the $\tau$-propagation numerical benchmarks. -/
inductive ConnectomeChoice
  /-- Cumulative connectome `G_C`. -/
  | cumulative
  /-- Structural connectome `G_L` weighted by fiber length `l_{ij}`. -/
  | length
  /-- Structural connectome `G_{NL}` weighted by ratio `n_{ij} / l_{ij}`. -/
  | numberOverLength
  deriving DecidableEq, Repr

/-- Canonical finite enumeration of the three connectome choices. -/
instance instFintypeConnectomeChoice : Fintype ConnectomeChoice where
  elems := {.cumulative, .length, .numberOverLength}
  complete x := by cases x <;> simp

/-- Recorded simulation benchmark row of length `k` comparing a predicted deterioration pattern
against clinical reference data. -/
@[ext]
structure OperatorTrial (k : ℕ) where
  /-- Spreading operator `K`. -/
  operator : OperatorKind
  /-- Underlying weighted connectome graph. -/
  connectome : ConnectomeChoice
  /-- Predicted network ordering from highest to lowest simulated `τ` concentration. -/
  predicted : Fin k → BrainNetwork
  /-- Reported Hamming distance against the clinical reference pattern. -/
  reportedHD : ℕ
  /-- Representative `τ` spreading rate parameter `γ_3`. -/
  gamma3 : ℚ
  /-- Representative `Aβ`-to-`τ` synergy coupling parameter `C_w`. -/
  cw : ℚ

/-- Benchmark rows for the six-ROI (`TLOS`) cumulative spreading operator trials. -/
def table3SixROITrials : List (OperatorTrial 4) :=
  [ ⟨.diffusion, .cumulative,
      ![.temporal, .limbic, .occipital, .sensorimotor], 0, 2 / 1000, 158 / 100⟩,
    ⟨.cumulativeConvolution, .length,
      ![.temporal, .sensorimotor, .occipital, .limbic], 2, 2 / 1000, 158 / 100⟩,
    ⟨.cumulativeConvolution, .numberOverLength,
      ![.temporal, .limbic, .occipital, .sensorimotor], 0, 2 / 1000, 158 / 100⟩ ]

/-- Definitional equation for `table3SixROITrials`. -/
theorem table3SixROITrials_def :
    table3SixROITrials =
      [ ⟨.diffusion, .cumulative,
          ![.temporal, .limbic, .occipital, .sensorimotor], 0, 2 / 1000, 158 / 100⟩,
        ⟨.cumulativeConvolution, .length,
          ![.temporal, .sensorimotor, .occipital, .limbic], 2, 2 / 1000, 158 / 100⟩,
        ⟨.cumulativeConvolution, .numberOverLength,
          ![.temporal, .limbic, .occipital, .sensorimotor], 0, 2 / 1000, 158 / 100⟩ ] := rfl

/-- Benchmark rows for the ten-ROI (`TFOLS`) cumulative spreading operator trials. -/
def table4TenROITrials : List (OperatorTrial 5) :=
  [ ⟨.diffusion, .cumulative,
      ![.frontal, .temporal, .occipital, .limbic, .sensorimotor], 2, 1 / 1000, 50⟩,
    ⟨.cumulativeConvolution, .length,
      ![.temporal, .frontal, .occipital, .limbic, .sensorimotor], 0, 9 / 1000, 50⟩,
    ⟨.cumulativeConvolution, .numberOverLength,
      ![.frontal, .temporal, .occipital, .sensorimotor, .limbic], 4, 2 / 1000, 158 / 100⟩ ]

/-- Definitional equation for `table4TenROITrials`. -/
theorem table4TenROITrials_def :
    table4TenROITrials =
      [ ⟨.diffusion, .cumulative,
          ![.frontal, .temporal, .occipital, .limbic, .sensorimotor], 2, 1 / 1000, 50⟩,
        ⟨.cumulativeConvolution, .length,
          ![.temporal, .frontal, .occipital, .limbic, .sensorimotor], 0, 9 / 1000, 50⟩,
        ⟨.cumulativeConvolution, .numberOverLength,
          ![.frontal, .temporal, .occipital, .sensorimotor, .limbic], 4, 2 / 1000, 158 / 100⟩ ] :=
  rfl

/-- Benchmark rows for the six-ROI (`TLOS`) non-cumulative operator trials. -/
def table5SixROINonCumTrials : List (OperatorTrial 4) :=
  [ ⟨.diffusion, .length,
      ![.limbic, .temporal, .occipital, .sensorimotor], 2, 1 / 1000, 1 / 2⟩,
    ⟨.diffusion, .numberOverLength,
      ![.limbic, .temporal, .occipital, .sensorimotor], 2, 1 / 1000, 1 / 2⟩,
    ⟨.shortestPathConvolution, .length,
      ![.temporal, .occipital, .sensorimotor, .limbic], 3, 50, 1 / 2⟩,
    ⟨.shortestPathConvolution, .numberOverLength,
      ![.limbic, .sensorimotor, .temporal, .occipital], 4, 150, 1 / 2⟩ ]

/-- Definitional equation for `table5SixROINonCumTrials`. -/
theorem table5SixROINonCumTrials_def :
    table5SixROINonCumTrials =
      [ ⟨.diffusion, .length,
          ![.limbic, .temporal, .occipital, .sensorimotor], 2, 1 / 1000, 1 / 2⟩,
        ⟨.diffusion, .numberOverLength,
          ![.limbic, .temporal, .occipital, .sensorimotor], 2, 1 / 1000, 1 / 2⟩,
        ⟨.shortestPathConvolution, .length,
          ![.temporal, .occipital, .sensorimotor, .limbic], 3, 50, 1 / 2⟩,
        ⟨.shortestPathConvolution, .numberOverLength,
          ![.limbic, .sensorimotor, .temporal, .occipital], 4, 150, 1 / 2⟩ ] := rfl

/-- Benchmark rows for the ten-ROI (`TFOLS`) non-cumulative operator trials. -/
def table6TenROINonCumTrials : List (OperatorTrial 5) :=
  [ ⟨.diffusion, .length,
      ![.frontal, .temporal, .occipital, .sensorimotor, .limbic], 4, 1 / 1000, 1 / 2⟩,
    ⟨.diffusion, .numberOverLength,
      ![.frontal, .temporal, .occipital, .limbic, .sensorimotor], 2, 1 / 1000, 1 / 2⟩,
    ⟨.shortestPathConvolution, .length,
      ![.frontal, .occipital, .limbic, .temporal, .sensorimotor], 4, 50, 1 / 2⟩,
    ⟨.shortestPathConvolution, .numberOverLength,
      ![.frontal, .sensorimotor, .temporal, .limbic, .occipital], 4, 150, 1 / 2⟩ ]

/-- Definitional equation for `table6TenROINonCumTrials`. -/
theorem table6TenROINonCumTrials_def :
    table6TenROINonCumTrials =
      [ ⟨.diffusion, .length,
          ![.frontal, .temporal, .occipital, .sensorimotor, .limbic], 4, 1 / 1000, 1 / 2⟩,
        ⟨.diffusion, .numberOverLength,
          ![.frontal, .temporal, .occipital, .limbic, .sensorimotor], 2, 1 / 1000, 1 / 2⟩,
        ⟨.shortestPathConvolution, .length,
          ![.frontal, .occipital, .limbic, .temporal, .sensorimotor], 4, 50, 1 / 2⟩,
        ⟨.shortestPathConvolution, .numberOverLength,
          ![.frontal, .sensorimotor, .temporal, .limbic, .occipital], 4, 150, 1 / 2⟩ ] := rfl

private lemma range_eq_of_forall_mem {k : ℕ} {p q : Fin k → BrainNetwork}
    (hpq : ∀ x : BrainNetwork, (∃ i : Fin k, p i = x) ↔ (∃ j : Fin k, q j = x)) :
    Set.range p = Set.range q :=
  Set.ext fun x ↦ by simpa only [Set.mem_range] using hpq x

/-- All 14 benchmark rows have injective predicted patterns covering the exact reference network
set, and their Hamming distances match the reported HD column verbatim. -/
theorem tables3To6_hammingDist_exact :
    (∀ t ∈ table3SixROITrials,
      hammingDist t.predicted refPatternTLOS = t.reportedHD ∧
        Function.Injective t.predicted ∧
        Set.range t.predicted = Set.range refPatternTLOS) ∧
    (∀ t ∈ table4TenROITrials,
      hammingDist t.predicted refPatternTFOLS = t.reportedHD ∧
        Function.Injective t.predicted ∧
        Set.range t.predicted = Set.range refPatternTFOLS) ∧
    (∀ t ∈ table5SixROINonCumTrials,
      hammingDist t.predicted refPatternTLOS = t.reportedHD ∧
        Function.Injective t.predicted ∧
        Set.range t.predicted = Set.range refPatternTLOS) ∧
    (∀ t ∈ table6TenROINonCumTrials,
      hammingDist t.predicted refPatternTFOLS = t.reportedHD ∧
        Function.Injective t.predicted ∧
        Set.range t.predicted = Set.range refPatternTFOLS) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [table3SixROITrials_def, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl | rfl) <;>
      exact ⟨by decide, by decide, range_eq_of_forall_mem (by decide)⟩
  · simp only [table4TenROITrials_def, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl | rfl) <;>
      exact ⟨by decide, by decide, range_eq_of_forall_mem (by decide)⟩
  · simp only [table5SixROINonCumTrials_def, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl | rfl | rfl) <;>
      exact ⟨by decide, by decide, range_eq_of_forall_mem (by decide)⟩
  · simp only [table6TenROINonCumTrials_def, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl | rfl | rfl) <;>
      exact ⟨by decide, by decide, range_eq_of_forall_mem (by decide)⟩

/-- Consequently, no model row across the comparative benchmark trials can ever attain Hamming
distance `1`. -/
theorem tables3To6_hammingDist_ne_one :
    (∀ t ∈ table3SixROITrials, hammingDist t.predicted refPatternTLOS ≠ 1) ∧
    (∀ t ∈ table4TenROITrials, hammingDist t.predicted refPatternTFOLS ≠ 1) ∧
    (∀ t ∈ table5SixROINonCumTrials, hammingDist t.predicted refPatternTLOS ≠ 1) ∧
    (∀ t ∈ table6TenROINonCumTrials, hammingDist t.predicted refPatternTFOLS ≠ 1) := by
  obtain ⟨h3, h4, h5, h6⟩ := tables3To6_hammingDist_exact
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨_, hinj, hr⟩ := h3 t ht
    exact hammingDist_ne_one_of_range_eq hinj hr
  · intro t ht
    obtain ⟨_, hinj, hr⟩ := h4 t ht
    exact hammingDist_ne_one_of_range_eq hinj hr
  · intro t ht
    obtain ⟨_, hinj, hr⟩ := h5 t ht
    exact hammingDist_ne_one_of_range_eq hinj hr
  · intro t ht
    obtain ⟨_, hinj, hr⟩ := h6 t ht
    exact hammingDist_ne_one_of_range_eq hinj hr

/-- Every representative parameter pair `(γ_3, C_w)` reported across the comparative benchmark
trials is strictly positive. -/
theorem tables3To6_pos_params :
    (∀ t ∈ table3SixROITrials, 0 < t.gamma3 ∧ 0 < t.cw) ∧
    (∀ t ∈ table4TenROITrials, 0 < t.gamma3 ∧ 0 < t.cw) ∧
    (∀ t ∈ table5SixROINonCumTrials, 0 < t.gamma3 ∧ 0 < t.cw) ∧
    (∀ t ∈ table6TenROINonCumTrials, 0 < t.gamma3 ∧ 0 < t.cw) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [table3SixROITrials_def, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl | rfl) <;> norm_num
  · simp only [table4TenROITrials_def, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl | rfl) <;> norm_num
  · simp only [table5SixROINonCumTrials_def, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl | rfl | rfl) <;> norm_num
  · simp only [table6TenROINonCumTrials_def, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl | rfl | rfl) <;> norm_num

/-- In the six-ROI cumulative-operator benchmark (`table3SixROITrials`), exactly two models
reproduce `TLOS` (`HD = 0`): diffusion on `G_C` and cumulative-kernel convolution on `G_{NL}`. -/
theorem table3_exact_matches :
    ∀ t ∈ table3SixROITrials,
      hammingDist t.predicted refPatternTLOS = 0 ↔
        (t.operator = .diffusion ∧ t.connectome = .cumulative) ∨
          (t.operator = .cumulativeConvolution ∧ t.connectome = .numberOverLength) := by
  simp only [table3SixROITrials_def, List.mem_cons, List.not_mem_nil, or_false]
  rintro t (rfl | rfl | rfl) <;> decide

/-- In the ten-ROI cumulative-operator benchmark (`table4TenROITrials`), cumulative-kernel
convolution on the length-weighted graph `G_L` is the unique model matching `TFOLS` (`HD = 0`). -/
theorem table4_unique_exact_match :
    (∃! t, t ∈ table4TenROITrials ∧ hammingDist t.predicted refPatternTFOLS = 0) ∧
    (∀ t ∈ table4TenROITrials,
      hammingDist t.predicted refPatternTFOLS = 0 ↔
        t.operator = .cumulativeConvolution ∧ t.connectome = .length) := by
  simp only [table4TenROITrials_def, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · refine ⟨⟨.cumulativeConvolution, .length,
        ![.temporal, .frontal, .occipital, .limbic, .sensorimotor], 0, 9 / 1000, 50⟩,
      ⟨by simp, by decide⟩, ?_⟩
    rintro t ⟨rfl | rfl | rfl, hhd⟩
    · exact absurd hhd (by decide)
    · rfl
    · exact absurd hhd (by decide)
  · rintro t (rfl | rfl | rfl) <;> decide

/-- All non-cumulative models in `table5SixROINonCumTrials` and `table6TenROINonCumTrials` fail
to reproduce either `TLOS` or `TFOLS`, incurring Hamming distance at least `2`. -/
theorem tables5And6_all_fail :
    (∀ t ∈ table5SixROINonCumTrials, 2 ≤ hammingDist t.predicted refPatternTLOS) ∧
    (∀ t ∈ table6TenROINonCumTrials, 2 ≤ hammingDist t.predicted refPatternTFOLS) := by
  refine ⟨?_, ?_⟩
  · simp only [table5SixROINonCumTrials_def, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl | rfl | rfl) <;> decide
  · simp only [table6TenROINonCumTrials_def, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl | rfl | rfl) <;> decide

/-- Complementarity across all comparative benchmark trials: no tested `(operator, connectome)` pair
achieves Hamming distance `0` on both the six-ROI (`TLOS`) and ten-ROI (`TFOLS`) benchmarks. -/
theorem testedOperators_complementarity (op : OperatorKind) (conn : ConnectomeChoice) :
    ¬ ((∃ t6 ∈ table3SixROITrials ++ table5SixROINonCumTrials,
          t6.operator = op ∧ t6.connectome = conn ∧
          hammingDist t6.predicted refPatternTLOS = 0) ∧
       (∃ t10 ∈ table4TenROITrials ++ table6TenROINonCumTrials,
          t10.operator = op ∧ t10.connectome = conn ∧
          hammingDist t10.predicted refPatternTFOLS = 0)) := by
  rintro ⟨⟨t6, ht6, rfl, rfl, hhd6⟩, ⟨t10, ht10, hop10, hconn10, hhd10⟩⟩
  have ht6_tab3 : t6 ∈ table3SixROITrials := by
    rcases List.mem_append.mp ht6 with h3 | h5
    · exact h3
    · exfalso
      have hfail := tables5And6_all_fail.1 t6 h5
      omega
  have ht10_tab4 : t10 ∈ table4TenROITrials := by
    rcases List.mem_append.mp ht10 with h4 | h6
    · exact h4
    · exfalso
      have hfail := tables5And6_all_fail.2 t10 h6
      omega
  have h6_pair := (table3_exact_matches t6 ht6_tab3).mp hhd6
  have h10_pair := (table4_unique_exact_match.2 t10 ht10_tab4).mp hhd10
  rw [← hop10, ← hconn10, h10_pair.1, h10_pair.2] at h6_pair
  rcases h6_pair with ⟨h1, _⟩ | ⟨_, h2⟩
  · cases h1
  · cases h2

end Papers.arxiv_2603_18755
