module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kunal Garg and Xi Yu, "Hybrid topology control: a dynamic leader-based distributed edge-addition
and deletion mechanism", arXiv:2603.13529v1 (submitted 2026-03-13, updated 2026-03-17),
https://arxiv.org/abs/2603.13529. Original paper copyright (c) 2026 Kunal Garg and Xi Yu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2603_13529.CentralNodeSelection
public import Papers.arxiv_2603_13529.PositionEstimation
public import Papers.arxiv_2603_13529.ProblemFormulation

/-!
# Cost Estimation, Risk/Confidence Scores, and Hybrid Topology Control Algorithm

This module formalizes Sections 4.3 ("Cost estimation") and 4.4 ("Decision-making" and
Algorithm 1, `\label{algo: main algo}`) of Kunal Garg and Xi Yu, *"Hybrid topology control: a
dynamic leader-based distributed edge-addition and deletion mechanism"*
(`IROS_main.tex`, lines 502–680):

1. **Estimated distance sets, risk score, and upper-bound edge cost (Section 4.3, lines 502–518)**:
   - `Papers.arxiv_2603_13529.estDistSet`: pairwise distance estimate set
     $D_{ij}^l(t) = \{\|p_1 - p_2\| \mid p_1 \in P_i^l(t),\, p_2 \in P_j^l(t)\}$ (eq. (8)).
   - `Papers.arxiv_2603_13529.edgeRiskScore`: 1D Lebesgue volume ratio
     $P_{ij}^>(\alpha) = \frac{|\{d \in D_{ij}^l(t) \mid \alpha R < d \le R\}|}
     {|\{d \in D_{ij}^l(t) \mid d \le R\}|}$ (eq. (9)), with nonnegativity, upper bound $1$,
     antitonicity in $\alpha$, $P_{ij}^>(0) = 1$, and $P_{ij}^>(1) = 0$.
   - `Papers.arxiv_2603_13529.estEdgeCost`: estimated upper-bound maintenance cost
     $c_{ij}^l(\rho_m, t) = c_{\max} R (1 - \rho_m) P_{ij}^>(\rho_m)$ (eq. (10)).
2. **Confidence score and Hybrid Topology Control Algorithm 1 (Section 4.4, lines 519–680)**:
   - `Papers.arxiv_2603_13529.newEdgeConfidence`: confidence score
     $P_{ij}^<[\rho_M] = \frac{|\{d \in D_{ij}^l(t) \mid d < \rho_m R\}|}{|D_{ij}^l(t)|}$
     (eq. (11)).
   - `Papers.arxiv_2603_13529.algoPartAStep` and `Papers.arxiv_2603_13529.algoPartA`: greedy
     sequential edge-deletion loop preserving spectral connectivity ($\lambda_2(L) > 0$),
     estimated cost budget $\le C - \delta$, and diameter bound $\le \tau_D$.
   - `Papers.arxiv_2603_13529.IsAlgoPartBCandidate` and
     `Papers.arxiv_2603_13529.hybridTopologyControl_solves_problem1`: candidate edge
     addition, confirmation-subset reconfiguration, Problem 1 feasibility guarantee, and central
     node re-election.

## Main declarations

- **Cost estimation (Section 4.3)**:
  - `Papers.arxiv_2603_13529.estDistSet`, `Papers.arxiv_2603_13529.estDistSet_def`,
    `Papers.arxiv_2603_13529.dist_mem_estDistSet`,
    `Papers.arxiv_2603_13529.nonneg_of_mem_estDistSet`,
    `Papers.arxiv_2603_13529.estDistSet_symm`
  - `Papers.arxiv_2603_13529.edgeRiskScore`, `Papers.arxiv_2603_13529.edgeRiskScore_def`,
    `Papers.arxiv_2603_13529.edgeRiskScore_nonneg`,
    `Papers.arxiv_2603_13529.edgeRiskScore_le_one`,
    `Papers.arxiv_2603_13529.edgeRiskScore_antitone`,
    `Papers.arxiv_2603_13529.edgeRiskScore_zero`,
    `Papers.arxiv_2603_13529.edgeRiskScore_one`
  - `Papers.arxiv_2603_13529.estEdgeCost`, `Papers.arxiv_2603_13529.estEdgeCost_def`,
    `Papers.arxiv_2603_13529.estEdgeCost_nonneg`,
    `Papers.arxiv_2603_13529.estEdgeCost_le_bound`,
    `Papers.arxiv_2603_13529.estEdgeCost_one`
- **Confidence score & Algorithm 1 (Section 4.4)**:
  - `Papers.arxiv_2603_13529.newEdgeConfidence`,
    `Papers.arxiv_2603_13529.newEdgeConfidence_def`,
    `Papers.arxiv_2603_13529.newEdgeConfidence_nonneg`,
    `Papers.arxiv_2603_13529.newEdgeConfidence_le_one`,
    `Papers.arxiv_2603_13529.newEdgeConfidence_mono`
  - `Papers.arxiv_2603_13529.totalEstCost`
  - `Papers.arxiv_2603_13529.algoPartAStep`, `Papers.arxiv_2603_13529.algoPartA`,
    `Papers.arxiv_2603_13529.algoPartA_invariant`,
    `Papers.arxiv_2603_13529.algoPartA_connected_and_laplacian_pos`
  - `Papers.arxiv_2603_13529.IsAlgoPartBCandidate`,
    `Papers.arxiv_2603_13529.hybridTopologyControl_connected_diam_center`,
    `Papers.arxiv_2603_13529.hybridTopologyControl_solves_problem1`
  - `Papers.arxiv_2603_13529.costAndDecision_witness`

## Source correspondence

Corresponds to `IROS_main.tex`, Sections 4.3–4.4 (lines 502–680):
- Lines 505–517 (`\label{eq: dist estimate ij}`, `\label{eq: prob edge delete}`,
  `\label{eq: max cost est}`): `estDistSet`, `edgeRiskScore`, `estEdgeCost`.
- Lines 523–527 (`\label{eq: prob new edge}`): `newEdgeConfidence`.
- Lines 551–680 (`\label{algo: main algo}`): `algoPartAStep`, `algoPartA`,
  `IsAlgoPartBCandidate`, `hybridTopologyControl_connected_diam_center`,
  `hybridTopologyControl_solves_problem1`.
-/

@[expose] public section

namespace Papers.arxiv_2603_13529

open SimpleGraph
open scoped ENNReal

/-! ### 1. Estimated Pairwise Distance Set, Risk Score, and Upper-Bound Cost (Section 4.3) -/

section CostEstimation

/-- Estimated pairwise distance set $D_{ij}^l(t) = \{\|p_1 - p_2\| \mid p_1 \in P_i,\,
p_2 \in P_j\}$ (eq. (8), lines 506–507). -/
def estDistSet (Pi Pj : Set (EuclideanSpace ℝ (Fin 3))) : Set ℝ :=
  {d : ℝ | ∃ p₁ ∈ Pi, ∃ p₂ ∈ Pj, d = Dist.dist p₁ p₂}

/-- Definitional unfolding of `estDistSet`. -/
theorem estDistSet_def (Pi Pj : Set (EuclideanSpace ℝ (Fin 3))) :
    estDistSet Pi Pj = {d : ℝ | ∃ p₁ ∈ Pi, ∃ p₂ ∈ Pj, d = Dist.dist p₁ p₂} :=
  rfl

/-- Soundness of `estDistSet`: true positions `p₁ ∈ Pi`, `p₂ ∈ Pj` realize
`Dist.dist p₁ p₂ ∈ estDistSet Pi Pj`. -/
theorem dist_mem_estDistSet {Pi Pj : Set (EuclideanSpace ℝ (Fin 3))}
    {p₁ p₂ : EuclideanSpace ℝ (Fin 3)} (hp₁ : p₁ ∈ Pi) (hp₂ : p₂ ∈ Pj) :
    Dist.dist p₁ p₂ ∈ estDistSet Pi Pj :=
  ⟨p₁, hp₁, p₂, hp₂, rfl⟩

/-- Every element of `estDistSet Pi Pj` is nonnegative. -/
theorem nonneg_of_mem_estDistSet {Pi Pj : Set (EuclideanSpace ℝ (Fin 3))} {d : ℝ}
    (hd : d ∈ estDistSet Pi Pj) : 0 ≤ d := by
  rcases hd with ⟨p₁, _, p₂, _, rfl⟩
  exact dist_nonneg

/-- Symmetry of `estDistSet` in the two uncertainty regions. -/
theorem estDistSet_symm (Pi Pj : Set (EuclideanSpace ℝ (Fin 3))) :
    estDistSet Pi Pj = estDistSet Pj Pi := by
  ext d
  simp only [estDistSet_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    exact ⟨p₂, hp₂, p₁, hp₁, _root_.dist_comm p₁ p₂⟩
  · rintro ⟨p₂, hp₂, p₁, hp₁, rfl⟩
    exact ⟨p₁, hp₁, p₂, hp₂, _root_.dist_comm p₂ p₁⟩

/-- Edge risk score $P_{ij}^>(\alpha) = \frac{|\{d \in D \mid \alpha R < d \le R\}|}
{|\{d \in D \mid d \le R\}|}$ using 1D Lebesgue volume on $\mathbb{R}$ (eq. (9), line 511). -/
noncomputable def edgeRiskScore (D : Set ℝ) (R α : ℝ) : ℝ :=
  (MeasureTheory.volume {d ∈ D | α * R < d ∧ d ≤ R}).toReal /
    (MeasureTheory.volume {d ∈ D | d ≤ R}).toReal

/-- Definitional unfolding of `edgeRiskScore`. -/
theorem edgeRiskScore_def (D : Set ℝ) (R α : ℝ) :
    edgeRiskScore D R α =
      (MeasureTheory.volume {d ∈ D | α * R < d ∧ d ≤ R}).toReal /
        (MeasureTheory.volume {d ∈ D | d ≤ R}).toReal :=
  rfl

/-- `edgeRiskScore D R α` is always nonnegative. -/
theorem edgeRiskScore_nonneg (D : Set ℝ) (R α : ℝ) : 0 ≤ edgeRiskScore D R α :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- When `{d ∈ D | d ≤ R}` has finite 1D Lebesgue volume, `edgeRiskScore D R α ≤ 1`. -/
theorem edgeRiskScore_le_one {D : Set ℝ} {R : ℝ} (α : ℝ)
    (hfin : MeasureTheory.volume {d ∈ D | d ≤ R} ≠ ⊤) :
    edgeRiskScore D R α ≤ 1 := by
  rw [edgeRiskScore_def]
  have hsub : {d ∈ D | α * R < d ∧ d ≤ R} ⊆ {d ∈ D | d ≤ R} := fun _ hd ↦ ⟨hd.1, hd.2.2⟩
  have hle : (MeasureTheory.volume {d ∈ D | α * R < d ∧ d ≤ R}).toReal ≤
      (MeasureTheory.volume {d ∈ D | d ≤ R}).toReal :=
    ENNReal.toReal_mono hfin (MeasureTheory.measure_mono hsub)
  exact div_le_one_of_le₀ hle ENNReal.toReal_nonneg

/-- Antitonicity of `edgeRiskScore D R` in the threshold parameter $\alpha$ for $0 \le R$:
$\alpha_1 \le \alpha_2 \implies P_{ij}^>(\alpha_2) \le P_{ij}^>(\alpha_1)$. -/
theorem edgeRiskScore_antitone {D : Set ℝ} {R α₁ α₂ : ℝ} (hR : 0 ≤ R) (h12 : α₁ ≤ α₂)
    (hfin : MeasureTheory.volume {d ∈ D | d ≤ R} ≠ ⊤) :
    edgeRiskScore D R α₂ ≤ edgeRiskScore D R α₁ := by
  rw [edgeRiskScore_def, edgeRiskScore_def]
  have hsub : {d ∈ D | α₂ * R < d ∧ d ≤ R} ⊆ {d ∈ D | α₁ * R < d ∧ d ≤ R} := by
    intro d hd
    have hmul : α₁ * R ≤ α₂ * R := mul_le_mul_of_nonneg_right h12 hR
    exact ⟨hd.1, hmul.trans_lt hd.2.1, hd.2.2⟩
  have hsub1 : {d ∈ D | α₁ * R < d ∧ d ≤ R} ⊆ {d ∈ D | d ≤ R} := fun _ hd ↦ ⟨hd.1, hd.2.2⟩
  have hle : (MeasureTheory.volume {d ∈ D | α₂ * R < d ∧ d ≤ R}).toReal ≤
      (MeasureTheory.volume {d ∈ D | α₁ * R < d ∧ d ≤ R}).toReal :=
    ENNReal.toReal_mono (MeasureTheory.measure_ne_top_of_subset hsub1 hfin)
      (MeasureTheory.measure_mono hsub)
  exact div_le_div_of_nonneg_right hle ENNReal.toReal_nonneg

/-- At $\alpha = 0$, `edgeRiskScore D R 0 = 1` whenever $D \subseteq [0, \infty)$ and
`{d ∈ D | d ≤ R}` has positive finite 1D Lebesgue volume. -/
theorem edgeRiskScore_zero {D : Set ℝ} {R : ℝ} (hD_nonneg : ∀ d ∈ D, 0 ≤ d)
    (hpos : MeasureTheory.volume {d ∈ D | d ≤ R} ≠ 0)
    (hfin : MeasureTheory.volume {d ∈ D | d ≤ R} ≠ ⊤) :
    edgeRiskScore D R 0 = 1 := by
  rw [edgeRiskScore_def]
  have hset : {d ∈ D | 0 * R < d ∧ d ≤ R} = {d ∈ D | d ≤ R} \ {0} := by
    ext d
    simp only [zero_mul, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hdD, hgt, hle⟩
      exact ⟨⟨hdD, hle⟩, hgt.ne'⟩
    · rintro ⟨⟨hdD, hle⟩, hne⟩
      exact ⟨hdD, lt_of_le_of_ne (hD_nonneg d hdD) (Ne.symm hne), hle⟩
  have hvol : MeasureTheory.volume {d ∈ D | 0 * R < d ∧ d ≤ R} =
      MeasureTheory.volume {d ∈ D | d ≤ R} := by
    rw [hset]
    exact MeasureTheory.measure_sdiff_null (MeasureTheory.measure_singleton (0 : ℝ))
  rw [hvol]
  have hden_pos : 0 < (MeasureTheory.volume {d ∈ D | d ≤ R}).toReal :=
    ENNReal.toReal_pos hpos hfin
  exact div_self hden_pos.ne'

/-- At $\alpha = 1$, `edgeRiskScore D R 1 = 0`. -/
@[simp]
theorem edgeRiskScore_one (D : Set ℝ) (R : ℝ) : edgeRiskScore D R 1 = 0 := by
  have hemp : {d ∈ D | 1 * R < d ∧ d ≤ R} = ∅ := by
    ext d
    simp only [one_mul, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hgt
    exact not_le.mpr hgt
  rw [edgeRiskScore_def, hemp]
  simp

/-- Estimated upper-bound edge maintenance cost
$c_{ij}^l(\rho_m, t) = c_{\max} R (1 - \rho_m) P_{ij}^>(\rho_m)$ (eq. (10), line 515). -/
noncomputable def estEdgeCost (D : Set ℝ) (R ρₘ cMax : ℝ) : ℝ :=
  cMax * R * (1 - ρₘ) * edgeRiskScore D R ρₘ

/-- Definitional unfolding of `estEdgeCost`. -/
theorem estEdgeCost_def (D : Set ℝ) (R ρₘ cMax : ℝ) :
    estEdgeCost D R ρₘ cMax = cMax * R * (1 - ρₘ) * edgeRiskScore D R ρₘ :=
  rfl

/-- `estEdgeCost` is nonnegative when $0 \le c_{\max}$, $0 \le R$, and $\rho_m \le 1$. -/
theorem estEdgeCost_nonneg (D : Set ℝ) {R ρₘ cMax : ℝ}
    (hcMax : 0 ≤ cMax) (hR : 0 ≤ R) (hρₘ : ρₘ ≤ 1) :
    0 ≤ estEdgeCost D R ρₘ cMax := by
  rw [estEdgeCost_def]
  have h1 : 0 ≤ cMax * R * (1 - ρₘ) := by
    have : 0 ≤ 1 - ρₘ := by linarith
    positivity
  exact mul_nonneg h1 (edgeRiskScore_nonneg D R ρₘ)

/-- Worst-case upper bound `estEdgeCost D R ρₘ cMax ≤ cMax * R * (1 - ρₘ)`. -/
theorem estEdgeCost_le_bound {D : Set ℝ} {R ρₘ cMax : ℝ}
    (hcMax : 0 ≤ cMax) (hR : 0 ≤ R) (hρₘ : ρₘ ≤ 1)
    (hfin : MeasureTheory.volume {d ∈ D | d ≤ R} ≠ ⊤) :
    estEdgeCost D R ρₘ cMax ≤ cMax * R * (1 - ρₘ) := by
  rw [estEdgeCost_def]
  have h1 : 0 ≤ cMax * R * (1 - ρₘ) := by
    have : 0 ≤ 1 - ρₘ := by linarith
    positivity
  calc cMax * R * (1 - ρₘ) * edgeRiskScore D R ρₘ
      ≤ cMax * R * (1 - ρₘ) * 1 := mul_le_mul_of_nonneg_left (edgeRiskScore_le_one ρₘ hfin) h1
    _ = cMax * R * (1 - ρₘ) := mul_one _

/-- At $\rho_m = 1$, `estEdgeCost D R 1 cMax = 0`. -/
@[simp]
theorem estEdgeCost_one (D : Set ℝ) (R cMax : ℝ) : estEdgeCost D R 1 cMax = 0 := by
  simp [estEdgeCost_def]

end CostEstimation

/-! ### 2. New-Edge Confidence Score and Hybrid Topology Control Algorithm (Section 4.4) -/

section DecisionMaking

/-- Confidence score for new edge formation
$P_{ij}^<[\rho_M] = \frac{|\{d \in D \mid d < \rho_m R\}|}{|D|}$ (eq. (11), line 526). -/
noncomputable def newEdgeConfidence (D : Set ℝ) (R ρₘ : ℝ) : ℝ :=
  (MeasureTheory.volume {d ∈ D | d < ρₘ * R}).toReal / (MeasureTheory.volume D).toReal

/-- Definitional unfolding of `newEdgeConfidence`. -/
theorem newEdgeConfidence_def (D : Set ℝ) (R ρₘ : ℝ) :
    newEdgeConfidence D R ρₘ =
      (MeasureTheory.volume {d ∈ D | d < ρₘ * R}).toReal / (MeasureTheory.volume D).toReal :=
  rfl

/-- `newEdgeConfidence D R ρₘ` is nonnegative. -/
theorem newEdgeConfidence_nonneg (D : Set ℝ) (R ρₘ : ℝ) : 0 ≤ newEdgeConfidence D R ρₘ :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- When `D` has finite 1D Lebesgue volume, `newEdgeConfidence D R ρₘ ≤ 1`. -/
theorem newEdgeConfidence_le_one {D : Set ℝ} (R ρₘ : ℝ) (hfin : MeasureTheory.volume D ≠ ⊤) :
    newEdgeConfidence D R ρₘ ≤ 1 := by
  rw [newEdgeConfidence_def]
  have hsub : {d ∈ D | d < ρₘ * R} ⊆ D := fun _ hd ↦ hd.1
  have hle : (MeasureTheory.volume {d ∈ D | d < ρₘ * R}).toReal ≤
      (MeasureTheory.volume D).toReal :=
    ENNReal.toReal_mono hfin (MeasureTheory.measure_mono hsub)
  exact div_le_one_of_le₀ hle ENNReal.toReal_nonneg

/-- Monotonicity of `newEdgeConfidence D R` in the threshold parameter for $0 \le R$. -/
theorem newEdgeConfidence_mono {D : Set ℝ} {R ρ₁ ρ₂ : ℝ} (hR : 0 ≤ R) (h12 : ρ₁ ≤ ρ₂)
    (hfin : MeasureTheory.volume D ≠ ⊤) :
    newEdgeConfidence D R ρ₁ ≤ newEdgeConfidence D R ρ₂ := by
  rw [newEdgeConfidence_def, newEdgeConfidence_def]
  have hsub : {d ∈ D | d < ρ₁ * R} ⊆ {d ∈ D | d < ρ₂ * R} := fun d hd ↦
    ⟨hd.1, hd.2.trans_le (mul_le_mul_of_nonneg_right h12 hR)⟩
  have hle : (MeasureTheory.volume {d ∈ D | d < ρ₁ * R}).toReal ≤
      (MeasureTheory.volume {d ∈ D | d < ρ₂ * R}).toReal :=
    ENNReal.toReal_mono (MeasureTheory.measure_ne_top_of_subset (fun _ hd ↦ hd.1) hfin)
      (MeasureTheory.measure_mono hsub)
  exact div_le_div_of_nonneg_right hle ENNReal.toReal_nonneg

/-- Total estimated maintenance cost $\sum_{(i, j) \in E(H)} c_{ij}^v$ of a graph `H`. -/
noncomputable def totalEstCost {V : Type*} [Fintype V] (H : SimpleGraph V)
    (cEst : V → V → ℝ) : ℝ := by
  classical
  exact ∑ i : V, ∑ j : V, if H.Adj i j then cEst i j else 0

/-- Single greedy candidate evaluation step in Part A of Algorithm 1 (`\label{algo: main algo}`,
lines 584–604): given current edge-deletion set `E_d`, tests candidate pair `(i, j)` against
`s(i, j) ∈ G.edgeSet \ E_d`, risk-cost threshold `cEst i j ≥ cBar`, single-edge removal
connectivity `0 < (G.deleteEdges {s(i, j)}).ascLapEigenvalue ⟨1, _⟩`, total estimated cost
`≤ C - delta`, and diameter bound `≤ τD`. -/
noncomputable def algoPartAStep {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (cEst : V → V → ℝ) (cBar C delta : ℝ) (τD : ℕ∞)
    (E_d : Set (Sym2 V)) (pair : V × V) : Set (Sym2 V) := by
  classical
  let e : Sym2 V := s(pair.1, pair.2)
  let E_d' : Set (Sym2 V) := insert e E_d
  let Ghat : SimpleGraph V := G.deleteEdges E_d'
  exact if e ∈ G.edgeSet ∧ e ∉ E_d ∧
      cBar ≤ cEst pair.1 pair.2 ∧
      0 < (G.deleteEdges {e}).ascLapEigenvalue ⟨1, Fintype.one_lt_card⟩ ∧
      totalEstCost Ghat cEst ≤ C - delta ∧
      Ghat.ediam ≤ τD then E_d' else E_d

/-- Greedy edge-deletion loop (Part A of Algorithm 1, lines 568–606) folding `algoPartAStep`
over a candidate pair list `pairs : List (V × V)` starting from `∅`. -/
noncomputable def algoPartA {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (cEst : V → V → ℝ) (cBar C delta : ℝ) (τD : ℕ∞)
    (pairs : List (V × V)) : Set (Sym2 V) :=
  pairs.foldl (algoPartAStep G cEst cBar C delta τD) ∅

private lemma algoPartAStep_invariant {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (cEst : V → V → ℝ) (cBar C delta : ℝ) (τD : ℕ∞)
    {E_d : Set (Sym2 V)} (pair : V × V)
    (hsub : E_d ⊆ G.edgeSet)
    (hcost : totalEstCost (G.deleteEdges E_d) cEst ≤ C - delta)
    (hdiam : (G.deleteEdges E_d).ediam ≤ τD) :
    let E_next := algoPartAStep G cEst cBar C delta τD E_d pair
    E_next ⊆ G.edgeSet ∧
      totalEstCost (G.deleteEdges E_next) cEst ≤ C - delta ∧
      (G.deleteEdges E_next).ediam ≤ τD := by
  dsimp only [algoPartAStep]
  split_ifs with hcond
  · rcases hcond with ⟨he_mem, -, -, -, hcost', hdiam'⟩
    exact ⟨Set.insert_subset he_mem hsub, hcost', hdiam'⟩
  · exact ⟨hsub, hcost, hdiam⟩

/-- **Invariant of Algorithm 1 Part A**: if the initial graph `G` satisfies the estimated cost
budget `totalEstCost G cEst ≤ C - delta` and diameter bound `G.ediam ≤ τD`, then the deleted edge
set `E_d := algoPartA G cEst cBar C delta τD pairs` satisfies `E_d ⊆ G.edgeSet`,
`totalEstCost (G.deleteEdges E_d) cEst ≤ C - delta`, and `(G.deleteEdges E_d).ediam ≤ τD`. -/
theorem algoPartA_invariant {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (cEst : V → V → ℝ) (cBar C delta : ℝ) (τD : ℕ∞)
    (pairs : List (V × V))
    (hcost0 : totalEstCost G cEst ≤ C - delta)
    (hdiam0 : G.ediam ≤ τD) :
    let E_d := algoPartA G cEst cBar C delta τD pairs
    E_d ⊆ G.edgeSet ∧
      totalEstCost (G.deleteEdges E_d) cEst ≤ C - delta ∧
      (G.deleteEdges E_d).ediam ≤ τD := by
  have hbase : (∅ : Set (Sym2 V)) ⊆ G.edgeSet ∧
      totalEstCost (G.deleteEdges (∅ : Set (Sym2 V))) cEst ≤ C - delta ∧
      (G.deleteEdges (∅ : Set (Sym2 V))).ediam ≤ τD := by
    refine ⟨Set.empty_subset _, ?_, by simpa using hdiam0⟩
    simpa [deleteEdges_empty] using hcost0
  suffices hfold : ∀ (l : List (V × V)) (acc : Set (Sym2 V)),
      (acc ⊆ G.edgeSet ∧
        totalEstCost (G.deleteEdges acc) cEst ≤ C - delta ∧
        (G.deleteEdges acc).ediam ≤ τD) →
      let res := l.foldl (algoPartAStep G cEst cBar C delta τD) acc
      res ⊆ G.edgeSet ∧
        totalEstCost (G.deleteEdges res) cEst ≤ C - delta ∧
        (G.deleteEdges res).ediam ≤ τD from
    hfold pairs ∅ hbase
  intro l
  induction l with
  | nil => intro acc hacc; exact hacc
  | cons hd tl ih =>
      intro acc hacc
      exact ih _ (algoPartAStep_invariant G cEst cBar C delta τD hd hacc.1 hacc.2.1 hacc.2.2)

/-- Under finite diameter bound `τD ≠ ⊤`, the pruned graph `G.deleteEdges E_d` produced by
Algorithm 1 Part A is guaranteed to be connected with positive algebraic connectivity
`0 < (G.deleteEdges E_d).ascLapEigenvalue ⟨1, _⟩`. -/
theorem algoPartA_connected_and_laplacian_pos {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (cEst : V → V → ℝ) (cBar C delta : ℝ) {τD : ℕ∞}
    (hτ : τD ≠ ⊤) (pairs : List (V × V))
    (hcost0 : totalEstCost G cEst ≤ C - delta)
    (hdiam0 : G.ediam ≤ τD) :
    let E_d := algoPartA G cEst cBar C delta τD pairs
    (G.deleteEdges E_d).Connected ∧
      0 < (G.deleteEdges E_d).ascLapEigenvalue ⟨1, Fintype.one_lt_card⟩ := by
  intro E_d
  obtain ⟨-, -, hdiam⟩ := algoPartA_invariant G cEst cBar C delta τD pairs hcost0 hdiam0
  have hed_ne_top : (G.deleteEdges E_d).ediam ≠ ⊤ := ne_top_of_le_ne_top hτ hdiam
  have hconn : (G.deleteEdges E_d).Connected :=
    (G.deleteEdges E_d).connected_iff_ediam_ne_top.mpr hed_ne_top
  exact ⟨hconn, (ascLapEigenvalue_one_pos_iff_connected _).mpr hconn⟩

/-- Candidate new-edge predicate in Part B of Algorithm 1 (lines 625–641): non-edge `e ∉ G.edgeSet`,
loop-free `e ∉ Sym2.diagSet`, and confidence score at least `1 - p`. -/
def IsAlgoPartBCandidate {V : Type*} (G : SimpleGraph V) (conf : V → V → ℝ) (p : ℝ)
    (e : Sym2 V) : Prop :=
  e ∉ G.edgeSet ∧ e ∉ Sym2.diagSet ∧ ∀ i j : V, s(i, j) = e → 1 - p ≤ conf i j

/-- **Algorithm 1 structural guarantee (Parts A, B, and C)**: for any confirmed subset
`E_f_hat ⊆ {e | IsAlgoPartBCandidate G conf p e}`, the reconfigured graph
`G' = reconfigGraph G E_d E_f_hat` is connected (`0 < λ₂(L(G'))`), satisfies `G'.ediam ≤ τD`, and
possesses a re-elected central node `v' ∈ G'.center` minimizing eccentricity. -/
theorem hybridTopologyControl_connected_diam_center {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (cEst conf : V → V → ℝ) (cBar C delta p : ℝ)
    {τD : ℕ∞} (hτ : τD ≠ ⊤) (pairs : List (V × V))
    (hcost0 : totalEstCost G cEst ≤ C - delta)
    (hdiam0 : G.ediam ≤ τD)
    {E_f_hat : Set (Sym2 V)} (hEf : ∀ e ∈ E_f_hat, IsAlgoPartBCandidate G conf p e) :
    let E_d := algoPartA G cEst cBar C delta τD pairs
    let G' := reconfigGraph G E_d E_f_hat
    E_d ⊆ G.edgeSet ∧
      Disjoint E_f_hat G.edgeSet ∧
      Disjoint E_f_hat Sym2.diagSet ∧
      G'.Connected ∧
      0 < G'.ascLapEigenvalue ⟨1, Fintype.one_lt_card⟩ ∧
      G'.ediam ≤ τD ∧
      ∃ v' ∈ G'.center, ∀ w : V, (G'.eccent v').toNat ≤ (G'.eccent w).toNat := by
  intro E_d G'
  obtain ⟨hEd_sub, -, hdiam_del⟩ :=
    algoPartA_invariant G cEst cBar C delta τD pairs hcost0 hdiam0
  obtain ⟨hconn_del, -⟩ :=
    algoPartA_connected_and_laplacian_pos G cEst cBar C delta hτ pairs hcost0 hdiam0
  have hle_G' : G.deleteEdges E_d ≤ G' := le_sup_left
  have hconn_G' : G'.Connected := hconn_del.mono hle_G'
  have hdiam_G' : G'.ediam ≤ τD := (ediam_anti hle_G').trans hdiam_del
  have hdisj_edge : Disjoint E_f_hat G.edgeSet :=
    Set.disjoint_left.mpr fun e he hG ↦ (hEf e he).1 hG
  have hdisj_diag : Disjoint E_f_hat Sym2.diagSet :=
    Set.disjoint_left.mpr fun e he hdiag ↦ (hEf e he).2.1 hdiag
  exact ⟨hEd_sub, hdisj_edge, hdisj_diag, hconn_G',
    (ascLapEigenvalue_one_pos_iff_connected G').mpr hconn_G', hdiam_G',
    exists_reconfig_centralNode hconn_G'⟩

/-- **End-to-end Problem 1 feasibility of Algorithm 1**: when `0 ≤ delta`, `cEst` upper-bounds
the true edge maintenance cost on `G.deleteEdges E_d`, and every confirmed new edge in `E_f_hat`
lies within zero-cost distance `≤ ρₘ * R`, Algorithm 1 produces a Problem 1 feasible
reconfiguration `IsProblem1FeasibleAt G pos R ρₘ cMax C τD E_d E_f_hat`. -/
theorem hybridTopologyControl_solves_problem1 {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V)
    (pos : V → EuclideanSpace ℝ (Fin 3)) (R ρₘ cMax : ℝ)
    (cEst conf : V → V → ℝ) (cBar C delta p : ℝ)
    {τD : ℕ∞} (hτ : τD ≠ ⊤) (hdelta : 0 ≤ delta)
    (pairs : List (V × V))
    (hcost0 : totalEstCost G cEst ≤ C - delta)
    (hdiam0 : G.ediam ≤ τD)
    {E_f_hat : Set (Sym2 V)} (hEf : ∀ e ∈ E_f_hat, IsAlgoPartBCandidate G conf p e)
    (hcEst_nonneg : ∀ i j : V, 0 ≤ cEst i j)
    (hcEst_upper : let E_d := algoPartA G cEst cBar C delta τD pairs
      ∀ [DecidableRel (G.deleteEdges E_d).Adj], ∀ i j : V,
        edgeCost (G.deleteEdges E_d) pos R ρₘ cMax i j ≤ ENNReal.ofReal (cEst i j))
    (hEf_zero_cost : ∀ i j : V, s(i, j) ∈ E_f_hat → Dist.dist (pos i) (pos j) ≤ ρₘ * R) :
    let E_d := algoPartA G cEst cBar C delta τD pairs
    IsProblem1FeasibleAt G pos R ρₘ cMax C τD E_d E_f_hat := by
  classical
  intro E_d
  obtain ⟨hEd_sub, hdisj_edge, hdisj_diag, hconn_G', -, hdiam_G', -⟩ :=
    hybridTopologyControl_connected_diam_center G cEst conf cBar C delta p hτ pairs hcost0
      hdiam0 hEf
  obtain ⟨-, hcost_del, -⟩ :=
    algoPartA_invariant G cEst cBar C delta τD pairs hcost0 hdiam0
  refine ⟨hEd_sub, hdisj_edge, hdisj_diag, hconn_G', ?_, hdiam_G'⟩
  have hpointwise : ∀ i j : V,
      edgeCost (reconfigGraph G E_d E_f_hat) pos R ρₘ cMax i j ≤
        ENNReal.ofReal (if (G.deleteEdges E_d).Adj i j then cEst i j else 0) := by
    intro i j
    by_cases hadj_del : (G.deleteEdges E_d).Adj i j
    · simp only [hadj_del, ↓reduceIte]
      have hadj_G' : (reconfigGraph G E_d E_f_hat).Adj i j := Or.inl hadj_del
      have heq_cost : edgeCost (reconfigGraph G E_d E_f_hat) pos R ρₘ cMax i j =
          edgeCost (G.deleteEdges E_d) pos R ρₘ cMax i j := by
        simp only [edgeCost_def, hadj_G', hadj_del, ↓reduceIte]
      rw [heq_cost]
      exact hcEst_upper i j
    · simp only [hadj_del, ↓reduceIte, ENNReal.ofReal_zero]
      by_cases hadj_G' : (reconfigGraph G E_d E_f_hat).Adj i j
      · rcases (reconfigGraph_adj G E_d E_f_hat i j).mp hadj_G' with h1 | ⟨hef, -⟩
        · exact absurd (deleteEdges_adj.mpr h1) hadj_del
        · rw [edgeCost_of_le_mul _ pos cMax (hEf_zero_cost i j hef)]
      · rw [edgeCost_of_not_adj pos R ρₘ cMax hadj_G']
  calc ∑ i : V, ∑ j : V, edgeCost (reconfigGraph G E_d E_f_hat) pos R ρₘ cMax i j
      ≤ ∑ i : V, ∑ j : V,
          ENNReal.ofReal (if (G.deleteEdges E_d).Adj i j then cEst i j else 0) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpointwise i j
    _ = ENNReal.ofReal (totalEstCost (G.deleteEdges E_d) cEst) := by
        rw [totalEstCost, ENNReal.ofReal_sum_of_nonneg]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ENNReal.ofReal_sum_of_nonneg]
          · exact Finset.sum_congr rfl fun j _ ↦ by congr 1; split_ifs <;> rfl
          · intro j _
            split_ifs
            · exact hcEst_nonneg i j
            · exact le_rfl
        · intro i _
          refine Finset.sum_nonneg fun j _ ↦ ?_
          split_ifs
          · exact hcEst_nonneg i j
          · exact le_rfl
    _ ≤ ENNReal.ofReal (C - delta) := ENNReal.ofReal_le_ofReal hcost_del
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (by linarith)

/-- Concrete non-degenerate witness evaluating `edgeRiskScore`, `estEdgeCost`, and
`newEdgeConfidence` on the interval $D = [0, 1]$ with $R = 1$, $\rho_m = 1/2$, and $c_{\max} = 2$:
$P^>(1/2) = 1/2$, $c_{\mathrm{est}} = 1/2$, and $P^<[1/2] = 1/2$. -/
theorem costAndDecision_witness :
    let D : Set ℝ := Set.Icc 0 1
    edgeRiskScore D 1 (1 / 2) = 1 / 2 ∧
      estEdgeCost D 1 (1 / 2) 2 = 1 / 2 ∧
      newEdgeConfidence D 1 (1 / 2) = 1 / 2 := by
  intro D
  have hD_sub : {d ∈ D | d ≤ 1} = Set.Icc (0 : ℝ) 1 := by
    ext d
    simp only [D, Set.mem_ofPred_eq, Set.mem_Icc, and_iff_left_iff_imp, and_imp]
    intro _ hle
    exact hle
  have hnum_risk : {d ∈ D | (1 / 2 : ℝ) * 1 < d ∧ d ≤ 1} = Set.Ioc (1 / 2 : ℝ) 1 := by
    ext d
    simp only [D, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨_, h1⟩, hgt, _⟩; exact ⟨by linarith, h1⟩
    · rintro ⟨hgt, h1⟩; exact ⟨⟨by linarith, h1⟩, by linarith, h1⟩
  have hnum_conf : {d ∈ D | d < (1 / 2 : ℝ) * 1} = Set.Ico (0 : ℝ) (1 / 2) := by
    ext d
    simp only [D, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨⟨h0, _⟩, hlt⟩; exact ⟨h0, by linarith⟩
    · rintro ⟨h0, hlt⟩; exact ⟨⟨h0, by linarith⟩, by linarith⟩
  have hr : edgeRiskScore D 1 (1 / 2) = 1 / 2 := by
    rw [edgeRiskScore_def, hD_sub, hnum_risk, Real.volume_Icc, Real.volume_Ioc]
    norm_num
  have hc : estEdgeCost D 1 (1 / 2) 2 = 1 / 2 := by
    rw [estEdgeCost_def, hr]
    norm_num
  have hconf : newEdgeConfidence D 1 (1 / 2) = 1 / 2 := by
    rw [newEdgeConfidence_def]
    have hD_eq : D = Set.Icc (0 : ℝ) 1 := rfl
    rw [hnum_conf, hD_eq, Real.volume_Ico, Real.volume_Icc]
    norm_num
  exact ⟨hr, hc, hconf⟩

end DecisionMaking

end Papers.arxiv_2603_13529
