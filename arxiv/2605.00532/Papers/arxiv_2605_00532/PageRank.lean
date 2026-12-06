module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lorenzo Gregoris,
   Nelly Litvak, "Linking PageRank, Time Reversal, and Policy Evaluation", arXiv:2605.00532,
   https://arxiv.org/abs/2605.00532. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00532.TimeReversal
public import TauCeti.Probability.Distributions.Geometric.Basic

import Mathlib.Topology.Instances.Matrix

/-!
# PageRank, Neumann Series, Pathwise Stopping Law, and Undamped Limit

Formalization of Section 2.3 and the geometric-stopping pathwise PageRank representation from
Konstantin Avrachenkov, Lorenzo Gregoris, and Nelly Litvak, *Linking PageRank, Time Reversal, and
Policy Evaluation* (`arXiv:2605.00532v2`, `conference_final.tex`).

## Main declarations

- **Section 2.3 — PageRank (Equation (5))**:
  - `Papers.«arxiv-2605.00532».IsPageRankVector`,
    `Papers.«arxiv-2605.00532».isPageRankVector_def`,
    `Papers.«arxiv-2605.00532».isPageRankVector_iff`,
    `Papers.«arxiv-2605.00532».isPageRankVector_iff_isDampedStationary`: PageRank fixed-point
    equation `w = c • (w ᵥ* P) + (1 - c) • u`.
  - `Papers.«arxiv-2605.00532».pageRankVector`,
    `Papers.«arxiv-2605.00532».pageRankVector_def`,
    `Papers.«arxiv-2605.00532».isUnit_one_sub_smul_transpose_of_mem_rowStochastic`,
    `Papers.«arxiv-2605.00532».isUnit_one_sub_smul_of_mem_rowStochastic`,
    `Papers.«arxiv-2605.00532».isPageRankVector_iff_eq_pageRankVector`,
    `Papers.«arxiv-2605.00532».isPageRankVector_pageRankVector`,
    `Papers.«arxiv-2605.00532».existsUnique_isPageRankVector`,
    `Papers.«arxiv-2605.00532».isProbVec_pageRankVector`,
    `Papers.«arxiv-2605.00532».pageRankVector_eq_vecMul_inv`: damped resolvent invertibility,
    existence and uniqueness, and probability preservation.
  - `Papers.«arxiv-2605.00532».hasSum_inv_one_sub_smul_mulVec`,
    `Papers.«arxiv-2605.00532».hasSum_vecMul_inv_one_sub_smul`,
    `Papers.«arxiv-2605.00532».hasSum_pageRankVector`,
    `Papers.«arxiv-2605.00532».tendsto_pageRankVector_nhdsWithin_Iio_one`: convergent Neumann series
    and the `c → 1⁻` limit to `stationaryDist P`.
- **Restart distributions and pathwise geometric stopping**:
  - `Papers.«arxiv-2605.00532».rewardRestartVec`,
    `Papers.«arxiv-2605.00532».rewardRestartVec_def`,
    `Papers.«arxiv-2605.00532».rewardRestartVec_apply`,
    `Papers.«arxiv-2605.00532».isProbVec_rewardRestartVec`,
    `Papers.«arxiv-2605.00532».probVecPMF`: normalized restart distribution induced by a reward
    vector and positive weight vector, and `PMF` bridge for probability vectors.
  - `Papers.«arxiv-2605.00532».markovChainLaw_setOf_eval_eq_real`,
    `Papers.«arxiv-2605.00532».pageRankVector_eq_tsum_geometricMeasure`: pathwise Markov-chain
    and geometric-stopping representation `w(s) = ∑' t, P(J = t) * P_u(X_t = s)`.
- **Concrete `Fin 3` witness**:
  - `Papers.«arxiv-2605.00532».pageRankVector_cycleThreeBiasMatrix`: explicit PageRank
    calculation on `cycleThreeBiasMatrix`.

## Source correspondence

- `conference_final.tex`:
  - Section 2.3 (Equation (5)): `IsPageRankVector`, `pageRankVector`, resolvent inverse,
    Neumann series, and the `c → 1⁻` limit to `stationaryDist`.
  - Section 3.1: geometric-stopping pathwise formula for PageRank.
-/

public section

namespace Papers.arxiv_2605_00532

open Filter Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. PageRank fixed-point equation and resolvent formula (Equation (5)) -/

section PageRankDef

variable {S : Type*} [Fintype S]

/-- A vector `w : S → ℝ` satisfies the PageRank equation (Equation (5)) with transition matrix `P`,
teleportation parameter `c`, and restart vector `u` if `w = c • (w ᵥ* P) + (1 - c) • u`. -/
@[expose, nolint defsWithUnderscore]
def IsPageRankVector (P : Matrix S S ℝ) (c : ℝ) (u w : S → ℝ) : Prop :=
  w = c • (w ᵥ* P) + (1 - c) • u

/-- Definitional unfolding of `IsPageRankVector`. -/
theorem isPageRankVector_def (P : Matrix S S ℝ) (c : ℝ) (u w : S → ℝ) :
    IsPageRankVector P c u w ↔ w = c • (w ᵥ* P) + (1 - c) • u := Iff.rfl

/-- Simplification characterization of `IsPageRankVector`. -/
@[simp, grind =]
theorem isPageRankVector_iff {P : Matrix S S ℝ} {c : ℝ} {u w : S → ℝ} :
    IsPageRankVector P c u w ↔ w = c • (w ᵥ* P) + (1 - c) • u := Iff.rfl

/-- Equivalence between `IsPageRankVector P c u w` and `Matrix.IsDampedStationary (1 - c) u Pᵀ w`.
-/
theorem isPageRankVector_iff_isDampedStationary (P : Matrix S S ℝ) (c : ℝ) (u w : S → ℝ) :
    IsPageRankVector P c u w ↔ Matrix.IsDampedStationary (1 - c) u Pᵀ w := by
  rw [isPageRankVector_iff, Matrix.isDampedStationary_iff, sub_sub_cancel, Matrix.mulVec_transpose,
    add_comm]

end PageRankDef

section PageRankTheory

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The PageRank vector of a row-stochastic matrix `P`, teleportation parameter `c`, and restart
vector `u`, defined via `Matrix.dampedStationaryDist (1 - c) u Pᵀ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def pageRankVector (P : Matrix S S ℝ) (c : ℝ) (u : S → ℝ) : S → ℝ :=
  Matrix.dampedStationaryDist (1 - c) u Pᵀ

/-- Definitional formula for `pageRankVector`. -/
theorem pageRankVector_def (P : Matrix S S ℝ) (c : ℝ) (u : S → ℝ) :
    pageRankVector P c u = Matrix.dampedStationaryDist (1 - c) u Pᵀ := rfl

/-- For `P ∈ Matrix.rowStochastic ℝ S` and `0 ≤ c < 1`, the transposed damped resolvent
`1 - c • Pᵀ` is a unit. -/
theorem isUnit_one_sub_smul_transpose_of_mem_rowStochastic {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsUnit ((1 : Matrix S S ℝ) - c • Pᵀ) := by
  have hcol : Pᵀ ∈ Matrix.colStochastic ℝ S :=
    Matrix.transpose_mem_colStochastic_iff_mem_rowStochastic.mpr hP
  simpa [sub_sub_cancel] using
    Matrix.isUnit_one_sub_smul_of_mem_colStochastic (α := 1 - c) (by linarith) (by linarith) hcol

/-- For `P ∈ Matrix.rowStochastic ℝ S` and `0 ≤ c < 1`, the damped resolvent `1 - c • P` is a unit.
-/
theorem isUnit_one_sub_smul_of_mem_rowStochastic {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsUnit ((1 : Matrix S S ℝ) - c • P) := by
  have hT := isUnit_one_sub_smul_transpose_of_mem_rowStochastic hP hc0 hc1
  rw [Matrix.isUnit_iff_isUnit_det] at hT ⊢
  rwa [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]

/-- For `P ∈ Matrix.rowStochastic ℝ S` and `0 ≤ c < 1`, a vector satisfies the PageRank equation if
and only if it equals `pageRankVector P c u`. -/
theorem isPageRankVector_iff_eq_pageRankVector {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (u w : S → ℝ) :
    IsPageRankVector P c u w ↔ w = pageRankVector P c u := by
  rw [isPageRankVector_iff_isDampedStationary, pageRankVector_def]
  exact Matrix.isDampedStationary_iff_eq_dampedStationaryDist (α := 1 - c) (by linarith)
    (by linarith) (Matrix.transpose_mem_colStochastic_iff_mem_rowStochastic.mpr hP) u w

/-- `pageRankVector P c u` satisfies the PageRank fixed-point equation when
`P ∈ Matrix.rowStochastic ℝ S` and `0 ≤ c < 1`. -/
theorem isPageRankVector_pageRankVector {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (u : S → ℝ) :
    IsPageRankVector P c u (pageRankVector P c u) :=
  (isPageRankVector_iff_eq_pageRankVector hP hc0 hc1 u (pageRankVector P c u)).mpr rfl

/-- Existence and uniqueness of the PageRank vector for `P ∈ Matrix.rowStochastic ℝ S` and
`0 ≤ c < 1`. -/
theorem existsUnique_isPageRankVector {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (u : S → ℝ) :
    ∃! w : S → ℝ, IsPageRankVector P c u w :=
  ⟨pageRankVector P c u, isPageRankVector_pageRankVector hP hc0 hc1 u,
    fun w hw ↦ (isPageRankVector_iff_eq_pageRankVector hP hc0 hc1 u w).mp hw⟩

/-- Probability-vector preservation: if `P ∈ Matrix.rowStochastic ℝ S`, `0 ≤ c < 1`, and `u` is a
probability vector, then `pageRankVector P c u` is a probability vector. -/
theorem isProbVec_pageRankVector {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {u : S → ℝ} (hu : Matrix.IsProbVec u) :
    Matrix.IsProbVec (pageRankVector P c u) := by
  rw [pageRankVector_def]
  exact Matrix.isProbVec_dampedStationaryDist (α := 1 - c) (by linarith) (by linarith)
    (Matrix.transpose_mem_colStochastic_iff_mem_rowStochastic.mpr hP) hu

/-- Explicit resolvent formula `pageRankVector P c u = (1 - c) • (u ᵥ* (1 - c • P)⁻¹)`. -/
theorem pageRankVector_eq_vecMul_inv (P : Matrix S S ℝ) (c : ℝ) (u : S → ℝ) :
    pageRankVector P c u = (1 - c) • (u ᵥ* ((1 : Matrix S S ℝ) - c • P)⁻¹) := by
  rw [pageRankVector_def, Matrix.dampedStationaryDist_def]
  have hsub : (1 : Matrix S S ℝ) - (1 - (1 - c)) • Pᵀ = ((1 : Matrix S S ℝ) - c • P)ᵀ := by
    simp [Matrix.transpose_sub, Matrix.transpose_smul]
  rw [hsub, ← Matrix.transpose_nonsing_inv, Matrix.mulVec_transpose]

private lemma perronRoot_smul_lt_one_of_mem_rowStochastic {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Matrix.perronRoot (γ • P) < 1 := by
  cases isEmpty_or_nonempty S with
  | inl _ => rw [Matrix.perronRoot_eq_zero_of_isEmpty]; exact zero_lt_one
  | inr _ =>
    have hnn : ∀ i j : S, 0 ≤ (γ • P) i j := fun i j ↦
      mul_nonneg hγ0 (Matrix.nonneg_of_mem_rowStochastic hP)
    have hlt := Matrix.perronRoot_lt_of_pow_rowSum_lt hnn Nat.one_pos (M := 1) fun i ↦ by
      simp only [pow_one, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        Matrix.sum_row_of_mem_rowStochastic hP i, mul_one]
      exact hγ1
    simpa using hlt

/-- Convergent Neumann series for `(1 - γ • P)⁻¹ *ᵥ r` when `P ∈ Matrix.rowStochastic ℝ S` and
`0 ≤ γ < 1`. -/
theorem hasSum_inv_one_sub_smul_mulVec {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : S → ℝ) :
    HasSum (fun t : ℕ ↦ γ ^ t • (P ^ t *ᵥ r)) (((1 : Matrix S S ℝ) - γ • P)⁻¹ *ᵥ r) := by
  have hρ := perronRoot_smul_lt_one_of_mem_rowStochastic hP hγ0 hγ1
  have hmat := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ
  let L : Matrix S S ℝ →+ (S → ℝ) :=
    ⟨⟨fun M ↦ M *ᵥ r, Matrix.zero_mulVec r⟩, fun A B ↦ Matrix.add_mulVec A B r⟩
  have hcont : Continuous L := continuous_id.matrix_mulVec continuous_const
  have hmap := hmat.map L hcont
  simpa only [L, Function.comp_def, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_pow,
    Matrix.smul_mulVec] using hmap

/-- Convergent Neumann series for `u ᵥ* (1 - c • P)⁻¹` when `P ∈ Matrix.rowStochastic ℝ S` and
`0 ≤ c < 1`. -/
theorem hasSum_vecMul_inv_one_sub_smul {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (u : S → ℝ) :
    HasSum (fun t : ℕ ↦ c ^ t • (u ᵥ* P ^ t)) (u ᵥ* ((1 : Matrix S S ℝ) - c • P)⁻¹) := by
  have hρ := perronRoot_smul_lt_one_of_mem_rowStochastic hP hc0 hc1
  have hmat := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ
  let L : Matrix S S ℝ →+ (S → ℝ) :=
    ⟨⟨fun M ↦ u ᵥ* M, Matrix.vecMul_zero u⟩, fun A B ↦ Matrix.vecMul_add A B u⟩
  have hcont : Continuous L := continuous_const.matrix_vecMul continuous_id
  have hmap := hmat.map L hcont
  simpa only [L, Function.comp_def, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_pow,
    Matrix.vecMul_smul] using hmap

/-- Convergent Neumann-series representation of `pageRankVector P c u` for
`P ∈ Matrix.rowStochastic ℝ S` and `0 ≤ c < 1`. -/
theorem hasSum_pageRankVector {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (u : S → ℝ) :
    HasSum (fun t : ℕ ↦ ((1 - c) * c ^ t) • (u ᵥ* P ^ t)) (pageRankVector P c u) := by
  rw [pageRankVector_eq_vecMul_inv]
  have h := (hasSum_vecMul_inv_one_sub_smul hP hc0 hc1 u).const_smul (1 - c)
  simpa only [smul_smul] using h

omit [DecidableEq S] in
private lemma isCompact_probVec : IsCompact {v : S → ℝ | Matrix.IsProbVec v} := by
  have hbox : IsCompact (Set.univ.pi fun _ : S ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {v : S → ℝ | Matrix.IsProbVec v} ⊆ Set.univ.pi fun _ : S ↦ Set.Icc (0 : ℝ) 1 := by
    intro v hv s _
    exact ⟨hv.nonneg s, hv.le_one s⟩
  have hclosed : IsClosed {v : S → ℝ | Matrix.IsProbVec v} := by
    have h1 : IsClosed {v : S → ℝ | ∀ s, 0 ≤ v s} := by
      rw [show {v : S → ℝ | ∀ s, 0 ≤ v s} = ⋂ s : S, {v : S → ℝ | 0 ≤ v s} by ext; simp]
      exact isClosed_iInter fun s ↦ isClosed_le continuous_const (continuous_apply s)
    have h2 : IsClosed {v : S → ℝ | ∑ s, v s = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    convert h1.inter h2 using 1
    ext v
    simp [Matrix.isProbVec_iff]
  exact hbox.of_isClosed_subset hclosed hsub

/-- **Undamped PageRank limit (`c → 1⁻`)**: for a nonempty irreducible row-stochastic matrix `P`
and any restart probability vector `u`, `pageRankVector P c u` converges to `stationaryDist P` as
`c → 1⁻` (valid for both aperiodic and periodic chains). -/
theorem tendsto_pageRankVector_nhdsWithin_Iio_one [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    {u : S → ℝ} (hu : Matrix.IsProbVec u) :
    Tendsto (fun c ↦ pageRankVector P c u) (𝓝[<] (1 : ℝ)) (𝓝 (stationaryDist P)) := by
  have hIco : ∀ᶠ c in 𝓝[<] (1 : ℝ), c ∈ Set.Ico (0 : ℝ) 1 := by
    rw [← Set.Ici_inter_Iio]
    exact inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds zero_lt_one)) self_mem_nhdsWithin
  refine isCompact_probVec.tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · exact hIco.mono fun c ⟨hc0, hc1⟩ ↦ isProbVec_pageRankVector hP hc0 hc1 hu
  · intro w hw hcl
    obtain ⟨ψ, hψw, hψ1⟩ := hcl.exists_seq_tendsto
    have hψ_nhds : Tendsto ψ atTop (𝓝 (1 : ℝ)) := hψ1.mono_right nhdsWithin_le_nhds
    have hev : ∀ᶠ n in atTop,
        pageRankVector P (ψ n) u = ψ n • (pageRankVector P (ψ n) u ᵥ* P) + (1 - ψ n) • u := by
      filter_upwards [hψ1 hIco] with n ⟨hn0, hn1⟩
      exact isPageRankVector_iff.mp (isPageRankVector_pageRankVector hP hn0 hn1 u)
    have hrhs : Tendsto (fun n ↦ ψ n • (pageRankVector P (ψ n) u ᵥ* P) + (1 - ψ n) • u)
        atTop (𝓝 (w ᵥ* P)) := by
      have hvec : Tendsto (fun n ↦ pageRankVector P (ψ n) u ᵥ* P) atTop (𝓝 (w ᵥ* P)) :=
        ((continuous_id.matrix_vecMul continuous_const).tendsto w).comp hψw
      have h1 : Tendsto (fun n ↦ ψ n • (pageRankVector P (ψ n) u ᵥ* P)) atTop
          (𝓝 ((1 : ℝ) • (w ᵥ* P))) := hψ_nhds.smul hvec
      have h2 : Tendsto (fun n ↦ (1 - ψ n) • u) atTop (𝓝 ((1 - (1 : ℝ)) • u)) :=
        (tendsto_const_nhds.sub hψ_nhds).smul tendsto_const_nhds
      simpa using h1.add h2
    have hfix : w = w ᵥ* P := tendsto_nhds_unique (hψw.congr' hev) hrhs
    exact eq_stationaryDist_of_vecMul_of_nonneg hP hirr hw.nonneg hw.sum_eq_one hfix.symm

end PageRankTheory

/-! ### 2. Normalized reward restart distribution and pathwise geometric stopping -/

section RestartAndPathLaw

variable {S : Type*} [Fintype S]

/-- Normalized restart vector `u(s) = r(s) μ(s) / ∑ x, r(x) μ(x)` induced by a reward vector `r`
and a weight vector `μ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rewardRestartVec (r μ : S → ℝ) (s : S) : ℝ :=
  (r s * μ s) / (∑ x : S, r x * μ x)

/-- Definitional formula for `rewardRestartVec`. -/
theorem rewardRestartVec_def (r μ : S → ℝ) :
    rewardRestartVec r μ = fun s ↦ (r s * μ s) / (∑ x : S, r x * μ x) := rfl

/-- Pointwise evaluation of `rewardRestartVec`. -/
@[simp, grind =]
theorem rewardRestartVec_apply (r μ : S → ℝ) (s : S) :
    rewardRestartVec r μ s = (r s * μ s) / (∑ x : S, r x * μ x) := rfl

/-- The weighted inner product `∑ x, r x * μ x` is strictly positive when `r ≥ 0`, `μ > 0`, and
`∃ s, 0 < r s`. -/
theorem sum_mul_pos_of_nonneg_of_exists_pos {r μ : S → ℝ}
    (hr_nn : ∀ s, 0 ≤ r s) (hr_ne : ∃ s, 0 < r s) (hμ_pos : ∀ s, 0 < μ s) :
    0 < ∑ x : S, r x * μ x := by
  obtain ⟨s₀, hs₀⟩ := hr_ne
  exact Finset.sum_pos' (fun x _ ↦ mul_nonneg (hr_nn x) (hμ_pos x).le)
    ⟨s₀, Finset.mem_univ s₀, mul_pos hs₀ (hμ_pos s₀)⟩

/-- Whenever `r ≥ 0`, `∃ s, 0 < r s`, and `μ > 0`, `rewardRestartVec r μ` is a probability
vector. -/
theorem isProbVec_rewardRestartVec {r μ : S → ℝ}
    (hr_nn : ∀ s, 0 ≤ r s) (hr_ne : ∃ s, 0 < r s) (hμ_pos : ∀ s, 0 < μ s) :
    Matrix.IsProbVec (rewardRestartVec r μ) := by
  have hden : 0 < ∑ x : S, r x * μ x :=
    sum_mul_pos_of_nonneg_of_exists_pos hr_nn hr_ne hμ_pos
  rw [Matrix.isProbVec_iff]
  refine ⟨fun s ↦ div_nonneg (mul_nonneg (hr_nn s) (hμ_pos s).le) hden.le, ?_⟩
  simp only [rewardRestartVec_apply, ← Finset.sum_div]
  exact div_self hden.ne'

/-- Bundled `PMF S` associated with any probability vector `u : S → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def probVecPMF {u : S → ℝ} (hu : Matrix.IsProbVec u) : PMF S :=
  PMF.ofFintype (fun s ↦ ENNReal.ofReal (u s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hu.nonneg s), hu.sum_eq_one, ENNReal.ofReal_one])

/-- Definitional formula for `probVecPMF`. -/
theorem probVecPMF_def {u : S → ℝ} (hu : Matrix.IsProbVec u) :
    probVecPMF hu =
      PMF.ofFintype (fun s ↦ ENNReal.ofReal (u s)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hu.nonneg s), hu.sum_eq_one,
          ENNReal.ofReal_one]) := rfl

/-- Pointwise evaluation of `probVecPMF`. -/
@[simp, grind =]
theorem probVecPMF_apply {u : S → ℝ} (hu : Matrix.IsProbVec u) (s : S) :
    probVecPMF hu s = ENNReal.ofReal (u s) := rfl

variable [DecidableEq S]

private lemma rowStochasticNNReal_pow_coe {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (t : ℕ) (x y : S) :
    (((rowStochasticNNReal hP).val ^ t) x y : ℝ) = (P ^ t) x y := by
  induction t generalizing x y with
  | zero =>
    by_cases h : x = y <;> simp [h]
  | succ t ih =>
    simp only [pow_succ, Matrix.mul_apply, NNReal.coe_sum, NNReal.coe_mul, ih,
      coe_rowStochasticNNReal_apply]

/-- Marginal time-`t` occupation probability under `markovChainLaw`: starting from initial
distribution `u`, the probability that `ω t = s` equals `(u ᵥ* P ^ t) s`. -/
theorem markovChainLaw_setOf_eval_eq_real [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {u : S → ℝ} (hu : Matrix.IsProbVec u) (t : ℕ) (s : S) :
    (markovChainLaw (probVecPMF hu).toMeasure
      (Matrix.rowStochastic.toKernel (rowStochasticNNReal hP))).real {ω | ω t = s} =
      (u ᵥ* P ^ t) s := by
  let M := rowStochasticNNReal hP
  let κ := Matrix.rowStochastic.toKernel M
  have hmeas := Measure.markovChainLaw_setOf_apply_eq_comp (ν := (probVecPMF hu).toMeasure)
    (κ := κ) t s
  have hcomp : ((κ ^ t) ∘ₘ (probVecPMF hu).toMeasure) {s} =
      ∑ x : S, ENNReal.ofReal (u x) * ((M ^ t).val x s : ℝ≥0∞) := by
    rw [Measure.bind_apply (measurableSet_singleton s) (κ ^ t).aemeasurable, lintegral_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_comm, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), probVecPMF_apply]
    congr 1
    rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton]
  rw [measureReal_def, hmeas, hcomp]
  have hnn : ∀ x : S, (ENNReal.ofReal (u x) * ((M ^ t).val x s : ℝ≥0∞)).toReal =
      u x * (P ^ t) x s := fun x ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hu.nonneg x), ENNReal.coe_toReal]
    congr 1
    exact rowStochasticNNReal_pow_coe hP t x s
  simp only [ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.coe_ne_top), hnn, Matrix.vecMul, dotProduct]

/-- **Pathwise geometric-stopping representation of PageRank**: for `P ∈ Matrix.rowStochastic ℝ S`,
`0 ≤ c < 1`, and restart probability vector `u`, `pageRankVector P c u s` equals the expectation
under `J ~ geometricMeasure (1 - c)` of the time-`J` occupation probability
`P_u(X_J = s) = ∑' t, (geometricMeasure p).real {t} * P_u(X_t = s)`. -/
theorem pageRankVector_eq_tsum_geometricMeasure [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {u : S → ℝ} (hu : Matrix.IsProbVec u) (s : S) :
    let p : unitInterval := ⟨1 - c, by linarith, by linarith⟩
    pageRankVector P c u s =
      ∑' t : ℕ, (geometricMeasure p).real {t} *
        (markovChainLaw (probVecPMF hu).toMeasure
          (Matrix.rowStochastic.toKernel (rowStochasticNNReal hP))).real {ω | ω t = s} := by
  intro p
  have hp0 : p ≠ 0 := by
    intro hp
    have : (p : ℝ) = 0 := congrArg Subtype.val hp
    linarith
  let ev : (S → ℝ) →+ ℝ := ⟨⟨fun f ↦ f s, rfl⟩, fun _ _ ↦ rfl⟩
  have hsum := (hasSum_pageRankVector hP hc0 hc1 u).map ev (continuous_apply s)
  have hterm : ∀ t : ℕ, (geometricMeasure p).real {t} *
      (markovChainLaw (probVecPMF hu).toMeasure
        (Matrix.rowStochastic.toKernel (rowStochasticNNReal hP))).real {ω | ω t = s} =
      (((1 - c) * c ^ t) • (u ᵥ* P ^ t)) s := fun t ↦ by
    rw [geometricMeasure_real_singleton hp0 t,
      markovChainLaw_setOf_eval_eq_real hP hu t s,
      show (p : ℝ) = 1 - c from rfl]
    simp only [sub_sub_cancel, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hterm]
  exact hsum.tsum_eq.symm

end RestartAndPathLaw

/-! ### 3. Concrete `Fin 3` PageRank witness -/

section Witness

/-- Concrete PageRank computation on `cycleThreeBiasMatrix`: at `c = 1 / 2` and Dirac restart
`u = ![1, 0, 0]`, the unique PageRank vector is `![7 / 13, 4 / 13, 2 / 13]` and is a probability
vector. -/
theorem pageRankVector_cycleThreeBiasMatrix :
    let u : Fin 3 → ℝ := ![(1 : ℝ), 0, 0]
    pageRankVector cycleThreeBiasMatrix (1 / 2) u = ![(7 / 13 : ℝ), 4 / 13, 2 / 13] ∧
      Matrix.IsProbVec (pageRankVector cycleThreeBiasMatrix (1 / 2) u) := by
  let u : Fin 3 → ℝ := ![(1 : ℝ), 0, 0]
  let w : Fin 3 → ℝ := ![(7 / 13 : ℝ), 4 / 13, 2 / 13]
  have hu : Matrix.IsProbVec u :=
    Matrix.isProbVec_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [u],
      by norm_num [Fin.sum_univ_three, u]⟩
  have hw_eq : IsPageRankVector cycleThreeBiasMatrix (1 / 2) u w := by
    rw [isPageRankVector_iff]
    ext i
    fin_cases i <;>
      norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three, u, w, cycleThreeBiasMatrix_apply]
  have hpr : pageRankVector cycleThreeBiasMatrix (1 / 2) u = w :=
    ((isPageRankVector_iff_eq_pageRankVector cycleThreeBiasMatrix_mem_rowStochastic
      (by norm_num) (by norm_num) u w).mp hw_eq).symm
  exact ⟨hpr, isProbVec_pageRankVector cycleThreeBiasMatrix_mem_rowStochastic
    (by norm_num) (by norm_num) hu⟩

end Witness

end Papers.arxiv_2605_00532
