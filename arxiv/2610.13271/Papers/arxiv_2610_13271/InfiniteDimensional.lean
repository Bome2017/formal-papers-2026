module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenwen Zhang, Qi Liu, "On Surjective
   Max-Phase Isometries of Schatten p-Classes (0<p<1)", arXiv:2610.13271v1,
   https://arxiv.org/abs/2610.13271v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.arxiv_2610_13271.MaxProfileTheorem
public import Papers.arxiv_2610_13271.RankOneRigidity

import PaperLib.Analysis.OperatorIdeal.FiniteRank
import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Analysis.SpecialFunctions.Pow.Holder
import TauCeti.Topology.Order.DecreasingRearrangement

/-!
# Infinite-Dimensional Classification, Metric Completeness, and Regularity

This module formalizes the infinite-dimensional theory of Zhang and Liu for Schatten
$p$-quasi-classes ($0 < p < 1$) in Lean with standard Lean axioms:

1. **Translation-invariant metric and completeness** (Section 2): the metric
   `schattenDist p A B = schattenQuasiNorm (A - B) ^ p`, the explicit `MetricSpace` definition
   `schattenMetricSpace`, completeness `completeSpace_schattenClass`, continuity of
   `schattenQuasiNorm`, real scalar multiplication, and standard Schatten isometries.
2. **Finite-rank density ($p > 0$)**: approximation of any operator in `SchattenClass p H`
   by finite-rank operators in `schattenQuasiNorm` (`exists_hasFiniteRange_schattenQuasiNorm_sub_lt`
   and `exists_seq_hasFiniteRange_tendsto_schatten`).
3. **Theorem 3.4** (`thm:finite-rank-core`, `eq:finite-rank-core`): every surjective max-phase
   isometry on `SchattenClass p H` ($0 < p < 1$, $\dim H \ge 2$) agrees up to a pointwise sign
   `±1` with a standard real-linear Schatten isometry `T` on the finite-rank ideal, preserves
   every finite rank and both singular support dimensions, and preserves two-sided support
   orthogonality everywhere.
4. **Equation (4.1)** (`eq:orth-additivity`): `supportOrthogonal_map_add_sub_rpow`.
5. **Theorem 4.2** (`thm:continuous`, `eq:continuous-form`) and **Remark 4.3**
   (`rem:weaker-regularity`): path connectedness of the punctured finite-rank ideal, the global
   sign classification under punctured continuity and finite-rank sequential continuity, the
   global-continuity corollary `thm_continuous`, the general converse for arbitrary even signs,
   and Borel measurability together with an explicit discontinuous Borel counterexample.
6. **Infinite-dimensional non-vacuity**: explicit instantiation on `lp (fun _ : ℕ ↦ ℂ) 2`.

## Source correspondence

* Section 2 (metric & completeness): `schattenDist`, `schattenMetricSpace`,
  `completeSpace_schattenClass`, `continuous_schattenQuasiNorm`,
  `continuousSMul_real_schattenClass`, `continuous_isStandardSchattenIsometry`.
* Finite-rank density: `exists_hasFiniteRange_schattenQuasiNorm_sub_lt`,
  `exists_seq_hasFiniteRange_tendsto_schatten`.
* Theorem 3.4 (`thm:finite-rank-core`, `eq:finite-rank-core`): `thm_finite_rank_core`.
* Equation (4.1) (`eq:orth-additivity`): `supportOrthogonal_map_add_sub_rpow`.
* Theorem 4.2 (`thm:continuous`, `eq:continuous-form`): `thm_continuous`.
* Remark 4.3 (`rem:weaker-regularity`) and general converse (Section 4):
  `exists_path_punctured_finiteRange`, `thm_continuous_of_punctured_and_seq`,
  `isMaxPhaseIsometry_even_smul_standard`, `measurable_even_smul_standard`,
  `exists_discontinuous_borel_isMaxPhaseIsometry`.
* Non-vacuity on $\ell^2(\mathbb{N}, \mathbb{C})$:
  `two_le_rank_l2_nat_complex`, `l2_nat_complex_continuous_isMaxPhaseIsometry_witness`,
  `l2_nat_complex_borel_discontinuous_witness`.
-/

public section

noncomputable section

open Filter Set Topology InnerProductSpace
open scoped BigOperators ENNReal NNReal InnerProduct InnerProductSpace

namespace Papers.arxiv_2610_13271

/-! ### 1. Translation-Invariant Metric and Completeness (Section 2) -/

section SchattenMetric

/-- The translation-invariant $p$-metric $d_p(A, B) = \|A - B\|_p^p$ on `SchattenClass p H`
for $0 < p \le 1$. -/
def schattenDist (p : ℝ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : SchattenClass p H) : ℝ :=
  schattenQuasiNorm (A - B) ^ p

/-- Definitional unfolding of `schattenDist`. -/
theorem schattenDist_def (p : ℝ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : SchattenClass p H) :
    schattenDist p A B = schattenQuasiNorm (A - B) ^ p := by
  rw [schattenDist]

theorem schattenDist_nonneg (p : ℝ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : SchattenClass p H) : 0 ≤ schattenDist p A B :=
  Real.rpow_nonneg (schattenQuasiNorm_nonneg (A - B)) p

theorem schattenDist_self {p : ℝ} (hp0 : 0 < p) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : SchattenClass p H) :
    schattenDist p A A = 0 := by
  rw [schattenDist_def, sub_self, schattenQuasiNorm_zero, Real.zero_rpow hp0.ne']

theorem schattenDist_comm (p : ℝ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : SchattenClass p H) :
    schattenDist p A B = schattenDist p B A := by
  rw [schattenDist_def, schattenDist_def, schattenQuasiNorm_sub_comm]

theorem schattenDist_eq_zero_iff {p : ℝ} (hp0 : 0 < p) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A B : SchattenClass p H) :
    schattenDist p A B = 0 ↔ A = B := by
  rw [schattenDist_def, Real.rpow_eq_zero (schattenQuasiNorm_nonneg _) hp0.ne',
    schattenQuasiNorm_eq_zero_iff, sub_eq_zero]

theorem schattenDist_triangle {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B C : SchattenClass p H) :
    schattenDist p A C ≤ schattenDist p A B + schattenDist p B C := by
  have hsub : A - C = (A - B) + (B - C) := by abel
  rw [schattenDist_def, schattenDist_def, schattenDist_def, hsub]
  exact schattenQuasiNorm_add_rpow_le hp0 hp1 (A - B) (B - C)

theorem schattenDist_real_smul (p : ℝ) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (r : ℝ) (A B : SchattenClass p H) :
    schattenDist p (r • A) (r • B) = |r| ^ p * schattenDist p A B := by
  rw [schattenDist_def, schattenDist_def, ← smul_sub, schattenQuasiNorm_real_smul,
    Real.mul_rpow (abs_nonneg r) (schattenQuasiNorm_nonneg (A - B))]

/-- Explicit `MetricSpace` structure on `SchattenClass p H` for $0 < p \le 1$ equipped with the
translation-invariant metric `schattenDist p A B = schattenQuasiNorm (A - B) ^ p`. -/
@[instance_reducible]
def schattenMetricSpace {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    MetricSpace (SchattenClass p H) where
  dist := schattenDist p
  dist_self := schattenDist_self hp0
  dist_comm := schattenDist_comm p
  dist_triangle := schattenDist_triangle hp0 hp1
  eq_of_dist_eq_zero h := (schattenDist_eq_zero_iff hp0 _ _).mp h

theorem dist_schattenMetricSpace {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : SchattenClass p H) :
    let _ := schattenMetricSpace hp0 hp1 H
    dist A B = schattenDist p A B := by
  rw [schattenMetricSpace]
  rfl

theorem tendsto_schattenMetric_iff_norm_sub_tendsto_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {α : Type*} {l : Filter α} {seq : α → SchattenClass p H} {A : SchattenClass p H} :
    let _ := schattenMetricSpace hp0 hp1 H
    Tendsto seq l (𝓝 A) ↔
      Tendsto (fun k ↦ schattenQuasiNorm (seq k - A)) l (𝓝 0) := by
  intro inst
  have hdist (X Y : SchattenClass p H) : dist X Y = schattenDist p X Y :=
    dist_schattenMetricSpace hp0 hp1 X Y
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [hdist, schattenDist_def]
  constructor
  · intro h
    have hpow := ((Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).tendsto 0).comp h
    rw [Real.zero_rpow (one_div_pos.mpr hp0).ne'] at hpow
    refine hpow.congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (schattenQuasiNorm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
  · intro h
    have hpow := ((Real.continuous_rpow_const hp0.le).tendsto 0).comp h
    rwa [Real.zero_rpow hp0.ne'] at hpow

/-- Completeness of `SchattenClass p H` ($0 < p \le 1$) under `schattenMetricSpace`. -/
theorem completeSpace_schattenClass {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    let _ := schattenMetricSpace hp0 hp1 H
    CompleteSpace (SchattenClass p H) := by
  let _ := schattenMetricSpace hp0 hp1 H
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hop_cauchy : CauchySeq (fun n ↦ (u n).op) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε ^ p) (Real.rpow_pos_of_pos hε p)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist : dist (u m) (u n) < ε ^ p := hN m hm n hn
    rw [dist_schattenMetricSpace, schattenDist_def] at hdist
    have hnorm : ‖(u m).op - (u n).op‖ ^ p < ε ^ p := by
      have hle : ‖(u m).op - (u n).op‖ ≤ schattenQuasiNorm (u m - u n) := by
        simpa only [SchattenClass.op_sub] using opNorm_le_schattenQuasiNorm (u m - u n)
      exact (Real.rpow_le_rpow (norm_nonneg _) hle hp0.le).trans_lt hdist
    rw [dist_eq_norm]
    exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hp0).mp hnorm
  obtain ⟨T, hT_lim⟩ := cauchySeq_tendsto_of_complete hop_cauchy
  have hlsc_bound : ∀ {m : ℕ} {c : ℝ}, 0 ≤ c →
      (∀ n ≥ m, dist (u n) (u m) ≤ c) →
      (T - (u m).op).schattenQuasiGauge p ≤ ENNReal.ofReal (c ^ (1 / p)) := by
    intro m c hc hbound
    by_contra! hlt
    have htend : Tendsto (fun n ↦ (u n - u m).op) atTop (𝓝 (T - (u m).op)) := by
      simpa only [SchattenClass.op_sub] using hT_lim.sub_const (u m).op
    have hev := htend.eventually
      (ContinuousLinearMap.lowerSemicontinuous_schattenQuasiGauge
        (𝕜 := ℂ) (E := H) (F := H) hp0 (T - (u m).op) _ hlt)
    obtain ⟨n, hn_gt, hn_ge⟩ := (hev.and (eventually_ge_atTop m)).exists
    have hle_n : dist (u n) (u m) ≤ c := hbound n hn_ge
    rw [dist_schattenMetricSpace, schattenDist_def] at hle_n
    have hq_le : schattenQuasiNorm (u n - u m) ≤ c ^ (1 / p) := by
      have hrp := Real.rpow_le_rpow (Real.rpow_nonneg (schattenQuasiNorm_nonneg _) p) hle_n
        (one_div_nonneg.mpr hp0.le)
      rwa [← Real.rpow_mul (schattenQuasiNorm_nonneg _), mul_one_div_cancel hp0.ne',
        Real.rpow_one] at hrp
    have hgauge_le : (u n - u m).op.schattenQuasiGauge p ≤ ENNReal.ofReal (c ^ (1 / p)) := by
      rw [← ofReal_schattenQuasiNorm_eq_schattenQuasiGauge hp0]
      exact ENNReal.ofReal_le_ofReal hq_le
    exact hn_gt.not_ge hgauge_le
  have hT_mem : T.MemSchatten p := by
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
    have hdiff_gauge : (T - (u N₁).op).schattenQuasiGauge p ≤ 1 := by
      simpa using hlsc_bound zero_le_one fun n hn ↦ (hN₁ n hn N₁ le_rfl).le
    have hdiff_mem : (T - (u N₁).op).MemSchatten p :=
      (ContinuousLinearMap.memSchatten_iff_schattenQuasiGauge_lt_top p _).mpr
        (hdiff_gauge.trans_lt ENNReal.one_lt_top)
    have heq : T = (T - (u N₁).op) + (u N₁).op := by abel
    rw [heq]
    exact hdiff_mem.add ((u N₁).memSchatten_of_pos hp0)
  let A : SchattenClass p H := ofMemSchatten hT_mem
  refine ⟨A, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hgauge := hlsc_bound (m := m) (half_pos hε).le fun n hn ↦ (hN n (hm.trans hn) m hm).le
  have hnorm_le : schattenQuasiNorm (A - u m) ≤ (ε / 2) ^ (1 / p) := by
    have hcoe : (A - u m).op = T - (u m).op := rfl
    rw [← hcoe, ← ofReal_schattenQuasiNorm_eq_schattenQuasiGauge hp0 (A - u m)] at hgauge
    exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (half_pos hε).le _)).mp hgauge
  have hdist_le : dist (u m) A ≤ ε / 2 := by
    rw [dist_schattenMetricSpace, schattenDist_comm, schattenDist_def]
    calc schattenQuasiNorm (A - u m) ^ p
        ≤ ((ε / 2) ^ (1 / p)) ^ p :=
          Real.rpow_le_rpow (schattenQuasiNorm_nonneg _) hnorm_le hp0.le
      _ = ε / 2 := by
          rw [← Real.rpow_mul (half_pos hε).le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  linarith

private lemma abs_schattenQuasiNorm_rpow_sub_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : SchattenClass p H) :
    |schattenQuasiNorm A ^ p - schattenQuasiNorm B ^ p| ≤ schattenDist p A B := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h1 := schattenQuasiNorm_add_rpow_le hp0 hp1 (A - B) B
    rw [sub_add_cancel] at h1
    rw [schattenDist_def]
    linarith
  · have h2 := schattenQuasiNorm_add_rpow_le hp0 hp1 (B - A) A
    rw [sub_add_cancel] at h2
    rw [schattenDist_comm, schattenDist_def]
    linarith

/-- Continuity of `schattenQuasiNorm` on `SchattenClass p H` ($0 < p \le 1$) wrt
`schattenMetricSpace`. -/
theorem continuous_schattenQuasiNorm {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    let _ := schattenMetricSpace hp0 hp1 H
    Continuous (schattenQuasiNorm : SchattenClass p H → ℝ) := by
  let _ := schattenMetricSpace hp0 hp1 H
  have hrpow_cont : Continuous (fun A : SchattenClass p H ↦ schattenQuasiNorm A ^ p) := by
    refine LipschitzWith.continuous (K := 1) fun A B ↦ ?_
    rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul, Real.dist_eq,
      dist_schattenMetricSpace]
    exact ENNReal.ofReal_le_ofReal (abs_schattenQuasiNorm_rpow_sub_le hp0 hp1 A B)
  have heq : (schattenQuasiNorm : SchattenClass p H → ℝ) =
      fun A ↦ (schattenQuasiNorm A ^ p) ^ (1 / p) := funext fun A ↦ by
    rw [← Real.rpow_mul (schattenQuasiNorm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [heq]
  exact (Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).comp hrpow_cont

/-- Continuity of addition on `SchattenClass p H` ($0 < p \le 1$) wrt `schattenMetricSpace`. -/
theorem continuousAdd_schattenClass {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    let _ := schattenMetricSpace hp0 hp1 H
    ContinuousAdd (SchattenClass p H) := by
  let _ := schattenMetricSpace hp0 hp1 H
  refine ⟨continuous_iff_continuousAt.mpr fun ⟨A₀, B₀⟩ ↦ ?_⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hle (q : SchattenClass p H × SchattenClass p H) :
      dist (q.1 + q.2) (A₀ + B₀) ≤ dist q.1 A₀ + dist q.2 B₀ := by
    have hadd : (q.1 + q.2) - (A₀ + B₀) = (q.1 - A₀) + (q.2 - B₀) := by abel
    simp only [dist_schattenMetricSpace, schattenDist_def]
    rw [hadd]
    exact schattenQuasiNorm_add_rpow_le hp0 hp1 (q.1 - A₀) (q.2 - B₀)
  have hlim : Tendsto (fun q : SchattenClass p H × SchattenClass p H ↦
      dist q.1 A₀ + dist q.2 B₀) (𝓝 (A₀, B₀)) (𝓝 0) := by
    have h1 : Tendsto (fun q : SchattenClass p H × SchattenClass p H ↦ dist q.1 A₀)
        (𝓝 (A₀, B₀)) (𝓝 (dist A₀ A₀)) := (continuous_fst.dist continuous_const).continuousAt
    have h2 : Tendsto (fun q : SchattenClass p H × SchattenClass p H ↦ dist q.2 B₀)
        (𝓝 (A₀, B₀)) (𝓝 (dist B₀ B₀)) := (continuous_snd.dist continuous_const).continuousAt
    simpa only [dist_self, add_zero] using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ dist_nonneg) hle

/-- Continuity of negation on `SchattenClass p H` ($0 < p \le 1$) wrt `schattenMetricSpace`. -/
theorem continuousNeg_schattenClass {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    let _ := schattenMetricSpace hp0 hp1 H
    ContinuousNeg (SchattenClass p H) := by
  let _ := schattenMetricSpace hp0 hp1 H
  refine ⟨(Isometry.of_dist_eq fun A B ↦ ?_).continuous⟩
  simp only [dist_schattenMetricSpace, schattenDist_def]
  rw [← neg_sub', ← neg_sub, schattenQuasiNorm_neg]

/-- Continuity of real scalar multiplication on `SchattenClass p H` ($0 < p \le 1$) wrt
`schattenMetricSpace`. -/
theorem continuousSMul_real_schattenClass {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    let _ := schattenMetricSpace hp0 hp1 H
    ContinuousSMul ℝ (SchattenClass p H) := by
  let _ := schattenMetricSpace hp0 hp1 H
  refine ⟨continuous_iff_continuousAt.mpr fun ⟨r₀, A₀⟩ ↦ ?_⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hle (q : ℝ × SchattenClass p H) :
      dist (q.1 • q.2) (r₀ • A₀) ≤
        |q.1 - r₀| ^ p * schattenQuasiNorm A₀ ^ p + |q.1| ^ p * dist q.2 A₀ := by
    have hdecomp : q.1 • q.2 - r₀ • A₀ = (q.1 - r₀) • A₀ + q.1 • (q.2 - A₀) := by
      rw [sub_smul, smul_sub]
      abel
    simp only [dist_schattenMetricSpace, schattenDist_def]
    rw [hdecomp]
    calc schattenQuasiNorm ((q.1 - r₀) • A₀ + q.1 • (q.2 - A₀)) ^ p
        ≤ schattenQuasiNorm ((q.1 - r₀) • A₀) ^ p + schattenQuasiNorm (q.1 • (q.2 - A₀)) ^ p :=
          schattenQuasiNorm_add_rpow_le hp0 hp1 _ _
      _ = |q.1 - r₀| ^ p * schattenQuasiNorm A₀ ^ p +
            |q.1| ^ p * schattenQuasiNorm (q.2 - A₀) ^ p := by
          rw [schattenQuasiNorm_real_smul, schattenQuasiNorm_real_smul,
            Real.mul_rpow (abs_nonneg _) (schattenQuasiNorm_nonneg _),
            Real.mul_rpow (abs_nonneg _) (schattenQuasiNorm_nonneg _)]
  have hlim : Tendsto (fun q : ℝ × SchattenClass p H ↦
      |q.1 - r₀| ^ p * schattenQuasiNorm A₀ ^ p + |q.1| ^ p * dist q.2 A₀)
      (𝓝 (r₀, A₀)) (𝓝 0) := by
    have h1 : Continuous (fun q : ℝ × SchattenClass p H ↦
        |q.1 - r₀| ^ p * schattenQuasiNorm A₀ ^ p) :=
      (((continuous_fst.sub continuous_const).abs.rpow_const
        (fun _ ↦ Or.inr hp0.le)).mul continuous_const)
    have h2 : Continuous (fun q : ℝ × SchattenClass p H ↦ |q.1| ^ p * dist q.2 A₀) :=
      ((continuous_fst.abs.rpow_const (fun _ ↦ Or.inr hp0.le)).mul
        (continuous_snd.dist continuous_const))
    have h1_at := (h1.continuousAt (x := (r₀, A₀))).tendsto
    have h2_at := (h2.continuousAt (x := (r₀, A₀))).tendsto
    have h0 : |r₀ - r₀| ^ p * schattenQuasiNorm A₀ ^ p + |r₀| ^ p * dist A₀ A₀ = 0 := by
      simp [Real.zero_rpow hp0.ne']
    simpa only [h0] using h1_at.add h2_at
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ dist_nonneg) hle

/-- Every standard real-linear Schatten isometry preserves `schattenDist`. -/
theorem isometry_isStandardSchattenIsometry {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : SchattenClass p H → SchattenClass p H} (hT : IsStandardSchattenIsometry T) :
    let _ := schattenMetricSpace hp0 hp1 H
    Isometry T := by
  let _ := schattenMetricSpace hp0 hp1 H
  refine Isometry.of_dist_eq fun A B ↦ ?_
  simp only [dist_schattenMetricSpace, schattenDist_def]
  rw [← hT.map_sub A B, hT.norm_map (A - B)]

/-- Every standard real-linear Schatten isometry is continuous wrt `schattenMetricSpace`. -/
theorem continuous_isStandardSchattenIsometry {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : SchattenClass p H → SchattenClass p H} (hT : IsStandardSchattenIsometry T) :
    let _ := schattenMetricSpace hp0 hp1 H
    Continuous T := by
  let _ := schattenMetricSpace hp0 hp1 H
  exact (isometry_isStandardSchattenIsometry hp0 hp1 hT).continuous

end SchattenMetric

/-! ### 2. Finite-Rank Density in $\mathcal{S}_p(H)$ ($p > 0$) -/

section FiniteRankDensity

private lemma hasFiniteRange_sum_mkRankOne {p : ℝ} (hp0 : 0 < p) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*} (s : Finset ι)
    (ξ η : ι → H) :
    (((∑ i ∈ s, mkRankOne hp0 (ξ i) (η i)).op : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  rw [SchattenClass.op_sum, ← ContinuousLinearMap.mem_finiteRankTwoSidedIdeal_iff]
  refine sum_mem fun i _ ↦ ?_
  rw [op_mkRankOne, ContinuousLinearMap.mem_finiteRankTwoSidedIdeal_iff]
  exact ContinuousLinearMap.hasFiniteRange_smulRight (innerSL ℂ (η i)) (ξ i)

/-- **Density of finite-rank operators in $\mathcal{S}_p(H)$ ($p > 0$)**: every operator
$A \in \mathcal{S}_p(H)$ can be approximated arbitrarily closely in `schattenQuasiNorm` by
finite-rank operators in `SchattenClass p H`. -/
theorem exists_hasFiniteRange_schattenQuasiNorm_sub_lt {p : ℝ} (hp0 : 0 < p) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : SchattenClass p H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : SchattenClass p H,
      (F.op : H →ₗ[ℂ] H).HasFiniteRange ∧ schattenQuasiNorm (A - F) < δ := by
  classical
  obtain ⟨s₀, b, -, hpair⟩ := A.isCompactOperator.exists_hilbertBasis_pairwise_inner_eq_zero
  let F : Finset s₀ → SchattenClass p H := fun s ↦ ∑ i ∈ s, mkRankOne hp0 (A.op (b i)) (b i)
  have hF_apply (s : Finset s₀) (j : s₀) :
      (A - F s).op (b j) = if j ∈ s then 0 else A.op (b j) := by
    rw [SchattenClass.op_sub, sub_apply, SchattenClass.op_sum, sum_apply]
    have hsum_eq : ∑ i ∈ s, (mkRankOne hp0 (A.op (b i)) (b i)).op (b j) =
        if j ∈ s then A.op (b j) else 0 := by
      have hterm (i : s₀) :
          (mkRankOne hp0 (A.op (b i)) (b i)).op (b j) =
            if i = j then A.op (b j) else 0 := by
        rw [op_mkRankOne, rankOne_apply]
        by_cases hij : i = j
        · subst hij
          simp [b.orthonormal.1 i]
        · simp [hij, b.orthonormal.2 hij]
      simp_rw [hterm, Finset.sum_ite_eq']
    rw [hsum_eq]
    split_ifs <;> simp
  have hpair_sub (s : Finset s₀) :
      Pairwise fun i j : s₀ ↦ ⟪(A - F s).op (b i), (A - F s).op (b j)⟫_ℂ = 0 := by
    intro i j hij
    rw [hF_apply s i, hF_apply s j]
    split_ifs <;> simp [hpair hij]
  have hnull : Tendsto (fun i : s₀ ↦ ‖A.op (b i)‖) cofinite (𝓝 0) :=
    b.orthonormal.tendsto_norm_apply_cofinite A.isCompactOperator
  have htsum_A : ENNReal.ofReal (schattenQuasiNorm A ^ p) =
      ∑' i : s₀, ENNReal.ofReal (‖A.op (b i)‖ ^ p) := by
    rw [ofReal_schattenQuasiNorm_rpow hp0 A]
    have hsv (n : ℕ) : (A.op.singularValue n : ℝ≥0∞) ^ p =
        ENNReal.ofReal (TauCeti.decreasingRearrangement (fun i : s₀ ↦ ‖A.op (b i)‖) n) ^ p := by
      rw [← b.singularValue_eq_decreasingRearrangement hpair n, ENNReal.ofReal_coe_nnreal]
    simp_rw [hsv]
    rw [TauCeti.tsum_ofReal_decreasingRearrangement_rpow (fun _ ↦ norm_nonneg _) hnull hp0]
    exact tsum_congr fun i ↦ ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le
  have hsumm : Summable fun i : s₀ ↦ ‖A.op (b i)‖ ^ p := by
    have hne_top : (∑' i : s₀, ENNReal.ofReal (‖A.op (b i)‖ ^ p)) ≠ ⊤ := by
      rw [← htsum_A]
      exact ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) p)] using
      ENNReal.summable_toReal hne_top
  let g : s₀ → ℝ := fun i ↦ ‖A.op (b i)‖ ^ p
  have hsum_tail : Tendsto (fun s : Finset s₀ ↦ (∑' i : s₀, g i) - ∑ i ∈ s, g i)
      atTop (𝓝 0) := by
    have hgs : HasSum g (∑' i : s₀, g i) := hsumm.hasSum
    rw [← SummationFilter.unconditional_filter (β := s₀)]
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' i : s₀, g i)).sub hgs
  obtain ⟨s, hs⟩ := (hsum_tail.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hδ p))).exists
  have hnull_sub (s' : Finset s₀) :
      Tendsto (fun i : s₀ ↦ ‖(A - F s').op (b i)‖) cofinite (𝓝 0) := by
    refine hnull.congr' ?_
    filter_upwards [s'.finite_toSet.compl_mem_cofinite] with i hi
    have hni : i ∉ s' := hi
    rw [hF_apply s' i, ite_eq_right_iff.mpr fun h ↦ absurd h hni]
  have htsum_sub : ENNReal.ofReal (schattenQuasiNorm (A - F s) ^ p) =
      ∑' i : s₀, ENNReal.ofReal (if i ∈ s then 0 else g i) := by
    rw [ofReal_schattenQuasiNorm_rpow hp0 (A - F s)]
    have hsv (n : ℕ) : ((A - F s).op.singularValue n : ℝ≥0∞) ^ p =
        ENNReal.ofReal (TauCeti.decreasingRearrangement
          (fun i : s₀ ↦ ‖(A - F s).op (b i)‖) n) ^ p := by
      rw [← b.singularValue_eq_decreasingRearrangement (hpair_sub s) n,
        ENNReal.ofReal_coe_nnreal]
    simp_rw [hsv]
    rw [TauCeti.tsum_ofReal_decreasingRearrangement_rpow (fun _ ↦ norm_nonneg _) (hnull_sub s) hp0]
    refine tsum_congr fun i ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, hF_apply s i]
    split_ifs <;> simp [g, Real.zero_rpow hp0.ne']
  have hsumm_out : Summable fun i : s₀ ↦ if i ∈ s then (0 : ℝ) else g i := by
    refine hsumm.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity) fun i ↦ ?_
    split_ifs
    · exact Real.rpow_nonneg (norm_nonneg _) p
    · exact le_rfl
  have hsumm_in : Summable fun i : s₀ ↦ if i ∈ s then g i else (0 : ℝ) :=
    summable_of_ne_finset_zero (s := s) fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
  have hreal_sub : schattenQuasiNorm (A - F s) ^ p = (∑' i : s₀, g i) - ∑ i ∈ s, g i := by
    have hsplit : (∑' i : s₀, if i ∈ s then g i else (0 : ℝ)) +
        (∑' i : s₀, if i ∈ s then (0 : ℝ) else g i) = ∑' i : s₀, g i := by
      rw [← hsumm_in.tsum_add hsumm_out]
      exact tsum_congr fun i ↦ by split_ifs <;> simp
    have hfin_sum : (∑' i : s₀, if i ∈ s then g i else (0 : ℝ)) = ∑ i ∈ s, g i := by
      rw [tsum_eq_sum (s := s) fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h
    have hsub_enn : ENNReal.ofReal (schattenQuasiNorm (A - F s) ^ p) =
        ENNReal.ofReal (∑' i : s₀, if i ∈ s then (0 : ℝ) else g i) := by
      rw [htsum_sub, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by split_ifs <;> positivity)
        hsumm_out]
    have hnonneg_out : 0 ≤ ∑' i : s₀, if i ∈ s then (0 : ℝ) else g i :=
      tsum_nonneg fun _ ↦ by split_ifs <;> positivity
    have hval := (ENNReal.ofReal_eq_ofReal_iff
      (Real.rpow_nonneg (schattenQuasiNorm_nonneg _) p) hnonneg_out).mp hsub_enn
    linarith
  refine ⟨F s, hasFiniteRange_sum_mkRankOne hp0 s _ _, ?_⟩
  have hrpow_lt : schattenQuasiNorm (A - F s) ^ p < δ ^ p := hreal_sub ▸ hs
  exact (Real.rpow_lt_rpow_iff (schattenQuasiNorm_nonneg _) hδ.le hp0).mp hrpow_lt

/-- Sequential finite-rank density in `SchattenClass p H` ($p > 0$). -/
theorem exists_seq_hasFiniteRange_tendsto_schatten {p : ℝ} (hp0 : 0 < p) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : SchattenClass p H) :
    ∃ seq : ℕ → SchattenClass p H,
      (∀ k : ℕ, ((seq k).op : H →ₗ[ℂ] H).HasFiniteRange) ∧
      Tendsto (fun k ↦ schattenQuasiNorm (seq k - A)) atTop (𝓝 0) := by
  have hex (k : ℕ) : ∃ F : SchattenClass p H,
      (F.op : H →ₗ[ℂ] H).HasFiniteRange ∧
      schattenQuasiNorm (A - F) < (1 : ℝ) / ((k : ℝ) + 1) :=
    exists_hasFiniteRange_schattenQuasiNorm_sub_lt hp0 A (by positivity)
  choose seq hfin hlt using hex
  refine ⟨seq, hfin, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun k ↦ schattenQuasiNorm_nonneg _) fun k ↦ ?_⟩
  rw [schattenQuasiNorm_sub_comm]
  exact (hlt k).le

/-- Sequential finite-rank density in `SchattenClass p H` ($0 < p \le 1$) wrt
`schattenMetricSpace`. -/
theorem exists_seq_hasFiniteRange_tendsto_metric {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : SchattenClass p H) :
    let _ := schattenMetricSpace hp0 hp1 H
    ∃ seq : ℕ → SchattenClass p H,
      (∀ k : ℕ, ((seq k).op : H →ₗ[ℂ] H).HasFiniteRange) ∧ Tendsto seq atTop (𝓝 A) := by
  let _ := schattenMetricSpace hp0 hp1 H
  obtain ⟨seq, hfin, hlim⟩ := exists_seq_hasFiniteRange_tendsto_schatten hp0 A
  exact ⟨seq, hfin, (tendsto_schattenMetric_iff_norm_sub_tendsto_zero hp0 hp1).mpr hlim⟩

end FiniteRankDensity

/-! ### 3. Theorem 3.4: Finite-Rank Core Classification (`thm:finite-rank-core`) -/

section FiniteRankCore

/-- **Theorem 3.4** (`thm:finite-rank-core`, `eq:finite-rank-core`): for $0 < p < 1$ and an
arbitrary complete complex Hilbert space $H$ with $\dim H \ge 2$, every surjective max-phase
isometry $f : \mathcal{S}_p(H) \to \mathcal{S}_p(H)$ agrees up to a pointwise sign `±1` with a
standard real-linear Schatten isometry `T` on the finite-rank ideal, preserves every finite rank
and both singular support dimensions, and preserves two-sided support orthogonality everywhere. -/
theorem thm_finite_rank_core {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hrank : 2 ≤ Module.rank ℂ H)
    {f : SchattenClass p H → SchattenClass p H}
    (hf : IsMaxPhaseIsometry p f) (hsurj : Function.Surjective f) :
    ∃ T : SchattenClass p H → SchattenClass p H,
      IsStandardSchattenIsometry T ∧
      (∀ A : SchattenClass p H, (A.op : H →ₗ[ℂ] H).HasFiniteRange →
        f A = T A ∨ f A = -T A) ∧
      (∀ A : SchattenClass p H,
        ((f A).op : H →ₗ[ℂ] H).HasFiniteRange ↔ (A.op : H →ₗ[ℂ] H).HasFiniteRange) ∧
      (∀ A : SchattenClass p H, (A.op : H →ₗ[ℂ] H).HasFiniteRange →
        Module.finrank ℂ (LinearMap.range ((f A).op : H →ₗ[ℂ] H)) =
          Module.finrank ℂ (LinearMap.range (A.op : H →ₗ[ℂ] H)) ∧
        Module.finrank ℂ (leftSupport (f A)) = Module.finrank ℂ (leftSupport A) ∧
        Module.finrank ℂ (rightSupport (f A)) = Module.finrank ℂ (rightSupport A)) ∧
      (∀ A B : SchattenClass p H, SupportOrthogonal (f A) (f B) ↔ SupportOrthogonal A B) := by
  obtain ⟨T, hT_std, _, hT_act⟩ :=
    prop_rankone_rigidity_ofHasFiniteRange hp0 hp1 hrank hf hsurj
  refine ⟨T, hT_std, fun A hfinA ↦ ?_, hf.hasFiniteRange_iff hp0 hp1 hsurj,
    fun A hfinA ↦ ⟨hf.finrank_range_eq hp0 hp1 hsurj hfinA,
      hf.finrank_leftSupport_eq hp0 hp1 hsurj hfinA,
      hf.finrank_rightSupport_eq hp0 hp1 hsurj hfinA⟩,
    hf.supportOrthogonal_iff hp0 hp1⟩
  let B : SchattenClass p H := hT_std.linearEquiv.symm (f A)
  have hTB : T B = f A := by
    rw [← hT_std.coe_linearEquiv B]
    exact hT_std.linearEquiv.apply_symm_apply (f A)
  have hprof (t : ℝ) (e : SchattenClass p H) (he : e.op ∈ Umin H) :
      maxPhaseKernel p A (t • e) = maxPhaseKernel p B (t • e) := by
    have hte : t • e = (t : ℂ) • e := rfl
    rw [hte]
    have hact := hT_act (t : ℂ) e he
    calc maxPhaseKernel p A ((t : ℂ) • e)
        = maxPhaseKernel p (f A) (f ((t : ℂ) • e)) :=
            (isMaxPhaseIsometry_iff.mp hf A ((t : ℂ) • e)).symm
      _ = maxPhaseKernel p (f A) (T ((t : ℂ) • e)) := by
          rcases hact with h | h
          · rw [h]
          · rw [h, maxPhaseKernel_neg_right]
      _ = maxPhaseKernel p (T B) (T ((t : ℂ) • e)) := by rw [hTB]
      _ = maxPhaseKernel p B ((t : ℂ) • e) :=
          isMaxPhaseIsometry_iff.mp hT_std.isMaxPhaseIsometry B ((t : ℂ) • e)
  rcases eq_or_eq_neg_of_maxPhaseKernel_Umin_eq_hasFiniteRange hp0 hp1 hfinA hprof with
    hBA | hBA
  · left
    rw [← hTB, hBA]
  · right
    rw [← hTB, hBA, hT_std.map_neg A]

end FiniteRankCore

/-! ### 4. Equation (4.1): Preservation of Orthogonal $p$-Additivity (`eq:orth-additivity`) -/

section OrthAdditivity

/-- **Equation (4.1)** (`eq:orth-additivity`): for $0 < p < 1$, any max-phase isometry
preserves the $p$-additive norm identity on two-sided support-orthogonal pairs $A \perp_s B$. -/
theorem supportOrthogonal_map_add_sub_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {f : SchattenClass p H → SchattenClass p H}
    (hf : IsMaxPhaseIsometry p f) {A B : SchattenClass p H} (horth : SupportOrthogonal A B) :
    schattenQuasiNorm (f A + f B) ^ p = schattenQuasiNorm A ^ p + schattenQuasiNorm B ^ p ∧
      schattenQuasiNorm (f A - f B) ^ p = schattenQuasiNorm A ^ p + schattenQuasiNorm B ^ p := by
  have horth_f : SupportOrthogonal (f A) (f B) :=
    (hf.supportOrthogonal_iff hp0 hp1 A B).mpr horth
  rw [← hf.norm_map A, ← hf.norm_map B]
  exact ⟨(schattenQuasiNorm_add_rpow_eq_iff_supportOrthogonal hp0 hp1 (f A) (f B)).mpr horth_f,
    (schattenQuasiNorm_sub_rpow_eq_iff_supportOrthogonal hp0 hp1 (f A) (f B)).mpr horth_f⟩

end OrthAdditivity

/-! ### 5. Theorem 4.2, Remark 4.3, General Converse, and Borel Counterexample -/

section ContinuousAndRegularity

private lemma real_linIndep_self_I_smul {p : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {A : SchattenClass p H} (hA : A ≠ 0) :
    ∀ a b : ℝ, a • A + b • (Complex.I • A) = 0 → a = 0 ∧ b = 0 := by
  intro a b hab
  have hC : ((a : ℂ) + (b : ℂ) * Complex.I) • A = 0 := by
    calc ((a : ℂ) + (b : ℂ) * Complex.I) • A
        = (a : ℂ) • A + ((b : ℂ) * Complex.I) • A := add_smul _ _ _
      _ = a • A + b • (Complex.I • A) := by
          rw [mul_smul, Complex.coe_smul, Complex.coe_smul]
      _ = 0 := hab
  rcases smul_eq_zero.mp hC with hc | hA0
  · have hre := congrArg Complex.re hc
    have him := congrArg Complex.im hc
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at hre him
    exact ⟨hre, him⟩
  · exact absurd hA0 hA

private lemma seg_ne_zero {p : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {X Y : SchattenClass p H}
    (hind : ∀ a b : ℝ, a • X + b • Y = 0 → a = 0 ∧ b = 0) (t : ℝ) :
    (1 - t) • X + t • Y ≠ 0 := by
  intro h0
  obtain ⟨h1, h2⟩ := hind (1 - t) t h0
  linarith

private lemma hasFiniteRange_smul_clm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (c : ℂ) {T : H →L[ℂ] H}
    (hT : (T : H →ₗ[ℂ] H).HasFiniteRange) :
    ((c • T : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  rw [← ContinuousLinearMap.mem_finiteRankTwoSidedIdeal_iff] at hT ⊢
  have hmul : (c • (1 : H →L[ℂ] H)) * T = c • T := by ext x; simp
  rw [← hmul]
  exact (ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ H).mul_mem_left _ _ hT

private lemma seg_hasFiniteRange {p : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {X Y : SchattenClass p H}
    (hX : (X.op : H →ₗ[ℂ] H).HasFiniteRange) (hY : (Y.op : H →ₗ[ℂ] H).HasFiniteRange)
    (t : ℝ) :
    ((((1 - t) • X + t • Y : SchattenClass p H).op : H →L[ℂ] H) :
      H →ₗ[ℂ] H).HasFiniteRange := by
  rw [SchattenClass.op_add, SchattenClass.op_real_smul, SchattenClass.op_real_smul,
    ← ContinuousLinearMap.mem_finiteRankTwoSidedIdeal_iff]
  refine (ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ H).add_mem ?_ ?_
  · rw [ContinuousLinearMap.mem_finiteRankTwoSidedIdeal_iff, ← Complex.coe_smul]
    exact hasFiniteRange_smul_clm ((1 - t : ℝ) : ℂ) hX
  · rw [ContinuousLinearMap.mem_finiteRankTwoSidedIdeal_iff, ← Complex.coe_smul]
    exact hasFiniteRange_smul_clm (t : ℂ) hY

private lemma hasFiniteRange_I_smul {p : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : SchattenClass p H}
    (hA : (A.op : H →ₗ[ℂ] H).HasFiniteRange) :
    (((Complex.I • A).op : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  rw [SchattenClass.op_smul]
  exact hasFiniteRange_smul_clm Complex.I hA

private lemma seg_continuous {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X Y : SchattenClass p H) :
    let _ := schattenMetricSpace hp0 hp1 H
    Continuous (fun t : ℝ ↦ (1 - t) • X + t • Y) := by
  let _ := schattenMetricSpace hp0 hp1 H
  have _ : ContinuousAdd (SchattenClass p H) := continuousAdd_schattenClass hp0 hp1
  have _ : ContinuousSMul ℝ (SchattenClass p H) := continuousSMul_real_schattenClass hp0 hp1
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

/-- Path connectedness of the punctured finite-rank ideal in `SchattenClass p H` ($0 < p \le 1$)
via an explicit two-segment polygonal path on `[0, 2]`. -/
theorem exists_path_punctured_finiteRange {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : SchattenClass p H} (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (hAfin : (A.op : H →ₗ[ℂ] H).HasFiniteRange)
    (hBfin : (B.op : H →ₗ[ℂ] H).HasFiniteRange) :
    let _ := schattenMetricSpace hp0 hp1 H
    ∃ γ : ℝ → SchattenClass p H,
      ContinuousOn γ (Set.Icc 0 2) ∧
      γ 0 = A ∧ γ 2 = B ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2, γ t ≠ 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2, ((γ t).op : H →ₗ[ℂ] H).HasFiniteRange) := by
  classical
  let _ := schattenMetricSpace hp0 hp1 H
  by_cases hind : ∀ a b : ℝ, a • A + b • B = 0 → a = 0 ∧ b = 0
  · let γ : ℝ → SchattenClass p H := fun t ↦ if t ≤ 1 then (1 - t) • A + t • B else B
    have hcont1 : ContinuousOn γ (Set.Icc 0 1) :=
      (seg_continuous hp0 hp1 A B).continuousOn.congr fun t ht ↦ by simp [γ, ht.2]
    have hcont2 : ContinuousOn γ (Set.Icc 1 2) := by
      refine (continuousOn_const (c := B)).congr fun t ht ↦ ?_
      dsimp only [γ]
      split_ifs with ht1
      · have hteq : t = 1 := le_antisymm ht1 ht.1
        subst hteq
        simp
      · rfl
    have hcover : Set.Icc (0 : ℝ) 2 = Set.Icc 0 1 ∪ Set.Icc 1 2 :=
      (Set.Icc_union_Icc_eq_Icc zero_le_one one_le_two).symm
    refine ⟨γ, ?_, by simp [γ], by norm_num [γ], fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · rw [hcover]
      exact hcont1.union_of_isClosed hcont2 isClosed_Icc isClosed_Icc
    · dsimp only [γ]
      split_ifs
      · exact seg_ne_zero hind t
      · exact hB0
    · dsimp only [γ]
      split_ifs
      · exact seg_hasFiniteRange hAfin hBfin t
      · exact hBfin
  · push Not at hind
    obtain ⟨a, b, hab, hne⟩ := hind
    have hb_ne : b ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero] at hab
      rcases smul_eq_zero.mp hab with ha | hA_zero
      · exact hne ha rfl
      · exact hA0 hA_zero
    have ha_ne : a ≠ 0 := by
      intro ha0
      rw [ha0, zero_smul, zero_add] at hab
      rcases smul_eq_zero.mp hab with hb | hB_zero
      · exact hb_ne hb
      · exact hB0 hB_zero
    let C : SchattenClass p H := Complex.I • A
    have hC0 : C ≠ 0 := by
      intro h0
      rcases smul_eq_zero.mp h0 with hI | hA_zero
      · exact Complex.I_ne_zero hI
      · exact hA0 hA_zero
    have hCfin : (C.op : H →ₗ[ℂ] H).HasFiniteRange := hasFiniteRange_I_smul hAfin
    have hindAC : ∀ u v : ℝ, u • A + v • C = 0 → u = 0 ∧ v = 0 :=
      real_linIndep_self_I_smul hA0
    have hB_eq : B = (-a / b) • A := by
      have h1 : b • B = (-a) • A := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_right hab
      calc B = (b⁻¹ * b) • B := by rw [inv_mul_cancel₀ hb_ne, one_smul]
        _ = b⁻¹ • (b • B) := mul_smul _ _ _
        _ = b⁻¹ • ((-a) • A) := by rw [h1]
        _ = (-a / b) • A := by rw [smul_smul, div_eq_mul_inv, mul_comm]
    have hindCB : ∀ u v : ℝ, u • C + v • B = 0 → u = 0 ∧ v = 0 := by
      intro u v huv
      have h1 : (v * (-a / b)) • A + u • C = 0 := by
        calc (v * (-a / b)) • A + u • C
            = v • ((-a / b) • A) + u • C := by rw [mul_smul]
          _ = u • C + v • B := by rw [← hB_eq, add_comm]
          _ = 0 := huv
      obtain ⟨hva, hu0⟩ := hindAC (v * (-a / b)) u h1
      have hdiv_ne : -a / b ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha_ne) hb_ne
      exact ⟨hu0, (mul_eq_zero.mp hva).resolve_right hdiv_ne⟩
    let γ : ℝ → SchattenClass p H := fun t ↦
      if t ≤ 1 then (1 - t) • A + t • C else (1 - (t - 1)) • C + (t - 1) • B
    have hcont1 : ContinuousOn γ (Set.Icc 0 1) :=
      (seg_continuous hp0 hp1 A C).continuousOn.congr fun t ht ↦ by simp [γ, ht.2]
    have hcont2 : ContinuousOn γ (Set.Icc 1 2) := by
      have hcomp : Continuous (fun t : ℝ ↦ (1 - (t - 1)) • C + (t - 1) • B) :=
        (seg_continuous hp0 hp1 C B).comp (continuous_id.sub continuous_const)
      refine hcomp.continuousOn.congr fun t ht ↦ ?_
      dsimp only [γ]
      split_ifs with ht1
      · have hteq : t = 1 := le_antisymm ht1 ht.1
        subst hteq
        simp
      · rfl
    have hcover : Set.Icc (0 : ℝ) 2 = Set.Icc 0 1 ∪ Set.Icc 1 2 :=
      (Set.Icc_union_Icc_eq_Icc zero_le_one one_le_two).symm
    refine ⟨γ, ?_, by simp [γ], by norm_num [γ], fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · rw [hcover]
      exact hcont1.union_of_isClosed hcont2 isClosed_Icc isClosed_Icc
    · dsimp only [γ]
      split_ifs
      · exact seg_ne_zero hindAC t
      · exact seg_ne_zero hindCB (t - 1)
    · dsimp only [γ]
      split_ifs
      · exact seg_hasFiniteRange hAfin hCfin t
      · exact seg_hasFiniteRange hCfin hBfin (t - 1)

/-- **Remark 4.3** (`rem:weaker-regularity`): for $0 < p < 1$ and $\dim H \ge 2$, any surjective
max-phase isometry $f : \mathcal{S}_p(H) \to \mathcal{S}_p(H)$ that is continuous on the
punctured class $\mathcal{S}_p(H) \setminus \{0\}$ and sequentially continuous along finite-rank
approximations has the global form $f(A) = \delta T(A)$ for a standard real-linear Schatten
isometry $T$ and a constant $\delta \in \{-1, 1\}$. -/
theorem thm_continuous_of_punctured_and_seq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hrank : 2 ≤ Module.rank ℂ H)
    {f : SchattenClass p H → SchattenClass p H}
    (hf : IsMaxPhaseIsometry p f) (hsurj : Function.Surjective f)
    (hf_punct : let _ := schattenMetricSpace hp0 hp1.le H
      ContinuousOn f {A : SchattenClass p H | A ≠ 0})
    (hf_seq : ∀ (A : SchattenClass p H) (seq : ℕ → SchattenClass p H),
      (∀ k : ℕ, ((seq k).op : H →ₗ[ℂ] H).HasFiniteRange) →
      Tendsto (fun k ↦ schattenQuasiNorm (seq k - A)) atTop (𝓝 0) →
      Tendsto (fun k ↦ schattenQuasiNorm (f (seq k) - f A)) atTop (𝓝 0)) :
    ∃ T : SchattenClass p H → SchattenClass p H,
      IsStandardSchattenIsometry T ∧
      ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ ∀ A : SchattenClass p H, f A = δ • T A := by
  classical
  let _ := schattenMetricSpace hp0 hp1.le H
  have _ : ContinuousNeg (SchattenClass p H) := continuousNeg_schattenClass hp0 hp1.le
  have _ : ContinuousSMul ℝ (SchattenClass p H) := continuousSMul_real_schattenClass hp0 hp1.le
  obtain ⟨T, hT_std, hT_fin, _, _, _⟩ := thm_finite_rank_core hp0 hp1 hrank hf hsurj
  have hnt : Nontrivial H := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    rw [rank_subsingleton'] at hrank
    norm_num at hrank
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let u₀ : H := (‖x₀‖⁻¹ : ℂ) • x₀
  have hu₀ : ‖u₀‖ = 1 := by
    simp [u₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
  let A₀ : SchattenClass p H := mkRankOne hp0 u₀ u₀
  have hA₀_norm : schattenQuasiNorm A₀ = 1 := by
    rw [schattenQuasiNorm_mkRankOne hp0 u₀ u₀, hu₀, mul_one]
  have hA₀_ne : A₀ ≠ 0 := by
    rw [ne_eq, ← schattenQuasiNorm_eq_zero_iff, hA₀_norm]
    exact one_ne_zero
  have hA₀_fin : (A₀.op : H →ₗ[ℂ] H).HasFiniteRange := by
    rw [op_mkRankOne]
    exact ContinuousLinearMap.hasFiniteRange_smulRight (innerSL ℂ u₀) u₀
  let δ : ℝ := if f A₀ = T A₀ then 1 else -1
  have hδ_val : δ = 1 ∨ δ = -1 := by
    dsimp only [δ]
    split_ifs <;> simp
  have hfin_eq : ∀ B : SchattenClass p H, (B.op : H →ₗ[ℂ] H).HasFiniteRange → f B = δ • T B := by
    intro B hB_fin
    by_cases hB0 : B = 0
    · subst hB0
      rw [hf.map_zero, hT_std.map_zero, smul_zero]
    · obtain ⟨γ, hγ_cont, hγ0, hγ2, hγ_ne, hγ_fin⟩ :=
        exists_path_punctured_finiteRange hp0 hp1.le hA₀_ne hB0 hA₀_fin hB_fin
      let S₁ : Set ℝ := Set.Icc 0 2 ∩ {t : ℝ | f (γ t) = T (γ t)}
      let S₂ : Set ℝ := Set.Icc 0 2 ∩ {t : ℝ | f (γ t) = -T (γ t)}
      have hT_cont : Continuous T := continuous_isStandardSchattenIsometry hp0 hp1.le hT_std
      have hfγ_cont : ContinuousOn (fun t ↦ f (γ t)) (Set.Icc 0 2) :=
        hf_punct.comp hγ_cont fun t ht ↦ hγ_ne t ht
      have hTγ_cont : ContinuousOn (fun t ↦ T (γ t)) (Set.Icc 0 2) :=
        hT_cont.continuousOn.comp hγ_cont (Set.mapsTo_univ _ _)
      have hS₁_closed : IsClosed S₁ := by
        have hpair : ContinuousOn (fun t : ℝ ↦ (f (γ t), T (γ t))) (Set.Icc 0 2) :=
          hfγ_cont.prodMk hTγ_cont
        have heq : S₁ = Set.Icc 0 2 ∩
            (fun t : ℝ ↦ (f (γ t), T (γ t))) ⁻¹' Set.diagonal (SchattenClass p H) := by
          ext t
          simp [S₁, Set.mem_diagonal_iff]
        rw [heq]
        exact hpair.preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
      have hS₂_closed : IsClosed S₂ := by
        have hpair : ContinuousOn (fun t : ℝ ↦ (f (γ t), -T (γ t))) (Set.Icc 0 2) :=
          hfγ_cont.prodMk (continuous_neg.continuousOn.comp hTγ_cont (Set.mapsTo_univ _ _))
        have heq : S₂ = Set.Icc 0 2 ∩
            (fun t : ℝ ↦ (f (γ t), -T (γ t))) ⁻¹' Set.diagonal (SchattenClass p H) := by
          ext t
          simp [S₂, Set.mem_diagonal_iff]
        rw [heq]
        exact hpair.preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
      have hsub_union : Set.Icc (0 : ℝ) 2 ⊆ S₁ ∪ S₂ := by
        intro t ht
        rcases hT_fin (γ t) (hγ_fin t ht) with h | h
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr ⟨ht, h⟩
      have hdisj : Disjoint S₁ S₂ := by
        rw [Set.disjoint_left]
        intro t ⟨ht, h1⟩ ⟨_, h2⟩
        have hT0 : T (γ t) = 0 := by
          have hadd : T (γ t) + T (γ t) = 0 := by
            calc T (γ t) + T (γ t) = f (γ t) + T (γ t) := by rw [h1]
              _ = -T (γ t) + T (γ t) := by rw [h2]
              _ = 0 := neg_add_cancel _
          rw [← two_smul ℝ (T (γ t))] at hadd
          exact (smul_eq_zero.mp hadd).resolve_left two_ne_zero
        have hγ0' : γ t = 0 := hT_std.bijective.injective (hT0.trans hT_std.map_zero.symm)
        exact hγ_ne t ht hγ0'
      have hconn : Set.Icc (0 : ℝ) 2 ⊆ S₁ ∨ Set.Icc (0 : ℝ) 2 ⊆ S₂ :=
        (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_Icc).mp isPreconnected_Icc
          S₁ S₂ hS₁_closed hS₂_closed hsub_union hdisj
      have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
      have h2_mem : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
      rcases hconn with hsub₁ | hsub₂
      · have h0_eq : f A₀ = T A₀ := by simpa [hγ0] using (hsub₁ h0_mem).2
        have h2_eq : f B = T B := by simpa [hγ2] using (hsub₁ h2_mem).2
        have hδ1 : δ = 1 := ite_eq_left_iff.mpr fun h ↦ absurd h0_eq h
        rw [hδ1, one_smul, h2_eq]
      · have h0_neg : f A₀ = -T A₀ := by simpa [hγ0] using (hsub₂ h0_mem).2
        have h2_neg : f B = -T B := by simpa [hγ2] using (hsub₂ h2_mem).2
        have h0_ne : f A₀ ≠ T A₀ := by
          intro h0_eq
          have hT0 : T A₀ = 0 := by
            have hadd : T A₀ + T A₀ = 0 := by
              calc T A₀ + T A₀ = f A₀ + T A₀ := by rw [h0_eq]
                _ = -T A₀ + T A₀ := by rw [h0_neg]
                _ = 0 := neg_add_cancel _
            rw [← two_smul ℝ (T A₀)] at hadd
            exact (smul_eq_zero.mp hadd).resolve_left two_ne_zero
          exact hA₀_ne (hT_std.bijective.injective (hT0.trans hT_std.map_zero.symm))
        have hδm1 : δ = -1 := ite_eq_right_iff.mpr fun h ↦ absurd h h0_ne
        rw [hδm1, neg_one_smul, h2_neg]
  refine ⟨T, hT_std, δ, hδ_val, fun A ↦ ?_⟩
  obtain ⟨seq, hseq_fin, hseq_lim⟩ := exists_seq_hasFiniteRange_tendsto_schatten hp0 A
  have hf_lim : Tendsto (fun k ↦ f (seq k)) atTop (𝓝 (f A)) :=
    (tendsto_schattenMetric_iff_norm_sub_tendsto_zero hp0 hp1.le).mpr
      (hf_seq A seq hseq_fin hseq_lim)
  have hT_lim : Tendsto (fun k ↦ δ • T (seq k)) atTop (𝓝 (δ • T A)) := by
    have hseq_m : Tendsto seq atTop (𝓝 A) :=
      (tendsto_schattenMetric_iff_norm_sub_tendsto_zero hp0 hp1.le).mpr hseq_lim
    have hcont_δT : Continuous (fun X : SchattenClass p H ↦ δ • T X) :=
      (continuous_isStandardSchattenIsometry hp0 hp1.le hT_std).const_smul δ
    exact hcont_δT.continuousAt.tendsto.comp hseq_m
  have hcongr : (fun k ↦ f (seq k)) = fun k ↦ δ • T (seq k) :=
    funext fun k ↦ hfin_eq (seq k) (hseq_fin k)
  rw [hcongr] at hf_lim
  exact tendsto_nhds_unique hf_lim hT_lim

/-- **Theorem 4.2** (`thm:continuous`, `eq:continuous-form`): every continuous surjective
max-phase isometry $f : \mathcal{S}_p(H) \to \mathcal{S}_p(H)$ ($0 < p < 1$, $\dim H \ge 2$)
has the global form $f(A) = \delta T(A)$ for a standard real-linear Schatten isometry $T$ and
a constant $\delta \in \{-1, 1\}$. -/
theorem thm_continuous {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hrank : 2 ≤ Module.rank ℂ H)
    {f : SchattenClass p H → SchattenClass p H}
    (hf : IsMaxPhaseIsometry p f) (hsurj : Function.Surjective f)
    (hf_cont : let _ := schattenMetricSpace hp0 hp1.le H; Continuous f) :
    ∃ T : SchattenClass p H → SchattenClass p H,
      IsStandardSchattenIsometry T ∧
      ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ ∀ A : SchattenClass p H, f A = δ • T A := by
  let _ := schattenMetricSpace hp0 hp1.le H
  refine thm_continuous_of_punctured_and_seq hp0 hp1 hrank hf hsurj hf_cont.continuousOn
    fun A seq _ hseq_lim ↦ ?_
  have hseq_m : Tendsto seq atTop (𝓝 A) :=
    (tendsto_schattenMetric_iff_norm_sub_tendsto_zero hp0 hp1.le).mpr hseq_lim
  exact (tendsto_schattenMetric_iff_norm_sub_tendsto_zero hp0 hp1.le).mp
    (hf_cont.continuousAt.tendsto.comp hseq_m)

/-- **General converse** (Section 4): on an arbitrary complete complex Hilbert space $H$, for any
standard real-linear Schatten isometry $T$ and any even sign function
$\varepsilon : \mathcal{S}_p(H) \to \{-1, 1\}$, the map $A \mapsto \varepsilon(A) T(A)$ is a
surjective max-phase isometry. -/
theorem isMaxPhaseIsometry_even_smul_standard {p : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : SchattenClass p H → SchattenClass p H} (hT : IsStandardSchattenIsometry T)
    {ε : SchattenClass p H → ℝ} (hε_val : ∀ A, ε A = 1 ∨ ε A = -1)
    (hε_even : ∀ A, ε (-A) = ε A) :
    IsMaxPhaseIsometry p (fun A ↦ ε A • T A) ∧ Function.Surjective (fun A ↦ ε A • T A) := by
  constructor
  · rw [isMaxPhaseIsometry_iff]
    intro A B
    rw [maxPhaseKernel_def, maxPhaseKernel_def]
    rcases hε_val A with hA | hA <;> rcases hε_val B with hB | hB
    · have h1 : (1 : ℝ) • T A + (1 : ℝ) • T B = T (A + B) := by
        rw [one_smul, one_smul, hT.map_add]
      have h2 : (1 : ℝ) • T A - (1 : ℝ) • T B = T (A - B) := by
        rw [one_smul, one_smul, hT.map_sub]
      rw [hA, hB, h1, h2, hT.norm_map, hT.norm_map]
    · have h1 : (1 : ℝ) • T A + (-1 : ℝ) • T B = T (A - B) := by
        rw [one_smul, neg_one_smul, ← sub_eq_add_neg, hT.map_sub]
      have h2 : (1 : ℝ) • T A - (-1 : ℝ) • T B = T (A + B) := by
        rw [one_smul, neg_one_smul, sub_neg_eq_add, hT.map_add]
      rw [hA, hB, h1, h2, hT.norm_map, hT.norm_map, max_comm]
    · have h1 : (-1 : ℝ) • T A + (1 : ℝ) • T B = -T (A - B) := by
        rw [neg_one_smul, one_smul, hT.map_sub, neg_sub, sub_eq_add_neg, add_comm]
      have h2 : (-1 : ℝ) • T A - (1 : ℝ) • T B = -T (A + B) := by
        rw [neg_one_smul, one_smul, hT.map_add, neg_add, sub_eq_add_neg]
      rw [hA, hB, h1, h2, schattenQuasiNorm_neg, schattenQuasiNorm_neg,
        hT.norm_map, hT.norm_map, max_comm]
    · have h1 : (-1 : ℝ) • T A + (-1 : ℝ) • T B = -T (A + B) := by
        rw [neg_one_smul, neg_one_smul, hT.map_add, neg_add]
      have h2 : (-1 : ℝ) • T A - (-1 : ℝ) • T B = -T (A - B) := by
        rw [neg_one_smul, neg_one_smul, hT.map_sub, neg_sub, sub_neg_eq_add, add_comm,
          ← sub_eq_add_neg]
      rw [hA, hB, h1, h2, schattenQuasiNorm_neg, schattenQuasiNorm_neg,
        hT.norm_map, hT.norm_map]
  · intro Y
    obtain ⟨A, rfl⟩ := hT.bijective.surjective Y
    rcases hε_val A with hA | hA
    · refine ⟨A, ?_⟩
      dsimp only
      rw [hA, one_smul]
    · refine ⟨-A, ?_⟩
      dsimp only
      rw [hε_even A, hA, hT.map_neg, neg_one_smul, neg_neg]

/-- **Remark 4.3 (Borel measurability)**: if $\varepsilon : \mathcal{S}_p(H) \to \{-1, 1\}$ is
an even Borel-measurable sign function wrt the Borel $\sigma$-algebra induced by
`schattenMetricSpace`, then $A \mapsto \varepsilon(A) T(A)$ is a Borel-measurable surjective
max-phase isometry. -/
theorem measurable_even_smul_standard {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : SchattenClass p H → SchattenClass p H} (hT : IsStandardSchattenIsometry T)
    {ε : SchattenClass p H → ℝ} (hε_val : ∀ A, ε A = 1 ∨ ε A = -1)
    (hε_even : ∀ A, ε (-A) = ε A)
    (hε_meas : let _ := schattenMetricSpace hp0 hp1 H
      let _ : MeasurableSpace (SchattenClass p H) := borel (SchattenClass p H)
      Measurable ε) :
    let _ := schattenMetricSpace hp0 hp1 H
    let _ : MeasurableSpace (SchattenClass p H) := borel (SchattenClass p H)
    Measurable (fun A ↦ ε A • T A) ∧
      IsMaxPhaseIsometry p (fun A ↦ ε A • T A) ∧
      Function.Surjective (fun A ↦ ε A • T A) := by
  classical
  let _ := schattenMetricSpace hp0 hp1 H
  let _ : MeasurableSpace (SchattenClass p H) := borel (SchattenClass p H)
  have _ : BorelSpace (SchattenClass p H) := ⟨rfl⟩
  have _ : ContinuousNeg (SchattenClass p H) := continuousNeg_schattenClass hp0 hp1
  have hS_meas : MeasurableSet (ε ⁻¹' {(1 : ℝ)}) := hε_meas (measurableSet_singleton 1)
  have hT_meas : Measurable T := (continuous_isStandardSchattenIsometry hp0 hp1 hT).measurable
  have hnegT_meas : Measurable (fun A ↦ -T A) :=
    ((continuous_isStandardSchattenIsometry hp0 hp1 hT).neg).measurable
  have heq : (fun A ↦ ε A • T A) = fun A ↦ if A ∈ ε ⁻¹' {(1 : ℝ)} then T A else -T A := by
    funext A
    rcases hε_val A with hA | hA
    · have hmem : A ∈ ε ⁻¹' {(1 : ℝ)} := by rw [Set.mem_preimage, Set.mem_singleton_iff, hA]
      rw [hA, one_smul, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    · have hnmem : A ∉ ε ⁻¹' {(1 : ℝ)} := by
        rw [Set.mem_preimage, Set.mem_singleton_iff, hA]
        norm_num
      rw [hA, neg_one_smul, ite_eq_right_iff.mpr fun h ↦ absurd h hnmem]
  have hf_meas : Measurable (fun A ↦ ε A • T A) := by
    rw [heq]
    exact Measurable.ite hS_meas hT_meas hnegT_meas
  exact ⟨hf_meas, isMaxPhaseIsometry_even_smul_standard hT hε_val hε_even⟩

/-- **Remark 4.3 (discontinuous Borel counterexample)**: measurability alone cannot eliminate the
pointwise sign: on any complex Hilbert space $H$ with $\dim H \ge 2$ and any $0 < p \le 1$, the
even Borel sign $\varepsilon(A) = 1$ if $\|A\|_p \ge 1$ else $-1$ produces a Borel-measurable
surjective max-phase isometry that is discontinuous at a rank-one partial isometry. -/
theorem exists_discontinuous_borel_isMaxPhaseIsometry {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hrank : 2 ≤ Module.rank ℂ H) :
    let _ := schattenMetricSpace hp0 hp1 H
    let _ : MeasurableSpace (SchattenClass p H) := borel (SchattenClass p H)
    ∃ f : SchattenClass p H → SchattenClass p H,
      Measurable f ∧
      IsMaxPhaseIsometry p f ∧
      Function.Surjective f ∧
      ¬ Continuous f := by
  classical
  let _ := schattenMetricSpace hp0 hp1 H
  let _ : MeasurableSpace (SchattenClass p H) := borel (SchattenClass p H)
  have _ : BorelSpace (SchattenClass p H) := ⟨rfl⟩
  have _ : ContinuousNeg (SchattenClass p H) := continuousNeg_schattenClass hp0 hp1
  have _ : ContinuousSMul ℝ (SchattenClass p H) := continuousSMul_real_schattenClass hp0 hp1
  let ε : SchattenClass p H → ℝ := fun A ↦ if 1 ≤ schattenQuasiNorm A then 1 else -1
  have hε_val (A : SchattenClass p H) : ε A = 1 ∨ ε A = -1 := by
    dsimp only [ε]
    split_ifs <;> simp
  have hε_even (A : SchattenClass p H) : ε (-A) = ε A := by
    dsimp only [ε]
    rw [schattenQuasiNorm_neg]
  have hε_meas : Measurable ε := by
    have hpre : MeasurableSet
        ((schattenQuasiNorm : SchattenClass p H → ℝ) ⁻¹' Set.Ici (1 : ℝ)) :=
      (continuous_schattenQuasiNorm hp0 hp1 (H := H)).measurable isClosed_Ici.measurableSet
    have heq : ε = fun A ↦
        if A ∈ (schattenQuasiNorm : SchattenClass p H → ℝ) ⁻¹' Set.Ici (1 : ℝ) then 1 else -1 := rfl
    rw [heq]
    exact Measurable.ite hpre measurable_const measurable_const
  let T : SchattenClass p H → SchattenClass p H := stdUnitaryMap p (.refl ℂ H) (.refl ℂ H)
  have hT_std : IsStandardSchattenIsometry T :=
    isStandardSchattenIsometry_iff.mpr (Or.inl ⟨.refl ℂ H, .refl ℂ H, rfl⟩)
  obtain ⟨hf_meas, hf_iso, hf_surj⟩ :=
    measurable_even_smul_standard hp0 hp1 hT_std hε_val hε_even hε_meas
  refine ⟨fun A ↦ ε A • T A, hf_meas, hf_iso, hf_surj, fun hf_cont ↦ ?_⟩
  have hnt : Nontrivial H := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    rw [rank_subsingleton'] at hrank
    norm_num at hrank
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let u₀ : H := (‖x₀‖⁻¹ : ℂ) • x₀
  have hu₀ : ‖u₀‖ = 1 := by
    simp [u₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
  let A₀ : SchattenClass p H := mkRankOne hp0 u₀ u₀
  have hA₀_norm : schattenQuasiNorm A₀ = 1 := by
    rw [schattenQuasiNorm_mkRankOne hp0 u₀ u₀, hu₀, mul_one]
  let seq : ℕ → SchattenClass p H := fun k ↦ (1 - (1 : ℝ) / (k + 2 : ℕ)) • A₀
  have hseq_lim : Tendsto seq atTop (𝓝 A₀) := by
    have hcoeff : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / (k + 2 : ℕ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero, Nat.cast_add, Nat.cast_ofNat] using tendsto_const_nhds.sub hinv
    simpa only [one_smul] using hcoeff.smul (tendsto_const_nhds (x := A₀))
  have hf_at : Tendsto (fun k ↦ ε (seq k) • T (seq k)) atTop (𝓝 (ε A₀ • T A₀)) :=
    hf_cont.continuousAt.tendsto.comp hseq_lim
  have hε_A₀ : ε A₀ = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hA₀_norm.ge h
  have hε_seq (k : ℕ) : ε (seq k) = -1 := by
    dsimp only [ε, seq]
    refine ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ?_)
    have hk_pos : (0 : ℝ) ≤ 1 - 1 / (k + 2 : ℕ) := by
      have h1 : (1 : ℝ) / (k + 2 : ℕ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        norm_cast
        omega
      linarith
    have hlt : 1 - (1 : ℝ) / (k + 2 : ℕ) < 1 := by
      have hpos : (0 : ℝ) < 1 / (k + 2 : ℕ) := by positivity
      linarith
    rwa [schattenQuasiNorm_real_smul, abs_of_nonneg hk_pos, hA₀_norm, mul_one]
  have hf_neg_lim : Tendsto (fun k ↦ ε (seq k) • T (seq k)) atTop (𝓝 (-T A₀)) := by
    have hT_cont := continuous_isStandardSchattenIsometry hp0 hp1 hT_std
    have hneg_lim : Tendsto (fun k ↦ -T (seq k)) atTop (𝓝 (-T A₀)) :=
      (hT_cont.neg).continuousAt.tendsto.comp hseq_lim
    refine hneg_lim.congr fun k ↦ ?_
    rw [hε_seq k, neg_one_smul]
  have heq_lim := tendsto_nhds_unique hf_at hf_neg_lim
  rw [hε_A₀, one_smul] at heq_lim
  have hT_self : T A₀ = A₀ := by
    apply SchattenClass.ext
    ext x
    simp [T]
  rw [hT_self] at heq_lim
  have hA₀_zero : A₀ = 0 := by
    have hadd : A₀ + A₀ = 0 := by
      calc A₀ + A₀ = A₀ + (-A₀) := by conv_rhs => rw [← heq_lim]
        _ = 0 := add_neg_cancel _
    rw [← two_smul ℝ A₀] at hadd
    exact (smul_eq_zero.mp hadd).resolve_left two_ne_zero
  rw [hA₀_zero, schattenQuasiNorm_zero] at hA₀_norm
  exact zero_ne_one hA₀_norm

end ContinuousAndRegularity

/-! ### 6. Infinite-Dimensional Non-Vacuity on `lp (fun _ : ℕ ↦ ℂ) 2` -/

section NonVacuityL2

/-- The canonical separable Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$ has complex dimension at
least $2$ (indeed, it is infinite-dimensional). -/
theorem two_le_rank_l2_nat_complex :
    2 ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  by_contra hlt
  have hlt2 : Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) < 2 := lt_of_not_ge hlt
  have hlt_aleph : Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) < Cardinal.aleph0 :=
    hlt2.trans (Cardinal.natCast_lt_aleph0 (n := 2))
  let b := Module.Basis.ofVectorSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
  rw [← b.mk_eq_rank'', Cardinal.lt_aleph0_iff_finite] at hlt_aleph
  exact lp.not_finiteDimensional_l2_nat_complex (Module.Finite.of_basis b)

/-- Explicit infinite-dimensional witness for Theorem 4.2: on `SchattenClass (1 / 2) ℓ²(ℕ, ℂ)`,
the negation of the identity standard unitary map
`A ↦ (-1 : ℝ) • stdUnitaryMap (1 / 2) (.refl ℂ H) (.refl ℂ H) A` is a continuous surjective
max-phase isometry. -/
theorem l2_nat_complex_continuous_isMaxPhaseIsometry_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let f : SchattenClass (1 / 2) H → SchattenClass (1 / 2) H :=
      fun A ↦ (-1 : ℝ) • stdUnitaryMap (1 / 2) (.refl ℂ H) (.refl ℂ H) A
    let _ := schattenMetricSpace (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) H
    IsMaxPhaseIsometry (1 / 2) f ∧
    Function.Surjective f ∧
    Continuous f ∧
    (∃ T : SchattenClass (1 / 2) H → SchattenClass (1 / 2) H,
      IsStandardSchattenIsometry T ∧
      ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ ∀ A, f A = δ • T A) := by
  intro H f
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  let _ := schattenMetricSpace hp0 hp1.le H
  have _ : ContinuousSMul ℝ (SchattenClass (1 / 2) H) :=
    continuousSMul_real_schattenClass hp0 hp1.le
  let T : SchattenClass (1 / 2) H → SchattenClass (1 / 2) H :=
    stdUnitaryMap (1 / 2) (.refl ℂ H) (.refl ℂ H)
  have hT_std : IsStandardSchattenIsometry T :=
    isStandardSchattenIsometry_iff.mpr (Or.inl ⟨.refl ℂ H, .refl ℂ H, rfl⟩)
  obtain ⟨hf_iso, hf_surj⟩ := isMaxPhaseIsometry_even_smul_standard hT_std
    (ε := fun _ ↦ (-1 : ℝ)) (fun _ ↦ Or.inr rfl) (fun _ ↦ rfl)
  have hf_cont : Continuous f :=
    (continuous_isStandardSchattenIsometry hp0 hp1.le hT_std).const_smul (-1 : ℝ)
  exact ⟨hf_iso, hf_surj, hf_cont, thm_continuous hp0 hp1 two_le_rank_l2_nat_complex
    hf_iso hf_surj hf_cont⟩

/-- Explicit infinite-dimensional witness for Remark 4.3: on `SchattenClass (1 / 2) ℓ²(ℕ, ℂ)`,
there exists a Borel-measurable discontinuous surjective max-phase isometry. -/
theorem l2_nat_complex_borel_discontinuous_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let _ := schattenMetricSpace (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) H
    let _ : MeasurableSpace (SchattenClass (1 / 2) H) := borel (SchattenClass (1 / 2) H)
    ∃ f : SchattenClass (1 / 2) H → SchattenClass (1 / 2) H,
      Measurable f ∧
      IsMaxPhaseIsometry (1 / 2) f ∧
      Function.Surjective f ∧
      ¬ Continuous f :=
  exists_discontinuous_borel_isMaxPhaseIsometry
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) two_le_rank_l2_nat_complex

end NonVacuityL2

end Papers.arxiv_2610_13271
