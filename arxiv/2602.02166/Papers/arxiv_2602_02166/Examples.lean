module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, "On the strength of
   connectedness of unions of random graphs", arXiv:2602.02166,
   https://arxiv.org/abs/2602.02166. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2602_02166.Connectivity
public import Papers.arxiv_2602_02166.Defs
public import Papers.arxiv_2602_02166.Examples.BernoulliGraph
public import Papers.arxiv_2602_02166.Expansion
public import Papers.arxiv_2602_02166.IsolatedPoisson
public import Papers.arxiv_2602_02166.KConnectivity

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Connectivity and `k`-Connectivity Conditions for Random Graph Community Examples

This module formalizes the two random-community union models from Section 1 and Section 2.2 of
Bloznelis (`arXiv:2602.02166`): deterministic graphs embedded via uniform random injections, and
Bernoulli random communities of random sizes and edge densities (connectivity threshold with
`\lambda'_N`, `k`-connectivity minimal positive degree conditions, moment bound, end-to-end
vertex-connectivity thresholds, and sharp counterexample at `(Y_1, Q_1) ≡ (3, 1)`).

## Main declarations

* **Deterministic graph embeddings**: `nonIsolatedCount_eq_card_of_vertDeg_pos`,
  `two_le_card_of_vertDeg_pos`, `example1_alphaVal_eq_one`, `example1_kappaVal_eq`,
  `example1_lambdaVal_zero_eq`, `example1_uniformlyIntegrableXLogX`,
  `example1_connectivity_threshold`.
* **Bernoulli community connectivity**: `kappaPrime`, `lambdaPrime`,
  `integrable_kappaPrime_integrand`, `example2_uniformlyIntegrableXLogX`,
  `example2_tendsto_alphaVal`, `example2_liminf_alphaVal_pos`,
  `example2_kappaPrime_sub_kappaVal_isLittleO`, `example2_tendsto_lambdaVal_sub_lambdaPrime`,
  `example2_connectivity_threshold`.
* **Bernoulli community `k`-connectivity & counterexample**:
  `example2_kConn_deg_case1_eventually`, `example2_kConn_deg_case1`, `example2MinDeg`,
  `one_le_example2MinDeg`, `example2_kappaDegVal_eq_zero_of_lt`, `example2_kConn_deg_case2`,
  `example2_moment_bound`, `example2_moment_isBoundedUnder`,
  `example2_kConnectivity_threshold_case1`, `example2_kConnectivity_threshold_case2`,
  `example2_literal_min_degree_counterexample`.

## Source correspondence

Source file: `connect_general_2026-02-11.tex`

* Section 1 (`Example 1`, lines 159–175 & 331–338): `example1_alphaVal_eq_one`,
  `example1_kappaVal_eq`, `example1_lambdaVal_zero_eq`, `example1_uniformlyIntegrableXLogX`,
  `example1_connectivity_threshold`.
* Section 1 & Section 2.2 (`Example 2` connectivity, lines 340–356 & 1441–1575): `kappaPrime`,
  `lambdaPrime`, `example2_uniformlyIntegrableXLogX`, `example2_liminf_alphaVal_pos`,
  `example2_kappaPrime_sub_kappaVal_isLittleO`, `example2_connectivity_threshold`.
* Section 1 (`Example 2` `k`-connectivity, lines 442–453): `example2_kConn_deg_case1`,
  `example2MinDeg`, `example2_kConn_deg_case2`, `example2_moment_bound`,
  `example2_kConnectivity_threshold_case1`, `example2_kConnectivity_threshold_case2`,
  `example2_literal_min_degree_counterexample`.

## Formalization Notes

In Section 1 (`Example 2`, line 450), for `\mathbf{P}\{Y_1 ≥ 3, Q_1 ∈ (0, 1)\} = 0` the source
writes `a = \min\{t ≥ 1 : \mathbf{P}\{Y_1 = t\}\}`, omitting the clique degree shift `t - 1` and
positive-density condition `Q_1 > 0` (`example2MinDeg` uses
`\mathbf{P}\{Y_1 = t + 1, Q_1 > 0\} > 0`, with counterexample
`example2_literal_min_degree_counterexample` at `(Y_1, Q_1) ≡ (3, 1)`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics BigOperators ENNReal Finset Topology

namespace Papers.arxiv_2602_02166

private lemma integrable_finGraph {r : ℕ} {μ : Measure (SimpleGraph (Fin r))}
    [IsFiniteMeasure μ] (f : SimpleGraph (Fin r) → ℝ) : Integrable f μ :=
  integrable_of_simpleGraph (G := fun H ↦ H) measurable_id f

private lemma integral_dirac_finGraph {r : ℕ} (f : SimpleGraph (Fin r) → ℝ)
    (G₀ : SimpleGraph (Fin r)) : ∫ G, f G ∂Measure.dirac G₀ = f G₀ :=
  integral_dirac' f G₀ (measurable_of_simpleGraph f).stronglyMeasurable

private lemma integral_finGraph_le_const {r : ℕ} {μ : Measure (SimpleGraph (Fin r))}
    [IsProbabilityMeasure μ] {f : SimpleGraph (Fin r) → ℝ} {B : ℝ} (hf : ∀ G, f G ≤ B) :
    ∫ G, f G ∂μ ≤ B :=
  (integral_mono (integrable_finGraph f) (integrable_const B) hf).trans
    (by rw [integral_const, smul_eq_mul, probReal_univ, one_mul])

private lemma avg_fin_const {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    (m : ℝ)⁻¹ * ∑ _ : Fin m, c = c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]

private lemma avg_fin_le {m : ℕ} {f : Fin m → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i, f i ≤ B) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, f i ≤ B := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hB]
  · exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hf i)
      (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) m))).trans_eq (avg_fin_const hm B)

private lemma measure_ne_zero_of_real_pos {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} {s : Set Ω₀} (h : 0 < P₀.real s) : P₀ s ≠ 0 := by
  intro h0; rw [measureReal_def, h0, ENNReal.toReal_zero] at h; exact lt_irrefl 0 h

private lemma measure_eq_zero_of_real_eq_zero {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {s : Set Ω₀} (h : P₀.real s = 0) : P₀ s = 0 := by
  by_contra hne; exact (ENNReal.toReal_pos hne (measure_ne_top P₀ s)).ne' h

private lemma xlogx_indicator_nonneg (t : ℝ) (x : ℕ) :
    0 ≤ ((x : ℝ) * Real.log (1 + (x : ℝ))) * (if t < (x : ℝ) then (1 : ℝ) else 0) := by
  have hL : 0 ≤ Real.log (1 + (x : ℝ)) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x])
  split_ifs <;> positivity

/-! ### 1. Deterministic Graphs with Uniform Random Injections -/

section DeterministicGraphCommunities

/-- On a finite graph without isolated vertices, `nonIsolatedCount H = Fintype.card W`. -/
theorem nonIsolatedCount_eq_card_of_vertDeg_pos {W : Type*} [Fintype W] {H : SimpleGraph W}
    (h : ∀ v : W, 0 < vertDeg H v) : nonIsolatedCount H = Fintype.card W := by
  have huniv : nonIsolatedVerts H = Finset.univ := by ext v; simp [h v]
  rw [nonIsolatedCount_def, huniv, Finset.card_univ]

/-- Any nonempty finite simple graph without isolated vertices has at least `2` vertices. -/
theorem two_le_card_of_vertDeg_pos {W : Type*} [Fintype W] [Nonempty W] {H : SimpleGraph W}
    (h : ∀ v : W, 0 < vertDeg H v) : 2 ≤ Fintype.card W := by
  rw [← nonIsolatedCount_eq_card_of_vertDeg_pos h]
  refine two_le_nonIsolatedCount_of_pos ?_
  rw [nonIsolatedCount_eq_card_of_vertDeg_pos h]; exact Fintype.card_pos

/-- For `1 ≤ m` nonempty deterministic graphs without isolated vertices, `alphaVal = 1`. -/
theorem example1_alphaVal_eq_one {n m : ℕ} (hm : 1 ≤ m) {V' : ℕ → Type*}
    [∀ i, Fintype (V' i)] [∀ i, Nonempty (V' i)] (F : ∀ i : ℕ, SimpleGraph (V' i))
    (hNoIso : ∀ i (v : V' i), 0 < vertDeg (F i) v)
    (hcard : ∀ i : Fin m, Fintype.card (V' i.1) ≤ n) :
    alphaVal n m (example1Measure n m (fun i : Fin m ↦ F i.1)) (example1Graph n m) = 1 := by
  rw [alphaVal_def]
  have hterm : ∀ i : Fin m, (example1Measure n m (fun j : Fin m ↦ F j.1)).real
        {ω | 0 < nonIsolatedCount (example1Graph n m i ω)} = 1 := fun i ↦ by
    have hmp := measurePreserving_example1Graph (fun j : Fin m ↦ F j.1) hcard i
    have hA : MeasurableSet {H : SimpleGraph (Fin n) | 0 < nonIsolatedCount H} :=
      (SimpleGraph.measurableSpace_simpleGraph_eq_top (Fin n)).ge _ trivial
    change (example1Measure n m _).real
      (example1Graph n m i ⁻¹' {H : SimpleGraph (Fin n) | 0 < nonIsolatedCount H}) = 1
    rw [measureReal_def, ← Measure.map_apply hmp.measurable hA, hmp.map_eq, ← measureReal_def,
      probReal_nonIsolatedCount_pos_uniformEmbeddedGraphLaw (hcard i)]
    have hpos : 0 < nonIsolatedCount (F i.1) := by
      rw [nonIsolatedCount_eq_card_of_vertDeg_pos (hNoIso i.1)]; exact Fintype.card_pos
    exact ite_eq_left_iff.mpr fun h ↦ (h hpos).elim
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, avg_fin_const hm 1]

/-- For deterministic graphs without isolated vertices, `kappaVal = m⁻¹ ∑_{i=1}^m |V'_i|`. -/
theorem example1_kappaVal_eq (n m : ℕ) {V' : ℕ → Type*} [∀ i, Fintype (V' i)]
    (F : ∀ i : ℕ, SimpleGraph (V' i)) (hNoIso : ∀ i (v : V' i), 0 < vertDeg (F i) v)
    (hcard : ∀ i : Fin m, Fintype.card (V' i.1) ≤ n) :
    kappaVal n m (example1Measure n m (fun i : Fin m ↦ F i.1)) (example1Graph n m) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (Fintype.card (V' i.1) : ℝ) := by
  rw [kappaVal_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmp := measurePreserving_example1Graph (fun j : Fin m ↦ F j.1) hcard i
  rw [← integral_map hmp.measurable.aemeasurable
      (measurable_of_simpleGraph fun H ↦ (nonIsolatedCount H : ℝ)).aestronglyMeasurable,
    hmp.map_eq, integral_nonIsolatedCount_uniformEmbeddedGraphLaw (hcard i),
    nonIsolatedCount_eq_card_of_vertDeg_pos (hNoIso i.1)]

/-- For deterministic graphs without isolated vertices, `lambdaVal ... 0 = \ln n - n⁻¹ ∑ x_i`. -/
theorem example1_lambdaVal_zero_eq (n m : ℕ) {V' : ℕ → Type*} [∀ i, Fintype (V' i)]
    (F : ∀ i : ℕ, SimpleGraph (V' i)) (hNoIso : ∀ i (v : V' i), 0 < vertDeg (F i) v)
    (hcard : ∀ i : Fin m, Fintype.card (V' i.1) ≤ n) :
    lambdaVal n m (example1Measure n m (fun i : Fin m ↦ F i.1)) (example1Graph n m) 0 =
      Real.log (n : ℝ) - (n : ℝ)⁻¹ * ∑ i : Fin m, (Fintype.card (V' i.1) : ℝ) := by
  rw [lambdaVal_def, Nat.cast_zero, zero_mul, add_zero, example1_kappaVal_eq n m F hNoIso hcard]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    congr 1; rw [div_eq_mul_inv]
    exact (by ring : (m : ℝ) * (n : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ∑ i : Fin m, (Fintype.card (V' i.1) : ℝ)) =
      ((m : ℝ) * (m : ℝ)⁻¹) * ((n : ℝ)⁻¹ * ∑ i : Fin m, (Fintype.card (V' i.1) : ℝ))).trans
      (by rw [mul_inv_cancel₀ hm_ne, one_mul])

private lemma log_one_add_le_two_mul_log {x : ℕ} (hx : 2 ≤ x) :
    Real.log (1 + (x : ℝ)) ≤ 2 * Real.log (x : ℝ) := by
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  exact (Real.log_le_log (by linarith) (by nlinarith : 1 + (x : ℝ) ≤ (x : ℝ) ^ 2)).trans_eq
    (by rw [Real.log_pow, Nat.cast_ofNat])

/-- `UniformlyIntegrableXLogX` for deterministic communities without isolated vertices follows
from vanishing of `\sup_M M⁻¹ ∑_{i < M : x_i > t} x_i \ln x_i`. -/
theorem example1_uniformlyIntegrableXLogX {n m : ℕ → ℕ} {V' : ℕ → Type*}
    [∀ i, Fintype (V' i)] [∀ i, Nonempty (V' i)] (F : ∀ i : ℕ, SimpleGraph (V' i))
    (hNoIso : ∀ i (v : V' i), 0 < vertDeg (F i) v)
    (hxn : ∀ N (i : Fin (m N)), Fintype.card (V' i.1) ≤ n N)
    (hTail :
      (∀ t : ℝ, BddAbove (Set.range fun M : ℕ ↦
        (M : ℝ)⁻¹ * ∑ i ∈ (Finset.range M).filter (fun i ↦ t < (Fintype.card (V' i) : ℝ)),
          (Fintype.card (V' i) : ℝ) * Real.log (Fintype.card (V' i) : ℝ))) ∧
      Tendsto (fun t : ℝ ↦ ⨆ M : ℕ,
        (M : ℝ)⁻¹ * ∑ i ∈ (Finset.range M).filter (fun i ↦ t < (Fintype.card (V' i) : ℝ)),
          (Fintype.card (V' i) : ℝ) * Real.log (Fintype.card (V' i) : ℝ)) atTop (𝓝 0)) :
    UniformlyIntegrableXLogX n m
      (fun N ↦ example1Measure (n N) (m N) (fun i : Fin (m N) ↦ F i.1))
      (fun N ↦ example1Graph (n N) (m N)) := by
  let x : ℕ → ℕ := fun i ↦ Fintype.card (V' i)
  let tailSum (M : ℕ) (t : ℝ) : ℝ := (M : ℝ)⁻¹ *
    ∑ i ∈ (Finset.range M).filter (fun i ↦ t < (x i : ℝ)), (x i : ℝ) * Real.log (x i : ℝ)
  let uiTerm (N : ℕ) (t : ℝ) : ℝ := (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
    ∫ ω, ((nonIsolatedCount (example1Graph (n N) (m N) i ω) : ℝ) *
      Real.log (1 + (nonIsolatedCount (example1Graph (n N) (m N) i ω) : ℝ))) *
      (if t < (nonIsolatedCount (example1Graph (n N) (m N) i ω) : ℝ) then (1 : ℝ) else 0)
      ∂example1Measure (n N) (m N) (fun j : Fin (m N) ↦ F j.1)
  have hx2 : ∀ i, 2 ≤ x i := fun i ↦ two_le_card_of_vertDeg_pos (hNoIso i)
  have hterm_le : ∀ (N : ℕ) (t : ℝ), uiTerm N t ≤ 2 * (⨆ M : ℕ, tailSum M t) := fun N t ↦ by
    let gH : SimpleGraph (Fin (n N)) → ℝ := fun H ↦
      ((nonIsolatedCount H : ℝ) * Real.log (1 + (nonIsolatedCount H : ℝ))) *
        (if t < (nonIsolatedCount H : ℝ) then (1 : ℝ) else 0)
    have hi_eq : ∀ i : Fin (m N),
        ∫ ω, gH (example1Graph (n N) (m N) i ω)
          ∂example1Measure (n N) (m N) (fun j : Fin (m N) ↦ F j.1) =
        ((x i.1 : ℝ) * Real.log (1 + (x i.1 : ℝ))) *
          (if t < (x i.1 : ℝ) then (1 : ℝ) else 0) := fun i ↦ by
      have hmp := measurePreserving_example1Graph (fun j : Fin (m N) ↦ F j.1) (hxn N) i
      rw [← integral_map hmp.measurable.aemeasurable
          (measurable_of_simpleGraph gH).aestronglyMeasurable, hmp.map_eq]
      exact integral_uniformEmbeddedGraphLaw_of_const (hxn N i) (F i.1) gH _ fun e ↦ by
        simp [gH, x, nonIsolatedCount_eq_card_of_vertDeg_pos (hNoIso i.1)]
    have hsum_eq : ∑ i : Fin (m N), ∫ ω, gH (example1Graph (n N) (m N) i ω)
          ∂example1Measure (n N) (m N) (fun j : Fin (m N) ↦ F j.1) =
        ∑ i ∈ (Finset.range (m N)).filter (fun i ↦ t < (x i : ℝ)),
          (x i : ℝ) * Real.log (1 + (x i : ℝ)) := by
      rw [Finset.sum_congr rfl fun i _ ↦ hi_eq i, Fin.sum_univ_eq_sum_range
        (fun i ↦ ((x i : ℝ) * Real.log (1 + (x i : ℝ))) * (if t < (x i : ℝ) then (1 : ℝ) else 0))
        (m N), Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
    change (m N : ℝ)⁻¹ * ∑ i : Fin (m N), ∫ ω, gH (example1Graph (n N) (m N) i ω)
      ∂example1Measure (n N) (m N) (fun j : Fin (m N) ↦ F j.1) ≤ _
    rw [hsum_eq]
    have hsum_le : ∑ i ∈ (Finset.range (m N)).filter (fun i ↦ t < (x i : ℝ)),
          (x i : ℝ) * Real.log (1 + (x i : ℝ)) ≤
        2 * ∑ i ∈ (Finset.range (m N)).filter (fun i ↦ t < (x i : ℝ)),
          (x i : ℝ) * Real.log (x i : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      nlinarith [log_one_add_le_two_mul_log (hx2 i), Nat.cast_nonneg (α := ℝ) (x i)]
    have hle_2 : (m N : ℝ)⁻¹ * ∑ i ∈ (Finset.range (m N)).filter (fun i ↦ t < (x i : ℝ)),
          (x i : ℝ) * Real.log (1 + (x i : ℝ)) ≤ 2 * tailSum (m N) t := by
      dsimp only [tailSum]; rw [← mul_assoc, mul_comm (2 : ℝ) (m N : ℝ)⁻¹, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (m N)))
    exact hle_2.trans (mul_le_mul_of_nonneg_left (le_ciSup (hTail.1 t) (m N)) (by norm_num))
  rw [uniformlyIntegrableXLogX_def]
  have hbdd : ∀ t : ℝ, BddAbove (Set.range fun N : ℕ ↦ uiTerm N t) :=
    fun t ↦ ⟨2 * (⨆ M : ℕ, tailSum M t), by rintro _ ⟨N, rfl⟩; exact hterm_le N t⟩
  exact ⟨hbdd, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hTail.2.const_mul 2)
    (Eventually.of_forall fun t ↦ le_ciSup_of_le (hbdd t) 0
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (m 0)))
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ xlogx_indicator_nonneg t _)))
    (Eventually.of_forall fun t ↦ ciSup_le fun N ↦ hterm_le N t)⟩

/-- **Connectivity threshold for deterministic graph embeddings** across all three regimes with
`\lambda_N = \ln n_N - n_N⁻¹ ∑_{i < m_N} x_i` (without requiring `m / n → ∞` as a hypothesis). -/
theorem example1_connectivity_threshold {n m : ℕ → ℕ} {V' : ℕ → Type*}
    [∀ i, Fintype (V' i)] [∀ i, Nonempty (V' i)] (F : ∀ i : ℕ, SimpleGraph (V' i))
    (hNoIso : ∀ i (v : V' i), 0 < vertDeg (F i) v)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hxn : ∀ N (i : Fin (m N)), Fintype.card (V' i.1) ≤ n N)
    (hTail :
      (∀ t : ℝ, BddAbove (Set.range fun M : ℕ ↦
        (M : ℝ)⁻¹ * ∑ i ∈ (Finset.range M).filter (fun i ↦ t < (Fintype.card (V' i) : ℝ)),
          (Fintype.card (V' i) : ℝ) * Real.log (Fintype.card (V' i) : ℝ))) ∧
      Tendsto (fun t : ℝ ↦ ⨆ M : ℕ,
        (M : ℝ)⁻¹ * ∑ i ∈ (Finset.range M).filter (fun i ↦ t < (Fintype.card (V' i) : ℝ)),
          (Fintype.card (V' i) : ℝ) * Real.log (Fintype.card (V' i) : ℝ)) atTop (𝓝 0)) :
    let P := fun N ↦ example1Measure (n N) (m N) (fun i : Fin (m N) ↦ F i.1)
    let G := fun N ↦ example1Graph (n N) (m N)
    let lam := fun N ↦
      Real.log (n N : ℝ) - (n N : ℝ)⁻¹ * ∑ i : Fin (m N), (Fintype.card (V' i.1) : ℝ)
    (Tendsto lam atTop atBot →
      Tendsto (fun N ↦ (P N).real {ω | (unionGraph (G N · ω)).Connected}) atTop (𝓝 1)) ∧
    (∀ c : ℝ, Tendsto lam atTop (𝓝 c) →
      Tendsto (fun N ↦ (P N).real {ω | (unionGraph (G N · ω)).Connected}) atTop
        (𝓝 (Real.exp (-Real.exp c)))) ∧
    (Tendsto lam atTop atTop →
      Tendsto (fun N ↦ (P N).real {ω | (unionGraph (G N · ω)).Connected}) atTop (𝓝 0)) := by
  intro P G lam
  let _ : ∀ N, IsProbabilityMeasure (P N) :=
    fun N ↦ isProbabilityMeasure_example1Measure _ (hxn N)
  have hIndep : ∀ N, iIndepFun (G N) (P N) := fun N ↦ iIndepFun_example1Graph _ (hxn N)
  have hSymm : ∀ N (i : Fin (m N)) (σ : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap σ) (G N i) (P N) (P N) :=
    fun N i σ ↦ identDistrib_comap_example1Graph _ (hxn N) i σ
  have hG : ∀ N i, AEMeasurable (G N i) (P N) :=
    fun N i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
  have hUI : UniformlyIntegrableXLogX n m P G :=
    example1_uniformlyIntegrableXLogX F hNoIso hxn hTail
  have hlam_eq : ∀ N, lambdaVal (n N) (m N) (P N) (G N) 0 = lam N :=
    fun N ↦ example1_lambdaVal_zero_eq (n N) (m N) F hNoIso (hxn N)
  have hα : 0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop := by
    have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) :=
      ⟨1, eventually_map.mpr (Eventually.of_forall fun N ↦ alphaVal_le_one _ _ _ _)⟩
    have hev : ∀ᶠ N in atTop, (1 : ℝ) ≤ alphaVal (n N) (m N) (P N) (G N) := by
      filter_upwards [hm.eventually_ge_atTop 1] with N hm1
      rw [example1_alphaVal_eq_one hm1 F hNoIso (hxn N)]
    exact zero_lt_one.trans_le (Filter.le_liminf_of_le hbdd.isCoboundedUnder_ge hev)
  have hm_div_of_bdd : ∀ C₀ : ℝ, (∀ᶠ N in atTop, lam N ≤ C₀) →
      Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop := fun C₀ hle ↦ by
    obtain ⟨M, hM_pos, hκ_le⟩ := kappaVal_bdd_of_uniformlyIntegrableXLogX hG hUI
    have hlog : Tendsto (fun N ↦ Real.log (n N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
    have hlow : Tendsto (fun N ↦ (Real.log (n N : ℝ) - C₀) / M) atTop atTop := by
      simpa only [sub_eq_add_neg] using
        (hlog.atTop_add (tendsto_const_nhds (x := -C₀))).atTop_div_const hM_pos
    refine tendsto_atTop_mono' atTop ?_ hlow
    filter_upwards [hle] with N hlamN
    have h2 : lambdaVal (n N) (m N) (P N) (G N) 0 ≤ C₀ := (hlam_eq N).trans_le hlamN
    rw [lambdaVal_def, Nat.cast_zero, zero_mul, add_zero] at h2
    have hmul : ((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N) ≤ ((m N : ℝ) / n N) * M :=
      mul_le_mul_of_nonneg_left (hκ_le N) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    exact (div_le_iff₀ hM_pos).mpr (by linarith)
  refine ⟨fun hbot ↦ theorem1_tendsto_one_of_tendsto_atBot hn
      (hm_div_of_bdd 0 (hbot.eventually_le_atBot 0)) hmO hIndep hSymm hUI hα
      (hbot.congr fun N ↦ (hlam_eq N).symm),
    fun c hc ↦ theorem1_tendsto_exp_of_tendsto hn
      (hm_div_of_bdd (c + 1) (hc.eventually (Iic_mem_nhds (by linarith)))) hmO hIndep hSymm hUI
      hα (hc.congr fun N ↦ (hlam_eq N).symm),
    fun htop ↦ ?_⟩
  have hIso := lemma2_tendsto_zero_of_tendsto_atTop hn hm hmO hIndep hSymm
    (tendsto_secondMoment_div_n_div_log hG hn hUI) (htop.congr fun N ↦ (hlam_eq N).symm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hIso
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn.eventually_ge_atTop 2] with N hn2
  have hcard : 2 ≤ Fintype.card (Fin (n N)) := by simpa using hn2
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top (P N) _)
  rw [Set.mem_ofPred_eq]; by_contra hne
  exact (not_connected_iff_hasMidComponent_one hcard).mpr
    ((hasMidComponent_one_iff hcard).mpr (Or.inr (Nat.pos_of_ne_zero hne))) hω

end DeterministicGraphCommunities

/-! ### 2. Bernoulli Random Communities: Connectivity Threshold -/

section BernoulliCommunityConnectivity

private lemma integrable_singleLaw_expectation (n : ℕ) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀) (f : SimpleGraph (Fin n) → ℝ) :
    Integrable (fun ω₀ ↦ ∫ H, f H ∂bernoulliCommunitySingleLaw n (Y₁ ω₀, Q₁ ω₀)) P₀ := by
  have hmeas_K := measurable_bernoulliCommunitySingleLaw n
  let μ := P₀.map fun ω₀ ↦ (Y₁ ω₀, Q₁ ω₀)
  let _ : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply₀ (hY₁.prodMk hQ₁) MeasurableSet.univ.nullMeasurableSet,
      Set.preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure (μ.bind (bernoulliCommunitySingleLaw n)) :=
    isProbabilityMeasure_bind hmeas_K.aemeasurable (Eventually.of_forall fun _ ↦ inferInstance)
  have hint_μ := Measure.integrable_integral_bind (μ := μ) hmeas_K (integrable_finGraph f)
  exact (integrable_map_measure hint_μ.aestronglyMeasurable (hY₁.prodMk hQ₁)).mp hint_μ

/-- Asymptotic community non-isolated mean `\kappa' = \mathbf{E}[Y_1 h(Y_1, Q_1)]`. -/
noncomputable def kappaPrime {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    (Y₁ : Ω₀ → ℕ) (Q₁ : Ω₀ → unitInterval) : ℝ :=
  ∫ ω₀, (Y₁ ω₀ : ℝ) * bernoulliNonIsoProb (Y₁ ω₀) (Q₁ ω₀ : ℝ) ∂P₀

/-- Definitional unfolding of `kappaPrime`. -/
theorem kappaPrime_def {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    (Y₁ : Ω₀ → ℕ) (Q₁ : Ω₀ → unitInterval) :
    kappaPrime P₀ Y₁ Q₁ =
      ∫ ω₀, (Y₁ ω₀ : ℝ) * bernoulliNonIsoProb (Y₁ ω₀) (Q₁ ω₀ : ℝ) ∂P₀ := (rfl)

/-- Simplified connectivity threshold parameter `\lambda'_n = \ln n - (m / n) \kappa'`. -/
noncomputable def lambdaPrime (n m : ℕ) {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    (Y₁ : Ω₀ → ℕ) (Q₁ : Ω₀ → unitInterval) : ℝ :=
  Real.log (n : ℝ) - ((m : ℝ) / n) * kappaPrime P₀ Y₁ Q₁

/-- Definitional unfolding of `lambdaPrime`. -/
theorem lambdaPrime_def (n m : ℕ) {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    (Y₁ : Ω₀ → ℕ) (Q₁ : Ω₀ → unitInterval) :
    lambdaPrime n m P₀ Y₁ Q₁ = Real.log (n : ℝ) - ((m : ℝ) / n) * kappaPrime P₀ Y₁ Q₁ := (rfl)

private lemma measurable_nat_unitInterval {α : Type*} [MeasurableSpace α]
    (g : ℕ → unitInterval → α) (hg : ∀ y : ℕ, Measurable (g y)) :
    Measurable fun yq : ℕ × unitInterval ↦ g yq.1 yq.2 := fun s hs ↦ by
  have hpre : (fun yq : ℕ × unitInterval ↦ g yq.1 yq.2) ⁻¹' s =
      ⋃ y : ℕ, ({y} : Set ℕ) ×ˢ (g y ⁻¹' s) := by ext ⟨y, q⟩; simp
  rw [hpre]; exact MeasurableSet.iUnion fun y ↦ (MeasurableSet.singleton y).prod (hg y hs)

private lemma aestronglyMeasurable_yq {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval} (hY₁ : AEMeasurable Y₁ P₀)
    (hQ₁ : AEMeasurable Q₁ P₀) (g : ℕ → unitInterval → ℝ) (hg : ∀ y : ℕ, Measurable (g y)) :
    AEStronglyMeasurable (fun ω₀ ↦ g (Y₁ ω₀) (Q₁ ω₀)) P₀ :=
  ((measurable_nat_unitInterval g hg).comp_aemeasurable (hY₁.prodMk hQ₁)).aestronglyMeasurable

/-- Integrability of `Y_1 h(Y_1, Q_1) \ln(1 + Y_1)` implies integrability of `Y_1 h(Y_1, Q_1)`. -/
theorem integrable_kappaPrime_integrand {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval} (hY₁ : AEMeasurable Y₁ P₀)
    (hQ₁ : AEMeasurable Q₁ P₀)
    (hInt : Integrable (fun ω₀ ↦ (Y₁ ω₀ : ℝ) * bernoulliNonIsoProb (Y₁ ω₀) (Q₁ ω₀ : ℝ) *
      Real.log (1 + (Y₁ ω₀ : ℝ))) P₀) :
    Integrable (fun ω₀ ↦ (Y₁ ω₀ : ℝ) * bernoulliNonIsoProb (Y₁ ω₀) (Q₁ ω₀ : ℝ)) P₀ := by
  have hsm : AEStronglyMeasurable
      (fun ω₀ ↦ (Y₁ ω₀ : ℝ) * bernoulliNonIsoProb (Y₁ ω₀) (Q₁ ω₀ : ℝ)) P₀ :=
    aestronglyMeasurable_yq hY₁ hQ₁ (fun y q ↦ (y : ℝ) * bernoulliNonIsoProb y (q : ℝ)) fun y ↦ by
      simp only [bernoulliNonIsoProb_def]
      exact measurable_const.mul
        (measurable_const.sub ((measurable_const.sub measurable_subtype_coe).pow_const (y - 1)))
  refine hInt.mono' hsm (Eventually.of_forall fun ω₀ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (bernoulliNonIsoProb_nonneg (Q₁ ω₀).2.1 (Q₁ ω₀).2.2))]
  rcases lt_or_ge (Y₁ ω₀) 2 with hy2 | hy2
  · interval_cases Y₁ ω₀ <;> simp
  · have hyR : (2 : ℝ) ≤ (Y₁ ω₀ : ℝ) := by exact_mod_cast hy2
    have hlog1 : 1 ≤ Real.log (1 + (Y₁ ω₀ : ℝ)) :=
      (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_three])
    exact le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _)
      (bernoulliNonIsoProb_nonneg (Q₁ ω₀).2.1 (Q₁ ω₀).2.2)) hlog1

private lemma tendsto_tail_integral_zero {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {Y₁ : Ω₀ → ℕ} (hY₁ : AEMeasurable Y₁ P₀) {Z : Ω₀ → ℝ} (hZ_nn : ∀ ω₀, 0 ≤ Z ω₀)
    (hZ_int : Integrable Z P₀) :
    (∀ t : ℝ, Integrable ({ω₀ | t < (Y₁ ω₀ : ℝ)}.indicator Z) P₀) ∧
      Tendsto (fun t : ℝ ↦ ∫ ω₀, {ω₀ | t < (Y₁ ω₀ : ℝ)}.indicator Z ω₀ ∂P₀) atTop (𝓝 0) := by
  have hint_t : ∀ t : ℝ, Integrable ({ω₀ | t < (Y₁ ω₀ : ℝ)}.indicator Z) P₀ := fun t ↦
    hZ_int.indicator₀ (((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp_aemeasurable
      hY₁).nullMeasurable measurableSet_Ioi)
  refine ⟨hint_t, ?_⟩
  have hlim_nat : Tendsto (fun k : ℕ ↦
      ∫ ω₀, {ω₀ | (k : ℝ) < (Y₁ ω₀ : ℝ)}.indicator Z ω₀ ∂P₀) atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence Z
      (fun k : ℕ ↦ (hint_t (k : ℝ)).aestronglyMeasurable) hZ_int
      (fun k : ℕ ↦ Eventually.of_forall fun ω₀ ↦ by
        by_cases h : (k : ℝ) < (Y₁ ω₀ : ℝ)
        · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (hZ_nn ω₀)]
        · rw [Set.indicator_of_notMem h, norm_zero]; exact hZ_nn ω₀)
      (Eventually.of_forall fun ω₀ ↦ tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop (Y₁ ω₀)] with k hk
        have hnot : ¬ ((k : ℝ) < (Y₁ ω₀ : ℝ)) := not_lt.mpr (by exact_mod_cast hk)
        exact (Set.indicator_of_notMem hnot _).symm))
    simpa only [integral_zero] using hdom
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hlim_nat.comp tendsto_nat_floor_atTop) (Eventually.of_forall fun _ ↦ integral_nonneg fun ω₀ ↦
      Set.indicator_nonneg (fun x _ ↦ hZ_nn x) ω₀) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
  refine integral_mono (hint_t t) (hint_t (⌊t⌋₊ : ℝ)) fun ω₀ ↦ ?_
  change {ω₀ | t < (Y₁ ω₀ : ℝ)}.indicator Z ω₀ ≤
    {ω₀ | ((⌊t⌋₊ : ℕ) : ℝ) < (Y₁ ω₀ : ℝ)}.indicator Z ω₀
  by_cases h1 : t < (Y₁ ω₀ : ℝ)
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem ((Nat.floor_le ht0).trans_lt h1)]
  · rw [Set.indicator_of_notMem h1]; exact Set.indicator_nonneg (fun x _ ↦ hZ_nn x) ω₀

/-- `UniformlyIntegrableXLogX` for the Bernoulli community model under
`\mathbf{E}[Y_1 h(Y_1, Q_1) \ln(1 + Y_1)] < \infty`. -/
theorem example2_uniformlyIntegrableXLogX (n m : ℕ → ℕ) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀)
    (hInt : Integrable (fun ω₀ ↦ (Y₁ ω₀ : ℝ) * bernoulliNonIsoProb (Y₁ ω₀) (Q₁ ω₀ : ℝ) *
      Real.log (1 + (Y₁ ω₀ : ℝ))) P₀) :
    UniformlyIntegrableXLogX n m (fun N ↦ bernoulliCommunityRVLaw (n N) (m N) P₀ Y₁ Q₁)
      (fun N ↦ bernoulliCommunityGraph (n N) (m N)) := by
  let Z : Ω₀ → ℝ := fun ω₀ ↦
    (Y₁ ω₀ : ℝ) * bernoulliNonIsoProb (Y₁ ω₀) (Q₁ ω₀ : ℝ) * Real.log (1 + (Y₁ ω₀ : ℝ))
  have hZ_nn : ∀ ω₀, 0 ≤ Z ω₀ := fun ω₀ ↦ mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (bernoulliNonIsoProb_nonneg (Q₁ ω₀).2.1 (Q₁ ω₀).2.2))
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Y₁ ω₀)]))
  obtain ⟨hint_t, htail_lim⟩ := tendsto_tail_integral_zero hY₁ hZ_nn hInt
  let uiTerm (N : ℕ) (t : ℝ) : ℝ := (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
    ∫ ω, ((nonIsolatedCount (bernoulliCommunityGraph (n N) (m N) i ω) : ℝ) *
      Real.log (1 + (nonIsolatedCount (bernoulliCommunityGraph (n N) (m N) i ω) : ℝ))) *
      (if t < (nonIsolatedCount (bernoulliCommunityGraph (n N) (m N) i ω) : ℝ) then (1 : ℝ) else 0)
      ∂bernoulliCommunityRVLaw (n N) (m N) P₀ Y₁ Q₁
  have hbound : ∀ (N : ℕ) (t : ℝ),
      uiTerm N t ≤ ∫ ω₀, {ω₀ | t < (Y₁ ω₀ : ℝ)}.indicator Z ω₀ ∂P₀ := fun N t ↦ by
    let g : ℕ → ℝ := fun x ↦
      ((x : ℝ) * Real.log (1 + (x : ℝ))) * (if t < (x : ℝ) then (1 : ℝ) else 0)
    refine avg_fin_le (integral_nonneg fun ω₀ ↦ Set.indicator_nonneg (fun x _ ↦ hZ_nn x) ω₀)
      fun i ↦ ?_
    change ∫ ω, g (nonIsolatedCount (bernoulliCommunityGraph (n N) (m N) i ω))
      ∂bernoulliCommunityRVLaw (n N) (m N) P₀ Y₁ Q₁ ≤ _
    rw [integral_bernoulliCommunityGraph (n N) (m N) hY₁ hQ₁ i (fun H ↦ g (nonIsolatedCount H))]
    refine integral_mono
      (integrable_singleLaw_expectation (n N) hY₁ hQ₁ (fun H ↦ g (nonIsolatedCount H)))
      (hint_t t) fun ω₀ ↦ ?_
    dsimp only; rw [integral_comp_nonIsolatedCount_bernoulliCommunitySingleLaw]
    let y := Y₁ ω₀; let k := min y (n N); let q := Q₁ ω₀
    by_cases hty : t < (y : ℝ)
    · rw [Set.indicator_of_mem hty]
      have hpt : ∀ G' : SimpleGraph (Fin k),
          g (nonIsolatedCount G') ≤ (nonIsolatedCount G' : ℝ) * Real.log (1 + (y : ℝ)) :=
        fun G' ↦ by
          dsimp only [g]
          have hle_R : (nonIsolatedCount G' : ℝ) ≤ (y : ℝ) := by
            exact_mod_cast (nonIsolatedCount_le_card G').trans (by simp [k])
          have hlog_le := Real.log_le_log
            (by linarith [Nat.cast_nonneg (α := ℝ) (nonIsolatedCount G')])
            (by linarith : 1 + (nonIsolatedCount G' : ℝ) ≤ 1 + (y : ℝ))
          have hlog_nn : 0 ≤ Real.log (1 + (y : ℝ)) :=
            Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) y])
          split_ifs
          · rw [mul_one]; exact mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
          · rw [mul_zero]; exact mul_nonneg (Nat.cast_nonneg _) hlog_nn
      calc ∫ G', g (nonIsolatedCount G') ∂erdosRenyiMeasure (Fin k) q
          ≤ ∫ G', (nonIsolatedCount G' : ℝ) * Real.log (1 + (y : ℝ)) ∂erdosRenyiMeasure (Fin k) q :=
            integral_mono (integrable_finGraph _) (integrable_finGraph _) hpt
        _ = (k : ℝ) * bernoulliNonIsoProb k (q : ℝ) * Real.log (1 + (y : ℝ)) := by
            rw [integral_mul_const, integral_nonIsolatedCount_erdosRenyiMeasure]
        _ ≤ Z ω₀ := by
            have hky : k ≤ y := Nat.min_le_left y (n N)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (by exact_mod_cast hky) (bernoulliNonIsoProb_mono_left hky q.2.1 q.2.2)
                (bernoulliNonIsoProb_nonneg q.2.1 q.2.2) (Nat.cast_nonneg y))
              (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) y]))
    · rw [Set.indicator_of_notMem hty]
      have hzero : ∀ G' : SimpleGraph (Fin k), g (nonIsolatedCount G') = 0 := fun G' ↦ by
        have hle_R : (nonIsolatedCount G' : ℝ) ≤ (y : ℝ) := by
          exact_mod_cast (nonIsolatedCount_le_card G').trans (by simp [k])
        simp [g, show ¬ (t < (nonIsolatedCount G' : ℝ)) from fun ht' ↦ hty (ht'.trans_le hle_R)]
      simp_rw [hzero, integral_zero]; exact le_rfl
  rw [uniformlyIntegrableXLogX_def]
  have hbdd : ∀ t : ℝ, BddAbove (Set.range fun N : ℕ ↦ uiTerm N t) :=
    fun t ↦ ⟨∫ ω₀, {ω₀ | t < (Y₁ ω₀ : ℝ)}.indicator Z ω₀ ∂P₀,
      by rintro _ ⟨N, rfl⟩; exact hbound N t⟩
  exact ⟨hbdd, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail_lim
    (Eventually.of_forall fun t ↦ le_ciSup_of_le (hbdd t) 0
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (m 0)))
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ xlogx_indicator_nonneg t _)))
    (Eventually.of_forall fun t ↦ ciSup_le fun N ↦ hbound N t)⟩

/-- Convergence of `alphaVal` to `\mathbf{E}[1 - (1 - Q_1)^{Y_1(Y_1 - 1) / 2}]` as `n, m → ∞`. -/
theorem example2_tendsto_alphaVal {n m : ℕ → ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop) :
    Tendsto (fun N ↦ alphaVal (n N) (m N) (bernoulliCommunityRVLaw (n N) (m N) P₀ Y₁ Q₁)
      (bernoulliCommunityGraph (n N) (m N))) atTop
      (𝓝 (∫ ω₀, (1 - (1 - (Q₁ ω₀ : ℝ)) ^ (Y₁ ω₀ * (Y₁ ω₀ - 1) / 2)) ∂P₀)) := by
  let F : ℕ → Ω₀ → ℝ := fun k ω₀ ↦
    1 - (1 - (Q₁ ω₀ : ℝ)) ^ (min (Y₁ ω₀) k * (min (Y₁ ω₀) k - 1) / 2)
  let f : Ω₀ → ℝ := fun ω₀ ↦ 1 - (1 - (Q₁ ω₀ : ℝ)) ^ (Y₁ ω₀ * (Y₁ ω₀ - 1) / 2)
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) P₀ := fun k ↦ aestronglyMeasurable_yq hY₁ hQ₁
    (fun y q ↦ 1 - (1 - (q : ℝ)) ^ (min y k * (min y k - 1) / 2))
    fun _ ↦ measurable_const.sub ((measurable_const.sub measurable_subtype_coe).pow_const _)
  have hdom : Tendsto (fun k : ℕ ↦ ∫ ω₀, F k ω₀ ∂P₀) atTop (𝓝 (∫ ω₀, f ω₀ ∂P₀)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas (integrable_const 1)
      (fun k ↦ Eventually.of_forall fun ω₀ ↦ ?_)
      (Eventually.of_forall fun ω₀ ↦ tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop (Y₁ ω₀)] with k hk; simp [F, f, Nat.min_eq_left hk]))
    rw [Real.norm_of_nonneg (sub_nonneg.mpr
      (pow_le_one₀ (sub_nonneg.mpr (Q₁ ω₀).2.2) (by linarith [(Q₁ ω₀).2.1])))]
    exact sub_le_self 1 (pow_nonneg (sub_nonneg.mpr (Q₁ ω₀).2.2) _)
  refine (hdom.comp hn).congr' ?_
  filter_upwards [hm.eventually_ge_atTop 1] with N hm1
  dsimp only [Function.comp_apply]; rw [alphaVal_def]
  have hterm : ∀ i : Fin (m N), (bernoulliCommunityRVLaw (n N) (m N) P₀ Y₁ Q₁).real
        {ω | 0 < nonIsolatedCount (bernoulliCommunityGraph (n N) (m N) i ω)} =
      ∫ ω₀, F (n N) ω₀ ∂P₀ := fun i ↦
    (probReal_bernoulliCommunityGraph (n N) (m N) hY₁ hQ₁ i _).trans
      (integral_congr_ae (Eventually.of_forall fun ω₀ ↦
        probReal_nonIsolatedCount_pos_bernoulliCommunitySingleLaw (n N) (Y₁ ω₀, Q₁ ω₀)))
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, avg_fin_const hm1]

/-- Positivity `0 < liminf \alpha_N` whenever `\mathbf{P}\{Y_1 ≥ 2, Q_1 > 0\} > 0`. -/
theorem example2_liminf_alphaVal_pos {n m : ℕ → ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hPos : 0 < P₀.real {ω₀ | 2 ≤ Y₁ ω₀ ∧ 0 < (Q₁ ω₀ : ℝ)}) :
    0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N)
      (bernoulliCommunityRVLaw (n N) (m N) P₀ Y₁ Q₁)
      (bernoulliCommunityGraph (n N) (m N))) atTop := by
  let f : Ω₀ → ℝ := fun ω₀ ↦ 1 - (1 - (Q₁ ω₀ : ℝ)) ^ (Y₁ ω₀ * (Y₁ ω₀ - 1) / 2)
  have hf_nn : 0 ≤ f := fun ω₀ ↦
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (Q₁ ω₀).2.2) (by linarith [(Q₁ ω₀).2.1]))
  have hf_int : Integrable f P₀ := Integrable.of_bound
    (aestronglyMeasurable_yq hY₁ hQ₁ (fun y q ↦ 1 - (1 - (q : ℝ)) ^ (y * (y - 1) / 2))
      fun _ ↦ measurable_const.sub ((measurable_const.sub measurable_subtype_coe).pow_const _))
    1 (Eventually.of_forall fun ω₀ ↦ by
      rw [Real.norm_of_nonneg (hf_nn ω₀)]
      exact sub_le_self 1 (pow_nonneg (sub_nonneg.mpr (Q₁ ω₀).2.2) _))
  have hint_pos : 0 < ∫ ω₀, f ω₀ ∂P₀ := by
    rw [integral_pos_iff_support_of_nonneg hf_nn hf_int]
    have hsub : {ω₀ | 2 ≤ Y₁ ω₀ ∧ 0 < (Q₁ ω₀ : ℝ)} ⊆ Function.support f := by
      rintro ω₀ ⟨hy2, hq0⟩; rw [Function.mem_support]
      have hexp : 1 ≤ Y₁ ω₀ * (Y₁ ω₀ - 1) / 2 := by
        have := Nat.mul_le_mul hy2 (by omega : 1 ≤ Y₁ ω₀ - 1); omega
      have hpow_lt := (pow_le_pow_of_le_one (sub_nonneg.mpr (Q₁ ω₀).2.2) (by linarith)
        hexp).trans_lt (by linarith : (1 - (Q₁ ω₀ : ℝ)) ^ 1 < 1)
      dsimp only [f]; linarith
    exact pos_iff_ne_zero.mpr fun h0 ↦
      measure_ne_zero_of_real_pos hPos (measure_mono_null hsub h0)
  rwa [(example2_tendsto_alphaVal hY₁ hQ₁ hn hm).liminf_eq]

private lemma kappaVal_bernoulli_eq {n m : ℕ} (hm : 1 ≤ m) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀) :
    kappaVal n m (bernoulliCommunityRVLaw n m P₀ Y₁ Q₁) (bernoulliCommunityGraph n m) =
      ∫ ω₀, ((min (Y₁ ω₀) n : ℕ) : ℝ) *
        bernoulliNonIsoProb (min (Y₁ ω₀) n) (Q₁ ω₀ : ℝ) ∂P₀ := by
  rw [kappaVal_def, Finset.sum_congr rfl fun i _ ↦
    (integral_bernoulliCommunityGraph n m hY₁ hQ₁ i (fun H ↦ (nonIsolatedCount H : ℝ))).trans
      (integral_congr_ae (Eventually.of_forall fun ω₀ ↦
        integral_nonIsolatedCount_bernoulliCommunitySingleLaw n (Y₁ ω₀, Q₁ ω₀))),
    avg_fin_const hm]

private lemma integrable_trunc_kappaPrime (n : ℕ) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀)
    (hW_int : Integrable (fun ω₀ ↦ (Y₁ ω₀ : ℝ) * bernoulliNonIsoProb (Y₁ ω₀) (Q₁ ω₀ : ℝ)) P₀) :
    Integrable (fun ω₀ ↦ ((min (Y₁ ω₀) n : ℕ) : ℝ) *
      bernoulliNonIsoProb (min (Y₁ ω₀) n) (Q₁ ω₀ : ℝ)) P₀ := by
  refine hW_int.mono' (aestronglyMeasurable_yq hY₁ hQ₁
      (fun y q ↦ ((min y n : ℕ) : ℝ) * bernoulliNonIsoProb (min y n) (q : ℝ)) fun _ ↦ by
        simp only [bernoulliNonIsoProb_def]
        exact measurable_const.mul (measurable_const.sub
          ((measurable_const.sub measurable_subtype_coe).pow_const _)))
    (Eventually.of_forall fun ω₀ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (bernoulliNonIsoProb_nonneg (Q₁ ω₀).2.1 (Q₁ ω₀).2.2))]
  exact mul_le_mul (by exact_mod_cast Nat.min_le_left (Y₁ ω₀) n)
    (bernoulliNonIsoProb_mono_left (Nat.min_le_left _ _) (Q₁ ω₀).2.1 (Q₁ ω₀).2.2)
    (bernoulliNonIsoProb_nonneg (Q₁ ω₀).2.1 (Q₁ ω₀).2.2) (Nat.cast_nonneg _)

/-- Asymptotic mean rate approximation `\kappa' - \kappa_N = o((\ln n_N)⁻¹)`. -/
theorem example2_kappaPrime_sub_kappaVal_isLittleO {n m : ℕ → ℕ} {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hInt : Integrable (fun ω₀ ↦ (Y₁ ω₀ : ℝ) * bernoulliNonIsoProb (Y₁ ω₀) (Q₁ ω₀ : ℝ) *
      Real.log (1 + (Y₁ ω₀ : ℝ))) P₀) :
    (fun N ↦ kappaPrime P₀ Y₁ Q₁ - kappaVal (n N) (m N)
      (bernoulliCommunityRVLaw (n N) (m N) P₀ Y₁ Q₁)
      (bernoulliCommunityGraph (n N) (m N))) =o[atTop] (fun N ↦ (Real.log (n N : ℝ))⁻¹) := by
  let Z : Ω₀ → ℝ := fun ω₀ ↦
    (Y₁ ω₀ : ℝ) * bernoulliNonIsoProb (Y₁ ω₀) (Q₁ ω₀ : ℝ) * Real.log (1 + (Y₁ ω₀ : ℝ))
  have hZ_nn : ∀ ω₀, 0 ≤ Z ω₀ := fun ω₀ ↦ mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (bernoulliNonIsoProb_nonneg (Q₁ ω₀).2.1 (Q₁ ω₀).2.2))
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Y₁ ω₀)]))
  obtain ⟨hint_t, htail_lim⟩ := tendsto_tail_integral_zero hY₁ hZ_nn hInt
  have hW_int := integrable_kappaPrime_integrand hY₁ hQ₁ hInt
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (htail_lim.comp (tendsto_natCast_atTop_atTop.comp hn)) ?_ ?_
    · filter_upwards [hn.eventually_ge_atTop 2, hm.eventually_ge_atTop 1] with N hn2 hm1
      have hlog_pos := Real.log_pos (by exact_mod_cast (by omega : 1 < n N) : (1 : ℝ) < n N)
      refine div_nonneg ?_ (inv_nonneg.mpr hlog_pos.le)
      rw [kappaPrime_def, kappaVal_bernoulli_eq hm1 hY₁ hQ₁, sub_nonneg]
      exact integral_mono (integrable_trunc_kappaPrime (n N) hY₁ hQ₁ hW_int) hW_int fun ω₀ ↦
        mul_le_mul (by exact_mod_cast Nat.min_le_left (Y₁ ω₀) (n N))
          (bernoulliNonIsoProb_mono_left (Nat.min_le_left _ _) (Q₁ ω₀).2.1 (Q₁ ω₀).2.2)
          (bernoulliNonIsoProb_nonneg (Q₁ ω₀).2.1 (Q₁ ω₀).2.2) (Nat.cast_nonneg _)
    · filter_upwards [hn.eventually_ge_atTop 2, hm.eventually_ge_atTop 1] with N hn2 hm1
      have hlog_pos := Real.log_pos (by exact_mod_cast (by omega : 1 < n N) : (1 : ℝ) < n N)
      have hgn_int := integrable_trunc_kappaPrime (n N) hY₁ hQ₁ hW_int
      rw [div_inv_eq_mul, kappaPrime_def, kappaVal_bernoulli_eq hm1 hY₁ hQ₁,
        ← integral_sub hW_int hgn_int, ← integral_mul_const]
      refine integral_mono ((hW_int.sub hgn_int).mul_const _) (hint_t (n N : ℝ)) fun ω₀ ↦ ?_
      dsimp only
      by_cases hgt : (n N : ℝ) < (Y₁ ω₀ : ℝ)
      · rw [Set.indicator_of_mem hgt]
        have hgn_nn := mul_nonneg (Nat.cast_nonneg (min (Y₁ ω₀) (n N)))
          (bernoulliNonIsoProb_nonneg (k := min (Y₁ ω₀) (n N)) (Q₁ ω₀).2.1 (Q₁ ω₀).2.2)
        have hW_nn := mul_nonneg (Nat.cast_nonneg (Y₁ ω₀))
          (bernoulliNonIsoProb_nonneg (k := Y₁ ω₀) (Q₁ ω₀).2.1 (Q₁ ω₀).2.2)
        have hlog_le := Real.log_le_log (by exact_mod_cast (by omega : 0 < n N))
          (by linarith : (n N : ℝ) ≤ 1 + (Y₁ ω₀ : ℝ))
        exact (mul_le_mul_of_nonneg_right (by linarith) hlog_pos.le).trans
          (mul_le_mul_of_nonneg_left hlog_le hW_nn)
      · rw [Set.indicator_of_notMem hgt]
        simp [Nat.min_eq_left (by exact_mod_cast not_lt.mp hgt : Y₁ ω₀ ≤ n N)]
  · filter_upwards [hn.eventually_ge_atTop 2] with N hn2 h0
    exact (inv_ne_zero (Real.log_pos (by exact_mod_cast (by omega : 1 < n N))).ne' h0).elim

/-- Under `n → ∞`, `m → ∞`, and `m = O(n \ln n)`, `\lambda_N(0) - \lambda'_N → 0`. -/
theorem example2_tendsto_lambdaVal_sub_lambdaPrime {n m : ℕ → ℕ} {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hInt : Integrable (fun ω₀ ↦ (Y₁ ω₀ : ℝ) * bernoulliNonIsoProb (Y₁ ω₀) (Q₁ ω₀ : ℝ) *
      Real.log (1 + (Y₁ ω₀ : ℝ))) P₀) :
    Tendsto (fun N ↦ lambdaVal (n N) (m N)
        (bernoulliCommunityRVLaw (n N) (m N) P₀ Y₁ Q₁)
        (bernoulliCommunityGraph (n N) (m N)) 0 -
      lambdaPrime (n N) (m N) P₀ Y₁ Q₁) atTop (𝓝 0) := by
  have ho := example2_kappaPrime_sub_kappaVal_isLittleO hY₁ hQ₁ hn hm hInt
  have hprod : (fun N ↦ ((m N : ℝ) / n N) *
      (kappaPrime P₀ Y₁ Q₁ - kappaVal (n N) (m N)
        (bernoulliCommunityRVLaw (n N) (m N) P₀ Y₁ Q₁)
        (bernoulliCommunityGraph (n N) (m N)))) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    have hmnO : (fun N ↦ (m N : ℝ) / n N) =O[atTop] (fun N ↦ Real.log (n N : ℝ)) := by
      obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hmO
      refine Asymptotics.isBigO_iff.mpr ⟨c, ?_⟩
      filter_upwards [hc, hn.eventually_ge_atTop 2] with N hN hn2
      have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
      have hlog_nn := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n N) : (1 : ℝ) ≤ n N)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (mul_nonneg hn_pos.le hlog_nn)] at hN
      rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le),
        Real.norm_of_nonneg hlog_nn, div_le_iff₀ hn_pos]; linarith
    refine (hmnO.mul_isLittleO ho).trans_isBigO (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
    filter_upwards [hn.eventually_ge_atTop 2] with N hn2
    rw [mul_inv_cancel₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < n N))).ne', one_mul]
  refine (by simpa using hprod.tendsto_div_nhds_zero :
    Tendsto (fun N ↦ ((m N : ℝ) / n N) *
      (kappaPrime P₀ Y₁ Q₁ - kappaVal (n N) (m N)
        (bernoulliCommunityRVLaw (n N) (m N) P₀ Y₁ Q₁)
        (bernoulliCommunityGraph (n N) (m N)))) atTop (𝓝 0)).congr fun N ↦ ?_
  rw [lambdaVal_def, lambdaPrime_def, Nat.cast_zero, zero_mul, add_zero]; ring

private lemma tendsto_m_of_div {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop) : Tendsto m atTop atTop :=
  tendsto_natCast_atTop_iff.mp <|
    (hm_div.atTop_mul_atTop₀ (tendsto_natCast_atTop_atTop.comp hn)).congr' <| by
      filter_upwards [hn.eventually_ge_atTop 1] with N hn1
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))

/-- **Connectivity threshold for the Bernoulli community model** across all three regimes with
`\lambda'_N = \ln n_N - (m_N / n_N) \kappa'`. -/
theorem example2_connectivity_threshold {n m : ℕ → ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀) (hn : Tendsto n atTop atTop)
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hPos : 0 < P₀.real {ω₀ | 2 ≤ Y₁ ω₀ ∧ 0 < (Q₁ ω₀ : ℝ)})
    (hInt : Integrable (fun ω₀ ↦ (Y₁ ω₀ : ℝ) * bernoulliNonIsoProb (Y₁ ω₀) (Q₁ ω₀ : ℝ) *
      Real.log (1 + (Y₁ ω₀ : ℝ))) P₀) :
    let P := fun N ↦ bernoulliCommunityRVLaw (n N) (m N) P₀ Y₁ Q₁
    let G := fun N ↦ bernoulliCommunityGraph (n N) (m N)
    let lam' := fun N ↦ lambdaPrime (n N) (m N) P₀ Y₁ Q₁
    (Tendsto lam' atTop atBot →
      Tendsto (fun N ↦ (P N).real {ω | (unionGraph (G N · ω)).Connected}) atTop (𝓝 1)) ∧
    (∀ c : ℝ, Tendsto lam' atTop (𝓝 c) →
      Tendsto (fun N ↦ (P N).real {ω | (unionGraph (G N · ω)).Connected}) atTop
        (𝓝 (Real.exp (-Real.exp c)))) ∧
    (Tendsto lam' atTop atTop →
      Tendsto (fun N ↦ (P N).real {ω | (unionGraph (G N · ω)).Connected}) atTop (𝓝 0)) := by
  intro P G lam'
  let _ : ∀ N, IsProbabilityMeasure (P N) :=
    fun N ↦ isProbabilityMeasure_bernoulliCommunityRVLaw (n N) (m N) hY₁ hQ₁
  have hm := tendsto_m_of_div hn hm_div
  have hdiff := example2_tendsto_lambdaVal_sub_lambdaPrime hY₁ hQ₁ hn hm hmO hInt
  have hT1 := theorem1 hn hm_div hmO
    (fun N ↦ iIndepFun_bernoulliCommunityGraph (n N) (m N) hY₁ hQ₁)
    (fun N i σ ↦ identDistrib_comap_bernoulliCommunityGraph (n N) (m N) hY₁ hQ₁ i σ)
    (example2_uniformlyIntegrableXLogX n m hY₁ hQ₁ hInt)
    (example2_liminf_alphaVal_pos hY₁ hQ₁ hn hm hPos)
  exact ⟨fun hbot ↦ hT1.1 ((hdiff.add_atBot hbot).congr fun _ ↦ sub_add_cancel _ _),
    fun c hc ↦ hT1.2.1 c ((by simpa only [zero_add] using hdiff.add hc :
      Tendsto (fun N ↦ (lambdaVal (n N) (m N) (P N) (G N) 0 - lam' N) + lam' N)
        atTop (𝓝 c)).congr fun _ ↦ sub_add_cancel _ _),
    fun htop ↦ hT1.2.2 ((hdiff.add_atTop htop).congr fun _ ↦ sub_add_cancel _ _)⟩

end BernoulliCommunityConnectivity

/-! ### 3. Bernoulli Random Communities: `k`-Connectivity Conditions -/

section BernoulliCommunityKConnectivity

private lemma kappaDegVal_bernoulli_eq {n m t : ℕ} (hm : 1 ≤ m) {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀) :
    kappaDegVal n m (bernoulliCommunityRVLaw n m P₀ Y₁ Q₁) (bernoulliCommunityGraph n m) t =
      ∫ ω₀, (∫ H, (degCount H t : ℝ) ∂bernoulliCommunitySingleLaw n (Y₁ ω₀, Q₁ ω₀)) ∂P₀ := by
  rw [kappaDegVal_def, Finset.sum_congr rfl fun i _ ↦
    integral_bernoulliCommunityGraph n m hY₁ hQ₁ i (fun H ↦ (degCount H t : ℝ)), avg_fin_const hm]

/-- **Minimal positive degree in the interior-density case** (`EReal` and eventual lower-bound
form): when `\mathbf{P}\{Y_1 ≥ 3, Q_1 ∈ (0, 1)\} > 0`, `kappaDegVal ... 1` is eventually bounded
away from `0` by a uniform positive constant. -/
theorem example2_kConn_deg_case1_eventually {n m : ℕ → ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hCase1 : 0 < P₀.real {ω₀ | 3 ≤ Y₁ ω₀ ∧ 0 < (Q₁ ω₀ : ℝ) ∧ (Q₁ ω₀ : ℝ) < 1}) :
    let P := fun N ↦ bernoulliCommunityRVLaw (n N) (m N) P₀ Y₁ Q₁
    let G := fun N ↦ bernoulliCommunityGraph (n N) (m N)
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, c ≤ kappaDegVal (n N) (m N) (P N) (G N) 1) ∧
      0 < Filter.liminf (fun N ↦ (kappaDegVal (n N) (m N) (P N) (G N) 1 : EReal)) atTop ∧
      (∀ N t, 1 ≤ t → t < 1 → kappaDegVal (n N) (m N) (P N) (G N) t = 0) := by
  intro P G
  let Ek : ℕ → Set Ω₀ := fun k ↦
    {ω₀ | 3 ≤ Y₁ ω₀ ∧ Y₁ ω₀ ≤ k + 3 ∧
      1 / ((k + 3 : ℕ) : ℝ) ≤ (Q₁ ω₀ : ℝ) ∧ (Q₁ ω₀ : ℝ) ≤ 1 - 1 / ((k + 3 : ℕ) : ℝ)}
  have hE_sub : {ω₀ | 3 ≤ Y₁ ω₀ ∧ 0 < (Q₁ ω₀ : ℝ) ∧ (Q₁ ω₀ : ℝ) < 1} ⊆ ⋃ k : ℕ, Ek k := by
    rintro ω₀ ⟨hy3, hq0, hq1⟩
    obtain ⟨K, hK⟩ := exists_nat_gt
      (max (Y₁ ω₀ : ℝ) (max (Q₁ ω₀ : ℝ)⁻¹ (1 - (Q₁ ω₀ : ℝ))⁻¹))
    refine Set.mem_iUnion.mpr ⟨K, hy3, ?_, ?_, ?_⟩
    · have h2 : Y₁ ω₀ ≤ K := by exact_mod_cast ((le_max_left _ _).trans_lt hK).le
      omega
    · have h1 : (Q₁ ω₀ : ℝ)⁻¹ < ((K + 3 : ℕ) : ℝ) :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans_lt
          (hK.trans_le (by exact_mod_cast Nat.le_add_right K 3))
      rw [one_div]; exact ((inv_lt_comm₀ hq0 (by positivity)).mp h1).le
    · have h1 : (1 - (Q₁ ω₀ : ℝ))⁻¹ < ((K + 3 : ℕ) : ℝ) :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans_lt
          (hK.trans_le (by exact_mod_cast Nat.le_add_right K 3))
      have h2 := ((inv_lt_comm₀ (by linarith : 0 < 1 - (Q₁ ω₀ : ℝ)) (by positivity)).mp h1).le
      rw [one_div]; linarith
  have hex_k : ∃ k : ℕ, P₀ (Ek k) ≠ 0 := by
    by_contra! hall
    exact measure_ne_zero_of_real_pos hCase1 (measure_mono_null hE_sub (measure_iUnion_null hall))
  obtain ⟨k₀, hk₀⟩ := hex_k
  let M : ℕ := k₀ + 3
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hEk₀_null : NullMeasurableSet (Ek k₀) P₀ := by
    have h1 : MeasurableSet {yq : ℕ × unitInterval | 3 ≤ yq.1 ∧ yq.1 ≤ M} :=
      (MeasurableSet.of_discrete (s := {y : ℕ | 3 ≤ y ∧ y ≤ M})).preimage measurable_fst
    have h2 : MeasurableSet
        {yq : ℕ × unitInterval | 1 / (M : ℝ) ≤ (yq.2 : ℝ) ∧ (yq.2 : ℝ) ≤ 1 - 1 / (M : ℝ)} :=
      measurableSet_Icc.preimage (measurable_subtype_coe.comp measurable_snd)
    have hmeas_set : MeasurableSet {yq : ℕ × unitInterval |
        3 ≤ yq.1 ∧ yq.1 ≤ M ∧ 1 / (M : ℝ) ≤ (yq.2 : ℝ) ∧ (yq.2 : ℝ) ≤ 1 - 1 / (M : ℝ)} := by
      convert h1.inter h2 using 1; ext ⟨y, q⟩; simp [and_assoc]
    exact (hY₁.prodMk hQ₁).nullMeasurable hmeas_set
  let p_min : ℝ := 2 * (1 / (M : ℝ)) ^ (M.choose 2 + 1)
  have hp_min_pos : 0 < p_min := by dsimp [p_min]; positivity
  let c : ℝ := p_min * P₀.real (Ek k₀)
  have hc_pos : 0 < c := mul_pos hp_min_pos (ENNReal.toReal_pos hk₀ (measure_ne_top P₀ _))
  have hev : ∀ᶠ N in atTop, c ≤ kappaDegVal (n N) (m N) (P N) (G N) 1 := by
    filter_upwards [hn.eventually_ge_atTop M, hm.eventually_ge_atTop 1] with N hnM hm1
    rw [kappaDegVal_bernoulli_eq hm1 hY₁ hQ₁]
    have hlow_int : ∫ ω₀, (Ek k₀).indicator (fun _ ↦ p_min) ω₀ ∂P₀ = c := by
      rw [integral_indicator₀ hEk₀_null, setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hlow_int]
    refine integral_mono ((integrable_const p_min).indicator₀ hEk₀_null)
      (integrable_singleLaw_expectation (n N) hY₁ hQ₁ _) fun ω₀ ↦ ?_
    by_cases hω : ω₀ ∈ Ek k₀
    · rw [Set.indicator_of_mem hω]
      obtain ⟨hy3, hyM, hq_lo, hq_hi⟩ := hω
      dsimp only
      rw [integral_degCount_bernoulliCommunitySingleLaw (n N) (Y₁ ω₀, Q₁ ω₀) le_rfl]
      dsimp only; rw [Nat.min_eq_left (hyM.trans hnM)]
      refine le_trans ?_
        (integral_degCount_one_erdosRenyiMeasure_ge (by omega : 2 ≤ Y₁ ω₀) (Q₁ ω₀))
      have hpow_ge : (1 / (M : ℝ)) ^ M.choose 2 ≤
          (1 - (Q₁ ω₀ : ℝ)) ^ ((Y₁ ω₀).choose 2 - 1) :=
        (pow_le_pow_of_le_one (by positivity)
          (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ M)) hM_pos.le)
          ((Nat.sub_le _ 1).trans (Nat.choose_le_choose 2 hyM))).trans
          (pow_le_pow_left₀ (by positivity) (by linarith) _)
      dsimp only [p_min]; rw [pow_succ', ← mul_assoc]
      exact mul_le_mul (by linarith) hpow_ge (by positivity) (by linarith [(Q₁ ω₀).2.1])
    · rw [Set.indicator_of_notMem hω]; exact integral_nonneg fun _ ↦ Nat.cast_nonneg _
  exact ⟨⟨c, hc_pos, hev⟩, (EReal.coe_pos.mpr hc_pos).trans_le
    (Filter.le_liminf_of_le (h := hev.mono fun _ hN ↦ EReal.coe_le_coe_iff.mpr hN)),
    fun _ _ _ _ ↦ by omega⟩

/-- **Minimal positive degree in the interior-density case** (`ℝ`-valued `liminf` form): under
`\mathbf{P}\{Y_1 ≥ 3, Q_1 ∈ (0, 1)\} > 0` and `\mathbf{E}[Y_1] < \infty`, the degree-`1` lower
density satisfies `0 < liminf \kappa_N(1)` (and vacuously `\kappa_N(t) = 0` for `1 ≤ t < 1`). -/
theorem example2_kConn_deg_case1 {n m : ℕ → ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hCase1 : 0 < P₀.real {ω₀ | 3 ≤ Y₁ ω₀ ∧ 0 < (Q₁ ω₀ : ℝ) ∧ (Q₁ ω₀ : ℝ) < 1})
    (hY₁_int : Integrable (fun ω₀ ↦ (Y₁ ω₀ : ℝ)) P₀) :
    let P := fun N ↦ bernoulliCommunityRVLaw (n N) (m N) P₀ Y₁ Q₁
    let G := fun N ↦ bernoulliCommunityGraph (n N) (m N)
    0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) 1) atTop ∧
      (∀ N t, 1 ≤ t → t < 1 → kappaDegVal (n N) (m N) (P N) (G N) t = 0) := by
  intro P G
  obtain ⟨⟨c, hc_pos, hev⟩, -, hvac⟩ :=
    example2_kConn_deg_case1_eventually hY₁ hQ₁ hn hm hCase1
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) 1) := by
    refine ⟨∫ ω₀, (Y₁ ω₀ : ℝ) ∂P₀, eventually_map.mpr (Eventually.of_forall fun N ↦ ?_)⟩
    rw [kappaDegVal_def]
    refine avg_fin_le (integral_nonneg fun _ ↦ Nat.cast_nonneg _) fun i ↦ ?_
    rw [integral_bernoulliCommunityGraph (n N) (m N) hY₁ hQ₁ i (fun H ↦ (degCount H 1 : ℝ))]
    refine integral_mono (integrable_singleLaw_expectation (n N) hY₁ hQ₁ _) hY₁_int fun ω₀ ↦ ?_
    dsimp only; rw [integral_degCount_bernoulliCommunitySingleLaw (n N) (Y₁ ω₀, Q₁ ω₀) le_rfl]
    exact integral_finGraph_le_const fun G' ↦ by
      exact_mod_cast (degCount_le_nonIsolatedCount (H := G') le_rfl).trans
        ((nonIsolatedCount_le_card G').trans (by simp))
  exact ⟨hc_pos.trans_le (Filter.le_liminf_of_le hbdd.isCoboundedUnder_ge hev), hvac⟩

/-- Sharp minimal positive community degree in the clique/independent-set regime:
`a = \inf\{t ≥ 1 : \mathbf{P}\{Y_1 = t + 1, Q_1 > 0\} > 0\}`. -/
noncomputable def example2MinDeg {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    (Y₁ : Ω₀ → ℕ) (Q₁ : Ω₀ → unitInterval) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ 0 < P₀.real {ω₀ | Y₁ ω₀ = t + 1 ∧ 0 < (Q₁ ω₀ : ℝ)}}

/-- Definitional unfolding of `example2MinDeg`. -/
theorem example2MinDeg_def {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    (Y₁ : Ω₀ → ℕ) (Q₁ : Ω₀ → unitInterval) :
    example2MinDeg P₀ Y₁ Q₁ =
      sInf {t : ℕ | 1 ≤ t ∧ 0 < P₀.real {ω₀ | Y₁ ω₀ = t + 1 ∧ 0 < (Q₁ ω₀ : ℝ)}} := (rfl)

/-- Under `\mathbf{P}\{Y_1 ≥ 2, Q_1 > 0\} > 0`, `1 ≤ example2MinDeg P₀ Y₁ Q₁` and the infimum is
attained. -/
theorem one_le_example2MinDeg {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hPos : 0 < P₀.real {ω₀ | 2 ≤ Y₁ ω₀ ∧ 0 < (Q₁ ω₀ : ℝ)}) :
    1 ≤ example2MinDeg P₀ Y₁ Q₁ ∧
      0 < P₀.real {ω₀ | Y₁ ω₀ = example2MinDeg P₀ Y₁ Q₁ + 1 ∧ 0 < (Q₁ ω₀ : ℝ)} := by
  rw [example2MinDeg_def]
  refine Nat.sInf_mem (s := {t : ℕ | 1 ≤ t ∧ 0 < P₀.real {ω₀ | Y₁ ω₀ = t + 1 ∧ 0 < (Q₁ ω₀ : ℝ)}})
    ?_
  have hsub : {ω₀ | 2 ≤ Y₁ ω₀ ∧ 0 < (Q₁ ω₀ : ℝ)} ⊆
      ⋃ k : ℕ, {ω₀ | Y₁ ω₀ = (k + 1) + 1 ∧ 0 < (Q₁ ω₀ : ℝ)} :=
    fun ω₀ ⟨hy2, hq0⟩ ↦ Set.mem_iUnion.mpr ⟨Y₁ ω₀ - 2, by omega, hq0⟩
  have hex : ∃ k : ℕ, P₀ {ω₀ | Y₁ ω₀ = (k + 1) + 1 ∧ 0 < (Q₁ ω₀ : ℝ)} ≠ 0 := by
    by_contra! hall
    exact measure_ne_zero_of_real_pos hPos (measure_mono_null hsub (measure_iUnion_null hall))
  obtain ⟨k, hk⟩ := hex
  exact ⟨k + 1, Nat.le_add_left 1 k, ENNReal.toReal_pos hk (measure_ne_top P₀ _)⟩

private lemma vertDeg_top_fin {r : ℕ} (v : Fin r) :
    vertDeg (⊤ : SimpleGraph (Fin r)) v = r - 1 := by
  have hnb : (⊤ : SimpleGraph (Fin r)).neighborSet v =
      ((Finset.univ.erase v : Finset (Fin r)) : Set (Fin r)) := by ext w; simp [eq_comm]
  rw [vertDeg_def, hnb, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin]

private lemma degCount_top_fin (r t : ℕ) :
    degCount (⊤ : SimpleGraph (Fin r)) t = if r - 1 = t then r else 0 := by
  rw [degCount_def, degVerts_def]; simp_rw [vertDeg_top_fin]; split_ifs with hrt <;> simp [hrt]

private lemma degCount_bot_fin_of_pos {t : ℕ} (ht : 1 ≤ t) (r : ℕ) :
    degCount (⊥ : SimpleGraph (Fin r)) t = 0 := by
  rw [degCount_def, degVerts_def]
  have hemp : (Finset.univ.filter fun v : Fin r ↦ vertDeg (⊥ : SimpleGraph (Fin r)) v = t) =
      ∅ := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have h0 : vertDeg (⊥ : SimpleGraph (Fin r)) v = 0 := by rw [vertDeg_eq_zero_iff]; simp
    omega
  rw [hemp, Finset.card_empty]

private lemma erdosRenyi_degCount_eq_zero_of_zero {r s : ℕ} {q : unitInterval}
    (hs1 : 1 ≤ s) (hq0 : (q : ℝ) = 0) :
    ∫ G', (degCount G' s : ℝ) ∂erdosRenyiMeasure (Fin r) q = 0 := by
  rw [show q = 0 from Subtype.ext hq0, erdosRenyiMeasure_zero_eq_dirac_bot,
    integral_dirac_finGraph, degCount_bot_fin_of_pos hs1, Nat.cast_zero]

private lemma erdosRenyi_degCount_eq_zero_of_one {r s : ℕ} {q : unitInterval}
    (hr_ne : r - 1 ≠ s) (hq1 : (q : ℝ) = 1) :
    ∫ G', (degCount G' s : ℝ) ∂erdosRenyiMeasure (Fin r) q = 0 := by
  rw [show q = 1 from Subtype.ext hq1, erdosRenyiMeasure_one_eq_dirac_top, integral_dirac_finGraph,
    degCount_top_fin, ite_eq_right_iff.mpr fun h ↦ (hr_ne h).elim, Nat.cast_zero]

/-- In the clique/independent-set regime `\mathbf{P}\{Y_1 ≥ 3, Q_1 ∈ (0, 1)\} = 0`, for every
`n ≥ example2MinDeg P₀ Y₁ Q₁ + 1` and `1 ≤ t < example2MinDeg P₀ Y₁ Q₁`, `kappaDegVal ... t = 0`. -/
theorem example2_kappaDegVal_eq_zero_of_lt {n m : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀)
    (hCase2 : P₀.real {ω₀ | 3 ≤ Y₁ ω₀ ∧ 0 < (Q₁ ω₀ : ℝ) ∧ (Q₁ ω₀ : ℝ) < 1} = 0)
    (hn : example2MinDeg P₀ Y₁ Q₁ + 1 ≤ n)
    {t : ℕ} (ht1 : 1 ≤ t) (ht_lt : t < example2MinDeg P₀ Y₁ Q₁) :
    kappaDegVal n m (bernoulliCommunityRVLaw n m P₀ Y₁ Q₁) (bernoulliCommunityGraph n m) t =
      0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [kappaDegVal_def]
  · rw [kappaDegVal_bernoulli_eq hm_pos hY₁ hQ₁]
    let a := example2MinDeg P₀ Y₁ Q₁
    let g : Ω₀ → ℝ := fun ω₀ ↦
      ∫ H, (degCount H t : ℝ) ∂bernoulliCommunitySingleLaw n (Y₁ ω₀, Q₁ ω₀)
    change ∫ ω₀, g ω₀ ∂P₀ = 0
    rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      (integrable_singleLaw_expectation n hY₁ hQ₁ (fun H ↦ (degCount H t : ℝ)))]
    let N₂ : Set Ω₀ := ⋃ s ∈ Finset.Ico 1 a, {ω₀ | Y₁ ω₀ = s + 1 ∧ 0 < (Q₁ ω₀ : ℝ)}
    have hN₂_zero : P₀ N₂ = 0 := by
      refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun s hs ↦ ?_
      obtain ⟨hs1, hsa⟩ := Finset.mem_Ico.mp hs
      by_contra hne
      have hle : a ≤ s := by
        dsimp only [a]; rw [example2MinDeg_def]
        exact Nat.sInf_le (s := {r : ℕ | 1 ≤ r ∧
          0 < P₀.real {ω₀ | Y₁ ω₀ = r + 1 ∧ 0 < (Q₁ ω₀ : ℝ)}})
          ⟨hs1, ENNReal.toReal_pos hne (measure_ne_top P₀ _)⟩
      omega
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun ω₀ hω₀ ↦ ?_)
      (measure_union_null (measure_eq_zero_of_real_eq_zero hCase2) hN₂_zero)
    by_contra hnot_mem; refine hω₀ ?_
    dsimp only [g]
    rw [integral_degCount_bernoulliCommunitySingleLaw n (Y₁ ω₀, Q₁ ω₀) ht1]; dsimp only
    let y := Y₁ ω₀; let q := Q₁ ω₀; let r := min y n
    rcases eq_or_lt_of_le q.2.1 with hq0 | hq_pos
    · exact erdosRenyi_degCount_eq_zero_of_zero ht1 hq0.symm
    · rcases le_or_gt y 1 with hy1 | hy2
      · have hr1 : r ≤ 1 := (Nat.min_le_left y n).trans hy1
        have hall0 : ∀ G' : SimpleGraph (Fin r), (degCount G' t : ℝ) = 0 := fun G' ↦ by
          have hemp : (Finset.univ.filter fun v : Fin r ↦ vertDeg G' v = t) = ∅ := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            have hlt := vertDeg_lt_card G' v; rw [Fintype.card_fin] at hlt; omega
          simp [degCount_def, degVerts_def, hemp]
        change ∫ G', (degCount G' t : ℝ) ∂erdosRenyiMeasure (Fin r) q = 0
        simp_rw [hall0, integral_zero]
      · rcases le_or_gt y a with hya | hy_gt_a
        · exact False.elim (hnot_mem (Or.inr
            (Set.mem_biUnion (x := y - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
              ⟨by omega, hq_pos⟩)))
        · have hq1 : (q : ℝ) = 1 := by_contra fun hne1 ↦
            hnot_mem (Or.inl ⟨by omega, hq_pos, lt_of_le_of_ne q.2.2 hne1⟩)
          have hr_ge : a + 1 ≤ r := le_min (by omega) hn
          exact erdosRenyi_degCount_eq_zero_of_one (by omega) hq1

/-- **Minimal positive degree in the clique/independent-set case**: `a := example2MinDeg P₀ Y₁ Q₁`
satisfies `1 ≤ a`, `0 < liminf \kappa_N(a)`, and `\kappa_N(t) = 0` for `1 ≤ t < a` when
`a + 1 ≤ n_N`. -/
theorem example2_kConn_deg_case2 {n m : ℕ → ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hPos : 0 < P₀.real {ω₀ | 2 ≤ Y₁ ω₀ ∧ 0 < (Q₁ ω₀ : ℝ)})
    (hCase2 : P₀.real {ω₀ | 3 ≤ Y₁ ω₀ ∧ 0 < (Q₁ ω₀ : ℝ) ∧ (Q₁ ω₀ : ℝ) < 1} = 0) :
    let P := fun N ↦ bernoulliCommunityRVLaw (n N) (m N) P₀ Y₁ Q₁
    let G := fun N ↦ bernoulliCommunityGraph (n N) (m N)
    let a := example2MinDeg P₀ Y₁ Q₁
    1 ≤ a ∧
      0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop ∧
      (∀ᶠ N in atTop, ∀ t, 1 ≤ t → t < a → kappaDegVal (n N) (m N) (P N) (G N) t = 0) ∧
      ((∀ N, a + 1 ≤ n N) → ∀ N t, 1 ≤ t → t < a →
        kappaDegVal (n N) (m N) (P N) (G N) t = 0) := by
  intro P G a
  obtain ⟨ha1, ha_pos⟩ := one_le_example2MinDeg hPos
  let Ej : ℕ → Set Ω₀ := fun j ↦ {ω₀ | Y₁ ω₀ = a + 1 ∧ 1 / ((j + 1 : ℕ) : ℝ) ≤ (Q₁ ω₀ : ℝ)}
  have hEa_sub : {ω₀ | Y₁ ω₀ = a + 1 ∧ 0 < (Q₁ ω₀ : ℝ)} ⊆ ⋃ j : ℕ, Ej j := by
    rintro ω₀ ⟨hya, hq0⟩
    obtain ⟨J, hJ⟩ := exists_nat_gt (Q₁ ω₀ : ℝ)⁻¹
    refine Set.mem_iUnion.mpr ⟨J, hya, ?_⟩
    have h1 := hJ.trans_le (by exact_mod_cast Nat.le_add_right J 1 : (J : ℝ) ≤ ((J + 1 : ℕ) : ℝ))
    rw [one_div]; exact ((inv_lt_comm₀ hq0 (by positivity)).mp h1).le
  have hex_j : ∃ j : ℕ, P₀ (Ej j) ≠ 0 := by
    by_contra! hall
    exact measure_ne_zero_of_real_pos ha_pos (measure_mono_null hEa_sub (measure_iUnion_null hall))
  obtain ⟨j₀, hj₀⟩ := hex_j
  have hEj₀_null : NullMeasurableSet (Ej j₀) P₀ :=
    (hY₁.nullMeasurable (measurableSet_singleton (a + 1))).inter
      ((measurable_subtype_coe.comp_aemeasurable hQ₁).nullMeasurable measurableSet_Ici)
  let p_clq : ℝ := ((a + 1 : ℕ) : ℝ) * (1 / ((j₀ + 1 : ℕ) : ℝ)) ^ (a + 1).choose 2
  have hp_clq_pos : 0 < p_clq := by dsimp [p_clq]; positivity
  let c : ℝ := p_clq * P₀.real (Ej j₀)
  have hc_pos : 0 < c := mul_pos hp_clq_pos (ENNReal.toReal_pos hj₀ (measure_ne_top P₀ _))
  have hev_lo : ∀ᶠ N in atTop, c ≤ kappaDegVal (n N) (m N) (P N) (G N) a := by
    filter_upwards [hn.eventually_ge_atTop (a + 1), hm.eventually_ge_atTop 1] with N hna hm1
    rw [kappaDegVal_bernoulli_eq hm1 hY₁ hQ₁]
    have hlow_int : ∫ ω₀, (Ej j₀).indicator (fun _ ↦ p_clq) ω₀ ∂P₀ = c := by
      rw [integral_indicator₀ hEj₀_null, setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hlow_int]
    refine integral_mono ((integrable_const p_clq).indicator₀ hEj₀_null)
      (integrable_singleLaw_expectation (n N) hY₁ hQ₁ _) fun ω₀ ↦ ?_
    by_cases hω : ω₀ ∈ Ej j₀
    · rw [Set.indicator_of_mem hω]
      obtain ⟨hya, hq_lo⟩ := hω
      dsimp only; rw [integral_degCount_bernoulliCommunitySingleLaw (n N) (Y₁ ω₀, Q₁ ω₀) ha1]
      dsimp only; rw [hya, Nat.min_eq_left hna]
      let μ := erdosRenyiMeasure (Fin (a + 1)) (Q₁ ω₀)
      have htop_prob : μ.real {(⊤ : SimpleGraph (Fin (a + 1)))} =
          (Q₁ ω₀ : ℝ) ^ (a + 1).choose 2 := by
        have hset : ({(⊤ : SimpleGraph (Fin (a + 1)))} : Set (SimpleGraph (Fin (a + 1)))) =
            {G | G.IsClique (Finset.univ : Finset (Fin (a + 1)))} := by
          ext G
          simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Finset.coe_univ,
            SimpleGraph.isClique_iff, Set.Pairwise, Set.mem_univ, true_implies]
          exact ⟨by rintro rfl _ _ huv; simp [huv],
            fun h ↦ by ext u v; by_cases huv : u = v <;> simp [huv, h]⟩
        rw [hset]
        simpa only [Finset.card_univ, Fintype.card_fin] using
          erdosRenyiMeasure_real_isClique (Fin (a + 1)) (Q₁ ω₀) Finset.univ
      have hmeas_top : MeasurableSet ({(⊤ : SimpleGraph (Fin (a + 1)))} :
          Set (SimpleGraph (Fin (a + 1)))) :=
        (SimpleGraph.measurableSpace_simpleGraph_eq_top _).ge _ trivial
      calc p_clq
          ≤ ((a + 1 : ℕ) : ℝ) * (Q₁ ω₀ : ℝ) ^ (a + 1).choose 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq_lo _)
              (Nat.cast_nonneg _)
        _ = ∫ G', ({(⊤ : SimpleGraph (Fin (a + 1)))} :
              Set (SimpleGraph (Fin (a + 1)))).indicator
              (fun _ ↦ ((a + 1 : ℕ) : ℝ)) G' ∂μ := by
            rw [htop_prob.symm, integral_indicator hmeas_top, setIntegral_const, smul_eq_mul,
              mul_comm]
        _ ≤ ∫ G', (degCount G' a : ℝ) ∂μ :=
            integral_mono (integrable_finGraph _) (integrable_finGraph _) fun G' ↦ by
              by_cases hG' : G' = ⊤
              · subst hG'; simp [Set.indicator_of_mem, degCount_top_fin]
              · simp [hG', Nat.cast_nonneg]
    · rw [Set.indicator_of_notMem hω]; exact integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) := by
    refine ⟨((a + 1 : ℕ) : ℝ), eventually_map.mpr (Eventually.of_forall fun N ↦ ?_)⟩
    rw [kappaDegVal_def]
    refine avg_fin_le (Nat.cast_nonneg _) fun i ↦ ?_
    rw [integral_bernoulliCommunityGraph (n N) (m N) hY₁ hQ₁ i (fun H ↦ (degCount H a : ℝ))]
    have hae_le : ∀ᵐ ω₀ ∂P₀,
        (∫ H, (degCount H a : ℝ) ∂bernoulliCommunitySingleLaw (n N) (Y₁ ω₀, Q₁ ω₀)) ≤
          ((a + 1 : ℕ) : ℝ) := by
      rw [eventually_iff, mem_ae_iff]
      refine measure_mono_null (fun ω₀ hω₀ ↦ ?_) (measure_eq_zero_of_real_eq_zero hCase2)
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω₀
      by_contra hnot_N₁; refine not_lt_of_ge ?_ hω₀
      rw [integral_degCount_bernoulliCommunitySingleLaw (n N) (Y₁ ω₀, Q₁ ω₀) ha1]; dsimp only
      let r := min (Y₁ ω₀) (n N)
      rcases le_or_gt r (a + 1) with hr_le | hr_gt
      · exact integral_finGraph_le_const fun G' ↦ by
          exact_mod_cast (degCount_le_nonIsolatedCount (H := G') ha1).trans
            ((nonIsolatedCount_le_card G').trans (by rw [Fintype.card_fin]; exact hr_le))
      · have hy3 : 3 ≤ Y₁ ω₀ := by
          have := lt_of_lt_of_le hr_gt (Nat.min_le_left _ _); omega
        change ∫ G', (degCount G' a : ℝ) ∂erdosRenyiMeasure (Fin r) (Q₁ ω₀) ≤ _
        rcases eq_or_lt_of_le (Q₁ ω₀).2.1 with h0 | hpos
        · rw [erdosRenyi_degCount_eq_zero_of_zero ha1 h0.symm]; exact Nat.cast_nonneg _
        · have hq1 : (Q₁ ω₀ : ℝ) = 1 := by_contra fun hne1 ↦
            hnot_N₁ ⟨hy3, hpos, lt_of_le_of_ne (Q₁ ω₀).2.2 hne1⟩
          rw [erdosRenyi_degCount_eq_zero_of_one (by omega) hq1]; exact Nat.cast_nonneg _
    exact (integral_mono_ae (integrable_singleLaw_expectation (n N) hY₁ hQ₁ _)
      (integrable_const _) hae_le).trans_eq
      (by rw [integral_const, smul_eq_mul, probReal_univ, one_mul])
  refine ⟨ha1, hc_pos.trans_le (Filter.le_liminf_of_le hbdd.isCoboundedUnder_ge hev_lo), ?_,
    fun hall N t ht1 ht_lt ↦ example2_kappaDegVal_eq_zero_of_lt hY₁ hQ₁ hCase2 (hall N) ht1 ht_lt⟩
  filter_upwards [hn.eventually_ge_atTop (a + 1)] with N hna t ht1 ht_lt
  exact example2_kappaDegVal_eq_zero_of_lt hY₁ hQ₁ hCase2 hna ht1 ht_lt

/-- Uniform `r`-th moment bound: whenever `\mathbf{E}[Y_1^r] < \infty`, the community mixture
`r`-th moment is bounded above by `\mathbf{E}[Y_1^r]` for all `n` and `m`. -/
theorem example2_moment_bound (n m r : ℕ) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀)
    (hMom : Integrable (fun ω₀ ↦ (Y₁ ω₀ : ℝ) ^ r) P₀) :
    (m : ℝ)⁻¹ * ∑ i : Fin m,
      ∫ ω, (nonIsolatedCount (bernoulliCommunityGraph n m i ω) : ℝ) ^ r
        ∂bernoulliCommunityRVLaw n m P₀ Y₁ Q₁ ≤
      ∫ ω₀, (Y₁ ω₀ : ℝ) ^ r ∂P₀ := by
  refine avg_fin_le (integral_nonneg fun _ ↦ pow_nonneg (Nat.cast_nonneg _) r) fun i ↦ ?_
  rw [integral_bernoulliCommunityGraph n m hY₁ hQ₁ i (fun H ↦ (nonIsolatedCount H : ℝ) ^ r)]
  refine integral_mono (integrable_singleLaw_expectation n hY₁ hQ₁ _) hMom fun ω₀ ↦ ?_
  dsimp only
  rw [integral_comp_nonIsolatedCount_bernoulliCommunitySingleLaw n (Y₁ ω₀, Q₁ ω₀)
    (fun x ↦ (x : ℝ) ^ r)]
  exact integral_finGraph_le_const fun G' ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast (nonIsolatedCount_le_card G').trans (by simp)) r

/-- When `\mathbf{E}[Y_1^r] < \infty`, the community mixture `r`-th moments are bounded along
`atTop`. -/
theorem example2_moment_isBoundedUnder (n m : ℕ → ℕ) (r : ℕ) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval}
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀)
    (hMom : Integrable (fun ω₀ ↦ (Y₁ ω₀ : ℝ) ^ r) P₀) :
    IsBoundedUnder (· ≤ ·) atTop (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
      ∫ ω, (nonIsolatedCount (bernoulliCommunityGraph (n N) (m N) i ω) : ℝ) ^ r
        ∂bernoulliCommunityRVLaw (n N) (m N) P₀ Y₁ Q₁) :=
  ⟨∫ ω₀, (Y₁ ω₀ : ℝ) ^ r ∂P₀, eventually_map.mpr
    (Eventually.of_forall fun N ↦ example2_moment_bound (n N) (m N) r hY₁ hQ₁ hMom)⟩

private lemma integrable_natCast_of_integrable_pow {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} {Y₁ : Ω₀ → ℕ} (hY₁ : AEMeasurable Y₁ P₀) {r : ℕ} (hr : 1 ≤ r)
    (hMom : Integrable (fun ω₀ ↦ (Y₁ ω₀ : ℝ) ^ r) P₀) :
    Integrable (fun ω₀ ↦ (Y₁ ω₀ : ℝ)) P₀ := by
  refine hMom.mono'
    ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp_aemeasurable hY₁).aestronglyMeasurable
    (Eventually.of_forall fun ω₀ ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  rcases Nat.eq_zero_or_pos (Y₁ ω₀) with h0 | hpos
  · simp [h0, zero_pow (by omega : r ≠ 0)]
  · exact le_self_pow₀ (by exact_mod_cast hpos) (by omega)

/-- **Vertex-connectivity threshold for Bernoulli communities in the interior-density case**:
when `\mathbf{P}\{Y_1 ≥ 3, Q_1 ∈ (0, 1)\} > 0` and `\mathbf{E}[Y_1^{k + 2}] < \infty`, the union
graph has step size `a = 1`, transitioning from non-`(k + 1)`-connected to `(k + 1)`-connected
around `\lambda_N(k)`. -/
theorem example2_kConnectivity_threshold_case1 {n m : ℕ → ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval} (k : ℕ)
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀)
    (hn : Tendsto n atTop atTop)
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hCase1 : 0 < P₀.real {ω₀ | 3 ≤ Y₁ ω₀ ∧ 0 < (Q₁ ω₀ : ℝ) ∧ (Q₁ ω₀ : ℝ) < 1})
    (hMom : Integrable (fun ω₀ ↦ (Y₁ ω₀ : ℝ) ^ (k + 2)) P₀) :
    let P := fun N ↦ bernoulliCommunityRVLaw (n N) (m N) P₀ Y₁ Q₁
    let G := fun N ↦ bernoulliCommunityGraph (n N) (m N)
    (Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) k) atTop atTop →
      Tendsto (fun N ↦ (P N).real {ω |
        (unionGraph (G N · ω)).IsVertexConnected ((k + 1 : ℕ) : ℕ∞)}) atTop (𝓝 0)) ∧
    (Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) k) atTop atBot →
      Tendsto (fun N ↦ (P N).real {ω |
        (unionGraph (G N · ω)).IsVertexConnected ((k + 1 : ℕ) : ℕ∞)}) atTop (𝓝 1)) ∧
    (Tendsto (fun N ↦ kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N) -
        (Real.log (n N) + (k : ℝ) * Real.log ((m N : ℝ) / n N))) atTop atTop →
      Tendsto (fun N ↦
        (Real.log (n N) + ((k : ℝ) + 1) * Real.log ((m N : ℝ) / n N)) -
          kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N)) atTop atTop →
      Tendsto (fun N ↦ (P N).real {ω | minDeg (unionGraph (G N · ω)) = k + 1})
        atTop (𝓝 1)) := by
  intro P G
  let _ : ∀ N, IsProbabilityMeasure (P N) :=
    fun N ↦ isProbabilityMeasure_bernoulliCommunityRVLaw (n N) (m N) hY₁ hQ₁
  have hm := tendsto_m_of_div hn hm_div
  have hPos : 0 < P₀.real {ω₀ | 2 ≤ Y₁ ω₀ ∧ 0 < (Q₁ ω₀ : ℝ)} :=
    hCase1.trans_le (measureReal_mono (fun _ ⟨hy3, hq0, _⟩ ↦ ⟨by omega, hq0⟩)
      (measure_ne_top P₀ _))
  have hY₁_int := integrable_natCast_of_integrable_pow hY₁ (by omega : 1 ≤ k + 2) hMom
  obtain ⟨hκ1, hκ0⟩ := example2_kConn_deg_case1 hY₁ hQ₁ hn hm hCase1 hY₁_int
  have hmom_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun N ↦ momentVal (n N) (m N) (P N) (G N) ((k + 1) * 1 + 1)) := by
    simpa only [mul_one, add_assoc, one_add_one_eq_two, momentVal_def] using
      example2_moment_isBoundedUnder n m (k + 2) hY₁ hQ₁ hMom
  simpa only [mul_one] using theorem2 (a := 1) (k := k) le_rfl hn hm_div hmO
    (fun N ↦ iIndepFun_bernoulliCommunityGraph (n N) (m N) hY₁ hQ₁)
    (fun N i σ ↦ identDistrib_comap_bernoulliCommunityGraph (n N) (m N) hY₁ hQ₁ i σ)
    (example2_liminf_alphaVal_pos hY₁ hQ₁ hn hm hPos) hκ1 hκ0 hmom_bdd

/-- **Vertex-connectivity threshold for Bernoulli communities in the clique/independent-set case**:
when `\mathbf{P}\{Y_1 ≥ 2, Q_1 > 0\} > 0`, `\mathbf{P}\{Y_1 ≥ 3, Q_1 ∈ (0, 1)\} = 0`, and
`\mathbf{E}[Y_1^{(k + 1)a + 1}] < \infty` for `a = example2MinDeg P₀ Y₁ Q₁`, the union graph
exhibits step-size-`a` vertex-connectivity transitions around `\lambda_N(k)`. -/
theorem example2_kConnectivity_threshold_case2 {n m : ℕ → ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y₁ : Ω₀ → ℕ} {Q₁ : Ω₀ → unitInterval} (k : ℕ)
    (hY₁ : AEMeasurable Y₁ P₀) (hQ₁ : AEMeasurable Q₁ P₀)
    (hn : Tendsto n atTop atTop)
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hPos : 0 < P₀.real {ω₀ | 2 ≤ Y₁ ω₀ ∧ 0 < (Q₁ ω₀ : ℝ)})
    (hCase2 : P₀.real {ω₀ | 3 ≤ Y₁ ω₀ ∧ 0 < (Q₁ ω₀ : ℝ) ∧ (Q₁ ω₀ : ℝ) < 1} = 0)
    (hMom : Integrable
      (fun ω₀ ↦ (Y₁ ω₀ : ℝ) ^ ((k + 1) * example2MinDeg P₀ Y₁ Q₁ + 1)) P₀) :
    let P := fun N ↦ bernoulliCommunityRVLaw (n N) (m N) P₀ Y₁ Q₁
    let G := fun N ↦ bernoulliCommunityGraph (n N) (m N)
    let a := example2MinDeg P₀ Y₁ Q₁
    (Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) k) atTop atTop →
      Tendsto (fun N ↦ (P N).real {ω |
        (unionGraph (G N · ω)).IsVertexConnected ((k * a + 1 : ℕ) : ℕ∞)}) atTop (𝓝 0)) ∧
    (Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) k) atTop atBot →
      Tendsto (fun N ↦ (P N).real {ω |
        (unionGraph (G N · ω)).IsVertexConnected (((k + 1) * a : ℕ) : ℕ∞)}) atTop (𝓝 1)) ∧
    (Tendsto (fun N ↦ kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N) -
        (Real.log (n N) + (k : ℝ) * Real.log ((m N : ℝ) / n N))) atTop atTop →
      Tendsto (fun N ↦
        (Real.log (n N) + ((k : ℝ) + 1) * Real.log ((m N : ℝ) / n N)) -
          kappaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N)) atTop atTop →
      Tendsto (fun N ↦ (P N).real {ω | minDeg (unionGraph (G N · ω)) = (k + 1) * a})
        atTop (𝓝 1)) := by
  intro P G a
  let _ : ∀ N, IsProbabilityMeasure (P N) :=
    fun N ↦ isProbabilityMeasure_bernoulliCommunityRVLaw (n N) (m N) hY₁ hQ₁
  have hm := tendsto_m_of_div hn hm_div
  obtain ⟨ha1, hκa, hκ0_ev, -⟩ := example2_kConn_deg_case2 hY₁ hQ₁ hn hm hPos hCase2
  have hmom_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun N ↦ momentVal (n N) (m N) (P N) (G N) ((k + 1) * a + 1)) := by
    simpa only [momentVal_def] using
      example2_moment_isBoundedUnder n m ((k + 1) * a + 1) hY₁ hQ₁ hMom
  exact theorem2_eventually ha1 hn hm_div hmO
    (fun N ↦ iIndepFun_bernoulliCommunityGraph (n N) (m N) hY₁ hQ₁)
    (fun N i σ ↦ identDistrib_comap_bernoulliCommunityGraph (n N) (m N) hY₁ hQ₁ i σ)
    (example2_liminf_alphaVal_pos hY₁ hQ₁ hn hm hPos) hκa hκ0_ev hmom_bdd

end BernoulliCommunityKConnectivity

/-! ### 4. Counterexample to the Unshifted Minimal-Degree Formula -/

section LiteralMinDegreeCounterexample

/-- **Sharp counterexample for the unshifted minimal-degree formula**: on `(Y_1, Q_1) ≡ (3, 1)`
(scattered random triangles `K_3` on `Fin n`), `\inf\{t ≥ 1 : \mathbf{P}\{Y_1 = t\} > 0\} = 3`
gives `\kappa_3 = 0` and `\kappa_2 = 3 > 0`, whereas `example2MinDeg = 2` satisfies `\kappa_2 = 3`
and `\kappa_1 = 0`. -/
theorem example2_literal_min_degree_counterexample :
    let P₀ : Measure Unit := Measure.dirac ()
    let Y₁ : Unit → ℕ := fun _ ↦ 3
    let Q₁ : Unit → unitInterval := fun _ ↦ 1
    P₀.real {ω₀ | 2 ≤ Y₁ ω₀ ∧ 0 < (Q₁ ω₀ : ℝ)} = 1 ∧
      P₀.real {ω₀ | 3 ≤ Y₁ ω₀ ∧ 0 < (Q₁ ω₀ : ℝ) ∧ (Q₁ ω₀ : ℝ) < 1} = 0 ∧
      sInf {t : ℕ | 1 ≤ t ∧ 0 < P₀.real {ω₀ | Y₁ ω₀ = t}} = 3 ∧
      (∀ n m : ℕ, 3 ≤ n → 1 ≤ m →
        kappaDegVal n m (bernoulliCommunityRVLaw n m P₀ Y₁ Q₁)
            (bernoulliCommunityGraph n m) 3 = 0 ∧
          kappaDegVal n m (bernoulliCommunityRVLaw n m P₀ Y₁ Q₁)
            (bernoulliCommunityGraph n m) 2 = 3) ∧
      example2MinDeg P₀ Y₁ Q₁ = 2 ∧
      (∀ n m t : ℕ, 3 ≤ n → 1 ≤ m → 1 ≤ t → t < 2 →
        kappaDegVal n m (bernoulliCommunityRVLaw n m P₀ Y₁ Q₁)
          (bernoulliCommunityGraph n m) t = 0) := by
  intro P₀ Y₁ Q₁
  have hY₁ : AEMeasurable Y₁ P₀ := measurable_const.aemeasurable
  have hQ₁ : AEMeasurable Q₁ P₀ := measurable_const.aemeasurable
  have hsInf_lit : sInf {t : ℕ | 1 ≤ t ∧ 0 < P₀.real {ω₀ | Y₁ ω₀ = t}} = 3 := by
    have hset : {t : ℕ | 1 ≤ t ∧ 0 < P₀.real {ω₀ | Y₁ ω₀ = t}} = {3} := by
      ext t; by_cases ht : t = 3 <;> simp [P₀, Y₁, ht, eq_comm]
    rw [hset, csInf_singleton]
  have hminDeg : example2MinDeg P₀ Y₁ Q₁ = 2 := by
    rw [example2MinDeg_def]
    have hset : {t : ℕ | 1 ≤ t ∧ 0 < P₀.real {ω₀ | Y₁ ω₀ = t + 1 ∧ 0 < (Q₁ ω₀ : ℝ)}} = {2} := by
      ext t; by_cases ht : t = 2 <;> simp [P₀, Y₁, Q₁, ht]
    rw [hset, csInf_singleton]
  have hdeg_eval : ∀ (n m t : ℕ), 3 ≤ n → 1 ≤ m → 1 ≤ t →
      kappaDegVal n m (bernoulliCommunityRVLaw n m P₀ Y₁ Q₁)
        (bernoulliCommunityGraph n m) t = if t = 2 then 3 else 0 := fun n m t hn3 hm1 ht1 ↦ by
    rw [kappaDegVal_bernoulli_eq hm1 hY₁ hQ₁]; dsimp only [P₀]
    rw [integral_dirac, integral_degCount_bernoulliCommunitySingleLaw n (Y₁ (), Q₁ ()) ht1]
    dsimp only [Y₁, Q₁]; rw [Nat.min_eq_left hn3, erdosRenyiMeasure_one_eq_dirac_top,
      integral_dirac_finGraph, degCount_top_fin]
    by_cases ht2 : t = 2 <;> simp [ht2, eq_comm]
  refine ⟨by simp [P₀, Y₁, Q₁], by simp [P₀, Y₁, Q₁], hsInf_lit,
    fun n m hn3 hm1 ↦ ⟨by simpa using hdeg_eval n m 3 hn3 hm1 (by omega),
      by simpa using hdeg_eval n m 2 hn3 hm1 (by omega)⟩,
    hminDeg, fun n m t hn3 hm1 ht1 hlt2 ↦ ?_⟩
  simpa [show t ≠ 2 by omega] using hdeg_eval n m t hn3 hm1 ht1
end LiteralMinDegreeCounterexample
end Papers.arxiv_2602_02166
end
