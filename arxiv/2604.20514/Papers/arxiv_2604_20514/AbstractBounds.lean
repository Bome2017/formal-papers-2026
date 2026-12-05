module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klippel, "Macroscopic loops in the
   random loop model on sparse random graphs", arXiv:2604.20514,
   https://arxiv.org/abs/2604.20514. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20514.LoopModel
public import Papers.arxiv_2604_20514.LoopMeasure
public import Papers.arxiv_2604_20514.SparseGraphs
public import Papers.arxiv_2604_20514.LoopDrift
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Papers.arxiv_2604_20514.LoopPointProcess
import Papers.arxiv_2604_20514.LoopThinning
import Papers.arxiv_2604_20514.PoissonDiff
import Papers.arxiv_2604_20514.TraceLogConvex
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Abstract Averaged and Pointwise Macroscopic-Loop Bounds

Formalizes the abstract graph-sparsity framework of Andreas Klippel (`arXiv:2604.20514`):
continuity and fundamental-theorem bounds for `loopDrift`, the general averaged lower bound
(`prop:abstract-averaged`), the sparse random graph assumption bundle (`ass:sparse-random-graph`),
the abstract averaged criterion (`thm:abstract-averaged`) and existence of a good time
(`cor:abstract-good-time`), the general pointwise lower bound (`prop:abstract-pointwise`), the
abstract pointwise criterion (`thm:abstract-pointwise`), and the deterministic sparsity / density
observation for acyclic / tree models (`main.tex:792–807`).

## Main declarations

- `Papers.arxiv_2604_20514.averaged_macroLoopProb_ge`: averaged lower bound under `(A1)` and
  edge-density bounds (`prop:abstract-averaged`).
- `Papers.arxiv_2604_20514.SparseRandomGraphAssumptions`: abstract small-set sparsity and
  edge-density assumptions (`ass:sparse-random-graph`).
- `Papers.arxiv_2604_20514.tendsto_averaged_macroLoopProb_of_assumptions`: abstract averaged
  macroscopic-loop criterion (`thm:abstract-averaged`).
- `Papers.arxiv_2604_20514.tendsto_exists_good_time_of_assumptions`: existence of a good time
  with probability tending to `1` (`cor:abstract-good-time`).
- `Papers.arxiv_2604_20514.pointwise_macroLoopProb_ge`: pointwise lower bound for integer
  `θ > 1` (`prop:abstract-pointwise`).
- `Papers.arxiv_2604_20514.tendsto_pointwise_macroLoopProb_of_assumptions`: abstract pointwise
  macroscopic-loop criterion (`thm:abstract-pointwise`).
- `Papers.arxiv_2604_20514.acyclic_smallSetSparsity`,
  `Papers.arxiv_2604_20514.isTree_edgeDensity_tendsto_one`: deterministic sparsity of forests
  and limiting density `1 < c_{θ,u}` of trees (`main.tex:792–807`).

## Source correspondence

- `main.tex`: Section 2.3 (`628–698`, `792–807`), Section 5.1
  (`1723–1921`), and Section 5.4 (`2018–2177`).
-/

open Filter Function MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped Topology

namespace Papers.arxiv_2604_20514

public section

/-! ### 1. Continuity and integral lower bound for `loopDrift` -/

private lemma continuousOn_integral_pow_mul_bounded {V : Type*} [Fintype V] (G : SimpleGraph V)
    {θ u : ℝ} (hθ : 0 < θ) {g : Measure (MarkPoint G) → ℝ} (hg : Measurable g) (B : ℝ)
    (hB : ∀ ξ, |g ξ| ≤ B) :
    ContinuousOn
      (fun t : ℝ ↦ ∫ ξ, θ ^ measLoopCount G ξ * g ξ ∂loopPointLaw G t u)
      (Set.Ici 0) := by
  let F : Measure (MarkPoint G) → ℝ := fun ξ ↦ θ ^ measLoopCount G ξ * g ξ
  have hFm : Measurable F :=
    ((Measurable.of_discrete (f := fun k : ℕ ↦ θ ^ k)).comp
      (measurable_measLoopCount G)).mul hg
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let R : ℝ := max 1 θ
  let C : ℝ := B * max 1 (θ ^ Fintype.card V)
  have hR : 0 ≤ R := zero_le_one.trans (le_max_left 1 θ)
  have hC : 0 ≤ C := mul_nonneg hB0 (zero_le_one.trans (le_max_left 1 _))
  have hF : ∀ ξ : Measure (MarkPoint G), IsFiniteMeasure ξ →
      |F ξ| ≤ C * R ^ Nat.floor (ξ univ).toReal := fun ξ hfin ↦ by
    have hle := measLoopCount_le_card_add_floor G hfin.measure_univ_lt_top.ne
    have hRF : R ^ Fintype.card V ≤ max 1 (θ ^ Fintype.card V) := by
      rcases le_total θ 1 with h1 | h1
      · rw [show R = 1 from max_eq_left h1, one_pow]; exact le_max_left _ _
      · rw [show R = θ from max_eq_right h1]; exact le_max_right _ _
    have hpow : θ ^ measLoopCount G ξ ≤ max 1 (θ ^ Fintype.card V) *
        R ^ Nat.floor (ξ univ).toReal := by
      calc θ ^ measLoopCount G ξ
          ≤ R ^ measLoopCount G ξ := pow_le_pow_left₀ hθ.le (le_max_right 1 θ) _
        _ ≤ R ^ (Fintype.card V + Nat.floor (ξ univ).toReal) :=
            pow_le_pow_right₀ (le_max_left 1 θ) hle
        _ = R ^ Fintype.card V * R ^ Nat.floor (ξ univ).toReal := pow_add R _ _
        _ ≤ max 1 (θ ^ Fintype.card V) * R ^ Nat.floor (ξ univ).toReal :=
            mul_le_mul_of_nonneg_right hRF (pow_nonneg hR _)
    dsimp only [F, C]
    rw [abs_mul, abs_of_nonneg (pow_nonneg hθ.le _)]
    calc θ ^ measLoopCount G ξ * |g ξ|
        ≤ θ ^ measLoopCount G ξ * B := mul_le_mul_of_nonneg_left (hB ξ) (pow_nonneg hθ.le _)
      _ = B * θ ^ measLoopCount G ξ := mul_comm _ _
      _ ≤ B * (max 1 (θ ^ Fintype.card V) * R ^ Nat.floor (ξ univ).toReal) :=
          mul_le_mul_of_nonneg_left hpow hB0
      _ = C * R ^ Nat.floor (ξ univ).toReal := by ring
  have heq : (fun t : ℝ ↦ ∫ ξ, F ξ ∂loopPointLaw G t u) =
      fun t : ℝ ↦ ∫ ξ, F ξ ∂(ENNReal.ofReal t • baseIntensity G 1 u).finitePoissonLawOf := by
    ext t
    rw [loopPointLaw_def, baseIntensity_def, baseIntensity_def, ENNReal.ofReal_one, one_smul]
  rw [heq]
  intro t ht
  exact (hasDerivWithinAt_integral_finitePoissonLawOf (baseIntensity G 1 u)
    hFm hC hR hF ht).continuousWithinAt

/-- Continuity of `t ↦ P^G_{θ,t,u}(A_η)` on `[0, ∞)`. -/
theorem continuousOn_weightedLoopProb_macroLoopEvent {V : Type*} [Fintype V]
    (G : SimpleGraph V) {θ u η : ℝ} (hθ : 0 < θ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ContinuousOn (fun t : ℝ ↦ weightedLoopProb G θ t u (macroLoopEvent G η)) (Set.Ici 0) := by
  have hnum : ContinuousOn
      (fun t : ℝ ↦ ∫ ξ, θ ^ measLoopCount G ξ * measMacroInd G η ξ ∂loopPointLaw G t u)
      (Set.Ici 0) :=
    continuousOn_integral_pow_mul_bounded G hθ (measurable_measMacroInd G η) 1 fun ξ ↦ by
      rw [abs_of_nonneg (measMacroInd_nonneg G η ξ)]
      exact measMacroInd_le_one G η ξ
  have hden : ContinuousOn (fun t : ℝ ↦ partitionFun G θ t u) (Set.Ici 0) :=
    fun t ht ↦ (hasDerivWithinAt_partitionFun G hθ hu0 hu1 ht).continuousWithinAt
  have hdiv : ContinuousOn
      (fun t : ℝ ↦
        (∫ ξ, θ ^ measLoopCount G ξ * measMacroInd G η ξ ∂loopPointLaw G t u) /
          partitionFun G θ t u)
      (Set.Ici 0) :=
    hnum.div hden fun t _ ↦ (partitionFun_pos G hθ t u).ne'
  exact hdiv.congr fun t _ ↦ weightedLoopProb_macroLoopEvent G hθ t u η

/-- Continuity of `t ↦ D_{θ,u}(t)` on `[0, ∞)`. -/
theorem continuousOn_loopDrift {V : Type*} [Fintype V] (G : SimpleGraph V)
    {θ u : ℝ} (hθ : 0 < θ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ContinuousOn (fun t : ℝ ↦ loopDrift G θ t u) (Set.Ici 0) := by
  let E : ℝ := Fintype.card (GraphEdge G)
  let g : Measure (MarkPoint G) → ℝ := fun ξ ↦
    (1 + θ * u) * measJPlus G ξ + (1 + θ * (1 - u)) * measJMinus G ξ - E
  have hgm : Measurable g :=
    (((measurable_measJPlus G).const_mul _).add
      ((measurable_measJMinus G).const_mul _)).sub measurable_const
  have hgbd : ∀ ξ, |g ξ| ≤ (|1 + θ * u| + |1 + θ * (1 - u)| + 1) * E := fun ξ ↦ by
    have h1 := measJPlus_nonneg G ξ
    have h2 := measJMinus_nonneg G ξ
    have h3 := measJPlus_add_measJMinus_le_card G ξ
    have hJ1 : measJPlus G ξ ≤ E := by dsimp [E]; linarith
    have hJ2 : measJMinus G ξ ≤ E := by dsimp [E]; linarith
    have hEnn : 0 ≤ E := Nat.cast_nonneg _
    dsimp only [g]
    calc |(1 + θ * u) * measJPlus G ξ + (1 + θ * (1 - u)) * measJMinus G ξ - E|
        ≤ |(1 + θ * u) * measJPlus G ξ + (1 + θ * (1 - u)) * measJMinus G ξ| + |E| :=
            abs_sub _ _
      _ ≤ |1 + θ * u| * |measJPlus G ξ| + |1 + θ * (1 - u)| * |measJMinus G ξ| + E := by
            rw [abs_of_nonneg hEnn]
            exact add_le_add ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul])) le_rfl
      _ ≤ (|1 + θ * u| + |1 + θ * (1 - u)| + 1) * E := by
            rw [abs_of_nonneg h1, abs_of_nonneg h2]
            nlinarith [abs_nonneg (1 + θ * u), abs_nonneg (1 + θ * (1 - u))]
  have hnum := continuousOn_integral_pow_mul_bounded (u := u) G hθ hgm _ hgbd
  have hden : ContinuousOn (fun t : ℝ ↦ partitionFun G θ t u) (Set.Ici 0) :=
    fun t ht ↦ (hasDerivWithinAt_partitionFun G hθ hu0 hu1 ht).continuousWithinAt
  have hdiv := hnum.div hden fun t _ ↦ (partitionFun_pos G hθ t u).ne'
  refine hdiv.congr fun t ht ↦ ?_
  rw [loopDrift_eq G hθ hu0 hu1 ht, weightedLoopExp_eq G hθ t u]
  rfl

private lemma integral_loopDrift_ge {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {θ u a s : ℝ} (hθ : 0 < θ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ha : 0 ≤ a) (hs : 0 < s) :
    -(capC θ * Fintype.card V) ≤ ∫ t in a..a + s, loopDrift G θ t u := by
  have has : a ≤ a + s := by linarith
  have hIcc : Set.Icc a (a + s) ⊆ Set.Ici 0 := fun t ht ↦ ha.trans ht.1
  have hint : IntervalIntegrable (fun t : ℝ ↦ loopDrift G θ t u) volume a (a + s) :=
    ((continuousOn_loopDrift G hθ hu0 hu1).mono hIcc).intervalIntegrable_of_Icc has
  by_cases h1 : θ = 1
  · subst h1
    let f : ℝ → ℝ := fun t ↦ weightedLoopExp G 1 t u (fun ξ ↦ (measLoopCount G ξ : ℝ))
    have hcont : ContinuousOn f (Set.Icc a (a + s)) := fun t ht ↦
      (hasDerivWithinAt_expectedLoopCount G hu0 hu1 (hIcc ht)).continuousWithinAt.mono hIcc
    have hderiv : ∀ t ∈ Set.Ioo a (a + s), HasDerivAt f (loopDrift G 1 t u) t := fun t ht ↦ by
      have ht0 : 0 < t := lt_of_le_of_lt ha ht.1
      rw [loopDrift_eq G one_pos hu0 hu1 ht0.le]
      exact hasDerivAt_expectedLoopCount G hu0 hu1 ht0
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le has hcont hderiv hint
    have hsub := expectedLoopCount_sub_le G hu0 hu1 ha hs
    rw [hftc, capC_one, one_mul]
    linarith
  · let f : ℝ → ℝ := fun t ↦ (θ / (θ - 1)) * Real.log (partitionFun G θ t u)
    have hcont : ContinuousOn f (Set.Icc a (a + s)) := fun t ht ↦
      ((hasDerivWithinAt_log_partitionFun G hθ hu0 hu1
        (hIcc ht)).const_mul _).continuousWithinAt.mono hIcc
    have hderiv : ∀ t ∈ Set.Ioo a (a + s), HasDerivAt f (loopDrift G θ t u) t := fun t ht ↦ by
      have ht0 : 0 < t := lt_of_le_of_lt ha ht.1
      have hd := (hasDerivAt_log_partitionFun G hθ hu0 hu1 ht0).const_mul (θ / (θ - 1))
      refine hd.congr_deriv ?_
      rw [loopDrift_eq G hθ hu0 hu1 ht0.le]
      have h1' : θ - 1 ≠ 0 := sub_ne_zero.mpr h1
      have hθ' : θ ≠ 0 := hθ.ne'
      field_simp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le has hcont hderiv hint
    rw [hftc, capC_ne_one h1]
    dsimp only [f]
    rw [← mul_sub]
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hlog := log_partitionFun_sub_le_of_le_one G hθ hlt.le hu0 hu1 ha hs
      have hneg : θ / (θ - 1) = -(θ / |θ - 1|) := by
        rw [abs_of_neg (sub_neg.mpr hlt)]
        have h10 : θ - 1 ≠ 0 := sub_ne_zero.mpr hlt.ne
        have h01 : -(θ - 1) ≠ 0 := neg_ne_zero.mpr h10
        field_simp
      rw [hneg, neg_mul]
      have hcoef : 0 ≤ θ / |θ - 1| := div_nonneg hθ.le (abs_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hlog hcoef
      calc -(θ * |Real.log θ| / |θ - 1| * (Fintype.card V : ℝ))
          = -(θ / |θ - 1| * ((Fintype.card V : ℝ) * |Real.log θ|)) := by ring
        _ ≤ -(θ / |θ - 1| *
            (Real.log (partitionFun G θ (a + s) u) - Real.log (partitionFun G θ a u))) := by
            linarith
    · have hlog := le_log_partitionFun_sub_of_one_le G hgt.le hu0 hu1 ha hs
      have hpos : θ / (θ - 1) = θ / |θ - 1| := by
        rw [abs_of_pos (sub_pos.mpr hgt)]
      rw [hpos]
      have hcoef : 0 ≤ θ / |θ - 1| := div_nonneg hθ.le (abs_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hlog hcoef
      calc -(θ * |Real.log θ| / |θ - 1| * (Fintype.card V : ℝ))
          = θ / |θ - 1| * (-((Fintype.card V : ℝ) * |Real.log θ|)) := by ring
        _ ≤ θ / |θ - 1| *
            (Real.log (partitionFun G θ (a + s) u) - Real.log (partitionFun G θ a u)) := hmul

private lemma weightedLoopProb_macroLoopEvent_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) {θ : ℝ} (hθ : 0 < θ) (t u η : ℝ) :
    0 ≤ weightedLoopProb G θ t u (macroLoopEvent G η) := by
  rw [weightedLoopProb_macroLoopEvent G hθ t u η]
  exact div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (pow_nonneg hθ.le _)
    (measMacroInd_nonneg G η _)) (partitionFun_pos G hθ t u).le

/-! ### 2. Abstract averaged and pointwise bounds on finite graphs -/

/-- **Averaged lower bound under small-set sparsity and edge-density control**
(`prop:abstract-averaged`, `main.tex:1723–1859`). -/
theorem averaged_macroLoopProb_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u θ η ε m_minus m_plus a s : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hθ : 0 < θ)
    (hsp : smallSetSparsity G η ε)
    (hm_pos : 0 < m_minus)
    (hm_lo : m_minus ≤ (G.edgeFinset.card : ℝ) / Fintype.card V)
    (hm_hi : (G.edgeFinset.card : ℝ) / Fintype.card V ≤ m_plus)
    (hdenom : 0 < (1 + θ) * m_plus - cCoeff θ u * (1 + ε))
    (ha : 0 ≤ a) (hs : 0 < s) :
    (m_minus - cCoeff θ u * (1 + ε) - capC θ / s) /
        ((1 + θ) * m_plus - cCoeff θ u * (1 + ε)) ≤
      (1 / s) * ∫ t in a..a + s, weightedLoopProb G θ t u (macroLoopEvent G η) := by
  have hn_ne : Fintype.card V ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, div_zero] at hm_lo
    linarith
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_ne)
  have _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hn_ne)
  have hIcc : Set.Icc a (a + s) ⊆ Set.Ici 0 := fun t ht ↦ ha.trans ht.1
  have has : a ≤ a + s := by linarith
  let E : ℝ := G.edgeFinset.card
  let N : ℝ := Fintype.card V
  let c : ℝ := cCoeff θ u
  let A_const : ℝ := c * (1 + ε) * N - E
  let B_const : ℝ := (1 + θ) * E - c * (1 + ε) * N
  let P : ℝ → ℝ := fun t ↦ weightedLoopProb G θ t u (macroLoopEvent G η)
  have hP_cont : ContinuousOn P (Set.Icc a (a + s)) :=
    (continuousOn_weightedLoopProb_macroLoopEvent G hθ hu0 hu1).mono hIcc
  have hD_cont : ContinuousOn (fun t ↦ loopDrift G θ t u) (Set.Icc a (a + s)) :=
    (continuousOn_loopDrift G hθ hu0 hu1).mono hIcc
  have hint_D : IntervalIntegrable (fun t ↦ loopDrift G θ t u) volume a (a + s) :=
    hD_cont.intervalIntegrable_of_Icc has
  have hint_P : IntervalIntegrable P volume a (a + s) :=
    hP_cont.intervalIntegrable_of_Icc has
  have hint_rhs : IntervalIntegrable (fun t ↦ A_const + B_const * P t) volume a (a + s) :=
    intervalIntegrable_const.add (hint_P.const_mul B_const)
  have hmono : ∀ t ∈ Set.Icc a (a + s), loopDrift G θ t u ≤ A_const + B_const * P t := by
    intro t ht
    have hd := loopDrift_le_of_smallSetSparsity G hsp hθ hu0 hu1 (hIcc ht)
    rwa [card_graphEdge] at hd
  have hint_mono := intervalIntegral.integral_mono_on has hint_D hint_rhs hmono
  have hint_rhs_eq : ∫ t in a..a + s, (A_const + B_const * P t) =
      s * A_const + B_const * ∫ t in a..a + s, P t := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hint_P.const_mul B_const),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp [show a + s - a = s by ring]
  have hD_ge := integral_loopDrift_ge G hθ hu0 hu1 ha hs
  have hE_lo : m_minus * N ≤ E := (le_div_iff₀ hn_pos).mp hm_lo
  have hE_hi : E ≤ m_plus * N := (div_le_iff₀ hn_pos).mp hm_hi
  have hP_int_nn : 0 ≤ ∫ t in a..a + s, P t :=
    intervalIntegral.integral_nonneg has fun t _ ↦
      weightedLoopProb_macroLoopEvent_nonneg G hθ t u η
  have hA_le : s * A_const ≤ s * (c * (1 + ε) * N - m_minus * N) := by
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    dsimp only [A_const]; linarith
  have hB_le : B_const * ∫ t in a..a + s, P t ≤
      ((1 + θ) * (m_plus * N) - c * (1 + ε) * N) * ∫ t in a..a + s, P t := by
    refine mul_le_mul_of_nonneg_right ?_ hP_int_nn
    dsimp only [B_const]
    have h1θ : 0 ≤ 1 + θ := by linarith
    nlinarith
  have hcomb : -capC θ * N ≤ s * (c * (1 + ε) * N - m_minus * N) +
      N * ((1 + θ) * m_plus - c * (1 + ε)) * ∫ t in a..a + s, P t := by
    calc -capC θ * N = -(capC θ * N) := by ring
      _ ≤ ∫ t in a..a + s, loopDrift G θ t u := hD_ge
      _ ≤ ∫ t in a..a + s, (A_const + B_const * P t) := hint_mono
      _ = s * A_const + B_const * ∫ t in a..a + s, P t := hint_rhs_eq
      _ ≤ s * (c * (1 + ε) * N - m_minus * N) +
            ((1 + θ) * (m_plus * N) - c * (1 + ε) * N) * ∫ t in a..a + s, P t :=
          add_le_add hA_le hB_le
      _ = s * (c * (1 + ε) * N - m_minus * N) +
            N * ((1 + θ) * m_plus - c * (1 + ε)) * ∫ t in a..a + s, P t := by ring
  have hscaled : N * (m_minus - c * (1 + ε) - capC θ / s) * s ≤
      ((1 / s) * ∫ t in a..a + s, P t) * (N * ((1 + θ) * m_plus - c * (1 + ε)) * s) := by
    have hs_ne : s ≠ 0 := hs.ne'
    have h1 : N * (m_minus - c * (1 + ε) - capC θ / s) * s =
        -capC θ * N - s * (c * (1 + ε) * N - m_minus * N) := by
      field_simp; ring
    have h2 : ((1 / s) * ∫ t in a..a + s, P t) * (N * ((1 + θ) * m_plus - c * (1 + ε)) * s) =
        N * ((1 + θ) * m_plus - c * (1 + ε)) * ∫ t in a..a + s, P t := by
      field_simp
    linarith
  have hden_pos : 0 < N * ((1 + θ) * m_plus - c * (1 + ε)) * s := by positivity
  have hdiv' := (div_le_iff₀ hden_pos).2 hscaled
  have hN_ne : N ≠ 0 := hn_pos.ne'
  have hs_ne : s ≠ 0 := hs.ne'
  have hden_ne : (1 + θ) * m_plus - c * (1 + ε) ≠ 0 := hdenom.ne'
  calc (m_minus - c * (1 + ε) - capC θ / s) / ((1 + θ) * m_plus - c * (1 + ε))
      = (N * (m_minus - c * (1 + ε) - capC θ / s) * s) /
          (N * ((1 + θ) * m_plus - c * (1 + ε)) * s) := by field_simp
    _ ≤ (1 / s) * ∫ t in a..a + s, P t := hdiv'

/-- **Pointwise lower bound under sparsity, edge-density control, and log-convexity**
(`prop:abstract-pointwise`, `main.tex:2018–2049`). -/
theorem pointwise_macroLoopProb_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u η ε m_minus m_plus t : ℝ} {θ : ℕ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hθ : 1 < θ)
    (hsp : smallSetSparsity G η ε)
    (hm_pos : 0 < m_minus)
    (hm_lo : m_minus ≤ (G.edgeFinset.card : ℝ) / Fintype.card V)
    (hm_hi : (G.edgeFinset.card : ℝ) / Fintype.card V ≤ m_plus)
    (hm_gt : cCoeff (θ : ℝ) u * (1 + ε) < m_minus)
    (ht : (θ : ℝ) * Real.log θ /
        (((θ : ℝ) - 1) * (m_minus - cCoeff (θ : ℝ) u * (1 + ε))) < t) :
    (m_minus - cCoeff (θ : ℝ) u * (1 + ε) -
        (θ : ℝ) * Real.log θ / (((θ : ℝ) - 1) * t)) /
        ((1 + (θ : ℝ)) * m_plus - cCoeff (θ : ℝ) u * (1 + ε)) ≤
      weightedLoopProb G (θ : ℝ) t u (macroLoopEvent G η) := by
  have hn_ne : Fintype.card V ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, div_zero] at hm_lo
    linarith
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_ne)
  have _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hn_ne)
  have hθR_gt1 : (1 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ
  have hθR_pos : (0 : ℝ) < (θ : ℝ) := zero_lt_one.trans hθR_gt1
  have hθ1_pos : (0 : ℝ) < (θ : ℝ) - 1 := sub_pos.mpr hθR_gt1
  have hlog_pos : 0 < Real.log (θ : ℝ) := Real.log_pos hθR_gt1
  have hthresh_pos : 0 < (θ : ℝ) * Real.log θ /
      (((θ : ℝ) - 1) * (m_minus - cCoeff (θ : ℝ) u * (1 + ε))) :=
    div_pos (mul_pos hθR_pos hlog_pos) (mul_pos hθ1_pos (sub_pos.mpr hm_gt))
  have ht_pos : 0 < t := hthresh_pos.trans ht
  have hconv := convexOn_log_partitionFun G θ (lt_trans zero_lt_one hθ) hu0 hu1
  obtain ⟨f', hf'⟩ : ∃ f' : ℝ,
      HasDerivAt (fun s ↦ Real.log (partitionFun G (θ : ℝ) s u)) f' t ∧
      loopDrift G (θ : ℝ) t u = ((θ : ℝ) / ((θ : ℝ) - 1)) * f' := by
    refine ⟨((θ - 1) / θ) * weightedLoopExp G (θ : ℝ) t u (fun ξ ↦
        (1 + θ * u) * measJPlus G ξ + (1 + θ * (1 - u)) * measJMinus G ξ -
          (Fintype.card (GraphEdge G) : ℝ)),
      hasDerivAt_log_partitionFun G hθR_pos hu0 hu1 ht_pos, ?_⟩
    rw [loopDrift_eq G hθR_pos hu0 hu1 ht_pos.le]
    have hθ_ne : (θ : ℝ) ≠ 0 := hθR_pos.ne'
    have hθ1_ne : (θ : ℝ) - 1 ≠ 0 := hθ1_pos.ne'
    field_simp
  have hslope := hconv.slope_le_of_hasDerivAt (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
    ht_pos.le ht_pos hf'.1
  rw [slope_def_field, sub_zero] at hslope
  have hZ0 : Real.log (partitionFun G (θ : ℝ) 0 u) = (Fintype.card V : ℝ) * Real.log θ := by
    rw [partitionFun_zero_time, Real.log_pow]
  have hZt : Real.log (θ : ℝ) ≤ Real.log (partitionFun G (θ : ℝ) t u) :=
    Real.log_le_log hθR_pos (le_partitionFun_of_one_le G hθR_gt1.le ht_pos.le hu0 hu1)
  have hf'_lb : -((Fintype.card V : ℝ) * Real.log θ) / t ≤ f' := by
    have hnum : -((Fintype.card V : ℝ) * Real.log θ) ≤
        Real.log (partitionFun G (θ : ℝ) t u) - Real.log (partitionFun G (θ : ℝ) 0 u) := by
      rw [hZ0]; linarith
    exact (div_le_div_of_nonneg_right hnum ht_pos.le).trans hslope
  have hD_lb : -((θ : ℝ) * Real.log θ / (((θ : ℝ) - 1) * t)) * Fintype.card V ≤
      loopDrift G (θ : ℝ) t u := by
    rw [hf'.2]
    have hcoef : 0 ≤ (θ : ℝ) / ((θ : ℝ) - 1) := div_nonneg hθR_pos.le hθ1_pos.le
    calc -((θ : ℝ) * Real.log θ / (((θ : ℝ) - 1) * t)) * Fintype.card V
        = ((θ : ℝ) / ((θ : ℝ) - 1)) * (-((Fintype.card V : ℝ) * Real.log θ) / t) := by
          field_simp
      _ ≤ ((θ : ℝ) / ((θ : ℝ) - 1)) * f' := mul_le_mul_of_nonneg_left hf'_lb hcoef
  have hD_ub := loopDrift_le_of_smallSetSparsity G hsp hθR_pos hu0 hu1 ht_pos.le
  rw [card_graphEdge] at hD_ub
  let E : ℝ := G.edgeFinset.card
  let N : ℝ := Fintype.card V
  let c : ℝ := cCoeff (θ : ℝ) u
  let P : ℝ := weightedLoopProb G (θ : ℝ) t u (macroLoopEvent G η)
  have hE_lo : m_minus * N ≤ E := (le_div_iff₀ hn_pos).mp hm_lo
  have hE_hi : E ≤ m_plus * N := (div_le_iff₀ hn_pos).mp hm_hi
  have hP_nn : 0 ≤ P := weightedLoopProb_macroLoopEvent_nonneg G hθR_pos t u η
  have hm_le : m_minus ≤ m_plus := hm_lo.trans hm_hi
  have hdenom : 0 < (1 + (θ : ℝ)) * m_plus - c * (1 + ε) := by
    have h1 : m_minus ≤ (1 + (θ : ℝ)) * m_plus := by nlinarith
    linarith
  have hbound_N :
      N * (m_minus - c * (1 + ε) - (θ : ℝ) * Real.log θ / (((θ : ℝ) - 1) * t)) ≤
        P * (N * ((1 + (θ : ℝ)) * m_plus - c * (1 + ε))) := by
    have hstep1 : c * (1 + ε) * N - E ≤ c * (1 + ε) * N - m_minus * N := by linarith
    have hstep2 : ((1 + (θ : ℝ)) * E - c * (1 + ε) * N) * P ≤
        ((1 + (θ : ℝ)) * (m_plus * N) - c * (1 + ε) * N) * P := by
      refine mul_le_mul_of_nonneg_right ?_ hP_nn
      nlinarith
    have hD1 : -((θ : ℝ) * Real.log θ / (((θ : ℝ) - 1) * t)) * N ≤
        (c * (1 + ε) * N - m_minus * N) +
          ((1 + (θ : ℝ)) * (m_plus * N) - c * (1 + ε) * N) * P :=
      hD_lb.trans (hD_ub.trans (add_le_add hstep1 hstep2))
    linarith
  have hdenN : 0 < N * ((1 + (θ : ℝ)) * m_plus - c * (1 + ε)) := mul_pos hn_pos hdenom
  have hN_ne : N ≠ 0 := hn_pos.ne'
  have hden_ne : (1 + (θ : ℝ)) * m_plus - c * (1 + ε) ≠ 0 := hdenom.ne'
  calc (m_minus - c * (1 + ε) - (θ : ℝ) * Real.log θ / (((θ : ℝ) - 1) * t)) /
          ((1 + (θ : ℝ)) * m_plus - c * (1 + ε))
      = (N * (m_minus - c * (1 + ε) - (θ : ℝ) * Real.log θ / (((θ : ℝ) - 1) * t))) /
          (N * ((1 + (θ : ℝ)) * m_plus - c * (1 + ε))) := by field_simp
    _ ≤ P := (div_le_iff₀ hdenN).2 hbound_N

/-! ### 3. Abstract sparse random graph assumptions and criteria -/

/-- **Sparse random graph assumptions** (`ass:sparse-random-graph`, `main.tex:628–644`) along a
filter `l` on `ℕ`:
- `isProb`: `μ n` is eventually a probability measure along `l`;
- `alpha_pos`: limiting edge density `α > 0`;
- `sparsity`: for every `ε > 0`, small-set sparsity `E_n(η, ε)` holds with probability
  tending to `1` along `l`;
- `edgeDensity`: `|E(G_n)| / n` converges in probability along `l` to `α`. -/
structure SparseRandomGraphAssumptions
    (μ : ∀ n : ℕ, Measure (SimpleGraph (Fin n))) (α : ℝ)
    (l : Filter ℕ := Filter.atTop) : Prop where
  /-- `μ n` is eventually a probability measure along `l`. -/
  isProb : ∀ᶠ n : ℕ in l, IsProbabilityMeasure (μ n)
  /-- Limiting edge density `α > 0`. -/
  alpha_pos : 0 < α
  /-- Condition (a): for every `ε > 0` there exists `η > 0` with `P(E_n(η, ε)) → 1`. -/
  sparsity : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    Tendsto (fun n : ℕ ↦ (μ n).real (eventSparsity n η ε)) l (𝓝 1)
  /-- Condition (b): `|E(G_n)| / n → α` in probability. -/
  edgeDensity : ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n : ℕ ↦
      (μ n).real {G : SimpleGraph (Fin n) |
        δ ≤ |(G.edgeSet.ncard : ℝ) / n - α|}) l (𝓝 0)

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← Set.ncard_coe_finset G.edgeFinset, G.coe_edgeFinset]

private lemma tendsto_real_one_of_inter_tendsto {μ : ∀ n : ℕ, Measure (SimpleGraph (Fin n))}
    {l : Filter ℕ} (hprob : ∀ᶠ n in l, IsProbabilityMeasure (μ n))
    {E₁ E₂ B : ∀ n : ℕ, Set (SimpleGraph (Fin n))}
    (h1 : Tendsto (fun n ↦ (μ n).real (E₁ n)) l (𝓝 1))
    (h2 : Tendsto (fun n ↦ (μ n).real (E₂ n)) l (𝓝 1))
    (hsub : ∀ n, E₁ n ∩ E₂ n ⊆ B n) :
    Tendsto (fun n ↦ (μ n).real (B n)) l (𝓝 1) := by
  have hc1 : Tendsto (fun n ↦ (μ n).real (E₁ n)ᶜ) l (𝓝 0) := by
    have hev : (fun n ↦ (μ n).real (E₁ n)ᶜ) =ᶠ[l] (fun n ↦ 1 - (μ n).real (E₁ n)) :=
      hprob.mono fun n _ ↦ probReal_compl_eq_one_sub MeasurableSet.of_discrete
    have hsub1 : Tendsto (fun n ↦ 1 - (μ n).real (E₁ n)) l (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    exact hsub1.congr' hev.symm
  have hc2 : Tendsto (fun n ↦ (μ n).real (E₂ n)ᶜ) l (𝓝 0) := by
    have hev : (fun n ↦ (μ n).real (E₂ n)ᶜ) =ᶠ[l] (fun n ↦ 1 - (μ n).real (E₂ n)) :=
      hprob.mono fun n _ ↦ probReal_compl_eq_one_sub MeasurableSet.of_discrete
    have hsub2 : Tendsto (fun n ↦ 1 - (μ n).real (E₂ n)) l (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    exact hsub2.congr' hev.symm
  have hBcompl : Tendsto (fun n ↦ (μ n).real (B n)ᶜ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hc1.add hc2) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hprob] with n _
    have hcomp : (B n)ᶜ ⊆ (E₁ n)ᶜ ∪ (E₂ n)ᶜ := fun G hG ↦ by
      simp only [Set.mem_compl_iff, Set.mem_union]
      by_contra hnot
      push Not at hnot
      exact hG (hsub n hnot)
    exact (measureReal_mono hcomp (measure_ne_top _ _)).trans
      (measureReal_union_le (E₁ n)ᶜ (E₂ n)ᶜ)
  have hev : (fun n ↦ (μ n).real (B n)) =ᶠ[l] (fun n ↦ 1 - (μ n).real (B n)ᶜ) :=
    hprob.mono fun n _ ↦ by
      dsimp only
      rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]
      ring
  have hsubB : Tendsto (fun n ↦ 1 - (μ n).real (B n)ᶜ) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hBcompl
  exact hsubB.congr' hev.symm

private lemma tendsto_density_ball_one {μ : ∀ n : ℕ, Measure (SimpleGraph (Fin n))} {α : ℝ}
    {l : Filter ℕ} (hprob : ∀ᶠ n in l, IsProbabilityMeasure (μ n))
    (hdens : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦
      (μ n).real {G : SimpleGraph (Fin n) |
        δ ≤ |(G.edgeSet.ncard : ℝ) / n - α|}) l (𝓝 0))
    {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun n ↦ (μ n).real {G : SimpleGraph (Fin n) |
      |(G.edgeSet.ncard : ℝ) / n - α| < ξ}) l (𝓝 1) := by
  have heq : (fun n : ℕ ↦ (μ n).real {G : SimpleGraph (Fin n) |
      |(G.edgeSet.ncard : ℝ) / n - α| < ξ}) =
      fun n : ℕ ↦ (μ n).real {G : SimpleGraph (Fin n) |
        ξ ≤ |(G.edgeSet.ncard : ℝ) / n - α|}ᶜ := by
    ext n; congr 1; ext G; simp [not_le]
  rw [heq]
  have hev : (fun n : ℕ ↦ (μ n).real {G : SimpleGraph (Fin n) |
      ξ ≤ |(G.edgeSet.ncard : ℝ) / n - α|}ᶜ) =ᶠ[l]
      (fun n : ℕ ↦ 1 - (μ n).real {G : SimpleGraph (Fin n) |
        ξ ≤ |(G.edgeSet.ncard : ℝ) / n - α|}) :=
    hprob.mono fun n _ ↦ probReal_compl_eq_one_sub MeasurableSet.of_discrete
  have hsub : Tendsto (fun n : ℕ ↦ 1 - (μ n).real {G : SimpleGraph (Fin n) |
      ξ ≤ |(G.edgeSet.ncard : ℝ) / n - α|}) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hdens ξ hξ)
  exact hsub.congr' hev.symm

/-- **Averaged macroscopic-loop criterion** (`thm:abstract-averaged`, `main.tex:646–660,
1863–1908`): under `SparseRandomGraphAssumptions μ α l` with `α > c_{θ,u}`, there exist
`η > 0`, `s > 0`, and `c > 0` such that for every `a ≥ 0`,
`μ_n( (1/s) ∫_a^{a+s} P^{G_n}_{θ,t,u}(A_η) dt ≥ c ) → 1` along `l`. -/
theorem tendsto_averaged_macroLoopProb_of_assumptions
    {μ : ∀ n : ℕ, Measure (SimpleGraph (Fin n))} {α : ℝ} {l : Filter ℕ}
    (hass : SparseRandomGraphAssumptions μ α l)
    {u θ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hθ : 0 < θ) (hα : cCoeff θ u < α) :
    ∃ η > 0, ∃ s > 0, ∃ c > 0, ∀ a : ℝ, 0 ≤ a →
      Tendsto (fun n : ℕ ↦ (μ n).real {G : SimpleGraph (Fin n) |
        c ≤ (1 / s) * ∫ t in a..a + s, weightedLoopProb G θ t u (macroLoopEvent G η)})
        l (𝓝 1) := by
  have hc_gt1 : 1 < cCoeff θ u := one_lt_cCoeff hθ u
  let ε : ℝ := (α - cCoeff θ u) / (2 * cCoeff θ u)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hcε_lt : cCoeff θ u * (1 + ε) < α := by
    dsimp [ε]
    have hc_ne : cCoeff θ u ≠ 0 := by linarith
    have hcalc : cCoeff θ u * (1 + (α - cCoeff θ u) / (2 * cCoeff θ u)) =
        (α + cCoeff θ u) / 2 := by field_simp; ring
    linarith
  let ξ : ℝ := (α - cCoeff θ u * (1 + ε)) / 2
  have hξ_pos : 0 < ξ := by dsimp [ξ]; linarith
  have hm_gt : cCoeff θ u * (1 + ε) < α - ξ := by dsimp [ξ]; linarith
  have hm_pos : 0 < α - ξ := lt_trans (mul_pos (by linarith) (by linarith)) hm_gt
  obtain ⟨η, hη_pos, hsp⟩ := hass.sparsity ε hε_pos
  let s : ℝ := 2 * capC θ / (α - ξ - cCoeff θ u * (1 + ε))
  have hs_pos : 0 < s := div_pos (mul_pos two_pos (capC_pos hθ)) (sub_pos.mpr hm_gt)
  have hnum_pos : 0 < α - ξ - cCoeff θ u * (1 + ε) - capC θ / s := by
    have hdiv : capC θ / s = (α - ξ - cCoeff θ u * (1 + ε)) / 2 := by
      dsimp [s]
      have hne : α - ξ - cCoeff θ u * (1 + ε) ≠ 0 := (sub_pos.mpr hm_gt).ne'
      have hCne : capC θ ≠ 0 := (capC_pos hθ).ne'
      field_simp
    linarith
  have hden_pos : 0 < (1 + θ) * (α + ξ) - cCoeff θ u * (1 + ε) := by
    have : α - ξ ≤ (1 + θ) * (α + ξ) := by nlinarith
    linarith
  let c : ℝ := (α - ξ - cCoeff θ u * (1 + ε) - capC θ / s) /
      ((1 + θ) * (α + ξ) - cCoeff θ u * (1 + ε))
  have hc_pos : 0 < c := div_pos hnum_pos hden_pos
  refine ⟨η, hη_pos, s, hs_pos, c, hc_pos, fun a ha ↦ ?_⟩
  have hdens1 := tendsto_density_ball_one hass.isProb hass.edgeDensity hξ_pos
  refine tendsto_real_one_of_inter_tendsto hass.isProb hsp hdens1 fun n G ⟨hG_sp, hG_dens⟩ ↦ ?_
  classical
  simp only [Set.mem_ofPred_eq]
  rw [mem_eventSparsity_iff] at hG_sp
  simp only [Set.mem_ofPred_eq, abs_lt] at hG_dens
  have hlo : α - ξ ≤ (G.edgeFinset.card : ℝ) / Fintype.card (Fin n) := by
    rw [← ncard_edgeSet_eq_card_edgeFinset, Fintype.card_fin]
    linarith [hG_dens.1]
  have hhi : (G.edgeFinset.card : ℝ) / Fintype.card (Fin n) ≤ α + ξ := by
    rw [← ncard_edgeSet_eq_card_edgeFinset, Fintype.card_fin]
    linarith [hG_dens.2]
  exact averaged_macroLoopProb_ge G hu0 hu1 hθ hG_sp hm_pos hlo hhi hden_pos ha hs_pos

/-- **Existence of a good time** (`cor:abstract-good-time`, `main.tex:669–680, 1910–1921`):
under the assumptions of `tendsto_averaged_macroLoopProb_of_assumptions`, there exist `η > 0`,
`s > 0`, and `c > 0` such that for every `a ≥ 0`, with probability tending to `1` along `l`,
there exists `t ∈ [a, a + s]` with `P^{G_n}_{θ,t,u}(A_η) ≥ c`. -/
theorem tendsto_exists_good_time_of_assumptions
    {μ : ∀ n : ℕ, Measure (SimpleGraph (Fin n))} {α : ℝ} {l : Filter ℕ}
    (hass : SparseRandomGraphAssumptions μ α l)
    {u θ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hθ : 0 < θ) (hα : cCoeff θ u < α) :
    ∃ η > 0, ∃ s > 0, ∃ c > 0, ∀ a : ℝ, 0 ≤ a →
      Tendsto (fun n : ℕ ↦ (μ n).real {G : SimpleGraph (Fin n) |
        ∃ t ∈ Set.Icc a (a + s), c ≤ weightedLoopProb G θ t u (macroLoopEvent G η)})
        l (𝓝 1) := by
  obtain ⟨η, hη, s, hs, c, hc, havg⟩ :=
    tendsto_averaged_macroLoopProb_of_assumptions hass hu0 hu1 hθ hα
  refine ⟨η, hη, s, hs, c, hc, fun a ha ↦ ?_⟩
  have hsub : ∀ n : ℕ,
      {G : SimpleGraph (Fin n) |
        c ≤ (1 / s) * ∫ t in a..a + s, weightedLoopProb G θ t u (macroLoopEvent G η)} ⊆
      {G : SimpleGraph (Fin n) |
        ∃ t ∈ Set.Icc a (a + s), c ≤ weightedLoopProb G θ t u (macroLoopEvent G η)} := by
    intro n G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    have hcont : ContinuousOn (fun t ↦ weightedLoopProb G θ t u (macroLoopEvent G η))
        (Set.Icc a (a + s)) :=
      (continuousOn_weightedLoopProb_macroLoopEvent G hθ hu0 hu1).mono fun t ht ↦ ha.trans ht.1
    have hne : (Set.Icc a (a + s)).Nonempty := Set.nonempty_Icc.mpr (by linarith)
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont
    have has : a ≤ a + s := by linarith
    have hint_P : IntervalIntegrable (fun t ↦ weightedLoopProb G θ t u (macroLoopEvent G η))
        volume a (a + s) :=
      hcont.intervalIntegrable_of_Icc has
    have hmono := intervalIntegral.integral_mono_on has hint_P intervalIntegrable_const
      fun t ht ↦ ht₀_max ht
    rw [intervalIntegral.integral_const, show a + s - a = s by ring, smul_eq_mul] at hmono
    have hle : (1 / s) * ∫ t in a..a + s, weightedLoopProb G θ t u (macroLoopEvent G η) ≤
        weightedLoopProb G θ t₀ u (macroLoopEvent G η) := by
      calc (1 / s) * ∫ t in a..a + s, weightedLoopProb G θ t u (macroLoopEvent G η)
          ≤ (1 / s) * (s * weightedLoopProb G θ t₀ u (macroLoopEvent G η)) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = weightedLoopProb G θ t₀ u (macroLoopEvent G η) := by field_simp
    exact ⟨t₀, ht₀_mem, hG.trans hle⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (havg a ha) tendsto_const_nhds ?_ ?_
  · exact hass.isProb.mono fun n _ ↦ measureReal_mono (hsub n) (measure_ne_top _ _)
  · exact hass.isProb.mono fun n _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq
        (by simp [measureReal_def])

/-- **Pointwise macroscopic-loop criterion** (`thm:abstract-pointwise`, `main.tex:683–698,
2125–2177`): under `SparseRandomGraphAssumptions μ α l`, for integer `θ > 1` with `α > c_{θ,u}`,
for every `δ > 0` there exist `η > 0` and `c > 0` such that for every
`t ≥ θ log θ / ((θ - 1)(α - c_{θ,u})) + δ`, `μ_n(P^{G_n}_{θ,t,u}(A_η) ≥ c) → 1` along `l`. -/
theorem tendsto_pointwise_macroLoopProb_of_assumptions
    {μ : ∀ n : ℕ, Measure (SimpleGraph (Fin n))} {α : ℝ} {l : Filter ℕ}
    (hass : SparseRandomGraphAssumptions μ α l)
    {u : ℝ} {θ : ℕ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hθ : 1 < θ)
    (hα : cCoeff (θ : ℝ) u < α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∃ c > 0, ∀ t : ℝ,
      (θ : ℝ) * Real.log θ / (((θ : ℝ) - 1) * (α - cCoeff (θ : ℝ) u)) + δ ≤ t →
      Tendsto (fun n : ℕ ↦ (μ n).real {G : SimpleGraph (Fin n) |
        c ≤ weightedLoopProb G (θ : ℝ) t u (macroLoopEvent G η)}) l (𝓝 1) := by
  have hθR_gt1 : (1 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ
  have hθR_pos : (0 : ℝ) < (θ : ℝ) := zero_lt_one.trans hθR_gt1
  have hc_gt1 : 1 < cCoeff (θ : ℝ) u := one_lt_cCoeff hθR_pos u
  let x₀ : ℝ := α - cCoeff (θ : ℝ) u
  have hx₀ : 0 < x₀ := sub_pos.mpr hα
  let g : ℝ → ℝ := fun x ↦ (θ : ℝ) * Real.log θ / (((θ : ℝ) - 1) * x)
  have hg_cont : ContinuousAt g x₀ := by
    refine ContinuousAt.div continuousAt_const
      (continuousAt_const.mul continuousAt_id) ?_
    exact mul_ne_zero (sub_ne_zero.mpr hθR_gt1.ne') hx₀.ne'
  obtain ⟨r, hr_pos, hr_lt⟩ := Metric.tendsto_nhds_nhds.1 hg_cont.tendsto (δ / 2) (by linarith)
  let r' : ℝ := min r x₀
  have hr'_pos : 0 < r' := lt_min hr_pos hx₀
  let ε : ℝ := r' / (4 * cCoeff (θ : ℝ) u)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  let ξ : ℝ := r' / 4
  have hξ_pos : 0 < ξ := by dsimp [ξ]; positivity
  let x : ℝ := (α - ξ) - cCoeff (θ : ℝ) u * (1 + ε)
  have hdiff_pos : 0 < x₀ - x := by
    dsimp [x, x₀, ξ, ε]
    have hc_ne : cCoeff (θ : ℝ) u ≠ 0 := by linarith
    have hcalc : α - cCoeff (θ : ℝ) u - (α - r' / 4 - cCoeff (θ : ℝ) u *
        (1 + r' / (4 * cCoeff (θ : ℝ) u))) = r' / 2 := by field_simp; ring
    linarith
  have hdiff_lt_r : x₀ - x < r := by
    have : x₀ - x = r' / 2 := by
      dsimp [x, x₀, ξ, ε]
      have hc_ne : cCoeff (θ : ℝ) u ≠ 0 := by linarith
      field_simp; ring
    linarith [min_le_left r x₀]
  have hx_pos : 0 < x := by
    have : x₀ - x = r' / 2 := by
      dsimp [x, x₀, ξ, ε]
      have hc_ne : cCoeff (θ : ℝ) u ≠ 0 := by linarith
      field_simp; ring
    linarith [min_le_right r x₀]
  have hm_gt : cCoeff (θ : ℝ) u * (1 + ε) < α - ξ := by dsimp [x] at hx_pos; linarith
  have hm_pos : 0 < α - ξ := lt_trans (mul_pos (by linarith) (by linarith)) hm_gt
  have hdist : dist x x₀ < r := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos hdiff_pos]
    exact hdiff_lt_r
  have hgx_lt : g x < g x₀ + δ / 2 := by
    have h1 := hr_lt hdist
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  let t₀ : ℝ := g x₀ + δ
  have hgx_lt_t₀ : g x < t₀ := by dsimp [t₀]; linarith
  have hgx_pos : 0 < g x :=
    div_pos (mul_pos hθR_pos (Real.log_pos hθR_gt1))
      (mul_pos (sub_pos.mpr hθR_gt1) hx_pos)
  have ht₀_pos : 0 < t₀ := hgx_pos.trans hgx_lt_t₀
  have hnum_pos : 0 < α - ξ - cCoeff (θ : ℝ) u * (1 + ε) -
      (θ : ℝ) * Real.log θ / (((θ : ℝ) - 1) * t₀) := by
    have hlt : (θ : ℝ) * Real.log θ / (((θ : ℝ) - 1) * t₀) < x := by
      have hmul : (θ : ℝ) * Real.log θ / ((θ : ℝ) - 1) < x * t₀ := by
        have h1 : g x < t₀ := hgx_lt_t₀
        dsimp [g] at h1
        rw [div_lt_iff₀ (mul_pos (sub_pos.mpr hθR_gt1) hx_pos)] at h1
        rw [div_lt_iff₀ (sub_pos.mpr hθR_gt1)]
        nlinarith
      rw [div_lt_iff₀ (mul_pos (sub_pos.mpr hθR_gt1) ht₀_pos)]
      rw [div_lt_iff₀ (sub_pos.mpr hθR_gt1)] at hmul
      nlinarith
    dsimp [x] at hlt
    linarith
  have hden_pos : 0 < (1 + (θ : ℝ)) * (α + ξ) - cCoeff (θ : ℝ) u * (1 + ε) := by
    have : α - ξ ≤ (1 + (θ : ℝ)) * (α + ξ) := by nlinarith
    linarith
  let c : ℝ := (α - ξ - cCoeff (θ : ℝ) u * (1 + ε) -
      (θ : ℝ) * Real.log θ / (((θ : ℝ) - 1) * t₀)) /
      ((1 + (θ : ℝ)) * (α + ξ) - cCoeff (θ : ℝ) u * (1 + ε))
  have hc_pos : 0 < c := div_pos hnum_pos hden_pos
  obtain ⟨η, hη_pos, hsp⟩ := hass.sparsity ε hε_pos
  refine ⟨η, hη_pos, c, hc_pos, fun t ht ↦ ?_⟩
  have hgx_lt_t : g x < t := hgx_lt_t₀.trans_le ht
  have ht_pos : 0 < t := hgx_pos.trans hgx_lt_t
  have hdens1 := tendsto_density_ball_one hass.isProb hass.edgeDensity hξ_pos
  refine tendsto_real_one_of_inter_tendsto hass.isProb hsp hdens1 fun n G ⟨hG_sp, hG_dens⟩ ↦ ?_
  classical
  simp only [Set.mem_ofPred_eq]
  rw [mem_eventSparsity_iff] at hG_sp
  simp only [Set.mem_ofPred_eq, abs_lt] at hG_dens
  have hlo : α - ξ ≤ (G.edgeFinset.card : ℝ) / Fintype.card (Fin n) := by
    rw [← ncard_edgeSet_eq_card_edgeFinset, Fintype.card_fin]
    linarith [hG_dens.1]
  have hhi : (G.edgeFinset.card : ℝ) / Fintype.card (Fin n) ≤ α + ξ := by
    rw [← ncard_edgeSet_eq_card_edgeFinset, Fintype.card_fin]
    linarith [hG_dens.2]
  have hpt := pointwise_macroLoopProb_ge G hu0 hu1 hθ hG_sp hm_pos hlo hhi hm_gt hgx_lt_t
  have ht_inv : (θ : ℝ) * Real.log θ / (((θ : ℝ) - 1) * t) ≤
      (θ : ℝ) * Real.log θ / (((θ : ℝ) - 1) * t₀) := by
    apply div_le_div_of_nonneg_left
    · exact mul_nonneg hθR_pos.le (Real.log_nonneg hθR_gt1.le)
    · exact mul_pos (sub_pos.mpr hθR_gt1) ht₀_pos
    · exact mul_le_mul_of_nonneg_left ht (sub_pos.mpr hθR_gt1).le
  have hc_le : c ≤
      (α - ξ - cCoeff (θ : ℝ) u * (1 + ε) -
        (θ : ℝ) * Real.log θ / (((θ : ℝ) - 1) * t)) /
        ((1 + (θ : ℝ)) * (α + ξ) - cCoeff (θ : ℝ) u * (1 + ε)) := by
    dsimp only [c]
    exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
  exact hc_le.trans hpt

/-! ### 4. Deterministic sparsity and density obstruction for trees and forests -/

private lemma inducedEdgeCount_eq_induce_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    inducedEdgeCount G S = (G.induce (S : Set V)).edgeSet.ncard := by
  classical
  have hfin : (G.induce (S : Set V)).edgeFinset.card = inducedEdgeCount G S := by
    rw [inducedEdgeCount_def]
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      rw [mem_edgeFinset] at he
      rw [Finset.mem_filter, mem_edgeFinset]
      induction e using Sym2.ind with
      | _ u v =>
        refine ⟨he, fun w hw ↦ ?_⟩
        rcases Sym2.mem_iff.mp (by simpa using hw) with rfl | rfl <;> exact Subtype.coe_prop _
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      rw [Finset.mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        refine ⟨s(⟨u, he.2 u (Sym2.mem_mk_left u v)⟩, ⟨v, he.2 v (Sym2.mem_mk_right u v)⟩),
          ?_, by simp⟩
        rw [mem_edgeFinset]
        exact he.1
  rw [← hfin, ncard_edgeSet_eq_card_edgeFinset]

/-- Every vertex subset `S` in an acyclic simple graph `G` (e.g. a tree or forest) satisfies
`e_G(S) ≤ |S| - 1` (`main.tex:794–799`). -/
theorem acyclic_inducedEdgeCount_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) (S : Finset V) :
    inducedEdgeCount G S ≤ S.card - 1 := by
  by_cases hS : S.Nonempty
  · have hA : (G.induce (S : Set V)).IsAcyclic := hG.induce (S : Set V)
    have _ : Nonempty S := Finset.Nonempty.coe_sort hS
    have hle := hA.ncard_edgeSet_add_one_le_card (V := (S : Set V))
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, ← inducedEdgeCount_eq_induce_ncard G S] at hle
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, inducedEdgeCount_empty]
    simp

/-- Every acyclic finite simple graph satisfies small-set sparsity `(A1)` deterministically for all
`η : ℝ` and `ε ≥ 0` (`main.tex:800–801`). -/
theorem acyclic_smallSetSparsity {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) (η : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    smallSetSparsity G η ε := by
  rw [smallSetSparsity_iff]
  intro S _
  have h1 : (inducedEdgeCount G S : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast (acyclic_inducedEdgeCount_le hG S).trans (Nat.sub_le _ 1)
  have h2 : (S.card : ℝ) ≤ (1 + ε) * S.card := by
    nlinarith [show (0 : ℝ) ≤ S.card by exact_mod_cast Nat.zero_le S.card]
  exact h1.trans h2

/-- Any sequence of trees on `n` vertices has edge density `(n - 1) / n → 1` (`main.tex:802–806`),
strictly below the drift threshold `c_{θ,u} > 1` for every `θ > 0` and `u ∈ ℝ`. -/
theorem isTree_edgeDensity_tendsto_one
    (G : ∀ n : ℕ, SimpleGraph (Fin n)) (hT : ∀ n : ℕ, 1 ≤ n → (G n).IsTree) :
    Tendsto (fun n : ℕ ↦ ((G n).edgeSet.ncard : ℝ) / n) atTop (𝓝 1) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      ((G n).edgeSet.ncard : ℝ) / n = 1 - 1 / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have he := ((isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card).mp (hT n hn)).2
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at he
    have heR : ((G n).edgeSet.ncard : ℝ) + 1 = n := by exact_mod_cast he
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

end

end Papers.arxiv_2604_20514
