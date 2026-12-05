module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Uniform displacement bounds
   and Gibbs limits for periodic one-dimensional Riesz gases", arXiv:2609.28503 (v1),
   https://arxiv.org/abs/2609.28503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMeasure.CountingMeasure
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2609_28503.SpatialPrincipalValue

import PaperLib.Dynamics.Birkhoff.BochnerErgodic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.Interval.Set.OrdConnectedLinear

/-!
# Crossing Currents, Number Fluctuations, and Reciprocal-Lattice Fourier Averages

Formalization of Section 3.2 (, ,
, , Figure `fig:crossings`,
, , ,
, ) and the variance constant $V(K)$
from Yan Ru Pei, "Uniform displacement bounds and Gibbs limits for periodic one-dimensional
Riesz gases" (`arXiv:2609.28503v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_28503

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Definitions and Crossing Geometry (, `fig:crossings`) -/

/-- Upper bound constant $V(K) = (2 \sqrt{2K + \sqrt{K}} + 1/2)^2$ on interval variances. -/
noncomputable def fluctuationBoundConst (K : ℝ) : ℝ :=
  (2 * Real.sqrt (2 * K + Real.sqrt K) + 1 / 2) ^ 2
theorem fluctuationBoundConst_def (K : ℝ) :
    fluctuationBoundConst K = (2 * Real.sqrt (2 * K + Real.sqrt K) + 1 / 2) ^ 2 := by rfl
theorem fluctuationBoundConst_nonneg (K : ℝ) : 0 ≤ fluctuationBoundConst K := sq_nonneg _

/-- Labels $j \in \mathbb{Z}$ whose segment crosses $t$ rightward ($\ell_j \le t < y_j$). -/
def rightCrossingSet (U : ℝ) (q : ℤ → ℝ) (t : ℝ) : Set ℤ :=
  {j : ℤ | (j : ℝ) + U ≤ t ∧ t < (j : ℝ) + U + q j}
theorem rightCrossingSet_def (U : ℝ) (q : ℤ → ℝ) (t : ℝ) :
    rightCrossingSet U q t = {j : ℤ | (j : ℝ) + U ≤ t ∧ t < (j : ℝ) + U + q j} := by rfl
@[simp] theorem mem_rightCrossingSet (U : ℝ) (q : ℤ → ℝ) (t : ℝ) (j : ℤ) :
    j ∈ rightCrossingSet U q t ↔ (j : ℝ) + U ≤ t ∧ t < (j : ℝ) + U + q j := Iff.rfl

/-- Labels $j \in \mathbb{Z}$ whose segment crosses $t$ leftward ($y_j \le t < \ell_j$). -/
def leftCrossingSet (U : ℝ) (q : ℤ → ℝ) (t : ℝ) : Set ℤ :=
  {j : ℤ | (j : ℝ) + U + q j ≤ t ∧ t < (j : ℝ) + U}
theorem leftCrossingSet_def (U : ℝ) (q : ℤ → ℝ) (t : ℝ) :
    leftCrossingSet U q t = {j : ℤ | (j : ℝ) + U + q j ≤ t ∧ t < (j : ℝ) + U} := by rfl
@[simp] theorem mem_leftCrossingSet (U : ℝ) (q : ℤ → ℝ) (t : ℝ) (j : ℤ) :
    j ∈ leftCrossingSet U q t ↔ (j : ℝ) + U + q j ≤ t ∧ t < (j : ℝ) + U := Iff.rfl
private abbrev crossU (U : ℝ) (q : ℤ → ℝ) (t : ℝ) : Set ℤ :=
  rightCrossingSet U q t ∪ leftCrossingSet U q t

/-- Signed crossing current $C(t) = \#\{j : \ell_j \le t < y_j\} - \#\{j : y_j \le t < \ell_j\}$. -/
noncomputable def crossingCurrent (U : ℝ) (q : ℤ → ℝ) (t : ℝ) : ℤ :=
  (Nat.card (rightCrossingSet U q t) : ℤ) - (Nat.card (leftCrossingSet U q t) : ℤ)
theorem crossingCurrent_def (U : ℝ) (q : ℤ → ℝ) (t : ℝ) : crossingCurrent U q t =
    (Nat.card (rightCrossingSet U q t) : ℤ) - (Nat.card (leftCrossingSet U q t) : ℤ) := by rfl

/-- Finite set of labels crossing the cut $t$ (empty when infinitely many labels cross). -/
noncomputable def crossingFinset (U : ℝ) (q : ℤ → ℝ) (t : ℝ) : Finset ℤ :=
  @dite _ ((rightCrossingSet U q t ∪ leftCrossingSet U q t).Finite)
    (Classical.propDecidable _) (fun h ↦ h.toFinset) (fun _ ↦ ∅)
theorem crossingFinset_def (U : ℝ) (q : ℤ → ℝ) (t : ℝ) :
    crossingFinset U q t = @dite _ ((rightCrossingSet U q t ∪ leftCrossingSet U q t).Finite)
      (Classical.propDecidable _) (fun h ↦ h.toFinset) (fun _ ↦ ∅) := by rfl
theorem mem_crossingFinset {U : ℝ} {q : ℤ → ℝ} {t : ℝ}
    (hfin : (rightCrossingSet U q t ∪ leftCrossingSet U q t).Finite) {j : ℤ} :
    j ∈ crossingFinset U q t ↔ j ∈ rightCrossingSet U q t ∪ leftCrossingSet U q t := by
  rw [crossingFinset_def]; split_ifs; exact hfin.mem_toFinset

theorem rightCrossingSet_disjoint_leftCrossingSet (U : ℝ) (q : ℤ → ℝ) (t : ℝ) :
    Disjoint (rightCrossingSet U q t) (leftCrossingSet U q t) :=
  Set.disjoint_left.mpr fun _ hR hL ↦ by linarith [hR.1, hL.2]

/-- Order exclusion (`fig:crossings`): under strictly increasing particle positions
$j \mapsto j + U + q_j$, rightward and leftward crossings at $t$ cannot coexist. -/
theorem rightCrossingSet_or_leftCrossingSet_empty {U : ℝ} {q : ℤ → ℝ} {t : ℝ}
    (hmono : StrictMono (fun j : ℤ ↦ (j : ℝ) + U + q j)) :
    rightCrossingSet U q t = ∅ ∨ leftCrossingSet U q t = ∅ := by
  by_contra h
  obtain ⟨i, hi⟩ := Set.nonempty_iff_ne_empty.mpr (not_or.mp h).1
  obtain ⟨j, hj⟩ := Set.nonempty_iff_ne_empty.mpr (not_or.mp h).2
  exact absurd (hmono (by exact_mod_cast (by linarith [hi.1, hj.2] : (i : ℝ) < j)))
    (by linarith [hi.2, hj.1])

/-- Rightward crossing labels form an order-connected interval in `ℤ` under monotonicity. -/
theorem ordConnected_rightCrossingSet {U : ℝ} {q : ℤ → ℝ} {t : ℝ}
    (hmono : StrictMono (fun j : ℤ ↦ (j : ℝ) + U + q j)) :
    (rightCrossingSet U q t).OrdConnected :=
  Set.ordConnected_iff.mpr fun _ hi _ hj _ _ hk ↦
    ⟨by linarith [hj.1, Int.cast_le (R := ℝ).mpr hk.2], by linarith [hi.2, hmono.monotone hk.1]⟩

/-- Leftward crossing labels form an order-connected interval in `ℤ` under monotonicity. -/
theorem ordConnected_leftCrossingSet {U : ℝ} {q : ℤ → ℝ} {t : ℝ}
    (hmono : StrictMono (fun j : ℤ ↦ (j : ℝ) + U + q j)) :
    (leftCrossingSet U q t).OrdConnected :=
  Set.ordConnected_iff.mpr fun _ hi _ hj _ _ hk ↦
    ⟨by linarith [hj.1, hmono.monotone hk.2], by linarith [hi.2, Int.cast_le (R := ℝ).mpr hk.1]⟩

private lemma natCard_eq_toFinset_card {S : Set ℤ} (hS : S.Finite) :
    Nat.card S = hS.toFinset.card :=
  (Nat.card_coe_set_eq S).trans (Set.ncard_eq_toFinset_card S hS)
private lemma crossingFinset_side {U : ℝ} {q : ℤ → ℝ} {t : ℝ}
    (hR : (rightCrossingSet U q t).Finite) (hL : (leftCrossingSet U q t).Finite)
    (hm : StrictMono (fun j : ℤ ↦ (j : ℝ) + U + q j)) :
    (rightCrossingSet U q t = ∅ ∧ crossingFinset U q t = hL.toFinset ∧
      crossingCurrent U q t = -(hL.toFinset.card : ℤ)) ∨ (leftCrossingSet U q t = ∅ ∧
      crossingFinset U q t = hR.toFinset ∧ crossingCurrent U q t = (hR.toFinset.card : ℤ)) := by
  rcases rightCrossingSet_or_leftCrossingSet_empty (t := t) hm with h | h
  · exact .inl ⟨h, by ext; simp [mem_crossingFinset (hR.union hL), h],
      by rw [crossingCurrent_def, h, natCard_eq_toFinset_card hL]; simp⟩
  · exact .inr ⟨h, by ext; simp [mem_crossingFinset (hR.union hL), h],
      by rw [crossingCurrent_def, h, natCard_eq_toFinset_card hR]; simp⟩
private lemma sum_Icc_sub_real {j₀ j₁ : ℤ} (h : j₀ ≤ j₁) :
    ∑ j ∈ Finset.Icc j₀ j₁, ((j : ℝ) - j₀) =
      ((Finset.Icc j₀ j₁).card : ℝ) * (((Finset.Icc j₀ j₁).card : ℝ) - 1) / 2 ∧
    ∑ j ∈ Finset.Icc j₀ j₁, ((j₁ : ℝ) - j) =
      ((Finset.Icc j₀ j₁).card : ℝ) * (((Finset.Icc j₀ j₁).card : ℝ) - 1) / 2 := by
  have hB : ((Finset.Icc j₀ j₁).card : ℝ) - 1 = (j₁ : ℝ) - j₀ := by
    exact_mod_cast (by rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; omega :
      ((Finset.Icc j₀ j₁).card : ℤ) - 1 = j₁ - j₀)
  have heq : ∑ j ∈ Finset.Icc j₀ j₁, ((j : ℝ) - j₀) = ∑ j ∈ Finset.Icc j₀ j₁, ((j₁ : ℝ) - j) :=
    Finset.sum_bij (fun j _ ↦ j₀ + j₁ - j) (fun _ hj ↦ Finset.mem_Icc.mpr <| by
      rw [Finset.mem_Icc] at hj; omega) (fun _ _ _ _ _ ↦ by omega) (fun j hj ↦ ⟨j₀ + j₁ - j,
      Finset.mem_Icc.mpr <| by rw [Finset.mem_Icc] at hj; omega, by omega⟩) fun _ _ ↦ by
      push_cast; ring
  have hsum : ∑ j ∈ Finset.Icc j₀ j₁, (((j : ℝ) - j₀) + ((j₁ : ℝ) - j)) =
      ((Finset.Icc j₀ j₁).card : ℝ) * (((Finset.Icc j₀ j₁).card : ℝ) - 1) := by
    simp_rw [show ∀ j : ℤ, ((j : ℝ) - j₀) + ((j₁ : ℝ) - j) = j₁ - j₀ from fun _ ↦ by ring,
      Finset.sum_const, nsmul_eq_mul, hB]
  rw [Finset.sum_add_distrib] at hsum; exact ⟨by linarith, by linarith⟩

/-- Under strict monotonicity and finite crossings, `crossingFinset` has cardinality
`(crossingCurrent U q t).natAbs` and forms a contiguous integer interval when nonempty. -/
theorem crossingFinset_eq_Icc {U : ℝ} {q : ℤ → ℝ} {t : ℝ}
    (hmono : StrictMono (fun j : ℤ ↦ (j : ℝ) + U + q j))
    (hfinR : (rightCrossingSet U q t).Finite) (hfinL : (leftCrossingSet U q t).Finite) :
    (crossingFinset U q t).card = (crossingCurrent U q t).natAbs ∧
      ((crossingFinset U q t).Nonempty → ∃ j₀ : ℤ, crossingFinset U q t =
        Finset.Icc j₀ (j₀ + ((crossingCurrent U q t).natAbs : ℤ) - 1)) := by
  rcases crossingFinset_side hfinR hfinL hmono with ⟨_, hs, hc⟩ | ⟨_, hs, hc⟩ <;>
  · have hcd : (crossingFinset U q t).card = (crossingCurrent U q t).natAbs := by
      rw [hs, hc]; simp
    refine ⟨hcd, fun hne ↦ ?_⟩; set S := crossingFinset U q t
    have hord : (S : Set ℤ).OrdConnected := by
      rw [hs, Set.Finite.coe_toFinset]
      first | exact ordConnected_leftCrossingSet hmono | exact ordConnected_rightCrossingSet hmono
    have hIcc : S = Finset.Icc (S.min' hne) (S.max' hne) := Finset.ext fun j ↦
      ⟨fun hj ↦ Finset.mem_Icc.mpr ⟨S.min'_le j hj, S.le_max' j hj⟩, fun hj ↦
        Finset.mem_coe.mp (hord.out (S.min'_mem hne) (S.max'_mem hne) (Finset.mem_Icc.mp hj))⟩
    have := S.min'_le _ (S.max'_mem hne)
    have hcard : (S.card : ℤ) = S.max' hne + 1 - S.min' hne := by
      conv_lhs => rw [hIcc, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    exact ⟨S.min' hne, (by omega :
      S.max' hne = S.min' hne + ((crossingCurrent U q t).natAbs : ℤ) - 1) ▸ hIcc⟩

/-- Geometric crossing displacement lower bound (`fig:crossings`): letting $B = |C(t)|$,
the $B$ crossed lattice endpoints are consecutive integers, so
$B (B - 1) / 2 \le \sum_{j \text{ crosses } t} |q_j|$. -/
theorem crossing_sum_abs_ge {U : ℝ} {q : ℤ → ℝ} {t : ℝ}
    (hmono : StrictMono (fun j : ℤ ↦ (j : ℝ) + U + q j))
    (hfinR : (rightCrossingSet U q t).Finite) (hfinL : (leftCrossingSet U q t).Finite) :
    ((crossingCurrent U q t).natAbs : ℝ) * (((crossingCurrent U q t).natAbs : ℝ) - 1) / 2 ≤
      ∑ j ∈ crossingFinset U q t, |q j| := by
  obtain ⟨hcd, hI⟩ := crossingFinset_eq_Icc hmono hfinR hfinL
  rw [← hcd]; rcases (crossingFinset U q t).eq_empty_or_nonempty with hemp | hne; · simp [hemp]
  obtain ⟨j₀, hIcc⟩ := hI hne; have := hne.card_pos
  have hle : j₀ ≤ j₀ + ((crossingCurrent U q t).natAbs : ℤ) - 1 := by omega
  rcases crossingFinset_side hfinR hfinL hmono with ⟨_, hs, _⟩ | ⟨_, hs, _⟩
  · have hm {j} (hj : j ∈ crossingFinset U q t) :=
      (mem_leftCrossingSet U q t j).mp (hfinL.mem_toFinset.mp (hs ▸ hj))
    have hj₀ : j₀ ∈ crossingFinset U q t := by rw [hIcc, Finset.mem_Icc]; omega
    rw [hIcc, ← (sum_Icc_sub_real hle).1, ← hIcc]; refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [abs_of_neg (by linarith [(hm hj).1, (hm hj).2])]; linarith [(hm hj).1, (hm hj₀).2]
  · have hm {j} (hj : j ∈ crossingFinset U q t) :=
      (mem_rightCrossingSet U q t j).mp (hfinR.mem_toFinset.mp (hs ▸ hj))
    have hj₁ : j₀ + ((crossingCurrent U q t).natAbs : ℤ) - 1 ∈ crossingFinset U q t := by
      rw [hIcc, Finset.mem_Icc]; omega
    have hcast : ((j₀ + ((crossingCurrent U q t).natAbs : ℤ) - 1 : ℤ) : ℝ) =
        (j₀ : ℝ) + ((crossingCurrent U q t).natAbs : ℝ) - 1 := by
      simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
    rw [hIcc, ← (sum_Icc_sub_real hle).2, ← hIcc]; refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [abs_of_pos (by linarith [(hm hj).1, (hm hj).2])]; linarith [(hm hj).2, (hm hj₁).1, hcast]

theorem crossingCurrent_sq_le_two_mul_sum_add {U : ℝ} {q : ℤ → ℝ} {t : ℝ}
    (hmono : StrictMono (fun j : ℤ ↦ (j : ℝ) + U + q j))
    (hfinR : (rightCrossingSet U q t).Finite) (hfinL : (leftCrossingSet U q t).Finite) :
    (crossingCurrent U q t : ℝ) ^ 2 ≤
      2 * (∑ j ∈ crossingFinset U q t, |q j|) + ((crossingCurrent U q t).natAbs : ℝ) := by
  have hge := crossing_sum_abs_ge hmono hfinR hfinL
  rw [show (crossingCurrent U q t : ℝ) ^ 2 = ((crossingCurrent U q t).natAbs : ℝ) ^ 2 by
    rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]; linarith

/-! ### 2. Crossing Expectations and Current Bound -/

private lemma mem_uIoc_t_sub_iff (t u y : ℝ) :
    u ∈ Set.uIoc t (t - y) ↔ (u ≤ t ∧ t < u + y) ∨ (u + y ≤ t ∧ t < u) := by
  rw [Set.mem_uIoc]; constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    first | exact .inr ⟨by linarith, h1⟩ | exact .inl ⟨h2, by linarith⟩
private lemma measurableSet_crossing_pair_prod (t : ℝ) (j : ℤ) :
    MeasurableSet {p : ℝ × ℝ | (j : ℝ) + p.1 ≤ t ∧ t < (j : ℝ) + p.1 + p.2} ∧
      MeasurableSet {p : ℝ × ℝ | (j : ℝ) + p.1 + p.2 ≤ t ∧ t < (j : ℝ) + p.1} :=
  let hf : Measurable fun p : ℝ × ℝ ↦ (j : ℝ) + p.1 := measurable_const.add measurable_fst
  ⟨(measurableSet_le hf measurable_const).inter
      (measurableSet_lt measurable_const (hf.add measurable_snd)),
    (measurableSet_le (hf.add measurable_snd) measurable_const).inter
      (measurableSet_lt measurable_const hf)⟩
private lemma measurableSet_uIoc_shift (t : ℝ) (j : ℤ) :
    MeasurableSet {p : ℝ × ℝ | (j : ℝ) + p.1 ∈ Set.uIoc t (t - p.2)} :=
  (show {p : ℝ × ℝ | (j : ℝ) + p.1 ∈ Set.uIoc t (t - p.2)} =
      {p : ℝ × ℝ | (j : ℝ) + p.1 ≤ t ∧ t < (j : ℝ) + p.1 + p.2} ∪
      {p : ℝ × ℝ | (j : ℝ) + p.1 + p.2 ≤ t ∧ t < (j : ℝ) + p.1} from
    Set.ext fun p ↦ mem_uIoc_t_sub_iff t ((j : ℝ) + p.1) p.2) ▸
    (measurableSet_crossing_pair_prod t j).1.union (measurableSet_crossing_pair_prod t j).2
private lemma measurableSet_crossingUnion {Ω : Type*} [MeasurableSpace Ω] {U : Ω → ℝ}
    {q : ℤ → Ω → ℝ} (hU : Measurable U) (hq : ∀ j : ℤ, Measurable (q j)) (t : ℝ) (j : ℤ) :
    MeasurableSet {ω | j ∈ crossU (U ω) (q · ω) t} :=
  (show {ω | j ∈ crossU (U ω) (q · ω) t} = (fun ω ↦ (U ω, q j ω)) ⁻¹'
      {p : ℝ × ℝ | (j : ℝ) + p.1 ∈ Set.uIoc t (t - p.2)} from
    Set.ext fun _ ↦ by simpa [crossU] using (mem_uIoc_t_sub_iff _ _ _).symm) ▸
    (measurableSet_uIoc_shift t j).preimage (hU.prodMk (hq j))
private lemma tsum_setLIntegral_Ico_zero_one (f : ℝ → ℝ≥0∞) :
    ∑' j : ℤ, ∫⁻ u in Ico (0 : ℝ) 1, f ((j : ℝ) + u) ∂volume = ∫⁻ x, f x ∂volume := by
  simp_rw [show ∀ j : ℤ, ∫⁻ u in Ico (0 : ℝ) 1, f ((j : ℝ) + u) ∂volume =
      ∫⁻ x in Ico (j : ℝ) ((j : ℝ) + 1), f x ∂volume from fun j ↦ by
    rw [← lintegral_indicator measurableSet_Ico, show Ico (0 : ℝ) 1 = (fun u ↦ (j : ℝ) + u) ⁻¹'
      Ico (j : ℝ) ((j : ℝ) + 1) from Set.ext fun _ ↦ by simp]
    change ∫⁻ u, (Ico (j : ℝ) ((j : ℝ) + 1)).indicator f ((j : ℝ) + u) ∂volume = _
    rw [lintegral_add_left_eq_self _ (j : ℝ), lintegral_indicator measurableSet_Ico]]
  rw [← lintegral_iUnion (fun _ ↦ measurableSet_Ico) fun _ _ h ↦ Set.disjoint_left.mpr fun _ a b ↦
    h ((Int.floor_eq_iff.mpr a).symm.trans (Int.floor_eq_iff.mpr b)), show (⋃ j : ℤ,
    Ico (j : ℝ) (j + 1)) = univ from eq_univ_of_forall fun x ↦ mem_iUnion.mpr
    ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩, Measure.restrict_univ]
private lemma measurable_tsum_indicator {Ω : Type*} [MeasurableSpace Ω] {S : Ω → Set ℤ}
    (hS : ∀ j : ℤ, MeasurableSet {ω | j ∈ S ω}) {g : ℤ → Ω → ℝ≥0∞}
    (hg : ∀ j : ℤ, Measurable (g j)) :
    Measurable fun ω ↦ ∑' j : ℤ, (S ω).indicator (fun k ↦ g k ω) j := by
  classical exact Measurable.tsum fun j ↦ (show (fun ω ↦ (S ω).indicator (fun k ↦ g k ω) j) =
    ({ω | j ∈ S ω}).indicator (g j) by ext; simp [Set.indicator_apply]) ▸
    (hg j).indicator (hS j)
private lemma lintegral_tsum_crossing_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} {q : ℤ → Ω → ℝ} (hU : Measurable U)
    (hUl : P.map U = volume.restrict (Ico 0 1)) (hq : ∀ j : ℤ, Measurable (q j))
    (hql : ∀ j : ℤ, P.map (q j) = P.map (q 0)) (hqi : ∀ j : ℤ, IndepFun U (q j) P)
    (t : ℝ) {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ ω, ∑' j : ℤ, (crossU (U ω) (q · ω) t).indicator (fun j ↦ w (q j ω)) j ∂P =
      ∫⁻ ω, ENNReal.ofReal |q 0 ω| * w (q 0 ω) ∂P := by
  classical
  let F : ℤ → ℝ × ℝ → ℝ≥0∞ := fun j p ↦
    (uIoc t (t - p.2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((j : ℝ) + p.1) * w p.2
  have hF (j : ℤ) : Measurable (F j) :=
    (measurable_const.indicator (measurableSet_uIoc_shift t j)).mul (hw.comp measurable_snd)
  have hterm (j : ℤ) : ∫⁻ ω, F j (U ω, q j ω) ∂P =
      ∫⁻ y, ∫⁻ u in Ico (0 : ℝ) 1, F j (u, y) ∂volume ∂(P.map (q 0)) := by
    rw [← lintegral_map (hF j) (hU.prodMk (hq j)), (indepFun_iff_map_prod_eq_prod_map_map
      hU.aemeasurable (hq j).aemeasurable).mp (hqi j), hUl, hql j,
      lintegral_prod_symm _ (hF j).aemeasurable]
  rw [show (fun ω ↦ ∑' j : ℤ, (crossU (U ω) (q · ω) t).indicator (fun j ↦ w (q j ω)) j) =
      fun ω ↦ ∑' j : ℤ, F j (U ω, q j ω) from funext fun _ ↦ tsum_congr fun _ ↦ by
    simp only [F, crossU, indicator_apply, mem_union, mem_rightCrossingSet,
      mem_leftCrossingSet, mem_uIoc_t_sub_iff]; split_ifs <;> simp,
    lintegral_tsum (f := fun j ω ↦ F j (U ω, q j ω)) fun j ↦
      ((hF j).comp (hU.prodMk (hq j))).aemeasurable]
  simp_rw [hterm]; rw [← lintegral_tsum fun j ↦
    ((hF j).lintegral_prod_left' (μ := volume.restrict (Ico 0 1))).aemeasurable]
  simp_rw [show ∀ y j, ∫⁻ u in Ico (0 : ℝ) 1, F j (u, y) ∂volume = (∫⁻ u in Ico (0 : ℝ) 1,
      (uIoc t (t - y)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((j : ℝ) + u) ∂volume) * w y from
    fun _ _ ↦ by dsimp only [F]; exact lintegral_mul_const _ ((measurable_const.indicator
      measurableSet_uIoc).comp (measurable_const.add measurable_id)), ENNReal.tsum_mul_right,
    tsum_setLIntegral_Ico_zero_one _, lintegral_indicator measurableSet_uIoc,
    setLIntegral_const, Real.volume_uIoc, sub_sub_cancel_left, abs_neg, one_mul]
  exact lintegral_map (continuous_abs.measurable.ennreal_ofReal.mul hw) (hq 0)

/-- Almost-sure finiteness of rightward and leftward crossing sets for any deterministic cut $t$
when $q_0 \in L^1$. -/
theorem ae_finite_crossingSets {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} {q : ℤ → Ω → ℝ} (hU_meas : Measurable U)
    (hU_law : P.map U = volume.restrict (Ico 0 1)) (hq_meas : ∀ j : ℤ, Measurable (q j))
    (hq_law : ∀ j : ℤ, P.map (q j) = P.map (q 0)) (hq_indep : ∀ j : ℤ, IndepFun U (q j) P)
    (hq_int : Integrable (q 0) P) (t : ℝ) :
    (∀ᵐ ω ∂P, (rightCrossingSet (U ω) (q · ω) t).Finite) ∧
      (∀ᵐ ω ∂P, (leftCrossingSet (U ω) (q · ω) t).Finite) := by
  have hlt : ∫⁻ ω, ∑' j : ℤ, (crossU (U ω) (q · ω) t).indicator
      (fun _ ↦ (1 : ℝ≥0∞)) j ∂P < ⊤ :=
    (lintegral_tsum_crossing_eq hU_meas hU_law hq_meas hq_law hq_indep t
      (w := fun _ ↦ (1 : ℝ≥0∞)) measurable_const).trans_lt (by
      simpa [HasFiniteIntegral, ← Real.norm_eq_abs, ofReal_norm] using hq_int.hasFiniteIntegral)
  have hae : ∀ᵐ ω ∂P, (crossU (U ω) (q · ω) t).Finite :=
    (ae_lt_top (measurable_tsum_indicator (measurableSet_crossingUnion hU_meas hq_meas t)
      fun _ ↦ measurable_const (a := (1 : ℝ≥0∞))) hlt.ne).mono fun ω hω ↦ by
        by_contra hinf; obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hω.ne
        obtain ⟨F, hFS, hFc⟩ := Set.Infinite.exists_subset_card_eq hinf n
        exact hn.not_ge ((show (n : ℝ≥0∞) = ∑ j ∈ F, (crossU (U ω) (q · ω) t).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) j by simp [← hFc, Finset.sum_congr rfl fun j hj ↦
            indicator_of_mem (hFS hj) _]).trans_le (sum_le_tsum F))
  exact ⟨hae.mono fun _ h ↦ h.subset subset_union_left,
    hae.mono fun _ h ↦ h.subset subset_union_right⟩

private lemma integrable_of_sq_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    (hf_sq : Integrable (fun ω ↦ (f ω) ^ 2) P) : Integrable f P :=
  ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hf_sq).integrable one_le_two
private lemma tsum_indicator_finite {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {S : Set ℤ} (hS : S.Finite) (f : ℤ → α) :
    (∑' j : ℤ, S.indicator f j) = ∑ j ∈ hS.toFinset, f j :=
  (tsum_eq_sum (s := hS.toFinset) fun _ hj ↦ indicator_of_notMem (mt hS.mem_toFinset.mpr hj)
    _).trans (Finset.sum_congr rfl fun _ hj ↦ indicator_of_mem (hS.mem_toFinset.mp hj) _)
private lemma tsum_indicator_one_eq_natCard {S : Set ℤ} (hS : S.Finite) :
    (∑' j : ℤ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) j) = (Nat.card S : ℝ≥0∞) := by
  rw [tsum_indicator_finite hS, Finset.sum_const, nsmul_eq_mul, mul_one, natCard_eq_toFinset_card]
private lemma integrable_and_integral_eq_of_lintegral_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → ℝ≥0∞} (hS : Measurable S) (hS_lt : ∀ᵐ ω ∂P, S ω ≠ ⊤)
    {F g : Ω → ℝ} (hF_ae : F =ᵐ[P] fun ω ↦ (S ω).toReal) (hF_nn : ∀ ω, 0 ≤ F ω)
    (hlin : ∫⁻ ω, S ω ∂P = ∫⁻ ω, ENNReal.ofReal (g ω) ∂P) (hg_int : Integrable g P)
    (hg_nn : ∀ ω, 0 ≤ g ω) : Integrable F P ∧ ∫ ω, F ω ∂P = ∫ ω, g ω ∂P := by
  have hFm := hS.ennreal_toReal.aestronglyMeasurable.congr hF_ae.symm
  have hof : ∫⁻ ω, ENNReal.ofReal (F ω) ∂P = ∫⁻ ω, ENNReal.ofReal (g ω) ∂P :=
    (lintegral_congr_ae ((hS_lt.and hF_ae).mono fun _ ⟨hlt, hF⟩ ↦
      (congrArg ENNReal.ofReal hF).trans (ENNReal.ofReal_toReal hlt))).trans hlin
  exact ⟨⟨hFm, by
    rw [hasFiniteIntegral_iff_norm]; simp_rw [fun ω ↦ Real.norm_of_nonneg (hF_nn ω), hof]
    simpa [fun ω ↦ Real.norm_of_nonneg (hg_nn ω)] using
      (hasFiniteIntegral_iff_norm g).mp hg_int.hasFiniteIntegral⟩, by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF_nn) hFm,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn)
        hg_int.aestronglyMeasurable, hof]⟩

/-- Crossing expectation identities. -/
theorem crossing_expectations {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} {q : ℤ → Ω → ℝ} (hU_meas : Measurable U)
    (hU_law : P.map U = volume.restrict (Ico 0 1)) (hq_meas : ∀ j : ℤ, Measurable (q j))
    (hq_law : ∀ j : ℤ, P.map (q j) = P.map (q 0)) (hq_indep : ∀ j : ℤ, IndepFun U (q j) P)
    (hq_sq : Integrable (fun ω ↦ (q 0 ω) ^ 2) P) (t : ℝ) :
    (Integrable (fun ω ↦ ((Nat.card (rightCrossingSet (U ω) (q · ω) t) +
        Nat.card (leftCrossingSet (U ω) (q · ω) t) : ℕ) : ℝ)) P ∧
      ∫ ω, ((Nat.card (rightCrossingSet (U ω) (q · ω) t) +
        Nat.card (leftCrossingSet (U ω) (q · ω) t) : ℕ) : ℝ) ∂P = ∫ ω, |q 0 ω| ∂P) ∧
    (Integrable (fun ω ↦ ∑' j : ℤ,
        (rightCrossingSet (U ω) (q · ω) t ∪ leftCrossingSet (U ω) (q · ω) t).indicator
          (fun j ↦ |q j ω|) j) P ∧
      ∫ ω, (∑' j : ℤ,
        (rightCrossingSet (U ω) (q · ω) t ∪ leftCrossingSet (U ω) (q · ω) t).indicator
          (fun j ↦ |q j ω|) j) ∂P = ∫ ω, (q 0 ω) ^ 2 ∂P) := by
  let S := fun ω ↦ crossU (U ω) (q · ω) t
  have hq_int := integrable_of_sq_integrable (hq_meas 0) hq_sq
  obtain ⟨hfinR, hfinL⟩ := ae_finite_crossingSets hU_meas hU_law hq_meas hq_law hq_indep hq_int t
  have hfin : ∀ᵐ ω ∂P, (S ω).Finite := (hfinR.and hfinL).mono fun _ ⟨hR, hL⟩ ↦ hR.union hL
  have hmu := measurableSet_crossingUnion hU_meas hq_meas t
  have hF1 : (fun ω ↦ ((Nat.card (rightCrossingSet (U ω) (q · ω) t) +
      Nat.card (leftCrossingSet (U ω) (q · ω) t) : ℕ) : ℝ)) =ᵐ[P] fun ω ↦
      (∑' j : ℤ, (S ω).indicator (fun _ ↦ (1 : ℝ≥0∞)) j).toReal :=
    (hfinR.and hfinL).mono fun ω ⟨hR, hL⟩ ↦ by
      dsimp only [S]
      rw [tsum_indicator_one_eq_natCard (hR.union hL), show Nat.card ↑(crossU (U ω) (q · ω) t) =
        Nat.card (rightCrossingSet (U ω) (q · ω) t) + Nat.card (leftCrossingSet (U ω) (q · ω) t)
        by rw [Nat.card_coe_set_eq, ncard_union_eq (rightCrossingSet_disjoint_leftCrossingSet _
          _ _) hR hL, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq], ENNReal.toReal_natCast]
  have hofR : ∀ᵐ ω ∂P, (∑' j : ℤ, (S ω).indicator (fun j ↦ ENNReal.ofReal |q j ω|) j) =
      ENNReal.ofReal (∑' j : ℤ, (S ω).indicator (fun j ↦ |q j ω|) j) := hfin.mono fun ω hU ↦ by
    rw [tsum_indicator_finite hU, tsum_indicator_finite hU,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  have hid1 := lintegral_tsum_crossing_eq hU_meas hU_law hq_meas hq_law hq_indep t
    (w := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  have hid2 := lintegral_tsum_crossing_eq hU_meas hU_law hq_meas hq_law hq_indep t
    (w := fun y ↦ ENNReal.ofReal |y|) continuous_abs.measurable.ennreal_ofReal
  simp_rw [mul_one, ← ENNReal.ofReal_mul (abs_nonneg _), ← sq, sq_abs] at hid1 hid2
  exact ⟨integrable_and_integral_eq_of_lintegral_eq
      (measurable_tsum_indicator hmu fun _ ↦ measurable_const (a := (1 : ℝ≥0∞)))
      (hfin.mono fun _ hU ↦ (tsum_indicator_one_eq_natCard hU) ▸ ENNReal.natCast_ne_top _)
      hF1 (fun _ ↦ Nat.cast_nonneg _) hid1 hq_int.abs (fun _ ↦ abs_nonneg _),
    integrable_and_integral_eq_of_lintegral_eq (measurable_tsum_indicator hmu fun j ↦
        (continuous_abs.measurable.comp (hq_meas j)).ennreal_ofReal)
      (hofR.mono fun _ h ↦ by dsimp only [Function.comp_def]; rw [h]; exact ENNReal.ofReal_ne_top)
      (hofR.mono fun ω h ↦ by dsimp only [Function.comp_def, S, crossU] at h ⊢; rw [h,
        ENNReal.toReal_ofReal (tsum_nonneg fun j ↦ indicator_nonneg (fun _ _ ↦ abs_nonneg _) j)])
      (fun _ ↦ tsum_nonneg fun j ↦ indicator_nonneg (fun _ _ ↦ abs_nonneg _) j)
      hid2 hq_sq (fun _ ↦ sq_nonneg _)⟩

theorem aestronglyMeasurable_crossingCurrent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} {q : ℤ → Ω → ℝ} (hU_meas : Measurable U)
    (hU_law : P.map U = volume.restrict (Ico 0 1)) (hq_meas : ∀ j : ℤ, Measurable (q j))
    (hq_law : ∀ j : ℤ, P.map (q j) = P.map (q 0)) (hq_indep : ∀ j : ℤ, IndepFun U (q j) P)
    (hq_sq : Integrable (fun ω ↦ (q 0 ω) ^ 2) P) (t : ℝ) :
    AEStronglyMeasurable (fun ω ↦ (crossingCurrent (U ω) (q · ω) t : ℝ)) P := by
  obtain ⟨hfinR, hfinL⟩ := ae_finite_crossingSets hU_meas hU_law hq_meas hq_law hq_indep
    (integrable_of_sq_integrable (hq_meas 0) hq_sq) t
  have hm1 := measurable_tsum_indicator (S := fun ω ↦ rightCrossingSet (U ω) (q · ω) t)
    (fun j ↦ (measurableSet_crossing_pair_prod t j).1.preimage (hU_meas.prodMk (hq_meas j)))
    fun _ ↦ measurable_const (a := (1 : ℝ≥0∞))
  have hm2 := measurable_tsum_indicator (S := fun ω ↦ leftCrossingSet (U ω) (q · ω) t)
    (fun j ↦ (measurableSet_crossing_pair_prod t j).2.preimage (hU_meas.prodMk (hq_meas j)))
    fun _ ↦ measurable_const (a := (1 : ℝ≥0∞))
  refine (hm1.ennreal_toReal.sub hm2.ennreal_toReal).aestronglyMeasurable.congr ?_
  filter_upwards [hfinR, hfinL] with ω hR hL
  rw [Pi.sub_apply, tsum_indicator_one_eq_natCard hR, tsum_indicator_one_eq_natCard hL,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, crossingCurrent_def]; push_cast; ring

/-- Lemma: if $\mathbb{E}[q_0^2] \le K$, then
for every deterministic cut $t \in \mathbb{R}$, $C(t) \in L^2$ and
$\mathbb{E}[C(t)^2] \le 2K + \sqrt{K}$. -/
theorem integrable_sq_crossingCurrent_and_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} {q : ℤ → Ω → ℝ} {K : ℝ} (hU_meas : Measurable U)
    (hU_law : P.map U = volume.restrict (Ico 0 1)) (hq_meas : ∀ j : ℤ, Measurable (q j))
    (hq_law : ∀ j : ℤ, P.map (q j) = P.map (q 0)) (hq_indep : ∀ j : ℤ, IndepFun U (q j) P)
    (hq_sq : Integrable (fun ω ↦ (q 0 ω) ^ 2) P) (hq_bound : ∫ ω, (q 0 ω) ^ 2 ∂P ≤ K)
    (hmono : ∀ᵐ ω ∂P, StrictMono (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω)) (t : ℝ) :
    Integrable (fun ω ↦ (crossingCurrent (U ω) (q · ω) t : ℝ) ^ 2) P ∧
      ∫ ω, (crossingCurrent (U ω) (q · ω) t : ℝ) ^ 2 ∂P ≤ 2 * K + Real.sqrt K := by
  obtain ⟨hfinR, hfinL⟩ := ae_finite_crossingSets hU_meas hU_law hq_meas hq_law hq_indep
    (integrable_of_sq_integrable (hq_meas 0) hq_sq) t
  obtain ⟨⟨h_int1, heq1⟩, ⟨h_int2, heq2⟩⟩ :=
    crossing_expectations hU_meas hU_law hq_meas hq_law hq_indep hq_sq t
  let dom : Ω → ℝ := fun ω ↦ 2 * (∑' j : ℤ, (crossU (U ω) (q · ω) t).indicator
    (fun j ↦ |q j ω|) j) + ((Nat.card (rightCrossingSet (U ω) (q · ω) t) +
    Nat.card (leftCrossingSet (U ω) (q · ω) t) : ℕ) : ℝ)
  have hle_dom : ∀ᵐ ω ∂P, (crossingCurrent (U ω) (q · ω) t : ℝ) ^ 2 ≤ dom ω := by
    filter_upwards [hmono, hfinR, hfinL] with ω hω_mono hR hL
    have hU := hR.union hL
    have hsum_eq : ∑ j ∈ crossingFinset (U ω) (q · ω) t, |q j ω| =
        ∑' j : ℤ, (crossU (U ω) (q · ω) t).indicator (fun j ↦ |q j ω|) j := by
      rw [tsum_indicator_finite hU]
      refine Finset.sum_congr (Finset.ext fun _ ↦ ?_) fun _ _ ↦ rfl
      rw [mem_crossingFinset hU, hU.mem_toFinset]
    have hnat_le : ((crossingCurrent (U ω) (q · ω) t).natAbs : ℝ) ≤
        ((Nat.card (rightCrossingSet (U ω) (q · ω) t) +
          Nat.card (leftCrossingSet (U ω) (q · ω) t) : ℕ) : ℝ) := by
      rw [crossingCurrent_def]
      exact_mod_cast (Int.natAbs_sub_le (Nat.card (rightCrossingSet (U ω) (q · ω) t) : ℤ)
        (Nat.card (leftCrossingSet (U ω) (q · ω) t) : ℤ)).trans_eq (by simp)
    dsimp only [dom]; linarith [crossingCurrent_sq_le_two_mul_sum_add hω_mono hR hL]
  have hsq_int : Integrable (fun ω ↦ (crossingCurrent (U ω) (q · ω) t : ℝ) ^ 2) P :=
    ((h_int2.const_mul 2).add h_int1).mono' ((aestronglyMeasurable_crossingCurrent hU_meas hU_law
      hq_meas hq_law hq_indep hq_sq t).pow 2)
      (hle_dom.mono fun _ h ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have habs_sq : (∫ ω, |q 0 ω| ∂P) ^ 2 ≤ ∫ ω, (q 0 ω) ^ 2 ∂P := by
    have hm : Measurable fun ω ↦ |q 0 ω| := continuous_abs.measurable.comp (hq_meas 0)
    have hvar := variance_nonneg (fun ω ↦ |q 0 ω|) P
    rw [variance_eq_sub ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
      (by simpa [sq_abs] using hq_sq)), show (fun ω ↦ |q 0 ω|) ^ 2 =
      fun ω ↦ (q 0 ω) ^ 2 by ext; simp [sq_abs]] at hvar; linarith
  refine ⟨hsq_int, (integral_mono_ae hsq_int ((h_int2.const_mul 2).add h_int1) hle_dom).trans
    ?_⟩
  dsimp only [Pi.add_apply]
  rw [integral_add (h_int2.const_mul 2) h_int1, integral_const_mul, heq2, heq1]
  linarith [Real.le_sqrt_of_sq_le (habs_sq.trans hq_bound)]

private lemma eLpNorm_two_toReal_sq {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] {f : Ω → H} (hf : MemLp f 2 P) :
    (eLpNorm f 2 P).toReal ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂P := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by positivity)]
  simp_rw [Real.rpow_two]; rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦
    sq_nonneg _)]; norm_num
private lemma eLpNorm_add_toReal_le {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] {f g : Ω → H} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (eLpNorm (f + g) 2 P).toReal ≤ (eLpNorm f 2 P).toReal + (eLpNorm g 2 P).toReal :=
  (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le one_le_two)).trans_eq (ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
private lemma memLp_crossingCurrent_and_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → ℝ} {q : ℤ → Ω → ℝ} {K : ℝ}
    (hU : Measurable U) (hUl : P.map U = volume.restrict (Ico 0 1))
    (hq : ∀ j : ℤ, Measurable (q j)) (hql : ∀ j : ℤ, P.map (q j) = P.map (q 0))
    (hqi : ∀ j : ℤ, IndepFun U (q j) P) (hq2 : Integrable (fun ω ↦ (q 0 ω) ^ 2) P)
    (hK : ∫ ω, (q 0 ω) ^ 2 ∂P ≤ K)
    (hm : ∀ᵐ ω ∂P, StrictMono (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω)) (t : ℝ) :
    MemLp (fun ω ↦ (crossingCurrent (U ω) (q · ω) t : ℝ)) 2 P ∧
      (eLpNorm (fun ω ↦ (crossingCurrent (U ω) (q · ω) t : ℝ)) 2 P).toReal ≤
        Real.sqrt (2 * K + Real.sqrt K) := by
  obtain ⟨hsq, hbd⟩ := integrable_sq_crossingCurrent_and_bound hU hUl hq hql hqi hq2 hK hm t
  have hmem : MemLp (fun ω ↦ (crossingCurrent (U ω) (q · ω) t : ℝ)) 2 P :=
    (memLp_two_iff_integrable_sq (aestronglyMeasurable_crossingCurrent hU hUl hq hql hqi hq2 t)
      ).mpr hsq
  refine ⟨hmem, Real.le_sqrt_of_sq_le ?_⟩
  rw [eLpNorm_two_toReal_sq hmem]; simpa [Real.norm_eq_abs, sq_abs] using hbd

/-! ### 3. Interval Current Identity and Bounded Number Variance -/

/-- Almost surely $U(\omega) \in (0, 1)$ when $U \sim \mathrm{Unif}([0, 1))$. -/
theorem ae_mem_Ioo_of_map_eq_volume_Ico {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU_meas : Measurable U) (hU_law : P.map U = volume.restrict (Ico 0 1)) :
    ∀ᵐ ω ∂P, U ω ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_iff, show {ω | U ω ∉ Ioo (0 : ℝ) 1} = U ⁻¹' (Ioo (0 : ℝ) 1)ᶜ from rfl,
    ← Measure.map_apply hU_meas measurableSet_Ioo.compl, hU_law,
    Measure.restrict_apply measurableSet_Ioo.compl]
  exact measure_mono_null (t := {0}) (fun _ ⟨h1, h2⟩ ↦ Set.mem_singleton_iff.mpr <|
    by_contra fun hne ↦ h1 ⟨lt_of_le_of_ne h2.1 (Ne.symm hne), h2.2⟩) Real.volume_singleton

/-- Almost-sure escape to infinity $|j + U(\omega) + q_j(\omega)| \to \infty$ when
$q_0 \in L^2$ and $(q_j)$ has stationary marginals. -/
theorem ae_tendsto_abs_atTop_of_sq_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} {q : ℤ → Ω → ℝ} (hU_meas : Measurable U)
    (hU_law : P.map U = volume.restrict (Ico 0 1)) (hq_meas : ∀ j : ℤ, Measurable (q j))
    (hq_law : ∀ j : ℤ, P.map (q j) = P.map (q 0)) (hq_sq : Integrable (fun ω ↦ (q 0 ω) ^ 2) P) :
    ∀ᵐ ω ∂P, Tendsto (fun j : ℤ ↦ |(j : ℝ) + U ω + q j ω|) cofinite atTop := by
  set M := ∫ ω, (q 0 ω) ^ 2 ∂P
  have hprob (k : ℤ) {c : ℝ} (hc : 0 < c) : P {ω | c ≤ |q k ω|} ≤ ENNReal.ofReal (M / c ^ 2) := by
    have hm : MeasurableSet {y : ℝ | c ^ 2 ≤ y ^ 2} :=
      measurableSet_le measurable_const (measurable_id.pow_const 2)
    rw [show {ω | c ≤ |q k ω|} = q k ⁻¹' {y : ℝ | c ^ 2 ≤ y ^ 2} from Set.ext fun _ ↦ by
        simpa [sq_abs] using (sq_le_sq₀ hc.le (abs_nonneg _)).symm, ← Measure.map_apply
      (hq_meas k) hm, hq_law k, Measure.map_apply (hq_meas 0) hm, ← ENNReal.ofReal_toReal
      (measure_ne_top P _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' (sq_pos_of_pos hc)).mpr
      (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hq_sq _))
  let E (n : ℕ) : Set Ω := {ω | ((n : ℝ) + 1) / 2 ≤ |q (n + 1 : ℤ) ω|} ∪
    {ω | ((n : ℝ) + 1) / 2 ≤ |q (-(n + 1 : ℤ)) ω|}
  have hs : Summable fun n : ℕ ↦ 8 * M / ((n : ℝ) + 1) ^ 2 := by
    simpa [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left _
  have hae : ∀ᵐ ω ∂P, ω ∉ limsup E atTop := ae_iff.mpr <| by
    simpa [not_not] using measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((tsum_le_tsum (Pi.le_def.mpr fun n ↦ (measure_union_le _ _).trans ((add_le_add
        (hprob _ (by positivity)) (hprob _ (by positivity))).trans_eq (by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; field_simp; ring)))).trans_eq
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs).symm))
  filter_upwards [ae_mem_Ioo_of_map_eq_volume_Ico hU_meas hU_law, hae] with ω hUω hω
  simp only [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion,
    exists_prop, not_forall, not_exists, not_and] at hω
  obtain ⟨N, hN⟩ := hω
  refine tendsto_atTop.mpr fun B ↦ eventually_cofinite.mpr
    ((finite_Icc (-max ((N : ℤ) + 1) ⌈2 * (max B 0 + 1)⌉)
      (max ((N : ℤ) + 1) ⌈2 * (max B 0 + 1)⌉)).subset fun j hj ↦ ?_)
  rw [mem_Icc, ← abs_le]; by_contra hnot; have hgt := not_le.mp hnot
  have hjB : 2 * (max B 0 + 1) ≤ |(j : ℝ)| :=
    (Int.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hgt.le)
  have hNj : (N : ℤ) + 1 ≤ j.natAbs := Int.abs_eq_natAbs j ▸ (le_max_left _ _).trans hgt.le
  set m := j.natAbs - 1
  have hjm : |(j : ℝ)| = (m : ℝ) + 1 := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, show j.natAbs = m + 1 by omega]; push_cast; ring
  have hqlt : |q j ω| < |(j : ℝ)| / 2 := by
    rcases Int.natAbs_eq j with _ | _ <;> rw [hjm] <;> exact not_le.mp fun h ↦ hN m (by omega)
      (by first | exact .inl (by rwa [show j = (m + 1 : ℤ) by omega] at h) |
        exact .inr (by rwa [show j = -(m + 1 : ℤ) by omega] at h))
  have h1 := abs_sub_abs_le_abs_sub ((j : ℝ) + U ω) (-q j ω)
  have h2 := abs_sub_abs_le_abs_sub (j : ℝ) (-U ω); rw [abs_neg, sub_neg_eq_add] at h1 h2
  exact hj (by linarith [abs_le.mpr ⟨by linarith [hUω.1], hUω.2.le⟩, le_max_left B 0])

/-- Shifted unit-lattice counting measure $\mathcal{L}_u = \sum_{j \in \mathbb{Z}} \delta_{j + u}$
in `CountingMeasure ℝ`. -/
noncomputable def latticeCountingMeasure (u : ℝ) : CountingMeasure ℝ :=
  matchingMeasure (fun j : ℤ ↦ (j : ℝ) + u)
theorem latticeCountingMeasure_def (u : ℝ) :
    latticeCountingMeasure u = matchingMeasure (fun j : ℤ ↦ (j : ℝ) + u) := by rfl
private lemma tendsto_abs_add_cofinite_atTop (u : ℝ) :
    Tendsto (fun j : ℤ ↦ |(j : ℝ) + u|) cofinite atTop := by
  simpa only [Pi.zero_apply, add_zero] using
    tendsto_abs_atTop_of_log_envelope (U := u) (B := 0) (b := 0) (q := 0) (fun _ ↦ by simp)
theorem latticeCountingMeasure_toMeasure (u : ℝ) :
    (latticeCountingMeasure u : Measure ℝ) =
      Measure.sum fun j : ℤ ↦ Measure.dirac ((j : ℝ) + u) :=
  matchingMeasure_toMeasure (tendsto_abs_add_cofinite_atTop u)
private lemma matchingMeasure_measureReal_eq_card {y : ℤ → ℝ}
    (hy : Tendsto (fun j : ℤ ↦ |y j|) cofinite atTop) {B : Set ℝ}
    (hB_meas : MeasurableSet B) (hB_bdd : Bornology.IsBounded B) :
    (matchingMeasure y : Measure ℝ).real B = ((labelCutoffFinset y B).card : ℝ) := by
  simpa [Measure.real] using
    setIntegral_matchingMeasure_eq_sum hy hB_meas hB_bdd (fun _ ↦ (1 : ℝ))
theorem latticeCountingMeasure_measureReal_Ioc {u a b : ℝ} (hab : a ≤ b) :
    (latticeCountingMeasure u : Measure ℝ).real (Ioc a b) = (⌊b - u⌋ : ℝ) - (⌊a - u⌋ : ℝ) := by
  rw [latticeCountingMeasure_def, matchingMeasure_measureReal_eq_card
    (tendsto_abs_add_cofinite_atTop u) measurableSet_Ioc (Metric.isBounded_Ioc a b),
    labelCutoffFinset_eq_of_forall (s := Finset.Ioc ⌊a - u⌋ ⌊b - u⌋) fun j ↦ by
      rw [Finset.mem_Ioc, mem_Ioc, Int.floor_lt, Int.le_floor]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩,
    Int.card_Ioc]
  exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_mono (sub_le_sub_right hab u)))
private lemma floor_sub_mem_pair (a b u : ℝ) :
    ⌊b - u⌋ - ⌊a - u⌋ = ⌊b - a⌋ ∨ ⌊b - u⌋ - ⌊a - u⌋ = ⌊b - a⌋ + 1 := by
  have h1 : ⌊b - a⌋ - 1 < ⌊b - u⌋ - ⌊a - u⌋ := (Int.cast_lt (R := ℝ)).mp <| by
    push_cast; linarith [Int.floor_le (b - a), Int.lt_floor_add_one (b - u), Int.floor_le (a - u)]
  have h2 : ⌊b - u⌋ - ⌊a - u⌋ < ⌊b - a⌋ + 2 := (Int.cast_lt (R := ℝ)).mp <| by
    push_cast
    linarith [Int.lt_floor_add_one (b - a), Int.floor_le (b - u), Int.lt_floor_add_one (a - u)]
  omega
private lemma latticeCountingMeasure_Ioc_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} (hU : Measurable U) {a b : ℝ} (hab : a ≤ b) :
    MemLp (fun ω ↦ (latticeCountingMeasure (U ω) : Measure ℝ).real (Ioc a b)) 2 P ∧
      Measurable (fun ω ↦ (latticeCountingMeasure (U ω) : Measure ℝ).real (Ioc a b)) := by
  have mf (c : ℝ) : Measurable fun ω ↦ (⌊c - U ω⌋ : ℝ) :=
    measurable_from_top.comp (Int.measurable_floor.comp (measurable_const.sub hU))
  have hm : Measurable fun ω ↦ (latticeCountingMeasure (U ω) : Measure ℝ).real (Ioc a b) :=
    (show _ = fun ω ↦ (⌊b - U ω⌋ : ℝ) - (⌊a - U ω⌋ : ℝ) from funext fun _ ↦
      latticeCountingMeasure_measureReal_Ioc hab) ▸ (mf b).sub (mf a)
  refine ⟨memLp_of_bounded (a := (⌊b - a⌋ : ℝ)) (b := (⌊b - a⌋ : ℝ) + 1)
    (Eventually.of_forall fun ω ↦ ?_) hm.aestronglyMeasurable 2, hm⟩
  rw [latticeCountingMeasure_measureReal_Ioc hab]
  rcases floor_sub_mem_pair a b (U ω) with h | h <;>
  · have hh := congrArg (Int.cast (R := ℝ)) h; push_cast at hh; rw [hh]; constructor <;> linarith

/-- Expectation and exact variance $\mathrm{Var}(\mathcal{L}(I)) = r(1-r) \le 1/4$ for the
shifted unit lattice on any bounded half-open interval $I = (a, b]$. -/
theorem integral_and_variance_latticeCountingMeasure_Ioc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → ℝ}
    (hU_meas : Measurable U) (hU_law : P.map U = volume.restrict (Ico 0 1))
    {a b : ℝ} (hab : a ≤ b) :
    ∫ ω, (latticeCountingMeasure (U ω) : Measure ℝ).real (Ioc a b) ∂P = b - a ∧
      variance (fun ω ↦ (latticeCountingMeasure (U ω) : Measure ℝ).real (Ioc a b)) P =
        Int.fract (b - a) * (1 - Int.fract (b - a)) ∧
      variance (fun ω ↦ (latticeCountingMeasure (U ω) : Measure ℝ).real (Ioc a b)) P ≤ 1 / 4 := by
  let X : Ω → ℝ := fun ω ↦ (latticeCountingMeasure (U ω) : Measure ℝ).real (Ioc a b)
  let n : ℤ := ⌊b - a⌋
  obtain ⟨hX_memLp, hX_meas⟩ := latticeCountingMeasure_Ioc_memLp (P := P) hU_meas hab
  have hmean : ∫ ω, X ω ∂P = b - a := by
    let g : ℤ → ℝ → ℝ≥0∞ := fun j u ↦ (Ioc a b).indicator (fun _ ↦ 1) ((j : ℝ) + u)
    have hg (j : ℤ) : Measurable (g j) :=
      (measurable_const.indicator measurableSet_Ioc).comp (measurable_const.add measurable_id)
    have hlin : ∫⁻ ω, ENNReal.ofReal (X ω) ∂P = ENNReal.ofReal (b - a) := by
      rw [show (fun ω ↦ ENNReal.ofReal (X ω)) = fun ω ↦ ∑' j : ℤ, g j (U ω) from funext fun ω ↦ by
          change ENNReal.ofReal
            (((latticeCountingMeasure (U ω) : Measure ℝ) (Ioc a b)).toReal) = _
          rw [ENNReal.ofReal_toReal ((measure_mono Ioc_subset_Icc_self).trans_lt
            isCompact_Icc.measure_lt_top).ne, latticeCountingMeasure_toMeasure,
            Measure.sum_apply _ measurableSet_Ioc]
          exact tsum_congr fun j ↦ Measure.dirac_apply' _ measurableSet_Ioc,
        ← lintegral_map (Measurable.tsum hg) hU_meas, hU_law,
        lintegral_tsum fun j ↦ (hg j).aemeasurable, tsum_setLIntegral_Ico_zero_one _,
        lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc, one_mul]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      hX_meas.aestronglyMeasurable, hlin, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hX_sq : (fun ω ↦ X ω ^ 2) = fun ω ↦ (2 * (n : ℝ) + 1) * X ω - (n : ℝ) * ((n : ℝ) + 1) := by
    ext ω; dsimp [X]; rw [latticeCountingMeasure_measureReal_Ioc hab]
    rcases floor_sub_mem_pair a b (U ω) with h | h <;>
    · have hh := congrArg (Int.cast (R := ℝ)) h; push_cast at hh; rw [hh]; dsimp [n]; ring
  have hvar : variance X P = Int.fract (b - a) * (1 - Int.fract (b - a)) := by
    rw [variance_eq_sub hX_memLp, show X ^ 2 = fun ω ↦ X ω ^ 2 from rfl, hX_sq,
      integral_sub ((hX_memLp.integrable one_le_two).const_mul _) (integrable_const _),
      integral_const_mul, integral_const, smul_eq_mul, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_mul, hmean]
    (conv_lhs => rw [(Int.floor_add_fract (b - a)).symm]); dsimp only [n]; ring
  exact ⟨hmean, hvar, hvar ▸ (by nlinarith [sq_nonneg (Int.fract (b - a) - 1 / 2)])⟩

/-- Interval-current identity: on the finite-crossing and
particle-escape event, $\xi((u, v]) - \mathcal{L}((u, v]) = C(u) - C(v)$ for all $u \le v$. -/
theorem interval_current_identity {U : ℝ} {q : ℤ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hy : Tendsto (fun j : ℤ ↦ |(j : ℝ) + U + q j|) cofinite atTop)
    (hRu : (rightCrossingSet U q u).Finite) (hLu : (leftCrossingSet U q u).Finite)
    (hRv : (rightCrossingSet U q v).Finite) (hLv : (leftCrossingSet U q v).Finite) :
    (matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U + q j) : Measure ℝ).real (Ioc u v) -
      (latticeCountingMeasure U : Measure ℝ).real (Ioc u v) =
      (crossingCurrent U q u : ℝ) - (crossingCurrent U q v : ℝ) := by
  classical
  let y : ℤ → ℝ := fun j ↦ (j : ℝ) + U + q j; let ℓ : ℤ → ℝ := fun j ↦ (j : ℝ) + U
  let S : Finset ℤ := labelCutoffFinset y (Ioc u v) ∪ labelCutoffFinset ℓ (Ioc u v) ∪
    hRu.toFinset ∪ hLu.toFinset ∪ hRv.toFinset ∪ hLv.toFinset
  have hsub {T : Finset ℤ} (hT : T ⊆ S) :
      (T.card : ℝ) = ∑ j ∈ S, if j ∈ T then (1 : ℝ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hT, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hm (z : ℤ → ℝ) (hz : Tendsto (fun j ↦ |z j|) cofinite atTop)
      (hs : labelCutoffFinset z (Ioc u v) ⊆ S) :
      (matchingMeasure z : Measure ℝ).real (Ioc u v) =
        ∑ j ∈ S, if z j ∈ Ioc u v then (1 : ℝ) else 0 := by
    rw [matchingMeasure_measureReal_eq_card hz measurableSet_Ioc (Metric.isBounded_Ioc u v),
      hsub hs]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp [mem_labelCutoffFinset (finite_labelSet_of_tendsto_abs hz (Metric.isBounded_Ioc u v))]
  rw [hm y hy (fun _ hj ↦ by simp [S, hj]), latticeCountingMeasure_def,
    hm ℓ (tendsto_abs_add_cofinite_atTop U) (fun _ hj ↦ by simp [S, hj]),
    crossingCurrent_def, crossingCurrent_def, natCard_eq_toFinset_card hRu,
    natCard_eq_toFinset_card hLu, natCard_eq_toFinset_card hRv, natCard_eq_toFinset_card hLv]
  push_cast
  rw [hsub (fun _ hj ↦ by simp [S, hj]), hsub (fun _ hj ↦ by simp [S, hj]),
    hsub (fun _ hj ↦ by simp [S, hj]), hsub (fun _ hj ↦ by simp [S, hj])]
  simp_rw [Set.Finite.mem_toFinset, mem_rightCrossingSet, mem_leftCrossingSet,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hIoc (x : ℝ) : (if x ∈ Ioc u v then (1 : ℝ) else 0) =
      (if u < x then (1 : ℝ) else 0) - (if v < x then (1 : ℝ) else 0) := by
    by_cases h1 : u < x <;> by_cases h2 : v < x <;> simp [mem_Ioc, h1, h2]; linarith
  have hcut (t : ℝ) : (if ℓ j ≤ t ∧ t < y j then (1 : ℝ) else 0) -
      (if y j ≤ t ∧ t < ℓ j then (1 : ℝ) else 0) =
      (if t < y j then (1 : ℝ) else 0) - (if t < ℓ j then (1 : ℝ) else 0) := by
    by_cases hy : t < y j <;> by_cases hl : t < ℓ j <;> simp only [← not_lt, hy, hl,
      not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte]; ring
  rw [hIoc (y j), hIoc (ℓ j), hcut u, hcut v]; ring

private lemma ae_ne_of_indep_unif {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} {q : ℤ → Ω → ℝ} (hU : Measurable U)
    (hUl : P.map U = volume.restrict (Ico 0 1)) (hq : ∀ j : ℤ, Measurable (q j))
    (hqi : ∀ j : ℤ, IndepFun U (q j) P) (t : ℝ) (j : ℤ) :
    ∀ᵐ ω ∂P, (j : ℝ) + U ω + q j ω ≠ t := by
  let S : Set (ℝ × ℝ) := {p | p.1 = t - (j : ℝ) - p.2}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun measurable_fst (measurable_const.sub measurable_snd)
  rw [ae_iff, show {ω | ¬ (j : ℝ) + U ω + q j ω ≠ t} = (fun ω ↦ (U ω, q j ω)) ⁻¹' S from
      Set.ext fun _ ↦ not_not.trans (by dsimp [S]; constructor <;> intro <;> linarith),
    ← Measure.map_apply (hU.prodMk (hq j)) hS,
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable (hq j).aemeasurable).mp (hqi j),
    hUl, Measure.prod_apply_symm hS]
  simp_rw [show ∀ y, (volume.restrict (Ico (0 : ℝ) 1)) ((Prod.mk · y) ⁻¹' S) = 0 from fun y ↦
    measure_mono_null (t := {t - (j : ℝ) - y}) (fun _ hx ↦ hx)
      (le_bot_iff.mp ((Measure.restrict_le_self _).trans_eq Real.volume_singleton)),
    lintegral_zero]

/-- Deterministic endpoint atomlessness: for every fixed $t \in \mathbb{R}$,
$\xi(\{t\}) = 0$ almost surely. -/
theorem ae_measure_singleton_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} {q : ℤ → Ω → ℝ} {ξ : Ω → CountingMeasure ℝ}
    (hU_meas : Measurable U) (hU_law : P.map U = volume.restrict (Ico 0 1))
    (hq_meas : ∀ j : ℤ, Measurable (q j)) (hq_law : ∀ j : ℤ, P.map (q j) = P.map (q 0))
    (hq_indep : ∀ j : ℤ, IndepFun U (q j) P) (hq_sq : Integrable (fun ω ↦ (q 0 ω) ^ 2) P)
    (hξ : ∀ᵐ ω ∂P, ξ ω = matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω)) (t : ℝ) :
    ∀ᵐ ω ∂P, (ξ ω : Measure ℝ) {t} = 0 := by
  filter_upwards [hξ, ae_tendsto_abs_atTop_of_sq_integrable hU_meas hU_law hq_meas hq_law hq_sq,
    ae_all_iff.mpr (ae_ne_of_indep_unif hU_meas hU_law hq_meas hq_indep t)] with ω hξω hyω hne
  rw [hξω, matchingMeasure_toMeasure hyω, Measure.sum_apply _ (measurableSet_singleton t),
    show (fun j : ℤ ↦ (Measure.dirac ((j : ℝ) + U ω + q j ω)) {t}) = fun _ ↦ 0 by
      ext j; rw [Measure.dirac_apply' _ (measurableSet_singleton t),
        indicator_of_notMem (by simpa using hne j)], tsum_zero]

/-- Uniform number-variance bound on bounded half-open intervals $(u, v]$. -/
theorem variance_measureReal_Ioc_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} {q : ℤ → Ω → ℝ} {ξ : Ω → CountingMeasure ℝ} {K : ℝ}
    (hU_meas : Measurable U) (hU_law : P.map U = volume.restrict (Ico 0 1))
    (hq_meas : ∀ j : ℤ, Measurable (q j)) (hq_law : ∀ j : ℤ, P.map (q j) = P.map (q 0))
    (hq_indep : ∀ j : ℤ, IndepFun U (q j) P) (hq_sq : Integrable (fun ω ↦ (q 0 ω) ^ 2) P)
    (hq_bound : ∫ ω, (q 0 ω) ^ 2 ∂P ≤ K)
    (hmono : ∀ᵐ ω ∂P, StrictMono (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω))
    (hξ : ∀ᵐ ω ∂P, ξ ω = matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω)) (u v : ℝ) :
    variance (fun ω ↦ (ξ ω : Measure ℝ).real (Ioc u v)) P ≤ fluctuationBoundConst K := by
  rcases le_total v u with hvu | huv
  · simp only [Ioc_eq_empty (not_lt.mpr hvu), Measure.real, measure_empty, ENNReal.toReal_zero]
    change variance 0 P ≤ _; rw [variance_zero]; exact fluctuationBoundConst_nonneg K
  have hy_abs := ae_tendsto_abs_atTop_of_sq_integrable hU_meas hU_law hq_meas hq_law hq_sq
  have hfin (t : ℝ) := ae_finite_crossingSets hU_meas hU_law hq_meas hq_law hq_indep
    (integrable_of_sq_integrable (hq_meas 0) hq_sq) t
  obtain ⟨hRu, hLu⟩ := hfin u; obtain ⟨hRv, hLv⟩ := hfin v
  have hC (t : ℝ) := memLp_crossingCurrent_and_eLpNorm_le hU_meas hU_law hq_meas hq_law hq_indep
    hq_sq hq_bound hmono t
  obtain ⟨hCu, hCu_bd⟩ := hC u; obtain ⟨hCv, hCv_bd⟩ := hC v
  let Cu : Ω → ℝ := fun ω ↦ (crossingCurrent (U ω) (q · ω) u : ℝ)
  let Cv : Ω → ℝ := fun ω ↦ (crossingCurrent (U ω) (q · ω) v : ℝ)
  let L : Ω → ℝ := fun ω ↦ (latticeCountingMeasure (U ω) : Measure ℝ).real (Ioc u v)
  let Lc : Ω → ℝ := fun ω ↦ L ω - (v - u)
  let X : Ω → ℝ := fun ω ↦ (ξ ω : Measure ℝ).real (Ioc u v)
  have hL_stats := integral_and_variance_latticeCountingMeasure_Ioc hU_meas hU_law huv
  have hL_mem := (latticeCountingMeasure_Ioc_memLp (P := P) hU_meas huv).1
  have hLc_mem : MemLp Lc 2 P := hL_mem.sub (memLp_const _)
  have hX_ae : (fun ω ↦ X ω - (v - u)) =ᵐ[P] (Cu - Cv) + Lc := by
    filter_upwards [hξ, hy_abs, hRu, hLu, hRv, hLv] with ω hξω hyω h1 h2 h3 h4
    dsimp [X, Lc, L, Cu, Cv]; rw [hξω]; linarith [interval_current_identity huv hyω h1 h2 h3 h4]
  have hXc_mem : MemLp (fun ω ↦ X ω - (v - u)) 2 P := ((hCu.sub hCv).add hLc_mem).ae_eq hX_ae.symm
  have hsq_real (f : Ω → ℝ) (hf : MemLp f 2 P) : (eLpNorm f 2 P).toReal ^ 2 = ∫ ω, f ω ^ 2 ∂P :=
    (eLpNorm_two_toReal_sq hf).trans (by simp [Real.norm_eq_abs, sq_abs])
  have hL_toReal : (eLpNorm Lc 2 P).toReal ≤ 1 / 2 := (sq_le_sq₀ ENNReal.toReal_nonneg
    (by norm_num)).mp <| by
      rw [hsq_real Lc hLc_mem, show ∫ ω, Lc ω ^ 2 ∂P = variance L P from by
        rw [variance_eq_integral hL_mem.aemeasurable]; dsimp [Lc]; rw [hL_stats.1]]
      exact hL_stats.2.2.trans (by norm_num)
  have hnorm_le : (eLpNorm (fun ω ↦ X ω - (v - u)) 2 P).toReal ≤
      2 * Real.sqrt (2 * K + Real.sqrt K) + 1 / 2 := by
    rw [eLpNorm_congr_ae hX_ae]
    have hsub : (eLpNorm (Cu - Cv) 2 P).toReal ≤ 2 * Real.sqrt (2 * K + Real.sqrt K) := by
      rw [sub_eq_add_neg]
      exact (eLpNorm_add_toReal_le hCu hCv.neg).trans (by rw [eLpNorm_neg]; linarith)
    linarith [eLpNorm_add_toReal_le (hCu.sub hCv) hLc_mem, hL_toReal]
  rw [← variance_sub_const ((hXc_mem.add (memLp_const (v - u))).aestronglyMeasurable.congr
    (Eventually.of_forall fun _ ↦ by dsimp [X]; ring)) (v - u)]
  exact (variance_le_expectation_sq hXc_mem.aestronglyMeasurable).trans
    ((hsq_real _ hXc_mem).symm.trans_le (fluctuationBoundConst_def K ▸
      pow_le_pow_left₀ ENNReal.toReal_nonneg hnorm_le 2))

/-- Corollary: uniform number-variance bound
$\mathrm{Var}\,\xi(I) \le V(K)$ for every bounded order-connected interval
$I \subseteq \mathbb{R}$. -/
theorem variance_measureReal_le_of_ordConnected_of_isBounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → ℝ} {q : ℤ → Ω → ℝ}
    {ξ : Ω → CountingMeasure ℝ} {K : ℝ} (hU_meas : Measurable U)
    (hU_law : P.map U = volume.restrict (Ico 0 1)) (hq_meas : ∀ j : ℤ, Measurable (q j))
    (hq_law : ∀ j : ℤ, P.map (q j) = P.map (q 0)) (hq_indep : ∀ j : ℤ, IndepFun U (q j) P)
    (hq_sq : Integrable (fun ω ↦ (q 0 ω) ^ 2) P) (hq_bound : ∫ ω, (q 0 ω) ^ 2 ∂P ≤ K)
    (hmono : ∀ᵐ ω ∂P, StrictMono (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω))
    (hξ : ∀ᵐ ω ∂P, ξ ω = matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω))
    {I : Set ℝ} (hI_ord : I.OrdConnected) (hI_bdd : Bornology.IsBounded I) :
    variance (fun ω ↦ (ξ ω : Measure ℝ).real I) P ≤ fluctuationBoundConst K := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp only [Measure.real, measure_empty, ENNReal.toReal_zero]
    change variance 0 P ≤ _; rw [variance_zero]; exact fluctuationBoundConst_nonneg K
  let a := sInf I; let b := sSup I
  have hs := subset_Icc_csInf_csSup hI_bdd.bddBelow hI_bdd.bddAbove
  have hsub1 : I ⊆ Ioc a b ∪ {a} := fun _ hx ↦
    (hs hx).1.eq_or_lt.elim (fun e ↦ .inr e.symm) fun hlt ↦ .inl ⟨hlt, (hs hx).2⟩
  have hsub2 : Ioc a b ⊆ I ∪ {b} := fun _ hx ↦ hx.2.eq_or_lt.elim .inr fun hlt ↦ .inl (by
    obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt hne hx.1
    obtain ⟨v, hv, hxv⟩ := exists_lt_of_lt_csSup hne hlt; exact hI_ord.out hu hv ⟨hux.le, hxv.le⟩)
  rw [variance_congr (show (fun ω ↦ (ξ ω : Measure ℝ).real I) =ᵐ[P]
      fun ω ↦ (ξ ω : Measure ℝ).real (Ioc a b) from by
    have hae (t : ℝ) :=
      ae_measure_singleton_eq_zero hU_meas hU_law hq_meas hq_law hq_indep hq_sq hξ t
    filter_upwards [hae a, hae b] with ω ha hb
    have h1 := (measure_mono hsub1).trans ((measure_union_le _ _).trans_eq (by rw [ha, add_zero]))
    have h2 := (measure_mono hsub2).trans ((measure_union_le _ _).trans_eq (by rw [hb, add_zero]))
    simp [Measure.real, le_antisymm h1 h2])]
  exact variance_measureReal_Ioc_le hU_meas hU_law hq_meas hq_law hq_indep hq_sq hq_bound hmono
    hξ a b
theorem variance_measureReal_Ioo_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} {q : ℤ → Ω → ℝ} {ξ : Ω → CountingMeasure ℝ} {K : ℝ}
    (hU_meas : Measurable U) (hU_law : P.map U = volume.restrict (Ico 0 1))
    (hq_meas : ∀ j : ℤ, Measurable (q j)) (hq_law : ∀ j : ℤ, P.map (q j) = P.map (q 0))
    (hq_indep : ∀ j : ℤ, IndepFun U (q j) P) (hq_sq : Integrable (fun ω ↦ (q 0 ω) ^ 2) P)
    (hq_bound : ∫ ω, (q 0 ω) ^ 2 ∂P ≤ K)
    (hmono : ∀ᵐ ω ∂P, StrictMono (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω))
    (hξ : ∀ᵐ ω ∂P, ξ ω = matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω)) (u v : ℝ) :
    variance (fun ω ↦ (ξ ω : Measure ℝ).real (Ioo u v)) P ≤ fluctuationBoundConst K :=
  variance_measureReal_le_of_ordConnected_of_isBounded hU_meas hU_law hq_meas hq_law hq_indep
    hq_sq hq_bound hmono hξ ordConnected_Ioo (Metric.isBounded_Ioo u v)
theorem variance_measureReal_Ico_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} {q : ℤ → Ω → ℝ} {ξ : Ω → CountingMeasure ℝ} {K : ℝ}
    (hU_meas : Measurable U) (hU_law : P.map U = volume.restrict (Ico 0 1))
    (hq_meas : ∀ j : ℤ, Measurable (q j)) (hq_law : ∀ j : ℤ, P.map (q j) = P.map (q 0))
    (hq_indep : ∀ j : ℤ, IndepFun U (q j) P) (hq_sq : Integrable (fun ω ↦ (q 0 ω) ^ 2) P)
    (hq_bound : ∫ ω, (q 0 ω) ^ 2 ∂P ≤ K)
    (hmono : ∀ᵐ ω ∂P, StrictMono (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω))
    (hξ : ∀ᵐ ω ∂P, ξ ω = matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω)) (u v : ℝ) :
    variance (fun ω ↦ (ξ ω : Measure ℝ).real (Ico u v)) P ≤ fluctuationBoundConst K :=
  variance_measureReal_le_of_ordConnected_of_isBounded hU_meas hU_law hq_meas hq_law hq_indep
    hq_sq hq_bound hmono hξ ordConnected_Ico (Metric.isBounded_Ico u v)
theorem variance_measureReal_Icc_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} {q : ℤ → Ω → ℝ} {ξ : Ω → CountingMeasure ℝ} {K : ℝ}
    (hU_meas : Measurable U) (hU_law : P.map U = volume.restrict (Ico 0 1))
    (hq_meas : ∀ j : ℤ, Measurable (q j)) (hq_law : ∀ j : ℤ, P.map (q j) = P.map (q 0))
    (hq_indep : ∀ j : ℤ, IndepFun U (q j) P) (hq_sq : Integrable (fun ω ↦ (q 0 ω) ^ 2) P)
    (hq_bound : ∫ ω, (q 0 ω) ^ 2 ∂P ≤ K)
    (hmono : ∀ᵐ ω ∂P, StrictMono (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω))
    (hξ : ∀ᵐ ω ∂P, ξ ω = matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω)) (u v : ℝ) :
    variance (fun ω ↦ (ξ ω : Measure ℝ).real (Icc u v)) P ≤ fluctuationBoundConst K :=
  variance_measureReal_le_of_ordConnected_of_isBounded hU_meas hU_law hq_meas hq_law hq_indep
    hq_sq hq_bound hmono hξ ordConnected_Icc (Metric.isBounded_Icc u v)

/-! ### 4. Reciprocal-Lattice Fourier Average -/

/-- Reciprocal-lattice Fourier average
$A_n(\xi) = (2n)^{-1} \int_{[-n, n]} e^{2\pi i y}\,\mathrm{d}\xi(y)$. -/
noncomputable def fourierAvg (ξ : CountingMeasure ℝ) (n : ℕ) : ℂ :=
  (2 * (n : ℂ))⁻¹ * ∫ y in Icc (-(n : ℝ)) (n : ℝ),
    Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) ∂(ξ : Measure ℝ)
theorem fourierAvg_def (ξ : CountingMeasure ℝ) (n : ℕ) :
    fourierAvg ξ n = (2 * (n : ℂ))⁻¹ * ∫ y in Icc (-(n : ℝ)) (n : ℝ),
      Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) ∂(ξ : Measure ℝ) := by rfl

/-- Unit shift $T : \mathbb{R}^{\mathbb{Z}} \to \mathbb{R}^{\mathbb{Z}}$, $(Tf)_j = f_{j+1}$. -/
def pathShift : (ℤ → ℝ) ≃ᵐ (ℤ → ℝ) where
  toFun f j := f (j + 1); invFun f j := f (j - 1)
  left_inv f := by ext j; simp
  right_inv f := by ext j; simp
  measurable_toFun := Measurable.of_eval fun j ↦ measurable_pi_apply (j + 1)
  measurable_invFun := Measurable.of_eval fun j ↦ measurable_pi_apply (j - 1)
@[simp] theorem pathShift_apply (f : ℤ → ℝ) (j : ℤ) : pathShift f j = f (j + 1) := by rfl
@[simp] theorem pathShift_symm_apply (f : ℤ → ℝ) (j : ℤ) :
    pathShift.symm f j = f (j - 1) := by rfl
private lemma iterate_pathShift : ∀ (k : ℕ) (f : ℤ → ℝ) (j : ℤ),
    (pathShift^[k] f) j = f (j + k) ∧ (pathShift.symm^[k] f) j = f (j - k)
  | 0, _, _ => by simp
  | k + 1, f, j => by
    simp only [Function.iterate_succ_apply', pathShift_apply, pathShift_symm_apply]
    exact ⟨(iterate_pathShift k f _).1.trans (by congr 1; omega),
      (iterate_pathShift k f _).2.trans (by congr 1; omega)⟩

/-- Shift-invariant $\sigma$-field $\mathcal{I}_{\mathbb{Z}}$ on $\Omega$ pulled back along
$\omega \mapsto (q_j(\omega))_{j \in \mathbb{Z}}$. -/
@[instance_reducible]
def shiftInvariantSigma {Ω : Type*} (q : ℤ → Ω → ℝ) : MeasurableSpace Ω :=
  (MeasurableSpace.invariants (pathShift : (ℤ → ℝ) → (ℤ → ℝ))).comap fun ω j ↦ q j ω
theorem shiftInvariantSigma_def {Ω : Type*} (q : ℤ → Ω → ℝ) :
    shiftInvariantSigma q = (MeasurableSpace.invariants
      (pathShift : (ℤ → ℝ) → (ℤ → ℝ))).comap fun ω j ↦ q j ω := by rfl
theorem shiftInvariantSigma_le {Ω : Type*} [MeasurableSpace Ω] {q : ℤ → Ω → ℝ}
    (hq_meas : ∀ j : ℤ, Measurable (q j)) : shiftInvariantSigma q ≤ ‹MeasurableSpace Ω› :=
  (MeasurableSpace.comap_mono (MeasurableSpace.invariants_le _)).trans
    (Measurable.of_eval hq_meas).comap_le

/-- One-step path-space shift invariance implies identical one-dimensional marginals
$\mathbb{P} \circ q_j^{-1} = \mathbb{P} \circ q_0^{-1}$ for all $j \in \mathbb{Z}$. -/
theorem marginal_eq_of_shift_invariant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℤ → Ω → ℝ} (hq_meas : ∀ j : ℤ, Measurable (q j))
    (hq_shift : P.map (fun ω j ↦ q (j + 1) ω) = P.map (fun ω j ↦ q j ω)) :
    ∀ j : ℤ, P.map (q j) = P.map (q 0) := by
  let Q : Ω → (ℤ → ℝ) := fun ω j ↦ q j ω; have hQ : Measurable Q := Measurable.of_eval hq_meas
  have hT : MeasurePreserving pathShift (P.map Q) (P.map Q) :=
    ⟨pathShift.measurable, (Measure.map_map pathShift.measurable hQ).trans hq_shift⟩
  have step (T : (ℤ → ℝ) ≃ᵐ (ℤ → ℝ)) (hTp : MeasurePreserving T (P.map Q) (P.map Q)) (m : ℤ)
      (k : ℕ) (hk : ∀ f, (T^[k] f) 0 = f m) : P.map (q m) = P.map (q 0) := by
    have h : (P.map Q).map (fun f : ℤ → ℝ ↦ f m) = (P.map Q).map (fun f : ℤ → ℝ ↦ f 0) := by
      conv_rhs => rw [← (hTp.iterate k).map_eq, Measure.map_map (measurable_pi_apply 0)
        (T.measurable.iterate k)]
      exact congrArg (Measure.map · (P.map Q)) (funext fun f ↦ (hk f).symm)
    simpa only [Measure.map_map (measurable_pi_apply _) hQ, Function.comp_def] using h
  intro m; rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · exact step pathShift hT _ k fun f ↦ by simp [(iterate_pathShift k f 0).1]
  · exact step pathShift.symm hT.symm _ k fun f ↦ by simp [(iterate_pathShift k f 0).2]

private noncomputable abbrev unitPhase (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)
private lemma unitPhase_eq (x : ℝ) :
    unitPhase x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
  dsimp [unitPhase]; congr 1; push_cast; ring
private lemma norm_unitPhase (x : ℝ) : ‖unitPhase x‖ = 1 :=
  unitPhase_eq x ▸ Complex.norm_exp_ofReal_mul_I _
private lemma measurable_unitPhase {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) : Measurable fun x ↦ unitPhase (f x) :=
  Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hf))
private lemma setIntegral_matchingMeasure_eq_sum_complex {y : ℤ → ℝ}
    (hy : Tendsto (fun j ↦ |y j|) cofinite atTop) {B : Set ℝ} (hBm : MeasurableSet B)
    (hBb : Bornology.IsBounded B) (f : ℝ → ℂ) :
    ∫ r in B, f r ∂(matchingMeasure y : Measure ℝ) = ∑ j ∈ labelCutoffFinset y B, f (y j) := by
  classical
  have hf := finite_labelSet_of_tendsto_abs hy hBb
  have hm {j} (hj : j ∉ labelCutoffFinset y B) : y j ∉ B := mt (mem_labelCutoffFinset hf).mpr hj
  rw [matchingMeasure_toMeasure hy, Measure.restrict_sum _ hBm, integral_sum_measure
    (integrable_sum_measure (fun _ ↦ (integrable_dirac eNorm_lt_top).restrict)
      (summable_of_ne_finset_zero (s := labelCutoffFinset y B) fun _ hj ↦ by simp [hm hj])),
    tsum_eq_sum (s := labelCutoffFinset y B) fun _ hj ↦ by simp [hm hj]]
  exact Finset.sum_congr rfl fun _ hj ↦ (setIntegral_dirac f _ B).trans
    (ite_eq_left_iff.mpr fun h ↦ absurd ((mem_labelCutoffFinset hf).mp hj) h)
private lemma sum_Ico_neg_eq_birkhoff : ∀ (g : ℤ → ℂ) (n : ℕ), ∑ j ∈ Finset.Ico (-(n : ℤ)) n,
    g j = (∑ k ∈ Finset.range n, g k) + (∑ k ∈ Finset.range n, g (-k)) + (g (-n) - g 0)
  | _, 0 => by simp
  | g, n + 1 => by
    rw [show Finset.Ico (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) = insert (n : ℤ) (insert
      (-((n + 1 : ℕ) : ℤ)) (Finset.Ico (-(n : ℤ)) n)) by ext; simp; omega,
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      sum_Ico_neg_eq_birkhoff g n, Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast; ring
private noncomputable abbrev phaseAvg (T : (ℤ → ℝ) ≃ᵐ (ℤ → ℝ)) (n : ℕ) (q : ℤ → ℝ) : ℂ :=
  birkhoffAverage ℝ T (fun f ↦ unitPhase (f 0)) n q
private noncomputable def fourierBirkhoffMid (U : ℝ) (q : ℤ → ℝ) (n : ℕ) : ℂ :=
  unitPhase U * ((2⁻¹ : ℂ) * phaseAvg pathShift n q + (2⁻¹ : ℂ) * phaseAvg pathShift.symm n q)
private lemma measurable_birkhoffPhase {Ω : Type*} [MeasurableSpace Ω] {q : ℤ → Ω → ℝ}
    (hq : ∀ j : ℤ, Measurable (q j)) (n : ℕ) (T : (ℤ → ℝ) ≃ᵐ (ℤ → ℝ)) :
    Measurable fun ω ↦ phaseAvg T n (q · ω) := by
  simp only [phaseAvg, birkhoffAverage, birkhoffSum]
  exact (Finset.measurable_sum _ fun k _ ↦ (measurable_unitPhase (measurable_pi_apply 0)).comp
    ((T.measurable.iterate k).comp (Measurable.of_eval hq))).const_smul ((n : ℝ)⁻¹)
private lemma tendsto_birkhoff_pathShift_condExp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℤ → Ω → ℝ} (hq : ∀ j : ℤ, Measurable (q j))
    (T : (ℤ → ℝ) ≃ᵐ (ℤ → ℝ)) (hT : MeasurePreserving T (P.map fun ω j ↦ q j ω)
      (P.map fun ω j ↦ q j ω)) (hinv : MeasurableSpace.invariants (T : (ℤ → ℝ) → (ℤ → ℝ)) =
      MeasurableSpace.invariants (pathShift : (ℤ → ℝ) → (ℤ → ℝ))) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ phaseAvg T n (q · ω) -
      P[(fun ω ↦ unitPhase (q 0 ω)) | shiftInvariantSigma q] ω) 2 P) atTop (𝓝 0) := by
  let Q : Ω → (ℤ → ℝ) := fun ω j ↦ q j ω; let φ : (ℤ → ℝ) → ℂ := fun f ↦ unitPhase (f 0)
  have hQ : Measurable Q := Measurable.of_eval hq
  have hφ : Measurable φ := measurable_unitPhase (measurable_pi_apply 0)
  have hφm : MemLp φ 2 (P.map Q) :=
    MemLp.of_bound hφ.aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦ (norm_unitPhase _).le)
  have hmp : MeasurePreserving Q P (P.map Q) := ⟨hQ, rfl⟩
  have hce : (P.map Q)[φ | MeasurableSpace.invariants pathShift] ∘ Q =ᵐ[P]
      P[(fun ω ↦ unitPhase (q 0 ω)) | shiftInvariantSigma q] :=
    ae_eq_condExp_of_forall_setIntegral_eq (shiftInvariantSigma_le hq)
      ((hφm.comp_measurePreserving hmp).integrable one_le_two)
      (fun _ _ _ ↦ (hmp.integrable_comp_of_integrable integrable_condExp).integrableOn)
      (fun _ ⟨t, hti, hst⟩ _ ↦ by
        have ht := MeasurableSpace.invariants_le _ _ hti; subst hst; dsimp only [Function.comp]
        rw [← setIntegral_map ht integrable_condExp.aestronglyMeasurable hQ.aemeasurable,
          setIntegral_condExp (MeasurableSpace.invariants_le _) (hφm.integrable one_le_two) hti,
          ← setIntegral_map ht hφ.aestronglyMeasurable hQ.aemeasurable])
      (stronglyMeasurable_condExp.comp_measurable (Measurable.of_comap_le le_rfl)
        ).aestronglyMeasurable
  refine (hT.tendsto_eLpNorm_bochner_birkhoffAverage_sub_condExp (by norm_num)
    ENNReal.ofNat_ne_top hφm).congr fun n ↦ ?_
  rw [hinv, ← eLpNorm_comp_measurePreserving ((measurable_birkhoffPhase measurable_pi_apply n
    T).aestronglyMeasurable.sub (stronglyMeasurable_condExp.mono
    (MeasurableSpace.invariants_le _)).aestronglyMeasurable) hmp]
  exact eLpNorm_congr_ae (hce.mono fun _ hω ↦ by dsimp [phaseAvg, φ] at hω ⊢; rw [hω])
/-- $L^2$ ergodic convergence of the reciprocal-lattice Fourier average. -/
theorem tendsto_eLpNorm_fourierAvg_sub_condExp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} {q : ℤ → Ω → ℝ} {ξ : Ω → CountingMeasure ℝ}
    (hU_meas : Measurable U) (hU_law : P.map U = volume.restrict (Ico 0 1))
    (hq_meas : ∀ j : ℤ, Measurable (q j))
    (hq_shift : P.map (fun ω j ↦ q (j + 1) ω) = P.map (fun ω j ↦ q j ω))
    (hq_indep : ∀ j : ℤ, IndepFun U (q j) P) (hq_sq : Integrable (fun ω ↦ (q 0 ω) ^ 2) P)
    (hmono : ∀ᵐ ω ∂P, StrictMono (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω))
    (hξ : ∀ᵐ ω ∂P, ξ ω = matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω)) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ fourierAvg (ξ ω) n -
        Complex.exp (2 * Real.pi * Complex.I * (U ω : ℂ)) *
          P[(fun ω ↦ Complex.exp (2 * Real.pi * Complex.I * (q 0 ω : ℂ))) |
            shiftInvariantSigma q] ω) 2 P) atTop (𝓝 0) := by
  have hq_law := marginal_eq_of_shift_invariant hq_meas hq_shift
  let Z : Ω → ℂ := fun ω ↦ unitPhase (q 0 ω); let C₀ := P[Z | shiftInvariantSigma q]
  let C (t : ℝ) (ω : Ω) : ℝ := (crossingCurrent (U ω) (q · ω) t : ℝ)
  have hT_mp : MeasurePreserving pathShift (P.map fun ω j ↦ q j ω) (P.map fun ω j ↦ q j ω) :=
    ⟨pathShift.measurable, (Measure.map_map pathShift.measurable
      (Measurable.of_eval hq_meas)).trans hq_shift⟩
  have hinv : MeasurableSpace.invariants (pathShift.symm : (ℤ → ℝ) → (ℤ → ℝ)) =
      MeasurableSpace.invariants (pathShift : (ℤ → ℝ) → (ℤ → ℝ)) := MeasurableSpace.ext fun _ ↦
    by simp only [MeasurableSpace.measurableSet_invariants]; exact and_congr_right fun _ ↦
      ⟨fun h ↦ by ext x; simpa using (Set.ext_iff.mp h (pathShift x)).symm,
      fun h ↦ by ext x; simpa using (Set.ext_iff.mp h (pathShift.symm x)).symm⟩
  have hdisc : Tendsto (fun n ↦ eLpNorm (fun ω ↦ fourierAvg (ξ ω) n -
      fourierBirkhoffMid (U ω) (q · ω) n) 2 P) atTop (𝓝 0) := by
    have hq_int := integrable_of_sq_integrable (hq_meas 0) hq_sq
    have hy := ae_tendsto_abs_atTop_of_sq_integrable hU_meas hU_law hq_meas hq_law hq_sq
    set c := Real.sqrt (2 * (∫ ω, (q 0 ω) ^ 2 ∂P) + Real.sqrt (∫ ω, (q 0 ω) ^ 2 ∂P))
    have hCn (t : ℝ) : eLpNorm (fun ω ↦ |C t ω|) 2 P ≤ ENNReal.ofReal c := by
      obtain ⟨hm', hbd⟩ := memLp_crossingCurrent_and_eLpNorm_le hU_meas hU_law hq_meas hq_law
        hq_indep hq_sq le_rfl hmono t
      rw [show (fun ω ↦ |C t ω|) = fun ω ↦ ‖C t ω‖ from funext fun _ ↦ (Real.norm_eq_abs _).symm,
        eLpNorm_norm _ hm'.aestronglyMeasurable, ← ENNReal.ofReal_toReal hm'.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal hbd
    have hAm (n : ℕ) : AEStronglyMeasurable (fun ω ↦ fourierAvg (ξ ω) n) P :=
      (show Measurable fun ω ↦ (2 * (n : ℂ))⁻¹ * ∑' j : ℤ, (Icc (-(n : ℝ)) n).indicator
          unitPhase ((j : ℝ) + U ω + q j ω) from (Measurable.tsum fun j ↦ ((measurable_unitPhase
            measurable_id).indicator measurableSet_Icc).comp ((measurable_const.add hU_meas).add
            (hq_meas j))).const_mul _).aestronglyMeasurable.congr <|
        (hξ.and hy).mono fun ω ⟨hξω, hyω⟩ ↦ by
          have hf := finite_labelSet_of_tendsto_abs hyω (Metric.isBounded_Icc (-(n : ℝ)) n)
          dsimp only; rw [fourierAvg_def, hξω, setIntegral_matchingMeasure_eq_sum_complex hyω
            measurableSet_Icc (Metric.isBounded_Icc _ _), tsum_eq_sum (s := labelCutoffFinset _ _)
            fun _ hj ↦ indicator_of_notMem (mt (mem_labelCutoffFinset hf).mpr hj) _]
          exact congrArg _ (Finset.sum_congr rfl fun _ hj ↦
            indicator_of_mem ((mem_labelCutoffFinset hf).mp hj) _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa only [Function.comp_def, zero_mul, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (c + 1)))
      (Eventually.of_forall fun _ ↦ bot_le) ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hle : ∀ᵐ ω ∂P, ‖fourierAvg (ξ ω) n - fourierBirkhoffMid (U ω) (q · ω) n‖ ≤
        (2 * (n : ℝ))⁻¹ * (|C (-n) ω| + |C n ω| + 2) := by
      have hfC (t : ℝ) :=
        ae_finite_crossingSets hU_meas hU_law hq_meas hq_law hq_indep hq_int t
      obtain ⟨hRn, hLn⟩ := hfC (-n); obtain ⟨hRm, hLm⟩ := hfC n
      filter_upwards [hξ, ae_mem_Ioo_of_map_eq_volume_Ico hU_meas hU_law, hy, hmono,
        ae_all_iff.mpr (ae_ne_of_indep_unif hU_meas hU_law hq_meas hq_indep (-n)),
        hRn, hLn, hRm, hLm] with ω hξω hUω hyω hmω hneω h1 h2 h3 h4
      classical
      let y : ℤ → ℝ := fun j ↦ (j : ℝ) + U ω + q j ω; let S₂ := Finset.Ico (-(n : ℤ)) n
      let S₁ := labelCutoffFinset y (Icc (-(n : ℝ)) n)
      have hf := finite_labelSet_of_tendsto_abs hyω (Metric.isBounded_Icc (-(n : ℝ)) n)
      have hsymm : (S₁ \ S₂) ∪ (S₂ \ S₁) ⊆
          crossingFinset (U ω) (q · ω) (-n) ∪ crossingFinset (U ω) (q · ω) n := fun j hj ↦ by
        simp only [S₁, S₂, y, Finset.mem_union, Finset.mem_sdiff,
          mem_crossingFinset (h1.union h2), mem_crossingFinset (h3.union h4), mem_union,
          mem_rightCrossingSet, mem_leftCrossingSet, mem_labelCutoffFinset hf, mem_Icc,
          Finset.mem_Ico, not_and_or, not_le, not_lt] at hj ⊢
        rcases hj with ⟨⟨a, b⟩, d | d⟩ | ⟨⟨a, b⟩, d | d⟩
        · have : (j : ℝ) + 1 ≤ -n := by exact_mod_cast (by omega : j + 1 ≤ -n)
          exact .inl (.inl ⟨by linarith [hUω.2], lt_of_le_of_ne a (hneω j).symm⟩)
        · exact .inr (.inr ⟨b, by linarith [hUω.1, show (n : ℝ) ≤ j from by exact_mod_cast d]⟩)
        · exact .inl (.inr ⟨d.le,
            by linarith [hUω.1, show -(n : ℝ) ≤ j from by exact_mod_cast a]⟩)
        · have : (j : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : j + 1 ≤ n)
          exact .inr (.inl ⟨by linarith [hUω.2], d⟩)
      have hsum : ∑ j ∈ S₂, unitPhase (y j) = unitPhase (U ω) * ∑ j ∈ S₂, unitPhase (q j ω) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [unitPhase, y]
        rw [← one_mul (Complex.exp _ * _), ← Complex.exp_int_mul_two_pi_mul_I j,
          ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      have hdiff : fourierAvg (ξ ω) n - fourierBirkhoffMid (U ω) (q · ω) n = (2 * (n : ℂ))⁻¹ *
          ((∑ j ∈ S₁ \ S₂, unitPhase (y j) - ∑ j ∈ S₂ \ S₁, unitPhase (y j)) +
            unitPhase (U ω) * (unitPhase (q (-n) ω) - unitPhase (q 0 ω))) := by
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hξω, fourierAvg_def, setIntegral_matchingMeasure_eq_sum_complex hyω measurableSet_Icc
          (Metric.isBounded_Icc _ _), Finset.sum_sdiff_sub_sum_sdiff]
        simp only [fourierBirkhoffMid, S₂, hsum, sum_Ico_neg_eq_birkhoff, phaseAvg,
          birkhoffAverage, birkhoffSum, Complex.real_smul, Complex.ofReal_inv,
          Complex.ofReal_natCast, (iterate_pathShift _ (q · ω) 0).1,
          (iterate_pathShift _ (q · ω) 0).2, zero_add, zero_sub, S₁, y]
        field_simp [hn0]; ring
      have hb (T : Finset ℤ) : ‖∑ j ∈ T, unitPhase (y j)‖ ≤ T.card :=
        (norm_sum_le _ _).trans (by simp [norm_unitPhase])
      have hcard : ((S₁ \ S₂).card + (S₂ \ S₁).card : ℝ) ≤ |C (-n) ω| + |C n ω| := by
        rw [← Nat.cast_add, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ a b ↦
          (Finset.mem_sdiff.mp b).2 (Finset.mem_sdiff.mp a).1)]
        simpa [C, (crossingFinset_eq_Icc hmω h1 h2).1, (crossingFinset_eq_Icc hmω h3 h4).1]
          using (Nat.cast_le (α := ℝ)).mpr
            ((Finset.card_le_card hsymm).trans (Finset.card_union_le _ _))
      rw [hdiff, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans ((add_le_add (hb _) (hb _)).trans hcard)) ?_)) (by positivity)
      rw [norm_mul, norm_unitPhase, one_mul]
      exact (norm_sub_le _ _).trans (by rw [norm_unitPhase, norm_unitPhase]; norm_num)
    have h2 : eLpNorm (fun _ : Ω ↦ (2 : ℝ)) 2 P ≤ ENNReal.ofReal 2 := (eLpNorm_le_of_ae_bound
      (C := 2) aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by norm_num)).trans_eq
      (by simp)
    refine ((eLpNorm_mono_ae_real (p := 2) ((hAm n).sub ((measurable_unitPhase hU_meas).mul
      (((measurable_birkhoffPhase hq_meas n pathShift).const_mul _).add ((measurable_birkhoffPhase
        hq_meas n pathShift.symm).const_mul _))).aestronglyMeasurable) hle).trans_eq
      (eLpNorm_const_smul (2 * (n : ℝ))⁻¹ _ 2 P)).trans ?_
    rw [Real.eNorm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((eLpNorm_add_le one_le_two).trans (add_le_add
      ((eLpNorm_add_le one_le_two).trans (add_le_add (hCn _) (hCn _))) h2)) bot_le).trans_eq ?_
    rw [← two_mul, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  have hm (n : ℕ) (T : (ℤ → ℝ) ≃ᵐ (ℤ → ℝ)) : eLpNorm (fun ω ↦ (2⁻¹ : ℂ) * unitPhase (U ω) *
      (phaseAvg T n (q · ω) - C₀ ω)) 2 P ≤ eLpNorm (fun ω ↦ phaseAvg T n (q · ω) - C₀ ω) 2 P :=
    eLpNorm_mono (((measurable_const.mul (measurable_unitPhase hU_meas)).aestronglyMeasurable).mul
      ((measurable_birkhoffPhase hq_meas n T).aestronglyMeasurable.sub
        (stronglyMeasurable_condExp.mono (shiftInvariantSigma_le hq_meas)).aestronglyMeasurable))
      fun ω ↦ by
        rw [norm_mul, norm_mul, norm_unitPhase, norm_inv, Complex.norm_ofNat, mul_one]
        linarith [norm_nonneg (phaseAvg T n (q · ω) - C₀ ω)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
    simpa [C₀, Z] using hdisc.add ((tendsto_birkhoff_pathShift_condExp hq_meas pathShift hT_mp rfl
      ).add (tendsto_birkhoff_pathShift_condExp hq_meas pathShift.symm hT_mp.symm hinv)))
    (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun n ↦ ?_)
  rw [show (fun ω ↦ fourierAvg (ξ ω) n - unitPhase (U ω) * C₀ ω) =
      (fun ω ↦ fourierAvg (ξ ω) n - fourierBirkhoffMid (U ω) (q · ω) n) +
      ((fun ω ↦ (2⁻¹ : ℂ) * unitPhase (U ω) * (phaseAvg pathShift n (q · ω) - C₀ ω)) +
      (fun ω ↦ (2⁻¹ : ℂ) * unitPhase (U ω) * (phaseAvg pathShift.symm n (q · ω) - C₀ ω))) from by
    ext; dsimp [fourierBirkhoffMid]; ring]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl
    ((eLpNorm_add_le one_le_two).trans (add_le_add (hm n pathShift) (hm n pathShift.symm))))

/-- Convergence of $\mathbb{E}|A_n|^2$ and conditional-Jensen lower bound: $\lim_{n \to \infty}
\mathbb{E}|A_n|^2 \ge (1 - 2\pi^2 K)_+^2$. -/
theorem tendsto_integral_norm_sq_fourierAvg_and_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → ℝ} {q : ℤ → Ω → ℝ}
    {ξ : Ω → CountingMeasure ℝ} {K : ℝ} (hU_meas : Measurable U)
    (hU_law : P.map U = volume.restrict (Ico 0 1)) (hq_meas : ∀ j : ℤ, Measurable (q j))
    (hq_shift : P.map (fun ω j ↦ q (j + 1) ω) = P.map (fun ω j ↦ q j ω))
    (hq_indep : ∀ j : ℤ, IndepFun U (q j) P) (hq_sq : Integrable (fun ω ↦ (q 0 ω) ^ 2) P)
    (hq_bound : ∫ ω, (q 0 ω) ^ 2 ∂P ≤ K)
    (hmono : ∀ᵐ ω ∂P, StrictMono (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω))
    (hξ : ∀ᵐ ω ∂P, ξ ω = matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω)) :
    Tendsto (fun n ↦ ∫ ω, ‖fourierAvg (ξ ω) n‖ ^ 2 ∂P) atTop
        (𝓝 (∫ ω, ‖P[(fun ω ↦ Complex.exp (2 * Real.pi * Complex.I * (q 0 ω : ℂ))) |
          shiftInvariantSigma q] ω‖ ^ 2 ∂P)) ∧
      (max 0 (1 - 2 * Real.pi ^ 2 * K)) ^ 2 ≤
        ∫ ω, ‖P[(fun ω ↦ Complex.exp (2 * Real.pi * Complex.I * (q 0 ω : ℂ))) |
          shiftInvariantSigma q] ω‖ ^ 2 ∂P := by
  let Z : Ω → ℂ := fun ω ↦ unitPhase (q 0 ω); let C₀ : Ω → ℂ := P[Z | shiftInvariantSigma q]
  let W : Ω → ℂ := fun ω ↦ unitPhase (U ω) * C₀ ω
  have hZ_mem : MemLp Z 2 P := MemLp.of_bound
    (measurable_unitPhase (hq_meas 0)).aestronglyMeasurable 1
    (Eventually.of_forall fun _ ↦ (norm_unitPhase _).le)
  have hC_mem : MemLp C₀ 2 P := hZ_mem.condExp one_le_two
  have hW_mem : MemLp W 2 P := hC_mem.of_le ((measurable_unitPhase hU_meas
    ).aestronglyMeasurable.mul hC_mem.aestronglyMeasurable) (Eventually.of_forall fun _ ↦ by
    dsimp [W]; rw [norm_mul, norm_unitPhase, one_mul])
  have hconv := tendsto_eLpNorm_fourierAvg_sub_condExp hU_meas hU_law hq_meas hq_shift hq_indep
    hq_sq hmono hξ
  have hev : ∀ᶠ n in atTop, MemLp (fun ω ↦ fourierAvg (ξ ω) n) 2 P := (hconv.eventually
    (gt_mem_nhds ENNReal.zero_lt_top)).mono fun n (hlt : MemLp (fun ω ↦ fourierAvg (ξ ω) n -
    W ω) 2 P) ↦ (hW_mem.add hlt).ae_eq (Eventually.of_forall fun _ ↦ by dsimp; ring)
  have htri (a b : Ω → ℂ) (ha : MemLp a 2 P) (hb : MemLp b 2 P) : (eLpNorm a 2 P).toReal -
      (eLpNorm b 2 P).toReal ≤ (eLpNorm (a - b) 2 P).toReal := sub_le_iff_le_add'.mpr
    ((congrArg (fun x ↦ (eLpNorm x 2 P).toReal) (by ext; simp : a = b + (a - b))).trans_le
      (eLpNorm_add_toReal_le hb (ha.sub hb)))
  have hnorm_conv : Tendsto (fun n ↦ (eLpNorm (fun ω ↦ fourierAvg (ξ ω) n) 2 P).toReal)
      atTop (𝓝 (eLpNorm W 2 P).toReal) := tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [W, C₀, Z, Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (hev.mono fun n hn ↦ by
        rw [Real.norm_eq_abs, abs_sub_le_iff]; exact ⟨htri _ _ hn hW_mem, (htri _ _ hW_mem
          hn).trans_eq (by rw [show W - (fun ω ↦ fourierAvg (ξ ω) n) =
            -(fun ω ↦ fourierAvg (ξ ω) n - W ω) from by ext; simp, eLpNorm_neg])⟩))
  have hlim_int : Tendsto (fun n ↦ ∫ ω, ‖fourierAvg (ξ ω) n‖ ^ 2 ∂P) atTop
      (𝓝 (∫ ω, ‖C₀ ω‖ ^ 2 ∂P)) := by
    rw [← integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp [W]; rw [norm_mul,
      norm_unitPhase, one_mul] : (fun ω ↦ ‖W ω‖ ^ 2) =ᵐ[P] fun ω ↦ ‖C₀ ω‖ ^ 2),
      ← eLpNorm_two_toReal_sq hW_mem]
    exact (hnorm_conv.pow 2).congr' (hev.mono fun _ hn ↦ eLpNorm_two_toReal_sq hn)
  have hvar := variance_nonneg (fun ω ↦ ‖C₀ ω‖) P
  rw [variance_eq_sub hC_mem.norm, show (fun ω ↦ ‖C₀ ω‖) ^ 2 = fun ω ↦ ‖C₀ ω‖ ^ 2 from rfl]
    at hvar
  have hint := integral_mono (f := fun ω ↦ 1 - 2 * Real.pi ^ 2 * (q 0 ω) ^ 2)
    ((integrable_const (1 : ℝ)).sub (hq_sq.const_mul (2 * Real.pi ^ 2)))
    (hZ_mem.integrable one_le_two).re fun ω ↦ by
    dsimp [Z]; rw [unitPhase_eq, Complex.exp_ofReal_mul_I_re]
    exact Real.one_sub_sq_div_two_le_cos.trans_eq' (by ring)
  rw [integral_sub (integrable_const 1) (hq_sq.const_mul _), integral_const_mul, integral_const,
    smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul] at hint
  have hcos_bd : 1 - 2 * Real.pi ^ 2 * K ≤ (∫ ω, C₀ ω ∂P).re := by
    rw [integral_condExp (shiftInvariantSigma_le hq_meas), show (∫ ω, Z ω ∂P).re =
      RCLike.re (∫ ω, Z ω ∂P) from rfl, ← integral_re (hZ_mem.integrable one_le_two)]
    linarith [mul_le_mul_of_nonneg_left hq_bound (by positivity : 0 ≤ 2 * Real.pi ^ 2)]
  exact ⟨hlim_int, (pow_le_pow_left₀ (le_max_left _ _) (max_le (integral_nonneg fun _ ↦
    norm_nonneg _) (hcos_bd.trans ((Complex.re_le_norm _).trans (norm_integral_le_integral_norm
    C₀)))) 2).trans (by linarith)⟩

/-- Strict positivity of $\lim_{n \to \infty} \mathbb{E}|A_n|^2$ whenever $2 \pi^2 K < 1$. -/
theorem pos_limit_integral_norm_sq_fourierAvg_of_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → ℝ} {q : ℤ → Ω → ℝ}
    {ξ : Ω → CountingMeasure ℝ} {K : ℝ} (hU_meas : Measurable U)
    (hU_law : P.map U = volume.restrict (Ico 0 1)) (hq_meas : ∀ j : ℤ, Measurable (q j))
    (hq_shift : P.map (fun ω j ↦ q (j + 1) ω) = P.map (fun ω j ↦ q j ω))
    (hq_indep : ∀ j : ℤ, IndepFun U (q j) P) (hq_sq : Integrable (fun ω ↦ (q 0 ω) ^ 2) P)
    (hq_bound : ∫ ω, (q 0 ω) ^ 2 ∂P ≤ K)
    (hmono : ∀ᵐ ω ∂P, StrictMono (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω))
    (hξ : ∀ᵐ ω ∂P, ξ ω = matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω))
    (hK : 2 * Real.pi ^ 2 * K < 1) :
    0 < ∫ ω, ‖P[(fun ω ↦ Complex.exp (2 * Real.pi * Complex.I * (q 0 ω : ℂ))) |
      shiftInvariantSigma q] ω‖ ^ 2 ∂P :=
  (sq_pos_of_pos (lt_max_of_lt_right (by linarith))).trans_le
    (tendsto_integral_norm_sq_fourierAvg_and_bound hU_meas hU_law hq_meas hq_shift
      hq_indep hq_sq hq_bound hmono hξ).2

end Papers.arxiv_2609_28503
