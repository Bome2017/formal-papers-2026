module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximiliano Vazquez, "Default-Distance
   Entropy and Metric Dimension in Finite Geometries", arXiv:2608.27788,
   https://arxiv.org/abs/2608.27788. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DualPolarGraph
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import PaperLib.LinearAlgebra.Projectivization.ClassicalPolarSpace
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2608_27788.EntropyCodes

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic

/-!
# Dual Polar Graphs: Opposition Probability and Entropy Lower Bound

This module formalizes the opposition-probability calculation, default-distance entropy estimate,
and asymptotic lower bound on the metric dimension of finite classical dual polar graphs
$\Gamma(q, d, e)$ from Maximiliano Vazquez, *Default-Distance Entropy and Metric Dimension in
Finite Geometries* (`arXiv:2608.27788`), under standard Lean axioms:

1. **Dual polar exponent and pencil-count parameters**: `dualPolarExpA`, `dualPolarAlpha`, and
   `dualPolarPencilCount`, together with arithmetic identities and coefficient-ratio bounds.
2. **Admissible prime-power order carrier and canonical realization**: `AdmissiblePolarOrder`,
   `admissiblePolarOrder_atTop_neBot`, `tendsto_coe_admissiblePolarOrder_atTop`,
   `canonicalPolarField`, `dualPolarMetricDim`, and `dualPolarMetricDim_eq_metricDim`.
3. **Opposition and non-opposition probabilities**: `dualPolarOppProb`, `dualPolarNonOppProb`,
   exact uniform-measure identities `prob_opp_dualPolarGraph` and `prob_nonOpp_dualPolarGraph`,
   and the explicit asymptotic error bound `abs_dualPolarNonOppProb_sub_rpow_le` giving
   `dualPolarNonOppProb q d e / q ^ (-e) → 1`.
4. **Distance entropy lower bound and main theorem**:
   `shannonEntropyBaseTwo_dist_dualPolarGraph_pos`,
   `shannonEntropyBaseTwo_dist_dualPolarGraph_le`, `logb_card_polarGenerator_eq`,
   `logb_card_polarGenerator_ge`, `thm_dual_lower_uniform`, and `thm_dual_lower`.
5. **Non-vacuity witnesses**: exact verification on $W(3, \mathbb{F}_2)$ (`ZMod 2`, `d = 2`).

## Source correspondence

* `default_distance.tex`:
  *  parameters: `dualPolarExpA`, `dualPolarAlpha`,
    `dualPolarPencilCount`, `dualPolarPencilCount_one`, `dualPolarPencilCount_ratio_le`.
  * : `dualPolarOppProb`, `prob_opp_dualPolarGraph`,
    `prob_nonOpp_dualPolarGraph`.
  * : `abs_dualPolarNonOppProb_sub_rpow_le`,
    `tendsto_dualPolarNonOppProb_div_rpow`.
  * : `thm_dual_lower_uniform`, `thm_dual_lower`.
-/

public section

namespace Papers.arxiv_2608_27788

open scoped BigOperators
open MeasureTheory ProbabilityTheory Projectivization

/-! ### 1. Dual Polar Parameters -/

section Parameters

/-- Leading exponent `A = d * e + d.choose 2` controlling `N_d = Θ_{d, e}(q ^ A)`. -/
noncomputable def dualPolarExpA (d : ℕ) (e : ℝ) : ℝ := (d : ℝ) * e + (d.choose 2 : ℝ)

/-- Definitional expansion of `dualPolarExpA`. -/
theorem dualPolarExpA_def :
    dualPolarExpA = fun (d : ℕ) (e : ℝ) ↦ (d : ℝ) * e + (d.choose 2 : ℝ) := by rfl

/-- Applied evaluation of `dualPolarExpA`. -/
@[simp] theorem dualPolarExpA_apply (d : ℕ) (e : ℝ) :
    dualPolarExpA d e = (d : ℝ) * e + (d.choose 2 : ℝ) := by rfl

/-- Positivity of `dualPolarExpA d e` for `1 ≤ d` and `0 < e`. -/
theorem dualPolarExpA_pos {d : ℕ} (hd : 1 ≤ d) {e : ℝ} (he : 0 < e) :
    0 < dualPolarExpA d e := by
  have hde : 0 < (d : ℝ) * e := mul_pos (by exact_mod_cast (by omega : 0 < d)) he
  have hch : 0 ≤ (d.choose 2 : ℝ) := Nat.cast_nonneg _; rw [dualPolarExpA_apply]; linarith

/-- Sum identity `∑ j ∈ Finset.range d, (e + j) = dualPolarExpA d e`. -/
theorem sum_range_add_eq_dualPolarExpA (d : ℕ) (e : ℝ) :
    ∑ j ∈ Finset.range d, (e + (j : ℝ)) = dualPolarExpA d e := by
  have hsum : (∑ j ∈ Finset.range d, (j : ℝ)) = (d.choose 2 : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (Finset.sum_range_id d).trans (Nat.choose_two_right d).symm
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum,
    dualPolarExpA_apply]

/-- Bad-panel exponent `α = min 1 e`. -/
noncomputable def dualPolarAlpha (e : ℝ) : ℝ := min 1 e

/-- Definitional expansion of `dualPolarAlpha`. -/
theorem dualPolarAlpha_def : dualPolarAlpha = fun e : ℝ ↦ min 1 e := by rfl

/-- Applied evaluation of `dualPolarAlpha`. -/
@[simp] theorem dualPolarAlpha_apply (e : ℝ) : dualPolarAlpha e = min 1 e := by rfl

/-- Positivity of `dualPolarAlpha e` when `0 < e`. -/
theorem dualPolarAlpha_pos {e : ℝ} (he : 0 < e) : 0 < dualPolarAlpha e := lt_min one_pos he

/-- Upper bound `dualPolarAlpha e ≤ 1`. -/
theorem dualPolarAlpha_le_one (e : ℝ) : dualPolarAlpha e ≤ 1 := min_le_left 1 e

/-- Upper bound `dualPolarAlpha e ≤ e`. -/
theorem dualPolarAlpha_le_self (e : ℝ) : dualPolarAlpha e ≤ e := min_le_right 1 e

/-- Number of random panel pencils `k_{d, e} = ⌊2 * A / α⌋₊ + 1`. -/
noncomputable def dualPolarPencilCount (d : ℕ) (e : ℝ) : ℕ :=
  ⌊2 * dualPolarExpA d e / dualPolarAlpha e⌋₊ + 1

/-- Definitional expansion of `dualPolarPencilCount`. -/
theorem dualPolarPencilCount_def :
    dualPolarPencilCount = fun (d : ℕ) (e : ℝ) ↦
      ⌊2 * dualPolarExpA d e / dualPolarAlpha e⌋₊ + 1 := by rfl

/-- Applied evaluation of `dualPolarPencilCount`. -/
@[simp] theorem dualPolarPencilCount_apply (d : ℕ) (e : ℝ) :
    dualPolarPencilCount d e = ⌊2 * dualPolarExpA d e / dualPolarAlpha e⌋₊ + 1 := by rfl

/-- Strict inequality `2 * A < k_{d, e} * α` ensuring `k_{d, e} * α > 2 * A`. -/
theorem two_mul_dualPolarExpA_lt_mul_dualPolarAlpha (d : ℕ) {e : ℝ} (he : 0 < e) :
    2 * dualPolarExpA d e < (dualPolarPencilCount d e : ℝ) * dualPolarAlpha e := by
  have hlt := Nat.lt_floor_add_one (2 * dualPolarExpA d e / dualPolarAlpha e)
  rw [← Nat.cast_add_one] at hlt; exact (div_lt_iff₀ (dualPolarAlpha_pos he)).mp hlt

/-- Exact pencil count `k_{d, 1} = d ^ 2 + d + 1` in the `e = 1` case. -/
theorem dualPolarPencilCount_one (d : ℕ) : dualPolarPencilCount d 1 = d ^ 2 + d + 1 := by
  have hnat : 2 * (d + d.choose 2) = d ^ 2 + d := by
    rw [Nat.choose_two_right]
    have hmul := Nat.mul_div_cancel' (show 2 ∣ d * (d - 1) from by
      rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m * (d - 1), by rw [hm]; ring⟩
      · exact ⟨d * m, by rw [hm, Nat.add_sub_cancel]; ring⟩)
    have hd1 : d * (d - 1) + d = d ^ 2 := by
      cases d with | zero => simp | succ k => simp [sq]; ring
    omega
  have hreal : 2 * dualPolarExpA d 1 / dualPolarAlpha 1 = ((d ^ 2 + d : ℕ) : ℝ) := by
    rw [dualPolarExpA_apply, dualPolarAlpha_apply, mul_one, min_self, div_one]
    exact_mod_cast hnat
  rw [dualPolarPencilCount_apply, hreal, Nat.floor_natCast]

/-- Ratio bound `k_{d, e} / (A / e) ≤ 2 * e / min 1 e + e / A` for `1 ≤ d` and `0 < e`. -/
theorem dualPolarPencilCount_ratio_le {d : ℕ} (hd : 1 ≤ d) {e : ℝ} (he : 0 < e) :
    (dualPolarPencilCount d e : ℝ) / (dualPolarExpA d e / e) ≤
      2 * e / dualPolarAlpha e + e / dualPolarExpA d e := by
  have hA := dualPolarExpA_pos hd he; have hα := dualPolarAlpha_pos he
  have hfl : (⌊2 * dualPolarExpA d e / dualPolarAlpha e⌋₊ : ℝ) ≤
      2 * dualPolarExpA d e / dualPolarAlpha e := Nat.floor_le (by positivity)
  have hle : (dualPolarPencilCount d e : ℝ) ≤ 2 * dualPolarExpA d e / dualPolarAlpha e + 1 := by
    rw [dualPolarPencilCount_apply, Nat.cast_add, Nat.cast_one]; linarith
  refine (div_le_div_of_nonneg_right hle (div_pos hA he).le).trans_eq ?_
  have hAne := hA.ne'; have hαne := hα.ne'; have hene := he.ne'; field_simp

end Parameters

/-! ### 2. Admissible Prime-Power Orders and Canonical Realization -/

section AdmissibleOrders

/-- Type of prime-power orders admissible for classical polar type `t`. -/
abbrev AdmissiblePolarOrder (t : ClassicalPolarType) : Type := {q : ℕ // t.IsAdmissibleOrder q}

/-- Definitional expansion of `AdmissiblePolarOrder`. -/
theorem admissiblePolarOrder_def (t : ClassicalPolarType) :
    AdmissiblePolarOrder t = {q : ℕ // t.IsAdmissibleOrder q} := rfl

/-- Every admissible polar order satisfies `2 ≤ q.1`. -/
theorem two_le_coe_admissiblePolarOrder {t : ClassicalPolarType} (q : AdmissiblePolarOrder t) :
    2 ≤ q.1 := q.2.1.two_le

/-- For every `m : ℕ` and every polar type `t`, `4 ^ (m + 1)` is an admissible polar order. -/
theorem four_pow_succ_isAdmissibleOrder (t : ClassicalPolarType) (m : ℕ) :
    t.IsAdmissibleOrder (4 ^ (m + 1)) := by
  refine ⟨?_, fun _ ↦ ⟨2 ^ (m + 1), by
    rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num⟩⟩
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, isPrimePow_pow_iff (by omega)]
  exact Nat.prime_two.isPrimePow

private lemma lt_four_pow_succ (n : ℕ) : n < 4 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih => have h1 : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by decide); rw [pow_succ]; omega

/-- `Filter.atTop : Filter (AdmissiblePolarOrder t)` is nontrivial (`NeBot`) for every
classical polar type `t`. -/
theorem admissiblePolarOrder_atTop_neBot (t : ClassicalPolarType) :
    (Filter.atTop : Filter (AdmissiblePolarOrder t)).NeBot := by
  refine Filter.atTop_neBot_iff.mpr ⟨⟨⟨4, four_pow_succ_isAdmissibleOrder t 0⟩⟩, ⟨fun a b ↦ ?_⟩⟩
  let m : ℕ := max a.1 b.1
  exact ⟨⟨4 ^ (m + 1), four_pow_succ_isAdmissibleOrder t m⟩,
    le_trans (le_max_left _ _) (lt_four_pow_succ m).le,
    le_trans (le_max_right _ _) (lt_four_pow_succ m).le⟩

/-- The underlying natural-number order diverges to `Filter.atTop`. -/
theorem tendsto_val_admissiblePolarOrder_atTop (t : ClassicalPolarType) :
    Filter.Tendsto (fun q : AdmissiblePolarOrder t ↦ q.1) Filter.atTop Filter.atTop := by
  let _ : Nonempty (AdmissiblePolarOrder t) := ⟨⟨4, four_pow_succ_isAdmissibleOrder t 0⟩⟩
  rw [Filter.tendsto_atTop_atTop]; intro b
  exact ⟨⟨4 ^ (b + 1), four_pow_succ_isAdmissibleOrder t b⟩,
    fun q hq ↦ (lt_four_pow_succ b).le.trans hq⟩

/-- The real-cast field order `(q.1 : ℝ)` tends to `Filter.atTop` along
`Filter.atTop : Filter (AdmissiblePolarOrder t)`. -/
theorem tendsto_coe_admissiblePolarOrder_atTop (t : ClassicalPolarType) :
    Filter.Tendsto (fun q : AdmissiblePolarOrder t ↦ (q.1 : ℝ)) Filter.atTop Filter.atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_val_admissiblePolarOrder_atTop t)

/-- Canonical finite field of cardinality `q.1` realized via `GaloisField`. -/
noncomputable def canonicalPolarField (t : ClassicalPolarType) (q : AdmissiblePolarOrder t) :
    Type :=
  @GaloisField q.1.minFac ⟨Nat.minFac_prime q.2.1.ne_one⟩ (q.1.factorization q.1.minFac)

/-- Canonical `Field` instance on `canonicalPolarField t q`. -/
noncomputable instance instFieldCanonicalPolarField (t : ClassicalPolarType)
    (q : AdmissiblePolarOrder t) : Field (canonicalPolarField t q) := by
  let _ : Fact q.1.minFac.Prime := ⟨Nat.minFac_prime q.2.1.ne_one⟩
  exact inferInstanceAs (Field (GaloisField q.1.minFac (q.1.factorization q.1.minFac)))

/-- Canonical `Fintype` instance on `canonicalPolarField t q`. -/
noncomputable instance instFintypeCanonicalPolarField (t : ClassicalPolarType)
    (q : AdmissiblePolarOrder t) : Fintype (canonicalPolarField t q) := by
  let _ : Fact q.1.minFac.Prime := ⟨Nat.minFac_prime q.2.1.ne_one⟩
  let _ : Finite (canonicalPolarField t q) :=
    inferInstanceAs (Finite (GaloisField q.1.minFac (q.1.factorization q.1.minFac)))
  exact Fintype.ofFinite _

/-- The canonical finite field `canonicalPolarField t q` has cardinality `q.1`. -/
theorem card_canonicalPolarField (t : ClassicalPolarType) (q : AdmissiblePolarOrder t) :
    Fintype.card (canonicalPolarField t q) = q.1 := by
  let _ : Fact q.1.minFac.Prime := ⟨Nat.minFac_prime q.2.1.ne_one⟩
  have hk_ne : q.1.factorization q.1.minFac ≠ 0 := fun hk0 ↦ by
    have hpow := q.2.1.minFac_pow_factorization_eq
    rw [hk0, pow_zero] at hpow; exact q.2.1.ne_one hpow.symm
  rw [← Nat.card_eq_fintype_card]
  exact (GaloisField.card q.1.minFac _ hk_ne).trans q.2.1.minFac_pow_factorization_eq

/-- `canonicalPolarField t q` satisfies `t.AdmissibleField`. -/
theorem admissibleField_canonicalPolarField (t : ClassicalPolarType)
    (q : AdmissiblePolarOrder t) : t.AdmissibleField (canonicalPolarField t q) :=
  fun ht ↦ by rw [card_canonicalPolarField]; exact q.2.2 ht

/-- Canonical metric dimension `μ(Γ(q, d, e))` of the dual polar graph. -/
noncomputable def dualPolarMetricDim (t : ClassicalPolarType) (d : ℕ)
    (q : AdmissiblePolarOrder t) : ℕ :=
  (SimpleGraph.dualPolarGraph (admissibleField_canonicalPolarField t q) d).metricDim

/-- Definitional expansion of `dualPolarMetricDim`. -/
theorem dualPolarMetricDim_def (t : ClassicalPolarType) (d : ℕ) (q : AdmissiblePolarOrder t) :
    dualPolarMetricDim t d q =
      (SimpleGraph.dualPolarGraph (admissibleField_canonicalPolarField t q) d).metricDim := by
  rfl

/-- Realization bridge for `dualPolarMetricDim`: exhibits a finite field `F` of cardinality `q.1`
with `ht : t.AdmissibleField F` whose dual polar graph metric dimension equals
`dualPolarMetricDim t d q`. -/
theorem dualPolarMetricDim_eq_metricDim (t : ClassicalPolarType) (d : ℕ)
    (q : AdmissiblePolarOrder t) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (ht : t.AdmissibleField F),
      Fintype.card F = q.1 ∧
        dualPolarMetricDim t d q = (SimpleGraph.dualPolarGraph ht d).metricDim :=
  ⟨canonicalPolarField t q, inferInstance, inferInstance, admissibleField_canonicalPolarField t q,
    card_canonicalPolarField t q, rfl⟩

end AdmissibleOrders

/-! ### 3. Opposition and Non-Opposition Probabilities -/

section OppositionProbability

/-- Opposition probability `∏ j ∈ Finset.range d, (1 + q ^ (-(e + j)))⁻¹` for two generators in
a dual polar graph of rank `d` and parameter `e` over order `q`. -/
noncomputable def dualPolarOppProb (q : ℝ) (d : ℕ) (e : ℝ) : ℝ :=
  ∏ j ∈ Finset.range d, (1 + q ^ (-(e + (j : ℝ))))⁻¹

/-- Definitional expansion of `dualPolarOppProb`. -/
theorem dualPolarOppProb_def :
    dualPolarOppProb = fun (q : ℝ) (d : ℕ) (e : ℝ) ↦
      ∏ j ∈ Finset.range d, (1 + q ^ (-(e + (j : ℝ))))⁻¹ := by rfl

/-- Applied evaluation of `dualPolarOppProb`. -/
@[simp] theorem dualPolarOppProb_apply (q : ℝ) (d : ℕ) (e : ℝ) :
    dualPolarOppProb q d e = ∏ j ∈ Finset.range d, (1 + q ^ (-(e + (j : ℝ))))⁻¹ := by rfl

/-- At rank `0`, `dualPolarOppProb q 0 e = 1`. -/
theorem dualPolarOppProb_zero (q e : ℝ) : dualPolarOppProb q 0 e = 1 := by
  simp [dualPolarOppProb_apply]

/-- Positivity of `dualPolarOppProb q d e` for `0 ≤ q`. -/
theorem dualPolarOppProb_pos {q : ℝ} (hq : 0 ≤ q) (d : ℕ) (e : ℝ) :
    0 < dualPolarOppProb q d e := by
  rw [dualPolarOppProb_apply]
  refine Finset.prod_pos fun j _ ↦ inv_pos.mpr ?_
  have := Real.rpow_nonneg hq (-(e + (j : ℝ)))
  linarith

/-- Upper bound `dualPolarOppProb q d e ≤ 1` for `0 ≤ q`. -/
theorem dualPolarOppProb_le_one {q : ℝ} (hq : 0 ≤ q) (d : ℕ) (e : ℝ) :
    dualPolarOppProb q d e ≤ 1 := by
  rw [dualPolarOppProb_apply]
  refine Finset.prod_le_one₀ (fun j _ ↦ ?_) fun j _ ↦ ?_
  · have := Real.rpow_nonneg hq (-(e + (j : ℝ))); positivity
  · have := Real.rpow_nonneg hq (-(e + (j : ℝ))); exact inv_le_one_of_one_le₀ (by linarith)

/-- Non-opposition probability `ε_q = 1 - dualPolarOppProb q d e`. -/
noncomputable def dualPolarNonOppProb (q : ℝ) (d : ℕ) (e : ℝ) : ℝ :=
  1 - dualPolarOppProb q d e

/-- Definitional expansion of `dualPolarNonOppProb`. -/
theorem dualPolarNonOppProb_def :
    dualPolarNonOppProb = fun (q : ℝ) (d : ℕ) (e : ℝ) ↦ 1 - dualPolarOppProb q d e := by rfl

/-- Applied evaluation of `dualPolarNonOppProb`. -/
@[simp] theorem dualPolarNonOppProb_apply (q : ℝ) (d : ℕ) (e : ℝ) :
    dualPolarNonOppProb q d e = 1 - dualPolarOppProb q d e := by rfl

/-- Nonnegativity of `dualPolarNonOppProb q d e` for `0 ≤ q`. -/
theorem dualPolarNonOppProb_nonneg {q : ℝ} (hq : 0 ≤ q) (d : ℕ) (e : ℝ) :
    0 ≤ dualPolarNonOppProb q d e := sub_nonneg.mpr (dualPolarOppProb_le_one hq d e)

/-- Strict positivity of `dualPolarNonOppProb q d e` for `0 < q` and `1 ≤ d`. -/
theorem dualPolarNonOppProb_pos {q : ℝ} (hq : 0 < q) {d : ℕ} (hd : 1 ≤ d) (e : ℝ) :
    0 < dualPolarNonOppProb q d e := by
  rw [dualPolarNonOppProb_apply, sub_pos, dualPolarOppProb_apply]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [Finset.prod_range_succ']
  have hnn : ∀ k : ℕ, 0 ≤ (1 + q ^ (-(e + (k : ℝ))))⁻¹ := fun k ↦
    inv_nonneg.mpr (by have := Real.rpow_nonneg hq.le (-(e + (k : ℝ))); linarith)
  have h0_lt : (1 + q ^ (-(e + ((0 : ℕ) : ℝ))))⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by have := Real.rpow_pos_of_pos hq (-(e + ((0 : ℕ) : ℝ))); linarith)
  have hrest_le : ∏ j ∈ Finset.range m, (1 + q ^ (-(e + ((j + 1 : ℕ) : ℝ))))⁻¹ ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ hnn _) fun j _ ↦ inv_le_one_of_one_le₀
      (by have := Real.rpow_nonneg hq.le (-(e + ((j + 1 : ℕ) : ℝ))); linarith)
  exact (mul_le_mul_of_nonneg_right hrest_le (hnn 0)).trans_lt (by simpa using h0_lt)

private lemma dist_dualPolarGraph_eq_iff_inf_eq_bot {F : Type*} [Field F] [Fintype F]
    {t : ClassicalPolarType} (ht : t.AdmissibleField F) {d : ℕ}
    (U X : SimpleGraph.PolarGenerator ht d) :
    (SimpleGraph.dualPolarGraph ht d).dist U X = d ↔ X.1 ⊓ U.1 = ⊥ := by
  have hle : Module.finrank F ↥(U.1 ⊓ X.1) ≤ d :=
    (Submodule.finrank_mono (inf_le_left : U.1 ⊓ X.1 ≤ U.1)).trans_eq (U.finrank_eq ht)
  rw [SimpleGraph.dist_dualPolarGraph, show d - Module.finrank F ↥(U.1 ⊓ X.1) = d ↔
    Module.finrank F ↥(U.1 ⊓ X.1) = 0 by omega, Submodule.finrank_eq_zero, inf_comm]

private lemma card_polarGenerator_real_eq {F : Type*} [Field F] [Fintype F]
    {t : ClassicalPolarType} (ht : t.AdmissibleField F) (d : ℕ) :
    (Fintype.card (SimpleGraph.PolarGenerator ht d) : ℝ) =
      ∏ j ∈ Finset.range d, ((Fintype.card F : ℝ) ^ (t.paramE + (j : ℝ)) + 1) := by
  rw [SimpleGraph.natCard_polarGenerator ht d, SimpleGraph.dualPolarResidueCount_def,
    Nat.cast_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow,
    ClassicalPolarType.natCast_qPowE_eq_rpow_paramE ht, ← Real.rpow_natCast _ j,
    ← Real.rpow_add hqpos]

private lemma card_opposite_generators_real_eq {F : Type*} [Field F] [Fintype F]
    {t : ClassicalPolarType} (ht : t.AdmissibleField F) {d : ℕ}
    (U : SimpleGraph.PolarGenerator ht d)
    [DecidablePred fun W : SimpleGraph.PolarGenerator ht d ↦
      (SimpleGraph.dualPolarGraph ht d).dist U W = d] :
    ((Finset.univ.filter fun W : SimpleGraph.PolarGenerator ht d ↦
        (SimpleGraph.dualPolarGraph ht d).dist U W = d).card : ℝ) =
      ∏ j ∈ Finset.range d, (Fintype.card F : ℝ) ^ (t.paramE + (j : ℝ)) := by
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [SimpleGraph.card_opposite_generators ht U, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    ClassicalPolarType.natCast_qPowE_eq_rpow_paramE ht]
  have hpow_prod : ∀ n : ℕ, (Fintype.card F : ℝ) ^ (∑ j ∈ Finset.range n, j) =
      ∏ j ∈ Finset.range n, (Fintype.card F : ℝ) ^ (j : ℝ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, pow_add, Finset.prod_range_succ, ih,
        Real.rpow_natCast]
  have hprod : ∏ j ∈ Finset.range d, (Fintype.card F : ℝ) ^ (t.paramE + (j : ℝ)) =
      ∏ j ∈ Finset.range d,
        ((Fintype.card F : ℝ) ^ t.paramE * (Fintype.card F : ℝ) ^ (j : ℝ)) :=
    Finset.prod_congr rfl fun j _ ↦ Real.rpow_add hqpos _ _
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← hpow_prod d,
    (Finset.sum_range_id d).trans (Nat.choose_two_right d).symm]

/-- Exact distance-form opposition probability under the uniform measure on `PolarGenerator ht d`:
`P(dist U X = d) = dualPolarOppProb |F| d t.paramE`. -/
theorem prob_dist_eq_diam_dualPolarGraph {F : Type*} [Field F] [Fintype F]
    {t : ClassicalPolarType} (ht : t.AdmissibleField F) {d : ℕ}
    [MeasurableSpace (SimpleGraph.PolarGenerator ht d)]
    [DiscreteMeasurableSpace (SimpleGraph.PolarGenerator ht d)]
    (U : SimpleGraph.PolarGenerator ht d) :
    (@uniformMeasure (SimpleGraph.PolarGenerator ht d) _ ⟨U⟩ _).real
        {X : SimpleGraph.PolarGenerator ht d | (SimpleGraph.dualPolarGraph ht d).dist U X = d} =
      dualPolarOppProb (Fintype.card F) d t.paramE := by
  classical
  let _ : Nonempty (SimpleGraph.PolarGenerator ht d) := ⟨U⟩
  let s : Set (SimpleGraph.PolarGenerator ht d) :=
    {X | (SimpleGraph.dualPolarGraph ht d).dist U X = d}
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [uniformMeasure_real_set, show Finset.univ.filter (· ∈ s) =
      Finset.univ.filter fun W : SimpleGraph.PolarGenerator ht d ↦
        (SimpleGraph.dualPolarGraph ht d).dist U W = d by ext W; simp [s],
    card_opposite_generators_real_eq ht U, card_polarGenerator_real_eq ht d,
    ← Finset.prod_div_distrib, dualPolarOppProb_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hne := (Real.rpow_pos_of_pos hqpos (t.paramE + (j : ℝ))).ne'
  rw [Real.rpow_neg hqpos.le]; field_simp

/-- Exact intersection-form opposition probability under the uniform measure on
`PolarGenerator ht d`: `P(X ⊓ U = ⊥) = dualPolarOppProb |F| d t.paramE`. -/
theorem prob_opp_dualPolarGraph {F : Type*} [Field F] [Fintype F]
    {t : ClassicalPolarType} (ht : t.AdmissibleField F) {d : ℕ}
    [MeasurableSpace (SimpleGraph.PolarGenerator ht d)]
    [DiscreteMeasurableSpace (SimpleGraph.PolarGenerator ht d)]
    (U : SimpleGraph.PolarGenerator ht d) :
    (@uniformMeasure (SimpleGraph.PolarGenerator ht d) _ ⟨U⟩ _).real
        {X : SimpleGraph.PolarGenerator ht d | X.1 ⊓ U.1 = ⊥} =
      dualPolarOppProb (Fintype.card F) d t.paramE := by
  have hev : {X : SimpleGraph.PolarGenerator ht d | X.1 ⊓ U.1 = ⊥} =
      {X : SimpleGraph.PolarGenerator ht d | (SimpleGraph.dualPolarGraph ht d).dist U X = d} :=
    Set.ext fun X ↦ (dist_dualPolarGraph_eq_iff_inf_eq_bot ht U X).symm
  rw [hev]; exact prob_dist_eq_diam_dualPolarGraph ht U

/-- Exact distance-form non-opposition probability under the uniform measure on
`PolarGenerator ht d`: `P(dist U X ≠ d) = dualPolarNonOppProb |F| d t.paramE`. -/
theorem prob_nonOpp_dualPolarGraph {F : Type*} [Field F] [Fintype F]
    {t : ClassicalPolarType} (ht : t.AdmissibleField F) {d : ℕ}
    [MeasurableSpace (SimpleGraph.PolarGenerator ht d)]
    [DiscreteMeasurableSpace (SimpleGraph.PolarGenerator ht d)]
    (U : SimpleGraph.PolarGenerator ht d) :
    (@uniformMeasure (SimpleGraph.PolarGenerator ht d) _ ⟨U⟩ _).real
        {X : SimpleGraph.PolarGenerator ht d | (SimpleGraph.dualPolarGraph ht d).dist U X ≠ d} =
      dualPolarNonOppProb (Fintype.card F) d t.paramE := by
  let _ : Nonempty (SimpleGraph.PolarGenerator ht d) := ⟨U⟩
  let s : Set (SimpleGraph.PolarGenerator ht d) :=
    {X | (SimpleGraph.dualPolarGraph ht d).dist U X = d}
  change (uniformMeasure (SimpleGraph.PolarGenerator ht d)).real sᶜ =
    dualPolarNonOppProb (Fintype.card F) d t.paramE
  rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ,
    prob_dist_eq_diam_dualPolarGraph ht U, dualPolarNonOppProb_apply]

/-- Exact intersection-form non-opposition probability under the uniform measure on
`PolarGenerator ht d`: `P(X ⊓ U ≠ ⊥) = dualPolarNonOppProb |F| d t.paramE`. -/
theorem prob_nonOpp_inf_dualPolarGraph {F : Type*} [Field F] [Fintype F]
    {t : ClassicalPolarType} (ht : t.AdmissibleField F) {d : ℕ}
    [MeasurableSpace (SimpleGraph.PolarGenerator ht d)]
    [DiscreteMeasurableSpace (SimpleGraph.PolarGenerator ht d)]
    (U : SimpleGraph.PolarGenerator ht d) :
    (@uniformMeasure (SimpleGraph.PolarGenerator ht d) _ ⟨U⟩ _).real
        {X : SimpleGraph.PolarGenerator ht d | X.1 ⊓ U.1 ≠ ⊥} =
      dualPolarNonOppProb (Fintype.card F) d t.paramE := by
  have hev : {X : SimpleGraph.PolarGenerator ht d | X.1 ⊓ U.1 ≠ ⊥} =
      {X : SimpleGraph.PolarGenerator ht d | (SimpleGraph.dualPolarGraph ht d).dist U X ≠ d} :=
    Set.ext fun X ↦ not_congr (dist_dualPolarGraph_eq_iff_inf_eq_bot ht U X).symm
  rw [hev]; exact prob_nonOpp_dualPolarGraph ht U

private lemma one_sub_prod_range_le_sum {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) :
    ∀ n : ℕ, 1 - ∏ j ∈ Finset.range n, a j ≤ ∑ j ∈ Finset.range n, (1 - a j)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have ih := one_sub_prod_range_le_sum ha n
    have hP1 : ∏ j ∈ Finset.range n, a j ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ ↦ (ha j).1) fun j _ ↦ (ha j).2
    have hmul : (∏ j ∈ Finset.range n, a j) * (1 - a n) ≤ 1 - a n := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hP1 (sub_nonneg.mpr (ha n).2)
    linarith

/-- Explicit asymptotic error estimate for non-opposition probability: for `q ≥ 2`, `d ≥ 1`, and
`e > 0`, `|dualPolarNonOppProb q d e - q ^ (-e)| ≤ d * (q ^ (-e - 1) + q ^ (-2 * e))`. -/
theorem abs_dualPolarNonOppProb_sub_rpow_le {q : ℝ} (hq : 2 ≤ q) {d : ℕ} (hd : 1 ≤ d)
    {e : ℝ} (_he : 0 < e) :
    |dualPolarNonOppProb q d e - q ^ (-e)| ≤
      (d : ℝ) * (q ^ (-e - 1) + q ^ (-2 * e)) := by
  have hq1 : 1 ≤ q := by linarith
  have hqpos : 0 < q := by linarith
  let x : ℕ → ℝ := fun j ↦ q ^ (-(e + (j : ℝ)))
  have hx_pos : ∀ j, 0 < x j := fun j ↦ Real.rpow_pos_of_pos hqpos _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let P0 : ℝ := (1 + x 0)⁻¹
  let Prest : ℝ := ∏ j ∈ Finset.range m, (1 + x (j + 1))⁻¹
  have hinv_nn : ∀ j, 0 ≤ (1 + x j)⁻¹ := fun j ↦ by have := hx_pos j; positivity
  have hinv_le : ∀ j, (1 + x j)⁻¹ ≤ 1 := fun j ↦
    inv_le_one_of_one_le₀ (by have := hx_pos j; linarith)
  have hPrest_le : Prest ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ hinv_nn (j + 1)) fun j _ ↦ hinv_le (j + 1)
  have hx0_eq : x 0 = q ^ (-e) := by simp [x]
  have hdecomp : dualPolarNonOppProb q (m + 1) e - q ^ (-e) =
      ((1 - P0) - x 0) + P0 * (1 - Prest) := by
    rw [dualPolarNonOppProb_apply, dualPolarOppProb_apply, Finset.prod_range_succ', ← hx0_eq]
    ring
  have hpart1 : |(1 - P0) - x 0| ≤ q ^ (-2 * e) := by
    have h1x_pos : 0 < 1 + x 0 := by have := hx_pos 0; linarith
    have h1x_ne : 1 + x 0 ≠ 0 := h1x_pos.ne'
    have heq : (1 - P0) - x 0 = -(x 0 * x 0) / (1 + x 0) := by
      dsimp only [P0]; field_simp; ring
    rw [heq, abs_div, abs_neg, abs_of_nonneg (mul_nonneg (hx_pos 0).le (hx_pos 0).le),
      abs_of_pos h1x_pos, show x 0 * x 0 = q ^ (-2 * e) by
        rw [hx0_eq, ← Real.rpow_add hqpos]; ring_nf]
    exact div_le_self (Real.rpow_nonneg hqpos.le _) (by have := hx_pos 0; linarith)
  have hpart2 : |P0 * (1 - Prest)| ≤ (m : ℝ) * q ^ (-e - 1) := by
    rw [abs_of_nonneg (mul_nonneg (hinv_nn 0) (sub_nonneg.mpr hPrest_le))]
    have hP0_mul : P0 * (1 - Prest) ≤ 1 - Prest := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right (hinv_le 0) (sub_nonneg.mpr hPrest_le)
    have hsum : 1 - Prest ≤ ∑ j ∈ Finset.range m, (1 - (1 + x (j + 1))⁻¹) :=
      one_sub_prod_range_le_sum (fun j ↦ ⟨hinv_nn (j + 1), hinv_le (j + 1)⟩) m
    have hterm : ∑ j ∈ Finset.range m, (1 - (1 + x (j + 1))⁻¹) ≤ (m : ℝ) * q ^ (-e - 1) := by
      calc ∑ j ∈ Finset.range m, (1 - (1 + x (j + 1))⁻¹)
          ≤ ∑ _j ∈ Finset.range m, q ^ (-e - 1) := Finset.sum_le_sum fun j _ ↦ by
            have h1xj : 1 ≤ 1 + x (j + 1) := by have := hx_pos (j + 1); linarith
            have hne : 1 + x (j + 1) ≠ 0 := by linarith
            have hsub : 1 - (1 + x (j + 1))⁻¹ = x (j + 1) / (1 + x (j + 1)) := by
              field_simp; ring
            have hx_le : x (j + 1) ≤ q ^ (-e - 1) := by
              have hexp : -(e + ((j + 1 : ℕ) : ℝ)) = (-e - 1) + (-(j : ℝ)) := by
                push_cast; ring
              have hj_le : q ^ (-(j : ℝ)) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos hq1 (by simp)
              rw [show x (j + 1) = q ^ (-e - 1) * q ^ (-(j : ℝ)) by
                simp only [x]; rw [hexp, Real.rpow_add hqpos]]
              simpa [mul_one] using
                mul_le_mul_of_nonneg_left hj_le (Real.rpow_nonneg hqpos.le _)
            exact hsub ▸ (div_le_self (hx_pos (j + 1)).le h1xj).trans hx_le
        _ = (m : ℝ) * q ^ (-e - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact hP0_mul.trans (hsum.trans hterm)
  have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
  have h1_le : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
  calc |dualPolarNonOppProb q (m + 1) e - q ^ (-e)|
      ≤ |(1 - P0) - x 0| + |P0 * (1 - Prest)| := hdecomp ▸ abs_add_le _ _
    _ ≤ q ^ (-2 * e) + (m : ℝ) * q ^ (-e - 1) := add_le_add hpart1 hpart2
    _ ≤ ((m + 1 : ℕ) : ℝ) * q ^ (-2 * e) + ((m + 1 : ℕ) : ℝ) * q ^ (-e - 1) :=
        add_le_add (by simpa using mul_le_mul_of_nonneg_right h1_le (Real.rpow_nonneg hqpos.le _))
          (mul_le_mul_of_nonneg_right hm_le (Real.rpow_nonneg hqpos.le _))
    _ = ((m + 1 : ℕ) : ℝ) * (q ^ (-e - 1) + q ^ (-2 * e)) := by ring

/-- Limit `dualPolarNonOppProb q d e / q ^ (-e) → 1` as `q → ∞` (`1 ≤ d`, `0 < e`). -/
theorem tendsto_dualPolarNonOppProb_div_rpow {d : ℕ} (hd : 1 ≤ d) {e : ℝ} (he : 0 < e) :
    Filter.Tendsto (fun q : ℝ ↦ dualPolarNonOppProb q d e / q ^ (-e)) Filter.atTop (nhds 1) := by
  have herr_bound : ∀ᶠ q : ℝ in Filter.atTop,
      ‖dualPolarNonOppProb q d e / q ^ (-e) - 1‖ ≤ (d : ℝ) * (q⁻¹ + q ^ (-e)) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with q hq
    have hqpos : 0 < q := by linarith
    have hqepos : 0 < q ^ (-e) := Real.rpow_pos_of_pos hqpos _
    have hqene : q ^ (-e) ≠ 0 := hqepos.ne'
    have hsub : dualPolarNonOppProb q d e / q ^ (-e) - 1 =
        (dualPolarNonOppProb q d e - q ^ (-e)) / q ^ (-e) := by field_simp
    rw [Real.norm_eq_abs, hsub, abs_div, abs_of_pos hqepos]
    have h1 : q ^ (-e - 1) / q ^ (-e) = q⁻¹ := by
      rw [show (-e - 1 : ℝ) = -e + (-1 : ℝ) by ring, Real.rpow_add hqpos, Real.rpow_neg_one,
        mul_div_cancel_left₀ _ hqene]
    have h2 : q ^ (-2 * e) / q ^ (-e) = q ^ (-e) := by
      rw [show (-2 * e : ℝ) = -e + -e by ring, Real.rpow_add hqpos, mul_div_cancel_left₀ _ hqene]
    refine (div_le_div_of_nonneg_right (abs_dualPolarNonOppProb_sub_rpow_le hq hd he)
      hqepos.le).trans_eq ?_
    rw [mul_div_assoc, add_div, h1, h2]
  have hlim0 : Filter.Tendsto (fun q : ℝ ↦ (d : ℝ) * (q⁻¹ + q ^ (-e))) Filter.atTop (nhds 0) := by
    simpa only [add_zero, mul_zero] using (tendsto_const_nhds (x := (d : ℝ))).mul
      (tendsto_inv_atTop_zero.add (tendsto_rpow_neg_atTop he))
  have hsub0 : Filter.Tendsto (fun q : ℝ ↦ dualPolarNonOppProb q d e / q ^ (-e) - 1)
      Filter.atTop (nhds 0) := squeeze_zero_norm' herr_bound hlim0
  simpa only [zero_add, sub_add_cancel] using hsub0.add (tendsto_const_nhds (x := (1 : ℝ)))

/-- Eventually as `q → ∞`, `dualPolarNonOppProb q d e ≤ 2 * q ^ (-e)`. -/
theorem dualPolarNonOppProb_le_two_mul {d : ℕ} (hd : 1 ≤ d) {e : ℝ} (he : 0 < e) :
    ∀ᶠ q : ℝ in Filter.atTop, dualPolarNonOppProb q d e ≤ 2 * q ^ (-e) := by
  have h2 := (tendsto_order.mp (tendsto_dualPolarNonOppProb_div_rpow hd he)).2 2 one_lt_two
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), h2] with q hq hrat
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)).mp hrat.le

/-- Eventually as `q → ∞`, `dualPolarNonOppProb q d e ≤ 1 / 2`. -/
theorem dualPolarNonOppProb_le_half {d : ℕ} (hd : 1 ≤ d) {e : ℝ} (he : 0 < e) :
    ∀ᶠ q : ℝ in Filter.atTop, dualPolarNonOppProb q d e ≤ 1 / 2 := by
  have hlim : Filter.Tendsto (fun q : ℝ ↦ dualPolarNonOppProb q d e) Filter.atTop (nhds 0) := by
    have hprod := (tendsto_dualPolarNonOppProb_div_rpow hd he).mul (tendsto_rpow_neg_atTop he)
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with q hq
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by linarith) _).ne'
  filter_upwards [(tendsto_order.mp hlim).2 (1 / 2) (by norm_num)] with q hq
  exact hq.le

end OppositionProbability

/-! ### 4. Distance Entropy Lower Bound and Theorem `thm:dual-lower` -/

section EntropyAndMainTheorem

private lemma shannonEntropyBaseTwo_uniformMeasure_pos_of_ne {V₀ Y : Type*} [Fintype V₀]
    [Nonempty V₀] [MeasurableSpace V₀] [DiscreteMeasurableSpace V₀] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] {R : V₀ → Y} {x₁ x₂ : V₀} (hne : R x₁ ≠ R x₂) :
    0 < shannonEntropyBaseTwo R (uniformMeasure V₀) := by
  classical
  let R' : V₀ → ↥(Finset.univ.image R) :=
    fun x ↦ ⟨R x, Finset.mem_image_of_mem R (Finset.mem_univ x)⟩
  have hR'm : Measurable R' := Measurable.of_discrete
  have hent : shannonEntropyBaseTwo R (uniformMeasure V₀) =
      shannonEntropyBaseTwo R' (uniformMeasure V₀) :=
    shannonEntropyBaseTwo_comp_inj Subtype.val_injective hR'm
  rw [hent, shannonEntropyBaseTwo_eq_shannonEntropyRVReal_div_log_two]
  refine div_pos ?_ (Real.log_pos one_lt_two)
  rw [InformationTheory.shannonEntropyRVReal_def]
  refine lt_of_le_of_ne
    (InformationTheory.shannonEntropyReal_nonneg ((uniformMeasure V₀).map R')) fun h0 ↦ ?_
  obtain ⟨a, ha⟩ := (InformationTheory.shannonEntropyReal_eq_zero_iff _).mp h0.symm
  have hne' : R' x₁ ≠ R' x₂ := fun h ↦ hne (congrArg Subtype.val h)
  obtain ⟨x, hxa⟩ : ∃ x : V₀, R' x ≠ a :=
    if h1 : R' x₁ = a then ⟨x₂, fun h2 ↦ hne' (h1.trans h2.symm)⟩ else ⟨x₁, h1⟩
  have hlhs_pos : 0 < ((uniformMeasure V₀).map R').real {R' x} := by
    rw [Measure.real, Measure.map_apply hR'm (measurableSet_singleton (R' x)), ← Measure.real]
    have hsing : 0 < (uniformMeasure V₀).real {x} := by
      rw [uniformMeasure_real_singleton]; positivity
    exact hsing.trans_le
      (measureReal_mono (Set.singleton_subset_iff.mpr rfl) (measure_ne_top _ _))
  have hrhs_zero : (Measure.dirac a : Measure ↥(Finset.univ.image R)).real {R' x} = 0 := by
    simp [Measure.real, Measure.dirac_apply' a (measurableSet_singleton (R' x)), hxa]
  linarith [congrArg (fun μ : Measure ↥(Finset.univ.image R) ↦ μ.real {R' x}) ha]

/-- For `2 ≤ d` (indeed `1 ≤ d`), the landmark distance random variable `X ↦ dist U X` on
`dualPolarGraph ht d` has strictly positive base-2 Shannon entropy under `uniformMeasure`. -/
theorem shannonEntropyBaseTwo_dist_dualPolarGraph_pos {F : Type*} [Field F] [Fintype F]
    {t : ClassicalPolarType} (ht : t.AdmissibleField F) {d : ℕ} (hd : 2 ≤ d)
    [MeasurableSpace (SimpleGraph.PolarGenerator ht d)]
    [DiscreteMeasurableSpace (SimpleGraph.PolarGenerator ht d)]
    (U : SimpleGraph.PolarGenerator ht d) :
    0 < shannonEntropyBaseTwo
      (fun X : SimpleGraph.PolarGenerator ht d ↦ (SimpleGraph.dualPolarGraph ht d).dist U X)
      (@uniformMeasure (SimpleGraph.PolarGenerator ht d) _ ⟨U⟩ _) := by
  let _ : Nonempty (SimpleGraph.PolarGenerator ht d) := ⟨U⟩
  let S0 : SimpleGraph.PolarGenerator ht d := ⟨stdGenerator F t d, isGenerator_stdGenerator ht d⟩
  let O0 : SimpleGraph.PolarGenerator ht d :=
    ⟨SimpleGraph.oppStdGenerator F t d, SimpleGraph.isGenerator_oppStdGenerator ht d⟩
  obtain ⟨φ, hφ⟩ := SimpleGraph.isVertexTransitive_iff.mp
    (SimpleGraph.isVertexTransitive_dualPolarGraph ht) S0 U
  refine shannonEntropyBaseTwo_uniformMeasure_pos_of_ne (x₁ := U) (x₂ := φ O0) ?_
  rw [SimpleGraph.dist_self, ← hφ, φ.dist_eq, SimpleGraph.dist_dualPolarGraph]
  rw [SimpleGraph.stdGenerator_inf_oppStdGenerator_eq_bot, finrank_bot, Nat.sub_zero]; omega

/-- Default-distance entropy upper bound on `dualPolarGraph ht d`: when `2 ≤ d` and
`δ = dualPolarNonOppProb |F| d t.paramE ≤ 1 / 2`,
`H(dist U X) ≤ δ log₂(1 / δ) + (1 / ln 2 + log₂ d) δ`. -/
theorem shannonEntropyBaseTwo_dist_dualPolarGraph_le {F : Type*} [Field F] [Fintype F]
    {t : ClassicalPolarType} (ht : t.AdmissibleField F) {d : ℕ} (hd : 2 ≤ d)
    [MeasurableSpace (SimpleGraph.PolarGenerator ht d)]
    [DiscreteMeasurableSpace (SimpleGraph.PolarGenerator ht d)]
    (U : SimpleGraph.PolarGenerator ht d)
    (hδ : dualPolarNonOppProb (Fintype.card F) d t.paramE ≤ 1 / 2) :
    let δ := dualPolarNonOppProb (Fintype.card F) d t.paramE
    shannonEntropyBaseTwo
        (fun X : SimpleGraph.PolarGenerator ht d ↦ (SimpleGraph.dualPolarGraph ht d).dist U X)
        (@uniformMeasure (SimpleGraph.PolarGenerator ht d) _ ⟨U⟩ _) ≤
      δ * Real.logb 2 (1 / δ) + (1 / Real.log 2 + Real.logb 2 d) * δ := by
  intro δ
  let _ : Nonempty (SimpleGraph.PolarGenerator ht d) := ⟨U⟩
  have hbound : ∀ X : SimpleGraph.PolarGenerator ht d,
      (SimpleGraph.dualPolarGraph ht d).dist U X ≤ d := fun X ↦ by
    rw [SimpleGraph.dist_dualPolarGraph]; exact Nat.sub_le _ _
  refine default_value_entropy_le_explicit_nat_le (uniformMeasure _) (by omega : 1 ≤ d)
    Measurable.of_discrete hbound le_rfl (le_of_eq (prob_nonOpp_dualPolarGraph ht U)) hδ

/-- Exact base-2 logarithm of the number of polar generators:
`log₂ |PolarGenerator ht d| = A * log₂ q + ∑ j ∈ range d, log₂ (1 + q ^ (-(e + j)))`. -/
theorem logb_card_polarGenerator_eq {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) (d : ℕ) :
    Real.logb 2 (Fintype.card (SimpleGraph.PolarGenerator ht d) : ℝ) =
      dualPolarExpA d t.paramE * Real.logb 2 (Fintype.card F) +
        ∑ j ∈ Finset.range d,
          Real.logb 2 (1 + (Fintype.card F : ℝ) ^ (-(t.paramE + (j : ℝ)))) := by
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [card_polarGenerator_real_eq ht d]
  have hne : ∀ j ∈ Finset.range d, (Fintype.card F : ℝ) ^ (t.paramE + (j : ℝ)) + 1 ≠ 0 :=
    fun j _ ↦ by have := Real.rpow_pos_of_pos hqpos (t.paramE + (j : ℝ)); linarith
  rw [Real.logb, Real.log_prod hne, Finset.sum_div]
  have hsum_split :
      ∑ j ∈ Finset.range d, Real.log ((Fintype.card F : ℝ) ^ (t.paramE + (j : ℝ)) + 1) /
          Real.log 2 =
        ∑ j ∈ Finset.range d, ((t.paramE + (j : ℝ)) * Real.logb 2 (Fintype.card F) +
          Real.logb 2 (1 + (Fintype.card F : ℝ) ^ (-(t.paramE + (j : ℝ))))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow_pos := Real.rpow_pos_of_pos hqpos (t.paramE + (j : ℝ))
    have h1_pos : 0 < 1 + (Fintype.card F : ℝ) ^ (-(t.paramE + (j : ℝ))) := by
      have := Real.rpow_nonneg hqpos.le (-(t.paramE + (j : ℝ))); linarith
    have hfactor : (Fintype.card F : ℝ) ^ (t.paramE + (j : ℝ)) + 1 =
        (Fintype.card F : ℝ) ^ (t.paramE + (j : ℝ)) *
          (1 + (Fintype.card F : ℝ) ^ (-(t.paramE + (j : ℝ)))) := by
      rw [mul_add, mul_one, ← Real.rpow_add hqpos, add_neg_cancel, Real.rpow_zero]
    rw [← Real.logb, hfactor, Real.logb_mul hpow_pos.ne' h1_pos.ne',
      Real.logb_rpow_eq_mul_logb_of_pos hqpos]
  rw [hsum_split, Finset.sum_add_distrib, ← Finset.sum_mul, sum_range_add_eq_dualPolarExpA]

/-- Lower bound `dualPolarExpA d t.paramE * log₂ |F| ≤ log₂ |PolarGenerator ht d|`. -/
theorem logb_card_polarGenerator_ge {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) (d : ℕ) :
    dualPolarExpA d t.paramE * Real.logb 2 (Fintype.card F) ≤
      Real.logb 2 (Fintype.card (SimpleGraph.PolarGenerator ht d) : ℝ) := by
  rw [logb_card_polarGenerator_eq ht d]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ ?_)
  have hpow := Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card F)) (-(t.paramE + (j : ℝ)))
  exact Real.logb_nonneg one_lt_two (by linarith)

/-- **Uniform entropy lower bound for dual polar graphs**:
for fixed polar type `t` with `0 < t.paramE` and rank `d ≥ 2`, there exist `o : ℕ → ℝ` with
`o → 0` and a threshold `Q₀ : ℕ` (independent of the field `F` and universe `u`) such that for
every admissible finite field `(F : Type u)` with `Q₀ ≤ |F|`,
`(A / e + o |F|) * |F| ^ e ≤ (dualPolarGraph ht d).metricDim`. -/
theorem thm_dual_lower_uniform.{u} {t : ClassicalPolarType} (he : 0 < t.paramE) {d : ℕ}
    (hd : 2 ≤ d) :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∃ Q₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F] (ht : t.AdmissibleField F),
        Q₀ ≤ Fintype.card F →
        (dualPolarExpA d t.paramE / t.paramE + o (Fintype.card F)) *
            (Fintype.card F : ℝ) ^ t.paramE ≤
          ((SimpleGraph.dualPolarGraph ht d).metricDim : ℝ) := by
  let e : ℝ := t.paramE; let A : ℝ := dualPolarExpA d e
  have hA_pos : 0 < A := dualPolarExpA_pos (by omega : 1 ≤ d) he
  let K : ℝ := 1 / Real.log 2 + Real.logb 2 d
  let δ : ℕ → ℝ := fun q ↦ dualPolarNonOppProb (q : ℝ) d e
  let u_fn : ℕ → ℝ := fun q ↦ δ q * (q : ℝ) ^ e
  have hu_lim : Filter.Tendsto u_fn Filter.atTop (nhds 1) := by
    refine ((tendsto_dualPolarNonOppProb_div_rpow (d := d) (by omega) he).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with q hq
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    dsimp only [Function.comp_apply, u_fn, δ]; rw [Real.rpow_neg hqpos.le, div_inv_eq_mul]
  have hlog_u_lim : Filter.Tendsto (fun q ↦ Real.logb 2 (u_fn q)) Filter.atTop (nhds 0) := by
    simpa [Real.logb, Real.log_one] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hu_lim).div_const (Real.log 2)
  have hinv_logq : Filter.Tendsto (fun q : ℕ ↦ (Real.logb 2 (q : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ((Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_div_const (Real.log_pos one_lt_two))
  let den : ℕ → ℝ := fun q ↦ u_fn q * e + u_fn q * (K - Real.logb 2 (u_fn q)) / Real.logb 2 q
  have hden_lim : Filter.Tendsto den Filter.atTop (nhds e) := by
    have hrem : Filter.Tendsto
        (fun q ↦ (u_fn q * (K - Real.logb 2 (u_fn q))) * (Real.logb 2 (q : ℝ))⁻¹)
        Filter.atTop (nhds 0) := by
      simpa using (hu_lim.mul ((tendsto_const_nhds (x := K)).sub hlog_u_lim)).mul hinv_logq
    simpa [den, div_eq_mul_inv] using (hu_lim.mul (tendsto_const_nhds (x := e))).add hrem
  let o : ℕ → ℝ := fun q ↦ A / den q - A / e
  have ho_lim : Filter.Tendsto o Filter.atTop (nhds 0) := by
    simpa [o] using ((tendsto_const_nhds (x := A)).div hden_lim he.ne').sub
      (tendsto_const_nhds (x := A / e))
  have hev : ∀ᶠ q : ℕ in Filter.atTop, 2 ≤ q ∧ δ q ≤ 1 / 2 ∧ 0 < den q :=
    (Filter.eventually_ge_atTop 2).and (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (dualPolarNonOppProb_le_half (by omega) he)).and ((tendsto_order.mp hden_lim).1 0 he))
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨o, ho_lim, Q₀, fun F _ _ ht hcard ↦ ?_⟩
  let q : ℕ := Fintype.card F
  obtain ⟨hq2, hδ_half, hden_pos⟩ := hQ₀ q hcard
  have hq_gt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlogq_pos : 0 < Real.logb 2 (q : ℝ) := Real.logb_pos one_lt_two hq_gt
  have hu_pos : 0 < u_fn q :=
    mul_pos (dualPolarNonOppProb_pos hq_pos (by omega : 1 ≤ d) e) (Real.rpow_pos_of_pos hq_pos e)
  let _ : MeasurableSpace (SimpleGraph.PolarGenerator ht d) := ⊤
  have : DiscreteMeasurableSpace (SimpleGraph.PolarGenerator ht d) := ⟨fun _ ↦ trivial⟩
  let U : SimpleGraph.PolarGenerator ht d := ⟨stdGenerator F t d, isGenerator_stdGenerator ht d⟩
  let _ : Nonempty (SimpleGraph.PolarGenerator ht d) := ⟨U⟩
  have hH_pos := shannonEntropyBaseTwo_dist_dualPolarGraph_pos ht hd U
  have hvt := vt_entropy_metricDim_ge (SimpleGraph.dualPolarGraph ht d)
    (SimpleGraph.connected_dualPolarGraph ht d)
    (SimpleGraph.isVertexTransitive_dualPolarGraph ht) U hH_pos
  have hlog_lo := logb_card_polarGenerator_ge ht d
  have hH_le : shannonEntropyBaseTwo
      (fun X : SimpleGraph.PolarGenerator ht d ↦ (SimpleGraph.dualPolarGraph ht d).dist U X)
      (uniformMeasure (SimpleGraph.PolarGenerator ht d)) ≤
      δ q * Real.logb 2 (1 / δ q) + K * δ q :=
    shannonEntropyBaseTwo_dist_dualPolarGraph_le ht hd U hδ_half
  have hB_eq : δ q * Real.logb 2 (1 / δ q) + K * δ q =
      (q : ℝ) ^ (-e) * Real.logb 2 (q : ℝ) * den q := by
    have hqe_ne := (Real.rpow_pos_of_pos hq_pos e).ne'
    have h1_div : 1 / δ q = (q : ℝ) ^ e / u_fn q := by dsimp only [u_fn]; field_simp
    have hδ_u : δ q = u_fn q * (q : ℝ) ^ (-e) := by
      dsimp only [u_fn]; rw [Real.rpow_neg hq_pos.le, mul_assoc, mul_inv_cancel₀ hqe_ne, mul_one]
    have hlogq_ne := hlogq_pos.ne'
    rw [h1_div, Real.logb_div hqe_ne hu_pos.ne', Real.logb_rpow_eq_mul_logb_of_pos hq_pos, hδ_u]
    dsimp only [den]; field_simp; ring
  have hB_pos : 0 < (q : ℝ) ^ (-e) * Real.logb 2 (q : ℝ) * den q :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hq_pos (-e)) hlogq_pos) hden_pos
  have hdiv1 := div_le_div_of_nonneg_right hlog_lo hB_pos.le
  have hdiv2 := div_le_div_of_nonneg_left ((mul_nonneg hA_pos.le hlogq_pos.le).trans hlog_lo)
    hH_pos (hB_eq ▸ hH_le)
  have hsimp : (A / e + o q) * (q : ℝ) ^ e =
      (A * Real.logb 2 (q : ℝ)) / ((q : ℝ) ^ (-e) * Real.logb 2 (q : ℝ) * den q) := by
    have hden_ne := hden_pos.ne'; have hlogq_ne := hlogq_pos.ne'
    have hqe_ne := (Real.rpow_pos_of_pos hq_pos e).ne'
    dsimp only [o]; rw [add_sub_cancel, Real.rpow_neg hq_pos.le]; field_simp
  change (A / e + o q) * (q : ℝ) ^ e ≤ ((SimpleGraph.dualPolarGraph ht d).metricDim : ℝ)
  rw [hsimp]; exact hdiv1.trans (hdiv2.trans hvt)

/-- Uniform `ε`-form of `thm_dual_lower_uniform`: for fixed `t` (`0 < t.paramE`), `d ≥ 2`, and
`ε > 0`, there exists `Q₀ : ℕ` such that every admissible finite field `(F : Type u)` with
`Q₀ ≤ |F|` satisfies `(A / e - ε) * |F| ^ e ≤ (dualPolarGraph ht d).metricDim`. -/
theorem thm_dual_lower_uniform_eventually.{u} {t : ClassicalPolarType} (he : 0 < t.paramE)
    {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F] (ht : t.AdmissibleField F),
      Q₀ ≤ Fintype.card F →
      (dualPolarExpA d t.paramE / t.paramE - ε) * (Fintype.card F : ℝ) ^ t.paramE ≤
        ((SimpleGraph.dualPolarGraph ht d).metricDim : ℝ) := by
  obtain ⟨o, ho, Q₀, hbound⟩ := thm_dual_lower_uniform.{u} he hd
  obtain ⟨Q₁, hQ₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp ho).1 (-ε) (by linarith))
  refine ⟨max Q₀ Q₁, fun F _ _ ht hcard ↦ (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
      (hbound F ht ((le_max_left Q₀ Q₁).trans hcard))⟩
  have h2 := hQ₁ (Fintype.card F) ((le_max_right Q₀ Q₁).trans hcard); linarith

/-- **Lower bound in **: for fixed `d ≥ 2` and classical polar type `t`
with `0 < t.paramE`, along `Filter.atTop : Filter (AdmissiblePolarOrder t)`,
`dualPolarMetricDim t d q ≥ (A / e + o(1)) * q ^ e`. -/
theorem thm_dual_lower (t : ClassicalPolarType) (he : 0 < t.paramE) (d : ℕ) (hd : 2 ≤ d) :
    ∃ o : AdmissiblePolarOrder t → ℝ,
      Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ᶠ q in Filter.atTop,
        (dualPolarExpA d t.paramE / t.paramE + o q) * (q.1 : ℝ) ^ t.paramE ≤
          (dualPolarMetricDim t d q : ℝ) := by
  obtain ⟨o₀, ho₀, Q₀, hbound⟩ := thm_dual_lower_uniform.{0} he hd
  refine ⟨fun q ↦ o₀ q.1, ho₀.comp (tendsto_val_admissiblePolarOrder_atTop t), ?_⟩
  filter_upwards [(tendsto_val_admissiblePolarOrder_atTop t).eventually
    (Filter.eventually_ge_atTop Q₀)] with q hq
  obtain ⟨F, _, _, ht, hcard, hdim⟩ := dualPolarMetricDim_eq_metricDim t d q
  simpa only [hcard, hdim] using hbound F ht (hcard.symm ▸ hq)

/-- Equivalent `ε`-form of `thm_dual_lower` along `Filter.atTop` on
`AdmissiblePolarOrder t`. -/
theorem thm_dual_lower_eventually (t : ClassicalPolarType) (he : 0 < t.paramE) (d : ℕ)
    (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in Filter.atTop,
      (dualPolarExpA d t.paramE / t.paramE - ε) * (q.1 : ℝ) ^ t.paramE ≤
        (dualPolarMetricDim t d q : ℝ) := by
  obtain ⟨o, ho, hbound⟩ := thm_dual_lower t he d hd
  have ho_ge := (tendsto_order.mp ho).1 (-ε) (by linarith)
  filter_upwards [hbound, ho_ge] with q hq hqo
  exact (mul_le_mul_of_nonneg_right (by linarith)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hq

end EntropyAndMainTheorem

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete intended-domain witness on $W(3, \mathbb{F}_2)$ (`ZMod 2`, `d = 2`, `.symplectic`):
verifies `dualPolarExpA 2 1 = 3`, `dualPolarPencilCount 2 1 = 7`,
`dualPolarOppProb 2 2 1 = 8 / 15`, `dualPolarNonOppProb 2 2 1 = 7 / 15`, exact uniform-measure
opposition and non-opposition probabilities, strict positivity of landmark distance entropy, and
nontriviality of `Filter.atTop : Filter (AdmissiblePolarOrder .symplectic)`. -/
theorem exists_dualPolarLower_witness_symplectic_zmod_two :
    let ht := SimpleGraph.admissibleField_symplectic_zmod_two
    let U : SimpleGraph.PolarGenerator ht 2 :=
      ⟨stdGenerator (ZMod 2) .symplectic 2, isGenerator_stdGenerator ht 2⟩
    let _ : MeasurableSpace (SimpleGraph.PolarGenerator ht 2) := ⊤
    have : DiscreteMeasurableSpace (SimpleGraph.PolarGenerator ht 2) := ⟨fun _ ↦ trivial⟩
    dualPolarExpA 2 1 = 3 ∧
      dualPolarPencilCount 2 1 = 7 ∧
      dualPolarOppProb 2 2 1 = 8 / 15 ∧
      dualPolarNonOppProb 2 2 1 = 7 / 15 ∧
      (@uniformMeasure (SimpleGraph.PolarGenerator ht 2) _ ⟨U⟩ _).real
        {X : SimpleGraph.PolarGenerator ht 2 | X.1 ⊓ U.1 = ⊥} = 8 / 15 ∧
      (@uniformMeasure (SimpleGraph.PolarGenerator ht 2) _ ⟨U⟩ _).real
        {X : SimpleGraph.PolarGenerator ht 2 |
          (SimpleGraph.dualPolarGraph ht 2).dist U X ≠ 2} = 7 / 15 ∧
      0 < shannonEntropyBaseTwo
        (fun X : SimpleGraph.PolarGenerator ht 2 ↦ (SimpleGraph.dualPolarGraph ht 2).dist U X)
        (@uniformMeasure (SimpleGraph.PolarGenerator ht 2) _ ⟨U⟩ _) ∧
      (Filter.atTop : Filter (AdmissiblePolarOrder .symplectic)).NeBot := by
  intro ht U _ _
  have h2pos : (0 : ℝ) ≤ 2 := by norm_num
  have hopp : dualPolarOppProb 2 2 1 = 8 / 15 := by
    rw [dualPolarOppProb_apply, Finset.prod_range_succ, Finset.prod_range_one]
    have h1 : (2 : ℝ) ^ (-(1 + ((0 : ℕ) : ℝ))) = 1 / 2 := by
      rw [Nat.cast_zero, add_zero, Real.rpow_neg h2pos, Real.rpow_one]; norm_num
    have h2 : (2 : ℝ) ^ (-(1 + ((1 : ℕ) : ℝ))) = 1 / 4 := by
      rw [Nat.cast_one, show -(1 + (1 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg h2pos, Real.rpow_natCast]; norm_num
    rw [h1, h2]; norm_num
  have hnonopp : dualPolarNonOppProb 2 2 1 = 7 / 15 := by
    rw [dualPolarNonOppProb_apply, hopp]; norm_num
  have hprob_opp : (@uniformMeasure (SimpleGraph.PolarGenerator ht 2) _ ⟨U⟩ _).real
      {X : SimpleGraph.PolarGenerator ht 2 | X.1 ⊓ U.1 = ⊥} = 8 / 15 := by
    rw [prob_opp_dualPolarGraph ht U, ZMod.card 2, ClassicalPolarType.paramE_symplectic]
    simpa only [Nat.cast_ofNat] using hopp
  have hprob_nonopp : (@uniformMeasure (SimpleGraph.PolarGenerator ht 2) _ ⟨U⟩ _).real
      {X : SimpleGraph.PolarGenerator ht 2 |
        (SimpleGraph.dualPolarGraph ht 2).dist U X ≠ 2} = 7 / 15 := by
    rw [prob_nonOpp_dualPolarGraph ht U, ZMod.card 2, ClassicalPolarType.paramE_symplectic]
    simpa only [Nat.cast_ofNat] using hnonopp
  refine ⟨by rw [dualPolarExpA_apply]; norm_num, by rw [dualPolarPencilCount_one]; norm_num,
    hopp, hnonopp, hprob_opp, hprob_nonopp,
    shannonEntropyBaseTwo_dist_dualPolarGraph_pos ht (by decide) U,
    admissiblePolarOrder_atTop_neBot .symplectic⟩

end NonVacuityWitnesses

end Papers.arxiv_2608_27788
