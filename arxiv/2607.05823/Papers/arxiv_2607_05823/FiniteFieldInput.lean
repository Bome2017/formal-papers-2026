module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Large Sets of Integers with
   No Harmonic Triples", arXiv:2607.05823, https://arxiv.org/abs/2607.05823. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Basic

import PaperLib.Combinatorics.Additive.ThreeAP.BehrendSharp
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Three-Term-Progression-Free Subsets of Prime Fields

This module formalizes the wrap-around-free embedding of `ThreeAPFree` subsets of `{1, ..., M}`
into `ZMod q` (for `2 * M ≤ q`) and derives dense `ThreeAPFree` subsets of prime fields `ZMod q`,
in both unconditional Behrend form (under standard Lean axioms) and Elsholtz–Hunter–Proske–
Sauermann (EHPS) form.

## Main declarations

* `card_natCast_image_zmod`: cardinality preservation under `(↑) : ℕ → ZMod q` on subsets of
  `Finset.Icc 1 M` when `2 * M ≤ q`.
* `threeAPFree_natCast_image_zmod`: wrap-around-free transfer of `ThreeAPFree` from
  `S ⊆ Finset.Icc 1 M` into `ZMod q` when `2 * M ≤ q`.
* `exists_threeAPFree_zmod_behrend`, `exists_threeAPFree_zmod_behrend_o_bound`: unconditional
  Behrend-exponent (`2 * √(log 4)`) finite-field lower bounds in Lean under standard Lean axioms.
* `exists_threeAPFree_zmod_ehps`, `exists_threeAPFree_zmod_ehps_o_bound`: EHPS-exponent
  (`Behrend.ehpsConstant`) finite-field lower bounds conditional on
  `Behrend.EHPSRothNumberHypothesis`.
* `threeAPFree_zmod_seventeen_witness`: concrete `q = 17` witness of size `4` obtained by
  embedding `{1, 2, 4, 5} ⊆ Finset.Icc 1 5` into `ZMod 17`.

## Source correspondence

Corresponds to Lemma `\label{lem:finite-field-input}` in Section 2 of Samuel Korsky,
*Large Sets of Integers with No Harmonic Triples*, `arXiv:2607.05823` (`HM_bounds.tex`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_05823

open Filter

section WrapAroundFree

/-- If `S ⊆ Finset.Icc 1 M` and `2 * M ≤ q`, then `(Nat.cast : ℕ → ZMod q)` is injective on `S`,
so the modular image `S.image (Nat.cast : ℕ → ZMod q)` has the same cardinality as `S`. -/
theorem card_natCast_image_zmod {M q : ℕ} {S : Finset ℕ}
    (hMq : 2 * M ≤ q) (hS : S ⊆ Finset.Icc 1 M) :
    (S.image (Nat.cast : ℕ → ZMod q)).card = S.card := by
  refine Finset.card_image_of_injOn ?_
  intro x hx y hy hxy
  have hx_mem := Finset.mem_Icc.mp (hS hx)
  have hy_mem := Finset.mem_Icc.mp (hS hy)
  have hxq : x < q := by omega
  have hyq : y < q := by omega
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hxq, Nat.mod_eq_of_lt hyq] at hxy

/-- Wrap-around-free modular embedding: if `S ⊆ Finset.Icc 1 M` is `ThreeAPFree` in `ℕ` and
`2 * M ≤ q`, then the natural image `S.image (Nat.cast : ℕ → ZMod q)` is `ThreeAPFree` in
`ZMod q`. -/
theorem threeAPFree_natCast_image_zmod {M q : ℕ} {S : Finset ℕ}
    (hMq : 2 * M ≤ q) (hS : S ⊆ Finset.Icc 1 M) (hfree : ThreeAPFree (S : Set ℕ)) :
    ThreeAPFree ((S.image (Nat.cast : ℕ → ZMod q) : Finset (ZMod q)) : Set (ZMod q)) := by
  intro a ha b hb c hc habc
  rw [Finset.coe_image, Set.mem_image] at ha hb hc
  rcases ha with ⟨x, hx, rfl⟩
  rcases hb with ⟨y, hy, rfl⟩
  rcases hc with ⟨z, hz, rfl⟩
  have hx_mem := Finset.mem_Icc.mp (hS hx)
  have hy_mem := Finset.mem_Icc.mp (hS hy)
  have hz_mem := Finset.mem_Icc.mp (hS hz)
  have hcast : (((x + z : ℕ) : ℤ) : ZMod q) = (((y + y : ℕ) : ℤ) : ZMod q) := by
    simpa [Nat.cast_add, Int.cast_natCast] using habc
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hcast
  have hbound_pos : ((y + y : ℕ) : ℤ) - ((x + z : ℕ) : ℤ) < (q : ℤ) := by omega
  have hbound_neg : -(q : ℤ) < ((y + y : ℕ) : ℤ) - ((x + z : ℕ) : ℤ) := by omega
  have hdiff_zero : ((y + y : ℕ) : ℤ) - ((x + z : ℕ) : ℤ) = 0 := by
    obtain ⟨k, hk⟩ := hcast
    have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
    have hk_lt : k < 1 := by nlinarith
    have hk_gt : -1 < k := by nlinarith
    have hk0 : k = 0 := by omega
    rw [hk, hk0, mul_zero]
  have hnat : x + z = y + y := by omega
  rw [hfree hx hy hz hnat]

end WrapAroundFree

section DensityTransfer

private lemma exists_threeAPFree_zmod_density_of_bound {C : ℝ} (hC : 0 ≤ C)
    (h_roth : ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ S ⊆ Finset.Icc 1 M, ThreeAPFree (S : Set ℕ) ∧
        (M : ℝ) * Real.exp (-(C + ε) * Real.sqrt (Real.log (M : ℝ))) ≤ (S.card : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ q₀ : ℕ, ∀ q : ℕ, 0 < q → q₀ ≤ q →
      ∃ R : Finset (ZMod q), ThreeAPFree (R : Set (ZMod q)) ∧
        Real.exp (-(C + ε) * Real.sqrt (Real.log (q : ℝ))) ≤ (R.card : ℝ) / (q : ℝ) := by
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := h_roth (ε / 2) (half_pos hε)
  let threshold : ℕ := Nat.ceil (Real.exp ((2 * Real.log 4 / ε) ^ 2))
  refine ⟨max 6 (max (3 * M₀) threshold), fun q hq_pos hq ↦ ?_⟩
  have hq6 : 6 ≤ q := le_trans (le_max_left _ _) hq
  have hqM₀ : 3 * M₀ ≤ q := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hq)
  have hq_thr : threshold ≤ q := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq)
  set M : ℕ := q / 3
  have hM_ge2 : 2 ≤ M := by omega
  have hM_ge : M₀ ≤ M := by omega
  have hMq_two : 2 * M ≤ q := by omega
  have hq_le_fourM : q ≤ 4 * M := by omega
  obtain ⟨S, hSsub, hSAP, hScard⟩ := hM₀ M hM_ge
  let R : Finset (ZMod q) := S.image (Nat.cast : ℕ → ZMod q)
  have hR_free : ThreeAPFree (R : Set (ZMod q)) :=
    threeAPFree_natCast_image_zmod hMq_two hSsub hSAP
  have hR_card : R.card = S.card := card_natCast_image_zmod hMq_two hSsub
  refine ⟨R, hR_free, ?_⟩
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hM_le_q : (M : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : M ≤ q)
  have hlogM_nonneg : 0 ≤ Real.log (M : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hlog_le : Real.log (M : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) hM_le_q
  have hsqrt_le : Real.sqrt (Real.log (M : ℝ)) ≤ Real.sqrt (Real.log (q : ℝ)) :=
    Real.sqrt_le_sqrt hlog_le
  have hC_half : 0 ≤ C + ε / 2 := by linarith
  have hexp_mon :
      Real.exp (-(C + ε / 2) * Real.sqrt (Real.log (q : ℝ))) ≤
        Real.exp (-(C + ε / 2) * Real.sqrt (Real.log (M : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have hquarter_le : (1 / 4 : ℝ) ≤ (M : ℝ) / (q : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hq_real_pos]
    exact_mod_cast (by linarith : 1 * q ≤ M * 4)
  have hlog_lb : (2 * Real.log 4 / ε) ^ 2 ≤ Real.log (q : ℝ) := by
    have hceil : Real.exp ((2 * Real.log 4 / ε) ^ 2) ≤ (threshold : ℝ) := Nat.le_ceil _
    have hthr_real : (threshold : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_thr
    exact (Real.le_log_iff_exp_le hq_real_pos).mpr (le_trans hceil hthr_real)
  have hsqrt_lb : 2 * Real.log 4 / ε ≤ Real.sqrt (Real.log (q : ℝ)) := by
    have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    exact Real.le_sqrt_of_sq_le hlog_lb
  have hlog4_le : Real.log 4 ≤ (ε / 2) * Real.sqrt (Real.log (q : ℝ)) := by
    have hmul : (ε / 2) * (2 * Real.log 4 / ε) = Real.log 4 := by
      field_simp [hε.ne']
    calc
      Real.log 4 = (ε / 2) * (2 * Real.log 4 / ε) := hmul.symm
      _ ≤ (ε / 2) * Real.sqrt (Real.log (q : ℝ)) := by gcongr
  have hexp_cmp :
      Real.exp (-(C + ε) * Real.sqrt (Real.log (q : ℝ))) ≤
        (1 / 4 : ℝ) * Real.exp (-(C + ε / 2) * Real.sqrt (Real.log (q : ℝ))) := by
    have hfour_eq : (1 / 4 : ℝ) = Real.exp (-Real.log 4) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [hfour_eq, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith
  calc
    Real.exp (-(C + ε) * Real.sqrt (Real.log (q : ℝ)))
        ≤ (1 / 4 : ℝ) * Real.exp (-(C + ε / 2) * Real.sqrt (Real.log (q : ℝ))) := hexp_cmp
    _ ≤ ((M : ℝ) / (q : ℝ)) * Real.exp (-(C + ε / 2) * Real.sqrt (Real.log (M : ℝ))) := by
          gcongr
    _ = ((M : ℝ) * Real.exp (-(C + ε / 2) * Real.sqrt (Real.log (M : ℝ)))) / (q : ℝ) := by
          ring
    _ ≤ (S.card : ℝ) / (q : ℝ) := div_le_div_of_nonneg_right hScard hq_real_pos.le
    _ = (R.card : ℝ) / (q : ℝ) := by rw [hR_card]

private lemma exists_threeAPFree_zmod_o_bound_of_eps {C : ℝ} (hC : 0 ≤ C)
    (h_eps : ∀ ε : ℝ, 0 < ε → ∃ q₀ : ℕ, ∀ q : ℕ, q.Prime → q₀ ≤ q →
      ∃ R : Finset (ZMod q), ThreeAPFree (R : Set (ZMod q)) ∧
        Real.exp (-(C + ε) * Real.sqrt (Real.log (q : ℝ))) ≤ (R.card : ℝ) / (q : ℝ)) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
      ∀ q : ℕ, q.Prime → 3 ≤ q →
        ∃ R : Finset (ZMod q), ThreeAPFree (R : Set (ZMod q)) ∧
          Real.exp (-(C + o q) * Real.sqrt (Real.log (q : ℝ))) ≤ (R.card : ℝ) / (q : ℝ) := by
  classical
  let rawQ0 : ℕ → ℕ := fun k ↦
    Classical.choose (h_eps (1 / ((k + 1 : ℕ) : ℝ)) (by positivity))
  have rawQ0_spec : ∀ k q : ℕ, q.Prime → rawQ0 k ≤ q →
      ∃ R : Finset (ZMod q), ThreeAPFree (R : Set (ZMod q)) ∧
        Real.exp (-(C + 1 / ((k + 1 : ℕ) : ℝ)) * Real.sqrt (Real.log (q : ℝ))) ≤
          (R.card : ℝ) / (q : ℝ) := fun k ↦
    Classical.choose_spec (h_eps (1 / ((k + 1 : ℕ) : ℝ)) (by positivity))
  have hts : ∃ thresholdSeq : ℕ → ℕ,
      thresholdSeq 0 = Nat.max 3 (rawQ0 0) ∧
      (∀ k : ℕ, thresholdSeq (k + 1) = Nat.max (thresholdSeq k + 1) (rawQ0 (k + 1))) ∧
      StrictMono thresholdSeq := by
    refine ⟨Nat.rec (Nat.max 3 (rawQ0 0)) (fun k prev ↦ Nat.max (prev + 1) (rawQ0 (k + 1))),
      rfl, fun _ ↦ rfl, ?_⟩
    exact strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  obtain ⟨thresholdSeq, thresholdSeq_zero, thresholdSeq_succ, thresholdSeq_strictMono⟩ := hts
  have exists_lt_thresholdSeq : ∀ q : ℕ, ∃ k : ℕ, q < thresholdSeq k := fun q ↦
    ⟨q + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self q) (thresholdSeq_strictMono.id_le (q + 1))⟩
  have thresholdSeq_bound : ∀ k q : ℕ, q.Prime → thresholdSeq k ≤ q →
      ∃ R : Finset (ZMod q), ThreeAPFree (R : Set (ZMod q)) ∧
        Real.exp (-(C + 1 / ((k + 1 : ℕ) : ℝ)) * Real.sqrt (Real.log (q : ℝ))) ≤
          (R.card : ℝ) / (q : ℝ) := by
    intro k q hq hle
    cases k with
    | zero =>
      rw [thresholdSeq_zero] at hle
      exact rawQ0_spec 0 q hq (le_trans (le_max_right _ _) hle)
    | succ k =>
      rw [thresholdSeq_succ] at hle
      exact rawQ0_spec (k + 1) q hq (le_trans (le_max_right _ _) hle)
  let idx : ℕ → ℕ := fun q ↦ Nat.find (exists_lt_thresholdSeq q)
  let o : ℕ → ℝ := fun q ↦
    if q < thresholdSeq 0 then Real.sqrt (Real.log (q : ℝ))
    else 1 / (((idx q - 1) + 1 : ℕ) : ℝ)
  refine ⟨o, ?_, fun q hq hq3 ↦ ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨thresholdSeq (K + 1), fun q hq_ge ↦ ?_⟩
    have hnot_lt : ¬ q < thresholdSeq 0 :=
      not_lt.mpr (le_trans (thresholdSeq_strictMono.monotone (Nat.zero_le _)) hq_ge)
    have hidx_gt : K + 1 < idx q := by
      by_contra hle
      push Not at hle
      have hspec : q < thresholdSeq (idx q) := Nat.find_spec (exists_lt_thresholdSeq q)
      have hmono := thresholdSeq_strictMono.monotone hle
      omega
    have hK_le : K + 1 ≤ idx q - 1 + 1 := by omega
    have hdiv_lt : 1 / (((idx q - 1) + 1 : ℕ) : ℝ) < ε := by
      refine lt_of_le_of_lt ?_ hK
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hK_le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg]
    · simpa [o, hnot_lt] using hdiv_lt
    · simp only [o, hnot_lt, ↓reduceIte]
      positivity
  · by_cases hlt : q < thresholdSeq 0
    · refine ⟨({0} : Finset (ZMod q)), by simp, ?_⟩
      have hq_real_pos : (0 : ℝ) < (q : ℝ) := by positivity
      have hlog_nonneg : 0 ≤ Real.log (q : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
      have hsqrt_nonneg : 0 ≤ Real.sqrt (Real.log (q : ℝ)) := Real.sqrt_nonneg _
      have hsq : Real.sqrt (Real.log (q : ℝ)) * Real.sqrt (Real.log (q : ℝ)) = Real.log (q : ℝ) :=
        Real.mul_self_sqrt hlog_nonneg
      have hC_nonneg : 0 ≤ C * Real.sqrt (Real.log (q : ℝ)) := mul_nonneg hC hsqrt_nonneg
      have hexp_le :
          Real.exp (-(C + o q) * Real.sqrt (Real.log (q : ℝ))) ≤
            Real.exp (-Real.log (q : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        simp only [o, hlt, ↓reduceIte]
        nlinarith
      calc
        Real.exp (-(C + o q) * Real.sqrt (Real.log (q : ℝ)))
            ≤ Real.exp (-Real.log (q : ℝ)) := hexp_le
        _ = 1 / (q : ℝ) := by rw [Real.exp_neg, Real.exp_log hq_real_pos, one_div]
        _ = ((({0} : Finset (ZMod q)).card : ℕ) : ℝ) / (q : ℝ) := by simp
    · have hq0 : thresholdSeq 0 ≤ q := not_lt.mp hlt
      have hidx_pos : 0 < idx q := by
        by_contra h0
        have h0eq : idx q = 0 := by omega
        have hspec : q < thresholdSeq (idx q) := Nat.find_spec (exists_lt_thresholdSeq q)
        rw [h0eq] at hspec
        omega
      have hk_le : thresholdSeq (idx q - 1) ≤ q := by
        have hmin := Nat.find_min (exists_lt_thresholdSeq q) (Nat.sub_lt hidx_pos one_pos)
        exact not_lt.mp hmin
      simpa [o, hlt] using thresholdSeq_bound (idx q - 1) q hq hk_le

end DensityTransfer

section BehrendFiniteField

/-- Unconditional Behrend-exponent lower bound for `ThreeAPFree` subsets of `ZMod q` over primes
`q`, proved under standard Lean axioms from Behrend's sharp integer bound. -/
theorem exists_threeAPFree_zmod_behrend (ε : ℝ) (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q.Prime → q₀ ≤ q →
      ∃ R : Finset (ZMod q), ThreeAPFree (R : Set (ZMod q)) ∧
        Real.exp (-(2 * Real.sqrt (Real.log 4) + ε) * Real.sqrt (Real.log (q : ℝ))) ≤
          (R.card : ℝ) / (q : ℝ) := by
  have h_roth :
      ∀ δ : ℝ, 0 < δ → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
        ∃ S ⊆ Finset.Icc 1 M, ThreeAPFree (S : Set ℕ) ∧
          (M : ℝ) * Real.exp
            (-(2 * Real.sqrt (Real.log 4) + δ) * Real.sqrt (Real.log (M : ℝ))) ≤
            (S.card : ℝ) := by
    intro δ hδ
    obtain ⟨M₀, hM₀⟩ := PaperLib.Behrend.exists_threeAPFree_Icc_sharp_lower_bound δ hδ
    refine ⟨M₀, fun M hM ↦ ?_⟩
    obtain ⟨S, hSsub, hSAP, hlt⟩ := hM₀ M hM
    exact ⟨S, hSsub, hSAP, hlt.le⟩
  obtain ⟨q₀, hq₀⟩ := exists_threeAPFree_zmod_density_of_bound (by positivity) h_roth ε hε
  exact ⟨q₀, fun q hq hq_ge ↦ hq₀ q hq.pos hq_ge⟩

/-- Explicit `o(1)`-exponent version of the unconditional Behrend lower bound for `ThreeAPFree`
subsets of `ZMod q` valid for every prime `q ≥ 3`, proved under standard Lean axioms. -/
theorem exists_threeAPFree_zmod_behrend_o_bound :
    ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
      ∀ q : ℕ, q.Prime → 3 ≤ q →
        ∃ R : Finset (ZMod q), ThreeAPFree (R : Set (ZMod q)) ∧
          Real.exp (-(2 * Real.sqrt (Real.log 4) + o q) * Real.sqrt (Real.log (q : ℝ))) ≤
            (R.card : ℝ) / (q : ℝ) :=
  exists_threeAPFree_zmod_o_bound_of_eps (by positivity) exists_threeAPFree_zmod_behrend

end BehrendFiniteField

namespace Behrend

/-- The Elsholtz-Hunter-Proske-Sauermann (EHPS) exponent constant `2 * √(log (24 / 7))`. -/
noncomputable def ehpsConstant : ℝ := 2 * Real.sqrt (Real.log (24 / 7))

theorem ehpsConstant_pos : 0 < ehpsConstant := by
  have hlog : 0 < Real.log ((24 : ℝ) / 7) := Real.log_pos (by norm_num)
  exact mul_pos zero_lt_two (Real.sqrt_pos.mpr hlog)

/-- Hypothesis asserting the EHPS lower bound for Roth numbers. -/
def EHPSRothNumberHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∃ S ⊆ Finset.Icc 1 M, ThreeAPFree (S : Set ℕ) ∧
      (M : ℝ) * Real.exp (-(ehpsConstant + ε) * Real.sqrt (Real.log (M : ℝ))) ≤ (S.card : ℝ)

theorem ehps_threeAPFree_Icc_lower_bound (hEHPS : EHPSRothNumberHypothesis) :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ S ⊆ Finset.Icc 1 M, ThreeAPFree (S : Set ℕ) ∧
        (M : ℝ) * Real.exp (-(ehpsConstant + ε) * Real.sqrt (Real.log (M : ℝ))) ≤ (S.card : ℝ) :=
  hEHPS

end Behrend

section EHPSFiniteField

/-- EHPS-exponent lower bound for `ThreeAPFree` subsets of `ZMod q` over primes `q`: assuming
`Behrend.EHPSRothNumberHypothesis`, for every `ε > 0`, every sufficiently large prime `q` admits a
`ThreeAPFree` subset `R ⊆ ZMod q` of density at least
`exp (-(Behrend.ehpsConstant + ε) * √(log q))`. -/
theorem exists_threeAPFree_zmod_ehps (hEHPS : Behrend.EHPSRothNumberHypothesis)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q.Prime → q₀ ≤ q →
      ∃ R : Finset (ZMod q), ThreeAPFree (R : Set (ZMod q)) ∧
        Real.exp (-(Behrend.ehpsConstant + ε) * Real.sqrt (Real.log (q : ℝ))) ≤
          (R.card : ℝ) / (q : ℝ) := by
  obtain ⟨q₀, hq₀⟩ := exists_threeAPFree_zmod_density_of_bound Behrend.ehpsConstant_pos.le
    (Behrend.ehps_threeAPFree_Icc_lower_bound hEHPS) ε hε
  exact ⟨q₀, fun q hq hq_ge ↦ hq₀ q hq.pos hq_ge⟩

/-- Explicit `o(1)`-exponent version of the EHPS finite-field lower bound: assuming
`Behrend.EHPSRothNumberHypothesis`, there exists `o : ℕ → ℝ` tending to `0` at infinity such that
every prime `q ≥ 3` admits a `ThreeAPFree` subset `R ⊆ ZMod q` of density at least
`exp (-(Behrend.ehpsConstant + o q) * √(log q))`. -/
theorem exists_threeAPFree_zmod_ehps_o_bound (hEHPS : Behrend.EHPSRothNumberHypothesis) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
      ∀ q : ℕ, q.Prime → 3 ≤ q →
        ∃ R : Finset (ZMod q), ThreeAPFree (R : Set (ZMod q)) ∧
          Real.exp (-(Behrend.ehpsConstant + o q) * Real.sqrt (Real.log (q : ℝ))) ≤
            (R.card : ℝ) / (q : ℝ) :=
  exists_threeAPFree_zmod_o_bound_of_eps Behrend.ehpsConstant_pos.le
    (exists_threeAPFree_zmod_ehps hEHPS)

end EHPSFiniteField

section ConcreteWitness

/-- Concrete finite-field witness at `q = 17`: embedding `{1, 2, 4, 5} ⊆ Finset.Icc 1 5` into
`ZMod 17` yields a `ThreeAPFree` subset of cardinality `4`. -/
theorem threeAPFree_zmod_seventeen_witness :
    ThreeAPFree
        ((({1, 2, 4, 5} : Finset ℕ).image (Nat.cast : ℕ → ZMod 17) : Finset (ZMod 17)) :
          Set (ZMod 17)) ∧
      (({1, 2, 4, 5} : Finset ℕ).image (Nat.cast : ℕ → ZMod 17)).card = 4 := by
  have hsub : ({1, 2, 4, 5} : Finset ℕ) ⊆ Finset.Icc 1 5 := by decide
  have hfree : ThreeAPFree (({1, 2, 4, 5} : Finset ℕ) : Set ℕ) :=
    PaperLib.Behrend.threeAPFree_witness_sixteen.2.1
  have hcard : ({1, 2, 4, 5} : Finset ℕ).card = 4 :=
    PaperLib.Behrend.threeAPFree_witness_sixteen.2.2
  exact ⟨threeAPFree_natCast_image_zmod (by decide) hsub hfree,
    (card_natCast_image_zmod (by decide) hsub).trans hcard⟩

end ConcreteWitness

end Papers.arxiv_2607_05823
