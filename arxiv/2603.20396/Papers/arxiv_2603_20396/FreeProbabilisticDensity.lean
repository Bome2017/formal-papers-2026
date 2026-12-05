module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Aksenov, Eve Bodnia, Michael H.
   Freedman, Michael Mulligan, "Compression is all you need: Modeling Mathematics",
   arXiv:2603.20396 (v1), https://arxiv.org/abs/2603.20396. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Distributions.SetBernoulli
public import Papers.arxiv_2603_20396.Defs

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Papers.arxiv_2603_20396.FreePolynomial

/-!
# Log-Periodic Words, Product Bernoulli Random Macros, and Exact Sphere Density

This module formalizes the deterministic log-periodic word family, the product Bernoulli random
macro measure, and the almost sure asymptotic sphere density results from Theorem 5, Remark 5
(`arxiv_version.tex:812-816, 1105`), and Table 1
(`arxiv_version.tex:374`) of *Compression is all you need: Modeling Mathematics*
(`arXiv:2603.20396v1`):

- **Periodic and log-periodic words**: `hasPeriod`, `freeMinPeriod`, `logPeriodicSet n B`, the
  sphere count `|P ∩ S_r| = O(r^{B log n})`, and `tendsto_logPeriodic_density_zero`.
- **Product Bernoulli random macro space**: on `U_n = {w : FreeMonoid (Fin n) // 2 ≤ |w|}`,
  each word `u` of length `l ≥ 2` is included independently with probability
  `p(u) = 1 / Real.log (Real.exp 1 + l)` via `setBer` (`ProbabilityTheory.setBernoulli`).
- **Two-sided Chernoff concentration & exact asymptotic sphere density**: via two-sided
  multiplicative Chernoff bounds and Borel–Cantelli, `M(ω) = P ∪ R(ω)` almost surely satisfies
  `|(M(ω) ∩ S_r)| / (n^r / log(e + r)) → 1` and `(|(M(ω) ∩ S_r)| / |S_r|) / (1 / log r) → 1`
  (`ae_randomMacro_asymptotic_density`, correcting Remark 5's `~ 2 / log r` factor).

All proofs are formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_20396.hasPeriod`, `freeMinPeriod`, `logPeriodicSet`,
  `tendsto_logPeriodic_density_zero`
- `Papers.arxiv_2603_20396.LongWord`, `probAtLength`, `probAtLength_def`, `coe_probAtLength`,
  `lengthSlice`, `lengthSlice_def`, `mem_lengthSlice_iff`, `randomMacroMeasure`,
  `randomMacroMeasure_def`, `isProbabilityMeasure_randomMacroMeasure`, `randomMacroSet`,
  `randomMacroSet_def`, `mem_randomMacroSet_iff`
- `Papers.arxiv_2603_20396.ae_eventually_randomMacro_two_sided_density`,
  `Papers.arxiv_2603_20396.ae_eventually_randomMacro_density`,
  `Papers.arxiv_2603_20396.ae_randomMacro_asymptotic_density`

## Source correspondence

- Theorem 5 (`\label{thm:free-probabilistic}`, `arxiv_version.tex:616-710`): `hasPeriod`,
  `freeMinPeriod`, `logPeriodicSet`, `tendsto_logPeriodic_density_zero`, `LongWord`,
  `probAtLength`, `lengthSlice`, `randomMacroMeasure`, `randomMacroSet`,
  `ae_eventually_randomMacro_density`.
- Remark 5 (`arxiv_version.tex:812-816, 1105`) and Table 1 (`arxiv_version.tex:374`):
  `ae_randomMacro_asymptotic_density`.

## Formalization Notes

- Remark 5 (`arxiv_version.tex:812-816, 1105`) claims
  `|M ∩ S_r| / |S_r| ~ 2 / log r` and `|M ∩ S_r| ~ 2 n^r / log r` for `M = P ∪ R` with
  inclusion probability `p_l = 1 / log(e + l)` (`arxiv_version.tex:663`). Step 2
  (`arxiv_version.tex:686-691`) gives the upper bound `≤ 2 / log(e + r) + o(1)`, whereas
  two-sided Chernoff bounds give `|M ∩ S_r| / (n^r / log(e + r)) → 1` almost surely
  (`ae_randomMacro_asymptotic_density`), matching Table 1 (`arxiv_version.tex:374`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology unitInterval

namespace Papers.arxiv_2603_20396

/-! ### 1. Periodic and Log-Periodic Words -/

/-- A word `w ∈ F_n` of length `L = freeLength w` has period `d` if `1 ≤ d ≤ L` and
`w.toList[j] = w.toList[j + d]` for all `j` with `j + d < L`. -/
@[expose] def hasPeriod {n : ℕ} (w : FreeMonoid (Fin n)) (d : ℕ) : Prop :=
  1 ≤ d ∧ d ≤ freeLength w ∧ ∀ j : ℕ, (hj : j + d < freeLength w) →
    w.toList[j]'(by rw [← freeLength_def]; omega) =
      w.toList[j + d]'(by rw [← freeLength_def]; omega)

/-- Definitional unfolding of `hasPeriod`. -/
theorem hasPeriod_def {n : ℕ} (w : FreeMonoid (Fin n)) (d : ℕ) :
    hasPeriod w d ↔ 1 ≤ d ∧ d ≤ freeLength w ∧ ∀ j : ℕ, (hj : j + d < freeLength w) →
      w.toList[j]'(by rw [← freeLength_def]; omega) =
        w.toList[j + d]'(by rw [← freeLength_def]; omega) := Iff.rfl

/-- The minimum period `per(w)` of `w ∈ F_n`, defined as the least `d ≥ 1` with `hasPeriod w d`
(`0` for the empty word `1`). -/
@[expose] noncomputable def freeMinPeriod {n : ℕ} (w : FreeMonoid (Fin n)) : ℕ :=
  sInf {d : ℕ | hasPeriod w d}

/-- Definitional unfolding of `freeMinPeriod`. -/
theorem freeMinPeriod_def {n : ℕ} (w : FreeMonoid (Fin n)) :
    freeMinPeriod w = sInf {d : ℕ | hasPeriod w d} := rfl

/-- Every nonempty word `w ∈ F_n` has its own length as a period. -/
theorem hasPeriod_freeLength {n : ℕ} {w : FreeMonoid (Fin n)} (hw : 1 ≤ freeLength w) :
    hasPeriod w (freeLength w) := ⟨hw, le_rfl, fun _ hj ↦ by omega⟩

/-- Every nonempty word `w ∈ F_n` has `freeMinPeriod w` as a valid period. -/
theorem hasPeriod_freeMinPeriod {n : ℕ} {w : FreeMonoid (Fin n)} (hw : 1 ≤ freeLength w) :
    hasPeriod w (freeMinPeriod w) := by
  rw [freeMinPeriod_def]
  exact Nat.sInf_mem
    (⟨freeLength w, hasPeriod_freeLength hw⟩ : ({d : ℕ | hasPeriod w d}).Nonempty)

/-- The minimum period `freeMinPeriod w` is at most any period `d` of `w`. -/
theorem freeMinPeriod_le_of_hasPeriod {n : ℕ} {w : FreeMonoid (Fin n)} {d : ℕ}
    (hd : hasPeriod w d) : freeMinPeriod w ≤ d := Nat.sInf_le hd

/-- The deterministic family `P` of log-periodic words in `F_n` with parameter `B : ℝ`:
words having a period `d ≤ B * Real.log (Real.exp 1 + freeLength w)`. -/
@[expose] def logPeriodicSet (n : ℕ) (B : ℝ) : Set (FreeMonoid (Fin n)) :=
  {w : FreeMonoid (Fin n) |
    ∃ d, hasPeriod w d ∧ (d : ℝ) ≤ B * Real.log (Real.exp 1 + freeLength w)}

/-- Definitional unfolding of `logPeriodicSet`. -/
theorem logPeriodicSet_def (n : ℕ) (B : ℝ) :
    logPeriodicSet n B = {w : FreeMonoid (Fin n) |
      ∃ d, hasPeriod w d ∧ (d : ℝ) ≤ B * Real.log (Real.exp 1 + freeLength w)} := rfl

/-- Membership characterization for `logPeriodicSet`. -/
@[simp, grind =]
theorem mem_logPeriodicSet_iff {n : ℕ} {B : ℝ} {w : FreeMonoid (Fin n)} :
    w ∈ logPeriodicSet n B ↔
      ∃ d, hasPeriod w d ∧ (d : ℝ) ≤ B * Real.log (Real.exp 1 + freeLength w) := Iff.rfl

private lemma log_exp_one_add_ge_one (r : ℕ) : 1 ≤ Real.log (Real.exp 1 + r) :=
  (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (by linarith [show (0 : ℝ) ≤ r from Nat.cast_nonneg r]))

private lemma log_exp_one_add_pos (r : ℕ) : 0 < Real.log (Real.exp 1 + r) :=
  lt_of_lt_of_le zero_lt_one (log_exp_one_add_ge_one r)

private theorem tendsto_pow_add_one_mul_exp_neg (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun r : ℕ ↦ ((r : ℝ) + 1) ^ m * Real.exp (-a * (r : ℝ)))
      Filter.atTop (nhds 0) := by
  have h1 := tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have hscale := (tendsto_const_nhds (x := Real.exp a / a ^ m)).mul
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp (h1.const_mul_atTop ha))
  rw [mul_zero] at hscale
  refine hscale.congr fun r ↦ ?_
  dsimp only [Function.comp_def]
  rw [mul_pow, show -(a * ((r : ℝ) + 1)) = -a * (r : ℝ) + -a by ring, Real.exp_add, Real.exp_neg]
  field_simp [pow_ne_zero m ha.ne', Real.exp_ne_zero a]

private theorem eq_of_hasPeriod_of_take_eq {n r d : ℕ} {w₁ w₂ : FreeMonoid (Fin n)}
    (hw₁ : w₁ ∈ freeSphere n r) (hw₂ : w₂ ∈ freeSphere n r)
    (hp₁ : hasPeriod w₁ d) (hp₂ : hasPeriod w₂ d)
    (htake : w₁.toList.take d = w₂.toList.take d) : w₁ = w₂ := by
  rw [mem_freeSphere_iff, freeLength_def] at hw₁ hw₂
  obtain ⟨_, _, hper₁⟩ := (hasPeriod_def w₁ d).mp hp₁
  obtain ⟨_, _, hper₂⟩ := (hasPeriod_def w₂ d).mp hp₂
  ext1; apply List.ext_getElem (by omega); intro j hj₁ hj₂
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hjd : j < d
    · have h1 : (w₁.toList.take d)[j]'(by simp [hw₁]; omega) = w₁.toList[j]'hj₁ :=
        List.getElem_take
      have h2 : (w₂.toList.take d)[j]'(by simp [hw₂]; omega) = w₂.toList[j]'hj₂ :=
        List.getElem_take
      rw [← h1, ← h2]; simp [htake]
    · have hsub_add : j - d + d = j := by omega
      have h1 := hper₁ (j - d) (by rw [freeLength_def]; omega)
      have h2 := hper₂ (j - d) (by rw [freeLength_def]; omega)
      simp only [hsub_add] at h1 h2; rw [← h1, ← h2]
      exact ih (j - d) (by omega) (by omega) (by omega)

private theorem periodic_sphere_ncard_le (n r d : ℕ) :
    ({w ∈ freeSphere n r | hasPeriod w d}).ncard ≤ n ^ d := by
  let S := {w ∈ freeSphere n r | hasPeriod w d}
  let proj : S → FreeMonoid (Fin n) := fun w ↦ FreeMonoid.ofList (w.1.toList.take d)
  have hinj : Function.Injective proj := fun w₁ w₂ h ↦
    Subtype.ext (eq_of_hasPeriod_of_take_eq w₁.2.1 w₂.2.1 w₁.2.2 w₂.2.2
      (congrArg FreeMonoid.toList h))
  have himg : Set.range proj ⊆ freeSphere n d := by
    rintro _ ⟨w, rfl⟩; have hw_sph := w.2.1; have hdl := w.2.2.2.1
    rw [mem_freeSphere_iff, freeLength_def] at hw_sph ⊢; rw [freeLength_def] at hdl
    simp [proj, Nat.min_eq_left hdl]
  calc S.ncard = Nat.card S := (Nat.card_coe_set_eq S).symm
    _ = (Set.range proj).ncard := (Set.ncard_range_of_injective hinj).symm
    _ ≤ (freeSphere n d).ncard := Set.ncard_le_ncard himg (freeSphere_finite n d)
    _ = n ^ d := freeSphere_ncard n d

private theorem logPeriodic_sphere_ncard_le {n r : ℕ} {B : ℝ} (hn : 2 ≤ n) (hB : 0 ≤ B) :
    ((logPeriodicSet n B ∩ freeSphere n r).ncard : ℝ) ≤
      (B * Real.log (Real.exp 1 + r)) * (Real.exp 1 + r) ^ (B * Real.log n) := by
  let D := ⌊B * Real.log (Real.exp 1 + r)⌋₊
  have hB_nonneg : 0 ≤ B * Real.log (Real.exp 1 + r) := mul_nonneg hB (log_exp_one_add_pos r).le
  have hsub : logPeriodicSet n B ∩ freeSphere n r ⊆
      ⋃ d ∈ Finset.Icc 1 D, {w ∈ freeSphere n r | hasPeriod w d} := by
    intro w ⟨hw_per, hw_sph⟩
    rw [mem_logPeriodicSet_iff] at hw_per; rw [mem_freeSphere_iff] at hw_sph
    obtain ⟨d, hd_per, hd_le⟩ := hw_per; rw [hw_sph] at hd_le
    exact Set.mem_iUnion₂.mpr
      ⟨d, Finset.mem_Icc.mpr ⟨hd_per.1, Nat.le_floor hd_le⟩, hw_sph, hd_per⟩
  have hfin : (⋃ d ∈ Finset.Icc 1 D, {w ∈ freeSphere n r | hasPeriod w d}).Finite :=
    (Finset.finite_toSet _).biUnion fun d _ ↦ (freeSphere_finite n r).subset fun _ h ↦ h.1
  have hncard_le : (logPeriodicSet n B ∩ freeSphere n r).ncard ≤
      ∑ d ∈ Finset.Icc 1 D, ({w ∈ freeSphere n r | hasPeriod w d}).ncard := by
    refine (Set.ncard_le_ncard hsub hfin).trans ?_; clear hsub hfin
    induction (Finset.Icc 1 D) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  have hn_ge1 : (1 : ℝ) ≤ n := by have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
  have hsum_bound : ((∑ d ∈ Finset.Icc 1 D,
      ({w ∈ freeSphere n r | hasPeriod w d}).ncard : ℕ) : ℝ) ≤ (D : ℝ) * (n : ℝ) ^ D := by
    rw [Nat.cast_sum]
    calc ∑ d ∈ Finset.Icc 1 D, (({w ∈ freeSphere n r | hasPeriod w d}).ncard : ℝ)
        ≤ ∑ _d ∈ Finset.Icc 1 D, (n : ℝ) ^ D := by
          refine Finset.sum_le_sum fun d hd ↦ ?_; rw [Finset.mem_Icc] at hd
          have h1 : (({w ∈ freeSphere n r | hasPeriod w d}).ncard : ℝ) ≤ ((n ^ d : ℕ) : ℝ) :=
            Nat.cast_le.mpr (periodic_sphere_ncard_le n r d)
          rw [Nat.cast_pow] at h1; exact h1.trans (pow_le_pow_right₀ hn_ge1 hd.2)
      _ = (D : ℝ) * (n : ℝ) ^ D := by simp [Nat.card_Icc]
  have hD_le : (D : ℝ) ≤ B * Real.log (Real.exp 1 + r) := Nat.floor_le hB_nonneg
  have hpow_le : (n : ℝ) ^ D ≤ (Real.exp 1 + r) ^ (B * Real.log n) := by
    have h1 : (n : ℝ) ^ D ≤ (n : ℝ) ^ (B * Real.log (Real.exp 1 + r)) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hD_le
    refine h1.trans_eq ?_
    rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity)]; congr 1; ring
  exact ((Nat.cast_le.mpr hncard_le).trans hsum_bound).trans
    (mul_le_mul hD_le hpow_le (by positivity) hB_nonneg)

/-- Vanishing sphere density of the deterministic log-periodic word family: for `n ≥ 2` and
`B ≥ 0`, `|(logPeriodicSet n B ∩ freeSphere n r)| / |freeSphere n r| → 0` as `r → ∞`. -/
theorem tendsto_logPeriodic_density_zero {n : ℕ} {B : ℝ} (hn : 2 ≤ n) (hB : 0 ≤ B) :
    Filter.Tendsto
      (fun r ↦ ((logPeriodicSet n B ∩ freeSphere n r).ncard : ℝ) / ((freeSphere n r).ncard : ℝ))
      Filter.atTop (nhds 0) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (B * Real.log n + 1)
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; exact Real.log_pos (by linarith)
  let A : ℝ := (B + 1) * (3 : ℝ) ^ m
  have htop : Filter.Tendsto (fun r : ℕ ↦ A * ((r : ℝ) + 1) ^ m * Real.exp (-Real.log n * r))
      Filter.atTop (nhds 0) := by
    have h1 := (tendsto_const_nhds (x := A)).mul (tendsto_pow_add_one_mul_exp_neg m hlog_pos)
    rw [mul_zero] at h1; exact h1.congr fun r ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
    (fun _ ↦ by positivity) (fun r ↦ ?_)
  rw [freeSphere_ncard, Nat.cast_pow]
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have her_le : Real.exp 1 + (r : ℝ) ≤ 3 * ((r : ℝ) + 1) := by linarith [Real.exp_one_lt_d9]
  have her_ge1 : (1 : ℝ) ≤ Real.exp 1 + (r : ℝ) := by have := Real.one_le_exp zero_le_one; linarith
  have hlog_le : B * Real.log (Real.exp 1 + r) ≤ (B + 1) * (Real.exp 1 + r) := by
    have h1 : Real.log (Real.exp 1 + r) ≤ Real.exp 1 + r :=
      (Real.log_le_sub_one_of_pos (x := Real.exp 1 + r) (by positivity)).trans
        (by linarith [show (0 : ℝ) < 1 from zero_lt_one])
    nlinarith [log_exp_one_add_pos r]
  have hrpow_le : (Real.exp 1 + r) ^ (B * Real.log n + 1) ≤ (Real.exp 1 + r) ^ m := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le her_ge1 hm
  have hprod_le : (B * Real.log (Real.exp 1 + r)) * (Real.exp 1 + r) ^ (B * Real.log n) ≤
      A * ((r : ℝ) + 1) ^ m := by
    calc (B * Real.log (Real.exp 1 + r)) * (Real.exp 1 + r) ^ (B * Real.log n)
        ≤ ((B + 1) * (Real.exp 1 + r)) * (Real.exp 1 + r) ^ (B * Real.log n) := by gcongr
      _ = (B + 1) * (Real.exp 1 + r) ^ (B * Real.log n + 1) := by
          rw [Real.rpow_add_one (by positivity)]; ring
      _ ≤ (B + 1) * (Real.exp 1 + r) ^ m := by gcongr
      _ ≤ (B + 1) * (3 * ((r : ℝ) + 1)) ^ m := by gcongr
      _ = A * ((r : ℝ) + 1) ^ m := by dsimp only [A]; rw [mul_pow]; ring
  have hexp_eq : ((n : ℝ) ^ r)⁻¹ = Real.exp (-(Real.log (n : ℝ)) * (r : ℝ)) := by
    rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [div_eq_mul_inv, hexp_eq]
  exact mul_le_mul_of_nonneg_right ((logPeriodic_sphere_ncard_le hn hB).trans hprod_le)
    (Real.exp_nonneg _)

/-! ### 2. Product Bernoulli Random Macro Space (`U_n` and `setBer`) -/

/-- The subset `U_n = {w ∈ F_n : |w|_G ≥ 2}` of candidate non-primitive macro words. -/
abbrev LongWord (n : ℕ) : Type := {w : FreeMonoid (Fin n) // 2 ≤ freeLength w}

/-- The inclusion probability `p_l = 1 / log(e + l) ∈ [0, 1]` for words of length `l`. -/
noncomputable def probAtLength (l : ℕ) : unitInterval :=
  ⟨1 / Real.log (Real.exp 1 + l), by
    have hlog1 : 1 ≤ Real.log (Real.exp 1 + l) := (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by linarith [show (0 : ℝ) ≤ l from Nat.cast_nonneg l]))
    exact ⟨by positivity, div_le_one_of_le₀ hlog1 (by linarith)⟩⟩

/-- Definitional unfolding of `probAtLength`. -/
theorem probAtLength_def (l : ℕ) :
    (probAtLength l : ℝ) = 1 / Real.log (Real.exp 1 + l) := by
  unfold probAtLength
  rfl

/-- Evaluation of `(probAtLength l : ℝ)`. -/
@[simp, grind =]
theorem coe_probAtLength (l : ℕ) :
    (probAtLength l : ℝ) = 1 / Real.log (Real.exp 1 + l) := by
  unfold probAtLength
  rfl

/-- The length-`l` slice of `U_n`. -/
def lengthSlice (n l : ℕ) : Set (LongWord n) := {u : LongWord n | freeLength u.1 = l}

/-- Definitional unfolding of `lengthSlice`. -/
theorem lengthSlice_def (n l : ℕ) :
    lengthSlice n l = {u : LongWord n | freeLength u.1 = l} := by
  unfold lengthSlice
  rfl

/-- Membership characterization for `lengthSlice`. -/
@[simp, grind =]
theorem mem_lengthSlice_iff {n l : ℕ} {u : LongWord n} :
    u ∈ lengthSlice n l ↔ freeLength u.1 = l := Iff.rfl

/-- The product Bernoulli measure on `ℕ → Set (LongWord n)` where each length slice `l` is
sampled independently according to `setBer(lengthSlice n l, probAtLength l)`. -/
noncomputable def randomMacroMeasure (n : ℕ) : Measure (ℕ → Set (LongWord n)) :=
  Measure.infinitePi fun l : ℕ ↦ setBer(lengthSlice n l, probAtLength l)

/-- Definitional unfolding of `randomMacroMeasure`. -/
theorem randomMacroMeasure_def (n : ℕ) :
    randomMacroMeasure n =
      Measure.infinitePi fun l : ℕ ↦ setBer(lengthSlice n l, probAtLength l) := by
  unfold randomMacroMeasure
  rfl

/-- The realized random macro set `R(ω) ⊆ F_n` extracted from `ω : ℕ → Set (LongWord n)`. -/
def randomMacroSet {n : ℕ} (ω : ℕ → Set (LongWord n)) : Set (FreeMonoid (Fin n)) :=
  {w : FreeMonoid (Fin n) | ∃ (hw : 2 ≤ freeLength w), ⟨w, hw⟩ ∈ ω (freeLength w)}

/-- Definitional unfolding of `randomMacroSet`. -/
theorem randomMacroSet_def {n : ℕ} (ω : ℕ → Set (LongWord n)) :
    randomMacroSet ω =
      {w : FreeMonoid (Fin n) | ∃ (hw : 2 ≤ freeLength w), ⟨w, hw⟩ ∈ ω (freeLength w)} := by
  unfold randomMacroSet
  rfl

/-- Membership characterization for `randomMacroSet`. -/
@[simp, grind =]
theorem mem_randomMacroSet_iff {n : ℕ} {ω : ℕ → Set (LongWord n)} {w : FreeMonoid (Fin n)} :
    w ∈ randomMacroSet ω ↔ ∃ (hw : 2 ≤ freeLength w), ⟨w, hw⟩ ∈ ω (freeLength w) := Iff.rfl

private instance instCountableFreeMonoid (n : ℕ) : Countable (FreeMonoid (Fin n)) :=
  Function.Injective.countable (f := FreeMonoid.toList) fun _ _ h ↦ by ext1; exact h

/-- Scoped probability measure instance for `randomMacroMeasure n`. -/
scoped instance instIsProbabilityMeasureRandomMacro (n : ℕ) :
    IsProbabilityMeasure (randomMacroMeasure n) := by
  unfold randomMacroMeasure
  infer_instance

/-- `randomMacroMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_randomMacroMeasure (n : ℕ) :
    IsProbabilityMeasure (randomMacroMeasure n) :=
  inferInstance

private theorem summable_of_eventually_le_exp_neg {f : ℕ → ℝ} (hf0 : ∀ r, 0 ≤ f r)
    (hev : ∀ᶠ r : ℕ in Filter.atTop, f r ≤ Real.exp (-(r : ℝ))) : Summable f := by
  have hgeom' : Summable (fun r : ℕ ↦ Real.exp (-(r : ℝ))) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg (-1))
      (Real.exp_lt_one_iff.mpr (by norm_num))).congr fun r ↦ by
        rw [← Real.exp_nat_mul]; congr 1; ring
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  rw [← summable_nat_add_iff N] at hgeom' ⊢
  exact Summable.of_nonneg_of_le (fun r ↦ hf0 (r + N))
    (fun r ↦ hN (r + N) (Nat.le_add_left N r)) hgeom'

private theorem ae_eventually_notMem_of_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : ℕ → Set Ω) (f : ℕ → ℝ) (hf0 : ∀ r, 0 ≤ f r) (hf : Summable f)
    (hbound : ∀ r : ℕ, μ (E r) ≤ ENNReal.ofReal (f r)) :
    ∀ᵐ ω ∂μ, ∀ᶠ r in Filter.atTop, ω ∉ E r := by
  refine MeasureTheory.ae_eventually_notMem ?_
  have hne_top : (∑' r : ℕ, ENNReal.ofReal (f r)) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hf]; exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top hne_top (tsum_le_tsum hbound)

private theorem lengthSlice_finite (n l : ℕ) : (lengthSlice n l).Finite :=
  (freeSphere_finite n l).preimage Subtype.val_injective.injOn

private theorem lengthSlice_ncard {n l : ℕ} (hl : 2 ≤ l) : (lengthSlice n l).ncard = n ^ l := by
  have himg : Subtype.val '' lengthSlice n l = freeSphere n l := by
    ext w; simp only [Set.mem_image, lengthSlice, Set.mem_ofPred_eq, Subtype.exists,
      exists_and_left, exists_prop, exists_eq_right_right, mem_freeSphere_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hl⟩⟩
  rw [← freeSphere_ncard n l, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

private theorem hasLaw_eval_randomMacroMeasure (n r : ℕ) :
    HasLaw (fun ω : ℕ → Set (LongWord n) ↦ ω r)
      setBer(lengthSlice n r, probAtLength r) (randomMacroMeasure n) where
  aemeasurable := (measurable_pi_apply r).aemeasurable
  map_eq := by
    ext s hs; rw [Measure.map_apply (measurable_pi_apply r) hs]
    let t : ℕ → Set (Set (LongWord n)) := fun l ↦ if l = r then s else Set.univ
    have hpre : (fun ω : ℕ → Set (LongWord n) ↦ ω r) ⁻¹' s = Set.pi ({r} : Finset ℕ) t := by
      ext ω; simp [t]
    rw [hpre, randomMacroMeasure, Measure.infinitePi_pi]
    · simp [t]
    · intro l hl; rw [Finset.mem_singleton] at hl; subst hl; simpa [t] using hs

private theorem hasLaw_slice_ncard {n r : ℕ} (hr : 2 ≤ r) :
    HasLaw (fun ω : ℕ → Set (LongWord n) ↦ (ω r).ncard)
      Bin(n ^ r, probAtLength r) (randomMacroMeasure n) := by
  have hnc : HasLaw Set.ncard Bin((lengthSlice n r).ncard, probAtLength r)
      setBer(lengthSlice n r, probAtLength r) :=
    ⟨Measurable.aemeasurable (by fun_prop), Measure.ext_of_singleton fun k ↦ by
      rw [map_ncard_setBernoulli_singleton (lengthSlice_finite n r) (probAtLength r) k,
        binomial_singleton]⟩
  have h1 := hnc.comp (hasLaw_eval_randomMacroMeasure n r)
  rwa [lengthSlice_ncard hr] at h1

/-- Almost sure two-sided multiplicative Chernoff concentration for the random macro set `R(ω)`
on spheres `S_r` (`n ≥ 2`). -/
theorem ae_eventually_randomMacro_two_sided_density {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ ω ∂randomMacroMeasure n, ∀ᶠ r : ℕ in Filter.atTop,
      (1 - (r : ℝ)⁻¹) * (((n ^ r : ℕ) : ℝ) / Real.log (Real.exp 1 + r)) ≤
        ((randomMacroSet ω ∩ freeSphere n r).ncard : ℝ) ∧
      ((randomMacroSet ω ∩ freeSphere n r).ncard : ℝ) ≤
        (1 + (r : ℝ)⁻¹) * (((n ^ r : ℕ) : ℝ) / Real.log (Real.exp 1 + r)) := by
  let badUpper : ℕ → Set (ℕ → Set (LongWord n)) := fun r ↦
    if 2 ≤ r then
      {ω | (1 + (r : ℝ)⁻¹) * ((probAtLength r : ℝ) * ((n ^ r : ℕ) : ℝ)) ≤ ((ω r).ncard : ℝ)}
    else ∅
  let badLower : ℕ → Set (ℕ → Set (LongWord n)) := fun r ↦
    if 2 ≤ r then
      {ω | ((ω r).ncard : ℝ) ≤ (1 - (r : ℝ)⁻¹) * ((probAtLength r : ℝ) * ((n ^ r : ℕ) : ℝ))}
    else ∅
  let tailBound : ℕ → ℝ := fun r ↦
    Real.exp (-(((n ^ r : ℕ) : ℝ) / (3 * (r : ℝ) ^ 2 * Real.log (Real.exp 1 + r))))
  have hupper_bound :
      ∀ r : ℕ, (randomMacroMeasure n) (badUpper r) ≤ ENNReal.ofReal (tailBound r) := by
    intro r; dsimp only [badUpper, tailBound]; split_ifs with hr
    · have hδ_le : (r : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ r by omega))
      have hreal := measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial
        (hasLaw_slice_ncard (n := n) hr) (by positivity) hδ_le
      rw [measureReal_def] at hreal; rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal (hreal.trans (Real.exp_le_exp.mpr ?_))
      rw [coe_probAtLength]; ring_nf; exact le_rfl
    · simp
  have hlower_bound :
      ∀ r : ℕ, (randomMacroMeasure n) (badLower r) ≤ ENNReal.ofReal (tailBound r) := by
    intro r; dsimp only [badLower, tailBound]; split_ifs with hr
    · have hreal := measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial (δ := (r : ℝ)⁻¹)
        (hasLaw_slice_ncard (n := n) hr) (by positivity)
      rw [measureReal_def] at hreal; rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal (hreal.trans (Real.exp_le_exp.mpr ?_))
      rw [coe_probAtLength]
      have hpos : 0 ≤ ((n ^ r : ℕ) : ℝ) / ((r : ℝ) ^ 2 * Real.log (Real.exp 1 + r)) := by
        have := log_exp_one_add_pos r; positivity
      have heq1 : -(1 / Real.log (Real.exp 1 + r) * ((n ^ r : ℕ) : ℝ)) * ((r : ℝ)⁻¹) ^ 2 / 2 =
          -(((n ^ r : ℕ) : ℝ) / ((r : ℝ) ^ 2 * Real.log (Real.exp 1 + r))) / 2 := by ring
      have heq2 : -(((n ^ r : ℕ) : ℝ) / (3 * (r : ℝ) ^ 2 * Real.log (Real.exp 1 + r))) =
          -(((n ^ r : ℕ) : ℝ) / ((r : ℝ) ^ 2 * Real.log (Real.exp 1 + r))) / 3 := by ring
      rw [heq1, heq2]; linarith
    · simp
  have hsummable : Summable tailBound := by
    have hlog_pos : 0 < Real.log (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; exact Real.log_pos (by linarith)
    have htend_inv : Filter.Tendsto
        (fun r : ℕ ↦ 6 * ((r : ℝ) + 1) ^ 4 * Real.exp (-(Real.log (n : ℝ)) * (r : ℝ)))
        Filter.atTop (nhds 0) := by
      have h1 :=
        (tendsto_const_nhds (x := (6 : ℝ))).mul (tendsto_pow_add_one_mul_exp_neg 4 hlog_pos)
      rw [mul_zero] at h1; exact h1.congr fun r ↦ by ring
    refine summable_of_eventually_le_exp_neg (fun _ ↦ Real.exp_nonneg _) ?_
    filter_upwards [htend_inv.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      Filter.eventually_ge_atTop 2] with r hr_lt hr2
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hlog_pos' := log_exp_one_add_pos r
    have hlog_le : Real.log (Real.exp 1 + r) ≤ 2 * ((r : ℝ) + 1) := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hsub1 := Real.log_le_sub_one_of_pos (x := Real.exp 1 + r) (by positivity)
      linarith [show (0 : ℝ) < 1 from zero_lt_one]
    have hpow3 : (r : ℝ) ^ 3 ≤ ((r : ℝ) + 1) ^ 3 := pow_le_pow_left₀ hr0 (by linarith) 3
    have hden_le : 3 * (r : ℝ) ^ 2 * Real.log (Real.exp 1 + r) * (r : ℝ) ≤
        6 * ((r : ℝ) + 1) ^ 4 := by
      calc 3 * (r : ℝ) ^ 2 * Real.log (Real.exp 1 + r) * (r : ℝ)
          ≤ 3 * (r : ℝ) ^ 2 * (2 * ((r : ℝ) + 1)) * (r : ℝ) := by gcongr
        _ = 6 * (r : ℝ) ^ 3 * ((r : ℝ) + 1) := by ring
        _ ≤ 6 * ((r : ℝ) + 1) ^ 3 * ((r : ℝ) + 1) := by gcongr
        _ = 6 * ((r : ℝ) + 1) ^ 4 := by ring
    have hexp_eq : ((n ^ r : ℕ) : ℝ) = (Real.exp (-(Real.log (n : ℝ)) * (r : ℝ)))⁻¹ := by
      rw [Nat.cast_pow, neg_mul, Real.exp_neg, inv_inv, mul_comm, Real.exp_nat_mul,
        Real.exp_log (by positivity)]
    have hinv1 : Real.exp (-(Real.log (n : ℝ)) * (r : ℝ)) ≤ (6 * ((r : ℝ) + 1) ^ 4)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]; linarith
    have h1 : 3 * (r : ℝ) ^ 2 * Real.log (Real.exp 1 + r) * (r : ℝ) ≤ ((n ^ r : ℕ) : ℝ) := by
      rw [hexp_eq]
      exact le_inv_of_le_inv₀ (Real.exp_pos _) (hinv1.trans (inv_anti₀ (by positivity) hden_le))
    dsimp only [tailBound]; refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ (by positivity : 0 < 3 * (r : ℝ) ^ 2 * Real.log (Real.exp 1 + r))]
    exact h1.trans_eq' (by ring)
  have hae_upper := ae_eventually_notMem_of_bound (randomMacroMeasure n) badUpper _
    (fun _ ↦ Real.exp_nonneg _) hsummable hupper_bound
  have hae_lower := ae_eventually_notMem_of_bound (randomMacroMeasure n) badLower _
    (fun _ ↦ Real.exp_nonneg _) hsummable hlower_bound
  have hae_sub : ∀ᵐ ω ∂randomMacroMeasure n, ∀ r : ℕ, ω r ⊆ lengthSlice n r :=
    ae_all_iff.mpr fun r ↦
      ((hasLaw_eval_randomMacroMeasure n r).ae_iff (by fun_prop)).2 setBernoulli_ae_subset
  filter_upwards [hae_upper, hae_lower, hae_sub] with ω hω_up hω_lo hω_sub
  filter_upwards [hω_up, hω_lo, Filter.eventually_ge_atTop 2] with r hr_up hr_lo hr2
  simp only [badUpper, hr2, ↓reduceIte, Set.mem_ofPred_eq, not_le] at hr_up
  simp only [badLower, hr2, ↓reduceIte, Set.mem_ofPred_eq, not_le] at hr_lo
  have himg_eq : randomMacroSet ω ∩ freeSphere n r = Subtype.val '' (ω r) := by
    ext w; constructor
    · rintro ⟨hw_rand, hw_sph⟩
      rw [mem_randomMacroSet_iff] at hw_rand; rw [mem_freeSphere_iff] at hw_sph
      obtain ⟨hw2, hw_mem⟩ := hw_rand
      refine ⟨⟨w, hw2⟩, ?_, rfl⟩
      have heq : (⟨w, hw2⟩ : LongWord n) = ⟨w, hw_sph ▸ hr2⟩ := Subtype.ext rfl
      rw [heq]; exact hw_sph ▸ hw_mem
    · rintro ⟨u, hu_mem, rfl⟩
      have hu_len : freeLength u.1 = r := mem_lengthSlice_iff.mp (hω_sub r hu_mem)
      refine ⟨?_, hu_len⟩
      rw [mem_randomMacroSet_iff]; refine ⟨u.2, ?_⟩
      rw [hu_len]; exact hu_mem
  have hcard_eq : (randomMacroSet ω ∩ freeSphere n r).ncard = (ω r).ncard := by
    rw [himg_eq, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hrhs : (probAtLength r : ℝ) * ((n ^ r : ℕ) : ℝ) =
      ((n ^ r : ℕ) : ℝ) / Real.log (Real.exp 1 + r) := by rw [coe_probAtLength]; ring
  rw [hcard_eq]; rw [hrhs] at hr_up hr_lo
  exact ⟨hr_lo.le, hr_up.le⟩

/-- Almost sure upper bound `|(randomMacroSet ω ∩ freeSphere n r)| ≤ 2 * n^r / log(e + r)`
for `n ≥ 2` and sufficiently large `r`. -/
theorem ae_eventually_randomMacro_density {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ ω ∂randomMacroMeasure n, ∀ᶠ r in Filter.atTop,
      ((randomMacroSet ω ∩ freeSphere n r).ncard : ℝ) ≤
        2 * ((n ^ r : ℕ) : ℝ) / Real.log (Real.exp 1 + r) := by
  filter_upwards [ae_eventually_randomMacro_two_sided_density hn] with ω hω
  filter_upwards [hω, Filter.eventually_ge_atTop 2] with r ⟨_, hup⟩ hr2
  have hinv_le : (r : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ r by omega))
  have hmu_nn : 0 ≤ ((n ^ r : ℕ) : ℝ) / Real.log (Real.exp 1 + r) := by
    have := log_exp_one_add_pos r; positivity
  calc ((randomMacroSet ω ∩ freeSphere n r).ncard : ℝ)
      ≤ (1 + (r : ℝ)⁻¹) * (((n ^ r : ℕ) : ℝ) / Real.log (Real.exp 1 + r)) := hup
    _ ≤ 2 * (((n ^ r : ℕ) : ℝ) / Real.log (Real.exp 1 + r)) :=
        mul_le_mul_of_nonneg_right (by linarith) hmu_nn
    _ = 2 * ((n ^ r : ℕ) : ℝ) / Real.log (Real.exp 1 + r) := by ring

private theorem tendsto_logPeriodic_mul_log_div_pow_zero {n : ℕ} {B : ℝ}
    (hn : 2 ≤ n) (hB : 0 ≤ B) :
    Filter.Tendsto
      (fun r : ℕ ↦ ((logPeriodicSet n B ∩ freeSphere n r).ncard : ℝ) *
        Real.log (Real.exp 1 + r) / ((n ^ r : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (B * Real.log n + 2)
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; exact Real.log_pos (by linarith)
  let A : ℝ := (B + 1) * (3 : ℝ) ^ m
  have htop : Filter.Tendsto (fun r : ℕ ↦ A * ((r : ℝ) + 1) ^ m * Real.exp (-Real.log n * r))
      Filter.atTop (nhds 0) := by
    have h1 := (tendsto_const_nhds (x := A)).mul (tendsto_pow_add_one_mul_exp_neg m hlog_pos)
    rw [mul_zero] at h1; exact h1.congr fun r ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
    (fun r ↦ by have := log_exp_one_add_pos r; positivity) (fun r ↦ ?_)
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have her_le : Real.exp 1 + (r : ℝ) ≤ 3 * ((r : ℝ) + 1) := by linarith [Real.exp_one_lt_d9]
  have her_ge1 : (1 : ℝ) ≤ Real.exp 1 + (r : ℝ) := by have := Real.one_le_exp zero_le_one; linarith
  have hlog_pos' := log_exp_one_add_pos r
  have hlog_le : Real.log (Real.exp 1 + r) ≤ Real.exp 1 + r :=
    (Real.log_le_sub_one_of_pos (x := Real.exp 1 + r) (by positivity)).trans (by linarith)
  have hrpow_le : (Real.exp 1 + r) ^ (B * Real.log n + 2) ≤ (Real.exp 1 + r) ^ m := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le her_ge1 hm
  have hprod_le :
      (B * Real.log (Real.exp 1 + r)) * (Real.exp 1 + r) ^ (B * Real.log n) *
        Real.log (Real.exp 1 + r) ≤ A * ((r : ℝ) + 1) ^ m := by
    calc (B * Real.log (Real.exp 1 + r)) * (Real.exp 1 + r) ^ (B * Real.log n) *
          Real.log (Real.exp 1 + r)
        ≤ ((B + 1) * (Real.exp 1 + r)) * (Real.exp 1 + r) ^ (B * Real.log n) *
            (Real.exp 1 + r) := by
          have h1 : B * Real.log (Real.exp 1 + r) ≤ (B + 1) * (Real.exp 1 + r) := by nlinarith
          gcongr
      _ = (B + 1) * (Real.exp 1 + r) ^ (B * Real.log n + 2) := by
          rw [show B * Real.log n + 2 = (B * Real.log n + 1) + 1 by ring,
            Real.rpow_add_one (by positivity), Real.rpow_add_one (by positivity)]
          ring
      _ ≤ (B + 1) * (Real.exp 1 + r) ^ m := by gcongr
      _ ≤ (B + 1) * (3 * ((r : ℝ) + 1)) ^ m := by gcongr
      _ = A * ((r : ℝ) + 1) ^ m := by dsimp only [A]; rw [mul_pow]; ring
  have hexp_eq : (((n ^ r : ℕ) : ℝ))⁻¹ = Real.exp (-(Real.log (n : ℝ)) * (r : ℝ)) := by
    rw [Nat.cast_pow, neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul,
      Real.exp_log (by positivity)]
  rw [div_eq_mul_inv, hexp_eq]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (logPeriodic_sphere_ncard_le hn hB) hlog_pos'.le).trans hprod_le)
    (Real.exp_nonneg _)

private theorem tendsto_log_div_log_exp_add :
    Filter.Tendsto (fun r : ℕ ↦ Real.log (r : ℝ) / Real.log (Real.exp 1 + r))
      Filter.atTop (nhds 1) := by
  have hlog_inv : Filter.Tendsto (fun r : ℕ ↦ (Real.exp 1 / (r : ℝ)) / Real.log (r : ℝ))
      Filter.atTop (nhds 0) := by
    have hnum : Filter.Tendsto (fun r : ℕ ↦ Real.exp 1 * (r : ℝ)⁻¹) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := Real.exp 1)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hden : Filter.Tendsto (fun r : ℕ ↦ (Real.log (r : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop))
    simpa [div_eq_mul_inv, mul_zero] using hnum.mul hden
  have htop : Filter.Tendsto (fun r : ℕ ↦ 1 + (Real.exp 1 / (r : ℝ)) / Real.log (r : ℝ))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hlog_inv
  have hratio : Filter.Tendsto (fun r : ℕ ↦ Real.log (Real.exp 1 + r) / Real.log r)
      Filter.atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with r hr2
      have hlogr_pos : 0 < Real.log (r : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < r))
      have hle : Real.log (r : ℝ) ≤ Real.log (Real.exp 1 + r) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by linarith [Real.exp_pos 1])
      exact (le_div_iff₀ hlogr_pos).mpr (by simpa using hle)
    · filter_upwards [Filter.eventually_ge_atTop 2] with r hr2
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogr_pos : 0 < Real.log (r : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < r))
      have h1 : Real.log (Real.exp 1 + r) =
          Real.log (r : ℝ) + Real.log (1 + Real.exp 1 / (r : ℝ)) := by
        rw [← Real.log_mul hr_pos.ne' (by positivity)]; congr 1; field_simp; ring
      have h2 : Real.log (1 + Real.exp 1 / (r : ℝ)) ≤ Real.exp 1 / (r : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      rw [h1, add_div, div_self hlogr_pos.ne']
      exact add_le_add le_rfl (div_le_div_of_nonneg_right h2 hlogr_pos.le)
  have hinv := hratio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  rw [inv_one] at hinv
  exact hinv.congr fun r ↦ by rw [inv_div]

/-- Almost sure exact asymptotic sphere density: for `n ≥ 2` and `B ≥ 0`, under
`randomMacroMeasure n`, almost surely `M(ω) = logPeriodicSet n B ∪ randomMacroSet ω` satisfies:
1. `|(M ∩ S_r)| / (n^r / log(e + r)) → 1` as `r → ∞`,
2. `(|(M ∩ S_r)| / |S_r|) / (1 / log r) → 1` as `r → ∞` (`~ 1 / log r`),
3. `(|(M ∩ S_r)| / |S_r|) / (2 / log r)` does NOT converge to `1` (converging to `1 / 2`), and
4. `|(M ∩ S_r)| / (2 n^r / log r)` does NOT converge to `1` (converging to `1 / 2`). -/
theorem ae_randomMacro_asymptotic_density {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᵐ ω ∂randomMacroMeasure n,
      let M : Set (FreeMonoid (Fin n)) := logPeriodicSet n B ∪ randomMacroSet ω
      Filter.Tendsto
        (fun r : ℕ ↦ ((M ∩ freeSphere n r).ncard : ℝ) /
          (((n ^ r : ℕ) : ℝ) / Real.log (Real.exp 1 + r)))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun r : ℕ ↦
          (((M ∩ freeSphere n r).ncard : ℝ) / ((freeSphere n r).ncard : ℝ)) /
            (1 / Real.log r))
        Filter.atTop (nhds 1) ∧
      ¬ Filter.Tendsto
        (fun r : ℕ ↦
          (((M ∩ freeSphere n r).ncard : ℝ) / ((freeSphere n r).ncard : ℝ)) /
            (2 / Real.log r))
        Filter.atTop (nhds 1) ∧
      ¬ Filter.Tendsto
        (fun r : ℕ ↦ ((M ∩ freeSphere n r).ncard : ℝ) / (2 * ((n ^ r : ℕ) : ℝ) / Real.log r))
        Filter.atTop (nhds 1) := by
  filter_upwards [ae_eventually_randomMacro_two_sided_density hn] with ω hω
  let M : Set (FreeMonoid (Fin n)) := logPeriodicSet n B ∪ randomMacroSet ω
  have hinv_tend : Filter.Tendsto (fun r : ℕ ↦ ((r : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht1 : Filter.Tendsto
      (fun r : ℕ ↦ ((M ∩ freeSphere n r).ncard : ℝ) /
        (((n ^ r : ℕ) : ℝ) / Real.log (Real.exp 1 + r)))
      Filter.atTop (nhds 1) := by
    have hlo_tend : Filter.Tendsto (fun r : ℕ ↦ 1 - (r : ℝ)⁻¹) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_tend
    have hhi_tend : Filter.Tendsto
        (fun r : ℕ ↦ ((logPeriodicSet n B ∩ freeSphere n r).ncard : ℝ) *
          Real.log (Real.exp 1 + r) / ((n ^ r : ℕ) : ℝ) + (1 + (r : ℝ)⁻¹))
        Filter.atTop (nhds 1) := by
      have h1 := (tendsto_logPeriodic_mul_log_div_pow_zero hn hB).add
        ((tendsto_const_nhds (x := (1 : ℝ))).add hinv_tend)
      simpa using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend ?_ ?_
    · filter_upwards [hω, Filter.eventually_ge_atTop 2] with r ⟨hlo, _⟩ hr2
      have hfin : (M ∩ freeSphere n r).Finite :=
        (freeSphere_finite n r).subset Set.inter_subset_right
      have hcard_ge : ((randomMacroSet ω ∩ freeSphere n r).ncard : ℝ) ≤
          ((M ∩ freeSphere n r).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard
          (Set.inter_subset_inter_left (freeSphere n r) Set.subset_union_right) hfin
      have hlog_pos := log_exp_one_add_pos r
      have hmu_pos : 0 < ((n ^ r : ℕ) : ℝ) / Real.log (Real.exp 1 + r) := by positivity
      exact (le_div_iff₀ hmu_pos).mpr (hlo.trans hcard_ge)
    · filter_upwards [hω, Filter.eventually_ge_atTop 2] with r ⟨_, hup⟩ hr2
      have hcard_le : ((M ∩ freeSphere n r).ncard : ℝ) ≤
          ((logPeriodicSet n B ∩ freeSphere n r).ncard : ℝ) +
            ((randomMacroSet ω ∩ freeSphere n r).ncard : ℝ) := by
        rw [show M ∩ freeSphere n r =
          (logPeriodicSet n B ∩ freeSphere n r) ∪ (randomMacroSet ω ∩ freeSphere n r) from
          Set.union_inter_distrib_right _ _ _]
        exact_mod_cast Set.ncard_union_le _ _
      have hlog_pos := log_exp_one_add_pos r
      have hmu_pos : 0 < ((n ^ r : ℕ) : ℝ) / Real.log (Real.exp 1 + r) := by positivity
      calc ((M ∩ freeSphere n r).ncard : ℝ) /
            (((n ^ r : ℕ) : ℝ) / Real.log (Real.exp 1 + r))
          ≤ (((logPeriodicSet n B ∩ freeSphere n r).ncard : ℝ) +
              ((randomMacroSet ω ∩ freeSphere n r).ncard : ℝ)) /
              (((n ^ r : ℕ) : ℝ) / Real.log (Real.exp 1 + r)) :=
            div_le_div_of_nonneg_right hcard_le hmu_pos.le
        _ = ((logPeriodicSet n B ∩ freeSphere n r).ncard : ℝ) *
              Real.log (Real.exp 1 + r) / ((n ^ r : ℕ) : ℝ) +
              ((randomMacroSet ω ∩ freeSphere n r).ncard : ℝ) /
                (((n ^ r : ℕ) : ℝ) / Real.log (Real.exp 1 + r)) := by
            rw [add_div, div_div_eq_mul_div]
        _ ≤ ((logPeriodicSet n B ∩ freeSphere n r).ncard : ℝ) *
              Real.log (Real.exp 1 + r) / ((n ^ r : ℕ) : ℝ) + (1 + (r : ℝ)⁻¹) :=
            add_le_add le_rfl ((div_le_iff₀ hmu_pos).mpr hup)
  have ht2 : Filter.Tendsto
      (fun r : ℕ ↦
        (((M ∩ freeSphere n r).ncard : ℝ) / ((freeSphere n r).ncard : ℝ)) /
          (1 / Real.log r))
      Filter.atTop (nhds 1) := by
    have hprod := ht1.mul tendsto_log_div_log_exp_add
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with r hr2
    have hlogr_ne : Real.log (r : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < r))).ne'
    have hloger_ne : Real.log (Real.exp 1 + r) ≠ 0 := (log_exp_one_add_pos r).ne'
    have hnr_ne : ((n ^ r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero r (by omega))
    rw [freeSphere_ncard]
    field_simp [hlogr_ne, hloger_ne, hnr_ne]
  have ht_half : Filter.Tendsto
      (fun r : ℕ ↦
        (((M ∩ freeSphere n r).ncard : ℝ) / ((freeSphere n r).ncard : ℝ)) /
          (2 / Real.log r))
      Filter.atTop (nhds (1 / 2)) := by
    have hscale := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ht2
    rw [mul_one] at hscale
    refine hscale.congr fun r ↦ ?_
    ring
  refine ⟨ht1, ht2, fun hbad ↦ ?_, fun hbad ↦ ?_⟩
  · have hEq : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique ht_half hbad
    norm_num at hEq
  · have ht_half' : Filter.Tendsto
        (fun r : ℕ ↦ ((M ∩ freeSphere n r).ncard : ℝ) / (2 * ((n ^ r : ℕ) : ℝ) / Real.log r))
        Filter.atTop (nhds (1 / 2)) :=
      ht_half.congr fun r ↦ by rw [freeSphere_ncard]; ring
    have hEq : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique ht_half' hbad
    norm_num at hEq

end Papers.arxiv_2603_20396
