module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satya N. Majumdar, Sanjib Sabhapandit,
   Gregory Schehr, "Emergence of Correlations Between Records and Maximum in Random Time
   Series", arXiv:2610.23217 (v1), https://arxiv.org/abs/2610.23217. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23217.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Continuous i.i.d. Record and Maximum Statistics

This module formalizes the continuous i.i.d. (`q = 0`) results of Majumdar, Sabhapandit, and
Schehr (`arXiv:2610.23217v1`, `Draft_prl_sub.tex`, lines 57–58, 98–136):

1. **Mean number of records**: `E[K_n] = H_n = ∑_{j=1}^{n} 1/j` for any i.i.d. atomless real
   sequence (`integral_recordCount_eq_harmonic`).
2. **Independence and zero covariance**: for every `n ≥ 1`, `recordCount` and `prefixMax` are
   independent (`indepFun_recordCount_prefixMax`), their joint CDF factorizes
   (`probReal_recordCount_and_prefixMax_le`, `\label{eq_indep}`), and their covariance vanishes for
   any i.i.d. atomless real-valued sequence and all `n : ℕ`
   (`covariance_prefixMax_recordCount_eq_zero`, and `recordMaxCov_eq_zero_of_continuous` for
   `C_0(n) = 0`).
3. **Stirling distribution and generating functions**: the marginal record count follows
   `P(K_n = k) = [n k] / n!` (`probReal_recordCount_eq_stirlingFirst`), with logarithmic
   generating function `∑_{n ≥ 0} ([n k] / n!) u^n = (-ln(1 - u))^k / k!`
   (`hasSum_stirlingFirst_pow_log`) and marginal record-count GF (`hasSum_recordCount_gf`). For an
   arbitrary real-line CDF `F` differentiable at `M` with derivative `f M`, we prove the joint CDF
   GF (`hasSum_jointCdf_gf`), the joint density GF (`hasSum_jpdf_gf`, `\label{JPDF_GF}`), the
   derivative identities (`hasDerivAt_probReal_recordCount_and_prefixMax_le`,
   `hasSum_deriv_probReal_recordCount_and_prefixMax_le_gf`), the marginal maximum PDF and its GF
   (`hasDerivAt_probReal_prefixMax_le`, `hasSum_prefixMax_pdf_gf`), summing `\label{JPDF_GF}` over
   `k ≥ 1` (`hasSum_jpdf_gf_sum_k`), and the product-of-marginals GF matching `\label{JPDF_GF}`
   (`hasSum_prod_marginal_gf`).

## Main declarations

- `Papers.«arxiv-2610.23217».integral_recordCount_eq_harmonic`
- `Papers.«arxiv-2610.23217».indepFun_recordCount_prefixMax`
- `Papers.«arxiv-2610.23217».probReal_recordCount_and_prefixMax_le`
- `Papers.«arxiv-2610.23217».covariance_prefixMax_recordCount_eq_zero`
- `Papers.«arxiv-2610.23217».recordMaxCov_eq_zero_of_continuous`
- `Papers.«arxiv-2610.23217».probReal_recordCount_eq_stirlingFirst`
- `Papers.«arxiv-2610.23217».probReal_prefixMax_le`
- `Papers.«arxiv-2610.23217».hasSum_stirlingFirst_pow_log`
- `Papers.«arxiv-2610.23217».hasSum_jointCdf_gf`
- `Papers.«arxiv-2610.23217».hasSum_jpdf_gf`
- `Papers.«arxiv-2610.23217».hasDerivAt_probReal_recordCount_and_prefixMax_le`
- `Papers.«arxiv-2610.23217».hasSum_deriv_probReal_recordCount_and_prefixMax_le_gf`
- `Papers.«arxiv-2610.23217».hasSum_recordCount_gf`
- `Papers.«arxiv-2610.23217».hasDerivAt_probReal_prefixMax_le`
- `Papers.«arxiv-2610.23217».hasSum_prefixMax_pdf_gf`
- `Papers.«arxiv-2610.23217».hasSum_jpdf_gf_sum_k`
- `Papers.«arxiv-2610.23217».hasSum_prod_marginal_gf`

## Source correspondence

- `Draft_prl_sub.tex`, lines 57–58, 101–102, 135 (`E[K_n] = H_n` and `C_0(n) = 0`):
  `integral_recordCount_eq_harmonic`, `covariance_prefixMax_recordCount_eq_zero`,
  `recordMaxCov_eq_zero_of_continuous`.
- `Draft_prl_sub.tex`, lines 127–135 (`\label{JPDF_GF}`, `\label{eq_indep}`):
  `indepFun_recordCount_prefixMax`, `probReal_recordCount_and_prefixMax_le`,
  `probReal_recordCount_eq_stirlingFirst`, `probReal_prefixMax_le`,
  `hasSum_stirlingFirst_pow_log`, `hasSum_jointCdf_gf`, `hasSum_jpdf_gf`,
  `hasDerivAt_probReal_recordCount_and_prefixMax_le`,
  `hasSum_deriv_probReal_recordCount_and_prefixMax_le_gf`, `hasSum_recordCount_gf`,
  `hasDerivAt_probReal_prefixMax_le`, `hasSum_prefixMax_pdf_gf`, `hasSum_jpdf_gf_sum_k`,
  `hasSum_prod_marginal_gf`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2610_23217

/-! ### 1. Measurability and Integrability Helpers for Record Counts -/

private theorem integrable_finset_range_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} (n : ℕ) (hf : ∀ j < n, Integrable (f j) P) :
    Integrable (fun ω ↦ ∑ j ∈ Finset.range n, f j ω) P := by
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : (fun ω ↦ ∑ j ∈ Finset.range (n + 1), f j ω) =
        (fun ω ↦ ∑ j ∈ Finset.range n, f j ω) + f n := by
      funext ω
      simp [Finset.sum_range_succ]
    rw [heq]
    exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf n (Nat.lt_succ_self n))

private theorem integral_finset_range_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} (n : ℕ) (hf : ∀ j < n, Integrable (f j) P) :
    ∫ ω, (∑ j ∈ Finset.range n, f j ω) ∂P = ∑ j ∈ Finset.range n, ∫ ω, f j ω ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [MeasureTheory.integral_add (integrable_finset_range_sum n fun j hj ↦
        hf j (Nat.lt_succ_of_lt hj)) (hf n (Nat.lt_succ_self n)),
      ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)]

private theorem nullMeasurableSet_isStrictRecord
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (j : ℕ) :
    NullMeasurableSet {ω | ProbabilityTheory.IsStrictRecord (fun m ↦ X m ω) j} P := by
  have heq : {ω | ProbabilityTheory.IsStrictRecord (fun m ↦ X m ω) j} =
      ⋂ m ∈ Finset.range j, {ω | X m ω < X j ω} := by
    ext ω
    simp [ProbabilityTheory.isStrictRecord_iff, Finset.mem_range]
  rw [heq]
  exact NullMeasurableSet.biInter (Finset.finite_toSet (Finset.range j)).countable fun m _ ↦
    nullMeasurableSet_lt (hX m) (hX j)

private theorem integrable_recordIndicator_real
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (j : ℕ) :
    Integrable (fun ω ↦ (ProbabilityTheory.recordIndicator (fun m ↦ X m ω) j : ℝ)) P := by
  obtain ⟨t, ht_meas, ht_ae⟩ := nullMeasurableSet_isStrictRecord hX j
  refine ((integrable_const (1 : ℝ)).indicator ht_meas).congr ?_
  filter_upwards [ht_ae] with ω hω
  have hiff : ω ∈ t ↔ ProbabilityTheory.IsStrictRecord (fun m ↦ X m ω) j := hω.symm
  by_cases hr : ProbabilityTheory.IsStrictRecord (fun m ↦ X m ω) j
  · simp [Set.indicator_of_mem (hiff.mpr hr),
      (ProbabilityTheory.recordIndicator_eq_one_iff _ _).mpr hr]
  · simp [Set.indicator_of_notMem (mt hiff.mp hr),
      (ProbabilityTheory.recordIndicator_eq_zero_iff _ _).mpr hr]

private theorem integral_recordIndicator_real
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (j : ℕ) :
    ∫ ω, (ProbabilityTheory.recordIndicator (fun m ↦ X m ω) j : ℝ) ∂P =
      P.real {ω | ProbabilityTheory.IsStrictRecord (fun m ↦ X m ω) j} := by
  obtain ⟨t, ht_meas, ht_ae⟩ := nullMeasurableSet_isStrictRecord hX j
  have hae : (fun ω ↦ (ProbabilityTheory.recordIndicator (fun m ↦ X m ω) j : ℝ)) =ᵐ[P]
      t.indicator 1 := by
    filter_upwards [ht_ae] with ω hω
    have hiff : ω ∈ t ↔ ProbabilityTheory.IsStrictRecord (fun m ↦ X m ω) j := hω.symm
    by_cases hr : ProbabilityTheory.IsStrictRecord (fun m ↦ X m ω) j
    · simp [Set.indicator_of_mem (hiff.mpr hr),
        (ProbabilityTheory.recordIndicator_eq_one_iff _ _).mpr hr]
    · simp [Set.indicator_of_notMem (mt hiff.mp hr),
        (ProbabilityTheory.recordIndicator_eq_zero_iff _ _).mpr hr]
  rw [integral_congr_ae hae, integral_indicator_one ht_meas, measureReal_def,
    ← measure_congr ht_ae, measureReal_def]

private theorem recordCount_le (Y : ℕ → ℝ) (n : ℕ) : recordCount Y n ≤ n := by
  rw [recordCount_def]
  calc ∑ j ∈ Finset.range n, ProbabilityTheory.recordIndicator Y j
      ≤ ∑ _j ∈ Finset.range n, 1 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [ProbabilityTheory.recordIndicator_def]
        split_ifs <;> omega
    _ = n := by simp

private theorem nullMeasurableSet_recordCount_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (n k : ℕ) :
    NullMeasurableSet {ω | recordCount (fun m ↦ X m ω) n = k} P := by
  classical
  let A : ℕ → Set Ω := fun m ↦ {ω | ProbabilityTheory.IsStrictRecord (fun i ↦ X i ω) m}
  let atom : Finset ℕ → Set Ω := fun S ↦
    (⋂ m ∈ S, A m) ∩ (⋂ m ∈ (Finset.range n \ S), (A m)ᶜ)
  have hatom : ∀ S : Finset ℕ, NullMeasurableSet (atom S) P := by
    intro S
    refine NullMeasurableSet.inter ?_ ?_
    · exact NullMeasurableSet.biInter (Finset.finite_toSet S).countable fun m _ ↦
        nullMeasurableSet_isStrictRecord hX m
    · exact NullMeasurableSet.biInter (Finset.finite_toSet (Finset.range n \ S)).countable
        fun m _ ↦ (nullMeasurableSet_isStrictRecord hX m).compl
  let fam := (Finset.range n).powerset.filter (fun S ↦ S.card = k)
  have heq : {ω | recordCount (fun m ↦ X m ω) n = k} = ⋃ S ∈ fam, atom S := by
    ext ω
    simp only [fam, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
      exists_prop]
    let Sω := (Finset.range n).filter (fun m ↦ ProbabilityTheory.IsStrictRecord (fun i ↦ X i ω) m)
    have hcard : recordCount (fun m ↦ X m ω) n = Sω.card := by
      rw [recordCount_def, Finset.card_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [ProbabilityTheory.recordIndicator_def]
    constructor
    · intro hk
      refine ⟨Sω, ⟨Finset.filter_subset _ _, hcard ▸ hk⟩, ?_⟩
      simp only [atom, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Sω,
        Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun m hm ↦ hm.2, fun m hm hA ↦ hm.2 ⟨hm.1, hA⟩⟩
    · rintro ⟨S, ⟨hsub, hScard⟩, hmem⟩
      simp only [atom, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Finset.mem_sdiff] at hmem
      have hSSω : S = Sω := by
        ext m
        simp only [Sω, Finset.mem_filter]
        refine ⟨fun hm ↦ ⟨hsub hm, hmem.1 m hm⟩, fun ⟨hmr, hA⟩ ↦ ?_⟩
        by_contra hnot
        exact hmem.2 m ⟨hmr, hnot⟩ hA
      rw [hcard, ← hSSω, hScard]
  rw [heq]
  exact NullMeasurableSet.biUnion (Finset.finite_toSet fam).countable fun S _ ↦ hatom S

private theorem integrable_recordCount_real
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (n : ℕ) :
    Integrable (fun ω ↦ (recordCount (fun m ↦ X m ω) n : ℝ)) P := by
  have heq : (fun ω ↦ (recordCount (fun m ↦ X m ω) n : ℝ)) =
      fun ω ↦ ∑ j ∈ Finset.range n, (ProbabilityTheory.recordIndicator (fun m ↦ X m ω) j : ℝ) := by
    funext ω
    rw [recordCount_def, Nat.cast_sum]
  rw [heq]
  exact integrable_finset_range_sum n fun j _ ↦ integrable_recordIndicator_real hX j

/-! ### 2. Mean Number of Records (`H_n`) -/

/-- For an i.i.d. atomless real sequence `X`, the expected number of strict records among the first
`n` entries equals the `n`-th harmonic number `H_n = ∑_{j=1}^n 1/j` (`Draft_prl_sub.tex`,
line 101). -/
theorem integral_recordCount_eq_harmonic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (n : ℕ) :
    ∫ ω, (recordCount (fun m ↦ X m ω) n : ℝ) ∂P = (harmonic n : ℝ) := by
  have hX : ∀ j, AEMeasurable (X j) P := fun j ↦ (hid j).aemeasurable_fst
  have heq : (fun ω ↦ (recordCount (fun m ↦ X m ω) n : ℝ)) =
      fun ω ↦ ∑ j ∈ Finset.range n, (ProbabilityTheory.recordIndicator (fun m ↦ X m ω) j : ℝ) := by
    funext ω
    rw [recordCount_def, Nat.cast_sum]
  rw [heq, integral_finset_range_sum n fun j _ ↦ integrable_recordIndicator_real hX j]
  simp_rw [integral_recordIndicator_real hX,
    ProbabilityTheory.probReal_isStrictRecord_of_iIndepFun_noAtoms hind hid]
  simp [harmonic]

/-! ### 3. Independence of `recordCount` and `prefixMax`, and Zero Covariance (`q = 0`) -/

/-- For an i.i.d. atomless real sequence `X` and every `n ≥ 1`, the number of strict records
`recordCount (X · ω) n` and the global maximum `prefixMax (X · ω) n` are statistically
independent (`Draft_prl_sub.tex`, `\label{eq_indep}`). -/
theorem indepFun_recordCount_prefixMax
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] {n : ℕ} (hn : 1 ≤ n) :
    IndepFun (fun ω ↦ recordCount (fun m ↦ X m ω) n)
      (fun ω ↦ prefixMax (fun m ↦ X m ω) n) P := by
  have h0 := ProbabilityTheory.indepFun_recordIndicators_prefixMax_of_iIndepFun_noAtoms hind hid hn
  have hcomp := h0.comp (φ := fun v : Fin n → ℕ ↦ ∑ k : Fin n, v k) (ψ := id)
    Measurable.of_discrete measurable_id
  refine hcomp.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  · dsimp only [Function.comp_apply]
    rw [Fin.sum_univ_eq_sum_range, recordCount_def]
  · dsimp only [Function.comp_apply, id_eq]
    rw [prefixMax_of_pos _ (by omega)]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      exact Finset.le_sup' (fun m ↦ X m ω) (Finset.mem_range.mpr i.2)
    · refine Finset.sup'_le _ _ fun m hm ↦ ?_
      exact Finset.le_sup' (fun i : Fin n ↦ X i.1 ω) (Finset.mem_univ ⟨m, Finset.mem_range.mp hm⟩)

/-- Joint cumulative distribution factorization `P(K_n = k, M_n ≤ M) = P(K_n = k) P(M_n ≤ M)`
for an i.i.d. atomless real sequence and `n ≥ 1` (`Draft_prl_sub.tex`, `\label{eq_indep}`). -/
theorem probReal_recordCount_and_prefixMax_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (M : ℝ) :
    P.real {ω | recordCount (fun m ↦ X m ω) n = k ∧ prefixMax (fun m ↦ X m ω) n ≤ M} =
      P.real {ω | recordCount (fun m ↦ X m ω) n = k} *
        P.real {ω | prefixMax (fun m ↦ X m ω) n ≤ M} := by
  have hindep := indepFun_recordCount_prefixMax hind hid hn
  have hset : {ω | recordCount (fun m ↦ X m ω) n = k ∧ prefixMax (fun m ↦ X m ω) n ≤ M} =
      ((fun ω ↦ recordCount (fun m ↦ X m ω) n) ⁻¹' {k}) ∩
        ((fun ω ↦ prefixMax (fun m ↦ X m ω) n) ⁻¹' Set.Iic M) := by
    ext ω; simp
  rw [hset, measureReal_def,
    hindep.measure_inter_preimage_eq_mul (s := {k}) (t := Set.Iic M)
      (measurableSet_singleton k) measurableSet_Iic,
    ENNReal.toReal_mul, measureReal_def, measureReal_def]
  rfl

/-- Vanishing covariance `Cov(M_n, K_n) = 0` for any i.i.d. atomless real-valued sequence `X`
and all `n : ℕ` without any positivity hypothesis (`Draft_prl_sub.tex`, lines 57–58, 102, 135). -/
theorem covariance_prefixMax_recordCount_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (n : ℕ)
    (hint : Integrable (fun ω ↦ prefixMax (fun m ↦ X m ω) n) P) :
    ProbabilityTheory.covariance
      (fun ω ↦ prefixMax (fun m ↦ X m ω) n)
      (fun ω ↦ (recordCount (fun m ↦ X m ω) n : ℝ)) P = 0 := by
  cases n with
  | zero =>
    simp [prefixMax_zero, recordCount_zero]
  | succ k =>
    have hn : 1 ≤ k + 1 := Nat.succ_pos k
    have hX : ∀ j, AEMeasurable (X j) P := fun j ↦ (hid j).aemeasurable_fst
    have hindMK : IndepFun (fun ω ↦ prefixMax (fun m ↦ X m ω) (k + 1))
        (fun ω ↦ (recordCount (fun m ↦ X m ω) (k + 1) : ℝ)) P :=
      (indepFun_recordCount_prefixMax hind hid hn).symm.comp measurable_id Measurable.of_discrete
    have hintK : Integrable (fun ω ↦ (recordCount (fun m ↦ X m ω) (k + 1) : ℝ)) P :=
      integrable_recordCount_real hX (k + 1)
    rw [ProbabilityTheory.covariance]
    have hindShift :
        IndepFun
          (fun ω ↦ prefixMax (fun m ↦ X m ω) (k + 1) -
            ∫ ω', prefixMax (fun m ↦ X m ω') (k + 1) ∂P)
          (fun ω ↦ (recordCount (fun m ↦ X m ω) (k + 1) : ℝ) -
            ∫ ω', (recordCount (fun m ↦ X m ω') (k + 1) : ℝ) ∂P) P :=
      hindMK.comp (measurable_id.sub measurable_const) (measurable_id.sub measurable_const)
    have hintM' : Integrable
        (fun ω ↦ prefixMax (fun m ↦ X m ω) (k + 1) -
          ∫ ω', prefixMax (fun m ↦ X m ω') (k + 1) ∂P) P :=
      hint.sub (integrable_const _)
    have hintK' : Integrable
        (fun ω ↦ (recordCount (fun m ↦ X m ω) (k + 1) : ℝ) -
          ∫ ω', (recordCount (fun m ↦ X m ω') (k + 1) : ℝ) ∂P) P :=
      hintK.sub (integrable_const _)
    have hmul := hindShift.integral_mul_eq_mul_integral hintM'.aestronglyMeasurable
      hintK'.aestronglyMeasurable
    simp only [Pi.mul_apply] at hmul
    rw [hmul]
    have hzero : ∫ ω,
        ((recordCount (fun m ↦ X m ω) (k + 1) : ℝ) -
          ∫ ω', (recordCount (fun m ↦ X m ω') (k + 1) : ℝ) ∂P) ∂P = 0 := by
      rw [integral_sub hintK (integrable_const _), integral_const, probReal_univ, one_smul,
        sub_self]
    rw [hzero, mul_zero]

/-- Vanishing of the record-maximum covariance `C_0(n) = 0` for any continuous (`q = 0`) positive
i.i.d. sequence (`Draft_prl_sub.tex`, line 135). -/
theorem recordMaxCov_eq_zero_of_continuous
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] {n : ℕ} (hn : 1 ≤ n)
    (hint : Integrable (fun ω ↦ prefixMax (fun m ↦ X m ω) n) P)
    (hpos : ∀ᵐ ω ∂P, ∀ j < n, 0 < X j ω) :
    recordMaxCov P X n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have haeWK : (fun ω ↦ (wetRecordCount (fun j ↦ X j ω) (m + 1) : ℝ)) =ᵐ[P]
      fun ω ↦ (recordCount (fun j ↦ X j ω) (m + 1) : ℝ) := by
    filter_upwards [hpos] with ω hω
    exact congrArg Nat.cast (wetRecordCount_eq_recordCount_of_pos hω)
  rw [recordMaxCov_def, ProbabilityTheory.covariance]
  have haeInt :
      (fun ω ↦
        (prefixMax (fun j ↦ X j ω) (m + 1) - ∫ ω', prefixMax (fun j ↦ X j ω') (m + 1) ∂P) *
          ((wetRecordCount (fun j ↦ X j ω) (m + 1) : ℝ) -
            ∫ ω', (wetRecordCount (fun j ↦ X j ω') (m + 1) : ℝ) ∂P)) =ᵐ[P]
      fun ω ↦
        (prefixMax (fun j ↦ X j ω) (m + 1) - ∫ ω', prefixMax (fun j ↦ X j ω') (m + 1) ∂P) *
          ((recordCount (fun j ↦ X j ω) (m + 1) : ℝ) -
            ∫ ω', (recordCount (fun j ↦ X j ω') (m + 1) : ℝ) ∂P) := by
    have hmean : ∫ ω', (wetRecordCount (fun j ↦ X j ω') (m + 1) : ℝ) ∂P =
        ∫ ω', (recordCount (fun j ↦ X j ω') (m + 1) : ℝ) ∂P :=
      integral_congr_ae haeWK
    filter_upwards [haeWK] with ω hω
    rw [hω, hmean]
  rw [integral_congr_ae haeInt]
  exact covariance_prefixMax_recordCount_eq_zero hind hid (m + 1) hint

/-! ### 4. Stirling Distribution of `recordCount` and Generating Functions -/

private theorem prod_range_add_natCast (n : ℕ) (s : ℝ) :
    ∏ j ∈ Finset.range n, (s + (j : ℝ)) =
      ∑ j ∈ Finset.range (n + 1), (Nat.stirlingFirst n j : ℝ) * s ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hshift :
        ∑ j ∈ Finset.range (n + 1), (Nat.stirlingFirst n j : ℝ) * s ^ (j + 1) =
          ∑ j ∈ Finset.range (n + 2),
            (if j = 0 then (0 : ℝ) else (Nat.stirlingFirst n (j - 1) : ℝ)) * s ^ j := by
      rw [Finset.sum_range_succ'
        (fun j ↦ (if j = 0 then (0 : ℝ) else (Nat.stirlingFirst n (j - 1) : ℝ)) * s ^ j)
        (n + 1)]
      simp
    have hext :
        ∑ j ∈ Finset.range (n + 1), (Nat.stirlingFirst n j : ℝ) * s ^ j * (n : ℝ) =
          ∑ j ∈ Finset.range (n + 2), ((n : ℝ) * (Nat.stirlingFirst n j : ℝ)) * s ^ j := by
      rw [Finset.sum_range_succ
        (fun j ↦ ((n : ℝ) * (Nat.stirlingFirst n j : ℝ)) * s ^ j) (n + 1)]
      rw [Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.prod_range_succ, ih, mul_add, Finset.sum_mul, Finset.sum_mul]
    have hmul_s :
        ∑ j ∈ Finset.range (n + 1), (Nat.stirlingFirst n j : ℝ) * s ^ j * s =
          ∑ j ∈ Finset.range (n + 1), (Nat.stirlingFirst n j : ℝ) * s ^ (j + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul_s, hshift, hext, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases j with
    | zero =>
      cases n with
      | zero => simp
      | succ n => simp
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.stirlingFirst_succ_succ]
      push_cast
      ring

private theorem prod_range_natCast_add_one (n : ℕ) :
    ∏ j ∈ Finset.range n, ((j : ℝ) + 1) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

private theorem eval_sum_monomial (m : ℕ) (c : ℕ → ℝ) (s : ℝ) :
    (∑ j ∈ Finset.range m, Polynomial.monomial j (c j)).eval s =
      ∑ j ∈ Finset.range m, c j * s ^ j := by
  induction Finset.range m using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    simp [Finset.sum_insert ha, Polynomial.eval_add, ih]

private theorem coeff_sum_monomial (m : ℕ) (c : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range m, Polynomial.monomial j (c j)).coeff k =
      if k ∈ Finset.range m then c k else 0 := by
  induction Finset.range m using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, Polynomial.coeff_monomial, ih]
    simp only [Finset.mem_insert]
    by_cases hka : k = a
    · subst hka
      simp [ha]
    · simp [hka]

/-- Marginal distribution of the record count for i.i.d. atomless real random variables:
`P(K_n = k) = [n k] / n!` (`Draft_prl_sub.tex`, lines 131–135, `\cite{SM}`). -/
theorem probReal_recordCount_eq_stirlingFirst
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] (n k : ℕ) :
    P.real {ω | recordCount (fun m ↦ X m ω) n = k} =
      (Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ) := by
  by_cases hk : n < k
  · have hemp : {ω | recordCount (fun m ↦ X m ω) n = k} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hle := recordCount_le (fun m ↦ X m ω) n
      omega
    rw [hemp, measureReal_empty, Nat.stirlingFirst_eq_zero_of_lt hk]
    simp
  have hle : k ≤ n := Nat.not_lt.mp hk
  have hX : ∀ j, AEMeasurable (X j) P := fun j ↦ (hid j).aemeasurable_fst
  have hpoly : ∀ s : ℝ,
      ∑ j ∈ Finset.range (n + 1), P.real {ω | recordCount (fun m ↦ X m ω) n = j} * s ^ j =
        ∑ j ∈ Finset.range (n + 1),
          ((Nat.stirlingFirst n j : ℝ) / (n.factorial : ℝ)) * s ^ j := by
    intro s
    have hgf := ProbabilityTheory.integral_pow_recordCount_of_iIndepFun_noAtoms hind hid n s
    have hex : ∀ j : ℕ, ∃ t : Set Ω, MeasurableSet t ∧
        {ω | recordCount (fun m ↦ X m ω) n = j} =ᵐ[P] t :=
      fun j ↦ nullMeasurableSet_recordCount_eq hX n j
    choose T hT_meas hT_ae using hex
    have hae_all : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range (n + 1),
        (ω ∈ T j ↔ recordCount (fun m ↦ X m ω) n = j) := by
      have hball : ∀ᵐ ω ∂P, ∀ j ∈ (Finset.range (n + 1) : Set ℕ),
          (ω ∈ T j ↔ recordCount (fun m ↦ X m ω) n = j) := by
        rw [ae_ball_iff (Finset.finite_toSet (Finset.range (n + 1))).countable]
        intro j _
        filter_upwards [hT_ae j] with ω hω
        exact hω.symm
      filter_upwards [hball] with ω hω j hj
      exact hω j (Finset.mem_coe.mpr hj)
    have hlhs :
        ∫ ω, s ^ (∑ j ∈ Finset.range n, ProbabilityTheory.recordIndicator (fun m ↦ X m ω) j) ∂P =
          ∑ j ∈ Finset.range (n + 1),
            P.real {ω | recordCount (fun m ↦ X m ω) n = j} * s ^ j := by
      have hae_fn :
          (fun ω ↦ s ^ (∑ j ∈ Finset.range n, ProbabilityTheory.recordIndicator (fun m ↦ X m ω) j))
            =ᵐ[P] fun ω ↦ ∑ j ∈ Finset.range (n + 1), (T j).indicator (fun _ ↦ s ^ j) ω := by
        filter_upwards [hae_all] with ω hω
        rw [← recordCount_def]
        have hmem : recordCount (fun m ↦ X m ω) n ∈ Finset.range (n + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (recordCount_le _ n))
        symm
        calc ∑ j ∈ Finset.range (n + 1), (T j).indicator (fun _ ↦ s ^ j) ω
            = (T (recordCount (fun m ↦ X m ω) n)).indicator
                (fun _ ↦ s ^ (recordCount (fun m ↦ X m ω) n)) ω := by
              refine Finset.sum_eq_single (recordCount (fun m ↦ X m ω) n) ?_ (fun h ↦ absurd hmem h)
              intro j hj hne
              apply Set.indicator_of_notMem
              exact fun hmemT ↦ hne ((hω j hj).mp hmemT).symm
          _ = s ^ (recordCount (fun m ↦ X m ω) n) :=
              Set.indicator_of_mem ((hω _ hmem).mpr rfl) _
      rw [integral_congr_ae hae_fn,
        integral_finset_range_sum (n + 1) fun j _ ↦
          (integrable_const (s ^ j)).indicator (hT_meas j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_indicator_const (s ^ j) (hT_meas j), smul_eq_mul, measureReal_def,
        ← measure_congr (hT_ae j), measureReal_def]
    have hrhs :
        ∏ j ∈ Finset.range n, (1 + (s - 1) / ((j : ℝ) + 1)) =
          ∑ j ∈ Finset.range (n + 1),
            ((Nat.stirlingFirst n j : ℝ) / (n.factorial : ℝ)) * s ^ j := by
      have hterm : ∀ j ∈ Finset.range n,
          1 + (s - 1) / ((j : ℝ) + 1) = (s + (j : ℝ)) / ((j : ℝ) + 1) := by
        intro j _
        have hj : (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hj]
        ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, prod_range_add_natCast,
        prod_range_natCast_add_one, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [← hlhs, hgf, hrhs]
  let cP : ℕ → ℝ := fun j ↦ P.real {ω | recordCount (fun m ↦ X m ω) n = j}
  let cS : ℕ → ℝ := fun j ↦ (Nat.stirlingFirst n j : ℝ) / (n.factorial : ℝ)
  let p : Polynomial ℝ := ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (cP j)
  let q : Polynomial ℝ := ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (cS j)
  have hpq : p = q := by
    refine Polynomial.funext fun s ↦ ?_
    dsimp only [p, q]
    rw [eval_sum_monomial, eval_sum_monomial]
    exact hpoly s
  have hcoeff := congrArg (fun f : Polynomial ℝ ↦ f.coeff k) hpq
  dsimp only [p, q] at hcoeff
  rw [coeff_sum_monomial, coeff_sum_monomial] at hcoeff
  simpa [cP, cS, Finset.mem_range.mpr (Nat.lt_succ_of_le hle)] using hcoeff

/-- Marginal distribution of the global maximum `P(M_n ≤ M) = (P(X_0 ≤ M))^n` for an i.i.d.
sequence and `n ≥ 1`. -/
theorem probReal_prefixMax_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    {n : ℕ} (hn : 1 ≤ n) (M : ℝ) :
    P.real {ω | prefixMax (fun m ↦ X m ω) n ≤ M} =
      (P.real {ω | X 0 ω ≤ M}) ^ n := by
  have hset : {ω | prefixMax (fun m ↦ X m ω) n ≤ M} =
      ⋂ m ∈ Finset.range n, X m ⁻¹' Set.Iic M := by
    ext ω
    simp [prefixMax_le_iff (by omega : 0 < n), Finset.mem_range]
  rw [hset, measureReal_def]
  have hindMeas :=
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind)
      (Finset.range n) (sets := fun _ ↦ Set.Iic M) (fun _ _ ↦ measurableSet_Iic)
  rw [hindMeas, ENNReal.toReal_prod]
  have hterm : ∀ m ∈ Finset.range n,
      (P (X m ⁻¹' Set.Iic M)).toReal = P.real {ω | X 0 ω ≤ M} := by
    intro m _
    have hidm := (hid m).measure_mem_eq (measurableSet_Iic (a := M))
    change (P (X m ⁻¹' Set.Iic M)).toReal = (P (X 0 ⁻¹' Set.Iic M)).toReal
    rw [hidm]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]

private theorem stirlingFirst_le_factorial (n k : ℕ) : Nat.stirlingFirst n k ≤ n.factorial := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.stirlingFirst_succ_succ, Nat.factorial_succ]
      calc n * Nat.stirlingFirst n (k + 1) + Nat.stirlingFirst n k
          ≤ n * n.factorial + n.factorial := Nat.add_le_add (Nat.mul_le_mul_left n (ih (k + 1)))
            (ih k)
        _ = (n + 1) * n.factorial := by ring

private theorem summable_stirlingFirst_div_factorial_mul_pow (k : ℕ) {u : ℝ} (hu : |u| < 1) :
    Summable fun n ↦ ((Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ)) * u ^ n := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg u) hu) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hle : ((Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ)) ≤ 1 := by
    rw [div_le_one hfac]
    exact_mod_cast stirlingFirst_le_factorial n k
  have hnonneg : 0 ≤ (Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ) := by positivity
  rw [abs_of_nonneg hnonneg]
  calc ((Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ)) * |u| ^ n
      ≤ 1 * |u| ^ n := mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg u) n)
    _ = |u| ^ n := one_mul _

private theorem summable_stirlingFirst_succ_div_factorial_mul_pow (k : ℕ) {u : ℝ} (hu : |u| < 1) :
    Summable fun n ↦ ((Nat.stirlingFirst (n + 1) k : ℝ) / (n.factorial : ℝ)) * u ^ n := by
  have hgeom : Summable fun n : ℕ ↦ ((n : ℝ) + 1) * |u| ^ n := by
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (by simpa using hu : ‖|u|‖ < 1)
    have h2 := summable_geometric_of_lt_one (abs_nonneg u) hu
    simpa [add_mul] using h1.summable.add h2
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hle : ((Nat.stirlingFirst (n + 1) k : ℝ) / (n.factorial : ℝ)) ≤ (n : ℝ) + 1 := by
    rw [div_le_iff₀ hfac]
    have hnat : Nat.stirlingFirst (n + 1) k ≤ (n + 1) * n.factorial := by
      simpa [Nat.factorial_succ] using stirlingFirst_le_factorial (n + 1) k
    exact_mod_cast hnat
  have hnonneg : 0 ≤ (Nat.stirlingFirst (n + 1) k : ℝ) / (n.factorial : ℝ) := by positivity
  rw [abs_of_nonneg hnonneg]
  exact mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg u) n)

private theorem hasDerivAt_stirlingFirst_tsum (k : ℕ) {u : ℝ} (hu : |u| < 1) :
    HasDerivAt
      (fun z ↦ ∑' n, ((Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ)) * z ^ n)
      (∑' n, ((Nat.stirlingFirst (n + 1) k : ℝ) / (n.factorial : ℝ)) * u ^ n) u := by
  obtain ⟨r, hur, hr1⟩ := exists_between hu
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg u) hur
  have hr_norm : ‖r‖ < 1 := by simpa [abs_of_pos hr0] using hr1
  have hsum_m : Summable fun m : ℕ ↦ ((m : ℝ) + 1) * r ^ m := by
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr_norm
    have h2 := summable_geometric_of_lt_one hr0.le hr1
    simpa [add_mul] using h1.summable.add h2
  let uBound : ℕ → ℝ := fun n ↦ (n : ℝ) * r ^ (n - 1)
  have hsumBound : Summable uBound := by
    refine (summable_nat_add_iff 1).mp ?_
    simpa [uBound, Nat.cast_add, Nat.cast_one] using hsum_m
  have hderiv : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (-r) r →
      HasDerivAt (fun z ↦ ((Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ)) * z ^ n)
        (((Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ)) * ((n : ℝ) * y ^ (n - 1))) y := by
    intro n y _
    exact (hasDerivAt_pow n y).const_mul _
  have hbound : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (-r) r →
      ‖((Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ)) * ((n : ℝ) * y ^ (n - 1))‖ ≤ uBound n := by
    intro n y hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hle : ((Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ)) ≤ 1 := by
      rw [div_le_one hfac]
      exact_mod_cast stirlingFirst_le_factorial n k
    have hnonneg : 0 ≤ (Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ) := by positivity
    rw [abs_of_nonneg hnonneg, abs_of_nonneg (Nat.cast_nonneg n)]
    have hyabs : |y| ≤ r := le_of_lt (abs_lt.mpr hy)
    calc ((Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ)) * ((n : ℝ) * |y| ^ (n - 1))
        ≤ 1 * ((n : ℝ) * r ^ (n - 1)) :=
          mul_le_mul hle (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hyabs _)
            (Nat.cast_nonneg n)) (by positivity) zero_le_one
      _ = uBound n := one_mul _
  have hd := hasDerivAt_tsum_of_isPreconnected hsumBound isOpen_Ioo isPreconnected_Ioo
    hderiv hbound (y₀ := 0) (Set.mem_Ioo.mpr ⟨neg_lt_zero.mpr hr0, hr0⟩)
    (summable_stirlingFirst_div_factorial_mul_pow k (by simp))
    (abs_lt.mp hur)
  have hsum_deriv :
      Summable fun n ↦
        ((Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ)) * ((n : ℝ) * u ^ (n - 1)) :=
    Summable.of_norm_bounded hsumBound fun n ↦ hbound n u (abs_lt.mp hur)
  have hshift :
      ∑' n, ((Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ)) * ((n : ℝ) * u ^ (n - 1)) =
        ∑' n, ((Nat.stirlingFirst (n + 1) k : ℝ) / (n.factorial : ℝ)) * u ^ n := by
    rw [hsum_deriv.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    refine tsum_congr fun m ↦ ?_
    rw [Nat.factorial_succ]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1]
  rwa [hshift] at hd

private theorem tsum_stirlingFirst_succ_eq (k : ℕ) {u : ℝ} (hu : |u| < 1) :
    ∑' n, ((Nat.stirlingFirst (n + 1) (k + 1) : ℝ) / (n.factorial : ℝ)) * u ^ n =
      u * (∑' n, ((Nat.stirlingFirst (n + 1) (k + 1) : ℝ) / (n.factorial : ℝ)) * u ^ n) +
        ∑' n, ((Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ)) * u ^ n := by
  have hsumL := summable_stirlingFirst_succ_div_factorial_mul_pow (k + 1) hu
  have hsumR := summable_stirlingFirst_div_factorial_mul_pow k hu
  conv_lhs => rw [hsumL.tsum_eq_zero_add]
  rw [hsumR.tsum_eq_zero_add]
  have h0 : ((Nat.stirlingFirst 1 (k + 1) : ℝ) / ((0).factorial : ℝ)) * u ^ 0 =
      ((Nat.stirlingFirst 0 k : ℝ) / ((0).factorial : ℝ)) * u ^ 0 := by
    simp [Nat.stirlingFirst_succ_succ]
  rw [h0]
  have hterm :
      (fun m ↦ ((Nat.stirlingFirst (m + 2) (k + 1) : ℝ) / ((m + 1).factorial : ℝ)) * u ^ (m + 1)) =
      fun m ↦ u * (((Nat.stirlingFirst (m + 1) (k + 1) : ℝ) / (m.factorial : ℝ)) * u ^ m) +
        ((Nat.stirlingFirst (m + 1) k : ℝ) / ((m + 1).factorial : ℝ)) * u ^ (m + 1) := by
    funext m
    rw [Nat.stirlingFirst_succ_succ (m + 1) k, Nat.factorial_succ]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1]
    ring
  have hsum1 : Summable fun m ↦
      u * (((Nat.stirlingFirst (m + 1) (k + 1) : ℝ) / (m.factorial : ℝ)) * u ^ m) :=
    hsumL.mul_left u
  have hsum2 : Summable fun m ↦
      ((Nat.stirlingFirst (m + 1) k : ℝ) / ((m + 1).factorial : ℝ)) * u ^ (m + 1) :=
    (summable_nat_add_iff 1).mpr hsumR
  have hadd := Summable.tsum_add hsum1 hsum2
  rw [hterm, hadd, tsum_mul_left]
  ring

private theorem tsum_stirlingFirst_eq_pow_log {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : |u| < 1) :
    ∑' n, ((Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ)) * u ^ n =
      (-Real.log (1 - u)) ^ k / (k.factorial : ℝ) := by
  induction k, hk using Nat.le_induction generalizing u with
  | base =>
    have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hu
    have hlog0 : HasSum (fun n : ℕ ↦ if n = 0 then 0 else u ^ n / (n : ℝ)) (-Real.log (1 - u)) := by
      have h1 := (hasSum_nat_add_iff
        (f := fun n : ℕ ↦ if n = 0 then 0 else u ^ n / (n : ℝ)) 1).mp
        (by simpa [Nat.cast_add, Nat.cast_one] using hlog)
      simpa using h1
    have hst1 :
        (fun n ↦ ((Nat.stirlingFirst n 1 : ℝ) / (n.factorial : ℝ)) * u ^ n) =
        fun n : ℕ ↦ if n = 0 then 0 else u ^ n / (n : ℝ) := by
      funext n
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.stirlingFirst_one_right, Nat.factorial_succ]
        push_cast
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hmfac : (m.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hm1, hmfac]
    rw [hst1, hlog0.tsum_eq]
    simp
  | succ k hk ih =>
    let S : ℝ → ℝ := fun z ↦
      ∑' n, ((Nat.stirlingFirst n (k + 1) : ℝ) / (n.factorial : ℝ)) * z ^ n
    let F : ℝ → ℝ := fun z ↦ (-Real.log (1 - z)) ^ (k + 1) / ((k + 1).factorial : ℝ)
    have hdiff_zero : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (fun z ↦ S z - F z) 0 y := by
      intro y hy
      have hy_abs : |y| < 1 := abs_lt.mpr hy
      have hy1 : 0 < 1 - y := by linarith [hy.2]
      have hy1_ne : 1 - y ≠ 0 := ne_of_gt hy1
      have hS := hasDerivAt_stirlingFirst_tsum (k + 1) hy_abs
      have hrec := tsum_stirlingFirst_succ_eq k hy_abs
      have hS' :
          ∑' n, ((Nat.stirlingFirst (n + 1) (k + 1) : ℝ) / (n.factorial : ℝ)) * y ^ n =
            ((-Real.log (1 - y)) ^ k / (k.factorial : ℝ)) / (1 - y) := by
        rw [ih hy_abs] at hrec
        apply mul_left_cancel₀ hy1_ne
        calc (1 - y) * ∑' n,
              ((Nat.stirlingFirst (n + 1) (k + 1) : ℝ) / (n.factorial : ℝ)) * y ^ n
            = (∑' n, ((Nat.stirlingFirst (n + 1) (k + 1) : ℝ) / (n.factorial : ℝ)) * y ^ n) -
                y * ∑' n,
                  ((Nat.stirlingFirst (n + 1) (k + 1) : ℝ) / (n.factorial : ℝ)) * y ^ n := by
              ring
          _ = (-Real.log (1 - y)) ^ k / (k.factorial : ℝ) := by linarith
          _ = (1 - y) * (((-Real.log (1 - y)) ^ k / (k.factorial : ℝ)) / (1 - y)) := by
              field_simp [hy1_ne]
      have hF_inner : HasDerivAt (fun z ↦ -Real.log (1 - z)) ((1 - y)⁻¹) y := by
        have h1 : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) y := by
          simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
        have h2 : HasDerivAt (fun z ↦ Real.log (1 - z)) ((1 - y)⁻¹ * (-1)) y :=
          (Real.hasDerivAt_log hy1_ne).comp y h1
        have h3 := (hasDerivAt_neg (Real.log (1 - y))).comp y h2
        simpa [Function.comp_def] using h3
      have hF : HasDerivAt F (((-Real.log (1 - y)) ^ k / (k.factorial : ℝ)) / (1 - y)) y := by
        have hpow := (hF_inner.pow (k + 1)).div_const (((k + 1).factorial : ℕ) : ℝ)
        refine hpow.congr_deriv ?_
        rw [Nat.factorial_succ]
        push_cast
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1, hy1_ne]
      have hsub := hS.sub hF
      rw [hS', sub_self] at hsub
      exact hsub
    have hconst := (convex_Ioo (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := 0) (x := 0) (y := u)
      (fun y hy ↦ (hdiff_zero y hy).hasDerivWithinAt) (fun _ _ ↦ by simp)
      (Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩) (abs_lt.mp hu)
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
    have hS0 : S 0 = 0 := by
      have hsum0 :=
        summable_stirlingFirst_div_factorial_mul_pow (k + 1) (by norm_num : |(0 : ℝ)| < 1)
      rw [show S 0 = ∑' n, ((Nat.stirlingFirst n (k + 1) : ℝ) / (n.factorial : ℝ)) * (0 : ℝ) ^ n
        from rfl, hsum0.tsum_eq_zero_add]
      simp
    have hF0 : F 0 = 0 := by
      simp [F]
    have hSF : S u - F u = 0 := by linarith
    exact sub_eq_zero.mp hSF

/-- Exponential-logarithmic generating function of unsigned Stirling numbers of the first kind:
for `k ≥ 1` and `|u| < 1`,
`∑_{n=0}^∞ ([n k] / n!) u^n = (-ln(1 - u))^k / k!` (`Draft_prl_sub.tex`, lines 131–135). -/
theorem hasSum_stirlingFirst_pow_log {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : |u| < 1) :
    HasSum (fun n ↦ ((Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ)) * u ^ n)
      ((-Real.log (1 - u)) ^ k / (k.factorial : ℝ)) := by
  rw [← tsum_stirlingFirst_eq_pow_log hk hu]
  exact (summable_stirlingFirst_div_factorial_mul_pow k hu).hasSum

private theorem hasSum_deriv_stirlingFirst_pow_log {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : |u| < 1) :
    HasSum (fun n ↦ ((Nat.stirlingFirst (n + 1) k : ℝ) / (n.factorial : ℝ)) * u ^ n)
      (((-Real.log (1 - u)) ^ (k - 1) / ((k - 1).factorial : ℝ)) / (1 - u)) := by
  have hu1 : 1 - u ≠ 0 := by linarith [(abs_lt.mp hu).2]
  have hsum := summable_stirlingFirst_succ_div_factorial_mul_pow k hu
  refine hsum.hasSum_iff.mpr ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rcases j with _ | j
  · have hrec := tsum_stirlingFirst_succ_eq 0 hu
    have hS0 : ∑' n, ((Nat.stirlingFirst n 0 : ℝ) / (n.factorial : ℝ)) * u ^ n = 1 := by
      rw [(summable_stirlingFirst_div_factorial_mul_pow 0 hu).tsum_eq_zero_add]
      simp
    rw [hS0] at hrec
    simp only [Nat.add_sub_cancel, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    apply mul_left_cancel₀ hu1
    calc (1 - u) * ∑' n, ((Nat.stirlingFirst (n + 1) 1 : ℝ) / (n.factorial : ℝ)) * u ^ n
        = (∑' n, ((Nat.stirlingFirst (n + 1) 1 : ℝ) / (n.factorial : ℝ)) * u ^ n) -
            u * ∑' n, ((Nat.stirlingFirst (n + 1) 1 : ℝ) / (n.factorial : ℝ)) * u ^ n := by ring
      _ = 1 := by linarith
      _ = (1 - u) * (1 / (1 - u)) := by field_simp [hu1]
  · have hrec := tsum_stirlingFirst_succ_eq (j + 1) hu
    rw [tsum_stirlingFirst_eq_pow_log (by omega : 1 ≤ j + 1) hu] at hrec
    simp only [Nat.add_sub_cancel]
    apply mul_left_cancel₀ hu1
    calc (1 - u) * ∑' n, ((Nat.stirlingFirst (n + 1) (j + 2) : ℝ) / (n.factorial : ℝ)) * u ^ n
        = (∑' n, ((Nat.stirlingFirst (n + 1) (j + 2) : ℝ) / (n.factorial : ℝ)) * u ^ n) -
            u * ∑' n, ((Nat.stirlingFirst (n + 1) (j + 2) : ℝ) / (n.factorial : ℝ)) * u ^ n := by
          ring
      _ = (-Real.log (1 - u)) ^ (j + 1) / ((j + 1).factorial : ℝ) := by linarith
      _ = (1 - u) * (((-Real.log (1 - u)) ^ (j + 1) / ((j + 1).factorial : ℝ)) / (1 - u)) := by
          field_simp [hu1]

private theorem cdf_bounds_of_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {F : ℝ → ℝ} {M : ℝ}
    (hcdf : P.real {ω | X 0 ω ≤ M} = F M) :
    0 ≤ F M ∧ F M ≤ 1 := by
  refine ⟨hcdf ▸ measureReal_nonneg, ?_⟩
  rw [← hcdf, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using prob_le_one (μ := P) (s := {ω | X 0 ω ≤ M}))

private theorem abs_mul_lt_one_of_unit {u z : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hz : |z| < 1) :
    |z * u| < 1 := by
  rw [abs_mul, abs_of_nonneg hu0]
  calc |z| * u ≤ |z| * 1 := mul_le_mul_of_nonneg_left hu1 (abs_nonneg z)
    _ = |z| := mul_one _
    _ < 1 := hz

/-- Generating function of the joint cumulative distribution of `(K_n, M_n)` for an i.i.d.
atomless sequence with CDF `F(M)` (`Draft_prl_sub.tex`, lines 128–131). -/
theorem hasSum_jointCdf_gf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    [NullSingletonClass (P.map (X 0))]
    {F : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k) {M z : ℝ}
    (hcdf : P.real {ω | X 0 ω ≤ M} = F M) (hz : |z| < 1) :
    HasSum
      (fun n ↦
        P.real {ω | recordCount (fun m ↦ X m ω) n = k ∧ prefixMax (fun m ↦ X m ω) n ≤ M} *
          z ^ n)
      ((-Real.log (1 - z * F M)) ^ k / (k.factorial : ℝ)) := by
  obtain ⟨hF0, hF1⟩ := cdf_bounds_of_eq hcdf
  have hzu : |z * F M| < 1 := abs_mul_lt_one_of_unit hF0 hF1 hz
  have heq :
      (fun n ↦
        P.real {ω | recordCount (fun m ↦ X m ω) n = k ∧ prefixMax (fun m ↦ X m ω) n ≤ M} *
          z ^ n) =
      fun n ↦ ((Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ)) * (z * F M) ^ n := by
    funext n
    cases n with
    | zero =>
      have hemp :
          {ω | recordCount (fun m ↦ X m ω) 0 = k ∧ prefixMax (fun m ↦ X m ω) 0 ≤ M} = ∅ := by
        ext ω
        simp only [recordCount_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        omega
      have hst0 : Nat.stirlingFirst 0 k = 0 := by
        cases k with
        | zero => omega
        | succ k => simp
      rw [hemp, measureReal_empty, hst0]
      simp
    | succ n =>
      rw [probReal_recordCount_and_prefixMax_le hind hid (by omega : 1 ≤ n + 1) k M,
        probReal_recordCount_eq_stirlingFirst hind hid (n + 1) k,
        probReal_prefixMax_le hind hid (by omega : 1 ≤ n + 1) M, hcdf, mul_pow]
      ring
  rw [heq]
  exact hasSum_stirlingFirst_pow_log hk hzu

/-- Generating function of the joint probability density `P(K, M | n)` for `K ≥ 1` and `|z| < 1`
(`Draft_prl_sub.tex`, `\label{JPDF_GF}`). -/
theorem hasSum_jpdf_gf {F f : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k) {M z : ℝ}
    (hF0 : 0 ≤ F M) (hF1 : F M ≤ 1) (hz : |z| < 1) :
    HasSum
      (fun n ↦
        (if n = 0 then 0
        else ((Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ)) *
          ((n : ℝ) * f M * (F M) ^ (n - 1))) * z ^ n)
      ((z * f M / (1 - z * F M)) *
        ((-Real.log (1 - z * F M)) ^ (k - 1) / ((k - 1).factorial : ℝ))) := by
  have hzu : |z * F M| < 1 := abs_mul_lt_one_of_unit hF0 hF1 hz
  have hd := (hasSum_deriv_stirlingFirst_pow_log hk hzu).mul_left (z * f M)
  have hshift :
      HasSum
        (fun n : ℕ ↦
          if n = 0 then 0
          else (z * f M) *
            (((Nat.stirlingFirst n k : ℝ) / ((n - 1).factorial : ℝ)) *
              (z * F M) ^ (n - 1)))
        ((z * f M) *
          (((-Real.log (1 - z * F M)) ^ (k - 1) / ((k - 1).factorial : ℝ)) /
            (1 - z * F M))) := by
    have h1 := (hasSum_nat_add_iff
      (f := fun n : ℕ ↦
        if n = 0 then 0
        else (z * f M) *
          (((Nat.stirlingFirst n k : ℝ) / ((n - 1).factorial : ℝ)) * (z * F M) ^ (n - 1)))
      1).mp (by simpa using hd)
    simpa using h1
  have heq :
      (fun n ↦
        (if n = 0 then 0
        else ((Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ)) *
          ((n : ℝ) * f M * (F M) ^ (n - 1))) * z ^ n) =
      fun n : ℕ ↦
        if n = 0 then 0
        else (z * f M) *
          (((Nat.stirlingFirst n k : ℝ) / ((n - 1).factorial : ℝ)) *
            (z * F M) ^ (n - 1)) := by
    funext n
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [mul_pow]
      field_simp [hm1]
      ring
  rw [heq]
  convert hshift using 1
  ring

/-- The joint PDF of `(K_n, M_n)` equals the `M`-derivative of the joint CDF
`P(K_n = k, M_n ≤ M)` whenever `F` has derivative `f M` at `M` (`\label{JPDF_GF}`). -/
theorem hasDerivAt_probReal_recordCount_and_prefixMax_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    [NullSingletonClass (P.map (X 0))]
    {F f : ℝ → ℝ} {M : ℝ} (hF_deriv : HasDerivAt F (f M) M)
    (hcdf : ∀ᶠ x in nhds M, P.real {ω | X 0 ω ≤ x} = F x)
    (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    HasDerivAt
      (fun x : ℝ ↦
        P.real {ω | recordCount (fun m ↦ X m ω) n = k ∧ prefixMax (fun m ↦ X m ω) n ≤ x})
      (if n = 0 then 0
      else ((Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ)) *
        ((n : ℝ) * f M * (F M) ^ (n - 1)))
      M := by
  cases n with
  | zero =>
    have hzero : (fun x : ℝ ↦ P.real
        {ω | recordCount (fun m ↦ X m ω) 0 = k ∧ prefixMax (fun m ↦ X m ω) 0 ≤ x}) =
        fun _ ↦ (0 : ℝ) := by
      funext x
      have hemp :
          {ω | recordCount (fun m ↦ X m ω) 0 = k ∧ prefixMax (fun m ↦ X m ω) 0 ≤ x} = ∅ := by
        ext ω
        simp only [recordCount_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        omega
      rw [hemp, measureReal_empty]
    simp only [↓reduceIte, hzero]
    exact hasDerivAt_const M (0 : ℝ)
  | succ m =>
    have hev : (fun x : ℝ ↦ P.real
        {ω | recordCount (fun j ↦ X j ω) (m + 1) = k ∧
          prefixMax (fun j ↦ X j ω) (m + 1) ≤ x}) =ᶠ[nhds M]
        fun x : ℝ ↦
          ((Nat.stirlingFirst (m + 1) k : ℝ) / ((m + 1).factorial : ℝ)) *
            (F x) ^ (m + 1) := by
      filter_upwards [hcdf] with x hx
      rw [probReal_recordCount_and_prefixMax_le hind hid (by omega : 1 ≤ m + 1) k x,
        probReal_recordCount_eq_stirlingFirst hind hid (m + 1) k,
        probReal_prefixMax_le hind hid (by omega : 1 ≤ m + 1) x, hx]
    have hd := ((hF_deriv.pow (m + 1)).const_mul
      ((Nat.stirlingFirst (m + 1) k : ℝ) / ((m + 1).factorial : ℝ))).congr_of_eventuallyEq hev
    refine hd.congr_deriv ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]
    ring

/-- Generating function of the `M`-derivative of the joint CDF `P(K_n = k, M_n ≤ M)` for
`k ≥ 1` and `|z| < 1` (`Draft_prl_sub.tex`, `\label{JPDF_GF}`). -/
theorem hasSum_deriv_probReal_recordCount_and_prefixMax_le_gf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    [NullSingletonClass (P.map (X 0))]
    {F f : ℝ → ℝ} {M z : ℝ} (hF_deriv : HasDerivAt F (f M) M)
    (hcdf : ∀ᶠ x in nhds M, P.real {ω | X 0 ω ≤ x} = F x)
    {k : ℕ} (hk : 1 ≤ k) (hz : |z| < 1) :
    HasSum
      (fun n ↦
        deriv (fun x : ℝ ↦
          P.real {ω | recordCount (fun m ↦ X m ω) n = k ∧ prefixMax (fun m ↦ X m ω) n ≤ x})
          M * z ^ n)
      ((z * f M / (1 - z * F M)) *
        ((-Real.log (1 - z * F M)) ^ (k - 1) / ((k - 1).factorial : ℝ))) := by
  obtain ⟨hF0, hF1⟩ := cdf_bounds_of_eq hcdf.self_of_nhds
  have heq :
      (fun n ↦
        deriv (fun x : ℝ ↦
          P.real {ω | recordCount (fun m ↦ X m ω) n = k ∧ prefixMax (fun m ↦ X m ω) n ≤ x})
          M * z ^ n) =
      fun n ↦
        (if n = 0 then 0
        else ((Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ)) *
          ((n : ℝ) * f M * (F M) ^ (n - 1))) * z ^ n := by
    funext n
    rw [(hasDerivAt_probReal_recordCount_and_prefixMax_le hind hid hF_deriv hcdf n hk).deriv]
  rw [heq]
  exact hasSum_jpdf_gf (F := F) (f := f) hk hF0 hF1 hz

/-- Generating function of the marginal record count `P(K_n = k)` for `k ≥ 1` and `|z| < 1`
(`Draft_prl_sub.tex`, line 131). -/
theorem hasSum_recordCount_gf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] {k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n ↦ P.real {ω | recordCount (fun m ↦ X m ω) n = k} * z ^ n)
      ((-Real.log (1 - z)) ^ k / (k.factorial : ℝ)) := by
  simp_rw [probReal_recordCount_eq_stirlingFirst hind hid _ k]
  exact hasSum_stirlingFirst_pow_log hk hz

/-- Marginal PDF of the global maximum `P(M | n) = d/dM P(M_n ≤ M) = n f(M) F(M)^{n - 1}` for
`n ≥ 1` (`Draft_prl_sub.tex`, line 131). -/
theorem hasDerivAt_probReal_prefixMax_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    {F f : ℝ → ℝ} {M : ℝ} (hF_deriv : HasDerivAt F (f M) M)
    (hcdf : ∀ᶠ x in nhds M, P.real {ω | X 0 ω ≤ x} = F x)
    {n : ℕ} (hn : 1 ≤ n) :
    HasDerivAt (fun x : ℝ ↦ P.real {ω | prefixMax (fun m ↦ X m ω) n ≤ x})
      ((n : ℝ) * f M * F M ^ (n - 1)) M := by
  have hev : (fun x : ℝ ↦ P.real {ω | prefixMax (fun m ↦ X m ω) n ≤ x}) =ᶠ[nhds M]
      fun x : ℝ ↦ F x ^ n := by
    filter_upwards [hcdf] with x hx
    rw [probReal_prefixMax_le hind hid hn x, hx]
  refine ((hF_deriv.pow n).congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- Generating function of the marginal maximum PDF
`∑_{n=1}^∞ P(M | n) z^n = z f(M) / (1 - z F(M))^2` for `|z| < 1` (`Draft_prl_sub.tex`,
line 131). -/
theorem hasSum_prefixMax_pdf_gf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    {F f : ℝ → ℝ} {M z : ℝ} (hF_deriv : HasDerivAt F (f M) M)
    (hcdf : ∀ᶠ x in nhds M, P.real {ω | X 0 ω ≤ x} = F x)
    (hz : |z| < 1) :
    HasSum
      (fun n : ℕ ↦
        deriv (fun x : ℝ ↦ P.real {ω | prefixMax (fun m ↦ X m ω) (n + 1) ≤ x}) M *
          z ^ (n + 1))
      (z * f M / (1 - z * F M) ^ 2) := by
  obtain ⟨hF0, hF1⟩ := cdf_bounds_of_eq hcdf.self_of_nhds
  have hzu : |z * F M| < 1 := abs_mul_lt_one_of_unit hF0 hF1 hz
  have hnorm : ‖z * F M‖ < 1 := by simpa [Real.norm_eq_abs] using hzu
  have hu1 : 1 - z * F M ≠ 0 := by linarith [(abs_lt.mp hzu).2]
  have hgeom := ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add
    (hasSum_geometric_of_norm_lt_one hnorm)).mul_left (z * f M)
  have heq :
      (fun n : ℕ ↦
        deriv (fun x : ℝ ↦ P.real {ω | prefixMax (fun m ↦ X m ω) (n + 1) ≤ x}) M *
          z ^ (n + 1)) =
      fun n : ℕ ↦ (z * f M) * ((n : ℝ) * (z * F M) ^ n + (z * F M) ^ n) := by
    funext n
    rw [(hasDerivAt_probReal_prefixMax_le hind hid hF_deriv hcdf (by omega : 1 ≤ n + 1)).deriv]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [mul_pow]
    ring
  rw [heq]
  convert hgeom using 1
  field_simp [hu1]
  ring

/-- Summing the right-hand side of `\label{JPDF_GF}` over `k ≥ 1` recovers the marginal maximum
PDF generating function `z f(M) / (1 - z F(M))^2` (`Draft_prl_sub.tex`, line 131). -/
theorem hasSum_jpdf_gf_sum_k {F f : ℝ → ℝ} {M z : ℝ}
    (hF0 : 0 ≤ F M) (hF1 : F M ≤ 1) (hz : |z| < 1) :
    HasSum
      (fun m : ℕ ↦
        (z * f M / (1 - z * F M)) *
          ((-Real.log (1 - z * F M)) ^ m / (m.factorial : ℝ)))
      (z * f M / (1 - z * F M) ^ 2) := by
  have hzu : |z * F M| < 1 := abs_mul_lt_one_of_unit hF0 hF1 hz
  have hpos : 0 < 1 - z * F M := by linarith [(abs_lt.mp hzu).2]
  have hexp :
      HasSum (fun m : ℕ ↦ (-Real.log (1 - z * F M)) ^ m / (m.factorial : ℝ))
        (1 - z * F M)⁻¹ := by
    have h0 : HasSum (fun m : ℕ ↦ (-Real.log (1 - z * F M)) ^ m / (m.factorial : ℝ))
        (Real.exp (-Real.log (1 - z * F M))) :=
      Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (-Real.log (1 - z * F M))
    rwa [Real.exp_neg, Real.exp_log hpos] at h0
  convert hexp.mul_left (z * f M / (1 - z * F M)) using 1
  field_simp [ne_of_gt hpos]

/-- Generating function of the product of marginal distributions `P(K | n) P(M | n)` matches the
joint density generating function `\label{JPDF_GF}` for `k ≥ 1` and `|z| < 1`
(`Draft_prl_sub.tex`, line 131). -/
theorem hasSum_prod_marginal_gf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    [NullSingletonClass (P.map (X 0))]
    {F f : ℝ → ℝ} {M z : ℝ} (hF_deriv : HasDerivAt F (f M) M)
    (hcdf : ∀ᶠ x in nhds M, P.real {ω | X 0 ω ≤ x} = F x)
    {k : ℕ} (hk : 1 ≤ k) (hz : |z| < 1) :
    HasSum
      (fun n : ℕ ↦
        P.real {ω | recordCount (fun m ↦ X m ω) (n + 1) = k} *
          deriv (fun x : ℝ ↦ P.real {ω | prefixMax (fun m ↦ X m ω) (n + 1) ≤ x}) M *
          z ^ (n + 1))
      ((z * f M / (1 - z * F M)) *
        ((-Real.log (1 - z * F M)) ^ (k - 1) / ((k - 1).factorial : ℝ))) := by
  obtain ⟨hF0, hF1⟩ := cdf_bounds_of_eq hcdf.self_of_nhds
  let g : ℕ → ℝ := fun n ↦
    (if n = 0 then 0
    else ((Nat.stirlingFirst n k : ℝ) / (n.factorial : ℝ)) *
      ((n : ℝ) * f M * (F M) ^ (n - 1))) * z ^ n
  have hjpdf :
      HasSum (fun n : ℕ ↦ g (n + 1))
        ((z * f M / (1 - z * F M)) *
          ((-Real.log (1 - z * F M)) ^ (k - 1) / ((k - 1).factorial : ℝ))) :=
    (hasSum_nat_add_iff (f := g) 1).mpr
      (by simpa [g] using hasSum_jpdf_gf (F := F) (f := f) hk hF0 hF1 hz)
  have heq :
      (fun n : ℕ ↦
        P.real {ω | recordCount (fun m ↦ X m ω) (n + 1) = k} *
          deriv (fun x : ℝ ↦ P.real {ω | prefixMax (fun m ↦ X m ω) (n + 1) ≤ x}) M *
          z ^ (n + 1)) =
      fun n : ℕ ↦ g (n + 1) := by
    funext n
    simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [probReal_recordCount_eq_stirlingFirst hind hid (n + 1) k,
      (hasDerivAt_probReal_prefixMax_le hind hid hF_deriv hcdf (by omega : 1 ≤ n + 1)).deriv]
    simp
  rw [heq]
  exact hjpdf

end Papers.arxiv_2610_23217
