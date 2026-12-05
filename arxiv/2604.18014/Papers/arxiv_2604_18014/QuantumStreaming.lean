module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijun Feng, Yongzhen Xu, Lvzhou Li, Gongde
   Guo, Song Lin, "Exponential quantum space advantage for Shannon entropy estimation in data
   streams", arXiv:2604.18014, https://arxiv.org/abs/2604.18014. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18014.CaseSubroutines
public import Papers.arxiv_2604_18014.Defs
public import Papers.arxiv_2604_18014.EntropyEstimator
public import Papers.arxiv_2604_18014.ExpectationQuery
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Stage Quantum Streaming Algorithm (Algorithm 2, Lemmas S1–S3, Theorem 1)

This module formalizes **Algorithm 2** (`main.tex:551-578`), **Lemmas S1–S3** (`main.tex:777-845`),
and **Theorem 1** (`main.tex:327-333`) of `arXiv:2604.18014`:

- **Algorithm 2 (`twoStageEntropyPMF`)**: combines Stage 1 (`stage1MajorityAlg`, 2 passes) with
  `2 * medianPairs δ` independent shots of `case1SingleShotAlg` or `case2SingleShotAlg` (and exact
  output `0` when all stream elements coincide).
- **Lemma S1 (`lemma_S1_error_analysis`)**: `(ε, δ)`-multiplicative approximation of `H(p)`.
- **Lemma S2 (`lemma_S2_space_complexity`)**: explicit quantum workspace, streaming classical bits,
  and median-aggregation bit bounds (`O(log m + log n + log(1/ε))` qubits and streaming bits,
  independent of `δ`; `O_δ(log m + log n + log(1/ε))` total space for fixed `δ`).
- **Lemma S3 (`lemma_S3_pass_complexity`)**: `O(log(1/δ) √(log m) / ε)` total passes.
- **Theorem 1 (`theorem_quantum_upper_bound`)**: complete main quantum upper bound.
-/

public section

namespace Papers.arxiv_2604_18014

open Finset Real Complex

/-! ### Algorithm 2, Resource Bounds, Lemmas S1–S3, and Theorem 1 (`main.tex:327-333, 551-845`) -/

/-- **Algorithm 2 (Two-stage quantum streaming algorithm, `main.tex:551-578`)**:
1. Runs Stage 1 (`stage1MajorityAlg (Fin n)`, 2 passes) to obtain `(cand, m_x)`.
2. If `m_x = m`, outputs `0` deterministically (exact entropy `0`).
3. If `2 * m_x ≤ m` (Case 1), executes `2 * medianPairs δ` independent shots of
   `case1SingleShotAlg`, takes `Cslib.median`, and affinely rescales by `(a + b) * νHat - a`.
4. If `m < 2 * m_x` and `m_x < m` (Case 2, `cand = some x`), executes `2 * medianPairs δ`
   independent shots of `case2SingleShotAlg`, takes `Cslib.median`, rescales to `μHat'`, and
   outputs `((m - m_x) / m) * μHat' + (m_x / m) * log₂ (m / m_x)`. -/
noncomputable def twoStageEntropyPMF {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Fin m → Fin n) (ε δ : ℝ) : PMF ℝ :=
  let res := (stage1MajorityAlg (Fin n)).run 2 (List.ofFn A)
  let m_x := res.2
  let r := medianPairs δ
  let a := entShiftA
  let b := entBoundB m
  if 2 * m_x ≤ m then
    (((Cslib.Probability.PMF.iid ((case1SingleShotAlg m n hm hn ε).outputPMF A) (2 * r)).map
      Cslib.median).map (fun νHat => (a + b) * νHat - a))
  else if hlt : m_x < m then
    match res.1 with
    | none => PMF.pure 0
    | some x =>
        (((Cslib.Probability.PMF.iid
          ((case2SingleShotAlg m n hm hn x m_x hlt ε).outputPMF A) (2 * r)).map
          Cslib.median).map fun νHat =>
            (((m - m_x : ℕ) : ℝ) / (m : ℝ)) * ((a + b) * νHat - a) +
              ((m_x : ℝ) / (m : ℝ)) * Real.logb 2 ((m : ℝ) / (m_x : ℝ)))
  else
    PMF.pure 0

/-- Classical streaming bit bound for Stage 1 (`stage1MajorityAlg`). -/
@[expose] def stage1Bits (m n : ℕ) : ℕ :=
  Nat.clog 2 ((n * (m + 1) + 1) + (n + 1) * (m + 1))

/-- Maximum quantum workspace qubits used by Algorithm 2 (independent of `δ`). -/
@[expose] noncomputable def twoStageEntropyQubits (m n : ℕ) (ε : ℝ) : ℕ :=
  qaePrecisionExp entShiftA (entBoundB m) 1 ε + max (oracleQubits m n + 1) (case2WorkQubits m n)

/-- Classical aggregation bits used to store the `2 * medianPairs δ` QAE outcomes of precision
`qaePrecisionExp` bits each for computing the median. -/
@[expose] noncomputable def twoStageAggBits (m : ℕ) (ε δ : ℝ) : ℕ :=
  2 * medianPairs δ * qaePrecisionExp entShiftA (entBoundB m) 1 ε

/-- Worst-case total number of stream passes made by Algorithm 2 (Stage 1: 2 passes; Stage 2:
`2 * medianPairs δ` shots of at most `(6 * M - 3)` passes each). -/
@[expose] noncomputable def twoStageEntropyPasses (m : ℕ) (ε δ : ℝ) : ℕ :=
  2 + 2 * medianPairs δ * (6 * qaeGridSize entShiftA (entBoundB m) 1 ε - 3)

theorem twoStageEntropyPasses_pos (m : ℕ) (ε δ : ℝ) :
    1 ≤ twoStageEntropyPasses m ε δ := by
  unfold twoStageEntropyPasses; omega

/-- Helper: `count` in `List.ofFn A` equals the filter cardinality on `Fin m`. -/
private theorem count_ofFn_eq_card {m : ℕ} {α : Type*} [DecidableEq α]
    (A : Fin m → α) (x : α) :
    (List.ofFn A).count x = (Finset.univ.filter fun j : Fin m => A j = x).card := by
  rw [← card_filter_getElem_eq]
  refine Finset.card_bij (fun i _ => ⟨i.val, by simpa using i.isLt⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_ofFn] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    have hv := congrArg Fin.val h
    exact Fin.ext hv
  · intro j hj
    refine ⟨⟨j.val, by simp⟩, ?_, by ext; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_ofFn] at hj ⊢
    exact hj

/-- **Lemma S1 (Error analysis for Algorithm 2, `main.tex:777-804`)**:
for any stream `A : Fin m → Fin n` (`m ≥ 1`, `n ≥ 1`) and parameters `0 < ε ≤ 1`, `0 < δ`,
Algorithm 2 (`twoStageEntropyPMF`) outputs an `(ε, δ)`-approximation of `streamEntropy`. -/
theorem lemma_S1_error_analysis {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Fin m → Fin n) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) :
    IsApproxPMF ε δ (streamEntropy (List.ofFn A)) (twoStageEntropyPMF hm hn A ε δ) := by
  have hA : List.ofFn A ≠ [] := List.ne_nil_of_length_pos (by simp [hm])
  have ha0 : 0 ≤ entShiftA := le_trans (by norm_num) entShiftA_ge_one
  unfold twoStageEntropyPMF
  dsimp only
  set res := (stage1MajorityAlg (Fin n)).run 2 (List.ofFn A)
  set m_x := res.2
  have hst := stage1MajorityAlg_correct (List.ofFn A)
  have hbounds : ∀ q : Fin m,
      -entShiftA ≤ (oracleOfStream hn A).val q ∧ (oracleOfStream hn A).val q ≤ entBoundB m := by
    intro q
    simpa [oracleOfStream_val] using
      streamSuffixEstimator_mem_entBounds (List.ofFn A) ⟨q.val, by simp⟩
  split_ifs with h2 hlt
  · -- Case 1: `2 * m_x ≤ m`, so no element has strict majority and `H(p) ≥ 1`.
    have hno : ∀ y : Fin n, 2 * (List.ofFn A).count y ≤ (List.ofFn A).length := by
      have := hst.2.2.2 (by simpa [m_x, res] using h2)
      exact this
    have hH_ge1 : 1 ≤ streamEntropy (List.ofFn A) :=
      streamEntropy_ge_one_of_no_majority hA hno
    let p : Fin m → ℝ := fun _ => 1 / (m : ℝ)
    have hp0 : ∀ q, 0 ≤ p q := fun _ => by positivity
    have hpsum : ∑ q : Fin m, p q = 1 := by
      simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hm.ne')
    have hμ_eq : ∑ q : Fin m, p q * (oracleOfStream hn A).val q = streamEntropy (List.ofFn A) := by
      rw [← expect_suffixEstimator_eq_streamEntropy hA]
      simp only [p, oracleOfStream_val, ← Finset.mul_sum, List.length_ofFn]
      congr 1
      refine Finset.sum_bij (fun q _ => ⟨q.val, by simp⟩) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (congrArg (Fin.val (n := (List.ofFn A).length)) h))
        (fun i _ => ⟨⟨i.val, by simpa using i.isLt⟩, Finset.mem_univ _, by ext; rfl⟩)
        (fun _ _ => rfl)
    have hshot := case1SingleShotAlg_outputPMF_eq hm hn ε A
    have hpmf_eq :
        (((Cslib.Probability.PMF.iid ((case1SingleShotAlg m n hm hn ε).outputPMF A)
          (2 * medianPairs δ)).map Cslib.median).map
          (fun νHat => (entShiftA + entBoundB m) * νHat - entShiftA)) =
        expectationEstimatorPMF (oracleOfStream hn A) p hp0 hpsum
          entShiftA (entBoundB m) 1 ε δ := by
      rw [expectationEstimatorPMF_eq_map_median, hshot]
    rw [hpmf_eq, ← hμ_eq]
    exact expectationEstimatorPMF_isApprox (oracleOfStream hn A) hp0 hpsum ha0 one_pos
      (hμ_eq.symm ▸ hH_ge1) hbounds hε0 hε1 hδ0
  · -- Case 2: `m < 2 * m_x` and `m_x < m`, so `res.1 = some x` is the strict majority element.
    have hmaj_mx : m < 2 * m_x := by omega
    cases hcand : res.1 with
    | none =>
      have hm0 : m_x = 0 := hst.2.1 hcand
      omega
    | some x =>
      dsimp only
      have hcnt : m_x = (List.ofFn A).count x := hst.1 x hcand
      have hmx_card : m_x = (Finset.univ.filter fun j : Fin m => A j = x).card := by
        rw [hcnt, count_ofFn_eq_card]
      have hlt_list : (List.ofFn A).count x < (List.ofFn A).length := by
        simpa [← hcnt] using hlt
      have hmaj_list : (List.ofFn A).length < 2 * (List.ofFn A).count x := by
        simpa [← hcnt] using hmaj_mx
      have hμ'_ge1 : 1 ≤ nonMajorityExpect (List.ofFn A) x :=
        nonMajorityExpect_ge_one hmaj_list hlt_list
      let p : Fin m → ℝ := fun q => if A q ≠ x then 1 / ((m - m_x : ℕ) : ℝ) else 0
      have hp0 : ∀ q, 0 ≤ p q := fun q => by dsimp only [p]; split_ifs <;> positivity
      have hpsum : ∑ q : Fin m, p q = 1 := by
        have hcard_ne : (Finset.univ.filter fun q : Fin m => A q ≠ x).card = m - m_x := by
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
            (fun q => A q = x)
          rw [Finset.card_univ, Fintype.card_fin, ← hmx_card] at htot
          simp only [← ne_eq] at htot
          omega
        have hrem_pos : (0 : ℝ) < ((m - m_x : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
        simp only [p, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, hcard_ne]
        exact mul_one_div_cancel hrem_pos.ne'
      have hμ'_eq :
          ∑ q : Fin m, p q * (case2OracleOfStream hn A).val q =
            nonMajorityExpect (List.ofFn A) x := by
        simpa only [p, case2OracleOfStream_val, hcnt] using nonMajorityExpect_ofFn A x
      have hbounds2 : ∀ q : Fin m,
          -entShiftA ≤ (case2OracleOfStream hn A).val q ∧
            (case2OracleOfStream hn A).val q ≤ entBoundB m := hbounds
      have hshot := case2SingleShotAlg_outputPMF_eq hm hn ε A x m_x hmx_card hlt
      have hinner_approx :
          IsApproxPMF ε δ (nonMajorityExpect (List.ofFn A) x)
            (expectationEstimatorPMF (case2OracleOfStream hn A) p hp0 hpsum
              entShiftA (entBoundB m) 1 ε δ) := by
        rw [← hμ'_eq]
        exact expectationEstimatorPMF_isApprox (case2OracleOfStream hn A) hp0 hpsum ha0 one_pos
          (hμ'_eq.symm ▸ hμ'_ge1) hbounds2 hε0 hε1 hδ0
      let f_aff : ℝ → ℝ := fun μHat' =>
        (((m - m_x : ℕ) : ℝ) / (m : ℝ)) * μHat' +
          ((m_x : ℝ) / (m : ℝ)) * Real.logb 2 ((m : ℝ) / (m_x : ℝ))
      have hpmf_eq :
          (((Cslib.Probability.PMF.iid
            ((case2SingleShotAlg m n hm hn x m_x hlt ε).outputPMF A) (2 * medianPairs δ)).map
            Cslib.median).map fun νHat =>
              (((m - m_x : ℕ) : ℝ) / (m : ℝ)) * ((entShiftA + entBoundB m) * νHat - entShiftA) +
                ((m_x : ℝ) / (m : ℝ)) * Real.logb 2 ((m : ℝ) / (m_x : ℝ))) =
          (expectationEstimatorPMF (case2OracleOfStream hn A) p hp0 hpsum
            entShiftA (entBoundB m) 1 ε δ).map f_aff := by
        rw [expectationEstimatorPMF_eq_map_median, hshot]
        conv_rhs => rw [PMF.map_comp]
        rfl
      rw [hpmf_eq, isApproxPMF_iff, PMF.toOuterMeasure_map_apply]
      rw [isApproxPMF_iff] at hinner_approx
      refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (PMF.toOuterMeasure_mono _ ?_)).trans hinner_approx
      rintro μHat' ⟨hbad, _⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hbad ⊢
      intro hgood
      apply hbad
      have htr := majority_approx_transfer hε0.le hlt_list hgood
      simpa only [f_aff, List.length_ofFn, ← hcnt] using htr
  · -- Case 0: `m_x ≥ m` (all items equal), so `streamEntropy = 0` and output `0` is exact.
    have hmx_le : m_x ≤ m := by
      cases hcand : res.1 with
      | none =>
        have hm0 : m_x = 0 := hst.2.1 hcand
        omega
      | some x =>
        have hcnt : m_x = (List.ofFn A).count x := hst.1 x hcand
        rw [hcnt]
        simpa using List.count_le_length (a := x) (l := List.ofFn A)
    have hmx_eq : m_x = m := by omega
    have hH0 : streamEntropy (List.ofFn A) = 0 := by
      cases hcand : res.1 with
      | none =>
        have hm0 : m_x = 0 := hst.2.1 hcand
        omega
      | some x =>
        have hcnt0 : m_x = (List.ofFn A).count x := hst.1 x hcand
        have hcnt : (List.ofFn A).count x = (List.ofFn A).length := by
          rw [← hcnt0, hmx_eq, List.length_ofFn]
        exact streamEntropy_eq_zero_of_all_eq hA hcnt
    rw [isApproxPMF_iff, hH0]
    have h0_approx : IsApproxValue ε 0 0 := isApproxValue_iff_abs_le.mpr (by simp)
    have hmem : (0 : ℝ) ∉ {vHat : ℝ | ¬ IsApproxValue ε 0 vHat} := fun h => h h0_approx
    rw [PMF.toOuterMeasure_pure_apply]
    simp only [hmem, ↓reduceIte, ENNReal.toReal_zero]
    exact hδ0.le

/-- **Lemma S2 (Space complexity of Algorithm 2, `main.tex:806-821`)**:
for any `m ≥ 2`, `n ≥ 1`, `0 < ε ≤ 1`, `0 < δ ≤ 1 / 2`:
1. Stage 1 uses at most `stage1Bits m n ≤ log₂ m + log₂ n + 4` classical bits (`SpaceLE`).
2. Stage 2 uses at most `twoStageEntropyQubits m n ε ≤ 4 * log₂ m + log₂ n + log₂ (1 / ε) + 12`
   qubits (strictly independent of `δ`).
3. Classical median aggregation of `2 * medianPairs δ` QAE outputs uses at most
   `twoStageAggBits m ε δ ≤ 20 * log₂ (1 / δ) * (log₂ m + log₂ (1 / ε) + 7)` bits. -/
theorem lemma_S2_space_complexity {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (stage1MajorityAlg (Fin n)).SpaceLE 2 m (stage1Bits m n) ∧
    (stage1Bits m n : ℝ) ≤ Real.logb 2 m + Real.logb 2 n + 4 ∧
    (twoStageEntropyQubits m n ε : ℝ) ≤
      4 * Real.logb 2 m + Real.logb 2 n + Real.logb 2 (1 / ε) + 12 ∧
    (twoStageAggBits m ε δ : ℝ) ≤
      20 * Real.logb 2 (1 / δ) * (Real.logb 2 m + Real.logb 2 (1 / ε) + 7) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogm_ge1 : 1 ≤ Real.logb 2 m := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 m := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hm2R
  have hlogm_le_m : Real.logb 2 m ≤ m := by
    calc Real.logb 2 m ≤ Real.logb 2 ((2 : ℝ) ^ m) :=
          Real.logb_le_logb_of_le (by norm_num) hm_pos (by exact_mod_cast Nat.lt_two_pow_self.le)
      _ = m := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  -- 1. Stage 1 SpaceLE + bit bound.
  have hst1_space : (stage1MajorityAlg (Fin n)).SpaceLE 2 m (stage1Bits m n) := by
    apply stage1MajorityAlg_spaceLE
    simp only [Fintype.card_fin, stage1Bits]
    exact Nat.le_pow_clog (by norm_num) _
  have hst1_bits : (stage1Bits m n : ℝ) ≤ Real.logb 2 m + Real.logb 2 n + 4 := by
    unfold stage1Bits
    have hpos : 1 ≤ (n * (m + 1) + 1) + (n + 1) * (m + 1) := by omega
    have h1 := clog_two_le_logb_add_one hpos
    have hle : (((n * (m + 1) + 1) + (n + 1) * (m + 1) : ℕ) : ℝ) ≤ 8 * (m : ℝ) * (n : ℝ) := by
      push_cast
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have h2 : Real.logb 2 (((n * (m + 1) + 1) + (n + 1) * (m + 1) : ℕ) : ℝ) ≤
        Real.logb 2 (8 * (m : ℝ) * (n : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
    rw [Real.logb_mul (by positivity) hn_pos.ne', Real.logb_mul (by norm_num) hm_pos.ne',
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_ofNat] at h2
    linarith
  -- 2. Precision exponent bound: `qaePrecisionExp (log₂ e) (log₂ m) 1 ε ≤ log₂ m + log₂(1/ε) + 7`.
  have ha1 := entShiftA_ge_one
  have ha2 := entShiftA_le_two
  have hab_le : entShiftA + entBoundB m ≤ 3 * Real.logb 2 m := entShiftA_add_entBoundB_le hm
  have hab_pos : 0 < entShiftA + entBoundB m := entShiftA_add_entBoundB_pos hm1
  have h1a_le : 1 + entShiftA ≤ 3 := by linarith
  have hsqrt_le : Real.sqrt ((entShiftA + entBoundB m) * (1 + entShiftA)) ≤
      3 * Real.sqrt (Real.logb 2 m) := by
    have hsq : (entShiftA + entBoundB m) * (1 + entShiftA) ≤ 9 * Real.logb 2 m := by nlinarith
    calc Real.sqrt ((entShiftA + entBoundB m) * (1 + entShiftA))
        ≤ Real.sqrt (9 * Real.logb 2 m) := Real.sqrt_le_sqrt hsq
      _ = 3 * Real.sqrt (Real.logb 2 m) := by
          rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hsqrt_le_m : Real.sqrt (Real.logb 2 m) ≤ m := by
    have h1 : Real.sqrt (Real.logb 2 m) ≤ Real.logb 2 m := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  have hgrid_le : (qaeGridSize entShiftA (entBoundB m) 1 ε : ℝ) ≤ 84 * ((m : ℝ) / ε) := by
    have hg := qaeGridSize_le (a := entShiftA) (b := entBoundB m) (L := 1) (ε := ε) (by positivity)
    have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d4]
    have h1 : 4 * Real.pi * Real.sqrt ((entShiftA + entBoundB m) * (1 + entShiftA)) / (ε * 1) ≤
        38 * ((m : ℝ) / ε) := by
      rw [mul_one, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hε0.le
      have hprod : Real.sqrt ((entShiftA + entBoundB m) * (1 + entShiftA)) ≤ 3 * (m : ℝ) := by
        linarith
      nlinarith [Real.sqrt_nonneg ((entShiftA + entBoundB m) * (1 + entShiftA))]
    have hmε : (1 : ℝ) ≤ (m : ℝ) / ε := by rw [one_le_div hε0]; linarith
    linarith
  have hexp_le : (qaePrecisionExp entShiftA (entBoundB m) 1 ε : ℝ) ≤
      Real.logb 2 m + Real.logb 2 (1 / ε) + 7 := by
    have hpow : (2 : ℝ) ^ qaePrecisionExp entShiftA (entBoundB m) 1 ε ≤ 84 * ((m : ℝ) / ε) := by
      have : ((2 ^ qaePrecisionExp entShiftA (entBoundB m) 1 ε : ℕ) : ℝ) =
          (qaeGridSize entShiftA (entBoundB m) 1 ε : ℝ) := rfl
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using this.le.trans hgrid_le
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_mul (by norm_num) (div_pos hm_pos hε0).ne',
      show (m : ℝ) / ε = (m : ℝ) * (1 / ε) by ring,
      Real.logb_mul hm_pos.ne' (one_div_pos.mpr hε0).ne'] at hlog
    have hlog84 : Real.logb 2 84 ≤ 7 := by
      calc Real.logb 2 84 ≤ Real.logb 2 ((2 : ℝ) ^ (7 : ℕ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
        _ = 7 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
    linarith
  -- 3. Quantum workspace bound.
  have hqubits : (twoStageEntropyQubits m n ε : ℝ) ≤
      4 * Real.logb 2 m + Real.logb 2 n + Real.logb 2 (1 / ε) + 12 := by
    unfold twoStageEntropyQubits
    push_cast
    have hor := oracleQubits_le hm1 hn
    have hc2 := case2WorkQubits_le hm1 hn
    have hmax : (max (oracleQubits m n + 1) (case2WorkQubits m n) : ℝ) ≤
        3 * Real.logb 2 m + Real.logb 2 n + 4 := by
      exact max_le (by linarith) hc2
    linarith
  -- 4. Classical aggregation bits bound.
  have hagg : (twoStageAggBits m ε δ : ℝ) ≤
      20 * Real.logb 2 (1 / δ) * (Real.logb 2 m + Real.logb 2 (1 / ε) + 7) := by
    unfold twoStageAggBits
    push_cast
    have hmed := medianPairs_le_ten_mul_logb hδ0 hδ1
    have hlogδ : 0 ≤ Real.logb 2 (1 / δ) :=
      Real.logb_nonneg (by norm_num) (by rw [one_le_div hδ0]; linarith)
    have hmul := mul_le_mul hmed hexp_le (Nat.cast_nonneg _) (by positivity)
    linarith
  exact ⟨hst1_space, hst1_bits, hqubits, hagg⟩

/-- **Lemma S3 (Pass complexity of Algorithm 2, `main.tex:824-845`)**:
for any `m ≥ 2`, `0 < ε ≤ 1`, `0 < δ ≤ 1 / 2`, the total number of passes over the data stream is
at most `11000 * (log₂ (1 / δ) * √(log₂ m) / ε)`. -/
theorem lemma_S3_pass_complexity {m : ℕ} (hm : 2 ≤ m) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (twoStageEntropyPasses m ε δ : ℝ) ≤
      11000 * (Real.logb 2 (1 / δ) * Real.sqrt (Real.logb 2 m) / ε) := by
  have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogm_ge1 : 1 ≤ Real.logb 2 m := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 m := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hm2R
  have hsqrtm_ge1 : 1 ≤ Real.sqrt (Real.logb 2 m) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hlogδ_ge1 : 1 ≤ Real.logb 2 (1 / δ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  have hmed := medianPairs_le_ten_mul_logb hδ0 hδ1
  have ha1 := entShiftA_ge_one
  have ha2 := entShiftA_le_two
  have hsqrt_le : Real.sqrt ((entShiftA + entBoundB m) * (1 + entShiftA)) ≤
      3 * Real.sqrt (Real.logb 2 m) := by
    have hab_le := entShiftA_add_entBoundB_le hm
    have hsq : (entShiftA + entBoundB m) * (1 + entShiftA) ≤ 9 * Real.logb 2 m := by nlinarith
    calc Real.sqrt ((entShiftA + entBoundB m) * (1 + entShiftA))
        ≤ Real.sqrt (9 * Real.logb 2 m) := Real.sqrt_le_sqrt hsq
      _ = 3 * Real.sqrt (Real.logb 2 m) := by
          rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  set S : ℝ := Real.sqrt (Real.logb 2 m) / ε
  have hS_ge1 : 1 ≤ S := by
    simp only [S]; rw [one_le_div hε0]; linarith
  have hM_le : (qaeGridSize entShiftA (entBoundB m) 1 ε : ℝ) ≤ 80 * S := by
    have hg := qaeGridSize_le (a := entShiftA) (b := entBoundB m) (L := 1) (ε := ε) (by positivity)
    have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d4]
    have h1 : 4 * Real.pi * Real.sqrt ((entShiftA + entBoundB m) * (1 + entShiftA)) / (ε * 1) ≤
        38 * S := by
      simp only [S, mul_one]
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hε0.le
      nlinarith [Real.sqrt_nonneg ((entShiftA + entBoundB m) * (1 + entShiftA))]
    linarith
  unfold twoStageEntropyPasses
  have hle1 : 2 + 2 * medianPairs δ * (6 * qaeGridSize entShiftA (entBoundB m) 1 ε - 3) ≤
      2 + 12 * medianPairs δ * qaeGridSize entShiftA (entBoundB m) 1 ε := by
    have hsub : 6 * qaeGridSize entShiftA (entBoundB m) 1 ε - 3 ≤
        6 * qaeGridSize entShiftA (entBoundB m) 1 ε := Nat.sub_le _ _
    have hmul := Nat.mul_le_mul_left (2 * medianPairs δ) hsub
    have heq : 2 * medianPairs δ * (6 * qaeGridSize entShiftA (entBoundB m) 1 ε) =
        12 * medianPairs δ * qaeGridSize entShiftA (entBoundB m) 1 ε := by ring
    omega
  have hle2 :
      ((2 + 2 * medianPairs δ * (6 * qaeGridSize entShiftA (entBoundB m) 1 ε - 3) : ℕ) : ℝ) ≤
      2 + 12 * (medianPairs δ : ℝ) * (qaeGridSize entShiftA (entBoundB m) 1 ε : ℝ) := by
    exact_mod_cast hle1
  have hprod : (medianPairs δ : ℝ) * (qaeGridSize entShiftA (entBoundB m) 1 ε : ℝ) ≤
      (10 * Real.logb 2 (1 / δ)) * (80 * S) :=
    mul_le_mul hmed hM_le (Nat.cast_nonneg _) (by positivity)
  have hLS : Real.logb 2 (1 / δ) * S = Real.logb 2 (1 / δ) * Real.sqrt (Real.logb 2 m) / ε := by
    simp only [S]; ring
  have hLS_ge1 : 1 ≤ Real.logb 2 (1 / δ) * S := by nlinarith
  rw [← hLS]
  nlinarith

/-- **Theorem 1 (Quantum streaming upper bound for Shannon entropy, `main.tex:327-333`)**:
for any stream length `m ≥ 2`, alphabet size `n ≥ 1`, and parameters `0 < ε ≤ 1`, `0 < δ ≤ 1 / 2`,
the two-stage quantum streaming algorithm (`twoStageEntropyPMF`, combining `stage1MajorityAlg` with
the compiled streaming QAE circuits `case1SingleShotAlg` and `case2SingleShotAlg`) satisfies:
1. `(ε, δ)`-multiplicative approximation of `streamEntropy (List.ofFn A)` for EVERY stream `A`;
2. `O(log(1/δ) √(log m) / ε)` passes over the stream;
3. `O(log m + log n + log(1/ε))` qubits (strictly independent of `δ`) and `O(log m + log n)`
   streaming classical bits, plus `O(log(1/δ)(log m + log(1/ε)))` classical median-aggregation bits
   (hence `O_δ(log m + log n + log(1/ε))` total quantum and classical space for any fixed `δ`). -/
theorem theorem_quantum_upper_bound {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (∀ A : Fin m → Fin n,
      IsApproxPMF ε δ (streamEntropy (List.ofFn A))
        (twoStageEntropyPMF (by omega : 0 < m) hn A ε δ)) ∧
    (stage1MajorityAlg (Fin n)).SpaceLE 2 m (stage1Bits m n) ∧
    (twoStageEntropyPasses m ε δ : ℝ) ≤
      11000 * (Real.logb 2 (1 / δ) * Real.sqrt (Real.logb 2 m) / ε) ∧
    (stage1Bits m n : ℝ) ≤ Real.logb 2 m + Real.logb 2 n + 4 ∧
    (twoStageEntropyQubits m n ε : ℝ) ≤
      4 * Real.logb 2 m + Real.logb 2 n + Real.logb 2 (1 / ε) + 12 ∧
    (twoStageAggBits m ε δ : ℝ) ≤
      20 * Real.logb 2 (1 / δ) * (Real.logb 2 m + Real.logb 2 (1 / ε) + 7) := by
  obtain ⟨hsp, hst1, hqub, hagg⟩ := lemma_S2_space_complexity hm hn hε0 hε1 hδ0 hδ1
  exact ⟨fun A => lemma_S1_error_analysis (by omega) hn A hε0 hε1 hδ0,
    hsp, lemma_S3_pass_complexity hm hε0 hε1 hδ0 hδ1, hst1, hqub, hagg⟩

end Papers.arxiv_2604_18014
