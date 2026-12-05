module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Atreya Vedantam and Radha Krishna Ganti, "Characterization of Blind Code Rate Recovery in Linear
Block Codes", arXiv:2603.02031 (v1), https://arxiv.org/abs/2603.02031. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.EntropyTail
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2603_02031.Algorithm
public import Papers.arxiv_2603_02031.RankPerturbation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Source Discrepancies and Counterexamples

This module formalizes compiling counterexamples to four statement/proof-step discrepancies in
Vedantam and Ganti, *Characterization of Blind Code Rate Recovery in Linear Block Codes*
(`arXiv:2603.02031v1`):

1. **Appendix A minimum-distance bound (`\eqref{mindist}`, line 329)**: dropping `(1 - d_m / M_s)`
   from `4 (d_m / M_s)(1 - d_m / M_s) ≥ (1 - d / M_s)²` yields `d_m ≥ (M_s - d)² / (4 M_s)` rather
   than `(M_s - d)² / (2 M_s)` (and the preprint writes `k` for the subspace dimension `d`). For
   `M_s = 10`, `d = 1`, and `d_m = 4`, `H₂(4 / 10) ≥ 1 - 1 / 10` holds, yet
   `4 < (10 - 1)² / (2 · 10) = 81 / 20`.
2. **Section IV Theorem 1 (`\eqref{rankincrease}`, lines 178–183) and Appendix A (lines 331–340)**:
   - Error cancellation `e_p = ∑_{i=1}^d e_i ≠ 0` preserves linear dependence even when total error
     weight is strictly below `d_m` (witnessed on the `[3, 1, 3]` repetition code with `e₁ = e_p`).
   - Even in the intended large-block, low-error regime (`M_s = 1000 ≫ d = 1`, `p_e' = 1 / 50`,
     `M_s p_e' = 20`, `d_m = 500` satisfying `H₂(d_m / M_s) = 1 ≥ 1 - d / M_s`), the error
     cancellation event `e₁ = e_p ≠ 0` alone forces `p₁` strictly below both `\eqref{rankincrease}`
     and its factor-of-4-repaired Gaussian CDF counterpart.
3. **Section III Step 3 (line 143) vs. Section IV Theorem 2 & Appendix B (lines 350–380)**:
   Step 3 filters frames via strict inequality `j_i < t₂` (`isSuitableFrameStrict`), whereas
   Theorem 2 and Appendix B define the truncated Binomial law via `K ≤ t₂` (`isSuitableFrameLe`).
4. **Appendix B remainder exponent (line 393)**: splitting `F(t₂; n - 1, p_u)` gives remainder
   `C(n - 1, t₂) p_u^{t₂} (1 - p_u)^{n - 1 - t₂}` with exponent `n - 1 - t₂` rather than `1 - t₂`.

## Main declarations

- `Papers.arxiv_2603_02031.exists_counterexample_appendixA_mindist`: counterexample to
  `d_m ≥ (M_s - d)² / (2 M_s)` under `H₂(d_m / M_s) ≥ 1 - d / M_s`.
- `Papers.arxiv_2603_02031.exists_counterexample_appendixA_mindist_code`: explicit `[10, 1, 4]`
  binary linear code realizing the Appendix A minimum-distance counterexample.
- `Papers.arxiv_2603_02031.exists_counterexample_rank_cancellation`: counterexample showing rank
  preservation under nonzero error cancellation below `Set.hammingMinDist`.
- `Papers.arxiv_2603_02031.exists_counterexample_theorem1_large_block`: large-block
  intended-regime refutation of `\eqref{rankincrease}` and its factor-of-4-repaired Gaussian CDF
  counterpart.
- `Papers.arxiv_2603_02031.exists_counterexample_suitability_strict_vs_le`: boundary discrepancy
  between `j_i < t₂` and `j_i ≤ t₂` under all standing parameter bounds (`t₁ ∈ (0, 1]`,
  `0 < t₂ ≤ n`).
- `Papers.arxiv_2603_02031.exists_counterexample_appendixB_remainder_exponent_zpow`: integer-power
  (`ℤ`-exponent) counterexample to the remainder exponent `1 - t₂` vs. `n - 1 - t₂` with
  `1 ≤ t₂ ≤ n - 1`.

## Source correspondence

- `withappendices.tex`: Section III Step 3 (line 143), Section IV
  Theorem 1 (`\eqref{rankincrease}`, lines 178–183), Appendix A (`\eqref{mindist}`, line 329), and
  Appendix B (line 393).

## Formalization notes

See `Papers/arxiv_2603_02031/README.md` (`## Refuted Key Results` and `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2603_02031

open Matrix Finset Real MeasureTheory
open scoped BigOperators ENNReal NNReal

/-- Counterexample to Appendix A eq. `\eqref{mindist}` (`d_m ≥ (M_s - d)² / (2 M_s)`): for
`M_s = 10`, `d = 1`, and `d_m = 4`, the binary entropy hypothesis `H₂(d_m / M_s) ≥ 1 - d / M_s`
holds, yet `d_m = 4 < 81 / 20 = (10 - 1)² / (2 · 10)`. -/
theorem exists_counterexample_appendixA_mindist :
    ∃ M_s d d_m : ℕ, 0 < M_s ∧ d ≤ M_s ∧ d_m ≤ M_s ∧
      1 - (d : ℝ) / M_s ≤ Real.qaryEntropyBase 2 ((d_m : ℝ) / M_s) ∧
      (d_m : ℝ) < ((M_s - d : ℝ) ^ 2) / (2 * M_s) := by
  refine ⟨10, 1, 4, by decide, by decide, by decide, ?_, by norm_num⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv : ((4 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) = 2 / 5 := by norm_num
  have hsub : 1 - (2 / 5 : ℝ) = 3 / 5 := by norm_num
  rw [hdiv, ← Real.qaryEntropyReal_natCast, Real.qaryEntropyReal_def]
  simp only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, mul_zero, zero_add]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hsub]
  simp only [Real.negMulLog_def]
  rw [le_div_iff₀ hlog2_pos]
  have hlog_ineq : (9 : ℝ) * Real.log 2 ≤ -4 * Real.log (2 / 5) - 6 * Real.log (3 / 5) := by
    have hlog_lhs : (9 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (9 : ℕ)) := by
      rw [Real.log_pow]
      norm_num
    have hlog_rhs : -4 * Real.log (2 / 5) - 6 * Real.log (3 / 5) =
        Real.log (((5 / 2 : ℝ) ^ (4 : ℕ)) * ((5 / 3 : ℝ) ^ (6 : ℕ))) := by
      have h1 : Real.log (2 / 5 : ℝ) = -Real.log (5 / 2) := by
        rw [← Real.log_inv]
        norm_num
      have h2 : Real.log (3 / 5 : ℝ) = -Real.log (5 / 3) := by
        rw [← Real.log_inv]
        norm_num
      rw [h1, h2, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      ring
    rw [hlog_lhs, hlog_rhs]
    exact Real.log_le_log (by positivity) (by norm_num)
  linarith

/-- Counterexample to the unamended rank-increase claim in Appendix A (lines 331–335): on the
`[3, 1, 3]` repetition code (`M_s = 3`, `d = 1`, `hammingMinDist = 3`), adding the identical
weight-`1` error vector `e₁ = e_p = (1, 0, 0)` gives total error weight `2 < 3 = d_m`, yet the
perturbed `3 × 2` matrix still has rank `1 ≠ d + 1`. -/
theorem exists_counterexample_rank_cancellation :
    ∃ (M_s d : ℕ) (m : Fin d → Fin M_s → ZMod 2) (e : Fin d → Fin M_s → ZMod 2)
      (ep : Fin M_s → ZMod 2),
      LinearIndependent (ZMod 2) m ∧
      0 < hammingNorm ep + ∑ i : Fin d, hammingNorm (e i) ∧
      hammingNorm ep + ∑ i : Fin d, hammingNorm (e i) <
        (Submodule.span (ZMod 2) (Set.range m) : Set (Fin M_s → ZMod 2)).hammingMinDist ∧
      (augmentedWordMatrix (fun i ↦ m i + e i) ((∑ i, m i) + ep)).rank ≠ d + 1 := by
  let m : Fin 1 → Fin 3 → ZMod 2 := fun _ _ ↦ 1
  let e : Fin 1 → Fin 3 → ZMod 2 := fun _ ↦ Pi.single 0 1
  let ep : Fin 3 → ZMod 2 := Pi.single 0 1
  refine ⟨3, 1, m, e, ep, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    have h0 := congrFun hg 0
    simpa [m] using h0
  · have hep : hammingNorm ep = 1 := by decide
    have he0 : hammingNorm (e 0) = 1 := by decide
    simp [hep, he0]
  · have hep : hammingNorm ep = 1 := by decide
    have he0 : hammingNorm (e 0) = 1 := by decide
    have hdm :
        3 ≤ (Submodule.span (ZMod 2) (Set.range m) : Set (Fin 3 → ZMod 2)).hammingMinDist := by
      have hne : (Submodule.span (ZMod 2) (Set.range m)).toAddSubgroup ≠ ⊥ := by
        intro hbot
        have hmem : m 0 ∈ (Submodule.span (ZMod 2) (Set.range m)).toAddSubgroup :=
          Submodule.subset_span (Set.mem_range_self 0)
        rw [hbot, AddSubgroup.mem_bot] at hmem
        exact absurd hmem (by decide)
      refine (Set.le_hammingMinDist_iff_hammingNorm hne).mpr fun x hx hxne ↦ ?_
      change x ∈ Submodule.span (ZMod 2) (Set.range m) at hx
      rw [Set.range_unique, Submodule.mem_span_singleton] at hx
      obtain ⟨a, rfl⟩ := hx
      fin_cases a
      · exact absurd rfl hxne
      · decide
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hep, he0]
    omega
  · have hrank_le : (augmentedWordMatrix (fun i ↦ m i + e i) ((∑ i, m i) + ep)).rank ≤ 1 := by
      rw [Matrix.rank_eq_finrank_span_cols]
      have hrange : Set.range (augmentedWordMatrix (fun i ↦ m i + e i) ((∑ i, m i) + ep)).col ⊆
          {m 0 + e 0} := by
        rintro _ ⟨j, rfl⟩
        fin_cases j
        · exact Set.mem_singleton_iff.mpr (by ext r; fin_cases r <;> decide)
        · exact Set.mem_singleton_iff.mpr (by ext r; fin_cases r <;> decide)
      calc
        Module.finrank (ZMod 2)
            (Submodule.span (ZMod 2)
              (Set.range (augmentedWordMatrix (fun i ↦ m i + e i) ((∑ i, m i) + ep)).col))
            ≤ Module.finrank (ZMod 2)
                (Submodule.span (ZMod 2) ({m 0 + e 0} : Set (Fin 3 → ZMod 2))) :=
          Submodule.finrank_mono (Submodule.span_mono hrange)
        _ ≤ ({m 0 + e 0} : Set (Fin 3 → ZMod 2)).toFinset.card := finrank_span_le_card _
        _ = 1 := by simp
    omega

private lemma pow_sub_pow_ge_mul {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (a - b) * b ^ n ≤ a ^ (n + 1) - b ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have ih := pow_sub_pow_ge_mul hb hba n
    have hdiff_nn : 0 ≤ a ^ (n + 1) - b ^ (n + 1) :=
      sub_nonneg.mpr (pow_le_pow_left₀ hb hba (n + 1))
    have h1 : b * (a ^ (n + 1) - b ^ (n + 1)) ≤ a * (a ^ (n + 1) - b ^ (n + 1)) :=
      mul_le_mul_of_nonneg_right hba hdiff_nn
    have h2 : b * (((n + 1 : ℕ) : ℝ) * (a - b) * b ^ n) ≤ b * (a ^ (n + 1) - b ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left ih hb
    have hstep : a ^ (n + 2) - b ^ (n + 2) =
        a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1) := by ring
    have hrhs : ((n + 2 : ℕ) : ℝ) * (a - b) * b ^ (n + 1) =
        b * (((n + 1 : ℕ) : ℝ) * (a - b) * b ^ n) + (a - b) * b ^ (n + 1) := by
      push_cast
      ring
    linarith

private lemma measureReal_errorMatrixLaw_eq_cols (M_s : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    (errorMatrixLaw 1 M_s p).real
        {ω : Fin 2 × Fin M_s → ZMod 2 | ∀ r : Fin M_s, ω (0, r) = ω (1, r)} =
      ((p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2) ^ M_s := by
  let μ := errorMatrixLaw 1 M_s p
  let ν := ProbabilityTheory.bernoulliMeasure (1 : ZMod 2) (0 : ZMod 2) p
  let diag : (Fin M_s → ZMod 2) → (Fin 2 × Fin M_s → ZMod 2) := fun v x ↦ v x.2
  have hdiag_inj : Function.Injective diag := by
    intro v₁ v₂ h
    ext r
    exact congrFun h (0, r)
  have hset_eq :
      {ω : Fin 2 × Fin M_s → ZMod 2 | ∀ r : Fin M_s, ω (0, r) = ω (1, r)} =
        ⋃ v ∈ (Finset.univ : Finset (Fin M_s → ZMod 2)), {diag v} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and,
      Set.mem_singleton_iff]
    constructor
    · intro h
      refine ⟨fun r ↦ ω (0, r), ?_⟩
      ext ⟨j, r⟩
      fin_cases j
      · rfl
      · exact (h r).symm
    · rintro ⟨v, rfl⟩ r
      rfl
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M_s → ZMod 2))
      (fun v ↦ ({diag v} : Set (Fin 2 × Fin M_s → ZMod 2))) := by
    intro v₁ _ v₂ _ hne
    change Disjoint ({diag v₁} : Set _) {diag v₂}
    rw [Set.disjoint_singleton]
    exact hdiag_inj.ne hne
  have hμ_fin : IsFiniteMeasure μ := by
    change IsFiniteMeasure (errorMatrixLaw 1 M_s p)
    rw [errorMatrixLaw_def]
    infer_instance
  have hsum :
      μ.real {ω : Fin 2 × Fin M_s → ZMod 2 | ∀ r : Fin M_s, ω (0, r) = ω (1, r)} =
        ∑ v : Fin M_s → ZMod 2, μ.real {diag v} := by
    rw [hset_eq]
    exact measureReal_biUnion_finset hdisj (fun v _ ↦ measurableSet_singleton _)
  have hsingle : ∀ v : Fin M_s → ZMod 2,
      μ.real {diag v} = ∏ r : Fin M_s, (ν.real {v r}) ^ 2 := by
    intro v
    change (errorMatrixLaw 1 M_s p).real {diag v} = _
    rw [errorMatrixLaw_def, ← Set.univ_pi_singleton (diag v), measureReal_def, Measure.pi_pi,
      ENNReal.toReal_prod]
    simp only [← measureReal_def, diag]
    rw [Fintype.prod_prod_type, Fin.prod_univ_succ, Fin.prod_univ_one]
    simp only [← Finset.prod_mul_distrib, sq]
    rfl
  have h0 : ν.real {(0 : ZMod 2)} = 1 - (p : ℝ) :=
    ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem p
      (measurableSet_singleton (0 : ZMod 2)) (by decide) (Set.mem_singleton (0 : ZMod 2))
  have h1 : ν.real {(1 : ZMod 2)} = (p : ℝ) :=
    ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem p
      (measurableSet_singleton (1 : ZMod 2)) (Set.mem_singleton (1 : ZMod 2)) (by decide)
  have hpair : ∑ b : ZMod 2, (ν.real {b}) ^ 2 = (p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2 := by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), h0, h1]
    ring
  calc
    μ.real {ω : Fin 2 × Fin M_s → ZMod 2 | ∀ r : Fin M_s, ω (0, r) = ω (1, r)}
        = ∑ v : Fin M_s → ZMod 2, ∏ r : Fin M_s, (ν.real {v r}) ^ 2 := by
          rw [hsum]
          exact Finset.sum_congr rfl fun v _ ↦ hsingle v
    _ = ∏ _r : Fin M_s, ∑ b : ZMod 2, (ν.real {b}) ^ 2 :=
          (Fintype.prod_sum (fun (_ : Fin M_s) (b : ZMod 2) ↦ (ν.real {b}) ^ 2)).symm
    _ = ((p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2) ^ M_s := by
          simp [hpair]

private lemma gaussianQ_le_exp_neg_42_of_gt_20 {z : ℝ} (hz : 20 < z) :
    ProbabilityTheory.gaussianQ z ≤ Real.exp (-42) := by
  have hanti : ProbabilityTheory.gaussianQ z ≤ ProbabilityTheory.gaussianQ 20 :=
    ProbabilityTheory.antitone_gaussianQ hz.le
  have hbound : ProbabilityTheory.gaussianQ 20 ≤ (1 / 2 : ℝ) * Real.exp (-(20 : ℝ) ^ 2 / 2) :=
    ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two (by norm_num)
  have hexp : Real.exp (-(20 : ℝ) ^ 2 / 2) ≤ Real.exp (-42) :=
    Real.exp_le_exp.mpr (by norm_num)
  have hexp_pos : 0 ≤ Real.exp (-42) := (Real.exp_pos _).le
  linarith

/-- Large-block intended-regime refutation of Section IV Theorem 1 (`\eqref{rankincrease}`,
`withappendices.tex:178–183`): even with `M_s = 1000 ≫ d = 1`, `pe = 1 / 50 ≪ 1 / (d + 1)`,
large `M_s * pe = 20`, and a code of minimum distance `d_m = 500` satisfying the Gilbert–Varshamov
entropy condition `H₂(d_m / M_s) = 1 ≥ 1 - d / M_s`, the conditional rank-increase probability
`p₁` is strictly less than BOTH the preprint's eq. `\eqref{rankincrease}` Gaussian CDF bound
AND its factor-of-4-repaired counterpart. -/
theorem exists_counterexample_theorem1_large_block :
    ∃ (M_s d : ℕ) (m : Fin d → Fin M_s → ZMod 2) (pe : ℝ)
      (hpe0 : 0 < pe) (hpe1 : pe < 1),
      100 * d < M_s ∧
      (10 : ℝ) ≤ (M_s : ℝ) * pe ∧
      pe ≤ 1 / (10 * ((d : ℝ) + 1)) ∧
      LinearIndependent (ZMod 2) m ∧
      1 - (d : ℝ) / M_s ≤
        Real.qaryEntropyBase 2
          (((Submodule.span (ZMod 2) (Set.range m) :
            Set (Fin M_s → ZMod 2)).hammingMinDist : ℝ) / M_s) ∧
      condRankIncreaseProb m (∑ i, m i) ⟨pe, hpe0.le, hpe1.le⟩ <
        1 - ProbabilityTheory.gaussianQ
          (((M_s - d : ℝ) ^ 2 - 2 * (M_s : ℝ) ^ 2 * (d + 1 : ℝ) * pe) /
            (2 * (M_s : ℝ) * (d + 1 : ℝ) * Real.sqrt ((M_s : ℝ) * pe * (1 - pe)))) ∧
      condRankIncreaseProb m (∑ i, m i) ⟨pe, hpe0.le, hpe1.le⟩ <
        1 - ProbabilityTheory.gaussianQ
          (((M_s - d : ℝ) ^ 2 - 4 * (M_s : ℝ) ^ 2 * (d + 1 : ℝ) * pe) /
            (4 * (M_s : ℝ) * (d + 1 : ℝ) * Real.sqrt ((M_s : ℝ) * pe * (1 - pe)))) := by
  let m : Fin 1 → Fin 1000 → ZMod 2 := fun _ r ↦ if r.val < 500 then 1 else 0
  have hpe0 : (0 : ℝ) < 1 / 50 := by norm_num
  have hpe1 : (1 / 50 : ℝ) < 1 := by norm_num
  set pnn : Set.Icc (0 : ℝ) 1 := ⟨1 / 50, hpe0.le, hpe1.le⟩
  have hm : LinearIndependent (ZMod 2) m := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    have h0 := congrFun hg ⟨0, by decide⟩
    simpa [m] using h0
  have hnorm_m0 : hammingNorm (m 0) = 500 := by
    have hfilt : (Finset.univ.filter fun r : Fin 1000 ↦ m 0 r ≠ 0) =
        Finset.univ.image (Fin.castLE (by decide : 500 ≤ 1000)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, m]
      constructor
      · intro hr
        have hlt : r.val < 500 := by
          by_contra hge
          simp [hge] at hr
        exact ⟨⟨r.val, hlt⟩, Fin.ext rfl⟩
      · rintro ⟨x, rfl⟩
        simp [x.isLt]
    rw [hammingNorm, hfilt, Finset.card_image_of_injective _ (Fin.castLE_injective _),
      Finset.card_univ, Fintype.card_fin]
  have hdm :
      (Submodule.span (ZMod 2) (Set.range m) : Set (Fin 1000 → ZMod 2)).hammingMinDist = 500 := by
    refine le_antisymm ?_ ?_
    · have hle := Set.hammingMinDist_le_hammingNorm
        (Submodule.zero_mem (Submodule.span (ZMod 2) (Set.range m)))
        (Submodule.subset_span (Set.mem_range_self (0 : Fin 1)))
        (hm.ne_zero 0)
      omega
    · have hne : (Submodule.span (ZMod 2) (Set.range m)).toAddSubgroup ≠ ⊥ := by
        intro hbot
        have hmem : m 0 ∈ (Submodule.span (ZMod 2) (Set.range m)).toAddSubgroup :=
          Submodule.subset_span (Set.mem_range_self 0)
        rw [hbot, AddSubgroup.mem_bot] at hmem
        exact hm.ne_zero 0 hmem
      refine (Set.le_hammingMinDist_iff_hammingNorm hne).mpr fun x hx hxne ↦ ?_
      change x ∈ Submodule.span (ZMod 2) (Set.range m) at hx
      rw [Set.range_unique, Submodule.mem_span_singleton] at hx
      obtain ⟨a, rfl⟩ := hx
      have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
      rcases ha with rfl | rfl
      · exact absurd (zero_smul (ZMod 2) (m 0)) hxne
      · simp [hnorm_m0]
  have hentropy : 1 - ((1 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) ≤
      Real.qaryEntropyBase 2
        (((Submodule.span (ZMod 2) (Set.range m) :
          Set (Fin 1000 → ZMod 2)).hammingMinDist : ℝ) / ((1000 : ℕ) : ℝ)) := by
    rw [hdm]
    have hdiv : ((500 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [hdiv, ← Real.qaryEntropyReal_natCast, show ((2 : ℕ) : ℝ) = 2 by norm_num,
      Real.qaryEntropyReal_two_half]
    norm_num
  set μ := errorMatrixLaw 1 1000 pnn
  have hμ_prob : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (errorMatrixLaw 1 1000 pnn)
    rw [errorMatrixLaw_def]
    infer_instance
  let Eeq : Set (Fin 2 × Fin 1000 → ZMod 2) := {ω | ∀ r : Fin 1000, ω (0, r) = ω (1, r)}
  let Ecancel : Set (Fin 2 × Fin 1000 → ZMod 2) := Eeq \ {(0 : Fin 2 × Fin 1000 → ZMod 2)}
  have hcancel_meas : μ.real Ecancel =
      (2402 / 2500 : ℝ) ^ 1000 - (2401 / 2500 : ℝ) ^ 1000 := by
    have hsub : {(0 : Fin 2 × Fin 1000 → ZMod 2)} ⊆ Eeq := by
      intro ω hω
      rw [Set.mem_singleton_iff] at hω
      subst hω
      intro r
      rfl
    dsimp only [Ecancel]
    rw [measureReal_sdiff (μ := μ) hsub (measurableSet_singleton _) (measure_ne_top μ Eeq),
      measureReal_errorMatrixLaw_eq_cols 1000 pnn, measureReal_errorMatrixLaw_zero 1 1000 pnn]
    have h1 : ((pnn : ℝ) ^ 2 + (1 - (pnn : ℝ)) ^ 2) = 2402 / 2500 := by
      simp only [pnn]
      norm_num
    have h2 : (1 - (pnn : ℝ)) ^ ((1 + 1) * 1000) = (2401 / 2500 : ℝ) ^ 1000 := by
      rw [show (1 + 1) * 1000 = 2 * 1000 by norm_num, pow_mul,
        show (1 - (pnn : ℝ)) ^ 2 = 2401 / 2500 by simp only [pnn]; norm_num]
    rw [h1, h2]
  have hcancel_gt : Real.exp (-42) < μ.real Ecancel := by
    have hpow_ge :
        (2 / 5 : ℝ) * (2401 / 2500 : ℝ) ^ 999 ≤
          (2402 / 2500 : ℝ) ^ 1000 - (2401 / 2500 : ℝ) ^ 1000 := by
      have h := pow_sub_pow_ge_mul (a := (2402 / 2500 : ℝ)) (b := (2401 / 2500 : ℝ))
        (by norm_num) (by norm_num) 999
      have hcoeff : ((999 + 1 : ℕ) : ℝ) * (2402 / 2500 - 2401 / 2500) = 2 / 5 := by norm_num
      rw [hcoeff] at h
      exact h
    have hpow_mono : (2401 / 2500 : ℝ) ^ 1000 ≤ (2401 / 2500 : ℝ) ^ 999 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
    have h49 : Real.exp (-41) ≤ (2401 / 2500 : ℝ) ^ 1000 := by
      have hadd : (50 / 49 : ℝ) ≤ Real.exp (1 / 49) := by
        linarith [Real.add_one_le_exp (1 / 49 : ℝ)]
      have hinv : Real.exp (-(1 / 49 : ℝ)) ≤ 49 / 50 := by
        rw [Real.exp_neg]
        calc
          (Real.exp (1 / 49))⁻¹ ≤ (50 / 49 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num) hadd
          _ = 49 / 50 := by norm_num
      have h2000 : (Real.exp (-(1 / 49 : ℝ))) ^ 2000 ≤ (49 / 50 : ℝ) ^ 2000 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hinv 2000
      rw [← Real.exp_nat_mul] at h2000
      have h2401 : (49 / 50 : ℝ) ^ 2000 = (2401 / 2500 : ℝ) ^ 1000 := by
        rw [show (2000 : ℕ) = 2 * 1000 by norm_num, pow_mul]
        norm_num
      have hle41 : Real.exp (-41) ≤ Real.exp ((2000 : ℕ) * -(1 / 49 : ℝ)) :=
        Real.exp_le_exp.mpr (by norm_num)
      exact hle41.trans (h2000.trans h2401.le)
    have h25 : Real.exp (-1) < (2 / 5 : ℝ) := by
      rw [Real.exp_neg]
      have he1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc
        (Real.exp 1)⁻¹ < (5 / 2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he1
        _ = 2 / 5 := by norm_num
    have hexp_split : Real.exp (-42) = Real.exp (-1) * Real.exp (-41) := by
      rw [← Real.exp_add]
      norm_num
    rw [hcancel_meas, hexp_split]
    calc
      Real.exp (-1) * Real.exp (-41)
          < (2 / 5 : ℝ) * Real.exp (-41) := mul_lt_mul_of_pos_right h25 (Real.exp_pos _)
      _ ≤ (2 / 5 : ℝ) * (2401 / 2500 : ℝ) ^ 1000 := mul_le_mul_of_nonneg_left h49 (by norm_num)
      _ ≤ (2 / 5 : ℝ) * (2401 / 2500 : ℝ) ^ 999 :=
            mul_le_mul_of_nonneg_left hpow_mono (by norm_num)
      _ ≤ (2402 / 2500 : ℝ) ^ 1000 - (2401 / 2500 : ℝ) ^ 1000 := hpow_ge
  have hcond_lt : condRankIncreaseProb m (∑ i, m i) pnn < 1 - Real.exp (-42) := by
    let A : Set (Fin 2 × Fin 1000 → ZMod 2) :=
      {ω | (augmentedWordMatrix (fun i r ↦ m i r + ω (i.castSucc, r))
          (fun r ↦ (∑ i, m i) r + ω (Fin.last 1, r))).rank = 2 ∧ 0 < errorMatrixWeight ω}
    let B : Set (Fin 2 × Fin 1000 → ZMod 2) := {ω | 0 < errorMatrixWeight ω}
    have hsub_union : A ∪ Ecancel ⊆ B := by
      rintro ω (hA | hC)
      · exact hA.2
      · change 0 < errorMatrixWeight ω
        rw [Nat.pos_iff_ne_zero]
        intro h0
        exact hC.2 ((errorMatrixWeight_eq_zero_iff ω).mp h0)
    have hdisj_AC : Disjoint A Ecancel := by
      rw [Set.disjoint_left]
      intro ω hA hC
      have hrank_le :
          (augmentedWordMatrix (fun i r ↦ m i r + ω (i.castSucc, r))
            (fun r ↦ (∑ i, m i) r + ω (Fin.last 1, r))).rank ≤ 1 := by
        rw [Matrix.rank_eq_finrank_span_cols]
        let v : Fin 1000 → ZMod 2 := fun r ↦ m 0 r + ω (0, r)
        have hrange :
            Set.range (augmentedWordMatrix (fun i r ↦ m i r + ω (i.castSucc, r))
              (fun r ↦ (∑ i, m i) r + ω (Fin.last 1, r))).col ⊆ {v} := by
          rintro _ ⟨j, rfl⟩
          induction j using Fin.lastCases with
          | last =>
            refine Set.mem_singleton_iff.mpr ?_
            rw [augmentedWordMatrix_col_last]
            ext r
            have hEq : ω (0, r) = ω (1, r) := hC.1 r
            simp [v, hEq]
          | cast i =>
            fin_cases i
            refine Set.mem_singleton_iff.mpr ?_
            rw [augmentedWordMatrix_col_castSucc]
            rfl
        calc
          Module.finrank (ZMod 2)
              (Submodule.span (ZMod 2)
                (Set.range (augmentedWordMatrix (fun i r ↦ m i r + ω (i.castSucc, r))
                  (fun r ↦ (∑ i, m i) r + ω (Fin.last 1, r))).col))
              ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({v} : Set (Fin 1000 → ZMod 2))) :=
            Submodule.finrank_mono (Submodule.span_mono hrange)
          _ ≤ ({v} : Set (Fin 1000 → ZMod 2)).toFinset.card := finrank_span_le_card _
          _ = 1 := by simp
      have hA1 : _ = 2 := hA.1
      omega
    have hadd_le : μ.real A + μ.real Ecancel ≤ μ.real B := by
      rw [← measureReal_union hdisj_AC (MeasurableSet.of_discrete)]
      exact measureReal_mono hsub_union
    have hB_pos : 0 < μ.real B := by
      have hle : μ.real Ecancel ≤ μ.real B :=
        measureReal_mono (Set.subset_union_right.trans hsub_union)
      linarith [Real.exp_pos (-42), hcancel_gt, hle]
    have hB_le1 : μ.real B ≤ 1 := by
      calc
        μ.real B ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ
    have hdiv_le : μ.real A / μ.real B ≤ 1 - μ.real Ecancel := by
      rw [div_le_iff₀ hB_pos]
      have hmul : μ.real B * μ.real Ecancel ≤ 1 * μ.real Ecancel :=
        mul_le_mul_of_nonneg_right hB_le1 measureReal_nonneg
      linarith
    change μ.real A / μ.real B < 1 - Real.exp (-42)
    linarith
  have hsqrt_pos : 0 < Real.sqrt ((1000 : ℝ) * (1 / 50) * (1 - 1 / 50)) :=
    Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt ((1000 : ℝ) * (1 / 50) * (1 - 1 / 50)) < 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hz1 : 20 <
      (((1000 : ℕ) - (1 : ℕ) : ℝ) ^ 2 - 2 * ((1000 : ℕ) : ℝ) ^ 2 * ((1 : ℕ) + 1 : ℝ) * (1 / 50)) /
        (2 * ((1000 : ℕ) : ℝ) * ((1 : ℕ) + 1 : ℝ) *
          Real.sqrt (((1000 : ℕ) : ℝ) * (1 / 50) * (1 - 1 / 50))) := by
    rw [lt_div_iff₀ (by positivity)]
    push_cast
    linarith
  have hz2 : 20 <
      (((1000 : ℕ) - (1 : ℕ) : ℝ) ^ 2 - 4 * ((1000 : ℕ) : ℝ) ^ 2 * ((1 : ℕ) + 1 : ℝ) * (1 / 50)) /
        (4 * ((1000 : ℕ) : ℝ) * ((1 : ℕ) + 1 : ℝ) *
          Real.sqrt (((1000 : ℕ) : ℝ) * (1 / 50) * (1 - 1 / 50))) := by
    rw [lt_div_iff₀ (by positivity)]
    push_cast
    linarith
  refine ⟨1000, 1, m, 1 / 50, hpe0, hpe1, by decide, by norm_num, by norm_num, hm, hentropy,
    ?_, ?_⟩
  · linarith [hcond_lt, gaussianQ_le_exp_neg_42_of_gt_20 hz1]
  · linarith [hcond_lt, gaussianQ_le_exp_neg_42_of_gt_20 hz2]

/-- Boundary discrepancy between Section III Step 3 (`j_i < t₂`) and Section IV Theorem 2 /
Appendix B (`K ≤ t₂`) under all standing parameter bounds (`t₁ ∈ (0, 1]`, `0 < t₂ ≤ n`): a
received frame `![0, 1]` of length `n = 2` with `t₁ = 1 / 2` has exactly `t₂ = 1` unreliable bit
and is accepted by `isSuitableFrameLe` (`≤ t₂`) while rejected by `isSuitableFrameStrict`
(`< t₂`). -/
theorem exists_counterexample_suitability_strict_vs_le :
    ∃ (n t₂ : ℕ) (t₁ : ℝ) (r : Fin n → ℝ),
      0 < n ∧ 0 < t₁ ∧ t₁ ≤ 1 ∧ 0 < t₂ ∧ t₂ ≤ n ∧
      isSuitableFrameLe t₁ t₂ r ∧ ¬ isSuitableFrameStrict t₁ t₂ r := by
  let r : Fin 2 → ℝ := ![0, 1]
  have hcnt : unreliableFrameBits (1 / 2 : ℝ) r = 1 := by
    rw [unreliableFrameBits_def]
    have hfilt :
        (@Finset.univ.filter (Fin 2) (fun l : Fin 2 ↦ |r l| < (1 / 2 : ℝ))
          (Classical.decPred _)) = {(0 : Fin 2)} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases l <;> norm_num [r]
    rw [hfilt, Finset.card_singleton]
  refine ⟨2, 1, 1 / 2, r, by decide, by norm_num, by norm_num, by decide, by decide, ?_, ?_⟩
  · rw [isSuitableFrameLe_def, hcnt]
  · rw [isSuitableFrameStrict_def, hcnt]
    omega

/-- Explicit binary linear code realization of the minimum-distance counterexample: the `[10, 1, 4]`
code generated by `m 0 = (1, 1, 1, 1, 0, 0, 0, 0, 0, 0)` has `LinearIndependent (ZMod 2) m`,
minimum distance `d_m = 4`, satisfies `1 - 1 / 10 ≤ H₂(d_m / 10)`, and violates
`d_m ≥ (10 - 1)² / (2 · 10)`. -/
theorem exists_counterexample_appendixA_mindist_code :
    ∃ (m : Fin 1 → Fin 10 → ZMod 2),
      LinearIndependent (ZMod 2) m ∧
      (Submodule.span (ZMod 2) (Set.range m) : Set (Fin 10 → ZMod 2)).hammingMinDist = 4 ∧
      1 - (1 : ℝ) / 10 ≤
        Real.qaryEntropyBase 2
          (((Submodule.span (ZMod 2) (Set.range m) :
            Set (Fin 10 → ZMod 2)).hammingMinDist : ℝ) / 10) ∧
      ((Submodule.span (ZMod 2) (Set.range m) :
        Set (Fin 10 → ZMod 2)).hammingMinDist : ℝ) < ((10 - 1 : ℝ) ^ 2) / (2 * 10) := by
  let m : Fin 1 → Fin 10 → ZMod 2 := fun _ ↦ ![1, 1, 1, 1, 0, 0, 0, 0, 0, 0]
  have hm : LinearIndependent (ZMod 2) m := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    have h0 := congrFun hg 0
    simpa [m] using h0
  have hnorm : hammingNorm (m 0) = 4 := by decide
  have hdm :
      (Submodule.span (ZMod 2) (Set.range m) : Set (Fin 10 → ZMod 2)).hammingMinDist = 4 := by
    refine le_antisymm ?_ ?_
    · have hle := Set.hammingMinDist_le_hammingNorm
        (Submodule.zero_mem (Submodule.span (ZMod 2) (Set.range m)))
        (Submodule.subset_span (Set.mem_range_self (0 : Fin 1)))
        (hm.ne_zero 0)
      omega
    · have hne : (Submodule.span (ZMod 2) (Set.range m)).toAddSubgroup ≠ ⊥ := by
        intro hbot
        have hmem : m 0 ∈ (Submodule.span (ZMod 2) (Set.range m)).toAddSubgroup :=
          Submodule.subset_span (Set.mem_range_self 0)
        rw [hbot, AddSubgroup.mem_bot] at hmem
        exact hm.ne_zero 0 hmem
      refine (Set.le_hammingMinDist_iff_hammingNorm hne).mpr fun x hx hxne ↦ ?_
      change x ∈ Submodule.span (ZMod 2) (Set.range m) at hx
      rw [Set.range_unique, Submodule.mem_span_singleton] at hx
      obtain ⟨a, rfl⟩ := hx
      have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
      rcases ha with rfl | rfl
      · exact absurd (zero_smul (ZMod 2) (m 0)) hxne
      · simp [hnorm]
  refine ⟨m, hm, hdm, ?_, ?_⟩
  · rw [hdm]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hdiv : ((4 : ℕ) : ℝ) / 10 = 2 / 5 := by norm_num
    have hsub : 1 - (2 / 5 : ℝ) = 3 / 5 := by norm_num
    rw [hdiv, ← Real.qaryEntropyReal_natCast, Real.qaryEntropyReal_def]
    simp only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, mul_zero, zero_add]
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hsub]
    simp only [Real.negMulLog_def]
    rw [le_div_iff₀ hlog2_pos]
    have hlog_ineq : (9 : ℝ) * Real.log 2 ≤ -4 * Real.log (2 / 5) - 6 * Real.log (3 / 5) := by
      have hlog_lhs : (9 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (9 : ℕ)) := by
        rw [Real.log_pow]
        norm_num
      have hlog_rhs : -4 * Real.log (2 / 5) - 6 * Real.log (3 / 5) =
          Real.log (((5 / 2 : ℝ) ^ (4 : ℕ)) * ((5 / 3 : ℝ) ^ (6 : ℕ))) := by
        have h1 : Real.log (2 / 5 : ℝ) = -Real.log (5 / 2) := by
          rw [← Real.log_inv]
          norm_num
        have h2 : Real.log (3 / 5 : ℝ) = -Real.log (5 / 3) := by
          rw [← Real.log_inv]
          norm_num
        rw [h1, h2, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast
        ring
      rw [hlog_lhs, hlog_rhs]
      exact Real.log_le_log (by positivity) (by norm_num)
    linarith
  · rw [hdm]
    norm_num

/-- Integer-exponent (`ℤ`-power) counterexample to the remainder exponent `1 - t₂` vs.
`n - 1 - t₂` in Appendix B line 393 under standing bounds `1 ≤ t₂ ≤ n - 1`, avoiding
natural-number truncated subtraction: for `n = 4`, `t₂ = 2`, and `p = 1 / 2`,
`(1 - p) ^ (1 - t₂ : ℤ) = 2 ≠ 1 / 2 = (1 - p) ^ (n - 1 - t₂ : ℤ)`. -/
theorem exists_counterexample_appendixB_remainder_exponent_zpow :
    ∃ (n t₂ : ℕ) (p : ℝ),
      0 < n ∧ 1 ≤ t₂ ∧ t₂ ≤ n - 1 ∧ 0 < p ∧ p < 1 ∧
      (1 - p) ^ ((1 : ℤ) - (t₂ : ℤ)) ≠ (1 - p) ^ ((n : ℤ) - 1 - (t₂ : ℤ)) := by
  refine ⟨4, 2, 1 / 2, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
  norm_num

end Papers.arxiv_2603_02031
