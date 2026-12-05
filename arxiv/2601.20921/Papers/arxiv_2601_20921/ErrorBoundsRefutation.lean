module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu, "Stochastic
   Indexing Primitives for Non-Deterministic Molecular Archives", arXiv:2601.20921,
   https://arxiv.org/abs/2601.20921. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20921.InterferenceTools

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutations of Theorem 2, Theorem 3, and the Noise-Tolerance Corollary

Formally disproves the false-positive bound (**Theorem 2**, `thm:fp`, `main.tex:422-431`), the
false-negative bound (**Theorem 3**, `thm:fn`, `main.tex:461-475`), and the polynomial-capacity
**Noise-Tolerance Corollary** (`main.tex:489-491`) of Faruk Alpay and Levent Sarioglu,
*"Stochastic Indexing Primitives for Non-Deterministic Molecular Archives"* (`arXiv:2601.20921`),
under all standing and local hypotheses of the i.i.d. Rademacher random sign model and under both
Definition 1's literal circular correlation (`score`) and Plate's reversed correlation (`scoreRev`).

## Main results

- **Theorem 2 (`thm:fp`) refutation**: `thm_fp_false`, an exact finite-dimensional counterexample at
  `n = 1, d = 2, |Y| = 2, τ = 7, ε = exp (-49/4)` holding simultaneously for normalized and
  unnormalized memories, for both `score` and `scoreRev`, and for every decoder margin `Δ ∈ [0, 8]`.
- **Universal score-inversion bounds**: `hbf_score_inversion_prob_ge` and
  `hbf_scoreRev_inversion_prob_ge`, proving that for EVERY dimension `d ≥ 1` with
  `n = 16 d^5 + 3`, zero query error (`H = 0`), zero memory noise (`p_e = 0`), and ANY positive
  memory scaling `α > 0`, threshold `τ`, and margin `Δ ≥ 0`, the wrong candidate value strictly
  outscores the true value with probability at least `1 / 128`.
- **Theorem 3 (`thm:fn`) & Noise-Tolerance Corollary refutations**: `thm_fn_false`,
  `thm_fn_rev_false`, and `cor_noise_tolerance_false`.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace Papers.arxiv_2601_20921

/-! ### Refutation of Theorem 2 (False Positive Bound, `main.tex:422-431`) -/

section Theorem2Refutation

/-- In dimension `d = 2`, `circCorr` and `circCorrRev` coincide identically (`t + j = t + j` and
`0 + 1 = 1, 1 + 1 = 0` in `Fin 2`). -/
theorem score_eq_scoreRev_fin2 (M kq vy : Fin 2 → ℝ) :
    score M kq vy = scoreRev M kq vy := by
  simp only [score_apply, scoreRev_apply, vecInner_apply, circCorr_apply, circCorrRev_apply,
    Fin.sum_univ_two]
  have h00 : (0 : Fin 2) + 0 = 0 := by decide
  have h01 : (0 : Fin 2) + 1 = 1 := by decide
  have h10 : (1 : Fin 2) + 0 = 1 := by decide
  have h11 : (1 : Fin 2) + 1 = 0 := by decide
  rw [h00, h01, h10, h11]
  ring

/-- **Refutation of Theorem 2 (`thm:fp`, `main.tex:422-431`)**:
under all standing and local hypotheses of Theorem 2 (`n = 1, d = 2, |Y| = 2`, non-member query
`x_q = 1 ∉ {0}`, threshold `τ = 7`, target `ε = exp (-49 / 4)` so `τ = √(2 d ln (n / ε))`),
for EVERY decoder margin `Δ ∈ [0, 8]`, BOTH the normalized and unnormalized HBF decoders—and
both `score` and `scoreRev`—return a non-member output with probability at least `1 / 256`,
strictly violating Theorem 2's claimed upper bound `n * exp (-τ^2 / (2 d)) = exp (-49 / 4) = ε`. -/
theorem thm_fp_false :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin 2 ⊕ Fin 2 → Ω → Fin 2 → ℝ) (keys : Fin 1 → Fin 2) (vals : Fin 1 → Fin 2)
      (xq : Fin 2) (τ ε : ℝ),
      IsRandomSignModel X P ∧ Function.Injective keys ∧ Function.Injective vals ∧
      (∀ i : Fin 1, keys i ≠ xq) ∧ 0 < ε ∧
      τ = Real.sqrt (2 * (2 : ℕ) * Real.log ((1 : ℕ) / ε)) ∧
      (1 : ℕ) * Real.exp (-(τ ^ 2) / (2 * (2 : ℕ))) = ε ∧
      ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 8 →
        (1 : ℕ) * Real.exp (-(τ ^ 2) / (2 * (2 : ℕ))) <
          P.real {ω | (hbfDecode
            (normalizedMemory 1 (fun i ↦ X (Sum.inl (keys i)) ω)
              (fun i ↦ X (Sum.inr (vals i)) ω))
            (X (Sum.inl xq) ω) (fun w ↦ X (Sum.inr w) ω) τ Δ).isSome} ∧
        (1 : ℕ) * Real.exp (-(τ ^ 2) / (2 * (2 : ℕ))) <
          P.real {ω | (hbfDecode
            (unnormalizedMemory (fun i ↦ X (Sum.inl (keys i)) ω)
              (fun i ↦ X (Sum.inr (vals i)) ω))
            (X (Sum.inl xq) ω) (fun w ↦ X (Sum.inr w) ω) τ Δ).isSome} ∧
        (1 : ℕ) * Real.exp (-(τ ^ 2) / (2 * (2 : ℕ))) <
          P.real {ω | (hbfDecodeScores
            (fun w ↦ scoreRev (normalizedMemory 1 (fun i ↦ X (Sum.inl (keys i)) ω)
              (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl xq) ω) (X (Sum.inr w) ω))
            τ Δ).isSome} := by
  let ι := (Fin 2 ⊕ Fin 2) × Fin 2
  let Ω := ι → ℝ
  let P := rademacherTableMeasure ι
  let X : Fin 2 ⊕ Fin 2 → Ω → Fin 2 → ℝ := fun i ω j ↦ ω (i, j)
  let τ : ℝ := 7
  let ε : ℝ := Real.exp (-(49 / 4 : ℝ))
  have hM : IsRandomSignModel X P := isRandomSignModel_canonical (Fin 2 ⊕ Fin 2) 2
  have hε_pos : 0 < ε := Real.exp_pos _
  have hτ_eq : τ = Real.sqrt (2 * (2 : ℕ) * Real.log ((1 : ℕ) / ε)) := by
    simp only [τ, ε, Nat.cast_one, Nat.cast_ofNat, one_div, ← Real.exp_neg, neg_neg,
      Real.log_exp]
    norm_num
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbound_eq : (1 : ℕ) * Real.exp (-(τ ^ 2) / (2 * (2 : ℕ))) = ε := by
    simp only [τ, ε, Nat.cast_one, Nat.cast_ofNat, one_mul]
    congr 1
    norm_num
  let c : Ω := fun q ↦
    match q with
    | (Sum.inr 1, 1) => -1
    | _ => 1
  have hc_sign : ∀ q : ι, c q = 1 ∨ c q = -1 := by
    intro q
    rcases q with ⟨a | b, t⟩
    · left; rfl
    · fin_cases b <;> fin_cases t
      · left; rfl
      · left; rfl
      · left; rfl
      · right; rfl
  have hc_prob : P.real {c} = (1 / 256 : ℝ) := by
    rw [measureReal_def, rademacherTableMeasure_singleton c hc_sign]
    have hcard : Fintype.card ι = 8 := by decide
    rw [hcard]
    norm_num
  have h01 : (0 : Fin 2) + 1 = 1 := by decide
  have h11 : (1 : Fin 2) + 1 = 0 := by decide
  have h0s1 : (0 : Fin 2) - 1 = 1 := by decide
  have h1s0 : (1 : Fin 2) - 0 = 1 := by decide
  have h0s0 : (0 : Fin 2) - 0 = 0 := by decide
  have h1s1 : (1 : Fin 2) - 1 = 0 := by decide
  have hc_score0 : score (unnormalizedMemory (fun i : Fin 1 ↦ X (Sum.inl i.castSucc) c)
      (fun i : Fin 1 ↦ X (Sum.inr i.castSucc) c)) (X (Sum.inl 1) c) (X (Sum.inr 0) c) = 8 := by
    rw [score_unnormalizedMemory, Fin.sum_univ_one, score_apply, vecInner_apply]
    simp only [circCorr_apply, circConv_apply, Fin.sum_univ_two, h01, h11, h0s1, h1s0, h0s0, h1s1,
      Fin.castSucc_zero]
    change ((((1 * 1 + 1 * 1) * 1 + (1 * 1 + 1 * 1) * 1) * 1) +
      (((1 * 1 + 1 * 1) * 1 + (1 * 1 + 1 * 1) * 1) * 1)) = 8
    norm_num
  have hc_score1 : score (unnormalizedMemory (fun i : Fin 1 ↦ X (Sum.inl i.castSucc) c)
      (fun i : Fin 1 ↦ X (Sum.inr i.castSucc) c)) (X (Sum.inl 1) c) (X (Sum.inr 1) c) = 0 := by
    rw [score_unnormalizedMemory, Fin.sum_univ_one, score_apply, vecInner_apply]
    simp only [circCorr_apply, circConv_apply, Fin.sum_univ_two, h01, h11, h0s1, h1s0, h0s0, h1s1,
      Fin.castSucc_zero]
    change ((((1 * 1 + 1 * 1) * 1 + (1 * 1 + 1 * 1) * 1) * 1) +
      (((1 * 1 + 1 * 1) * 1 + (1 * 1 + 1 * 1) * 1) * (-1))) = 0
    norm_num
  have hnorm_eq : ∀ ω, normalizedMemory 1 (fun i : Fin 1 ↦ X (Sum.inl i.castSucc) ω)
      (fun i : Fin 1 ↦ X (Sum.inr i.castSucc) ω) =
      unnormalizedMemory (fun i : Fin 1 ↦ X (Sum.inl i.castSucc) ω)
        (fun i : Fin 1 ↦ X (Sum.inr i.castSucc) ω) := fun ω ↦
    normalizedMemory_one_eq_unnormalizedMemory _ _
  have hε_lt : ε < (1 / 256 : ℝ) := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h12 : (4096 : ℝ) ≤ Real.exp (49 / 4 : ℝ) := by
      have hpow : (2 : ℝ) ^ 12 ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) he2 12
      rw [← Real.exp_nat_mul] at hpow
      have hpow' : (4096 : ℝ) ≤ Real.exp ((12 : ℕ) * (1 : ℝ)) := by
        simpa [show (2 : ℝ) ^ 12 = 4096 by norm_num] using hpow
      have hmono : Real.exp ((12 : ℕ) * (1 : ℝ)) ≤ Real.exp (49 / 4 : ℝ) :=
        Real.exp_le_exp.mpr (by norm_num)
      exact hpow'.trans hmono
    have hinv : Real.exp (-(49 / 4 : ℝ)) ≤ (1 / 4096 : ℝ) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h12
    have hε_le : ε ≤ (1 / 4096 : ℝ) := hinv
    linarith
  refine ⟨Ω, inferInstance, P, inferInstance, X, Fin.castSucc, Fin.castSucc, 1, τ, ε,
    hM, Fin.castSucc_injective 1, Fin.castSucc_injective 1,
    fun i ↦ Fin.castSucc_ne_last i, hε_pos, hτ_eq, hbound_eq, ?_⟩
  intro Δ hΔ0 hΔ8
  have hc_isSome : (hbfDecode (unnormalizedMemory (fun i : Fin 1 ↦ X (Sum.inl i.castSucc) c)
      (fun i : Fin 1 ↦ X (Sum.inr i.castSucc) c))
      (X (Sum.inl 1) c) (fun w ↦ X (Sum.inr w) c) τ Δ).isSome := by
    rcases eq_or_lt_of_le hΔ0 with rfl | hΔpos
    · rw [hbfDecode_isSome_zero_iff]
      refine ⟨0, ?_⟩
      rw [hc_score0]
      norm_num [τ]
    · have hdec : hbfDecode (unnormalizedMemory (fun i : Fin 1 ↦ X (Sum.inl i.castSucc) c)
          (fun i : Fin 1 ↦ X (Sum.inr i.castSucc) c))
          (X (Sum.inl 1) c) (fun w ↦ X (Sum.inr w) c) τ Δ = some 0 := by
        refine hbfDecode_eq_some_of_margin hΔpos (by rw [hc_score0]; norm_num [τ]) ?_
        intro w hw
        have hw1 : w = 1 := by
          fin_cases w
          · exact absurd rfl hw
          · rfl
        rw [hw1, hc_score0, hc_score1]
        linarith
      simp [hdec]
  have hc_isSome_rev : (hbfDecodeScores (fun w ↦ scoreRev (normalizedMemory 1
      (fun i : Fin 1 ↦ X (Sum.inl i.castSucc) c) (fun i : Fin 1 ↦ X (Sum.inr i.castSucc) c))
      (X (Sum.inl 1) c) (X (Sum.inr w) c)) τ Δ).isSome := by
    have hs : ∀ w : Fin 2, scoreRev (normalizedMemory 1
        (fun i : Fin 1 ↦ X (Sum.inl i.castSucc) c) (fun i : Fin 1 ↦ X (Sum.inr i.castSucc) c))
        (X (Sum.inl 1) c) (X (Sum.inr w) c) =
        score (unnormalizedMemory (fun i : Fin 1 ↦ X (Sum.inl i.castSucc) c)
          (fun i : Fin 1 ↦ X (Sum.inr i.castSucc) c)) (X (Sum.inl 1) c) (X (Sum.inr w) c) :=
      fun w ↦ by rw [hnorm_eq, ← score_eq_scoreRev_fin2]
    rcases eq_or_lt_of_le hΔ0 with rfl | hΔpos
    · rw [hbfDecodeScores_isSome_zero_iff]
      refine ⟨0, ?_⟩
      rw [hs 0, hc_score0]
      norm_num [τ]
    · have hdec : hbfDecodeScores (fun w ↦ scoreRev (normalizedMemory 1
          (fun i : Fin 1 ↦ X (Sum.inl i.castSucc) c) (fun i : Fin 1 ↦ X (Sum.inr i.castSucc) c))
          (X (Sum.inl 1) c) (X (Sum.inr w) c)) τ Δ = some 0 := by
        refine hbfDecodeScores_eq_some_of_margin hΔpos (by rw [hs 0, hc_score0]; norm_num [τ]) ?_
        intro w hw
        have hw1 : w = 1 := by
          fin_cases w
          · exact absurd rfl hw
          · rfl
        rw [hw1, hs 0, hs 1, hc_score0, hc_score1]
        linarith
      simp [hdec]
  have hprob_un : (1 / 256 : ℝ) ≤ P.real {ω | (hbfDecode
      (unnormalizedMemory (fun i : Fin 1 ↦ X (Sum.inl i.castSucc) ω)
        (fun i : Fin 1 ↦ X (Sum.inr i.castSucc) ω))
      (X (Sum.inl 1) ω) (fun w ↦ X (Sum.inr w) ω) τ Δ).isSome} := by
    rw [← hc_prob]
    exact measureReal_mono (Set.singleton_subset_iff.mpr hc_isSome)
  have hprob_rev : (1 / 256 : ℝ) ≤ P.real {ω | (hbfDecodeScores
      (fun w ↦ scoreRev (normalizedMemory 1 (fun i : Fin 1 ↦ X (Sum.inl i.castSucc) ω)
        (fun i : Fin 1 ↦ X (Sum.inr i.castSucc) ω)) (X (Sum.inl 1) ω) (X (Sum.inr w) ω))
      τ Δ).isSome} := by
    rw [← hc_prob]
    exact measureReal_mono (Set.singleton_subset_iff.mpr hc_isSome_rev)
  rw [hbound_eq]
  refine ⟨?_, lt_of_lt_of_le hε_lt hprob_un, lt_of_lt_of_le hε_lt hprob_rev⟩
  simpa only [hnorm_eq] using lt_of_lt_of_le hε_lt hprob_un

end Theorem2Refutation

/-! ### Universal Score-Inversion Bound & Refutations of Theorem 3 and Noise-Tolerance Corollary -/

section Theorem3Refutation

/-- Deterministic `d^3` envelope on a single `±1`-valued binding score under literal `circCorr`. -/
theorem abs_score_circConv_le_cube {d : ℕ} {k v kq vy : Fin d → ℝ}
    (hk : ∀ t, k t = 1 ∨ k t = -1) (hv : ∀ t, v t = 1 ∨ v t = -1)
    (hkq : ∀ t, kq t = 1 ∨ kq t = -1) (hvy : ∀ t, vy t = 1 ∨ vy t = -1) :
    |score (circConv k v) kq vy| ≤ (d : ℝ) ^ 3 := by
  rw [score_circConv_eq_sum]
  calc
    |∑ p : Fin d × Fin d × Fin d, k p.2.2 * kq (p.1 + p.2.1) * v (p.2.1 - p.2.2) * vy p.1|
      ≤ ∑ p : Fin d × Fin d × Fin d, |k p.2.2 * kq (p.1 + p.2.1) * v (p.2.1 - p.2.2) * vy p.1| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _p : Fin d × Fin d × Fin d, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rcases hk p.2.2 with h1 | h1 <;> rcases hkq (p.1 + p.2.1) with h2 | h2 <;>
          rcases hv (p.2.1 - p.2.2) with h3 | h3 <;> rcases hvy p.1 with h4 | h4 <;>
          simp [h1, h2, h3, h4]
    _ = (d : ℝ) ^ 3 := by simp [pow_three]

/-- Deterministic `d^3` envelope on a single `±1`-valued binding score under Plate's `circCorrRev`.
-/
theorem abs_scoreRev_circConv_le_cube {d : ℕ} {k v kq vy : Fin d → ℝ}
    (hk : ∀ t, k t = 1 ∨ k t = -1) (hv : ∀ t, v t = 1 ∨ v t = -1)
    (hkq : ∀ t, kq t = 1 ∨ kq t = -1) (hvy : ∀ t, vy t = 1 ∨ vy t = -1) :
    |scoreRev (circConv k v) kq vy| ≤ (d : ℝ) ^ 3 := by
  rw [scoreRev_circConv_eq_sum]
  calc
    |∑ p : Fin d × Fin d × Fin d, k p.2.2 * kq p.2.1 * v (p.1 + p.2.1 - p.2.2) * vy p.1|
      ≤ ∑ p : Fin d × Fin d × Fin d, |k p.2.2 * kq p.2.1 * v (p.1 + p.2.1 - p.2.2) * vy p.1| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _p : Fin d × Fin d × Fin d, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rcases hk p.2.2 with h1 | h1 <;> rcases hkq p.2.1 with h2 | h2 <;>
          rcases hv (p.1 + p.2.1 - p.2.2) with h3 | h3 <;> rcases hvy p.1 with h4 | h4 <;>
          simp [h1, h2, h3, h4]
    _ = (d : ℝ) ^ 3 := by simp [pow_three]

/-- Unified score-inversion engine covering both literal `score` and Plate's `scoreRev`. -/
private lemma hbf_inversion_prob_ge_of_kernel (d : ℕ) [NeZero d]
    (sc : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (σ : Fin d ≃ Fin d) (shift : Fin d → Fin d → Fin d)
    (hshift0 : ∀ t : Fin d, shift t 0 = σ t)
    (hsc_unnorm : ∀ {n : ℕ} (k v : Fin n → Fin d → ℝ) (kq vy : Fin d → ℝ),
      sc (unnormalizedMemory k v) kq vy = ∑ i : Fin n, sc (circConv (k i) (v i)) kq vy)
    (hsc_smul : ∀ (α : ℝ) (M kq vy : Fin d → ℝ), sc (α • M) kq vy = α * sc M kq vy)
    (hsc_sub : ∀ k v k0 v0 v1 : Fin d → ℝ,
      sc (circConv k v) k0 v0 - sc (circConv k v) k0 v1 =
        interfTerm (fun j ↦ ∑ t : Fin d, (v0 t - v1 t) * k0 (shift t j)) k v)
    (hsc_bound : ∀ {k v kq vy : Fin d → ℝ},
      (∀ t, k t = 1 ∨ k t = -1) → (∀ t, v t = 1 ∨ v t = -1) →
      (∀ t, kq t = 1 ∨ kq t = -1) → (∀ t, vy t = 1 ∨ vy t = -1) →
      |sc (circConv k v) kq vy| ≤ (d : ℝ) ^ 3)
    (hsc_meas : ∀ {n : ℕ} (y0 y : Fin n),
      Measurable (fun ω : ((Fin n ⊕ Fin n) × Fin d → ℝ) ↦
        sc (unnormalizedMemory (fun i : Fin n ↦ fun t ↦ ω (Sum.inl i, t))
          (fun i : Fin n ↦ fun t ↦ ω (Sum.inr i, t)))
          (fun t ↦ ω (Sum.inl y0, t)) (fun t ↦ ω (Sum.inr y, t))))
    (α : ℝ) (hα : 0 < α) :
    (1 / 128 : ℝ) ≤
      (rademacherTableMeasure ((Fin (16 * d ^ 5 + 3) ⊕ Fin (16 * d ^ 5 + 3)) × Fin d)).real
        {ω | sc (α • unnormalizedMemory (fun i : Fin (16 * d ^ 5 + 3) ↦ fun t ↦ ω (Sum.inl i, t))
                (fun i : Fin (16 * d ^ 5 + 3) ↦ fun t ↦ ω (Sum.inr i, t)))
              (fun t ↦ ω (Sum.inl ⟨0, by omega⟩, t)) (fun t ↦ ω (Sum.inr ⟨0, by omega⟩, t)) <
            sc (α • unnormalizedMemory (fun i : Fin (16 * d ^ 5 + 3) ↦ fun t ↦ ω (Sum.inl i, t))
                (fun i : Fin (16 * d ^ 5 + 3) ↦ fun t ↦ ω (Sum.inr i, t)))
              (fun t ↦ ω (Sum.inl ⟨0, by omega⟩, t)) (fun t ↦ ω (Sum.inr ⟨1, by omega⟩, t))} := by
  classical
  set m : ℕ := 16 * d ^ 5 + 1
  set n : ℕ := 16 * d ^ 5 + 3
  let ι := (Fin n ⊕ Fin n) × Fin d
  let P := rademacherTableMeasure ι
  let y0 : Fin n := ⟨0, by omega⟩
  let y1 : Fin n := ⟨1, by omega⟩
  let pBase : ι → Prop := fun q ↦
    match q.1 with
    | Sum.inl i => i.val < 2
    | Sum.inr i => i.val < 2
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) pBase
  let P₁ := rademacherTableMeasure {q // pBase q}
  let P₂ := rademacherTableMeasure {q // ¬ pBase q}
  let S0 : (ι → ℝ) → ℝ := fun ω ↦
    sc (unnormalizedMemory (fun i : Fin n ↦ fun t ↦ ω (Sum.inl i, t))
      (fun i : Fin n ↦ fun t ↦ ω (Sum.inr i, t)))
      (fun t ↦ ω (Sum.inl y0, t)) (fun t ↦ ω (Sum.inr y0, t))
  let S1 : (ι → ℝ) → ℝ := fun ω ↦
    sc (unnormalizedMemory (fun i : Fin n ↦ fun t ↦ ω (Sum.inl i, t))
      (fun i : Fin n ↦ fun t ↦ ω (Sum.inr i, t)))
      (fun t ↦ ω (Sum.inl y0, t)) (fun t ↦ ω (Sum.inr y1, t))
  let E : Set (ι → ℝ) := {ω | S0 ω < S1 ω}
  have hE_meas : MeasurableSet E := measurableSet_lt (hsc_meas y0 y0) (hsc_meas y0 y1)
  have hy0_base : pBase (Sum.inl y0, 0) := show (0 : ℕ) < 2 by omega
  let k0Sub : Fin d → {q // pBase q} := fun t ↦ ⟨(Sum.inl y0, t), show (0 : ℕ) < 2 by omega⟩
  let k1Sub : Fin d → {q // pBase q} := fun t ↦ ⟨(Sum.inl y1, t), show (1 : ℕ) < 2 by omega⟩
  let v0Sub : Fin d → {q // pBase q} := fun t ↦ ⟨(Sum.inr y0, t), show (0 : ℕ) < 2 by omega⟩
  let v1Sub : Fin d → {q // pBase q} := fun t ↦ ⟨(Sum.inr y1, t), show (1 : ℕ) < 2 by omega⟩
  let A : Set ({q // pBase q} → ℝ) :=
    {ω₁ | (∀ x, ω₁ x = 1 ∨ ω₁ x = -1) ∧
      (2 : ℝ) ≤ |∑ t : Fin d, (ω₁ (v0Sub t) - ω₁ (v1Sub t)) * ω₁ (k0Sub (σ t))|}
  have hA_meas : MeasurableSet A := by
    have hsign : MeasurableSet {ω₁ : {q // pBase q} → ℝ | ∀ x, ω₁ x = 1 ∨ ω₁ x = -1} := by
      have hset : {ω₁ : {q // pBase q} → ℝ | ∀ x, ω₁ x = 1 ∨ ω₁ x = -1} =
          Set.pi Set.univ fun _ ↦ ({1, -1} : Set ℝ) := by ext ω; simp [Set.mem_pi]
      rw [hset]
      exact MeasurableSet.univ_pi fun _ ↦
        (MeasurableSet.singleton 1).union (MeasurableSet.singleton (-1))
    have hF_meas : Measurable (fun ω₁ : {q // pBase q} → ℝ ↦
        |∑ t : Fin d, (ω₁ (v0Sub t) - ω₁ (v1Sub t)) * ω₁ (k0Sub (σ t))|) := by fun_prop
    exact hsign.inter (measurableSet_le measurable_const hF_meas)
  have hPA : (1 / 4 : ℝ) ≤ P₁.real A :=
    base_event_prob_ge σ
      (fun r s h ↦ by
        have h1 := congrArg (fun x : {q // pBase q} ↦ x.1.2) h
        exact h1)
      (fun r s h ↦ by
        have h1 := congrArg (fun x : {q // pBase q} ↦ x.1.1) h
        exact Sum.inl_ne_inr h1)
      (fun r s h ↦ by
        have h1 := congrArg (fun x : {q // pBase q} ↦ x.1.1) h
        exact Sum.inl_ne_inr h1)
      (fun r s h ↦ by
        have h1 := congrArg (fun x : {q // pBase q} ↦ x.1.1) h
        have h2 : y0 = y1 := Sum.inr.inj h1
        have : (0 : ℕ) = 1 := congrArg Fin.val h2
        omega)
  let kIdx : Fin m → Fin d → {q // ¬ pBase q} := fun i t ↦
    ⟨(Sum.inl ⟨i.val + 2, by omega⟩, t), show ¬ (i.val + 2 < 2) by omega⟩
  let vIdx : Fin m → Fin d → {q // ¬ pBase q} := fun i t ↦
    ⟨(Sum.inr ⟨i.val + 2, by omega⟩, t), show ¬ (i.val + 2 < 2) by omega⟩
  have hslice : ∀ ω₁ ∈ A, (1 / 32 : ℝ) ≤ P₂.real {ω₂ | e.symm (ω₁, ω₂) ∈ E} := by
    intro ω₁ ⟨hω₁_sign, hω₁_g0⟩
    let g : Fin d → ℝ := fun j ↦
      ∑ t : Fin d, (ω₁ (v0Sub t) - ω₁ (v1Sub t)) * ω₁ (k0Sub (shift t j))
    have hg0_eq : g 0 = ∑ t : Fin d, (ω₁ (v0Sub t) - ω₁ (v1Sub t)) * ω₁ (k0Sub (σ t)) := by
      simp only [g, hshift0]
    have hSg_ge4 : (4 : ℝ) ≤ ∑ j : Fin d, (g j) ^ 2 := by
      have h0 : (4 : ℝ) ≤ (g 0) ^ 2 := by
        rw [← sq_abs]
        have h2 : (2 : ℝ) ^ 2 ≤ |g 0| ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by rwa [hg0_eq]) 2
        linarith
      exact h0.trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (g j)) (Finset.mem_univ 0))
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    have htail := interfSum_lower_tail_ge (ι := {q // ¬ pBase q}) (m := m) (d := d)
      (by omega) g (by linarith) (kIdx := kIdx) (vIdx := vIdx)
      (fun i₁ i₂ r₁ r₂ h ↦ by
        have h1 : (Sum.inl ⟨i₁.val + 2, by omega⟩, r₁) =
            (Sum.inl (⟨i₂.val + 2, by omega⟩ : Fin n), r₂) := congrArg Subtype.val h
        injection h1 with hL hR
        injection hL with hF
        have hval : i₁.val + 2 = i₂.val + 2 := congrArg Fin.val hF
        exact ⟨Fin.ext (by omega), hR⟩)
      (fun i₁ i₂ r₁ r₂ h ↦ by
        have h1 : (Sum.inr ⟨i₁.val + 2, by omega⟩, r₁) =
            (Sum.inr (⟨i₂.val + 2, by omega⟩ : Fin n), r₂) := congrArg Subtype.val h
        injection h1 with hL hR
        injection hL with hF
        have hval : i₁.val + 2 = i₂.val + 2 := congrArg Fin.val hF
        exact ⟨Fin.ext (by omega), hR⟩)
      (fun i₁ i₂ r₁ r₂ h ↦ by
        have h1 := congrArg (fun x : {q // ¬ pBase q} ↦ x.1.1) h
        exact Sum.inl_ne_inr h1)
    refine htail.trans (measureReal_mono fun ω₂ hω₂ ↦ ?_)
    change Real.sqrt ((m : ℝ) * (d : ℝ) * ∑ j : Fin d, (g j) ^ 2) / 2 ≤
      -(∑ i : Fin m, interfTerm g (fun r ↦ ω₂ (kIdx i r)) (fun r ↦ ω₂ (vIdx i r))) at hω₂
    change S0 (e.symm (ω₁, ω₂)) < S1 (e.symm (ω₁, ω₂))
    let ω := e.symm (ω₁, ω₂)
    have hω_k0 : ∀ t, ω (Sum.inl y0, t) = ω₁ (k0Sub t) := fun t ↦ by
      have hp : pBase (Sum.inl y0, t) := show (0 : ℕ) < 2 by omega
      simp [ω, e, hp, k0Sub]
    have hω_k1 : ∀ t, ω (Sum.inl y1, t) = ω₁ (k1Sub t) := fun t ↦ by
      have hp : pBase (Sum.inl y1, t) := show (1 : ℕ) < 2 by omega
      simp [ω, e, hp, k1Sub]
    have hω_v0 : ∀ t, ω (Sum.inr y0, t) = ω₁ (v0Sub t) := fun t ↦ by
      have hp : pBase (Sum.inr y0, t) := show (0 : ℕ) < 2 by omega
      simp [ω, e, hp, v0Sub]
    have hω_v1 : ∀ t, ω (Sum.inr y1, t) = ω₁ (v1Sub t) := fun t ↦ by
      have hp : pBase (Sum.inr y1, t) := show (1 : ℕ) < 2 by omega
      simp [ω, e, hp, v1Sub]
    have hω_ki : ∀ (i : Fin m) (t : Fin d),
        ω (Sum.inl ⟨i.val + 2, by omega⟩, t) = ω₂ (kIdx i t) := fun i t ↦ by
      have hnp : ¬ pBase (Sum.inl ⟨i.val + 2, by omega⟩, t) := show ¬ (i.val + 2 < 2) by omega
      simp [ω, e, hnp, kIdx]
    have hω_vi : ∀ (i : Fin m) (t : Fin d),
        ω (Sum.inr ⟨i.val + 2, by omega⟩, t) = ω₂ (vIdx i t) := fun i t ↦ by
      have hnp : ¬ pBase (Sum.inr ⟨i.val + 2, by omega⟩, t) := show ¬ (i.val + 2 < 2) by omega
      simp [ω, e, hnp, vIdx]
    have hdiff_split : S0 ω - S1 ω =
        (sc (circConv (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v0Sub t)))
            (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v0Sub t)) -
         sc (circConv (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v0Sub t)))
            (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v1Sub t))) +
        (sc (circConv (fun t ↦ ω₁ (k1Sub t)) (fun t ↦ ω₁ (v1Sub t)))
            (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v0Sub t)) -
         sc (circConv (fun t ↦ ω₁ (k1Sub t)) (fun t ↦ ω₁ (v1Sub t)))
            (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v1Sub t))) +
        ∑ i : Fin m, interfTerm g (fun r ↦ ω₂ (kIdx i r)) (fun r ↦ ω₂ (vIdx i r)) := by
      simp only [S0, S1, hsc_unnorm, ← Finset.sum_sub_distrib]
      let f : Fin n → ℝ := fun i ↦
        sc (circConv (fun t ↦ ω (Sum.inl i, t)) (fun t ↦ ω (Sum.inr i, t)))
          (fun t ↦ ω (Sum.inl y0, t)) (fun t ↦ ω (Sum.inr y0, t)) -
        sc (circConv (fun t ↦ ω (Sum.inl i, t)) (fun t ↦ ω (Sum.inr i, t)))
          (fun t ↦ ω (Sum.inl y0, t)) (fun t ↦ ω (Sum.inr y1, t))
      have hfin_split : ∑ i : Fin n, f i = f y0 + f y1 +
          ∑ i : Fin m, f ⟨i.val + 2, by omega⟩ := by
        have h1 : ∑ i : Fin n, f i = f 0 + ∑ i : Fin (m + 1), f i.succ := Fin.sum_univ_succ f
        have h2 : ∑ i : Fin (m + 1), f i.succ =
            f (Fin.succ 0) + ∑ i : Fin m, f i.succ.succ := Fin.sum_univ_succ (fun i ↦ f i.succ)
        rw [h1, h2, ← add_assoc]
        rfl
      change ∑ i : Fin n, f i = _
      rw [hfin_split]
      congr 1
      · congr 1
        · simp only [f, hω_k0, hω_v0, hω_v1]
        · simp only [f, hω_k0, hω_k1, hω_v0, hω_v1]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [f, hω_ki, hω_vi, hω_k0, hω_v0, hω_v1]
        exact hsc_sub _ _ _ _ _
    have hbase_le : |(sc (circConv (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v0Sub t)))
            (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v0Sub t)) -
         sc (circConv (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v0Sub t)))
            (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v1Sub t))) +
        (sc (circConv (fun t ↦ ω₁ (k1Sub t)) (fun t ↦ ω₁ (v1Sub t)))
            (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v0Sub t)) -
         sc (circConv (fun t ↦ ω₁ (k1Sub t)) (fun t ↦ ω₁ (v1Sub t)))
            (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v1Sub t)))| ≤ 4 * (d : ℝ) ^ 3 := by
      have hb1 := hsc_bound (fun t ↦ hω₁_sign (k0Sub t)) (fun t ↦ hω₁_sign (v0Sub t))
        (fun t ↦ hω₁_sign (k0Sub t)) (fun t ↦ hω₁_sign (v0Sub t))
      have hb2 := hsc_bound (fun t ↦ hω₁_sign (k0Sub t)) (fun t ↦ hω₁_sign (v0Sub t))
        (fun t ↦ hω₁_sign (k0Sub t)) (fun t ↦ hω₁_sign (v1Sub t))
      have hb3 := hsc_bound (fun t ↦ hω₁_sign (k1Sub t)) (fun t ↦ hω₁_sign (v1Sub t))
        (fun t ↦ hω₁_sign (k0Sub t)) (fun t ↦ hω₁_sign (v0Sub t))
      have hb4 := hsc_bound (fun t ↦ hω₁_sign (k1Sub t)) (fun t ↦ hω₁_sign (v1Sub t))
        (fun t ↦ hω₁_sign (k0Sub t)) (fun t ↦ hω₁_sign (v1Sub t))
      have htri1 := abs_add_le
        (sc (circConv (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v0Sub t)))
            (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v0Sub t)) -
         sc (circConv (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v0Sub t)))
            (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v1Sub t)))
        (sc (circConv (fun t ↦ ω₁ (k1Sub t)) (fun t ↦ ω₁ (v1Sub t)))
            (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v0Sub t)) -
         sc (circConv (fun t ↦ ω₁ (k1Sub t)) (fun t ↦ ω₁ (v1Sub t)))
            (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v1Sub t)))
      have htri2 := abs_sub
        (sc (circConv (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v0Sub t)))
            (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v0Sub t)))
        (sc (circConv (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v0Sub t)))
            (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v1Sub t)))
      have htri3 := abs_sub
        (sc (circConv (fun t ↦ ω₁ (k1Sub t)) (fun t ↦ ω₁ (v1Sub t)))
            (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v0Sub t)))
        (sc (circConv (fun t ↦ ω₁ (k1Sub t)) (fun t ↦ ω₁ (v1Sub t)))
            (fun t ↦ ω₁ (k0Sub t)) (fun t ↦ ω₁ (v1Sub t)))
      linarith
    have hsqrt_gt :
        4 * (d : ℝ) ^ 3 < Real.sqrt ((m : ℝ) * (d : ℝ) * ∑ j : Fin d, (g j) ^ 2) / 2 := by
      have hm_cast : (m : ℝ) = 16 * (d : ℝ) ^ 5 + 1 := by simp [m]
      have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hsq_lt : (8 * (d : ℝ) ^ 3) ^ 2 < (m : ℝ) * (d : ℝ) * ∑ j : Fin d, (g j) ^ 2 := by
        rw [hm_cast]
        have h1 : 4 * ((16 * (d : ℝ) ^ 5 + 1) * (d : ℝ)) ≤
            (16 * (d : ℝ) ^ 5 + 1) * (d : ℝ) * ∑ j : Fin d, (g j) ^ 2 := by
          nlinarith [hSg_ge4, mul_pos (show (0 : ℝ) < 16 * (d : ℝ) ^ 5 + 1 by positivity) hd_rpos]
        have h2 : (8 * (d : ℝ) ^ 3) ^ 2 = 64 * (d : ℝ) ^ 6 := by ring
        have h3 : 4 * ((16 * (d : ℝ) ^ 5 + 1) * (d : ℝ)) = 64 * (d : ℝ) ^ 6 + 4 * (d : ℝ) := by ring
        linarith
      have hlt_sqrt : 8 * (d : ℝ) ^ 3 < Real.sqrt ((m : ℝ) * (d : ℝ) * ∑ j : Fin d, (g j) ^ 2) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 8 * (d : ℝ) ^ 3)]
        exact Real.sqrt_lt_sqrt (by positivity) hsq_lt
      linarith
    have hle_abs := le_abs_self _ |>.trans hbase_le
    linarith
  have hprob_E : (1 / 128 : ℝ) ≤ P.real E := by
    have h := probReal_ge_mul_of_split pBase hE_meas hA_meas (by norm_num) (by norm_num) hPA hslice
    linarith
  have hscale : {ω : ι → ℝ | sc (α • unnormalizedMemory (fun i : Fin n ↦ fun t ↦ ω (Sum.inl i, t))
      (fun i : Fin n ↦ fun t ↦ ω (Sum.inr i, t)))
      (fun t ↦ ω (Sum.inl y0, t)) (fun t ↦ ω (Sum.inr y0, t)) <
      sc (α • unnormalizedMemory (fun i : Fin n ↦ fun t ↦ ω (Sum.inl i, t))
      (fun i : Fin n ↦ fun t ↦ ω (Sum.inr i, t)))
      (fun t ↦ ω (Sum.inl y0, t)) (fun t ↦ ω (Sum.inr y1, t))} = E := by
    ext ω
    simp only [Set.mem_ofPred_eq, E, S0, S1, hsc_smul]
    exact mul_lt_mul_iff_right₀ hα
  rwa [hscale]

/-- **Universal score-inversion lower bound (literal `score`)**: for EVERY dimension `d ≥ 1` with
`n = 16 * d^5 + 3` distinct stored items, zero query Hamming error (`H = 0`), zero memory noise
(`p_e = 0`), and ANY positive memory scaling `α > 0`, threshold `τ`, and margin `Δ ≥ 0`, the wrong
candidate value `1` strictly outscores the true value `0` (and hence `hbfDecode` fails to return
`some 0`) with probability at least `1 / 128`. -/
theorem hbf_score_inversion_prob_ge (d : ℕ) [NeZero d] (α τ Δ : ℝ) (hα : 0 < α) (hΔ : 0 ≤ Δ) :
    let n := 16 * d ^ 5 + 3
    let P := rademacherTableMeasure ((Fin n ⊕ Fin n) × Fin d)
    let X : Fin n ⊕ Fin n → ((Fin n ⊕ Fin n) × Fin d → ℝ) → Fin d → ℝ := fun i ω t ↦ ω (i, t)
    let M := fun ω ↦ α • unnormalizedMemory (fun i : Fin n ↦ X (Sum.inl i) ω)
      (fun i : Fin n ↦ X (Sum.inr i) ω)
    let y0 : Fin n := ⟨0, by omega⟩
    let y1 : Fin n := ⟨1, by omega⟩
    (1 / 128 : ℝ) ≤ P.real {ω | score (M ω) (X (Sum.inl y0) ω) (X (Sum.inr y0) ω) <
      score (M ω) (X (Sum.inl y0) ω) (X (Sum.inr y1) ω)} ∧
    (1 / 128 : ℝ) ≤ P.real {ω | hbfDecode (M ω) (X (Sum.inl y0) ω)
      (fun w ↦ X (Sum.inr w) ω) τ Δ ≠ some y0} := by
  have hinv := hbf_inversion_prob_ge_of_kernel d score (Equiv.refl (Fin d)) (fun t j ↦ t + j)
    (fun t ↦ add_zero t)
    (fun k v kq vy ↦ score_unnormalizedMemory k v kq vy)
    (fun α M kq vy ↦ by simp only [score_apply, circCorr_smul_left, vecInner_smul_left])
    score_circConv_sub_eq_interfTerm
    (fun hk hv hkq hvy ↦ abs_score_circConv_le_cube hk hv hkq hvy)
    (fun y0 y ↦ by
      simp only [score_unnormalizedMemory, score_circConv_eq_sum]
      refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun p _ ↦ ?_
      exact (((measurable_pi_apply (Sum.inl i, p.2.2)).mul
        (measurable_pi_apply (Sum.inl y0, p.1 + p.2.1))).mul
        (measurable_pi_apply (Sum.inr i, p.2.1 - p.2.2))).mul
        (measurable_pi_apply (Sum.inr y, p.1)))
    α hα
  refine ⟨hinv, hinv.trans (measureReal_mono fun ω hω ↦ hbfDecode_ne_some_of_lt hΔ hω)⟩

/-- **Universal score-inversion lower bound (Plate's reversed correlation `scoreRev`)**:
identically for `scoreRev`, for EVERY dimension `d ≥ 1` with `n = 16 * d^5 + 3`, `H = 0, p_e = 0`,
and ANY positive scaling `α > 0`, threshold `τ`, and margin `Δ ≥ 0`, the wrong value `1` strictly
outscores the true value `0` with probability at least `1 / 128`. -/
theorem hbf_scoreRev_inversion_prob_ge (d : ℕ) [NeZero d] (α τ Δ : ℝ) (hα : 0 < α) (hΔ : 0 ≤ Δ) :
    let n := 16 * d ^ 5 + 3
    let P := rademacherTableMeasure ((Fin n ⊕ Fin n) × Fin d)
    let X : Fin n ⊕ Fin n → ((Fin n ⊕ Fin n) × Fin d → ℝ) → Fin d → ℝ := fun i ω t ↦ ω (i, t)
    let M := fun ω ↦ α • unnormalizedMemory (fun i : Fin n ↦ X (Sum.inl i) ω)
      (fun i : Fin n ↦ X (Sum.inr i) ω)
    let y0 : Fin n := ⟨0, by omega⟩
    let y1 : Fin n := ⟨1, by omega⟩
    (1 / 128 : ℝ) ≤ P.real {ω | scoreRev (M ω) (X (Sum.inl y0) ω) (X (Sum.inr y0) ω) <
      scoreRev (M ω) (X (Sum.inl y0) ω) (X (Sum.inr y1) ω)} ∧
    (1 / 128 : ℝ) ≤ P.real {ω | hbfDecodeScores
      (fun w ↦ scoreRev (M ω) (X (Sum.inl y0) ω) (X (Sum.inr w) ω)) τ Δ ≠ some y0} := by
  have hinv := hbf_inversion_prob_ge_of_kernel d scoreRev (Equiv.neg (Fin d)) (fun t u ↦ u - t)
    (fun t ↦ zero_sub t)
    (fun k v kq vy ↦ scoreRev_unnormalizedMemory k v kq vy)
    (fun α M kq vy ↦ by simp only [scoreRev_apply, circCorrRev_smul_left, vecInner_smul_left])
    scoreRev_circConv_sub_eq_interfTerm
    (fun hk hv hkq hvy ↦ abs_scoreRev_circConv_le_cube hk hv hkq hvy)
    (fun y0 y ↦ by
      simp only [scoreRev_unnormalizedMemory, scoreRev_circConv_eq_sum]
      refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun p _ ↦ ?_
      exact (((measurable_pi_apply (Sum.inl i, p.2.2)).mul
        (measurable_pi_apply (Sum.inl y0, p.2.1))).mul
        (measurable_pi_apply (Sum.inr i, p.1 + p.2.1 - p.2.2))).mul
        (measurable_pi_apply (Sum.inr y, p.1)))
    α hα
  refine ⟨hinv, hinv.trans (measureReal_mono fun ω hω ↦ hbfDecodeScores_ne_some_of_lt hΔ hω)⟩

private lemma thm_fn_numerical_bound :
    let d : ℕ := 480
    let n : ℕ := 16 * d ^ 5 + 3
    let t : ℝ := 240
    Real.exp (-((((d : ℝ) - 2 * 0) * (1 - 2 * 0) - t) ^ 2) / (2 * (d : ℝ))) +
      (n : ℝ) * Real.exp (-(t ^ 2) / (2 * (d : ℝ))) < (1 / 128 : ℝ) := by
  dsimp only
  simp only [Nat.cast_ofNat]
  have hexp1 : -((((480 : ℝ) - 2 * 0) * (1 - 2 * 0) - 240) ^ 2) / (2 * (480 : ℝ)) = -60 := by
    norm_num
  have hexp2 : -((240 : ℝ) ^ 2) / (2 * (480 : ℝ)) = -60 := by norm_num
  rw [hexp1, hexp2]
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h60 : (2 : ℝ) ^ 60 ≤ Real.exp 60 := by
    have hpow : (2 : ℝ) ^ 60 ≤ (Real.exp 1) ^ 60 := pow_le_pow_left₀ (by norm_num) he2 60
    rw [← Real.exp_nat_mul] at hpow
    simpa using hpow
  have hneg60 : Real.exp (-60 : ℝ) ≤ ((2 : ℝ) ^ 60)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) h60
  have hcomb : Real.exp (-60 : ℝ) + ((16 * 480 ^ 5 + 3 : ℕ) : ℝ) * Real.exp (-60 : ℝ) =
      (1 + ((16 * 480 ^ 5 + 3 : ℕ) : ℝ)) * Real.exp (-60 : ℝ) := by ring
  rw [hcomb]
  have hle : (1 + ((16 * 480 ^ 5 + 3 : ℕ) : ℝ)) * Real.exp (-60 : ℝ) ≤
      (1 + ((16 * 480 ^ 5 + 3 : ℕ) : ℝ)) * ((2 : ℝ) ^ 60)⁻¹ :=
    mul_le_mul_of_nonneg_left hneg60 (by positivity)
  have hnum : (1 + ((16 * 480 ^ 5 + 3 : ℕ) : ℝ)) * ((2 : ℝ) ^ 60)⁻¹ < (1 / 128 : ℝ) := by
    norm_num
  linarith

/-- **Refutation of Theorem 3 (`thm:fn`, `main.tex:461-475`, literal `score`)**:
at `d = 480, n = 16 * 480^5 + 3, H = 0, p_e = 0, t = 240 = (d - 2H)(1 - 2p_e) / 2`, for EVERY
positive memory scaling `α > 0` (covering both unnormalized `α = 1` and normalized `α = ρ / √n`),
EVERY threshold `τ : ℝ`, and EVERY margin `Δ ≥ 0`, Theorem 3's claimed false-negative upper bound
(and hence also its second-sentence bound `exp (-((d - 2H)^2 (1 - 2p_e)^2) / (8 d))`) is strictly
smaller than the actual failure probability `≥ 1 / 128`. -/
theorem thm_fn_false :
    let d : ℕ := 480
    let n : ℕ := 16 * d ^ 5 + 3
    let P := rademacherTableMeasure ((Fin n ⊕ Fin n) × Fin d)
    let X : Fin n ⊕ Fin n → ((Fin n ⊕ Fin n) × Fin d → ℝ) → Fin d → ℝ := fun i ω s ↦ ω (i, s)
    let y0 : Fin n := ⟨0, by omega⟩
    let t : ℝ := 240
    IsRandomSignModel X P ∧
    ∀ (α τ Δ : ℝ), 0 < α → 0 ≤ Δ →
      Real.exp (-((((d : ℝ) - 2 * 0) * (1 - 2 * 0) - t) ^ 2) / (2 * (d : ℝ))) +
        (n : ℝ) * Real.exp (-(t ^ 2) / (2 * (d : ℝ))) <
        P.real {ω | hbfDecode
          (α • unnormalizedMemory (fun i : Fin n ↦ X (Sum.inl i) ω)
            (fun i : Fin n ↦ X (Sum.inr i) ω))
          (X (Sum.inl y0) ω) (fun w ↦ X (Sum.inr w) ω) τ Δ ≠ some y0} := by
  refine ⟨isRandomSignModel_canonical _ 480, fun α τ Δ hα hΔ ↦ ?_⟩
  have hlb := (hbf_score_inversion_prob_ge 480 α τ Δ hα hΔ).2
  exact lt_of_lt_of_le thm_fn_numerical_bound hlb

/-- **Refutation of Theorem 3 (`thm:fn`, `main.tex:461-475`, Plate's `scoreRev`)**:
the same contradiction holds verbatim under Plate's reversed circular correlation `circCorrRev`. -/
theorem thm_fn_rev_false :
    let d : ℕ := 480
    let n : ℕ := 16 * d ^ 5 + 3
    let P := rademacherTableMeasure ((Fin n ⊕ Fin n) × Fin d)
    let X : Fin n ⊕ Fin n → ((Fin n ⊕ Fin n) × Fin d → ℝ) → Fin d → ℝ := fun i ω s ↦ ω (i, s)
    let y0 : Fin n := ⟨0, by omega⟩
    let t : ℝ := 240
    IsRandomSignModel X P ∧
    ∀ (α τ Δ : ℝ), 0 < α → 0 ≤ Δ →
      Real.exp (-((((d : ℝ) - 2 * 0) * (1 - 2 * 0) - t) ^ 2) / (2 * (d : ℝ))) +
        (n : ℝ) * Real.exp (-(t ^ 2) / (2 * (d : ℝ))) <
        P.real {ω | hbfDecodeScores
          (fun w ↦ scoreRev (α • unnormalizedMemory (fun i : Fin n ↦ X (Sum.inl i) ω)
            (fun i : Fin n ↦ X (Sum.inr i) ω)) (X (Sum.inl y0) ω) (X (Sum.inr w) ω))
          τ Δ ≠ some y0} := by
  refine ⟨isRandomSignModel_canonical _ 480, fun α τ Δ hα hΔ ↦ ?_⟩
  have hlb := (hbf_scoreRev_inversion_prob_ge 480 α τ Δ hα hΔ).2
  exact lt_of_lt_of_le thm_fn_numerical_bound hlb

/-- **Refutation of the Noise-Tolerance Corollary (`main.tex:489-491`)**:
for polynomial item count `n(d) = 16 * d^5 + 3` with zero query error (`H / d = 0 < 1 / 2`) and
zero memory noise (`p_e = 0 < 1 / 2`), and for ANY choice of positive memory scalings `α(d) > 0`,
thresholds `τ(d)`, and nonnegative margins `Δ(d) ≥ 0`, the HBF false-negative probability does NOT
tend to `0` as `d → ∞` (and in particular does not decay exponentially in `d`), under BOTH
Definition 1's literal `score` and Plate's reversed `scoreRev`. -/
theorem cor_noise_tolerance_false (α τ Δ : ℕ → ℝ) (hα : ∀ d, 0 < α d) (hΔ : ∀ d, 0 ≤ Δ d) :
    (¬ Tendsto (fun d : ℕ ↦
      let n := 16 * d ^ 5 + 3
      let P := rademacherTableMeasure ((Fin n ⊕ Fin n) × Fin d)
      let X : Fin n ⊕ Fin n → ((Fin n ⊕ Fin n) × Fin d → ℝ) → Fin d → ℝ := fun i ω s ↦ ω (i, s)
      P.real {ω | hbfDecode
        (α d • unnormalizedMemory (fun i : Fin n ↦ X (Sum.inl i) ω)
          (fun i : Fin n ↦ X (Sum.inr i) ω))
        (X (Sum.inl ⟨0, by omega⟩) ω) (fun w ↦ X (Sum.inr w) ω) (τ d) (Δ d) ≠
          some ⟨0, by omega⟩}) atTop (𝓝 0)) ∧
    (¬ Tendsto (fun d : ℕ ↦
      let n := 16 * d ^ 5 + 3
      let P := rademacherTableMeasure ((Fin n ⊕ Fin n) × Fin d)
      let X : Fin n ⊕ Fin n → ((Fin n ⊕ Fin n) × Fin d → ℝ) → Fin d → ℝ := fun i ω s ↦ ω (i, s)
      P.real {ω | hbfDecodeScores
        (fun w ↦ scoreRev (α d • unnormalizedMemory (fun i : Fin n ↦ X (Sum.inl i) ω)
          (fun i : Fin n ↦ X (Sum.inr i) ω))
          (X (Sum.inl ⟨0, by omega⟩) ω) (X (Sum.inr w) ω)) (τ d) (Δ d) ≠
          some ⟨0, by omega⟩}) atTop (𝓝 0)) := by
  constructor
  · intro htend
    have hlt : ∀ᶠ d in atTop,
        (rademacherTableMeasure ((Fin (16 * d ^ 5 + 3) ⊕ Fin (16 * d ^ 5 + 3)) × Fin d)).real
          {ω | hbfDecode
            (α d • unnormalizedMemory (fun i : Fin (16 * d ^ 5 + 3) ↦ fun s ↦ ω (Sum.inl i, s))
              (fun i : Fin (16 * d ^ 5 + 3) ↦ fun s ↦ ω (Sum.inr i, s)))
            (fun s ↦ ω (Sum.inl ⟨0, by omega⟩, s))
            (fun w s ↦ ω (Sum.inr w, s)) (τ d) (Δ d) ≠ some ⟨0, by omega⟩} < (1 / 128 : ℝ) :=
      htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 128))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hlt
    let d := max N 1
    have : NeZero d := ⟨by omega⟩
    have h1 := hN d (le_max_left N 1)
    have h2 := (hbf_score_inversion_prob_ge d (α d) (τ d) (Δ d) (hα d) (hΔ d)).2
    linarith
  · intro htend
    have hlt : ∀ᶠ d in atTop,
        (rademacherTableMeasure ((Fin (16 * d ^ 5 + 3) ⊕ Fin (16 * d ^ 5 + 3)) × Fin d)).real
          {ω | hbfDecodeScores
            (fun w ↦ scoreRev
              (α d • unnormalizedMemory (fun i : Fin (16 * d ^ 5 + 3) ↦ fun s ↦ ω (Sum.inl i, s))
                (fun i : Fin (16 * d ^ 5 + 3) ↦ fun s ↦ ω (Sum.inr i, s)))
              (fun s ↦ ω (Sum.inl ⟨0, by omega⟩, s)) (fun s ↦ ω (Sum.inr w, s)))
            (τ d) (Δ d) ≠ some ⟨0, by omega⟩} < (1 / 128 : ℝ) :=
      htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 128))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hlt
    let d := max N 1
    have : NeZero d := ⟨by omega⟩
    have h1 := hN d (le_max_left N 1)
    have h2 := (hbf_scoreRev_inversion_prob_ge d (α d) (τ d) (Δ d) (hα d) (hΔ d)).2
    linarith

end Theorem3Refutation

end Papers.arxiv_2601_20921
