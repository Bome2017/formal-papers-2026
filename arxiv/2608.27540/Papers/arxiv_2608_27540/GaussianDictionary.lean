module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael I. Ivanitskiy, John Jasper, Emily
   J. King, Dustin G. Mixon, "Towards a mathematical theory of superposition", arXiv:2608.27540
   (v1), https://arxiv.org/abs/2608.27540v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27540.GaussianConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.SubGaussian

/-!
# Gaussian Dictionary Sparsity Bounds

High-probability lower and upper bounds on the diagonal-dominance sparsity threshold `k'(W)`
(`kDiagDom W`) of an i.i.d. standard Gaussian dictionary `W ∈ ℝ^{d × n}` for `arXiv:2608.27540v1`
("Towards a mathematical theory of superposition"), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_27540.prop_randkW1_min`, `prop_randkW1`,
  `prop_randkW1_unbounded_d_counterexample`: high-probability lower bound on `kDiagDom W` (both
  the unrestricted `min n` form for all `(d, n)` and the unclipped form for `d ≤ n`), together
  with a concrete counterexample at `d = 1000, n = 2, δ = 1 / 2` when `d > n`.
- `Papers.arxiv_2608_27540.prop_randkW2`: high-probability upper bound
  `kDiagDom W ≤ ⌈(3 / 2) * √(5 * d)⌉₊` for `100 ≤ d ≤ n`.
- `Papers.arxiv_2608_27540.thm_maingaussian`, `thm_maingaussian_hundred`: main two-sided
  `90%`-probability sparsity theorem for Gaussian dictionaries and its concrete non-vacuity
  specialization at `d = 100, n = 100`.

## Source correspondence

From `superposition.tex` (`arXiv:2608.27540v1`):
- Section 4, Theorem 8 (`\label{thm:maingaussian}`, lines 665–674, 798–801).
- Section 5, Proposition 10 (`\label{prop:randkW1}`, lines 682–740) and Proposition 11
  (`\label{prop:randkW2}`, lines 742–796).

## Formalization Notes

Unlike Theorem 8 and Proposition 11, which
explicitly assume `n ≥ d`, Proposition 10 (`\label{prop:randkW1}`, `superposition.tex` lines
682–689, `arXiv:2608.27540v1`) omits `d ≤ n` (or clipping by `min n`). Step (704) of its proof
rewrites `k'(W) < k` via `topKSum (k - 1)`, which requires `k ≤ n` since `Wᵀ W` is `n × n`
(`kDiagDom W ≤ n`). At `d = 1000`, `n = 2`, `δ = 1 / 2`, the unclipped bound is `≥ 9 > 2`, so the
event has probability `0 < 1 - δ` (`prop_randkW1_unbounded_d_counterexample`). Both the
unrestricted `min n` bound (`prop_randkW1_min`) and the `d ≤ n` bound (`prop_randkW1`) are proved
here; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_27540

open Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace NNReal

/-! ### Lower Sparsity Bound for Gaussian Dictionaries and `d > n` Discrepancy -/

section LowerBound

/-- Unrestricted high-probability lower bound on `kDiagDom W` for an i.i.d. standard Gaussian
dictionary `W ∈ ℝ^{d × n}`, valid for all dimensions `d, n` with `0 < n` and all
`0 < δ < 2 n²`. -/
theorem prop_randkW1_min {d n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (hδ_lt : δ < 2 * (n : ℝ) ^ 2) :
    1 - δ ≤ (TauCeti.Probability.stdGaussianMatrix d n).real
      {W | min n ⌊(1 / 2 : ℝ) * √((d : ℝ) / Real.log (2 * (n : ℝ) ^ 2 / δ))⌋₊ ≤ kDiagDom W} := by
  let _ := TauCeti.Probability.isProbabilityMeasure_stdGaussianMatrix d n
  set k₀ : ℕ := ⌊(1 / 2 : ℝ) * √((d : ℝ) / Real.log (2 * (n : ℝ) ^ 2 / δ))⌋₊
  set k : ℕ := min n k₀
  by_cases hk0 : k = 0
  · simp only [hk0, Nat.zero_le, Set.ofPred_true, probReal_univ]
    linarith
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hkn : k ≤ n := Nat.min_le_left n k₀
  have hkk₀ : k ≤ k₀ := Nat.min_le_right n k₀
  have hd : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
    have hk₀_zero : k₀ = 0 := by simp [k₀, hd_eq]
    omega
  by_cases hk_eq1 : k = 1
  · have hcompl : {W : Matrix (Fin d) (Fin n) ℝ | 1 ≤ kDiagDom W} =
        {W | kDiagDom W < 1}ᶜ := by ext W; simp; omega
    rw [hk_eq1, hcompl,
      measureReal_compl (measurableSet_kDiagDom_lt le_rfl hn), probReal_univ]
    have hbad0 : (TauCeti.Probability.stdGaussianMatrix d n).real
        {W | kDiagDom W < 1} ≤ 0 := by
      have hsub : {W : Matrix (Fin d) (Fin n) ℝ | kDiagDom W < 1} ⊆
          ⋃ i : Fin n, {W | ‖Matrix.frameCol W i‖ ^ 2 ≤ 0} := by
        intro W hW
        obtain ⟨i, hi⟩ := (kDiagDom_lt_iff_exists_topKSum_ge le_rfl hn).mp hW
        rw [Nat.sub_self, topKSum_zero] at hi
        exact mem_iUnion.mpr ⟨i, hi⟩
      refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
      refine le_of_eq (Finset.sum_eq_zero fun i _ ↦ ?_)
      have hlaw := hasLaw_norm_frameCol_sq d n i
      have hpre : {W : Matrix (Fin d) (Fin n) ℝ | ‖Matrix.frameCol W i‖ ^ 2 ≤ 0} =
          (fun W ↦ ‖Matrix.frameCol W i‖ ^ 2) ⁻¹' Iic 0 := rfl
      have hm_eq : (TauCeti.Probability.stdGaussianMatrix d n).real
          {W : Matrix (Fin d) (Fin n) ℝ | ‖Matrix.frameCol W i‖ ^ 2 ≤ 0} =
          (TauCeti.Probability.chiSquaredMeasure d).real (Iic 0) := by
        rw [hpre, measureReal_def,
          ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic,
          hlaw.map_eq, ← measureReal_def]
      rw [hm_eq]
      have hae := TauCeti.Probability.ae_pos_chiSquaredMeasure (Nat.cast_pos.mpr hd)
      have hnull : TauCeti.Probability.chiSquaredMeasure d (Iic 0) = 0 := by
        rw [← compl_Ioi]
        exact ae_iff.mp hae
      simp [measureReal_def, hnull]
    linarith [measureReal_nonneg (μ := TauCeti.Probability.stdGaussianMatrix d n)
      (s := {W | kDiagDom W < 1})]
  have hk2 : 2 ≤ k := by omega
  have hcompl : {W : Matrix (Fin d) (Fin n) ℝ | k ≤ kDiagDom W} =
      {W | kDiagDom W < k}ᶜ := by ext W; simp
  rw [hcompl, measureReal_compl (measurableSet_kDiagDom_lt hk1 hkn), probReal_univ]
  suffices htail : (TauCeti.Probability.stdGaussianMatrix d n).real
      {W | kDiagDom W < k} ≤ δ by linarith
  have hlog_pos : 0 < Real.log (2 * (n : ℝ) ^ 2 / δ) :=
    Real.log_pos ((one_lt_div hδ).mpr hδ_lt)
  have hexp_le_δ : 2 * (n : ℝ) ^ 2 * Real.exp (-(d : ℝ) / (4 * (k : ℝ) ^ 2)) ≤ δ := by
    have hk_le_sqrt : (k : ℝ) ≤ (1 / 2 : ℝ) * √((d : ℝ) / Real.log (2 * (n : ℝ) ^ 2 / δ)) :=
      (Nat.cast_le.mpr hkk₀).trans
        (Nat.floor_le (by positivity : 0 ≤ (1 / 2 : ℝ) *
          √((d : ℝ) / Real.log (2 * (n : ℝ) ^ 2 / δ))))
    have h2k : 2 * (k : ℝ) ≤ √((d : ℝ) / Real.log (2 * (n : ℝ) ^ 2 / δ)) := by linarith
    have hsq := mul_self_le_mul_self (by positivity) h2k
    rw [Real.mul_self_sqrt (by positivity)] at hsq
    have hk_sq_pos : 0 < 4 * (k : ℝ) ^ 2 := by positivity
    have h4k : 4 * (k : ℝ) ^ 2 ≤ (d : ℝ) / Real.log (2 * (n : ℝ) ^ 2 / δ) := by linarith
    have hlog_le : Real.log (2 * (n : ℝ) ^ 2 / δ) ≤ (d : ℝ) / (4 * (k : ℝ) ^ 2) := by
      rw [le_div_iff₀ hk_sq_pos]
      linarith [(le_div_iff₀ hlog_pos).mp h4k]
    have hneg_le : -(d : ℝ) / (4 * (k : ℝ) ^ 2) ≤ Real.log (δ / (2 * (n : ℝ) ^ 2)) := by
      have hinv : Real.log (δ / (2 * (n : ℝ) ^ 2)) = -Real.log (2 * (n : ℝ) ^ 2 / δ) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv, neg_div]
      exact neg_le_neg hlog_le
    have hexp := Real.exp_le_exp.mpr hneg_le
    rw [Real.exp_log (by positivity : 0 < δ / (2 * (n : ℝ) ^ 2))] at hexp
    have hn2_pos : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
    exact (le_div_iff₀' hn2_pos).mp hexp
  set ε : ℝ := 1 / (2 * (k : ℝ))
  have h12ε : (1 / 2 : ℝ) ≤ 1 - 2 * ε := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have h2ε : 2 * ε = 1 / (k : ℝ) := by dsimp [ε]; ring
    rw [h2ε]
    have hinv_le : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hkR
    linarith
  have ha_pos : 0 < √((1 - 2 * ε) * (d : ℝ)) := by
    apply Real.sqrt_pos.mpr
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    positivity
  set a : ℝ := √((1 - 2 * ε) * (d : ℝ))
  have hbad_union : {W : Matrix (Fin d) (Fin n) ℝ | kDiagDom W < k} =
      ⋃ i : Fin n, {W | ‖Matrix.frameCol W i‖ ^ 2 ≤
        topKSum (k - 1) (fun j : {j : Fin n // j ≠ i} ↦
          |⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ|)} := by
    ext W; simp [kDiagDom_lt_iff_exists_topKSum_ge hk1 hkn]
  rw [hbad_union]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have hcol_bound : ∀ i : Fin n,
      (TauCeti.Probability.stdGaussianMatrix d n).real
        {W | ‖Matrix.frameCol W i‖ ^ 2 ≤
          topKSum (k - 1) (fun j : {j : Fin n // j ≠ i} ↦
            |⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ|)} ≤
      2 * (n : ℝ) * Real.exp (-(d : ℝ) / (4 * (k : ℝ) ^ 2)) := fun i ↦ by
    let ι := {j : Fin n // j ≠ i}
    let E : Set (ι → ℝ) := {z | a ≤ topKSum (k - 1) (fun j ↦ |z j|)}
    have hE_meas : MeasurableSet E :=
      measurableSet_le measurable_const
        ((measurable_topKSum (k - 1)).comp
          (measurable_pi_iff.mpr fun j ↦ continuous_abs.measurable.comp (measurable_pi_apply j)))
    have hsub : {W : Matrix (Fin d) (Fin n) ℝ | ‖Matrix.frameCol W i‖ ^ 2 ≤
        topKSum (k - 1) (fun j : ι ↦ |⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ|)} ⊆
        {W | Matrix.frameCol W i ≠ 0 ∧
          (fun j : ι ↦ ⟪(‖Matrix.frameCol W i‖)⁻¹ • Matrix.frameCol W i,
            Matrix.frameCol W j.1⟫_ℝ) ∈ E} ∪
        {W | ‖Matrix.frameCol W i‖ ≤ a} := by
      intro W hW
      by_cases hle : ‖Matrix.frameCol W i‖ ≤ a
      · exact Or.inr hle
      · push Not at hle
        have hnorm_pos : 0 < ‖Matrix.frameCol W i‖ := ha_pos.trans hle
        have hne : Matrix.frameCol W i ≠ 0 := norm_ne_zero_iff.mp hnorm_pos.ne'
        refine Or.inl ⟨hne, ?_⟩
        have hscale : (fun j : ι ↦
            |⟪(‖Matrix.frameCol W i‖)⁻¹ • Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ|) =
            fun j : ι ↦ (‖Matrix.frameCol W i‖)⁻¹ *
              |⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ| := by
          funext j
          rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hnorm_pos)]
        change a ≤ topKSum (k - 1) (fun j : ι ↦
          |⟪(‖Matrix.frameCol W i‖)⁻¹ • Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ|)
        rw [hscale, topKSum_smul_of_nonneg (k - 1) (inv_nonneg.mpr hnorm_pos.le)]
        have hdiv : ‖Matrix.frameCol W i‖ ≤ (‖Matrix.frameCol W i‖)⁻¹ *
            topKSum (k - 1) (fun j : ι ↦ |⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ|) := by
          have hm := mul_le_mul_of_nonneg_left hW (inv_nonneg.mpr hnorm_pos.le)
          simpa [sq, ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne'] using hm
        exact hle.le.trans hdiv
    have hterm1 : (TauCeti.Probability.stdGaussianMatrix d n).real
        {W | Matrix.frameCol W i ≠ 0 ∧
          (fun j : ι ↦ ⟪(‖Matrix.frameCol W i‖)⁻¹ • Matrix.frameCol W i,
            Matrix.frameCol W j.1⟫_ℝ) ∈ E} ≤
        ((n - 1 : ℕ) : ℝ) * (2 * Real.exp (-(d : ℝ) / (4 * (k : ℝ) ^ 2))) := by
      rw [stdGaussianMatrix_col_proj_event_eq hd i hE_meas]
      let μ_z : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hE_sub : E ⊆ ⋃ j : ι, {z : ι → ℝ | a / ((k - 1 : ℕ) : ℝ) ≤ |z j|} := by
        intro z hz
        by_contra hall
        simp only [mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hall
        have hle_max : topKSum (k - 1) (fun j : ι ↦ |z j|) < a := by
          obtain ⟨S, hSc, hSeq⟩ := exists_finset_card_eq_topKSum (k - 1) (fun j : ι ↦ |z j|)
          by_cases hSe : S = ∅
          · rw [← hSeq, hSe, Finset.sum_empty]; exact ha_pos
          · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
            have hsum_lt : ∑ j ∈ S, |z j| < ∑ _j ∈ S, (a / ((k - 1 : ℕ) : ℝ)) :=
              Finset.sum_lt_sum_of_nonempty hSne fun j _ ↦ hall j
            rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
            have hSc_le : (S.card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) :=
              Nat.cast_le.mpr (hSc ▸ Nat.min_le_left _ _)
            have hmul_le : (S.card : ℝ) * (a / ((k - 1 : ℕ) : ℝ)) ≤ a := by
              calc (S.card : ℝ) * (a / ((k - 1 : ℕ) : ℝ))
                  ≤ ((k - 1 : ℕ) : ℝ) * (a / ((k - 1 : ℕ) : ℝ)) :=
                    mul_le_mul_of_nonneg_right hSc_le (by positivity)
                _ = a := mul_div_cancel₀ a hkm1_pos.ne'
            linarith
        exact absurd hz (not_le.mpr hle_max)
      have hcard_ι : Fintype.card ι = n - 1 := by
        rw [Fintype.card_subtype_compl (fun j : Fin n ↦ j = i), Fintype.card_subtype_eq,
          Fintype.card_fin]
      refine (measureReal_mono hE_sub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
      have hj_bound : ∀ j : ι, μ_z.real {z : ι → ℝ | a / ((k - 1 : ℕ) : ℝ) ≤ |z j|} ≤
          2 * Real.exp (-(d : ℝ) / (4 * (k : ℝ) ^ 2)) := fun j ↦ by
        have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal (0 : ℝ) 1) j
        have hpre : {z : ι → ℝ | a / ((k - 1 : ℕ) : ℝ) ≤ |z j|} =
            Function.eval j ⁻¹' {x : ℝ | a / ((k - 1 : ℕ) : ℝ) ≤ |x|} := rfl
        have hm_abs : MeasurableSet {x : ℝ | a / ((k - 1 : ℕ) : ℝ) ≤ |x|} :=
          measurableSet_Ici.preimage continuous_abs.measurable
        rw [hpre, measureReal_def, hmp.measure_preimage hm_abs.nullMeasurableSet,
          ← measureReal_def]
        refine (gaussianReal_abs_ge_le (by positivity)).trans ?_
        have ha_sq2 : a ^ 2 = (1 - 2 * ε) * (d : ℝ) := Real.sq_sqrt (by positivity)
        have hexp_le : -(a / ((k - 1 : ℕ) : ℝ)) ^ 2 / 2 ≤ -(d : ℝ) / (4 * (k : ℝ) ^ 2) := by
          have hkm1_le_k : ((k - 1 : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
            gcongr; exact_mod_cast Nat.sub_le k 1
          have hnum : (d : ℝ) / 2 ≤ (1 - 2 * ε) * (d : ℝ) := by
            have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            nlinarith
          have hq : (d : ℝ) / (4 * (k : ℝ) ^ 2) ≤
              (a / ((k - 1 : ℕ) : ℝ)) ^ 2 / 2 := by
            rw [div_pow, ha_sq2, div_div]
            calc (d : ℝ) / (4 * (k : ℝ) ^ 2) = ((d : ℝ) / 2) / ((k : ℝ) ^ 2 * 2) := by ring
              _ ≤ ((1 - 2 * ε) * (d : ℝ)) / (((k - 1 : ℕ) : ℝ) ^ 2 * 2) :=
                  div_le_div₀ (by positivity) hnum (by positivity) (by linarith)
          rw [neg_div, neg_div]
          exact neg_le_neg hq
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
      calc ∑ j : ι, μ_z.real {z : ι → ℝ | a / ((k - 1 : ℕ) : ℝ) ≤ |z j|}
          ≤ ∑ _j : ι, 2 * Real.exp (-(d : ℝ) / (4 * (k : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun j _ ↦ hj_bound j
        _ = ((n - 1 : ℕ) : ℝ) * (2 * Real.exp (-(d : ℝ) / (4 * (k : ℝ) ^ 2))) := by
            rw [Finset.sum_const, Finset.card_univ, hcard_ι, nsmul_eq_mul]
    have hterm2 : (TauCeti.Probability.stdGaussianMatrix d n).real
        {W | ‖Matrix.frameCol W i‖ ≤ a} ≤ Real.exp (-(d : ℝ) / (4 * (k : ℝ) ^ 2)) := by
      have hlaw := hasLaw_norm_frameCol_sq d n i
      have hset : {W : Matrix (Fin d) (Fin n) ℝ | ‖Matrix.frameCol W i‖ ≤ a} =
          (fun W ↦ ‖Matrix.frameCol W i‖ ^ 2) ⁻¹'
            {x : ℝ | x - (d : ℝ) ≤ -2 * √((d : ℝ) * (ε ^ 2 * (d : ℝ)))} := by
        ext W
        simp only [Set.mem_ofPred_eq, mem_preimage]
        have ha_sq : a ^ 2 = (1 - 2 * ε) * (d : ℝ) := Real.sq_sqrt (by positivity)
        have hsqrt_t : √((d : ℝ) * (ε ^ 2 * (d : ℝ))) = ε * (d : ℝ) := by
          have heq : (d : ℝ) * (ε ^ 2 * (d : ℝ)) = (ε * (d : ℝ)) ^ 2 := by ring
          rw [heq, Real.sqrt_sq (by positivity)]
        rw [hsqrt_t]
        constructor
        · intro h
          have hsq : ‖Matrix.frameCol W i‖ ^ 2 ≤ a ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h 2
          linarith
        · intro h
          nlinarith [ha_pos.le, norm_nonneg (Matrix.frameCol W i)]
      have hm_set : MeasurableSet
          {x : ℝ | x - (d : ℝ) ≤ -2 * √((d : ℝ) * (ε ^ 2 * (d : ℝ)))} :=
        measurableSet_le (measurable_id.sub_const _) measurable_const
      have hm_eq : (TauCeti.Probability.stdGaussianMatrix d n).real
          {W | ‖Matrix.frameCol W i‖ ≤ a} =
          (TauCeti.Probability.chiSquaredMeasure d).real
            {x : ℝ | x - (d : ℝ) ≤ -2 * √((d : ℝ) * (ε ^ 2 * (d : ℝ)))} := by
        rw [hset, measureReal_def,
          ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hm_set,
          hlaw.map_eq, ← measureReal_def]
      rw [hm_eq]
      have ht_pos : 0 < ε ^ 2 * (d : ℝ) := by
        have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
        dsimp [ε]; positivity
      refine (chiSquared_sub_le_neg_two_sqrt_le_exp hd ht_pos).trans_eq ?_
      congr 1
      dsimp [ε]; ring
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    have hexp_pos : 0 < Real.exp (-(d : ℝ) / (4 * (k : ℝ) ^ 2)) := Real.exp_pos _
    nlinarith [hterm1, hterm2, hn_cast, hexp_pos]
  calc ∑ i : Fin n, (TauCeti.Probability.stdGaussianMatrix d n).real
          {W | ‖Matrix.frameCol W i‖ ^ 2 ≤
            topKSum (k - 1) (fun j : {j : Fin n // j ≠ i} ↦
              |⟪Matrix.frameCol W i, Matrix.frameCol W j.1⟫_ℝ|)}
      ≤ ∑ _i : Fin n, 2 * (n : ℝ) * Real.exp (-(d : ℝ) / (4 * (k : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ hcol_bound i
    _ = 2 * (n : ℝ) ^ 2 * Real.exp (-(d : ℝ) / (4 * (k : ℝ) ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ δ := hexp_le_δ

/-- High-probability lower bound on `kDiagDom W` for an i.i.d. standard Gaussian dictionary
`W ∈ ℝ^{d × n}` in the overcomplete regime `d ≤ n` (`0 < n`, `0 < δ < 2 n²`). -/
theorem prop_randkW1 {d n : ℕ} (hdn : d ≤ n) (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (hδ_lt : δ < 2 * (n : ℝ) ^ 2) :
    1 - δ ≤ (TauCeti.Probability.stdGaussianMatrix d n).real
      {W | ⌊(1 / 2 : ℝ) * √((d : ℝ) / Real.log (2 * (n : ℝ) ^ 2 / δ))⌋₊ ≤ kDiagDom W} := by
  by_cases hδ1 : 1 ≤ δ
  · linarith [measureReal_nonneg (μ := TauCeti.Probability.stdGaussianMatrix d n)
      (s := {W | ⌊(1 / 2 : ℝ) * √((d : ℝ) / Real.log (2 * (n : ℝ) ^ 2 / δ))⌋₊ ≤ kDiagDom W})]
  push Not at hδ1
  have hle_n : ⌊(1 / 2 : ℝ) * √((d : ℝ) / Real.log (2 * (n : ℝ) ^ 2 / δ))⌋₊ ≤ n := by
    by_cases hd0 : d = 0
    · simp [hd0]
    have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2_lt : (2 : ℝ) < 2 * (n : ℝ) ^ 2 / δ := by
      rw [lt_div_iff₀ hδ]
      nlinarith
    have hlog_gt : (1 / 4 : ℝ) < Real.log (2 * (n : ℝ) ^ 2 / δ) := by
      have hl2 : (1 / 4 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      exact hl2.trans (Real.log_lt_log zero_lt_two h2_lt)
    have hdiv_le : (d : ℝ) / Real.log (2 * (n : ℝ) ^ 2 / δ) ≤ 4 * (d : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hdR : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith
    have hsqrt_le : (1 / 2 : ℝ) * √((d : ℝ) / Real.log (2 * (n : ℝ) ^ 2 / δ)) ≤ (n : ℝ) := by
      have hdR1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hdnR : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
      have hsqrt4 : √(4 * (d : ℝ)) = 2 * √(d : ℝ) := by
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4)]
        have h4 : √(4 : ℝ) = 2 := (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr
          (by norm_num)
        rw [h4]
      calc (1 / 2 : ℝ) * √((d : ℝ) / Real.log (2 * (n : ℝ) ^ 2 / δ))
          ≤ (1 / 2 : ℝ) * √(4 * (d : ℝ)) := by gcongr
        _ = √(d : ℝ) := by rw [hsqrt4]; ring
        _ ≤ (d : ℝ) := by
            refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
            nlinarith
        _ ≤ (n : ℝ) := hdnR
    exact Nat.floor_le_of_le hsqrt_le
  have hmin : min n ⌊(1 / 2 : ℝ) * √((d : ℝ) / Real.log (2 * (n : ℝ) ^ 2 / δ))⌋₊ =
      ⌊(1 / 2 : ℝ) * √((d : ℝ) / Real.log (2 * (n : ℝ) ^ 2 / δ))⌋₊ := min_eq_right hle_n
  have hmain := prop_randkW1_min (d := d) hn hδ hδ_lt
  rwa [hmin] at hmain

/-- Counterexample showing that without `d ≤ n` (or `min n`), the unclipped lower bound fails:
at `d = 1000, n = 2, δ = 1 / 2`, the event has probability `0 < 1 - δ`. -/
theorem prop_randkW1_unbounded_d_counterexample :
    (0 : ℝ) < (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) < 2 * (2 : ℝ) ^ 2 ∧
    (TauCeti.Probability.stdGaussianMatrix 1000 2).real
      {W | ⌊(1 / 2 : ℝ) * √((1000 : ℝ) / Real.log (2 * (2 : ℝ) ^ 2 / (1 / 2)))⌋₊ ≤
        kDiagDom W} = 0 ∧
    (TauCeti.Probability.stdGaussianMatrix 1000 2).real
      {W | ⌊(1 / 2 : ℝ) * √((1000 : ℝ) / Real.log (2 * (2 : ℝ) ^ 2 / (1 / 2)))⌋₊ ≤
        kDiagDom W} < 1 - (1 / 2 : ℝ) := by
  have h16 : (2 * (2 : ℝ) ^ 2 / (1 / 2 : ℝ)) = 2 ^ 4 := by norm_num
  have hlog16_pos : 0 < Real.log (2 * (2 : ℝ) ^ 2 / (1 / 2 : ℝ)) := by
    rw [h16]; exact Real.log_pos (by norm_num)
  have hlog16_lt : Real.log (2 * (2 : ℝ) ^ 2 / (1 / 2 : ℝ)) < (14 / 5 : ℝ) := by
    rw [h16, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hfloor_ge : 9 ≤
      ⌊(1 / 2 : ℝ) * √((1000 : ℝ) / Real.log (2 * (2 : ℝ) ^ 2 / (1 / 2)))⌋₊ := by
    refine Nat.le_floor ?_
    have hdiv : (18 : ℝ) ^ 2 ≤ (1000 : ℝ) / Real.log (2 * (2 : ℝ) ^ 2 / (1 / 2)) := by
      rw [le_div_iff₀ hlog16_pos]
      linarith
    have hsqrt : (18 : ℝ) ≤ √((1000 : ℝ) / Real.log (2 * (2 : ℝ) ^ 2 / (1 / 2))) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr hdiv
    linarith
  have hempty : {W : Matrix (Fin 1000) (Fin 2) ℝ |
      ⌊(1 / 2 : ℝ) * √((1000 : ℝ) / Real.log (2 * (2 : ℝ) ^ 2 / (1 / 2)))⌋₊ ≤
        kDiagDom W} = ∅ := by
    ext W
    simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    have hle2 : kDiagDom W ≤ 2 := kDiagDom_le W
    omega
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [hempty, measureReal_empty]
  · rw [hempty, measureReal_empty]; norm_num

end LowerBound

/-! ### Upper Sparsity Bound for Gaussian Dictionaries -/

section UpperBound

private lemma upper_bound_exponent_ineq {d n k : ℕ} (hd : 100 ≤ d) (hdn : d ≤ n)
    (hk : k = ⌈(3 / 2 : ℝ) * √(5 * (d : ℝ))⌉₊) :
    0 < k ∧ 2 * k ≤ n ∧
      (d : ℝ) / 20 ≤ ((n : ℝ) - 2 * (k : ℝ) + 1) ^ 2 / (2 * ((n : ℝ) - 1)) := by
  have hdR : (100 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdnR : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
  set s : ℝ := √(d : ℝ)
  have hs10 : (10 : ℝ) ≤ s :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hs_sq : s ^ 2 = (d : ℝ) := Real.sq_sqrt (by positivity)
  have hsqrt5 : √(5 : ℝ) ≤ 56 / 25 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hk_pos : 0 < k := by
    rw [hk]; exact Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity)))
  have hk_lt : (k : ℝ) < (84 / 25 : ℝ) * s + 1 := by
    have hlt : (k : ℝ) < (3 / 2 : ℝ) * √(5 * (d : ℝ)) + 1 := by
      rw [hk]; exact Nat.ceil_lt_add_one (by positivity)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)] at hlt
    have hm : (3 / 2 : ℝ) * (√(5 : ℝ) * s) ≤ (84 / 25 : ℝ) * s := by nlinarith [hs10, hsqrt5]
    linarith
  have h2k_sub : 2 * (k : ℝ) - 1 < (341 / 500 : ℝ) * (d : ℝ) := by
    have hlin_s : (84 / 25 : ℝ) * s ≤ (84 / 250 : ℝ) * s ^ 2 := by nlinarith [hs10]
    have h1_s : (1 : ℝ) ≤ (1 / 100 : ℝ) * s ^ 2 := by linarith [hs_sq, hdR]
    nlinarith [hk_lt, hs_sq]
  have hd_gap : (159 / 500 : ℝ) * (d : ℝ) < (d : ℝ) - 2 * (k : ℝ) + 1 := by linarith
  have h2k_le_n : 2 * k ≤ n := by
    have hcast : ((2 * k : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hcast)
  refine ⟨hk_pos, h2k_le_n, ?_⟩
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 20) (by linarith : (0 : ℝ) < 2 * ((n : ℝ) - 1))]
  set m : ℝ := (n : ℝ) - (d : ℝ)
  have hm0 : 0 ≤ m := sub_nonneg.mpr hdnR
  have hsplit : (n : ℝ) - 2 * (k : ℝ) + 1 = ((d : ℝ) - 2 * (k : ℝ) + 1) + m := by
    dsimp [m]; ring
  have hn_eq : (n : ℝ) = (d : ℝ) + m := by dsimp [m]; ring
  rw [hsplit, hn_eq]
  nlinarith [hd_gap, hdR, hm0, sq_nonneg m]

/-- High-probability upper bound `kDiagDom W ≤ ⌈(3 / 2) * √(5 * d)⌉₊` for an i.i.d. standard
Gaussian dictionary `W ∈ ℝ^{d × n}` when `100 ≤ d ≤ n`. -/
theorem prop_randkW2 {d n : ℕ} (hd : 100 ≤ d) (hdn : d ≤ n) :
    1 - 2 * Real.exp (-(d : ℝ) / 20) ≤
      (TauCeti.Probability.stdGaussianMatrix d n).real
        {W | kDiagDom W ≤ ⌈(3 / 2 : ℝ) * √(5 * (d : ℝ))⌉₊} := by
  let _ := TauCeti.Probability.isProbabilityMeasure_stdGaussianMatrix d n
  set k : ℕ := ⌈(3 / 2 : ℝ) * √(5 * (d : ℝ))⌉₊
  obtain ⟨hk_pos, h2k_le_n, hexp_ineq⟩ := upper_bound_exponent_ineq hd hdn rfl
  have hk1_le_n : k + 1 ≤ n := by omega
  have hd_pos : 0 < d := by omega
  have hm_lt : MeasurableSet {W : Matrix (Fin d) (Fin n) ℝ | kDiagDom W < k + 1} :=
    measurableSet_kDiagDom_lt (Nat.le_add_left 1 k) hk1_le_n
  have hset_eq : {W : Matrix (Fin d) (Fin n) ℝ | kDiagDom W ≤ k} =
      {W | k + 1 ≤ kDiagDom W}ᶜ := by
    ext W; simp
  have hm_ge : MeasurableSet {W : Matrix (Fin d) (Fin n) ℝ | k + 1 ≤ kDiagDom W} := by
    convert hm_lt.compl using 1; ext W; simp
  rw [hset_eq, measureReal_compl hm_ge, probReal_univ]
  suffices hbad : (TauCeti.Probability.stdGaussianMatrix d n).real
      {W | k + 1 ≤ kDiagDom W} ≤ 2 * Real.exp (-(d : ℝ) / 20) by linarith
  let i₀ : Fin n := ⟨n - 1, by omega⟩
  let ι := {j : Fin n // j ≠ i₀}
  let E : Set (ι → ℝ) := {z | topKSum k (fun j ↦ |z j|) ≤ (k : ℝ) * halfNormalMedian}
  have hE_meas : MeasurableSet E :=
    measurableSet_le
      ((measurable_topKSum k).comp
        (measurable_pi_iff.mpr fun j ↦ continuous_abs.measurable.comp (measurable_pi_apply j)))
      measurable_const
  have hsub : {W : Matrix (Fin d) (Fin n) ℝ | k + 1 ≤ kDiagDom W} ⊆
      {W | Matrix.frameCol W i₀ ≠ 0 ∧
        (fun j : ι ↦ ⟪(‖Matrix.frameCol W i₀‖)⁻¹ • Matrix.frameCol W i₀,
          Matrix.frameCol W j.1⟫_ℝ) ∈ E} ∪
      {W | (k : ℝ) * halfNormalMedian ≤ ‖Matrix.frameCol W i₀‖} := by
    intro W hW
    have hi₀ := ((le_kDiagDom_iff_topKSum (Nat.le_add_left 1 k) hk1_le_n).mp hW) i₀
    rw [Nat.add_sub_cancel] at hi₀
    have hnorm_pos : 0 < ‖Matrix.frameCol W i₀‖ := by
      by_contra hle0
      have hz : ‖Matrix.frameCol W i₀‖ = 0 := le_antisymm (not_lt.mp hle0) (norm_nonneg _)
      have h0 : ‖Matrix.frameCol W i₀‖ ^ 2 ≤ 0 := by simp [hz]
      have hnn := topKSum_nonneg_of_nonneg k fun j : ι ↦
        abs_nonneg ⟪Matrix.frameCol W i₀, Matrix.frameCol W j.1⟫_ℝ
      linarith
    by_cases hge : (k : ℝ) * halfNormalMedian ≤ ‖Matrix.frameCol W i₀‖
    · exact Or.inr hge
    · push Not at hge
      refine Or.inl ⟨norm_ne_zero_iff.mp hnorm_pos.ne', ?_⟩
      have hscale : (fun j : ι ↦
          |⟪(‖Matrix.frameCol W i₀‖)⁻¹ • Matrix.frameCol W i₀, Matrix.frameCol W j.1⟫_ℝ|) =
          fun j : ι ↦ (‖Matrix.frameCol W i₀‖)⁻¹ *
            |⟪Matrix.frameCol W i₀, Matrix.frameCol W j.1⟫_ℝ| := by
        funext j
        rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hnorm_pos)]
      change topKSum k (fun j : ι ↦
        |⟪(‖Matrix.frameCol W i₀‖)⁻¹ • Matrix.frameCol W i₀, Matrix.frameCol W j.1⟫_ℝ|) ≤
        (k : ℝ) * halfNormalMedian
      rw [hscale, topKSum_smul_of_nonneg k (inv_nonneg.mpr hnorm_pos.le)]
      have hlt_norm : (‖Matrix.frameCol W i₀‖)⁻¹ *
          topKSum k (fun j : ι ↦ |⟪Matrix.frameCol W i₀, Matrix.frameCol W j.1⟫_ℝ|) <
          ‖Matrix.frameCol W i₀‖ := by
        have hm := mul_lt_mul_of_pos_left hi₀ (inv_pos.mpr hnorm_pos)
        simpa [sq, ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne'] using hm
      exact hlt_norm.le.trans hge.le
  have hterm1 : (TauCeti.Probability.stdGaussianMatrix d n).real
      {W | Matrix.frameCol W i₀ ≠ 0 ∧
        (fun j : ι ↦ ⟪(‖Matrix.frameCol W i₀‖)⁻¹ • Matrix.frameCol W i₀,
          Matrix.frameCol W j.1⟫_ℝ) ∈ E} ≤ Real.exp (-(d : ℝ) / 20) := by
    rw [stdGaussianMatrix_col_proj_event_eq hd_pos i₀ hE_meas]
    let μ_z : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    have hcard_ι : Fintype.card ι = n - 1 := by
      rw [Fintype.card_subtype_compl (fun j : Fin n ↦ j = i₀), Fintype.card_subtype_eq,
        Fintype.card_fin]
    have hk_le_card : k ≤ Fintype.card ι := by omega
    let g : ℝ → ℝ := fun x ↦
      (Iic halfNormalMedian).indicator (1 : ℝ → ℝ) |x| - (1 / 2 : ℝ)
    have hg_meas : Measurable g :=
      ((measurable_const.indicator measurableSet_Iic).comp continuous_abs.measurable).sub
        measurable_const
    let X : ι → (ι → ℝ) → ℝ := fun j z ↦ g (z j)
    have hindep_X : iIndepFun X μ_z := by
      have hpi : iIndepFun (fun (j : ι) (z : ι → ℝ) ↦ z j) μ_z :=
        iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
      simpa [X, Function.comp_def] using hpi.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
    have hsubG_X : ∀ j ∈ (Finset.univ : Finset ι),
        HasSubgaussianMGF (X j) (1 / 4 : ℝ≥0) μ_z := fun j _ ↦ by
      have hmX : AEMeasurable (X j) μ_z :=
        (hg_meas.comp (measurable_pi_apply j)).aemeasurable
      have hbX : ∀ᵐ z ∂μ_z, X j z ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
        Filter.Eventually.of_forall fun z ↦ by
          dsimp [X, g]
          by_cases h : |z j| ≤ halfNormalMedian
          · rw [Set.indicator_of_mem (mem_Iic.mpr h)]
            simp only [Pi.one_apply, mem_Icc]; norm_num
          · rw [Set.indicator_of_notMem (by simpa [mem_Iic] using h)]
            simp only [mem_Icc]; norm_num
      have hint_g : ∫ x, g x ∂gaussianReal 0 1 = 0 := by
        have heq_ind : (fun x : ℝ ↦ (Iic halfNormalMedian).indicator (1 : ℝ → ℝ) |x|) =
            {x : ℝ | |x| ≤ halfNormalMedian}.indicator (1 : ℝ → ℝ) := by
          funext x; by_cases hx : |x| ≤ halfNormalMedian <;> simp [hx]
        have hm_set : MeasurableSet {x : ℝ | |x| ≤ halfNormalMedian} :=
          measurableSet_Iic.preimage continuous_abs.measurable
        have hind_int : Integrable ({x : ℝ | |x| ≤ halfNormalMedian}.indicator (1 : ℝ → ℝ))
            (gaussianReal 0 1) := (integrable_const (1 : ℝ)).indicator hm_set
        have hg_eq : g = fun x : ℝ ↦
            {x : ℝ | |x| ≤ halfNormalMedian}.indicator (1 : ℝ → ℝ) x - (1 / 2 : ℝ) := by
          funext x; dsimp [g]; rw [congrFun heq_ind x]
        rw [hg_eq, integral_sub hind_int (integrable_const _), integral_indicator_one hm_set,
          integral_const, probReal_univ, smul_eq_mul, one_mul, gaussian_abs_le_halfNormalMedian,
          sub_self]
      have hint_X : ∫ z, X j z ∂μ_z = 0 := by
        have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal (0 : ℝ) 1) j
        have hev : X j = fun z : ι → ℝ ↦ g (Function.eval j z) := rfl
        rw [hev, ← integral_map (measurable_pi_apply j).aemeasurable hg_meas.aestronglyMeasurable,
          hmp.map_eq, hint_g]
      have hhoeff := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        hmX hbX hint_X
      have hpar : ((‖(1 / 2 : ℝ) - (-1 / 2 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
        apply NNReal.coe_injective; norm_num
      rwa [hpar] at hhoeff
    have hE_hoeff : E ⊆ {z : ι → ℝ |
        ((n : ℝ) - 2 * (k : ℝ) + 1) / 2 ≤ ∑ j ∈ Finset.univ, X j z} := by
      intro z hz
      have hcard_ge := card_filter_le_of_topKSum_le hk_pos hk_le_card hz
      rw [hcard_ι] at hcard_ge
      have hsub_eq : n - 1 - k + 1 = n - k := by omega
      rw [hsub_eq] at hcard_ge
      have hsum_X : ∑ j ∈ (Finset.univ : Finset ι), X j z =
          ((Finset.univ.filter fun j : ι ↦ |z j| ≤ halfNormalMedian).card : ℝ) -
            ((n - 1 : ℕ) : ℝ) / 2 := by
        dsimp [X, g]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard_ι, nsmul_eq_mul]
        have hind_sum : (∑ j ∈ (Finset.univ : Finset ι),
            (Iic halfNormalMedian).indicator (1 : ℝ → ℝ) |z j|) =
            ((Finset.univ.filter fun j : ι ↦ |z j| ≤ halfNormalMedian).card : ℝ) := by
          calc (∑ j ∈ (Finset.univ : Finset ι),
                  (Iic halfNormalMedian).indicator (1 : ℝ → ℝ) |z j|)
              = ∑ j ∈ (Finset.univ : Finset ι),
                  if |z j| ≤ halfNormalMedian then (1 : ℝ) else 0 :=
                Finset.sum_congr rfl fun j _ ↦ by
                  by_cases hj : |z j| ≤ halfNormalMedian <;> simp [hj]
            _ = ((Finset.univ.filter fun j : ι ↦ |z j| ≤ halfNormalMedian).card : ℝ) := by
                rw [Finset.sum_boole]
        rw [hind_sum]; ring
      rw [Set.mem_ofPred_eq, hsum_X]
      have hcast_ge : ((n - k : ℕ) : ℝ) ≤
          ((Finset.univ.filter fun j : ι ↦ |z j| ≤ halfNormalMedian).card : ℝ) :=
        Nat.cast_le.mpr hcard_ge
      have hn_sub_k : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) :=
        Nat.cast_sub (by omega : k ≤ n)
      have hn_sub_1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      linarith
    have hε_nonneg : 0 ≤ ((n : ℝ) - 2 * (k : ℝ) + 1) / 2 := by
      have hcast : ((2 * k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h2k_le_n
      push_cast at hcast
      linarith
    have hhoeff_tail := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      hindep_X hsubG_X hε_nonneg
    refine (measureReal_mono hE_hoeff).trans (hhoeff_tail.trans ?_)
    have hsum_c : ((∑ _j ∈ (Finset.univ : Finset ι), (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ) =
        ((n : ℝ) - 1) / 4 := by
      push_cast
      rw [Finset.sum_const, Finset.card_univ, hcard_ι, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring
    rw [hsum_c]
    refine Real.exp_le_exp.mpr ?_
    have hsimp_exp : -(((n : ℝ) - 2 * (k : ℝ) + 1) / 2) ^ 2 / (2 * (((n : ℝ) - 1) / 4)) =
        -((n : ℝ) - 2 * (k : ℝ) + 1) ^ 2 / (2 * ((n : ℝ) - 1)) := by
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
        have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd.trans hdn
        linarith
      field_simp [hn1_ne]; ring
    rw [hsimp_exp, neg_div, neg_div]
    exact neg_le_neg hexp_ineq
  have hterm2 : (TauCeti.Probability.stdGaussianMatrix d n).real
      {W | (k : ℝ) * halfNormalMedian ≤ ‖Matrix.frameCol W i₀‖} ≤
      Real.exp (-(d : ℝ) / 20) := by
    have hkm_ge : √(5 * (d : ℝ)) ≤ (k : ℝ) * halfNormalMedian := by
      have hk_ge : (3 / 2 : ℝ) * √(5 * (d : ℝ)) ≤ (k : ℝ) := Nat.le_ceil _
      nlinarith [two_thirds_le_halfNormalMedian, Real.sqrt_nonneg (5 * (d : ℝ))]
    have hlaw := hasLaw_norm_frameCol_sq d n i₀
    have hsub2 : {W : Matrix (Fin d) (Fin n) ℝ |
        (k : ℝ) * halfNormalMedian ≤ ‖Matrix.frameCol W i₀‖} ⊆
        (fun W ↦ ‖Matrix.frameCol W i₀‖ ^ 2) ⁻¹'
          {x : ℝ | 2 * √((d : ℝ) * (d : ℝ)) + 2 * (d : ℝ) ≤ x - (d : ℝ)} := by
      intro W hW
      simp only [Set.mem_ofPred_eq, mem_preimage] at hW ⊢
      have h5d : 5 * (d : ℝ) ≤ ‖Matrix.frameCol W i₀‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hkm_ge.trans hW) 2
        rwa [Real.sq_sqrt (by positivity)] at hsq
      rw [Real.sqrt_mul_self (Nat.cast_nonneg d)]
      linarith
    have hm_set : MeasurableSet
        {x : ℝ | 2 * √((d : ℝ) * (d : ℝ)) + 2 * (d : ℝ) ≤ x - (d : ℝ)} :=
      measurableSet_le measurable_const (measurable_id.sub_const _)
    have hm_eq : (TauCeti.Probability.stdGaussianMatrix d n).real
        {W | (k : ℝ) * halfNormalMedian ≤ ‖Matrix.frameCol W i₀‖} ≤
        (TauCeti.Probability.chiSquaredMeasure d).real
          {x : ℝ | 2 * √((d : ℝ) * (d : ℝ)) + 2 * (d : ℝ) ≤ x - (d : ℝ)} := by
      refine (measureReal_mono hsub2).trans_eq ?_
      rw [measureReal_def,
        ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hm_set,
        hlaw.map_eq, ← measureReal_def]
    refine hm_eq.trans ((chiSquared_sub_ge_two_sqrt_add_two_le_exp hd_pos
      (Nat.cast_pos.mpr hd_pos)).trans ?_)
    refine Real.exp_le_exp.mpr ?_
    have hdR : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

end UpperBound

/-! ### Main Two-Sided Sparsity Theorem for Gaussian Dictionaries -/

section MainGaussian

/-- For `100 ≤ d ≤ n` and an i.i.d. standard Gaussian dictionary `W ∈ ℝ^{d × n}`,
`⌊(1 / 2) * √(d / log(40 n²))⌋₊ ≤ kDiagDom W ≤ ⌈(3 / 2) * √(5 d)⌉₊` holds with probability
at least `9 / 10`. -/
theorem thm_maingaussian {d n : ℕ} (hd : 100 ≤ d) (hdn : d ≤ n) :
    (9 : ℝ) / 10 ≤ (TauCeti.Probability.stdGaussianMatrix d n).real
      {W | ⌊(1 / 2 : ℝ) * √((d : ℝ) / Real.log (40 * (n : ℝ) ^ 2))⌋₊ ≤ kDiagDom W ∧
           kDiagDom W ≤ ⌈(3 / 2 : ℝ) * √(5 * (d : ℝ))⌉₊} := by
  let _ := TauCeti.Probability.isProbabilityMeasure_stdGaussianMatrix d n
  have hn_pos : 0 < n := by omega
  have hδ_lt : (1 / 20 : ℝ) < 2 * (n : ℝ) ^ 2 := by
    have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd.trans hdn
    nlinarith
  have hlow := prop_randkW1 hdn hn_pos (by norm_num : (0 : ℝ) < 1 / 20) hδ_lt
  have h40 : (2 * (n : ℝ) ^ 2 / (1 / 20 : ℝ)) = 40 * (n : ℝ) ^ 2 := by ring
  rw [h40] at hlow
  have hupp := prop_randkW2 hd hdn
  have hexp_le : 2 * Real.exp (-(d : ℝ) / 20) ≤ 1 / 20 := by
    have hdR : (100 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hle5 : Real.exp (-(d : ℝ) / 20) ≤ Real.exp (-5) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp5_ge : (40 : ℝ) ≤ Real.exp 5 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 6
      have hval : (40 : ℝ) ≤ ∑ i ∈ Finset.range 6, (5 : ℝ) ^ i / i.factorial := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      exact hval.trans hsum
    have hexp_neg5 : Real.exp (-5) ≤ 1 / 40 := by
      rw [Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos 5) (by norm_num)).mpr (by simpa using hexp5_ge)
    linarith
  let A₁ : Set (Matrix (Fin d) (Fin n) ℝ) :=
    {W | ⌊(1 / 2 : ℝ) * √((d : ℝ) / Real.log (40 * (n : ℝ) ^ 2))⌋₊ ≤ kDiagDom W}
  let A₂ : Set (Matrix (Fin d) (Fin n) ℝ) :=
    {W | kDiagDom W ≤ ⌈(3 / 2 : ℝ) * √(5 * (d : ℝ))⌉₊}
  have hA₂_meas : MeasurableSet A₂ := by
    have heq : A₂ = {W | kDiagDom W < ⌈(3 / 2 : ℝ) * √(5 * (d : ℝ))⌉₊ + 1} := by
      ext W; simp [A₂]
    rw [heq]
    have ⟨_, h2k_le, _⟩ := upper_bound_exponent_ineq hd hdn rfl
    exact measurableSet_kDiagDom_lt (Nat.le_add_left 1 _) (by omega)
  have hA₁_meas : MeasurableSet A₁ := by
    set k₁ := ⌊(1 / 2 : ℝ) * √((d : ℝ) / Real.log (40 * (n : ℝ) ^ 2))⌋₊
    by_cases hk₁0 : k₁ = 0
    · have : A₁ = univ := by
        ext W; simp only [A₁, Set.mem_ofPred_eq, mem_univ, iff_true]
        change k₁ ≤ kDiagDom W; rw [hk₁0]; exact Nat.zero_le _
      rw [this]; exact MeasurableSet.univ
    · by_cases hk₁n : k₁ ≤ n
      · have : A₁ = {W | kDiagDom W < k₁}ᶜ := by
          ext W; simp only [A₁, Set.mem_ofPred_eq, mem_compl_iff, not_lt]; rfl
        rw [this]
        exact (measurableSet_kDiagDom_lt (Nat.one_le_iff_ne_zero.mpr hk₁0) hk₁n).compl
      · have : A₁ = ∅ := by
          ext W; simp only [A₁, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
          exact (kDiagDom_le W).trans_lt (not_le.mp hk₁n)
        rw [this]; exact MeasurableSet.empty
  have hinter : {W : Matrix (Fin d) (Fin n) ℝ |
      ⌊(1 / 2 : ℝ) * √((d : ℝ) / Real.log (40 * (n : ℝ) ^ 2))⌋₊ ≤ kDiagDom W ∧
      kDiagDom W ≤ ⌈(3 / 2 : ℝ) * √(5 * (d : ℝ))⌉₊} = (A₁ᶜ ∪ A₂ᶜ)ᶜ := by
    ext W; simp [A₁, A₂]
  rw [hinter, measureReal_compl (hA₁_meas.compl.union hA₂_meas.compl), probReal_univ]
  have hunion := measureReal_union_le (μ := TauCeti.Probability.stdGaussianMatrix d n) A₁ᶜ A₂ᶜ
  rw [measureReal_compl hA₁_meas, measureReal_compl hA₂_meas, probReal_univ] at hunion
  linarith

/-- Concrete non-vacuity specialization at `d = 100, n = 100`: with probability at least `9 / 10`
under `stdGaussianMatrix 100 100`, `1 ≤ kDiagDom W ≤ 34`. -/
theorem thm_maingaussian_hundred :
    1 ≤ ⌊(1 / 2 : ℝ) * √((100 : ℝ) / Real.log (40 * (100 : ℝ) ^ 2))⌋₊ ∧
    ⌈(3 / 2 : ℝ) * √(5 * (100 : ℝ))⌉₊ = 34 ∧
    (9 : ℝ) / 10 ≤ (TauCeti.Probability.stdGaussianMatrix 100 100).real
      {W | 1 ≤ kDiagDom W ∧ kDiagDom W ≤ 34} := by
  have hlow_ge : 1 ≤ ⌊(1 / 2 : ℝ) * √((100 : ℝ) / Real.log (40 * (100 : ℝ) ^ 2))⌋₊ := by
    refine Nat.le_floor ?_
    have h400k : (40 * (100 : ℝ) ^ 2) = 400000 := by norm_num
    rw [h400k]
    have hlog_pos : 0 < Real.log 400000 := Real.log_pos (by norm_num)
    have hlog_le : Real.log 400000 ≤ 25 := by
      have h1 : Real.log 400000 ≤ Real.log ((2 : ℝ) ^ 19) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h1
      have h19 : ((19 : ℕ) : ℝ) = 19 := by norm_num
      rw [h19] at h1
      linarith [Real.log_two_lt_d9]
    have hdiv : (2 : ℝ) ^ 2 ≤ (100 : ℝ) / Real.log 400000 := by
      rw [le_div_iff₀ hlog_pos]; linarith
    have hsqrt : (2 : ℝ) ≤ √((100 : ℝ) / Real.log 400000) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr hdiv
    linarith
  have hceil_eq : ⌈(3 / 2 : ℝ) * √(5 * (100 : ℝ))⌉₊ = 34 := by
    have h1125 : (3 / 2 : ℝ) * √(5 * (100 : ℝ)) = √(1125 : ℝ) := by
      have h94 : (3 / 2 : ℝ) = √(9 / 4 : ℝ) := by
        rw [(by norm_num : (9 / 4 : ℝ) = (3 / 2) ^ 2), Real.sqrt_sq (by norm_num)]
      rw [h94, ← Real.sqrt_mul (by norm_num)]; norm_num
    rw [h1125]
    refine le_antisymm (Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)) ?_
    by_contra hlt
    have hsqrt_le : √(1125 : ℝ) ≤ 33 :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈√(1125 : ℝ)⌉₊ ≤ 33))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  have hmain := thm_maingaussian (le_rfl : 100 ≤ 100) (le_rfl : 100 ≤ 100)
  refine ⟨hlow_ge, hceil_eq, hmain.trans (measureReal_mono fun W ⟨h1, h2⟩ ↦ ?_)⟩
  exact ⟨hlow_ge.trans h1, h2.trans hceil_eq.le⟩

end MainGaussian

end Papers.arxiv_2608_27540
