module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Dmitriev, Zhihan Huang, Yuting Wei,
   "Provably adaptive sampling with uniform and remasking discrete diffusion models",
   arXiv:2608.23554 (v1), https://arxiv.org/abs/2608.23554. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23554.MaskingApprox

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Pure Masking Boundary ($p_M = 1$): Extension to Arbitrary $q_0 \ge 0$

This module extends the $p_M = 1$ (pure masking) end-to-end KL guarantees from strictly positive
$q_0 > 0$ (`MaskingApprox.lean`) to arbitrary discrete probability distributions $q_0 \ge 0$ with
$\sum q_0 = 1$ (including distributions with zero-probability states such as
`repetitionCodeDist d`):

- `maskScoreEntropyLoss`: continuous score entropy loss at $p_M = 1$, agreeing identically with
  `scoreEntropyLoss` whenever $q_0 > 0$ (`maskScoreEntropyLoss_eq_scoreEntropyLoss_of_pos`).
- `thm_main_mask_etc_of_nonneg`: Appendix D / Theorem 1 effective total
  correlation bound $\mathrm{KL}(q_{T - t_N} \,\|\, p_{t_N}) \le e^{-T} d \log S +
  2\varepsilon_{\mathrm{score}} + 2\kappa\,\mathcal{D}(q_0)$ for arbitrary $q_0 \ge 0, \sum q_0 =
  1$.
- `thm_main_mask_of_nonneg`: Theorem 1 DTC bound at $p_M = 1$ for arbitrary
  $q_0 \ge 0, \sum q_0 = 1$ via $\mathcal{D}(q_0) \le \mathrm{DTC}(q_0)$.

## Main declarations

- `Papers.arxiv_2608_23554.maskScoreEntropyLoss`,
  `Papers.arxiv_2608_23554.maskScoreEntropyLoss_eq_scoreEntropyLoss_of_pos`,
  `Papers.arxiv_2608_23554.thm_main_mask_etc_of_nonneg`,
  `Papers.arxiv_2608_23554.thm_main_mask_of_nonneg`.

## Source correspondence

- `results.tex`:
  `thm_main_mask_of_nonneg`.
- `appendix/etc.tex` (lines 43–51):
  `thm_main_mask_etc_of_nonneg`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_23554

open Finset InformationTheory Matrix MeasureTheory Set Filter Topology

public section

variable {d : ℕ}

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter ι} (s : Finset α)
    {f : α → ι → ℝ} {a : α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

/-- Continuous score entropy loss at $p_M = 1$, defined for arbitrary $q_0 \ge 0$ by
$e^{-\ell} \sum_{i, z^{-i}, c} J(z^{-i}, c)\,\log\!\frac{J(z^{-i}, c)}{M(z^{-i})\,
\widehat{p}_0(c \mid z^{-i})}$, which coincides identically with `scoreEntropyLoss` whenever
$q_0 > 0$ (`maskScoreEntropyLoss_eq_scoreEntropyLoss_of_pos`). -/
noncomputable def maskScoreEntropyLoss (S : ℕ) (q0 : (Fin d → Fin S) → ℝ) (ℓ : ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ) : ℝ :=
  Real.exp (-ℓ) * ∑ i : Fin d, ∑ zM : {j : Fin d // j ≠ i} → Option (Fin S), ∑ c : Fin S,
    let J := twoTimeLooJoint (optLiftDist q0) (fun _ ↦ 1) (fun _ ↦ optMaskTransition S ℓ)
      i zM (some c)
    let M := looMarginal (forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S ℓ)) i zM
    J * Real.log (J / (M * p0Hat i (optEmb ∘ zM) c))

lemma maskScoreEntropyLoss_def (S : ℕ) (q0 : (Fin d → Fin S) → ℝ) (ℓ : ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ) :
    maskScoreEntropyLoss S q0 ℓ p0Hat =
      Real.exp (-ℓ) * ∑ i : Fin d, ∑ zM : {j : Fin d // j ≠ i} → Option (Fin S), ∑ c : Fin S,
        let J := twoTimeLooJoint (optLiftDist q0) (fun _ ↦ 1) (fun _ ↦ optMaskTransition S ℓ)
          i zM (some c)
        let M := looMarginal (forwardMarginal (optLiftDist q0)
          (fun _ ↦ optMaskTransition S ℓ)) i zM
        J * Real.log (J / (M * p0Hat i (optEmb ∘ zM) c)) := by
  unfold maskScoreEntropyLoss; rfl

theorem maskScoreEntropyLoss_eq_scoreEntropyLoss_of_pos (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_pos : ∀ x0, 0 < q0 x0) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_pos : ∀ i xM c, 0 < p0Hat i xM c) (hp0Hat_sum : ∀ i xM, ∑ c, p0Hat i xM c = 1) :
    maskScoreEntropyLoss S q0 ℓ p0Hat =
      scoreEntropyLoss (productRateMatrix d (remaskQtok S 1))
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 ℓ))
        (estScore (fun i xM ↦
          estTimeCondProb (remaskTokenLift (p0Hat i xM)) (remaskNu S 1 ℓ) ℓ))
        (concreteScore (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 ℓ))) := by
  rw [scoreEntropyLoss_remask_one_eq_opt S q0 hℓ p0Hat hp0Hat_sum,
    scoreEntropyLoss_optMask_eq S q0 hq0_pos hℓ (fun i zM ↦ p0Hat i (optEmb ∘ zM))
      (fun i zM c ↦ hp0Hat_pos i _ c) (fun i zM ↦ hp0Hat_sum i _),
    maskScoreEntropyLoss_def, condLooKLDivOptMask_def]
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun zM _ ↦ ?_
  rw [discreteKLDiv_eq_sum, mul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  have hM_pos : 0 < looMarginal
      (forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S ℓ)) i zM := by
    have hle := le_looMarginal (fun z ↦ (optMask_marginal_pos S hq0_pos hℓ z).le)
      (insertCoord i zM none) i
    rw [eraseCoord_insertCoord] at hle
    exact lt_of_lt_of_le (optMask_marginal_pos S hq0_pos hℓ (insertCoord i zM none)) hle
  have hcond : twoTimeLooCondProb (optLiftDist q0) (fun _ ↦ 1)
      (fun _ ↦ optMaskTransition S ℓ) i zM (some c) =
      twoTimeLooJoint (optLiftDist q0) (fun _ ↦ 1) (fun _ ↦ optMaskTransition S ℓ) i zM (some c) /
        looMarginal (forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S ℓ)) i zM := by
    rw [twoTimeLooCondProb_eq_div_looMarginal (optLiftDist q0) i
      (fun _ ↦ by simp [Matrix.one_apply]) (sum_optMaskTransition_row S ℓ) zM (some c)]
    have h1 : (fun _ : Fin d ↦ (1 : Matrix (Option (Fin S)) _ ℝ) * optMaskTransition S ℓ) =
        fun _ ↦ optMaskTransition S ℓ := funext fun _ ↦ Matrix.one_mul _
    rw [h1]
  rw [hcond, div_div, ← mul_assoc, mul_div_cancel₀ _ hM_pos.ne']

private lemma perspective_mul_log_div_convex {α a₁ a₂ b₁ b₂ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 < b₂) (habs : b₁ = 0 → a₁ = 0) :
    ((1 - α) * a₁ + α * a₂) * Real.log (((1 - α) * a₁ + α * a₂) / ((1 - α) * b₁ + α * b₂)) ≤
      (1 - α) * (a₁ * Real.log (a₁ / b₁)) + α * (a₂ * Real.log (a₂ / b₂)) := by
  by_cases hαz : α = 0
  · subst hαz; simp
  have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
  by_cases hαo : α = 1
  · subst hαo; simp
  have h1αp : 0 < 1 - α := sub_pos.mpr (lt_of_le_of_ne hα1 hαo)
  have hB_pos : 0 < (1 - α) * b₁ + α * b₂ := by nlinarith
  have h1 : ∀ x y : ℝ, 0 ≤ x → 0 < y → x * Real.log (x / y) = y * ((x / y) * Real.log (x / y)) :=
    fun x y _ hy ↦ by field_simp [hy.ne']
  by_cases hb1z : b₁ = 0
  · have ha1z : a₁ = 0 := habs hb1z
    subst hb1z; subst ha1z
    simp only [mul_zero, zero_add, zero_mul]
    rw [mul_div_mul_left _ _ hαp.ne']
    exact le_of_eq (by ring)
  · have hb1p : 0 < b₁ := lt_of_le_of_ne hb₁ (Ne.symm hb1z)
    let w₁ := (1 - α) * b₁ / ((1 - α) * b₁ + α * b₂)
    let w₂ := α * b₂ / ((1 - α) * b₁ + α * b₂)
    have hw₁ : 0 ≤ w₁ := div_nonneg (mul_nonneg h1αp.le hb1p.le) hB_pos.le
    have hw₂ : 0 ≤ w₂ := div_nonneg (mul_nonneg hαp.le hb₂.le) hB_pos.le
    have hw_sum : w₁ + w₂ = 1 := by
      dsimp only [w₁, w₂]; rw [← add_div, div_self hB_pos.ne']
    have hconv := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (div_nonneg ha₁ hb1p.le))
      (Set.mem_Ici.mpr (div_nonneg ha₂ hb₂.le)) hw₁ hw₂ hw_sum
    have harg : w₁ * (a₁ / b₁) + w₂ * (a₂ / b₂) =
        ((1 - α) * a₁ + α * a₂) / ((1 - α) * b₁ + α * b₂) := by
      dsimp only [w₁, w₂]; field_simp [hb1p.ne', hb₂.ne', hB_pos.ne']
    simp only [smul_eq_mul, harg] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv hB_pos.le
    rw [← h1 _ _ (by nlinarith) hB_pos] at hmul
    have hrhs : ((1 - α) * b₁ + α * b₂) *
        (w₁ * (a₁ / b₁ * Real.log (a₁ / b₁)) + w₂ * (a₂ / b₂ * Real.log (a₂ / b₂))) =
        (1 - α) * (a₁ * Real.log (a₁ / b₁)) + α * (a₂ * Real.log (a₂ / b₂)) := by
      dsimp only [w₁, w₂]; field_simp [hb1p.ne', hb₂.ne', hB_pos.ne']
    linarith

private lemma maskScoreEntropyLoss_mix_le (S : ℕ) [NeZero S]
    {q0 q1 : (Fin d → Fin S) → ℝ} (hq0_nn : ∀ x0, 0 ≤ q0 x0) (hq1_pos : ∀ x0, 0 < q1 x0)
    {ℓ α : ℝ} (hℓ : 0 < ℓ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_pos : ∀ i xM c, 0 < p0Hat i xM c) :
    maskScoreEntropyLoss S (fun x0 ↦ (1 - α) * q0 x0 + α * q1 x0) ℓ p0Hat ≤
      (1 - α) * maskScoreEntropyLoss S q0 ℓ p0Hat + α * maskScoreEntropyLoss S q1 ℓ p0Hat := by
  rw [maskScoreEntropyLoss_def, maskScoreEntropyLoss_def, maskScoreEntropyLoss_def]
  have hlin : (1 - α) * (Real.exp (-ℓ) * ∑ i : Fin d, ∑ zM, ∑ c,
        twoTimeLooJoint (optLiftDist q0) (fun _ ↦ 1) (fun _ ↦ optMaskTransition S ℓ) i zM (some c) *
          Real.log (twoTimeLooJoint (optLiftDist q0) (fun _ ↦ 1) (fun _ ↦ optMaskTransition S ℓ)
            i zM (some c) /
            (looMarginal (forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S ℓ)) i zM *
              p0Hat i (optEmb ∘ zM) c))) +
      α * (Real.exp (-ℓ) * ∑ i : Fin d, ∑ zM, ∑ c,
        twoTimeLooJoint (optLiftDist q1) (fun _ ↦ 1) (fun _ ↦ optMaskTransition S ℓ) i zM (some c) *
          Real.log (twoTimeLooJoint (optLiftDist q1) (fun _ ↦ 1) (fun _ ↦ optMaskTransition S ℓ)
            i zM (some c) /
            (looMarginal (forwardMarginal (optLiftDist q1) (fun _ ↦ optMaskTransition S ℓ)) i zM *
              p0Hat i (optEmb ∘ zM) c))) =
      Real.exp (-ℓ) * ∑ i : Fin d, ∑ zM, ∑ c,
        ((1 - α) * (twoTimeLooJoint (optLiftDist q0) (fun _ ↦ 1) (fun _ ↦ optMaskTransition S ℓ)
            i zM (some c) *
            Real.log (twoTimeLooJoint (optLiftDist q0) (fun _ ↦ 1) (fun _ ↦ optMaskTransition S ℓ)
              i zM (some c) /
              (looMarginal (forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S ℓ)) i zM *
                p0Hat i (optEmb ∘ zM) c))) +
          α * (twoTimeLooJoint (optLiftDist q1) (fun _ ↦ 1) (fun _ ↦ optMaskTransition S ℓ)
            i zM (some c) *
            Real.log (twoTimeLooJoint (optLiftDist q1) (fun _ ↦ 1) (fun _ ↦ optMaskTransition S ℓ)
              i zM (some c) /
              (looMarginal (forwardMarginal (optLiftDist q1) (fun _ ↦ optMaskTransition S ℓ)) i zM *
                p0Hat i (optEmb ∘ zM) c)))) := by
    simp_rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun zM _ ↦ sum_congr rfl fun c _ ↦ by ring
  rw [hlin]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ sum_le_sum fun zM _ ↦
    sum_le_sum fun c _ ↦ ?_) (Real.exp_pos (-ℓ)).le
  dsimp only
  have hopt_lin : ∀ z, optLiftDist (fun x0 ↦ (1 - α) * q0 x0 + α * q1 x0) z =
      (1 - α) * optLiftDist q0 z + α * optLiftDist q1 z := fun z ↦ by
    simp_rw [optLiftDist_def, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x0 _ ↦ by split_ifs <;> ring
  have hJ_lin : twoTimeLooJoint (optLiftDist (fun x0 ↦ (1 - α) * q0 x0 + α * q1 x0))
        (fun _ ↦ 1) (fun _ ↦ optMaskTransition S ℓ) i zM (some c) =
      (1 - α) * twoTimeLooJoint (optLiftDist q0) (fun _ ↦ 1) (fun _ ↦ optMaskTransition S ℓ)
        i zM (some c) +
      α * twoTimeLooJoint (optLiftDist q1) (fun _ ↦ 1) (fun _ ↦ optMaskTransition S ℓ)
        i zM (some c) := by
    simp_rw [twoTimeLooJoint_def, hopt_lin, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x0 _ ↦ by ring
  have hM_lin : looMarginal (forwardMarginal (optLiftDist (fun x0 ↦ (1 - α) * q0 x0 + α * q1 x0))
        (fun _ ↦ optMaskTransition S ℓ)) i zM =
      (1 - α) * looMarginal (forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S ℓ))
        i zM +
      α * looMarginal (forwardMarginal (optLiftDist q1) (fun _ ↦ optMaskTransition S ℓ)) i zM := by
    simp_rw [looMarginal_def, forwardMarginal_def, hopt_lin, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun b _ ↦ sum_congr rfl fun x0 _ ↦ by ring
  have hJ_nn : ∀ {r : (Fin d → Fin S) → ℝ}, (∀ x0, 0 ≤ r x0) →
      0 ≤ twoTimeLooJoint (optLiftDist r) (fun _ ↦ 1) (fun _ ↦ optMaskTransition S ℓ)
        i zM (some c) := fun hr ↦ by
    rw [twoTimeLooJoint_def]
    refine sum_nonneg fun x0 _ ↦ mul_nonneg (mul_nonneg ?_ ?_) (prod_nonneg fun j _ ↦ ?_)
    · rw [optLiftDist_def]; exact sum_nonneg fun y0 _ ↦ by split_ifs <;> [exact hr y0; exact le_rfl]
    · simp only [Matrix.one_apply]; split_ifs <;> norm_num
    · rw [Matrix.one_mul]; exact optMaskTransition_nonneg S hℓ.le _ _
  have hM0_nn : 0 ≤ looMarginal (forwardMarginal (optLiftDist q0)
      (fun _ ↦ optMaskTransition S ℓ)) i zM := by
    rw [looMarginal_def]
    refine sum_nonneg fun b _ ↦ ?_
    rw [forwardMarginal_optLiftDist]
    exact sum_nonneg fun x0 _ ↦ mul_nonneg (hq0_nn x0)
      (prod_nonneg fun k _ ↦ optMaskTransition_nonneg S hℓ.le _ _)
  have hM1_pos : 0 < looMarginal (forwardMarginal (optLiftDist q1)
      (fun _ ↦ optMaskTransition S ℓ)) i zM := by
    have hle := le_looMarginal (fun z ↦ (optMask_marginal_pos S hq1_pos hℓ z).le)
      (insertCoord i zM none) i
    rw [eraseCoord_insertCoord] at hle
    exact lt_of_lt_of_le (optMask_marginal_pos S hq1_pos hℓ (insertCoord i zM none)) hle
  have hJ_le_M : twoTimeLooJoint (optLiftDist q0) (fun _ ↦ 1) (fun _ ↦ optMaskTransition S ℓ)
      i zM (some c) ≤ looMarginal (forwardMarginal (optLiftDist q0)
      (fun _ ↦ optMaskTransition S ℓ)) i zM := by
    have hsum_eq : ∑ a : Option (Fin S),
        twoTimeLooJoint (optLiftDist q0) (fun _ ↦ 1) (fun _ ↦ optMaskTransition S ℓ) i zM a =
        looMarginal (forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S ℓ)) i zM := by
      have h := sum_twoTimeLooJoint (optLiftDist q0) (Pt := fun _ ↦ 1)
        (PΔ := fun _ ↦ optMaskTransition S ℓ) i (fun _ ↦ by simp [Matrix.one_apply])
        (sum_optMaskTransition_row S ℓ) zM
      have hm1 : (fun _ : Fin d ↦ (1 : Matrix (Option (Fin S)) _ ℝ) * optMaskTransition S ℓ) =
          fun _ ↦ optMaskTransition S ℓ := funext fun _ ↦ Matrix.one_mul _
      rwa [hm1] at h
    rw [← hsum_eq]
    refine single_le_sum (f := fun a ↦ twoTimeLooJoint (optLiftDist q0) (fun _ ↦ 1)
        (fun _ ↦ optMaskTransition S ℓ) i zM a) (fun a _ ↦ ?_) (mem_univ (some c))
    rw [twoTimeLooJoint_def]
    refine sum_nonneg fun x0 _ ↦ mul_nonneg (mul_nonneg ?_ ?_) (prod_nonneg fun j _ ↦ ?_)
    · rw [optLiftDist_def]
      exact sum_nonneg fun y0 _ ↦ by split_ifs <;> [exact hq0_nn y0; exact le_rfl]
    · simp only [Matrix.one_apply]; split_ifs <;> norm_num
    · rw [Matrix.one_mul]; exact optMaskTransition_nonneg S hℓ.le _ _
  have habs : looMarginal (forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S ℓ)) i zM *
      p0Hat i (optEmb ∘ zM) c = 0 →
      twoTimeLooJoint (optLiftDist q0) (fun _ ↦ 1) (fun _ ↦ optMaskTransition S ℓ)
        i zM (some c) = 0 := by
    intro h0
    have hM0 : looMarginal (forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S ℓ))
        i zM = 0 := (mul_eq_zero.mp h0).resolve_right (hp0Hat_pos i _ c).ne'
    linarith [hJ_nn hq0_nn]
  rw [hJ_lin, hM_lin]
  have hB : ((1 - α) * looMarginal (forwardMarginal (optLiftDist q0)
          (fun _ ↦ optMaskTransition S ℓ)) i zM +
        α * looMarginal (forwardMarginal (optLiftDist q1) (fun _ ↦ optMaskTransition S ℓ)) i zM) *
      p0Hat i (optEmb ∘ zM) c =
      (1 - α) * (looMarginal (forwardMarginal (optLiftDist q0)
          (fun _ ↦ optMaskTransition S ℓ)) i zM * p0Hat i (optEmb ∘ zM) c) +
      α * (looMarginal (forwardMarginal (optLiftDist q1)
          (fun _ ↦ optMaskTransition S ℓ)) i zM * p0Hat i (optEmb ∘ zM) c) := by ring
  rw [hB]
  exact perspective_mul_log_div_convex hα0 hα1 (hJ_nn hq0_nn) (hJ_nn fun x0 ↦ (hq1_pos x0).le)
    (mul_nonneg hM0_nn (hp0Hat_pos i _ c).le) (mul_pos hM1_pos (hp0Hat_pos i _ c)) habs

private lemma optMaskSampler_pos (S : ℕ)
    {pInitOpt : (Fin d → Option (Fin S)) → ℝ} (hpInit : ∀ z, 0 < pInitOpt z)
    (N : ℕ) (T : ℝ) (t : Fin (N + 1) → ℝ)
    (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ) (hTN : t (Fin.last N) < T)
    (p0Opt : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → Option (Fin S)) → Fin S → ℝ)
    (hp0_pos : ∀ k i zM c, 0 < p0Opt k i zM c) (hp0_sum : ∀ k i zM, ∑ c, p0Opt k i zM c = 1) :
    let μOpt : ℕ → Fin d → (Fin d → Option (Fin S)) → Option (Fin S) → ℝ := fun k ↦
      optMaskSamplerKernel S (T - gridTime t (k + 1)) (T - gridTime t k) (p0Opt k)
    ∀ m ≤ N, ∀ z : Fin d → Option (Fin S), 0 < samplerMultiStepDist pInitOpt μOpt m z := by
  intro μOpt m hm
  induction m with
  | zero => exact hpInit
  | succ k ih =>
    intro z
    have ihk := ih (Nat.le_of_succ_le hm)
    let kFin : Fin N := ⟨k, hm⟩
    have hu_pos : 0 < T - gridTime t (k + 1) := by
      rw [gridTime_succ t kFin]
      have hle : t kFin.succ ≤ t (Fin.last N) :=
        (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.le_last kFin.succ)
      linarith
    have hℓ_pos : 0 < T - gridTime t k := by
      rw [gridTime_castSucc t kFin]
      have h1 : gridTime t (k + 1) = t kFin.succ := gridTime_succ t kFin
      linarith [ht_mono kFin]
    have huℓ : 0 ≤ (T - gridTime t k) - (T - gridTime t (k + 1)) := by
      rw [gridTime_castSucc t kFin, gridTime_succ t kFin]; linarith [ht_mono kFin]
    rw [samplerMultiStepDist_succ, samplerStepDist_def]
    have hterm_pos : 0 < samplerMultiStepDist pInitOpt μOpt k z *
        samplerParallelKernel (μOpt k) z z := by
      refine mul_pos (ihk z) ?_
      rw [samplerParallelKernel_apply]
      refine prod_pos fun i _ ↦ ?_
      dsimp only [μOpt]
      rw [optMaskSamplerKernel_apply, coordBayesKernel_apply]
      refine div_pos (mul_pos ?_
        (sum_optTokenLift_mul_transition_pos S hu_pos (hp0_pos k i _) (hp0_sum k i _) (z i)))
        (sum_optTokenLift_mul_transition_pos S hℓ_pos (hp0_pos k i _) (hp0_sum k i _) (z i))
      cases hz : z i with
      | some c => rw [optMaskTransition_some_some]; simp [Real.exp_pos]
      | none => rw [optMaskTransition_none_none]; norm_num
    refine lt_of_lt_of_le hterm_pos (single_le_sum (f := fun zEll ↦
      samplerMultiStepDist pInitOpt μOpt k zEll * samplerParallelKernel (μOpt k) zEll z)
      (fun zEll _ ↦ mul_nonneg (ihk zEll).le ?_) (mem_univ z))
    rw [samplerParallelKernel_apply]
    refine prod_nonneg fun i _ ↦ ?_
    dsimp only [μOpt]
    rw [optMaskSamplerKernel_apply, coordBayesKernel_apply]
    exact div_nonneg (mul_nonneg (optMaskTransition_nonneg S huℓ _ _)
      (sum_optTokenLift_mul_transition_pos S hu_pos (hp0_pos k i _) (hp0_sum k i _) (z i)).le)
      (sum_optTokenLift_mul_transition_pos S hℓ_pos (hp0_pos k i _) (hp0_sum k i _) (zEll i)).le

private noncomputable def alphaSeq (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹

private noncomputable def qMixSeq {d S : ℕ} (q0 : (Fin d → Fin S) → ℝ)
    (n : ℕ) (x0 : Fin d → Fin S) : ℝ :=
  (1 - alphaSeq n) * q0 x0 + alphaSeq n * uniformNoiseDist d S x0

private lemma alphaSeq_tendsto : Tendsto alphaSeq atTop (𝓝 (0 : ℝ)) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma alphaSeq_mem (n : ℕ) : 0 < alphaSeq n ∧ alphaSeq n < 1 := by
  have hge : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

private lemma qMixSeq_pos (d S : ℕ) [NeZero S] {q0 : (Fin d → Fin S) → ℝ}
    (hq0_nn : ∀ x0, 0 ≤ q0 x0) (n : ℕ) (x0 : Fin d → Fin S) :
    0 < qMixSeq q0 n x0 := by
  have ⟨hα0, hα1⟩ := alphaSeq_mem n
  have hu := uniformNoiseDist_pos d S x0
  have h1 : 0 ≤ (1 - alphaSeq n) * q0 x0 := mul_nonneg (by linarith) (hq0_nn x0)
  dsimp only [qMixSeq]
  linarith [mul_pos hα0 hu]

private lemma qMixSeq_sum (d S : ℕ) [NeZero S] {q0 : (Fin d → Fin S) → ℝ}
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1) (n : ℕ) :
    ∑ x0 : Fin d → Fin S, qMixSeq q0 n x0 = 1 := by
  simp_rw [qMixSeq, sum_add_distrib, ← mul_sum, hq0_sum, sum_uniformNoiseDist]; ring

private lemma qMixSeq_tendsto {d S : ℕ} (q0 : (Fin d → Fin S) → ℝ) (x0 : Fin d → Fin S) :
    Tendsto (fun n ↦ qMixSeq q0 n x0) atTop (𝓝 (q0 x0)) := by
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub alphaSeq_tendsto).mul_const (q0 x0)).add
    (alphaSeq_tendsto.mul_const (uniformNoiseDist d S x0))
  simpa only [qMixSeq, sub_zero, one_mul, zero_mul, add_zero] using h

private lemma tendsto_effectiveTotalCorrelation_mix (S : ℕ) [NeZero S]
    {q0 : (Fin d → Fin S) → ℝ} (hq0_nn : ∀ x0, 0 ≤ q0 x0) (hq0_sum : ∑ x0, q0 x0 = 1) :
    Tendsto (fun n ↦ effectiveTotalCorrelation S (qMixSeq q0 n)) atTop
      (𝓝 (effectiveTotalCorrelation S q0)) := by
  have hqMix_nn : ∀ n x0, 0 ≤ qMixSeq q0 n x0 := fun n x0 ↦ (qMixSeq_pos d S hq0_nn n x0).le
  have hqMix_sum : ∀ n, ∑ x0, qMixSeq q0 n x0 = 1 := fun n ↦ qMixSeq_sum d S hq0_sum n
  rw [← integral_dualTotalCorrelation_mask_eq_effectiveTotalCorrelation_nonneg S hq0_nn hq0_sum]
  have heq : (fun n ↦ effectiveTotalCorrelation S (qMixSeq q0 n)) = fun n ↦
      ∫ t in Set.Ioc (0 : ℝ) 1, dualTotalCorrelation
        (forwardMarginal (remaskLiftDist (qMixSeq q0 n)) (fun _ ↦ remaskTransition S 1 t)) := by
    ext n
    rw [← integral_dualTotalCorrelation_mask_eq_effectiveTotalCorrelation_nonneg S
      (hqMix_nn n) (hqMix_sum n), intervalIntegral.integral_of_le zero_le_one]
  rw [heq, intervalIntegral.integral_of_le zero_le_one]
  have hp_cont : ∀ (q : (Fin d → Fin S) → ℝ) (x : Fin d → RemaskState S),
      Continuous (fun t ↦ forwardMarginal (remaskLiftDist q) (fun _ ↦ remaskTransition S 1 t) x) :=
    fun q x ↦ by
      have htr : ∀ (c : Fin S) (b : RemaskState S),
          Continuous (fun t ↦ remaskTransition S 1 t (.token c) b) := fun c b ↦
        continuous_iff_continuousAt.mpr fun t ↦
          (hasDerivAt_remaskTransition S le_rfl t (.token c) b).continuousAt
      have hfun : (fun t ↦ forwardMarginal (remaskLiftDist q)
            (fun _ ↦ remaskTransition S 1 t) x) =
          fun t ↦ ∑ x0 : Fin d → Fin S,
            q x0 * ∏ k : Fin d, remaskTransition S 1 t (.token (x0 k)) (x k) :=
        funext fun t ↦ forwardMarginal_remaskLiftDist q _ x
      rw [hfun]; fun_prop
  have hdtc_cont : ∀ q : (Fin d → Fin S) → ℝ, Continuous (fun t ↦ dualTotalCorrelation
      (forwardMarginal (remaskLiftDist q) (fun _ ↦ remaskTransition S 1 t))) := fun q ↦ by
    have hH : Continuous (fun t ↦ shannonEntropy
        (forwardMarginal (remaskLiftDist q) (fun _ ↦ remaskTransition S 1 t))) := by
      have hfun : (fun t ↦ shannonEntropy
          (forwardMarginal (remaskLiftDist q) (fun _ ↦ remaskTransition S 1 t))) =
          fun t ↦ -∑ x : Fin d → RemaskState S, (fun y : ℝ ↦ y * Real.log y)
            (forwardMarginal (remaskLiftDist q) (fun _ ↦ remaskTransition S 1 t) x) :=
        funext fun t ↦ shannonEntropy_def _
      rw [hfun]
      have ht : ∀ x, Continuous (fun t ↦ (fun y : ℝ ↦ y * Real.log y)
          (forwardMarginal (remaskLiftDist q) (fun _ ↦ remaskTransition S 1 t) x)) :=
        fun x ↦ Real.continuous_mul_log.comp (hp_cont q x)
      fun_prop
    have hloo : ∀ i : Fin d, Continuous (fun t ↦ looEntropy
        (forwardMarginal (remaskLiftDist q) (fun _ ↦ remaskTransition S 1 t)) i) := fun i ↦ by
      have hm : ∀ xM, Continuous (fun t ↦ looMarginal
          (forwardMarginal (remaskLiftDist q) (fun _ ↦ remaskTransition S 1 t)) i xM) :=
        fun xM ↦ by
          have h : (fun t ↦ looMarginal
              (forwardMarginal (remaskLiftDist q) (fun _ ↦ remaskTransition S 1 t)) i xM) =
              fun t ↦ ∑ b : RemaskState S,
                forwardMarginal (remaskLiftDist q) (fun _ ↦ remaskTransition S 1 t)
                  (insertCoord i xM b) := funext fun t ↦ looMarginal_def _ i xM
          rw [h]; fun_prop
      have hfun : (fun t ↦ looEntropy
          (forwardMarginal (remaskLiftDist q) (fun _ ↦ remaskTransition S 1 t)) i) =
          fun t ↦ -∑ xM : {j : Fin d // j ≠ i} → RemaskState S, (fun y : ℝ ↦ y * Real.log y)
            (looMarginal
              (forwardMarginal (remaskLiftDist q) (fun _ ↦ remaskTransition S 1 t)) i xM) :=
        funext fun t ↦ by rw [looEntropy_def, shannonEntropy_def]
      rw [hfun]
      have ht : ∀ xM, Continuous (fun t ↦ (fun y : ℝ ↦ y * Real.log y)
          (looMarginal (forwardMarginal (remaskLiftDist q) (fun _ ↦ remaskTransition S 1 t))
            i xM)) := fun xM ↦ Real.continuous_mul_log.comp (hm xM)
      fun_prop
    have hfun : (fun t ↦ dualTotalCorrelation
        (forwardMarginal (remaskLiftDist q) (fun _ ↦ remaskTransition S 1 t))) =
        fun t ↦ shannonEntropy
            (forwardMarginal (remaskLiftDist q) (fun _ ↦ remaskTransition S 1 t)) -
          ∑ i : Fin d, (shannonEntropy
            (forwardMarginal (remaskLiftDist q) (fun _ ↦ remaskTransition S 1 t)) -
            looEntropy (forwardMarginal (remaskLiftDist q) (fun _ ↦ remaskTransition S 1 t)) i) :=
      funext fun t ↦ by simp only [dualTotalCorrelation_def, condCoordEntropy_def]
    rw [hfun]; fun_prop
  refine tendsto_integral_of_dominated_convergence
    (fun _ : ℝ ↦ (d : ℝ) * Real.log (S + 2 : ℝ))
    (fun n ↦ (hdtc_cont (qMixSeq q0 n)).aestronglyMeasurable)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (fun n ↦ (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t _ ↦ ?_)
  · have hp_nn : ∀ x, 0 ≤ forwardMarginal (remaskLiftDist (qMixSeq q0 n))
        (fun _ ↦ remaskTransition S 1 t) x :=
      forwardMarginal_nonneg (remaskLiftDist_nonneg (hqMix_nn n))
        (fun _ a b ↦ remaskTransition_nonneg_of_pos S zero_le_one le_rfl ht.1.le a b)
    have hp_sum : ∑ x, forwardMarginal (remaskLiftDist (qMixSeq q0 n))
        (fun _ ↦ remaskTransition S 1 t) x = 1 :=
      sum_forwardMarginal ((sum_remaskLiftDist (qMixSeq q0 n)).trans (hqMix_sum n))
        (fun _ ↦ sum_remaskTransition_row S 1 t)
    rw [Real.norm_of_nonneg (dualTotalCorrelation_nonneg hp_nn hp_sum)]
    have hdtc_le_H : dualTotalCorrelation (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
        (fun _ ↦ remaskTransition S 1 t)) ≤
        shannonEntropy (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
          (fun _ ↦ remaskTransition S 1 t)) := by
      rw [dualTotalCorrelation_def]
      have hcc_nn : 0 ≤ ∑ i : Fin d, condCoordEntropy
          (forwardMarginal (remaskLiftDist (qMixSeq q0 n)) (fun _ ↦ remaskTransition S 1 t)) i :=
        sum_nonneg fun i _ ↦ condCoordEntropy_nonneg hp_nn i
      linarith
    have hH_le : shannonEntropy (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
        (fun _ ↦ remaskTransition S 1 t)) ≤ (d : ℝ) * Real.log (S + 2 : ℝ) := by
      have hcard : (Fintype.card (Fin d → RemaskState S) : ℝ) = (S + 2 : ℝ) ^ d := by
        rw [Fintype.card_fun, card_remaskState, Fintype.card_fin]; push_cast; rfl
      have hcard_pos : (0 : ℝ) < (S + 2 : ℝ) ^ d := by positivity
      have hkl := discreteKLDiv_nonneg hp_nn
        (fun _ : Fin d → RemaskState S ↦ (inv_nonneg.mpr hcard_pos.le))
        hp_sum
        (by
          rw [sum_const, card_univ, nsmul_eq_mul, hcard, mul_inv_cancel₀ hcard_pos.ne'])
        (fun _ h0 ↦ absurd h0 (inv_ne_zero hcard_pos.ne'))
      rw [discreteKLDiv_eq_sum] at hkl
      have heq_kl : ∑ x : Fin d → RemaskState S,
            forwardMarginal (remaskLiftDist (qMixSeq q0 n)) (fun _ ↦ remaskTransition S 1 t) x *
              Real.log (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
                (fun _ ↦ remaskTransition S 1 t) x /
                ((S + 2 : ℝ) ^ d)⁻¹) =
          -shannonEntropy (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
              (fun _ ↦ remaskTransition S 1 t)) +
            (d : ℝ) * Real.log (S + 2 : ℝ) := by
        rw [shannonEntropy_def, neg_neg]
        have h1 : ∀ x : Fin d → RemaskState S,
            forwardMarginal (remaskLiftDist (qMixSeq q0 n)) (fun _ ↦ remaskTransition S 1 t) x *
              Real.log (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
                (fun _ ↦ remaskTransition S 1 t) x /
                ((S + 2 : ℝ) ^ d)⁻¹) =
            forwardMarginal (remaskLiftDist (qMixSeq q0 n)) (fun _ ↦ remaskTransition S 1 t) x *
              Real.log (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
                (fun _ ↦ remaskTransition S 1 t) x) +
            forwardMarginal (remaskLiftDist (qMixSeq q0 n)) (fun _ ↦ remaskTransition S 1 t) x *
              ((d : ℝ) * Real.log (S + 2 : ℝ)) := fun x ↦ by
          by_cases hx : forwardMarginal (remaskLiftDist (qMixSeq q0 n))
              (fun _ ↦ remaskTransition S 1 t) x = 0
          · simp [hx]
          · rw [div_inv_eq_mul, Real.log_mul hx hcard_pos.ne', Real.log_pow]; ring
        simp_rw [h1, sum_add_distrib, ← sum_mul, hp_sum, one_mul]
      linarith
    exact hdtc_le_H.trans hH_le
  · have hlim_p : ∀ x : Fin d → RemaskState S,
        Tendsto (fun n ↦ forwardMarginal (remaskLiftDist (qMixSeq q0 n))
          (fun _ ↦ remaskTransition S 1 t) x) atTop
          (𝓝 (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t) x)) := by
      intro x
      simp_rw [forwardMarginal_remaskLiftDist]
      exact tendsto_sum_finset _ fun x0 _ ↦ (qMixSeq_tendsto q0 x0).mul_const _
    have hlim_H : Tendsto (fun n ↦ shannonEntropy (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
        (fun _ ↦ remaskTransition S 1 t))) atTop
        (𝓝 (shannonEntropy (forwardMarginal (remaskLiftDist q0)
          (fun _ ↦ remaskTransition S 1 t)))) := by
      simp_rw [shannonEntropy_def]
      exact (tendsto_sum_finset _ fun x _ ↦
        (Real.continuous_mul_log.tendsto _).comp (hlim_p x)).neg
    have hlim_loo : ∀ i : Fin d, Tendsto (fun n ↦ looEntropy
        (forwardMarginal (remaskLiftDist (qMixSeq q0 n)) (fun _ ↦ remaskTransition S 1 t)) i) atTop
        (𝓝 (looEntropy (forwardMarginal (remaskLiftDist q0)
          (fun _ ↦ remaskTransition S 1 t)) i)) := fun i ↦ by
      simp_rw [looEntropy_def, shannonEntropy_def, looMarginal_def]
      exact (tendsto_sum_finset _ fun xM _ ↦ (Real.continuous_mul_log.tendsto _).comp
        (tendsto_sum_finset _ fun b _ ↦ hlim_p (insertCoord i xM b))).neg
    simp_rw [dualTotalCorrelation_def, condCoordEntropy_def]
    exact hlim_H.sub (tendsto_sum_finset _ fun i _ ↦ hlim_H.sub (hlim_loo i))

/-- **Appendix D / Theorem 1 effective total correlation bound at $p_M = 1$
(arbitrary $q_0 \ge 0$)**: for any probability distribution $q_0 \ge 0$ with $\sum q_0 = 1$
(including zero-probability states such as `repetitionCodeDist d`),
$$\mathrm{KL}(q_{T - t_N} \,\|\, p_{t_N}) \le e^{-T} d \log S +
  2\varepsilon_{\mathrm{score}} + 2\kappa\,\mathcal{D}(q_0).$$ -/
theorem thm_main_mask_etc_of_nonneg (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    (N : ℕ) (T κ escore : ℝ) (t : Fin (N + 1) → ℝ)
    (ht0 : t 0 = 0) (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (hTN : t (Fin.last N) < T) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hstep : ∀ k : Fin N, t k.succ - t k.castSucc ≤ κ * min 1 (T - t k.succ))
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_pos : ∀ k i xMinus c, 0 < p0Hat k i xMinus c)
    (hp0Hat_sum : ∀ k i xMinus, ∑ c : Fin S, p0Hat k i xMinus c = 1)
    (hse : ∑ k : Fin N, (t k.succ - t k.castSucc) *
      maskScoreEntropyLoss S q0 (T - t k.castSucc) (p0Hat k) ≤ escore) :
    let q := fun r ↦ forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 r)
    let μ : ℕ → Fin d → (Fin d → RemaskState S) → RemaskState S → ℝ := fun k ↦
      remaskSamplerKernel S 1 (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
    discreteKLDiv (q (T - t (Fin.last N)))
        (samplerMultiStepDist (remaskNoiseDist d S 1 T) μ N) ≤
      Real.exp (-T) * (d : ℝ) * Real.log (S : ℝ) + 2 * escore +
        2 * κ * effectiveTotalCorrelation S q0 := by
  intro q μ
  have hT_pos : 0 < T := by
    have h0_le : t 0 ≤ t (Fin.last N) :=
      (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.zero_le (Fin.last N))
    linarith
  let C_unif : ℝ := ∑ k : Fin N, (t k.succ - t k.castSucc) *
    maskScoreEntropyLoss S (uniformNoiseDist d S) (T - t k.castSucc) (p0Hat k)
  let eMix : ℕ → ℝ := fun n ↦ (1 - alphaSeq n) * escore + alphaSeq n * C_unif
  have hbound : ∀ n : ℕ,
      discreteKLDiv (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
          (fun _ ↦ remaskTransition S 1 (T - t (Fin.last N))))
        (samplerMultiStepDist (remaskNoiseDist d S 1 T) μ N) ≤
      Real.exp (-T) * (d : ℝ) * Real.log (S : ℝ) + 2 * eMix n +
        2 * κ * effectiveTotalCorrelation S (qMixSeq q0 n) := by
    intro n
    have ⟨hα0, hα1⟩ := alphaSeq_mem n
    have hqMix_pos : ∀ x0, 0 < qMixSeq q0 n x0 := fun x0 ↦ qMixSeq_pos d S hq0_nn n x0
    have hqMix_sum : ∑ x0, qMixSeq q0 n x0 = 1 := qMixSeq_sum d S hq0_sum n
    have hse_n : ∑ k : Fin N, (t k.succ - t k.castSucc) *
        scoreEntropyLoss (productRateMatrix d (remaskQtok S 1))
          (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
            (fun _ ↦ remaskTransition S 1 (T - t k.castSucc)))
          (estScore (fun i xM ↦
            estTimeCondProb (remaskTokenLift (p0Hat k i xM))
              (remaskNu S 1 (T - t k.castSucc)) (T - t k.castSucc)))
          (concreteScore (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
            (fun _ ↦ remaskTransition S 1 (T - t k.castSucc)))) ≤ eMix n := by
      have hstep_le : ∀ k : Fin N,
          scoreEntropyLoss (productRateMatrix d (remaskQtok S 1))
            (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
              (fun _ ↦ remaskTransition S 1 (T - t k.castSucc)))
            (estScore (fun i xM ↦
              estTimeCondProb (remaskTokenLift (p0Hat k i xM))
                (remaskNu S 1 (T - t k.castSucc)) (T - t k.castSucc)))
            (concreteScore (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
              (fun _ ↦ remaskTransition S 1 (T - t k.castSucc)))) ≤
          (1 - alphaSeq n) * maskScoreEntropyLoss S q0 (T - t k.castSucc) (p0Hat k) +
            alphaSeq n *
              maskScoreEntropyLoss S (uniformNoiseDist d S) (T - t k.castSucc) (p0Hat k) := by
        intro k
        have hℓ_pos : 0 < T - t k.castSucc := by
          have hle : t k.castSucc ≤ t (Fin.last N) :=
            (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.le_last k.castSucc)
          linarith
        rw [← maskScoreEntropyLoss_eq_scoreEntropyLoss_of_pos S (qMixSeq q0 n) hqMix_pos hℓ_pos
          (p0Hat k) (hp0Hat_pos k) (hp0Hat_sum k)]
        exact maskScoreEntropyLoss_mix_le S hq0_nn (uniformNoiseDist_pos d S) hℓ_pos hα0.le hα1.le
          (p0Hat k) (hp0Hat_pos k)
      calc ∑ k : Fin N, (t k.succ - t k.castSucc) * scoreEntropyLoss _ _ _ _
          ≤ ∑ k : Fin N, (t k.succ - t k.castSucc) *
              ((1 - alphaSeq n) * maskScoreEntropyLoss S q0 (T - t k.castSucc) (p0Hat k) +
                alphaSeq n *
                  maskScoreEntropyLoss S (uniformNoiseDist d S) (T - t k.castSucc) (p0Hat k)) :=
            sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hstep_le k) (sub_nonneg.mpr (ht_mono k))
        _ = (1 - alphaSeq n) * (∑ k : Fin N, (t k.succ - t k.castSucc) *
              maskScoreEntropyLoss S q0 (T - t k.castSucc) (p0Hat k)) +
            alphaSeq n * C_unif := by
            dsimp only [C_unif]
            simp_rw [mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun k _ ↦ by ring
        _ ≤ eMix n := by
            dsimp only [eMix]
            linarith [mul_le_mul_of_nonneg_left hse (show 0 ≤ 1 - alphaSeq n by linarith)]
    exact thm_main_mask_etc_of_pos S (qMixSeq q0 n) hqMix_pos hqMix_sum N T κ (eMix n) t ht0 ht_mono
      hTN hκ0 hκ1 hstep p0Hat hp0Hat_pos hp0Hat_sum hse_n
  have hlhs_lim : Tendsto (fun n ↦ discreteKLDiv (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
        (fun _ ↦ remaskTransition S 1 (T - t (Fin.last N))))
      (samplerMultiStepDist (remaskNoiseDist d S 1 T) μ N)) atTop
      (𝓝 (discreteKLDiv (q (T - t (Fin.last N)))
        (samplerMultiStepDist (remaskNoiseDist d S 1 T) μ N))) := by
    have hrem0 : ∀ x, (∃ i, x i = .remask) → remaskNoiseDist d S 1 T x = 0 := fun x ⟨i, hi⟩ ↦ by
      rw [remaskNoiseDist_apply]
      refine prod_eq_zero (mem_univ i) ?_
      rw [hi, remaskNoiseCoord_apply, remaskTokenLift_remask,
        (remaskNu_of_pM_eq_one S hT_pos.ne').2.1]
      ring
    have hpInit_pos : ∀ z : Fin d → Option (Fin S), 0 < remaskNoiseDist d S 1 T (optEmb ∘ z) := by
      intro z; rw [remaskNoiseDist_apply]; refine prod_pos fun i _ ↦ ?_
      rw [Function.comp_apply, remaskNoiseCoord_apply]
      cases hz : z i with
      | some c =>
        rw [optEmb_some, remaskTokenLift_token, (remaskNu_of_pM_eq_one S hT_pos.ne').1 c]
        have hS : (0 : ℝ) < (S : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos S))
        linarith [mul_pos hS (Real.exp_pos (-T))]
      | none =>
        rw [optEmb_none, remaskTokenLift_mask, (remaskNu_of_pM_eq_one S hT_pos.ne').2.2]
        linarith [sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith : -T < 0))]
    have hsam_pos : ∀ z : Fin d → Option (Fin S),
        0 < samplerMultiStepDist (remaskNoiseDist d S 1 T) μ N (optEmb ∘ z) := fun z ↦ by
      rw [(samplerMultiStepDist_remask_one_eq_opt S (remaskNoiseDist d S 1 T)
        hrem0 N T t ht_mono hTN p0Hat hp0Hat_sum N le_rfl).2 z]
      exact optMaskSampler_pos S hpInit_pos N T t ht_mono hTN
        (fun k i zM ↦ p0Hat k i (optEmb ∘ zM)) (fun k i zM c ↦ hp0Hat_pos k i _ c)
        (fun k i zM ↦ hp0Hat_sum k i _) N le_rfl z
    have hrew : ∀ r : (Fin d → Fin S) → ℝ,
        discreteKLDiv (forwardMarginal (remaskLiftDist r)
            (fun _ ↦ remaskTransition S 1 (T - t (Fin.last N))))
          (samplerMultiStepDist (remaskNoiseDist d S 1 T) μ N) =
        ∑ z : Fin d → Option (Fin S),
          (forwardMarginal (optLiftDist r) (fun _ ↦ optMaskTransition S (T - t (Fin.last N))) z *
            Real.log (forwardMarginal (optLiftDist r)
              (fun _ ↦ optMaskTransition S (T - t (Fin.last N))) z) -
           forwardMarginal (optLiftDist r) (fun _ ↦ optMaskTransition S (T - t (Fin.last N))) z *
            Real.log (samplerMultiStepDist (remaskNoiseDist d S 1 T) μ N (optEmb ∘ z))) := by
      intro r
      have hrem_r : ∀ x, (∃ i, x i = .remask) →
          forwardMarginal (remaskLiftDist r)
            (fun _ ↦ remaskTransition S 1 (T - t (Fin.last N))) x = 0 := fun x ⟨i, hi⟩ ↦
        (mask_marginals_eq_opt S r _).2.1 x fun z hz ↦
          optEmb_ne_remask (z i) ((congrFun hz i).trans hi)
      rw [discreteKLDiv_remask_one_eq_opt S hrem_r, discreteKLDiv_eq_sum]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [(mask_marginals_eq_opt S r _).1 z]
      set a := forwardMarginal (optLiftDist r) (fun _ ↦ optMaskTransition S (T - t (Fin.last N))) z
      by_cases ha : a = 0
      · simp [ha]
      · rw [Real.log_div ha (hsam_pos z).ne']; ring
    dsimp only [q]
    simp_rw [hrew]
    refine tendsto_sum_finset _ fun z _ ↦ ?_
    have hq_lim : Tendsto (fun n ↦ forwardMarginal (optLiftDist (qMixSeq q0 n))
        (fun _ ↦ optMaskTransition S (T - t (Fin.last N))) z) atTop
        (𝓝 (forwardMarginal (optLiftDist q0)
          (fun _ ↦ optMaskTransition S (T - t (Fin.last N))) z)) := by
      simp_rw [forwardMarginal_optLiftDist]
      exact tendsto_sum_finset _ fun x0 _ ↦ (qMixSeq_tendsto q0 x0).mul_const _
    exact ((Real.continuous_mul_log.tendsto _).comp hq_lim).sub (hq_lim.mul_const _)
  have hrhs_lim : Tendsto (fun n ↦ Real.exp (-T) * (d : ℝ) * Real.log (S : ℝ) + 2 * eMix n +
      2 * κ * effectiveTotalCorrelation S (qMixSeq q0 n)) atTop
      (𝓝 (Real.exp (-T) * (d : ℝ) * Real.log (S : ℝ) + 2 * escore +
        2 * κ * effectiveTotalCorrelation S q0)) := by
    have he_lim : Tendsto eMix atTop (𝓝 escore) := by
      have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub alphaSeq_tendsto).mul_const escore).add
        (alphaSeq_tendsto.mul_const C_unif)
      simpa using h
    exact (tendsto_const_nhds.add (he_lim.const_mul 2)).add
      ((tendsto_effectiveTotalCorrelation_mix S hq0_nn hq0_sum).const_mul (2 * κ))
  exact le_of_tendsto_of_tendsto' hlhs_lim hrhs_lim hbound

/-- **Theorem 1 at $p_M = 1$ (arbitrary $q_0 \ge 0$, DTC bound)**:
since $\mathcal{D}(q_0) \le \mathrm{DTC}(q_0)$, the effective-total-correlation bound immediately
implies the DTC bound for arbitrary probability distributions $q_0 \ge 0$ with $\sum q_0 = 1$. -/
theorem thm_main_mask_of_nonneg (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    (N : ℕ) (T κ escore : ℝ) (t : Fin (N + 1) → ℝ)
    (ht0 : t 0 = 0) (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (hTN : t (Fin.last N) < T) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hstep : ∀ k : Fin N, t k.succ - t k.castSucc ≤ κ * min 1 (T - t k.succ))
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_pos : ∀ k i xMinus c, 0 < p0Hat k i xMinus c)
    (hp0Hat_sum : ∀ k i xMinus, ∑ c : Fin S, p0Hat k i xMinus c = 1)
    (hse : ∑ k : Fin N, (t k.succ - t k.castSucc) *
      maskScoreEntropyLoss S q0 (T - t k.castSucc) (p0Hat k) ≤ escore) :
    let q := fun r ↦ forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 r)
    let μ : ℕ → Fin d → (Fin d → RemaskState S) → RemaskState S → ℝ := fun k ↦
      remaskSamplerKernel S 1 (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
    discreteKLDiv (q (T - t (Fin.last N)))
        (samplerMultiStepDist (remaskNoiseDist d S 1 T) μ N) ≤
      Real.exp (-T) * (d : ℝ) * Real.log (S : ℝ) + 2 * escore +
        2 * κ * dualTotalCorrelation q0 := by
  intro q μ
  have h1 := thm_main_mask_etc_of_nonneg S q0 hq0_nn hq0_sum N T κ escore t ht0 ht_mono hTN
    hκ0 hκ1 hstep p0Hat hp0Hat_pos hp0Hat_sum hse
  have hetc_le : effectiveTotalCorrelation S q0 ≤ dualTotalCorrelation q0 := by
    have hbound : ∀ n : ℕ, effectiveTotalCorrelation S (qMixSeq q0 n) ≤
        dualTotalCorrelation (qMixSeq q0 n) := by
      intro n
      have hqMix_pos : ∀ x0, 0 < qMixSeq q0 n x0 := fun x0 ↦ qMixSeq_pos d S hq0_nn n x0
      have hqMix_sum : ∑ x0, qMixSeq q0 n x0 = 1 := qMixSeq_sum d S hq0_sum n
      rw [← integral_dualTotalCorrelation_mask_eq_effectiveTotalCorrelation S hqMix_pos hqMix_sum]
      have hp_cont : ∀ x : Fin d → RemaskState S, Continuous (fun t ↦
          forwardMarginal (remaskLiftDist (qMixSeq q0 n)) (fun _ ↦ remaskTransition S 1 t) x) := by
        intro x
        have htr : ∀ (c : Fin S) (b : RemaskState S),
            Continuous (fun t ↦ remaskTransition S 1 t (.token c) b) := fun c b ↦
          continuous_iff_continuousAt.mpr fun t ↦
            (hasDerivAt_remaskTransition S le_rfl t (.token c) b).continuousAt
        have hfun : (fun t ↦ forwardMarginal (remaskLiftDist (qMixSeq q0 n))
              (fun _ ↦ remaskTransition S 1 t) x) =
            fun t ↦ ∑ x0 : Fin d → Fin S,
              qMixSeq q0 n x0 * ∏ k : Fin d, remaskTransition S 1 t (.token (x0 k)) (x k) :=
          funext fun t ↦ forwardMarginal_remaskLiftDist (qMixSeq q0 n) _ x
        rw [hfun]; fun_prop
      have hdtc_cont : Continuous (fun t ↦ dualTotalCorrelation
          (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
            (fun _ ↦ remaskTransition S 1 t))) := by
        have hH : Continuous (fun t ↦ shannonEntropy
            (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
              (fun _ ↦ remaskTransition S 1 t))) := by
          have hfun : (fun t ↦ shannonEntropy
              (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
                (fun _ ↦ remaskTransition S 1 t))) =
              fun t ↦ -∑ x : Fin d → RemaskState S, (fun y : ℝ ↦ y * Real.log y)
                (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
                  (fun _ ↦ remaskTransition S 1 t) x) :=
            funext fun t ↦ shannonEntropy_def _
          rw [hfun]
          have ht : ∀ x, Continuous (fun t ↦ (fun y : ℝ ↦ y * Real.log y)
              (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
                (fun _ ↦ remaskTransition S 1 t) x)) :=
            fun x ↦ Real.continuous_mul_log.comp (hp_cont x)
          fun_prop
        have hloo : ∀ i : Fin d, Continuous (fun t ↦ looEntropy
            (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
              (fun _ ↦ remaskTransition S 1 t)) i) :=
          fun i ↦ by
            have hm : ∀ xM, Continuous (fun t ↦ looMarginal
                (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
                  (fun _ ↦ remaskTransition S 1 t)) i xM) :=
              fun xM ↦ by
                have h : (fun t ↦ looMarginal (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
                    (fun _ ↦ remaskTransition S 1 t)) i xM) =
                    fun t ↦ ∑ b : RemaskState S,
                      forwardMarginal (remaskLiftDist (qMixSeq q0 n))
                        (fun _ ↦ remaskTransition S 1 t)
                        (insertCoord i xM b) := funext fun t ↦ looMarginal_def _ i xM
                rw [h]; fun_prop
            have hfun : (fun t ↦ looEntropy (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
                (fun _ ↦ remaskTransition S 1 t)) i) =
                fun t ↦ -∑ xM : {j : Fin d // j ≠ i} → RemaskState S, (fun y : ℝ ↦ y * Real.log y)
                  (looMarginal (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
                    (fun _ ↦ remaskTransition S 1 t)) i xM) :=
              funext fun t ↦ by rw [looEntropy_def, shannonEntropy_def]
            rw [hfun]
            have ht : ∀ xM, Continuous (fun t ↦ (fun y : ℝ ↦ y * Real.log y)
                (looMarginal (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
                  (fun _ ↦ remaskTransition S 1 t)) i xM)) :=
              fun xM ↦ Real.continuous_mul_log.comp (hm xM)
            fun_prop
        have hfun : (fun t ↦ dualTotalCorrelation
            (forwardMarginal (remaskLiftDist (qMixSeq q0 n)) (fun _ ↦ remaskTransition S 1 t))) =
            fun t ↦ shannonEntropy (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
                (fun _ ↦ remaskTransition S 1 t)) -
              ∑ i : Fin d, (shannonEntropy (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
                (fun _ ↦ remaskTransition S 1 t)) -
                looEntropy (forwardMarginal (remaskLiftDist (qMixSeq q0 n))
                  (fun _ ↦ remaskTransition S 1 t)) i) :=
          funext fun t ↦ by simp only [dualTotalCorrelation_def, condCoordEntropy_def]
        rw [hfun]; fun_prop
      calc ∫ t in (0 : ℝ)..1, dualTotalCorrelation
              (forwardMarginal (remaskLiftDist (qMixSeq q0 n)) (fun _ ↦ remaskTransition S 1 t))
          ≤ ∫ _t in (0 : ℝ)..1, dualTotalCorrelation (qMixSeq q0 n) := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (hdtc_cont.intervalIntegrable (μ := volume) 0 1)
              (continuous_const.intervalIntegrable (μ := volume) 0 1) fun t ht ↦ ?_
            have hanti := dualTotalCorrelation_mask_antitone_pos S hqMix_pos hqMix_sum le_rfl ht.1
            have h0 : forwardMarginal (remaskLiftDist (qMixSeq q0 n))
                (fun _ ↦ remaskTransition S 1 0) =
                remaskLiftDist (qMixSeq q0 n) := by
              ext x; rw [forwardMarginal_def]
              have htr : ∀ x0, productTransition (fun _ : Fin d ↦ remaskTransition S 1 0) x0 x =
                  if x0 = x then 1 else 0 := fun x0 ↦ by
                rw [productTransition_apply]
                by_cases h : x0 = x
                · subst h; simp only [↓reduceIte]
                  exact prod_eq_one fun i _ ↦ by rw [remaskTransition_zero]; simp
                · obtain ⟨i, hi⟩ : ∃ i, x0 i ≠ x i := Function.ne_iff.mp h
                  rw [ite_eq_right h]
                  exact prod_eq_zero (mem_univ i) (by rw [remaskTransition_zero]; simp [hi])
              simp_rw [htr, mul_ite, mul_one, mul_zero]; simp
            rw [h0, dualTotalCorrelation_remaskLiftDist] at hanti
            exact hanti
        _ = dualTotalCorrelation (qMixSeq q0 n) := by simp
    have hdtc_lim : Tendsto (fun n ↦ dualTotalCorrelation (qMixSeq q0 n)) atTop
        (𝓝 (dualTotalCorrelation q0)) := by
      have hH : Tendsto (fun n ↦ shannonEntropy (qMixSeq q0 n)) atTop (𝓝 (shannonEntropy q0)) := by
        simp_rw [shannonEntropy_def]
        exact (tendsto_sum_finset _ fun x0 _ ↦
          (Real.continuous_mul_log.tendsto _).comp (qMixSeq_tendsto q0 x0)).neg
      have hloo : ∀ i : Fin d, Tendsto (fun n ↦ looEntropy (qMixSeq q0 n) i) atTop
          (𝓝 (looEntropy q0 i)) := fun i ↦ by
        simp_rw [looEntropy_def, shannonEntropy_def, looMarginal_def]
        exact (tendsto_sum_finset _ fun xM _ ↦ (Real.continuous_mul_log.tendsto _).comp
          (tendsto_sum_finset _ fun b _ ↦ qMixSeq_tendsto q0 (insertCoord i xM b))).neg
      simp_rw [dualTotalCorrelation_def, condCoordEntropy_def]
      exact hH.sub (tendsto_sum_finset _ fun i _ ↦ hH.sub (hloo i))
    exact le_of_tendsto_of_tendsto'
      (tendsto_effectiveTotalCorrelation_mix S hq0_nn hq0_sum) hdtc_lim hbound
  linarith [mul_le_mul_of_nonneg_left hetc_le (show 0 ≤ 2 * κ by positivity)]

end

end Papers.arxiv_2608_23554
