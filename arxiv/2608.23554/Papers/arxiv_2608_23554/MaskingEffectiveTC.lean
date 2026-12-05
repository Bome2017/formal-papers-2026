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

public import Papers.arxiv_2608_23554.EffectiveTC
public import Papers.arxiv_2608_23554.ForwardMixing

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# General-Support Effective Total Correlation and Repetition-Code Example

This module complements `EffectiveTC.lean` with two faithfulness upgrades for `arXiv:2608.23554v1`:

1. **General nonnegative target distributions in Appendix D (`appendix/etc.tex`, lines 8–13)**:
   we prove the exponential-decay domination bound
   $\mathrm{I}(X_t^i \,;\, X_t^j \mid X_t^{-i, j}) \le e^{-t} \log S$ for the masking process
   starting from any probability distribution $q_0 \ge 0$ ($\sum q_0 = 1$) on $[S]^d$, and pass
   `EffectiveTC.integral_dualTotalCorrelation_mask_eq_effectiveTotalCorrelation` to the limit
   $\varepsilon \downarrow 0^+$ along $q_0^{(\varepsilon)} = (1 - \varepsilon) q_0 + \varepsilon
   \mathrm{Unif}([S]^d)$ via dominated convergence, removing the strict positivity assumption
   $q_0 > 0$.
2. **Motivating binary repetition-code distribution (`introduction.tex`, line 36)**:
   we define `repetitionCodeDist d` (uniform over $\{0^d, 1^d\} \subseteq \{0, 1\}^d$) and prove
   that $\mathcal{H}(X) = \log 2$ for $d \ge 1$, $\mathcal{H}(X^i \mid X^{-i}) = 0$ for $d \ge 2$,
   and hence $\mathrm{DTC}(X) = \log 2$ independently of the ambient dimension $d \ge 2$.

## Main declarations

- `Papers.arxiv_2608_23554.condPairMutualInfo_mask_le_exp_neg_mul_log`.
- `Papers.arxiv_2608_23554.integral_dualTotalCorrelation_mask_eq_effectiveTotalCorrelation_nonneg`
  (Appendix D Proposition for arbitrary nonnegative target distributions).
- `Papers.arxiv_2608_23554.repetitionCodeDist`,
  `Papers.arxiv_2608_23554.repetitionCodeDist_nonneg`,
  `Papers.arxiv_2608_23554.sum_repetitionCodeDist`,
  `Papers.arxiv_2608_23554.shannonEntropy_repetitionCodeDist`,
  `Papers.arxiv_2608_23554.condCoordEntropy_repetitionCodeDist`,
  `Papers.arxiv_2608_23554.dualTotalCorrelation_repetitionCodeDist`.

## Source correspondence

- `appendix/etc.tex` (Proposition, lines 8–13):
  `integral_dualTotalCorrelation_mask_eq_effectiveTotalCorrelation_nonneg`.
- `introduction.tex` (§1.2, line 36):
  `repetitionCodeDist`, `dualTotalCorrelation_repetitionCodeDist`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set Topology
open scoped BigOperators

namespace Papers.arxiv_2608_23554

/-! ### 1. Exponential Domination Bound for Masking Pairwise Conditional Mutual Information -/

section MaskingDomination

private lemma condEntropy_masked_channel {W : Type*} [Fintype W] {S : ℕ}
    (J : W → Fin S → ℝ) {t : ℝ} (ht : 0 < t)
    (hJ_nn : ∀ w c, 0 ≤ J w c) (hJ_sum : ∑ w : W, ∑ c : Fin S, J w c = 1) :
    let M : W → ℝ := fun w ↦ ∑ c : Fin S, J w c
    let K : W × Option (Fin S) → ℝ := fun p ↦
      match p.2 with
      | some c => Real.exp (-t) * J p.1 c
      | none => (1 - Real.exp (-t)) * M p.1
    shannonEntropy K - shannonEntropy M =
      -(Real.exp (-t) * Real.log (Real.exp (-t)) +
          (1 - Real.exp (-t)) * Real.log (1 - Real.exp (-t))) +
        Real.exp (-t) * (shannonEntropy (Function.uncurry J) - shannonEntropy M) := by
  intro M K
  have he_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have h1e_pos : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hM_nn : ∀ w, 0 ≤ M w := fun w ↦ sum_nonneg fun c _ ↦ hJ_nn w c
  have hM_sum : ∑ w : W, M w = 1 := hJ_sum
  have hK_split : shannonEntropy K =
      -∑ w : W,
        ((∑ c : Fin S, (Real.exp (-t) * J w c) * Real.log (Real.exp (-t) * J w c)) +
          ((1 - Real.exp (-t)) * M w) * Real.log ((1 - Real.exp (-t)) * M w)) := by
    rw [shannonEntropy_def]
    congr 1
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun w _ ↦ ?_
    rw [Fintype.sum_option, add_comm]
  have hterm_tok : ∀ (w : W) (c : Fin S),
      (Real.exp (-t) * J w c) * Real.log (Real.exp (-t) * J w c) =
        Real.exp (-t) * Real.log (Real.exp (-t)) * J w c +
          Real.exp (-t) * (J w c * Real.log (J w c)) := by
    intro w c
    rcases eq_or_lt_of_le (hJ_nn w c) with h0 | hpos
    · rw [← h0]; simp
    · rw [Real.log_mul he_pos.ne' hpos.ne']; ring
  have hterm_none : ∀ w : W,
      ((1 - Real.exp (-t)) * M w) * Real.log ((1 - Real.exp (-t)) * M w) =
        (1 - Real.exp (-t)) * Real.log (1 - Real.exp (-t)) * M w +
          (1 - Real.exp (-t)) * (M w * Real.log (M w)) := by
    intro w
    rcases eq_or_lt_of_le (hM_nn w) with h0 | hpos
    · rw [← h0]; simp
    · rw [Real.log_mul h1e_pos.ne' hpos.ne']; ring
  have hJ_ent : shannonEntropy (Function.uncurry J) =
      -∑ w : W, ∑ c : Fin S, J w c * Real.log (J w c) := by
    rw [shannonEntropy_def, Fintype.sum_prod_type]
    rfl
  rw [hK_split, hJ_ent, shannonEntropy_def M]
  simp_rw [hterm_tok, hterm_none, sum_add_distrib, ← mul_sum]
  rw [hJ_sum, mul_one, mul_one]
  ring

private lemma condEntropy_joint_nonneg_and_le_log {W : Type*} [Fintype W] {S : ℕ} [NeZero S]
    (J : W → Fin S → ℝ) (hJ_nn : ∀ w c, 0 ≤ J w c)
    (hJ_sum : ∑ w : W, ∑ c : Fin S, J w c = 1) :
    let M : W → ℝ := fun w ↦ ∑ c : Fin S, J w c
    0 ≤ shannonEntropy (Function.uncurry J) - shannonEntropy M ∧
      shannonEntropy (Function.uncurry J) - shannonEntropy M ≤ Real.log (S : ℝ) := by
  intro M
  have hM_nn : ∀ w, 0 ≤ M w := fun w ↦ sum_nonneg fun c _ ↦ hJ_nn w c
  have hJ_ent : shannonEntropy (Function.uncurry J) =
      -∑ w : W, ∑ c : Fin S, J w c * Real.log (J w c) := by
    rw [shannonEntropy_def, Fintype.sum_prod_type]
    rfl
  have hdiff : shannonEntropy (Function.uncurry J) - shannonEntropy M =
      ∑ w : W, M w * shannonEntropy (fun c : Fin S ↦ J w c / M w) := by
    rw [hJ_ent, shannonEntropy_def M, sub_neg_eq_add, add_comm, ← sub_eq_add_neg,
      ← sum_sub_distrib]
    refine sum_congr rfl fun w _ ↦ ?_
    rcases eq_or_lt_of_le (hM_nn w) with h0 | hpos
    · have hJz : ∀ c : Fin S, J w c = 0 := fun c ↦
        le_antisymm (by
          have hle : J w c ≤ M w := single_le_sum (fun a _ ↦ hJ_nn w a) (mem_univ c)
          linarith) (hJ_nn w c)
      simp [← h0, hJz]
    · rw [shannonEntropy_def, mul_neg, mul_sum]
      have hterm : ∀ c : Fin S,
          M w * ((J w c / M w) * Real.log (J w c / M w)) =
            J w c * Real.log (J w c) - J w c * Real.log (M w) := by
        intro c
        rcases eq_or_lt_of_le (hJ_nn w c) with hc0 | hcpos
        · rw [← hc0]; simp
        · rw [Real.log_div hcpos.ne' hpos.ne']
          field_simp [hpos.ne']
      simp_rw [hterm, sum_sub_distrib, ← sum_mul]
      change M w * Real.log (M w) - ∑ c : Fin S, J w c * Real.log (J w c) =
        -((∑ c : Fin S, J w c * Real.log (J w c)) - M w * Real.log (M w))
      ring
  rw [hdiff]
  constructor
  · refine sum_nonneg fun w _ ↦ mul_nonneg (hM_nn w) ?_
    rcases eq_or_lt_of_le (hM_nn w) with h0 | hpos
    · rw [← h0]; simp [shannonEntropy_def]
    · rw [shannonEntropy_def, neg_nonneg]
      refine sum_nonpos fun c _ ↦ ?_
      have hle_sum : J w c ≤ M w := single_le_sum (fun a _ ↦ hJ_nn w a) (mem_univ c)
      have hle : J w c / M w ≤ 1 := (div_le_one hpos).mpr hle_sum
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hJ_nn w c) hpos.le)
        (Real.log_nonpos (div_nonneg (hJ_nn w c) hpos.le) hle)
  · have : Nonempty (Fin S) := ⟨⟨0, NeZero.pos S⟩⟩
    calc ∑ w : W, M w * shannonEntropy (fun c : Fin S ↦ J w c / M w)
        ≤ ∑ w : W, M w * Real.log (S : ℝ) := by
          refine sum_le_sum fun w _ ↦ ?_
          rcases eq_or_lt_of_le (hM_nn w) with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ hpos.le
            have hle := shannonEntropy_le_log_card
              (p := fun c : Fin S ↦ J w c / M w)
              (fun c ↦ div_nonneg (hJ_nn w c) hpos.le)
              (by rw [← sum_div]; exact div_self hpos.ne')
            simpa only [Fintype.card_fin] using hle
      _ = (∑ w : W, M w) * Real.log (S : ℝ) := (sum_mul _ _ _).symm
      _ = Real.log (S : ℝ) := by rw [show ∑ w : W, M w = 1 from hJ_sum, one_mul]

private lemma shannonEntropy_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : β → ℝ) :
    shannonEntropy (p ∘ e) = shannonEntropy p := by
  rw [shannonEntropy_def, shannonEntropy_def]
  congr 1
  exact e.sum_comp (fun y ↦ p y * Real.log (p y))

/-- **Exponential-decay upper bound on masking pairwise conditional mutual information**:
for the masking noising process (`remaskTransition S 1 t`) starting from any probability
distribution $q_0 \ge 0$ ($\sum q_0 = 1$) on $[S]^d$, at every $t > 0$ and $i, j \in [d]$,
$$\mathrm{I}(X_t^i \,;\, X_t^j \mid X_t^{-i, j}) \le e^{-t} \log S.$$ -/
theorem condPairMutualInfo_mask_le_exp_neg_mul_log (S : ℕ) [NeZero S] {d : ℕ}
    {q0 : (Fin d → Fin S) → ℝ} (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    {t : ℝ} (ht : 0 < t) (i j : Fin d) :
    condPairMutualInfo
      (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t)) i j ≤
      Real.exp (-t) * Real.log (S : ℝ) := by
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (NeZero.pos S)
  by_cases hij : i = j
  · subst hij
    rw [condPairMutualInfo_self]
    exact mul_nonneg (Real.exp_pos _).le (Real.log_nonneg hS_ge1)
  have hopt_eq := (mask_marginals_eq_opt S q0 t).2.2.2 i j
  rw [hopt_eq]
  set pOpt : (Fin d → Option (Fin S)) → ℝ :=
    forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S t)
  have htr_nn : ∀ (c : Fin S) (b : Option (Fin S)), 0 ≤ optMaskTransition S t (some c) b := by
    intro c b
    cases b with
    | some c' =>
      rw [optMaskTransition_some_some]
      split_ifs <;> positivity
    | none =>
      rw [optMaskTransition_some_none]
      have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
  -- 1. Joint distribution of (X_t^{-i, j}, X_0^i)
  let W1 := {k : Fin d // k ≠ i ∧ k ≠ j} → Option (Fin S)
  let J1 : W1 → Fin S → ℝ := fun z c ↦
    ∑ x0 : Fin d → Fin S, if x0 i = c then
      q0 x0 * ∏ k : {k : Fin d // k ≠ i ∧ k ≠ j},
        optMaskTransition S t (some (x0 k.1)) (z k)
    else 0
  have hJ1_nn : ∀ z c, 0 ≤ J1 z c := fun z c ↦ sum_nonneg fun x0 _ ↦ by
    split_ifs
    · exact mul_nonneg (hq0_nn x0) (prod_nonneg fun k _ ↦ htr_nn _ _)
    · exact le_rfl
  have hM1_eq : ∀ z : W1, (∑ c : Fin S, J1 z c) = erasePairMarginal pOpt i j z := by
    intro z
    rw [erasePairMarginal_of_ne pOpt hij z]
    have hsum_c : (∑ c : Fin S, J1 z c) =
        ∑ x0 : Fin d → Fin S, q0 x0 *
          ∏ k : {k : Fin d // k ≠ i ∧ k ≠ j}, optMaskTransition S t (some (x0 k.1)) (z k) := by
      dsimp only [J1]
      rw [sum_comm]
      refine sum_congr rfl fun x0 _ ↦ by simp
    rw [hsum_c]
    simp_rw [pOpt, forwardMarginal_optLiftDist]
    rw [sum_comm]
    conv_rhs => enter [2, b]; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun x0 _ ↦ ?_
    have hprod_split : ∀ (a b : Option (Fin S)),
        (∏ k : Fin d, optMaskTransition S t (some (x0 k)) (insertPairCoord i j z a b k)) =
          optMaskTransition S t (some (x0 i)) a * optMaskTransition S t (some (x0 j)) b *
            ∏ k : {k : Fin d // k ≠ i ∧ k ≠ j},
              optMaskTransition S t (some (x0 k.1)) (z k) := by
      intro a b
      rw [← mul_prod_erase univ _ (mem_univ i), insertPairCoord_apply_first]
      have hj_mem : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩
      rw [← mul_prod_erase (univ.erase i) _ hj_mem, insertPairCoord_apply_second hij, ← mul_assoc]
      congr 1
      refine Finset.prod_bij (fun k hk ↦ ⟨k, (mem_erase.mp (mem_erase.mp hk).2).1,
          (mem_erase.mp hk).1⟩)
        (fun _ _ ↦ mem_univ _)
        (fun k₁ _ k₂ _ h ↦ congrArg Subtype.val h)
        (fun k _ ↦ ⟨k.1, mem_erase.mpr ⟨k.2.2, mem_erase.mpr ⟨k.2.1, mem_univ k.1⟩⟩, rfl⟩)
        (fun k hk ↦ ?_)
      have hkj : k ≠ j := (mem_erase.mp hk).1
      have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
      rw [insertPairCoord_apply_other i j z a b hki hkj]
    simp_rw [hprod_split, ← mul_assoc, ← sum_mul, ← mul_sum, sum_optMaskTransition_row, mul_one]
  have hJ1_sum : ∑ z : W1, ∑ c : Fin S, J1 z c = 1 := by
    simp_rw [hM1_eq]
    have hpOpt_sum : ∑ x : Fin d → Option (Fin S), pOpt x = 1 :=
      sum_forwardMarginal (by
        have h : ∑ z : Fin d → Option (Fin S), optLiftDist q0 z = ∑ x0, q0 x0 := by
          simp_rw [optLiftDist_def]
          rw [sum_comm]
          refine sum_congr rfl fun x0 _ ↦ by simp
        rw [h, hq0_sum]) (fun _ ↦ sum_optMaskTransition_row S t)
    have hsplit : ∑ z : W1, erasePairMarginal pOpt i j z = ∑ x : Fin d →
      Option (Fin S), pOpt x := by
      let ePair : (Fin d → Option (Fin S)) ≃
          (Option (Fin S) × Option (Fin S)) × W1 :=
        { toFun := fun x ↦ ((x i, x j), erasePairCoord x i j)
          invFun := fun p ↦ insertPairCoord i j p.2 p.1.1 p.1.2
          left_inv := fun x ↦ insertPairCoord_erasePairCoord_self x i j
          right_inv := fun p ↦ by
            rcases p with ⟨⟨a, b⟩, z⟩
            refine Prod.ext (Prod.ext ?_ ?_) ?_
            · exact insertPairCoord_apply_first i j z a b
            · exact insertPairCoord_apply_second hij z a b
            · exact erasePairCoord_insertPairCoord i j z a b }
      rw [← ePair.symm.sum_comp pOpt, Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [erasePairMarginal_of_ne pOpt hij z, Fintype.sum_prod_type]
      rfl
    rw [hsplit, hpOpt_sum]
  have hK1_eq : ∀ (z : W1) (a : Option (Fin S)),
      (match a with
        | some c => Real.exp (-t) * J1 z c
        | none => (1 - Real.exp (-t)) * (∑ c : Fin S, J1 z c)) =
      looMarginal pOpt j (fun k : {k : Fin d // k ≠ j} ↦
        if h : k.1 = i then a else z ⟨k.1, h, k.2⟩) := by
    intro z a
    rw [looMarginal_def]
    have hsum_j : ∑ b : Option (Fin S),
        pOpt (insertCoord j (fun k : {k : Fin d // k ≠ j} ↦
          if h : k.1 = i then a else z ⟨k.1, h, k.2⟩) b) =
        ∑ b : Option (Fin S), pOpt (insertPairCoord i j z a b) := by
      refine sum_congr rfl fun b _ ↦ congrArg pOpt (funext fun k ↦ ?_)
      by_cases hkj : k = j
      · subst hkj; rw [insertCoord_same, insertPairCoord_apply_second hij]
      · rw [insertCoord_other _ _ _ hkj]
        by_cases hki : k = i
        · subst hki; simp [insertPairCoord_apply_first]
        · simp [hki, insertPairCoord_apply_other i j z a b hki hkj]
    rw [hsum_j]
    simp_rw [pOpt, forwardMarginal_optLiftDist]
    conv_rhs => rw [sum_comm]
    have hprod_split : ∀ (x0 : Fin d → Fin S) (b : Option (Fin S)),
        (∏ k : Fin d, optMaskTransition S t (some (x0 k)) (insertPairCoord i j z a b k)) =
          optMaskTransition S t (some (x0 i)) a * optMaskTransition S t (some (x0 j)) b *
            ∏ k : {k : Fin d // k ≠ i ∧ k ≠ j},
              optMaskTransition S t (some (x0 k.1)) (z k) := by
      intro x0 b
      rw [← mul_prod_erase univ _ (mem_univ i), insertPairCoord_apply_first]
      have hj_mem : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩
      rw [← mul_prod_erase (univ.erase i) _ hj_mem, insertPairCoord_apply_second hij, ← mul_assoc]
      congr 1
      refine Finset.prod_bij (fun k hk ↦ ⟨k, (mem_erase.mp (mem_erase.mp hk).2).1,
          (mem_erase.mp hk).1⟩)
        (fun _ _ ↦ mem_univ _)
        (fun k₁ _ k₂ _ h ↦ congrArg Subtype.val h)
        (fun k _ ↦ ⟨k.1, mem_erase.mpr ⟨k.2.2, mem_erase.mpr ⟨k.2.1, mem_univ k.1⟩⟩, rfl⟩)
        (fun k hk ↦ ?_)
      have hkj : k ≠ j := (mem_erase.mp hk).1
      have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
      rw [insertPairCoord_apply_other i j z a b hki hkj]
    have hrhs_simp : (∑ x0 : Fin d → Fin S, ∑ b : Option (Fin S),
        q0 x0 * ∏ k : Fin d, optMaskTransition S t (some (x0 k)) (insertPairCoord i j z a b k)) =
        ∑ x0 : Fin d → Fin S,
          q0 x0 * optMaskTransition S t (some (x0 i)) a *
            ∏ k : {k : Fin d // k ≠ i ∧ k ≠ j},
              optMaskTransition S t (some (x0 k.1)) (z k) := by
      refine sum_congr rfl fun x0 _ ↦ ?_
      simp_rw [hprod_split]
      calc ∑ b : Option (Fin S),
            q0 x0 * (optMaskTransition S t (some (x0 i)) a *
              optMaskTransition S t (some (x0 j)) b *
              ∏ k : {k : Fin d // k ≠ i ∧ k ≠ j},
                optMaskTransition S t (some (x0 k.1)) (z k))
          = q0 x0 * optMaskTransition S t (some (x0 i)) a *
              (∑ b : Option (Fin S), optMaskTransition S t (some (x0 j)) b) *
              ∏ k : {k : Fin d // k ≠ i ∧ k ≠ j},
                optMaskTransition S t (some (x0 k.1)) (z k) := by
              rw [mul_sum, sum_mul]
              refine sum_congr rfl fun b _ ↦ by ring
        _ = q0 x0 * optMaskTransition S t (some (x0 i)) a *
              ∏ k : {k : Fin d // k ≠ i ∧ k ≠ j},
                optMaskTransition S t (some (x0 k.1)) (z k) := by
              rw [sum_optMaskTransition_row, mul_one]
    rw [hrhs_simp]
    cases a with
    | some c =>
      dsimp only [J1]
      rw [mul_sum]
      refine sum_congr rfl fun x0 _ ↦ ?_
      rw [optMaskTransition_some_some]
      by_cases hx : x0 i = c
      · simp [hx]; ring
      · simp [hx]
    | none =>
      have hsum_c : (∑ c : Fin S, J1 z c) =
          ∑ x0 : Fin d → Fin S, q0 x0 *
            ∏ k : {k : Fin d // k ≠ i ∧ k ≠ j}, optMaskTransition S t (some (x0 k.1)) (z k) := by
        dsimp only [J1]; rw [sum_comm]; refine sum_congr rfl fun x0 _ ↦ by simp
      rw [hsum_c, mul_sum]
      refine sum_congr rfl fun x0 _ ↦ ?_
      rw [optMaskTransition_some_none]; ring
  -- 2. Joint distribution of (X_t^{-i}, X_0^i)
  let W2 := {k : Fin d // k ≠ i} → Option (Fin S)
  let J2 : W2 → Fin S → ℝ := fun xM c ↦
    ∑ x0 : Fin d → Fin S, if x0 i = c then
      q0 x0 * ∏ k : {k : Fin d // k ≠ i},
        optMaskTransition S t (some (x0 k.1)) (xM k)
    else 0
  have hJ2_nn : ∀ xM c, 0 ≤ J2 xM c := fun xM c ↦ sum_nonneg fun x0 _ ↦ by
    split_ifs
    · exact mul_nonneg (hq0_nn x0) (prod_nonneg fun k _ ↦ htr_nn _ _)
    · exact le_rfl
  have hM2_eq : ∀ xM : W2, (∑ c : Fin S, J2 xM c) = looMarginal pOpt i xM := by
    intro xM
    have hsum_c : (∑ c : Fin S, J2 xM c) =
        ∑ x0 : Fin d → Fin S, q0 x0 *
          ∏ k : {k : Fin d // k ≠ i}, optMaskTransition S t (some (x0 k.1)) (xM k) := by
      dsimp only [J2]; rw [sum_comm]; refine sum_congr rfl fun x0 _ ↦ by simp
    rw [hsum_c, looMarginal_def]
    simp_rw [pOpt, forwardMarginal_optLiftDist]
    rw [sum_comm]
    refine sum_congr rfl fun x0 _ ↦ ?_
    have hprod : ∀ a : Option (Fin S),
        (∏ k : Fin d, optMaskTransition S t (some (x0 k)) (insertCoord i xM a k)) =
          optMaskTransition S t (some (x0 i)) a *
            ∏ k : {k : Fin d // k ≠ i}, optMaskTransition S t (some (x0 k.1)) (xM k) := by
      intro a
      rw [← mul_prod_erase univ _ (mem_univ i), insertCoord_same]
      congr 1
      refine Finset.prod_bij (fun k hk ↦ ⟨k, (mem_erase.mp hk).1⟩)
        (fun _ _ ↦ mem_univ _)
        (fun k₁ _ k₂ _ h ↦ congrArg Subtype.val h)
        (fun k _ ↦ ⟨k.1, mem_erase.mpr ⟨k.2, mem_univ k.1⟩, rfl⟩)
        (fun k hk ↦ by rw [insertCoord_other i xM a (mem_erase.mp hk).1])
    simp_rw [hprod, ← mul_assoc, ← sum_mul, ← mul_sum, sum_optMaskTransition_row, mul_one]
  have hJ2_sum : ∑ xM : W2, ∑ c : Fin S, J2 xM c = 1 := by
    have h1 : ∑ xM : W2, ∑ c : Fin S, J2 xM c = ∑ xM : {k : Fin d // k ≠ i} → Option (Fin S),
        looMarginal pOpt i xM := sum_congr rfl fun xM _ ↦ hM2_eq xM
    rw [h1, sum_looMarginal]
    exact sum_forwardMarginal (by
      have h : ∑ z : Fin d → Option (Fin S), optLiftDist q0 z = ∑ x0, q0 x0 := by
        simp_rw [optLiftDist_def]; rw [sum_comm]; refine sum_congr rfl fun x0 _ ↦ by simp
      rw [h, hq0_sum]) (fun _ ↦ sum_optMaskTransition_row S t)
  have hK2_eq : ∀ (xM : W2) (a : Option (Fin S)),
      (match a with
        | some c => Real.exp (-t) * J2 xM c
        | none => (1 - Real.exp (-t)) * (∑ c : Fin S, J2 xM c)) =
      pOpt (insertCoord i xM a) := by
    intro xM a
    simp_rw [pOpt, forwardMarginal_optLiftDist]
    have hprod : ∀ x0 : Fin d → Fin S,
        (∏ k : Fin d, optMaskTransition S t (some (x0 k)) (insertCoord i xM a k)) =
          optMaskTransition S t (some (x0 i)) a *
            ∏ k : {k : Fin d // k ≠ i}, optMaskTransition S t (some (x0 k.1)) (xM k) := by
      intro x0
      rw [← mul_prod_erase univ _ (mem_univ i), insertCoord_same]
      congr 1
      refine Finset.prod_bij (fun k hk ↦ ⟨k, (mem_erase.mp hk).1⟩)
        (fun _ _ ↦ mem_univ _)
        (fun k₁ _ k₂ _ h ↦ congrArg Subtype.val h)
        (fun k _ ↦ ⟨k.1, mem_erase.mpr ⟨k.2, mem_univ k.1⟩, rfl⟩)
        (fun k hk ↦ by rw [insertCoord_other i xM a (mem_erase.mp hk).1])
    simp_rw [hprod]
    cases a with
    | some c =>
      dsimp only [J2]
      rw [mul_sum]
      refine sum_congr rfl fun x0 _ ↦ ?_
      rw [optMaskTransition_some_some]
      by_cases hx : x0 i = c
      · simp [hx]; ring
      · simp [hx]
    | none =>
      have hsum_c : (∑ c : Fin S, J2 xM c) =
          ∑ x0 : Fin d → Fin S, q0 x0 *
            ∏ k : {k : Fin d // k ≠ i}, optMaskTransition S t (some (x0 k.1)) (xM k) := by
        dsimp only [J2]; rw [sum_comm]; refine sum_congr rfl fun x0 _ ↦ by simp
      rw [hsum_c, mul_sum]
      refine sum_congr rfl fun x0 _ ↦ ?_
      rw [optMaskTransition_some_none]; ring
  -- 3. Apply the masked-channel conditional entropy identity to both J1 and J2 and subtract
  have hid1 := condEntropy_masked_channel J1 ht hJ1_nn hJ1_sum
  have hid2 := condEntropy_masked_channel J2 ht hJ2_nn hJ2_sum
  dsimp only at hid1 hid2
  have h1_lhs :
      shannonEntropy (fun p : W1 × Option (Fin S) ↦
        match p.2 with
        | some c => Real.exp (-t) * J1 p.1 c
        | none => (1 - Real.exp (-t)) * ∑ c : Fin S, J1 p.1 c) =
      looEntropy pOpt j := by
    let e1 : W1 × Option (Fin S) ≃ ({k : Fin d // k ≠ j} → Option (Fin S)) :=
      { toFun := fun p k ↦ if h : k.1 = i then p.2 else p.1 ⟨k.1, h, k.2⟩
        invFun := fun y ↦ (fun k ↦ y ⟨k.1, k.2.2⟩, y ⟨i, hij⟩)
        left_inv := fun p ↦ by
          rcases p with ⟨z, a⟩
          ext k
          · simp [k.2.1]
          · simp
        right_inv := fun y ↦ funext fun k ↦ by
          by_cases hki : k.1 = i
          · dsimp only; rw [dite_eq_left hki]; congr 1; exact Subtype.ext hki.symm
          · simp [hki] }
    have hfn : (fun p : W1 × Option (Fin S) ↦
        match p.2 with
        | some c => Real.exp (-t) * J1 p.1 c
        | none => (1 - Real.exp (-t)) * ∑ c : Fin S, J1 p.1 c) =
        looMarginal pOpt j ∘ e1 := funext fun p ↦ hK1_eq p.1 p.2
    rw [hfn, shannonEntropy_comp_equiv e1, looEntropy_def]
  have h1_M : shannonEntropy (fun z : W1 ↦ ∑ c : Fin S, J1 z c) =
      shannonEntropy (erasePairMarginal pOpt i j) := by
    congr 1; exact funext hM1_eq
  have h2_lhs :
      shannonEntropy (fun p : W2 × Option (Fin S) ↦
        match p.2 with
        | some c => Real.exp (-t) * J2 p.1 c
        | none => (1 - Real.exp (-t)) * ∑ c : Fin S, J2 p.1 c) =
      shannonEntropy pOpt := by
    let e2 : W2 × Option (Fin S) ≃ (Fin d → Option (Fin S)) :=
      (Equiv.prodComm W2 (Option (Fin S))).trans (equivCoordSplit i).symm
    have hfn : (fun p : W2 × Option (Fin S) ↦
        match p.2 with
        | some c => Real.exp (-t) * J2 p.1 c
        | none => (1 - Real.exp (-t)) * ∑ c : Fin S, J2 p.1 c) =
        pOpt ∘ e2 := funext fun p ↦ by
          change _ = pOpt ((equivCoordSplit i).symm (p.2, p.1))
          rw [equivCoordSplit_symm_apply]
          exact hK2_eq p.1 p.2
    rw [hfn, shannonEntropy_comp_equiv e2]
  have h2_M : shannonEntropy (fun xM : W2 ↦ ∑ c : Fin S, J2 xM c) = looEntropy pOpt i := by
    rw [looEntropy_def]; congr 1; exact funext hM2_eq
  rw [h1_lhs, h1_M] at hid1
  rw [h2_lhs, h2_M] at hid2
  have hbnd1 := (condEntropy_joint_nonneg_and_le_log J1 hJ1_nn hJ1_sum).2
  have hbnd2 := (condEntropy_joint_nonneg_and_le_log J2 hJ2_nn hJ2_sum).1
  rw [condPairMutualInfo_of_ne pOpt hij]
  have heq : looEntropy pOpt j + looEntropy pOpt i -
      shannonEntropy (erasePairMarginal pOpt i j) - shannonEntropy pOpt =
      (looEntropy pOpt j - shannonEntropy (erasePairMarginal pOpt i j)) -
        (shannonEntropy pOpt - looEntropy pOpt i) := by ring
  rw [heq, hid1, hid2]
  have hexp_nn : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  nlinarith

private lemma shannonEntropy_tendsto {α : Type*} [Fintype α]
    (mSeq : ℕ → α → ℝ) (m : α → ℝ)
    (hm : ∀ a, Tendsto (fun n ↦ mSeq n a) atTop (𝓝 (m a))) :
    Tendsto (fun n ↦ shannonEntropy (mSeq n)) atTop (𝓝 (shannonEntropy m)) := by
  simp_rw [shannonEntropy_def]
  exact (tendsto_finsetSum univ fun a _ ↦
    (Real.continuous_mul_log.tendsto (m a)).comp (hm a)).neg

private lemma shannonEntropy_continuous {α : Type*} [Fintype α]
    (m : ℝ → α → ℝ) (hm : ∀ a, Continuous (fun t ↦ m t a)) :
    Continuous (fun t ↦ shannonEntropy (m t)) := by
  have hfun : (fun t ↦ shannonEntropy (m t)) =
      fun t ↦ -∑ a : α, (fun z : ℝ ↦ z * Real.log z) (m t a) :=
    funext fun t ↦ shannonEntropy_def (m t)
  rw [hfun]
  have hterm : ∀ a : α, Continuous (fun t ↦ (fun z : ℝ ↦ z * Real.log z) (m t a)) :=
    fun a ↦ Real.continuous_mul_log.comp (hm a)
  fun_prop

/-- **Proposition of Appendix D (`appendix/etc.tex`, lines 8–13) for arbitrary nonnegative target
distributions**: for any probability distribution $q_0 : (\mathrm{Fin}\, d \to \mathrm{Fin}\, S)
\to \mathbb{R}$ with $q_0 \ge 0$ and $\sum q_0 = 1$, the masking noising process satisfies
$$\int_0^1 \mathrm{DTC}(X_t) \, \mathrm{d}t = \mathcal{D}(q_0),$$
removing the strict positivity assumption $q_0 > 0$ via dominated convergence along
$q_0^{(n)} = (1 - \varepsilon_n) q_0 + \varepsilon_n \mathrm{Unif}([S]^d)$. -/
theorem integral_dualTotalCorrelation_mask_eq_effectiveTotalCorrelation_nonneg (S : ℕ) [NeZero S]
    {d : ℕ} {q0 : (Fin d → Fin S) → ℝ} (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1) :
    (∫ t in (0 : ℝ)..1,
      dualTotalCorrelation
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 t))) =
      effectiveTotalCorrelation S q0 := by
  let εSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  let qSeq : ℕ → (Fin d → Fin S) → ℝ := fun n x0 ↦
    (1 - εSeq n) * q0 x0 + εSeq n * uniformNoiseDist d S x0
  have hε_pos : ∀ n : ℕ, 0 < εSeq n := fun n ↦ inv_pos.mpr (by positivity)
  have hε_lt1 : ∀ n : ℕ, εSeq n < 1 := fun n ↦ by
    dsimp only [εSeq]
    rw [inv_lt_one_iff₀]
    right; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hqSeq_pos : ∀ n x0, 0 < qSeq n x0 := fun n x0 ↦
    add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith [hε_lt1 n]) (hq0_nn x0))
      (mul_pos (hε_pos n) (uniformNoiseDist_pos d S x0))
  have hqSeq_sum : ∀ n, ∑ x0 : Fin d → Fin S, qSeq n x0 = 1 := fun n ↦ by
    dsimp only [qSeq]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hq0_sum, sum_uniformNoiseDist d S]
    ring
  have hε_tendsto : Tendsto εSeq atTop (𝓝 0) := by
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp hadd
  have hqSeq_tendsto : ∀ x0 : Fin d → Fin S, Tendsto (fun n ↦ qSeq n x0) atTop (𝓝 (q0 x0)) := by
    intro x0
    have h1 : Tendsto (fun n ↦ (1 - εSeq n) * q0 x0 + εSeq n * uniformNoiseDist d S x0) atTop
        (𝓝 ((1 - 0) * q0 x0 + 0 * uniformNoiseDist d S x0)) :=
      ((tendsto_const_nhds.sub hε_tendsto).mul tendsto_const_nhds).add
        (hε_tendsto.mul tendsto_const_nhds)
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using h1
  let pRem : ((Fin d → Fin S) → ℝ) → ℝ → (Fin d → RemaskState S) → ℝ :=
    fun q t ↦ forwardMarginal (remaskLiftDist q) (fun _ ↦ remaskTransition S 1 t)
  have hpRem_tendsto : ∀ t x, Tendsto (fun n ↦ pRem (qSeq n) t x) atTop (𝓝 (pRem q0 t x)) := by
    intro t x
    simp_rw [pRem, forwardMarginal_remaskLiftDist]
    exact tendsto_finsetSum univ fun x0 _ ↦ (hqSeq_tendsto x0).mul tendsto_const_nhds
  have hdtc_tendsto : ∀ t,
      Tendsto (fun n ↦ dualTotalCorrelation (pRem (qSeq n) t)) atTop
        (𝓝 (dualTotalCorrelation (pRem q0 t))) := by
    intro t
    have hfun : ∀ q, dualTotalCorrelation (pRem q t) =
        shannonEntropy (pRem q t) -
          ∑ i : Fin d, (shannonEntropy (pRem q t) - looEntropy (pRem q t) i) := fun q ↦ by
      simp only [dualTotalCorrelation_def, condCoordEntropy_def]
    simp_rw [hfun]
    have hH := shannonEntropy_tendsto (fun n ↦ pRem (qSeq n) t) (pRem q0 t) (hpRem_tendsto t)
    refine hH.sub (tendsto_finsetSum univ fun i _ ↦ hH.sub ?_)
    simp_rw [looEntropy_def]
    refine shannonEntropy_tendsto (fun n ↦ looMarginal (pRem (qSeq n) t) i)
      (looMarginal (pRem q0 t) i) fun xM ↦ ?_
    simp_rw [looMarginal_def]
    exact tendsto_finsetSum univ fun b _ ↦ hpRem_tendsto t (insertCoord i xM b)
  have hpair_tendsto : ∀ t i j,
      Tendsto (fun n ↦ condPairMutualInfo (pRem (qSeq n) t) i j) atTop
        (𝓝 (condPairMutualInfo (pRem q0 t) i j)) := by
    intro t i j
    by_cases hij : i = j
    · subst hij; simp [condPairMutualInfo_self]
    simp_rw [condPairMutualInfo_of_ne _ hij]
    have hH := shannonEntropy_tendsto (fun n ↦ pRem (qSeq n) t) (pRem q0 t) (hpRem_tendsto t)
    have hloo : ∀ k : Fin d,
        Tendsto (fun n ↦ looEntropy (pRem (qSeq n) t) k) atTop (𝓝 (looEntropy (pRem q0 t) k)) := by
      intro k
      simp_rw [looEntropy_def]
      refine shannonEntropy_tendsto (fun n ↦ looMarginal (pRem (qSeq n) t) k)
        (looMarginal (pRem q0 t) k) fun xM ↦ ?_
      simp_rw [looMarginal_def]
      exact tendsto_finsetSum univ fun b _ ↦ hpRem_tendsto t (insertCoord k xM b)
    have hep : Tendsto (fun n ↦ shannonEntropy (erasePairMarginal (pRem (qSeq n) t) i j)) atTop
        (𝓝 (shannonEntropy (erasePairMarginal (pRem q0 t) i j))) := by
      refine shannonEntropy_tendsto (fun n ↦ erasePairMarginal (pRem (qSeq n) t) i j)
        (erasePairMarginal (pRem q0 t) i j) fun zP ↦ ?_
      simp_rw [erasePairMarginal_of_ne _ hij]
      exact tendsto_finsetSum univ fun a _ ↦
        tendsto_finsetSum univ fun b _ ↦ hpRem_tendsto t (insertPairCoord i j zP a b)
    exact (((hloo j).add (hloo i)).sub hep).sub hH
  -- Continuity in t for measurability
  have hpRem_cont : ∀ q x, Continuous (fun t ↦ pRem q t x) := by
    intro q x
    have htr : ∀ (c : Fin S) (b : RemaskState S),
        Continuous (fun t ↦ remaskTransition S 1 t (.token c) b) := fun c b ↦
      continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_remaskTransition S le_rfl t (.token c) b).continuousAt
    have hfun : (fun t ↦ pRem q t x) = fun t ↦ ∑ x0 : Fin d → Fin S,
        q x0 * ∏ k : Fin d, remaskTransition S 1 t (.token (x0 k)) (x k) :=
      funext fun t ↦ forwardMarginal_remaskLiftDist q _ x
    rw [hfun]; fun_prop
  have hdtc_cont : ∀ q, Continuous (fun t ↦ dualTotalCorrelation (pRem q t)) := by
    intro q
    have hfun : (fun t ↦ dualTotalCorrelation (pRem q t)) = fun t ↦
        shannonEntropy (pRem q t) -
          ∑ i : Fin d, (shannonEntropy (pRem q t) - looEntropy (pRem q t) i) :=
      funext fun t ↦ by simp only [dualTotalCorrelation_def, condCoordEntropy_def]
    have hH := shannonEntropy_continuous (pRem q) (hpRem_cont q)
    have hloo : ∀ i : Fin d, Continuous (fun t ↦ looEntropy (pRem q t) i) := fun i ↦ by
      have hm : ∀ xM, Continuous (fun t ↦ looMarginal (pRem q t) i xM) := fun xM ↦ by
        have h : (fun t ↦ looMarginal (pRem q t) i xM) =
            fun t ↦ ∑ b : RemaskState S, pRem q t (insertCoord i xM b) :=
          funext fun t ↦ looMarginal_def (pRem q t) i xM
        rw [h]; have := hpRem_cont q; fun_prop
      exact shannonEntropy_continuous (fun t ↦ looMarginal (pRem q t) i) hm
    rw [hfun]; fun_prop
  have hg_cont : ∀ q, Continuous (fun t ↦ min 1 t *
      ∑ i : Fin d, ∑ j ∈ univ.erase i, condPairMutualInfo (pRem q t) i j) := by
    intro q
    have hH := shannonEntropy_continuous (pRem q) (hpRem_cont q)
    have hloo : ∀ i : Fin d, Continuous (fun t ↦ looEntropy (pRem q t) i) := fun i ↦ by
      have hm : ∀ xM, Continuous (fun t ↦ looMarginal (pRem q t) i xM) := fun xM ↦ by
        have h : (fun t ↦ looMarginal (pRem q t) i xM) =
            fun t ↦ ∑ b : RemaskState S, pRem q t (insertCoord i xM b) :=
          funext fun t ↦ looMarginal_def (pRem q t) i xM
        rw [h]; have := hpRem_cont q; fun_prop
      exact shannonEntropy_continuous (fun t ↦ looMarginal (pRem q t) i) hm
    have hpair : ∀ i j : Fin d, Continuous (fun t ↦ condPairMutualInfo (pRem q t) i j) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [condPairMutualInfo_self, continuous_const]
      have hfun : (fun t ↦ condPairMutualInfo (pRem q t) i j) = fun t ↦
          looEntropy (pRem q t) j + looEntropy (pRem q t) i -
            shannonEntropy (erasePairMarginal (pRem q t) i j) - shannonEntropy (pRem q t) :=
        funext fun t ↦ condPairMutualInfo_of_ne (pRem q t) hij
      have hep : Continuous (fun t ↦ shannonEntropy (erasePairMarginal (pRem q t) i j)) := by
        refine shannonEntropy_continuous (fun t ↦ erasePairMarginal (pRem q t) i j) fun zP ↦ ?_
        have h : (fun t ↦ erasePairMarginal (pRem q t) i j zP) =
            fun t ↦ ∑ a : RemaskState S, ∑ b : RemaskState S,
              pRem q t (insertPairCoord i j zP a b) :=
          funext fun t ↦ erasePairMarginal_of_ne (pRem q t) hij zP
        rw [h]; have := hpRem_cont q; fun_prop
      rw [hfun]; fun_prop
    have hsum_cont : Continuous (fun t ↦
        ∑ i : Fin d, ∑ j ∈ univ.erase i, condPairMutualInfo (pRem q t) i j) := by
      fun_prop
    exact (continuous_const.min continuous_id').mul hsum_cont
  -- Nonnegativity and sum = 1 of pRem (qSeq n) t for t ≥ 0
  have hpSeq_props : ∀ n {t : ℝ}, 0 ≤ t →
      (∀ x, 0 ≤ pRem (qSeq n) t x) ∧ ∑ x, pRem (qSeq n) t x = 1 := by
    intro n t ht
    have htr_nn : ∀ (c : Fin S) (b : RemaskState S), 0 ≤ remaskTransition S 1 t (.token c) b := by
      intro c b
      have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      cases b with
      | token c' =>
        simp only [remaskTransition_token_token, sub_self, Real.sqrt_zero, mul_zero,
          Real.cosh_zero, add_zero]
        split_ifs <;> positivity
      | remask => simp [remaskTransition_token_remask]
      | mask =>
        simp only [remaskTransition_token_mask, sub_self, Real.sqrt_zero, mul_zero, zero_mul,
          Real.cosh_zero, add_zero, mul_one]
        linarith
    refine ⟨fun x ↦ ?_, ?_⟩
    · rw [show pRem (qSeq n) t x = _ from forwardMarginal_remaskLiftDist (qSeq n) _ x]
      exact sum_nonneg fun x0 _ ↦
        mul_nonneg (hqSeq_pos n x0).le (prod_nonneg fun k _ ↦ htr_nn (x0 k) (x k))
    · exact sum_forwardMarginal ((sum_remaskLiftDist (qSeq n)).trans (hqSeq_sum n))
        (fun _ ↦ sum_remaskTransition_row S 1 t)
  -- LHS convergence via DCT on Ioc 0 1
  have hLHS_tendsto :
      Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, dualTotalCorrelation (pRem (qSeq n) t)) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, dualTotalCorrelation (pRem q0 t))) := by
    simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hbound : ∀ n, ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
        ‖dualTotalCorrelation (pRem (qSeq n) t)‖ ≤ (d : ℝ) * Real.log (S + 2 : ℝ) := by
      intro n
      refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
      obtain ⟨hp_nn, hp_sum⟩ := hpSeq_props n ht.1.le
      have hnn := dualTotalCorrelation_nonneg hp_nn hp_sum
      have : Nonempty (RemaskState S) := ⟨.mask⟩
      have hle := dualTotalCorrelation_le_shannonEntropy hp_nn hp_sum
      rw [Real.norm_of_nonneg hnn]
      have hcard : (Fintype.card (RemaskState S) : ℝ) = (S + 2 : ℝ) := by
        rw [card_remaskState]; push_cast; ring
      rw [hcard] at hle
      exact hle.1.trans hle.2
    exact tendsto_integral_of_dominated_convergence
      (fun _ ↦ (d : ℝ) * Real.log (S + 2 : ℝ))
      (fun n ↦ (hdtc_cont (qSeq n)).aestronglyMeasurable)
      (integrableOn_const (by simp))
      hbound
      (ae_of_all _ fun t ↦ hdtc_tendsto t)
  -- RHS convergence via DCT on Ioi 0
  have hRHS_tendsto :
      Tendsto (fun n ↦ effectiveTotalCorrelation S (qSeq n)) atTop
        (𝓝 (effectiveTotalCorrelation S q0)) := by
    simp_rw [effectiveTotalCorrelation_def]
    let B : ℝ → ℝ := fun t ↦ ((d : ℝ) * (d : ℝ) * Real.log (S : ℝ)) * Real.exp (-t)
    have hB_int : IntegrableOn B (Set.Ioi (0 : ℝ)) volume := by
      have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi (0 : ℝ)) volume := by
        simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
      exact hexp_int.const_mul ((d : ℝ) * (d : ℝ) * Real.log (S : ℝ))
    have hbound : ∀ n, ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ‖min 1 t * ∑ i : Fin d, ∑ j ∈ univ.erase i,
          condPairMutualInfo (pRem (qSeq n) t) i j‖ ≤ B t := by
      intro n
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
      have ht_pos : 0 < t := ht
      obtain ⟨hp_nn, hp_sum⟩ := hpSeq_props n ht_pos.le
      have hsum_nn : 0 ≤ ∑ i : Fin d, ∑ j ∈ univ.erase i,
          condPairMutualInfo (pRem (qSeq n) t) i j :=
        sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ condPairMutualInfo_nonneg hp_nn hp_sum i j
      have hmin_nn : 0 ≤ min 1 t := le_min zero_le_one ht_pos.le
      have hmin_le1 : min 1 t ≤ 1 := min_le_left 1 t
      rw [Real.norm_of_nonneg (mul_nonneg hmin_nn hsum_nn)]
      have hsum_le : (∑ i : Fin d, ∑ j ∈ univ.erase i,
          condPairMutualInfo (pRem (qSeq n) t) i j) ≤
          (d : ℝ) * (d : ℝ) * (Real.exp (-t) * Real.log (S : ℝ)) := by
        have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (NeZero.pos S)
        have hcell_nn : 0 ≤ Real.exp (-t) * Real.log (S : ℝ) :=
          mul_nonneg (Real.exp_pos _).le (Real.log_nonneg hS_ge1)
        calc ∑ i : Fin d, ∑ j ∈ univ.erase i, condPairMutualInfo (pRem (qSeq n) t) i j
            ≤ ∑ i : Fin d, ∑ _j ∈ univ.erase i, (Real.exp (-t) * Real.log (S : ℝ)) :=
              sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
                condPairMutualInfo_mask_le_exp_neg_mul_log S (fun x0 ↦ (hqSeq_pos n x0).le)
                  (hqSeq_sum n) ht_pos i j
          _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (Real.exp (-t) * Real.log (S : ℝ)) :=
              sum_le_sum fun i _ ↦ sum_le_univ_sum_of_nonneg (fun _ ↦ hcell_nn)
          _ = (d : ℝ) * (d : ℝ) * (Real.exp (-t) * Real.log (S : ℝ)) := by
              simp [mul_assoc]
      calc min 1 t * ∑ i : Fin d, ∑ j ∈ univ.erase i, condPairMutualInfo (pRem (qSeq n) t) i j
          ≤ 1 * ((d : ℝ) * (d : ℝ) * (Real.exp (-t) * Real.log (S : ℝ))) :=
            mul_le_mul hmin_le1 hsum_le hsum_nn zero_le_one
        _ = B t := by dsimp only [B]; ring
    have hpt : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        Tendsto (fun n ↦ min 1 t * ∑ i : Fin d, ∑ j ∈ univ.erase i,
          condPairMutualInfo (pRem (qSeq n) t) i j) atTop
          (𝓝 (min 1 t * ∑ i : Fin d, ∑ j ∈ univ.erase i,
            condPairMutualInfo (pRem q0 t) i j)) :=
      ae_of_all _ fun t ↦ tendsto_const_nhds.mul
        (tendsto_finsetSum univ fun i _ ↦ tendsto_finsetSum (univ.erase i) fun j _ ↦
          hpair_tendsto t i j)
    exact tendsto_integral_of_dominated_convergence B
      (fun n ↦ (hg_cont (qSeq n)).aestronglyMeasurable) hB_int hbound hpt
  have heq_n : ∀ n : ℕ,
      (∫ t in (0 : ℝ)..1, dualTotalCorrelation (pRem (qSeq n) t)) =
        effectiveTotalCorrelation S (qSeq n) := fun n ↦
    integral_dualTotalCorrelation_mask_eq_effectiveTotalCorrelation S
      (hqSeq_pos n) (hqSeq_sum n)
  simp_rw [heq_n] at hLHS_tendsto
  exact tendsto_nhds_unique hLHS_tendsto hRHS_tendsto

end MaskingDomination

/-! ### 2. Binary Repetition-Code Target Distribution (`introduction.tex`, line 36) -/

section RepetitionCode

/-- The $d$-dimensional binary repetition-code distribution uniform over $\{0^d, 1^d\} \subseteq
\{0, 1\}^d$ (`introduction.tex`, line 36): assigns probability $1/2$ to `fun _ ↦ 0` and $1/2$ to
`fun _ ↦ 1`, and $0$ to all other strings (valid probability distribution for $d \ge 1$). -/
def repetitionCodeDist (d : ℕ) (x : Fin d → Fin 2) : ℝ :=
  if (∀ k : Fin d, x k = 0) ∨ (∀ k : Fin d, x k = 1) then (2 : ℝ)⁻¹ else 0

/-- Definitional unfolding of `repetitionCodeDist`. -/
lemma repetitionCodeDist_def (d : ℕ) (x : Fin d → Fin 2) :
    repetitionCodeDist d x =
      if (∀ k : Fin d, x k = 0) ∨ (∀ k : Fin d, x k = 1) then (2 : ℝ)⁻¹ else 0 := by
  unfold repetitionCodeDist; rfl

@[simp, grind =]
lemma repetitionCodeDist_apply (d : ℕ) (x : Fin d → Fin 2) :
    repetitionCodeDist d x =
      if (∀ k : Fin d, x k = 0) ∨ (∀ k : Fin d, x k = 1) then (2 : ℝ)⁻¹ else 0 :=
  repetitionCodeDist_def d x

private lemma const_zero_ne_const_one {d : ℕ} (hd : 1 ≤ d) :
    (fun _ : Fin d ↦ (0 : Fin 2)) ≠ (fun _ : Fin d ↦ (1 : Fin 2)) := by
  intro h
  have h0 := congrFun h ⟨0, hd⟩
  exact absurd h0 (by decide)

theorem repetitionCodeDist_nonneg (d : ℕ) (x : Fin d → Fin 2) :
    0 ≤ repetitionCodeDist d x := by
  rw [repetitionCodeDist_apply]
  split_ifs <;> norm_num

theorem sum_repetitionCodeDist {d : ℕ} (hd : 1 ≤ d) :
    ∑ x : Fin d → Fin 2, repetitionCodeDist d x = 1 := by
  classical
  have hne := const_zero_ne_const_one hd
  have hsub : ∑ x : Fin d → Fin 2, repetitionCodeDist d x =
      ∑ x ∈ ({fun _ ↦ (0 : Fin 2), fun _ ↦ (1 : Fin 2)} : Finset (Fin d → Fin 2)),
        repetitionCodeDist d x := by
    refine (sum_subset (subset_univ _) fun x _ hx ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [repetitionCodeDist_apply, ite_eq_right]
    rintro (h0 | h1)
    · exact hx.1 (funext h0)
    · exact hx.2 (funext h1)
  rw [hsub, sum_pair hne]
  simp [repetitionCodeDist_apply]
  norm_num

theorem shannonEntropy_repetitionCodeDist {d : ℕ} (hd : 1 ≤ d) :
    shannonEntropy (repetitionCodeDist d) = Real.log 2 := by
  classical
  have hne := const_zero_ne_const_one hd
  rw [shannonEntropy_def]
  have hsub : (∑ x : Fin d → Fin 2,
        repetitionCodeDist d x * Real.log (repetitionCodeDist d x)) =
      ∑ x ∈ ({fun _ ↦ (0 : Fin 2), fun _ ↦ (1 : Fin 2)} : Finset (Fin d → Fin 2)),
        repetitionCodeDist d x * Real.log (repetitionCodeDist d x) := by
    refine (sum_subset (subset_univ _) fun x _ hx ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [repetitionCodeDist_apply, ite_eq_right, zero_mul]
    rintro (h0 | h1)
    · exact hx.1 (funext h0)
    · exact hx.2 (funext h1)
  rw [hsub, sum_pair hne]
  simp only [repetitionCodeDist_apply, implies_true, true_or, or_true, ↓reduceIte, Real.log_inv]
  ring

theorem condCoordEntropy_repetitionCodeDist {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    condCoordEntropy (repetitionCodeDist d) i = 0 := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hne_sub : (fun _ : {j : Fin d // j ≠ i} ↦ (0 : Fin 2)) ≠
      (fun _ : {j : Fin d // j ≠ i} ↦ (1 : Fin 2)) := by
    intro h
    have hex : ∃ j : Fin d, j ≠ i := by
      by_cases hi : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by
          rw [hi]; intro h1; have hv := congrArg Fin.val h1; simp at hv⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm hi⟩
    obtain ⟨j, hj⟩ := hex
    have h0 := congrFun h ⟨j, hj⟩
    exact absurd h0 (by decide)
  have hloo_val : ∀ xM : {j : Fin d // j ≠ i} → Fin 2,
      looMarginal (repetitionCodeDist d) i xM =
        if xM = (fun _ ↦ 0) ∨ xM = (fun _ ↦ 1) then (2 : ℝ)⁻¹ else 0 := by
    intro xM
    rw [looMarginal_def, Fin.sum_univ_two]
    have h_eq0 : ∀ c : Fin 2, (∀ k, insertCoord i xM c k = 0) ↔ xM = (fun _ ↦ 0) ∧ c = 0 := by
      intro c; constructor
      · intro h
        exact ⟨funext fun k ↦ by simpa [insertCoord_other i xM c k.2] using h k.1,
          by simpa [insertCoord_same] using h i⟩
      · rintro ⟨hxM, rfl⟩
        subst hxM
        intro k; by_cases hk : k = i
        · subst hk; simp [insertCoord_same]
        · rw [insertCoord_other i _ 0 hk]
    have h_eq1 : ∀ c : Fin 2, (∀ k, insertCoord i xM c k = 1) ↔ xM = (fun _ ↦ 1) ∧ c = 1 := by
      intro c; constructor
      · intro h
        exact ⟨funext fun k ↦ by simpa [insertCoord_other i xM c k.2] using h k.1,
          by simpa [insertCoord_same] using h i⟩
      · rintro ⟨hxM, rfl⟩
        subst hxM
        intro k; by_cases hk : k = i
        · subst hk; simp [insertCoord_same]
        · rw [insertCoord_other i _ 1 hk]
    simp only [repetitionCodeDist_apply, h_eq0, h_eq1]
    by_cases h0 : xM = (fun _ ↦ 0)
    · subst h0
      simp [hne_sub]
    · by_cases h1 : xM = (fun _ ↦ 1)
      · subst h1
        simp [hne_sub.symm]
      · simp [h0, h1]
  have hloo_ent : looEntropy (repetitionCodeDist d) i = Real.log 2 := by
    rw [looEntropy_def, shannonEntropy_def]
    simp_rw [hloo_val]
    let z0 : {j : Fin d // j ≠ i} → Fin 2 := fun _ ↦ 0
    let z1 : {j : Fin d // j ≠ i} → Fin 2 := fun _ ↦ 1
    have hsub : (∑ xM : {j : Fin d // j ≠ i} → Fin 2,
          (if xM = z0 ∨ xM = z1 then (2 : ℝ)⁻¹ else 0) *
            Real.log (if xM = z0 ∨ xM = z1 then (2 : ℝ)⁻¹ else 0)) =
        ∑ xM ∈ ({z0, z1} : Finset ({j : Fin d // j ≠ i} → Fin 2)),
          (if xM = z0 ∨ xM = z1 then (2 : ℝ)⁻¹ else 0) *
            Real.log (if xM = z0 ∨ xM = z1 then (2 : ℝ)⁻¹ else 0) := by
      refine (sum_subset (subset_univ _) fun xM _ hxM ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxM
      simp [hxM.1, hxM.2]
    rw [hsub, sum_pair hne_sub]
    simp only [z0, z1, true_or, or_true, ↓reduceIte, Real.log_inv]
    ring
  rw [condCoordEntropy_def, shannonEntropy_repetitionCodeDist hd1, hloo_ent, sub_self]

/-- **Dual total correlation of the $d$-dimensional binary repetition code (`introduction.tex`,
line 36)**: for every ambient dimension $d \ge 2$, $\mathrm{DTC}(q_{\mathrm{rep}}) = \log 2$,
independent of $d$. -/
theorem dualTotalCorrelation_repetitionCodeDist {d : ℕ} (hd : 2 ≤ d) :
    dualTotalCorrelation (repetitionCodeDist d) = Real.log 2 := by
  have hd1 : 1 ≤ d := by omega
  rw [dualTotalCorrelation_def, shannonEntropy_repetitionCodeDist hd1]
  simp [condCoordEntropy_repetitionCodeDist hd]

end RepetitionCode

end Papers.arxiv_2608_23554
