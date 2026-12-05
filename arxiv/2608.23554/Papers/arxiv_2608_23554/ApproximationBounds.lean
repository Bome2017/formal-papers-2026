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

public import Papers.arxiv_2608_23554.ApproximationExact
public import Papers.arxiv_2608_23554.HadamardComparison

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Leave-One-Out KL Bounds, Corollary 1, Theorem 3, and Proposition 4

This module formalizes the approximation error bounds from Section 4 (`results.tex`, lines 90–106)
and Appendix C.5 (`appendix/proofs_main.tex`, lines 343–358 and 441–579) of `arXiv:2608.23554v1`,
proved under standard Lean axioms:

1. **Forward-channel KL contraction (`appendix/proofs_main.tex`, lines 465–468)**:
   `discreteKLDiv_estTimeCondProb_le`, `discreteKLDiv_estTimeCondProb_uniform_le`, and
   `discreteKLDiv_estTimeCondProb_remask_le`.
2. **Conditional leave-one-out KL divergence and Corollary 1**:
   `condLooKLDivUniform`, `condLooKLDivRemask`, `prop_main_approx_uniform` ($C = 4$), and
   `prop_main_approx_remask` ($C = 6$ for $0 < p_M < 1$).
3. **Theorem 3 (`\label{thm:main-approx}`, `results.tex`, lines 99–106)**:
   `thm_main_approx_uniform` ($C = 4$) and `thm_main_approx_remask` ($C = 6$ for $0 < p_M < 1$).
4. **Proposition 4 (`\label{lem:approx-to-se}`, `results.tex`, lines 90–96)**:
   `lem_approx_to_se_uniform` ($C = 25$) and `lem_approx_to_se_remask` ($C = 625$ for
   $0 < p_M < 1$), bounding each step's approximation error by a constant multiple of
   $(\ell - u) \mathcal{L}_{\mathrm{SE}}(\ell, \widehat{s}_\ell, s_\ell)$ via
   `uniform_hadamard_comparison` and `remask_hadamard_comparison`.

## Main declarations

- `Papers.arxiv_2608_23554.discreteKLDiv_estTimeCondProb_le`,
  `Papers.arxiv_2608_23554.discreteKLDiv_estTimeCondProb_uniform_le`,
  `Papers.arxiv_2608_23554.discreteKLDiv_estTimeCondProb_remask_le`.
- `Papers.arxiv_2608_23554.condLooKLDivUniform`,
  `Papers.arxiv_2608_23554.condLooKLDivRemask`,
  `Papers.arxiv_2608_23554.prop_main_approx_uniform`,
  `Papers.arxiv_2608_23554.prop_main_approx_remask`.
- `Papers.arxiv_2608_23554.thm_main_approx_uniform`,
  `Papers.arxiv_2608_23554.thm_main_approx_remask`.
- `Papers.arxiv_2608_23554.lem_approx_to_se_uniform`,
  `Papers.arxiv_2608_23554.lem_approx_to_se_remask`.

## Source correspondence

- `results.tex`:
  - `\label{lem:approx-to-se}` (lines 90–96): `lem_approx_to_se_uniform`,
    `lem_approx_to_se_remask`.
  - `\label{thm:main-approx}` (lines 99–106): `condLooKLDivUniform`, `condLooKLDivRemask`,
    `thm_main_approx_uniform`, `thm_main_approx_remask`.
- `appendix/proofs_main.tex`:
  - `\label{prop:main-approx}` (lines 343–349, proved in lines 441–474):
    `discreteKLDiv_estTimeCondProb_le`, `discreteKLDiv_estTimeCondProb_uniform_le`,
    `discreteKLDiv_estTimeCondProb_remask_le`, `prop_main_approx_uniform`,
    `prop_main_approx_remask`.
  - Proof of `\label{thm:main-approx}` (lines 351–358):
    `thm_main_approx_uniform`, `thm_main_approx_remask`.
  - Proof of `\label{lem:approx-to-se}` (lines 479–579):
    `lem_approx_to_se_uniform`, `lem_approx_to_se_remask`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset InformationTheory MeasureTheory Real
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_23554

/-! ### 1. Forward-Channel KL Contraction (`appendix/proofs_main.tex`, lines 465–468) -/

section KLContraction

private lemma klTerm_add_shared_le {a₁ b₁ c : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 < b₁) (hc : 0 ≤ c) :
    klTerm (a₁ + c) (b₁ + c) ≤ klTerm a₁ b₁ := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · have hconv := mul_klFun_div_add_le ha₁ hc_pos.le hb₁ hc_pos
    rw [div_self hc_pos.ne', klFun_one, mul_zero, add_zero] at hconv
    simpa only [← klTerm_eq_mul_klFun] using hconv

private lemma klTerm_mul_left {c a b : ℝ} (hc : 0 < c) :
    klTerm (c * a) (c * b) = c * klTerm a b := by
  rw [klTerm_def, klTerm_def, mul_div_mul_left a b hc.ne']
  ring

/-- **Forward-channel KL contraction (`appendix/proofs_main.tex`, lines 465–468)**:
for any distributions $p_0, \widehat{p}_0$ on a finite type $V$ ($\widehat{p}_0 > 0$), jump law
$\nu$, and $t \ge 0$, `discreteKLDiv (estTimeCondProb p0 nu t) (estTimeCondProb p0Hat nu t) ≤
Real.exp (-t) * discreteKLDiv p0 p0Hat`. -/
theorem discreteKLDiv_estTimeCondProb_le {V : Type*} [Fintype V]
    {p0 p0Hat nu : V → ℝ} {t : ℝ}
    (hp0_nn : ∀ b, 0 ≤ p0 b) (hp0_sum : ∑ b : V, p0 b = 1)
    (hp0Hat_pos : ∀ b, 0 < p0Hat b) (hp0Hat_sum : ∑ b : V, p0Hat b = 1)
    (hnu_nn : ∀ b, 0 ≤ nu b) (hnu_sum : ∑ b : V, nu b = 1) (ht : 0 ≤ t) :
    discreteKLDiv (estTimeCondProb p0 nu t) (estTimeCondProb p0Hat nu t) ≤
      Real.exp (-t) * discreteKLDiv p0 p0Hat := by
  have h1t : 0 ≤ 1 - Real.exp (-t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hp_pos : ∀ b : V, 0 < estTimeCondProb p0Hat nu t b := fun b ↦ by
    rw [estTimeCondProb_apply]
    exact add_pos_of_pos_of_nonneg (mul_pos (hp0Hat_pos b) hexp_pos)
      (mul_nonneg (hnu_nn b) h1t)
  rw [discreteKLDiv_eq_sum_klTerm
      (sum_estTimeCondProb hp0_sum hnu_sum t)
      (sum_estTimeCondProb hp0Hat_sum hnu_sum t) hp_pos,
    discreteKLDiv_eq_sum_klTerm hp0_sum hp0Hat_sum hp0Hat_pos, mul_sum]
  refine sum_le_sum fun b _ ↦ ?_
  rw [estTimeCondProb_apply, estTimeCondProb_apply,
    ← klTerm_mul_left hexp_pos, mul_comm (Real.exp (-t)) (p0 b),
    mul_comm (Real.exp (-t)) (p0Hat b)]
  exact klTerm_add_shared_le
    (mul_nonneg (hp0_nn b) hexp_pos.le)
    (mul_pos (hp0Hat_pos b) hexp_pos)
    (mul_nonneg (hnu_nn b) h1t)

/-- **Uniform KL contraction (`appendix/proofs_main.tex`, lines 465–468)**:
$\mathrm{KL}(p_t \| \widehat{p}_t) \le e^{-t} \mathrm{KL}(p_0 \| \widehat{p}_0)$ for $t \ge 0$. -/
theorem discreteKLDiv_estTimeCondProb_uniform_le (S : ℕ) [NeZero S]
    {p0 p0Hat : Fin S → ℝ} {t : ℝ}
    (hp0_nn : ∀ c, 0 ≤ p0 c) (hp0_sum : ∑ c : Fin S, p0 c = 1)
    (hp0Hat_pos : ∀ c, 0 < p0Hat c) (hp0Hat_sum : ∑ c : Fin S, p0Hat c = 1)
    (ht : 0 ≤ t) :
    discreteKLDiv (estTimeCondProb p0 (uniformNu S t) t)
        (estTimeCondProb p0Hat (uniformNu S t) t) ≤
      Real.exp (-t) * discreteKLDiv p0 p0Hat :=
  discreteKLDiv_estTimeCondProb_le hp0_nn hp0_sum hp0Hat_pos hp0Hat_sum
    (fun _ ↦ by rw [uniformNu_apply]; positivity) (sum_uniformNu S t) ht

/-- **Remasking KL contraction (`appendix/proofs_main.tex`, lines 465–468)**:
$\mathrm{KL}(p_t \| \widehat{p}_t) \le e^{-t} \mathrm{KL}(p_0 \| \widehat{p}_0)$ for $0 < p_M < 1$
and $t > 0$. -/
theorem discreteKLDiv_estTimeCondProb_remask_le (S : ℕ) [NeZero S] {pM t : ℝ}
    (hp0M : 0 < pM) (hp1M : pM < 1) (ht : 0 < t)
    {p0 p0Hat : Fin S → ℝ}
    (hp0_nn : ∀ c, 0 ≤ p0 c) (hp0_sum : ∑ c : Fin S, p0 c = 1)
    (hp0Hat_pos : ∀ c, 0 < p0Hat c) (hp0Hat_sum : ∑ c : Fin S, p0Hat c = 1) :
    discreteKLDiv (estTimeCondProb (remaskTokenLift p0) (remaskNu S pM t) t)
        (estTimeCondProb (remaskTokenLift p0Hat) (remaskNu S pM t) t) ≤
      Real.exp (-t) * discreteKLDiv p0 p0Hat := by
  have h1t : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hp_pos : ∀ b : RemaskState S,
      0 < estTimeCondProb (remaskTokenLift p0Hat) (remaskNu S pM t) t b := fun b ↦ by
    rw [estTimeCondProb_apply]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (remaskTokenLift_nonneg (fun c ↦ (hp0Hat_pos c).le) b) hexp_pos.le)
      (mul_pos (remaskNu_pos_of_lt_one_exact S hp0M hp1M ht b) h1t)
  rw [discreteKLDiv_eq_sum_klTerm
      (sum_estTimeCondProb ((sum_remaskTokenLift p0).trans hp0_sum) (sum_remaskNu S pM ht.ne') t)
      (sum_estTimeCondProb ((sum_remaskTokenLift p0Hat).trans hp0Hat_sum)
        (sum_remaskNu S pM ht.ne') t)
      hp_pos,
    discreteKLDiv_eq_sum_klTerm hp0_sum hp0Hat_sum hp0Hat_pos, mul_sum, sum_remaskState]
  have hrem :
      estTimeCondProb (remaskTokenLift p0) (remaskNu S pM t) t .remask =
        estTimeCondProb (remaskTokenLift p0Hat) (remaskNu S pM t) t .remask := by
    simp [estTimeCondProb_apply]
  have hmsk :
      estTimeCondProb (remaskTokenLift p0) (remaskNu S pM t) t .mask =
        estTimeCondProb (remaskTokenLift p0Hat) (remaskNu S pM t) t .mask := by
    simp [estTimeCondProb_apply]
  rw [hrem, klTerm_self, hmsk, klTerm_self, add_zero, add_zero]
  refine sum_le_sum fun c _ ↦ ?_
  rw [estTimeCondProb_apply, estTimeCondProb_apply, remaskTokenLift_token, remaskTokenLift_token,
    ← klTerm_mul_left hexp_pos, mul_comm (Real.exp (-t)) (p0 c),
    mul_comm (Real.exp (-t)) (p0Hat c)]
  exact klTerm_add_shared_le
    (mul_nonneg (hp0_nn c) hexp_pos.le)
    (mul_pos (hp0Hat_pos c) hexp_pos)
    (mul_nonneg (remaskNu_nonneg_of_pos_exact S hp0M.le hp1M.le ht (.token c)) h1t.le)

end KLContraction

/-! ### 2. Conditional LOO KL, Continuity Helpers, and Corollary 1 -/

section Corollary1AndTheorem3

variable {d : ℕ}

/-- Coordinate-$i$ conditional leave-one-out KL divergence between the true posterior
$\Pr(X_0^i = \cdot \mid X_\ell^{-i})$ and the denoiser $\widehat{\Pr}(X_0^i = \cdot \mid
X_\ell^{-i})$ under the uniform forward process at time $\ell$ (`results.tex`, line 105). -/
def condLooKLDivUniform (S : ℕ) (q0 : (Fin d → Fin S) → ℝ) (ℓ : ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ) (i : Fin d) : ℝ :=
  ∑ xMinus : {j : Fin d // j ≠ i} → Fin S,
    looMarginal (forwardMarginal q0 (fun _ ↦ uniformTransition S ℓ)) i xMinus *
      discreteKLDiv
        (twoTimeLooCondProb q0 (fun _ ↦ 1) (fun _ ↦ uniformTransition S ℓ) i xMinus)
        (p0Hat i xMinus)

/-- Definitional unfolding of `condLooKLDivUniform`. -/
lemma condLooKLDivUniform_def (S : ℕ) (q0 : (Fin d → Fin S) → ℝ) (ℓ : ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ) (i : Fin d) :
    condLooKLDivUniform S q0 ℓ p0Hat i =
      ∑ xMinus : {j : Fin d // j ≠ i} → Fin S,
        looMarginal (forwardMarginal q0 (fun _ ↦ uniformTransition S ℓ)) i xMinus *
          discreteKLDiv
            (twoTimeLooCondProb q0 (fun _ ↦ 1) (fun _ ↦ uniformTransition S ℓ) i xMinus)
            (p0Hat i xMinus) := by
  unfold condLooKLDivUniform; rfl

/-- Pointwise evaluation of `condLooKLDivUniform`. -/
@[simp, grind =]
lemma condLooKLDivUniform_apply (S : ℕ) (q0 : (Fin d → Fin S) → ℝ) (ℓ : ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ) (i : Fin d) :
    condLooKLDivUniform S q0 ℓ p0Hat i =
      ∑ xMinus : {j : Fin d // j ≠ i} → Fin S,
        looMarginal (forwardMarginal q0 (fun _ ↦ uniformTransition S ℓ)) i xMinus *
          discreteKLDiv
            (twoTimeLooCondProb q0 (fun _ ↦ 1) (fun _ ↦ uniformTransition S ℓ) i xMinus)
            (p0Hat i xMinus) := by
  rw [condLooKLDivUniform_def]

/-- Coordinate-$i$ conditional leave-one-out KL divergence between the true posterior
$\Pr(X_0^i = \cdot \mid X_\ell^{-i})$ on $[S]$ and the denoiser $\widehat{\Pr}(X_0^i = \cdot
\mid X_\ell^{-i})$ under the remasking forward process at time $\ell$ (`results.tex`, line 105). -/
def condLooKLDivRemask (S : ℕ) (pM : ℝ) (q0 : (Fin d → Fin S) → ℝ) (ℓ : ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (i : Fin d) : ℝ :=
  ∑ xMinus : {j : Fin d // j ≠ i} → RemaskState S,
    looMarginal (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM ℓ))
      i xMinus *
      discreteKLDiv
        (fun c : Fin S ↦
          twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ 1)
            (fun _ ↦ remaskTransition S pM ℓ) i xMinus (.token c))
        (p0Hat i xMinus)

/-- Definitional unfolding of `condLooKLDivRemask`. -/
lemma condLooKLDivRemask_def (S : ℕ) (pM : ℝ) (q0 : (Fin d → Fin S) → ℝ) (ℓ : ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (i : Fin d) :
    condLooKLDivRemask S pM q0 ℓ p0Hat i =
      ∑ xMinus : {j : Fin d // j ≠ i} → RemaskState S,
        looMarginal (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM ℓ))
          i xMinus *
          discreteKLDiv
            (fun c : Fin S ↦
              twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ 1)
                (fun _ ↦ remaskTransition S pM ℓ) i xMinus (.token c))
            (p0Hat i xMinus) := by
  unfold condLooKLDivRemask; rfl

/-- Pointwise evaluation of `condLooKLDivRemask`. -/
@[simp, grind =]
lemma condLooKLDivRemask_apply (S : ℕ) (pM : ℝ) (q0 : (Fin d → Fin S) → ℝ) (ℓ : ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (i : Fin d) :
    condLooKLDivRemask S pM q0 ℓ p0Hat i =
      ∑ xMinus : {j : Fin d // j ≠ i} → RemaskState S,
        looMarginal (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM ℓ))
          i xMinus *
          discreteKLDiv
            (fun c : Fin S ↦
              twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ 1)
                (fun _ ↦ remaskTransition S pM ℓ) i xMinus (.token c))
            (p0Hat i xMinus) := by
  rw [condLooKLDivRemask_def]

private lemma inv_one_sub_exp_neg_le_two_div_min {u : ℝ} (hu : 0 < u) :
    1 / (1 - Real.exp (-u)) ≤ 2 / min 1 u := by
  have h1u : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hem1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmin_ge : min 1 u / 2 ≤ 1 - Real.exp (-u) := by
    rcases le_total u 1 with hu1 | hu1
    · rw [min_eq_right hu1]
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
        (sub_nonneg.mpr hu1) hu.le (sub_add_cancel 1 u)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_neg_one] at hconv
      have hu_hem : u * Real.exp (-1) ≤ u * (1 / 2) := mul_le_mul_of_nonneg_left hem1 hu.le
      linarith
    · rw [min_eq_left hu1]
      have heu : Real.exp (-u) ≤ 1 / 2 := (Real.exp_le_exp.mpr (by linarith)).trans hem1
      linarith
  have hmin_pos : 0 < min 1 u := lt_min zero_lt_one hu
  rw [div_le_div_iff₀ h1u hmin_pos]
  linarith

private lemma coeff_exp_bound {C0 u t : ℝ} (hC0 : 0 ≤ C0) (hu : 0 < u) (hut : u ≤ t) :
    (1 + C0 / (1 - Real.exp (-t))) * Real.exp (-t) ≤
      2 * (1 + C0) * Real.exp (-u) / min 1 u := by
  have h1u : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h1t : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hexp_le : Real.exp (-t) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
  have h1u_le_1t : 1 - Real.exp (-u) ≤ 1 - Real.exp (-t) := by linarith
  have h1_le : 1 ≤ 1 / (1 - Real.exp (-t)) := by
    rw [le_div_iff₀ h1t, one_mul]
    linarith [Real.exp_pos (-t)]
  have hinv_le : 1 / (1 - Real.exp (-t)) ≤ 1 / (1 - Real.exp (-u)) :=
    one_div_le_one_div_of_le h1u h1u_le_1t
  have hstep1 : 1 + C0 / (1 - Real.exp (-t)) ≤ (1 + C0) / (1 - Real.exp (-u)) := by
    calc 1 + C0 / (1 - Real.exp (-t))
        ≤ 1 / (1 - Real.exp (-t)) + C0 / (1 - Real.exp (-t)) := by linarith
      _ = (1 + C0) * (1 / (1 - Real.exp (-t))) := by ring
      _ ≤ (1 + C0) * (1 / (1 - Real.exp (-u))) := mul_le_mul_of_nonneg_left hinv_le (by linarith)
      _ = (1 + C0) / (1 - Real.exp (-u)) := by ring
  have hstep2 : (1 + C0 / (1 - Real.exp (-t))) * Real.exp (-t) ≤
      (1 + C0) * Real.exp (-u) * (1 / (1 - Real.exp (-u))) := by
    calc (1 + C0 / (1 - Real.exp (-t))) * Real.exp (-t)
        ≤ ((1 + C0) / (1 - Real.exp (-u))) * Real.exp (-u) :=
          mul_le_mul hstep1 hexp_le (Real.exp_pos _).le (div_nonneg (by linarith) h1u.le)
      _ = (1 + C0) * Real.exp (-u) * (1 / (1 - Real.exp (-u))) := by ring
  have hstep3 := mul_le_mul_of_nonneg_left (inv_one_sub_exp_neg_le_two_div_min hu)
    (mul_nonneg (by linarith : 0 ≤ 1 + C0) (Real.exp_pos (-u)).le)
  calc (1 + C0 / (1 - Real.exp (-t))) * Real.exp (-t)
      ≤ (1 + C0) * Real.exp (-u) * (1 / (1 - Real.exp (-u))) := hstep2
    _ ≤ (1 + C0) * Real.exp (-u) * (2 / min 1 u) := hstep3
    _ = 2 * (1 + C0) * Real.exp (-u) / min 1 u := by ring

/-- Nonnegativity and unit-sum properties of the initial uniform leave-one-out conditional
distribution $\Pr(X_0^i = \cdot \mid X_\ell^{-i})$. -/
theorem twoTimeLooCondProb_uniform_init_nonneg (S : ℕ) [NeZero S]
    {q0 : (Fin d → Fin S) → ℝ} (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → Fin S) :
    (∀ c : Fin S,
      0 ≤ twoTimeLooCondProb q0 (fun _ ↦ 1) (fun _ ↦ uniformTransition S ℓ) i xMinus c) ∧
    ∑ c : Fin S,
      twoTimeLooCondProb q0 (fun _ ↦ 1) (fun _ ↦ uniformTransition S ℓ) i xMinus c = 1 := by
  have h1_row : ∀ a : Fin S, ∑ c : Fin S, (1 : Matrix (Fin S) (Fin S) ℝ) a c = 1 := fun a ↦ by
    simp [Matrix.one_apply]
  have hPℓ_row : ∀ a : Fin S, ∑ c : Fin S, uniformTransition S ℓ a c = 1 :=
    sum_uniformTransition_row S ℓ
  have h1Pℓ : (fun _ : Fin d ↦ (1 : Matrix (Fin S) (Fin S) ℝ) * uniformTransition S ℓ) =
      fun _ ↦ uniformTransition S ℓ := funext fun _ ↦ Matrix.one_mul _
  have hqℓ_pos := forwardMarginal_uniform_pos S hq0_nn hq0_sum hℓ
  have hmarg_pos :
      0 < looMarginal (forwardMarginal q0 (fun _ ↦ uniformTransition S ℓ)) i xMinus := by
    rw [looMarginal_def]
    exact sum_pos (fun c _ ↦ hqℓ_pos (insertCoord i xMinus c)) Finset.univ_nonempty
  refine ⟨fun c ↦ ?_, ?_⟩
  · rw [twoTimeLooCondProb_eq_div_looMarginal q0 i h1_row hPℓ_row xMinus c, h1Pℓ]
    refine div_nonneg ?_ hmarg_pos.le
    rw [twoTimeLooJoint_def]
    refine sum_nonneg fun x0 _ ↦ mul_nonneg (mul_nonneg (hq0_nn x0) ?_) ?_
    · by_cases hx : x0 i = c
      · simp [Matrix.one_apply, hx]
      · simp [Matrix.one_apply_ne hx]
    · refine prod_nonneg fun j _ ↦ ?_
      rw [Matrix.one_mul]
      exact uniformTransition_nonneg S hℓ.le _ _
  · refine sum_twoTimeLooCondProb q0 i h1_row hPℓ_row xMinus ?_
    rw [h1Pℓ]
    exact hmarg_pos.ne'

private lemma continuousOn_sum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (S : Set α)
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma looMarginal_nonneg' {V : Type*} [Fintype V] {p : (Fin d → V) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → V) :
    0 ≤ looMarginal p i xMinus := by
  rw [looMarginal_def]
  exact sum_nonneg fun c _ ↦ hp (insertCoord i xMinus c)

private lemma continuousOn_kl_add_inflow_bregmanIS {V : Type*} [Fintype V]
    {u ℓ : ℝ} (uFun vFun inflowFun : ℝ → V → ℝ)
    (hu_cont : ∀ b, ContinuousOn (fun t ↦ uFun t b) (Set.Icc u ℓ))
    (hv_cont : ∀ b, ContinuousOn (fun t ↦ vFun t b) (Set.Icc u ℓ))
    (hin_cont : ∀ b, ContinuousOn (fun t ↦ inflowFun t b) (Set.Icc u ℓ))
    (hu_pos : ∀ t ∈ Set.Icc u ℓ, ∀ b, 0 < uFun t b)
    (hv_pos : ∀ t ∈ Set.Icc u ℓ, ∀ b, 0 < vFun t b) :
    ContinuousOn
      (fun t ↦ discreteKLDiv (uFun t) (vFun t) +
        ∑ b : V, inflowFun t b * bregmanIS (uFun t b) (vFun t b))
      (Set.Icc u ℓ) := by
  have hlog : ∀ b : V,
      ContinuousOn (fun t ↦ Real.log (uFun t b / vFun t b)) (Set.Icc u ℓ) := fun b ↦
    ContinuousOn.log ((hu_cont b).div (hv_cont b) fun t ht ↦ (hv_pos t ht b).ne')
      fun t ht ↦ (div_pos (hu_pos t ht b) (hv_pos t ht b)).ne'
  have hkl : ContinuousOn (fun t ↦ discreteKLDiv (uFun t) (vFun t)) (Set.Icc u ℓ) := by
    simp_rw [discreteKLDiv_eq_sum]
    exact continuousOn_sum univ _ _ fun b _ ↦ (hu_cont b).mul (hlog b)
  have his : ContinuousOn
      (fun t ↦ ∑ b : V, inflowFun t b * bregmanIS (uFun t b) (vFun t b)) (Set.Icc u ℓ) := by
    simp_rw [bregmanIS_def]
    refine continuousOn_sum univ _ _ fun b _ ↦ (hin_cont b).mul ?_
    exact (((hu_cont b).div (hv_cont b) fun t ht ↦ (hv_pos t ht b).ne').sub
      continuousOn_const).sub (hlog b)
  exact hkl.add his

private lemma continuousOn_sum_klTerm_add_inflow_bregmanIS {V : Type*} [Fintype V]
    {u ℓ : ℝ} (uFun vFun inflowFun : ℝ → V → ℝ)
    (hu_cont : ∀ b, ContinuousOn (fun t ↦ uFun t b) (Set.Icc u ℓ))
    (hv_cont : ∀ b, ContinuousOn (fun t ↦ vFun t b) (Set.Icc u ℓ))
    (hin_cont : ∀ b, ContinuousOn (fun t ↦ inflowFun t b) (Set.Icc u ℓ))
    (hu_pos : ∀ t ∈ Set.Icc u ℓ, ∀ b, 0 < uFun t b)
    (hv_pos : ∀ t ∈ Set.Icc u ℓ, ∀ b, 0 < vFun t b) :
    ContinuousOn
      (fun t ↦ ∑ b : V,
        (klTerm (uFun t b) (vFun t b) + inflowFun t b * bregmanIS (uFun t b) (vFun t b)))
      (Set.Icc u ℓ) := by
  have hlog : ∀ b : V,
      ContinuousOn (fun t ↦ Real.log (uFun t b / vFun t b)) (Set.Icc u ℓ) := fun b ↦
    ContinuousOn.log ((hu_cont b).div (hv_cont b) fun t ht ↦ (hv_pos t ht b).ne')
      fun t ht ↦ (div_pos (hu_pos t ht b) (hv_pos t ht b)).ne'
  refine continuousOn_sum univ _ _ fun b _ ↦ ContinuousOn.add ?_ ?_
  · have hkl : ContinuousOn
        (fun t ↦ uFun t b * Real.log (uFun t b / vFun t b) - uFun t b + vFun t b)
        (Set.Icc u ℓ) :=
      (((hu_cont b).mul (hlog b)).sub (hu_cont b)).add (hv_cont b)
    refine hkl.congr fun t ht ↦ ?_
    exact klTerm_eq_of_ne_zero (uFun t b) (hv_pos t ht b).ne'
  · refine (hin_cont b).mul ?_
    simp_rw [bregmanIS_def]
    exact (((hu_cont b).div (hv_cont b) fun t ht ↦ (hv_pos t ht b).ne').sub
      continuousOn_const).sub (hlog b)

private lemma continuousOn_uniform_estTimeCondProb (S : ℕ) (p0 : Fin S → ℝ) (u ℓ : ℝ)
    (b : Fin S) :
    ContinuousOn (fun t ↦ estTimeCondProb p0 (uniformNu S t) t b) (Set.Icc u ℓ) := by
  simp only [estTimeCondProb_apply, uniformNu_apply]
  fun_prop

private lemma continuousOn_remaskNu (S : ℕ) (pM : ℝ) {u ℓ : ℝ} (hu : 0 < u)
    (b : RemaskState S) :
    ContinuousOn (fun t ↦ remaskNu S pM t b) (Set.Icc u ℓ) := by
  have h1 : ContinuousOn (fun t : ℝ ↦ (1 - Real.exp (-t))⁻¹) (Set.Icc u ℓ) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le hu ht.1
    exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  cases b with
  | token c =>
    simp_rw [remaskNu_token]
    exact h1.mul (by fun_prop)
  | remask =>
    simp_rw [remaskNu_remask]
    exact h1.mul (by fun_prop)
  | mask =>
    simp_rw [remaskNu_mask]
    exact h1.mul (by fun_prop)

private lemma continuousOn_remask_estTimeCondProb (S : ℕ) (pM : ℝ) (p0 : Fin S → ℝ)
    {u ℓ : ℝ} (hu : 0 < u) (b : RemaskState S) :
    ContinuousOn
      (fun t ↦ estTimeCondProb (remaskTokenLift p0) (remaskNu S pM t) t b)
      (Set.Icc u ℓ) := by
  simp only [estTimeCondProb_apply]
  exact (continuousOn_const.mul (by fun_prop)).add
    ((continuousOn_remaskNu S pM hu b).mul (by fun_prop))

private lemma continuousOn_remaskInflow (S : ℕ) (pM u ℓ : ℝ) (b : RemaskState S) :
    ContinuousOn (fun t ↦ remaskInflow S pM t b) (Set.Icc u ℓ) := by
  cases b with
  | token c => simp_rw [remaskInflow_token]; fun_prop
  | remask => simp_rw [remaskInflow_remask]; fun_prop
  | mask => simp_rw [remaskInflow_mask]; fun_prop

private lemma estTimeCondProb_uniform_pos (S : ℕ) [NeZero S]
    {p0 : Fin S → ℝ} (hp0 : ∀ c, 0 ≤ p0 c) {t : ℝ} (ht : 0 < t) (b : Fin S) :
    0 < estTimeCondProb p0 (uniformNu S t) t b := by
  have h1t : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hS_inv : 0 < (S : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne S)))
  rw [estTimeCondProb_apply, uniformNu_apply]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (hp0 b) (Real.exp_pos _).le) (mul_pos hS_inv h1t)

private lemma estTimeCondProb_remask_pos (S : ℕ) [NeZero S] {pM : ℝ}
    (hp0 : 0 < pM) (hp1 : pM < 1) {p0 : Fin S → ℝ} (hp0_nn : ∀ c, 0 ≤ p0 c)
    {t : ℝ} (ht : 0 < t) (b : RemaskState S) :
    0 < estTimeCondProb (remaskTokenLift p0) (remaskNu S pM t) t b := by
  have h1t : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [estTimeCondProb_apply]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (remaskTokenLift_nonneg hp0_nn b) (Real.exp_pos _).le)
    (mul_pos (remaskNu_pos_of_lt_one_exact S hp0 hp1 ht b) h1t)

private lemma intervalIntegrable_double_sum {ι₁ : Type*} {ι₂ : ι₁ → Type*}
    [Fintype ι₁] [∀ i, Fintype (ι₂ i)]
    {u ℓ : ℝ} (huℓ : u ≤ ℓ) (w : ∀ i, ι₂ i → ℝ) (g : ∀ i, ι₂ i → ℝ → ℝ)
    (hg : ∀ i xMinus, ContinuousOn (g i xMinus) (Set.Icc u ℓ)) :
    IntervalIntegrable (fun t ↦ ∑ i : ι₁, ∑ xMinus : ι₂ i, w i xMinus * g i xMinus t)
      volume u ℓ := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le huℓ]
  exact continuousOn_sum univ _ _ fun i _ ↦
    continuousOn_sum univ _ _ fun xMinus _ ↦ continuousOn_const.mul (hg i xMinus)

private lemma intervalIntegrable_uniform_approx (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    {u ℓ : ℝ} (hu : 0 < u) (huℓ : u ≤ ℓ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ)
    (hp0Hat_nn : ∀ i xMinus c, 0 ≤ p0Hat i xMinus c) :
    let P := fun r (_ : Fin d) ↦ uniformTransition S r
    let pHat := fun t i xMinus ↦ estTimeCondProb (p0Hat i xMinus) (uniformNu S t) t
    IntervalIntegrable
      (fun t ↦ ∑ i : Fin d, ∑ xMinus : {j : Fin d // j ≠ i} → Fin S,
        looMarginal (forwardMarginal q0 (P ℓ)) i xMinus *
          (discreteKLDiv (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus)
              (pHat t i xMinus) +
            ∑ b : Fin S, uniformInflow S t b *
              bregmanIS (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus b)
                (pHat t i xMinus b)))
      volume u ℓ := by
  intro P pHat
  refine intervalIntegrable_double_sum huℓ _ _ fun i xMinus ↦ ?_
  let p0True := twoTimeLooCondProb q0 (fun _ ↦ 1) (fun _ ↦ uniformTransition S ℓ) i xMinus
  obtain ⟨hp0_nn, _⟩ :=
    twoTimeLooCondProb_uniform_init_nonneg S hq0_nn hq0_sum (lt_of_lt_of_le hu huℓ) i xMinus
  let uFun : ℝ → Fin S → ℝ := fun t ↦ estTimeCondProb p0True (uniformNu S t) t
  have hcont := continuousOn_kl_add_inflow_bregmanIS uFun (fun t ↦ pHat t i xMinus)
    (uniformInflow S)
    (continuousOn_uniform_estTimeCondProb S p0True u ℓ)
    (continuousOn_uniform_estTimeCondProb S (p0Hat i xMinus) u ℓ)
    (fun b ↦ by simp_rw [uniformInflow_apply]; fun_prop)
    (fun t ht b ↦ estTimeCondProb_uniform_pos S hp0_nn (lt_of_lt_of_le hu ht.1) b)
    (fun t ht b ↦ estTimeCondProb_uniform_pos S (hp0Hat_nn i xMinus) (lt_of_lt_of_le hu ht.1) b)
  refine hcont.congr fun t ht ↦ ?_
  have hu_eq : twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus = uFun t := by
    ext b
    exact twoTimeLooCondProb_uniform_eq S hq0_nn hq0_sum t ℓ (lt_of_lt_of_le hu ht.1) ht.2
      i xMinus b
  rw [hu_eq]

private lemma intervalIntegrable_remask_token_approx (S : ℕ) [NeZero S] {pM : ℝ}
    (hp0 : 0 < pM) (hp1 : pM < 1)
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    {u ℓ : ℝ} (hu : 0 < u) (huℓ : u ≤ ℓ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_nn : ∀ i xMinus c, 0 ≤ p0Hat i xMinus c) :
    let P := fun r (_ : Fin d) ↦ remaskTransition S pM r
    let pHat := fun t i xMinus ↦
      estTimeCondProb (remaskTokenLift (p0Hat i xMinus)) (remaskNu S pM t) t
    IntervalIntegrable
      (fun t ↦ ∑ i : Fin d, ∑ xMinus : {j : Fin d // j ≠ i} → RemaskState S,
        looMarginal (forwardMarginal (remaskLiftDist q0) (P ℓ)) i xMinus *
          ∑ c : Fin S,
            (klTerm (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus
                (.token c)) (pHat t i xMinus (.token c)) +
              remaskInflow S pM t (.token c) *
                bregmanIS
                  (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus (.token c))
                  (pHat t i xMinus (.token c))))
      volume u ℓ := by
  intro P pHat
  refine intervalIntegrable_double_sum huℓ _ _ fun i xMinus ↦ ?_
  let p0True : Fin S → ℝ := fun c ↦
    twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ 1) (P ℓ) i xMinus (.token c)
  obtain ⟨_, hp0_nn, _⟩ :=
    twoTimeLooCondProb_remask_init_props S hp0 hp1 (lt_of_lt_of_le hu huℓ) hq0_nn hq0_sum i xMinus
  let uFun : ℝ → Fin S → ℝ := fun t c ↦
    estTimeCondProb (remaskTokenLift p0True) (remaskNu S pM t) t (.token c)
  have hcont := continuousOn_sum_klTerm_add_inflow_bregmanIS uFun
    (fun t c ↦ pHat t i xMinus (.token c))
    (fun t c ↦ remaskInflow S pM t (.token c))
    (fun c ↦ continuousOn_remask_estTimeCondProb S pM p0True hu (.token c))
    (fun c ↦ continuousOn_remask_estTimeCondProb S pM (p0Hat i xMinus) hu (.token c))
    (fun c ↦ continuousOn_remaskInflow S pM u ℓ (.token c))
    (fun t ht c ↦ estTimeCondProb_remask_pos S hp0 hp1 hp0_nn (lt_of_lt_of_le hu ht.1) (.token c))
    (fun t ht c ↦
      estTimeCondProb_remask_pos S hp0 hp1 (hp0Hat_nn i xMinus) (lt_of_lt_of_le hu ht.1)
        (.token c))
  refine hcont.congr fun t ht ↦ sum_congr rfl fun c _ ↦ ?_
  have hu_eq :
      twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus (.token c) = uFun t c :=
    twoTimeLooCondProb_remask_eq S hp0 hp1 (lt_of_lt_of_le hu ht.1) ht.2 hq0_nn hq0_sum
      i xMinus (.token c)
  rw [hu_eq]

private lemma intervalIntegrable_remask_approx (S : ℕ) [NeZero S] {pM : ℝ}
    (hp0 : 0 < pM) (hp1 : pM < 1)
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    {u ℓ : ℝ} (hu : 0 < u) (huℓ : u ≤ ℓ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_nn : ∀ i xMinus c, 0 ≤ p0Hat i xMinus c) :
    let P := fun r (_ : Fin d) ↦ remaskTransition S pM r
    let pHat := fun t i xMinus ↦
      estTimeCondProb (remaskTokenLift (p0Hat i xMinus)) (remaskNu S pM t) t
    IntervalIntegrable
      (fun t ↦ ∑ i : Fin d, ∑ xMinus : {j : Fin d // j ≠ i} → RemaskState S,
        looMarginal (forwardMarginal (remaskLiftDist q0) (P ℓ)) i xMinus *
          (discreteKLDiv (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus)
              (pHat t i xMinus) +
            ∑ b : RemaskState S, remaskInflow S pM t b *
              bregmanIS (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus b)
                (pHat t i xMinus b)))
      volume u ℓ := by
  intro P pHat
  refine intervalIntegrable_double_sum huℓ _ _ fun i xMinus ↦ ?_
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le hu huℓ
  let p0True : Fin S → ℝ := fun c ↦
    twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ 1) (P ℓ) i xMinus (.token c)
  obtain ⟨_, hp0_nn, _⟩ :=
    twoTimeLooCondProb_remask_init_props S hp0 hp1 hℓ_pos hq0_nn hq0_sum i xMinus
  let uFun : ℝ → RemaskState S → ℝ := fun t ↦
    estTimeCondProb (remaskTokenLift p0True) (remaskNu S pM t) t
  have hcont := continuousOn_kl_add_inflow_bregmanIS uFun (fun t ↦ pHat t i xMinus)
    (remaskInflow S pM)
    (continuousOn_remask_estTimeCondProb S pM p0True hu)
    (continuousOn_remask_estTimeCondProb S pM (p0Hat i xMinus) hu)
    (continuousOn_remaskInflow S pM u ℓ)
    (fun t ht b ↦ estTimeCondProb_remask_pos S hp0 hp1 hp0_nn (lt_of_lt_of_le hu ht.1) b)
    (fun t ht b ↦
      estTimeCondProb_remask_pos S hp0 hp1 (hp0Hat_nn i xMinus) (lt_of_lt_of_le hu ht.1) b)
  refine hcont.congr fun t ht ↦ ?_
  have hu_eq :
      twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus = uFun t := by
    ext b
    exact twoTimeLooCondProb_remask_eq S hp0 hp1 (lt_of_lt_of_le hu ht.1) ht.2 hq0_nn hq0_sum
      i xMinus b
  rw [hu_eq]

/-- **Corollary 1 (`\label{prop:main-approx}`, `appendix/proofs_main.tex`, lines 343–349 and
441–474) for the uniform process**:
for $0 < u \le \ell$ and strictly positive denoiser $\widehat{p}_0 > 0$,
$$\mathcal{L}_{\mathrm{approx}}^{(k)} \le
  \frac{4(\ell - u)}{\min(1, u)} \sum_{i \in [d]} e^{-u} \,
  \mathrm{KL}\bigl(\mu_{X_0^i} \,\|\, \widehat{\mu}_{X_0^i} \mid X_\ell^{-i}\bigr).$$ -/
theorem prop_main_approx_uniform (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    {u ℓ : ℝ} (hu : 0 < u) (huℓ : u ≤ ℓ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ)
    (hp0Hat_pos : ∀ i xMinus c, 0 < p0Hat i xMinus c)
    (hp0Hat_sum : ∀ i xMinus, ∑ c : Fin S, p0Hat i xMinus c = 1) :
    let P := fun r (_ : Fin d) ↦ uniformTransition S r
    let qJoint := fun t ↦ twoTimeJoint (forwardMarginal q0 (P t)) (P (ℓ - t))
    let sTilde := fun t xEll y x ↦ bayesOptScore q0 (P t) (P (ℓ - t)) xEll y x
    let pHat := fun t i xMinus ↦ estTimeCondProb (p0Hat i xMinus) (uniformNu S t) t
    let sHat := fun t xEll ↦ estScore (fun i _ ↦ pHat t i (eraseCoord xEll i))
    approxErrStep (fun _ ↦ uniformQtok S) qJoint sTilde sHat u ℓ ≤
      4 * ((ℓ - u) / min 1 u) *
        ∑ i : Fin d, Real.exp (-u) * condLooKLDivUniform S q0 ℓ p0Hat i := by
  intro P qJoint sTilde pHat sHat
  have hS_inv : 0 < (S : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne S)))
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le hu huℓ
  let F : ℝ → ℝ := fun t ↦
    ∑ i : Fin d, ∑ xMinus : {j : Fin d // j ≠ i} → Fin S,
      looMarginal (forwardMarginal q0 (P ℓ)) i xMinus *
        (discreteKLDiv (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus) (pHat t i xMinus) +
          ∑ b : Fin S, uniformInflow S t b *
            bregmanIS (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus b)
              (pHat t i xMinus b))
  have h_pt_bound : ∀ t ∈ Set.Icc u ℓ,
      F t ≤ (4 * Real.exp (-u) / min 1 u) * ∑ i : Fin d, condLooKLDivUniform S q0 ℓ p0Hat i := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hu ht.1
    have h1t : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hcoeff : (1 + 1 / (1 - Real.exp (-t))) * Real.exp (-t) ≤
        4 * Real.exp (-u) / min 1 u := by
      simpa only [show (2 : ℝ) * (1 + 1) = 4 by norm_num] using
        coeff_exp_bound zero_le_one hu ht.1
    dsimp only [F]
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [condLooKLDivUniform_apply, mul_sum]
    refine sum_le_sum fun xMinus _ ↦ ?_
    have hmarg_nn : 0 ≤ looMarginal (forwardMarginal q0 (P ℓ)) i xMinus :=
      looMarginal_nonneg'
        (fun x ↦ forwardMarginal_nonneg hq0_nn
          (fun _ a b ↦ uniformTransition_nonneg S hℓ_pos.le a b) x)
        i xMinus
    have hmarg_pos : 0 < looMarginal (forwardMarginal q0 (P ℓ)) i xMinus := by
      have hqℓ := forwardMarginal_uniform_pos S hq0_nn hq0_sum hℓ_pos
      rw [looMarginal_def]
      exact sum_pos (fun c _ ↦ hqℓ (insertCoord i xMinus c)) Finset.univ_nonempty
    obtain ⟨hp0_nn, hp0_sum⟩ :=
      twoTimeLooCondProb_uniform_init_nonneg S hq0_nn hq0_sum hℓ_pos i xMinus
    have hpTrue_eq : twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus =
        estTimeCondProb
          (twoTimeLooCondProb q0 (fun _ ↦ 1) (fun _ ↦ uniformTransition S ℓ) i xMinus)
          (uniformNu S t) t := by
      ext b
      exact twoTimeLooCondProb_uniform_eq S hq0_nn hq0_sum t ℓ ht_pos ht.2 i xMinus b
    have hpTrue_pos : ∀ b : Fin S, 0 < twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus b :=
      fun b ↦ by
        rw [hpTrue_eq]
        exact estTimeCondProb_uniform_pos S hp0_nn ht_pos b
    have hpHat_pos' : ∀ b : Fin S, 0 < pHat t i xMinus b := fun b ↦
      estTimeCondProb_uniform_pos S (fun c ↦ (hp0Hat_pos i xMinus c).le) ht_pos b
    have hP_fn : (fun j : Fin d ↦ P t j * P (ℓ - t) j) = P ℓ := by
      ext j a c
      rw [uniformTransition_mul, show t + (ℓ - t) = ℓ by ring]
    have hpTrue_sum : ∑ b : Fin S, twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus b = 1 := by
      refine sum_twoTimeLooCondProb q0 i (sum_uniformTransition_row S t)
        (sum_uniformTransition_row S (ℓ - t)) xMinus ?_
      rw [hP_fn]
      exact hmarg_pos.ne'
    have hpHat_sum' : ∑ b : Fin S, pHat t i xMinus b = 1 :=
      sum_estTimeCondProb (hp0Hat_sum i xMinus) (sum_uniformNu S t) t
    have his_le :
        (∑ b : Fin S, uniformInflow S t b *
          bregmanIS (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus b) (pHat t i xMinus b)) ≤
        (1 / (1 - Real.exp (-t))) *
          discreteKLDiv (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus) (pHat t i xMinus) := by
      rw [discreteKLDiv_eq_sum_klTerm hpTrue_sum hpHat_sum' hpHat_pos', mul_sum]
      refine sum_le_sum fun b _ ↦ ?_
      have hbr := bregmanIS_le_inv_min_mul_klTerm (hpTrue_pos b) (hpHat_pos' b)
      have hmin_pos : 0 < (1 - Real.exp (-t)) * (S : ℝ)⁻¹ := mul_pos h1t hS_inv
      have hmin_le : (1 - Real.exp (-t)) * (S : ℝ)⁻¹ ≤
          min (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus b) (pHat t i xMinus b) := by
        refine le_min ?_ ?_
        · rw [hpTrue_eq, estTimeCondProb_apply, uniformNu_apply]
          linarith [mul_nonneg (hp0_nn b) (Real.exp_pos (-t)).le]
        · dsimp only [pHat]
          rw [estTimeCondProb_apply, uniformNu_apply]
          linarith [mul_nonneg (hp0Hat_pos i xMinus b).le (Real.exp_pos (-t)).le]
      have hkl_nn := klTerm_nonneg (hpTrue_pos b).le (hpHat_pos' b)
      have hbr_le : bregmanIS (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus b)
          (pHat t i xMinus b) ≤
          ((1 - Real.exp (-t)) * (S : ℝ)⁻¹)⁻¹ *
            klTerm (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus b) (pHat t i xMinus b) :=
        hbr.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hmin_pos hmin_le) hkl_nn)
      have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne S)
      rw [uniformInflow_apply]
      calc (S : ℝ)⁻¹ * bregmanIS (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus b)
              (pHat t i xMinus b)
          ≤ (S : ℝ)⁻¹ * (((1 - Real.exp (-t)) * (S : ℝ)⁻¹)⁻¹ *
              klTerm (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus b) (pHat t i xMinus b)) :=
            mul_le_mul_of_nonneg_left hbr_le hS_inv.le
        _ = 1 / (1 - Real.exp (-t)) *
              klTerm (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus b) (pHat t i xMinus b) := by
            field_simp [hS_ne, hS_inv.ne', h1t.ne']
    have hkl_contract :
        discreteKLDiv (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus) (pHat t i xMinus) ≤
        Real.exp (-t) *
          discreteKLDiv
            (twoTimeLooCondProb q0 (fun _ ↦ 1) (fun _ ↦ uniformTransition S ℓ) i xMinus)
            (p0Hat i xMinus) := by
      rw [hpTrue_eq]
      exact discreteKLDiv_estTimeCondProb_uniform_le S hp0_nn hp0_sum (hp0Hat_pos i xMinus)
        (hp0Hat_sum i xMinus) ht_pos.le
    have hkl0_nn :
        0 ≤ discreteKLDiv
          (twoTimeLooCondProb q0 (fun _ ↦ 1) (fun _ ↦ uniformTransition S ℓ) i xMinus)
          (p0Hat i xMinus) :=
      discreteKLDiv_nonneg hp0_nn (fun c ↦ (hp0Hat_pos i xMinus c).le) hp0_sum
        (hp0Hat_sum i xMinus) (fun c hc ↦ absurd hc (hp0Hat_pos i xMinus c).ne')
    have hcomb :
        discreteKLDiv (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus) (pHat t i xMinus) +
          ∑ b : Fin S, uniformInflow S t b *
            bregmanIS (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus b) (pHat t i xMinus b) ≤
        4 * Real.exp (-u) / min 1 u *
          discreteKLDiv
            (twoTimeLooCondProb q0 (fun _ ↦ 1) (fun _ ↦ uniformTransition S ℓ) i xMinus)
            (p0Hat i xMinus) := by
      have h1 :
          discreteKLDiv (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus) (pHat t i xMinus) +
            ∑ b : Fin S, uniformInflow S t b *
              bregmanIS (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus b) (pHat t i xMinus b) ≤
          (1 + 1 / (1 - Real.exp (-t))) *
            discreteKLDiv (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus) (pHat t i xMinus) := by
        linarith
      have h2 := mul_le_mul_of_nonneg_left hkl_contract
        (by positivity : 0 ≤ 1 + 1 / (1 - Real.exp (-t)))
      have h3 := mul_le_mul_of_nonneg_right hcoeff hkl0_nn
      linarith
    calc looMarginal (forwardMarginal q0 (P ℓ)) i xMinus * _
        ≤ looMarginal (forwardMarginal q0 (P ℓ)) i xMinus *
            (4 * Real.exp (-u) / min 1 u *
              discreteKLDiv
                (twoTimeLooCondProb q0 (fun _ ↦ 1) (fun _ ↦ uniformTransition S ℓ) i xMinus)
                (p0Hat i xMinus)) := mul_le_mul_of_nonneg_left hcomb hmarg_nn
      _ = 4 * Real.exp (-u) / min 1 u *
            (looMarginal (forwardMarginal q0 (P ℓ)) i xMinus *
              discreteKLDiv
                (twoTimeLooCondProb q0 (fun _ ↦ 1) (fun _ ↦ uniformTransition S ℓ) i xMinus)
                (p0Hat i xMinus)) := by ring
  have hF_int : IntervalIntegrable F volume u ℓ :=
    intervalIntegrable_uniform_approx S q0 hq0_nn hq0_sum hu huℓ p0Hat
      fun i xMinus c ↦ (hp0Hat_pos i xMinus c).le
  rw [lem_approx_exact_uniform S q0 hq0_nn hq0_sum hu huℓ p0Hat
    (fun i xMinus c ↦ (hp0Hat_pos i xMinus c).le) hp0Hat_sum]
  exact (intervalIntegral.integral_mono_on huℓ hF_int intervalIntegrable_const h_pt_bound).trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul]; simp_rw [← mul_sum]; ring)

/-- **Corollary 1 (`\label{prop:main-approx}`, `appendix/proofs_main.tex`, lines 343–349 and
441–474) for the remasking process** ($0 < p_M < 1$):
for $0 < u \le \ell$ and strictly positive denoiser $\widehat{p}_0 > 0$,
$$\mathcal{L}_{\mathrm{approx}}^{(k)} \le
  \frac{6(\ell - u)}{\min(1, u)} \sum_{i \in [d]} e^{-u} \,
  \mathrm{KL}\bigl(\mu_{X_0^i} \,\|\, \widehat{\mu}_{X_0^i} \mid X_\ell^{-i}\bigr).$$ -/
theorem prop_main_approx_remask (S : ℕ) [NeZero S] {pM : ℝ} (hp0 : 0 < pM) (hp1 : pM < 1)
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    {u ℓ : ℝ} (hu : 0 < u) (huℓ : u ≤ ℓ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_pos : ∀ i xMinus c, 0 < p0Hat i xMinus c)
    (hp0Hat_sum : ∀ i xMinus, ∑ c : Fin S, p0Hat i xMinus c = 1) :
    let P := fun r (_ : Fin d) ↦ remaskTransition S pM r
    let qJoint := fun t ↦ twoTimeJoint (forwardMarginal (remaskLiftDist q0) (P t)) (P (ℓ - t))
    let sTilde := fun t xEll y x ↦ bayesOptScore (remaskLiftDist q0) (P t) (P (ℓ - t)) xEll y x
    let pHat := fun t i xMinus ↦
      estTimeCondProb (remaskTokenLift (p0Hat i xMinus)) (remaskNu S pM t) t
    let sHat := fun t xEll ↦ estScore (fun i _ ↦ pHat t i (eraseCoord xEll i))
    approxErrStep (fun _ ↦ remaskQtok S pM) qJoint sTilde sHat u ℓ ≤
      6 * ((ℓ - u) / min 1 u) *
        ∑ i : Fin d, Real.exp (-u) * condLooKLDivRemask S pM q0 ℓ p0Hat i := by
  intro P qJoint sTilde pHat sHat
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le hu huℓ
  let F : ℝ → ℝ := fun t ↦
    ∑ i : Fin d, ∑ xMinus : {j : Fin d // j ≠ i} → RemaskState S,
      looMarginal (forwardMarginal (remaskLiftDist q0) (P ℓ)) i xMinus *
        ∑ c : Fin S,
          (klTerm (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus (.token c))
              (pHat t i xMinus (.token c)) +
            remaskInflow S pM t (.token c) *
              bregmanIS
                (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus (.token c))
                (pHat t i xMinus (.token c)))
  have h_pt_bound : ∀ t ∈ Set.Icc u ℓ,
      F t ≤ (6 * Real.exp (-u) / min 1 u) *
        ∑ i : Fin d, condLooKLDivRemask S pM q0 ℓ p0Hat i := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hu ht.1
    have h1t : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hcoeff : (1 + 2 / (1 - Real.exp (-t))) * Real.exp (-t) ≤
        6 * Real.exp (-u) / min 1 u := by
      simpa only [show (2 : ℝ) * (1 + 2) = 6 by norm_num] using
        coeff_exp_bound (by norm_num : (0 : ℝ) ≤ 2) hu ht.1
    dsimp only [F]
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [condLooKLDivRemask_apply, mul_sum]
    refine sum_le_sum fun xMinus _ ↦ ?_
    have hmarg_nn :
        0 ≤ looMarginal (forwardMarginal (remaskLiftDist q0) (P ℓ)) i xMinus :=
      looMarginal_nonneg'
        (fun x ↦ forwardMarginal_nonneg (remaskLiftDist_nonneg hq0_nn)
          (fun _ a b ↦ remaskTransition_nonneg_of_pos S hp0.le hp1.le hℓ_pos.le a b) x)
        i xMinus
    let p0True : Fin S → ℝ := fun c ↦
      twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ 1) (P ℓ) i xMinus (.token c)
    obtain ⟨_, hp0_nn, hp0_sum⟩ :=
      twoTimeLooCondProb_remask_init_props S hp0 hp1 hℓ_pos hq0_nn hq0_sum i xMinus
    have hpTrue_eq :
        twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus =
        estTimeCondProb (remaskTokenLift p0True) (remaskNu S pM t) t := by
      ext b
      exact twoTimeLooCondProb_remask_eq S hp0 hp1 ht_pos ht.2 hq0_nn hq0_sum i xMinus b
    have hpTrue_pos : ∀ b : RemaskState S,
        0 < twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus b := fun b ↦ by
      rw [hpTrue_eq]
      exact estTimeCondProb_remask_pos S hp0 hp1 hp0_nn ht_pos b
    have hpHat_pos' : ∀ b : RemaskState S, 0 < pHat t i xMinus b := fun b ↦
      estTimeCondProb_remask_pos S hp0 hp1 (fun c ↦ (hp0Hat_pos i xMinus c).le) ht_pos b
    have hpTrue_sum :
        ∑ b : RemaskState S,
          twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus b = 1 := by
      rw [hpTrue_eq]
      exact sum_estTimeCondProb ((sum_remaskTokenLift p0True).trans hp0_sum)
        (sum_remaskNu S pM ht_pos.ne') t
    have hpHat_sum' : ∑ b : RemaskState S, pHat t i xMinus b = 1 :=
      sum_estTimeCondProb ((sum_remaskTokenLift (p0Hat i xMinus)).trans (hp0Hat_sum i xMinus))
        (sum_remaskNu S pM ht_pos.ne') t
    have hkl_tok_eq :
        (∑ c : Fin S,
          klTerm (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus (.token c))
            (pHat t i xMinus (.token c))) =
        discreteKLDiv (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus)
          (pHat t i xMinus) := by
      rw [discreteKLDiv_eq_sum_klTerm hpTrue_sum hpHat_sum' hpHat_pos', sum_remaskState]
      have hrem :
          twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus .remask =
            pHat t i xMinus .remask := by
        rw [hpTrue_eq]
        dsimp only [pHat]
        simp [estTimeCondProb_apply]
      have hmsk :
          twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus .mask =
            pHat t i xMinus .mask := by
        rw [hpTrue_eq]
        dsimp only [pHat]
        simp [estTimeCondProb_apply]
      rw [hrem, klTerm_self, hmsk, klTerm_self, add_zero, add_zero]
    have his_le :
        (∑ c : Fin S, remaskInflow S pM t (.token c) *
          bregmanIS
            (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus (.token c))
            (pHat t i xMinus (.token c))) ≤
        (2 / (1 - Real.exp (-t))) *
          discreteKLDiv (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus)
            (pHat t i xMinus) := by
      rw [← hkl_tok_eq, mul_sum]
      refine sum_le_sum fun c _ ↦ ?_
      have hnu_pos : 0 < remaskNu S pM t (.token c) :=
        remaskNu_pos_of_lt_one_exact S hp0 hp1 ht_pos (.token c)
      have hmin_pos : 0 < (1 - Real.exp (-t)) * remaskNu S pM t (.token c) :=
        mul_pos h1t hnu_pos
      have hmin_le : (1 - Real.exp (-t)) * remaskNu S pM t (.token c) ≤
          min
            (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus (.token c))
            (pHat t i xMinus (.token c)) := by
        refine le_min ?_ ?_
        · rw [hpTrue_eq, estTimeCondProb_apply, remaskTokenLift_token]
          linarith [mul_nonneg (hp0_nn c) (Real.exp_pos (-t)).le]
        · dsimp only [pHat]
          rw [estTimeCondProb_apply, remaskTokenLift_token]
          linarith [mul_nonneg (hp0Hat_pos i xMinus c).le (Real.exp_pos (-t)).le]
      have hbr := bregmanIS_le_inv_min_mul_klTerm
        (hpTrue_pos (.token c)) (hpHat_pos' (.token c))
      have hkl_nn := klTerm_nonneg (hpTrue_pos (.token c)).le (hpHat_pos' (.token c))
      have hbr_le :
          bregmanIS
            (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus (.token c))
            (pHat t i xMinus (.token c)) ≤
          ((1 - Real.exp (-t)) * remaskNu S pM t (.token c))⁻¹ *
            klTerm
              (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus (.token c))
              (pHat t i xMinus (.token c)) :=
        hbr.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hmin_pos hmin_le) hkl_nn)
      have hin_nn : 0 ≤ remaskInflow S pM t (.token c) := by
        rw [remaskInflow_token]
        have hρ_nn : 0 ≤ Real.sqrt (1 - pM) := Real.sqrt_nonneg _
        have hsh : 0 ≤ Real.sinh (t * Real.sqrt (1 - pM)) :=
          Real.sinh_nonneg_iff.mpr (mul_nonneg ht_pos.le hρ_nn)
        positivity
      have hin_le : remaskInflow S pM t (.token c) ≤ 2 * remaskNu S pM t (.token c) := by
        have hhalf := half_mul_remaskInflow_le_remaskNu S hp0.le ht_pos c
        linarith
      calc remaskInflow S pM t (.token c) *
            bregmanIS
              (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus (.token c))
              (pHat t i xMinus (.token c))
          ≤ remaskInflow S pM t (.token c) *
              (((1 - Real.exp (-t)) * remaskNu S pM t (.token c))⁻¹ *
                klTerm
                  (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus (.token c))
                  (pHat t i xMinus (.token c))) :=
            mul_le_mul_of_nonneg_left hbr_le hin_nn
        _ = (remaskInflow S pM t (.token c) /
              ((1 - Real.exp (-t)) * remaskNu S pM t (.token c))) *
              klTerm
                (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus (.token c))
                (pHat t i xMinus (.token c)) := by
            ring
        _ ≤ (2 / (1 - Real.exp (-t))) *
              klTerm
                (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus (.token c))
                (pHat t i xMinus (.token c)) := by
            refine mul_le_mul_of_nonneg_right ?_ hkl_nn
            rw [div_le_div_iff₀ hmin_pos h1t]
            calc remaskInflow S pM t (.token c) * (1 - Real.exp (-t))
                ≤ (2 * remaskNu S pM t (.token c)) * (1 - Real.exp (-t)) :=
                  mul_le_mul_of_nonneg_right hin_le h1t.le
              _ = 2 * ((1 - Real.exp (-t)) * remaskNu S pM t (.token c)) := by ring
    have hkl_contract :
        discreteKLDiv (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus)
          (pHat t i xMinus) ≤
        Real.exp (-t) * discreteKLDiv p0True (p0Hat i xMinus) := by
      rw [hpTrue_eq]
      exact discreteKLDiv_estTimeCondProb_remask_le S hp0 hp1 ht_pos hp0_nn hp0_sum
        (hp0Hat_pos i xMinus) (hp0Hat_sum i xMinus)
    have hkl0_nn : 0 ≤ discreteKLDiv p0True (p0Hat i xMinus) :=
      discreteKLDiv_nonneg hp0_nn (fun c ↦ (hp0Hat_pos i xMinus c).le) hp0_sum
        (hp0Hat_sum i xMinus) (fun c hc ↦ absurd hc (hp0Hat_pos i xMinus c).ne')
    have hcomb :
        (∑ c : Fin S,
          (klTerm (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus (.token c))
              (pHat t i xMinus (.token c)) +
            remaskInflow S pM t (.token c) *
              bregmanIS
                (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus (.token c))
                (pHat t i xMinus (.token c)))) ≤
        6 * Real.exp (-u) / min 1 u * discreteKLDiv p0True (p0Hat i xMinus) := by
      have h1 :
          (∑ c : Fin S,
            (klTerm (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus (.token c))
                (pHat t i xMinus (.token c)) +
              remaskInflow S pM t (.token c) *
                bregmanIS
                  (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus (.token c))
                  (pHat t i xMinus (.token c)))) ≤
          (1 + 2 / (1 - Real.exp (-t))) *
            discreteKLDiv (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus)
              (pHat t i xMinus) := by
        rw [sum_add_distrib, hkl_tok_eq]
        linarith
      have h2 := mul_le_mul_of_nonneg_left hkl_contract
        (by positivity : 0 ≤ 1 + 2 / (1 - Real.exp (-t)))
      have h3 := mul_le_mul_of_nonneg_right hcoeff hkl0_nn
      linarith
    calc looMarginal (forwardMarginal (remaskLiftDist q0) (P ℓ)) i xMinus * _
        ≤ looMarginal (forwardMarginal (remaskLiftDist q0) (P ℓ)) i xMinus *
            (6 * Real.exp (-u) / min 1 u * discreteKLDiv p0True (p0Hat i xMinus)) :=
          mul_le_mul_of_nonneg_left hcomb hmarg_nn
      _ = 6 * Real.exp (-u) / min 1 u *
            (looMarginal (forwardMarginal (remaskLiftDist q0) (P ℓ)) i xMinus *
              discreteKLDiv p0True (p0Hat i xMinus)) := by ring
  have hF_int : IntervalIntegrable F volume u ℓ :=
    intervalIntegrable_remask_token_approx S hp0 hp1 q0 hq0_nn hq0_sum hu huℓ p0Hat
      fun i xMinus c ↦ (hp0Hat_pos i xMinus c).le
  rw [lem_approx_exact_remask_token S hp0 hp1 q0 hq0_nn hq0_sum hu huℓ p0Hat
    (fun i xMinus c ↦ (hp0Hat_pos i xMinus c).le) hp0Hat_sum]
  exact (intervalIntegral.integral_mono_on huℓ hF_int intervalIntegrable_const h_pt_bound).trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul]; simp_rw [← mul_sum]; ring)

/-! ### 3. Theorem 3 (`\label{thm:main-approx}`, `results.tex`, lines 99–106) -/

private lemma grid_sub_pos {N : ℕ} {T : ℝ} {t : Fin (N + 1) → ℝ}
    (hTN : t (Fin.last N) < T) (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (k : Fin N) : 0 < T - t k.succ := by
  have hle : t k.succ ≤ t (Fin.last N) :=
    (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.le_last k.succ)
  linarith

private lemma grid_step_div_le {N : ℕ} {T κ : ℝ} {t : Fin (N + 1) → ℝ} {k : Fin N}
    (hu_pos : 0 < T - t k.succ) (hstep : t k.succ - t k.castSucc ≤ κ * min 1 (T - t k.succ)) :
    ((T - t k.castSucc) - (T - t k.succ)) / min 1 (T - t k.succ) ≤ κ := by
  rw [div_le_iff₀ (lt_min zero_lt_one hu_pos)]
  linarith

/-- **Theorem 3 (`\label{thm:main-approx}`, `results.tex`, lines 99–106;
`appendix/proofs_main.tex`, lines 351–358) for the uniform process**:
under the adaptive step-size condition $t_{k+1} - t_k \le \kappa \min(1, T - t_{k+1})$ along a
time grid $t : \mathrm{Fin}(N + 1) \to \mathbb{R}$ with $t_N < T$,
$$\sum_{k=0}^{N-1} \mathcal{L}_{\mathrm{approx}}^{(k)} \le
  4 \kappa \sum_{k=0}^{N-1} \sum_{i \in [d]} e^{-(T - t_{k+1})} \,
  \mathrm{KL}\bigl(\mu_{X_0^i} \,\|\, \widehat{\mu}_{X_0^i} \mid X_{T - t_k}^{-i}\bigr).$$ -/
theorem thm_main_approx_uniform (S : ℕ) [NeZero S] (N : ℕ) (T κ : ℝ)
    (t : Fin (N + 1) → ℝ)
    (hTN : t (Fin.last N) < T)
    (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (hstep : ∀ k : Fin N, t k.succ - t k.castSucc ≤ κ * min 1 (T - t k.succ))
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ)
    (hp0Hat_pos : ∀ k i xMinus c, 0 < p0Hat k i xMinus c)
    (hp0Hat_sum : ∀ k i xMinus, ∑ c : Fin S, p0Hat k i xMinus c = 1) :
    let P := fun r (_ : Fin d) ↦ uniformTransition S r
    let qJoint := fun k r ↦ twoTimeJoint (forwardMarginal q0 (P r)) (P ((T - t k.castSucc) - r))
    let sTilde := fun k r xEll y x ↦
      bayesOptScore q0 (P r) (P ((T - t k.castSucc) - r)) xEll y x
    let pHat := fun k r i xMinus ↦ estTimeCondProb (p0Hat k i xMinus) (uniformNu S r) r
    let sHat := fun k r xEll ↦ estScore (fun i _ ↦ pHat k r i (eraseCoord xEll i))
    (∑ k : Fin N,
      approxErrStep (fun _ ↦ uniformQtok S) (qJoint k) (sTilde k) (sHat k)
        (T - t k.succ) (T - t k.castSucc)) ≤
      4 * κ * ∑ k : Fin N, ∑ i : Fin d,
        Real.exp (-(T - t k.succ)) * condLooKLDivUniform S q0 (T - t k.castSucc) (p0Hat k) i := by
  intro P qJoint sTilde pHat sHat
  rw [mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  have hu_pos : 0 < T - t k.succ := grid_sub_pos hTN ht_mono k
  have h_le : T - t k.succ ≤ T - t k.castSucc := by linarith [ht_mono k]
  have hcor := prop_main_approx_uniform S q0 hq0_nn hq0_sum hu_pos h_le (p0Hat k)
    (hp0Hat_pos k) (hp0Hat_sum k)
  have hsum_nn : 0 ≤ ∑ i : Fin d,
      Real.exp (-(T - t k.succ)) * condLooKLDivUniform S q0 (T - t k.castSucc) (p0Hat k) i := by
    refine sum_nonneg fun i _ ↦ mul_nonneg (Real.exp_pos _).le ?_
    rw [condLooKLDivUniform_apply]
    refine sum_nonneg fun xMinus _ ↦ mul_nonneg ?_ ?_
    · have hℓ := lt_of_lt_of_le hu_pos h_le
      exact looMarginal_nonneg'
        (fun x ↦ forwardMarginal_nonneg hq0_nn
          (fun _ a b ↦ uniformTransition_nonneg S hℓ.le a b) x) i xMinus
    · obtain ⟨hp0_nn, hp0_sum⟩ := twoTimeLooCondProb_uniform_init_nonneg S hq0_nn hq0_sum
        (lt_of_lt_of_le hu_pos h_le) i xMinus
      exact discreteKLDiv_nonneg hp0_nn (fun c ↦ (hp0Hat_pos k i xMinus c).le) hp0_sum
        (hp0Hat_sum k i xMinus) (fun c hc ↦ absurd hc (hp0Hat_pos k i xMinus c).ne')
  have hdiv_le := grid_step_div_le hu_pos (hstep k)
  calc approxErrStep (fun _ ↦ uniformQtok S) (qJoint k) (sTilde k) (sHat k)
          (T - t k.succ) (T - t k.castSucc)
      ≤ 4 * (((T - t k.castSucc) - (T - t k.succ)) / min 1 (T - t k.succ)) *
          ∑ i : Fin d, Real.exp (-(T - t k.succ)) *
            condLooKLDivUniform S q0 (T - t k.castSucc) (p0Hat k) i := hcor
    _ ≤ 4 * κ *
          ∑ i : Fin d, Real.exp (-(T - t k.succ)) *
            condLooKLDivUniform S q0 (T - t k.castSucc) (p0Hat k) i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le (by norm_num)) hsum_nn

/-- **Theorem 3 (`\label{thm:main-approx}`, `results.tex`, lines 99–106;
`appendix/proofs_main.tex`, lines 351–358) for the remasking process** ($0 < p_M < 1$):
under the adaptive step-size condition $t_{k+1} - t_k \le \kappa \min(1, T - t_{k+1})$ along a
time grid $t : \mathrm{Fin}(N + 1) \to \mathbb{R}$ with $t_N < T$,
$$\sum_{k=0}^{N-1} \mathcal{L}_{\mathrm{approx}}^{(k)} \le
  6 \kappa \sum_{k=0}^{N-1} \sum_{i \in [d]} e^{-(T - t_{k+1})} \,
  \mathrm{KL}\bigl(\mu_{X_0^i} \,\|\, \widehat{\mu}_{X_0^i} \mid X_{T - t_k}^{-i}\bigr).$$ -/
theorem thm_main_approx_remask (S : ℕ) [NeZero S] {pM : ℝ} (hp0 : 0 < pM) (hp1 : pM < 1)
    (N : ℕ) (T κ : ℝ) (t : Fin (N + 1) → ℝ)
    (hTN : t (Fin.last N) < T)
    (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (hstep : ∀ k : Fin N, t k.succ - t k.castSucc ≤ κ * min 1 (T - t k.succ))
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_pos : ∀ k i xMinus c, 0 < p0Hat k i xMinus c)
    (hp0Hat_sum : ∀ k i xMinus, ∑ c : Fin S, p0Hat k i xMinus c = 1) :
    let P := fun r (_ : Fin d) ↦ remaskTransition S pM r
    let qJoint := fun k r ↦
      twoTimeJoint (forwardMarginal (remaskLiftDist q0) (P r)) (P ((T - t k.castSucc) - r))
    let sTilde := fun k r xEll y x ↦
      bayesOptScore (remaskLiftDist q0) (P r) (P ((T - t k.castSucc) - r)) xEll y x
    let pHat := fun k r i xMinus ↦
      estTimeCondProb (remaskTokenLift (p0Hat k i xMinus)) (remaskNu S pM r) r
    let sHat := fun k r xEll ↦ estScore (fun i _ ↦ pHat k r i (eraseCoord xEll i))
    (∑ k : Fin N,
      approxErrStep (fun _ ↦ remaskQtok S pM) (qJoint k) (sTilde k) (sHat k)
        (T - t k.succ) (T - t k.castSucc)) ≤
      6 * κ * ∑ k : Fin N, ∑ i : Fin d,
        Real.exp (-(T - t k.succ)) *
          condLooKLDivRemask S pM q0 (T - t k.castSucc) (p0Hat k) i := by
  intro P qJoint sTilde pHat sHat
  rw [mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  have hu_pos : 0 < T - t k.succ := grid_sub_pos hTN ht_mono k
  have h_le : T - t k.succ ≤ T - t k.castSucc := by linarith [ht_mono k]
  have hcor := prop_main_approx_remask S hp0 hp1 q0 hq0_nn hq0_sum hu_pos h_le (p0Hat k)
    (hp0Hat_pos k) (hp0Hat_sum k)
  have hsum_nn : 0 ≤ ∑ i : Fin d,
      Real.exp (-(T - t k.succ)) *
        condLooKLDivRemask S pM q0 (T - t k.castSucc) (p0Hat k) i := by
    refine sum_nonneg fun i _ ↦ mul_nonneg (Real.exp_pos _).le ?_
    rw [condLooKLDivRemask_apply]
    refine sum_nonneg fun xMinus _ ↦ mul_nonneg ?_ ?_
    · have hℓ := lt_of_lt_of_le hu_pos h_le
      exact looMarginal_nonneg'
        (fun x ↦ forwardMarginal_nonneg (remaskLiftDist_nonneg hq0_nn)
          (fun _ a b ↦ remaskTransition_nonneg_of_pos S hp0.le hp1.le hℓ.le a b) x) i xMinus
    · obtain ⟨_, hp0_nn, hp0_sum⟩ := twoTimeLooCondProb_remask_init_props S hp0 hp1
        (lt_of_lt_of_le hu_pos h_le) hq0_nn hq0_sum i xMinus
      exact discreteKLDiv_nonneg hp0_nn (fun c ↦ (hp0Hat_pos k i xMinus c).le) hp0_sum
        (hp0Hat_sum k i xMinus) (fun c hc ↦ absurd hc (hp0Hat_pos k i xMinus c).ne')
  have hdiv_le := grid_step_div_le hu_pos (hstep k)
  calc approxErrStep (fun _ ↦ remaskQtok S pM) (qJoint k) (sTilde k) (sHat k)
          (T - t k.succ) (T - t k.castSucc)
      ≤ 6 * (((T - t k.castSucc) - (T - t k.succ)) / min 1 (T - t k.succ)) *
          ∑ i : Fin d, Real.exp (-(T - t k.succ)) *
            condLooKLDivRemask S pM q0 (T - t k.castSucc) (p0Hat k) i := hcor
    _ ≤ 6 * κ *
          ∑ i : Fin d, Real.exp (-(T - t k.succ)) *
            condLooKLDivRemask S pM q0 (T - t k.castSucc) (p0Hat k) i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le (by norm_num)) hsum_nn

end Corollary1AndTheorem3

/-! ### 4. Proposition 4 (`\label{lem:approx-to-se}`, `results.tex`, lines 90–96) -/

section Proposition4

variable {d : ℕ}

/-- **Proposition 4 (`\label{lem:approx-to-se}`, `results.tex`, lines 90–96; proved in
`appendix/proofs_main.tex`, lines 479–542) for the uniform process**:
for $0 < u \le \ell$ satisfying $\ell - u \le \kappa \min(1, u)$ ($0 \le \kappa \le 1$),
$$\mathcal{L}_{\mathrm{approx}}^{(k)} \le
  25 (\ell - u) \, \mathcal{L}_{\mathrm{SE}}(\ell, \widehat{s}_\ell, s_\ell).$$ -/
theorem lem_approx_to_se_uniform (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    {u ℓ κ : ℝ} (hu : 0 < u) (huℓ : u ≤ ℓ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hstep : ℓ - u ≤ κ * min 1 u)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ)
    (hp0Hat_nn : ∀ i xMinus c, 0 ≤ p0Hat i xMinus c)
    (hp0Hat_sum : ∀ i xMinus, ∑ c : Fin S, p0Hat i xMinus c = 1) :
    let P := fun r (_ : Fin d) ↦ uniformTransition S r
    let qℓ := forwardMarginal q0 (P ℓ)
    let qJoint := fun t ↦ twoTimeJoint (forwardMarginal q0 (P t)) (P (ℓ - t))
    let sTilde := fun t xEll y x ↦ bayesOptScore q0 (P t) (P (ℓ - t)) xEll y x
    let pHat := fun t i xMinus ↦ estTimeCondProb (p0Hat i xMinus) (uniformNu S t) t
    let sHat := fun t xEll ↦ estScore (fun i _ ↦ pHat t i (eraseCoord xEll i))
    approxErrStep (fun _ ↦ uniformQtok S) qJoint sTilde sHat u ℓ ≤
      25 * (ℓ - u) *
        scoreEntropyLoss (productRateMatrix d (uniformQtok S)) qℓ
          (estScore (pHat ℓ)) (concreteScore qℓ) := by
  intro P qℓ qJoint sTilde pHat sHat
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le hu huℓ
  let F : ℝ → ℝ := fun t ↦
    ∑ i : Fin d, ∑ xMinus : {j : Fin d // j ≠ i} → Fin S,
      looMarginal qℓ i xMinus *
        (discreteKLDiv (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus) (pHat t i xMinus) +
          ∑ b : Fin S, uniformInflow S t b *
            bregmanIS (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus b)
              (pHat t i xMinus b))
  have h_pt_bound : ∀ t ∈ Set.Icc u ℓ,
      F t ≤ 25 * scoreEntropyLoss (productRateMatrix d (uniformQtok S)) qℓ
        (estScore (pHat ℓ)) (concreteScore qℓ) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hu ht.1
    have hse := scoreEntropyLoss_uniform_eq S q0 hq0_nn hq0_sum hℓ_pos p0Hat hp0Hat_nn hp0Hat_sum
    dsimp only [F]
    rw [show qℓ = forwardMarginal q0 (fun _ ↦ uniformTransition S ℓ) from rfl, hse, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_le_sum fun xMinus _ ↦ ?_
    have hmarg_nn : 0 ≤ looMarginal (forwardMarginal q0 (P ℓ)) i xMinus :=
      looMarginal_nonneg'
        (fun x ↦ forwardMarginal_nonneg hq0_nn
          (fun _ a b ↦ uniformTransition_nonneg S hℓ_pos.le a b) x)
        i xMinus
    let p0True := twoTimeLooCondProb q0 (fun _ ↦ 1) (fun _ ↦ uniformTransition S ℓ) i xMinus
    obtain ⟨hp0_nn, hp0_sum⟩ :=
      twoTimeLooCondProb_uniform_init_nonneg S hq0_nn hq0_sum hℓ_pos i xMinus
    have hp_t : twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus =
        estTimeCondProb p0True (uniformNu S t) t := by
      ext b
      exact twoTimeLooCondProb_uniform_eq S hq0_nn hq0_sum t ℓ ht_pos ht.2 i xMinus b
    have hp_ℓ :
        looCondProb (forwardMarginal q0 (fun _ ↦ uniformTransition S ℓ)) i xMinus =
          estTimeCondProb p0True (uniformNu S ℓ) ℓ := by
      ext b
      rw [← twoTimeLooCondProb_one_eq_looCondProb' q0 i (sum_uniformTransition_row S ℓ) xMinus b]
      have h1 :
          twoTimeLooCondProb q0 (fun _ ↦ uniformTransition S ℓ) (fun _ ↦ 1) i xMinus b =
            twoTimeLooCondProb q0 (fun _ ↦ uniformTransition S ℓ)
              (fun _ ↦ uniformTransition S (ℓ - ℓ)) i xMinus b := by
        simp [sub_self, uniformTransition_zero]
      rw [h1]
      exact twoTimeLooCondProb_uniform_eq S hq0_nn hq0_sum ℓ ℓ hℓ_pos le_rfl i xMinus b
    have hcomp := uniform_hadamard_comparison S hu ht.1 ht.2 hκ0 hκ1 hstep
      hp0_nn hp0_sum (hp0Hat_nn i xMinus) (hp0Hat_sum i xMinus)
    dsimp only at hcomp
    rw [← hp_t, ← hp_ℓ] at hcomp
    calc looMarginal (forwardMarginal q0 (fun _ ↦ uniformTransition S ℓ)) i xMinus *
          (discreteKLDiv (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus) (pHat t i xMinus) +
            ∑ b : Fin S, uniformInflow S t b *
              bregmanIS (twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i xMinus b)
                (pHat t i xMinus b))
        ≤ looMarginal (forwardMarginal q0 (fun _ ↦ uniformTransition S ℓ)) i xMinus *
            (25 *
              (discreteKLDiv
                  (looCondProb (forwardMarginal q0 (fun _ ↦ uniformTransition S ℓ)) i xMinus)
                  (pHat ℓ i xMinus) +
                ∑ b : Fin S, uniformInflow S ℓ b *
                  bregmanIS
                    (looCondProb (forwardMarginal q0 (fun _ ↦ uniformTransition S ℓ)) i xMinus b)
                    (pHat ℓ i xMinus b))) :=
          mul_le_mul_of_nonneg_left hcomp hmarg_nn
      _ = 25 *
            (looMarginal (forwardMarginal q0 (fun _ ↦ uniformTransition S ℓ)) i xMinus *
              (discreteKLDiv
                  (looCondProb (forwardMarginal q0 (fun _ ↦ uniformTransition S ℓ)) i xMinus)
                  (pHat ℓ i xMinus) +
                ∑ b : Fin S, uniformInflow S ℓ b *
                  bregmanIS
                    (looCondProb (forwardMarginal q0 (fun _ ↦ uniformTransition S ℓ)) i xMinus b)
                    (pHat ℓ i xMinus b))) := by ring
  have hF_int : IntervalIntegrable F volume u ℓ :=
    intervalIntegrable_uniform_approx S q0 hq0_nn hq0_sum hu huℓ p0Hat hp0Hat_nn
  rw [lem_approx_exact_uniform S q0 hq0_nn hq0_sum hu huℓ p0Hat hp0Hat_nn hp0Hat_sum]
  exact (intervalIntegral.integral_mono_on huℓ hF_int intervalIntegrable_const h_pt_bound).trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)

/-- **Proposition 4 (`\label{lem:approx-to-se}`, `results.tex`, lines 90–96; proved in
`appendix/proofs_main.tex`, lines 479–579) for the remasking process** ($0 < p_M < 1$):
for $0 < u \le \ell$ satisfying $\ell - u \le \kappa \min(1, u)$ ($0 \le \kappa \le 1$),
$$\mathcal{L}_{\mathrm{approx}}^{(k)} \le
  625 (\ell - u) \, \mathcal{L}_{\mathrm{SE}}(\ell, \widehat{s}_\ell, s_\ell).$$ -/
theorem lem_approx_to_se_remask (S : ℕ) [NeZero S] {pM : ℝ} (hp0 : 0 < pM) (hp1 : pM < 1)
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    {u ℓ κ : ℝ} (hu : 0 < u) (huℓ : u ≤ ℓ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hstep : ℓ - u ≤ κ * min 1 u)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_nn : ∀ i xMinus c, 0 ≤ p0Hat i xMinus c)
    (hp0Hat_sum : ∀ i xMinus, ∑ c : Fin S, p0Hat i xMinus c = 1) :
    let P := fun r (_ : Fin d) ↦ remaskTransition S pM r
    let qℓ := forwardMarginal (remaskLiftDist q0) (P ℓ)
    let qJoint := fun t ↦
      twoTimeJoint (forwardMarginal (remaskLiftDist q0) (P t)) (P (ℓ - t))
    let sTilde := fun t xEll y x ↦
      bayesOptScore (remaskLiftDist q0) (P t) (P (ℓ - t)) xEll y x
    let pHat := fun t i xMinus ↦
      estTimeCondProb (remaskTokenLift (p0Hat i xMinus)) (remaskNu S pM t) t
    let sHat := fun t xEll ↦ estScore (fun i _ ↦ pHat t i (eraseCoord xEll i))
    approxErrStep (fun _ ↦ remaskQtok S pM) qJoint sTilde sHat u ℓ ≤
      625 * (ℓ - u) *
        scoreEntropyLoss (productRateMatrix d (remaskQtok S pM)) qℓ
          (estScore (pHat ℓ)) (concreteScore qℓ) := by
  intro P qℓ qJoint sTilde pHat sHat
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le hu huℓ
  let F : ℝ → ℝ := fun t ↦
    ∑ i : Fin d, ∑ xMinus : {j : Fin d // j ≠ i} → RemaskState S,
      looMarginal qℓ i xMinus *
        (discreteKLDiv (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus)
            (pHat t i xMinus) +
          ∑ b : RemaskState S, remaskInflow S pM t b *
            bregmanIS (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus b)
              (pHat t i xMinus b))
  have h_pt_bound : ∀ t ∈ Set.Icc u ℓ,
      F t ≤ 625 * scoreEntropyLoss (productRateMatrix d (remaskQtok S pM)) qℓ
        (estScore (pHat ℓ)) (concreteScore qℓ) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hu ht.1
    have hse := scoreEntropyLoss_remask_eq S hp0 hp1 hℓ_pos q0 hq0_nn hq0_sum
      p0Hat hp0Hat_nn hp0Hat_sum
    dsimp only [F]
    rw [show qℓ = forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM ℓ) from rfl,
      hse, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_le_sum fun xMinus _ ↦ ?_
    have hmarg_nn :
        0 ≤ looMarginal (forwardMarginal (remaskLiftDist q0) (P ℓ)) i xMinus :=
      looMarginal_nonneg'
        (fun x ↦ forwardMarginal_nonneg (remaskLiftDist_nonneg hq0_nn)
          (fun _ a b ↦ remaskTransition_nonneg_of_pos S hp0.le hp1.le hℓ_pos.le a b) x)
        i xMinus
    let p0True : Fin S → ℝ := fun c ↦
      twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ 1) (P ℓ) i xMinus (.token c)
    obtain ⟨_, hp0_nn, hp0_sum⟩ :=
      twoTimeLooCondProb_remask_init_props S hp0 hp1 hℓ_pos hq0_nn hq0_sum i xMinus
    have hp_t :
        twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus =
          estTimeCondProb (remaskTokenLift p0True) (remaskNu S pM t) t := by
      ext b
      exact twoTimeLooCondProb_remask_eq S hp0 hp1 ht_pos ht.2 hq0_nn hq0_sum i xMinus b
    have hp_ℓ :
        looCondProb (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM ℓ))
            i xMinus =
          estTimeCondProb (remaskTokenLift p0True) (remaskNu S pM ℓ) ℓ := by
      ext b
      rw [← twoTimeLooCondProb_one_eq_looCondProb' (remaskLiftDist q0) i
        (sum_remaskTransition_row S pM ℓ) xMinus b]
      have h1 :
          twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM ℓ) (fun _ ↦ 1)
              i xMinus b =
            twoTimeLooCondProb (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM ℓ)
              (fun _ ↦ remaskTransition S pM (ℓ - ℓ)) i xMinus b := by
        simp [sub_self, remaskTransition_zero]
      rw [h1]
      exact twoTimeLooCondProb_remask_eq S hp0 hp1 hℓ_pos le_rfl hq0_nn hq0_sum i xMinus b
    have hcomp := remask_hadamard_comparison S hp0 hp1 hu ht.1 ht.2 hκ0 hκ1 hstep
      hp0_nn hp0_sum (hp0Hat_nn i xMinus) (hp0Hat_sum i xMinus)
    dsimp only at hcomp
    rw [← hp_t, ← hp_ℓ] at hcomp
    calc looMarginal (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM ℓ))
            i xMinus *
          (discreteKLDiv (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus)
              (pHat t i xMinus) +
            ∑ b : RemaskState S, remaskInflow S pM t b *
              bregmanIS (twoTimeLooCondProb (remaskLiftDist q0) (P t) (P (ℓ - t)) i xMinus b)
                (pHat t i xMinus b))
        ≤ looMarginal (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM ℓ))
              i xMinus *
            (625 *
              (discreteKLDiv
                  (looCondProb
                    (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM ℓ))
                    i xMinus)
                  (pHat ℓ i xMinus) +
                ∑ b : RemaskState S, remaskInflow S pM ℓ b *
                  bregmanIS
                    (looCondProb
                      (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM ℓ))
                      i xMinus b)
                    (pHat ℓ i xMinus b))) :=
          mul_le_mul_of_nonneg_left hcomp hmarg_nn
      _ = 625 *
            (looMarginal (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM ℓ))
                i xMinus *
              (discreteKLDiv
                  (looCondProb
                    (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM ℓ))
                    i xMinus)
                  (pHat ℓ i xMinus) +
                ∑ b : RemaskState S, remaskInflow S pM ℓ b *
                  bregmanIS
                    (looCondProb
                      (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM ℓ))
                      i xMinus b)
                    (pHat ℓ i xMinus b))) := by ring
  have hF_int : IntervalIntegrable F volume u ℓ :=
    intervalIntegrable_remask_approx S hp0 hp1 q0 hq0_nn hq0_sum hu huℓ p0Hat hp0Hat_nn
  rw [lem_approx_exact_remask S hp0 hp1 q0 hq0_nn hq0_sum hu huℓ p0Hat hp0Hat_nn hp0Hat_sum]
  exact (intervalIntegral.integral_mono_on huℓ hF_int intervalIntegrable_const h_pt_bound).trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)

end Proposition4

end Papers.arxiv_2608_23554
