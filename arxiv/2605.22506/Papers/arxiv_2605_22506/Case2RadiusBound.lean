module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyun Zhang, Zhen Yang, Haozhao Wang, Ru
   Zhang, Yongfeng Huang, "EnCAgg: Enhanced Clustering Aggregation for Robust Federated Learning
   against Dynamic Model Poisoning", arXiv:2605.22506, https://arxiv.org/abs/2605.22506.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22506.PCABound
public import Papers.arxiv_2605_22506.SmoothDescent
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linter.Style

/-!
# Section 5.2 Case 2 Radius Bounds, Counterexample, and Sharp `ℓ₂` Repair

This module formalizes Section 5.2 Case 2 ("Low-Intensity Malicious Gradients", `main.tex:541-604`)
of Zhang, Yang, Wang, Zhang, and Huang, *EnCAgg: Enhanced Clustering Aggregation for Robust
Federated Learning against Dynamic Model Poisoning* (`arXiv:2605.22506`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2605_22506.chainSum`, `Papers.arxiv_2605_22506.chainSumTight`: the
  chaining perturbation sums `S_γ` and `S_u` (`main.tex:551-556`).
* `Papers.arxiv_2605_22506.isotropicPerturbBound`,
  `Papers.arxiv_2605_22506.oppositeSignVec`,
  `Papers.arxiv_2605_22506.isotropicRadiusBound`: the isotropic coordinate-perturbation bound,
  opposite-sign direction vector `a = (a₁, …, a_d)`, and admissible radius upper bound
  (`main.tex:574-596`).
* `Papers.arxiv_2605_22506.inexactGradientDescent`: perturbed gradient descent sequence
  `w_{t+1} = w_t - η • g̃_t`.

## Main results

* `Papers.arxiv_2605_22506.chainSum_le`, `Papers.arxiv_2605_22506.weighted_chainSum_le`:
  exact algebraic upper bounds on `S_γ`, `S_u`, and `s * S_γ + S_u` (`main.tex:561-570`).
* `Papers.arxiv_2605_22506.isotropic_inner_eq`,
  `Papers.arxiv_2605_22506.isotropic_inner_nonneg_iff_ratio`,
  `Papers.arxiv_2605_22506.isotropic_inner_nonneg_iff_eps_le`,
  `Papers.arxiv_2605_22506.exists_nonneg_eps_isotropic_iff`: exact equivalence chain for the
  isotropic perturbation alignment criterion (`main.tex:579-601`).
* `Papers.arxiv_2605_22506.norm_div_sqrt_le_l2_sq_div_l1`: Cauchy–Schwarz explanation of the
  factor-of-`√d` discrepancy between isotropic and general `ℓ₂`-bounded perturbations.
* `Papers.arxiv_2605_22506.isotropic_radius_insufficient_for_l2_adversary`: concrete 8-sample,
  4-dimensional PCA counterexample (`λ₁ > λ₂ > λ₃ > λ₄ > 0`) satisfying `main.tex:594, 600` and
  Lemma 1 where a general `ℓ₂`-bounded malicious gradient achieves strictly negative inner product
  `⟪g_bb, g_bb + Δ⟫ = -1/2 < 0`.
* `Papers.arxiv_2605_22506.l2_alignment_of_pca_uniform_bound`,
  `Papers.arxiv_2605_22506.l2_alignment_of_pca_chain_bound`,
  `Papers.arxiv_2605_22506.exists_nonneg_eps_l2_iff`: sharp Cauchy–Schwarz `ℓ₂` repair wired
  directly to `pca_high_dim_dist_sq_le`.
* `Papers.arxiv_2605_22506.inexact_descent_step`,
  `Papers.arxiv_2605_22506.inexact_avg_grad_norm_sq_le`: `L`-smooth global convergence bound
  under bounded aggregation error `‖g̃_t - ∇ F (w_t)‖ ≤ err`.
-/

public section

open Finset NNReal
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2605_22506

section ChainSums

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hrhs : 0 ≤ Real.sqrt a + Real.sqrt b :=
    add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  rw [← Real.sqrt_sq hrhs]
  refine Real.sqrt_le_sqrt ?_
  have hprod : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
  calc
    a + b = Real.sqrt a ^ 2 + Real.sqrt b ^ 2 := by
      rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    _ ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by nlinarith

private lemma sum_Icc_nat_cast (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (i : ℝ) = (1 + (m : ℝ)) * (m : ℝ) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    push_cast
    ring

/-- Chain-sum perturbation quantity
`S_m = ∑_{i=1}^m √((i^2 ε^2 + 2(n-1)(d-1)λ₂) / d)` (`main.tex:553-554`),
representing `S_γ` at `m = ⌊γ⌋₊` and `S_u` at `m = u`. -/
noncomputable def chainSum (m n d : ℕ) (ε lam2 : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 m,
    Real.sqrt (((i : ℝ) ^ 2 * ε ^ 2 + 2 * ((n : ℝ) - 1) * ((d : ℝ) - 1) * lam2) / (d : ℝ))

/-- Tight chain-sum variant using `(d - 2)` from Lemma 1 (`main.tex:510`) instead of `(d - 1)`. -/
noncomputable def chainSumTight (m n d : ℕ) (ε lam2 : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 m,
    Real.sqrt (((i : ℝ) ^ 2 * ε ^ 2 + 2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) * lam2) / (d : ℝ))

/-- Since `d - 2 ≤ d - 1`, `chainSumTight ≤ chainSum` for `1 ≤ n`, `1 ≤ d`, and `0 ≤ lam2`. -/
theorem chainSumTight_le_chainSum (m : ℕ) {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (ε : ℝ) {lam2 : ℝ} (hlam : 0 ≤ lam2) :
    chainSumTight m n d ε lam2 ≤ chainSum m n d ε lam2 := by
  unfold chainSumTight chainSum
  refine Finset.sum_le_sum fun i _ ↦ Real.sqrt_le_sqrt ?_
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  refine div_le_div_of_nonneg_right ?_ hd_pos.le
  have hcoef : 0 ≤ 2 * ((n : ℝ) - 1) * lam2 := by positivity
  nlinarith

/-- **Section 5.2 Case 2 — Upper bound on `S_γ` and `S_u`** (`main.tex:561-562`):
for `1 ≤ n`, `1 ≤ d`, `0 ≤ ε`, `0 ≤ lam2`,
`chainSum m n d ε lam2 ≤ (1 + m) * m * ε / (2 * √d) + m * √(2 * (n - 1) * lam2)`. -/
theorem chainSum_le (m : ℕ) {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {ε lam2 : ℝ}
    (hε : 0 ≤ ε) (hlam : 0 ≤ lam2) :
    chainSum m n d ε lam2 ≤
      (1 + (m : ℝ)) * (m : ℝ) * ε / (2 * Real.sqrt (d : ℝ)) +
        (m : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * lam2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hdm1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    linarith
  have hterm : ∀ i ∈ Finset.Icc 1 m,
      Real.sqrt (((i : ℝ) ^ 2 * ε ^ 2 + 2 * ((n : ℝ) - 1) * ((d : ℝ) - 1) * lam2) / (d : ℝ)) ≤
        (i : ℝ) * ε / Real.sqrt (d : ℝ) + Real.sqrt (2 * ((n : ℝ) - 1) * lam2) := by
    intro i _
    have hsplit :
        ((i : ℝ) ^ 2 * ε ^ 2 + 2 * ((n : ℝ) - 1) * ((d : ℝ) - 1) * lam2) / (d : ℝ) =
          ((i : ℝ) ^ 2 * ε ^ 2) / (d : ℝ) +
            (2 * ((n : ℝ) - 1) * ((d : ℝ) - 1) * lam2) / (d : ℝ) :=
      add_div _ _ _
    rw [hsplit]
    have h1 := sqrt_add_le_sqrt_add_sqrt
      (a := ((i : ℝ) ^ 2 * ε ^ 2) / (d : ℝ))
      (b := (2 * ((n : ℝ) - 1) * ((d : ℝ) - 1) * lam2) / (d : ℝ))
      (div_nonneg (by positivity) hd_pos.le)
      (div_nonneg (by positivity) hd_pos.le)
    have hfirst : Real.sqrt (((i : ℝ) ^ 2 * ε ^ 2) / (d : ℝ)) =
        (i : ℝ) * ε / Real.sqrt (d : ℝ) := by
      rw [Real.sqrt_div (by positivity), ← mul_pow,
        Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg i) hε)]
    have hsecond :
        Real.sqrt ((2 * ((n : ℝ) - 1) * ((d : ℝ) - 1) * lam2) / (d : ℝ)) ≤
          Real.sqrt (2 * ((n : ℝ) - 1) * lam2) := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ hd_pos]
      have hcoef : 0 ≤ 2 * ((n : ℝ) - 1) * lam2 := by positivity
      nlinarith
    linarith
  calc
    chainSum m n d ε lam2
        ≤ ∑ i ∈ Finset.Icc 1 m,
            ((i : ℝ) * ε / Real.sqrt (d : ℝ) + Real.sqrt (2 * ((n : ℝ) - 1) * lam2)) :=
          Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.Icc 1 m, (i : ℝ)) * (ε / Real.sqrt (d : ℝ)) +
          (m : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * lam2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard : m + 1 - 1 = m := by omega
          rw [hcard]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (1 + (m : ℝ)) * (m : ℝ) * ε / (2 * Real.sqrt (d : ℝ)) +
          (m : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * lam2) := by
          rw [sum_Icc_nat_cast]
          ring

/-- **Section 5.2 Case 2 — Weighted Chain-Sum Bound `s * S_γ + S_u`** (`main.tex:568-570`):
when `κ = s * G + u` with `u ≤ G`,
`s * chainSum G n d ε lam2 + chainSum u n d ε lam2 ≤
  (1 + G) * κ * ε / (2 * √d) + κ * √(2 * (n - 1) * lam2)`. -/
theorem weighted_chainSum_le {s G u κ n d : ℕ} (hκ : κ = s * G + u) (hu : u ≤ G)
    (hn : 1 ≤ n) (hd : 1 ≤ d) {ε lam2 : ℝ} (hε : 0 ≤ ε) (hlam : 0 ≤ lam2) :
    (s : ℝ) * chainSum G n d ε lam2 + chainSum u n d ε lam2 ≤
      (1 + (G : ℝ)) * (κ : ℝ) * ε / (2 * Real.sqrt (d : ℝ)) +
        (κ : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * lam2) := by
  have hG := chainSum_le G hn hd hε hlam
  have hu' := chainSum_le u hn hd hε hlam
  have hcomb :
      (s : ℝ) * chainSum G n d ε lam2 + chainSum u n d ε lam2 ≤
        ((s : ℝ) * (G : ℝ) + (s : ℝ) * (G : ℝ) ^ 2 + (u : ℝ) + (u : ℝ) ^ 2) * ε /
            (2 * Real.sqrt (d : ℝ)) +
          ((s : ℝ) * (G : ℝ) + (u : ℝ)) * Real.sqrt (2 * ((n : ℝ) - 1) * lam2) := by
    have hs := mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg s)
    linarith [show (s : ℝ) * ((1 + (G : ℝ)) * (G : ℝ) * ε / (2 * Real.sqrt (d : ℝ)) +
        (G : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * lam2)) +
      ((1 + (u : ℝ)) * (u : ℝ) * ε / (2 * Real.sqrt (d : ℝ)) +
        (u : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * lam2)) =
      ((s : ℝ) * (G : ℝ) + (s : ℝ) * (G : ℝ) ^ 2 + (u : ℝ) + (u : ℝ) ^ 2) * ε /
          (2 * Real.sqrt (d : ℝ)) +
        ((s : ℝ) * (G : ℝ) + (u : ℝ)) * Real.sqrt (2 * ((n : ℝ) - 1) * lam2) by ring]
  have hκr : (κ : ℝ) = (s : ℝ) * (G : ℝ) + (u : ℝ) := by exact_mod_cast hκ
  have hid :
      (s : ℝ) * (G : ℝ) + (s : ℝ) * (G : ℝ) ^ 2 + (u : ℝ) + (u : ℝ) ^ 2 =
        (κ : ℝ) + (κ : ℝ) * (G : ℝ) + (u : ℝ) ^ 2 - (u : ℝ) * (G : ℝ) := by
    rw [hκr]
    ring
  have hrem : (u : ℝ) ^ 2 - (u : ℝ) * (G : ℝ) ≤ 0 := by
    have huG : (u : ℝ) ≤ (G : ℝ) := Nat.cast_le.mpr hu
    nlinarith [Nat.cast_nonneg (α := ℝ) u]
  have hdenom : 0 ≤ 2 * Real.sqrt (d : ℝ) := by positivity
  have hfrac :
      ((κ : ℝ) + (κ : ℝ) * (G : ℝ) + (u : ℝ) ^ 2 - (u : ℝ) * (G : ℝ)) * ε /
          (2 * Real.sqrt (d : ℝ)) ≤
        (1 + (G : ℝ)) * (κ : ℝ) * ε / (2 * Real.sqrt (d : ℝ)) := by
    refine div_le_div_of_nonneg_right ?_ hdenom
    nlinarith
  rw [hid, ← hκr] at hcomb
  linarith

end ChainSums

section IsotropicCriterion

/-- Isotropic coordinate-perturbation amplitude
`B_iso = (1 + G) * κ * ε / (2 * √d) + κ * √(2 * (n - 1) * lam2)` (`main.tex:574, 584`). -/
noncomputable def isotropicPerturbBound (G κ n d : ℕ) (ε lam2 : ℝ) : ℝ :=
  (1 + (G : ℝ)) * (κ : ℝ) * ε / (2 * Real.sqrt (d : ℝ)) +
    (κ : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * lam2)

/-- Opposite-sign vector `a = (a₁, …, a_d)` with `a_j = ±1` opposing every coordinate of `v`
(`main.tex:546, 571`). -/
noncomputable def oppositeSignVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ if 0 ≤ v j then (-1 : ℝ) else 1)

/-- Admissible radius upper bound from `main.tex:594-596`. -/
noncomputable def isotropicRadiusBound {d : ℕ} (g_bb : EuclideanSpace ℝ (Fin d))
    (G κ n : ℕ) (lam2 : ℝ) : ℝ :=
  ((∑ j : Fin d, g_bb j ^ 2) / (∑ j : Fin d, |g_bb j|)) *
      (2 * Real.sqrt (d : ℝ) / ((κ : ℝ) * (1 + (G : ℝ)))) -
    2 * Real.sqrt (2 * ((n : ℝ) - 1) * (d : ℝ) * lam2) / (1 + (G : ℝ))

/-- **Section 5.2 Case 2 — Inner-product expansion** (`main.tex:579 ↔ 584`):
`⟪g_bb, g_bb + B • oppositeSignVec g_bb⟫ = ∑ j, g_bb j ^ 2 - (∑ j, |g_bb j|) * B`. -/
theorem isotropic_inner_eq {d : ℕ} (g_bb : EuclideanSpace ℝ (Fin d)) (B : ℝ) :
    ⟪g_bb, g_bb + B • oppositeSignVec g_bb⟫ =
      (∑ j : Fin d, g_bb j ^ 2) - (∑ j : Fin d, |g_bb j|) * B := by
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  have hsq : ∑ j : Fin d, ‖g_bb j‖ ^ 2 = ∑ j : Fin d, g_bb j ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hsign : ⟪g_bb, oppositeSignVec g_bb⟫ = -(∑ j : Fin d, |g_bb j|) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, oppositeSignVec, WithLp.ofLp_toLp,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : 0 ≤ g_bb j
    · simp only [h, ite_true, abs_of_nonneg h]
      ring
    · push Not at h
      simp only [not_le.mpr h, ite_false, abs_of_neg h]
      ring
  rw [hsq, hsign]
  ring

private lemma sum_abs_pos_of_ne_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < ∑ j : Fin d, |v j| := by
  have hex : ∃ j : Fin d, v j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv
    ext j
    exact hall j
  rcases hex with ⟨j₀, hj₀⟩
  exact Finset.sum_pos' (fun j _ ↦ abs_nonneg (v j)) ⟨j₀, Finset.mem_univ j₀, abs_pos.mpr hj₀⟩

/-- **Section 5.2 Case 2 — Ratio characterization** (`main.tex:584 ↔ 589`):
for `g_bb ≠ 0`, `0 ≤ ⟪g_bb, g_bb + B • oppositeSignVec g_bb⟫` iff
`B ≤ (∑ j, g_bb j ^ 2) / (∑ j, |g_bb j|)`. -/
theorem isotropic_inner_nonneg_iff_ratio {d : ℕ} {g_bb : EuclideanSpace ℝ (Fin d)}
    (hg : g_bb ≠ 0) (B : ℝ) :
    0 ≤ ⟪g_bb, g_bb + B • oppositeSignVec g_bb⟫ ↔
      B ≤ (∑ j : Fin d, g_bb j ^ 2) / (∑ j : Fin d, |g_bb j|) := by
  have hl1 : 0 < ∑ j : Fin d, |g_bb j| := sum_abs_pos_of_ne_zero hg
  rw [isotropic_inner_eq, sub_nonneg, le_div_iff₀' hl1]

/-- **Section 5.2 Case 2 — Admissible radius bound equivalence** (`main.tex:589 ↔ 594`):
for `g_bb ≠ 0`, `0 < κ`, `0 < d`, `1 ≤ n`, `0 ≤ lam2`,
`0 ≤ ⟪g_bb, g_bb + isotropicPerturbBound G κ n d ε lam2 • oppositeSignVec g_bb⟫ ↔
  ε ≤ isotropicRadiusBound g_bb G κ n lam2`. -/
theorem isotropic_inner_nonneg_iff_eps_le {d : ℕ} {g_bb : EuclideanSpace ℝ (Fin d)}
    (hg : g_bb ≠ 0) (G : ℕ) {κ n : ℕ} (hκ : 0 < κ) (hd : 0 < d) (hn : 1 ≤ n)
    (ε : ℝ) {lam2 : ℝ} (hlam : 0 ≤ lam2) :
    0 ≤ ⟪g_bb, g_bb + isotropicPerturbBound G κ n d ε lam2 • oppositeSignVec g_bb⟫ ↔
      ε ≤ isotropicRadiusBound g_bb G κ n lam2 := by
  rw [isotropic_inner_nonneg_iff_ratio hg, isotropicPerturbBound, isotropicRadiusBound]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrt_d_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
  have hG_pos : (0 : ℝ) < 1 + (G : ℝ) := by positivity
  have hnm1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hsqrt_split :
      Real.sqrt (2 * ((n : ℝ) - 1) * (d : ℝ) * lam2) =
        Real.sqrt (2 * ((n : ℝ) - 1) * lam2) * Real.sqrt (d : ℝ) := by
    rw [show 2 * ((n : ℝ) - 1) * (d : ℝ) * lam2 = (2 * ((n : ℝ) - 1) * lam2) * (d : ℝ) by ring,
      Real.sqrt_mul (by positivity)]
  have hc_pos : 0 < (1 + (G : ℝ)) * (κ : ℝ) / (2 * Real.sqrt (d : ℝ)) := by positivity
  set R : ℝ := (∑ j : Fin d, g_bb j ^ 2) / (∑ j : Fin d, |g_bb j|)
  set M : ℝ := (κ : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * lam2)
  have hrew :
      (1 + (G : ℝ)) * (κ : ℝ) * ε / (2 * Real.sqrt (d : ℝ)) =
        ((1 + (G : ℝ)) * (κ : ℝ) / (2 * Real.sqrt (d : ℝ))) * ε := by ring
  have hrhs_eq :
      R * (2 * Real.sqrt (d : ℝ) / ((κ : ℝ) * (1 + (G : ℝ)))) -
          2 * Real.sqrt (2 * ((n : ℝ) - 1) * (d : ℝ) * lam2) / (1 + (G : ℝ)) =
        (R - M) / ((1 + (G : ℝ)) * (κ : ℝ) / (2 * Real.sqrt (d : ℝ))) := by
    rw [hsqrt_split]
    field_simp [hsqrt_d_pos.ne', hκ_pos.ne', hG_pos.ne']
    rfl
  rw [hrew, hrhs_eq, le_div_iff₀' hc_pos]
  constructor <;> intro h <;> linarith

/-- **Section 5.2 Case 2 — Existence of a non-negative admissible radius `ε`** (`main.tex:599-601`):
there exists `ε ≥ 0` satisfying the isotropic alignment inequality iff
`2 * κ^2 * (n - 1) * lam2 ≤ ((∑ j, g_bb j ^ 2) / (∑ j, |g_bb j|))^2`. -/
theorem exists_nonneg_eps_isotropic_iff {d : ℕ} {g_bb : EuclideanSpace ℝ (Fin d)}
    (hg : g_bb ≠ 0) (G : ℕ) {κ n : ℕ} (hκ : 0 < κ) (hd : 0 < d) (hn : 1 ≤ n)
    {lam2 : ℝ} (hlam : 0 ≤ lam2) :
    (∃ ε : ℝ, 0 ≤ ε ∧
      0 ≤ ⟪g_bb, g_bb + isotropicPerturbBound G κ n d ε lam2 • oppositeSignVec g_bb⟫) ↔
      2 * (κ : ℝ) ^ 2 * ((n : ℝ) - 1) * lam2 ≤
        ((∑ j : Fin d, g_bb j ^ 2) / (∑ j : Fin d, |g_bb j|)) ^ 2 := by
  have hiff : ∀ ε : ℝ,
      0 ≤ ⟪g_bb, g_bb + isotropicPerturbBound G κ n d ε lam2 • oppositeSignVec g_bb⟫ ↔
        ε ≤ isotropicRadiusBound g_bb G κ n lam2 :=
    fun ε ↦ isotropic_inner_nonneg_iff_eps_le hg G hκ hd hn ε hlam
  simp_rw [hiff]
  have hex : (∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ isotropicRadiusBound g_bb G κ n lam2) ↔
      0 ≤ isotropicRadiusBound g_bb G κ n lam2 :=
    ⟨fun ⟨_, h0, hle⟩ ↦ h0.trans hle, fun h ↦ ⟨0, le_rfl, h⟩⟩
  rw [hex, isotropicRadiusBound, sub_nonneg]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrt_d_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
  have hG_pos : (0 : ℝ) < 1 + (G : ℝ) := by positivity
  have hnm1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hsqrt_split :
      Real.sqrt (2 * ((n : ℝ) - 1) * (d : ℝ) * lam2) =
        Real.sqrt (2 * ((n : ℝ) - 1) * lam2) * Real.sqrt (d : ℝ) := by
    rw [show 2 * ((n : ℝ) - 1) * (d : ℝ) * lam2 = (2 * ((n : ℝ) - 1) * lam2) * (d : ℝ) by ring,
      Real.sqrt_mul (by positivity)]
  set R : ℝ := (∑ j : Fin d, g_bb j ^ 2) / (∑ j : Fin d, |g_bb j|)
  have hR_nonneg : 0 ≤ R :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hscale :
      2 * Real.sqrt (2 * ((n : ℝ) - 1) * (d : ℝ) * lam2) / (1 + (G : ℝ)) ≤
          R * (2 * Real.sqrt (d : ℝ) / ((κ : ℝ) * (1 + (G : ℝ)))) ↔
        (κ : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * lam2) ≤ R := by
    rw [hsqrt_split]
    have hpos : 0 < 2 * Real.sqrt (d : ℝ) / ((κ : ℝ) * (1 + (G : ℝ))) := by positivity
    have hlhs :
        2 * (Real.sqrt (2 * ((n : ℝ) - 1) * lam2) * Real.sqrt (d : ℝ)) / (1 + (G : ℝ)) =
          ((κ : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * lam2)) *
            (2 * Real.sqrt (d : ℝ) / ((κ : ℝ) * (1 + (G : ℝ)))) := by
      field_simp [hκ_pos.ne', hG_pos.ne']
    rw [hlhs, mul_le_mul_iff_left₀ hpos]
  rw [hscale]
  have hsq_eq :
      ((κ : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * lam2)) ^ 2 =
        2 * (κ : ℝ) ^ 2 * ((n : ℝ) - 1) * lam2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [← hsq_eq, sq_le_sq₀ (by positivity) hR_nonneg]

end IsotropicCriterion

section DiscrepancyAndSharpL2Repair

/-- **Cauchy–Schwarz comparison explaining the `√d` gap**:
for every nonzero vector `g_bb ∈ ℝ^d`,
`‖g_bb‖ / √d ≤ (∑ j, g_bb j ^ 2) / (∑ j, |g_bb j|)` (with strict inequality whenever the
coordinate magnitudes `|g_bb j|` are not all equal). -/
theorem norm_div_sqrt_le_l2_sq_div_l1 {d : ℕ} {g_bb : EuclideanSpace ℝ (Fin d)} (hg : g_bb ≠ 0) :
    ‖g_bb‖ / Real.sqrt (d : ℝ) ≤ (∑ j : Fin d, g_bb j ^ 2) / (∑ j : Fin d, |g_bb j|) := by
  have hl1 : 0 < ∑ j : Fin d, |g_bb j| := sum_abs_pos_of_ne_zero hg
  have hd_pos : 0 < d := by
    by_contra hd0
    push Not at hd0
    have h0 : d = 0 := Nat.eq_zero_of_le_zero hd0
    subst h0
    apply hg
    ext j
    exact Fin.elim0 j
  have hsqrt_d_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
  have hcs : (∑ j : Fin d, |g_bb j|) ^ 2 ≤ (d : ℝ) * (∑ j : Fin d, g_bb j ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin d)))
      (f := fun _ ↦ (1 : ℝ)) (g := fun j ↦ |g_bb j|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at h
    exact h
  have hnorm_sq : ∑ j : Fin d, g_bb j ^ 2 = ‖g_bb‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hl1_le : ∑ j : Fin d, |g_bb j| ≤ Real.sqrt (d : ℝ) * ‖g_bb‖ := by
    rw [hnorm_sq] at hcs
    have hsq : (∑ j : Fin d, |g_bb j|) ^ 2 ≤ (Real.sqrt (d : ℝ) * ‖g_bb‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      exact hcs
    exact (sq_le_sq₀ hl1.le (mul_nonneg hsqrt_d_pos.le (norm_nonneg g_bb))).mp hsq
  rw [hnorm_sq, div_le_div_iff₀ hsqrt_d_pos hl1]
  have hmul := mul_le_mul_of_nonneg_left hl1_le (norm_nonneg g_bb)
  linarith [show ‖g_bb‖ * (Real.sqrt (d : ℝ) * ‖g_bb‖) = ‖g_bb‖ ^ 2 * Real.sqrt (d : ℝ) by ring]

/-- Concrete 8-sample, 4-dimensional gradient family with strictly positive distinct covariance
eigenvalues `λ₁ = 9/56 > λ₂ = 1/350 > λ₃ = 1/1400 > λ₄ = 1/3150 > 0`, used to show that the
isotropic radius criteria (`main.tex:594, 600`) do not guarantee `⟪g_bb, g_bb + Δ⟫ ≥ 0` for
general `ℓ₂`-bounded adversarial perturbations satisfying Lemma 1. -/
noncomputable def case2CounterexampleGrads : Fin 8 → EuclideanSpace ℝ (Fin 4)
  | ⟨0, _⟩ => WithLp.toLp 2 ![(3 : ℝ) / 4, 0, 0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![-(3 : ℝ) / 4, 0, 0, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![0, (1 : ℝ) / 10, 0, 0]
  | ⟨3, _⟩ => WithLp.toLp 2 ![0, -(1 : ℝ) / 10, 0, 0]
  | ⟨4, _⟩ => WithLp.toLp 2 ![0, 0, (1 : ℝ) / 20, 0]
  | ⟨5, _⟩ => WithLp.toLp 2 ![0, 0, -(1 : ℝ) / 20, 0]
  | ⟨6, _⟩ => WithLp.toLp 2 ![0, 0, 0, (1 : ℝ) / 30]
  | ⟨7, _⟩ => WithLp.toLp 2 ![0, 0, 0, -(1 : ℝ) / 30]

private lemma sampleMean_case2CounterexampleGrads :
    sampleMean case2CounterexampleGrads = 0 := by
  refine sampleMean_eq_zero_of_sum_eq_zero ?_
  ext j
  simp only [Fin.sum_univ_eight, PiLp.add_apply, PiLp.zero_apply, case2CounterexampleGrads]
  fin_cases j <;> norm_num

private lemma unbiasedSampleCov_case2CounterexampleGrads :
    unbiasedSampleCov case2CounterexampleGrads =
      Matrix.diagonal ![(9 : ℝ) / 56, (1 : ℝ) / 350, (1 : ℝ) / 1400, (1 : ℝ) / 3150] := by
  ext a b
  rw [unbiasedSampleCov_apply, sampleMean_case2CounterexampleGrads]
  simp only [sub_zero, Fin.sum_univ_eight, case2CounterexampleGrads, Matrix.diagonal_apply]
  fin_cases a <;> fin_cases b <;> norm_num

private lemma pcaEigenvalues_case2CounterexampleGrads :
    pcaEigenvalues case2CounterexampleGrads =
      ![(9 : ℝ) / 56, (1 : ℝ) / 350, (1 : ℝ) / 1400, (1 : ℝ) / 3150] := by
  have hanti : Antitone ![(9 : ℝ) / 56, (1 : ℝ) / 350, (1 : ℝ) / 1400, (1 : ℝ) / 3150] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  exact pcaEigenvalues_eq_of_cov_eq_diagonal case2CounterexampleGrads
    unbiasedSampleCov_case2CounterexampleGrads hanti

/-- Benign reference sum `g_bb = (1, 0, 0, 0) ∈ ℝ⁴` for the Case 2 counterexample. -/
noncomputable def case2CounterexampleBenign : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]

/-- **Formalization Note Counterexample to Section 5.2 Case 2 Isotropic Reduction
(`main.tex:546-549, 574, 594, 600`)**:
on `g = case2CounterexampleGrads` (`n = 8, d = 4`, strictly positive distinct eigenvalues
`λ₁ = 9/56 > λ₂ = 1/350 > λ₃ = 1/1400 > λ₄ = 1/3150 > 0`) with `g_bb = (1, 0, 0, 0)`, `κ = 1`,
`γ = 1` (`G = 1`), and `ε = 3/2`:
1. Both paper conditions `main.tex:600` (`2 κ^2 (n - 1) λ₂ ≤ (∑ g_bb_j^2 / ∑ |g_bb_j|)^2`) and
   `main.tex:594` (`ε ≤ isotropicRadiusBound g_bb 1 1 8 λ₂ = 8/5`) hold;
2. The malicious gradient `g 1` and benign anchor `g 0` satisfy Lemma 1's 2D PCA bound
   `‖P₂(g 1) - P₂(g 0)‖ ≤ 1 * ε`;
3. Yet the resulting aggregate `g_bb + (g 1 - g 0)` has strictly negative inner product
   `⟪g_bb, g_bb + (g 1 - g 0)⟫ = -1/2 < 0`. -/
theorem isotropic_radius_insufficient_for_l2_adversary :
    0 < pcaEigenvalues case2CounterexampleGrads ⟨1, by decide⟩ ∧
      2 * (1 : ℝ) ^ 2 * ((8 : ℝ) - 1) * pcaEigenvalues case2CounterexampleGrads ⟨1, by decide⟩ ≤
        ((∑ j : Fin 4, case2CounterexampleBenign j ^ 2) /
          (∑ j : Fin 4, |case2CounterexampleBenign j|)) ^ 2 ∧
      (3 / 2 : ℝ) ≤
        isotropicRadiusBound case2CounterexampleBenign 1 1 8
          (pcaEigenvalues case2CounterexampleGrads ⟨1, by decide⟩) ∧
      ‖canonicalPCAProject2D case2CounterexampleGrads (by decide) (case2CounterexampleGrads 1) -
          canonicalPCAProject2D case2CounterexampleGrads (by decide)
            (case2CounterexampleGrads 0)‖ ≤ 1 * (3 / 2 : ℝ) ∧
      ⟪case2CounterexampleBenign,
        case2CounterexampleBenign + (case2CounterexampleGrads 1 - case2CounterexampleGrads 0)⟫ <
        0 := by
  set g := case2CounterexampleGrads
  set g_bb := case2CounterexampleBenign
  have heig_all := pcaEigenvalues_case2CounterexampleGrads
  have hlam1 : pcaEigenvalues g ⟨1, by decide⟩ = 1 / 350 := by
    simpa [g] using congrFun heig_all ⟨1, by decide⟩
  have hlam2 : pcaEigenvalues g ⟨2, by decide⟩ = 1 / 1400 := by
    simpa [g] using congrFun heig_all ⟨2, by decide⟩
  have hlam3 : pcaEigenvalues g ⟨3, by decide⟩ = 1 / 3150 := by
    simpa [g] using congrFun heig_all ⟨3, by decide⟩
  have hnum : ∑ j : Fin 4, g_bb j ^ 2 = 1 := by
    simp only [Fin.sum_univ_four, g_bb, case2CounterexampleBenign, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have hden : ∑ j : Fin 4, |g_bb j| = 1 := by
    simp only [Fin.sum_univ_four, g_bb, case2CounterexampleBenign, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_term : Real.sqrt (2 * ((8 : ℝ) - 1) * (4 : ℝ) * (1 / 350)) = 2 / 5 := by
    rw [show 2 * ((8 : ℝ) - 1) * (4 : ℝ) * (1 / 350 : ℝ) = (2 / 5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hrad : isotropicRadiusBound g_bb 1 1 8 (pcaEigenvalues g ⟨1, by decide⟩) = 8 / 5 := by
    unfold isotropicRadiusBound
    rw [hnum, hden, hlam1]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    rw [hsqrt4, hsqrt_term]
    norm_num
  have hdiff_norm : ‖g 1 - g 0‖ ^ 2 = 9 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_four, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, g,
      case2CounterexampleGrads, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have hproj_le :
      ‖canonicalPCAProject2D g (by decide) (g 1) - canonicalPCAProject2D g (by decide) (g 0)‖ ≤
        1 * (3 / 2 : ℝ) := by
    have h1 := norm_canonicalPCAProject2D_sub_le g (by decide) (g 1) (g 0)
    have hdiff_val : ‖g 1 - g 0‖ = 3 / 2 := by
      have hnn := norm_nonneg (g 1 - g 0)
      nlinarith
    linarith
  have hinner : ⟪g_bb, g_bb + (g 1 - g 0)⟫ < 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_four, PiLp.add_apply, PiLp.sub_apply,
      g_bb, case2CounterexampleBenign, g, case2CounterexampleGrads, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  refine ⟨by rw [hlam1]; norm_num, ?_, ?_, hproj_le, hinner⟩
  · rw [hlam1, hnum, hden]
    norm_num
  · rw [hrad]
    norm_num

/-- **Sharp `ℓ₂` Repair of Section 5.2 Case 2 (Uniform Assumption-4 Bound)**:
for any `κ` retained malicious gradients `g (mal r)` (`r : Fin κ`) satisfying the 2D PCA bound
`‖P₂(g (mal r)) - P₂(g a)‖ ≤ γ * ε` (with `0 ≤ γ`, `0 ≤ ε`), if
`κ * γ * ε + κ * √(2 * (n - 1) * (d - 2) * λ₂) ≤ ‖g_bb‖`, then
`0 ≤ ⟪g_bb, g_bb + ∑ r, (g (mal r) - g a)⟫` unconditionally for every `ℓ₂` adversary. -/
theorem l2_alignment_of_pca_uniform_bound {n d κ : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (g_bb : EuclideanSpace ℝ (Fin d))
    (a : Fin n) (mal : Fin κ → Fin n) {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hproj : ∀ r : Fin κ,
      ‖canonicalPCAProject2D g hd (g (mal r)) - canonicalPCAProject2D g hd (g a)‖ ≤ γ * ε)
    (hradius :
      (κ : ℝ) * γ * ε +
          (κ : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) *
            pcaEigenvalues g ⟨1, by omega⟩) ≤
        ‖g_bb‖) :
    0 ≤ ⟪g_bb, g_bb + ∑ r : Fin κ, (g (mal r) - g a)⟫ := by
  have hnm1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hdm2 : (0 : ℝ) ≤ (d : ℝ) - 2 := by
    have h2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  have hlam : 0 ≤ pcaEigenvalues g ⟨1, by omega⟩ := pcaEigenvalues_nonneg hn g ⟨1, by omega⟩
  have hterm : ∀ r : Fin κ,
      ‖g (mal r) - g a‖ ≤
        γ * ε + Real.sqrt (2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) *
          pcaEigenvalues g ⟨1, by omega⟩) := by
    intro r
    have hsq := pca_high_dim_dist_sq_le hn hd g (mal r) a (hproj r)
    have hrt : ‖g (mal r) - g a‖ ≤
        Real.sqrt (γ ^ 2 * ε ^ 2 +
          2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) * pcaEigenvalues g ⟨1, by omega⟩) := by
      rw [← Real.sqrt_sq (norm_nonneg (g (mal r) - g a))]
      exact Real.sqrt_le_sqrt hsq
    have hsplit := sqrt_add_le_sqrt_add_sqrt (a := γ ^ 2 * ε ^ 2)
      (b := 2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) * pcaEigenvalues g ⟨1, by omega⟩)
      (by positivity) (by positivity)
    have hge : Real.sqrt (γ ^ 2 * ε ^ 2) = γ * ε := by
      rw [← mul_pow, Real.sqrt_sq (mul_nonneg hγ hε)]
    linarith
  have hsum_norm :
      ‖∑ r : Fin κ, (g (mal r) - g a)‖ ≤
        (κ : ℝ) * γ * ε +
          (κ : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) *
            pcaEigenvalues g ⟨1, by omega⟩) := by
    calc
      ‖∑ r : Fin κ, (g (mal r) - g a)‖ ≤ ∑ r : Fin κ, ‖g (mal r) - g a‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _r : Fin κ,
            (γ * ε + Real.sqrt (2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) *
              pcaEigenvalues g ⟨1, by omega⟩)) :=
        Finset.sum_le_sum fun r _ ↦ hterm r
      _ = (κ : ℝ) * γ * ε +
            (κ : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) *
              pcaEigenvalues g ⟨1, by omega⟩) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hcs :
      -⟪g_bb, ∑ r : Fin κ, (g (mal r) - g a)⟫ ≤ ‖g_bb‖ * ‖∑ r : Fin κ, (g (mal r) - g a)‖ := by
    have h := abs_real_inner_le_norm g_bb (∑ r : Fin κ, (g (mal r) - g a))
    linarith [(abs_le.mp h).1]
  rw [inner_add_right, real_inner_self_eq_norm_sq]
  have hbound : ‖∑ r : Fin κ, (g (mal r) - g a)‖ ≤ ‖g_bb‖ := hsum_norm.trans hradius
  have hmul : ‖g_bb‖ * ‖∑ r : Fin κ, (g (mal r) - g a)‖ ≤ ‖g_bb‖ ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hbound (norm_nonneg g_bb)
  linarith

/-- **Sharp `ℓ₂` Repair of Section 5.2 Case 2 (Multi-Chain Configuration)**:
when `κ` retained malicious gradients sit at chain levels `level r` satisfying
`‖P₂(g (mal r)) - P₂(g a)‖ ≤ (level r : ℝ) * ε` and `∑ r, (level r : ℝ) ≤ (1 + G) * κ / 2`,
the condition
`(1 + G) * κ * ε / 2 + κ * √(2 * (n - 1) * (d - 2) * λ₂) ≤ ‖g_bb‖`
guarantees `0 ≤ ⟪g_bb, g_bb + ∑ r, (g (mal r) - g a)⟫` for every `ℓ₂` adversary. -/
theorem l2_alignment_of_pca_chain_bound {n d κ G : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (g_bb : EuclideanSpace ℝ (Fin d))
    (a : Fin n) (mal : Fin κ → Fin n) (level : Fin κ → ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hlevel_sum : (∑ r : Fin κ, (level r : ℝ)) ≤ (1 + (G : ℝ)) * (κ : ℝ) / 2)
    (hproj : ∀ r : Fin κ,
      ‖canonicalPCAProject2D g hd (g (mal r)) - canonicalPCAProject2D g hd (g a)‖ ≤
        (level r : ℝ) * ε)
    (hradius :
      (1 + (G : ℝ)) * (κ : ℝ) * ε / 2 +
          (κ : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) *
            pcaEigenvalues g ⟨1, by omega⟩) ≤
        ‖g_bb‖) :
    0 ≤ ⟪g_bb, g_bb + ∑ r : Fin κ, (g (mal r) - g a)⟫ := by
  have hnm1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hdm2 : (0 : ℝ) ≤ (d : ℝ) - 2 := by
    have h2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  have hlam : 0 ≤ pcaEigenvalues g ⟨1, by omega⟩ := pcaEigenvalues_nonneg hn g ⟨1, by omega⟩
  have hterm : ∀ r : Fin κ,
      ‖g (mal r) - g a‖ ≤
        (level r : ℝ) * ε + Real.sqrt (2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) *
          pcaEigenvalues g ⟨1, by omega⟩) := by
    intro r
    have hsq := pca_high_dim_dist_sq_le hn hd g (mal r) a (hproj r)
    have hrt : ‖g (mal r) - g a‖ ≤
        Real.sqrt ((level r : ℝ) ^ 2 * ε ^ 2 +
          2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) * pcaEigenvalues g ⟨1, by omega⟩) := by
      rw [← Real.sqrt_sq (norm_nonneg (g (mal r) - g a))]
      exact Real.sqrt_le_sqrt hsq
    have hsplit := sqrt_add_le_sqrt_add_sqrt (a := (level r : ℝ) ^ 2 * ε ^ 2)
      (b := 2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) * pcaEigenvalues g ⟨1, by omega⟩)
      (by positivity) (by positivity)
    have hle : Real.sqrt ((level r : ℝ) ^ 2 * ε ^ 2) = (level r : ℝ) * ε := by
      rw [← mul_pow, Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) hε)]
    linarith
  have hsum_norm :
      ‖∑ r : Fin κ, (g (mal r) - g a)‖ ≤
        (1 + (G : ℝ)) * (κ : ℝ) * ε / 2 +
          (κ : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) *
            pcaEigenvalues g ⟨1, by omega⟩) := by
    calc
      ‖∑ r : Fin κ, (g (mal r) - g a)‖ ≤ ∑ r : Fin κ, ‖g (mal r) - g a‖ :=
        norm_sum_le _ _
      _ ≤ ∑ r : Fin κ,
            ((level r : ℝ) * ε + Real.sqrt (2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) *
              pcaEigenvalues g ⟨1, by omega⟩)) :=
        Finset.sum_le_sum fun r _ ↦ hterm r
      _ = (∑ r : Fin κ, (level r : ℝ)) * ε +
            (κ : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) *
              pcaEigenvalues g ⟨1, by omega⟩) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((1 + (G : ℝ)) * (κ : ℝ) / 2) * ε +
            (κ : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) *
              pcaEigenvalues g ⟨1, by omega⟩) := by
        have hmul := mul_le_mul_of_nonneg_right hlevel_sum hε
        linarith
      _ = (1 + (G : ℝ)) * (κ : ℝ) * ε / 2 +
            (κ : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) *
              pcaEigenvalues g ⟨1, by omega⟩) := by ring
  have hcs :
      -⟪g_bb, ∑ r : Fin κ, (g (mal r) - g a)⟫ ≤ ‖g_bb‖ * ‖∑ r : Fin κ, (g (mal r) - g a)‖ := by
    have h := abs_real_inner_le_norm g_bb (∑ r : Fin κ, (g (mal r) - g a))
    linarith [(abs_le.mp h).1]
  rw [inner_add_right, real_inner_self_eq_norm_sq]
  have hbound : ‖∑ r : Fin κ, (g (mal r) - g a)‖ ≤ ‖g_bb‖ := hsum_norm.trans hradius
  have hmul : ‖g_bb‖ * ‖∑ r : Fin κ, (g (mal r) - g a)‖ ≤ ‖g_bb‖ ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hbound (norm_nonneg g_bb)
  linarith

/-- **Existence of a non-negative admissible radius under the sharp `ℓ₂` repair**:
for `1 ≤ n`, `2 ≤ d`, `0 ≤ lam2`, and any `c > 0`, there exists `ε ≥ 0` satisfying
`c * ε + κ * √(2 * (n - 1) * (d - 2) * lam2) ≤ ‖g_bb‖` iff
`2 * κ^2 * (n - 1) * (d - 2) * lam2 ≤ ‖g_bb‖^2`. -/
theorem exists_nonneg_eps_l2_iff {d κ n : ℕ} (g_bb : EuclideanSpace ℝ (Fin d))
    (hn : 1 ≤ n) (hd : 2 ≤ d) {c lam2 : ℝ} (hc : 0 < c) (hlam : 0 ≤ lam2) :
    (∃ ε : ℝ, 0 ≤ ε ∧
      c * ε + (κ : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) * lam2) ≤ ‖g_bb‖) ↔
      2 * (κ : ℝ) ^ 2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) * lam2 ≤ ‖g_bb‖ ^ 2 := by
  have hnm1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hdm2 : (0 : ℝ) ≤ (d : ℝ) - 2 := by
    have h2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  have hsq_eq :
      ((κ : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) * lam2)) ^ 2 =
        2 * (κ : ℝ) ^ 2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) * lam2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  constructor
  · rintro ⟨ε, hε, hle⟩
    have h0 : (κ : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) * lam2) ≤ ‖g_bb‖ := by
      nlinarith
    rw [← hsq_eq]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg g_bb)).mpr h0
  · intro hle
    refine ⟨0, le_rfl, ?_⟩
    rw [mul_zero, zero_add]
    rw [← hsq_eq] at hle
    exact (sq_le_sq₀ (by positivity) (norm_nonneg g_bb)).mp hle

end DiscrepancyAndSharpL2Repair

section InexactGlobalDescent

/-- Perturbed (inexact) gradient descent iterates `w_{t+1} = w_t - η • g̃_t`, modeling global model
updates with aggregated gradients `g̃_t` (`main.tex:349, 471`). -/
noncomputable def inexactGradientDescent {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η : ℝ) (gTilde : ℕ → E) (w₀ : E) : ℕ → E
  | 0 => w₀
  | t + 1 => inexactGradientDescent η gTilde w₀ t - η • gTilde t

/-- Initial iterate of `inexactGradientDescent`. -/
@[simp]
theorem inexactGradientDescent_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η : ℝ) (gTilde : ℕ → E) (w₀ : E) :
    inexactGradientDescent η gTilde w₀ 0 = w₀ := by
  rfl

/-- One-step recursion of `inexactGradientDescent`. -/
@[simp]
theorem inexactGradientDescent_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η : ℝ) (gTilde : ℕ → E) (w₀ : E) (t : ℕ) :
    inexactGradientDescent η gTilde w₀ (t + 1) =
      inexactGradientDescent η gTilde w₀ t - η • gTilde t := by
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Inexact `L`-smooth descent step**:
for an `L`-smooth objective `F`, `0 ≤ η`, and `(L : ℝ) * η ≤ 1`, any update `w - η • g̃` satisfies
`F (w - η • g̃) ≤ F w - (η / 2) * ‖∇ F w‖^2 + (η / 2) * ‖g̃ - ∇ F w‖^2`. -/
theorem inexact_descent_step {F : E → ℝ} {L : ℝ≥0} (hF : IsLSmooth F L) {η : ℝ}
    (hη : 0 ≤ η) (hLη : (L : ℝ) * η ≤ 1) (w gTilde : E) :
    F (w - η • gTilde) ≤
      F w - (η / 2) * ‖∇ F w‖ ^ 2 + (η / 2) * ‖gTilde - ∇ F w‖ ^ 2 := by
  have h := hF.descent_upper_bound w (w - η • gTilde)
  have hsub : (w - η • gTilde) - w = -(η • gTilde) := by abel
  rw [hsub, inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs] at h
  have hcoef : (L : ℝ) / 2 * η ^ 2 ≤ η / 2 := by nlinarith
  have hL_bound : (L : ℝ) / 2 * (η ^ 2 * ‖gTilde‖ ^ 2) ≤ (η / 2) * ‖gTilde‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖gTilde‖)
    linarith [show (L : ℝ) / 2 * (η ^ 2 * ‖gTilde‖ ^ 2) = ((L : ℝ) / 2 * η ^ 2) * ‖gTilde‖ ^ 2
      by ring]
  have hident : ‖gTilde - ∇ F w‖ ^ 2 = ‖gTilde‖ ^ 2 - 2 * ⟪∇ F w, gTilde⟫ + ‖∇ F w‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  nlinarith

/-- **Average squared gradient bound under bounded aggregation error**:
if `F` is `L`-smooth and bounded below by `FInf`, `0 < η`, `L * η ≤ 1`, and the aggregated
gradient error satisfies `‖g̃_t - ∇ F (w_t)‖ ≤ err` for all `t < T` (`T > 0`), then
`(1 / T) ∑_{t=0}^{T-1} ‖∇ F (w_t)‖^2 ≤ 2 / (η * T) * (F w₀ - FInf) + err^2`. -/
theorem inexact_avg_grad_norm_sq_le {F : E → ℝ} {L : ℝ≥0} (hF : IsLSmooth F L) {FInf : ℝ}
    (hFInf : ∀ w : E, FInf ≤ F w) {η : ℝ} (hη : 0 < η) (hLη : (L : ℝ) * η ≤ 1)
    (gTilde : ℕ → E) (w₀ : E) {err : ℝ} {T : ℕ} (hT : 0 < T)
    (herr : ∀ t < T, ‖gTilde t - ∇ F (inexactGradientDescent η gTilde w₀ t)‖ ≤ err) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖∇ F (inexactGradientDescent η gTilde w₀ t)‖ ^ 2 ≤
      2 / (η * (T : ℝ)) * (F w₀ - FInf) + err ^ 2 := by
  have htele : ∀ k ≤ T,
      (η / 2) * ∑ t ∈ Finset.range k, ‖∇ F (inexactGradientDescent η gTilde w₀ t)‖ ^ 2 ≤
        F w₀ - F (inexactGradientDescent η gTilde w₀ k) + (η / 2) * (k : ℝ) * err ^ 2 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < T := Nat.lt_of_succ_le hk
      have ih' := ih hk_lt.le
      rw [Finset.sum_range_succ, mul_add]
      have hstep := inexact_descent_step hF hη.le hLη (inexactGradientDescent η gTilde w₀ k)
        (gTilde k)
      rw [← inexactGradientDescent_succ] at hstep
      have he_sq : ‖gTilde k - ∇ F (inexactGradientDescent η gTilde w₀ k)‖ ^ 2 ≤ err ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (herr k hk_lt) 2
      have hη2 : 0 ≤ η / 2 := by linarith
      have hmul_e : (η / 2) * ‖gTilde k - ∇ F (inexactGradientDescent η gTilde w₀ k)‖ ^ 2 ≤
          (η / 2) * err ^ 2 := mul_le_mul_of_nonneg_left he_sq hη2
      push_cast
      linarith
  have hTtele := htele T le_rfl
  have hlow : FInf ≤ F (inexactGradientDescent η gTilde w₀ T) := hFInf _
  have hcomb :
      (η / 2) * ∑ t ∈ Finset.range T, ‖∇ F (inexactGradientDescent η gTilde w₀ t)‖ ^ 2 ≤
        (F w₀ - FInf) + (η / 2) * (T : ℝ) * err ^ 2 := by linarith
  have hTr : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hηT : 0 < (η / 2) * (T : ℝ) := mul_pos (half_pos hη) hTr
  have hdiv := (le_div_iff₀' hηT).mpr (by
    calc
      ((η / 2) * (T : ℝ)) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            ‖∇ F (inexactGradientDescent η gTilde w₀ t)‖ ^ 2)
          = (η / 2) * ∑ t ∈ Finset.range T,
              ‖∇ F (inexactGradientDescent η gTilde w₀ t)‖ ^ 2 := by
            field_simp [hTr.ne']
      _ ≤ (F w₀ - FInf) + (η / 2) * (T : ℝ) * err ^ 2 := hcomb)
  refine hdiv.trans_eq ?_
  field_simp [hη.ne', hTr.ne']

end InexactGlobalDescent

attribute [nolint defsWithUnderscore] chainSum chainSumTight isotropicPerturbBound
  oppositeSignVec isotropicRadiusBound case2CounterexampleGrads
  case2CounterexampleBenign inexactGradientDescent

end Papers.arxiv_2605_22506
