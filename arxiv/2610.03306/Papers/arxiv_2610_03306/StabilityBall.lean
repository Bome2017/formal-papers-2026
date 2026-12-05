module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Roy and Souvik Chakraborty, "Training-Loss Guarantees for Muon with Finite-Step
Newton--Schulz Orthogonalization", arXiv:2610.03306 (v1), https://arxiv.org/abs/2610.03306.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2610_03306.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Stability Ball Control

Uniform neural tangent kernel positivity, Jacobian perturbation, and ReLU linearization remainder
bounds within the stability ball around initialization.

## Main declarations

* `Papers.arxiv_2610_03306.muon_ball_bounds`: uniform lower bound on `λ_min(H(W))`, Frobenius
  Jacobian stability `‖J(W) - J(W_0)‖_F`, spectral Jacobian action `‖(J(W) - J(V)) vec(O)‖_2`,
  and ReLU linearization remainder `‖u(V) - u(W) - J(W) vec(V - W)‖_2` on the stability ball.

## Source correspondence

* `\label{lem:muon_ball}` (`\eqref{eq:muon_kernel_lower}`--`\eqref{eq:muon_remainder}`):
  `Papers.arxiv_2610_03306.muon_ball_bounds`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_03306

section StabilityBall

variable {d m n : ℕ}

private def marginSet (m : ℕ) (xi : EuclideanSpace ℝ (Fin d)) (δ lam0 κ M : ℝ) (n : ℕ)
    (W₀ : Matrix (Fin d) (Fin m) ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun r ↦
    |⟪colVec W₀ r, xi⟫_ℝ| ≤ δ * κ ^ 2 * lam0 / (1620 * M ^ 2 * (n : ℝ))

private def largeMoveSet (m : ℕ) (δ lam0 κ M : ℝ) (n : ℕ)
    (W₀ Z : Matrix (Fin d) (Fin m) ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun r ↦
    δ * κ ^ 2 * lam0 / (1620 * M ^ 2 * (n : ℝ)) < ‖colVec Z r - colVec W₀ r‖

private def badGateSet (m : ℕ) (xi : EuclideanSpace ℝ (Fin d))
    (W₀ W V : Matrix (Fin d) (Fin m) ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun r ↦
    reluDeriv ⟪colVec W r, xi⟫_ℝ ≠ reluDeriv ⟪colVec W₀ r, xi⟫_ℝ ∨
      reluDeriv ⟪colVec V r, xi⟫_ℝ ≠ reluDeriv ⟪colVec W₀ r, xi⟫_ℝ

private lemma reluDeriv_eq_of_abs_sub_lt {a b : ℝ} (h : |a - b| < |b|) :
    reluDeriv a = reluDeriv b := by
  rw [reluDeriv_def, reluDeriv_def]
  rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_nonneg hb, abs_lt] at h
    have ha : 0 ≤ a := by linarith
    simp [hb, ha]
  · rw [abs_of_neg hb, abs_lt] at h
    have ha : ¬ (0 ≤ a) := by linarith
    simp [not_le.mpr hb, ha]

private lemma reluDeriv_eq_of_not_mem_margin_largeMove
    {xi : EuclideanSpace ℝ (Fin d)} (hxi : ‖xi‖ = 1) {δ lam0 κ M : ℝ} {n : ℕ}
    {W₀ Z : Matrix (Fin d) (Fin m) ℝ} {r : Fin m}
    (hm : r ∉ marginSet m xi δ lam0 κ M n W₀)
    (hl : r ∉ largeMoveSet m δ lam0 κ M n W₀ Z) :
    reluDeriv ⟪colVec Z r, xi⟫_ℝ = reluDeriv ⟪colVec W₀ r, xi⟫_ℝ := by
  simp only [marginSet, largeMoveSet, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
    not_lt] at hm hl
  refine reluDeriv_eq_of_abs_sub_lt ?_
  calc
    |⟪colVec Z r, xi⟫_ℝ - ⟪colVec W₀ r, xi⟫_ℝ|
      = |⟪colVec Z r - colVec W₀ r, xi⟫_ℝ| := by rw [inner_sub_left]
    _ ≤ ‖colVec Z r - colVec W₀ r‖ * ‖xi‖ := abs_real_inner_le_norm _ _
    _ = ‖colVec Z r - colVec W₀ r‖ := by rw [hxi, mul_one]
    _ ≤ δ * κ ^ 2 * lam0 / (1620 * M ^ 2 * (n : ℝ)) := hl
    _ < |⟪colVec W₀ r, xi⟫_ℝ| := hm

private lemma badGateSet_subset
    {xi : EuclideanSpace ℝ (Fin d)} (hxi : ‖xi‖ = 1) {δ lam0 κ M : ℝ} {n : ℕ}
    {W₀ W V : Matrix (Fin d) (Fin m) ℝ} :
    badGateSet m xi W₀ W V ⊆
      marginSet m xi δ lam0 κ M n W₀ ∪
        largeMoveSet m δ lam0 κ M n W₀ W ∪
        largeMoveSet m δ lam0 κ M n W₀ V := by
  intro r hr
  simp only [badGateSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  simp only [Finset.mem_union]
  by_cases hm : r ∈ marginSet m xi δ lam0 κ M n W₀
  · exact Or.inl (Or.inl hm)
  · by_cases hW : r ∈ largeMoveSet m δ lam0 κ M n W₀ W
    · exact Or.inl (Or.inr hW)
    · by_cases hV : r ∈ largeMoveSet m δ lam0 κ M n W₀ V
      · exact Or.inr hV
      · exfalso
        rcases hr with h1 | h2
        · exact h1 (reluDeriv_eq_of_not_mem_margin_largeMove hxi hm hW)
        · exact h2 (reluDeriv_eq_of_not_mem_margin_largeMove hxi hm hV)

private lemma card_largeMoveSet_le {R₀ α δ lam0 κ M : ℝ} {n : ℕ}
    (hn : 0 < n) (hα : 0 < α) (hδ : 0 < δ) (hlam0 : 0 < lam0) (hκ : 0 < κ) (hM : 0 < M)
    {W₀ Z : Matrix (Fin d) (Fin m) ℝ}
    (hZ : Z ∈ stabilityBall n R₀ α lam0 κ M W₀) :
    ((largeMoveSet m δ lam0 κ M n W₀ Z).card : ℝ) ≤
      (324 * 1620 ^ 2) * M ^ 6 * (n : ℝ) ^ 3 * R₀ ^ 2 /
        (κ ^ 6 * α ^ 2 * lam0 ^ 3 * δ ^ 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set τ : ℝ := δ * κ ^ 2 * lam0 / (1620 * M ^ 2 * (n : ℝ))
  have hτ : 0 < τ := by positivity
  have hsum :
      ((largeMoveSet m δ lam0 κ M n W₀ Z).card : ℝ) * τ ^ 2 ≤
        ballRadius n R₀ α lam0 κ M ^ 2 := by
    calc
      ((largeMoveSet m δ lam0 κ M n W₀ Z).card : ℝ) * τ ^ 2
        = ∑ _r ∈ largeMoveSet m δ lam0 κ M n W₀ Z, τ ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ largeMoveSet m δ lam0 κ M n W₀ Z, ‖colVec (Z - W₀) r‖ ^ 2 := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            simp only [largeMoveSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
            rw [colVec_sub]
            exact pow_le_pow_left₀ hτ.le hr.le 2
      _ ≤ ∑ r : Fin m, ‖colVec (Z - W₀) r‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      _ = frobNorm (Z - W₀) ^ 2 := (frobNorm_sq_eq_sum_norm_colVec_sq (Z - W₀)).symm
      _ ≤ ballRadius n R₀ α lam0 κ M ^ 2 :=
            pow_le_pow_left₀ (frobNorm_nonneg _)
              ((mem_stabilityBall_iff n R₀ α lam0 κ M W₀ Z).mp hZ) 2
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  rw [le_div_iff₀ (by positivity)]
  have hrad : ballRadius n R₀ α lam0 κ M ^ 2 =
      324 * M ^ 2 * (n : ℝ) * R₀ ^ 2 / (κ ^ 2 * α ^ 2 * lam0) := by
    rw [ballRadius_def, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt hlam0.le]
    ring
  have hτ_eq : τ ^ 2 = δ ^ 2 * κ ^ 4 * lam0 ^ 2 / (1620 ^ 2 * M ^ 4 * (n : ℝ) ^ 2) := by
    dsimp only [τ]
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow]
    ring
  have hcard_le : ((largeMoveSet m δ lam0 κ M n W₀ Z).card : ℝ) ≤
      ballRadius n R₀ α lam0 κ M ^ 2 / τ ^ 2 := (le_div_iff₀ hτ2).mpr hsum
  have hquot : ballRadius n R₀ α lam0 κ M ^ 2 / τ ^ 2 =
      (324 * 1620 ^ 2) * M ^ 6 * (n : ℝ) ^ 3 * R₀ ^ 2 /
        (κ ^ 6 * α ^ 2 * lam0 ^ 3 * δ ^ 2) := by
    rw [hrad, hτ_eq]
    field_simp
  exact (le_div_iff₀ (by positivity)).mp (hcard_le.trans_eq hquot)

private lemma widthThreshold_pos_of_pos {n : ℕ} (hn : 0 < n) {yNormSq α δ lam0 κ M : ℝ}
    (hy : 0 ≤ yNormSq) (hα : 0 < α) (hδ : 0 < δ) (hlam0 : 0 < lam0) (hκ : 0 < κ) (hM : 0 < M) :
    0 < widthThreshold n yNormSq α δ lam0 κ M := by
  rw [widthThreshold_def]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hterm : 0 < (n : ℝ) + yNormSq / α ^ 2 := by positivity
  positivity

private lemma badGateSet_avg_le {a : Fin m → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin n)}
    {R₀ α δ lam0 κ M : ℝ} {W₀ W V : Matrix (Fin d) (Fin m) ℝ}
    (hn : 0 < n) (hx : ∀ i : Fin n, ‖x i‖ = 1)
    (hα : 0 < α) (hδ : 0 < δ) (hlam0 : 0 < lam0) (hκ : 0 < κ) (hM : 0 < M)
    (hR₀ : R₀ = initResidualBound n (‖y‖ ^ 2) α δ)
    (hm : widthThreshold n (‖y‖ ^ 2) α δ lam0 κ M ≤ (m : ℝ))
    (hE : goodEvent m n a x y R₀ α δ lam0 κ M W₀)
    (hW : W ∈ stabilityBall n R₀ α lam0 κ M W₀)
    (hV : V ∈ stabilityBall n R₀ α lam0 κ M W₀) :
    (1 / (m : ℝ)) * ∑ i : Fin n, ((badGateSet m (x i) W₀ W V).card : ℝ) ≤
      κ ^ 2 * lam0 / (324 * M ^ 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m :=
    (widthThreshold_pos_of_pos hn (sq_nonneg _) hα hδ hlam0 hκ hM).trans_le hm
  have hE3 : (1 / (m : ℝ)) * ∑ i : Fin n,
      ((marginSet m (x i) δ lam0 κ M n W₀).card : ℝ) ≤ κ ^ 2 * lam0 / (648 * M ^ 2) := by
    have h3 := (goodEvent3_def m n x δ lam0 κ M W₀).mp
      (goodEvent_def m n a x y R₀ α δ lam0 κ M W₀ |>.mp hE).2.2
    convert h3 using 3 with i _
    rw [marginSet, Finset.card_filter, Nat.cast_sum]
    simp
  have hR₀_sq : R₀ ^ 2 ≤ 3 * α ^ 2 * ((n : ℝ) + ‖y‖ ^ 2 / α ^ 2) / δ := by
    rw [hR₀, initResidualBound_sq n (sq_nonneg _) hδ]
    have hna : 0 ≤ (n : ℝ) * α ^ 2 := by positivity
    have hhalf : (n : ℝ) * α ^ 2 / 2 ≤ (n : ℝ) * α ^ 2 := by linarith
    have hα2 : α ^ 2 ≠ 0 := by positivity
    calc
      3 * (‖y‖ ^ 2 + (n : ℝ) * α ^ 2 / 2) / δ
        ≤ 3 * (‖y‖ ^ 2 + (n : ℝ) * α ^ 2) / δ := by gcongr
      _ = 3 * α ^ 2 * ((n : ℝ) + ‖y‖ ^ 2 / α ^ 2) / δ := by
            field_simp
            ring
  have hIW := card_largeMoveSet_le (m := m) hn hα hδ hlam0 hκ hM hW
  have hIV := card_largeMoveSet_le (m := m) hn hα hδ hlam0 hκ hM hV
  have hlarge :
      ((n : ℝ) / (m : ℝ)) *
          (((largeMoveSet m δ lam0 κ M n W₀ W).card : ℝ) +
            ((largeMoveSet m δ lam0 κ M n W₀ V).card : ℝ)) ≤
        κ ^ 2 * lam0 / (648 * M ^ 2) := by
    have hsum_card :
        ((largeMoveSet m δ lam0 κ M n W₀ W).card : ℝ) +
          ((largeMoveSet m δ lam0 κ M n W₀ V).card : ℝ) ≤
        2 * ((324 * 1620 ^ 2) * M ^ 6 * (n : ℝ) ^ 3 *
          (3 * α ^ 2 * ((n : ℝ) + ‖y‖ ^ 2 / α ^ 2) / δ) /
          (κ ^ 6 * α ^ 2 * lam0 ^ 3 * δ ^ 2)) := by
      have h1 : (324 * 1620 ^ 2) * M ^ 6 * (n : ℝ) ^ 3 * R₀ ^ 2 /
          (κ ^ 6 * α ^ 2 * lam0 ^ 3 * δ ^ 2) ≤
          (324 * 1620 ^ 2) * M ^ 6 * (n : ℝ) ^ 3 *
            (3 * α ^ 2 * ((n : ℝ) + ‖y‖ ^ 2 / α ^ 2) / δ) /
            (κ ^ 6 * α ^ 2 * lam0 ^ 3 * δ ^ 2) := by
        gcongr
      linarith
    have hnum_le : (648 * 2 * (324 * 1620 ^ 2) * 3 : ℝ) ≤ 5 * (10 : ℝ) ^ 12 := by norm_num
    have hm_bound : 5 * (10 : ℝ) ^ 12 * (M / κ) ^ 8 * ((n : ℝ) ^ 4 / (lam0 ^ 4 * δ ^ 3)) *
        ((n : ℝ) + ‖y‖ ^ 2 / α ^ 2) ≤ (m : ℝ) := by
      simpa only [widthThreshold_def] using hm
    calc
      ((n : ℝ) / (m : ℝ)) *
          (((largeMoveSet m δ lam0 κ M n W₀ W).card : ℝ) +
            ((largeMoveSet m δ lam0 κ M n W₀ V).card : ℝ))
        ≤ ((n : ℝ) / (m : ℝ)) *
            (2 * ((324 * 1620 ^ 2) * M ^ 6 * (n : ℝ) ^ 3 *
              (3 * α ^ 2 * ((n : ℝ) + ‖y‖ ^ 2 / α ^ 2) / δ) /
              (κ ^ 6 * α ^ 2 * lam0 ^ 3 * δ ^ 2))) := by
            gcongr
      _ = ((2 * (324 * 1620 ^ 2) * 3) * M ^ 6 * (n : ℝ) ^ 4 * ((n : ℝ) + ‖y‖ ^ 2 / α ^ 2)) /
            ((m : ℝ) * κ ^ 6 * lam0 ^ 3 * δ ^ 3) := by
            field_simp
      _ ≤ κ ^ 2 * lam0 / (648 * M ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hm_clear :
                5 * (10 : ℝ) ^ 12 * M ^ 8 * (n : ℝ) ^ 4 * ((n : ℝ) + ‖y‖ ^ 2 / α ^ 2) ≤
                  (m : ℝ) * κ ^ 8 * lam0 ^ 4 * δ ^ 3 := by
              have hmul := mul_le_mul_of_nonneg_right hm_bound
                (by positivity : 0 ≤ κ ^ 8 * lam0 ^ 4 * δ ^ 3)
              have hrew : 5 * (10 : ℝ) ^ 12 * (M / κ) ^ 8 * ((n : ℝ) ^ 4 / (lam0 ^ 4 * δ ^ 3)) *
                  ((n : ℝ) + ‖y‖ ^ 2 / α ^ 2) * (κ ^ 8 * lam0 ^ 4 * δ ^ 3) =
                  5 * (10 : ℝ) ^ 12 * M ^ 8 * (n : ℝ) ^ 4 * ((n : ℝ) + ‖y‖ ^ 2 / α ^ 2) := by
                rw [div_pow]
                field_simp
              linarith
            have hcoef :
                (2 * (324 * 1620 ^ 2) * 3) * M ^ 6 * (n : ℝ) ^ 4 * ((n : ℝ) + ‖y‖ ^ 2 / α ^ 2) *
                    (648 * M ^ 2) ≤
                  5 * (10 : ℝ) ^ 12 * M ^ 8 * (n : ℝ) ^ 4 * ((n : ℝ) + ‖y‖ ^ 2 / α ^ 2) := by
              have hfac :
                  (2 * (324 * 1620 ^ 2) * 3) * M ^ 6 * (n : ℝ) ^ 4 * ((n : ℝ) + ‖y‖ ^ 2 / α ^ 2) *
                      (648 * M ^ 2) =
                    (648 * 2 * (324 * 1620 ^ 2) * 3) *
                      (M ^ 8 * (n : ℝ) ^ 4 * ((n : ℝ) + ‖y‖ ^ 2 / α ^ 2)) := by ring
              have hfac2 :
                  5 * (10 : ℝ) ^ 12 * M ^ 8 * (n : ℝ) ^ 4 * ((n : ℝ) + ‖y‖ ^ 2 / α ^ 2) =
                    (5 * (10 : ℝ) ^ 12) *
                      (M ^ 8 * (n : ℝ) ^ 4 * ((n : ℝ) + ‖y‖ ^ 2 / α ^ 2)) := by ring
              rw [hfac, hfac2]
              have hy_nonneg : 0 ≤ ‖y‖ ^ 2 / α ^ 2 := by positivity
              exact mul_le_mul_of_nonneg_right hnum_le (by positivity)
            calc
              (2 * (324 * 1620 ^ 2) * 3) * M ^ 6 * (n : ℝ) ^ 4 * ((n : ℝ) + ‖y‖ ^ 2 / α ^ 2) *
                  (648 * M ^ 2)
                ≤ 5 * (10 : ℝ) ^ 12 * M ^ 8 * (n : ℝ) ^ 4 * ((n : ℝ) + ‖y‖ ^ 2 / α ^ 2) := hcoef
              _ ≤ (m : ℝ) * κ ^ 8 * lam0 ^ 4 * δ ^ 3 := hm_clear
              _ = κ ^ 2 * lam0 * ((m : ℝ) * κ ^ 6 * lam0 ^ 3 * δ ^ 3) := by ring
  have hcard_each : ∀ i : Fin n,
      ((badGateSet m (x i) W₀ W V).card : ℝ) ≤
        ((marginSet m (x i) δ lam0 κ M n W₀).card : ℝ) +
          ((largeMoveSet m δ lam0 κ M n W₀ W).card : ℝ) +
          ((largeMoveSet m δ lam0 κ M n W₀ V).card : ℝ) := by
    intro i
    have hsub := badGateSet_subset (hx i) (δ := δ) (lam0 := lam0) (κ := κ) (M := M) (n := n)
      (W₀ := W₀) (W := W) (V := V)
    have h1 : (badGateSet m (x i) W₀ W V).card ≤
        (marginSet m (x i) δ lam0 κ M n W₀).card +
          (largeMoveSet m δ lam0 κ M n W₀ W).card +
          (largeMoveSet m δ lam0 κ M n W₀ V).card :=
      (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast h1
  calc
    (1 / (m : ℝ)) * ∑ i : Fin n, ((badGateSet m (x i) W₀ W V).card : ℝ)
      ≤ (1 / (m : ℝ)) * ∑ i : Fin n,
          (((marginSet m (x i) δ lam0 κ M n W₀).card : ℝ) +
            ((largeMoveSet m δ lam0 κ M n W₀ W).card : ℝ) +
            ((largeMoveSet m δ lam0 κ M n W₀ V).card : ℝ)) := by
          gcongr with i _
          exact hcard_each i
    _ = (1 / (m : ℝ)) * ∑ i : Fin n, ((marginSet m (x i) δ lam0 κ M n W₀).card : ℝ) +
          ((n : ℝ) / (m : ℝ)) *
            (((largeMoveSet m δ lam0 κ M n W₀ W).card : ℝ) +
              ((largeMoveSet m δ lam0 κ M n W₀ V).card : ℝ)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
    _ ≤ κ ^ 2 * lam0 / (648 * M ^ 2) + κ ^ 2 * lam0 / (648 * M ^ 2) := add_le_add hE3 hlarge
    _ = κ ^ 2 * lam0 / (324 * M ^ 2) := by ring

private lemma tauceti_frobenius_rect_eq_sqrt_sum_sq (D : Matrix (Fin n) (Fin m × Fin d) ℝ) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
        (EuclideanSpace ℝ (Fin m × Fin d)) (EuclideanSpace ℝ (Fin n)) D.toEuclideanLin =
      √(∑ i : Fin n, ∑ p : Fin m × Fin d, D i p ^ 2) := by
  have hmat : D.toEuclideanLin.toMatrix
      (EuclideanSpace.basisFun (Fin m × Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis = D := by
    ext i p
    simp [LinearMap.toMatrix_apply, Matrix.toLpLin_apply, Matrix.mulVec_single]
  have h1 := LinearMap.frobenius_norm_toMatrix D.toEuclideanLin
    (EuclideanSpace.basisFun (Fin m × Fin d) ℝ) (EuclideanSpace.basisFun (Fin n) ℝ)
  rw [hmat] at h1
  rw [← h1, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp [sq]

private lemma norm_transpose_toEuclideanLin_le_tauceti_frobenius
    (D : Matrix (Fin n) (Fin m × Fin d) ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    ‖Dᵀ.toEuclideanLin q‖ ≤
      TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
        (EuclideanSpace ℝ (Fin m × Fin d)) (EuclideanSpace ℝ (Fin n)) D.toEuclideanLin * ‖q‖ := by
  rw [tauceti_frobenius_rect_eq_sqrt_sum_sq]
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, ∑ p : Fin m × Fin d, D i p ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg q)),
    mul_pow, Real.sq_sqrt hsum_nonneg, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  calc
    ∑ p : Fin m × Fin d, (∑ i : Fin n, D i p * q.ofLp i) ^ 2
      ≤ ∑ p : Fin m × Fin d, (∑ i : Fin n, D i p ^ 2) * (∑ i : Fin n, q.ofLp i ^ 2) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ D i p) (fun i ↦ q.ofLp i)
    _ = (∑ p : Fin m × Fin d, ∑ i : Fin n, D i p ^ 2) * (∑ i : Fin n, q.ofLp i ^ 2) := by
        rw [← Finset.sum_mul]
    _ = (∑ i : Fin n, ∑ p : Fin m × Fin d, D i p ^ 2) * (∑ i : Fin n, q.ofLp i ^ 2) := by
        rw [Finset.sum_comm]

private lemma inner_ntkMatrix_eq_norm_transpose_sq (a : Fin m → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (W : Matrix (Fin d) (Fin m) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) :
    ⟪q, (ntkMatrix m n a x W).toEuclideanLin q⟫_ℝ =
      ‖(jacobianMatrix m n a x W)ᵀ.toEuclideanLin q‖ ^ 2 := by
  rw [ntkMatrix_def, ← real_inner_self_eq_norm_sq,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

private lemma sqrt_half_le_sqrt_three_div_two_sub :
    √(1 / 2 : ℝ) ≤ √3 / 2 - 1 / 18 := by
  have hsqrt2 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hhalf_eq : √(1 / 2 : ℝ) = √2 / 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : √2 ≠ 0 := by positivity
    field_simp
    linarith
  rw [hhalf_eq]
  have hsq : (√2 / 2 + 1 / 18) ^ 2 ≤ (√3 / 2) ^ 2 := by
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hle : √2 / 2 + 1 / 18 ≤ √3 / 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  linarith

private lemma norm_weighted_gate_colInner_le
    {α : ℝ} {a : Fin m → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {W₀ W V O : Matrix (Fin d) (Fin m) ℝ} {c : Fin n → Fin m → ℝ}
    (ha : ∀ r : Fin m, |a r| = α) (hx : ∀ i : Fin n, ‖x i‖ = 1) (hα : 0 < α)
    (hc_zero : ∀ i : Fin n, ∀ r : Fin m, r ∉ badGateSet m (x i) W₀ W V → c i r = 0)
    (hc_bound : ∀ i : Fin n, ∀ r : Fin m, |c i r| ≤ 1)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (havg : (1 / (m : ℝ)) * ∑ i : Fin n, ((badGateSet m (x i) W₀ W V).card : ℝ) ≤ γ ^ 2) :
    ‖(WithLp.toLp 2 (fun i : Fin n ↦
        (1 / √(m : ℝ)) * ∑ r : Fin m, a r * c i r * ⟪colVec O r, x i⟫_ℝ) :
        EuclideanSpace ℝ (Fin n))‖ ≤
      α * γ * opNorm O := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Nat.cast_zero, Real.sqrt_zero, div_zero, Finset.univ_eq_empty, Finset.sum_empty,
      mul_zero]
    have hzero : (WithLp.toLp 2 (fun _ : Fin n ↦ (0 : ℝ)) : EuclideanSpace ℝ (Fin n)) = 0 := by
      ext i; simp
    rw [hzero, norm_zero]
    exact mul_nonneg (mul_nonneg hα.le hγ) (opNorm_nonneg O)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hα.le hγ) (opNorm_nonneg O)),
    EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hcoord : ∀ i : Fin n,
      ((1 / √(m : ℝ)) * ∑ r : Fin m, a r * c i r * ⟪colVec O r, x i⟫_ℝ) ^ 2 ≤
        (α ^ 2 / (m : ℝ)) * ((badGateSet m (x i) W₀ W V).card : ℝ) * opNorm O ^ 2 := by
    intro i
    have hsum_eq :
        ∑ r : Fin m, a r * c i r * ⟪colVec O r, x i⟫_ℝ =
          ∑ r ∈ badGateSet m (x i) W₀ W V, a r * c i r * ⟪colVec O r, x i⟫_ℝ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
      rw [hc_zero i r hr, mul_zero, zero_mul]
    rw [hsum_eq, mul_pow, one_div_pow, Real.sq_sqrt hm_pos.le]
    have hcs :
        (∑ r ∈ badGateSet m (x i) W₀ W V, a r * c i r * ⟪colVec O r, x i⟫_ℝ) ^ 2 ≤
          (∑ r ∈ badGateSet m (x i) W₀ W V, (a r * c i r) ^ 2) *
            (∑ r ∈ badGateSet m (x i) W₀ W V, ⟪colVec O r, x i⟫_ℝ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ (fun r ↦ a r * c i r) (fun r ↦ ⟪colVec O r, x i⟫_ℝ)
    have h1 : ∑ r ∈ badGateSet m (x i) W₀ W V, (a r * c i r) ^ 2 ≤
        ((badGateSet m (x i) W₀ W V).card : ℝ) * α ^ 2 := by
      calc
        ∑ r ∈ badGateSet m (x i) W₀ W V, (a r * c i r) ^ 2
          ≤ ∑ _r ∈ badGateSet m (x i) W₀ W V, α ^ 2 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have habs : |a r * c i r| ≤ α := by
              rw [abs_mul, ha r]
              exact mul_le_of_le_one_right hα.le (hc_bound i r)
            have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
            rwa [sq_abs] at hsq
        _ = ((badGateSet m (x i) W₀ W V).card : ℝ) * α ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ r ∈ badGateSet m (x i) W₀ W V, ⟪colVec O r, x i⟫_ℝ ^ 2 ≤ opNorm O ^ 2 := by
      calc
        ∑ r ∈ badGateSet m (x i) W₀ W V, ⟪colVec O r, x i⟫_ℝ ^ 2
          ≤ ∑ r : Fin m, ⟪colVec O r, x i⟫_ℝ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
        _ = ‖(WithLp.toLp 2 (fun r : Fin m ↦ ⟪colVec O r, x i⟫_ℝ) :
              EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp only [Real.norm_eq_abs, sq_abs]
        _ ≤ (opNorm O * ‖x i‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_colInner_le_opNorm O (x i)) 2
        _ = opNorm O ^ 2 := by rw [hx i, mul_one]
    calc
      (1 / (m : ℝ)) * (∑ r ∈ badGateSet m (x i) W₀ W V, a r * c i r * ⟪colVec O r, x i⟫_ℝ) ^ 2
        ≤ (1 / (m : ℝ)) *
            ((∑ r ∈ badGateSet m (x i) W₀ W V, (a r * c i r) ^ 2) *
              (∑ r ∈ badGateSet m (x i) W₀ W V, ⟪colVec O r, x i⟫_ℝ ^ 2)) := by
            gcongr
      _ ≤ (1 / (m : ℝ)) * ((((badGateSet m (x i) W₀ W V).card : ℝ) * α ^ 2) * opNorm O ^ 2) := by
            gcongr
      _ = (α ^ 2 / (m : ℝ)) * ((badGateSet m (x i) W₀ W V).card : ℝ) * opNorm O ^ 2 := by ring
  calc
    ∑ i : Fin n, ((1 / √(m : ℝ)) * ∑ r : Fin m, a r * c i r * ⟪colVec O r, x i⟫_ℝ) ^ 2
      ≤ ∑ i : Fin n,
          (α ^ 2 / (m : ℝ)) * ((badGateSet m (x i) W₀ W V).card : ℝ) * opNorm O ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = α ^ 2 * opNorm O ^ 2 *
          ((1 / (m : ℝ)) * ∑ i : Fin n, ((badGateSet m (x i) W₀ W V).card : ℝ)) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
    _ ≤ α ^ 2 * opNorm O ^ 2 * γ ^ 2 := by gcongr
    _ = (α * γ * opNorm O) ^ 2 := by ring

private lemma relu_linear_rem_eq_zero {z h : ℝ} (hgate : reluDeriv (z + h) = reluDeriv z) :
    relu (z + h) - relu z - reluDeriv z * h = 0 := by
  rw [relu_def, relu_def]
  rw [reluDeriv_def, reluDeriv_def] at hgate
  rcases le_or_gt 0 z with hz | hz <;> rcases le_or_gt 0 (z + h) with hzh | hzh
  · rw [reluDeriv_def, ite_eq_left hz, max_eq_right hz, max_eq_right hzh]
    ring
  · simp [hz, not_le.mpr hzh] at hgate
  · simp [not_le.mpr hz, hzh] at hgate
  · rw [reluDeriv_def, ite_eq_right (not_le.mpr hz), max_eq_left hz.le, max_eq_left hzh.le]
    ring

private lemma abs_relu_linear_rem_le (z h : ℝ) :
    |relu (z + h) - relu z - reluDeriv z * h| ≤ |h| := by
  rcases le_or_gt 0 z with hz | hz
  · have hd : reluDeriv z = 1 := by simp [reluDeriv_def, hz]
    rw [hd, one_mul, relu_def, relu_def]
    rcases le_or_gt 0 (z + h) with hzh | hzh
    · rw [max_eq_right hzh, max_eq_right hz, add_sub_cancel_left, sub_self, abs_zero]
      exact abs_nonneg h
    · rw [max_eq_left hzh.le, max_eq_right hz, zero_sub]
      have hneg : -z - h = -(z + h) := by ring
      rw [hneg, abs_neg, abs_of_neg hzh]
      have hh : h < 0 := by linarith
      rw [abs_of_neg hh]
      linarith
  · have hd : reluDeriv z = 0 := by simp [reluDeriv_def, not_le.mpr hz]
    rw [hd, zero_mul, sub_zero]
    simpa only [add_sub_cancel_left] using abs_relu_sub_relu_le (z + h) z

private lemma reluDeriv_eq_of_not_mem_badGateSet
    {xi : EuclideanSpace ℝ (Fin d)} {W₀ W V : Matrix (Fin d) (Fin m) ℝ} {r : Fin m}
    (hr : r ∉ badGateSet m xi W₀ W V) :
    reluDeriv ⟪colVec W r, xi⟫_ℝ = reluDeriv ⟪colVec W₀ r, xi⟫_ℝ ∧
      reluDeriv ⟪colVec V r, xi⟫_ℝ = reluDeriv ⟪colVec W₀ r, xi⟫_ℝ := by
  refine ⟨?_, ?_⟩ <;> by_contra hne
  · exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, Or.inl hne⟩)
  · exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, Or.inr hne⟩)

private lemma toEuclideanLin_add_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A B : Matrix ι κ ℝ) (v : EuclideanSpace ℝ κ) :
    (A + B).toEuclideanLin v = A.toEuclideanLin v + B.toEuclideanLin v := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_sub_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A B : Matrix ι κ ℝ) (v : EuclideanSpace ℝ κ) :
    (A - B).toEuclideanLin v = A.toEuclideanLin v - B.toEuclideanLin v := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_smul_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : ℝ) (A : Matrix ι κ ℝ) (v : EuclideanSpace ℝ κ) :
    (c • A).toEuclideanLin v = c • A.toEuclideanLin v := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]

/-- Uniform NTK lower bound, Jacobian Frobenius stability, Jacobian spectral action, and ReLU
linearization remainder bound within the stability ball around initialization. -/
theorem muon_ball_bounds {a : Fin m → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin n)}
    {R₀ α δ lam0 κ M : ℝ} {W₀ W V : Matrix (Fin d) (Fin m) ℝ}
    (hn : 0 < n) (ha : ∀ r : Fin m, |a r| = α) (hx : ∀ i : Fin n, ‖x i‖ = 1)
    (hα : 0 < α) (hδ : 0 < δ) (hlam0 : 0 < lam0)
    (hlam0_le : lam0 ≤ minEigenvalue (hInfMatrix_isHermitian x) hn)
    (hκ : 0 < κ) (hM : 0 < M) (hκM : κ ≤ M)
    (hR₀ : R₀ = initResidualBound n (‖y‖ ^ 2) α δ)
    (hm : widthThreshold n (‖y‖ ^ 2) α δ lam0 κ M ≤ (m : ℝ))
    (hE : goodEvent m n a x y R₀ α δ lam0 κ M W₀)
    (hW : W ∈ stabilityBall n R₀ α lam0 κ M W₀)
    (hV : V ∈ stabilityBall n R₀ α lam0 κ M W₀) :
    α ^ 2 * lam0 / 2 ≤ minEigenvalue (ntkMatrix_isHermitian m n a x W) hn ∧
      TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
          (EuclideanSpace ℝ (Fin m × Fin d)) (EuclideanSpace ℝ (Fin n))
          (jacobianMatrix m n a x W - jacobianMatrix m n a x W₀).toEuclideanLin ≤
        κ * α * √lam0 / (18 * M) ∧
      (∀ O : Matrix (Fin d) (Fin m) ℝ,
        ‖(jacobianMatrix m n a x W - jacobianMatrix m n a x V).toEuclideanLin (vecMat O)‖ ≤
          (κ * α * √lam0 / (18 * M)) * opNorm O) ∧
      ‖netOutput m n a x V - netOutput m n a x W -
        (jacobianMatrix m n a x W).toEuclideanLin (vecMat (V - W))‖ ≤
          (κ * α * √lam0 / (18 * M)) * opNorm (V - W) := by
  have hm_pos : (0 : ℝ) < m :=
    (widthThreshold_pos_of_pos hn (sq_nonneg _) hα hδ hlam0 hκ hM).trans_le hm
  have havg := badGateSet_avg_le hn hx hα hδ hlam0 hκ hM hR₀ hm hE hW hV
  have hγ_sq : κ ^ 2 * lam0 / (324 * M ^ 2) = (κ * √lam0 / (18 * M)) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hlam0.le]
    ring
  have hJ_frob :
      TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
          (EuclideanSpace ℝ (Fin m × Fin d)) (EuclideanSpace ℝ (Fin n))
          (jacobianMatrix m n a x W - jacobianMatrix m n a x W₀).toEuclideanLin ≤
        κ * α * √lam0 / (18 * M) := by
    rw [tauceti_frobenius_rect_eq_sqrt_sum_sq]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hinner_sum : ∀ (i : Fin n) (r : Fin m),
        ∑ k : Fin d,
          ((jacobianMatrix m n a x W - jacobianMatrix m n a x W₀) i (r, k)) ^ 2 ≤
          if r ∈ badGateSet m (x i) W₀ W V then α ^ 2 / (m : ℝ) else 0 := by
      intro i r
      by_cases hr : r ∈ badGateSet m (x i) W₀ W V
      · simp only [hr, ite_true]
        have hdiff_le :
            |reluDeriv ⟪colVec W r, x i⟫_ℝ - reluDeriv ⟪colVec W₀ r, x i⟫_ℝ| ≤ 1 := by
          rw [abs_le]
          constructor <;>
            linarith [reluDeriv_nonneg ⟪colVec W r, x i⟫_ℝ,
              reluDeriv_le_one ⟪colVec W r, x i⟫_ℝ,
              reluDeriv_nonneg ⟪colVec W₀ r, x i⟫_ℝ,
              reluDeriv_le_one ⟪colVec W₀ r, x i⟫_ℝ]
        have hdiff_sq :
            (reluDeriv ⟪colVec W r, x i⟫_ℝ - reluDeriv ⟪colVec W₀ r, x i⟫_ℝ) ^ 2 ≤ 1 := by
          simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
        have hterm : ∀ k : Fin d,
            ((jacobianMatrix m n a x W - jacobianMatrix m n a x W₀) i (r, k)) ^ 2 =
              (α ^ 2 / (m : ℝ)) *
                (reluDeriv ⟪colVec W r, x i⟫_ℝ - reluDeriv ⟪colVec W₀ r, x i⟫_ℝ) ^ 2 *
                (x i).ofLp k ^ 2 := by
          intro k
          simp only [Matrix.sub_apply, jacobianMatrix_apply]
          have ha2 : a r ^ 2 = α ^ 2 := by rw [← sq_abs, ha r]
          have hm2 : √(m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
          calc
            ((a r / √(m : ℝ)) * reluDeriv ⟪colVec W r, x i⟫_ℝ * (x i).ofLp k -
                (a r / √(m : ℝ)) * reluDeriv ⟪colVec W₀ r, x i⟫_ℝ * (x i).ofLp k) ^ 2
              = (a r ^ 2 / √(m : ℝ) ^ 2) *
                  (reluDeriv ⟪colVec W r, x i⟫_ℝ - reluDeriv ⟪colVec W₀ r, x i⟫_ℝ) ^ 2 *
                  (x i).ofLp k ^ 2 := by ring
            _ = (α ^ 2 / (m : ℝ)) *
                  (reluDeriv ⟪colVec W r, x i⟫_ℝ - reluDeriv ⟪colVec W₀ r, x i⟫_ℝ) ^ 2 *
                  (x i).ofLp k ^ 2 := by rw [ha2, hm2]
        simp_rw [hterm]
        rw [← Finset.mul_sum]
        have hx_sq : ∑ k : Fin d, (x i).ofLp k ^ 2 = 1 := by
          have hnorm := EuclideanSpace.norm_sq_eq (x i)
          simp only [Real.norm_eq_abs, sq_abs, hx i, one_pow] at hnorm
          exact hnorm.symm
        rw [hx_sq, mul_one]
        exact mul_le_of_le_one_right (by positivity) hdiff_sq
      · simp only [hr, ite_false]
        have hgate := (reluDeriv_eq_of_not_mem_badGateSet hr).1
        refine le_of_eq (Finset.sum_eq_zero fun k _ ↦ ?_)
        simp [Matrix.sub_apply, jacobianMatrix_apply, hgate]
    calc
      ∑ i : Fin n, ∑ p : Fin m × Fin d,
          (jacobianMatrix m n a x W - jacobianMatrix m n a x W₀) i p ^ 2
        = ∑ i : Fin n, ∑ r : Fin m, ∑ k : Fin d,
            (jacobianMatrix m n a x W - jacobianMatrix m n a x W₀) i (r, k) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fintype.sum_prod_type]
      _ ≤ ∑ i : Fin n, ∑ r : Fin m,
            (if r ∈ badGateSet m (x i) W₀ W V then α ^ 2 / (m : ℝ) else 0) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦ hinner_sum i r
      _ = α ^ 2 * ((1 / (m : ℝ)) * ∑ i : Fin n, ((badGateSet m (x i) W₀ W V).card : ℝ)) := by
          simp_rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          rw [← Finset.sum_mul]
          ring
      _ ≤ α ^ 2 * (κ ^ 2 * lam0 / (324 * M ^ 2)) := by gcongr
      _ = (κ * α * √lam0 / (18 * M)) ^ 2 := by
          rw [hγ_sq]
          ring
  have hlam : α ^ 2 * lam0 / 2 ≤ minEigenvalue (ntkMatrix_isHermitian m n a x W) hn := by
    refine le_minEigenvalue_of_forall_inner (ntkMatrix_isHermitian m n a x W) hn fun q ↦ ?_
    rw [inner_ntkMatrix_eq_norm_transpose_sq]
    have hE2 : opNorm (ntkMatrix m n a x W₀ - α ^ 2 • hInfMatrix x) ≤ α ^ 2 * lam0 / 4 :=
      (goodEvent2_def m n a x α lam0 W₀).mp
        (goodEvent_def m n a x y R₀ α δ lam0 κ M W₀ |>.mp hE).2.1
    have hW0_sq : (3 / 4 : ℝ) * α ^ 2 * lam0 * ‖q‖ ^ 2 ≤
        ‖(jacobianMatrix m n a x W₀)ᵀ.toEuclideanLin q‖ ^ 2 := by
      rw [← inner_ntkMatrix_eq_norm_transpose_sq]
      have hsplit : ntkMatrix m n a x W₀ =
          α ^ 2 • hInfMatrix x + (ntkMatrix m n a x W₀ - α ^ 2 • hInfMatrix x) := by abel
      rw [hsplit, toEuclideanLin_add_apply, inner_add_right]
      have h1 : α ^ 2 * lam0 * ‖q‖ ^ 2 ≤ ⟪q, (α ^ 2 • hInfMatrix x).toEuclideanLin q⟫_ℝ := by
        rw [toEuclideanLin_smul_apply, inner_smul_right]
        have hray := minEigenvalue_mul_norm_sq_le_inner (hInfMatrix_isHermitian x) hn q
        have hmin : lam0 * ‖q‖ ^ 2 ≤
            minEigenvalue (hInfMatrix_isHermitian x) hn * ‖q‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hlam0_le (sq_nonneg _)
        calc
          α ^ 2 * lam0 * ‖q‖ ^ 2 = α ^ 2 * (lam0 * ‖q‖ ^ 2) := by ring
          _ ≤ α ^ 2 * ⟪q, (hInfMatrix x).toEuclideanLin q⟫_ℝ :=
              mul_le_mul_of_nonneg_left (hmin.trans hray) (sq_nonneg α)
      have h2 : |⟪q, (ntkMatrix m n a x W₀ - α ^ 2 • hInfMatrix x).toEuclideanLin q⟫_ℝ| ≤
          (α ^ 2 * lam0 / 4) * ‖q‖ ^ 2 := by
        calc
          |⟪q, (ntkMatrix m n a x W₀ - α ^ 2 • hInfMatrix x).toEuclideanLin q⟫_ℝ|
            ≤ ‖q‖ * ‖(ntkMatrix m n a x W₀ - α ^ 2 • hInfMatrix x).toEuclideanLin q‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖q‖ * (opNorm (ntkMatrix m n a x W₀ - α ^ 2 • hInfMatrix x) * ‖q‖) :=
              mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_opNorm _ q) (norm_nonneg q)
          _ ≤ ‖q‖ * ((α ^ 2 * lam0 / 4) * ‖q‖) := by gcongr
          _ = (α ^ 2 * lam0 / 4) * ‖q‖ ^ 2 := by ring
      linarith [(abs_le.mp h2).1]
    have hW0_norm : (√3 / 2) * α * √lam0 * ‖q‖ ≤
        ‖(jacobianMatrix m n a x W₀)ᵀ.toEuclideanLin q‖ := by
      rw [← sq_le_sq₀ (by positivity) (norm_nonneg _)]
      calc
        ((√3 / 2) * α * √lam0 * ‖q‖) ^ 2
          = (√3 ^ 2 / 4) * α ^ 2 * √lam0 ^ 2 * ‖q‖ ^ 2 := by ring
        _ = (3 / 4 : ℝ) * α ^ 2 * lam0 * ‖q‖ ^ 2 := by
            rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hlam0.le]
        _ ≤ ‖(jacobianMatrix m n a x W₀)ᵀ.toEuclideanLin q‖ ^ 2 := hW0_sq
    have hdiff_norm :
        ‖(jacobianMatrix m n a x W₀)ᵀ.toEuclideanLin q -
          (jacobianMatrix m n a x W)ᵀ.toEuclideanLin q‖ ≤
          (1 / 18 : ℝ) * α * √lam0 * ‖q‖ := by
      have hsub : (jacobianMatrix m n a x W₀)ᵀ.toEuclideanLin q -
          (jacobianMatrix m n a x W)ᵀ.toEuclideanLin q =
          -((jacobianMatrix m n a x W - jacobianMatrix m n a x W₀)ᵀ.toEuclideanLin q) := by
        rw [Matrix.transpose_sub, toEuclideanLin_sub_apply, neg_sub]
      rw [hsub, norm_neg]
      have hκM' : κ / M ≤ 1 := (div_le_one hM).mpr hκM
      calc
        ‖(jacobianMatrix m n a x W - jacobianMatrix m n a x W₀)ᵀ.toEuclideanLin q‖
          ≤ TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
              (EuclideanSpace ℝ (Fin m × Fin d)) (EuclideanSpace ℝ (Fin n))
              (jacobianMatrix m n a x W - jacobianMatrix m n a x W₀).toEuclideanLin * ‖q‖ :=
            norm_transpose_toEuclideanLin_le_tauceti_frobenius _ q
        _ ≤ (κ * α * √lam0 / (18 * M)) * ‖q‖ :=
            mul_le_mul_of_nonneg_right hJ_frob (norm_nonneg q)
        _ = (κ / M) * ((1 / 18 : ℝ) * α * √lam0 * ‖q‖) := by ring
        _ ≤ 1 * ((1 / 18 : ℝ) * α * √lam0 * ‖q‖) :=
            mul_le_mul_of_nonneg_right hκM' (by positivity)
        _ = (1 / 18 : ℝ) * α * √lam0 * ‖q‖ := one_mul _
    have hW_norm : √(1 / 2 : ℝ) * α * √lam0 * ‖q‖ ≤
        ‖(jacobianMatrix m n a x W)ᵀ.toEuclideanLin q‖ := by
      have htri := norm_sub_norm_le ((jacobianMatrix m n a x W₀)ᵀ.toEuclideanLin q)
        ((jacobianMatrix m n a x W)ᵀ.toEuclideanLin q)
      have hmul_sqrt : √(1 / 2 : ℝ) * (α * √lam0 * ‖q‖) ≤
          (√3 / 2 - 1 / 18) * (α * √lam0 * ‖q‖) :=
        mul_le_mul_of_nonneg_right sqrt_half_le_sqrt_three_div_two_sub (by positivity)
      linarith
    calc
      α ^ 2 * lam0 / 2 * ‖q‖ ^ 2
        = (√(1 / 2 : ℝ) * α * √lam0 * ‖q‖) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hlam0.le]
          ring
      _ ≤ ‖(jacobianMatrix m n a x W)ᵀ.toEuclideanLin q‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hW_norm 2
  have hJ_act : ∀ O : Matrix (Fin d) (Fin m) ℝ,
      ‖(jacobianMatrix m n a x W - jacobianMatrix m n a x V).toEuclideanLin (vecMat O)‖ ≤
        (κ * α * √lam0 / (18 * M)) * opNorm O := by
    intro O
    have hvec :
        (jacobianMatrix m n a x W - jacobianMatrix m n a x V).toEuclideanLin (vecMat O) =
          (WithLp.toLp 2 (fun i : Fin n ↦
            (1 / √(m : ℝ)) * ∑ r : Fin m,
              a r * (reluDeriv ⟪colVec W r, x i⟫_ℝ - reluDeriv ⟪colVec V r, x i⟫_ℝ) *
                ⟪colVec O r, x i⟫_ℝ) : EuclideanSpace ℝ (Fin n)) := by
      ext i
      rw [toEuclideanLin_sub_apply, PiLp.sub_apply,
        jacobianMatrix_toEuclideanLin_vecMat, jacobianMatrix_toEuclideanLin_vecMat,
        ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [hvec]
    have hbound := norm_weighted_gate_colInner_le ha hx hα
      (W₀ := W₀) (W := W) (V := V) (O := O)
      (c := fun i r ↦ reluDeriv ⟪colVec W r, x i⟫_ℝ - reluDeriv ⟪colVec V r, x i⟫_ℝ)
      (fun i r hr ↦ by
        obtain ⟨hW0, hV0⟩ := reluDeriv_eq_of_not_mem_badGateSet hr
        rw [hW0, hV0, sub_self])
      (fun i r ↦ by
        rw [abs_le]
        constructor <;>
          linarith [reluDeriv_nonneg ⟪colVec W r, x i⟫_ℝ,
            reluDeriv_le_one ⟪colVec W r, x i⟫_ℝ,
            reluDeriv_nonneg ⟪colVec V r, x i⟫_ℝ,
            reluDeriv_le_one ⟪colVec V r, x i⟫_ℝ])
      (γ := κ * √lam0 / (18 * M)) (by positivity) (havg.trans_eq hγ_sq)
    exact hbound.trans_eq (by ring)
  have hrem :
      ‖netOutput m n a x V - netOutput m n a x W -
        (jacobianMatrix m n a x W).toEuclideanLin (vecMat (V - W))‖ ≤
        (κ * α * √lam0 / (18 * M)) * opNorm (V - W) := by
    let c : Fin n → Fin m → ℝ := fun i r ↦
      if ⟪colVec (V - W) r, x i⟫_ℝ = 0 then 0
      else
        (relu ⟪colVec V r, x i⟫_ℝ - relu ⟪colVec W r, x i⟫_ℝ -
          reluDeriv ⟪colVec W r, x i⟫_ℝ * ⟪colVec (V - W) r, x i⟫_ℝ) /
          ⟪colVec (V - W) r, x i⟫_ℝ
    have hvec :
        netOutput m n a x V - netOutput m n a x W -
          (jacobianMatrix m n a x W).toEuclideanLin (vecMat (V - W)) =
          (WithLp.toLp 2 (fun i : Fin n ↦
            (1 / √(m : ℝ)) * ∑ r : Fin m,
              a r * c i r * ⟪colVec (V - W) r, x i⟫_ℝ) : EuclideanSpace ℝ (Fin n)) := by
      ext i
      simp only [PiLp.sub_apply, netOutput_apply, netEval_def,
        jacobianMatrix_toEuclideanLin_vecMat]
      rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [c]
      split_ifs with h0
      · have hVeq : ⟪colVec V r, x i⟫_ℝ = ⟪colVec W r, x i⟫_ℝ := by
          have hsub : ⟪colVec V r, x i⟫_ℝ - ⟪colVec W r, x i⟫_ℝ = 0 := by
            rw [← inner_sub_left, ← colVec_sub]
            exact h0
          linarith
        rw [h0, hVeq]
        ring
      · field_simp
    rw [hvec]
    have hbound := norm_weighted_gate_colInner_le ha hx hα
      (W₀ := W₀) (W := W) (V := V) (O := V - W) (c := c)
      (fun i r hr ↦ by
        dsimp only [c]
        split_ifs with h0
        · rfl
        · obtain ⟨hW0, hV0⟩ := reluDeriv_eq_of_not_mem_badGateSet hr
          have hVsplit : ⟪colVec V r, x i⟫_ℝ =
              ⟪colVec W r, x i⟫_ℝ + ⟪colVec (V - W) r, x i⟫_ℝ := by
            rw [colVec_sub, inner_sub_left]
            ring
          rw [hVsplit, relu_linear_rem_eq_zero (by rw [← hVsplit, hV0, ← hW0]), zero_div])
      (fun i r ↦ by
        dsimp only [c]
        split_ifs with h0
        · simp
        · rw [abs_div, div_le_one (abs_pos.mpr h0)]
          have hVsplit : ⟪colVec V r, x i⟫_ℝ =
              ⟪colVec W r, x i⟫_ℝ + ⟪colVec (V - W) r, x i⟫_ℝ := by
            rw [colVec_sub, inner_sub_left]
            ring
          rw [hVsplit]
          exact abs_relu_linear_rem_le _ _)
      (γ := κ * √lam0 / (18 * M)) (by positivity) (havg.trans_eq hγ_sq)
    exact hbound.trans_eq (by ring)
  exact ⟨hlam, hJ_frob, hJ_act, hrem⟩

end StabilityBall

end Papers.arxiv_2610_03306
